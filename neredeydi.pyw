# -*- coding: utf-8 -*-
"""
Neredeydi - bilgisayardaki her seyi (dosya, klasor, Word, Excel, PDF, resim...) bulur.

- Acilista diskleri arka planda tarar (C:, D:, USB...) ve bir dizine yazar; aramalar aninda olur.
- Geri Donusum Kutusu'ndaki silinmis dosyalari asil adlariyla bulur ve geri yukler.
- Word / Excel / PowerPoint / PDF / metin dosyalarinin ICINDE gecen kelimeyle arar.
- Secilen dosyanin onizlemesini (metin veya resim) gosterir.
Hicbir sey internete gonderilmez. Dizin: %LOCALAPPDATA%\\DosyaBulucu\\index.db
"""
import os
import re
import csv
import html
import time
import zlib
import queue
import shutil
import struct
import hashlib
import string
import sqlite3
import zipfile
import logging
import threading
import subprocess
import tkinter as tk
from tkinter import filedialog
from datetime import datetime, timedelta

logging.disable(logging.CRITICAL)  # pypdf uyarilarini sustur

APP_DIR = os.environ.get("DOSYABULUCU_DIR") or os.path.join(os.environ.get("LOCALAPPDATA", os.path.expanduser("~")), "DosyaBulucu")
DB_PATH = os.path.join(APP_DIR, "index.db")
CDB_PATH = os.path.join(APP_DIR, "icerik.db")
THUMB_DIR = os.path.join(APP_DIR, "onizleme")
HOME = os.path.expanduser("~")
SCHEMA = "4"
MAX_RESULTS = 3000
NO_WINDOW = 0x08000000

# ---------------------------------------------------------------- renkler
BG = "#f3f5f9"
CARD = "#ffffff"
ACCENT = "#2563eb"
ACCENT_D = "#1d4ed8"
TEXT = "#1f2937"
MUTED = "#6b7280"
BORDER = "#dde3ec"
CHIP = "#e8edf5"
DEL = "#b42318"
FONT = "Segoe UI"

# ---------------------------------------------------------------- turler
TYPES = [  # (etiket, simge, uzantilar)
    ("Tümü", "", None),
    ("Klasör", "📁", "__DIR__"),
    ("Word", "📝", {"doc", "docx", "docm", "dot", "dotx", "rtf", "odt"}),
    ("Excel", "📊", {"xls", "xlsx", "xlsm", "xlsb", "csv", "ods"}),
    ("PDF", "📕", {"pdf"}),
    ("PowerPoint", "📽", {"ppt", "pptx", "pptm", "pps", "ppsx", "odp"}),
    ("Resim", "🖼", {"jpg", "jpeg", "png", "gif", "bmp", "tif", "tiff", "webp", "heic", "heif",
                     "raw", "cr2", "nef", "arw", "svg", "ico", "psd"}),
    ("Video", "🎬", {"mp4", "mov", "avi", "mkv", "wmv", "flv", "webm", "m4v", "3gp", "mpg", "mpeg"}),
    ("Müzik", "🎵", {"mp3", "wav", "m4a", "aac", "flac", "ogg", "wma", "opus", "amr"}),
    ("Metin", "📄", {"txt", "md", "log", "ini", "json", "xml", "html", "htm"}),
    ("Arşiv", "🗜", {"zip", "rar", "7z", "tar", "gz", "bz2", "xz", "iso"}),
    ("E-posta", "✉", {"eml", "msg", "pst", "ost"}),
    ("Program", "⚙", {"exe", "msi", "bat", "cmd", "lnk", "apk"}),
]
TYPE_MAP = {t[0]: t[2] for t in TYPES}
EXT_ICON = {}
for _lbl, _ic, _exts in TYPES:
    if isinstance(_exts, set):
        for _e in _exts:
            EXT_ICON[_e] = _ic

DATES = ["Herhangi bir zaman", "Bugün", "Dün", "Son 7 gün", "Son 30 gün", "Son 3 ay", "Bu yıl", "Geçen yıl", "1 yıldan eski"]
SIZES = ["Herhangi", "Küçük (< 1 MB)", "Orta (1 - 100 MB)", "Büyük (> 100 MB)", "Çok büyük (> 1 GB)"]

SKIP_DIR_NAMES = {"$recycle.bin", "system volume information", "$windows.~bt", "$windows.~ws",
                  "$winreagent", "windowsapps", "winsxs", "node_modules", ".git", "__pycache__",
                  "config.msi", "recovery", "msocache", "$sysreset", "$getcurrent"}
SKIP_FILE_NAMES = {"hiberfil.sys", "pagefile.sys", "swapfile.sys", "dumpstack.log", "dumpstack.log.tmp"}
SKIP_PATHS = {os.path.normcase(p) for p in [r"C:\Windows", r"C:\ProgramData\Microsoft\Windows\WER"]}

P = "COALESCE(orig, path)"  # silinmis dosyalarda asil konum
SYS_PARTS = ("\\program files\\", "\\program files (x86)\\", "\\programdata\\", "\\appdata\\",
             "\\windows\\", "\\$", "\\.")


def is_sys(npath):
    """Windows / program / AppData / gizli klasorlerin altindaysa 1."""
    return int(any(part in npath for part in SYS_PARTS))
SYSTEM_PATTERNS = ["%\\program files\\%", "%\\program files (x86)\\%", "%\\programdata\\%",
                   "%\\appdata\\%", "%\\windows\\%", "%\\$%", "%\\.%"]

_TR = str.maketrans({"ç": "c", "Ç": "c", "ğ": "g", "Ğ": "g", "ı": "i", "I": "i", "İ": "i",
                     "ö": "o", "Ö": "o", "ş": "s", "Ş": "s", "ü": "u", "Ü": "u",
                     "â": "a", "Â": "a", "î": "i", "Î": "i", "û": "u", "Û": "u", "\u0307": ""})


def norm(s: str) -> str:
    """Turkce karakter ve buyuk/kucuk harf farkini yok sayar: 'FATURA Şubat' -> 'fatura subat'."""
    return s.translate(_TR).lower()


def human_size(n):
    if n is None or n < 0:
        return ""
    for unit in ["B", "KB", "MB", "GB", "TB"]:
        if n < 1024 or unit == "TB":
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}".replace(".", ",")
        n /= 1024


def fmt_num(n):
    return f"{n:,}".replace(",", ".")


def fmt_time(ts):
    if not ts:
        return ""
    d = datetime.fromtimestamp(ts)
    today = datetime.now().date()
    if d.date() == today:
        return f"Bugün {d:%H:%M}"
    if d.date() == today - timedelta(days=1):
        return f"Dün {d:%H:%M}"
    return f"{d:%d.%m.%Y %H:%M}"


def drives():
    """Yerel diskler ve USB bellekler (ag suruculeri ve CD haric)."""
    out = []
    try:
        import ctypes
        get_type = ctypes.windll.kernel32.GetDriveTypeW
    except Exception:
        get_type = None
    for letter in string.ascii_uppercase:
        root = f"{letter}:\\"
        if get_type:
            t = get_type(root)
            if t not in (2, 3, 6):  # 2 cikarilabilir, 3 sabit, 6 RAM disk
                continue
        if os.path.exists(root):
            out.append(root)
    return out


# ---------------------------------------------------------------- veritabani
def _db_remove(path=None):
    for suf in ("", "-wal", "-shm"):
        try:
            os.remove((path or DB_PATH) + suf)
        except OSError:
            pass


def db_init(check=True):
    """Dizini hazirlar; dosya bozulmussa silip yeniden olusturur (sonra yeniden taranir).
    Tam kontrol (quick_check) buyuk veritabanlarinda acilisi saniyelerce geciktiriyordu; artik yalnizca
    uygulama bir onceki sefer duzgun kapanmadiysa (cokme, elektrik kesintisi) yapilir."""
    os.makedirs(APP_DIR, exist_ok=True)
    mark = os.path.join(APP_DIR, "temiz_kapandi")
    if check and os.path.exists(mark):
        check = False
        try:
            os.remove(mark)  # simdi calisiyoruz; duzgun kapanirsak yeniden yazilir
        except OSError:
            pass
    try:
        _db_init()
        ok = True
        if check:
            con = sqlite3.connect(DB_PATH, timeout=30)
            try:
                ok = con.execute("PRAGMA quick_check").fetchone()[0] == "ok"
            finally:
                con.close()
    except sqlite3.DatabaseError:
        ok = False
    if not ok:
        _db_remove()
        _db_init()
    cdb_init(check)


def mark_clean_exit():
    try:
        with open(os.path.join(APP_DIR, "temiz_kapandi"), "w") as f:
            f.write(str(time.time()))
    except OSError:
        pass


def _cdb_init():
    con = sqlite3.connect(CDB_PATH, timeout=30)
    try:
        con.execute("PRAGMA journal_mode=WAL")
        con.execute("""CREATE TABLE IF NOT EXISTS content(
            cpath TEXT PRIMARY KEY, cmtime REAL, csize INTEGER, kind TEXT, ctext TEXT, ntext TEXT)""")
        con.commit()
    finally:
        con.close()


def cdb_init(check=True):
    """Belge icerik onbellegi (aramayi hizlandirir)."""
    try:
        _cdb_init()
        ok = True
        if check:
            con = sqlite3.connect(CDB_PATH, timeout=30)
            try:
                ok = con.execute("PRAGMA quick_check").fetchone()[0] == "ok"
            finally:
                con.close()
    except sqlite3.DatabaseError:
        ok = False
    if not ok:
        _db_remove(CDB_PATH)
        _cdb_init()


def cdb_connect():
    con = sqlite3.connect(CDB_PATH, timeout=30, check_same_thread=False)
    con.execute("PRAGMA synchronous=NORMAL")
    return con


def files_ddl(table):
    return f"""CREATE TABLE IF NOT EXISTS {table}(
            path TEXT PRIMARY KEY, name TEXT, nname TEXT, npath TEXT, ext TEXT, is_dir INTEGER,
            size INTEGER, mtime REAL, gen INTEGER, orig TEXT, deleted INTEGER DEFAULT 0, sys INTEGER DEFAULT 0)"""


def create_indexes(con):
    # konum aramalari icin hizli on ek dizinleri + tur/tarih/boyut
    con.execute("CREATE INDEX IF NOT EXISTS ix_path_nc ON files(path COLLATE NOCASE)")
    con.execute("CREATE INDEX IF NOT EXISTS ix_orig_nc ON files(orig COLLATE NOCASE)")
    con.execute("CREATE INDEX IF NOT EXISTS ix_ext ON files(ext)")
    con.execute("CREATE INDEX IF NOT EXISTS ix_mtime ON files(mtime)")
    con.execute("CREATE INDEX IF NOT EXISTS ix_size ON files(size)")
    con.execute("CREATE INDEX IF NOT EXISTS ix_del ON files(deleted)")


def _db_init():
    con = sqlite3.connect(DB_PATH, timeout=30)
    try:
        con.execute("PRAGMA journal_mode=WAL")
        con.execute("CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT)")
        r = con.execute("SELECT v FROM meta WHERE k='schema'").fetchone()
        if not r or r[0] != SCHEMA:
            con.execute("DROP TABLE IF EXISTS files")
            con.execute("DELETE FROM meta WHERE k <> 'x'")
            con.execute("INSERT INTO meta VALUES('schema', ?)", (SCHEMA,))
        con.execute(files_ddl("files"))
        con.execute("CREATE TABLE IF NOT EXISTS marks(path TEXT PRIMARY KEY, star INTEGER DEFAULT 0, "
                    "tags TEXT DEFAULT '', t REAL)")
        con.execute("CREATE TABLE IF NOT EXISTS gone(path TEXT PRIMARY KEY, name TEXT, nname TEXT, ext TEXT, "
                    "size INTEGER, mtime REAL, t REAL)")
        con.execute("CREATE TABLE IF NOT EXISTS runs(path TEXT PRIMARY KEY, n INTEGER, t REAL)")
        con.execute("CREATE TABLE IF NOT EXISTS notes(path TEXT PRIMARY KEY, note TEXT, nnote TEXT, t REAL)")
        con.execute("CREATE TABLE IF NOT EXISTS events(path TEXT, t REAL, kind TEXT, info TEXT, src TEXT)")
        con.execute("CREATE INDEX IF NOT EXISTS ix_ev_path ON events(path, t)")
        con.execute("CREATE INDEX IF NOT EXISTS ix_ev_t ON events(t)")
        con.execute("CREATE TABLE IF NOT EXISTS daynotes(day TEXT PRIMARY KEY, note TEXT)")
        con.execute("CREATE TABLE IF NOT EXISTS reminders(path TEXT PRIMARY KEY, due REAL, text TEXT, t REAL)")
        try:
            con.execute("ALTER TABLE reminders ADD COLUMN rep TEXT")
        except sqlite3.OperationalError:
            pass  # zaten var
        create_indexes(con)
        con.commit()
    finally:
        con.close()


def db_connect():
    con = sqlite3.connect(DB_PATH, timeout=30, check_same_thread=False)
    con.execute("PRAGMA synchronous=NORMAL")
    return con


def meta_get(con, k, default=None):
    r = con.execute("SELECT v FROM meta WHERE k=?", (k,)).fetchone()
    return r[0] if r else default


def meta_set(con, k, v):
    con.execute("INSERT OR REPLACE INTO meta(k,v) VALUES(?,?)", (k, str(v)))


def parse_recycle_info(ipath):
    """$I dosyasindan (asil yol, boyut, silinme zamani) okur."""
    with open(ipath, "rb") as f:
        data = f.read(4096)
    ver, size, ft = struct.unpack_from("<qqq", data, 0)
    if ver == 2:
        n = struct.unpack_from("<i", data, 24)[0]
        orig = data[28:28 + n * 2].decode("utf-16-le", "ignore")
    else:
        orig = data[24:24 + 520].decode("utf-16-le", "ignore")
    orig = orig.split("\x00", 1)[0]
    ts = ft / 10_000_000 - 11644473600 if ft > 0 else 0
    return orig, size, ts


class Indexer(threading.Thread):
    """Diskleri tarar, dosya bilgilerini SQLite'a yazar."""

    def __init__(self, roots, q, net=()):
        super().__init__(daemon=True)
        self.roots, self.q, self.net = roots, q, list(net)
        self.offline = []

    def run(self):
        try:
            self._run()
        except sqlite3.DatabaseError as e:
            if "malformed" in str(e) or "not a database" in str(e):
                _db_remove()
                db_init()
                try:
                    self._run()
                    return
                except Exception as e2:
                    e = e2
            self.q.put(("index_error", str(e)))
        except Exception as e:  # tarama hatasi arayuzu dusurmesin
            self.q.put(("index_error", str(e)))

    def _run(self):
        # Yeni liste ayri bir tabloda (dizinsiz, hizli) hazirlanir; bitince eskisiyle tek seferde
        # degistirilir. Bu sirada aramalar eski listeyle aninda calismaya devam eder.
        con = db_connect()
        gen = int(meta_get(con, "gen", "0")) + 1
        con.execute("DROP TABLE IF EXISTS files_new")
        con.execute(files_ddl("files_new"))
        con.commit()
        count, batch, t0, last_ui = 0, [], time.time(), 0
        sql = "INSERT OR REPLACE INTO files_new (path,name,nname,npath,ext,is_dir,size,mtime,gen,orig,deleted,sys) VALUES(?,?,?,?,?,?,?,?,?,?,?,?)"

        def flush():
            con.executemany(sql, batch)
            con.commit()
            batch.clear()

        skip = SKIP_PATHS | excluded_paths()
        # Ulasilamayan ag klasorleri (VPN kapali, ofis disi): taranmaz, eski kayitlari aynen korunur
        self.offline = [r_ for r_ in self.net if not os.path.isdir(r_)]
        off = {os.path.normcase(x) for x in self.offline}
        stack = [r_ for r_ in self.roots if os.path.normcase(r_) not in off]
        while stack:
            d = stack.pop()
            try:
                it = os.scandir(d)
            except OSError:
                continue
            nd = norm(d)
            if not nd.endswith("\\"):
                nd += "\\"
            dsys = is_sys(nd)  # klasor sistemdeyse icindekiler de oyle
            with it:
                for e in it:
                    try:
                        nn = norm(e.name)
                        npth = nd + nn
                        if e.is_dir(follow_symlinks=False):
                            if e.name.lower() in SKIP_DIR_NAMES or os.path.normcase(e.path) in skip:
                                continue
                            if e.is_junction():
                                continue
                            stack.append(e.path)
                            st = e.stat(follow_symlinks=False)
                            batch.append((e.path, e.name, nn, npth, "", 1, -1, st.st_mtime, gen, None, 0,
                                          dsys or is_sys(npth)))
                        else:
                            if e.name.lower() in SKIP_FILE_NAMES:
                                continue
                            st = e.stat(follow_symlinks=False)
                            ext = os.path.splitext(e.name)[1][1:].lower()
                            batch.append((e.path, e.name, nn, npth, ext, 0, st.st_size, st.st_mtime, gen, None, 0,
                                          dsys or is_sys(npth)))
                    except OSError:
                        continue
                    count += 1
            if len(batch) >= 5000:
                flush()
            now = time.time()
            if now - last_ui > 0.25:
                last_ui = now
                self.q.put(("progress", count))

        # Ulasilamayan ag klasorlerinin son bilinen listesi yeni listeye aynen tasinir
        for r_ in self.offline:
            try:
                con.execute("INSERT OR IGNORE INTO files_new SELECT * FROM files WHERE path COLLATE NOCASE >= ? "
                            "AND path COLLATE NOCASE < ?", (r_.rstrip("\\") + "\\", r_.rstrip("\\") + "]"))
            except sqlite3.Error:
                pass
        self.q.put(("net_offline", list(self.offline)))
        # Geri Donusum Kutusu
        for root in self.roots:
            if root.startswith("\\\\"):
                continue  # ag klasorlerinin cop kutusu yok
            rb = os.path.join(root, "$Recycle.Bin")
            try:
                sids = [s.path for s in os.scandir(rb) if s.is_dir()]
            except OSError:
                continue
            for sid in sids:
                try:
                    entries = list(os.scandir(sid))
                except OSError:
                    continue
                for e in entries:
                    if not e.name.startswith("$I"):
                        continue
                    rpath = os.path.join(sid, "$R" + e.name[2:])
                    try:
                        if not os.path.exists(rpath):
                            continue
                        orig, size, ts = parse_recycle_info(e.path)
                        if not orig:
                            continue
                        name = os.path.basename(orig.rstrip("\\")) or orig
                        is_dir = os.path.isdir(rpath)
                        ext = "" if is_dir else os.path.splitext(name)[1][1:].lower()
                        batch.append((rpath, name, norm(name), norm(orig), ext, int(is_dir),
                                      -1 if is_dir else size, ts, gen, orig, 1, is_sys(norm(orig))))
                        count += 1
                    except (OSError, struct.error):
                        continue
        flush()
        try:
            self._track_gone(con)
        except sqlite3.Error:
            pass
        con.isolation_level = None
        con.execute("BEGIN IMMEDIATE")
        try:
            con.execute("DROP TABLE files")
            con.execute("ALTER TABLE files_new RENAME TO files")
            create_indexes(con)
            meta_set(con, "gen", gen)
            meta_set(con, "last_index", time.time())
            con.execute("COMMIT")
        except Exception:
            con.execute("ROLLBACK")
            raise
        try:
            self._follow_marks(con)
        except sqlite3.Error:
            pass
        con.close()
        self.q.put(("done", count, time.time() - t0))

    JUNK_EXT = {"tmp", "crdownload", "part", "partial", "download", "lock", "temp", "bak", "log", "etl", "ini", "db",
                "lnk", "dat"}

    def _track_gone(self, con):
        """Onceki taramada olup artik bulunmayan (ve cop kutusunda da olmayan) kullanici dosyalari."""
        con.execute("CREATE TABLE IF NOT EXISTS gone(path TEXT PRIMARY KEY, name TEXT, nname TEXT, ext TEXT, "
                    "size INTEGER, mtime REAL, t REAL)")
        if not con.execute("SELECT 1 FROM files LIMIT 1").fetchone():
            return
        roots = tuple(os.path.normcase(r_.rstrip("\\")) + "\\" for r_ in self.roots)
        rows = con.execute("SELECT f.path, f.name, f.nname, f.ext, f.size, f.mtime FROM files f WHERE f.deleted=0 "
                           "AND f.is_dir=0 AND f.sys=0 AND NOT EXISTS (SELECT 1 FROM files_new n WHERE n.path=f.path)"
                           ).fetchall()
        binned = {(o or "").lower() for (o,) in con.execute("SELECT orig FROM files_new WHERE deleted=1")}
        now = time.time()
        keep = [r for r in rows if os.path.normcase(r[0]).startswith(roots) and r[0].lower() not in binned
                and (r[3] or "") not in self.JUNK_EXT and not r[1].startswith(("~$", "~", "."))]
        if len(keep) > 20000:  # toplu degisiklik (or. bir disk yeniden duzenlendi): sadece en yenileri
            keep.sort(key=lambda r: -(r[5] or 0))
            keep = keep[:5000]
        con.executemany("INSERT OR REPLACE INTO gone(path,name,nname,ext,size,mtime,t) VALUES(?,?,?,?,?,?,?)",
                        [r + (now,) for r in keep])
        con.execute("DELETE FROM gone WHERE path IN (SELECT path FROM files_new)")  # geri gelenler
        con.execute("DELETE FROM gone WHERE t < ?", (now - 180 * 86400,))
        con.commit()

    @staticmethod
    def _follow_marks(con):
        """Yildizli/etiketli dosya tasinmis ya da adi degismisse isareti yeni yerine aktar."""
        lost = con.execute("SELECT m.path, g.nname, g.size, g.mtime, g.ext FROM marks m JOIN gone g ON g.path=m.path "
                           "WHERE NOT EXISTS (SELECT 1 FROM files f WHERE f.path=m.path)").fetchall()
        for path, nname, size, mtime, ext in lost:
            if not size:
                continue
            c = con.execute("SELECT path, nname, mtime FROM files WHERE size=? AND ext=? AND deleted=0 AND is_dir=0 "
                            "LIMIT 50", (size, ext)).fetchall()
            hit = [x for x in c if x[1] == nname] or [x for x in c if abs((x[2] or 0) - (mtime or 0)) < 2]
            if len(hit) == 1 and not con.execute("SELECT 1 FROM marks WHERE path=?", (hit[0][0],)).fetchone():
                con.execute("UPDATE marks SET path=? WHERE path=?", (hit[0][0], path))
        con.commit()


# ---------------------------------------------------------------- icerik okuma
TEXT_EXT = {"txt", "md", "log", "ini", "json", "xml", "html", "htm", "csv", "tsv", "rtf", "py", "js",
            "sql", "bat", "cmd", "cfg", "eml", "yaml", "yml", "ps1", "css"}
CONTENT_EXT = TEXT_EXT | {"docx", "docm", "dotx", "xlsx", "xlsm", "pptx", "pptm", "odt", "ods", "odp",
                          "pdf", "doc", "xls", "ppt"}
OCR_IMG = {"jpg", "jpeg", "png", "bmp", "tif", "tiff"}
SEARCH_EXT = CONTENT_EXT | OCR_IMG
MAX_CONTENT_BYTES = 60 * 1024 * 1024
_tag_re = re.compile(rb"<[^>]+>")
_para_re = re.compile(rb"</(w:p|a:p|text:p|row)>")


def _zip_text(path, prefixes):
    parts = []
    with zipfile.ZipFile(path) as z:
        names = sorted(z.namelist(), key=lambda n: (len(n), n))
        for n in names:
            if any(n.startswith(p) for p in prefixes) and n.endswith(".xml"):
                raw = _para_re.sub(b"\n", z.read(n))
                parts.append(_tag_re.sub(b" ", raw))
    txt = html.unescape(b"\n".join(parts).decode("utf-8", "ignore"))
    return re.sub(r"[ \t]+", " ", txt)


def _pdf_text(path):
    try:
        import pypdf
        r = pypdf.PdfReader(path)
        out, t0 = [], time.time()
        for pg in r.pages[:150]:
            out.append(pg.extract_text() or "")
            if time.time() - t0 > 6:  # cok buyuk PDF'lerde ilk sayfalar yeterli
                break
        return "\n".join(out)
    except ImportError:
        pass
    with open(path, "rb") as f:
        data = f.read(MAX_CONTENT_BYTES)
    out = []
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", data, re.S):
        try:
            c = zlib.decompress(m.group(1))
        except zlib.error:
            continue
        out += [s.decode("latin-1", "ignore") for s in re.findall(rb"\(((?:\\.|[^\\)])*)\)", c)]
    return " ".join(out)


_word_re = re.compile(r"[0-9A-Za-zÇĞİÖŞÜçğıöşüÂâÎîÛû.,;:!?()%/@'\"\- ]{4,}")


def _binary_text(path):
    """Eski .doc/.xls/.ppt: icindeki okunabilir metin parcalarini toplar."""
    with open(path, "rb") as f:
        data = f.read(MAX_CONTENT_BYTES)
    parts = _word_re.findall(data.decode("utf-16-le", "ignore")) + _word_re.findall(data.decode("cp1254", "ignore"))
    return "\n".join(p.strip() for p in parts if len(p.strip()) >= 4)


def file_text(path, ext):
    try:
        if os.path.getsize(path) > MAX_CONTENT_BYTES:
            return ""
        if ext in TEXT_EXT:
            with open(path, "rb") as f:
                raw = f.read()
            if raw[:2] in (b"\xff\xfe", b"\xfe\xff"):
                return raw.decode("utf-16", "ignore")
            for enc in ("utf-8", "cp1254"):
                try:
                    t = raw.decode(enc)
                    break
                except UnicodeDecodeError:
                    continue
            else:
                t = raw.decode("latin-1", "ignore")
            if ext in ("html", "htm", "xml"):
                t = html.unescape(re.sub(r"<[^>]+>", " ", t))
            return t
        if ext in ("docx", "docm", "dotx"):
            return _zip_text(path, ["word/document", "word/header", "word/footer"])
        if ext in ("xlsx", "xlsm"):
            return _zip_text(path, ["xl/sharedStrings", "xl/worksheets/"])
        if ext in ("pptx", "pptm"):
            return _zip_text(path, ["ppt/slides/", "ppt/notesSlides/"])
        if ext in ("odt", "ods", "odp"):
            return _zip_text(path, ["content"])
        if ext == "pdf":
            return _pdf_text(path)
        if ext in ("doc", "xls", "ppt"):
            return _binary_text(path)
    except Exception:
        return ""
    return ""


# ---------------------------------------------------------------- resim onizleme
NATIVE_IMG = {"png", "gif"}
GDI_IMG = {"jpg", "jpeg", "bmp", "tif", "tiff", "ico"}
_THUMB_PS = r"""
param($src, $dst, $max)
Add-Type -AssemblyName System.Drawing
$i = [System.Drawing.Image]::FromFile($src)
try {
  foreach ($p in $i.PropertyItems) { if ($p.Id -eq 0x0112) {
    switch ($p.Value[0]) { 3 { $i.RotateFlip('Rotate180FlipNone') } 6 { $i.RotateFlip('Rotate90FlipNone') } 8 { $i.RotateFlip('Rotate270FlipNone') } } } }
} catch {}
$r = [Math]::Min(1.0, [Math]::Min($max / $i.Width, $max / $i.Height))
$w = [int][Math]::Max(1, $i.Width * $r); $h = [int][Math]::Max(1, $i.Height * $r)
$b = New-Object System.Drawing.Bitmap $w, $h
$g = [System.Drawing.Graphics]::FromImage($b)
$g.InterpolationMode = 'HighQualityBicubic'
$g.DrawImage($i, 0, 0, $w, $h)
$b.Save($dst, [System.Drawing.Imaging.ImageFormat]::Png)
"""


_OCR_PS = r'''[Console]::InputEncoding = [Text.Encoding]::UTF8
[Console]::OutputEncoding = New-Object Text.UTF8Encoding $false
$ErrorActionPreference = 'Stop'
Add-Type -AssemblyName System.Runtime.WindowsRuntime
$null = [Windows.Storage.StorageFile, Windows.Storage, ContentType = WindowsRuntime]
$null = [Windows.Media.Ocr.OcrEngine, Windows.Foundation, ContentType = WindowsRuntime]
$null = [Windows.Graphics.Imaging.BitmapDecoder, Windows.Graphics, ContentType = WindowsRuntime]
$null = [Windows.Data.Pdf.PdfDocument, Windows.Data.Pdf, ContentType = WindowsRuntime]
$null = [Windows.Storage.Streams.InMemoryRandomAccessStream, Windows.Storage.Streams, ContentType = WindowsRuntime]

$ext = [System.WindowsRuntimeSystemExtensions].GetMethods()
$asTaskOp = ($ext | Where-Object { $_.Name -eq 'AsTask' -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq 'IAsyncOperation`1' })[0]
$asTaskAct = ($ext | Where-Object { $_.Name -eq 'AsTask' -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq 'IAsyncAction' })[0]
function Await($op, $type) {
    $t = $asTaskOp.MakeGenericMethod($type).Invoke($null, @($op))
    if (-not $t.Wait(60000)) { throw 'timeout' }
    $t.Result
}
function AwaitAction($op) {
    $t = $asTaskAct.Invoke($null, @($op))
    if (-not $t.Wait(60000)) { throw 'timeout' }
}

$engine = [Windows.Media.Ocr.OcrEngine]::TryCreateFromUserProfileLanguages()
$MAXDIM = 3000

function OcrStream($stream) {
    $d = Await ([Windows.Graphics.Imaging.BitmapDecoder]::CreateAsync($stream)) ([Windows.Graphics.Imaging.BitmapDecoder])
    $w = $d.OrientedPixelWidth; $h = $d.OrientedPixelHeight
    $r = [Math]::Min(1.0, $MAXDIM / [Math]::Max($w, $h))
    $tr = New-Object Windows.Graphics.Imaging.BitmapTransform
    $tr.ScaledWidth = [uint32][Math]::Max(1, $d.PixelWidth * $r)
    $tr.ScaledHeight = [uint32][Math]::Max(1, $d.PixelHeight * $r)
    $bmp = Await ($d.GetSoftwareBitmapAsync([Windows.Graphics.Imaging.BitmapPixelFormat]::Bgra8,
            [Windows.Graphics.Imaging.BitmapAlphaMode]::Premultiplied, $tr,
            [Windows.Graphics.Imaging.ExifOrientationMode]::RespectExifOrientation,
            [Windows.Graphics.Imaging.ColorManagementMode]::DoNotColorManage)) ([Windows.Graphics.Imaging.SoftwareBitmap])
    $res = Await ($engine.RecognizeAsync($bmp)) ([Windows.Media.Ocr.OcrResult])
    ($res.Lines | ForEach-Object { $_.Text }) -join "`n"
}

function OcrFile($path) {
    $f = Await ([Windows.Storage.StorageFile]::GetFileFromPathAsync($path)) ([Windows.Storage.StorageFile])
    if ($path.ToLower().EndsWith('.pdf')) {
        $pdf = Await ([Windows.Data.Pdf.PdfDocument]::LoadFromFileAsync($f)) ([Windows.Data.Pdf.PdfDocument])
        $out = @()
        $n = [Math]::Min($pdf.PageCount, 10)
        for ($i = 0; $i -lt $n; $i++) {
            $pg = $pdf.GetPage($i)
            $ms = New-Object Windows.Storage.Streams.InMemoryRandomAccessStream
            $o = New-Object Windows.Data.Pdf.PdfPageRenderOptions
            $o.DestinationWidth = 2000
            AwaitAction ($pg.RenderToStreamAsync($ms, $o))
            $out += OcrStream $ms
            $ms.Dispose(); $pg.Dispose()
        }
        return ($out -join "`n")
    }
    $s = Await ($f.OpenAsync([Windows.Storage.FileAccessMode]::Read)) ([Windows.Storage.Streams.IRandomAccessStream])
    try { return OcrStream $s } finally { $s.Dispose() }
}

if (-not $engine) { [Console]::Out.WriteLine('{"error":"no-engine"}'); exit 1 }
[Console]::Out.WriteLine('{"ready":true}')
while ($true) {
    $line = [Console]::In.ReadLine()
    if ($null -eq $line) { break }
    try { $txt = OcrFile $line; $obj = @{ p = $line; t = $txt } }
    catch { $obj = @{ p = $line; t = ''; e = $_.Exception.Message } }
    [Console]::Out.WriteLine(($obj | ConvertTo-Json -Compress))
    [Console]::Out.Flush()
}
'''


def write_script(name, body):
    os.makedirs(APP_DIR, exist_ok=True)
    path = os.path.join(APP_DIR, name)
    try:
        with open(path, encoding="utf-8-sig") as f:
            if f.read() == body:
                return path
    except OSError:
        pass
    with open(path, "w", encoding="utf-8-sig") as f:
        f.write(body)
    return path


class OcrWorker:
    """Windows'un yerlesik yazi tanimasini (OCR) kullanan kalici PowerShell sureci."""

    def __init__(self):
        self.proc = None
        self.failed = False

    def _start(self):
        script = write_script("ocr.ps1", _OCR_PS)
        self.proc = subprocess.Popen(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                     encoding="utf-8", creationflags=NO_WINDOW | 0x00004000)  # dusuk oncelik
        disable_power_throttling(self.proc._handle)
        first = self.proc.stdout.readline()
        if '"ready"' not in first:
            self.close()
            self.failed = True

    def ocr(self, path):
        if self.failed:
            return ""
        import json
        for _ in range(2):
            try:
                if not self.proc or self.proc.poll() is not None:
                    self._start()
                    if self.failed:
                        return ""
                self.proc.stdin.write(path.replace("\n", " ") + "\n")
                self.proc.stdin.flush()
                line = self.proc.stdout.readline()
                if not line:
                    raise OSError("ocr kapandi")
                return json.loads(line).get("t") or ""
            except (OSError, ValueError):
                self.close()
        return ""

    def close(self):
        if self.proc:
            try:
                self.proc.kill()
            except OSError:
                pass
            self.proc = None


IMG_MIN_OCR = 30 * 1024
CONTENT_LIMIT = 2_000_000
# Programlarin kendi veri/ayar dosyalari (binlercesi bir arada durur, icinde aranmaz)
TECH_EXT = {"xml", "json", "ini", "cfg", "js", "css", "py", "ps1", "yaml", "yml", "log", "bat", "cmd", "sql",
            "htm", "html"}
DEV_PARTS = ("\\node_modules\\", "\\.git\\", "\\.gradle\\", "\\build\\", "\\site-packages\\", "\\venv\\",
             "\\.venv\\", "\\__pycache__\\", "\\obj\\", "\\bin\\", "\\androidstudioprojects\\", "\\.idea\\")
USER_DOC_EXT = {"docx", "docm", "dotx", "doc", "xlsx", "xlsm", "xls", "pptx", "pptm", "ppt", "odt", "ods", "odp",
                "txt", "md", "rtf", "csv", "tsv", "eml"}


def content_rank(ext):
    return 0 if ext in USER_DOC_EXT else 1 if ext == "pdf" else 2 if ext in OCR_IMG else 3


def skip_program_data(rows):
    """Program klasorlerindeki toplu XML/JSON/HTML... dosyalarini icerik okumadan cikarir.
    Kural: bir klasorde (alt klasorleriyle) 300'den fazla bu tur dosya varsa ve okunacaklarin
    %90'indan fazlasi bunlarsa o klasor programa aittir. Masaustu/Belgeler gibi ana klasorler
    ve diskin koku kendi basina sayilmaz. Dosya adiyla aramada bunlar yine bulunur."""
    protected = {os.path.normcase(HOME), os.path.normcase(os.path.dirname(HOME))}
    try:
        protected |= {os.path.normcase(e.path) for e in os.scandir(HOME) if e.is_dir()}
    except OSError:
        pass
    tech, allc = {}, {}
    for path, ext, _s, _m in rows:
        d = os.path.normcase(os.path.dirname(path))
        is_t = ext in TECH_EXT
        while True:
            parent = os.path.dirname(d)
            if parent == d:
                break  # disk koku
            if d not in protected:
                allc[d] = allc.get(d, 0) + 1
                if is_t:
                    tech[d] = tech.get(d, 0) + 1
            d = parent
    bulk = {d for d, n in tech.items() if n >= 300 and n >= 0.9 * allc[d]}
    out = []
    for r in rows:
        if r[1] in TECH_EXT:
            low = os.path.normcase(r[0])
            if any(p in low for p in DEV_PARTS):
                continue
            d, hit = os.path.dirname(low), False
            while not hit:
                if d in bulk:
                    hit = True
                parent = os.path.dirname(d)
                if parent == d:
                    break
                d = parent
            if hit:
                continue
        out.append(r)
    return out


def _extract_job(job):
    path, ext = job
    try:
        return file_text(path, ext)[:CONTENT_LIMIT]
    except Exception:
        return ""


def _worker_init():
    disable_power_throttling()


def parallel_texts(jobs):
    """Belgelerin metnini birkac yardimci surecte ayni anda okur; sonuclari ayni sirayla verir."""
    n = max(1, min(6, (os.cpu_count() or 2) // 2))
    if n == 1 or len(jobs) < 20:
        for j in jobs:
            yield _extract_job(j)
        return
    try:
        from concurrent.futures import ProcessPoolExecutor
        ex = ProcessPoolExecutor(n, initializer=_worker_init)
    except Exception:
        for j in jobs:
            yield _extract_job(j)
        return
    from collections import deque
    try:
        # Kayan pencere: her an n*6 is yolda; yavas bir PDF digerlerini bekletmez, sira korunur.
        it, win = iter(jobs), deque()

        def send(j):
            try:
                win.append(ex.submit(_extract_job, j))
            except Exception:  # yardimci surecler coktuyse burada oku
                win.append(_extract_job(j))

        for j in it:
            send(j)
            if len(win) >= n * 6:
                break
        while win:
            f = win.popleft()
            if isinstance(f, str):
                t = f
            else:
                try:
                    t = f.result(timeout=120)
                except Exception:
                    t = ""
            j = next(it, None)
            if j is not None:
                send(j)
            yield t
    finally:
        ex.shutdown(wait=False, cancel_futures=True)


class ContentIndexer(threading.Thread):
    """Belgelerin metnini (ve resimlerdeki/taranmis PDF'lerdeki yaziyi) onceden okuyup saklar."""

    def __init__(self, q):
        super().__init__(daemon=True)
        self.q = q
        self.stop_flag = False

    def run(self):
        ocr = self.ocr = OcrWorker()
        try:
            self._run(ocr)
        except Exception as e:
            self.q.put(("cidx_error", str(e)))
        finally:
            ocr.close()

    def _run(self, ocr):
        con = db_connect()
        exts = sorted(SEARCH_EXT)
        where = [f"ext IN ({','.join('?' * len(exts))})", "is_dir=0", "size > 0", "size <= ?"]
        args = exts + [MAX_CONTENT_BYTES]
        where.append("sys=0")  # cop kutusundakiler asil konumlarina gore isaretli
        rows = con.execute(f"SELECT path, ext, size, mtime FROM files WHERE {' AND '.join(where)} "
                           "ORDER BY mtime DESC", args).fetchall()
        con.close()
        rows = skip_program_data(rows)
        cc = cdb_connect()
        have = {r[0]: (r[1], r[2]) for r in cc.execute("SELECT cpath, cmtime, csize FROM content")}
        todo = [r for r in rows if have.get(r[0]) != (r[3], r[2])]
        todo = [r for r in todo if not (r[1] in OCR_IMG and r[2] < IMG_MIN_OCR)]
        ocr_on = load_settings().get("ocr_on", True)  # ayarlardan kapatilabilir (resim yazisi okunmaz)
        if not ocr_on:
            todo = [r for r in todo if r[1] not in OCR_IMG]
        # Once kisa surede biten kullanici belgeleri (Word, Excel, metin), sonra PDF, en son resimler;
        # boylece aramada en cok lazim olanlar ilk dakikada hazir olur.
        todo.sort(key=lambda r: (content_rank(r[1]), -(r[3] or 0)))
        total, done, t_last = len(todo), 0, 0
        self.q.put(("cidx", 0, total))
        pending = 0

        def save(path, mtime, size, kind, text):
            nonlocal done, t_last, pending
            text = text[:CONTENT_LIMIT]
            cc.execute("INSERT OR REPLACE INTO content VALUES(?,?,?,?,?,?)",
                       (path, mtime, size, kind, text, norm(text)))
            done += 1
            pending += 1
            now = time.time()
            if pending >= 200 or now - t_last > 1:
                cc.commit()
                pending = 0
            if now - t_last > 0.5:
                t_last = now
                self.q.put(("cidx", done, total))

        # 1) Metni dogrudan okunabilenler: birkac cekirdekte ayni anda
        text_jobs = [r for r in todo if r[1] not in OCR_IMG]
        ocr_jobs = [r for r in todo if r[1] in OCR_IMG]
        if text_jobs and not self.stop_flag:
            for (path, ext, size, mtime), text in zip(text_jobs, parallel_texts([(r[0], r[1]) for r in text_jobs])):
                if self.stop_flag:
                    break
                if ext == "pdf" and len(text.strip()) < 40 and ocr_on:
                    ocr_jobs.append((path, ext, size, mtime))  # taranmis PDF: yazi tanimaya
                    continue
                save(path, mtime, size, "text", text)
        # 2) Yazi tanima (resimler, taranmis PDF'ler): tek tek
        for path, ext, size, mtime in ocr_jobs:
            if self.stop_flag:
                break
            save(path, mtime, size, "ocr", ocr.ocr(path))
        cc.commit()
        if not self.stop_flag:
            # artik var olmayan dosyalarin kayitlarini temizle
            alive = {r[0] for r in rows}
            gone = [(p,) for p in have if p not in alive]
            cc.executemany("DELETE FROM content WHERE cpath=?", gone)
            cc.commit()
        n = cc.execute("SELECT COUNT(*) FROM content WHERE length(ntext) > 0").fetchone()[0]
        try:  # silinen kayitlardan kalan bos alan cok buyuduyse dosyayi kucult (bir kez, birkac saniye)
            free = cc.execute("PRAGMA freelist_count").fetchone()[0] * cc.execute("PRAGMA page_size").fetchone()[0]
            total = cc.execute("PRAGMA page_count").fetchone()[0] * cc.execute("PRAGMA page_size").fetchone()[0]
            if not self.stop_flag and free > 200 * 1024 * 1024 and free > 0.4 * total:
                cc.isolation_level = None
                cc.execute("VACUUM")
        except sqlite3.Error:
            pass
        cc.close()
        self.q.put(("cidx_done", n))


def cached_text(path, mtime, size):
    """Onbellekte guncel metin varsa dondurur (yoksa None)."""
    try:
        cc = cdb_connect()
        r = cc.execute("SELECT ctext, kind FROM content WHERE cpath=? AND cmtime=? AND csize=?",
                       (path, mtime, size)).fetchone()
        cc.close()
        return r
    except sqlite3.Error:
        return None


def recent_opened(limit=400):
    """Windows'un 'son kullanilanlar' listesi + Office son acilan dosyalar -> {yol: acilma zamani}."""
    out = {}
    ps = r'''[Console]::OutputEncoding = New-Object Text.UTF8Encoding $false
$sh = New-Object -ComObject WScript.Shell
Get-ChildItem "$env:APPDATA\Microsoft\Windows\Recent" -Filter *.lnk -ErrorAction SilentlyContinue |
  Sort-Object LastWriteTime -Descending | Select-Object -First LIMIT | ForEach-Object {
    try { $t = $sh.CreateShortcut($_.FullName).TargetPath
          if ($t) { [Console]::Out.WriteLine($_.LastWriteTime.ToFileTimeUtc().ToString() + "`t" + $t) } } catch {} }
'''.replace("LIMIT", str(limit))
    script = write_script("son_acilanlar.ps1", ps)
    try:
        r = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script],
                           capture_output=True, encoding="utf-8", creationflags=NO_WINDOW, timeout=60)
        for line in r.stdout.splitlines():
            ft, _, path = line.partition("\t")
            if path and ft.isdigit():
                ts = int(ft) / 10_000_000 - 11644473600
                out[path] = max(ts, out.get(path, 0))
    except (OSError, subprocess.SubprocessError):
        pass
    try:
        import winreg
        base = r"Software\Microsoft\Office"
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, base) as k:
            vers = [winreg.EnumKey(k, i) for i in range(winreg.QueryInfoKey(k)[0])]
        for ver in vers:
            for app in ("Word", "Excel", "PowerPoint"):
                for sub in _office_mru_keys(winreg, f"{base}\\{ver}\\{app}"):
                    try:
                        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, sub) as mk:
                            for i in range(winreg.QueryInfoKey(mk)[1]):
                                name, val, _ = winreg.EnumValue(mk, i)
                                m = re.search(r"\[T([0-9A-Fa-f]+)\].*\*(.+)$", str(val))
                                if m:
                                    ts = int(m.group(1), 16) / 10_000_000 - 11644473600
                                    out[m.group(2)] = max(ts, out.get(m.group(2), 0))
                    except OSError:
                        continue
    except OSError:
        pass
    return out


def _office_mru_keys(winreg, appkey):
    keys = [appkey + "\\File MRU"]
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, appkey + "\\User MRU") as k:
            for i in range(winreg.QueryInfoKey(k)[0]):
                keys.append(f"{appkey}\\User MRU\\{winreg.EnumKey(k, i)}\\File MRU")
    except OSError:
        pass
    return keys


def make_thumb(path, mtime, maxpx):
    """Resmi kucultup PNG olarak onbellege yazar, yolunu dondurur."""
    os.makedirs(THUMB_DIR, exist_ok=True)
    key = hashlib.md5(f"{path}|{mtime}|{maxpx}".encode("utf-8")).hexdigest() + ".png"
    dst = os.path.join(THUMB_DIR, key)
    if os.path.exists(dst):
        return dst
    script = write_script("thumb.ps1", _THUMB_PS)
    subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script, path, dst, str(maxpx)],
                   creationflags=NO_WINDOW, timeout=20, capture_output=True)
    return dst if os.path.exists(dst) else None


# ---------------------------------------------------------------- arayuz


# ================================================================ yerel sunucu + modern arayuz
# Arayuz, Edge'in "uygulama penceresi" modunda acilan yerel bir sayfadir (arayuz.html).
# Sunucu yalnizca 127.0.0.1 uzerinde calisir ve her istekte gizli bir anahtar ister.
import json
import secrets
import mimetypes
import urllib.parse
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler

TOKEN = secrets.token_hex(16)
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
HTML_PATH = os.path.join(BASE_DIR, "arayuz.html")
ICO_PATH = os.path.join(BASE_DIR, "neredeydi.ico")
PORT_FILE = os.path.join(APP_DIR, "calisiyor.json")
CIDX_STATE = os.path.join(APP_DIR, "icerik_durum.json")
MB = 1024 * 1024

TYPE_KEYS = {"all": "Tümü", "dir": "Klasör", "word": "Word", "excel": "Excel", "pdf": "PDF", "ppt": "PowerPoint",
             "img": "Resim", "video": "Video", "audio": "Müzik", "text": "Metin", "zip": "Arşiv", "mail": "E-posta",
             "app": "Program"}
KIND_OF_EXT = {}
for _k, _lbl in TYPE_KEYS.items():
    _e = TYPE_MAP.get(_lbl)
    if isinstance(_e, set):
        for _x in _e:
            KIND_OF_EXT[_x] = _k
DUPE_SKIP_EXT = {"dll", "mst", "regtrans-ms", "blf", "dat", "sys", "tmp", "etl", "pak", "bin", "cab", "lnk", "db",
                 "log", "ldb", "pf", "mui", "cat", "manifest", "nls", "ttf", "otf"}
BROWSER_IMG = {"jpg", "jpeg", "png", "gif", "bmp", "webp", "ico", "svg"}
VIDEO_EXT = {"mp4", "webm", "m4v", "mov"}
AUDIO_EXT = {"mp3", "wav", "m4a", "ogg", "opus", "flac", "aac"}


def onedrive_roots():
    try:
        return [e.path for e in os.scandir(HOME) if e.is_dir() and e.name.lower().startswith("onedrive")]
    except OSError:
        return []


def location_paths(key):
    sub = {"desktop": "Desktop", "documents": "Documents", "downloads": "Downloads", "pictures": "Pictures"}
    tr = {"Desktop": "Masaüstü", "Documents": "Belgeler", "Pictures": "Resimler", "Downloads": "İndirilenler"}
    if key in sub:
        s = sub[key]
        paths = [os.path.join(HOME, s), os.path.join(HOME, tr[s])]
        for od in onedrive_roots():
            paths += [os.path.join(od, s), os.path.join(od, tr[s])]
        return paths
    if key == "onedrive":
        return onedrive_roots() or [os.path.join(HOME, "OneDrive")]
    if key == "home":
        return [HOME]
    if key and ((len(key) >= 2 and key[1] == ":") or key.startswith("\\\\")):  # surucu yolu ya da ag klasoru
        return [key]
    return None


def under_any(paths):
    """'Bu klasorlerin altinda' kosulu: dizinli on ek araligi (silinenler icin asil konum)."""
    conds, args = [], []
    for l in paths:
        lo = l.rstrip("\\") + "\\"
        hi = l.rstrip("\\") + "]"  # '\\' karakterinden hemen sonraki karakter
        conds.append("(path COLLATE NOCASE >= ? AND path COLLATE NOCASE < ?)")
        conds.append("(orig COLLATE NOCASE >= ? AND orig COLLATE NOCASE < ?)")
        args += [lo, hi, lo, hi]
    return "(" + " OR ".join(conds) + ")", args


def like_escape(s):
    return s.replace("|", "||").replace("%", "|%").replace("_", "|_")


def row_dict(r):
    path, name, ext, is_dir, size, mtime, orig, deleted = r[:8]
    full = orig if deleted else path
    return {"path": path, "name": name, "ext": ext, "dir": bool(is_dir), "size": size, "mtime": mtime,
            "orig": orig, "del": bool(deleted), "folder": os.path.dirname(full),
            "kind": "dir" if is_dir else KIND_OF_EXT.get(ext, "file")}


OP_KEYS = {"uz": "ext", "uzanti": "ext", "ext": "ext", "tur": "ext", "boyut": "size", "size": "size",
           "klasor": "path", "path": "path", "yol": "path", "konum": "path", "dizin": "path"}
_UNITS = {"b": 1, "kb": 1024, "k": 1024, "mb": MB, "m": MB, "gb": 1024 * MB, "g": 1024 * MB, "tb": 1024 ** 4}


def _parse_size(v):
    m = re.fullmatch(r"(>=|<=|>|<|=)?\s*(\d+(?:[.,]\d+)?)\s*([kmgt]?b?)", v.strip().lower())
    if not m:
        return None
    op, num, unit = m.groups()
    n = float(num.replace(",", ".")) * _UNITS.get(unit or "b", 1)
    return ("le" if op in ("<", "<=") else "ge"), int(n)


def parse_ops(text):
    """Arama ifadeleri: -haric, a|b (veya), "tam ifade", uz:pdf, boyut:>10mb, klasor:proje."""
    spec = {"all": [], "any": [], "not": [], "ext": [], "path": [], "size": [], "ops": False}
    toks = re.findall(r'-?"[^"]+"|\S+', text or "")
    pend_or = None
    for tok in toks:
        neg = tok.startswith("-") and len(tok) > 1
        body = tok[1:] if neg else tok
        if body.startswith('"') and body.endswith('"') and len(body) > 2:
            ph = norm(body[1:-1]).strip()
            if ph:
                (spec["not"] if neg else spec["all"]).append(ph)
                spec["ops"] = True
            continue
        if tok in ("|", "veya", "VEYA") and spec["all"]:
            pend_or = spec["all"].pop()
            spec["ops"] = True
            continue
        if ":" in body and len(body) > 2 and not re.match(r"^[a-zA-Z]:[\\/]", body):
            k, _, v = body.partition(":")
            kk = OP_KEYS.get(norm(k))
            if kk and v:
                spec["ops"] = True
                if kk == "ext":
                    spec["ext"] += [x.strip(". ").lower() for x in re.split(r"[,|;]", v) if x.strip(". ")]
                elif kk == "path":
                    spec["path"].append(norm(v))
                elif kk == "size":
                    parts = re.split(r"\.\.|(?<=[a-z0-9])-(?=\d)", v)
                    for i_, part in enumerate(parts):
                        sz = _parse_size(part)
                        if sz and len(parts) == 2 and i_ == 1 and not re.match(r"\s*[<>=]", part):
                            sz = ("le", sz[1])  # boyut:10mb-1gb araligi
                        if sz:
                            spec["size"].append(sz)
                continue
        if neg:
            spec["not"].append(norm(body))
            spec["ops"] = True
            continue
        if "|" in tok:
            parts = [norm(x) for x in tok.split("|") if x]
            if len(parts) > 1:
                spec["any"].append(parts)
                spec["ops"] = True
                continue
            tok = tok.replace("|", "")
        w = norm(tok)
        if pend_or is not None:
            spec["any"].append([pend_or, w])
            pend_or = None
            continue
        if w:
            spec["all"].append(w)
    if pend_or is not None:
        spec["all"].append(pend_or)
    return spec


def spec_needles(spec):
    out = [w for w in spec["all"] if "*" not in w and "?" not in w]
    for g in spec["any"]:
        out += g
    return out


def build_query(p):
    """Arama parametrelerinden SQL olusturur. (sql, args, needles) dondurur."""
    text = (p.get("q") or "").strip()
    spec = parse_ops(text)
    content_mode = p.get("mode") == "content" and bool(spec["all"] or spec["any"])
    where, args = [], []
    if not content_mode:
        col = "npath" if p.get("in_path") else "nname"
        for word in spec["all"]:
            if "*" in word or "?" in word:
                where.append("nname LIKE ?")
                args.append(word.replace("%", "").replace("*", "%").replace("?", "_"))
            elif " " in word:  # tam ifade: dosya adlarinda bosluk yerine _ - . de olabilir
                where.append(f"instr(replace(replace(replace({col}, '_', ' '), '-', ' '), '.', ' '), ?) > 0")
                args.append(word)
            else:
                where.append(f"instr({col}, ?) > 0")
                args.append(word)
        for grp in spec["any"]:
            where.append("(" + " OR ".join(f"instr({col}, ?) > 0" for _ in grp) + ")")
            args += grp
        for w in spec["not"]:
            where.append(f"instr({col}, ?) = 0")
            args.append(w)
    if spec["ext"]:
        where.append(f"is_dir=0 AND ext IN ({','.join('?' * len(spec['ext']))})")
        args += spec["ext"]
    for w in spec["path"]:
        where.append("instr(npath, ?) > 0")
        args.append(w)
    for op, n in spec["size"]:
        where.append("is_dir=0 AND size " + ("<= ?" if op == "le" else ">= ?"))
        args.append(n)

    tsel = TYPE_MAP.get(TYPE_KEYS.get(p.get("type") or "all", "Tümü"))
    if tsel == "__DIR__":
        where.append("is_dir=1")
    elif tsel:
        where.append(f"ext IN ({','.join('?' * len(tsel))})")
        args += sorted(tsel)

    now = datetime.now()
    day0 = datetime(now.year, now.month, now.day)
    rng = {"today": (day0, None), "yesterday": (day0 - timedelta(days=1), day0),
           "7d": (now - timedelta(days=7), None), "30d": (now - timedelta(days=30), None),
           "3m": (now - timedelta(days=92), None), "year": (datetime(now.year, 1, 1), None),
           "lastyear": (datetime(now.year - 1, 1, 1), datetime(now.year, 1, 1)),
           "old": (None, now - timedelta(days=365))}.get(p.get("date"))
    if p.get("from") or p.get("to"):
        rng = (datetime.fromtimestamp(p["from"]) if p.get("from") else None,
               datetime.fromtimestamp(p["to"]) if p.get("to") else None)
    if p.get("day"):
        try:
            d0 = datetime.strptime(p["day"], "%Y-%m-%d")
            rng = (d0, d0 + timedelta(days=1))
        except ValueError:
            pass
    if rng:
        if rng[0]:
            where.append("mtime >= ?"); args.append(rng[0].timestamp())
        if rng[1]:
            where.append("mtime < ?"); args.append(rng[1].timestamp())

    srng = {"small": (0, MB), "medium": (MB, 100 * MB), "large": (100 * MB, None),
            "huge": (1024 * MB, None)}.get(p.get("size"))
    if srng:
        where.append("is_dir=0 AND size >= ?"); args.append(srng[0])
        if srng[1]:
            where.append("size < ?"); args.append(srng[1])

    loc = p.get("loc") or "all"
    locs = location_paths(loc)
    if locs:
        c, a = under_any(locs)
        where.append(c)
        args += a
    in_bin = loc == "bin"

    order = "deleted ASC, is_dir DESC, mtime DESC"
    hide_sys = p.get("hide_sys", True)
    pre = p.get("preset")
    if pre == "recent":
        where += ["is_dir=0", "mtime >= ?"]; args.append((now - timedelta(days=7)).timestamp())
        order = "mtime DESC"
    elif pre == "downloads":
        dl = location_paths("downloads")
        c, a = under_any(dl)
        where.append(c)
        args += a
        where.append("is_dir=0")
        order = "mtime DESC"
    elif pre == "deleted":
        in_bin = True
        order = "mtime DESC"
    elif pre == "unsaved":
        hide_sys = False
        # Office'in otomatik kurtarma klasorleri (dizinli on ek araligi: hizli) + kurtarma uzantilari
        roam = os.environ.get("APPDATA") or os.path.join(HOME, "AppData", "Roaming")
        loc_ = os.environ.get("LOCALAPPDATA") or os.path.join(HOME, "AppData", "Local")
        c, a = under_any([os.path.join(roam, "Microsoft", x) for x in ("Word", "Excel", "PowerPoint")]
                         + [os.path.join(loc_, "Microsoft", "Office", "UnsavedFiles")])
        where.append(f"is_dir=0 AND name NOT LIKE '~$%' AND ({c} OR ext IN ('asd','wbk','xar'))")
        args += a
        order = "mtime DESC"
    elif pre == "big":
        where.append("is_dir=0 AND size >= ?"); args.append(50 * MB)
        order = "size DESC"
    elif pre == "starred":
        where.append("path IN (SELECT path FROM marks WHERE star=1)")
        order = "mtime DESC"
    elif pre == "day":
        where.append("is_dir=0")
        order = "mtime DESC"
    elif pre == "oldbig":
        where.append("is_dir=0 AND size >= ? AND mtime < ?")
        args += [50 * MB, (now - timedelta(days=365)).timestamp()]
        order = "size DESC"

    if p.get("tag"):
        where.append("path IN (SELECT path FROM marks WHERE instr(tags, ?) > 0)")
        args.append("|" + p["tag"] + "|")
    if in_bin:
        where.append("deleted=1")
    elif not p.get("show_del", True):
        where.append("deleted=0")
    if hide_sys:
        where.append("(sys=0 OR deleted=1)")
    if pre != "unsaved":
        where.append("name NOT LIKE '~$%'")

    if p.get("_where"):
        return where, args
    if p.get("_count") and not content_mode:
        # GROUP BY ifadesi bilerek dizinsiz: SQLite tum tabloyu tur dizininden taramak yerine
        # konum/tarih/boyut dizinini kullansin
        return (f"SELECT is_dir, ext, COUNT(*) FROM files WHERE {' AND '.join(where) or '1'} "
                f"GROUP BY ext || '', is_dir + 0", args, None)

    if content_mode:
        needles = list(spec["all"])
        where.append(f"is_dir=0 AND ext IN ({','.join('?' * len(SEARCH_EXT))})")
        args += sorted(SEARCH_EXT)
        hp = ["instr(c.ntext, ?) > 0" for _ in needles]
        hargs = list(needles)
        for grp in spec["any"]:
            hp.append("(" + " OR ".join("instr(c.ntext, ?) > 0" for _ in grp) + ")")
            hargs += grp
        for w in spec["not"]:
            hp.append("instr(c.ntext, ?) = 0")
            hargs.append(w)
        hit = " AND ".join(hp) or "1"
        needles = {"all": spec["all"], "any": spec["any"], "not": spec["not"]}
        sql = (f"SELECT path,name,ext,is_dir,size,mtime,orig,deleted, "
               f"CASE WHEN c.cpath IS NULL OR c.cmtime <> mtime OR c.csize <> size THEN NULL ELSE ({hit}) END "
               f"FROM files LEFT JOIN cx.content c ON c.cpath = path "
               f"WHERE {' AND '.join(where)} ORDER BY {order} LIMIT 300000")
        return sql, hargs + args, needles
    # En iyi eslesme en ustte: tam ad > uzantisiz tam ad > adla baslayan > kelime basi > digerleri
    qn = " ".join(spec["all"]) if not (spec["any"] or spec["not"]) else ""
    order_args = []
    if qn and not pre and "*" not in qn and "?" not in qn and not p.get("in_path"):
        rank = ("CASE WHEN nname = ? THEN 0 WHEN nname LIKE ? ESCAPE '|' THEN 1 "
                "WHEN substr(nname, 1, ?) = ? THEN 2 "
                "WHEN instr(nname, ' ' || ?) > 0 OR instr(nname, '_' || ?) > 0 OR instr(nname, '-' || ?) > 0 THEN 3 "
                "ELSE 4 END")
        order = f"deleted ASC, {rank}, COALESCE((SELECT n FROM runs r WHERE r.path = files.path), 0) DESC, is_dir DESC, mtime DESC"
        order_args = [qn, like_escape(qn) + ".%", len(qn), qn, qn, qn, qn]
    if locs or pre in ("downloads", "unsaved"):
        # konum araligi seciciyse siralama icin tum tabloyu tarih dizininden tarama
        order = order.replace("mtime DESC", "(mtime + 0) DESC")
    sql = (f"SELECT path,name,ext,is_dir,size,mtime,orig,deleted FROM files "
           f"WHERE {' AND '.join(where) or '1'} ORDER BY {order} LIMIT {MAX_RESULTS + 1}")
    return sql, args + order_args, None


def content_match(t, sp):
    return (all(n in t for n in sp["all"]) and all(any(n in t for n in g) for g in sp["any"])
            and not any(n in t for n in sp["not"]))


def has_query(p):
    return bool((p.get("q") or "").strip() or (p.get("type") or "all") != "all" or p.get("date") or p.get("size")
                or (p.get("loc") or "all") != "all" or p.get("preset") or p.get("tag") or p.get("from") or p.get("day"))


# ================================================================ akilli arama
# "gecen ay indirdigim pdf fatura" gibi konusur gibi yazilan aramalari filtrelere cevirir.
# Tamamen kurallara dayali, yerel calisir (internete/yapay zekaya gonderilmez).
SMART_TYPES = [  # (kok, tur) - kelimenin basi eslesirse
    ("pdf", "pdf"), ("word", "word"), ("docx", "word"), ("excel", "excel"), ("xlsx", "excel"), ("tablo", "excel"),
    ("powerpoint", "ppt"), ("sunum", "ppt"), ("pptx", "ppt"), ("resim", "img"), ("foto", "img"), ("gorsel", "img"),
    ("jpg", "img"), ("png", "img"), ("video", "video"), ("film", "video"), ("mp4", "video"), ("muzik", "audio"),
    ("sarki", "audio"), ("mp3", "audio"), ("zip", "zip"), ("rar", "zip"), ("arsiv", "zip"), ("klasor", "dir"),
    ("eposta", "mail"), ("e-posta", "mail"), ("mail", "mail"), ("program", "app"), ("kurulum", "app"),
    ("setup", "app"), ("txt", "text"), ("metin", "text"),
]
SMART_LOCS = [("masaust", "desktop"), ("indirilen", "downloads"), ("indirdig", "downloads"), ("indirdim", "downloads"),
              ("belgelerim", "documents"), ("belgeler", "documents"), ("onedrive", "onedrive"),
              ("silinen", "bin"), ("sildig", "bin"), ("sildim", "bin"), ("cop", "bin")]
SMART_STOP = {"dosya", "dosyasi", "dosyalar", "dosyalari", "dosyayi", "olan", "ile", "ve", "veya", "icinde", "icindeki",
              "bir", "hangi", "nerede", "neredeydi", "nereye", "benim", "tum", "butun", "tane", "adli", "isimli", "ki",
              "de", "da", "mi", "mu", "su", "o", "bu", "en", "gibi", "ait", "uzerinde", "calistigim", "duzenledigim",
              "degistirdigim", "kaydettigim", "olusturdugum", "yaptigim", "gonderdigim", "aldigim", "geldigi",
              "gelen", "attigim", "bulamiyorum", "ariyorum", "lazim", "olani", "olanlar"}
MONTHS = ["ocak", "subat", "mart", "nisan", "mayis", "haziran", "temmuz", "agustos", "eylul", "ekim", "kasim", "aralik"]


def _month_range(y, mth):
    a = datetime(y, mth, 1)
    b = datetime(y + (mth == 12), mth % 12 + 1, 1)
    return a, b


def smart_parse(text):
    """Metni kelimeler + filtrelere ayirir. Anlasilanlari 'labels' ile dondurur."""
    now = datetime.now()
    day0 = datetime(now.year, now.month, now.day)
    raw = [t for t in re.split(r"\s+", text.strip()) if t]
    toks = [re.sub(r"['’`.,!?;:()\"]", "", norm(t)) for t in raw]
    out = {"words": [], "labels": []}
    used = [False] * len(toks)

    def take(i, n=1):
        for j in range(i, min(len(toks), i + n)):
            used[j] = True

    def set_range(a, b, label):
        if "from" not in out:
            out["from"], out["to"] = a.timestamp(), (b.timestamp() if b else None)
            out["labels"].append(label)

    i = 0
    while i < len(toks):
        t = toks[i]
        nxt = toks[i + 1] if i + 1 < len(toks) else ""
        nxt2 = toks[i + 2] if i + 2 < len(toks) else ""
        # --- tarih ifadeleri
        if t == "bugun" or t.startswith("bugun"):
            set_range(day0, None, "Bugün"); take(i)
        elif t.startswith("dun"):
            set_range(day0 - timedelta(days=1), day0, "Dün"); take(i)
        elif t in ("evvelsi", "onceki", "evvelki") and nxt.startswith("gun"):
            set_range(day0 - timedelta(days=2), day0 - timedelta(days=1), "Önceki gün"); take(i, 2)
        elif t == "bu" and nxt.startswith("hafta"):
            set_range(day0 - timedelta(days=day0.weekday()), None, "Bu hafta"); take(i, 2)
        elif t == "gecen" and nxt.startswith("hafta"):
            a = day0 - timedelta(days=day0.weekday() + 7)
            set_range(a, a + timedelta(days=7), "Geçen hafta"); take(i, 2)
        elif t == "bu" and nxt.startswith("ay"):
            set_range(datetime(now.year, now.month, 1), None, "Bu ay"); take(i, 2)
        elif t == "gecen" and nxt.startswith("ay"):
            y, mth = (now.year, now.month - 1) if now.month > 1 else (now.year - 1, 12)
            a, b = _month_range(y, mth)
            set_range(a, b, "Geçen ay"); take(i, 2)
        elif t == "bu" and (nxt.startswith("yil") or nxt.startswith("sene")):
            set_range(datetime(now.year, 1, 1), None, "Bu yıl"); take(i, 2)
        elif t == "gecen" and (nxt.startswith("yil") or nxt.startswith("sene")):
            set_range(datetime(now.year - 1, 1, 1), datetime(now.year, 1, 1), "Geçen yıl"); take(i, 2)
        elif t == "son" and nxt.isdigit() and (nxt2.startswith("gun") or nxt2.startswith("hafta") or nxt2.startswith("ay")):
            n = int(nxt)
            days = n * (1 if nxt2.startswith("gun") else 7 if nxt2.startswith("hafta") else 30)
            set_range(now - timedelta(days=days), None, f"Son {n} {'gün' if nxt2.startswith('gun') else 'hafta' if nxt2.startswith('hafta') else 'ay'}")
            take(i, 3)
        elif any(t == m or (t.startswith(m) and len(t) <= len(m) + 3) for m in MONTHS) and not used[i]:
            mth = next(k for k, m in enumerate(MONTHS, 1) if t.startswith(m))
            y = now.year if mth <= now.month else now.year - 1
            n2 = 1
            if re.fullmatch(r"(19|20)\d\d\w*", nxt or "x"):
                y = int(nxt[:4]); n2 = 2
            # "mart" bir dosya adinin parcasi da olabilir: yalnizca baska bir ipucu varsa ya da tek basinaysa tarih say
            a, b = _month_range(y, mth)
            set_range(a, b, f"{MONTHS[mth-1].capitalize()} {y}".replace("Subat", "Şubat").replace("Mayis", "Mayıs")
                      .replace("Agustos", "Ağustos").replace("Eylul", "Eylül").replace("Kasim", "Kasım").replace("Aralik", "Aralık"))
            take(i, n2)
        elif re.fullmatch(r"(19|20)\d\d(de|da|te|ta|yilinda|yili|senesinde|'de|'da)", t) or \
                (re.fullmatch(r"(19|20)\d\d", t) and (nxt.startswith("yil") or nxt.startswith("sene"))):
            y = int(t[:4])
            set_range(datetime(y, 1, 1), datetime(y + 1, 1, 1), f"{y} yılı")
            take(i, 2 if re.fullmatch(r"(19|20)\d\d", t) else 1)
        i += 1

    for i, t in enumerate(toks):
        if used[i] or not t:
            continue
        done = False
        if "type" not in out:
            for stem, k in SMART_TYPES:
                if t.startswith(stem) and len(t) <= len(stem) + 9:
                    out["type"] = k
                    out["labels"].append(TYPE_KEYS.get(k, k) if k != "dir" else "Klasör")
                    used[i] = done = True
                    break
        if done:
            continue
        if "loc" not in out:
            for stem, k in SMART_LOCS:
                if t.startswith(stem):
                    out["loc"] = k
                    out["labels"].append({"desktop": "Masaüstü", "downloads": "İndirilenler", "documents": "Belgeler",
                                          "onedrive": "OneDrive", "bin": "Çöp kutusu"}[k])
                    used[i] = done = True
                    break
        if done:
            continue
        if t.startswith("actig") or t.startswith("actim") or t == "acilan" or t.startswith("baktig"):
            out["preset"] = "opened"; out["labels"].append("Son açtıklarım"); used[i] = True
        elif t in ("buyuk", "buyukler", "kocaman"):
            out["size"] = "large"; out["labels"].append("Büyük (> 100 MB)"); used[i] = True
        elif t in ("kucuk", "kucukler"):
            out["size"] = "small"; out["labels"].append("Küçük (< 1 MB)"); used[i] = True
        elif t in SMART_STOP:
            used[i] = True

    out["words"] = [raw[i] for i in range(len(toks)) if not used[i]]
    return out


# ================================================================ surumler ve ilgili dosyalar
_VER_PATTERNS = [
    r"\s*[\(\[]\s*\d+\s*[\)\]]",                                   # (1) [2]
    r"[\s_\-.]*(v|ver|versiyon|rev|revizyon|surum)\s*\d+([._]\d+)*",  # v2, rev3, sürüm 1.2
    r"[\s_\-.]*(son\s*hali|son|final|nihai|yeni|eski|guncel|revize|duzeltilmis|duzeltme|kopya|copy|taslak|draft)\b",
    r"[\s_\-.]*\d{1,4}[._\-]\d{1,2}[._\-]\d{1,4}",                  # tarihler: 2024-11-26, 26.11.2026
    r"[\s_\-.]*\d{6,}",                                             # uzun sayi/tarih damgasi
]


def version_stem(name):
    """'Rapor_v2 - Kopya (1).docx' -> 'rapor'  (surum/kopya/tarih isaretleri atilir)."""
    stem = os.path.splitext(norm(name))[0]
    prev = None
    while prev != stem:
        prev = stem
        for pat in _VER_PATTERNS:
            stem = re.sub(pat + r"\s*$", "", stem)
        stem = re.sub(r"[\s_\-.]+$", "", stem)
    stem = re.sub(r"[\s_\-.]+", " ", stem).strip()
    return stem


# ================================================================ tablo onizleme (Excel / CSV)
def _col_index(ref):
    n = 0
    for ch in ref:
        if ch.isalpha():
            n = n * 26 + (ord(ch.upper()) - 64)
        else:
            break
    return n - 1


def table_preview(path, ext, max_rows=60, max_cols=16, sheet=0):
    import xml.etree.ElementTree as ET
    if ext in ("csv", "tsv"):
        with open(path, "rb") as f:
            raw = f.read(400000)
        for enc in ("utf-8-sig", "cp1254"):
            try:
                txt = raw.decode(enc)
                break
            except UnicodeDecodeError:
                continue
        lines = txt.splitlines()[:max_rows]
        sample = "\n".join(lines[:5])
        delim = max([";", ",", "\t", "|"], key=sample.count)
        rows = [r[:max_cols] for r in csv.reader(lines, delimiter=delim)]
        return {"sheets": [], "rows": rows}
    ns = "{http://schemas.openxmlformats.org/spreadsheetml/2006/main}"
    rel_ns = "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}"
    with zipfile.ZipFile(path) as z:
        shared = []
        if "xl/sharedStrings.xml" in z.namelist():
            root = ET.fromstring(z.read("xl/sharedStrings.xml"))
            for si in root.iter(ns + "si"):
                shared.append("".join(t.text or "" for t in si.iter(ns + "t")))
        sheets, first, targets = [], None, []
        try:
            wb = ET.fromstring(z.read("xl/workbook.xml"))
            rels = ET.fromstring(z.read("xl/_rels/workbook.xml.rels"))
            target = {r.get("Id"): r.get("Target") for r in rels}
            for sh in wb.iter(ns + "sheet"):
                sheets.append(sh.get("name"))
                tgt = target.get(sh.get(rel_ns + "id"), "")
                targets.append("xl/" + tgt.lstrip("/").replace("xl/", "", 1) if tgt else None)
            if targets:
                first = targets[min(max(0, sheet), len(targets) - 1)]
        except (KeyError, ET.ParseError):
            pass
        if not first or first not in z.namelist():
            cands = sorted(n for n in z.namelist() if n.startswith("xl/worksheets/sheet"))
            first = cands[0] if cands else None
        if not first:
            return {"sheets": sheets, "rows": []}
        rows = []
        with z.open(first) as f:
            for ev, el in ET.iterparse(f):
                if el.tag == ns + "row":
                    cells = {}
                    for c in el.iter(ns + "c"):
                        ci = _col_index(c.get("r") or "A")
                        if ci >= max_cols:
                            continue
                        t = c.get("t")
                        v = c.find(ns + "v")
                        if t == "s" and v is not None:
                            try:
                                val = shared[int(v.text)]
                            except (ValueError, IndexError):
                                val = ""
                        elif t == "inlineStr":
                            val = "".join(x.text or "" for x in c.iter(ns + "t"))
                        elif t == "b" and v is not None:
                            val = "DOĞRU" if v.text == "1" else "YANLIŞ"
                        else:
                            val = v.text if v is not None and v.text else ""
                            if re.fullmatch(r"-?\d+\.\d+", val):
                                val = f"{float(val):,.2f}".replace(",", "X").replace(".", ",").replace("X", ".").rstrip("0").rstrip(",")
                        cells[ci] = val
                    if cells:
                        width = max(cells) + 1
                        rows.append([cells.get(k, "") for k in range(width)])
                    el.clear()
                    if len(rows) >= max_rows:
                        break
        # "Tarih" basligi olan sutunlardaki Excel seri numaralarini (46136) tarihe cevir
        if rows:
            for ci, h in enumerate(rows[0]):
                hn = norm(str(h))
                if "tarih" in hn or "date" in hn:
                    for r in rows[1:]:
                        if ci < len(r) and re.fullmatch(r"\d{5}", str(r[ci])) and 20000 < int(r[ci]) < 80000:
                            r[ci] = (datetime(1899, 12, 30) + timedelta(days=int(r[ci]))).strftime("%d.%m.%Y")
        return {"sheets": sheets, "rows": rows, "sheet": sheet}


# ---------------------------------------------------------------- nereden indirildi (Zone.Identifier)
SITE_NAMES = [
    ("web.whatsapp.com", "WhatsApp"), ("whatsapp.net", "WhatsApp"), ("whatsapp.com", "WhatsApp"),
    ("mail.google.com", "Gmail"), ("mail-attachment.googleusercontent.com", "Gmail"),
    ("drive.google.com", "Google Drive"), ("drive.usercontent.google.com", "Google Drive"),
    ("docs.google.com", "Google Dokümanlar"), ("googleusercontent.com", "Google"),
    ("outlook.live.com", "Outlook"), ("outlook.office.com", "Outlook"), ("outlook.office365.com", "Outlook"),
    ("attachments.office.net", "Outlook"), ("sharepoint.com", "SharePoint / OneDrive"),
    ("cloud.microsoft", "Microsoft 365"), ("office.com", "Microsoft 365"), ("office365.com", "Microsoft 365"),
    ("onedrive.live.com", "OneDrive"), ("1drv.ms", "OneDrive"), ("teams.microsoft.com", "Teams"),
    ("wetransfer.com", "WeTransfer"), ("we.tl", "WeTransfer"), ("dropbox.com", "Dropbox"),
    ("dropboxusercontent.com", "Dropbox"), ("telegram.org", "Telegram"), ("web.telegram.org", "Telegram"),
    ("turkiye.gov.tr", "e-Devlet"), ("gib.gov.tr", "Gelir İdaresi"), ("sgk.gov.tr", "SGK"),
    ("yandex", "Yandex"), ("mail.yahoo.com", "Yahoo Mail"), ("youtube.com", "YouTube"),
    ("github.com", "GitHub"), ("githubusercontent.com", "GitHub"), ("microsoft.com", "Microsoft"),
    ("claude.ai", "Claude"), ("chatgpt.com", "ChatGPT"), ("openai.com", "ChatGPT"),
]


def _host(url):
    try:
        u = urllib.parse.urlsplit(url)
        return (u.hostname or "").lower()
    except ValueError:
        return ""


def zone_info(path):
    """Tarayicilarin indirdigi dosyaya yazdigi gizli not: hangi siteden geldi."""
    try:
        with open(path + ":Zone.Identifier", "r", encoding="utf-8", errors="ignore") as f:
            txt = f.read(8192)
    except OSError:
        return None
    d = {}
    for line in txt.splitlines():
        k, _, v = line.partition("=")
        d[k.strip().lower()] = v.strip()
    url = ""
    for k in ("hosturl", "referrerurl"):
        v = d.get(k, "")
        if v.lower().startswith(("http://", "https://")):
            url = v
            break
    ref = d.get("referrerurl", "")
    host = _host(url)
    # blob/googleusercontent gibi teknik adresler yerine sayfanin kendisini tercih et
    if ref.lower().startswith("http") and (not host or "usercontent" in host or "whatsapp.net" in host
                                           or host.startswith(("cdn", "attachments"))):
        h2 = _host(ref)
        if h2:
            host, url = h2, ref if not url else url
    zone = d.get("zoneid", "")
    if not host:
        if zone in ("3", "4"):
            return {"site": "İnternet (site bilinmiyor)", "host": "", "url": ""}
        return None
    site = None
    for key, name in SITE_NAMES:
        if host == key or host.endswith("." + key) or (key == "yandex" and "yandex" in host):
            site = name
            break
    if not site:  # dx21.videodownapi.com -> videodownapi.com, e.ornek.com.tr -> ornek.com.tr
        lb = host.split(".")
        k = 3 if len(lb) >= 3 and len(lb[-1]) == 2 and lb[-2] in ("com", "gov", "org", "net", "edu", "k12",
                                                                   "bel", "gen", "co", "av", "web") else 2
        site = ".".join(lb[-k:])
    return {"site": site, "host": host, "url": url}


# ---------------------------------------------------------------- fotograf bilgileri (EXIF)
def exif_info(path):
    """JPEG fotografin cekildigi an, cihaz ve konum (varsa)."""
    try:
        with open(path, "rb") as f:
            b = f.read(256 * 1024)
    except OSError:
        return None
    if b[:2] != b"\xff\xd8":
        return None
    i = 2
    tiff = None
    while i + 4 <= len(b):
        if b[i] != 0xFF:
            break
        marker = b[i + 1]
        seg = struct.unpack(">H", b[i + 2:i + 4])[0]
        if marker == 0xE1 and b[i + 4:i + 10] == b"Exif\x00\x00":
            tiff = b[i + 10:i + 2 + seg]
            break
        if marker == 0xDA:
            break
        i += 2 + seg
    if not tiff or len(tiff) < 8:
        return None
    E = "<" if tiff[:2] == b"II" else ">"

    def ifd(off):
        out = {}
        try:
            n = struct.unpack_from(E + "H", tiff, off)[0]
            for k in range(min(n, 400)):
                tag, typ, cnt, val = struct.unpack_from(E + "HHI4s", tiff, off + 2 + k * 12)
                out[tag] = (typ, cnt, val)
        except struct.error:
            pass
        return out

    def ascii_(e):
        typ, cnt, val = e
        try:
            raw = val[:cnt] if cnt <= 4 else tiff[struct.unpack(E + "I", val)[0]:][:cnt]
        except struct.error:
            return ""
        return raw.split(b"\x00")[0].decode("utf-8", "ignore").strip()

    def rationals(e):
        typ, cnt, val = e
        try:
            off = struct.unpack(E + "I", val)[0]
            vals = []
            for k in range(cnt):
                a, c = struct.unpack_from(E + "II", tiff, off + 8 * k)
                vals.append(a / c if c else 0.0)
            return vals
        except struct.error:
            return []

    def ptr(e):
        try:
            return struct.unpack(E + "I", e[2])[0]
        except struct.error:
            return None

    try:
        first = struct.unpack_from(E + "I", tiff, 4)[0]
    except struct.error:
        return None
    i0 = ifd(first)
    res = {}
    make = ascii_(i0[0x010F]) if 0x010F in i0 else ""
    model = ascii_(i0[0x0110]) if 0x0110 in i0 else ""
    if model:
        res["device"] = model if (not make or model.lower().startswith(make.lower().split()[0])) else f"{make} {model}"
    taken = ""
    if 0x8769 in i0 and ptr(i0[0x8769]):
        ex = ifd(ptr(i0[0x8769]))
        for t in (0x9003, 0x9004):
            if t in ex:
                taken = ascii_(ex[t])
                break
    if not taken and 0x0132 in i0:
        taken = ascii_(i0[0x0132])
    try:
        if taken:
            res["taken"] = datetime.strptime(taken[:19], "%Y:%m:%d %H:%M:%S").timestamp()
    except ValueError:
        pass
    if 0x8825 in i0 and ptr(i0[0x8825]):
        g = ifd(ptr(i0[0x8825]))
        if 2 in g and 4 in g:
            la, lo = rationals(g[2]), rationals(g[4])
            if len(la) == 3 and len(lo) == 3:
                lat = la[0] + la[1] / 60 + la[2] / 3600
                lon = lo[0] + lo[1] / 60 + lo[2] / 3600
                if 1 in g and ascii_(g[1]).upper() == "S":
                    lat = -lat
                if 3 in g and ascii_(g[3]).upper() == "W":
                    lon = -lon
                if abs(lat) > 0.0001 or abs(lon) > 0.0001:
                    res["lat"], res["lon"] = round(lat, 6), round(lon, 6)
    return res or None


# ---------------------------------------------------------------- kisayol (.lnk) hedefi
def _cstr(b, off, wide=False):
    if wide:
        end = off
        while end + 1 < len(b) and b[end:end + 2] != b"\x00\x00":
            end += 2
        return b[off:end].decode("utf-16-le", "ignore")
    end = b.find(b"\x00", off)
    return b[off:end if end >= 0 else len(b)].decode("mbcs", "ignore")


def lnk_target(path):
    """Kisayolun gosterdigi yerel yol; anlasilamazsa None."""
    try:
        with open(path, "rb") as f:
            b = f.read(65536)
        if len(b) < 0x4C or b[:4] != b"\x4c\x00\x00\x00":
            return None
        flags = struct.unpack_from("<I", b, 0x14)[0]
        pos = 0x4C
        if flags & 1:
            pos += 2 + struct.unpack_from("<H", b, pos)[0]
        if not flags & 2:
            return None
        li = pos
        lsize, hsize, liflags, volofs, lbp, cnr, cps = struct.unpack_from("<7I", b, li)
        if not liflags & 1:
            return None  # ag paylasimi: kontrol etmiyoruz
        if hsize >= 0x24:
            ulbp, ucps = struct.unpack_from("<II", b, li + 0x1C)
            base = _cstr(b, li + ulbp, True)
            suf = _cstr(b, li + ucps, True) if ucps else ""
        else:
            base, suf = _cstr(b, li + lbp), _cstr(b, li + cps)
        if suf and base and not base.endswith("\\"):
            base += "\\"
        t = base + suf
        return t or None
    except (OSError, struct.error, ValueError):
        return None


# ---------------------------------------------------------------- klasor karsilastirma
def walk_files(root, limit=300000, deadline=None):
    out = {}
    for dp, dns, fns in os.walk(root):
        dns[:] = [d for d in dns if d.lower() not in SKIP_DIR_NAMES]
        for fn in fns:
            if fn.lower() in ("desktop.ini", "thumbs.db"):
                continue
            p = os.path.join(dp, fn)
            try:
                st = os.stat(p)
            except OSError:
                continue
            out[os.path.relpath(p, root).lower()] = (p, fn, st.st_size, st.st_mtime)
            if len(out) >= limit or (deadline and time.time() > deadline):
                return out, True
    return out, False


def file_row(p, name, size, mtime, **extra):
    ext = os.path.splitext(name)[1][1:].lower()
    d = {"path": p, "name": name, "ext": ext, "dir": False, "size": size, "mtime": mtime, "orig": None,
         "del": False, "folder": os.path.dirname(p), "kind": KIND_OF_EXT.get(ext, "file")}
    d.update(extra)
    return d


# ---------------------------------------------------------------- dosya gecmisi (son yapilan islem)
EV_KINDS = ("created", "modified", "contents", "renamed", "moved", "copied", "deleted", "restored", "opened")


def log_events(items):
    """items: [(yol, tur, bilgi, kaynak, zayif)]. Ayni dosyada ayni tur 2 dk icinde tekrar ederse tek kayit olur.
    'zayif' (canli takipten gelen) kayit, son 30 sn icinde Neredeydi'nin kendi kaydi varsa atlanir (cift sayilmasin)."""
    if not items:
        return
    now = time.time()
    try:
        con = db_connect()
        try:
            for path, kind, info, src, weak in items:
                r = con.execute("SELECT rowid, kind, t, src FROM events WHERE path=? ORDER BY t DESC LIMIT 1",
                                (path,)).fetchone()
                if r and weak and r[3] == "Neredeydi" and now - r[2] < 30:
                    continue
                if r and kind in ("modified", "contents") and (
                        (r[1] == "created" and now - r[2] < 15) or (r[1] not in ("modified", "contents") and now - r[2] < 10)):
                    continue  # yeni olusan/tasinan dosyaya hemen yazilan icerik ayri bir islem degil
                if r and r[1] == kind and now - r[2] < 120:
                    con.execute("UPDATE events SET t=?, info=CASE WHEN ?<>'' THEN ? ELSE info END, "
                                "src=CASE WHEN ?<>'' THEN ? ELSE src END WHERE rowid=?",
                                (now, info, info, src, src, r[0]))
                else:
                    con.execute("INSERT INTO events(path, t, kind, info, src) VALUES(?,?,?,?,?)",
                                (path, now, kind, info or "", src or ""))
            con.commit()
        finally:
            con.close()
    except sqlite3.Error:
        pass


def _is_temp_name(nm):
    """Office'in kaydederken kullandigi gecici adlar (~WRL0001.tmp, 8 haneli onaltilik ad...)."""
    nm = nm.lower()
    ext = os.path.splitext(nm)[1]
    return nm.startswith(("~", ".~")) or ext in (".tmp", ".temp") or (not ext and re.fullmatch(r"[0-9a-f]{8}", nm) is not None)


def record_api_events(route, data, out):
    """Uygulamanin kendi yaptigi islemleri gecmise yazar (canli takipten daha kesin bilgiyle)."""
    if not isinstance(out, dict):
        return
    N = "Neredeydi"
    ev = []
    try:
        if route == "/api/open":
            ev = [(p_, "opened", "", N, False) for p_ in (data.get("paths") or [])[:20] if p_ and os.path.exists(p_)]
        elif route == "/api/trash":
            ev = [(p_, "deleted", "Geri Dönüşüm Kutusu'na", N, False) for p_ in out.get("done") or []]
        elif route in ("/api/restore", "/api/untrash"):
            ev = [(p_, "restored", "", N, False) for p_ in out.get("done") or [] if isinstance(p_, str)]
        elif route == "/api/rename":
            ev = [(new, "renamed", os.path.basename(old), N, False) for old, new in out.get("done") or []]
        elif route == "/api/gather":
            if data.get("move"):
                ev = [(new, "moved", os.path.dirname(old), N, False) for old, new in out.get("done") or []]
            else:
                ev = [(new, "copied", old, N, False) for old, new in out.get("done") or []]
        elif route == "/api/moveback":
            ev = [(back, "moved", os.path.dirname(now_), N, False) for now_, back in out.get("done") or []]
        elif route in ("/api/organize", "/api/photos") and data.get("apply"):
            ev = [(new, "moved", os.path.dirname(old), N, False) for old, new in out.get("done") or []]
        elif route in ("/api/zip", "/api/mergepdf", "/api/imgpdf", "/api/pdfextract") and out.get("path"):
            what = {"/api/zip": "ZIP paketi", "/api/mergepdf": "PDF birleştirme", "/api/imgpdf": "resimlerden PDF",
                    "/api/pdfextract": "PDF'den sayfa ayırma"}[route]
            ev = [(out["path"], "created", what, N, False)]
        elif route == "/api/shrink" and out.get("folder"):
            ev = [(out["folder"], "created", "resim küçültme", N, False)]
    except (TypeError, ValueError):
        ev = []
    log_events(ev)


# ---------------------------------------------------------------- canli takip
LIVE_SKIP_EXT = {"tmp", "crdownload", "part", "partial", "download", "lock", "temp"}


def live_roots():
    """Anlik izlenecek yerler: kullanici klasorleri, OneDrive ve Windows'un kurulu olmadigi diskler."""
    out = []
    for n in ("Desktop", "Documents", "Downloads", "Pictures", "Videos", "Music"):
        p = os.path.join(HOME, n)
        if os.path.isdir(p):
            out.append(p)
    out += onedrive_roots()
    sysd = (os.environ.get("SystemDrive") or "C:").upper()
    out += [d for d in active_drives() if not d.upper().startswith(sysd)]
    return out


class LiveWatcher:
    """Windows'un klasor degisikligi bildirimleriyle yeni/silinen/tasinan dosyalari tarama beklemeden
    listeye isler. Tam tarama surerken gelenler bekletilir, tarama bitince islenir."""

    def __init__(self, engine):
        self.engine = engine
        self.pending = set()
        self.lock = threading.Lock()
        self.n_new = 0
        self.recent = []  # (zaman, yol) son gelen dosyalar
        self.content_due = 0
        self.paused = False
        self.evq = []     # (islem, yol): 1 eklendi, 2 silindi, 3 degisti, 4 eski ad, 5 yeni ad
        self.removed = {}  # kisa sure once kaybolanlar: tasima mi silme mi henuz belli degil
        self.roots = live_roots()
        for r in self.roots:
            threading.Thread(target=self._watch, args=(r,), daemon=True).start()
        threading.Thread(target=self._apply_loop, daemon=True).start()

    def _watch(self, root):
        import ctypes
        from ctypes import wintypes
        k32 = ctypes.windll.kernel32
        k32.CreateFileW.restype = wintypes.HANDLE
        k32.CreateFileW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD, ctypes.c_void_p,
                                    wintypes.DWORD, wintypes.DWORD, wintypes.HANDLE]
        k32.ReadDirectoryChangesW.argtypes = [wintypes.HANDLE, ctypes.c_void_p, wintypes.DWORD, wintypes.BOOL,
                                              wintypes.DWORD, ctypes.POINTER(wintypes.DWORD), ctypes.c_void_p,
                                              ctypes.c_void_p]
        while True:
            h = k32.CreateFileW(root, 0x0001, 0x7, None, 3, 0x02000000, None)
            if not h or h == wintypes.HANDLE(-1).value:
                time.sleep(60)  # disk cikarilmis olabilir; sonra yeniden dene
                continue
            buf = ctypes.create_string_buffer(256 * 1024)
            got = wintypes.DWORD()
            try:
                while True:
                    ok = k32.ReadDirectoryChangesW(h, buf, len(buf), True, 0x1 | 0x2 | 0x8 | 0x10,
                                                   ctypes.byref(got), None, None)
                    if not ok:
                        break
                    if got.value == 0:  # cok fazla degisiklik: bu yerin en ust klasorlerini yeniden oku
                        self.add([root])
                        continue
                    raw, off, found, acts = buf.raw, 0, [], []
                    while True:
                        nxt, act, ln = struct.unpack_from("<III", raw, off)
                        fp = os.path.join(root, raw[off + 12:off + 12 + ln].decode("utf-16-le", "ignore"))
                        found.append(fp)
                        acts.append((act, fp))
                        if not nxt:
                            break
                        off += nxt
                    self.add(found)
                    with self.lock:
                        self.evq.extend(acts)
            finally:
                k32.CloseHandle(h)
            time.sleep(10)

    def add(self, paths):
        with self.lock:
            self.pending.update(paths)

    def _apply_loop(self):
        while True:
            time.sleep(2)
            e = self.engine
            if self.paused:
                with self.lock:
                    self.pending.clear()
                    self.evq.clear()
                continue
            with self.lock:
                evs, self.evq = self.evq, []
            try:
                self._events(evs)
            except Exception:
                import traceback
                traceback.print_exc()
            if e.scan.get("running"):
                continue
            with self.lock:
                todo, self.pending = self.pending, set()
            if todo:
                try:
                    self.apply(todo)
                except Exception:
                    import traceback
                    traceback.print_exc()
            if self.content_due and time.time() > self.content_due and not e.scan.get("running") \
                    and load_settings().get("content_on", True):
                self.content_due = 0
                e.start_content_index()

    def _events(self, evs):
        """Windows'un bildirdigi degisikliklerden kullaniciya anlamli islemler cikarir:
        olusturuldu / degistirildi / adi degisti / tasindi / silindi. Office'in kaydederken yaptigi
        gecici dosya oyunlari (~WRL.tmp, onaltilik adlar) 'degistirildi' sayilir."""
        now, out, old = time.time(), [], None
        ex = excluded_paths()

        def skip(p_):
            nm = os.path.basename(p_).lower()
            np_ = norm(p_)
            return (is_sys(np_) or "\\$recycle.bin" in np_ or is_excluded(p_, ex) or _is_temp_name(nm)
                    or os.path.splitext(nm)[1][1:] in LIVE_SKIP_EXT or nm in ("desktop.ini", "thumbs.db"))
        for act, p_ in evs:
            if act == 4:
                old = p_
                continue
            if act == 5:
                o, old = old, None
                if skip(p_):
                    continue
                self.removed.pop(p_.lower(), None)
                if not o or _is_temp_name(os.path.basename(o)):
                    out.append((p_, "modified", "", "", True))  # Office kaydetmesi
                elif os.path.dirname(o).lower() == os.path.dirname(p_).lower():
                    out.append((p_, "renamed", os.path.basename(o), "", True))
                else:
                    out.append((p_, "moved", os.path.dirname(o), "", True))
                continue
            if skip(p_):
                continue
            if act == 1:
                if self.removed.pop(p_.lower(), None):  # ayni yer: silinip yeniden yazildi = kaydedildi
                    out.append((p_, "modified", "", "", True))
                    continue
                nm = os.path.basename(p_).lower()
                mv = next((k for k, (t0, pp) in self.removed.items()
                           if os.path.basename(pp).lower() == nm and now - t0 < 6), None)
                if mv:
                    _t0, pp = self.removed.pop(mv)
                    out.append((p_, "moved", os.path.dirname(pp), "", True))
                else:
                    out.append((p_, "created", "", "", True))
            elif act == 2:
                self.removed[p_.lower()] = (now, p_)
            elif act == 3:
                out.append((p_, "contents" if os.path.isdir(p_) else "modified", "", "", True))
        for k, (t0, pp) in list(self.removed.items()):
            if now - t0 >= 4:  # geri gelmedi, baska yerde de belirmedi: silindi
                self.removed.pop(k)
                out.append((pp, "deleted", "", "", True))
        log_events(out)

    def apply(self, paths, count=True):
        con = db_connect()
        try:
            gen = int(meta_get(con, "gen", "0") or 0)
            rows, gone, now = [], [], time.time()
            new_docs = False
            ex = excluded_paths()
            for p in sorted(paths):
                np_ = norm(p)
                if is_sys(np_) or "\\$recycle.bin" in np_ or is_excluded(p, ex):
                    continue
                try:
                    st = os.stat(p, follow_symlinks=False)
                except OSError:
                    gone.append(p)
                    continue
                name = os.path.basename(p)
                if os.path.isdir(p):
                    existed = con.execute("SELECT 1 FROM files WHERE path=?", (p,)).fetchone()
                    rows.append((p, name, norm(name), np_, "", 1, -1, st.st_mtime, gen, None, 0, 0))
                    if not existed:  # yeni gelen/tasinan klasor: icindekiler de
                        for fp, fn, fsz, fmt, fdir in walk_entries(p, 20000):
                            fe = "" if fdir else os.path.splitext(fn)[1][1:].lower()
                            nfp = norm(fp)
                            rows.append((fp, fn, norm(fn), nfp, fe, int(fdir), -1 if fdir else fsz, fmt, gen, None, 0,
                                         is_sys(nfp)))
                            new_docs = new_docs or fe in SEARCH_EXT
                    continue
                if name.lower() in SKIP_FILE_NAMES:
                    continue
                ext = os.path.splitext(name)[1][1:].lower()
                old = con.execute("SELECT mtime FROM files WHERE path=?", (p,)).fetchone()
                rows.append((p, name, norm(name), np_, ext, 0, st.st_size, st.st_mtime, gen, None, 0, 0))
                if ext in SEARCH_EXT:
                    new_docs = True
                # yeni: gercekten yeni olusmus (indirildi/kaydedildi/kopyalandi); ad degistirme ya da tasima degil
                if count and not old and ext not in LIVE_SKIP_EXT and not name.startswith("~$")                         and now - st.st_ctime < 600:
                    self.n_new += 1
                    self.recent.append((now, p))
            if rows:
                con.executemany("INSERT OR REPLACE INTO files (path,name,nname,npath,ext,is_dir,size,mtime,gen,orig,"
                                "deleted,sys) VALUES(?,?,?,?,?,?,?,?,?,?,?,?)", rows)
            for p in gone:
                con.execute("DELETE FROM files WHERE path=? AND deleted=0", (p,))
                con.execute("DELETE FROM files WHERE deleted=0 AND path COLLATE NOCASE >= ? AND path COLLATE NOCASE < ?",
                            (p + "\\", p + "]"))
            con.commit()
            if rows or gone:
                e = self.engine
                e.total = con.execute("SELECT COUNT(*) FROM files").fetchone()[0]
            self.recent = [x for x in self.recent if now - x[0] < 3600][-50:]
            if new_docs:
                self.content_due = time.time() + 15  # biraz bekle: kaydetme/indirme bitsin
        finally:
            con.close()

    def info(self):
        return {"n": self.n_new, "on": bool(self.roots) and not self.paused,
                "last": [os.path.basename(p) for _t, p in self.recent[-3:]]}


def walk_entries(root, limit):
    """Bir klasorun altindaki her sey: (yol, ad, boyut, degisme, klasor_mu)."""
    out, stack = [], [root]
    while stack and len(out) < limit:
        d = stack.pop()
        try:
            with os.scandir(d) as it:
                for en in it:
                    try:
                        isd = en.is_dir(follow_symlinks=False)
                        st = en.stat(follow_symlinks=False)
                    except OSError:
                        continue
                    if isd:
                        if en.name.lower() in SKIP_DIR_NAMES:
                            continue
                        stack.append(en.path)
                    out.append((en.path, en.name, st.st_size, st.st_mtime, isd))
        except OSError:
            continue
    return out


def unique_target(folder, name):
    base, ext = os.path.splitext(name)
    cand, i = os.path.join(folder, name), 2
    while os.path.exists(cand):
        cand = os.path.join(folder, f"{base} ({i}){ext}")
        i += 1
    return cand


def out_folder():
    f = os.path.join(HOME, "Downloads")
    return f if os.path.isdir(f) else HOME


BAD_NAME = re.compile(r'[\\/:*?"<>|]')
STORE_EXT = {"jpg", "jpeg", "png", "gif", "webp", "mp4", "mkv", "avi", "mov", "mp3", "m4a", "zip", "rar", "7z", "gz",
             "docx", "xlsx", "pptx", "heic"}


# ---------------------------------------------------------------- belge/resim/PDF araclari
_IMG_PS = r"""param($list, $outdir, $max, $q)
[Console]::OutputEncoding = New-Object Text.UTF8Encoding $false
Add-Type -AssemblyName System.Drawing
$codec = [System.Drawing.Imaging.ImageCodecInfo]::GetImageEncoders() | Where-Object { $_.MimeType -eq 'image/jpeg' }
$ep = New-Object System.Drawing.Imaging.EncoderParameters 1
$ep.Param[0] = New-Object System.Drawing.Imaging.EncoderParameter ([System.Drawing.Imaging.Encoder]::Quality), ([long]$q)
$i = 0
foreach ($src in [IO.File]::ReadAllLines($list, [Text.Encoding]::UTF8)) {
  $i++
  try {
    $img = [System.Drawing.Image]::FromFile($src)
    try { foreach ($p in $img.PropertyItems) { if ($p.Id -eq 0x0112) {
      switch ($p.Value[0]) { 3 { $img.RotateFlip('Rotate180FlipNone') } 6 { $img.RotateFlip('Rotate90FlipNone') } 8 { $img.RotateFlip('Rotate270FlipNone') } } } } } catch {}
    $r = [Math]::Min(1.0, [double]$max / [Math]::Max($img.Width, $img.Height))
    $w = [int][Math]::Max(1, $img.Width * $r); $h = [int][Math]::Max(1, $img.Height * $r)
    $b = New-Object System.Drawing.Bitmap $w, $h
    $g = [System.Drawing.Graphics]::FromImage($b)
    $g.Clear([System.Drawing.Color]::White)
    $g.InterpolationMode = 'HighQualityBicubic'
    $g.DrawImage($img, 0, 0, $w, $h)
    $g.Dispose(); $img.Dispose()
    $dst = Join-Path $outdir ("{0:D4}.jpg" -f $i)
    $b.Save($dst, $codec, $ep); $b.Dispose()
    [Console]::Out.WriteLine((@{ i = $i; p = $dst; w = $w; h = $h } | ConvertTo-Json -Compress))
  } catch { [Console]::Out.WriteLine((@{ i = $i; e = $_.Exception.Message } | ConvertTo-Json -Compress)) }
}
"""
IMG_CONVERTIBLE = {"jpg", "jpeg", "png", "bmp", "gif", "tif", "tiff"}


def convert_images(paths, max_px, quality):
    """Resimleri (yonunu duzelterek) kucultup JPEG yapar -> [(kaynak, gecici_jpg, w, h) ya da (kaynak, None, hata)]."""
    import tempfile
    tmp = tempfile.mkdtemp(prefix="neredeydi_")
    lst = os.path.join(tmp, "liste.txt")
    with open(lst, "w", encoding="utf-8") as f:
        f.write("\n".join(paths))
    script = write_script("resim.ps1", _IMG_PS)
    r = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script, lst, tmp,
                        str(int(max_px)), str(int(quality))], capture_output=True, encoding="utf-8",
                       creationflags=NO_WINDOW, timeout=900)
    res = {}
    for line in r.stdout.splitlines():
        try:
            d = json.loads(line)
            res[int(d["i"])] = d
        except (ValueError, KeyError):
            continue
    out = []
    for i, p in enumerate(paths, 1):
        d = res.get(i) or {"e": "okunamadı"}
        out.append((p, d.get("p"), d.get("w"), d.get("h")) if d.get("p") else (p, None, d.get("e")))
    return tmp, out


def jpegs_to_pdf(items, dst):
    """[(jpg, w, h)] -> her resim bir A4 sayfasi (resim sayfaya sigdirilir)."""
    objs = [b"", b""]

    def add(b):
        objs.append(b)
        return len(objs)
    kids = []
    for path, w, h in items:
        with open(path, "rb") as f:
            data = f.read()
        pw, ph = (841.89, 595.28) if w > h else (595.28, 841.89)
        m = 18
        s = min((pw - 2 * m) / w, (ph - 2 * m) / h)
        dw, dh = w * s, h * s
        img = add(b"<< /Type /XObject /Subtype /Image /Width %d /Height %d /ColorSpace /DeviceRGB "
                  b"/BitsPerComponent 8 /Filter /DCTDecode /Length %d >>\nstream\n" % (w, h, len(data)) + data
                  + b"\nendstream")
        cs = b"q %.2f 0 0 %.2f %.2f %.2f cm /Im0 Do Q" % (dw, dh, (pw - dw) / 2, (ph - dh) / 2)
        c = add(b"<< /Length %d >>\nstream\n" % len(cs) + cs + b"\nendstream")
        kids.append(add(b"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 %.2f %.2f] /Resources << /XObject << /Im0 %d 0 R >> >> "
                        b"/Contents %d 0 R >>" % (pw, ph, img, c)))
    objs[0] = b"<< /Type /Catalog /Pages 2 0 R >>"
    objs[1] = b"<< /Type /Pages /Kids [" + b" ".join(b"%d 0 R" % k for k in kids) + b"] /Count %d >>" % len(kids)
    out, offs = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n"), []
    for i, o in enumerate(objs, 1):
        offs.append(len(out))
        out += b"%d 0 obj\n" % i + o + b"\nendobj\n"
    xref = len(out)
    out += b"xref\n0 %d\n0000000000 65535 f \n" % (len(objs) + 1)
    for o in offs:
        out += b"%010d 00000 n \n" % o
    out += b"trailer\n<< /Size %d /Root 1 0 R >>\nstartxref\n%d\n%%%%EOF\n" % (len(objs) + 1, xref)
    with open(dst, "wb") as f:
        f.write(out)


def doc_text(path):
    try:
        st = os.stat(path)
    except OSError:
        return ""
    c = cached_text(path, st.st_mtime, st.st_size)
    if c and c[0]:
        return c[0]
    return file_text(path, os.path.splitext(path)[1][1:].lower())


def _word_diff(a, b):
    import difflib
    ta, tb = re.findall(r"\S+|\s+", a), re.findall(r"\S+|\s+", b)
    segs = []
    for op, i1, i2, j1, j2 in difflib.SequenceMatcher(None, ta, tb, autojunk=False).get_opcodes():
        if op == "equal":
            segs.append(["=", "".join(ta[i1:i2])])
        else:
            if i2 > i1:
                segs.append(["-", "".join(ta[i1:i2])])
            if j2 > j1:
                segs.append(["+", "".join(tb[j1:j2])])
    return segs


def compare_texts(ta, tb, limit=3000):
    import difflib
    la = [x.strip() for x in ta.splitlines() if x.strip()][:limit]
    lb = [x.strip() for x in tb.splitlines() if x.strip()][:limit]
    sm = difflib.SequenceMatcher(None, la, lb, autojunk=False)
    out, st = [], {"add": 0, "del": 0, "chg": 0, "same": 0}
    for op, i1, i2, j1, j2 in sm.get_opcodes():
        if op == "equal":
            n = i2 - i1
            st["same"] += n
            out.append({"t": "=", "a": la[i1:i2] if n <= 5 else la[i1:i1 + 2] + la[i2 - 2:i2], "skip": max(0, n - 4) if n > 5 else 0})
            continue
        a, b = la[i1:i2], lb[j1:j2]
        k = min(len(a), len(b)) if op == "replace" else 0
        for x, y in zip(a[:k], b[:k]):
            if difflib.SequenceMatcher(None, x, y).quick_ratio() > 0.4:
                out.append({"t": "~", "seg": _word_diff(x, y)})
                st["chg"] += 1
            else:
                out += [{"t": "-", "a": x}, {"t": "+", "b": y}]
                st["del"] += 1
                st["add"] += 1
        for x in a[k:]:
            out.append({"t": "-", "a": x})
            st["del"] += 1
        for y in b[k:]:
            out.append({"t": "+", "b": y})
            st["add"] += 1
    return out[:2500], st, round(sm.ratio() * 100), len(out) > 2500


ORG_FOLDERS = {"pdf": "PDF", "word": "Word", "excel": "Excel", "ppt": "PowerPoint", "img": "Resimler",
               "video": "Videolar", "audio": "Müzik", "zip": "Arşivler", "app": "Kurulum dosyaları",
               "text": "Metin", "mail": "E-postalar"}


def parse_pages(spec, n):
    pages = []
    for part in re.split(r"[,; ]+", spec or ""):
        if not part:
            continue
        m = re.fullmatch(r"(\d+)\s*-\s*(\d*)", part)
        if m:
            a, b = int(m.group(1)), int(m.group(2) or n)
        elif part.isdigit():
            a = b = int(part)
        else:
            raise ValueError(f"“{part}” anlaşılamadı")
        if a < 1 or b > n or a > b:
            raise ValueError(f"“{part}”: belge {n} sayfa")
        pages += list(range(a, b + 1))
    if not pages:
        raise ValueError("Sayfa yazın (ör. 1-3, 5)")
    return pages


# ---------------------------------------------------------------- benzer fotograflar
_HASH_PS = r"""param($list)
[Console]::OutputEncoding = New-Object Text.UTF8Encoding $false
Add-Type -AssemblyName System.Drawing
foreach ($src in [IO.File]::ReadAllLines($list, [Text.Encoding]::UTF8)) {
  $h = ''
  try {
    $fs = [IO.File]::OpenRead($src)
    try {
      $img = [System.Drawing.Image]::FromStream($fs, $false, $false)
      $tw = 96; $th = [int][Math]::Max(1, 96 * $img.Height / $img.Width)
      $t = $img.GetThumbnailImage($tw, $th, $null, [IntPtr]::Zero)
      $b = New-Object System.Drawing.Bitmap 17, 16
      $g = [System.Drawing.Graphics]::FromImage($b)
      $g.InterpolationMode = 'HighQualityBilinear'
      $g.DrawImage($t, 0, 0, 17, 16)
      $g.Dispose(); $t.Dispose(); $img.Dispose()
      $sb = New-Object Text.StringBuilder
      for ($y = 0; $y -lt 16; $y++) {
        $prev = 0
        for ($x = 0; $x -lt 17; $x++) {
          $c = $b.GetPixel($x, $y); $v = 299 * $c.R + 587 * $c.G + 114 * $c.B
          if ($x -gt 0) { if ($prev -lt $v) { [void]$sb.Append('1') } else { [void]$sb.Append('0') } }
          $prev = $v
        }
      }
      $b.Dispose(); $h = $sb.ToString()
    } finally { $fs.Dispose() }
  } catch { $h = '' }
  [Console]::Out.WriteLine($h)
  [Console]::Out.Flush()
}
"""
SIM_EXT = ("jpg", "jpeg", "png", "bmp")
SIM_DIST = 15  # 256 bitlik ozette en fazla bu kadar fark: ayni kare (kucultulmus, yeniden kaydedilmis, seri cekim)


def image_hashes(paths, progress=None):
    """Resimlerin 'gorunus ozeti' (256 bit). Bulunamayanlar icin ''."""
    import tempfile
    script = write_script("benzer.ps1", _HASH_PS)
    out = []
    for i in range(0, len(paths), 120):
        chunk = paths[i:i + 120]
        fd, lst = tempfile.mkstemp(suffix=".txt")
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write("\n".join(chunk))
        try:
            r = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script, lst],
                               capture_output=True, encoding="utf-8", creationflags=NO_WINDOW | 0x00004000, timeout=900)
            lines = r.stdout.splitlines()
        except (OSError, subprocess.SubprocessError):
            lines = []
        finally:
            try:
                os.remove(lst)
            except OSError:
                pass
        lines += [""] * (len(chunk) - len(lines))
        out += [x.strip() for x in lines[:len(chunk)]]
        if progress:
            progress(len(out))
    return out


def group_similar(items):
    """items: [(satir, ozet_int)] -> benzer gruplar (listeler)."""
    n = len(items)
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    buckets = {}
    for i, (_r, h) in enumerate(items):
        for k in range(16):
            buckets.setdefault((k, (h >> (16 * k)) & 0xFFFF), []).append(i)
    seen = set()
    for lst in buckets.values():
        if len(lst) < 2 or len(lst) > 400:
            continue
        for a in range(len(lst)):
            for b in range(a + 1, len(lst)):
                i, j = lst[a], lst[b]
                if (i, j) in seen:
                    continue
                seen.add((i, j))
                if (items[i][1] ^ items[j][1]).bit_count() <= SIM_DIST:
                    ri, rj = find(i), find(j)
                    if ri != rj:
                        parent[ri] = rj
    groups = {}
    for i in range(n):
        groups.setdefault(find(i), []).append(items[i][0])
    return [g for g in groups.values() if len(g) > 1]


def temp_items(min_age_days=3, limit=400):
    """%TEMP% icinde programlarin birakip unuttugu eski dosya/klasorler."""
    tmp = os.environ.get("TEMP") or os.environ.get("TMP")
    if not tmp or not os.path.isdir(tmp):
        return []
    now, out, t_end = time.time(), [], time.time() + 8
    try:
        ents = list(os.scandir(tmp))
    except OSError:
        return []
    for en in ents:
        if time.time() > t_end or len(out) >= limit:
            break
        try:
            st = en.stat(follow_symlinks=False)
            isd = en.is_dir(follow_symlinks=False)
        except OSError:
            continue
        if now - st.st_mtime < min_age_days * 86400 or en.name.lower().startswith(("claude", "neredeydi")):
            continue
        size = st.st_size
        if isd:
            size, newest = 0, st.st_mtime
            for _p, _n, s_, m_, d_ in walk_entries(en.path, 5000):
                if not d_:
                    size += s_
                    newest = max(newest, m_)
            if now - newest < min_age_days * 86400:
                continue  # icinde yeni dosya var: kullaniliyor olabilir
        out.append((en.path, en.name, size, st.st_mtime, isd))
    return out


def in_temp(path):
    tmp = os.environ.get("TEMP") or os.environ.get("TMP") or ""
    return bool(tmp) and os.path.normcase(path).startswith(os.path.normcase(tmp.rstrip("\\")) + "\\")


TR_MONTHS = ["Ocak", "Şubat", "Mart", "Nisan", "Mayıs", "Haziran", "Temmuz", "Ağustos", "Eylül", "Ekim", "Kasım", "Aralık"]


# ---------------------------------------------------------------- belge bilgileri, medya bilgisi, e-posta
def office_info(path):
    """Word/Excel/PowerPoint: olusturan, son kaydeden, tarihler, sayfa/kelime/slayt sayisi."""
    import xml.etree.ElementTree as ET
    out = {}
    try:
        with zipfile.ZipFile(path) as z:
            names = set(z.namelist())
            if "docProps/core.xml" in names:
                for el in ET.fromstring(z.read("docProps/core.xml")):
                    tag = el.tag.split("}")[-1]
                    if el.text and tag in ("creator", "lastModifiedBy", "created", "modified", "title"):
                        out[tag] = el.text.strip()
            if "docProps/app.xml" in names:
                for el in ET.fromstring(z.read("docProps/app.xml")):
                    tag = el.tag.split("}")[-1]
                    if el.text and tag in ("Pages", "Words", "Slides", "Company", "TotalTime"):
                        out[tag] = el.text.strip()
            if path.lower().endswith((".xlsx", ".xlsm")) and "xl/workbook.xml" in names:
                out["Sheets"] = str(len(re.findall(rb"<(?:\w+:)?sheet ", z.read("xl/workbook.xml"))))
    except (OSError, zipfile.BadZipFile, KeyError, ET.ParseError):
        return None
    for k in ("created", "modified"):
        if k in out:
            try:
                out[k] = datetime.strptime(out[k][:19], "%Y-%m-%dT%H:%M:%S").replace(
                    tzinfo=__import__("datetime").timezone.utc).timestamp()
            except ValueError:
                out.pop(k)
    return out or None


_MEDIA_PS = r"""param($p)
[Console]::OutputEncoding = New-Object Text.UTF8Encoding $false
$sh = New-Object -ComObject Shell.Application
$f = $sh.Namespace([IO.Path]::GetDirectoryName($p)).ParseName([IO.Path]::GetFileName($p))
$o = @{}
foreach ($k in 'System.Media.Duration','System.Video.FrameWidth','System.Video.FrameHeight','System.Video.FrameRate',
               'System.Audio.EncodingBitrate','System.Music.Artist','System.Music.AlbumTitle','System.Title',
               'System.Image.HorizontalSize','System.Image.VerticalSize','System.Media.DateEncoded') {
  try { $v = $f.ExtendedProperty($k); if ($v -ne $null -and "$v" -ne '') { $o[$k] = "$v" } } catch {}
}
[Console]::Out.WriteLine(($o | ConvertTo-Json -Compress))
"""


def media_info(path):
    script = write_script("medya.ps1", _MEDIA_PS)
    try:
        r = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script, path],
                           capture_output=True, encoding="utf-8", creationflags=NO_WINDOW, timeout=30)
        d = json.loads(r.stdout.strip() or "{}")
    except (OSError, ValueError, subprocess.SubprocessError):
        return {}
    out = {}
    try:
        if "System.Media.Duration" in d:
            out["duration"] = int(d["System.Media.Duration"]) / 1e7
        w = d.get("System.Video.FrameWidth") or d.get("System.Image.HorizontalSize")
        h = d.get("System.Video.FrameHeight") or d.get("System.Image.VerticalSize")
        if w and h:
            out["size"] = f"{w} × {h}"
        if d.get("System.Video.FrameRate"):
            out["fps"] = round(int(d["System.Video.FrameRate"]) / 1000)
        if d.get("System.Audio.EncodingBitrate"):
            out["kbps"] = round(int(d["System.Audio.EncodingBitrate"]) / 1000)
    except (ValueError, TypeError):
        pass
    for k, n in (("System.Music.Artist", "artist"), ("System.Music.AlbumTitle", "album"), ("System.Title", "title")):
        if d.get(k):
            out[n] = d[k]
    return out


_MAIL_PS = r"""param($list, $subject)
[Console]::OutputEncoding = New-Object Text.UTF8Encoding $false
try {
  $o = New-Object -ComObject Outlook.Application
  $m = $o.CreateItem(0)
  foreach ($p in [IO.File]::ReadAllLines($list, [Text.Encoding]::UTF8)) { if ($p) { [void]$m.Attachments.Add($p) } }
  $m.Subject = $subject
  $m.Display()
  [Console]::Out.WriteLine('ok')
} catch { [Console]::Out.WriteLine('hata: ' + $_.Exception.Message) }
"""


# ---------------------------------------------------------------- ayarlar, kisayollar, guncelleme
APP_VERSION = "1.1"
REPO = "semy23prens/neredeydi"
SETTINGS_PATH = os.path.join(APP_DIR, "ayarlar.json")
DEFAULT_SETTINGS = {"theme": "auto", "exclude": [], "update_check": False, "last_update": 0, "update_info": None,
                    # arama
                    "search_mode": "name", "hide_sys": True, "show_del": True, "smart": True, "max_results": 3000,
                    # tarama
                    "scan_mode": "start", "drives_off": [], "content_on": True, "ocr_on": True, "live_on": True,
                    # gorunum ve davranis
                    "font": "normal", "density": "normal", "confirm_trash": True,
                    "tray_on": True, "net_roots": []}


def net_roots():
    """Ayarlardan eklenen ag / sunucu klasorleri (\\\\sunucu\\paylasim ya da baglanmis surucu)."""
    return [os.path.normpath(x) for x in load_settings().get("net_roots") or [] if x]


def active_drives():
    off = {os.path.normcase(x) for x in load_settings().get("drives_off") or []}
    return [d for d in drives() if os.path.normcase(d) not in off]


def load_settings():
    s = dict(DEFAULT_SETTINGS)
    try:
        with open(SETTINGS_PATH, encoding="utf-8") as f:
            s.update(json.load(f))
    except (OSError, ValueError):
        pass
    return s


def save_settings(s):
    tmp = SETTINGS_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(s, f, ensure_ascii=False, indent=1)
    os.replace(tmp, SETTINGS_PATH)


def excluded_paths():
    return {os.path.normcase(p.rstrip("\\")) for p in load_settings().get("exclude") or [] if p}


def is_excluded(path, ex=None):
    ex = excluded_paths() if ex is None else ex
    if not ex:
        return False
    p = os.path.normcase(path)
    return any(p == e or p.startswith(e + "\\") for e in ex)


def special_folder(csidl):
    import ctypes
    buf = ctypes.create_unicode_buffer(260)
    ctypes.windll.shell32.SHGetFolderPathW(None, csidl, None, 0, buf)
    return buf.value


def shortcut_paths():
    return {"desktop": os.path.join(special_folder(0x10), "Neredeydi.lnk"),  # CSIDL_DESKTOPDIRECTORY
            "startup": os.path.join(special_folder(0x07), "Neredeydi.lnk")}   # CSIDL_STARTUP


_LNK_PS = r"""param($lnk, $target, $arguments, $icon, $hotkey, $wd)
$s = (New-Object -ComObject WScript.Shell).CreateShortcut($lnk)
$s.TargetPath = $target
$s.Arguments = $arguments
$s.WorkingDirectory = $wd
$s.IconLocation = $icon
$s.Description = 'Neredeydi - bilgisayarinizdaki her seyi bulur'
if ($hotkey) { $s.Hotkey = $hotkey }
$s.Save()
"""


def make_shortcut(lnk, hotkey="", extra=""):
    import sys
    if getattr(sys, "frozen", False):
        target, args, icon = sys.executable, "", sys.executable + ",0"
        wd = os.path.dirname(sys.executable)
    else:
        target = sys.executable.replace("python.exe", "pythonw.exe")
        script = os.path.abspath(__file__)
        args, wd = f'"{script}"', os.path.dirname(script)
        icon = os.path.join(wd, "neredeydi.ico")
    if extra:
        args = (args + " " + extra).strip()
    s = write_script("kisayol.ps1", _LNK_PS)
    r = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", s, lnk, target, args or " ", icon,
                        hotkey, wd], capture_output=True, encoding="utf-8", creationflags=NO_WINDOW, timeout=30)
    return r.returncode == 0 and os.path.exists(lnk)


def _ver(v):
    return tuple(int(x) for x in re.findall(r"\d+", v or "0")[:3]) or (0,)


def check_update(force=False):
    s = load_settings()
    if not force and (not s.get("update_check") or time.time() - (s.get("last_update") or 0) < 86400):
        info = s.get("update_info")
        return info if info and _ver(info.get("latest")) > _ver(APP_VERSION) else {"newer": False}
    import urllib.request
    req = urllib.request.Request(f"https://api.github.com/repos/{REPO}/releases/latest",
                                 headers={"User-Agent": "Neredeydi", "Accept": "application/vnd.github+json"})
    try:
        with urllib.request.urlopen(req, timeout=8) as r:
            j = json.load(r)
    except Exception as e:
        return {"newer": False, "error": "GitHub'a ulaşılamadı (internet bağlantısı olmayabilir)."}
    info = {"latest": j.get("tag_name", ""), "url": j.get("html_url", f"https://github.com/{REPO}/releases/latest"),
            "notes": (j.get("body") or "")[:1500]}
    info["newer"] = _ver(info["latest"]) > _ver(APP_VERSION)
    s.update(last_update=time.time(), update_info=info)
    save_settings(s)
    return info


def next_due(due, rep):
    """Tekrarlayan hatirlatmanin simdiden sonraki ilk zamani (ayin 31'i gibi gunler her ay korunur)."""
    import calendar
    base = datetime.fromtimestamp(due)
    now = max(datetime.now(), base)  # erken "tamamlandi" denirse de en az bir adim ilerle
    d, k = base, 0
    while d <= now:
        k += 1
        if rep == "day":
            d = base + timedelta(days=k)
        elif rep == "week":
            d = base + timedelta(days=7 * k)
        elif rep in ("month", "year"):
            mm = base.month - 1 + k * (1 if rep == "month" else 12)
            y, mo = base.year + mm // 12, mm % 12 + 1
            d = base.replace(year=y, month=mo, day=min(base.day, calendar.monthrange(y, mo)[1]))
        else:
            return None
    return d.timestamp()


# ---------------------------------------------------------------- belge turu tanima + KVKK hassas veri
# Anahtar kelimeler norm() edilmis bicimde (kucuk harf, Turkce karaktersiz). (kelime, agirlik)
DOC_TYPES = [
    ("fatura", "Fatura", ["fatura", "invoice", "e-arsiv", "earsiv", "efatura"],
     [("fatura no", 3), ("fatura tarihi", 3), ("e-fatura", 2), ("e-arsiv fatura", 3), ("ettn", 3), ("fatura tipi", 2),
      ("vergi dairesi", 1), ("odenecek tutar", 2), ("mal hizmet toplam", 2), ("hesaplanan kdv", 2), ("vergiler dahil", 1),
      ("senaryo", 1), ("toplam tutar", 1), ("kdv", 1)]),
    ("irsaliye", "İrsaliye", ["irsaliye", "sevk"],
     [("irsaliye no", 3), ("sevk irsaliyesi", 3), ("e-irsaliye", 3), ("sevk tarihi", 2), ("teslim alan", 2),
      ("teslim eden", 2), ("irsaliye", 2), ("fiili sevk", 2), ("despatch", 2)]),
    ("teklif", "Teklif", ["teklif", "proforma", "quotation", "offer"],
     [("fiyat teklifi", 3), ("teklifimiz", 3), ("teklif no", 3), ("proforma", 3), ("teklif gecerlilik", 3),
      ("gecerlilik suresi", 2), ("birim fiyat", 1), ("teslim suresi", 1), ("odeme sekli", 1), ("teklif", 1)]),
    ("siparis", "Sipariş", ["siparis", "purchase order", "po_", "po-"],
     [("siparis formu", 3), ("satin alma siparisi", 3), ("satinalma siparisi", 3), ("siparis no", 3),
      ("purchase order", 3), ("siparis tarihi", 2), ("siparis veren", 2), ("talep no", 1)]),
    ("sozlesme", "Sözleşme", ["sozlesme", "contract", "protokol", "agreement"],
     [("isbu sozlesme", 4), ("sozlesmenin konusu", 3), ("taraflar", 2), ("sozlesmenin suresi", 3), ("fesih", 2),
      ("yururluk", 2), ("ihtilaf", 2), ("yetkili mahkeme", 3), ("madde 1", 1), ("sozlesme", 1), ("protokol", 1)]),
    ("bordro", "Bordro", ["bordro", "maas", "payroll"],
     [("bordro", 3), ("brut ucret", 3), ("net ucret", 2), ("sgk isci payi", 3), ("gelir vergisi matrahi", 3),
      ("damga vergisi", 1), ("issizlik", 1), ("kesintiler toplami", 2), ("puantaj", 2)]),
    ("cv", "CV / Özgeçmiş", ["cv", "ozgecmis", "resume", "curriculum"],
     [("ozgecmis", 3), ("curriculum vitae", 3), ("is deneyimi", 2), ("deneyimler", 1), ("egitim bilgileri", 2),
      ("yetkinlikler", 2), ("referanslar", 2), ("askerlik durumu", 3), ("medeni durum", 2), ("yabanci dil", 1),
      ("work experience", 2), ("education", 1), ("skills", 1)]),
    ("dekont", "Dekont", ["dekont", "havale", "eft", "receipt"],
     [("dekont", 3), ("havale", 2), ("eft", 2), ("fast", 1), ("gonderen", 1), ("alici", 1), ("islem tarihi", 2),
      ("islem referans", 2), ("aciklama", 1), ("hesaptan", 1)]),
    ("ekstre", "Ekstre", ["ekstre", "statement"],
     [("hesap ekstresi", 3), ("kredi karti ekstresi", 3), ("donem borcu", 3), ("son odeme tarihi", 2),
      ("asgari odeme", 3), ("cari hesap ekstresi", 3), ("devreden bakiye", 2), ("ekstre", 2)]),
    ("beyanname", "Beyanname / Vergi", ["beyanname", "tahakkuk", "muhtasar"],
     [("beyanname", 3), ("tahakkuk fisi", 3), ("muhtasar", 3), ("kdv beyannamesi", 3), ("vergilendirme donemi", 2),
      ("vergi kimlik", 1), ("odenecek vergi", 2), ("gib", 1)]),
    ("defter", "e-Defter", ["yevmiye", "kebir", "edefter", "e-defter"],
     [("yevmiye", 3), ("defter-i kebir", 3), ("kebir", 2), ("e-defter", 3), ("berat", 1)]),
    ("tutanak", "Tutanak / Toplantı", ["tutanak", "toplanti"],
     [("tutanak", 3), ("toplanti", 2), ("gundem", 2), ("katilimcilar", 2), ("alinan kararlar", 3), ("karar no", 2)]),
    ("yazi", "Resmi yazı / Dilekçe", ["dilekce", "ust yazi", "yazi"],
     [("arz ederim", 3), ("geregini", 2), ("bilgilerinize", 2), ("sayi:", 2), ("konu:", 1), ("ilgi:", 2),
      ("dilekce", 3), ("saygilarimla", 1)]),
    ("sertifika", "Sertifika / Belge", ["sertifika", "certificate", "katilim belgesi"],
     [("sertifika", 3), ("katilim belgesi", 3), ("basariyla tamamla", 3), ("certificate", 3), ("bu belge", 1)]),
    ("makbuz", "Makbuz", ["makbuz", "pusula"],
     [("serbest meslek makbuzu", 4), ("tahsilat makbuzu", 4), ("gider pusulasi", 4), ("makbuz", 2), ("tahsil", 1)]),
]
DOC_LABEL = {k: lbl for k, lbl, _f, _c in DOC_TYPES}
_EDEFTER_NAME = re.compile(r"^(?:gib-)?\d{10,11}-\d{6}-(?:y|k|yb|kb|dr|ky)-\d+\.")


def classify_doc(name, ntext, ext):
    """(tur, puan) ya da (None, 0). Dosya adi + belgenin basi; e-fatura XML'leri kesin taninir."""
    head = (ntext or "")[:8000]
    if ext == "xml":
        if "<invoice" in head and "ubl" in head:
            return "fatura", 99
        if "despatchadvice" in head:
            return "irsaliye", 99
        if "xbrl" in head and ("yevmiye" in head or "ledger" in head or "gl-cor" in head):
            return "defter", 99
    nn = norm(name or "")
    if _EDEFTER_NAME.match(nn):  # GIB e-Defter adlandirmasi: VKN-YILAY-Y/K/YB/KB/DR-000000
        return "defter", 99
    if ext in TECH_EXT:  # kod/ayar dosyalari (html, js, json...) belge degil
        return None, 0
    best, bscore = None, 0
    for key, _lbl, fkw, ckw in DOC_TYPES:
        if key == "cv" and ext in ("xls", "xlsx", "xlsm", "csv"):
            continue  # CV tablo olmaz (personel listeleri CV sanilmasin)
        fn_hit = any(k in nn for k in fkw)
        strong = [w for k, w in ckw if w >= 3 and k in head]
        sc = (6 if fn_hit else 0) + sum(w for k, w in ckw if k in head)
        ok = (fn_hit and sc >= 7) or len(strong) >= 2 or (strong and sc >= 7)
        if ok and sc > bscore:
            best, bscore = key, sc
    return (best, bscore) if best else (None, 0)


_TC_RE = re.compile(r"(?<![\d.,])[1-9]\d{10}(?![\d.,]\d)")
_IBAN_RE = re.compile(r"(?<![A-Z0-9])TR\s?\d{2}(?:\s?\d{4}){5}\s?\d{2}(?!\d)", re.I)
_CARD_FMT_RE = re.compile(r"(?<![\d-])(?:\d{4}[ -]\d{4}[ -]\d{4}[ -]\d{4}|3[47]\d{2}[ -]\d{6}[ -]\d{5})(?![\d-])")
_CARD_RAW_RE = re.compile(r"(?<!\d)\d{15,16}(?!\d)")
_CARD_CTX = re.compile(r"kredi\s?kart|banka\s?kart|credit\s?card|card\s?(?:no|number)|visa|master\s?card|amex|troy", re.I)
ANALYSIS_VER = "4"  # kurallar degisince eski sonuclar yeniden hesaplansin
_PHONE_RE = re.compile(r"(?<![\d+])(?:\+90[\s-]?|0)5\d{2}[\s-]?\d{3}[\s-]?\d{2}[\s-]?\d{2}(?!\d)")
_TC_CTX = re.compile(r"t\.?\s?c\.?[\s:]|tckn|kimlik|identity|n[uü]fus", re.I)
_MAIL_RE = re.compile(r"[\w.+-]+@[\w-]+(?:\.[\w-]+)+")


def tc_ok(s):
    d = [int(c) for c in s]
    if len(d) != 11 or d[0] == 0 or len(set(d)) == 1:
        return False
    return (sum(d[0:9:2]) * 7 - sum(d[1:8:2])) % 10 == d[9] and sum(d[:10]) % 10 == d[10]


def iban_ok(s):
    s = re.sub(r"\s", "", s).upper()
    if len(s) != 26:
        return False
    n = "".join(str(int(c, 36)) for c in s[4:] + s[:4])
    return int(n) % 97 == 1


def luhn_ok(s):
    d = [int(c) for c in s][::-1]
    if len(set(d)) == 1:
        return False
    return sum(x if i % 2 == 0 else (x * 2 - 9 if x * 2 > 9 else x * 2) for i, x in enumerate(d)) % 10 == 0


def mask(s):
    s = re.sub(r"[\s-]", "", s)
    return s[:2] + "*" * (len(s) - 4) + s[-2:] if len(s) > 6 else "****"


def find_sensitive(text):
    """Belgedeki dogrulanmis kisisel veriler: {tur: [sayi, ornek_maskeli]}"""
    out = {}
    if not text:
        return out
    cands = {m.group() for m in _TC_RE.finditer(text)}
    tcs = {c for c in cands if tc_ok(c)}
    # Gercek TC sutunlarinda neredeyse hepsi dogrulanir; rastgele 11 haneli sayilarda ancak ~%1'i:
    if len(cands) >= 10 and len(tcs) < 0.5 * len(cands):
        tcs = set()
    elif 0 < len(tcs) <= 2 and not _TC_CTX.search(text):
        tcs = set()  # tek tuk ve "kimlik" gecmiyorsa tesaduf olabilir
    ibans = {re.sub(r"\s", "", m.group()).upper() for m in _IBAN_RE.finditer(text) if iban_ok(m.group())}
    cards = set()
    # Kart numarasi gercek belgelerde hep "kredi karti / Visa / Mastercard..." ile birlikte gecer; yan yana
    # Excel hucrelerindeki 4 haneli sayilar ("1000 2000 3000 4000") ya da cari/stok kart kodlari karismasin.
    raw = [(m.group(), m.start()) for m in list(_CARD_FMT_RE.finditer(text)) + list(_CARD_RAW_RE.finditer(text))
           if _CARD_CTX.search(text[max(0, m.start() - 80):m.start()])]
    for g, _pos in raw:
        dg = re.sub(r"\D", "", g)
        if re.match(r"4|5[1-5]|2[2-7]|3[47]|6(?:011|5)", dg) and luhn_ok(dg):
            cards.add(dg)
    phones = {re.sub(r"\D", "", m.group())[-10:] for m in _PHONE_RE.finditer(text)}
    mails = {m.group().lower() for m in _MAIL_RE.finditer(text)}
    for k, v in (("tc", tcs), ("iban", ibans), ("card", cards), ("phone", phones), ("mail", mails)):
        if v:
            out[k] = [len(v), mask(sorted(v)[0]) if k != "mail" else ""]
    return out


def kvkk_risk(kv):
    tc, ib, cd, ph, ml = (kv.get(k, [0])[0] for k in ("tc", "iban", "card", "phone", "mail"))
    if cd or tc >= 5 or (tc and ib) or ib >= 5:
        return 3
    if tc or ib:
        return 2
    if ph >= 3 or ml >= 20:
        return 1
    return 0


KNOWN_TOP = {"desktop", "documents", "downloads", "pictures", "music", "videos", "favorites", "links", "contacts",
             "searches", "saved games", "3d objects", "onedrive", "masaustu", "belgeler", "indirilenler", "resimler",
             "muzik", "videolar"}


class Engine:
    def __init__(self):
        db_init()
        self.q = queue.Queue()
        self.indexer = None
        self.cindexer = None
        self.scan = {"running": False, "count": 0, "error": None}
        self.cidx = {"running": False, "done": 0, "total": 0, "ready": 0}
        con = db_connect()
        self.total = con.execute("SELECT COUNT(*) FROM files").fetchone()[0]
        self.last = float(meta_get(con, "last_index", "0") or 0)
        con.close()
        try:
            cc = cdb_connect()
            self.cidx["ready"] = cc.execute("SELECT COUNT(*) FROM content WHERE length(ntext) > 0").fetchone()[0]
            cc.close()
        except sqlite3.Error:
            pass
        self.job = None
        self.job_lock = threading.Lock()
        self.last_ping = time.time()
        self.pinged = False
        self.bye = 0
        self._opened_cache = (0, {})
        self._opened_busy = True
        threading.Thread(target=self._refresh_opened, daemon=True).start()
        threading.Thread(target=self._pump, daemon=True).start()
        global MAX_RESULTS
        st = load_settings()
        MAX_RESULTS = int(st.get("max_results") or MAX_RESULTS)
        mode = st.get("scan_mode", "start")
        if mode == "start" or not self.total or (mode == "daily" and time.time() - self.last > 86400):
            self.start_index()
        elif st.get("content_on", True):
            self.start_content_index()  # tarama atlandi: yalnizca yeni belgeleri oku
        def _prune():
            try:
                c_ = db_connect()
                c_.execute("DELETE FROM events WHERE t < ?", (time.time() - 365 * 86400,))
                c_.commit()
                c_.close()
            except sqlite3.Error:
                pass
        threading.Thread(target=_prune, daemon=True).start()
        tm = threading.Timer(25, lambda: None if self.cidx.get("running") else self.start_analysis())
        tm.daemon = True
        tm.start()
        self.live = None
        if st.get("live_on", True):
            try:
                self.live = LiveWatcher(self)
            except Exception:
                self.live = None

    # ---- tarama
    def start_index(self):
        if self.indexer and self.indexer.is_alive():
            return
        self.scan.update(running=True, count=0, error=None)
        self.indexer = Indexer(active_drives() + net_roots(), self.q, net_roots())
        self.indexer.start()

    def _pump(self):
        while True:
            msg = self.q.get()
            k = msg[0]
            if k == "progress":
                self.scan["count"] = msg[1]
            elif k == "done":
                con = db_connect()
                self.total = con.execute("SELECT COUNT(*) FROM files").fetchone()[0]
                con.close()
                self.last = time.time()
                self.scan.update(running=False)
                _SPACE_CACHE.clear()
                if load_settings().get("content_on", True):
                    self.start_content_index()
                threading.Thread(target=self._warm, daemon=True).start()
            elif k == "net_offline":
                self.net_offline = msg[1]
            elif k == "index_error":
                self.scan.update(running=False, error=msg[1])
            elif k == "cidx":
                self.cidx.update(done=msg[1], total=msg[2])
            elif k == "cidx_done":
                self.cidx.update(running=False, ready=msg[1])
            elif k == "cidx_error":
                self.cidx.update(running=False)

    def _warm(self):
        """Disk alani ve indirme kaynaklari ilk tiklamada beklemesin."""
        try:
            Engine.space(None)
            for d in drives()[:2]:
                Engine.space(d)
            self.sources({})
            self._dupes({"loc": "all", "type": "all", "date": "", "size": "", "hide_sys": True, "q": ""})
        except Exception:
            pass

    def start_content_index(self):
        """Belge okumayi ayri, dusuk oncelikli bir surecte calistirir (arayuz akici kalsin)."""
        import sys
        if self.cindexer and self.cindexer.poll() is None:
            return
        if getattr(sys, "frozen", False):
            cmd = [sys.executable, "--icerik-tara"]
        else:
            cmd = [sys.executable, os.path.abspath(__file__), "--icerik-tara"]
        self.cidx.update(running=True, done=0, total=0)
        try:
            os.remove(CIDX_STATE)
        except OSError:
            pass
        try:
            self.cindexer = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                             stderr=subprocess.DEVNULL, creationflags=NO_WINDOW | 0x00004000)
        except OSError as e:
            self.cidx.update(running=False)
            self.scan["error"] = f"İçerik okuma başlatılamadı: {e}"

    def _refresh_cidx(self):
        if not self.cidx["running"]:
            return
        try:
            with open(CIDX_STATE, encoding="utf-8") as f:
                st = json.load(f)
        except (OSError, ValueError):
            st = {}
        if st.get("finished"):
            self.cidx.update(running=False, ready=st.get("ready", self.cidx["ready"]))
            self.start_analysis()  # yeni okunan belgelerin turu ve kisisel veri kontrolu
        elif "total" in st:
            self.cidx.update(done=st["done"], total=st["total"])
        if self.cindexer is not None and self.cindexer.poll() is not None and not st.get("finished"):
            self.cidx.update(running=False)

    def status(self):
        self._refresh_cidx()
        live = self.live.info() if getattr(self, "live", None) else {"n": 0, "on": False, "last": []}
        return {"scan": self.scan, "cidx": self.cidx, "total": self.total, "last": self.last, "live": live,
                "lowdisk": self.disk_warning(), "due": self.due_count()}

    def shutdown(self):
        ci = self.cindexer
        if ci and ci.poll() is None:
            try:  # yardimci surecleriyle (belge okuyucular, yazi tanima) birlikte kapat
                subprocess.run(["taskkill", "/PID", str(ci.pid), "/T", "/F"], capture_output=True,
                               creationflags=NO_WINDOW, timeout=10)
            except (OSError, subprocess.SubprocessError):
                pass
            try:
                ci.kill()
            except OSError:
                pass
        if self.job:
            self.job["cancel"].set()

    # ---- arama
    def search(self, p):
        with self.job_lock:
            if self.job:
                self.job["cancel"].set()
                self.job = None
        q = (p.get("q") or "").strip()
        ops = parse_ops(q)
        if p.get("smart", True) and q and p.get("mode") != "content" and not p.get("preset") and "*" not in q \
                and not ops["ops"]:
            sp = smart_parse(q)
            if sp["labels"]:
                p2 = dict(p, q=" ".join(sp["words"]), smart=False)
                for k in ("type", "loc", "size"):
                    if sp.get(k) and (p.get(k) in (None, "", "all")):
                        p2[k] = sp[k]
                if "from" in sp and not p.get("date"):
                    p2["from"], p2["to"] = sp["from"], sp["to"]
                if sp.get("preset"):
                    p2["preset"] = sp["preset"]
                res = self.search(p2)
                if res.get("job") or res.get("rows"):
                    res["smart"] = sp["labels"]
                    res["smart_q"] = p2["q"]
                    return res
                res = self.search(dict(p, smart=False))
                res["smart_failed"] = sp["labels"]
                return res
        if not has_query(p):
            return {"rows": [], "empty": True}
        if p.get("preset") == "dupes":
            groups = self.attach_marks(self._dupes(p))
            return {"rows": groups, "dupes": True, "partial": getattr(self, "dupe_partial", False)}
        if p.get("preset") == "opened":
            return {"rows": self.attach_marks(self._opened(p)), "opened": True}
        if p.get("preset") == "gone":
            return self.gone(p)
        if p.get("preset") == "frequent":
            return self.frequent(p)
        if p.get("preset") == "doctypes":
            return self.doctypes(p)
        if p.get("preset") == "kvkk":
            return self.kvkk(p)
        if p.get("preset") == "reminders":
            return self.reminders(p)
        if p.get("preset") == "similar":
            return self.similar(p)
        if p.get("preset") == "notes":
            return self.noted(p)
        if p.get("preset") == "sources":
            return self.sources(p)
        if p.get("preset") == "cleanup":
            return self.cleanup(p)
        sql, args, needles = build_query(p)
        if needles is None:
            con = db_connect()
            rows = con.execute(sql, args).fetchall()
            con.close()
            more = len(rows) > MAX_RESULTS
            out = [row_dict(r) for r in rows[:MAX_RESULTS]]
            if p.get("preset") == "day":
                for d in out:
                    h = datetime.fromtimestamp(d["mtime"]).hour
                    d["hdr"] = f"{h:02d}:00 – {h + 1:02d}:00"
            if q and not p.get("preset") and p.get("mode") != "content":
                have = {d["path"] for d in out}
                extra = [d for d in self.note_hits(q) if d["path"] not in have]
                for d in extra:
                    d["by_note"] = True
                out = extra + out
            res = {"rows": self.attach_marks(out), "more": more, "hl": spec_needles(ops)}
            if not out and q and not ops["ops"] and not p.get("preset"):
                res["suggest"] = self.suggest(q)
            return res
        job = {"id": secrets.token_hex(6), "rows": [], "i": 0, "total": 0, "done": False,
               "cancel": threading.Event(), "needles": needles}
        with self.job_lock:
            self.job = job
        threading.Thread(target=self._content_job, args=(job, sql, args), daemon=True).start()
        return {"job": job["id"], "hl": spec_needles(ops)}

    def _content_job(self, job, sql, args):
        try:
            con = db_connect()
            con.execute("ATTACH DATABASE ? AS cx", (CDB_PATH,))
            rows = con.execute(sql, args).fetchall()
            con.close()
        except sqlite3.Error as e:
            job.update(done=True, error=str(e))
            return
        rows.sort(key=lambda r: r[8] is None)
        job["total"] = len(rows)
        needles = job["needles"]
        cc = None
        for i, row in enumerate(rows):
            if job["cancel"].is_set():
                return
            r, cached = row[:8], row[8]
            if cached is not None:
                ok = bool(cached)
            elif r[2] in OCR_IMG:
                ok = False
            else:
                raw = file_text(r[0], r[2])
                t = norm(raw)
                ok = bool(t) and content_match(t, needles)
                if not r[7] and raw:
                    try:
                        cc = cc or cdb_connect()
                        cc.execute("INSERT OR REPLACE INTO content VALUES(?,?,?,?,?,?)",
                                   (r[0], r[5], r[4], "text", raw[:CONTENT_LIMIT], t[:CONTENT_LIMIT]))
                        cc.commit()
                    except sqlite3.Error:
                        pass
            if ok:
                job["rows"].append(row_dict(r))
                if len(job["rows"]) >= MAX_RESULTS:
                    break
            job["i"] = i + 1
        if cc:
            cc.close()
        job["i"] = job["total"]
        job["done"] = True

    # ---- yildiz ve etiketler
    @staticmethod
    def _marks():
        con = db_connect()
        try:
            return {r[0]: (r[1], r[2]) for r in con.execute("SELECT path, star, tags FROM marks")}
        finally:
            con.close()

    def attach_marks(self, rows):
        if not rows:
            return rows
        try:
            con = db_connect()
            paths = [d["path"] for d in rows]
            for i in range(0, len(paths), 900):
                ch = paths[i:i + 900]
                for pth, n in con.execute(f"SELECT path, n FROM runs WHERE path IN ({','.join('?' * len(ch))})", ch):
                    for d in rows:
                        if d["path"] == pth:
                            d["runs"] = n
            con.close()
        except sqlite3.Error:
            pass
        try:
            con = db_connect()
            keys = {(d["orig"] if d.get("del") and d.get("orig") else d["path"]): d for d in rows}
            kl = list(keys)
            for i in range(0, len(kl), 900):
                ch = kl[i:i + 900]
                for pth, kind, info, src, t in con.execute(
                        f"SELECT path, kind, info, src, MAX(t) FROM events WHERE path IN ({','.join('?' * len(ch))}) "
                        "GROUP BY path", ch):
                    keys[pth]["ev"] = {"kind": kind, "info": info, "src": src, "t": t}
            con.close()
        except sqlite3.Error:
            pass
        try:
            con = db_connect()
            con.execute("CREATE TABLE IF NOT EXISTS reminders(path TEXT PRIMARY KEY, due REAL, text TEXT, t REAL)")
            rmap = {r[0]: (r[1], r[2], r[3]) for r in con.execute("SELECT path, due, text, rep FROM reminders")}
            con.close()
            if rmap:
                for d in rows:
                    if d["path"] in rmap:
                        d["due"], d["rtext"], d["rep"] = rmap[d["path"]]
        except sqlite3.Error:
            pass
        try:
            con = db_connect()
            paths = [d["path"] for d in rows]
            nmap = {}
            for i in range(0, len(paths), 900):
                ch = paths[i:i + 900]
                nmap.update(con.execute(f"SELECT path, note FROM notes WHERE path IN ({','.join('?' * len(ch))})", ch))
            con.close()
            if nmap:
                for d in rows:
                    if d["path"] in nmap:
                        d["unote"] = nmap[d["path"]]
        except sqlite3.Error:
            pass
        mk = self._marks()
        if mk:
            for d in rows:
                m = mk.get(d["path"])
                if m:
                    d["star"] = bool(m[0])
                    d["tags"] = [t for t in (m[1] or "").split("|") if t]
        return rows

    @staticmethod
    def mark(path, star=None, tags=None):
        con = db_connect()
        try:
            cur = con.execute("SELECT star, tags FROM marks WHERE path=?", (path,)).fetchone() or (0, "")
            st = int(bool(star)) if star is not None else cur[0]
            tg = cur[1]
            if tags is not None:
                clean = []
                for t in tags:
                    t = re.sub(r"[|]", "", str(t)).strip()[:40]
                    if t and t.lower() not in [c.lower() for c in clean]:
                        clean.append(t)
                tg = ("|" + "|".join(clean) + "|") if clean else ""
            if not st and not tg:
                con.execute("DELETE FROM marks WHERE path=?", (path,))
            else:
                con.execute("INSERT OR REPLACE INTO marks(path, star, tags, t) VALUES(?,?,?,?)", (path, st, tg, time.time()))
            con.commit()
            return {"star": bool(st), "tags": [t for t in tg.split("|") if t]}
        finally:
            con.close()

    @staticmethod
    def tags():
        cnt = {}
        for star, tg in Engine._marks().values():
            for t in (tg or "").split("|"):
                if t:
                    cnt[t] = cnt.get(t, 0) + 1
        con = db_connect()
        try:
            stars = con.execute("SELECT COUNT(*) FROM marks WHERE star=1").fetchone()[0]
        finally:
            con.close()
        return {"tags": sorted(cnt.items(), key=lambda kv: (-kv[1], kv[0].lower())), "stars": stars}

    # ---- zaman tuneli
    @staticmethod
    def activity(days=91):
        since = (datetime.now() - timedelta(days=days)).replace(hour=0, minute=0, second=0).timestamp()
        con = db_connect()
        try:
            rows = con.execute("SELECT date(mtime,'unixepoch','localtime') d, COUNT(*) FROM files "
                               "WHERE is_dir=0 AND deleted=0 AND sys=0 AND mtime >= ? GROUP BY d", (since,)).fetchall()
        finally:
            con.close()
        return {"days": {d: n for d, n in rows}}

    # ---- ilgili dosyalar: diger surumler + ayni saatlerde degisenler
    def related(self, p):
        path, name, mtime = p.get("path"), p.get("name") or "", p.get("mtime") or 0
        ext = os.path.splitext(name)[1][1:].lower()
        kind = KIND_OF_EXT.get(ext)
        fam = sorted(TYPE_MAP.get(TYPE_KEYS.get(kind, ""), set()) or {ext}) if kind else [ext]
        stem = version_stem(name)
        versions = []
        con = db_connect()
        try:
            words = [w for w in stem.split() if len(w) >= 3] or ([stem] if stem else [])
            if words:
                key = max(words, key=len)
                rows = con.execute(
                    f"SELECT path,name,ext,is_dir,size,mtime,orig,deleted FROM files WHERE is_dir=0 AND "
                    f"(sys=0 OR deleted=1) AND instr(nname, ?) > 0 AND ext IN ({','.join('?' * len(fam))}) LIMIT 3000",
                    [key] + fam).fetchall()
                versions = [r for r in rows if r[0] != path and version_stem(r[1]) == stem]
                versions.sort(key=lambda r: -(r[5] or 0))
            near = []
            if mtime:
                near = con.execute(
                    "SELECT path,name,ext,is_dir,size,mtime,orig,deleted FROM files WHERE is_dir=0 AND deleted=0 AND sys=0 "
                    "AND mtime BETWEEN ? AND ? AND path <> ? ORDER BY abs(mtime - ?) LIMIT 30",
                    (mtime - 3 * 3600, mtime + 3 * 3600, path, mtime)).fetchall()
        finally:
            con.close()
        vd = [row_dict(r) for r in versions[:40]]
        newest_all = max([mtime] + [v["mtime"] or 0 for v in vd]) if vd else mtime
        return {"stem": stem, "versions": self.attach_marks(vd), "this_is_newest": (mtime or 0) >= newest_all,
                "near": self.attach_marks([row_dict(r) for r in near])}

    # ---- kaybolan dosyalar: neredeydi, nereye gitti?
    def gone(self, p):
        qn = norm((p.get("q") or "").strip())
        con = db_connect()
        try:
            g = con.execute("SELECT path, name, nname, ext, size, mtime, t FROM gone ORDER BY t DESC, mtime DESC "
                            "LIMIT 3000").fetchall()
            if qn:
                g = [r for r in g if all(w in r[2] for w in qn.split())]
            g = g[:600]
            moved, lost = [], []
            for path, name, nname, ext, size, mtime, t in g:
                hit = None
                if size and size > 0:
                    c = con.execute("SELECT path,name,ext,is_dir,size,mtime,orig,deleted,nname FROM files WHERE size=? "
                                    "AND ext=? AND is_dir=0 AND deleted=0 LIMIT 50", (size, ext)).fetchall()
                    same = [x for x in c if x[8] == nname] or [x for x in c if abs((x[5] or 0) - (mtime or 0)) < 2]
                    if same:
                        hit = same[0]
                if hit:
                    d = row_dict(hit)
                    d.update(was=os.path.dirname(path), was_name=name, gone_t=t,
                             renamed=hit[1] != name, hdr="Yeni yerini buldum — taşınmış ya da adı değişmiş")
                    moved.append(d)
                else:
                    lost.append(file_row(path, name, size, mtime, lost=True, gone_t=t,
                                         hdr="Bulunamadı — kalıcı silinmiş, USB'ye ya da buluta taşınmış olabilir"))
        finally:
            con.close()
        return {"rows": self.attach_marks(moved + lost), "special": "gone",
                "summary": {"moved": len(moved), "lost": len(lost)}}

    # ---- sik actiklarim (Neredeydi'den)
    def frequent(self, p):
        con = db_connect()
        try:
            rows = con.execute("SELECT f.path,f.name,f.ext,f.is_dir,f.size,f.mtime,f.orig,f.deleted,r.n,r.t FROM runs r "
                               "JOIN files f ON f.path = r.path WHERE f.deleted = 0 ORDER BY r.n DESC, r.t DESC "
                               "LIMIT 300").fetchall()
        finally:
            con.close()
        out = []
        for r in rows:
            d = row_dict(r[:8])
            d["runs"], d["last_run"] = r[8], r[9]
            out.append(d)
        return {"rows": self.attach_marks(out), "special": "frequent", "summary": {"n": len(out)}}

    # ---- yazim hatasi: "bunu mu demek istediniz?"
    def suggest(self, q):
        import difflib
        words = norm(q).split()
        if not words or len(words) > 4:
            return None
        vocab = getattr(self, "_vocab", None)
        if not vocab or vocab[0] != self.last:
            con = db_connect()
            try:
                v = set()
                for (nn,) in con.execute("SELECT nname FROM files WHERE deleted=0 AND sys=0"):
                    for w in re.split(r"[^0-9a-z]+", os.path.splitext(nn)[0]):
                        if len(w) >= 3 and not w.isdigit():
                            v.add(w)
            finally:
                con.close()
            by = {}
            for w in v:
                by.setdefault((w[0], len(w)), []).append(w)
            vocab = (self.last, v, by)
            self._vocab = vocab
        _, v, by = vocab
        out, changed = [], False
        for w in words:
            if w in v or len(w) < 3:
                out.append(w)
                continue
            cand = []
            for L in range(len(w) - 2, len(w) + 3):
                for ch in {w[0], w[1] if len(w) > 1 else w[0]}:
                    cand += by.get((ch, L), [])
            best = difflib.get_close_matches(w, cand, n=1, cutoff=0.78)
            if best:
                out.append(best[0])
                changed = True
            else:
                out.append(w)
        return " ".join(out) if changed else None

    # ---- nereden indirdim?
    def sources(self, p):
        paths = []
        for k in ("downloads", "desktop", "documents"):
            paths += location_paths(k) or []
        cond, args = under_any(paths)
        qn = norm((p.get("q") or "").strip())
        con = db_connect()
        try:
            rows = con.execute(f"SELECT path,name,ext,is_dir,size,mtime,orig,deleted FROM files WHERE is_dir=0 AND "
                               f"deleted=0 AND {cond} ORDER BY mtime DESC LIMIT 6000", args).fetchall()
        finally:
            con.close()
        groups, t0 = {}, time.time()
        for r in rows:
            if time.time() - t0 > 15:
                break
            ck = _ZONE_CACHE.get(r[0])
            if ck and ck[0] == r[5]:
                z = ck[1]
            else:
                z = zone_info(r[0])
                _ZONE_CACHE[r[0]] = (r[5], z)
            if not z:
                continue
            if qn and not all(w in norm(r[1] + " " + z["site"]) for w in qn.split()):
                continue
            d = row_dict(r)
            d["site"], d["url"] = z["site"], z["url"]
            groups.setdefault(z["site"], []).append(d)
        order = sorted(groups.items(), key=lambda kv: (kv[0].startswith("İnternet ("), -len(kv[1])))
        out = []
        for site, lst in order:
            for d in lst[:300]:
                d["hdr"] = f"{site} · {len(lst)} dosya"
                out.append(d)
        return {"rows": self.attach_marks(out), "special": "sources",
                "summary": {"sites": len(groups), "files": sum(len(v) for v in groups.values())}}

    # ---- temizlik: bos klasorler + bozuk kisayollar
    def cleanup(self, p):
        con = db_connect()
        try:
            dirs = con.execute(
                "SELECT d.path, d.mtime FROM files d WHERE d.is_dir=1 AND d.deleted=0 AND d.sys=0 AND NOT EXISTS ("
                "SELECT 1 FROM files c WHERE c.path COLLATE NOCASE > d.path || '\\' "
                "AND c.path COLLATE NOCASE < d.path || ']')").fetchall()
            lnks = con.execute("SELECT path,name,ext,is_dir,size,mtime,orig,deleted FROM files WHERE ext='lnk' AND "
                               "deleted=0 AND is_dir=0 AND sys=0").fetchall()
        finally:
            con.close()
        roots = {d.upper() for d in drives()}
        home_l = HOME.lower()
        empty = []
        for path, mtime in dirs:
            pl = path.lower()
            par = os.path.dirname(pl)
            if par == home_l or len(par) <= 3 or norm(os.path.basename(path)) in KNOWN_TOP:
                continue
            if os.path.dirname(par) == home_l and norm(os.path.basename(par)).startswith("onedrive"):
                continue
            try:
                inside = [e.name.lower() for e in os.scandir(path)]
            except OSError:
                continue
            if any(n not in ("desktop.ini", "thumbs.db") for n in inside):
                continue
            empty.append(file_row(path, os.path.basename(path), -1, mtime, dir=True, kind="dir",
                                  hdr="Boş klasörler — içinde hiçbir şey yok", grpsel=True))
            if len(empty) >= 2000:
                break
        broken = []
        for r in lnks:
            t = lnk_target(r[0])
            if not t or len(t) < 3 or t[1] != ":" or t[:3].upper() not in roots or "�" in t or "?" in t:
                continue  # ag / takili olmayan USB: karar veremeyiz
            if os.path.exists(t):
                continue
            d = row_dict(r)
            d.update(target=t, hdr="Bozuk kısayollar — gösterdikleri dosya ya da program artık yok", grpsel=True)
            broken.append(d)
        temp = [file_row(p_, n_, s_, m_, dir=d_, kind="dir" if d_ else KIND_OF_EXT.get(os.path.splitext(n_)[1][1:].lower(), "file"),
                         hdr="Geçici dosyalar — programların bırakıp unuttuğu, 3 günden eski (Windows Temp klasörü)",
                         grpsel=True) for p_, n_, s_, m_, d_ in temp_items()]
        temp.sort(key=lambda d: -(d["size"] or 0))
        return {"rows": temp + broken + empty, "special": "cleanup",
                "summary": {"empty": len(empty), "broken": len(broken), "temp": len(temp),
                            "temp_size": sum(max(0, d["size"] or 0) for d in temp)}}

    # ---- klasor karsilastirma (yedek kontrolu)
    @staticmethod
    def compare(a, b):
        if not a or not b or not os.path.isdir(a) or not os.path.isdir(b):
            return {"error": "Klasörlerden biri bulunamadı."}
        na, nb = os.path.normcase(os.path.abspath(a)), os.path.normcase(os.path.abspath(b))
        if na == nb or na.startswith(nb.rstrip("\\") + "\\") or nb.startswith(na.rstrip("\\") + "\\"):
            return {"error": "Biri diğerinin içinde olan klasörler karşılaştırılamaz; iki ayrı klasör seçin."}
        dl = time.time() + 60
        A, pa = walk_files(a, deadline=dl)
        B, pb = walk_files(b, deadline=dl)
        b_by = {}
        for rel, (p_, n_, s_, m_) in B.items():
            b_by.setdefault((n_.lower(), s_), p_)
        a_by = {(n_.lower(), s_) for (p_, n_, s_, m_) in A.values()}
        missing, changed, elsewhere, only_b, same = [], [], 0, [], 0
        for rel, (p_, n_, s_, m_) in A.items():
            o = B.get(rel)
            if o:
                if o[2] != s_ or m_ - o[3] > 2:
                    newer = "Asıl klasördeki daha yeni" if m_ > o[3] else "Boyutları farklı"
                    changed.append(file_row(p_, n_, s_, m_, other=o[0], note=newer, grpsel=True,
                                            hdr="Değişmiş — yedekteki kopya güncel değil"))
                else:
                    same += 1
            elif (n_.lower(), s_) in b_by:
                elsewhere += 1
            else:
                missing.append(file_row(p_, n_, s_, m_, grpsel=True, hdr="Yedekte YOK — sadece asıl klasörde"))
        for rel, (p_, n_, s_, m_) in B.items():
            if rel not in A and (n_.lower(), s_) not in a_by:
                only_b.append(file_row(p_, n_, s_, m_, grpsel=True, hdr="Sadece yedekte var — asıl klasörde yok"))
        for lst in (missing, changed, only_b):
            lst.sort(key=lambda d: d["path"].lower())
        rows = missing[:3000] + changed[:3000] + only_b[:3000]
        return {"rows": rows, "special": "compare", "partial": pa or pb,
                "summary": {"a": len(A), "b": len(B), "missing": len(missing), "changed": len(changed),
                            "only_b": len(only_b), "same": same, "elsewhere": elsewhere,
                            "missing_size": sum(d["size"] for d in missing)}}

    @staticmethod
    def open_map(lat, lon):
        import webbrowser
        lat, lon = float(lat), float(lon)
        webbrowser.open(f"https://www.openstreetmap.org/?mlat={lat:.6f}&mlon={lon:.6f}#map=16/{lat:.6f}/{lon:.6f}")
        return {"ok": True}

    def counts(self, p):
        """Bulunan sonuclarin turlere gore sayisi (tur cipleri icin)."""
        if p.get("mode") == "content" or p.get("preset") in ("opened", "dupes") or not has_query(dict(p, type="all")):
            return {}
        sql, args, _ = build_query(dict(p, type="all", _count=True))
        con = db_connect()
        try:
            rows = con.execute(sql, args).fetchall()
        finally:
            con.close()
        out = {"all": 0}
        for is_dir, ext, n in rows:
            k = "dir" if is_dir else KIND_OF_EXT.get(ext)
            out["all"] += n
            if k:
                out[k] = out.get(k, 0) + n
        return out

    def _dupes(self, p):
        """Ayni icerikli dosyalar: once ayni boyuttakiler, sonra bas/son 64 KB ozeti karsilastirilir."""
        key = json.dumps({k: p.get(k) for k in ("type", "loc", "date", "size", "hide_sys", "q")}, sort_keys=True)
        ck = getattr(self, "_dupe_cache", None)
        if ck and ck[0] == key and time.time() - ck[1] < 300:
            return ck[2]
        where, args = build_query(dict(p, preset=None, q="", mode="name", show_del=False, _where=True))
        junk = sorted(DUPE_SKIP_EXT)
        where = list(where) + ["is_dir=0", "deleted=0", "size >= 102400", "nname NOT LIKE 'ntuser%'",
                               f"ext NOT IN ({','.join('?' * len(junk))})"]
        args = list(args) + junk
        con = db_connect()
        try:
            sizes = con.execute(f"SELECT size, COUNT(*) c FROM files WHERE {' AND '.join(where)} "
                                f"GROUP BY size HAVING c BETWEEN 2 AND 60 ORDER BY size DESC LIMIT 1500", args).fetchall()
            cands, budget = [], 2500
            for size, c in sizes:
                if budget <= 0:
                    break
                rows = con.execute(f"SELECT path,name,ext,is_dir,size,mtime,orig,deleted FROM files "
                                   f"WHERE {' AND '.join(where)} AND size = ?", args + [size]).fetchall()
                cands.append(rows)
                budget -= len(rows)
        finally:
            con.close()

        # Daha once hesaplanan ozetler saklanir: sonraki aramalar diske dokunmadan aninda biter.
        try:
            hc = cdb_connect()
            hc.execute("CREATE TABLE IF NOT EXISTS hashes(hpath TEXT PRIMARY KEY, hmtime REAL, hsize INTEGER, h TEXT)")
        except sqlite3.Error:
            hc = None
        t_end = time.time() + 20  # ilk seferde cok sayida dosya okunacaksa en fazla 20 sn ugras
        self.dupe_partial = False

        def quick_hash(path, size, mtime):
            if hc is not None:
                r = hc.execute("SELECT h FROM hashes WHERE hpath=? AND hmtime=? AND hsize=?", (path, mtime, size)).fetchone()
                if r:
                    return r[0]
            if time.time() > t_end:
                self.dupe_partial = True
                raise OSError("zaman siniri")
            h = quick_hash_file(path, size)
            if hc is not None:
                hc.execute("INSERT OR REPLACE INTO hashes VALUES(?,?,?,?)", (path, mtime, size, h))
            return h

        def quick_hash_file(path, size):
            h = hashlib.md5(str(size).encode())
            with open(path, "rb") as f:
                h.update(f.read(65536))
                if size > 131072:
                    f.seek(size - 65536)
                    h.update(f.read(65536))
            return h.hexdigest()

        groups = []
        for rows in cands:
            by = {}
            for r in rows:
                try:
                    by.setdefault(quick_hash(r[0], r[4], r[5]), []).append(r)
                except OSError:
                    continue
            for g in by.values():
                if len(g) > 1:
                    g.sort(key=lambda r: -(r[5] or 0))
                    groups.append(g)
        if hc is not None:
            hc.commit()
            hc.close()
        groups.sort(key=lambda g: -(g[0][4] * (len(g) - 1)))
        out = []
        for gi, g in enumerate(groups[:400]):
            waste = g[0][4] * (len(g) - 1)
            for j, r in enumerate(g):
                d = row_dict(r)
                d.update(grp=gi, grpn=len(g), waste=waste, newest=(j == 0))
                out.append(d)
        if not self.dupe_partial:
            self._dupe_cache = (key, time.time(), out)
        return out

    def poll_job(self, jid, offset):
        job = self.job
        if not job or job["id"] != jid:
            return {"done": True, "rows": [], "gone": True}
        return {"done": job["done"], "rows": self.attach_marks(job["rows"][offset:]), "i": job["i"], "total": job["total"],
                "error": job.get("error")}

    def _opened(self, p):
        ts, data = self._opened_cache
        if not data:
            self._refresh_opened()
            ts, data = self._opened_cache
        elif time.time() - ts > 30 and not self._opened_busy:
            # eski liste hemen gosterilir, yenisi arka planda hazirlanir (PowerShell ~1 sn surer)
            self._opened_busy = True
            threading.Thread(target=self._refresh_opened, daemon=True).start()
        words = norm(p.get("q") or "").split()
        tsel = TYPE_MAP.get(TYPE_KEYS.get(p.get("type") or "all", "Tümü"))
        out, seen = [], set()
        for path, t in sorted(data.items(), key=lambda kv: -kv[1]):
            key = os.path.normcase(path)
            if key in seen:
                continue
            seen.add(key)
            try:
                st = os.stat(path)
            except OSError:
                continue
            name = os.path.basename(path.rstrip("\\")) or path
            is_dir = os.path.isdir(path)
            ext = "" if is_dir else os.path.splitext(name)[1][1:].lower()
            if words and not all(w in norm(name) for w in words):
                continue
            if tsel == "__DIR__" and not is_dir or isinstance(tsel, set) and ext not in tsel:
                continue
            out.append(row_dict((path, name, ext, int(is_dir), -1 if is_dir else st.st_size, t, None, 0)))
        return out

    def _refresh_opened(self):
        try:
            self._opened_cache = (time.time(), recent_opened())
        finally:
            self._opened_busy = False

    # ---- onizleme
    def preview(self, p):
        res = self._preview(p)
        path, ext = p["path"], (p.get("ext") or "").lower()
        if p.get("dir") or p.get("del") or not isinstance(res, dict):
            return res
        try:
            z = zone_info(path)
            if z:
                res["src"] = z
            if ext in ("jpg", "jpeg", "tif", "tiff"):
                ph = exif_info(path)
                if ph:
                    res["photo"] = ph
            try:
                cc = cdb_connect()
                mr = cc.execute("SELECT dtype, kv FROM docmeta WHERE path=?", (path,)).fetchone()
                cc.close()
                if mr and mr[0]:
                    res["dtype"] = DOC_LABEL.get(mr[0], mr[0])
                if mr and mr[1]:
                    res["kvkk"] = {k: v for k, v in json.loads(mr[1]).items() if k in ("tc", "iban", "card", "phone")}
            except sqlite3.Error:
                pass
            if ext in ("docx", "docm", "dotx", "xlsx", "xlsm", "pptx", "pptm"):
                oi = office_info(path)
                if oi:
                    res["office"] = oi
            if ext == "lnk":
                t = lnk_target(path)
                if t:
                    res["lnk"] = {"target": t, "ok": os.path.exists(t)}
        except Exception:
            pass
        return res

    def _preview(self, p):
        path, ext = p["path"], (p.get("ext") or "").lower()
        needles = [norm(w) for w in p.get("needles") or [] if w and "*" not in w]
        res = {"kind": "none"}
        if p.get("dir"):
            if p.get("del"):
                return res
            try:
                items = sorted(os.scandir(path), key=lambda e: (not e.is_dir(), e.name.lower()))
                lo = path.rstrip("\\") + "\\"
                con = db_connect()
                try:
                    tot = con.execute("SELECT COALESCE(SUM(size),0), COUNT(*) FROM files WHERE is_dir=0 AND deleted=0 AND "
                                      "path COLLATE NOCASE >= ? AND path COLLATE NOCASE < ?", (lo, lo[:-1] + "]")).fetchone()
                finally:
                    con.close()
                return {"kind": "dir", "count": len(items), "total": tot[0], "files": tot[1],
                        "items": [{"name": e.name, "dir": e.is_dir()} for e in items[:400]]}
            except OSError as e:
                return {"kind": "error", "text": f"Klasör okunamadı: {e}"}
        c = cached_text(path, p.get("mtime"), p.get("size"))
        if ext in BROWSER_IMG or ext in {"tif", "tiff"}:
            res = {"kind": "image", "url": file_url(path)}
            if c and (c[0] or "").strip():
                res["text"], res["ocr"] = c[0].strip()[:8000], True
            return res
        if ext == "zip":
            try:
                with zipfile.ZipFile(path) as z:
                    infos = z.infolist()
                    items = []
                    for zi in infos[:400]:
                        name = zi.filename
                        if not zi.flag_bits & 0x800:  # eski Turkce zip'ler: DOS kod sayfasi
                            try:
                                name = name.encode("cp437").decode("cp857")
                            except (UnicodeEncodeError, UnicodeDecodeError):
                                pass
                        items.append({"name": name, "size": zi.file_size, "dir": zi.is_dir()})
                    return {"kind": "zip", "count": len(infos), "items": items,
                            "total": sum(zi.file_size for zi in infos)}
            except (OSError, zipfile.BadZipFile, RuntimeError) as e:
                return {"kind": "error", "text": f"Arşiv okunamadı: {e}"}
        if ext in VIDEO_EXT:
            return {"kind": "video", "url": file_url(path)}
        if ext in AUDIO_EXT:
            return {"kind": "audio", "url": file_url(path)}
        table = None
        if ext in ("xlsx", "xlsm", "csv", "tsv"):
            try:
                table = table_preview(path, ext)
            except Exception:
                table = None
        if ext in CONTENT_EXT:
            t = c[0] if c and c[0] else file_text(path, ext)
            ocr = bool(c and c[1] == "ocr")
            t = re.sub(r"\n\s*\n+", "\n\n", t or "").strip()
            start = 0
            if t:
                nt = norm(t)
                for n in needles:
                    k = nt.find(n)
                    if k >= 0:
                        start = max(0, t.rfind("\n", 0, max(0, k - 300)) + 1)
                        break
            res = {"kind": "text", "text": ("…\n" if start else "") + t[start:start + 8000], "ocr": ocr}
            if t and needles:
                hits, total = [], 0
                spans = []
                for n_ in needles:
                    k = nt.find(n_)
                    while k >= 0:
                        total += 1
                        spans.append(k)
                        k = nt.find(n_, k + len(n_))
                spans.sort()
                last = -1000
                for k in spans:
                    if k - last < 120:
                        continue
                    a = max(0, k - 90)
                    b = min(len(t), k + 140)
                    hits.append(("…" if a else "") + re.sub(r"\s+", " ", t[a:b]).strip() + ("…" if b < len(t) else ""))
                    last = k
                    if len(hits) >= 40:
                        break
                res["hits"], res["nhits"] = hits, total
            if ext == "pdf":
                res["url"] = file_url(path)
            if table and table.get("rows"):
                res["table"] = table
            return res
        return res

    # ---- eylemler
    @staticmethod
    def open(paths):
        errs = []
        try:  # Neredeydi'den kac kez acildi (sik acilanlar ustte cikar)
            con = db_connect()
            now = time.time()
            for pth in paths[:20]:
                con.execute("INSERT INTO runs(path, n, t) VALUES(?, 1, ?) ON CONFLICT(path) DO UPDATE SET "
                            "n = n + 1, t = excluded.t", (pth, now))
            con.commit()
            con.close()
        except sqlite3.Error:
            pass
        for pth in paths[:20]:
            if not os.path.exists(pth):
                errs.append(f"Artık yerinde değil: {pth}")
                continue
            try:
                os.startfile(pth)
            except OSError as e:
                errs.append(str(e))
        return {"errors": errs}

    @staticmethod
    def reveal(items):
        for it in items[:20]:
            pth = it.get("path")
            if it.get("del"):
                os.startfile("shell:RecycleBinFolder")
            elif pth and os.path.exists(pth):
                subprocess.Popen(f'explorer /select,"{pth}"')
            elif pth and os.path.isdir(os.path.dirname(pth)):
                os.startfile(os.path.dirname(pth))
        return {}

    @staticmethod
    def restore(items):
        done, errs = [], []
        con = db_connect()
        for it in items:
            rpath, orig = it.get("path"), it.get("orig")
            if not rpath or not orig or "$Recycle.Bin".lower() not in rpath.lower():
                continue
            try:
                dest = orig
                if os.path.exists(dest):
                    base, e = os.path.splitext(orig)
                    k = 1
                    while os.path.exists(dest):
                        dest = f"{base} (geri yüklendi{'' if k == 1 else ' ' + str(k)}){e}"
                        k += 1
                os.makedirs(os.path.dirname(dest), exist_ok=True)
                shutil.move(rpath, dest)
                try:
                    os.remove(os.path.join(os.path.dirname(rpath), "$I" + os.path.basename(rpath)[2:]))
                except OSError:
                    pass
                st = os.stat(dest)
                nm = os.path.basename(dest)
                con.execute("DELETE FROM files WHERE path=?", (rpath,))
                con.execute("INSERT OR REPLACE INTO files (path,name,nname,npath,ext,is_dir,size,mtime,gen,orig,deleted,sys) VALUES(?,?,?,?,?,?,?,?,?,?,0,?)",
                            (dest, nm, norm(nm), norm(dest), os.path.splitext(nm)[1][1:].lower(),
                             int(os.path.isdir(dest)), -1 if os.path.isdir(dest) else st.st_size, st.st_mtime, -1, None,
                             is_sys(norm(dest))))
                con.commit()
                done.append(dest)
            except OSError as e:
                errs.append(f"{os.path.basename(orig)}: {e}")
        con.close()
        return {"done": done, "errors": errs}

    @staticmethod
    def untrash(paths):
        """Az once cope atilanlari Geri Donusum Kutusu'nda bulup asil yerlerine dondurur."""
        want = {pth.lower(): pth for pth in paths if pth}
        found = {}
        roots = {os.path.splitdrive(pth)[0] + "\\" for pth in want.values()}
        for root in roots:
            try:
                sids = [x.path for x in os.scandir(os.path.join(root, "$Recycle.Bin")) if x.is_dir()]
            except OSError:
                continue
            for sid in sids:
                try:
                    ents = [x for x in os.scandir(sid) if x.name.startswith("$I")]
                except OSError:
                    continue
                for e in ents:
                    try:
                        orig, size, ts = parse_recycle_info(e.path)
                    except (OSError, struct.error):
                        continue
                    k = (orig or "").lower()
                    if k in want:
                        rp = os.path.join(sid, "$R" + e.name[2:])
                        if os.path.exists(rp) and (k not in found or ts > found[k][1]):
                            found[k] = (rp, ts, orig)
        res = Engine.restore([{"path": v[0], "orig": v[2]} for v in found.values()])
        _SPACE_CACHE.clear()
        res["missing"] = [want[k] for k in want if k not in found]
        return res

    @staticmethod
    def trash(paths):
        """Dosyalari Geri Donusum Kutusu'na gonderir (geri alinabilir). Sistem dosyalarina dokunmaz."""
        import ctypes
        from ctypes import wintypes

        class SHFILEOPSTRUCTW(ctypes.Structure):
            _fields_ = [("hwnd", wintypes.HWND), ("wFunc", wintypes.UINT), ("pFrom", wintypes.LPCWSTR),
                        ("pTo", wintypes.LPCWSTR), ("fFlags", ctypes.c_ushort), ("fAnyOperationsAborted", wintypes.BOOL),
                        ("hNameMappings", ctypes.c_void_p), ("lpszProgressTitle", wintypes.LPCWSTR)]

        FO_DELETE = 3
        flags = 0x40 | 0x10 | 0x04 | 0x400 | 0x4000  # geri alinabilir, sessiz, kalici silinecekse UYAR
        done, errs = [], []
        con = db_connect()
        for pth in paths[:500]:
            nm = os.path.basename(pth.rstrip("\\")) or pth
            if not pth or not os.path.exists(pth):
                errs.append(f"{nm}: artık yerinde değil")
                continue
            if len(pth) <= 3 or "$recycle.bin" in pth.lower() or (is_sys(norm(pth)) and not in_temp(pth)):
                errs.append(f"{nm}: sistem/program dosyası, güvenlik için silinmedi")
                continue
            root = os.path.splitdrive(pth)[0] + "\\"
            if ctypes.windll.kernel32.GetDriveTypeW(root) != 3:
                errs.append(f"{nm}: USB/çıkarılabilir diskteki dosyalar çöp kutusuna gidemez, silinmedi")
                continue
            op = SHFILEOPSTRUCTW()
            op.wFunc = FO_DELETE
            op.pFrom = pth + "\0"
            op.fFlags = flags
            r = ctypes.windll.shell32.SHFileOperationW(ctypes.byref(op))
            if r == 0 and not op.fAnyOperationsAborted and not os.path.exists(pth):
                done.append(pth)
                con.execute("DELETE FROM files WHERE path = ? OR path LIKE ? ESCAPE '|'",
                            (pth, like_escape(pth) + "\\%"))
            else:
                errs.append(f"{nm}: silinemedi (açık olabilir ya da iptal edildi)")
        con.commit()
        con.close()
        _SPACE_CACHE.clear()
        return {"done": done, "errors": errs}

    @staticmethod
    def copy_files(paths):
        """Dosyalarin kendisini panoya kopyalar: WhatsApp, e-posta, Masaustu'ne Ctrl+V ile yapistirilabilir."""
        paths = [x for x in paths[:100] if x and os.path.exists(x)]
        if not paths:
            return {"ok": False}
        script = write_script("panoya.ps1", "param([Parameter(ValueFromRemainingArguments=$true)][string[]]$p)\n"
                                            "Set-Clipboard -LiteralPath $p\n")
        r = subprocess.run(["powershell", "-NoProfile", "-STA", "-ExecutionPolicy", "Bypass", "-File", script] + paths,
                           capture_output=True, creationflags=NO_WINDOW, timeout=30)
        return {"ok": r.returncode == 0, "count": len(paths)}

    @staticmethod
    def space(path):
        """Bir klasorde (ya da diskte) en cok yer kaplayan alt klasor ve dosyalar."""
        key = (path or "").lower()
        hit = _SPACE_CACHE.get(key)
        if hit and time.time() - hit[0] < 600:
            return hit[1]
        res = Engine._space(path)
        _SPACE_CACHE[key] = (time.time(), res)
        return res

    @staticmethod
    def _space(path):
        if not path:
            items = []
            for d in drives():
                try:
                    total, used, free = shutil.disk_usage(d)
                except OSError:
                    continue
                items.append({"name": f"Disk {d[0]}:", "path": d, "size": used, "total": total, "free": free,
                              "dir": True, "drive": True})
            for key, label in (("desktop", "Masaüstü"), ("documents", "Belgeler"), ("downloads", "İndirilenler"),
                               ("pictures", "Resimler")):
                p0 = location_paths(key)[0]
                if os.path.isdir(p0):
                    items.append({"name": label, "path": p0, "dir": True, "size": None})
            con = db_connect()
            for it in items:
                if it["size"] is None:
                    lo = it["path"].rstrip("\\") + "\\"
                    it["size"] = con.execute("SELECT COALESCE(SUM(size),0) FROM files WHERE is_dir=0 AND deleted=0 AND "
                                             "path COLLATE NOCASE >= ? AND path COLLATE NOCASE < ?",
                                             (lo, lo[:-1] + "]")).fetchone()[0]
            con.close()
            return {"path": None, "items": items}
        lo = path.rstrip("\\") + "\\"
        hi = lo[:-1] + "]"
        con = db_connect()
        n = len(lo)
        # alt klasor/dosya bazinda toplama SQLite icinde (Python'a 270 bin satir tasimadan)
        rows = con.execute(
            "SELECT substr(rest, 1, CASE WHEN k > 0 THEN k - 1 ELSE length(rest) END) part, "
            "SUM(CASE WHEN is_dir=0 THEN size ELSE 0 END), SUM(CASE WHEN is_dir=0 THEN 1 ELSE 0 END), "
            "MAX(CASE WHEN is_dir=1 OR k > 0 THEN 1 ELSE 0 END) "
            "FROM (SELECT substr(path, ?) rest, instr(substr(path, ?), '\\') k, is_dir, size FROM files "
            "WHERE deleted=0 AND path COLLATE NOCASE >= ? AND path COLLATE NOCASE < ?) GROUP BY part",
            (n + 1, n + 1, lo, hi)).fetchall()
        con.close()
        items = [{"name": k, "path": lo + k, "size": sz or 0, "files": nf or 0, "dir": bool(isd)}
                 for k, sz, nf, isd in rows if k]
        con = db_connect()
        try:
            ext_rows = con.execute("SELECT ext, SUM(size), COUNT(*) FROM files WHERE is_dir=0 AND deleted=0 AND "
                                   "path COLLATE NOCASE >= ? AND path COLLATE NOCASE < ? GROUP BY ext || ''",
                                   (lo, hi)).fetchall()
        finally:
            con.close()
        types = {}
        for e_, sz, nf in ext_rows:
            k = KIND_OF_EXT.get(e_ or "", "file")
            t_ = types.setdefault(k, [0, 0])
            t_[0] += sz or 0
            t_[1] += nf
        types = sorted(([k, v[0], v[1]] for k, v in types.items()), key=lambda x: -x[1])
        items.sort(key=lambda x: -x["size"])
        total = sum(x["size"] for x in items)
        parent = os.path.dirname(path.rstrip("\\")) if len(path.rstrip("\\")) > 2 else None
        if parent and len(parent) == 2:
            parent += "\\"
        return {"path": lo if len(lo) > 3 else path, "parent": parent, "total": total,
                "count": len(items), "items": items[:120], "types": types}

    # ---- yeni araclar: paketle, topla, birlestir, yeniden adlandir, not
    def _touch(self, paths):
        """Uygulamanin kendi yaptigi degisiklikler listeye hemen islensin."""
        try:
            self.live.apply(set(paths), count=False)
        except Exception:
            pass

    @staticmethod
    def _repath(con, pairs):
        for old, new in pairs:
            for t in ("marks", "notes", "runs", "reminders"):
                try:
                    con.execute(f"UPDATE OR REPLACE {t} SET path=? WHERE path=?", (new, old))
                except sqlite3.Error:
                    pass

    def zip_files(self, paths):
        paths = [p for p in paths if p and os.path.exists(p)]
        if not paths:
            return {"ok": False, "error": "Paketlenecek dosya yok"}
        first = os.path.splitext(os.path.basename(paths[0].rstrip("\\")))[0]
        label = first if len(paths) == 1 else f"{first} ve {len(paths) - 1} dosya"
        dst = unique_target(out_folder(), f"{label[:60]}.zip")
        used, count = set(), 0
        with zipfile.ZipFile(dst, "w", zipfile.ZIP_DEFLATED, compresslevel=6) as z:
            def put(src, arc):
                nonlocal count
                a, i = arc, 2
                while a.lower() in used:
                    b, e = os.path.splitext(arc)
                    a, i = f"{b} ({i}){e}", i + 1
                used.add(a.lower())
                ext = os.path.splitext(src)[1][1:].lower()
                try:
                    z.write(src, a, zipfile.ZIP_STORED if ext in STORE_EXT else zipfile.ZIP_DEFLATED)
                    count += 1
                except OSError:
                    pass
            for p in paths:
                if os.path.isdir(p):
                    top = os.path.basename(p.rstrip("\\")) or "klasor"
                    for fp, _fn, _s, _m, isd in walk_entries(p, 50000):
                        if not isd:
                            put(fp, os.path.join(top, os.path.relpath(fp, p)))
                else:
                    put(p, os.path.basename(p))
        self._touch([dst])
        self.copy_files([dst])
        return {"ok": True, "path": dst, "size": os.path.getsize(dst), "count": count}

    def gather(self, paths, dest, move):
        if not dest or not os.path.isdir(dest):
            return {"done": [], "errors": ["Klasör seçilmedi"]}
        done, errs = [], []
        for p in paths:
            if not p or not os.path.exists(p):
                continue
            if os.path.normcase(os.path.dirname(p.rstrip("\\"))) == os.path.normcase(dest.rstrip("\\")):
                continue  # zaten orada
            if os.path.isdir(p) and os.path.normcase(dest).startswith(os.path.normcase(p.rstrip("\\")) + "\\"):
                errs.append(f"{os.path.basename(p)}: klasör kendi içine taşınamaz")
                continue
            t = unique_target(dest, os.path.basename(p.rstrip("\\")))
            try:
                if move:
                    shutil.move(p, t)
                elif os.path.isdir(p):
                    shutil.copytree(p, t)
                else:
                    shutil.copy2(p, t)
                done.append([p, t])
            except OSError as e:
                errs.append(f"{os.path.basename(p)}: {e.strerror or e}")
        if move and done:
            con = db_connect()
            self._repath(con, done)
            con.commit()
            con.close()
        self._touch([x for pr in done for x in pr])
        return {"done": done, "errors": errs, "dest": dest}

    def move_back(self, pairs, cleanup=None):
        """Toplamayi geri al: tasinanlari eski yerlerine geri goturur."""
        done, errs = [], []
        for src, now in pairs:
            if not os.path.exists(now):
                continue
            if os.path.exists(src):
                errs.append(f"{os.path.basename(src)}: eski yerinde aynı adlı bir dosya var")
                continue
            try:
                os.makedirs(os.path.dirname(src), exist_ok=True)
                shutil.move(now, src)
                done.append([now, src])
            except OSError as e:
                errs.append(f"{os.path.basename(src)}: {e.strerror or e}")
        for d in cleanup or []:  # duzenlemenin actigi alt klasorler bosaldiysa kaldir
            try:
                os.rmdir(d)
                done.append([d, d])
            except OSError:
                pass
        con = db_connect()
        self._repath(con, [x for x in done if x[0] != x[1]])
        con.commit()
        con.close()
        self._touch([x for pr in done for x in pr])
        return {"done": [x for x in done if x[0] != x[1]], "errors": errs}

    def merge_pdf(self, paths):
        try:
            from pypdf import PdfWriter, PdfReader
        except ImportError:
            return {"ok": False, "errors": ["PDF kütüphanesi bulunamadı"]}
        paths = [p for p in paths if p.lower().endswith(".pdf") and os.path.isfile(p)]
        if len(paths) < 2:
            return {"ok": False, "errors": ["En az iki PDF seçin"]}
        w, errs, pages = PdfWriter(), [], 0
        for p in paths:
            try:
                r = PdfReader(p)
                if r.is_encrypted:
                    try:
                        r.decrypt("")
                    except Exception:
                        errs.append(f"{os.path.basename(p)}: şifreli, eklenemedi")
                        continue
                for pg in r.pages:
                    w.add_page(pg)
                pages += len(r.pages)
            except Exception as e:
                errs.append(f"{os.path.basename(p)}: okunamadı ({str(e)[:60]})")
        if not pages:
            return {"ok": False, "errors": errs or ["Birleştirilecek sayfa yok"]}
        stem = os.path.splitext(os.path.basename(paths[0]))[0][:50]
        dst = unique_target(out_folder(), f"{stem} - birleştirilmiş.pdf")
        with open(dst, "wb") as f:
            w.write(f)
        self._touch([dst])
        os.startfile(dst)
        return {"ok": True, "path": dst, "pages": pages, "errors": errs}

    def rename(self, pairs):
        """pairs: [[eski_yol, yeni_ad], ...] -> ayni klasorde yeniden adlandirir."""
        done, errs, seen = [], [], set()
        for old, new_name in pairs:
            new_name = (new_name or "").strip().rstrip(".")
            if not old or not os.path.exists(old):
                continue
            if not new_name or BAD_NAME.search(new_name):
                errs.append(f"{os.path.basename(old)}: geçersiz ad “{new_name}”")
                continue
            new = os.path.join(os.path.dirname(old.rstrip("\\")), new_name)
            if new == old:
                continue
            if (os.path.exists(new) and os.path.normcase(new) != os.path.normcase(old)) or new.lower() in seen:
                errs.append(f"{new_name}: bu adla bir dosya zaten var")
                continue
            try:
                os.rename(old, new)
                seen.add(new.lower())
                done.append([old, new])
            except OSError as e:
                errs.append(f"{os.path.basename(old)}: {e.strerror or e}")
        con = db_connect()
        self._repath(con, done)
        con.commit()
        con.close()
        self._touch([x for pr in done for x in pr])
        return {"done": done, "errors": errs}

    @staticmethod
    def set_note(path, note):
        note = (note or "").strip()[:2000]
        con = db_connect()
        try:
            if note:
                con.execute("INSERT OR REPLACE INTO notes(path, note, nnote, t) VALUES(?,?,?,?)",
                            (path, note, norm(note), time.time()))
            else:
                con.execute("DELETE FROM notes WHERE path=?", (path,))
            con.commit()
        finally:
            con.close()
        return {"note": note}

    def noted(self, p):
        con = db_connect()
        try:
            rows = con.execute("SELECT f.path,f.name,f.ext,f.is_dir,f.size,f.mtime,f.orig,f.deleted FROM notes n "
                               "JOIN files f ON f.path = n.path ORDER BY n.t DESC LIMIT 1000").fetchall()
        finally:
            con.close()
        out = [row_dict(r) for r in rows]
        return {"rows": self.attach_marks(out), "special": "notes", "summary": {"n": len(out)}}

    def note_hits(self, q):
        """Notunda aranan kelimelerin hepsi gecen dosyalar."""
        words = [w for w in norm(q).replace('"', " ").split() if w and not w.startswith("-") and ":" not in w]
        if not words:
            return []
        con = db_connect()
        try:
            sql = ("SELECT f.path,f.name,f.ext,f.is_dir,f.size,f.mtime,f.orig,f.deleted FROM notes n JOIN files f "
                   "ON f.path = n.path WHERE " + " AND ".join(["instr(n.nnote, ?) > 0"] * len(words)) + " LIMIT 200")
            return [row_dict(r) for r in con.execute(sql, words).fetchall()]
        except sqlite3.Error:
            return []
        finally:
            con.close()

    # ---- belge karsilastirma, resimden PDF, resim kucultme, PDF sayfa ayirma, klasor duzenleme
    @staticmethod
    def compare_docs(a, b):
        ta, tb = doc_text(a), doc_text(b)
        if not ta.strip() or not tb.strip():
            bad = os.path.basename(a if not ta.strip() else b)
            return {"error": f"“{bad}” içinden metin okunamadı (resim ya da boş belge olabilir)."}
        rows, st, ratio, cut = compare_texts(ta, tb)
        return {"rows": rows, "stats": st, "ratio": ratio, "cut": cut}

    def images_pdf(self, paths):
        paths = [p for p in paths if os.path.splitext(p)[1][1:].lower() in IMG_CONVERTIBLE and os.path.isfile(p)]
        if not paths:
            return {"ok": False, "errors": ["Seçilenler arasında PDF yapılabilecek resim yok (JPG, PNG, BMP, GIF, TIFF)"]}
        tmp, conv = convert_images(paths, 2200, 85)
        try:
            good = [(c[1], c[2], c[3]) for c in conv if c[1]]
            errs = [f"{os.path.basename(c[0])}: {c[2]}" for c in conv if not c[1]]
            if not good:
                return {"ok": False, "errors": errs}
            stem = os.path.splitext(os.path.basename(paths[0]))[0][:50]
            dst = unique_target(out_folder(), f"{stem} - resimlerden.pdf")
            jpegs_to_pdf(good, dst)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
        self._touch([dst])
        os.startfile(dst)
        return {"ok": True, "path": dst, "pages": len(good), "size": os.path.getsize(dst), "errors": errs}

    def shrink_images(self, paths, max_px):
        paths = [p for p in paths if os.path.splitext(p)[1][1:].lower() in IMG_CONVERTIBLE and os.path.isfile(p)]
        if not paths:
            return {"ok": False, "errors": ["Küçültülecek resim yok (JPG, PNG, BMP, GIF, TIFF)"]}
        max_px = max(320, min(4000, int(max_px or 1600)))
        folder = unique_target(out_folder(), f"Küçültülmüş resimler {datetime.now():%d.%m.%Y %H.%M}")
        os.makedirs(folder)
        tmp, conv = convert_images(paths, max_px, 82)
        before = after = 0
        done, errs = [], []
        try:
            for c in conv:
                if not c[1]:
                    errs.append(f"{os.path.basename(c[0])}: {c[2]}")
                    continue
                stem = os.path.splitext(os.path.basename(c[0]))[0]
                orig = os.path.getsize(c[0])
                new_sz = os.path.getsize(c[1])
                if new_sz >= orig and c[0].lower().endswith((".jpg", ".jpeg")):
                    t = unique_target(folder, os.path.basename(c[0]))  # zaten kucuk: oldugu gibi
                    shutil.copy2(c[0], t)
                else:
                    t = unique_target(folder, stem + ".jpg")
                    shutil.move(c[1], t)
                before += orig
                after += os.path.getsize(t)
                done.append(t)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
        self._touch([folder] + done)
        if done:
            self.copy_files(done)
            os.startfile(folder)
        return {"ok": bool(done), "folder": folder, "count": len(done), "before": before, "after": after, "errors": errs}

    @staticmethod
    def pdf_info(path):
        try:
            from pypdf import PdfReader
            r = PdfReader(path)
            if r.is_encrypted:
                r.decrypt("")
            return {"pages": len(r.pages)}
        except Exception as e:
            return {"error": f"PDF açılamadı ({str(e)[:80]})"}

    def pdf_extract(self, path, spec, each):
        from pypdf import PdfReader, PdfWriter
        r = PdfReader(path)
        if r.is_encrypted:
            r.decrypt("")
        n = len(r.pages)
        try:
            pages = parse_pages(spec, n)
        except ValueError as e:
            return {"ok": False, "error": str(e)}
        stem = os.path.splitext(os.path.basename(path))[0][:60]
        made = []
        if each:
            folder = unique_target(out_folder(), f"{stem} - sayfalar")
            os.makedirs(folder)
            for pg in pages:
                w = PdfWriter()
                w.add_page(r.pages[pg - 1])
                t = unique_target(folder, f"{stem} - sayfa {pg}.pdf")
                with open(t, "wb") as f:
                    w.write(f)
                made.append(t)
            self._touch([folder] + made)
            os.startfile(folder)
            return {"ok": True, "path": folder, "count": len(made), "folder": True}
        w = PdfWriter()
        for pg in pages:
            w.add_page(r.pages[pg - 1])
        label = re.sub(r"\s+", "", spec)[:40]
        t = unique_target(out_folder(), f"{stem} (sayfa {label}).pdf")
        with open(t, "wb") as f:
            w.write(f)
        self._touch([t])
        os.startfile(t)
        return {"ok": True, "path": t, "count": len(pages), "folder": False}

    def organize(self, folder, apply):
        folder = folder or os.path.join(HOME, "Downloads")
        nf = norm(folder.rstrip("\\") + "\\")
        if not os.path.isdir(folder) or len(folder.rstrip("\\")) <= 2 or os.path.normcase(folder.rstrip("\\")) == os.path.normcase(HOME) \
                or is_sys(nf):
            return {"error": "Bu klasör düzenlenemez (disk kökü, kullanıcı klasörü ya da sistem klasörü)."}
        plan, now = {}, time.time()
        try:
            ents = list(os.scandir(folder))
        except OSError as e:
            return {"error": str(e)}
        for en in ents:
            try:
                if not en.is_file(follow_symlinks=False):
                    continue
                st = en.stat()
            except OSError:
                continue
            ext = os.path.splitext(en.name)[1][1:].lower()
            if ext in LIVE_SKIP_EXT or en.name.lower() in ("desktop.ini", "thumbs.db") or en.name.startswith("~$") \
                    or now - st.st_mtime < 120:
                continue  # inen/acik dosyalara dokunma
            plan.setdefault(ORG_FOLDERS.get(KIND_OF_EXT.get(ext, ""), "Diğer"), []).append(en.path)
        groups = sorted(([k, [os.path.basename(p) for p in v]] for k, v in plan.items()), key=lambda x: -len(x[1]))
        if not apply:
            return {"folder": folder, "groups": groups, "total": sum(len(v) for v in plan.values())}
        done, errs, created = [], [], []
        for sub, files in plan.items():
            dest = os.path.join(folder, sub)
            if not os.path.isdir(dest):
                created.append(dest)
            try:
                os.makedirs(dest, exist_ok=True)
            except OSError as e:
                errs.append(f"{sub}: {e.strerror or e}")
                continue
            for p in files:
                t = unique_target(dest, os.path.basename(p))
                try:
                    shutil.move(p, t)
                    done.append([p, t])
                except OSError as e:
                    errs.append(f"{os.path.basename(p)}: {e.strerror or e}")
        con = db_connect()
        self._repath(con, done)
        con.commit()
        con.close()
        self._touch([x for pr in done for x in pr])
        return {"folder": folder, "done": done, "errors": errs, "created": created}

    # ---- benzer fotograflar (arka planda hesaplanir, ozetler saklanir)
    def similar(self, p):
        key = json.dumps({k: p.get(k) for k in ("loc", "date", "hide_sys")}, sort_keys=True)
        st = getattr(self, "_sim", None)
        if st and st["running"]:
            return {"rows": [], "special": "similar", "busy": True, "done": st["done"], "total": st["total"]}
        if st and st["key"] == key and st.get("rows") is not None and time.time() - st["t"] < 600:
            return {"rows": self.attach_marks([dict(d) for d in st["rows"]]), "dupes": True, "similar": True,
                    "summary": st["summary"]}
        self._sim = {"running": True, "done": 0, "total": 0, "key": key, "rows": None, "t": 0}
        threading.Thread(target=self._similar_job, args=(dict(p),), daemon=True).start()
        return {"rows": [], "special": "similar", "busy": True, "done": 0, "total": 0}

    def _similar_job(self, p):
        st = self._sim
        try:
            where, args = build_query(dict(p, preset=None, q="", mode="name", type="all", show_del=False, _where=True))
            where = list(where) + [f"ext IN ({','.join('?' * len(SIM_EXT))})", "is_dir=0", "deleted=0", "size >= 20480"]
            args = list(args) + list(SIM_EXT)
            con = db_connect()
            try:
                rows = con.execute(f"SELECT path,name,ext,is_dir,size,mtime,orig,deleted FROM files WHERE "
                                   f"{' AND '.join(where)} ORDER BY mtime DESC LIMIT 6000", args).fetchall()
            finally:
                con.close()
            hc = cdb_connect()
            hc.execute("CREATE TABLE IF NOT EXISTS imghash(ipath TEXT PRIMARY KEY, imtime REAL, isize INTEGER, h TEXT)")
            have = {r[0]: (r[1], r[2], r[3]) for r in hc.execute("SELECT ipath, imtime, isize, h FROM imghash")}
            todo = [r for r in rows if have.get(r[0], (None, None))[:2] != (r[5], r[4])]
            st["total"] = len(todo)
            if todo:
                def prog(n):
                    st["done"] = n
                hs = image_hashes([r[0] for r in todo], prog)
                hc.executemany("INSERT OR REPLACE INTO imghash VALUES(?,?,?,?)",
                               [(r[0], r[5], r[4], h) for r, h in zip(todo, hs)])
                hc.commit()
                for r, h in zip(todo, hs):
                    have[r[0]] = (r[5], r[4], h)
            hc.close()
            items = []
            for r in rows:
                h = have.get(r[0], (0, 0, ""))[2]
                if h and len(h) == 256:
                    v = int(h, 2)
                    if 24 <= v.bit_count() <= 232:  # duz renk / bos ekran goruntuleri karismasin
                        items.append((r, v))
            groups = group_similar(items)
            groups = [sorted(g, key=lambda r: (-(r[4] or 0), -(r[5] or 0))) for g in groups]
            groups.sort(key=lambda g: -sum(r[4] for r in g[1:]))
            out = []
            for gi, g in enumerate(groups[:300]):
                waste = sum(r[4] for r in g[1:])
                for j, r in enumerate(g):
                    d = row_dict(r)
                    d.update(grp=gi, grpn=len(g), waste=waste, newest=(j == 0), sim=True)
                    out.append(d)
            st.update(rows=out, summary={"images": len(rows), "groups": len(groups)}, t=time.time())
        except Exception:
            import traceback
            traceback.print_exc()
            st.update(rows=[], summary={"images": 0, "groups": 0}, t=time.time())
        finally:
            st["running"] = False

    # ---- yedekleme: eksik ve degismis dosyalari yedege kopyala
    def backup_start(self, a, b):
        bj = getattr(self, "bjob", None)
        if bj and bj.get("running"):
            return bj
        if not a or not b or not os.path.isdir(a) or not os.path.isdir(b):
            return {"error": "Klasörlerden biri bulunamadı (USB bellek çıkarılmış olabilir)."}
        na, nb = os.path.normcase(os.path.abspath(a)), os.path.normcase(os.path.abspath(b))
        if na == nb or na.startswith(nb.rstrip("\\") + "\\") or nb.startswith(na.rstrip("\\") + "\\"):
            return {"error": "Biri diğerinin içinde olan klasörler kullanılamaz."}
        self.bjob = {"running": True, "phase": "list", "done": 0, "total": 0, "bytes": 0, "total_bytes": 0,
                     "copied": 0, "updated": 0, "errors": [], "a": a, "b": b}
        threading.Thread(target=self._backup_job, args=(a, b), daemon=True).start()
        return self.bjob

    def _backup_job(self, a, b):
        j = self.bjob
        try:
            A, _ = walk_files(a)
            B, _ = walk_files(b)
            todo = []
            for rel, (p_, n_, s_, m_) in A.items():
                o = B.get(rel)
                if o is None:
                    todo.append((p_, os.path.join(b, os.path.relpath(p_, a)), s_, False))
                elif (o[2] != s_ or abs(m_ - o[3]) > 2) and m_ > o[3]:
                    todo.append((p_, o[0], s_, True))  # yedektekinden yeni: guncelle
            j.update(phase="copy", total=len(todo), total_bytes=sum(t[2] for t in todo))
            for src, dst, size, upd in todo:
                try:
                    os.makedirs(os.path.dirname(dst), exist_ok=True)
                    shutil.copy2(src, dst)
                    j["updated" if upd else "copied"] += 1
                except OSError as e:
                    if len(j["errors"]) < 50:
                        j["errors"].append(f"{os.path.basename(src)}: {e.strerror or e}")
                j["done"] += 1
                j["bytes"] += size
        except Exception as e:
            j["errors"].append(str(e))
        finally:
            j.update(running=False, phase="done", t=time.time())

    def backup_status(self):
        return getattr(self, "bjob", None) or {"running": False, "phase": "none"}

    # ---- fotograflari tarihe gore duzenle
    def organize_photos(self, folder, apply):
        nf = norm((folder or "").rstrip("\\") + "\\")
        if not folder or not os.path.isdir(folder) or len(folder.rstrip("\\")) <= 2 \
                or os.path.normcase(folder.rstrip("\\")) == os.path.normcase(HOME) or is_sys(nf):
            return {"error": "Bu klasör düzenlenemez (disk kökü, kullanıcı klasörü ya da sistem klasörü)."}
        plan, now = {}, time.time()
        for en in os.scandir(folder):
            try:
                if not en.is_file(follow_symlinks=False):
                    continue
                st = en.stat()
            except OSError:
                continue
            ext = os.path.splitext(en.name)[1][1:].lower()
            if KIND_OF_EXT.get(ext) not in ("img", "video") or now - st.st_mtime < 120:
                continue
            ts = None
            if ext in ("jpg", "jpeg"):
                ex = exif_info(en.path) or {}
                ts = ex.get("taken")
            dt = datetime.fromtimestamp(ts or st.st_mtime)
            sub = os.path.join(str(dt.year), f"{dt.month:02d} {TR_MONTHS[dt.month - 1]}")
            plan.setdefault(sub, []).append(en.path)
        groups = sorted(([k, [os.path.basename(x) for x in v]] for k, v in plan.items()), key=lambda x: x[0], reverse=True)
        if not apply:
            return {"folder": folder, "groups": groups, "total": sum(len(v) for v in plan.values())}
        done, errs, created = [], [], []
        for sub, files in plan.items():
            dest = os.path.join(folder, sub)
            for d in (os.path.dirname(dest), dest):
                if not os.path.isdir(d):
                    created.insert(0, d)  # once alt, sonra ust klasor silinsin
            try:
                os.makedirs(dest, exist_ok=True)
            except OSError as e:
                errs.append(f"{sub}: {e.strerror or e}")
                continue
            for p_ in files:
                t = unique_target(dest, os.path.basename(p_))
                try:
                    shutil.move(p_, t)
                    done.append([p_, t])
                except OSError as e:
                    errs.append(f"{os.path.basename(p_)}: {e.strerror or e}")
        con = db_connect()
        self._repath(con, done)
        con.commit()
        con.close()
        self._touch([x for pr in done for x in pr])
        return {"folder": folder, "done": done, "errors": errs, "created": created}

    # ---- belgenin/resmin tum yazisi (panoya kopyalamak icin)
    @staticmethod
    def full_text(path):
        ext = os.path.splitext(path)[1][1:].lower()
        t = doc_text(path)
        if not t.strip() and (ext in OCR_IMG or ext == "pdf"):
            w = OcrWorker()
            try:
                t = w.ocr(path)
            finally:
                w.close()
        return {"text": t[:CONTENT_LIMIT]}

    @staticmethod
    def disk_warning():
        c = getattr(Engine, "_dw", None)
        if c and time.time() - c[0] < 60:
            return c[1]
        res = None
        try:
            d = (os.environ.get("SystemDrive") or "C:") + "\\"
            u = shutil.disk_usage(d)
            if u.free < 10 * 1024 ** 3 or u.free < 0.08 * u.total:
                res = {"drive": d, "free": u.free, "total": u.total}
        except OSError:
            pass
        Engine._dw = (time.time(), res)
        return res

    # ---- hatirlatmalar
    @staticmethod
    def remind(path, due, text, rep=None):
        con = db_connect()
        try:
            con.execute("CREATE TABLE IF NOT EXISTS reminders(path TEXT PRIMARY KEY, due REAL, text TEXT, t REAL)")
            if due:
                con.execute("INSERT OR REPLACE INTO reminders(path, due, text, t, rep) VALUES(?,?,?,?,?)",
                            (path, float(due), (text or "").strip()[:300], time.time(),
                             rep if rep in ("day", "week", "month", "year") else None))
            else:
                con.execute("DELETE FROM reminders WHERE path=?", (path,))
            con.commit()
        finally:
            con.close()
        return {"ok": True}

    def reminders(self, p):
        con = db_connect()
        try:
            con.execute("CREATE TABLE IF NOT EXISTS reminders(path TEXT PRIMARY KEY, due REAL, text TEXT, t REAL)")
            rows = con.execute("SELECT r.path, r.due, r.text, f.name, f.ext, f.is_dir, f.size, f.mtime, r.rep FROM reminders r "
                               "LEFT JOIN files f ON f.path = r.path ORDER BY r.due").fetchall()
        finally:
            con.close()
        now, out = time.time(), []
        end_today = datetime.combine(datetime.now().date(), datetime.max.time()).timestamp()
        for path, due, text, name, ext, is_dir, size, mtime, rp in rows:
            if name is None:  # dosya taranmamis ya da tasinmis
                name = os.path.basename(path)
                ext = os.path.splitext(name)[1][1:].lower()
                try:
                    st = os.stat(path)
                    size, mtime, is_dir = st.st_size, st.st_mtime, os.path.isdir(path)
                except OSError:
                    size, mtime, is_dir = 0, 0, False
            d = row_dict((path, name, ext, is_dir, size, mtime, None, 0))
            d.update(due=due, rtext=text, rep=rp, overdue=due <= now,
                     hdr="Zamanı geldi" if due <= now else "Bugün" if due <= end_today else "Yaklaşan hatırlatmalar")
            out.append(d)
        return {"rows": self.attach_marks(out), "special": "reminders",
                "summary": {"due": sum(1 for d in out if d["overdue"]), "n": len(out)}}

    @staticmethod
    def due_count():
        try:
            con = db_connect()
            try:
                return con.execute("SELECT COUNT(*) FROM reminders WHERE due <= ?", (time.time(),)).fetchone()[0]
            finally:
                con.close()
        except sqlite3.Error:
            return 0

    # ---- e-posta taslagi ve yazdirma
    @staticmethod
    def mail_draft(paths):
        import tempfile
        paths = [x for x in paths if x and os.path.isfile(x)][:30]
        if not paths:
            return {"ok": False, "error": "Eklenecek dosya yok (klasörler eklenemez; önce ZIP yapın)."}
        subject = os.path.splitext(os.path.basename(paths[0]))[0] + (f" ve {len(paths) - 1} dosya" if len(paths) > 1 else "")
        fd, lst = tempfile.mkstemp(suffix=".txt")
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write("\n".join(paths))
        script = write_script("eposta.ps1", _MAIL_PS)
        try:
            r = subprocess.run(["powershell", "-NoProfile", "-STA", "-ExecutionPolicy", "Bypass", "-File", script, lst, subject],
                               capture_output=True, encoding="utf-8", creationflags=NO_WINDOW, timeout=120)
            out = (r.stdout or "").strip()
        except (OSError, subprocess.SubprocessError) as e:
            out = f"hata: {e}"
        finally:
            try:
                os.remove(lst)
            except OSError:
                pass
        if out.endswith("ok"):
            return {"ok": True, "count": len(paths), "size": sum(os.path.getsize(x) for x in paths)}
        return {"ok": False, "error": "Outlook açılamadı. Dosyalar panoya kopyalanabilir; e-postanıza Ctrl+V ile ekleyin.",
                "detail": out[-200:]}

    @staticmethod
    def print_files(paths):
        done, errs = [], []
        for p_ in paths[:25]:
            if not p_ or not os.path.isfile(p_):
                continue
            try:
                os.startfile(p_, "print")
                done.append(p_)
            except OSError:
                errs.append(f"{os.path.basename(p_)}: bu dosya türü doğrudan yazdırılamıyor — açıp oradan yazdırın")
        return {"done": done, "errors": errs}

    @staticmethod
    def sheet(path, i):
        ext = os.path.splitext(path)[1][1:].lower()
        return table_preview(path, ext, sheet=int(i or 0))

    @staticmethod
    def media(path):
        return media_info(path)

    # ---- ayarlar (genisletilmis)
    UI_KEYS = {"search_mode": ("name", "content"), "font": ("small", "normal", "large", "xlarge"),
               "density": ("normal", "compact")}
    BOOL_KEYS = ("hide_sys", "show_del", "smart", "confirm_trash", "content_on", "ocr_on", "live_on", "update_check",
                 "tray_on")

    def settings_get(self):
        s = load_settings()
        sc = shortcut_paths()
        sysd = (os.environ.get("SystemDrive") or "C:").upper()
        off = {os.path.normcase(x) for x in s.get("drives_off") or []}
        drv = [{"d": d, "on": os.path.normcase(d) not in off, "sys": d.upper().startswith(sysd)} for d in drives()]

        def size_of(*paths):
            t = 0
            for p_ in paths:
                if os.path.isdir(p_):
                    t += sum(x[2] for x in walk_entries(p_, 100000) if not x[4])
                elif os.path.exists(p_):
                    t += os.path.getsize(p_)
            return t
        out = {k: s.get(k, DEFAULT_SETTINGS.get(k)) for k in DEFAULT_SETTINGS if k not in ("last_update", "update_info")}
        out.update(version=APP_VERSION, repo=f"https://github.com/{REPO}", data_dir=APP_DIR, drives=drv,
                   desktop=os.path.exists(sc["desktop"]), startup=os.path.exists(sc["startup"]),
                   storage={"index": size_of(DB_PATH, DB_PATH + "-wal"), "content": size_of(CDB_PATH, CDB_PATH + "-wal"),
                            "thumbs": size_of(os.path.join(APP_DIR, "onizleme"))},
                   last_scan=self.last, total=self.total,
                   net_offline=[x for x in getattr(self, "net_offline", []) or []])
        return out

    def settings_set(self, p):
        global MAX_RESULTS
        s = load_settings()
        msg = ""
        if p.get("theme") in ("auto", "light", "dark"):
            s["theme"] = p["theme"]
        for k, allowed in self.UI_KEYS.items():
            if p.get(k) in allowed:
                s[k] = p[k]
        for k in self.BOOL_KEYS:
            if k in p:
                s[k] = bool(p[k])
        if p.get("scan_mode") in ("start", "daily", "manual"):
            s["scan_mode"] = p["scan_mode"]
        if "max_results" in p:
            try:
                s["max_results"] = MAX_RESULTS = max(200, min(20000, int(p["max_results"])))
            except (TypeError, ValueError):
                pass
        if "drive" in p:  # {"drive": "D:\\", "on": false}
            d, on = os.path.normcase(p["drive"]), bool(p.get("on"))
            off = {os.path.normcase(x) for x in s.get("drives_off") or []}
            off = (off - {d}) if on else (off | {d})
            if len([x for x in drives() if os.path.normcase(x) not in off]) == 0:
                return {"error": "En az bir disk taranmalı."}
            s["drives_off"] = sorted(off)
            msg = "Diskler yeniden taranıyor…"
        add = p.get("exclude_add")
        if add:
            add = os.path.normpath(add)
            if len(add.rstrip("\\")) <= 2:
                return {"error": "Bütün bir diski kapatmak için “Taranacak diskler”deki işareti kaldırın."}
            if os.path.normcase(add) not in {os.path.normcase(x) for x in s["exclude"]}:
                s["exclude"].append(add)
            con = db_connect()
            try:
                n = con.execute("SELECT COUNT(*) FROM files WHERE path COLLATE NOCASE >= ? AND path COLLATE NOCASE < ?",
                                (add + "\\", add + "]")).fetchone()[0]
                con.execute("DELETE FROM files WHERE path = ? OR (path COLLATE NOCASE >= ? AND path COLLATE NOCASE < ?)",
                            (add, add + "\\", add + "]"))
                con.commit()
                self.total = con.execute("SELECT COUNT(*) FROM files").fetchone()[0]
            finally:
                con.close()
            msg = f"{n} öğe listeden çıkarıldı; bu klasör bundan sonra taranmayacak."
        rm = p.get("exclude_remove")
        if rm:
            s["exclude"] = [x for x in s["exclude"] if os.path.normcase(x) != os.path.normcase(rm)]
            msg = "Klasör yeniden taranıyor; birazdan aramada görünecek."
        nadd = (p.get("net_add") or "").strip().strip('"')
        if nadd:
            nadd = os.path.normpath(nadd)
            if not (nadd.startswith("\\\\") or (len(nadd) >= 3 and nadd[1] == ":")):
                return {"error": "Ağ klasörü \\\\sunucu\\paylaşım biçiminde olmalı (ya da Z:\\ gibi bağlı bir sürücü)."}
            if not os.path.isdir(nadd):
                return {"error": f"{nadd} klasörüne şu an ulaşılamıyor. Adresi, ağ bağlantısını ya da VPN'i kontrol edin."}
            if os.path.normcase(nadd) not in {os.path.normcase(x) for x in s["net_roots"]}:
                s["net_roots"] = list(s.get("net_roots") or []) + [nadd]
            msg = "Ağ klasörü eklendi; taranıyor. Büyük klasörlerde birkaç dakika sürebilir."
        nrm = p.get("net_remove")
        if nrm:
            s["net_roots"] = [x for x in s.get("net_roots") or [] if os.path.normcase(x) != os.path.normcase(nrm)]
            msg = "Ağ klasörü kaldırıldı; dosyaları bir sonraki taramada listeden çıkacak."
        save_settings(s)
        if nadd or nrm:
            self.start_index()
        # degisikliklerin hemen etkisi
        if rm or "drive" in p:
            self.start_index()
        if "live_on" in p:
            if s["live_on"] and not getattr(self, "live", None):
                try:
                    self.live = LiveWatcher(self)
                except Exception:
                    self.live = None
            if getattr(self, "live", None):
                self.live.paused = not s["live_on"]
        if "content_on" in p:
            if s["content_on"]:
                self.start_content_index()
            else:
                self.stop_content_index()
        out = self.settings_get()
        out["msg"] = msg
        return out

    def stop_content_index(self):
        ci = self.cindexer
        if ci and ci.poll() is None:
            try:
                subprocess.run(["taskkill", "/PID", str(ci.pid), "/T", "/F"], capture_output=True,
                               creationflags=NO_WINDOW, timeout=10)
            except (OSError, subprocess.SubprocessError):
                pass
        self.cidx.update(running=False)

    def reread_documents(self):
        """Belge icerik onbellegini silip bastan okut (bozuk/eksik okuma suphesinde)."""
        self.stop_content_index()
        cc = cdb_connect()
        try:
            cc.execute("DELETE FROM content")
            cc.commit()
        finally:
            cc.close()
        self.cidx["ready"] = 0
        self.start_content_index()
        return {"ok": True}

    @staticmethod
    def clear_thumbs():
        d = os.path.join(APP_DIR, "onizleme")
        n = 0
        for x in os.listdir(d) if os.path.isdir(d) else []:
            try:
                os.remove(os.path.join(d, x))
                n += 1
            except OSError:
                pass
        return {"count": n}

    # ---- yedek: notlar, etiketler, yildizlar, hatirlatmalar, ayarlar
    def export_data(self, ui):
        con = db_connect()
        try:
            data = {"app": "Neredeydi", "version": APP_VERSION, "created": datetime.now().isoformat(timespec="seconds"),
                    "settings": {k: v for k, v in load_settings().items() if k not in ("last_update", "update_info")},
                    "ui": ui or {}}
            for t, cols in (("marks", "path, star, tags, t"), ("notes", "path, note, nnote, t"),
                            ("reminders", "path, due, text, t, rep"), ("runs", "path, n, t")):
                data[t] = [list(r) for r in con.execute(f"SELECT {cols} FROM {t}")]
        finally:
            con.close()
        dst = unique_target(out_folder(), f"Neredeydi yedek {datetime.now():%Y-%m-%d}.json")
        with open(dst, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=1)
        self._touch([dst])
        return {"path": dst, "counts": {t: len(data[t]) for t in ("marks", "notes", "reminders", "runs")}}

    def import_data(self):
        out = {}

        def run():
            root = tk.Tk()
            root.withdraw()
            root.attributes("-topmost", True)
            out["p"] = filedialog.askopenfilename(title="Neredeydi yedek dosyasını seçin", parent=root,
                                                  filetypes=[("Neredeydi yedeği", "*.json")])
            root.destroy()
        t = threading.Thread(target=run)
        t.start()
        t.join()
        path = out.get("p")
        if not path:
            return {"cancel": True}
        try:
            with open(path, encoding="utf-8") as f:
                data = json.load(f)
            if data.get("app") != "Neredeydi":
                return {"error": "Bu bir Neredeydi yedek dosyası değil."}
        except (OSError, ValueError):
            return {"error": "Dosya okunamadı."}
        con = db_connect()
        counts = {}
        try:
            for t, n_ in (("marks", 4), ("notes", 4), ("reminders", 5), ("runs", 3)):
                rows = [r for r in data.get(t) or [] if isinstance(r, list) and len(r) == n_]
                con.executemany(f"INSERT OR REPLACE INTO {t} VALUES({','.join('?' * n_)})"
                                if t != "reminders" else
                                "INSERT OR REPLACE INTO reminders(path, due, text, t, rep) VALUES(?,?,?,?,?)", rows)
                counts[t] = len(rows)
            con.commit()
        finally:
            con.close()
        s = load_settings()
        for k, v in (data.get("settings") or {}).items():
            if k in DEFAULT_SETTINGS and k not in ("last_update", "update_info"):
                s[k] = v
        save_settings(s)
        return {"counts": counts, "ui": data.get("ui") or {}}

    def shortcut(self, kind, on):
        sc = shortcut_paths()
        lnk = sc.get(kind)
        if not lnk:
            return {"error": "?"}
        if on:
            ok = make_shortcut(lnk, "CTRL+ALT+N" if kind == "desktop" else "", "" if kind == "desktop" else "--tepside")
            if not ok:
                return {"error": "Kısayol oluşturulamadı."}
        else:
            try:
                os.remove(lnk)
            except OSError:
                pass
        return self.settings_get()

    @staticmethod
    def clear_history(what):
        con = db_connect()
        try:
            if what == "runs":
                con.execute("DELETE FROM runs")
            con.commit()
        finally:
            con.close()
        return {"ok": True}

    @staticmethod
    def open_url(url):
        import webbrowser
        if not str(url).startswith(f"https://github.com/{REPO}"):
            return {"error": "izin yok"}
        webbrowser.open(url)
        return {"ok": True}

    @staticmethod
    def history(path):
        """Dosyanin gecmisi; adi degistiyse ya da tasindiysa eski ad/yerdeki gecmis de eklenir."""
        con = db_connect()
        out, cur, seen = [], path, {path.lower()}
        try:
            for _ in range(15):
                rows = con.execute("SELECT t, kind, info, src FROM events WHERE path=? ORDER BY t DESC LIMIT 200",
                                   (cur,)).fetchall()
                out += [{"t": t, "kind": k, "info": i, "src": s_, "path": cur} for t, k, i, s_ in rows]
                prev = None
                for t, k, i, s_ in reversed(rows):  # bu ada/yere nasil gelindi (en eski ad/yer degisikligi)
                    if k == "renamed" and i:
                        prev = os.path.join(os.path.dirname(cur), i)
                    elif k == "moved" and i:
                        prev = os.path.join(i, os.path.basename(cur))
                    if prev:
                        break
                if not prev or prev.lower() in seen:
                    break
                seen.add(prev.lower())
                cur = prev
        finally:
            con.close()
        out.sort(key=lambda x: -x["t"])
        return {"events": out[:300]}

    @staticmethod
    def rem_done(path):
        con = db_connect()
        try:
            r = con.execute("SELECT due, rep FROM reminders WHERE path=?", (path,)).fetchone()
            if r and r[1]:
                nd = next_due(r[0], r[1])
                if nd:
                    con.execute("UPDATE reminders SET due=? WHERE path=?", (nd, path))
                    con.commit()
                    return {"due": nd, "rep": r[1]}
            con.execute("DELETE FROM reminders WHERE path=?", (path,))
            con.commit()
            return {"due": None}
        finally:
            con.close()

    # ---- belge analizi: tur tanima + KVKK (arka planda, sonuclar saklanir)
    def start_analysis(self):
        an = getattr(self, "_an", None)
        if an and an.get("running"):
            return
        self._an = {"running": True, "done": 0, "total": 0}
        threading.Thread(target=self._analysis_job, daemon=True).start()

    def _analysis_job(self):
        an = self._an
        try:
            cc = cdb_connect()
            cc.execute("CREATE TABLE IF NOT EXISTS docmeta(path TEXT PRIMARY KEY, mtime REAL, size INTEGER, dtype TEXT, "
                       "score INTEGER, kv TEXT, risk INTEGER)")
            cc.execute("CREATE TABLE IF NOT EXISTS ameta(k TEXT PRIMARY KEY, v TEXT)")
            v = cc.execute("SELECT v FROM ameta WHERE k='ver'").fetchone()
            if not v or v[0] != ANALYSIS_VER:
                cc.execute("DELETE FROM docmeta")
                cc.execute("INSERT OR REPLACE INTO ameta VALUES('ver', ?)", (ANALYSIS_VER,))
                cc.commit()
            have = {r[0]: (r[1], r[2]) for r in cc.execute("SELECT path, mtime, size FROM docmeta")}
            cur = {r[0]: (r[1], r[2]) for r in cc.execute("SELECT cpath, cmtime, csize FROM content")}
            todo = [p_ for p_, v in cur.items() if have.get(p_) != v]
            an["total"] = len(todo)
            batch = []
            for i, path in enumerate(todo):
                r = cc.execute("SELECT cmtime, csize, ctext, ntext FROM content WHERE cpath=?", (path,)).fetchone()
                if not r:
                    continue
                name = os.path.basename(path)
                ext = os.path.splitext(name)[1][1:].lower()
                dt, sc = classify_doc(name, r[3], ext)
                kv = find_sensitive(r[2] or "")
                batch.append((path, r[0], r[1], dt, sc, json.dumps(kv) if kv else None, kvkk_risk(kv)))
                if len(batch) >= 100:
                    cc.executemany("INSERT OR REPLACE INTO docmeta VALUES(?,?,?,?,?,?,?)", batch)
                    cc.commit()
                    batch.clear()
                an["done"] = i + 1
            if batch:
                cc.executemany("INSERT OR REPLACE INTO docmeta VALUES(?,?,?,?,?,?,?)", batch)
            gone = [(p_,) for p_ in have if p_ not in cur]
            cc.executemany("DELETE FROM docmeta WHERE path=?", gone)
            cc.commit()
            cc.close()
        except Exception:
            import traceback
            traceback.print_exc()
        finally:
            an.update(running=False, t=time.time())

    def _meta_rows(self, where, args=()):
        con = db_connect()
        try:
            con.execute("ATTACH DATABASE ? AS cx", (CDB_PATH,))
            con.execute("CREATE TABLE IF NOT EXISTS cx.docmeta(path TEXT PRIMARY KEY, mtime REAL, size INTEGER, "
                        "dtype TEXT, score INTEGER, kv TEXT, risk INTEGER)")
            return con.execute("SELECT f.path,f.name,f.ext,f.is_dir,f.size,f.mtime,f.orig,f.deleted,m.dtype,m.kv,m.risk "
                               f"FROM cx.docmeta m JOIN files f ON f.path = m.path WHERE {where}", args).fetchall()
        finally:
            con.close()

    def _an_busy(self):
        """Hic sonuc yokken analiz suruyorsa 'bekle' cevabi."""
        an = getattr(self, "_an", None) or {}
        if not an:
            self.start_analysis()
            an = self._an
        return an

    def doctypes(self, p):
        an = self._an_busy()
        rows = self._meta_rows("m.dtype IS NOT NULL")
        if not rows and an.get("running"):
            return {"rows": [], "special": "doctypes", "busy": True, "done": an["done"], "total": an["total"],
                    "busy_text": "Belgeler inceleniyor"}
        counts = {}
        for r in rows:
            counts[r[8]] = counts.get(r[8], 0) + 1
        want = p.get("dtype")
        order = {k: i for i, (k, *_x) in enumerate(DOC_TYPES)}
        sel = [r for r in rows if not want or r[8] == want]
        sel.sort(key=lambda r: (order.get(r[8], 99), -(r[5] or 0)))
        out = []
        for r in sel[:MAX_RESULTS]:
            d = row_dict(r[:8])
            d.update(dtype=r[8], hdr=None if want else DOC_LABEL.get(r[8], r[8]))
            out.append(d)
        summ = [[k, DOC_LABEL[k], counts[k]] for k, *_x in DOC_TYPES if counts.get(k)]
        return {"rows": self.attach_marks(out), "special": "doctypes",
                "summary": {"types": summ, "total": len(rows), "partial": bool(an.get("running"))}}

    RISK_HDR = {3: "Yüksek risk — kart numarası ya da çok sayıda kimlik / IBAN içeriyor",
                2: "Orta risk — TC kimlik ya da IBAN içeriyor",
                1: "Düşük risk — telefon / e-posta listeleri"}
    KV_TR = {"tc": "TC kimlik", "iban": "IBAN", "card": "kart no", "phone": "telefon", "mail": "e-posta"}

    @classmethod
    def kv_text(cls, kv):
        return " · ".join(f"{v[0]} {cls.KV_TR[k]}" for k, v in kv.items() if k in cls.KV_TR)

    def kvkk(self, p):
        an = self._an_busy()
        rows = self._meta_rows("m.risk >= 1")
        if not rows and an.get("running"):
            return {"rows": [], "special": "kvkk", "busy": True, "done": an["done"], "total": an["total"],
                    "busy_text": "Belgeler kişisel veri için taranıyor"}
        unsafe = [norm(os.path.join(HOME, x)) + "\\" for x in ("Desktop", "Downloads", "Masaüstü", "İndirilenler")]
        unsafe += [norm(x) + "\\" for x in onedrive_roots()]
        out = []
        for r in sorted(rows, key=lambda r: (-r[10], -sum(v[0] for v in json.loads(r[9] or "{}").values()))):
            kv = json.loads(r[9] or "{}")
            d = row_dict(r[:8])
            full = norm(d["orig"] if d["del"] else d["path"])
            where = "Çöp kutusunda" if d["del"] else ("Bulutla eşitleniyor" if "onedrive" in full else
                                                      "Korumasız yerde" if any(full.startswith(u) for u in unsafe) else "")
            d.update(kv=kv, risk=r[10], hdr=self.RISK_HDR[r[10]], grpsel=True,
                     note=self.kv_text(kv) + (f" · {where}" if where and not d["del"] else ""))
            out.append(d)
        summ = {k: sum(1 for d in out if d["risk"] == k) for k in (3, 2, 1)}
        return {"rows": self.attach_marks(out[:MAX_RESULTS]), "special": "kvkk",
                "summary": {"high": summ[3], "mid": summ[2], "low": summ[1], "partial": bool(an.get("running"))}}

    # ---- is gunlugu (Zaman tuneli 2.0): projeler, tahmini sure, olay akisi, gunluk not, rapor
    WORK_GAP = 10 * 60  # her etkinlik oncesindeki 10 dakika "calisma" sayilir; ust uste binenler birlesir

    @staticmethod
    def _proj_roots():
        roots = [(os.path.join(HOME, "Desktop"), "Masaüstü"), (os.path.join(HOME, "Documents"), "Belgeler"),
                 (os.path.join(HOME, "Downloads"), "İndirilenler"), (os.path.join(HOME, "Pictures"), "Resimler")]
        roots += [(r_, "OneDrive") for r_ in onedrive_roots()]
        roots.append((HOME, "Kullanıcı klasörü"))
        return [(os.path.normcase(r_), r_, lbl) for r_, lbl in roots]

    @classmethod
    def project_of(cls, path, roots=None):
        """Dosyanin 'projesi': bilinen bir yerin (Masaustu, Belgeler, OneDrive, disk) altindaki ilk klasor."""
        roots = roots or cls._proj_roots()
        pn = os.path.normcase(path)
        for nr, r_, lbl in roots:
            if pn.startswith(nr + "\\"):
                parts = path[len(r_) + 1:].split("\\")
                if len(parts) > 1:
                    return parts[0], os.path.join(r_, parts[0])
                return f"{lbl} (dağınık)", r_
        drv, rest = os.path.splitdrive(path)
        parts = rest.strip("\\").split("\\")
        if len(parts) > 1:
            return parts[0], drv + "\\" + parts[0]
        return f"Disk {drv}", drv + "\\"

    @classmethod
    def _minutes(cls, times):
        """Etkinlik anlarindan tahmini calisma suresi (dk): her anin onceki 10 dakikasinin birlesimi."""
        tot, end = 0, None
        for t in sorted(times):
            s_ = t - cls.WORK_GAP
            if end is None or s_ > end:
                tot += cls.WORK_GAP
            else:
                tot += t - end
            end = t
        return round(tot / 60)

    def worklog(self, p):
        d0 = datetime.strptime(p.get("from"), "%Y-%m-%d")
        d1 = datetime.strptime(p.get("to") or p.get("from"), "%Y-%m-%d") + timedelta(days=1)
        t0, t1 = d0.timestamp(), d1.timestamp()
        single = (d1 - d0).days == 1
        acts = []  # (zaman, yol, tur, satir_bilgisi)
        con = db_connect()
        try:
            for r in con.execute("SELECT path,name,ext,is_dir,size,mtime,orig,deleted FROM files WHERE is_dir=0 AND "
                                 "deleted=0 AND sys=0 AND mtime >= ? AND mtime < ? ORDER BY mtime DESC LIMIT 4000",
                                 (t0, t1)):
                if _is_temp_name(r[1]) or (r[2] or "") in LIVE_SKIP_EXT or r[1].lower() in ("desktop.ini", "thumbs.db"):
                    continue
                acts.append((r[5], r[0], "modified", r))
            for path, t, kind, info in con.execute("SELECT path, t, kind, info FROM events WHERE t >= ? AND t < ? "
                                                   "AND kind NOT IN ('contents') ORDER BY t DESC LIMIT 4000", (t0, t1)):
                acts.append((t, path, kind, info))
            notes = {d: n for d, n in con.execute("SELECT day, note FROM daynotes WHERE day >= ? AND day < ?",
                                                  (d0.strftime("%Y-%m-%d"), d1.strftime("%Y-%m-%d")))}
        finally:
            con.close()
        _ts, opened = getattr(self, "_opened_cache", (0, {}))
        for path, t in (opened or {}).items():
            if t0 <= t < t1 and not is_sys(norm(path)):
                acts.append((t, path, "opened", ""))
        roots = self._proj_roots()
        days, projs = {}, {}
        for t, path, kind, _x in acts:
            day = datetime.fromtimestamp(t).strftime("%Y-%m-%d")
            dd = days.setdefault(day, {"times": [], "paths": set()})
            dd["times"].append(t)
            dd["paths"].add(path.lower())
            name, root = self.project_of(path, roots)
            pj = projs.setdefault(root.lower(), {"name": name, "root": root, "times": [], "paths": set(), "kinds": {}})
            pj["times"].append(t)
            pj["paths"].add(path.lower())
            pj["kinds"][kind] = pj["kinds"].get(kind, 0) + 1
        out_days = []
        d = d0
        while d < d1:
            k = d.strftime("%Y-%m-%d")
            dd = days.get(k)
            out_days.append({"d": k, "minutes": self._minutes(dd["times"]) if dd else 0, "files": len(dd["paths"]) if dd else 0,
                             "first": min(dd["times"]) if dd else None, "last": max(dd["times"]) if dd else None,
                             "note": notes.get(k, "")})
            d += timedelta(days=1)
        out_proj = sorted(({"name": v["name"], "root": v["root"], "minutes": self._minutes(v["times"]),
                            "files": len(v["paths"]), "first": min(v["times"]), "last": max(v["times"]), "kinds": v["kinds"]}
                           for v in projs.values()), key=lambda x: -x["minutes"])
        res = {"days": out_days, "projects": out_proj, "total": sum(x["minutes"] for x in out_days)}
        if p.get("rows"):
            want = p.get("project")
            rows, seen = [], set()
            for t, path, kind, x in sorted(acts, key=lambda a: -a[0]):
                name, root = self.project_of(path, roots)
                if want and root.lower() != want.lower():
                    continue
                key = (path.lower(), kind if kind != "modified" else "m")
                if key in seen:
                    continue
                seen.add(key)
                if kind == "modified" and isinstance(x, tuple):
                    dct = row_dict(x)
                else:
                    nm = os.path.basename(path.rstrip("\\")) or path
                    ex = os.path.splitext(nm)[1][1:].lower()
                    try:
                        st = os.stat(path)
                        size, isd = st.st_size, os.path.isdir(path)
                    except OSError:
                        size, isd = -1, False
                    dct = row_dict((path, nm, "" if isd else ex, int(isd), -1 if isd else size, t, None, 0))
                    dct["mtime"] = t
                dct["wev"] = {"kind": kind, "t": t, "info": x if isinstance(x, str) else ""}
                h = datetime.fromtimestamp(t).hour
                dct["hdr"] = f"{h:02d}:00 – {h + 1:02d}:00" if single else f"{name}"
                rows.append(dct)
                if len(rows) >= 2500:
                    break
            if not single:
                order = {x["root"].lower(): i for i, x in enumerate(out_proj)}
                rows.sort(key=lambda r_: (order.get(self.project_of(r_["path"], roots)[1].lower(), 999), -(r_["mtime"] or 0)))
            res["rows"] = self.attach_marks(rows)
        return res

    @staticmethod
    def day_note(day, note):
        con = db_connect()
        try:
            note = (note or "").strip()[:1000]
            if note:
                con.execute("INSERT OR REPLACE INTO daynotes(day, note) VALUES(?,?)", (day, note))
            else:
                con.execute("DELETE FROM daynotes WHERE day=?", (day,))
            con.commit()
        finally:
            con.close()
        return {"note": note}

    def worklog_export(self, p):
        """Secilen tarih araligi icin is gunlugu / puantaj (Excel'de acilir)."""
        w = self.worklog(dict(p, rows=False))
        roots = self._proj_roots()
        d0 = datetime.strptime(p["from"], "%Y-%m-%d")
        d1 = datetime.strptime(p.get("to") or p["from"], "%Y-%m-%d")
        dst = unique_target(out_folder(), f"İş günlüğü {d0:%d.%m.%Y}" + (f"-{d1:%d.%m.%Y}" if d1 != d0 else "") + ".csv")
        hm = lambda ts: datetime.fromtimestamp(ts).strftime("%H:%M") if ts else ""
        dur = lambda m: f"{m // 60}:{m % 60:02d}"
        with open(dst, "w", newline="", encoding="utf-8-sig") as f:
            wr = csv.writer(f, delimiter=";")
            wr.writerow(["Tarih", "Gün", "Proje / klasör", "Başlangıç", "Bitiş", "Tahmini süre (sa:dk)", "Dosya sayısı",
                         "Örnek dosyalar", "Günün notu"])
            TRG = ["Pazartesi", "Salı", "Çarşamba", "Perşembe", "Cuma", "Cumartesi", "Pazar"]
            for day in w["days"]:
                if not day["minutes"] and not day["note"]:
                    continue
                dw = self.worklog({"from": day["d"], "to": day["d"], "rows": True})
                by = {}
                for r in dw.get("rows") or []:
                    name, root = self.project_of(r["path"], roots)
                    by.setdefault(root.lower(), []).append(r["name"])
                dt = datetime.strptime(day["d"], "%Y-%m-%d")
                first = True
                for pj in dw["projects"]:
                    names = list(dict.fromkeys(by.get(pj["root"].lower(), [])))[:8]
                    wr.writerow([dt.strftime("%d.%m.%Y"), TRG[dt.weekday()], pj["name"], hm(pj["first"]), hm(pj["last"]),
                                 dur(pj["minutes"]), pj["files"], ", ".join(names), day["note"] if first else ""])
                    first = False
                if first:  # yalnizca not var
                    wr.writerow([dt.strftime("%d.%m.%Y"), TRG[dt.weekday()], "", "", "", "", "", "", day["note"]])
                wr.writerow([dt.strftime("%d.%m.%Y"), TRG[dt.weekday()], "GÜN TOPLAMI", hm(day["first"]), hm(day["last"]),
                             dur(day["minutes"]), day["files"], "", ""])
            wr.writerow([])
            wr.writerow(["", "", "DÖNEM TOPLAMI", "", "", dur(w["total"]), "", "", ""])
            wr.writerow([])
            wr.writerow(["Not: Süreler, dosyaların açılma/değişme anlarından tahmin edilir (her etkinlik öncesi 10 dk); "
                         "toplantı, telefon gibi bilgisayar dışı işler dahil değildir."])
        self._touch([dst])
        os.startfile(dst)
        return {"path": dst}

    @staticmethod
    def export(rows):
        folder = os.path.join(HOME, "Downloads")
        if not os.path.isdir(folder):
            folder = HOME
        path = os.path.join(folder, f"Dosya listesi {datetime.now():%Y-%m-%d %H-%M-%S}.csv")
        with open(path, "w", newline="", encoding="utf-8-sig") as f:
            w = csv.writer(f, delimiter=";")
            w.writerow(["Ad", "Konum", "Tam yol", "Tür", "Boyut (bayt)", "Değiştirilme", "Durum"])
            for r in rows:
                full = r.get("orig") if r.get("del") else r.get("path")
                w.writerow([r.get("name"), os.path.dirname(full or ""), full, "Klasör" if r.get("dir") else (r.get("ext") or "").upper(),
                            "" if r.get("dir") else r.get("size"),
                            datetime.fromtimestamp(r["mtime"]).strftime("%d.%m.%Y %H:%M") if r.get("mtime") else "",
                            "Çöp kutusunda" if r.get("del") else ""])
        os.startfile(path)
        return {"path": path}

    @staticmethod
    def pick_folder(title=None):
        out = {}

        def run():
            root = tk.Tk()
            root.withdraw()
            root.attributes("-topmost", True)
            root.lift()
            root.focus_force()
            d = filedialog.askdirectory(title=title or "Hangi klasörün içinde aransın?", parent=root)
            root.destroy()
            out["path"] = os.path.normpath(d) if d else None
        t = threading.Thread(target=run)
        t.start()
        t.join()
        return out

    @staticmethod
    def locations():
        locs = [{"key": "all", "label": "Tüm bilgisayar", "icon": "pc"},
                {"key": "desktop", "label": "Masaüstü", "icon": "desktop"},
                {"key": "documents", "label": "Belgeler", "icon": "docs"},
                {"key": "downloads", "label": "İndirilenler", "icon": "download"},
                {"key": "pictures", "label": "Resimler", "icon": "pictures"}]
        if onedrive_roots():
            locs.append({"key": "onedrive", "label": "OneDrive", "icon": "cloud"})
        for d in drives():
            locs.append({"key": d, "label": f"Disk {d[0]}:", "icon": "drive"})
        for r_ in net_roots():
            locs.append({"key": r_, "label": "Ağ: " + (os.path.basename(r_.rstrip("\\")) or r_), "icon": "cloud"})
        locs.append({"key": "bin", "label": "Geri Dönüşüm Kutusu", "icon": "bin"})
        return locs


_SPACE_CACHE = {}
_ZONE_CACHE = {}


def file_url(path):
    return "/file?" + urllib.parse.urlencode({"p": path, "t": TOKEN})


ENGINE = None
ENGINE_READY = threading.Event()  # pencere hazirliktan once acilir; API istekleri hazir olana kadar bekler


class Handler(BaseHTTPRequestHandler):
    server_version = "Neredeydi"

    def log_message(self, *a):
        pass

    def _host_ok(self):
        host = (self.headers.get("Host") or "").split(":")[0]
        return host in ("127.0.0.1", "localhost")

    def _send(self, code, body, ctype="application/json; charset=utf-8", extra=None):
        if isinstance(body, (dict, list)):
            body = json.dumps(body, ensure_ascii=False).encode("utf-8")
        elif isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        try:
            self.wfile.write(body)
        except OSError:
            pass

    def do_GET(self):
        if not self._host_ok():
            return self._send(403, {"error": "forbidden"})
        u = urllib.parse.urlparse(self.path)
        qs = urllib.parse.parse_qs(u.query)
        if u.path == "/favicon.ico":
            try:
                with open(ICO_PATH, "rb") as f:
                    return self._send(200, f.read(), "image/x-icon")
            except OSError:
                return self._send(404, b"")
        if (qs.get("t") or [""])[0] != TOKEN:
            return self._send(403, "Bu sayfa yalnızca Neredeydi uygulamasından açılabilir.", "text/plain; charset=utf-8")
        if u.path == "/":
            with open(HTML_PATH, encoding="utf-8") as f:
                html_text = f.read().replace("__TOKEN__", TOKEN)
            return self._send(200, html_text, "text/html; charset=utf-8")
        if u.path == "/file":
            return self._file((qs.get("p") or [""])[0])
        self._send(404, {"error": "yok"})

    def _file(self, path):
        if not path or not os.path.isfile(path):
            return self._send(404, b"")
        ext = os.path.splitext(path)[1][1:].lower()
        if ext in ("tif", "tiff"):
            th = make_thumb(path, os.path.getmtime(path), 1200)
            if not th:
                return self._send(404, b"")
            path, ext = th, "png"
        ctype = mimetypes.guess_type("x." + ext)[0] or "application/octet-stream"
        size = os.path.getsize(path)
        rng = self.headers.get("Range")
        start, end = 0, size - 1
        if rng and rng.startswith("bytes="):
            a, _, b = rng[6:].split(",")[0].strip().partition("-")
            try:
                if a:
                    start = int(a)
                    end = min(int(b), size - 1) if b else size - 1
                else:  # "bytes=-N": son N bayt
                    start = max(0, size - int(b))
            except ValueError:
                start, end = 0, size - 1
            # Video/ses parca parca istenir: her yanitta en fazla 2 MB gonder ki baglanti
            # uzun sure mesgul kalmasin (yoksa arama istekleri sirada bekler).
            end = min(end, start + 2 * MB - 1)
            if start >= size:
                self.send_response(416)
                self.send_header("Content-Range", f"bytes */{size}")
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
        length = max(0, end - start + 1)
        self.send_response(206 if rng else 200)
        self.send_header("Content-Type", ctype)
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(length))
        if rng:
            self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
        self.send_header("Cache-Control", "private, max-age=300")
        self.end_headers()
        try:
            with open(path, "rb") as f:
                f.seek(start)
                left = length
                while left > 0:
                    chunk = f.read(min(1024 * 256, left))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    left -= len(chunk)
        except OSError:
            pass

    def do_POST(self):
        u = urllib.parse.urlparse(self.path)
        ENGINE_READY.wait(120)
        if u.path == "/api/bye" and self._host_ok() and (urllib.parse.parse_qs(u.query).get("t") or [""])[0] == TOKEN:
            ENGINE.bye = time.time()  # pencere kapaniyor
            return self._send(200, {})
        if not self._host_ok() or self.headers.get("X-Token") != TOKEN:
            return self._send(403, {"error": "forbidden"})
        n = int(self.headers.get("Content-Length") or 0)
        try:
            data = json.loads(self.rfile.read(n) or b"{}")
        except ValueError:
            data = {}
        e = ENGINE
        e.last_ping = time.time()
        e.pinged = True
        e.bye = 0
        route = urllib.parse.urlparse(self.path).path
        try:
            if route == "/api/status":
                out = e.status()
            elif route == "/api/search":
                out = e.search(data)
            elif route == "/api/job":
                out = e.poll_job(data.get("id"), int(data.get("offset") or 0))
            elif route == "/api/preview":
                out = e.preview(data)
            elif route == "/api/open":
                out = e.open(data.get("paths") or [])
            elif route == "/api/reveal":
                out = e.reveal(data.get("items") or [])
            elif route == "/api/restore":
                out = e.restore(data.get("items") or [])
            elif route == "/api/export":
                out = e.export(data.get("rows") or [])
            elif route == "/api/pickfolder":
                out = e.pick_folder(data.get("title"))
            elif route == "/api/mark":
                out = e.mark(data.get("path"), data.get("star"), data.get("tags"))
            elif route == "/api/tags":
                out = e.tags()
            elif route == "/api/activity":
                out = e.activity()
            elif route == "/api/related":
                out = e.related(data)
            elif route == "/api/untrash":
                out = e.untrash(data.get("paths") or [])
            elif route == "/api/compare":
                out = e.compare(data.get("a"), data.get("b"))
            elif route == "/api/openmap":
                out = e.open_map(data.get("lat"), data.get("lon"))
            elif route == "/api/trash":
                out = e.trash(data.get("paths") or [])
            elif route == "/api/worklog":
                out = e.worklog(data)
            elif route == "/api/daynote":
                out = e.day_note(data.get("day"), data.get("note"))
            elif route == "/api/worklogexport":
                out = e.worklog_export(data)
            elif route == "/api/history":
                out = e.history(data.get("path"))
            elif route == "/api/remind":
                out = e.remind(data.get("path"), data.get("due"), data.get("text"), data.get("rep"))
            elif route == "/api/remdone":
                out = e.rem_done(data.get("path"))
            elif route == "/api/settings":
                out = e.settings_set(data) if data else e.settings_get()
            elif route == "/api/exportdata":
                out = e.export_data(data.get("ui"))
            elif route == "/api/importdata":
                out = e.import_data()
            elif route == "/api/reread":
                out = e.reread_documents()
            elif route == "/api/clearthumbs":
                out = e.clear_thumbs()
            elif route == "/api/shortcut":
                out = e.shortcut(data.get("kind"), bool(data.get("on")))
            elif route == "/api/clearhist":
                out = e.clear_history(data.get("what"))
            elif route == "/api/update":
                out = check_update(bool(data.get("force")))
            elif route == "/api/openurl":
                out = e.open_url(data.get("url"))
            elif route == "/api/mail":
                out = e.mail_draft(data.get("paths") or [])
            elif route == "/api/print":
                out = e.print_files(data.get("paths") or [])
            elif route == "/api/sheet":
                out = e.sheet(data.get("path"), data.get("i"))
            elif route == "/api/media":
                out = e.media(data.get("path"))
            elif route == "/api/backup":
                out = e.backup_start(data.get("a"), data.get("b"))
            elif route == "/api/backupstat":
                out = e.backup_status()
            elif route == "/api/photos":
                out = e.organize_photos(data.get("folder"), bool(data.get("apply")))
            elif route == "/api/fulltext":
                out = e.full_text(data.get("path"))
            elif route == "/api/comparedocs":
                out = e.compare_docs(data.get("a"), data.get("b"))
            elif route == "/api/imgpdf":
                out = e.images_pdf(data.get("paths") or [])
            elif route == "/api/shrink":
                out = e.shrink_images(data.get("paths") or [], data.get("max"))
            elif route == "/api/pdfinfo":
                out = e.pdf_info(data.get("path"))
            elif route == "/api/pdfextract":
                out = e.pdf_extract(data.get("path"), data.get("pages"), bool(data.get("each")))
            elif route == "/api/organize":
                out = e.organize(data.get("folder"), bool(data.get("apply")))
            elif route == "/api/zip":
                out = e.zip_files(data.get("paths") or [])
            elif route == "/api/gather":
                out = e.gather(data.get("paths") or [], data.get("dest"), bool(data.get("move")))
            elif route == "/api/moveback":
                out = e.move_back(data.get("pairs") or [], data.get("cleanup") or [])
            elif route == "/api/mergepdf":
                out = e.merge_pdf(data.get("paths") or [])
            elif route == "/api/rename":
                out = e.rename(data.get("pairs") or [])
            elif route == "/api/note":
                out = e.set_note(data.get("path"), data.get("note"))
            elif route == "/api/copyfiles":
                out = e.copy_files(data.get("paths") or [])
            elif route == "/api/space":
                out = e.space(data.get("path"))
            elif route == "/api/counts":
                out = e.counts(data)
            elif route == "/api/locations":
                out = e.locations()
            elif route == "/api/rescan":
                e.start_index()
                out = {}
            elif route == "/api/recyclebin":
                os.startfile("shell:RecycleBinFolder")
                out = {}
            else:
                return self._send(404, {"error": "yok"})
        except Exception as ex:  # arayuze hata olarak don
            import traceback
            traceback.print_exc()
            return self._send(500, {"error": str(ex)})
        record_api_events(route, data, out)
        self._send(200, out)


def find_browser():
    pf = [os.environ.get("ProgramFiles(x86)", r"C:\Program Files (x86)"), os.environ.get("ProgramFiles", r"C:\Program Files"),
          os.path.join(os.environ.get("LOCALAPPDATA", ""), "")]
    for base in pf:
        for rel in (r"Microsoft\Edge\Application\msedge.exe", r"Google\Chrome\Application\chrome.exe"):
            pth = os.path.join(base, rel)
            if os.path.isfile(pth):
                return pth
    return None


def window_alive(profile):
    """Uygulama penceresinin tarayicisi (kendi profiliyle) hala calisiyor mu?
    Edge/Chrome calisirken profil klasorunde 'lockfile' dosyasini acik tutar, kapaninca siler."""
    lock = os.path.join(profile, "lockfile")
    if not os.path.exists(lock):
        return False
    try:
        os.remove(lock)  # silinebiliyorsa kimse kullanmiyor demektir (eski, artik dosya)
        return False
    except PermissionError:
        return True
    except OSError:
        return True


def alog(msg):
    """Acilis adimlarini kaydeder (acilis.log): 'masaustunden acilmiyor' gibi sorunlarin teshisi icin."""
    try:
        p_ = os.path.join(APP_DIR, "acilis.log")
        if os.path.exists(p_) and os.path.getsize(p_) > 300_000:
            os.replace(p_, p_ + ".eski")
        with open(p_, "a", encoding="utf-8") as f:
            f.write(f"{datetime.now():%d.%m %H:%M:%S.%f}"[:-3] + f" [{os.getpid()}] {msg}\n")
    except Exception:
        pass


def _app_windows():
    """Ekranda acik Neredeydi uygulama pencereleri (Edge/Chrome'un --app pencereleri, baslik 'Neredeydi')."""
    import ctypes
    from ctypes import wintypes
    u32, k32 = ctypes.windll.user32, ctypes.windll.kernel32
    found = []
    EnumProc = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)

    def cb(h, _l):
        try:
            if not u32.IsWindowVisible(h):
                return True
            buf = ctypes.create_unicode_buffer(256)
            u32.GetWindowTextW(h, buf, 256)
            if not buf.value.startswith("Neredeydi"):
                return True
            cls = ctypes.create_unicode_buffer(64)
            u32.GetClassNameW(h, cls, 64)
            if cls.value != "Chrome_WidgetWin_1":
                return True
            pid = wintypes.DWORD()
            u32.GetWindowThreadProcessId(h, ctypes.byref(pid))
            hp = k32.OpenProcess(0x1000, False, pid.value)  # PROCESS_QUERY_LIMITED_INFORMATION
            if hp:
                nb = ctypes.create_unicode_buffer(520)
                n = wintypes.DWORD(520)
                k32.QueryFullProcessImageNameW(hp, 0, nb, ctypes.byref(n))
                k32.CloseHandle(hp)
                if os.path.basename(nb.value).lower() in ("msedge.exe", "chrome.exe"):
                    found.append(h)
        except Exception:
            pass
        return True
    u32.EnumWindows(EnumProc(cb), 0)
    return found


def focus_app_window(wait=0.0, exclude=()):
    """Acik bir Neredeydi penceresi varsa (kucultulmus/arkada olsa da) one getirir. Bulursa True."""
    import ctypes
    u32 = ctypes.windll.user32
    end = time.time() + wait
    while True:
        hs = [h for h in _app_windows() if h not in exclude]
        if hs:
            h = hs[0]
            try:
                from ctypes import wintypes
                k32 = ctypes.windll.kernel32
                for fn in ("IsIconic", "ShowWindow", "SetForegroundWindow", "BringWindowToTop", "SwitchToThisWindow"):
                    getattr(u32, fn).argtypes = [wintypes.HWND] + ([ctypes.c_int] if fn in ("ShowWindow", "SwitchToThisWindow") else [])
                u32.GetForegroundWindow.restype = wintypes.HWND
                u32.GetWindowThreadProcessId.argtypes = [wintypes.HWND, ctypes.c_void_p]
                u32.AllowSetForegroundWindow(-1)
                u32.ShowWindow(h, 9 if u32.IsIconic(h) else 5)  # SW_RESTORE / SW_SHOW
                # Windows odak calmayi engeller. Yaygin cozum: ALT'a basip birak + o an ondeki pencerenin
                # giris akisina gecici baglanip pencereyi one al.
                u32.keybd_event(0x12, 0, 0, 0)
                u32.keybd_event(0x12, 0, 2, 0)
                fg = u32.GetForegroundWindow()
                ft = u32.GetWindowThreadProcessId(fg, None) if fg else 0
                me = k32.GetCurrentThreadId()
                attached = bool(ft and ft != me and u32.AttachThreadInput(me, ft, True))
                u32.BringWindowToTop(h)
                u32.SetForegroundWindow(h)
                if attached:
                    u32.AttachThreadInput(me, ft, False)
                if u32.GetForegroundWindow() != h:
                    u32.SwitchToThisWindow(h, True)
            except Exception:
                pass
            return True
        if time.time() >= end:
            return False
        time.sleep(0.25)


def close_stale_windows():
    """Bir onceki (kapanmis/coken) calismadan kalan, artik calismayan Neredeydi pencerelerini kapatir;
    kapanmalarini kisa bir sure bekler. Kapatilan pencerelerin listesini dondurur."""
    import ctypes
    stale = _app_windows()
    for h in stale:
        try:
            ctypes.windll.user32.PostMessageW(h, 0x0010, 0, 0)  # WM_CLOSE
        except Exception:
            pass
    end = time.time() + 3
    while stale and time.time() < end and any(h in stale for h in _app_windows()):
        time.sleep(0.1)
    return set(stale)


def show_app(url):
    """Pencereyi goster: aciksa one getir, yoksa ac ve one getir."""
    if focus_app_window():
        alog("show_app: acik pencere one getirildi")
        return
    try:
        import ctypes
        ctypes.windll.user32.AllowSetForegroundWindow(-1)  # acilacak Edge penceresi one gelebilsin
    except Exception:
        pass
    pr = open_window(url)
    alog(f"show_app: pencere acma komutu verildi (tarayici sureci {getattr(pr, 'pid', None)})")
    ok = focus_app_window(wait=8)
    alog(f"show_app: 8 sn icinde pencere {'bulundu ve one getirildi' if ok else 'BULUNAMADI'}")


def open_window(url):
    """Uygulama penceresini acar (adres cubugu olmayan Edge/Chrome penceresi)."""
    br = find_browser()
    alog(f"open_window: tarayici={br}")
    if not br:
        import webbrowser
        webbrowser.open(url)
        return None
    profile = os.path.join(APP_DIR, "pencere")
    return subprocess.Popen([br, f"--app={url}", f"--user-data-dir={profile}", "--no-first-run",
                             "--no-default-browser-check", "--disable-sync", "--disable-features=Translate,msEdgeSidebarV2",
                             "--window-size=1440,900", "--lang=tr"], creationflags=NO_WINDOW)


# ---------------------------------------------------------------- sistem tepsisi (saatin yanindaki simge)
class TrayIcon(threading.Thread):
    """Windows'un kendi bildirim alani simgesi (ek kutuphane yok). Sol tik: ac; sag tik: menu.
    notify() ile Windows bildirimi (balon) gosterir; bildirime tiklaninca da pencere acilir."""
    WM_TRAY = 0x8000 + 1   # WM_APP + 1
    WM_QUITTRAY = 0x8000 + 2

    def __init__(self, on_open, on_rescan, on_quit):
        super().__init__(daemon=True)
        self.on_open, self.on_rescan, self.on_quit = on_open, on_rescan, on_quit
        self.hwnd = None
        self.failed = ""
        self.ok = threading.Event()

    def _nid(self, flags=0):
        import ctypes
        from ctypes import wintypes

        class NOTIFYICONDATAW(ctypes.Structure):
            _fields_ = [("cbSize", wintypes.DWORD), ("hWnd", wintypes.HWND), ("uID", wintypes.UINT),
                        ("uFlags", wintypes.UINT), ("uCallbackMessage", wintypes.UINT), ("hIcon", wintypes.HICON),
                        ("szTip", wintypes.WCHAR * 128), ("dwState", wintypes.DWORD), ("dwStateMask", wintypes.DWORD),
                        ("szInfo", wintypes.WCHAR * 256), ("uVersion", wintypes.UINT),
                        ("szInfoTitle", wintypes.WCHAR * 64), ("dwInfoFlags", wintypes.DWORD),
                        ("guidItem", ctypes.c_byte * 16), ("hBalloonIcon", wintypes.HICON)]
        n = NOTIFYICONDATAW()
        n.cbSize = ctypes.sizeof(NOTIFYICONDATAW)
        n.hWnd, n.uID, n.uFlags = self.hwnd, 1, flags
        return n

    def run(self):
        import ctypes
        from ctypes import wintypes
        u32, s32, k32 = ctypes.windll.user32, ctypes.windll.shell32, ctypes.windll.kernel32
        LRESULT = ctypes.c_ssize_t
        WNDPROC = ctypes.WINFUNCTYPE(LRESULT, wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM)
        u32.DefWindowProcW.argtypes = [wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
        u32.DefWindowProcW.restype = LRESULT
        u32.CreateWindowExW.restype = wintypes.HWND
        u32.CreateWindowExW.argtypes = [wintypes.DWORD, wintypes.LPCWSTR, wintypes.LPCWSTR, wintypes.DWORD, ctypes.c_int,
                                        ctypes.c_int, ctypes.c_int, ctypes.c_int, wintypes.HWND, wintypes.HMENU,
                                        wintypes.HINSTANCE, wintypes.LPVOID]
        u32.LoadImageW.restype = wintypes.HANDLE
        u32.LoadImageW.argtypes = [wintypes.HINSTANCE, wintypes.LPCWSTR, wintypes.UINT, ctypes.c_int, ctypes.c_int, wintypes.UINT]
        u32.TrackPopupMenu.argtypes = [wintypes.HMENU, wintypes.UINT, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                       wintypes.HWND, wintypes.LPVOID]
        u32.CreatePopupMenu.restype = wintypes.HMENU
        u32.AppendMenuW.argtypes = [wintypes.HMENU, wintypes.UINT, ctypes.c_size_t, wintypes.LPCWSTR]
        u32.PostMessageW.argtypes = [wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
        s32.Shell_NotifyIconW.argtypes = [wintypes.DWORD, wintypes.LPVOID]
        s32.Shell_NotifyIconW.restype = wintypes.BOOL
        k32.GetModuleHandleW.restype = wintypes.HMODULE  # 64 bit adres: kirpilirsa pencere rastgele olusmuyordu
        k32.GetModuleHandleW.argtypes = [wintypes.LPCWSTR]
        u32.RegisterClassExW.restype = wintypes.ATOM
        u32.GetMessageW.argtypes = [ctypes.POINTER(wintypes.MSG), wintypes.HWND, wintypes.UINT, wintypes.UINT]
        u32.DispatchMessageW.argtypes = [ctypes.POINTER(wintypes.MSG)]
        u32.TranslateMessage.argtypes = [ctypes.POINTER(wintypes.MSG)]
        u32.LoadIconW.restype = wintypes.HICON
        u32.LoadIconW.argtypes = [wintypes.HINSTANCE, wintypes.LPVOID]
        u32.DestroyMenu.argtypes = [wintypes.HMENU]
        u32.SetForegroundWindow.argtypes = [wintypes.HWND]
        taskbar_created = u32.RegisterWindowMessageW("TaskbarCreated")

        class WNDCLASSEXW(ctypes.Structure):
            _fields_ = [("cbSize", wintypes.UINT), ("style", wintypes.UINT), ("lpfnWndProc", WNDPROC),
                        ("cbClsExtra", ctypes.c_int), ("cbWndExtra", ctypes.c_int), ("hInstance", wintypes.HINSTANCE),
                        ("hIcon", wintypes.HICON), ("hCursor", wintypes.HANDLE), ("hbrBackground", wintypes.HBRUSH),
                        ("lpszMenuName", wintypes.LPCWSTR), ("lpszClassName", wintypes.LPCWSTR), ("hIconSm", wintypes.HICON)]

        def add_icon():
            n = self._nid(0x1 | 0x2 | 0x4)  # NIF_MESSAGE | NIF_ICON | NIF_TIP
            n.uCallbackMessage, n.hIcon, n.szTip = self.WM_TRAY, self.hicon, "Neredeydi — açmak için tıklayın"
            for _ in range(10):  # oturum acilisinda gorev cubugu henuz hazir olmayabilir
                if s32.Shell_NotifyIconW(0, ctypes.byref(n)):  # NIM_ADD
                    return True
                time.sleep(1)
            return False

        def proc(hwnd, msg, wp, lp):
            try:
                if msg == self.WM_TRAY:
                    ev = lp & 0xFFFF
                    if ev in (0x202, 0x203, 0x405):  # sol tik birakma, cift tik, bildirime tiklama
                        threading.Thread(target=self.on_open, daemon=True).start()
                    elif ev == 0x205:  # sag tik
                        m = u32.CreatePopupMenu()
                        u32.AppendMenuW(m, 0, 1, "Neredeydi'yi aç")
                        u32.AppendMenuW(m, 0, 2, "Bilgisayarı yeniden tara")
                        u32.AppendMenuW(m, 0x800, 0, None)  # ayirici
                        u32.AppendMenuW(m, 0, 3, "Çıkış (tamamen kapat)")
                        pt = wintypes.POINT()
                        u32.GetCursorPos(ctypes.byref(pt))
                        u32.SetForegroundWindow(hwnd)
                        cmd = u32.TrackPopupMenu(m, 0x100 | 0x80, pt.x, pt.y, 0, hwnd, None)  # RETURNCMD | NONOTIFY
                        u32.PostMessageW(hwnd, 0, 0, 0)
                        u32.DestroyMenu(m)
                        fn = {1: self.on_open, 2: self.on_rescan, 3: self.on_quit}.get(cmd)
                        if fn:
                            threading.Thread(target=fn, daemon=True).start()
                    return 0
                if msg == taskbar_created:  # Gezgin yeniden basladi: simge kaybolmasin
                    add_icon()
                    return 0
                if msg == self.WM_TRAY + 2:  # "Cikis" komutu (menu disindan da gonderilebilir)
                    threading.Thread(target=self.on_quit, daemon=True).start()
                    return 0
                if msg == self.WM_QUITTRAY:
                    s32.Shell_NotifyIconW(2, ctypes.byref(self._nid()))  # NIM_DELETE
                    u32.PostQuitMessage(0)
                    return 0
            except Exception:
                pass
            return u32.DefWindowProcW(hwnd, msg, wp, lp)

        self._proc = WNDPROC(proc)  # referans tutulmali, yoksa cop toplanir ve cokme olur
        hinst = k32.GetModuleHandleW(None)
        wc = WNDCLASSEXW()
        wc.cbSize = ctypes.sizeof(WNDCLASSEXW)
        wc.lpfnWndProc, wc.hInstance, wc.lpszClassName = self._proc, hinst, "NeredeydiTepsi"
        u32.RegisterClassExW(ctypes.byref(wc))
        self.hwnd = u32.CreateWindowExW(0, "NeredeydiTepsi", "Neredeydi", 0, 0, 0, 0, 0, None, None, hinst, None)
        if not self.hwnd:
            self.failed = f"tepsi penceresi olusturulamadi (hata {k32.GetLastError()})"
            self.ok.set()
            return
        self.hicon = u32.LoadImageW(None, ICO_PATH, 1, 0, 0, 0x10 | 0x40) or u32.LoadIconW(None, ctypes.c_void_p(32512))
        if not add_icon():
            self.failed = f"tepsi simgesi eklenemedi (hata {k32.GetLastError()})"
            self.ok.set()
            return
        self.ok.set()
        msg = wintypes.MSG()
        while u32.GetMessageW(ctypes.byref(msg), None, 0, 0) > 0:
            u32.TranslateMessage(ctypes.byref(msg))
            u32.DispatchMessageW(ctypes.byref(msg))

    def notify(self, title, text):
        """Windows bildirimi (sag altta). Pencere kapaliyken de gorunur."""
        import ctypes
        if not self.ok.wait(5):
            return
        n = self._nid(0x10)  # NIF_INFO
        n.szInfoTitle, n.szInfo, n.dwInfoFlags = title[:63], text[:255], 0x1  # NIIF_INFO
        ctypes.windll.shell32.Shell_NotifyIconW(1, ctypes.byref(n))  # NIM_MODIFY

    def stop(self):
        import ctypes
        if self.hwnd:
            ctypes.windll.user32.PostMessageW(self.hwnd, self.WM_QUITTRAY, 0, 0)
            time.sleep(0.3)


def setup_error_log():
    """Konsolsuz calisirken hatalari hata.log dosyasina yazar."""
    import sys
    import traceback
    os.makedirs(APP_DIR, exist_ok=True)
    log = open(os.path.join(APP_DIR, "hata.log"), "a", encoding="utf-8", buffering=1)
    if sys.stderr is None:
        sys.stderr = log
    if sys.stdout is None:
        sys.stdout = log

    def write(kind, et, ev, tb):
        log.write(f"\n[{datetime.now():%d.%m.%Y %H:%M:%S}] {kind}\n" + "".join(traceback.format_exception(et, ev, tb)))

    sys.excepthook = lambda et, ev, tb: write("hata", et, ev, tb)
    threading.excepthook = lambda a: write(f"is parcacigi {a.thread.name if a.thread else ''}",
                                           a.exc_type, a.exc_value, a.exc_traceback)


def disable_power_throttling(handle=None):
    """Windows 11 penceresi olmayan sureci 'verimlilik moduna' alip islemciyi yavaslatiyor;
    aramalar 3-4 kat yavas calisiyordu. Bu surec (ya da verilen alt surec) icin kapatilir.
    Icerik okuyan surecler dusuk oncelikte kalir: bilgisayari kullanirken yine geri cekilirler."""
    try:
        import ctypes

        class PPTS(ctypes.Structure):
            _fields_ = [("Version", ctypes.c_ulong), ("ControlMask", ctypes.c_ulong), ("StateMask", ctypes.c_ulong)]

        st = PPTS(1, 0x1 | 0x4, 0)  # EXECUTION_SPEED + IGNORE_TIMER_RESOLUTION: kisitlama yok
        k32 = ctypes.windll.kernel32
        h = handle if handle is not None else k32.GetCurrentProcess()
        k32.SetProcessInformation(ctypes.c_void_p(int(h)), 4, ctypes.byref(st), ctypes.sizeof(st))
    except Exception:
        pass


def already_running():
    """Uygulama zaten aciksa onun penceresini yeniden acar ve True dondurur."""
    import ctypes
    try:
        k32 = ctypes.windll.kernel32
        name = "DosyaBulucu_" + hashlib.md5(APP_DIR.lower().encode()).hexdigest()[:12]
        h = k32.CreateMutexW(None, False, name)
        busy = k32.GetLastError() == 183  # hemen oku: sonraki islemler bu degeri degistirir
        already_running._mutex = h
        alog(f"baslatildi: {' '.join(__import__('sys').argv[1:]) or '(arguman yok)'} | kilit {'DOLU (uygulama acik)' if busy else 'bos (ilk ornek)'}")
        if busy:
            # Uygulama zaten acik, su an aciliyor ya da su an kapaniyor.
            # Acik/aciliyorsa: adresi yazilana kadar bekle, sonra pencereyi ac (eskiden adres yoksa sessizce kapaniyordu).
            # Kapaniyorsa: kilit serbest kalinca bu acilis normal sekilde devam etsin (eskiden hicbir pencere acilmiyordu).
            end, t_start, poked = time.time() + 40, time.time(), False
            u32 = ctypes.windll.user32
            u32.FindWindowW.restype = ctypes.c_void_p
            u32.PostMessageW.argtypes = [ctypes.c_void_p, ctypes.c_uint, ctypes.c_size_t, ctypes.c_ssize_t]
            while time.time() < end:
                # Adres dosyasina ulasilamiyorsa (or. uygulama baska bir 'paket' ortaminda baslatilmis ve dosyalari
                # Windows tarafindan baska yere yonlendirilmis) calisan ornegin simgesine "pencereni ac" mesaji gonder.
                if not poked and time.time() - t_start > 1.5:
                    tw = u32.FindWindowW("NeredeydiTepsi", None)
                    if tw:
                        poked = True
                        try:
                            u32.AllowSetForegroundWindow(-1)
                        except Exception:
                            pass
                        u32.PostMessageW(tw, 0x8001, 0, 0x202)  # tepsi simgesine tiklama
                        alog("adres dosyasi yok: calisan ornegin simgesine 'pencereni ac' mesaji gonderildi")
                        if focus_app_window(wait=10):
                            alog("simge uzerinden pencere acildi")
                            return True
                try:
                    with open(PORT_FILE, encoding="utf-8") as f:
                        info = json.load(f)
                    # once acik ornegi uyandir (kapanmak uzereyse vazgecsin); cevap vermezse kapaniyordur
                    import urllib.request as _ur
                    base, tok = info["url"].split("/?t=")
                    _ur.urlopen(_ur.Request(base + "/api/status", data=b"{}", headers={"X-Token": tok}), timeout=5)
                    alog("acik ornek uyandirildi, pencere gosteriliyor")
                    show_app(info["url"])
                    return True
                except Exception as ex:
                    alog(f"acik ornege ulasilamadi: {type(ex).__name__}: {ex}")
                k32.CloseHandle(h)
                h = k32.CreateMutexW(None, False, name)
                busy = k32.GetLastError() == 183
                already_running._mutex = h
                if not busy:
                    return False  # eski surec kapandi: biz basliyoruz
                if time.time() - t_start > 12:
                    break
                time.sleep(0.3)
            # Hicbir yolla ulasilamadi: sessizce kapanma, kullaniciya sor
            alog("calisan ornege ulasilamadi: kullaniciya soruluyor")
            ans = u32.MessageBoxW(None, "Neredeydi arka planda açık görünüyor ama yanıt vermiyor.\n\n"
                                        "Kapatıp yeniden açmamı ister misiniz?", "Neredeydi", 0x4 | 0x30 | 0x10000)
            if ans == 6:  # Evet
                me = os.getpid()
                subprocess.run(["powershell", "-NoProfile", "-Command",
                                "Get-CimInstance Win32_Process -Filter \"Name='pythonw.exe' or Name='python.exe' or "
                                "Name='Neredeydi.exe'\" | Where-Object { ($_.CommandLine -like '*neredeydi*') -and "
                                f"$_.ProcessId -ne {me} -and $_.CommandLine -notlike '*--icerik-tara*' }} | "
                                "ForEach-Object { Stop-Process -Id $_.ProcessId -Force }"],
                               capture_output=True, creationflags=NO_WINDOW, timeout=30)
                alog("yanit vermeyen ornek kapatildi, yeniden baslatiliyor")
                for _ in range(30):
                    k32.CloseHandle(h)
                    h = k32.CreateMutexW(None, False, name)
                    busy = k32.GetLastError() == 183
                    already_running._mutex = h
                    if not busy:
                        return False
                    time.sleep(0.5)
            return True
    except Exception:
        pass
    return False


def content_child():
    """'--icerik-tara' ile baslatilan alt surec: belgeleri okur, ilerlemeyi bir durum dosyasina yazar."""
    q = queue.Queue()
    ci = ContentIndexer(q)
    ci.start()

    def write_state(d):
        tmp = CIDX_STATE + ".tmp"
        try:
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(d, f)
            os.replace(tmp, CIDX_STATE)
        except OSError:
            pass

    write_state({"done": 0, "total": 0})
    while True:
        try:
            msg = q.get(timeout=1)
        except queue.Empty:
            if not ci.is_alive():
                break
            continue
        if msg[0] == "cidx":
            write_state({"done": msg[1], "total": msg[2]})
        elif msg[0] == "cidx_done":
            write_state({"finished": True, "ready": msg[1]})
            break
        elif msg[0] == "cidx_error":
            write_state({"finished": True, "error": msg[1]})
            break


def main():
    global ENGINE
    import sys
    import multiprocessing
    multiprocessing.freeze_support()  # exe icinde belge okuyan yardimci surecler icin
    if "--icerik-tara" in sys.argv:
        setup_error_log()
        disable_power_throttling()
        db_init(check=False)
        content_child()
        return
    setup_error_log()
    if already_running():
        return
    try:
        os.remove(PORT_FILE)  # onceki (duzgun kapanmamis) calismadan kalmissa: ikinci tiklama yanlis adrese gitmesin
    except OSError:
        pass
    disable_power_throttling()
    # Pencere hemen acilir; veritabani ve tarama hazirligi arka planda surer (istekler hazir olunca cevaplanir).
    # Eskiden once hazirlik bitiyordu: pencere saniyelerce gelmiyor, "acilmadi" sanilip tekrar tiklaniyordu.
    # Sabit port: pencere ayarlari (sabitlenenler, kayitli aramalar, son aramalar) adrese bagli saklanir;
    # port her acilista degisirse bunlar kayboluyordu. Dolu ise siradakini, o da olmazsa rastgeleyi dene.
    class _Srv(ThreadingHTTPServer):
        allow_reuse_address = False  # Windows'ta SO_REUSEADDR baska programin portuna da baglanmaya izin verir

        def server_bind(self):
            import socket
            if hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
                self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
            super().server_bind()

    srv = None
    for port in (47391, 47392, 47393, 47394, 0):
        try:
            srv = _Srv(("127.0.0.1", port), Handler)
            break
        except OSError:
            continue
    srv.daemon_threads = True
    url = f"http://127.0.0.1:{srv.server_address[1]}/?t={TOKEN}"
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    tray_start = "--tepside" in sys.argv and load_settings().get("tray_on", True)
    win = None
    if not os.environ.get("DOSYABULUCU_NOWINDOW"):
        stale = set()
        try:
            stale = close_stale_windows()  # onceki calismadan kalan "baglanti yok" pencereleri
        except Exception:
            pass
        if not tray_start:
            try:
                import ctypes
                ctypes.windll.user32.AllowSetForegroundWindow(-1)
            except Exception:
                pass
            win = open_window(url)
            threading.Thread(target=focus_app_window, args=(10, stale), daemon=True).start()
    with open(PORT_FILE, "w", encoding="utf-8") as f:
        json.dump({"url": url, "pid": os.getpid()}, f)
    ENGINE = Engine()
    ENGINE_READY.set()

    # Uygulamayi YALNIZCA pencere gercekten kapandiginda kapat.
    # (Eskiden "15 dk haber yoksa kapan" kurali vardi; bilgisayar uykudan uyaninca ya da pencere
    # uzun sure simge durumundayken sunucu kapaniyor, pencere donmus gibi kaliyordu.)
    profile = os.path.join(APP_DIR, "pencere")
    started = time.time()
    gone = 0
    st = {"win": win, "hidden": win is None and tray_start, "quit": False}
    tray = None

    def reopen():
        alog("tepsiden ac istendi")
        if focus_app_window():
            st.update(hidden=False)
            return
        try:
            import ctypes
            ctypes.windll.user32.AllowSetForegroundWindow(-1)
        except Exception:
            pass
        st.update(win=open_window(url), hidden=False)
        focus_app_window(wait=8)
        nonlocal_started[0] = time.time()
    nonlocal_started = [started]
    if load_settings().get("tray_on", True) and (not os.environ.get("DOSYABULUCU_NOWINDOW") or os.environ.get("DOSYABULUCU_TRAYTEST")):
        try:
            tray = TrayIcon(reopen, ENGINE.start_index, lambda: st.update(quit=True))
            tray.start()
            if not tray.ok.wait(15) or tray.failed:
                print("tepsi kullanilamiyor:", tray.failed or "zaman asimi", file=sys.stderr)
                tray = None  # simge yoksa pencere kapaninca uygulama da kapansin (gorunmez kalmasin)
        except Exception:
            tray = None
    notified, last_rem = set(), 0
    while True:
        time.sleep(1)
        if st["quit"]:
            break
        now = time.time()
        if tray and now - last_rem > 60:  # zamani gelen hatirlatmalar: pencere kapali olsa da Windows bildirimi
            last_rem = now
            try:
                c_ = db_connect()
                due = c_.execute("SELECT path, due, text FROM reminders WHERE due <= ?", (now,)).fetchall()
                c_.close()
                for pth, dv, tx in due:
                    if (pth, dv) not in notified:
                        notified.add((pth, dv))
                        if now - dv < 7 * 86400:
                            tray.notify("⏰ Hatırlatma", os.path.basename(pth) + (f" — {tx}" if tx else ""))
            except sqlite3.Error:
                pass
        closed = bool(ENGINE.bye and now - ENGINE.bye > 6)  # pencere kapatildi (sayfa yenileme degil)
        if not closed and st["win"] is not None and not st["hidden"] and now - nonlocal_started[0] > 30:
            gone = 0 if window_alive(profile) else gone + 1
            closed = gone >= 3  # uygulama penceresinin tarayicisi tamamen kapanmis (cokme vb.)
        if not closed:
            continue
        if tray and load_settings().get("tray_on", True):
            ENGINE.bye, gone = 0, 0
            st.update(win=None, hidden=True)
            s_ = load_settings()
            if not s_.get("tray_hint_shown"):
                s_["tray_hint_shown"] = True
                save_settings(s_)
                tray.notify("Neredeydi arka planda çalışıyor",
                            "Yeni dosyaları ve hatırlatmaları izlemeye devam ediyor. Açmak için saatin yanındaki simgeye "
                            "tıklayın; kapatmak için simgeye sağ tıklayıp Çıkış deyin.")
            continue
        break
    try:
        os.remove(PORT_FILE)  # once adres: bu andan sonraki tiklamalar yeni ornek baslatsin
    except OSError:
        pass
    if tray:
        tray.stop()
    ENGINE.shutdown()
    mark_clean_exit()
    srv.shutdown()
    # Arka plandaki is parcaciklarini (zamanlayici, canli takip...) beklemeden hemen kapan: yoksa surec bir sure
    # daha yasayip kilidi tutuyordu ve o arada cift tiklanirsa pencere acilmiyordu.
    try:
        logging.shutdown()
        sys.stdout and sys.stdout.flush()
        sys.stderr and sys.stderr.flush()
    except Exception:
        pass
    os._exit(0)


if __name__ == "__main__":
    main()
