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
import math
import string
import sqlite3
import zipfile
import logging
import threading
import subprocess
import tempfile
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


# Kullanicinin kendi emegi olan kayitlar: dosya listesi yeniden taranir ama bunlar yeniden uretilemez.
USER_TABLES = {
    "marks": (("path", "star", "tags", "t"), "path TEXT PRIMARY KEY, star INTEGER DEFAULT 0, tags TEXT DEFAULT '', t REAL"),
    "notes": (("path", "note", "nnote", "t"), "path TEXT PRIMARY KEY, note TEXT, nnote TEXT, t REAL"),
    "reminders": (("path", "due", "text", "t", "rep"), "path TEXT PRIMARY KEY, due REAL, text TEXT, t REAL, rep TEXT"),
    "daynotes": (("day", "note"), "day TEXT PRIMARY KEY, note TEXT"),
    "runs": (("path", "n", "t"), "path TEXT PRIMARY KEY, n INTEGER, t REAL"),
    "radar_off": (("key", "t"), "key TEXT PRIMARY KEY, t REAL"),
    "calev": (("path", "kind", "due", "day", "eid", "t", "tm", "title"),
              "path TEXT, kind TEXT, due REAL, day TEXT, eid TEXT, t REAL, tm TEXT, title TEXT, PRIMARY KEY(path, kind)"),
    "mailatt": (("key", "path", "hash", "sender", "subject", "received", "eid", "dup", "outgoing", "recipients"),
                "key TEXT PRIMARY KEY, path TEXT, hash TEXT, sender TEXT, subject TEXT, received REAL, eid TEXT, "
                "dup INTEGER DEFAULT 0, outgoing INTEGER DEFAULT 0, recipients TEXT"),
}
FOLLOW_TABLES = ("marks", "notes", "reminders", "calev")  # dosya tasininca pesinden gitmesi gerekenler
BACKUP_DIR = os.path.join(APP_DIR, "yedekler")
BACKUP_KEEP = 14
BAD_DB = os.path.join(APP_DIR, "index.bozuk.db")
REPAIR_FLAG = os.path.join(APP_DIR, "onarim_gerekli")
RECOVERY_PATH = os.path.join(APP_DIR, "kurtarma.json")
_backup_lock = threading.Lock()


def _is_corrupt(e):
    """Dosya gercekten bozuk mu? Kilitli / dolu disk / okuma hatasi bozukluk DEGILDIR: o durumda hicbir sey silinmez."""
    code = getattr(e, "sqlite_errorcode", None)
    if code is not None:
        return (code & 0xFF) in (11, 26)  # SQLITE_CORRUPT, SQLITE_NOTADB
    return "malformed" in str(e) or "not a database" in str(e)


def _open_checked(init, path, check):
    """Veritabanini hazirlar. True: saglam, False: bozuk. Gecici hatalarda (kilit vb.) bekleyip yeniden dener."""
    for i in range(4):
        try:
            init()
            if not check:
                return True
            con = sqlite3.connect(path, timeout=30)
            try:
                return con.execute("PRAGMA quick_check").fetchone()[0] == "ok"
            finally:
                con.close()
        except sqlite3.DatabaseError as e:
            if _is_corrupt(e):
                return False
            if i == 3:
                raise
        time.sleep(1.5)


def db_init(check=True, repair=True):
    """Dizini hazirlar; dosya bozulmussa kullanicinin kayitlarini kurtarip yeniden olusturur (dosyalar yeniden taranir).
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
    if repair and os.path.exists(REPAIR_FLAG):
        check = True
    fresh = not os.path.exists(DB_PATH) or not os.path.getsize(DB_PATH)
    ok = _open_checked(_db_init, DB_PATH, check)
    if repair and not ok:
        db_repair()
    elif repair and fresh:
        data = newest_backup()
        if data:  # dizin dosyasi ortadan kalkmis ama yedek duruyor
            _finish_recovery(data, {}, "missing")
    cdb_init(check)


def _salvage(path):
    """Bozuk veritabanindan okunabilen kullanici kayitlari: {tablo: (satirlar, eksiksiz_mi)}."""
    out = {}
    want = {t: c for t, (c, _d) in USER_TABLES.items()}
    want["events"] = ("path", "t", "kind", "info", "src")
    try:
        con = sqlite3.connect(path, timeout=10)
    except sqlite3.Error:
        return out
    try:
        con.text_factory = lambda b: b.decode("utf-8", "replace")
        for t, cols in want.items():
            try:
                have = {r[1] for r in con.execute(f"PRAGMA table_info({t})")}
            except sqlite3.Error:
                continue
            if cols[0] not in have:
                continue
            sel = ", ".join(c if c in have else "NULL" for c in cols)
            got, full = {}, False
            for order in ("", " ORDER BY rowid DESC"):  # bozuk yere takilirsa bir de sondan basa oku
                try:
                    for r in con.execute(f"SELECT rowid, {sel} FROM {t}{order}"):
                        if isinstance(r[1], str) and r[1] and not any(isinstance(x, str) and "\ufffd" in x for x in r[1:]):
                            got[r[0]] = list(r[1:])
                    full = True
                    break
                except (sqlite3.Error, OverflowError):
                    continue
            out[t] = (list(got.values()), full)
    finally:
        con.close()
    return out


def put_user_rows(con, data):
    """Yedekteki kayitlari yazar (var olanlarin uzerine; baska hicbir sey silinmez)."""
    counts = {}
    for t, (cols, ddl) in USER_TABLES.items():
        rows = [r for r in data.get(t) or [] if isinstance(r, list) and len(r) == len(cols) and isinstance(r[0], str)]
        if not rows:
            counts[t] = 0
            continue
        con.execute(f"CREATE TABLE IF NOT EXISTS {t}({ddl})")
        have = {r[1] for r in con.execute(f"PRAGMA table_info({t})")}
        for c in cols:
            if c not in have:
                con.execute(f"ALTER TABLE {t} ADD COLUMN {c}")
        con.executemany(f"INSERT OR REPLACE INTO {t}({', '.join(cols)}) VALUES({', '.join('?' * len(cols))})", rows)
        counts[t] = len(rows)
    return counts


def get_user_rows(con, tables=None):
    out = {}
    for t in tables or USER_TABLES:
        cols = USER_TABLES[t][0]
        have = {r[1] for r in con.execute(f"PRAGMA table_info({t})")}
        out[t] = [] if cols[0] not in have else [
            list(r) for r in con.execute(f"SELECT {', '.join(c if c in have else 'NULL' for c in cols)} FROM {t} ORDER BY 1")]
    return out


def _finish_recovery(backup, saved, why):
    con = db_connect()
    try:
        before = {}
        for t in USER_TABLES:
            rows, full = saved.get(t, ([], False))
            # tablo eksiksiz okunduysa en gunceli odur; degilse once yedek, uzerine okunabilen yeni kayitlar
            before[t] = rows if full else list((backup or {}).get(t) or []) + rows
        put_user_rows(con, before)
        ev = saved.get("events", ([], False))[0]
        if ev:
            con.executemany("INSERT INTO events(path, t, kind, info, src) VALUES(?,?,?,?,?)", ev)
        con.commit()
        counts = {t: con.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0]
                  for t in ("marks", "notes", "reminders", "daynotes")}
    finally:
        con.close()
    try:
        with open(RECOVERY_PATH, "w", encoding="utf-8") as f:
            json.dump({"t": time.time(), "why": why, "counts": counts, "backup": (backup or {}).get("created")}, f)
    except OSError:
        pass


def db_repair():
    """Bozuk dizin: once icindeki notlar vb. okunur, dosya kenara alinir, yenisi kurulup kayitlar geri yazilir."""
    try:
        open(REPAIR_FLAG, "w").close()  # yarida kalirsa bir sonraki acilista yeniden denenir
    except OSError:
        pass
    saved = _salvage(DB_PATH)
    _db_remove(BAD_DB)
    import gc
    gc.collect()  # hata veren islemden kalan acik baglanti dosyayi tutmasin
    for i in range(20):
        try:
            os.replace(DB_PATH, BAD_DB)
            break
        except OSError:
            if i == 19:
                raise sqlite3.DatabaseError("Dizin dosyası bozuk ve şu an kullanımda; uygulama yeniden açılınca onarılacak.")
            time.sleep(0.5)
    for suf in ("-wal", "-shm"):
        try:
            os.replace(DB_PATH + suf, BAD_DB + suf)
        except OSError:
            pass
    _db_init()
    _finish_recovery(newest_backup(), saved, "corrupt")
    if all(saved.get(t, ([], False))[1] for t in ("marks", "notes", "reminders", "daynotes")):
        _db_remove(BAD_DB)  # hepsi eksiksiz okundu; buyuk bozuk dosyayi saklamaya gerek yok
    try:
        os.remove(REPAIR_FLAG)
    except OSError:
        pass


# ---- otomatik yedek
def backup_files():
    """[(yol, zaman)] en yeniden eskiye."""
    try:
        out = [(e.path, e.stat().st_mtime) for e in os.scandir(BACKUP_DIR) if e.name.endswith(".json")]
    except OSError:
        return []
    return sorted(out, key=lambda x: -x[1])


def read_backup(path):
    try:
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, dict) and d.get("app") == "Neredeydi" else None
    except (OSError, ValueError):
        return None


def newest_backup():
    for p_, _t in backup_files():
        d = read_backup(p_)  # son yedek okunamiyorsa bir oncekine gec
        if d:
            return d
    return None


def auto_backup(prefix="Otomatik yedek", force=False):
    """Kullanici kayitlarini gunluk dosyaya yazar. Degisiklik yoksa ya da kayit hic yoksa yazmaz
    (bos bir dizin, dolu yedegin yerine gecmesin). Yazdiysa dosya yolunu dondurur."""
    with _backup_lock:
        con = db_connect()
        try:
            data = get_user_rows(con)
        finally:
            con.close()
        if not any(data[t] for t in ("marks", "notes", "reminders", "daynotes", "radar_off", "calev", "mailatt")):
            return None
        data["settings"] = {k: v for k, v in load_settings().items() if k not in ("last_update", "update_info")}
        if not force:
            old = newest_backup()
            if old and all(old.get(k) == json.loads(json.dumps(v)) for k, v in data.items()):
                return None
        now = datetime.now()
        data = dict({"app": "Neredeydi", "version": APP_VERSION, "created": now.isoformat(timespec="seconds"), "ui": {}}, **data)
        os.makedirs(BACKUP_DIR, exist_ok=True)
        dst = os.path.join(BACKUP_DIR, f"{prefix} {now:%Y-%m-%d}{now.strftime(' %H%M%S') if force else ''}.json")
        tmp = dst + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False)
            f.flush()
            os.fsync(f.fileno())  # elektrik kesilse de yarim dosya kalmasin
        os.replace(tmp, dst)
        for pre, keep in (("Otomatik yedek", BACKUP_KEEP), ("Geri yükleme öncesi", 3)):
            for p_, _t in [x for x in backup_files() if os.path.basename(x[0]).startswith(pre)][keep:]:
                try:
                    os.remove(p_)
                except OSError:
                    pass
        return dst


# ---- tasinan dosyanin kayitlari
def repath_user(con, old, new):
    """Not, yildiz, hatirlatma vb. dosyanin (klasorse icindekilerin de) yeni yoluna gecer.
    Yeni yerde zaten kayit varsa ona dokunulmaz."""
    n = 0
    for t in FOLLOW_TABLES + ("runs",):
        try:
            n += con.execute(f"UPDATE OR IGNORE {t} SET path=? WHERE path=?", (new, old)).rowcount
            n += con.execute(f"UPDATE OR IGNORE {t} SET path=? || substr(path, ?) WHERE substr(path, 1, ?) = ? COLLATE NOCASE",
                             (new, len(old) + 1, len(old) + 1, old + "\\")).rowcount
        except sqlite3.OperationalError as e:
            if "no such table" not in str(e):
                raise
    return n


def remember_marked(con):
    """Notlu/yildizli dosyalarin adi, boyutu, tarihi: dosya kaybolursa yeni yerinde bununla taninir."""
    con.execute("CREATE TABLE IF NOT EXISTS izler(path TEXT PRIMARY KEY, nname TEXT, ext TEXT, size INTEGER, mtime REAL)")
    for t in FOLLOW_TABLES:
        try:
            con.execute(f"INSERT OR REPLACE INTO izler SELECT f.path, f.nname, f.ext, f.size, f.mtime FROM files f "
                        f"JOIN {t} u ON u.path=f.path WHERE f.is_dir=0 AND f.deleted=0")
        except sqlite3.OperationalError as e:
            if "no such table" not in str(e):
                raise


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
    if not _open_checked(_cdb_init, CDB_PATH, check):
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
        bad = False
        try:
            self._run()
        except sqlite3.DatabaseError as e:
            bad = _is_corrupt(e)
            if not bad:
                self.q.put(("index_error", str(e)))
        except Exception as e:  # tarama hatasi arayuzu dusurmesin
            self.q.put(("index_error", str(e)))
        if bad:  # hata blogunun disinda: _run'in acik baglantisi kapanmis olur, dosya kenara alinabilir
            try:
                db_repair()
                self._run()
            except Exception as e:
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
        """Notlu, yildizli, hatirlatmali dosya tasinmis ya da adi degismisse kayitlari yeni yerine aktar."""
        con.execute("CREATE TABLE IF NOT EXISTS izler(path TEXT PRIMARY KEY, nname TEXT, ext TEXT, size INTEGER, mtime REAL)")
        have = {r[0] for r in con.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        un = " UNION ".join(f"SELECT path FROM {t}" for t in FOLLOW_TABLES if t in have)
        lost = con.execute(f"SELECT u.path, COALESCE(z.nname, g.nname), COALESCE(z.size, g.size), COALESCE(z.mtime, g.mtime), "
                           f"COALESCE(z.ext, g.ext) FROM ({un}) u LEFT JOIN izler z ON z.path=u.path LEFT JOIN gone g ON g.path=u.path "
                           "WHERE NOT EXISTS (SELECT 1 FROM files f WHERE f.path=u.path AND f.deleted=0) "
                           "AND NOT EXISTS (SELECT 1 FROM files f WHERE f.orig=u.path AND f.deleted=1)").fetchall()
        for path, nname, size, mtime, ext in lost:
            if not size or size < 0 or os.path.lexists(path) or not os.path.exists(os.path.splitdrive(path)[0] + "\\"):
                continue  # dosya yerinde (taranmayan klasor) ya da diski / agi takili degil
            c = con.execute("SELECT path, nname, mtime FROM files WHERE size=? AND ext=? AND deleted=0 AND is_dir=0 "
                            "LIMIT 50", (size, ext)).fetchall()
            hit = [x for x in c if x[1] == nname] or [x for x in c if abs((x[2] or 0) - (mtime or 0)) < 2]
            if len(hit) == 1:
                repath_user(con, path, hit[0][0])
        remember_marked(con)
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

    SCRIPT = ("ocr.ps1", _OCR_PS)

    def __init__(self):
        self.proc = None
        self.failed = False

    def _start(self):
        script = write_script(*self.SCRIPT)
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
        self.moves = []    # (zaman, eski, yeni): notlari birkac saniye sonra tasinacaklar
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
                self._carry_notes()
            except Exception:
                import traceback
                traceback.print_exc()
            if e.scan.get("running"):
                continue
            with self.lock:
                todo, self.pending = self.pending, set()
            if todo:
                if getattr(e, "vers", None):
                    e.vers.queue(todo)
                try:
                    self.apply(todo)
                except Exception:
                    import traceback
                    traceback.print_exc()
            if self.content_due and time.time() > self.content_due and not e.scan.get("running") \
                    and load_settings().get("content_on", True):
                self.content_due = 0
                e.start_content_index()

    def _carry_notes(self):
        """Windows'ta adi degisen / tasinan dosyanin notu, yildizi, hatirlatmasi da yeni yere gecer. Hemen degil, 5 sn
        sonra: bazi programlar kaydederken asil dosyayi .bak yapip yerine yenisini yazar; eski ad geri geldiyse
        dosya tasinmamistir."""
        now = time.time()
        todo = [m for m in self.moves if now - m[0] >= 5]
        if not todo:
            return
        self.moves = [m for m in self.moves if now - m[0] < 5]
        rest = todo + self.moves
        con = db_connect()
        try:
            for i, (_t, old, new) in enumerate(todo):
                wait = None
                if not os.path.lexists(new):  # ardindan bir daha adi degismis / tasinmis olabilir: sonuna kadar izle
                    for k, m in enumerate(rest[i + 1:], i + 1):
                        if m[1] == new:
                            new, wait = m[2], m[0] if k >= len(todo) else None
                if wait:
                    self.moves.append((wait, old, new))
                    continue
                same = os.path.normcase(old) == os.path.normcase(new)  # yalniz buyuk/kucuk harf degismis
                if os.path.lexists(new) and (same or not os.path.lexists(old)):
                    repath_user(con, old, new)
                    if getattr(self.engine, "vers", None):
                        self.engine.vers.repath([(old, new)])
            con.commit()
        finally:
            con.close()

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
                    self.moves.append((now, o, p_))
                else:
                    out.append((p_, "moved", os.path.dirname(o), "", True))
                    self.moves.append((now, o, p_))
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
                    self.moves.append((now, pp, p_))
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
            if gone:
                remember_marked(con)  # listeden cikmadan once: tasindiysa bir sonraki taramada taninsin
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
APP_VERSION = "1.8.0"
REPO = "semih-arslan-dev/neredeydi"
SETTINGS_PATH = os.path.join(APP_DIR, "ayarlar.json")
DEFAULT_SETTINGS = {"theme": "auto", "exclude": [], "update_check": False, "last_update": 0, "update_info": None,
                    # arama
                    "search_mode": "name", "hide_sys": True, "show_del": True, "smart": True, "max_results": 3000,
                    # tarama
                    "scan_mode": "start", "drives_off": [], "content_on": True, "ocr_on": True, "live_on": True,
                    # gorunum ve davranis
                    "font": "normal", "density": "normal", "palette": "pro", "mail_on": False, "mail_months": "3", "confirm_trash": True,
                    "tray_on": True, "net_roots": [], "vers_on": True, "vers_mb": 1024}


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
ANALYSIS_VER = "7"  # kurallar degisince eski sonuclar yeniden hesaplansin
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


# ---------------------------------------------------------------- fatura listesi ve mutabakat (ERP'den gelen Excel)
TABLE_EXT = {"xlsx", "xlsm", "xls", "csv", "tsv", "txt"}
_XLS_PS = r"""param($src, $dst)
$x = New-Object -ComObject Excel.Application
$x.Visible = $false; $x.DisplayAlerts = $false
try { $wb = $x.Workbooks.Open($src, 0, $true); $wb.SaveAs($dst, 51); $wb.Close($false) }
finally { $x.Quit(); [void][Runtime.InteropServices.Marshal]::ReleaseComObject($x) }
"""


def xls_to_xlsx(path):
    """Eski .xls (ERP ciktilarinda sik) -> gecici .xlsx; bilgisayarda Excel kuruluysa."""
    st = os.stat(path)
    d = os.path.join(APP_DIR, "xls")
    os.makedirs(d, exist_ok=True)
    dst = os.path.join(d, hashlib.md5(f"{path.lower()}|{st.st_mtime}|{st.st_size}".encode()).hexdigest()[:16] + ".xlsx")
    if not os.path.exists(dst):
        script = write_script("xls_cevir.ps1", _XLS_PS)
        try:
            subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script, path, dst],
                           capture_output=True, timeout=180, creationflags=NO_WINDOW)
        except (OSError, subprocess.SubprocessError):
            pass
    if not os.path.exists(dst):
        raise ValueError("Bu eski .xls dosyası okunamadı. Dosyayı Excel'de açıp “Farklı kaydet → Excel Çalışma Kitabı (.xlsx)” "
                         "deyin, sonra yeni dosyayı seçin.")
    return dst


def _excel_date(v):
    try:
        return datetime(1899, 12, 30) + timedelta(days=float(v))
    except (ValueError, OverflowError):
        return None


def read_table(path, sheet=0, max_rows=100000):
    """Tum satirlar, ham degerlerle: sayi -> float, tarih -> datetime, gerisi str."""
    import xml.etree.ElementTree as ET
    ext = os.path.splitext(path)[1].lower().lstrip(".")
    if ext in ("csv", "tsv", "txt"):
        with open(path, "rb") as f:
            raw = f.read(30_000_000)
        for enc in ("utf-8-sig", "cp1254", "latin-1"):
            try:
                txt = raw.decode(enc)
                break
            except UnicodeDecodeError:
                continue
        lines = txt.splitlines()
        sample = "\n".join(lines[:20])
        delim = "\t" if ext == "tsv" else max([";", ",", "\t", "|"], key=sample.count)
        rows = [[c.strip() for c in r] for r in csv.reader(lines[:max_rows], delimiter=delim)]
        return {"sheets": [], "sheet": 0, "rows": rows}
    if ext == "xls":
        path = xls_to_xlsx(path)
    ns = "{http://schemas.openxmlformats.org/spreadsheetml/2006/main}"
    rel_ns = "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}"
    try:
        z = zipfile.ZipFile(path)
    except zipfile.BadZipFile:
        raise ValueError("Dosya Excel tablosu olarak açılamadı (bozuk ya da farklı biçimde olabilir).")
    with z:
        names = set(z.namelist())
        shared = []
        if "xl/sharedStrings.xml" in names:
            for si in ET.fromstring(z.read("xl/sharedStrings.xml")).iter(ns + "si"):
                shared.append("".join(t.text or "" for t in si.iter(ns + "t")))
        # hangi hucre bicimleri tarih? (yerlesik 14-22, 45-47 ya da icinde g/a/y gecen ozel bicim)
        date_xf = set()
        if "xl/styles.xml" in names:
            try:
                stl = ET.fromstring(z.read("xl/styles.xml"))
                custom = {}
                for nf in stl.iter(ns + "numFmt"):
                    code = re.sub(r'"[^"]*"|\[[^\]]*\]', "", (nf.get("formatCode") or "").lower())
                    custom[int(nf.get("numFmtId"))] = bool(re.search(r"[dy]|m{1,4}(?![^;]*[hs])", code)) and "0.0" not in code
                xfs = stl.find(ns + "cellXfs")
                for i, xf in enumerate(xfs if xfs is not None else []):
                    fid = int(xf.get("numFmtId") or 0)
                    if 14 <= fid <= 22 or 45 <= fid <= 47 or custom.get(fid):
                        date_xf.add(i)
            except (ET.ParseError, ValueError):
                pass
        sheets, targets = [], []
        try:
            wb = ET.fromstring(z.read("xl/workbook.xml"))
            rels = ET.fromstring(z.read("xl/_rels/workbook.xml.rels"))
            target = {r.get("Id"): r.get("Target") for r in rels}
            for sh in wb.iter(ns + "sheet"):
                sheets.append(sh.get("name"))
                tgt = target.get(sh.get(rel_ns + "id"), "")
                targets.append("xl/" + tgt.lstrip("/").replace("xl/", "", 1) if tgt else None)
        except (KeyError, ET.ParseError):
            pass
        sheet = min(max(0, int(sheet or 0)), max(0, len(targets) - 1))
        part = targets[sheet] if targets else None
        if not part or part not in names:
            cands = sorted(n for n in names if n.startswith("xl/worksheets/sheet"))
            part = cands[0] if cands else None
        rows = []
        if part:
            with z.open(part) as f:
                for _ev, el in ET.iterparse(f):
                    if el.tag != ns + "row":
                        continue
                    cells = {}
                    for c in el.iter(ns + "c"):
                        ci = _col_index(c.get("r") or "A")
                        if ci > 200:
                            continue
                        t, v = c.get("t"), c.find(ns + "v")
                        if t == "s" and v is not None:
                            try:
                                val = shared[int(v.text)]
                            except (ValueError, IndexError, TypeError):
                                val = ""
                        elif t == "inlineStr":
                            val = "".join(x.text or "" for x in c.iter(ns + "t"))
                        elif t in ("str", "e"):
                            val = v.text or "" if v is not None else ""
                        elif t == "b":
                            val = "DOĞRU" if v is not None and v.text == "1" else "YANLIŞ"
                        elif v is not None and v.text:
                            try:
                                val = float(v.text)
                                if int(c.get("s") or 0) in date_xf:
                                    val = _excel_date(val) or val
                            except ValueError:
                                val = v.text
                        else:
                            val = ""
                        cells[ci] = val.strip() if isinstance(val, str) else val
                    r_attr = el.get("r")
                    if r_attr and r_attr.isdigit():  # bos satirlari da koru (satir numaralari Excel ile ayni kalsin)
                        while len(rows) < int(r_attr) - 1:
                            rows.append([])
                    rows.append([cells.get(k, "") for k in range(max(cells) + 1)] if cells else [])
                    el.clear()
                    if len(rows) >= max_rows:
                        break
        return {"sheets": sheets, "sheet": sheet, "rows": rows}


# Sutun basliklarindan anlam cikarma. Sira onemli: ilk tutan kural kazanir.
REC_ROLES = [
    ("vade", ["vade"], []),
    ("doviz", ["doviz cinsi", "para birimi", "doviz", "currency", "pb"], ["kur", "tutar", "toplam"]),
    ("kdv_orani", ["kdv orani", "kdv %", "kdv(%)", "vergi orani"], []),
    ("vkn", ["vkn", "tckn", "vergi no", "vergi numarasi", "vergi kimlik", "tc kimlik", "vergi/tc"], ["daire"]),
    ("belge", ["fatura no", "fatura numarasi", "faturano", "belge no", "belge numarasi", "evrak no", "evrak numarasi",
               "fis no", "seri sira", "seri-sira", "dokuman no", "doc no", "invoice no", "fatura seri"], []),
    ("tarih", ["fatura tarihi", "belge tarihi", "evrak tarihi", "islem tarihi", "fis tarihi", "tarih", "date"], []),
    ("firma", ["cari unvan", "cari adi", "cari hesap adi", "unvan", "firma", "musteri", "tedarikci", "satici", "alici",
               "hesap adi", "cari", "customer", "vendor", "supplier"], ["kod", "no", "vergi"]),
    ("matrah", ["matrah", "kdv haric", "kdv'siz", "ara toplam", "net tutar", "tutar (kdv haric)", "mal hizmet tutari"], []),
    ("kdv", ["hesaplanan kdv", "kdv tutari", "kdv"], ["dahil", "haric", "oran", "%", "toplam"]),
    ("toplam", ["genel toplam", "fatura tutari", "fatura toplami", "kdv dahil", "odenecek", "toplam tutar", "toplam",
                "tutar", "amount", "total"], ["kdv tutari", "matrah", "haric", "doviz"]),
    ("borc", ["borc"], ["bakiye"]),
    ("alacak", ["alacak"], ["bakiye"]),
    ("aciklama", ["aciklama", "description"], []),
]
ROLE_LABELS = {"firma": "Firma / cari", "vkn": "VKN / TCKN", "belge": "Belge (fatura) no", "tarih": "Tarih",
               "vade": "Vade", "matrah": "Matrah", "kdv": "KDV", "toplam": "Toplam / tutar", "borc": "Borç",
               "alacak": "Alacak", "doviz": "Döviz", "aciklama": "Açıklama", "kdv_orani": "KDV oranı"}


def _hnorm(v):
    return re.sub(r"\s+", " ", norm(str(v or "")).replace("_", " ").replace(".", " ")).strip()


def guess_roles(header):
    roles, used = {}, set()
    for role, keys, bad in REC_ROLES:
        for kw in keys:
            for ci, h in enumerate(header):
                hn = _hnorm(h)
                if ci in used or not hn or role in roles:
                    continue
                hit = hn == kw or (len(kw) > 3 and kw in hn) or (len(kw) <= 3 and kw in hn.split())
                if hit and not any(b in hn for b in bad):
                    roles[role] = ci
                    used.add(ci)
    return roles


def find_header(rows):
    """Ilk 30 satirda en cok taninan basligi tasiyan satir (ERP ciktilarinda ustte firma/rapor adi olur)."""
    best, bscore = 0, -1
    for i, r in enumerate(rows[:30]):
        texts = [c for c in r if isinstance(c, str) and c.strip()]
        if len(texts) < 2:
            continue
        sc = len(guess_roles(r)) * 10 + len(texts)
        if sc > bscore:
            best, bscore = i, sc
    return best


def parse_amount(v):
    """'1.234,56' / '1,234.56' / '(1.234,56)' / '1.234,56-' / '1234,56 TL' -> sayi"""
    if isinstance(v, bool):
        return None
    if isinstance(v, (int, float)):
        return float(v)
    if not isinstance(v, str):
        return None
    t = v.strip().replace("\u2212", "-")
    s = re.sub(r"[^\d,.]", "", t)
    if not re.search(r"\d", s):
        return None
    neg = t.startswith("-") or t.endswith("-") or (t.startswith("(") and t.endswith(")"))
    if "," in s and "." in s:  # sonda olan ondalik ayirici
        s = s.replace(".", "").replace(",", ".") if s.rfind(",") > s.rfind(".") else s.replace(",", "")
    elif "," in s:  # Turkce: virgul ondalik; birden cok virgul binlik
        s = s.replace(",", "") if s.count(",") > 1 else s.replace(",", ".")
    elif s.count(".") > 1 or re.fullmatch(r"\d{1,3}\.\d{3}", s):  # 1.234 / 1.234.567 -> binlik
        s = s.replace(".", "")
    try:
        x = float(s)
    except ValueError:
        return None
    return -x if neg else x


def parse_date(v):
    if isinstance(v, datetime):
        return v
    if isinstance(v, float) and 20000 < v < 80000:
        return _excel_date(v)
    if not isinstance(v, str) or not v.strip():
        return None
    s = v.strip()[:19]
    for fmt in ("%d.%m.%Y", "%d/%m/%Y", "%d-%m-%Y", "%Y-%m-%d", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d %H:%M:%S",
                "%d.%m.%Y %H:%M:%S", "%d.%m.%Y %H:%M", "%d.%m.%y", "%Y.%m.%d", "%Y%m%d"):
        try:
            return datetime.strptime(s if "%H" in fmt else s.split(" ")[0], fmt)
        except ValueError:
            continue
    return None


def vkn_ok(s):
    d = [int(c) for c in s]
    if len(d) != 10:
        return False
    tot = 0
    for i in range(9):
        t = (d[i] + 9 - i) % 10
        v = (t * 2 ** (9 - i)) % 9
        tot += 9 if t and not v else v
    return (10 - tot % 10) % 10 == d[9]


def doc_key(v):
    if isinstance(v, float) and v == int(v):
        v = str(int(v))
    return re.sub(r"[^0-9A-Z]", "", str(v or "").upper().translate(str.maketrans("İŞĞÜÖÇ", "ISGUOC")))


def doc_key2(k):
    """Ikinci sans: harfler atilip bastaki sifirlar silinmis numara (GIB2026000000123 ~ 123)."""
    dg = re.sub(r"\D", "", k)[-9:].lstrip("0")
    return dg if len(dg) >= 3 else ""


def firm_key(v):
    s = norm(str(v or ""))
    s = re.sub(r"\b(a\s?s|ltd|sti|san|sanayi|sanayii|tic|ticaret|ve|limited|sirketi|anonim|ins|insaat|paz|pazarlama|ith|ithalat|"
               r"ihr|ihracat|turizm|gida|gmbh|inc|llc|co|corp|as|ltd sti)\b", " ", re.sub(r"[^\w\s]", " ", s))
    return re.sub(r"\s+", " ", s).strip()


def load_records(spec):
    """spec: {path, sheet, header(satir no, 0 tabanli), roles} -> tablo + kayitlar"""
    path = spec["path"]
    if not os.path.isfile(path):
        raise ValueError(f"Dosya bulunamadı: {path}")
    t = read_table(path, spec.get("sheet") or 0)
    rows = t["rows"]
    hi = spec.get("header")
    hi = find_header(rows) if hi is None else int(hi)
    header = [str(h if h != "" else f"Sütun {i + 1}") for i, h in enumerate(rows[hi] if hi < len(rows) else [])]
    roles = {k: int(v) for k, v in (spec.get("roles") or guess_roles(header)).items() if v is not None and v != ""}
    recs = []
    g = lambda r, k: r[roles[k]] if k in roles and roles[k] < len(r) else ""
    for i, r in enumerate(rows[hi + 1:], start=hi + 2):
        if not any(c not in ("", None) for c in r):
            continue
        rec = {"row": i, "cells": r}
        tot = parse_amount(g(r, "toplam"))
        bo, al = parse_amount(g(r, "borc")), parse_amount(g(r, "alacak"))
        if tot is None and (bo or al):
            tot = (bo or 0) - (al or 0)
        rec["amount"] = tot
        rec["matrah"] = parse_amount(g(r, "matrah"))
        rec["kdv"] = parse_amount(g(r, "kdv"))
        if rec["amount"] is None and rec["matrah"] is not None:
            rec["amount"] = rec["matrah"] + (rec["kdv"] or 0)
        rec["date"] = parse_date(g(r, "tarih"))
        rec["doc"] = _cell_txt(g(r, "belge")).strip()
        rec["key"] = doc_key(rec["doc"])
        rec["key2"] = doc_key2(rec["key"])
        rec["firm"] = str(g(r, "firma")).strip()
        v = g(r, "vkn")
        rec["vkn"] = re.sub(r"\D", "", str(int(v)) if isinstance(v, float) else str(v))
        rec["cur"] = str(g(r, "doviz")).strip().upper().replace("TRY", "TL") or ""
        # ara toplam / devir / bakiye satirlari kayit degil
        label = [norm(str(c)).strip() for c in r if isinstance(c, str) and c.strip()]
        if not rec["date"] and any(re.match(r"(genel |ara )?toplam|devir|nakli yekun|bakiye|yekun", x) for x in label):
            continue
        if rec["amount"] is None and not rec["key"]:
            continue
        recs.append(rec)
    return {"path": path, "name": os.path.basename(path), "sheets": t["sheets"], "sheet": t["sheet"], "header_row": hi,
            "header": header, "roles": roles, "recs": recs, "rows": rows}


def table_inspect(path, sheet=0, header=None):
    d = load_records({"path": path, "sheet": sheet, "header": header})
    hi = d["header_row"]
    sample = [[_cell_txt(c) for c in r] for r in d["rows"][hi + 1:hi + 6]]
    return {"path": path, "name": d["name"], "sheets": d["sheets"], "sheet": d["sheet"], "header_row": hi,
            "header": d["header"], "roles": d["roles"], "labels": ROLE_LABELS, "sample": sample, "count": len(d["recs"]),
            "top": [[_cell_txt(c) for c in r] for r in d["rows"][:min(hi, 8)]]}


def _cell_txt(v):
    if isinstance(v, datetime):
        return v.strftime("%d.%m.%Y")
    if isinstance(v, float):
        return str(int(v)) if v == int(v) and abs(v) < 1e15 else f"{v:,.2f}".replace(",", "X").replace(".", ",").replace("X", ".")
    return str(v)


def _money(x):
    return round(x or 0.0, 2)


def invoice_checks(d, tol=0.05):
    """Tek liste: mukerrer, tutarsiz KDV, gecersiz VKN, firma ve ay toplamlari."""
    recs, roles = d["recs"], d["roles"]
    out = {"count": len(recs), "total": _money(sum(r["amount"] or 0 for r in recs))}
    curs = {}
    for r in recs:
        curs.setdefault(r["cur"] or "TL", 0.0)
        curs[r["cur"] or "TL"] += r["amount"] or 0
    out["currencies"] = {k: _money(v) for k, v in curs.items()}
    who = lambda r: firm_key(r["firm"]) or r["vkn"]
    groups, dup, maybe = {}, [], []
    for r in recs:
        if r["key"]:
            groups.setdefault((who(r), r["key"]), []).append(r)
    for (_w, _k), g in groups.items():
        if len(g) > 1:
            dup.append(g)
    seen = {id(x) for g in dup for x in g}
    sim = {}
    for r in recs:
        if id(r) in seen or r["amount"] in (None, 0) or not r["date"]:
            continue
        sim.setdefault((who(r), r["date"].date(), round(r["amount"], 2)), []).append(r)
    for g in sim.values():
        if len(g) > 1 and len({x["key"] for x in g}) > 1:
            maybe.append(g)
    out["dups"], out["maybe_dups"] = dup, maybe
    bad = []
    for r in recs:
        why = []
        if r["matrah"] is not None and r["kdv"] is not None and "toplam" in roles and r["amount"] is not None:
            if abs(r["matrah"] + r["kdv"] - r["amount"]) > tol:
                why.append(f"Matrah + KDV ({_cell_txt(_money(r['matrah'] + r['kdv']))}) toplamı tutmuyor")
        if r["matrah"] and r["kdv"] is not None and r["matrah"] > 0:
            rate = r["kdv"] / r["matrah"] * 100
            if not any(abs(rate - k) <= 0.6 for k in (0, 1, 8, 10, 18, 20)):
                why.append(f"KDV oranı alışılmadık (%{rate:.1f})".replace(".", ","))
        if r["vkn"]:
            if len(r["vkn"]) == 10 and not vkn_ok(r["vkn"]):
                why.append("VKN geçersiz (kontrol hanesi tutmuyor)")
            elif len(r["vkn"]) == 11 and not tc_ok(r["vkn"]):
                why.append("TC kimlik no geçersiz")
            elif len(r["vkn"]) not in (10, 11):
                why.append(f"VKN/TCKN {len(r['vkn'])} haneli (10 ya da 11 olmalı)")
        if "belge" in roles and not r["key"]:
            why.append("Belge no boş")
        if "tarih" in roles and not r["date"]:
            why.append("Tarih boş ya da okunamadı")
        if why:
            bad.append((r, "; ".join(why)))
    out["bad"] = bad
    firms, months = {}, {}
    for r in recs:
        f = firms.setdefault(who(r) or "?", {"firma": r["firm"] or r["vkn"] or "(firma yok)", "vkn": r["vkn"], "n": 0, "matrah": 0.0, "kdv": 0.0, "toplam": 0.0})
        f["n"] += 1
        f["matrah"] += r["matrah"] or 0
        f["kdv"] += r["kdv"] or 0
        f["toplam"] += r["amount"] or 0
        if r["date"]:
            m = months.setdefault(r["date"].strftime("%Y-%m"), {"ay": r["date"].strftime("%m.%Y"), "n": 0, "matrah": 0.0, "kdv": 0.0, "toplam": 0.0})
            m["n"] += 1
            m["matrah"] += r["matrah"] or 0
            m["kdv"] += r["kdv"] or 0
            m["toplam"] += r["amount"] or 0
    out["firms"] = sorted(firms.values(), key=lambda x: -abs(x["toplam"]))
    out["months"] = [months[k] for k in sorted(months)]
    return out


def _major_sign(recs):
    pos = sum(1 for r in recs if (r["amount"] or 0) > 0)
    neg = sum(1 for r in recs if (r["amount"] or 0) < 0)
    return -1 if neg > pos else 1


def reconcile(a, b, tol=0.01, days=7, firm_filter=True):
    """A: bizim kayitlar, B: karsi tarafin ekstresi / listesi.
    Borc/alacak yonu taraflar arasinda ters olabilir: her taraf kendi cogunluk yonune gore cevrilir
    (faturalar +, odeme/tahsilat gibi ters yondeki satirlar -)."""
    A, B = list(a["recs"]), list(b["recs"])
    note = ""
    if firm_filter and A and B:
        # Karsi tarafin listesi tek bir firmanin ekstresiyse, bizim listeden yalnizca o firmanin satirlarini al.
        # Firma B'de yazmiyorsa, belge numarasi tutan kayitlardan anlasilir.
        fid = lambda r: r["vkn"] or firm_key(r["firm"])
        a_firms = {fid(r) for r in A if fid(r)}
        if len(a_firms) > 1:
            b_ids = {fid(r) for r in B if fid(r)}
            want, how = None, ""
            if len(b_ids) == 1:
                want = next(iter(b_ids))
                how = "karşı tarafın listesindeki firma"
            else:
                bk = {r["key"] for r in B if r["key"]} | {r["key2"] for r in B if r["key2"]}
                hits = {}
                for r in A:
                    if fid(r) and (r["key"] in bk or (r["key2"] and r["key2"] in bk)):
                        hits[fid(r)] = hits.get(fid(r), 0) + 1
                if hits:
                    top = max(hits, key=hits.get)
                    if hits[top] >= 2 and hits[top] >= 0.8 * sum(hits.values()):
                        want, how = top, "karşı tarafın listesindeki belgeler bu firmaya ait"
            if want:
                A2 = [r for r in A if fid(r) == want or (want in firm_key(r["firm"]) and firm_key(r["firm"]))]
                if A2:
                    nm = next((r["firm"] for r in A2 if r["firm"]), want)
                    note = f"Yalnızca “{nm}” firmasının kayıtları karşılaştırıldı ({how}): sizin listenizdeki {len(A)} satırdan {len(A2)} tanesi."
                    A = A2
    sa, sb = _major_sign(A), _major_sign(B)
    va = lambda r: (r["amount"] or 0) * sa
    vb = lambda r: (r["amount"] or 0) * sb
    match, diff, maybe = [], [], []
    used_b = set()
    by_key = {}
    for j, r in enumerate(B):
        if r["key"]:
            by_key.setdefault(r["key"], []).append(j)
    rest_a = []
    for r in A:
        js = [j for j in by_key.get(r["key"], []) if j not in used_b] if r["key"] else []
        if js:
            j = min(js, key=lambda j: abs(vb(B[j]) - va(r)))
            used_b.add(j)
            (match if abs(vb(B[j]) - va(r)) <= tol else diff).append((r, B[j]))
        else:
            rest_a.append(r)
    # ikinci sans: yalnizca rakamlari tutan numara (GIB2026000000123 ~ 123), iki tarafta da tekse
    k2b, k2a = {}, {}
    for j, r in enumerate(B):
        if j not in used_b and r["key2"]:
            k2b.setdefault(r["key2"], []).append(j)
    for r in rest_a:
        if r["key2"]:
            k2a.setdefault(r["key2"], []).append(r)
    rest2 = []
    for r in rest_a:
        js = k2b.get(r["key2"], []) if r["key2"] else []
        if len(js) == 1 and len(k2a.get(r["key2"], [])) == 1 and js[0] not in used_b:
            used_b.add(js[0])
            (match if abs(vb(B[js[0]]) - va(r)) <= tol else diff).append((r, B[js[0]]))
        else:
            rest2.append(r)
    # ucuncu: numara tutmuyor ama tutar ayni ve tarih yakin -> kontrol edilmeli
    only_a = []
    buck = {}  # tutara gore kova: buyuk listelerde her satiri her satirla karsilastirmamak icin
    for j, x in enumerate(B):
        if j not in used_b and vb(x):
            buck.setdefault(int(vb(x) // 1), []).append(j)
    span = int(tol // 1) + 1
    for r in rest2:
        v = va(r)
        near = [j for k in range(int(v // 1) - span, int(v // 1) + span + 1) for j in buck.get(k, ())] if v else []
        cands = [j for j in near if j not in used_b and abs(vb(B[j]) - v) <= tol
                 and (not r["date"] or not B[j]["date"] or abs((B[j]["date"] - r["date"]).days) <= days)]
        if cands:
            j = min(cands, key=lambda j: abs((B[j]["date"] - r["date"]).days) if B[j]["date"] and r["date"] else 99)
            used_b.add(j)
            maybe.append((r, B[j]))
        else:
            only_a.append(r)
    only_b = [x for j, x in enumerate(B) if j not in used_b]
    ta, tb = sum(va(r) for r in A), sum(vb(r) for r in B)
    for lst in (match, diff, maybe):
        for i, (x, y) in enumerate(lst):
            lst[i] = (x, y, _money(va(x) - vb(y)))
    s = {"a_n": len(A), "b_n": len(B), "a_total": _money(ta), "b_total": _money(tb), "fark": _money(ta - tb),
         "match": len(match), "diff": len(diff), "diff_total": _money(sum(f for _x, _y, f in diff)),
         "maybe": len(maybe), "only_a": len(only_a), "only_a_total": _money(sum(va(r) for r in only_a)),
         "only_b": len(only_b), "only_b_total": _money(sum(vb(r) for r in only_b)),
         "only_b_pay": sum(1 for r in only_b if vb(r) < 0), "note": note}
    return {"summary": s, "match": match, "diff": diff, "maybe": maybe, "only_a": only_a, "only_b": only_b,
            "va": va, "vb": vb}


# ------------------------------------------------ kucuk .xlsx yazici (kalin baslik, sayi/tarih bicimi, filtre, sabit ilk satir)
def _xml_esc(s):
    return re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", html.escape(str(s), quote=True))


def _col_name(i):
    s = ""
    i += 1
    while i:
        i, r = divmod(i - 1, 26)
        s = chr(65 + r) + s
    return s


def write_xlsx(path, sheets):
    """sheets: [(ad, satirlar, {"widths": [...], "head": True})]; ilk satir baslik. float -> sayi, datetime -> tarih."""
    def cell(ref, v, head):
        if head:
            return f'<c r="{ref}" s="1" t="inlineStr"><is><t xml:space="preserve">{_xml_esc(v)}</t></is></c>'
        if isinstance(v, datetime):
            return f'<c r="{ref}" s="3"><v>{(v - datetime(1899, 12, 30)).days}</v></c>'
        if isinstance(v, bool) or v is None or v == "":
            return ""
        if isinstance(v, (int, float)):
            return f'<c r="{ref}" s="{2 if isinstance(v, float) else 0}"><v>{v}</v></c>'
        if isinstance(v, str) and v.startswith("**"):  # kalin satir/hucre
            return f'<c r="{ref}" s="4" t="inlineStr"><is><t xml:space="preserve">{_xml_esc(v[2:])}</t></is></c>'
        return f'<c r="{ref}" t="inlineStr"><is><t xml:space="preserve">{_xml_esc(v)}</t></is></c>'
    sx = []
    for name, rows, opt in sheets:
        ncol = max([len(r) for r in rows] + [1])
        widths = opt.get("widths") or []
        for ci in range(ncol):
            if ci >= len(widths):
                w = max([len(_cell_txt(r[ci])) if ci < len(r) and r[ci] not in (None, "") else 4 for r in rows[:300]] + [6])
                widths.append(min(60, w + 2))
        cols = "".join(f'<col min="{i + 1}" max="{i + 1}" width="{w}" customWidth="1"/>' for i, w in enumerate(widths))
        head = opt.get("head", True)
        body = []
        for ri, r in enumerate(rows):
            cs = "".join(cell(f"{_col_name(ci)}{ri + 1}", v, head and ri == 0) for ci, v in enumerate(r))
            body.append(f'<row r="{ri + 1}">{cs}</row>')
        pane = '<sheetViews><sheetView workbookViewId="0"><pane ySplit="1" topLeftCell="A2" activePane="bottomLeft" state="frozen"/></sheetView></sheetViews>' if head and len(rows) > 1 else ""
        af = f'<autoFilter ref="A1:{_col_name(ncol - 1)}{len(rows)}"/>' if head and len(rows) > 1 else ""
        sx.append('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                  '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
                  f'{pane}<cols>{cols}</cols><sheetData>{"".join(body)}</sheetData>{af}</worksheet>')
    used = set()
    names = []
    for name, _r, _o in sheets:
        n = re.sub(r"[\\/?*\[\]:]", " ", name)[:31] or "Sayfa"
        while n in used:
            n = n[:28] + f" {len(used)}"
        used.add(n)
        names.append(n)
    ct = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
          '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/><Default Extension="xml" ContentType="application/xml"/>'
          '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
          '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>'
          + "".join(f'<Override PartName="/xl/worksheets/sheet{i + 1}.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>' for i in range(len(sx)))
          + '</Types>')
    rels = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
            '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/></Relationships>')
    wb = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
          'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><sheets>'
          + "".join(f'<sheet name="{_xml_esc(n)}" sheetId="{i + 1}" r:id="rId{i + 1}"/>' for i, n in enumerate(names))
          + '</sheets></workbook>')
    wrels = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
             + "".join(f'<Relationship Id="rId{i + 1}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet{i + 1}.xml"/>' for i in range(len(sx)))
             + f'<Relationship Id="rId{len(sx) + 1}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/></Relationships>')
    styles = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
              '<numFmts count="1"><numFmt numFmtId="164" formatCode="dd\\.mm\\.yyyy"/></numFmts>'
              '<fonts count="2"><font><sz val="11"/><name val="Calibri"/></font><font><b/><sz val="11"/><name val="Calibri"/></font></fonts>'
              '<fills count="3"><fill><patternFill patternType="none"/></fill><fill><patternFill patternType="gray125"/></fill>'
              '<fill><patternFill patternType="solid"><fgColor rgb="FFEDE4FD"/><bgColor indexed="64"/></patternFill></fill></fills>'
              '<borders count="1"><border><left/><right/><top/><bottom/><diagonal/></border></borders>'
              '<cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs><cellXfs count="5">'
              '<xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/>'
              '<xf numFmtId="0" fontId="1" fillId="2" borderId="0" xfId="0" applyFont="1" applyFill="1"/>'
              '<xf numFmtId="4" fontId="0" fillId="0" borderId="0" xfId="0" applyNumberFormat="1"/>'
              '<xf numFmtId="164" fontId="0" fillId="0" borderId="0" xfId="0" applyNumberFormat="1"/>'
              '<xf numFmtId="0" fontId="1" fillId="0" borderId="0" xfId="0" applyFont="1"/>'
              '</cellXfs></styleSheet>')
    tmp = path + ".tmp"
    with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("[Content_Types].xml", ct)
        z.writestr("_rels/.rels", rels)
        z.writestr("xl/workbook.xml", wb)
        z.writestr("xl/_rels/workbook.xml.rels", wrels)
        z.writestr("xl/styles.xml", styles)
        for i, s in enumerate(sx):
            z.writestr(f"xl/worksheets/sheet{i + 1}.xml", s)
    os.replace(tmp, path)
    return path


# ---------------------------------------------------------------- belgelerde gecen firmalar (Tedarikci / kisi dosyasi)
_FW = r"[A-ZÇĞİÖŞÜ0-9][A-Za-zÇĞİÖŞÜçğıöşüâîû0-9&.'’\-]*"
_FIRM_RE = re.compile(
    rf"((?:(?:{_FW}|ve|VE|ve\.|&)[ \t]+){{0,7}}?{_FW})[ \t,]+"
    r"(A\.?[ \t]?Ş\.?|ANON[İI]M[ \t]+Ş[İI]RKET[İI]|Anonim[ \t]+Şirketi|L[İI]M[İI]TED[ \t]+Ş[İI]RKET[İI]|Limited[ \t]+Şirketi|"
    r"LTD\.?[ \t]*ŞT[İI]\.?|Ltd\.?[ \t]*Şti\.?|A\.?[ \t]?S\.?(?=[ \t]*[\n,;)])|LTD\.?[ \t]*STI\.?|Ltd\.?[ \t]*Sti\.?|"
    r"GmbH|Inc\.|LLC|Ltd\.)(?![A-Za-zÇĞİÖŞÜçğıöşü])")
_FIRM_STOP = {"bu", "isbu", "sayin", "firma", "firmasi", "firmamiz", "sirket", "sirketi", "sirketimiz", "tedarikci", "musteri",
              "alici", "satici", "sozlesme", "sozlesmesi", "fatura", "faturasi", "teklif", "teklifi", "siparis", "ile", "ve", "the",
              "to", "from", "kiraci", "kiraya", "veren", "taraflar", "taraf", "madde", "konu", "ekte", "dear", "musterisi",
              "tarafindan", "olarak", "adina", "adi", "unvan", "unvani", "cari", "kime", "kimden", "gonderen", "alicinin",
              "saticinin", "irsaliye", "irsaliyesi", "e", "fatura no", "vkn", "tckn", "no", "tel", "adres", "merkez", "sube"}
_VKN_CTX = re.compile(r"(?:v\.?\s?k\.?\s?n\.?|vergi\s*(?:kimlik\s*)?(?:no|numaras[ıi])|tax\s*(?:id|no))\s*[:.]?\s*(\d{10})(?!\d)", re.I)


def find_firms(text, limit=60):
    """Belgede gecen sirket unvanlari -> {firma_anahtari: [gorunen_ad, {vkn,...}]}"""
    out = {}
    if not text:
        return out
    ms = list(_FIRM_RE.finditer(text[:400000]))
    for i, m in enumerate(ms):
        words = m.group(1).split()
        while words and (norm(words[0]).strip(".,'’-") in _FIRM_STOP or not re.search(r"[A-Za-zÇĞİÖŞÜçğıöşü]{2}", words[0])):
            words.pop(0)  # "Taraflar: Kuzey Metal A.S." -> "Kuzey Metal"
        if not words or len(words) > 7:
            continue
        disp = " ".join(words + [m.group(2)])
        key = firm_key(disp)
        if len(key) < 3 or not re.search(r"[a-z]{3}", key) or key in _FIRM_STOP:
            continue
        ent = out.setdefault(key, [disp, set()])
        if len(disp) < 90 and (disp.isupper() < ent[0].isupper() or len(disp) > len(ent[0]) and disp.isupper() == ent[0].isupper()):
            ent[0] = disp  # tam ve buyuk/kucuk harfli yazilis tercih edilir
        # unvanin ardindaki VKN ona aittir (bir sonraki unvana kadar, en cok 250 karakter)
        end = min(m.end() + 250, ms[i + 1].start() if i + 1 < len(ms) else len(text))
        v = _VKN_CTX.search(text, m.end(), end)
        if v and vkn_ok(v.group(1)):
            ent[1].add(v.group(1))
        if len(out) >= limit:
            break
    return out


# ---------------------------------------------------------------- vade ve sure takibi: belgelerdeki son tarihler
DUE_KINDS = {"vade": "Ödeme vadesi", "bitis": "Sözleşme / poliçe bitişi", "gecerlilik": "Geçerlilik sonu", "teslim": "Teslim tarihi",
             "garanti": "Garanti bitişi"}
_TRM = "ocak|şubat|subat|mart|nisan|mayıs|mayis|haziran|temmuz|ağustos|agustos|eylül|eylul|ekim|kasım|kasim|aralık|aralik"
_MON_N = {"ocak": 1, "subat": 2, "mart": 3, "nisan": 4, "mayis": 5, "haziran": 6, "temmuz": 7, "agustos": 8, "eylul": 9,
          "ekim": 10, "kasim": 11, "aralik": 12}
_DATE = (r"(?:(?P<d>\d{1,2})[./-](?P<m>\d{1,2})[./-](?P<y>\d{4}|\d{2})(?!\d)"
         r"|(?P<Y>20\d{2})-(?P<M>\d{2})-(?P<D>\d{2})"
         rf"|(?P<td>\d{{1,2}})\s+(?P<tm>{_TRM})\s+(?P<ty>\d{{4}}))")
_DATE_RE = re.compile(_DATE, re.I)
_NUMW = {"bir": 1, "iki": 2, "üç": 3, "uc": 3, "dört": 4, "dort": 4, "beş": 5, "bes": 5, "altı": 6, "alti": 6, "yedi": 7,
         "sekiz": 8, "dokuz": 9, "on": 10, "on iki": 12, "oniki": 12, "on beş": 15, "onbeş": 15, "onbes": 15, "otuz": 30,
         "kırk beş": 45, "altmış": 60, "altmis": 60, "doksan": 90}
_DUR = (r"(?P<n>\d{1,3}|on iki|oniki|on beş|onbeş|onbes|kırk beş|bir|iki|üç|dört|beş|altı|yedi|sekiz|dokuz|on|otuz|altmış|doksan)"
        r"\s*(?:\([^)]{0,20}\)\s*)?(?P<u>gün|gun|hafta|ay|yıl|yil|sene|days?|months?|years?)(?:d[ıiuü]r|t[ıiuü]r)?(?![a-zçğıöşü])")
_LBL = [
    ("vade", r"son\s+ödeme\s+tarihi|vade\s+tarihi|ödeme\s+tarihi|vadesi|vade|due\s+date|payment\s+due"),
    ("bitis", r"(?:sözleşme(?:nin)?\s+)?(?:bitiş|sona\s+erme|bitim)\s+tarihi|sözleşme\s+bitişi|end\s+date|expir\w*\s+date|termination\s+date"),
    ("gecerlilik", r"son\s+geçerlilik\s+tarihi|geçerlilik\s+tarihi|son\s+kullanma\s+tarihi|geçerli\s+olduğu\s+son\s+tarih|valid\s+until|validity\s+date"),
    ("teslim", r"son\s+teslim\s+tarihi|teslim\s+tarihi|termin\s+tarihi|delivery\s+date"),
    ("garanti", r"garanti\s+bitiş\s+tarihi|garanti\s+sonu"),
]
_LBL_RE = [(k, re.compile(rf"(?:{p})\s*[:=\-–]?\s*(?:[^\n\d]{{0,25}}?)({_DATE})", re.I)) for k, p in _LBL]
_UNTIL_RE = re.compile(rf"({_DATE})\s*(?:tarihine|'?(?:e|a|ye|ya)?)\s+kadar\s+([^\n.]{{0,40}})", re.I)
_BASE_RE = re.compile(rf"(?:başlangıç\s+tarihi|imza\s+tarihi|sözleşme\s+tarihi|düzenleme\s+tarihi|teklif\s+tarihi|fatura\s+tarihi|"
                      rf"satış\s+tarihi|alış\s+tarihi|belge\s+tarihi)\s*[:=]?\s*({_DATE})", re.I)
_BASE2_RE = re.compile(rf"(?<![a-zçğıöşü])tarih(?:i)?\s*[:=]\s*({_DATE})", re.I)
_REL = [
    ("gecerlilik", re.compile(rf"(?:teklif|fiyat)[^\n.]{{0,80}}?{_DUR}[^\n.]{{0,25}}?geçerli", re.I)),
    ("gecerlilik", re.compile(rf"geçerlilik\s+süresi\s*[:=]?\s*{_DUR}", re.I)),
    ("bitis", re.compile(rf"(?:sözleşme(?:nin)?|kira(?:lama)?|hizmet|anlaşma(?:nın)?|kontrat(?:ın)?)\s+süresi\s*[:=]?\s*{_DUR}", re.I)),
    ("bitis", re.compile(rf"{_DUR}\s+süreli(?:\s+olarak)?\s+(?:imzalan|yapıl|akded|düzenlen)", re.I)),
    ("vade", re.compile(rf"(?:ödeme|ödemeler)[^\n.]{{0,30}}?{_DUR}\s+vadeli", re.I)),
    ("vade", re.compile(rf"vade\s*[:=]?\s*{_DUR}(?!\s*içinde)", re.I)),
    ("garanti", re.compile(rf"garanti\s+süresi\s*[:=]?\s*{_DUR}", re.I)),
]


def _mk_date(m):
    try:
        if m.group("d"):
            y = int(m.group("y"))
            y = y + 2000 if y < 100 else y
            return datetime(y, int(m.group("m")), int(m.group("d")))
        if m.group("Y"):
            return datetime(int(m.group("Y")), int(m.group("M")), int(m.group("D")))
        if m.group("td"):
            return datetime(int(m.group("ty")), _MON_N[norm(m.group("tm"))], int(m.group("td")))
    except (ValueError, KeyError, TypeError):
        return None
    return None


def _add_dur(base, n, unit):
    u = norm(unit)
    if u.startswith(("gun", "day")):
        return base + timedelta(days=n)
    if u.startswith("hafta"):
        return base + timedelta(weeks=n)
    months = n * (12 if u.startswith(("yil", "sene", "year")) else 1)
    y, mth = divmod(base.month - 1 + months, 12)
    import calendar
    yy = base.year + y
    return base.replace(year=yy, month=mth + 1, day=min(base.day, calendar.monthrange(yy, mth + 1)[1]))


def _snip(text, a, b):
    return re.sub(r"\s+", " ", text[max(0, a - 40):min(len(text), b + 30)]).strip()[:160]


def find_dues(text, ref_ts=None, dtype=None):
    """Belgedeki son tarihler: {tur: (zaman_damgasi, tahmini_mi, alinti)}. Acik yazilan tarih, hesaplanandan once gelir."""
    out = {}
    if not text:
        return out
    t = text[:300000]
    ok = lambda d: d and 2000 <= d.year <= 2100

    def put(kind, d, est, a, b):
        if not ok(d):
            return
        cur = out.get(kind)
        ts = d.timestamp()
        if cur is None or (cur[1] and not est) or (cur[1] == est and ts > cur[0]):
            out[kind] = (ts, est, _snip(t, a, b))
    for kind, rx in _LBL_RE:
        for m in rx.finditer(t):
            dm = _DATE_RE.match(t, m.start(1))
            put(kind, _mk_date(dm) if dm else None, False, m.start(), m.end())
    for m in _UNTIL_RE.finditer(t):
        ctx = norm(re.split(r"[.\n;!?]", t[max(0, m.start() - 60):m.start()])[-1] + " " + (m.group(m.lastindex) or ""))
        kind = ("gecerlilik" if "gecerli" in ctx else "vade" if ("ode" in ctx or "yatir" in ctx) else
                "teslim" if "teslim" in ctx else "bitis" if any(k in ctx for k in ("devam", "surecek", "yururlukte", "kiralan")) else None)
        dm = _DATE_RE.match(t, m.start(1))
        if kind and dm:
            put(kind, _mk_date(dm), False, m.start(), m.end())
    base = None
    bm = _BASE_RE.search(t) or _BASE2_RE.search(t)
    if bm:
        dm = _DATE_RE.match(t, bm.start(1))
        base = _mk_date(dm) if dm else None
    if not ok(base):
        base = datetime.fromtimestamp(ref_ts) if ref_ts else None
    if base:
        base = base.replace(hour=0, minute=0, second=0, microsecond=0)
        for kind, rx in _REL:
            if kind in out and not out[kind][1]:
                continue  # acik tarih varken hesaplamaya gerek yok
            if kind == "vade" and dtype not in ("fatura", "irsaliye", "siparis"):
                continue  # sozlesmedeki "odeme 30 gun vadelidir" bir sart, tek bir son tarih degil
            m = rx.search(t)
            if m:
                nw = norm(m.group("n"))
                n = int(nw) if nw.isdigit() else _NUMW.get(m.group("n").lower(), _NUMW.get(nw))
                if n and 0 < n <= 3650:
                    put(kind, _add_dur(base, n, m.group("u")), True, m.start(), m.end())
    return out


# ---------------------------------------------------------------- e-posta ekleri (masaustu Outlook, yerel)
MAIL_EXT = (".pdf", ".doc", ".docx", ".docm", ".xls", ".xlsx", ".xlsm", ".csv")
MAIL_MONTHS = {"3": 3, "6": 6, "12": 12, "24": 24, "all": 0}
_MAILATT_PS = r"""param($since, $outdir, $skipfile, [int]$allowStart, [int]$limit)
[Console]::OutputEncoding = New-Object Text.UTF8Encoding $false
$ErrorActionPreference = 'Stop'
function Say($o) { [Console]::Out.WriteLine(($o | ConvertTo-Json -Compress)); [Console]::Out.Flush() }
# Outlook acik degilse (ve "simdi al" denmediyse) kendiliginden acilmaz; aciksa calisan Outlook'a baglanilir
$started = -not (Get-Process OUTLOOK -ErrorAction SilentlyContinue)
if ($started -and $allowStart -ne 1) { Say @{ notrunning = 1 }; exit }
try { $ol = New-Object -ComObject Outlook.Application } catch { Say @{ err = 'Outlook''a bağlanılamadı: ' + $_.Exception.Message }; exit }
try { $ns = $ol.GetNamespace('MAPI'); $inbox = $ns.GetDefaultFolder(6); $sent = $ns.GetDefaultFolder(5) } catch { Say @{ err = 'Outlook posta kutusuna ulaşılamadı: ' + $_.Exception.Message }; exit }
# GUVENLIK: "gonder/al" komutu VERILMEZ. Uzun sure kapali kalmis bir Outlook acilinca Giden Kutusu'nda
# bekleyen eski postalari gonderebilir (21.12.2026'da yasandi); bu yuzden Outlook asla kendiliginden acilmaz.
$skip = New-Object 'System.Collections.Generic.HashSet[string]'
if (Test-Path -LiteralPath $skipfile) { foreach ($l in [IO.File]::ReadAllLines($skipfile, [Text.Encoding]::UTF8)) { [void]$skip.Add($l) } }
$exts = @('.pdf','.doc','.docx','.docm','.xls','.xlsx','.xlsm','.csv')
$d = [datetime]::ParseExact($since, 'yyyy-MM-dd', [Globalization.CultureInfo]::InvariantCulture)
$script:saved = 0; $script:seen = 0
function Walk($folder, $depth, [int]$out) {
  $field = if ($out) { 'SentOn' } else { 'ReceivedTime' }
  $filter = "[$field] >= '" + $d.ToString('g') + "'"
  if ($depth -gt 5 -or $script:saved -ge $limit) { return }
  Say @{ folder = $folder.Name }
  $items = $null
  try { $items = $folder.Items.Restrict($filter) } catch { }
  if ($items -ne $null) {
    foreach ($m in $items) {
      if ($script:saved -ge $limit) { break }
      try {
        if ($m.Class -ne 43) { continue }
        $script:seen++
        $n = $m.Attachments.Count
        if ($n -eq 0) { continue }
        for ($i = 1; $i -le $n; $i++) {
          $a = $m.Attachments.Item($i)
          if ($a.Type -ne 1) { continue }
          $fn = [string]$a.FileName
          $ext = [IO.Path]::GetExtension($fn).ToLower()
          if ($exts -notcontains $ext) { continue }
          $key = $m.EntryID + '|' + $i
          if ($skip.Contains($key)) { continue }
          $rt = if ($out) { $m.SentOn } else { $m.ReceivedTime }
          $dir = Join-Path $outdir $rt.ToString('yyyy-MM')
          [void][IO.Directory]::CreateDirectory($dir)
          $safe = ($fn -replace '[\\/:*?"<>|\x00-\x1f]', '_').Trim()
          if (-not $safe) { $safe = 'ek' + $ext }
          $p = Join-Path $dir $safe; $k = 2
          while (Test-Path -LiteralPath $p) { $p = Join-Path $dir ([IO.Path]::GetFileNameWithoutExtension($safe) + " ($k)" + $ext); $k++ }
          $a.SaveAsFile($p)
          $script:saved++
          Say @{ key = $key; path = $p; from = [string]$m.SenderName; to = [string]$m.To; out = $out; subj = [string]$m.Subject; t = $rt.ToString('yyyy-MM-ddTHH:mm:ss'); eid = [string]$m.EntryID }
        }
      } catch { }
    }
  }
  try { foreach ($f in $folder.Folders) { Walk $f ($depth + 1) $out } } catch { }
}
Walk $inbox 0 0
Walk $sent 0 1
Say @{ done = 1; seen = $script:seen; saved = $script:saved }
if ($started) { try { $ol.Quit() } catch { } }  # yalnizca kendi actigimiz Outlook'u kapat
"""
_MAILOPEN_PS = r"""param($eid)
try { $ol = [Runtime.InteropServices.Marshal]::GetActiveObject('Outlook.Application') } catch { $ol = New-Object -ComObject Outlook.Application }
$ol.GetNamespace('MAPI').GetItemFromID($eid).Display()
"""


# ---- vadeler -> Outlook takvimi (klasik Outlook ZATEN aciksa; asla acilmaz, davetli eklenmez, hicbir sey gonderilmez)
_CAL_PS = r"""param($list)
[Console]::OutputEncoding = New-Object Text.UTF8Encoding $false
function Say($o) { [Console]::Out.WriteLine(($o | ConvertTo-Json -Compress)); [Console]::Out.Flush() }
$rows = @(foreach ($l in [IO.File]::ReadAllLines($list, [Text.Encoding]::UTF8)) { if ($l) { $l | ConvertFrom-Json } })
if (-not (Get-Process OUTLOOK -ErrorAction SilentlyContinue)) { Say @{ closed = 1 }; exit }
try { $ol = New-Object -ComObject Outlook.Application; $ns = $ol.GetNamespace('MAPI') }
catch { Say @{ err = $_.Exception.Message }; exit }
foreach ($r in $rows) {
  try {
    $it = $null
    if ($r.eid) { try { $it = $ns.GetItemFromID($r.eid) } catch { $it = $null } }
    if ($it -ne $null) {  # silinip cope gitmisse yok say
      $del = $ns.GetDefaultFolder(3).EntryID
      if ($it.Class -ne 26 -or $it.Parent.EntryID -eq $del) { $it = $null }
    }
    if ($r.op -eq 'del') { if ($it -ne $null) { $it.Delete() }; Say @{ i = $r.i; ok = 1; eid = '' }; continue }
    $was = [int]($it -ne $null)
    if ($it -eq $null) { $it = $ol.CreateItem(1) }
    $d = [datetime]::ParseExact($r.date, 'yyyy-MM-dd', [Globalization.CultureInfo]::InvariantCulture)
    if ($r.time) {
      $d = [datetime]::ParseExact($r.date + ' ' + $r.time, 'yyyy-MM-dd HH:mm', [Globalization.CultureInfo]::InvariantCulture)
      $it.AllDayEvent = $false
      $it.Start = $d
      $it.End = $d.AddMinutes(30)
    } else {
      $it.AllDayEvent = $true
      $it.Start = $d
      $it.End = $d.AddDays(1)
    }
    $it.Subject = $r.subj
    $it.Body = $r.body
    $it.BusyStatus = 0
    $it.Sensitivity = $(if ($r.priv) { 2 } else { 0 })
    $it.Categories = 'Neredeydi'
    if ([int]$r.rem -ge 0) { $it.ReminderSet = $true; $it.ReminderMinutesBeforeStart = [int]$r.rem } else { $it.ReminderSet = $false }
    $it.Save()
    Say @{ i = $r.i; ok = 1; eid = [string]$it.EntryID; upd = $was; st = $it.Start.ToString('yyyy-MM-dd HH:mm'); ad = [int]$it.AllDayEvent }
  } catch { Say @{ i = $r.i; err = $_.Exception.Message } }
}
"""
CAL_ANY = "olay"  # belgede tarih olmasa da kullanicinin kendi actigi takvim kaydi
CAL_DDL = ("CREATE TABLE IF NOT EXISTS calev(path TEXT, kind TEXT, due REAL, day TEXT, eid TEXT, t REAL, "
           "PRIMARY KEY(path, kind))")


def cal_db():
    con = db_connect()
    con.execute(CAL_DDL)
    if "tm" not in {r[1] for r in con.execute("PRAGMA table_info(calev)")}:
        con.execute("ALTER TABLE calev ADD COLUMN tm TEXT")  # kayit saati; bos = tum gun
        con.execute("ALTER TABLE calev ADD COLUMN title TEXT")
    elif "title" not in {r[1] for r in con.execute("PRAGMA table_info(calev)")}:
        con.execute("ALTER TABLE calev ADD COLUMN title TEXT")  # kullanicinin yazdigi baslik (vadesiz kayit)
    return con


def cal_reminder(day, tm="", now=None):
    """Hatirlatma (baslangictan once, dakika): 3 gun once 09:00; gectiyse 1 gun once 09:00; sonra saatliyse 1 saat once;
    o da gectiyse baslangicta; baslangic gecmisse -1 (hatirlatma yok)."""
    now = now or datetime.now()
    d0 = datetime.strptime(day, "%Y-%m-%d")
    st = datetime.strptime(f"{day} {tm}", "%Y-%m-%d %H:%M") if tm else d0
    for n in (3, 1):
        at = d0 - timedelta(days=n) + timedelta(hours=9)
        if at > now:
            return int((st - at).total_seconds() // 60)
    if tm and st - timedelta(hours=1) > now:
        return 60
    return 0 if st > now else -1


def make_ics(items):
    """Takvim dosyasi (RFC 5545): tum gunluk kayitlar + hatirlatma."""
    esc_ = lambda t: t.replace("\\", "\\\\").replace(";", "\\;").replace(",", "\\,").replace("\r", "").replace("\n", "\\n")

    def fold(line):  # satir en cok 75 bayt; harf ortasindan bolunmez
        out, cur, n = [], "", 0
        for ch in line:
            k = len(ch.encode("utf-8"))
            if n + k > 73:
                out.append(cur)
                cur, n = " ", 1
            cur += ch
            n += k
        return "\r\n".join(out + [cur])
    L = ["BEGIN:VCALENDAR", "VERSION:2.0", "PRODID:-//Neredeydi//TR", "CALSCALE:GREGORIAN", "METHOD:PUBLISH"]
    stamp = datetime.utcnow().strftime("%Y%m%dT%H%M%SZ")
    for x in items:
        d = datetime.strptime(x["date"], "%Y-%m-%d")
        L += ["BEGIN:VEVENT", "UID:" + hashlib.md5((x["path"].lower() + "|" + x["kind"]).encode("utf-8")).hexdigest() + "@neredeydi",
              "DTSTAMP:" + stamp]
        if x.get("time"):
            st = datetime.strptime(f"{x['date']} {x['time']}", "%Y-%m-%d %H:%M")
            L += [f"DTSTART:{st:%Y%m%dT%H%M%S}", f"DTEND:{st + timedelta(minutes=30):%Y%m%dT%H%M%S}"]
        else:
            L += [f"DTSTART;VALUE=DATE:{d:%Y%m%d}", f"DTEND;VALUE=DATE:{d + timedelta(days=1):%Y%m%d}"]
        L += [
              "SUMMARY:" + esc_(x["subj"]), "DESCRIPTION:" + esc_(x["body"]), "TRANSP:TRANSPARENT",
              "CLASS:" + ("PRIVATE" if x["priv"] else "PUBLIC")]
        if x["rem"] >= 0:
            L += ["BEGIN:VALARM", "ACTION:DISPLAY", "DESCRIPTION:" + esc_(x["subj"]), f"TRIGGER:-PT{x['rem']}M", "END:VALARM"]
        L.append("END:VEVENT")
    return "\r\n".join(fold(x) for x in L + ["END:VCALENDAR"]) + "\r\n"


# ---- fiyat hafizasi: belgelerdeki kalem satirlari. Kural: miktar x birim fiyat = tutar tutmuyorsa satir alinmaz.
_PU = {"kg": "kg", "kgm": "kg", "kilo": "kg", "ton": "ton", "tne": "ton", "to": "ton", "m": "m", "mt": "m", "metre": "m", "mtr": "m", "m2": "m²", "m²": "m²", "mtk": "m²", "m3": "m³", "m³": "m³", "mtq": "m³",
       "adet": "adet", "ad": "adet", "adt": "adet", "c62": "adet", "pcs": "adet", "nıu": "adet", "niu": "adet", "lt": "lt", "l": "lt", "litre": "lt", "ltr": "lt", "paket": "paket", "pk": "paket", "pa": "paket",
       "kutu": "kutu", "koli": "koli", "torba": "torba", "takim": "takım", "tk": "takım", "set": "takım", "saat": "saat", "gun": "gün", "day": "gün", "ay": "ay", "kisi": "kişi", "sefer": "sefer", "rulo": "rulo", "top": "top", "boy": "boy", "cift": "çift", "gr": "gr", "hizmet": "hizmet"}
_PNUM = re.compile(r"(?<![\w.,/*-])\d{1,3}(?:\.\d{3})+(?:,\d{1,8})?(?![\d])|(?<![\w.,/*-])\d+(?:[.,]\d{1,8})?(?![\d])|(?<=\s),\d{1,3}(?![\d])")
_PGAP = re.compile(r"[\s|:;.]*(?:([^\W\d_]{1,8}[23²³]?)\.?)?[\s|:;.]*(?:tl|try|trl|usd|eur|euro|₺|\$|€)?[\s|:;.]*$", re.I)
_PHEAD = re.compile(r"mal\s*(?:/|ve)?\s*hizmet\w*|malzeme|a[cç][iı]klama\w*|birim\s*fiyat\w*|miktar\w*|tutar\w*|tutan|vergiler|oran[iı]?\b|iskonto\w*|\btl\b|\btry\b|\btrl\b|₺|toplam\w*|matrah|\bkdv\b|tevkifat|\bcinsi\b|birim\b|stok\s*kodu", re.I)
_PCUR = (("USD", re.compile(r"\busd\b|\$|\bdolar", re.I)), ("EUR", re.compile(r"\beur\b|\beuro\b|€", re.I)))


def _pvals(s):
    """Bir sayinin olasi okunuslari (1.250 = 1250 ya da 1,25; dogrusunu carpim belirler)."""
    out = []
    if s.startswith(","):
        return [float("0." + s[1:])]
    if "," in s and "." in s:
        out = [float(s.replace(".", "").replace(",", "."))]
    elif "," in s:
        out = [float(s.replace(",", "."))]
        if re.fullmatch(r"\d{1,3},\d{3}", s):
            out.append(float(s.replace(",", "")))
    elif "." in s:
        if re.fullmatch(r"\d{1,3}(?:\.\d{3})+", s):
            out.append(float(s.replace(".", "")))
        if s.count(".") == 1:
            out.append(float(s))
        if not out:
            out.append(float(s.replace(".", "")))
    else:
        out = [float(s)]
    return out


def _pfit(q, p, t, pct=()):
    """Carpim tutuyor mu? -> net birim fiyat"""
    if q <= 0 or p <= 0 or t <= 0:
        return None
    tol = max(0.02, q * 0.0051 if p < 100 else 0.02, t * 1e-5)
    if abs(q * p - t) <= tol:
        return p
    for d in pct:
        if 0 < d < 90 and abs(q * p * (1 - d / 100) - t) <= max(tol, t * 1e-4):
            return t / q
    return None


_PCONC = re.compile(r"(?<![^\W_])C\s?\d\d[/,.]\d\d(?!\d)(?:\s+S\s?\d\b)?(?:\s+KATKISIZ)?", re.I)


def price_name(s):
    s = re.sub(r"\s+", " ", s or "")
    m = None
    for m in _PHEAD.finditer(s):
        pass
    if m and (len(re.findall(r"[^\W\d_]", s[m.end():])) >= 3 or _PCONC.search(s[m.end():])):
        s = s[m.end():]
    c = _PCONC.search(s)
    if c:  # hazir beton sinifi: adin kendisi budur
        return re.sub(r"\s+", " ", re.sub(r"(?i)^c\s*(\d\d)[,/.](\d\d)", r"C \1/\2", c.group())).strip().upper()
    s = re.sub(r"^[\s)=%.,:;|-]+", "", re.sub(r"^\W*\(?%[\d.,\s]+\)?\s*=?\s*[\d.,]*\s*(?:TL|TRY)?", "", s))
    # bastaki sira no silinir; "16 MM", "19 Lt" gibi olculer kalir
    s = re.sub(r"^(?:TL|TRY)\s+", "", s)
    s = re.sub(r"^\d{1,3}[\s.)|-]+(?!(?:mm|cm|mt|m|m2|m3|lt|l|cc|ml|kg|gr|ton|in[cç]|x|\*|w|v|kva|kw|amp|a)\b)(?=\S)", "", s, flags=re.I)
    s = re.sub(r"^.*evk[iı]fat\S*\s*(?:\(\d+.*?[uü]r[uü]nler\w+\s*)?(?:\d{1,2}\s+(?!mm|cm|lt|kg)(?=\S))?", "", s, flags=re.I) or s
    s = re.sub(r"(?<!\S)(?:\S*\d{6,}\S*|(?=\S*\d)[\wı]+(?:\.[\wı]+){2,})(?!\S)", " ", s)   # stok kodu / barkod
    s = re.sub(r"^\W*(?:[ıIln]\s+)?(?:\d\s+)?(?=\S{3})", "", s.strip()) if re.match(r"\W*[ıIln]\s", s.strip()) else s.strip()
    s = re.sub(r"(?:[\s|]+[\d.,]+)+\s*$", "", " " + s).strip(" -|:;,.*")   # sondaki en/boy/adet sutunlari
    return s


def price_lines(text):
    """Metindeki kalemler: [(ad, miktar, birim, birim fiyat, para, tutar)]"""
    text = re.sub(r"[ \t\xa0]+", " ", text or "")
    N = [(m.start(), m.end(), m.group()) for m in _PNUM.finditer(text)]
    out, last, i = [], 0, 0
    while i < len(N) - 2:
        a, b, s = N[i]
        hit = None
        if a >= last and not re.search(r"%\s*$", text[max(0, a - 2):a]):
            for j in range(i + 1, min(i + 3, len(N))):
                if N[j][0] - b > 45:
                    break
                g = _PGAP.match(text[b:N[j][0]])
                if not g:
                    break
                u = _PU.get(norm(g.group(1) or "").strip("."))
                if g.group(1) and not u:
                    break
                for k in range(j + 1, min(j + 9, len(N))):
                    if N[k][0] - N[j][1] > 220:
                        break
                    if not re.search(r",\d{2}$|\.\d{2}$", N[k][2]):
                        continue
                    pct = [v for x in N[j + 1:k] if re.search(r"%\s*$", text[max(0, x[0] - 2):x[0]]) for v in _pvals(x[2])]
                    for q in _pvals(s):
                        for p in _pvals(N[j][2]):
                            for t in _pvals(N[k][2]):
                                net = _pfit(q, p, t, pct)
                                if net and t >= 10 and net >= 0.05 and p != 1 and (q != 1 or u) \
                                        and (u or re.match(r"\s*(tl|try|trl|usd|eur|₺|\$|€)\b", text[N[j][1]:N[j][1] + 6], re.I) or re.search(r"[.,]\d{2}", N[j][2])):
                                    hit = hit or (j, k, q, net, t, u)
                    if hit:
                        break
                if hit:
                    break
        if not hit:
            i += 1
            continue
        j, k, q, p, t, u = hit
        nm = price_name(text[max(last, a - 260):a])
        ctx = text[b:N[k][1] + 6]
        cur = next((c for c, rx in _PCUR if rx.search(ctx)), "TL")
        if len(re.findall(r"[^\W\d_]", nm)) >= 3 or _PCONC.search(nm):
            out.append((nm[:140], q, u or "", p, cur, t))
        last = N[k][1]
        while i < len(N) and N[i][0] < last:
            i += 1
    return out


_PCOL = (("ad", r"^(stok|malzeme|urun|hizmet|mal|kalem|poz|is)[ /]*(ve |/ ?)?(hizmet |kalemi? )?(adi?|tanimi|cinsi|aciklamasi)$|^(malzeme|urun|aciklama|cinsi|tanim|yapilan isin cinsi|isin tanimi|mal/hizmet)$"),
         ("elad", r"^manuel girilen stok adi$"), ("miktar", r"^(miktar|miktari|adet|qty)$"), ("birim", r"^(birim|birimi|br)$"),
         ("fiyat", r"^(net )?(birim fiyat\w*|br fiyat\w*|b fiyat\w*|hareket birim fiyat\w*|unit price|birim fiyat \(?(tl|try)\)?)$"),
         ("tutar", r"^(tutar|tutari|toplam tutar|hareket para tutari|toplam|net tutar|mal hizmet tutari|amount)$"), ("para", r"^(para|para birimi|doviz|doviz cinsi|pb)$"),
         ("firma", r"^(cari adi|cari unvani?|firma|firma adi|tedarikci|satici|tedarikci adi)$"), ("tarih", r"^(belge tarihi|tarih|siparis tarihi|fatura tarihi|teslim tarihi)$"))


def price_table(rows):
    """Excel: basligi taninan tablo -> [(ad, miktar, birim, fiyat, para, tutar, firma, tarih)]"""
    for hi, r in enumerate(rows[:40]):
        col = {}
        for ci, c in enumerate(r):
            hn = _hnorm(c) if isinstance(c, str) else ""
            for k, rx in _PCOL:
                if hn and k not in col and re.search(rx, hn):
                    col[k] = ci
                    break
        if not ({"fiyat", "miktar"} <= set(col) and ("ad" in col or "elad" in col)):
            continue
        out = []
        for x in rows[hi + 1:]:
            g = lambda k: x[col[k]] if k in col and col[k] < len(x) else ""
            q, p, t = parse_amount(g("miktar")), parse_amount(g("fiyat")), parse_amount(g("tutar"))
            nm = str(g("ad") or "").strip()
            el = str(g("elad") or "").strip()
            nm = el if el and (not nm or len(nm) < 4) else nm
            if not q or not p or q <= 0 or p <= 0 or len(re.findall(r"[^\W\d_]", nm)) < 3 or isinstance(g("fiyat"), datetime):
                continue
            if t and abs(q * p - t) > max(0.06, t * 0.01):
                continue
            if t is None and "tutar" in col:
                continue
            c = norm(str(g("para") or ""))
            d = g("tarih")
            out.append((re.sub(r"\s+", " ", nm)[:140], q, _PU.get(norm(str(g("birim") or "")).strip(". "), ""), p, "USD" if "usd" in c or "dolar" in c else "EUR" if "eur" in c else "TL", t or q * p,
                        str(g("firma") or "").strip(), d.timestamp() if isinstance(d, datetime) and d.year > 1990 else None))
        return out
    return []


def layout_text(raw):
    """Kelime + konum -> sayfadaki satir duzeni (sutunlar ayni satirda, araya iki bosluk)."""
    pages, cur = [], None
    for ln in (raw or "").split("\n"):
        if ln.startswith("@"):
            cur = [float(ln[1:] or 0) / 1000, []]
            pages.append(cur)
        elif cur is not None:
            x = ln.split("\t", 4)
            if len(x) == 5 and x[4].strip():
                cur[1].append([float(x[0]), float(x[1]), float(x[2]), float(x[3]), x[4]])
    out = []
    for ang, W in pages:
        if not W:
            continue
        a = math.radians(ang) if abs(ang) < 12 else 0
        ca, sa = math.cos(-a), math.sin(-a)
        P = []
        for x, y, w, h, t in W:
            cx, cy = x, y + h / 2
            P.append((cx * ca - cy * sa, cx * sa + cy * ca, w, h, t))
        hs = sorted(p[3] for p in P)
        mh = hs[len(hs) // 2] or 10
        P.sort(key=lambda p: p[1])
        rows = []
        for p in P:
            r = next((r for r in reversed(rows[-6:]) if abs(r[0] - p[1]) < 0.55 * mh), None)
            if r:
                r[1].append(p)
                r[0] += (p[1] - r[0]) / len(r[1])
            else:
                rows.append([p[1], [p]])
        for _y, r in sorted(rows, key=lambda z: z[0]):
            r.sort(key=lambda p: p[0])
            s, end = "", None
            for x, _c, w, _h, t in r:
                s += ("" if end is None else "  " if x - end > 1.4 * mh else " ") + t
                end = x + w
            out.append(s)
    s = "\n".join(out)
    s = re.sub(r"(?<=\.\d{3})[/;'´`1](?=\d\d(?!\d))", ",", s)              # 909.252/50 -> 909.252,50
    s = re.sub(r"(?<=\d)\s?([.,])\s(?=\d{2,3}\b)", r"\1", s)            # "3. 226,41"
    s = re.sub(r"(?<=[\d.,])[oO](?=[\doO,.\s])", "0", s)
    s = re.sub(r"(?<=\d)\s*[mM]\s?[3³]\b", " m3", re.sub(r"(?<=\d)\s*[mM]\s?[2²]\b", " m2", s))
    s = re.sub(r"(?<![^\W_])[ıIl|](?=\s*(?:adet|adt|ad)\b)", "1 ", s, flags=re.I)
    return re.sub(r"(?<=\d)(?:Ti|T1|TI|Tİ|TL)\b[.-]*", " TL", s)


_PCODE = re.compile(r"(?=\S*\d)[\w.\-/„]{5,}")


def price_rows(text):
    """Satir duzeni kurulmus tarama: miktar satiri + bir ust/alt satirdaki fiyat ve tutar."""
    L = text.split("\n")
    out, used = [], set()
    head = lambda x: bool(_PHEAD.search(x)) or bool(re.search(r"vergi|toplam|odenecek|tarih|ettn|vkn|iban|sayin|fatura|yaln[iı]z|oran", norm(x)))
    for i, ln in enumerate(L):
        N = [(m.start(), m.end(), m.group()) for m in _PNUM.finditer(ln)]
        cands = []
        for a, b, s in N:
            best = None
            um = re.match(r"[\s|]*([^\W\d_]{1,8}[23]?)\b", ln[b:])
            u = _PU.get(norm(um.group(1))) if um else None
            if re.search(r"%\s*$", ln[max(0, a - 2):a]) or a == 0:
                continue
            left = [c.strip(" |:;.,-_") for c in re.split(r"\s{2,}", ln[:a])]
            left = [re.sub(r"^(?:[\dıIln]{1,3}[\s.)|]+)(?=\S*[^\W\d_]{2})(?!(?:mm|cm|mt|lt|kg)\b)", "", c, flags=re.I) for c in left]
            left = [c for c in left if (len(re.findall(r"[^\W\d_]", c)) >= 3 or re.search(r"\bC\s?\d\d", c, re.I)) and not _PCODE.fullmatch(c) and not head(c)]
            for d in (0, -1, 1):
                if not 0 <= i + d < len(L) or (d and (not u or i + d in used)):
                    continue
                R = [x for x in N if x[0] > b] if d == 0 else []
                O = [(m.start(), m.end(), m.group()) for m in _PNUM.finditer(L[i + d])] if d else []
                C = R + O if d == 0 else [x for x in N if x[0] > b] + O
                pct = [v for x in N if re.search(r"%\s*$", ln[max(0, x[0] - 2):x[0]]) for v in _pvals(x[2])]
                for P in C:
                    for T in C:
                        if P is T or not re.search(r"[.,]\d{2}$", T[2]) or (d == 0 and T[0] < P[0]):
                            continue
                        if not (u or re.search(r"[.,]\d{2}", P[2]) or re.match(r"\s*TL", ln[P[1]:P[1] + 4])):
                            continue
                        for q in _pvals(s):
                            for p in _pvals(P[2]):
                                for t in _pvals(T[2]):
                                    net = _pfit(q, p, t, pct)
                                    if net and t >= 10 and net >= 0.05 and p != 1 and (q != 1 or u) and not best:
                                        best = (left, q, u or "", net, t, d, L[i + d] + " " + ln)
                if best:
                    break
            if best:  # birimi olan, kendi sutununda duran miktar one gecer ("SİLİKON 280 GR   30 Adet")
                cands.append((bool(u) + bool(re.search(r"\s{2,}[\s|]*$", ln[:a])) + (best[5] == 0), a, best))
        if not cands:
            continue
        best = max(cands, key=lambda c: c[:2])[2]
        left, q, u, p, t, d, ctx = best
        used.add(i)
        if d:
            used.add(i + d)
        nm = max(left, key=lambda c: len(re.findall(r"[^\W\d_]", c))) if left else ""
        # adin ust/alt satira tasan parcasi: yalniz yazi iceren tek hucreli satir
        for e in (-1, 1) if len(re.findall(r"[^\W\d_]{3,}", nm)) < 2 else ():
            if 0 <= i + e < len(L) and i + e not in used:
                c = [x.strip() for x in re.split(r"\s{2,}", L[i + e].strip()) if x.strip()]
                if len(c) == 1 and 3 <= len(re.findall(r"[^\W\d_]", c[0])) and len(c[0]) < 45 and not head(c[0]) and ":" not in c[0] and not re.search(r"\d[.,]\d{2}\b", c[0]) \
                        and c[0].split()[-1].upper() not in ("TL", "TRY"):
                    nm = (c[0] + " " + nm if e < 0 else nm + " " + c[0]).strip()
        nm = price_name(nm)
        if len(re.findall(r"[^\W\d_]", nm)) >= 3 or re.search(r"\bC\s?\d\d", nm, re.I):
            cur = next((c for c, rx in _PCUR if rx.search(ctx)), "TL")
            out.append((nm[:140], q, u, p, cur, t))
    return out


_GENERIC_SCAN = re.compile(r"scan|xerox|img|tarama")
_PSTOP = {"ve", "ile", "adet", "icin", "olan", "tl", "bedeli", "urun", "mm", "cm", "mt", "m", "lt", "kg", "no", "tip", "tipi", "li", "lu"}


def price_key(name):
    """'DEMİR NERVÜRLÜ 12 MM' ve '12MM 12MT NERVÜRLÜ İNŞAAT DEMİRİ' ayni kalem -> (olculer, sozcuk kokleri)"""
    n = re.sub(r"[øØ⌀]", " ", name or "")
    n = re.sub(r"\bq(?=\d)", " ", norm(n))
    n = re.sub(r"\bc\s*(?=\d\d\b)", " c", n)
    nerv = "nervur" in n
    if nerv:
        n = re.sub(r"\b\d+\s*mt?\b", " ", n)
    n = re.sub(r"(\d)\s*(?:mm|cm)\b", r"\1", n)
    nums, words = set(), set()
    for w in re.findall(r"[a-z]*\d[\w.,/*x+-]*|[a-z]+", n):
        w = w.strip(".,/*-+")
        if re.search(r"\d", w):
            nums.add(w)
        elif len(w) == 2 and w not in _PSTOP:
            nums.add(w)  # "BR", "MK" gibi kisa kodlar urunu ayirir
        elif len(w) > 1 and w not in _PSTOP:
            words.add(w[:5])
    if nerv:
        words = {"demir", "nervu"}
    return frozenset(nums), words


def doc_date(path, text, mtime):
    """Belgenin tarihi: dosya adi, sonra metindeki 'tarih' sonrasi ilk tarih, yoksa dosya tarihi."""
    lim = (mtime or time.time()) + 3 * 86400
    rx = re.compile(r"(?<!\d)(\d{1,2})\s*[-./]\s*(\d{1,2})\s*[-./]\s*(20[12]\d)(?!\d)")

    def ok(m):
        try:
            t = datetime(int(m.group(3)), int(m.group(2)), int(m.group(1)), 12).timestamp()
            return t if t <= lim else None
        except ValueError:
            return None
    for m in rx.finditer(os.path.basename(path)):
        if ok(m):
            return ok(m)
    text = text or ""
    k = re.search(r"tar[iı]h", text, re.I)
    for part in ((text[k.start():],) if k else ()) + (text,):
        for m in rx.finditer(part):
            if ok(m):
                return ok(m)
    return mtime


class LayoutOcr(OcrWorker):
    """Yazi tanima + kelimelerin sayfadaki yeri (tablolari satir satir kurmak icin); ilk 2 sayfa."""
    SCRIPT = ("ocr_yer.ps1", _OCR_PS.replace('''($res.Lines | ForEach-Object { $_.Text }) -join "`n"''', '''$sb = New-Object Text.StringBuilder
    $ang = 0; if ($res.TextAngle -ne $null) { $ang = $res.TextAngle }
    [void]$sb.Append("@$([int]($ang * 1000))`n")
    foreach ($l in $res.Lines) { foreach ($w in $l.Words) { $b = $w.BoundingRect; [void]$sb.Append("$([int]$b.X)`t$([int]$b.Y)`t$([int]$b.Width)`t$([int]$b.Height)`t$($w.Text)`n") } }
    $sb.ToString()''').replace("$pdf.PageCount, 10", "$pdf.PageCount, 2").replace("DestinationWidth = 2000", "DestinationWidth = 2400"))


# ---- toplanti cantasi: takvim yalnizca OKUNUR; Outlook kapaliysa acilmaz
_MEET_PS = r"""[Console]::OutputEncoding = New-Object Text.UTF8Encoding $false
function Say($o) { [Console]::Out.WriteLine(($o | ConvertTo-Json -Compress)) }
if (-not (Get-Process OUTLOOK -ErrorAction SilentlyContinue)) { Say @{ closed = 1 }; exit }
try { $ol = New-Object -ComObject Outlook.Application; $ns = $ol.GetNamespace('MAPI'); $it = $ns.GetDefaultFolder(9).Items }
catch { Say @{ err = $_.Exception.Message }; exit }
Say @{ me = [string]$ns.CurrentUser.Name }
$it.IncludeRecurrences = $true
$it.Sort('[Start]')
$a = (Get-Date).Date.AddDays(-90); $b = (Get-Date).Date.AddDays(15)
$r = $it.Restrict("[Start] <= '" + $b.ToString('g') + "' AND [End] >= '" + $a.ToString('g') + "'")
$n = 0
$m = $r.GetFirst()
while ($m -ne $null -and $n -lt 500) {
  $n++
  try {
    $st = [int]$m.MeetingStatus
    if ($st -ne 5 -and $st -ne 7 -and ([string]$m.Categories) -notmatch 'Neredeydi') {
      $bd = [string]$m.Body; if ($bd.Length -gt 1500) { $bd = $bd.Substring(0, 1500) }
      Say @{ s = [string]$m.Subject; t = $m.Start.ToString('yyyy-MM-dd HH:mm'); e = $m.End.ToString('yyyy-MM-dd HH:mm'); ad = [int]$m.AllDayEvent;
             org = [string]$m.Organizer; req = ([string]$m.RequiredAttendees) + ';' + [string]$m.OptionalAttendees; loc = [string]$m.Location; body = $bd }
    }
  } catch { }
  $m = $r.GetNext()
}
Say @{ done = $n }
"""
_MEET_STOP = {"toplanti", "toplantisi", "toplantilari", "gorusme", "gorusmesi", "hakkinda", "icin", "ile", "olan", "calismasi", "calisma", "sunum",
              "sunumu", "online", "teams", "haftalik", "aylik", "gunluk", "degerlendirme", "meeting", "call", "ve", "bir", "bu", "proje", "projesi",
              "organize", "yapilacak", "sorulacak", "genel", "yeni", "ara"}
_PROMISE = re.compile(r"(?:[ae]ca(?:k|g)(?:tir|lar|lardir)?|[ae]ce(?:k|g)(?:tir|ler|lerdir)?|m[ae]li(?:dir)?|gerekmektedir|gerekiyor|gerekli(?:dir)?|"
                      r"beklenmektedir|bekleniyor|karara baglanacak\w*|kararlastiril\w+|karari? (?:alinmistir|alindi|verildi|verilmistir)|"
                      r"planlan(?:mistir|di|maktadir)|isten(?:mistir|di|mektedir)|talep edil(?:mistir|di|mektedir)|\w{4,}m[ae]si)$")


def person(s):
    """'Ali VELİ (Firma)' -> 'ali veli'"""
    return re.sub(r"\s+", " ", re.sub(r"\(.*?\)|[\"'<>]", " ", norm(s or ""))).strip()


def people(s):
    return {x for x in (person(y) for y in re.split(r"[;\n]", s or "")) if x}


def meet_key(s):
    return re.sub(r"\s+", " ", re.sub(r"\b(hk|hakkinda|re|fw|ynt|ilt)\b|[^a-z0-9& ]|\d+", " ", norm(s or ""))).strip()


def promises(text):
    """Tutanaktaki 'yapilacak' cumleleri: [(cumle, sade)]"""
    out, seen = [], set()
    # eski .doc metni parcali gelir ("ilgili veril" + "erin..."): kucuk harfle baslayan parca oncekinin devamidir
    text = re.sub(r"(?<=[^\W\d_])[\r\n]+(?=[a-zçğıöşü])", "", text or "")
    text = re.sub(r"(?<=[ ,])[\r\n]+(?=[a-zçğıöşü])", "", text)
    for ln in re.split(r"[\r\n\x07\x0b\t]+", text):
        for q in re.split(r"(?<=[.!?;])\s+", re.sub(r"\s+", " ", ln).strip()):
            n = re.sub(r"[^a-z0-9 ]", " ", norm(q))
            n = re.sub(r"\s+", " ", n).strip()
            if 25 <= len(q) <= 420 and n not in seen and len(n.split()) >= 4 and _PROMISE.search(n):
                seen.add(n)
                out.append((q.strip(" -•*·;"), n))
    return out


# ---- erken uyari: kullanicinin aramayi aklina getirmeyecegi seyler
RADAR_EXT = ("docx", "doc", "docm", "xlsx", "xls", "xlsm", "pdf", "csv", "pptx", "ppt")
RADAR_HDR = {"sent": "Karşı tarafta eskisi kaldı", "got": "Size yenisi geldi, elinizdeki eski",
             "iban": "IBAN'ı değişen firmalar", "fork": "Aynı adlı iki kopya ayrı ayrı değişmiş"}
BANKS = {"00010": "Ziraat", "00012": "Halkbank", "00015": "Vakıfbank", "00032": "TEB", "00046": "Akbank", "00059": "Şekerbank",
         "00062": "Garanti BBVA", "00064": "İş Bankası", "00067": "Yapı Kredi", "00099": "ING", "00103": "Fibabanka", "00111": "QNB",
         "00123": "HSBC", "00134": "DenizBank", "00203": "Albaraka", "00205": "Kuveyt Türk", "00206": "Türkiye Finans",
         "00209": "Ziraat Katılım", "00210": "Vakıf Katılım"}
_RADAR_NOFIRM = re.compile(r"banka|katilim|finans|sigorta|noter|holding bank")


def radar_name(path):
    """'Liste (2).xlsx' ile 'Liste.xlsx' ayni belgedir (indirme/ek kopya numarasi)."""
    return re.sub(r"\s*\(\d+\)(?=\.[^.]+$)", "", norm(os.path.basename(path)))


_NOT_NAME = {"fatura", "faturasi", "faturalar", "faturalari", "teklifler", "belgeler", "toplu", "liste", "listesi", "efatura", "e", "arsiv", "earsiv", "irsaliye", "teklif", "teklifi", "teklifimiz", "siparis", "sozlesme",
             "sozlesmesi", "proforma", "belge", "evrak", "tarama", "scan", "doc", "document", "invoice", "img", "image", "pdf", "ek", "ekli",
             "yeni", "son", "kopya", "copy", "form", "formu", "fiyat", "odeme", "hakedis", "imzali", "onayli", "no", "nolu", "ve", "revize", "rev"}
_AYLAR = {"ocak", "subat", "mart", "nisan", "mayis", "haziran", "temmuz", "agustos", "eylul", "ekim", "kasim", "aralik"}


def name_firm(path):
    """Dosya adindaki satici: 'KUZEY METAL-3228-27.08.2026.pdf' -> 'kuzey metal' (yoksa bos)."""
    w = re.findall(r"[a-z]+|\S*\d\S*", re.sub(r"[-_.,()&/+]+", " ", norm(os.path.splitext(os.path.basename(path))[0])))
    w = [x for x in w if x.isalpha() and len(x) > 1 and x not in _NOT_NAME and x not in _AYLAR]
    k = firm_key(" ".join(w[:4])) if w else ""
    return k if len(k) >= 5 else ""


def iban_text(s):
    b = BANKS.get(s[4:9])
    return f"{s[:4]} … {s[-4:]}" + (f" ({b})" if b else "")


def mail_dir():
    return os.path.join(HOME, "Documents", "E-posta ekleri")


def _mail_db():
    con = db_connect()
    con.execute("CREATE TABLE IF NOT EXISTS mailatt(key TEXT PRIMARY KEY, path TEXT, hash TEXT, sender TEXT, subject TEXT, "
                "received REAL, eid TEXT, dup INTEGER DEFAULT 0)")
    if "outgoing" not in {r[1] for r in con.execute("PRAGMA table_info(mailatt)")}:
        con.execute("ALTER TABLE mailatt ADD COLUMN outgoing INTEGER DEFAULT 0")
        con.execute("ALTER TABLE mailatt ADD COLUMN recipients TEXT")
    con.execute("CREATE INDEX IF NOT EXISTS mailatt_p ON mailatt(path)")
    con.execute("CREATE INDEX IF NOT EXISTS mailatt_h ON mailatt(hash)")
    return con


# ---------------------------------------------------------------- QR kod (bayt kipi, surum 1-10; dis kutuphane gerekmez)
_QR_ECC = {  # duzey: (blok basina hata duzeltme kod sozcugu, blok sayisi) surum 1..10 icin
    "L": ([7, 10, 15, 20, 26, 18, 20, 24, 30, 18], [1, 1, 1, 1, 1, 2, 2, 2, 2, 4]),
    "M": ([10, 16, 26, 18, 24, 16, 18, 22, 22, 26], [1, 1, 1, 2, 2, 4, 4, 4, 5, 5]),
}
_QR_FMT = {"L": 1, "M": 0}


def _gf_mul(x, y):
    z = 0
    for i in range(7, -1, -1):
        z = (z << 1) ^ ((z >> 7) * 0x11D)
        z ^= ((y >> i) & 1) * x
    return z


def _rs_divisor(deg):
    res = [0] * (deg - 1) + [1]
    root = 1
    for _ in range(deg):
        for j in range(deg):
            res[j] = _gf_mul(res[j], root)
            if j + 1 < deg:
                res[j] ^= res[j + 1]
        root = _gf_mul(root, 2)
    return res


def _rs_remainder(data, div):
    res = [0] * len(div)
    for b in data:
        f = b ^ res.pop(0)
        res.append(0)
        for i, c in enumerate(div):
            res[i] ^= _gf_mul(c, f)
    return res


def _qr_raw_modules(ver):
    r = (16 * ver + 128) * ver + 64
    if ver >= 2:
        na = ver // 7 + 2
        r -= (25 * na - 10) * na - 55
        if ver >= 7:
            r -= 36
    return r


def qr_matrix(text, ecl="M"):
    """Metni QR matrisine cevirir: [[bool]] (True = siyah)."""
    data = text.encode("utf-8")
    eccs, blks = _QR_ECC[ecl]
    for ver in range(1, 11):
        cap = _qr_raw_modules(ver) // 8 - eccs[ver - 1] * blks[ver - 1]
        if 4 + 8 + len(data) * 8 <= cap * 8:
            break
    else:
        raise ValueError("Adres QR için çok uzun")
    # --- veri bitleri
    bits = [0, 1, 0, 0] + [(len(data) >> i) & 1 for i in range(7, -1, -1)]
    for b in data:
        bits += [(b >> i) & 1 for i in range(7, -1, -1)]
    bits += [0] * min(4, cap * 8 - len(bits))
    bits += [0] * (-len(bits) % 8)
    cw = [int("".join(map(str, bits[i:i + 8])), 2) for i in range(0, len(bits), 8)]
    pad = 0xEC
    while len(cw) < cap:
        cw.append(pad)
        pad ^= 0xEC ^ 0x11
    # --- hata duzeltme + serpistirme
    nb, ecl_len = blks[ver - 1], eccs[ver - 1]
    raw = _qr_raw_modules(ver) // 8
    nshort, slen = nb - raw % nb, raw // nb
    div = _rs_divisor(ecl_len)
    blocks, k = [], 0
    for i in range(nb):
        dat = cw[k:k + slen - ecl_len + (0 if i < nshort else 1)]
        k += len(dat)
        ecc = _rs_remainder(dat, div)
        if i < nshort:
            dat = dat + [0]
        blocks.append(dat + ecc)
    final = []
    for i in range(len(blocks[0])):
        for j, blk in enumerate(blocks):
            if i != slen - ecl_len or j >= nshort:
                final.append(blk[i])
    # --- sabit desenler
    size = ver * 4 + 17
    M = [[False] * size for _ in range(size)]
    F = [[False] * size for _ in range(size)]

    def put(x, y, v):
        M[y][x] = v
        F[y][x] = True
    for i in range(size):
        put(6, i, i % 2 == 0)
        put(i, 6, i % 2 == 0)
    for cx, cy in ((3, 3), (size - 4, 3), (3, size - 4)):
        for dy in range(-4, 5):
            for dx in range(-4, 5):
                x, y = cx + dx, cy + dy
                if 0 <= x < size and 0 <= y < size:
                    put(x, y, max(abs(dx), abs(dy)) not in (2, 4))
    if ver > 1:
        na = ver // 7 + 2
        step = (ver * 8 + na * 3 + 5) // (na * 4 - 4) * 2
        pos = [6] + sorted(size - 7 - i * step for i in range(na - 1))
        for i, a in enumerate(pos):
            for j, b in enumerate(pos):
                if (i == 0 and j == 0) or (i == 0 and j == na - 1) or (i == na - 1 and j == 0):
                    continue
                for dy in range(-2, 3):
                    for dx in range(-2, 3):
                        put(a + dx, b + dy, max(abs(dx), abs(dy)) != 1)

    def fmt(mask):
        d = _QR_FMT[ecl] << 3 | mask
        r = d
        for _ in range(10):
            r = (r << 1) ^ ((r >> 9) * 0x537)
        b = (d << 10 | r) ^ 0x5412
        g = lambda i: (b >> i) & 1 == 1
        for i in range(6):
            put(8, i, g(i))
        put(8, 7, g(6))
        put(8, 8, g(7))
        put(7, 8, g(8))
        for i in range(9, 15):
            put(14 - i, 8, g(i))
        for i in range(8):
            put(size - 1 - i, 8, g(i))
        for i in range(8, 15):
            put(8, size - 15 + i, g(i))
        put(8, size - 8, True)
    fmt(0)  # yerleri ayrilsin
    if ver >= 7:
        r = ver
        for _ in range(12):
            r = (r << 1) ^ ((r >> 11) * 0x1F25)
        b = ver << 12 | r
        for i in range(18):
            v = (b >> i) & 1 == 1
            a, c = size - 11 + i % 3, i // 3
            put(a, c, v)
            put(c, a, v)
    # --- veri yerlestirme (zikzak)
    i, right = 0, size - 1
    while right >= 1:
        if right == 6:
            right = 5
        for vert in range(size):
            for j in range(2):
                x = right - j
                up = ((right + 1) & 2) == 0
                y = size - 1 - vert if up else vert
                if not F[y][x] and i < len(final) * 8:
                    M[y][x] = (final[i >> 3] >> (7 - (i & 7))) & 1 == 1
                    i += 1
        right -= 2
    masks = [lambda x, y: (x + y) % 2 == 0, lambda x, y: y % 2 == 0, lambda x, y: x % 3 == 0,
             lambda x, y: (x + y) % 3 == 0, lambda x, y: (x // 3 + y // 2) % 2 == 0,
             lambda x, y: x * y % 2 + x * y % 3 == 0, lambda x, y: (x * y % 2 + x * y % 3) % 2 == 0,
             lambda x, y: ((x + y) % 2 + x * y % 3) % 2 == 0]

    def apply(m):
        for y in range(size):
            for x in range(size):
                if not F[y][x] and masks[m](x, y):
                    M[y][x] = not M[y][x]

    def penalty():
        p = 0
        for rows in (M, [list(c) for c in zip(*M)]):
            for row in rows:
                run, prev = 0, None
                for v in row:
                    if v == prev:
                        run += 1
                    else:
                        if run >= 5:
                            p += run - 2
                        run, prev = 1, v
                if run >= 5:
                    p += run - 2
                s = "".join("1" if v else "0" for v in row)
                p += 40 * (s.count("10111010000") + s.count("00001011101"))
        for y in range(size - 1):
            for x in range(size - 1):
                if M[y][x] == M[y][x + 1] == M[y + 1][x] == M[y + 1][x + 1]:
                    p += 3
        dark = sum(sum(r) for r in M)
        p += abs(dark * 20 - size * size * 10) // (size * size) * 10
        return p
    best = None
    for m in range(8):
        apply(m)
        fmt(m)
        pe = penalty()
        if best is None or pe < best[0]:
            best = (pe, m)
        apply(m)  # geri al (XOR)
    apply(best[1])
    fmt(best[1])
    return M


def qr_svg(text, scale=8, border=4):
    M = qr_matrix(text)
    n = len(M) + 2 * border
    path = "".join(f"M{x + border},{y + border}h1v1h-1z" for y, r in enumerate(M) for x, v in enumerate(r) if v)
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {n} {n}" width="{n * scale}" height="{n * scale}" '
            f'shape-rendering="crispEdges"><rect width="100%" height="100%" fill="#fff"/><path d="{path}" fill="#000"/></svg>')


# ---------------------------------------------------------------- telefona gonder: ayni agdaki telefona gecici paylasim
SHARE_PORTS = range(47395, 47400)
SHARE_HOST = os.environ.get("DOSYABULUCU_SHAREHOST", "0.0.0.0")  # testte 127.0.0.1


def lan_ip():
    """Bu bilgisayarin yerel agdaki adresi (paket gonderilmez; yalnizca yonlendirme tablosuna bakilir)."""
    import socket
    best = None
    for target in ("192.168.1.1", "10.255.255.255", "8.8.8.8"):
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect((target, 80))
            ip = s.getsockname()[0]
            s.close()
        except OSError:
            continue
        if ip and not ip.startswith(("127.", "0.", "169.254.")):
            if ip.startswith(("192.168.", "10.")) or re.match(r"172\.(1[6-9]|2\d|3[01])\.", ip):
                return ip
            best = best or ip
    return best


def net_category():
    """Windows'un bu ag icin kaydettigi tur: Private / Public / DomainAuthenticated (bilinmiyorsa "")."""
    try:
        r = subprocess.run(["powershell", "-NoProfile", "-Command",
                            "(Get-NetConnectionProfile | Where-Object { $_.IPv4Connectivity -ne 'Disconnected' } | "
                            "Select-Object -First 1).NetworkCategory"], capture_output=True, text=True, timeout=15,
                           creationflags=NO_WINDOW)
        return (r.stdout or "").strip()
    except (OSError, subprocess.SubprocessError):
        return ""


_SHARE_PAGE = """<!DOCTYPE html><html lang="tr"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Neredeydi · {n} dosya</title><style>
body{{margin:0;font:16px/1.45 -apple-system,Segoe UI,Roboto,sans-serif;background:#f4f4f8;color:#1d1a2b}}
header{{background:#1c1830;color:#fff;padding:18px 18px 16px}}header b{{font-size:19px}}header span{{display:block;opacity:.75;font-size:13.5px;margin-top:3px}}
main{{padding:14px}}a.f{{display:flex;align-items:center;gap:12px;background:#fff;border-radius:14px;padding:14px;margin-bottom:10px;
text-decoration:none;color:inherit;box-shadow:0 1px 3px rgba(0,0,0,.08)}}
.ic{{width:44px;height:44px;border-radius:10px;color:#fff;font-weight:700;font-size:12px;display:flex;align-items:center;justify-content:center;flex:none}}
.nm{{font-weight:600;word-break:break-word}}.sz{{font-size:13px;color:#6b6880}}.dl{{margin-left:auto;background:#6d3fe0;color:#fff;border-radius:10px;padding:8px 12px;font-size:14px;font-weight:600;flex:none}}
footer{{font-size:12.5px;color:#6b6880;padding:4px 18px 24px}}</style></head><body>
<header><b>Neredeydi'den {n} dosya</b><span>Dokunarak telefonunuza indirin · bu bağlantı {left} dakika daha geçerli</span></header>
<main>{items}</main><footer>Dosyalar bilgisayardan doğrudan, aynı Wi-Fi üzerinden gelir; internete yüklenmez.</footer></body></html>"""
_SHARE_GONE = """<!DOCTYPE html><html lang="tr"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Neredeydi</title></head><body style="font:17px Segoe UI,Roboto,sans-serif;padding:30px;color:#333">
<b>Bu paylaşımın süresi doldu ya da durduruldu.</b><p>Bilgisayardaki Neredeydi'den dosyayı yeniden “Telefona gönder”in.</p></body></html>"""
_EXT_COLOR = {"pdf": "#d93025", "doc": "#2b579a", "docx": "#2b579a", "xls": "#217346", "xlsx": "#217346", "xlsm": "#217346",
              "csv": "#217346", "ppt": "#c4461f", "pptx": "#c4461f", "jpg": "#7c3aed", "jpeg": "#7c3aed", "png": "#7c3aed",
              "mp4": "#e26a12", "zip": "#8a6d3b"}


class ShareHandler(BaseHTTPRequestHandler):
    server_version = "Neredeydi"

    def log_message(self, *a):
        pass

    def _out(self, code, body, ctype="text/html; charset=utf-8"):
        b = body.encode("utf-8") if isinstance(body, str) else body
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(b)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()
        try:
            self.wfile.write(b)
        except OSError:
            pass

    def do_GET(self):
        parts = urllib.parse.urlparse(self.path).path.strip("/").split("/")
        sh = SHARES.get(parts[1]) if len(parts) >= 2 and parts[0] == "s" else None
        if not sh or sh["stopped"] or time.time() > sh["expires"]:
            return self._out(404, _SHARE_GONE)
        sh["seen"] = time.time()
        if len(parts) == 2:
            items = []
            for i, p_ in enumerate(sh["paths"]):
                nm = os.path.basename(p_)
                ext = os.path.splitext(nm)[1].lstrip(".").lower()
                try:
                    sz = human_size(os.path.getsize(p_))
                except OSError:
                    sz = "bulunamadı"
                items.append(f'<a class="f" href="/s/{parts[1]}/{i}"><span class="ic" style="background:{_EXT_COLOR.get(ext, "#5d6b82")}">'
                             f'{html.escape(ext.upper()[:4] or "DOSYA")}</span><span><span class="nm">{html.escape(nm)}</span><br>'
                             f'<span class="sz">{sz}</span></span><span class="dl">İndir</span></a>')
            left = max(1, int((sh["expires"] - time.time()) // 60))
            return self._out(200, _SHARE_PAGE.format(n=len(sh["paths"]), left=left, items="".join(items)))
        try:
            i = int(parts[2])
            p_ = sh["paths"][i]
        except (ValueError, IndexError):
            return self._out(404, _SHARE_GONE)
        try:
            size = os.path.getsize(p_)
            f = open(p_, "rb")
        except OSError:
            return self._out(404, "Dosya artık bulunamıyor.", "text/plain; charset=utf-8")
        nm = os.path.basename(p_)
        ascii_nm = re.sub(r'[^A-Za-z0-9._ -]', "_", nm) or "dosya"
        self.send_response(200)
        self.send_header("Content-Type", mimetypes.guess_type(nm)[0] or "application/octet-stream")
        self.send_header("Content-Length", str(size))
        self.send_header("Content-Disposition", f"attachment; filename=\"{ascii_nm}\"; filename*=UTF-8''{urllib.parse.quote(nm)}")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        try:
            with f:
                while True:
                    chunk = f.read(256 * 1024)
                    if not chunk:
                        break
                    self.wfile.write(chunk)
            sh["downloads"][i] = sh["downloads"].get(i, 0) + 1
        except OSError:
            pass  # telefon indirmeyi yarida kesti


SHARES = {}
_SHARE_SRV = {"srv": None, "port": None}
_SHARE_LOCK = threading.Lock()


def share_server():
    """Gerekince acilan, tum paylasimlar bitince kapanan kucuk sunucu."""
    with _SHARE_LOCK:
        if _SHARE_SRV["srv"]:
            return _SHARE_SRV["port"]
        last = None
        for port in SHARE_PORTS:
            try:
                srv = ThreadingHTTPServer((SHARE_HOST, port), ShareHandler)
                srv.daemon_threads = True
                break
            except OSError as ex:
                last = ex
        else:
            raise OSError(f"Paylaşım için boş bağlantı noktası bulunamadı ({last})")
        _SHARE_SRV.update(srv=srv, port=port)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        threading.Thread(target=_share_reaper, daemon=True).start()
        return port


def _share_reaper():
    while True:
        time.sleep(20)
        now = time.time()
        with _SHARE_LOCK:
            for k in [k for k, v in SHARES.items() if v["stopped"] or now > v["expires"] + 600]:
                SHARES.pop(k, None)
            if not any(not v["stopped"] and now <= v["expires"] for v in SHARES.values()) and _SHARE_SRV["srv"]:
                srv = _SHARE_SRV["srv"]
                _SHARE_SRV.update(srv=None, port=None)
                threading.Thread(target=srv.shutdown, daemon=True).start()
                return


KNOWN_TOP = {"desktop", "documents", "downloads", "pictures", "music", "videos", "favorites", "links", "contacts",
             "searches", "saved games", "3d objects", "onedrive", "masaustu", "belgeler", "indirilenler", "resimler",
             "muzik", "videolar"}


# ---------------------------------------------------------------- belgelerin onceki halleri
class Versions:
    """Word / Excel / PowerPoint dosyalari kaydedildikce bir kopyasini saklar; uzerine kaydedilen dosya geri alinabilir.
    Kopyalar yalnizca bu bilgisayarda, iceriginin ozetiyle adlandirilir (ayni icerik bir kez saklanir)."""
    EXT = {"docx", "docm", "doc", "xlsx", "xlsm", "xlsb", "xls", "pptx", "pptm", "ppt"}
    DIR = os.path.join(APP_DIR, "surumler")
    MAX_FILE = 50 * 1024 * 1024
    PER_FILE = 40
    KEEP_ALL_DAYS, KEEP_DAYS, KEEP_GONE_DAYS = 7, 90, 30
    TEMP = os.path.join(tempfile.gettempdir(), "Neredeydi önceki haller")

    def __init__(self, engine):
        self.engine = engine
        self.lock = threading.RLock()
        self.todo = {}  # yol -> (ne zaman, kacinci deneme)
        self.want_sweep = False
        self.dirty = False
        self.last_prune = 0
        os.makedirs(self.DIR, exist_ok=True)
        self._clean_temp()
        threading.Thread(target=self._loop, daemon=True).start()

    def db(self):
        path = os.path.join(self.DIR, "liste.db")
        for i in range(2):
            con = sqlite3.connect(path, timeout=30)
            try:
                con.execute("CREATE TABLE IF NOT EXISTS ver(id INTEGER PRIMARY KEY AUTOINCREMENT, path TEXT COLLATE NOCASE, t REAL, "
                            "mtime REAL, size INTEGER, hash TEXT, sig TEXT, seen_m REAL, seen_s INTEGER)")
                con.execute("CREATE INDEX IF NOT EXISTS ver_p ON ver(path)")
                con.execute("CREATE TABLE IF NOT EXISTS yok(path TEXT PRIMARY KEY COLLATE NOCASE, t REAL)")
                return con
            except sqlite3.DatabaseError as e:
                con.close()
                if i or not _is_corrupt(e):
                    raise
                os.replace(path, path + ".bozuk")

    @staticmethod
    def on():
        return load_settings().get("vers_on", True)

    def blob(self, h):
        return os.path.join(self.DIR, h[:2], h)

    @classmethod
    def wanted(cls, path):
        n = os.path.basename(path)
        return os.path.splitext(n)[1][1:].lower() in cls.EXT and not n.startswith(("~$", "~"))

    def _allowed(self, path):
        """Yalnizca bu bilgisayarin sabit disklerindeki belgeler: sunucudaki ya da USB'deki dosyalar kopyalanmaz."""
        np_ = norm(path)
        if path.startswith("\\\\") or is_sys(np_) or "\\$recycle.bin" in np_ or is_excluded(path):
            return False
        if np_.startswith(norm(mail_dir()) + "\\") or any(np_.startswith(norm(x).rstrip("\\") + "\\") for x in net_roots()):
            return False
        import ctypes
        return ctypes.windll.kernel32.GetDriveTypeW(os.path.splitdrive(path)[0] + "\\") == 3

    # ---- saklama
    def queue(self, paths, wait=3):
        for p_ in paths:
            if self.wanted(p_):
                self.todo[p_] = (time.time() + wait, 0)

    def sweep(self):
        self.want_sweep = True

    def _loop(self):
        while True:
            time.sleep(1)
            try:
                if not self.on():
                    self.todo.clear()
                    self.want_sweep = False
                    continue
                now = time.time()
                for p_, (due, n) in list(self.todo.items()):
                    if now < due:
                        continue
                    self.todo.pop(p_, None)
                    if self.capture(p_) == "retry" and n < 40:
                        self.todo.setdefault(p_, (time.time() + 15, n + 1))
                if self.want_sweep and not self.engine.scan.get("running"):
                    self.want_sweep = False
                    self._sweep()
                if self.dirty and time.time() - self.last_prune > 3600:
                    self.prune()
            except Exception:
                import traceback
                traceback.print_exc()
                time.sleep(30)

    def _sweep(self):
        """Taramadan sonra: uygulama kapaliyken ya da izlenmeyen klasorlerde degisen belgeler + ilk kopyalar."""
        con = db_connect()
        try:
            rows = con.execute("SELECT path, mtime, size FROM files WHERE deleted=0 AND is_dir=0 AND sys=0 AND size BETWEEN 1 AND ? "
                               "AND ext IN (%s) ORDER BY mtime DESC" % ",".join("?" * len(self.EXT)),
                               (self.MAX_FILE, *sorted(self.EXT))).fetchall()
        finally:
            con.close()
        con = self.db()
        try:
            seen = {r[0].lower(): (r[1], r[2]) for r in con.execute("SELECT path, seen_m, seen_s FROM ver ORDER BY id")}
        finally:
            con.close()
        year = time.time() - 365 * 86400
        for p_, m_, s_ in rows:
            old = seen.get(p_.lower())
            if (old == (m_, s_)) or (not old and (m_ or 0) < year) or not self.wanted(p_):
                continue
            if not self.on():
                return
            if self.capture(p_) == "retry":
                self.todo.setdefault(p_, (time.time() + 30, 1))
            time.sleep(0.01)  # diski mesgul etme
        self.prune()

    @staticmethod
    def _signature(data):
        """Icerigin ozeti. Yeni Office bicimlerinde 'son kaydeden / son acilis' gibi bilgiler sayilmaz.
        Dosya yarim yazilmissa None."""
        import hashlib
        if data[:2] == b"PK":
            import io
            try:
                with zipfile.ZipFile(io.BytesIO(data)) as z:
                    parts = sorted((i.filename, i.CRC, i.file_size) for i in z.infolist() if not i.filename.startswith("docProps/"))
            except (zipfile.BadZipFile, ValueError, OSError):
                return None
            return hashlib.sha1(repr(parts).encode()).hexdigest()
        return hashlib.sha1(data).hexdigest()

    def capture(self, path, force=False):
        """'ok' saklandi, 'same' zaten var, 'skip' saklanmaz, 'retry' simdi okunamiyor."""
        import hashlib
        if not self.wanted(path):
            return "skip"
        try:
            st = os.stat(path)
        except OSError:
            return "skip"
        if not st.st_size or st.st_size > self.MAX_FILE or getattr(st, "st_file_attributes", 0) & (0x1000 | 0x40000 | 0x400000):
            return "skip"  # yalnizca bulutta duran dosyayi indirtme
        if not force and not self._allowed(path):
            return "skip"
        with self.lock:
            con = self.db()
            try:
                last = con.execute("SELECT id, sig, seen_m, seen_s FROM ver WHERE path=? ORDER BY id DESC LIMIT 1", (path,)).fetchone()
                if last and last[2:] == (st.st_mtime, st.st_size):
                    return "same"
                if shutil.disk_usage(self.DIR).free < 1024 ** 3:
                    return "skip"
                try:
                    with open(path, "rb") as f:
                        data = f.read()
                    st2 = os.stat(path)
                except OSError:
                    return "retry"
                if (st2.st_mtime, st2.st_size) != (st.st_mtime, st.st_size) or len(data) != st.st_size:
                    return "retry"
                sig = self._signature(data)
                if sig is None:
                    return "retry"
                con.execute("DELETE FROM yok WHERE path=?", (path,))
                if last and last[1] == sig:
                    con.execute("UPDATE ver SET seen_m=?, seen_s=? WHERE id=?", (st.st_mtime, st.st_size, last[0]))
                    con.commit()
                    return "same"
                h = hashlib.sha1(data).hexdigest()
                b = self.blob(h)
                if not os.path.exists(b):
                    os.makedirs(os.path.dirname(b), exist_ok=True)
                    with open(b + ".tmp", "wb") as f:
                        f.write(data)
                    os.replace(b + ".tmp", b)
                if not last:  # baska yerden tasinmis olabilir: eski yerindeki gecmisi de al
                    for (o,) in con.execute("SELECT DISTINCT path FROM ver WHERE sig=?", (sig,)).fetchall():
                        if os.path.basename(o).lower() == os.path.basename(path).lower() and not os.path.lexists(o) \
                                and os.path.exists(os.path.splitdrive(o)[0] + "\\"):
                            con.execute("UPDATE ver SET path=? WHERE path=?", (path, o))
                            con.execute("UPDATE ver SET seen_m=?, seen_s=? WHERE id=(SELECT MAX(id) FROM ver WHERE path=?)",
                                        (st.st_mtime, st.st_size, path))
                            con.commit()
                            return "same"
                con.execute("INSERT INTO ver(path, t, mtime, size, hash, sig, seen_m, seen_s) VALUES(?,?,?,?,?,?,?,?)",
                            (path, time.time(), st.st_mtime, st.st_size, h, sig, st.st_mtime, st.st_size))
                con.commit()
                self.dirty = True
                return "ok"
            finally:
                con.close()

    def repath(self, pairs):
        with self.lock:
            con = self.db()
            try:
                for old, new in pairs:
                    if self.wanted(old):
                        con.execute("UPDATE ver SET path=? WHERE path=?", (new, old))
                    else:
                        con.execute("UPDATE ver SET path=? || substr(path, ?) WHERE substr(path, 1, ?) = ? COLLATE NOCASE",
                                    (new, len(old) + 1, len(old) + 1, old + "\\"))
                con.commit()
            finally:
                con.close()

    # ---- yer acma
    @staticmethod
    def _thin(vs, now, per_file, all_days, keep_days):
        """Bir dosyanin kopyalarindan (id, t; eskiden yeniye) silinecekler. En yeni kopya hep kalir."""
        drop, days = set(), {}
        for i, t in vs[:-1]:
            if now - t > keep_days * 86400:
                drop.add(i)
            elif now - t > all_days * 86400:  # eskilerde her gunun son hali yeter
                d = datetime.fromtimestamp(t).date()
                if d in days:
                    drop.add(days[d])
                days[d] = i
        left = [v for v in vs if v[0] not in drop]
        while len(left) > per_file:  # cok sik kaydedilen dosya: birbirine en yakin olanlari seyrelt (son 10 hal kalir)
            k = min(range(1, len(left) - 10), key=lambda j: left[j + 1][1] - left[j][1])
            drop.add(left.pop(k)[0])
        return drop

    def prune(self):
        with self.lock:
            self.dirty, self.last_prune = False, time.time()
            now = time.time()
            con = self.db()
            try:
                by = {}
                for i, p_, t in con.execute("SELECT id, path, t FROM ver ORDER BY id"):
                    by.setdefault(p_.lower(), (p_, []))[1].append((i, t))
                drop = set()
                since = {r[0].lower(): r[1] for r in con.execute("SELECT path, t FROM yok")}
                for k, (p_, vs) in by.items():
                    drop |= self._thin(vs, now, self.PER_FILE, self.KEEP_ALL_DAYS, self.KEEP_DAYS)
                    if os.path.lexists(p_) or not os.path.exists(os.path.splitdrive(p_)[0] + "\\"):
                        if k in since:
                            con.execute("DELETE FROM yok WHERE path=?", (p_,))
                    elif k not in since:
                        con.execute("INSERT OR REPLACE INTO yok VALUES(?,?)", (p_, now))
                    elif now - since[k] > self.KEEP_GONE_DAYS * 86400:
                        drop |= {i for i, _t in vs}
                con.executemany("DELETE FROM ver WHERE id=?", [(i,) for i in drop])
                cap = int(load_settings().get("vers_mb") or 1024) * 1024 * 1024
                newest = {r[0] for r in con.execute("SELECT MAX(id) FROM ver GROUP BY path")}
                rows = con.execute("SELECT id, hash, size FROM ver ORDER BY id").fetchall()
                refs, total = {}, 0
                for _i, h, z in rows:
                    if h not in refs:
                        total += z
                    refs[h] = refs.get(h, 0) + 1
                for only_old in (True, False):  # once eski haller, yetmezse en eski dosyalarin tek kopyasi
                    for i, h, z in rows:
                        if total <= cap:
                            break
                        if (i in newest) == only_old or not refs.get(h):
                            continue
                        con.execute("DELETE FROM ver WHERE id=?", (i,))
                        refs[h] -= 1
                        if not refs[h]:
                            total -= z
                con.execute("DELETE FROM yok WHERE path NOT IN (SELECT path FROM ver)")
                con.commit()
                live = {r[0] for r in con.execute("SELECT DISTINCT hash FROM ver")}
            finally:
                con.close()
            self._drop_blobs(live)

    def _drop_blobs(self, live):
        for d in os.scandir(self.DIR):
            if d.is_dir() and len(d.name) == 2:
                for f in os.scandir(d.path):
                    if f.name not in live:
                        try:
                            os.remove(f.path)
                        except OSError:
                            pass

    def clear(self):
        with self.lock:
            con = self.db()
            try:
                con.execute("DELETE FROM ver")
                con.execute("DELETE FROM yok")
                con.commit()
            finally:
                con.close()
            self._drop_blobs(set())
            self._clean_temp()
        return {"ok": True}

    def stats(self):
        con = self.db()
        try:
            n, f = con.execute("SELECT COUNT(*), COUNT(DISTINCT path) FROM ver").fetchone()
            z = con.execute("SELECT COALESCE(SUM(size), 0) FROM (SELECT DISTINCT hash, size FROM ver)").fetchone()[0]
        finally:
            con.close()
        return {"n": n, "files": f, "size": z}

    # ---- gosterme ve geri donme
    @staticmethod
    def _states(rows):
        """Ust uste ayni icerik tek hal sayilir (ilk kaydedildigi an)."""
        out = []
        for r in rows:
            if not out or out[-1][4] != r[4]:
                out.append(r)
        return out

    def of(self, path):
        exists = os.path.isfile(path)
        busy = exists and self.on() and self.capture(path) == "retry"
        con = self.db()
        try:
            rows = self._states(con.execute("SELECT id, mtime, size, hash, sig FROM ver WHERE path=? ORDER BY id", (path,)).fetchall())
        finally:
            con.close()
        out = [{"id": r[0], "t": r[1], "size": r[2], "cur": False, "d": r[2] - rows[k - 1][2] if k else None}
               for k, r in enumerate(rows)][::-1]
        if out and exists and not busy:
            out[0]["cur"] = True
        return {"list": out, "exists": exists, "on": self.on(), "ok": exists is False or self._allowed(path),
                "big": exists and os.path.getsize(path) > self.MAX_FILE}

    def _row(self, vid):
        con = self.db()
        try:
            return con.execute("SELECT path, mtime, hash FROM ver WHERE id=?", (int(vid),)).fetchone()
        finally:
            con.close()

    @staticmethod
    def _name(path, t):
        stem, ext = os.path.splitext(os.path.basename(path))
        return f"{stem[:120]} ({datetime.fromtimestamp(t):%d.%m.%Y %H.%M} hali){ext}"

    def _clean_temp(self):
        try:
            for f in os.scandir(self.TEMP):
                try:
                    os.chmod(f.path, 0o666)
                    os.remove(f.path)
                except OSError:
                    pass  # hala acik
        except OSError:
            pass

    def extract(self, vid):
        r = self._row(vid)
        if not r or not os.path.exists(self.blob(r[2])):
            raise ValueError("Bu hal artık saklı değil.")
        os.makedirs(self.TEMP, exist_ok=True)
        stem, ext = os.path.splitext(self._name(r[0], r[1]))
        dst = os.path.join(self.TEMP, f"{stem}{ext}")
        if os.path.exists(dst):
            with open(dst, "rb") as a, open(self.blob(r[2]), "rb") as b:
                if a.read() == b.read():
                    return dst
            dst = unique_target(self.TEMP, os.path.basename(dst))
        shutil.copyfile(self.blob(r[2]), dst)
        os.chmod(dst, 0o444)  # yanlislikla buraya kaydedilmesin
        return dst

    def open(self, vid):
        os.startfile(self.extract(vid))
        return {"ok": True}

    def copy(self, vid):
        r = self._row(vid)
        if not r or not os.path.exists(self.blob(r[2])):
            return {"error": "Bu hal artık saklı değil."}
        folder = os.path.dirname(r[0])
        if not os.path.isdir(folder):
            folder = out_folder()
        dst = unique_target(folder, self._name(r[0], r[1]))
        try:
            shutil.copyfile(self.blob(r[2]), dst)
        except OSError as e:
            return {"error": f"Kaydedilemedi: {e.strerror or e}"}
        self.engine._touch([dst])
        return {"path": dst}

    def restore(self, vid):
        r = self._row(vid)
        if not r or not os.path.exists(self.blob(r[2])):
            return {"error": "Bu hal artık saklı değil."}
        path = r[0]
        with self.lock:
            back = None
            if os.path.exists(path):  # once simdiki hal saklanir; saklanamiyorsa dosyaya dokunulmaz
                if self.capture(path, force=True) not in ("ok", "same"):
                    return {"error": "Dosyanın şimdiki hali saklanamadı, bu yüzden değiştirilmedi. Dosya açıksa kapatıp yeniden "
                                     "deneyin ya da “Yanına kaydet”i kullanın."}
                back = next((x["id"] for x in self.of(path)["list"]), None)
            tmp = os.path.join(os.path.dirname(path), f"~nd{os.getpid()}{int(time.time() * 1000)}.tmp")
            try:
                os.makedirs(os.path.dirname(path), exist_ok=True)
                shutil.copyfile(self.blob(r[2]), tmp)
                if os.path.exists(path):
                    import ctypes
                    # izinler ve dosya ozellikleri korunur; dosya Office'te aciksa basarisiz olur ve hicbir sey degismez
                    if not ctypes.windll.kernel32.ReplaceFileW(path, tmp, None, 0, None, None):
                        raise PermissionError(13, "kullanımda")
                else:
                    os.replace(tmp, path)
                os.utime(path)
            except OSError:
                try:
                    os.remove(tmp)
                except OSError:
                    pass
                return {"error": "Dosya şu an açık ya da yazılamıyor. Word / Excel'de kapatıp yeniden deneyin."}
            self.capture(path, force=True)
        log_events([(path, "restored", f"{datetime.fromtimestamp(r[1]):%d.%m.%Y %H:%M} hali", "Neredeydi", False)])
        self.engine._touch([path])
        return {"ok": True, "back": back, "path": path}

    def listing(self):
        """Uzerine kaydedilmis (en az iki hali olan) ve artik yerinde olmayan belgeler."""
        con = self.db()
        by = {}
        try:
            for i, p_, m_, z, sig, t in con.execute("SELECT id, path, mtime, size, sig, t FROM ver ORDER BY id"):
                by.setdefault(p_.lower(), (p_, []))[1].append((i, m_, z, t, sig))
        finally:
            con.close()
        out, now = [], time.time()
        today = datetime.combine(datetime.now().date(), datetime.min.time()).timestamp()
        for p_, vs in by.values():
            vs = self._states(vs)
            there = os.path.exists(p_)
            if (there and len(vs) < 2) or (not there and not os.path.exists(os.path.splitdrive(p_)[0] + "\\")):
                continue
            last = vs[-1]
            nm = os.path.basename(p_)
            d = row_dict((p_, nm, os.path.splitext(nm)[1][1:].lower(), 0, last[2], last[1], None, 0))
            shrunk = there and vs[-2][2] > 20000 and last[2] < vs[-2][2] * 0.5
            d.update(vn=len(vs), vgone=not there, vshrunk=shrunk,
                     hdr="Artık yerinde olmayanlar — son hali saklı" if not there else "Bugün değişenler" if last[1] >= today
                     else "Son 7 gün" if now - last[1] < 7 * 86400 else "Daha önce")
            out.append(d)
        order = {"Bugün değişenler": 0, "Son 7 gün": 1, "Daha önce": 2}
        out.sort(key=lambda d: (order.get(d["hdr"], 3), -d["mtime"]))
        return out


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
        try:
            self.vers = Versions(self)
            if not self.scan["running"]:
                self.vers.sweep()  # tarama yapilmayacaksa ilk kopyalar simdi
        except (OSError, sqlite3.Error):
            self.vers = None
        self.live = None
        if st.get("live_on", True):
            try:
                self.live = LiveWatcher(self)
            except Exception:
                self.live = None
        threading.Thread(target=self._mail_loop, daemon=True).start()
        threading.Thread(target=self._backup_loop, daemon=True).start()

    def _backup_loop(self):
        time.sleep(60)  # acilisi yavaslatmasin
        while True:
            try:
                auto_backup()
                self.backup_error = None
                if os.path.exists(BAD_DB) and time.time() - os.path.getmtime(BAD_DB) > 14 * 86400:
                    _db_remove(BAD_DB)  # onarimdan kalan buyuk dosya
            except (OSError, sqlite3.Error) as e:
                self.backup_error = str(e)
            time.sleep(600)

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
                if getattr(self, "vers", None):
                    self.vers.sweep()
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
                "lowdisk": self.disk_warning(), "due": self.due_count(), "dues": self.dues_soon(), "radar": self.radar_count(), "bag": self.bag_count(),
                "mail": {k: v for k, v in (getattr(self, "_mail", None) or {}).items() if k in ("running", "new", "phase")},
                "recovered": self._recovery()}

    @staticmethod
    def _recovery(done=False):
        """Dizin onarildiysa kullaniciya bir kez soylenecek bilgi."""
        if not os.path.exists(RECOVERY_PATH):
            return None
        if done:
            try:
                os.remove(RECOVERY_PATH)
            except OSError:
                pass
            return {"ok": True}
        try:
            with open(RECOVERY_PATH, encoding="utf-8") as f:
                return json.load(f)
        except (OSError, ValueError):
            return None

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
        if p.get("preset") == "versions":
            rows = self.vers.listing() if self.vers else []
            return {"rows": self.attach_marks(rows), "special": "versions", "summary": {
                "n": sum(1 for r in rows if not r["vgone"]), "gone": sum(1 for r in rows if r["vgone"]), "on": Versions.on(),
                "files": self.vers.stats()["files"] if self.vers else 0}}
        if p.get("preset") == "frequent":
            return self.frequent(p)
        if p.get("preset") == "doctypes":
            return self.doctypes(p)
        if p.get("preset") == "kvkk":
            return self.kvkk(p)
        if p.get("preset") == "firms":
            return self.firms(p)
        if p.get("preset") == "meet":
            return self.meetings(p)
        if p.get("preset") == "radar":
            return self.radar(p)
        if p.get("preset") == "dues":
            return self.dues(p)
        if p.get("preset") == "mail":
            return self.mail_list(p)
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
        cm = {}
        for (q, _k), v in self.cal_map().items():  # takvimdeki en yakin kayit satirda gorunsun
            if q not in cm or (v[1] or "", v[2]) < (cm[q]["day"] or "", cm[q]["tm"]):
                cm[q] = {"day": v[1], "tm": v[2]}
        if cm:
            for d in rows:
                if d["path"] in cm and not d.get("del"):
                    d["calm"] = cm[d["path"]]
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
        cal = {} if p.get("del") else self.cal_map({path})
        if cal and isinstance(res, dict):
            v = min(cal.values(), key=lambda x: (x[1] or "", x[2]))
            res["calm"] = {"day": v[1], "tm": v[2]}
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
                try:
                    dd = cc.execute("SELECT kind, due, est, snip FROM docdue WHERE path=? ORDER BY due", (path,)).fetchall()
                except sqlite3.Error:
                    dd = []
                cc.close()
                now_d = datetime.now().date()
                mi = self.mail_info(path)
                if mi:
                    res["mail"] = mi
                res["dues"] = [{"kind": k, "cal": self.cal_state(cal.get((path, k)), du), "label": DUE_KINDS.get(k, k), "due": du, "est": bool(es), "snip": sn,
                                "days": (datetime.fromtimestamp(du).date() - now_d).days} for k, du, es, sn in dd]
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

    def _repath(self, con, pairs):
        pairs = list(pairs)
        if getattr(self, "vers", None):
            try:
                self.vers.repath(pairs)
            except sqlite3.Error:
                pass
        for old, new in pairs:
            for t in ("marks", "notes", "runs", "reminders", "calev"):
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

    # ---- onceki haller
    def version_op(self, p):
        v, op = self.vers, p.get("op")
        if not v:
            return {"error": "Önceki haller şu an kullanılamıyor."}
        if op == "list":
            return v.of(p.get("path") or "")
        if op == "clear":
            return v.clear()
        try:
            return {"open": v.open, "copy": v.copy, "restore": v.restore}[op](p.get("id"))
        except ValueError as e:
            return {"error": str(e)}

    def compare_any(self, a, b):
        """Karsilastirma; 'ver:12' saklanan bir hali gosterir."""
        try:
            a, b = (self.vers.extract(x[4:]) if str(x).startswith("ver:") else x for x in (a, b))
        except ValueError as e:
            return {"error": str(e)}
        return self.compare_docs(a, b)

    # ---- ayarlar (genisletilmis)
    UI_KEYS = {"search_mode": ("name", "content"), "font": ("small", "normal", "large", "xlarge"),
               "density": ("normal", "compact"), "palette": ("pro", "classic"), "mail_months": tuple(MAIL_MONTHS)}
    BOOL_KEYS = ("hide_sys", "show_del", "smart", "confirm_trash", "content_on", "ocr_on", "live_on", "update_check",
                 "tray_on", "mail_on", "vers_on")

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
                   last_scan=self.last, total=self.total, vers=self.vers.stats() if self.vers else None, backups=self.backup_list(), backup_error=getattr(self, "backup_error", None),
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
        if p.get("vers_mb") in (512, 1024, 3072):
            s["vers_mb"] = p["vers_mb"]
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
        if self.vers and "vers_mb" in p:
            self.vers.prune()
        if self.vers and p.get("vers_on"):
            self.vers.sweep()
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
            data.update(get_user_rows(con, [t for t in USER_TABLES if t != "mailatt"]))  # gonderen adresleri dosyaya girmesin
        finally:
            con.close()
        dst = unique_target(out_folder(), f"Neredeydi yedek {datetime.now():%Y-%m-%d}.json")
        with open(dst, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=1)
        self._touch([dst])
        return {"path": dst, "counts": {t: len(data[t]) for t in ("marks", "notes", "reminders", "runs")}}

    @staticmethod
    def backup_list():
        out = []
        for p_, t in backup_files():
            d = read_backup(p_)
            if d:
                out.append({"f": os.path.basename(p_), "t": t, "auto": os.path.basename(p_).startswith("Otomatik"),
                            "notes": len(d.get("notes") or []) + len(d.get("daynotes") or []),
                            "marks": len(d.get("marks") or []), "rem": len(d.get("reminders") or [])})
        return out

    def import_auto(self, name):
        """Otomatik yedekten geri yukler (yalnizca kayitlar; ayarlar degismez)."""
        path = next((p_ for p_, _t in backup_files() if os.path.basename(p_) == name), None)
        data = read_backup(path) if path else None
        if not data:
            return {"error": "Yedek dosyası okunamadı."}
        auto_backup("Geri yükleme öncesi", force=True)
        con = db_connect()
        try:
            counts = put_user_rows(con, data)
            con.commit()
        finally:
            con.close()
        return {"counts": counts}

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
        try:
            counts = put_user_rows(con, data)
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
            an["again"] = True  # surerken yeni belge okundu: bitince bir tur daha (yoksa istek kayboluyordu)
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
            for ddl in self.FIRM_DDL:
                cc.execute(ddl.format(s=""))
            cc.execute(self.DUE_DDL.format(s=""))
            v = cc.execute("SELECT v FROM ameta WHERE k='ver'").fetchone()
            if not v or v[0] != ANALYSIS_VER:
                cc.execute("DELETE FROM docmeta")
                cc.execute("DELETE FROM docfirm")
                cc.execute("DELETE FROM docdue")
                cc.execute("INSERT OR REPLACE INTO ameta VALUES('ver', ?)", (ANALYSIS_VER,))
                cc.commit()
            have = {r[0]: (r[1], r[2]) for r in cc.execute("SELECT path, mtime, size FROM docmeta")}
            cur = {r[0]: (r[1], r[2]) for r in cc.execute("SELECT cpath, cmtime, csize FROM content")}
            todo = [p_ for p_, v in cur.items() if have.get(p_) != v]
            an["total"] = len(todo)
            batch, fbatch, fdel, dbatch = [], [], [], []
            for i, path in enumerate(todo):
                r = cc.execute("SELECT cmtime, csize, ctext, ntext FROM content WHERE cpath=?", (path,)).fetchone()
                if not r:
                    continue
                name = os.path.basename(path)
                ext = os.path.splitext(name)[1][1:].lower()
                dt, sc = classify_doc(name, r[3], ext)
                kv = find_sensitive(r[2] or "")
                batch.append((path, r[0], r[1], dt, sc, json.dumps(kv) if kv else None, kvkk_risk(kv)))
                fdel.append((path,))
                if ext not in TECH_EXT or dt in ("fatura", "irsaliye"):
                    for fk, (fn, vk) in find_firms(r[2] or "").items():
                        fbatch.append((path, fk, fn, ",".join(sorted(vk))))
                    for kd, (ts, est, sn) in find_dues(r[2] or "", r[0], dt).items():
                        dbatch.append((path, kd, ts, int(est), sn))
                if len(batch) >= 100:
                    cc.executemany("INSERT OR REPLACE INTO docmeta VALUES(?,?,?,?,?,?,?)", batch)
                    cc.executemany("DELETE FROM docfirm WHERE path=?", fdel)
                    cc.executemany("INSERT OR REPLACE INTO docfirm VALUES(?,?,?,?)", fbatch)
                    cc.executemany("DELETE FROM docdue WHERE path=?", fdel)
                    cc.executemany("INSERT OR REPLACE INTO docdue VALUES(?,?,?,?,?)", dbatch)
                    cc.commit()
                    batch.clear()
                    fbatch.clear()
                    fdel.clear()
                    dbatch.clear()
                an["done"] = i + 1
            if batch:
                cc.executemany("INSERT OR REPLACE INTO docmeta VALUES(?,?,?,?,?,?,?)", batch)
                cc.executemany("DELETE FROM docfirm WHERE path=?", fdel)
                cc.executemany("INSERT OR REPLACE INTO docfirm VALUES(?,?,?,?)", fbatch)
                cc.executemany("DELETE FROM docdue WHERE path=?", fdel)
                cc.executemany("INSERT OR REPLACE INTO docdue VALUES(?,?,?,?,?)", dbatch)
            gone = [(p_,) for p_ in have if p_ not in cur]
            cc.executemany("DELETE FROM docmeta WHERE path=?", gone)
            cc.executemany("DELETE FROM docfirm WHERE path=?", gone)
            cc.executemany("DELETE FROM docdue WHERE path=?", gone)
            cc.commit()
            cc.close()
        except Exception:
            import traceback
            traceback.print_exc()
        finally:
            an.update(running=False, t=time.time())
            if an.get("again"):
                self.start_analysis()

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

    # ---- tedarikci / kisi dosyasi: bir firmayla ilgili tum belgeler, zaman sirasiyla
    FIRM_DDL = ("CREATE TABLE IF NOT EXISTS {s}docfirm(path TEXT, fkey TEXT, fname TEXT, vkn TEXT, PRIMARY KEY(path, fkey))",
                "CREATE INDEX IF NOT EXISTS {s}docfirm_k ON docfirm(fkey)")
    TR_MONTHS = ["Ocak", "Şubat", "Mart", "Nisan", "Mayıs", "Haziran", "Temmuz", "Ağustos", "Eylül", "Ekim", "Kasım", "Aralık"]

    def _firm_index(self):
        con = db_connect()
        try:
            con.execute("ATTACH DATABASE ? AS cx", (CDB_PATH,))
            con.execute("CREATE TABLE IF NOT EXISTS cx.docmeta(path TEXT PRIMARY KEY, mtime REAL, size INTEGER, "
                        "dtype TEXT, score INTEGER, kv TEXT, risk INTEGER)")
            con.execute(self.FIRM_DDL[0].format(s="cx."))
            rows = con.execute("SELECT d.fkey, d.fname, d.vkn, f.path, f.mtime, m.dtype FROM cx.docfirm d "
                               "JOIN files f ON f.path = d.path LEFT JOIN cx.docmeta m ON m.path = d.path "
                               "WHERE f.deleted = 0").fetchall()
        finally:
            con.close()
        agg = {}
        for fk, fn, vk, path, mt, dt in rows:
            a = agg.setdefault(fk, {"key": fk, "names": {}, "vkn": set(), "paths": set(), "first": 0, "last": 0, "types": {}})
            a["names"][fn] = a["names"].get(fn, 0) + 1
            if vk:
                a["vkn"].update(vk.split(","))
            if path not in a["paths"]:
                a["paths"].add(path)
                a["types"][dt or "diger"] = a["types"].get(dt or "diger", 0) + 1
                a["last"] = max(a["last"], mt or 0)
                a["first"] = min(a["first"] or mt or 0, mt or 0) if mt else a["first"]
        ndocs = len({r[3] for r in rows})
        for a in agg.values():
            a["name"] = max(a["names"].items(), key=lambda x: (x[1], not x[0].isupper(), len(x[0])))[0]
            a["n"] = len(a["paths"])
            a["own"] = a["n"] >= 8 and a["n"] >= 0.3 * ndocs  # neredeyse her belgede gecen: buyuk ihtimalle kendi sirketiniz
        return agg, ndocs

    def firms(self, p):
        an = self._an_busy()
        agg, ndocs = self._firm_index()
        if not agg and an.get("running"):
            return {"rows": [], "special": "firms", "busy": True, "done": an["done"], "total": an["total"],
                    "busy_text": "Belgelerde geçen firmalar bulunuyor"}
        partial = bool(an.get("running"))
        want = (p.get("firm") or "").strip()
        if not want:
            lst = sorted(agg.values(), key=lambda a: (a["own"], -a["n"], -a["last"]))
            return {"rows": [], "special": "firms", "summary": {"partial": partial, "docs": ndocs, "firms": [
                {"key": a["key"], "name": a["name"], "vkn": sorted(a["vkn"]), "n": a["n"], "last": a["last"], "own": a["own"],
                 "types": sorted(a["types"].items(), key=lambda x: -x[1])[:4]} for a in lst[:400]], "count": len(lst)}}
        free = want.startswith("q:")
        text = want[2:].strip() if free else want
        key = firm_key(text) if free else want
        if not key:
            return {"rows": [], "special": "firms", "summary": {"partial": partial, "firm": None}}
        hits = [a for a in agg.values() if a["key"] == key or (free and len(key) >= 3 and (key in a["key"] or key.replace(" ", "") in a["vkn"]))]
        vkns = set().union(*[a["vkn"] for a in hits]) if hits else set()
        if vkns:  # ayni VKN'li farkli yazilislar ayni firmadir
            hits += [a for a in agg.values() if a not in hits and a["vkn"] & vkns]
        paths = set().union(*[a["paths"] for a in hits]) if hits else set()
        name = max(hits, key=lambda a: a["n"])["name"] if hits else text
        con = db_connect()
        try:
            # adi dosya adinda gecenler (or. "Demir Teklifi - Kuzey Metal.pdf")
            if len(key) >= 4:
                for (pth,) in con.execute("SELECT path FROM files WHERE deleted=0 AND is_dir=0 AND sys=0 AND nname LIKE ? "
                                          "ESCAPE '|' LIMIT 2000", (f"%{like_escape(key)}%",)):
                    paths.add(pth)
            if free and len(key) >= 4:  # listede olmayan bir ad yazildiysa belgelerin icinde de ara
                cc = cdb_connect()
                try:
                    for (pth,) in cc.execute("SELECT cpath FROM content WHERE ntext LIKE ? ESCAPE '|' LIMIT 1500",
                                             (f"%{like_escape(norm(text))}%",)):
                        paths.add(pth)
                finally:
                    cc.close()
            rows, dts = [], {}
            pl = list(paths)
            for i in range(0, len(pl), 400):
                part = pl[i:i + 400]
                rows += con.execute(f"SELECT path,name,ext,is_dir,size,mtime,orig,deleted FROM files WHERE deleted=0 AND is_dir=0 "
                                    f"AND path IN ({','.join('?' * len(part))})", part).fetchall()
            con.execute("ATTACH DATABASE ? AS cx", (CDB_PATH,))
            for i in range(0, len(pl), 400):
                part = pl[i:i + 400]
                for pth, dt in con.execute(f"SELECT path, dtype FROM cx.docmeta WHERE path IN ({','.join('?' * len(part))})", part):
                    dts[pth] = dt
        finally:
            con.close()
        lbl = lambda r: "yazisma" if r[2] in ("eml", "msg") else (dts.get(r[0]) or "diger")
        TL = dict(DOC_LABEL, yazisma="Yazışma / e-posta", diger="Diğer belge")
        tcount = {}
        for r in rows:
            tcount[lbl(r)] = tcount.get(lbl(r), 0) + 1
        ft = p.get("ftype")
        sel = sorted((r for r in rows if not ft or lbl(r) == ft), key=lambda r: -(r[5] or 0))
        out = []
        for r in sel[:MAX_RESULTS]:
            d = row_dict(r)
            dt = datetime.fromtimestamp(r[5]) if r[5] else None
            d.update(hdr=f"{self.TR_MONTHS[dt.month - 1]} {dt.year}" if dt else "Tarihsiz", note=TL.get(lbl(r), lbl(r)))
            out.append(d)
        order = {k: i for i, (k, *_x) in enumerate(DOC_TYPES)}
        types = sorted(([k, TL.get(k, k), n] for k, n in tcount.items()), key=lambda x: (x[0] in ("diger",), order.get(x[0], 50), -x[2]))
        times = [r[5] for r in rows if r[5]]
        return {"rows": self.attach_marks(out), "special": "firms", "summary": {
            "partial": partial, "firm": {"key": key, "name": name, "free": free, "vkn": sorted(vkns), "n": len(rows),
                                         "first": min(times) if times else 0, "last": max(times) if times else 0,
                                         "alias": sorted({a["name"] for a in hits} - {name})[:6]},
            "types": types, "ftype": ft}}

    # ---- vadeler ve sureler: belgelerden cikarilan son tarihler panosu
    DUE_DDL = "CREATE TABLE IF NOT EXISTS {s}docdue(path TEXT, kind TEXT, due REAL, est INTEGER, snip TEXT, PRIMARY KEY(path, kind))"
    DUE_GROUPS = [("late", "Süresi geçmiş (son 60 gün)"), ("week", "Bu hafta (7 gün içinde)"), ("month", "30 gün içinde"),
                  ("quarter", "90 gün içinde"), ("later", "Daha ileri")]

    @staticmethod
    def _due_group(ts, now):
        d = (datetime.fromtimestamp(ts).date() - datetime.fromtimestamp(now).date()).days
        if d < -60:
            return None, d
        return ("late" if d < 0 else "week" if d <= 7 else "month" if d <= 30 else "quarter" if d <= 90 else
                "later" if d <= 3 * 365 else None), d

    def _due_rows(self):
        con = db_connect()
        try:
            con.execute("ATTACH DATABASE ? AS cx", (CDB_PATH,))
            con.execute(self.DUE_DDL.format(s="cx."))
            con.execute("CREATE TABLE IF NOT EXISTS cx.docmeta(path TEXT PRIMARY KEY, mtime REAL, size INTEGER, "
                        "dtype TEXT, score INTEGER, kv TEXT, risk INTEGER)")
            return con.execute("SELECT f.path,f.name,f.ext,f.is_dir,f.size,f.mtime,f.orig,f.deleted,d.kind,d.due,d.est,d.snip,m.dtype "
                               "FROM cx.docdue d JOIN files f ON f.path = d.path LEFT JOIN cx.docmeta m ON m.path = d.path "
                               "WHERE f.deleted = 0 AND f.sys = 0 AND f.ext NOT IN ('md', 'log')").fetchall()
        finally:
            con.close()

    def dues_soon(self):
        """Kenar cubugu rozeti: suresi gecmis ya da 7 gun icinde dolacak belge sayisi (60 sn onbellek)."""
        c = getattr(self, "_dsoon", None)
        if c and time.time() - c[0] < 60:
            return c[1]
        n = 0
        try:
            now = time.time()
            n = sum(1 for r in self._due_rows() if self._due_group(r[9], now)[0] in ("late", "week")
                    and self._due_group(r[9], now)[1] >= -14)
        except sqlite3.Error:
            pass
        self._dsoon = (time.time(), n)
        return n

    def dues(self, p):
        an = self._an_busy()
        rows = self._due_rows()
        if not rows and an.get("running"):
            return {"rows": [], "special": "dues", "busy": True, "done": an["done"], "total": an["total"],
                    "busy_text": "Belgelerdeki vade ve bitiş tarihleri bulunuyor"}
        now = time.time()
        want = p.get("dkind")
        grp_cnt, kind_cnt, items = {}, {}, []
        rem = {}
        try:
            c_ = db_connect()
            c_.execute("CREATE TABLE IF NOT EXISTS reminders(path TEXT PRIMARY KEY, due REAL, text TEXT, t REAL)")
            rem = {r[0]: r[1] for r in c_.execute("SELECT path, due FROM reminders")}
            c_.close()
        except sqlite3.Error:
            pass
        # ayni belgenin eski surumleri (v1, v2, son...) tekrar gorunmesin: her klasorde en yenisi
        newest = {}
        for r in rows:
            k = (os.path.dirname(r[0]).lower(), version_stem(r[1]), r[8])
            if k not in newest or (r[5] or 0) > (newest[k][5] or 0):
                newest[k] = r
        for r in newest.values():
            g, days = self._due_group(r[9], now)
            if not g:
                continue
            kind_cnt[r[8]] = kind_cnt.get(r[8], 0) + 1
            if want and r[8] != want:
                continue
            grp_cnt[g] = grp_cnt.get(g, 0) + 1
            items.append((g, days, r))
        order = {k: i for i, (k, _l) in enumerate(self.DUE_GROUPS)}
        items.sort(key=lambda x: (order[x[0]], -x[1] if x[0] == "late" else x[1]))
        labels = dict(self.DUE_GROUPS)
        cal = self.cal_map()
        out = []
        for g, days, r in items[:MAX_RESULTS]:
            d = row_dict(r[:8])
            when = datetime.fromtimestamp(r[9]).strftime("%d.%m.%Y")
            left = "bugün" if days == 0 else "yarın" if days == 1 else f"{days} gün kaldı" if days > 0 else f"{-days} gün geçti"
            d.update(hdr=labels[g], ddl={"kind": r[8], "label": DUE_KINDS.get(r[8], r[8]), "due": r[9], "est": bool(r[10]),
                                        "snip": r[11], "days": days, "cal": self.cal_state(cal.get((r[0], r[8])), r[9])},
                     note=f"{DUE_KINDS.get(r[8], r[8])}: {when} · {left}" + (" · tahmini" if r[10] else "")
                     + (" · ⏰ hatırlatma kurulu" if d["path"] in rem else ""))
            out.append(d)
        kinds = [[k, DUE_KINDS[k], kind_cnt[k]] for k in DUE_KINDS if kind_cnt.get(k)]
        return {"rows": self.attach_marks(out), "special": "dues", "summary": {
            "groups": [[k, l, grp_cnt.get(k, 0)] for k, l in self.DUE_GROUPS], "kinds": kinds, "dkind": want,
            "total": sum(kind_cnt.values()), "partial": bool(an.get("running"))}}

    # ---- fiyat hafizasi
    PRICE_VER = "1"
    PRICE_T = ("fatura", "teklif", "siparis", "irsaliye")

    @staticmethod
    def _price_db():
        con = sqlite3.connect(os.path.join(APP_DIR, "fiyat.db"), timeout=30)
        con.execute("CREATE TABLE IF NOT EXISTS doc(path TEXT PRIMARY KEY, mtime REAL, size INTEGER, ver TEXT, n INTEGER)")
        con.execute("CREATE TABLE IF NOT EXISTS item(path TEXT, name TEXT, q REAL, unit TEXT, price REAL, cur TEXT, total REAL, firm TEXT, t REAL)")
        con.execute("CREATE INDEX IF NOT EXISTS item_p ON item(path)")
        return con

    def price_refresh(self, max_age=300):
        """Yeni/degisen fatura, teklif ve siparislerdeki kalemleri arka planda okur."""
        st = self.__dict__.setdefault("_pr", {"running": False, "done": 0, "total": 0, "t": 0})
        if st["running"] or time.time() - st["t"] < max_age:
            return st
        st.update(running=True, done=0, total=0)

        def run():
            try:
                self._price_job(st)
            except Exception:
                import traceback
                traceback.print_exc()
            finally:
                self._pr_c = None
                st.update(running=False, t=time.time())
        threading.Thread(target=run, daemon=True).start()
        return st

    def _price_job(self, st):
        con = db_connect()
        try:
            alive = {r[0] for r in con.execute("SELECT path FROM files WHERE deleted=0 AND is_dir=0 AND ext IN "
                                               "('pdf','doc','docx','rtf','xlsx','xlsm','jpg','jpeg','png','tif','tiff') AND npath NOT LIKE '%\\appdata\\%'")}
        finally:
            con.close()
        cc, pc = cdb_connect(), self._price_db()
        w = None
        try:
            cand = {}
            for q, mt, sz, kind, dt in cc.execute(
                    "SELECT x.cpath, x.cmtime, x.csize, x.kind, m.dtype FROM content x LEFT JOIN docmeta m ON m.path = x.cpath "
                    "WHERE m.dtype IN ('fatura','teklif','siparis','irsaliye') OR (x.ntext LIKE '%fiyat%' AND "
                    "COALESCE(m.dtype,'') NOT IN ('defter','ekstre','beyanname','sozlesme','tutanak'))"):
                if q in alive and not os.path.basename(q).startswith("~$") and not re.search(r"\\(\$recycle\.bin|tests?|testler|ornek(ler)?)\\", norm(q)):
                    cand[q] = (mt, sz, kind, dt)
            have = {r[0]: r[1:] for r in pc.execute("SELECT path, mtime, size, ver FROM doc")}
            gone = [(q,) for q in have if q not in cand]
            pc.executemany("DELETE FROM doc WHERE path=?", gone)
            pc.executemany("DELETE FROM item WHERE path=?", gone)
            pc.commit()
            todo = [q for q, v in cand.items() if have.get(q) != (v[0], v[1], self.PRICE_VER)]
            st["total"] = len(todo)
            ocr_on = load_settings().get("ocr_on", True)
            sup = self._price_suppliers(cc)
            for q in todo:
                mt, sz, kind, dt = cand[q]
                ext = os.path.splitext(q)[1].lower()
                tx = (cc.execute("SELECT ctext FROM content WHERE cpath=?", (q,)).fetchone() or ("",))[0] or ""
                L = []
                try:
                    if ext in (".xlsx", ".xlsm"):
                        if sz < 3_000_000 and re.search(r"fiyat", norm(tx)):
                            L = price_table(read_table(q, 0, 20000)["rows"])
                    elif dt in self.PRICE_T or re.search(r"birim\s*fiyat", norm(tx)):
                        L = price_lines(tx) if kind != "ocr" else []
                        if not L and ocr_on and (dt in self.PRICE_T or kind == "ocr") and ext not in (".doc", ".docx", ".rtf") and sz < 40_000_000:
                            w = w or LayoutOcr()
                            t2 = layout_text(w.ocr(q))
                            L, b = price_rows(t2), price_lines(t2)
                            L = L if len(L) >= 0.6 * len(b) else b
                            tx = t2 or tx
                except Exception:  # bozuk dosya digerlerini durdurmasin
                    L = []
                firm, day = sup(q, tx), doc_date(q, tx, mt)
                rows, seen = [], set()
                for x in L:
                    nm, n_, u, pr, cur, tot = x[:6]
                    k = (round(n_, 3), round(pr, 3), round(tot))
                    if k in seen and len(x) == 6 or re.search(
                            r"hakedis|stopaj|teminat|iskonto|indirim|\bnolu\b|vergi|^(oram|orani|sonrasi|devami|giderleri|demiri|katkisiz|adet)$|santiyesi", norm(nm)):
                        continue
                    seen.add(k)
                    if re.search(r"\bC\s?\d\d", nm, re.I) and u in ("m", ""):
                        u = "m³"  # hazir beton: tarama "m3"un 3'unu kacirmis olabilir
                    if u == "ton":
                        n_, pr, u = n_ * 1000, pr / 1000, "kg"
                    rows.append((q, nm, n_, u, pr, cur, tot, (x[6] if len(x) > 6 and x[6] else firm), (x[7] if len(x) > 7 and x[7] else day)))
                pc.execute("DELETE FROM item WHERE path=?", (q,))
                pc.executemany("INSERT INTO item VALUES(?,?,?,?,?,?,?,?,?)", rows)
                pc.execute("INSERT OR REPLACE INTO doc VALUES(?,?,?,?,?)", (q, mt, sz, self.PRICE_VER, len(rows)))
                pc.commit()
                st["done"] += 1
        finally:
            if w:
                w.close()
            cc.close()
            pc.close()

    def _price_suppliers(self, cc):
        """Belgenin saticisi: once metinde + dosya adinda gecen unvan, sonra dosya adi, sonra metindeki ilk 'kucuk' unvan."""
        agg, ndocs = self._firm_index()
        top = max((a for a in agg.values() if a["own"]), key=lambda a: a["n"], default=None)
        own = {k for k, a in agg.items() if a is top or (a["n"] >= 20 and a["n"] >= 0.03 * ndocs)}
        grp = {k.split()[0] for k in own if len(k.split()[0]) >= 4}
        mine = {k.split()[0] for k, a in agg.items() if a is top and len(k.split()[0]) >= 4}
        F = {}
        for q, fk, fn in cc.execute("SELECT path, fkey, fname FROM docfirm"):
            if fk and fk not in own and fk.split()[0] not in grp and not _RADAR_NOFIRM.search(fk):
                F.setdefault(q, []).append((fk, fn))

        def f(q, tx):
            base = norm(os.path.basename(q))
            k = name_firm(q)
            d = " ".join(re.split(r"[-_]|\d|\b(?i:gider|gelir|ft|fatura\w*|teklif\w*|hakedi\w*|g[öo]rsel\w*)\b", os.path.splitext(os.path.basename(q))[0])[0].split())
            t = norm(re.sub(r"\s+", " ", tx or ""))
            if k and k.split()[0] not in mine and len(d) >= 5 and (re.search(r"[-_]\d", base) or (len(k.split()[0]) >= 4 and k.split()[0] in t)) and not re.search(
                    r"scan|xerox|export|ornek|goruntu|siparis|liste|alim|form|sablon", norm(d)):
                return d
            hit = next((fn for fk, fn in F.get(q, ()) if len(fk.split()[0]) >= 4 and re.search(r"\b" + re.escape(fk.split()[0]) + r"\b", base)), None)
            if hit:
                return " ".join(hit.split()[:4])
            c = [fn for fk, fn in F.get(q, ()) if len(fk.split()[0]) >= 4]
            return " ".join(c[0].split()[:4]) if len(c) == 1 and not _GENERIC_SCAN.search(base) else ""  # emin degilsek bos
        return f

    def _price_groups(self):
        """Ayni malzemenin alimlari bir arada. Olculer (12 mm, C35/45...) birebir, sozcukler buyuk olcude ayni olmali."""
        c = getattr(self, "_pr_c", None)
        if c and not (self._pr["running"] and time.time() - self._pr_ct > 4):  # okuma surerken liste dolsun
            return c
        con = self._radar_db()
        try:
            off = {r[0][6:] for r in con.execute("SELECT key FROM radar_off WHERE key LIKE 'fiyat|%'")}
        finally:
            con.close()
        pc = self._price_db()
        try:
            I = pc.execute("SELECT path, name, q, unit, price, cur, total, firm, t FROM item ORDER BY t DESC").fetchall()
        finally:
            pc.close()
        G, idx, seen, hid = [], {}, {}, {}
        for q, nm, n_, u, pr, cur, tot, firm, t in I:
            if q.lower() in off:
                hid[q] = hid.get(q, 0) + 1
                continue
            nums, words = price_key(nm)
            if not words and not nums:
                continue
            dup = (round(n_, 2), round(pr, 3), round(tot))
            if any(abs(t - x) < 10 * 86400 for x in seen.get(dup, ())):  # ayni belgenin kopyasi / siparisi + faturasi
                continue
            seen.setdefault(dup, []).append(t)
            key = (nums, cur)
            # birimi okunamamis satir, fiyati yakinsa birimi bilinen gruba katilir
            g = next((g for g in idx.get(key, ()) if len(g["w"] & words) >= (0.6 if nums else 0.75) * len(g["w"] | words) and
                      (g["unit"] == u or (not (g["unit"] and u) and 0.5 < pr / g["buys"][0]["price"] < 2))), None)
            if g and not g["unit"]:
                g["unit"] = u
            if not g:
                g = {"name": nm, "w": words, "unit": u, "cur": cur, "buys": []}
                idx.setdefault(key, []).append(g)
                G.append(g)
            g["buys"].append({"path": q, "name": nm, "q": n_, "price": pr, "total": tot, "firm": firm, "t": t})
        now = time.time()
        for i, g in enumerate(G):
            B = g["buys"]
            g["id"] = hashlib.md5("|".join([g["name"], g["unit"], g["cur"]]).encode()).hexdigest()[:12]
            # ayni belgede ayni ad altinda farkli fiyat: olcusu okunamamis farkli urunler olabilir, kiyaslama
            per = {}
            for b in B:
                per.setdefault((int(b["t"] // 86400), norm(b["firm"])[:6]), []).append(b["price"])
            g["mixed"] = any(max(v) > 1.02 * min(v) for v in per.values())
            last = B[0]
            old = [b for b in B[1:] if last["t"] - b["t"] > 86400]  # son FARKLI fiyat; hep ayniysa degisim 0
            prev = next((b for b in old if abs(last["price"] / b["price"] - 1) >= 0.01), old[0] if old else None)
            g["prev"] = prev["t"] if prev else None
            g["pct"] = round((last["price"] / prev["price"] - 1) * 100, 1) if prev and not g["mixed"] and 1 / 4 < last["price"] / prev["price"] < 4 else None
            g["new"] = now - last["t"] < 60 * 86400
        self._pr_c, self._pr_ct = (G, hid), time.time()
        return self._pr_c

    def prices(self, p):
        st = self.price_refresh()
        G, hid = self._price_groups()
        toks = [w for w in norm(p.get("q") or "").split() if w]
        cmp_ = [g for g in G if len({int(b["t"] // 86400) for b in g["buys"]}) > 1 and not g["mixed"]]
        up = [g for g in G if (g["pct"] or 0) >= 3]
        dn = [g for g in G if (g["pct"] or 0) <= -3]
        f = p.get("f")
        L = up if f == "up" else dn if f == "down" else cmp_ if f == "cmp" else G
        if toks:
            L = [g for g in L if all(any(w in norm(("hazır beton " if _PCONC.match(b["name"]) else "") + b["name"] + " " + b["firm"]) for b in g["buys"]) or w in " ".join(price_key(g["name"])[0]) for w in toks)]
        L = sorted(L, key=lambda g: (-abs(g["pct"] or 0) if f in ("up", "down") else 0, -(len(g["buys"]) > 1), -g["buys"][0]["t"]))
        out = [{k: g[k] for k in ("id", "name", "unit", "cur", "pct", "prev", "mixed", "buys")} for g in L[:1500]]
        return {"items": out, "n": len(L), "all": len(G), "cmp": len(cmp_), "up": len(up), "down": len(dn),
                "docs": len({b["path"] for g in G for b in g["buys"]}), "hidden": [{"path": q, "n": n} for q, n in hid.items()],
                "state": {k: st[k] for k in ("running", "done", "total")}}

    def prices_off(self, p):
        q = p.get("path") or ""
        if not q:
            return {"error": "Belge bulunamadı"}
        r = self.radar_off({"key": "fiyat|" + q.lower(), "undo": p.get("undo")})
        self._pr_c = None
        return r

    # ---- toplanti cantasi
    def _meet_load(self):
        if getattr(self, "_meet", None) is None:
            try:
                with open(os.path.join(APP_DIR, "toplantilar.json"), encoding="utf-8") as f:
                    self._meet = json.load(f)
            except (OSError, ValueError):
                self._meet = {}
        return self._meet

    def meet_refresh(self, max_age=600):
        """Takvimi arka planda okur (yalniz klasik Outlook zaten aciksa)."""
        if getattr(self, "_meet_run", False) or time.time() - max(self._meet_load().get("t", 0), getattr(self, "_meet_try", 0)) < max_age:
            return
        self._meet_run, self._meet_try = True, time.time()

        def run():
            try:
                r = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", write_script("toplantilar.ps1", _MEET_PS)],
                                   capture_output=True, timeout=120, creationflags=NO_WINDOW)
                L = []
                for ln in r.stdout.decode("utf-8", "replace").splitlines():
                    try:
                        L.append(json.loads(ln))
                    except ValueError:
                        pass
                self._meet_msg = "closed" if any("closed" in x for x in L) else next((x["err"] for x in L if "err" in x), "")
                if any("done" in x for x in L):
                    d = {"t": time.time(), "me": next((x["me"] for x in L if "me" in x), ""), "rows": [x for x in L if "s" in x]}
                    tmp = os.path.join(APP_DIR, "toplantilar.tmp")
                    with open(tmp, "w", encoding="utf-8") as f:
                        json.dump(d, f, ensure_ascii=False)
                    os.replace(tmp, os.path.join(APP_DIR, "toplantilar.json"))
                    self._meet, self._bags_c = d, None
            except (OSError, subprocess.SubprocessError) as ex:
                self._meet_msg = str(ex)
            finally:
                self._meet_run = False
        threading.Thread(target=run, daemon=True).start()

    def _meet_plan(self, now):
        """Onumuzdeki 14 gunun toplantilari + duzenli tekrarlanan ama daveti henuz gelmemis olanlar (tahmini)."""
        d = self._meet_load()
        me = person(d.get("me"))
        P = lambda x: datetime.strptime(x, "%Y-%m-%d %H:%M").timestamp()
        ev = []
        for x in d.get("rows") or []:
            try:
                ev.append({"s": re.sub(r"\s+", " ", x["s"]).strip() or "(konusuz)", "k": meet_key(x["s"]), "t": P(x["t"]), "e": P(x["e"]), "ad": bool(x.get("ad")),
                           "who": (people(x.get("req")) | people(x.get("org"))) - {me}, "names": [y.strip() for y in (x.get("req") or "").split(";") if y.strip() and person(y) != me],
                           "org": x.get("org") or "", "loc": x.get("loc") or "", "body": x.get("body") or ""})
            except (KeyError, ValueError, TypeError):
                continue
        ev.sort(key=lambda x: x["t"])
        up = [x for x in ev if x["e"] > now and x["t"] < now + 14 * 86400]
        ser = {}
        for x in ev:
            if x["who"] and x["t"] <= now and not x["ad"] and x["k"]:
                ser.setdefault(x["k"], []).append(x)
        for k, L in ser.items():
            last = L[-1]
            slot = lambda x: (datetime.fromtimestamp(x["t"]).weekday(), datetime.fromtimestamp(x["t"]).strftime("%H:%M"))
            if len(L) < 3 or now - last["t"] > 21 * 86400 or any(x["k"] == k for x in up) or sum(slot(x) == slot(last) for x in L[-4:]) < 3:
                continue
            n = datetime.fromtimestamp(last["t"])
            while n.timestamp() <= now:
                n += timedelta(days=7)
            up.append(dict(last, t=n.timestamp(), e=n.timestamp() + last["e"] - last["t"], guess=True, body="",
                           seen=sum(slot(x) == slot(last) for x in L)))
        return ev, sorted(up, key=lambda x: x["t"]), me

    def _bags(self, now=None):
        """[{toplanti, files: [(yol, neden)], todo: [...], minutes: yol}]"""
        import difflib
        now = now or time.time()
        ev, up, me = self._meet_plan(now)
        if not up:
            return []
        day = 86400
        d8 = lambda t: datetime.fromtimestamp(t).strftime("%d.%m")
        _mail_db().close()
        con = self._radar_db()
        try:
            off = {r[0] for r in con.execute("SELECT key FROM radar_off")}
            mails = [(q, person(snd), people(rcp), t, int(og), snd, rcp) for q, snd, rcp, t, og in con.execute(
                "SELECT path, sender, recipients, received, COALESCE(outgoing, 0) FROM mailatt WHERE received > ?", (now - 200 * day,))]
            md = norm(mail_dir()) + "\\"
            local = {}
            for q, mt, np_ in con.execute(
                    "SELECT path, mtime, npath FROM files WHERE is_dir=0 AND deleted=0 AND sys=0 AND ext IN (%s) AND npath NOT LIKE "
                    "'%%\\appdata\\%%' AND name NOT LIKE '~$%%'" % ",".join("?" * len(RADAR_EXT)), RADAR_EXT):
                if not (np_ or "").startswith(md):
                    k = radar_name(q)
                    if k not in local or (mt or 0) > local[k][0]:
                        local[k] = (mt or 0, q)
        finally:
            con.close()
        words = {k: set(re.findall(r"[a-z]{3,}", k)) for k in local}
        df = {}
        for w in words.values():
            for x in w:
                df[x] = df.get(x, 0) + 1
        cc = cdb_connect()
        cache = {}

        def text(q):
            if q not in cache:
                r = cc.execute("SELECT ctext FROM content WHERE cpath=?", (q,)).fetchone()
                cache[q] = (r[0] or "") if r else ""
            return cache[q]
        dt = dict(cc.execute("SELECT path, dtype FROM docmeta WHERE dtype='tutanak'"))
        first = (me.split() or [""])[0]
        out = []
        try:
            for m in up:
                with_ = lambda x: (x[1] in m["who"]) if not x[4] else bool(x[2] & m["who"])
                prev = [x for x in ev if m["who"] and x["k"] == m["k"] and x["t"] < m["t"] and x["t"] <= now]
                p0 = prev[-1]["t"] if prev else None
                t0 = p0 if p0 else min(now, m["t"]) - 14 * day
                mine = sorted((x for x in mails if x[3] < min(now, m["t"]) and with_(x)), key=lambda x: -x[3]) if m["who"] else []
                files, used = [], set()

                def add(q, why, fresh=True):
                    k = radar_name(q)
                    if k in used or len(files) >= 14:
                        return
                    used.add(k)
                    if fresh and k in local and local[k][0] > (os.path.getmtime(q) if os.path.exists(q) else 0) + 60:
                        q, why = local[k][1], why + " · sizdeki güncel hali"
                    files.append((q, why))
                # tutanaklar: katilimcilardan gelen/giden, icinde toplanti kararlari olan belgeler
                mins = []
                tok = [w for w in re.findall(r"[a-z]{3,}", m["k"]) if w not in _MEET_STOP]

                def belongs(x):
                    """Tutanak bu toplantinin mi? Gonderilmeden onceki son ortak toplanti ayni konuluysa ya da konusu metinde geciyorsa."""
                    ppl = ({x[1]} if not x[4] else x[2])
                    last = next((y for y in reversed(ev) if y["t"] < x[3] and y["t"] > x[3] - 10 * day and y["who"] & ppl), None)
                    if last:
                        # ayni konu ya da (baslik o gun farkli yazilmis) buyuk olcude ayni ekip
                        return last["k"] == m["k"] or len(last["who"] & m["who"]) >= max(2, 0.6 * min(len(last["who"]), len(m["who"])))
                    n = norm(os.path.basename(x[0]) + " " + text(x[0])[:3000])
                    return bool(tok) and all(w[:6] in n for w in tok)

                def is_min(x):
                    return x[0] in dt or ("toplanti" in norm(text(x[0])[:1500]) and len(promises(text(x[0]))) >= 2)
                for x in mine:
                    if len(mins) < 5 and x[3] > now - 120 * day and is_min(x) and belongs(x) and promises(text(x[0])) \
                            and radar_name(x[0]) not in {radar_name(y[0]) for y in mins}:
                        mins.append(x)
                todo = []
                if mins and mins[0][3] > now - 45 * day:
                    add(mins[0][0], f"son tutanak · {d8(mins[0][3])}", fresh=False)
                    old = [[n for _q, n in promises(text(y[0]))] for y in mins[1:]]
                    for q, n in promises(text(mins[0][0])):
                        key = "karar|" + hashlib.md5(n.encode()).hexdigest()
                        run = 1
                        for L in old:  # ust uste kac tutanakta duruyor
                            if n in L or any(abs(len(z) - len(n)) < 40 and difflib.SequenceMatcher(None, z, n).quick_ratio() > .93
                                             and difflib.SequenceMatcher(None, z, n).ratio() > .88 for z in L):
                                run += 1
                            else:
                                break
                        md_ = datetime.fromtimestamp(m["t"])
                        this = any(f" {w} " in f" {n} " for w in (f"{md_.day} {norm(self.TR_MONTHS[md_.month - 1])}", md_.strftime("%d %m %Y")))
                        todo.append({"text": q, "key": key, "done": key in off, "me": len(first) >= 3 and first in n.split(), "run": run, "this": this})
                    todo.sort(key=lambda x: (x["done"], not x["this"], not x["me"], -x["run"]))
                for x in mine:
                    if x[3] >= t0 and (not is_min(x) or belongs(x)):
                        w = f"siz → {(x[6] or '').split(';')[0].strip()}" if x[4] else (x[5] or "")
                        add(x[0], (f"geçen toplantının ardından · {w}, {d8(x[3])}" if p0 and x[3] < p0 + 3 * day else
                                   f"geçen toplantıdan beri · {w}, {d8(x[3])}" if p0 else f"katılımcıyla paylaşıldı · {w}, {d8(x[3])}"))
                hits = []
                for k, w in words.items():
                    h = [x for x in tok if x in w or (len(x) >= 5 and any(y.startswith(x[:5]) for y in w))]
                    if len(h) >= 2 or (len(h) == 1 and len(tok) == 1 and df.get(h[0], 99) <= 12):
                        if now - local[k][0] < 270 * day:
                            hits.append((len(h), local[k][0], k, h))
                one = all(x[0] < 2 for x in hits)  # tek ve genel bir kelime ("erp"): yalniz canta bossa, az sayida
                for _n, _t, k, h in sorted(hits, reverse=True)[:(0 if len(files) >= 3 else 3) if one else 5]:
                    add(local[k][1], "konuyla ilgili · adında “" + " ".join(h[:3]) + "”")
                if m["who"] or files:
                    out.append(dict(m, files=files, todo=todo[:12], minutes=mins[0][0] if todo else None, prev=p0))
        finally:
            cc.close()
        return out

    def _bags_get(self):
        c = getattr(self, "_bags_c", None)
        if not c or time.time() - c[0] > 180:
            c = self._bags_c = (time.time(), self._bags())
        return c[1]

    def bag_count(self):
        """Rozet: 24 saat icindeki toplanti sayisi. Ozellik hic acilmadiysa takvime bakilmaz."""
        d = self._meet_load()
        if not d.get("t"):
            return 0
        self.meet_refresh(1800)
        now = time.time()
        c = getattr(self, "_bagn", None)
        if not c or now - c[0] > 60:
            c = self._bagn = (now, sum(1 for x in self._meet_plan(now)[1] if x["who"] and x["t"] - now < 86400))
        return c[1]

    def meetings(self, p):
        self.meet_refresh()
        d = self._meet_load()
        st = {"read": d.get("t", 0), "running": bool(getattr(self, "_meet_run", False)), "msg": getattr(self, "_meet_msg", "")}
        if not d.get("t"):
            if st["running"]:
                return {"rows": [], "special": "meet", "busy": True, "done": 0, "total": 0, "busy_text": "Outlook takviminiz okunuyor"}
            return {"rows": [], "special": "meet", "summary": {"state": st, "meets": []}}
        B = self._bags_get()
        need = list({q for b in B for q, _w in b["files"]})
        rd = {}
        con = db_connect()
        try:
            for i in range(0, len(need), 400):
                ch = need[i:i + 400]
                for r in con.execute("SELECT path,name,ext,is_dir,size,mtime,orig,deleted FROM files WHERE deleted=0 AND path IN (%s)"
                                     % ",".join("?" * len(ch)), ch):
                    rd[r[0]] = row_dict(r)
        finally:
            con.close()
        GUN = ["Pazartesi", "Salı", "Çarşamba", "Perşembe", "Cuma", "Cumartesi", "Pazar"]
        rows, meets = [], []
        now = time.time()
        for b in B:
            t = datetime.fromtimestamp(b["t"])
            dd = (t.date() - datetime.now().date()).days
            when = ("Bugün" if dd == 0 else "Yarın" if dd == 1 else f"{GUN[t.weekday()]} {t:%d.%m}") + ("" if b["ad"] else f" {t:%H:%M}")
            key = f"{b['k']}|{b['t']:.0f}"
            fs = [(q, w) for q, w in b["files"] if q in rd]
            meets.append({"key": key, "fs": fs, "s": b["s"], "when": when, "now": b["t"] <= now, "loc": b["loc"], "names": b["names"][:12], "n_names": len(b["names"]),
                          "org": b["org"], "guess": bool(b.get("guess")), "seen": b.get("seen", 0), "n": len(fs), "todo": b["todo"],
                          "minutes": rd.get(b["minutes"]), "body": re.sub(r"\n{3,}", "\n\n", (b["body"] or "").replace("\r", "")).strip()[:900]})
        sel = next((x for x in meets if x["key"] == p.get("mt")), meets[0] if meets else None)
        for q, w in (sel["fs"] if sel else []):
            h, _s, w = w.partition(" · ")
            rows.append(dict(rd[q], hdr=h[:1].upper() + h[1:], note=w))
        for x in meets:
            del x["fs"]
        return {"rows": self.attach_marks(rows), "special": "meet", "summary": {"state": st, "meets": meets, "sel": sel["key"] if sel else None}}

    # ---- erken uyari
    def _radar_db(self):
        con = db_connect()
        con.execute("CREATE TABLE IF NOT EXISTS radar_off(key TEXT PRIMARY KEY, t REAL)")
        return con

    def _radar_compute(self):
        """[{type, key, path, note, text, other, evid}] - hicbir dosya degistirilmez, yalnizca dizine bakilir."""
        now, day = time.time(), 86400
        d8 = lambda t: datetime.fromtimestamp(t).strftime("%d.%m.%Y")
        _mail_db().close()
        con = self._radar_db()
        try:
            off = {r[0] for r in con.execute("SELECT key FROM radar_off")}
            mails = con.execute("SELECT path, sender, recipients, subject, received, COALESCE(outgoing, 0) FROM mailatt").fetchall()
            md = norm(mail_dir()) + "\\"
            local = {}
            for q, mt, sz, np_ in con.execute(
                    "SELECT path, mtime, size, npath FROM files WHERE is_dir=0 AND deleted=0 AND sys=0 AND ext IN (%s) "
                    "AND npath NOT LIKE '%%\\appdata\\%%' AND name NOT LIKE '~$%%'" % ",".join("?" * len(RADAR_EXT)), RADAR_EXT):
                if not (np_ or "").startswith(md):
                    local.setdefault(radar_name(q), []).append((mt or 0, q, sz or 0))
        finally:
            con.close()
        cc = cdb_connect()
        tcache = {}

        def text(q):
            if q not in tcache:
                r = cc.execute("SELECT ntext FROM content WHERE cpath=?", (q,)).fetchone()
                tcache[q] = re.sub(r"\s+", " ", r[0] or "").strip() if r else ""
            return tcache[q]

        def differs(a, b):
            """Yazisi gercekten farkli mi? (Excel'i acip kaydetmek baytlari degistirir ama yaziyi degistirmez.)"""
            ta, tb = text(a), text(b)
            if ta and tb:
                return ta != tb
            try:
                if os.path.getsize(a) != os.path.getsize(b):
                    return True
                with open(a, "rb") as fa, open(b, "rb") as fb:
                    return hashlib.md5(fa.read()).digest() != hashlib.md5(fb.read()).digest()
            except OSError:
                return False
        out, used = [], set()
        try:
            last = {}
            for q, snd, rcp, subj, t, og in mails:
                k = (radar_name(q), int(og))
                if t and (k not in last or t > last[k][4]):
                    last[k] = (q, snd, rcp, subj, t)
            who = lambda v: (lambda L: (L[0] if L else "?") + (f" +{len(L) - 1} kişi" if len(L) > 1 else ""))(
                [x.strip() for x in (v or "").split(";") if x.strip()])
            for (k, og), (q, snd, rcp, subj, t) in last.items():
                if k not in local or not os.path.isfile(q):
                    continue
                mt, lp, _sz = max(local[k])
                if og and mt > t + 60 and now - mt < 180 * day and differs(q, lp):
                    # sonradan ayni adla yenisi SIZE gelip onu kaydettiyseniz degisiklik sizin degil
                    g = last.get((k, 0))
                    if g and g[4] > t and not differs(g[0], lp):
                        continue
                    out.append({"type": "sent", "key": f"sent|{k}|{int(mt)}", "path": lp, "other": q, "t": mt,
                                "note": f"{who(rcp)} · {d8(t)} gönderildi, {d8(mt)} değişti",
                                "text": f"Bu dosyayı {d8(t)} tarihinde “{who(rcp)}” alıcısına gönderdiniz, {d8(mt)} tarihinde içeriği değişti. "
                                        "Yenisini ayrıca göndermediyseniz karşı taraf eski sürümle çalışıyor."})
                    used.add(k)
                elif not og and mt < t - 60 and now - t < 120 * day and differs(q, lp):
                    o = last.get((k, 1))
                    if o and o[4] > t:
                        continue  # sonra siz de gondermissiniz: haberdarsiniz
                    out.append({"type": "got", "key": f"got|{k}|{int(t)}", "path": lp, "other": q, "t": t,
                                "note": f"{snd or '?'} · {d8(t)} yenisi geldi, sizdeki " + ("aynı gün daha eski" if d8(t) == d8(mt) else f"{d8(mt)} tarihli"),
                                "text": f"“{snd or '?'}” {d8(t)} tarihinde bu dosyanın içeriği farklı bir sürümünü gönderdi. "
                                        f"Bilgisayarınızdaki kopya {d8(mt)} tarihli; eskisiyle çalışıyor olabilirsiniz."})
                    used.add(k)
            for k, L in local.items():
                if k in used or not 2 <= len(L) <= 6 or not k.endswith((".docx", ".xlsx", ".xlsm", ".doc", ".xls", ".pptx")):
                    continue
                L = sorted(L, reverse=True)
                (m1, p1), (m2, p2) = L[0][:2], L[1][:2]
                if now - m2 < 90 * day and os.path.dirname(p1) != os.path.dirname(p2) and differs(p1, p2):
                    out.append({"type": "fork", "key": f"fork|{k}|{int(m1)}|{int(m2)}", "path": p1, "other": p2, "t": m1,
                                "note": f"{d8(m1)} ve {d8(m2)} · diğer kopya: {os.path.basename(os.path.dirname(p2))}",
                                "text": "Bu adla iki ayrı yerde iki farklı dosya var ve ikisi de yakın zamanda değişmiş. "
                                        "Çalışmanız ikiye bölünmüş olabilir; hangisinin geçerli olduğuna karar verin."})
            out += self._radar_iban(cc, off, d8)
        finally:
            cc.close()
        order = {k: i for i, k in enumerate(("iban", "sent", "got", "fork"))}
        return sorted((x for x in out if x["key"] not in off), key=lambda x: (order[x["type"]], -x["t"]))

    def _radar_iban(self, cc, off, d8):
        """Bir firmanin yeni belgesindeki IBAN'larin hicbiri eski belgelerinde yoksa uyar."""
        agg, ndocs = self._firm_index()
        # cok sayida belgede gecen unvan satici degildir: alici (kendi sirketiniz, grup sirketleri) ya da e-fatura yazilimi
        # (az belgeli bir arsivde sik gecen tedarikci "bizim" sanilmasin: "own" isaretlilerden yalniz en sik gecen)
        top = max((a for a in agg.values() if a["own"]), key=lambda a: a["n"], default=None)
        own = {k for k, a in agg.items() if a is top or (a["n"] >= 20 and a["n"] >= 0.03 * ndocs)}
        grp = {k.split()[0] for k in own if len(k.split()[0]) >= 4} | {x[4:] for x in off if x.startswith("own|")}
        mine = lambda k: k in own or k.split()[0] in grp
        per = {}
        con = db_connect()
        try:
            alive = dict(con.execute("SELECT path, mtime FROM files WHERE deleted=0 AND sys=0 AND is_dir=0 AND ext IN (%s)"
                                     % ",".join("?" * len(RADAR_EXT)), RADAR_EXT))
        finally:
            con.close()
        dkeys = {}
        for q, fk, fn in cc.execute("SELECT path, fkey, fname FROM docfirm"):
            dkeys.setdefault(q, []).append((fk, fn))
        for q, tx in cc.execute("SELECT m.path, x.ctext FROM docmeta m JOIN content x ON x.cpath = m.path "
                                "WHERE m.dtype IN ('fatura', 'teklif', 'siparis', 'sozlesme') AND m.kv LIKE '%\"iban\"%'").fetchall():
            if q not in alive:
                continue
            tx = re.sub(r"\s+", " ", tx or "")
            fk = name_firm(q)
            disp = " ".join(re.split(r"[-_]|\d", os.path.splitext(os.path.basename(q))[0])[0].split()) if fk else ""
            if not fk or mine(fk):  # dosya adi soylemiyorsa metindeki ilk "kucuk" unvan
                pos = sorted((tx.find(fn) if fn in tx else 10 ** 9, k_, fn) for k_, fn in dkeys.get(q, [])
                             if not mine(k_) and not _RADAR_NOFIRM.search(k_))
                if not pos:
                    continue
                fk, disp = pos[0][1], pos[0][2]
            ib = {y for y in (re.sub(r"\s", "", x.group()).upper() for x in _IBAN_RE.finditer(tx)) if iban_ok(y)}
            if ib and not _RADAR_NOFIRM.search(fk):
                per.setdefault(fk, []).append((alive[q] or 0, q, ib, disp or fk))
        out = []
        for fk, L in per.items():
            L.sort(key=lambda x: x[0])
            seen, prev = set(L[0][2]), L[0]
            for x in L[1:]:
                if not x[2] & seen and time.time() - x[0] < 180 * 86400:
                    new, old = sorted(x[2])[0], sorted(prev[2])[0]
                    out.append({"type": "iban", "key": f"iban|{fk}|{new}", "path": x[1], "other": prev[1], "t": x[0], "firm": fk,
                                "note": f"{x[3]} · {iban_text(old)} → {iban_text(new)}",
                                "text": f"“{x[3]}” firmasının {d8(x[0])} tarihli bu belgesindeki IBAN, önceki belgelerinde hiç geçmiyor. "
                                        f"Önceki ({d8(prev[0])}): {iban_text(old)}. Yeni: {iban_text(new)}. Ödeme yapmadan önce firmayı "
                                        "bildiğiniz telefon numarasından arayıp doğrulayın; bu belgedeki numarayı kullanmayın."})
                seen |= x[2]
                prev = x
        return list({x["key"]: x for x in out}.values())

    def _radar_get(self, max_age=120):
        c = getattr(self, "_rad", None)
        if not c or time.time() - c[0] > max_age:
            c = self._rad = (time.time(), self._radar_compute())
        return c[1]

    def radar_count(self):
        """Kenar cubugu rozeti: 10 dakikada bir arka planda hesaplanir."""
        c = getattr(self, "_rad", None)
        if (not c or time.time() - c[0] > 600) and not getattr(self, "_rad_run", False) and self.total and not self.scan.get("running"):
            self._rad_run = True

            def run():
                try:
                    self._radar_get(0)
                except Exception:
                    import traceback
                    traceback.print_exc()
                    self._rad = self._rad if getattr(self, "_rad", None) else (time.time(), [])
                finally:
                    self._rad_run = False
            threading.Thread(target=run, daemon=True).start()
        return len(c[1]) if c else 0

    def radar(self, p):
        al = self._radar_get()
        want = p.get("rkind")
        cnt = {}
        for x in al:
            cnt[x["type"]] = cnt.get(x["type"], 0) + 1
        need = {q for x in al for q in (x["path"], x["other"])}
        con = db_connect()
        rd = {}
        try:
            nl_ = list(need)
            for i in range(0, len(nl_), 400):
                ch = nl_[i:i + 400]
                for r in con.execute("SELECT path,name,ext,is_dir,size,mtime,orig,deleted FROM files WHERE deleted=0 AND path IN (%s)"
                                     % ",".join("?" * len(ch)), ch):
                    rd[r[0]] = row_dict(r)
        finally:
            con.close()
        out = []
        for x in al:
            if (want and x["type"] != want) or x["path"] not in rd:
                continue
            out.append(dict(rd[x["path"]], hdr=RADAR_HDR[x["type"]], note=x["note"],
                            radar={"type": x["type"], "key": x["key"], "text": x["text"], "firm": x.get("firm"), "other": rd.get(x["other"])}))
        return {"rows": self.attach_marks(out), "special": "radar", "summary": {
            "kinds": [[k, RADAR_HDR[k], cnt[k]] for k in ("iban", "sent", "got", "fork") if cnt.get(k)], "total": len(al), "rkind": want}}

    def radar_off(self, p):
        """Uyariyi kapat (undo ile geri acilir) ya da firmayi 'benim sirketim' diye isaretle."""
        key = ("own|" + p["own"].split()[0]) if p.get("own") else (p.get("key") or "")
        if not key:
            return {"error": "Uyarı bulunamadı"}
        con = self._radar_db()
        try:
            if p.get("undo"):
                con.execute("DELETE FROM radar_off WHERE key=?", (key,))
            else:
                con.execute("INSERT OR REPLACE INTO radar_off VALUES(?,?)", (key, time.time()))
            con.commit()
        finally:
            con.close()
        self._rad = self._bags_c = None
        return {"ok": True}

    # ---- vadeleri Outlook takvimine ekleme
    @staticmethod
    def cal_map(paths=None):
        """{(yol, tur): (belgedeki tarih, takvime yazilan gun)}"""
        try:
            con = cal_db()
            try:
                rows = con.execute("SELECT path, kind, due, day, tm, title FROM calev").fetchall()
            finally:
                con.close()
        except sqlite3.Error:
            return {}
        return {(r[0], r[1]): (r[2], r[3], r[4] or "", r[5] or "") for r in rows if not paths or r[0] in paths}

    @staticmethod
    def cal_state(entry, due):
        if not entry:
            return None
        return {"day": entry[1], "tm": entry[2], "title": entry[3],
                "changed": due is not None and abs((entry[0] or 0) - (due or 0)) > 43200}

    def cal_info(self, p):
        """Secilen dosya/klasorler icin: belgede bulunan son tarihler + serbest kayit; her birinin takvim durumu."""
        paths = [x for x in (p.get("paths") or []) if x][:200]
        cal = self.cal_map(set(paths))
        dues = {}
        try:
            cc = cdb_connect()
            try:
                cc.execute(self.DUE_DDL.format(s=""))
                for i in range(0, len(paths), 400):
                    ch = paths[i:i + 400]
                    for r in cc.execute("SELECT path, kind, due, est, snip FROM docdue WHERE path IN (%s) ORDER BY due"
                                        % ",".join("?" * len(ch)), ch):
                        if not r[0].lower().endswith((".md", ".log")):
                            dues.setdefault(r[0], []).append(r[1:])
            finally:
                cc.close()
        except sqlite3.Error:
            pass
        today = datetime.now().date()
        return {"info": {q: {"any": self.cal_state(cal.get((q, CAL_ANY)), None), "dues": [
            {"kind": k, "label": DUE_KINDS.get(k, k), "due": du, "est": bool(es), "snip": sn,
             "days": (datetime.fromtimestamp(du).date() - today).days, "cal": self.cal_state(cal.get((q, k)), du)}
            for k, du, es, sn in dues.get(q, [])]} for q in paths}}

    @staticmethod
    def _cal_items(p):
        out = []
        for i, x in enumerate((p.get("items") or [])[:200]):
            path, kind, day = x.get("path") or "", x.get("kind"), str(x.get("date") or "")
            if (kind not in DUE_KINDS and kind != CAL_ANY) or not path:
                continue
            try:
                datetime.strptime(day, "%Y-%m-%d")
            except ValueError:
                raise ValueError(f"Tarih anlaşılamadı: {os.path.basename(path)}")
            tm = str(x.get("time") or "")[:5]
            if tm and not re.fullmatch(r"([01]\d|2[0-3]):[0-5]\d", tm):
                raise ValueError(f"Saat anlaşılamadı: {os.path.basename(path)}")
            est = bool(x.get("est"))
            name = os.path.basename(path.rstrip("\\")) or path
            title = re.sub(r"\s+", " ", str(x.get("title") or "")).strip()[:200]
            body = [] if kind == CAL_ANY else [f"{DUE_KINDS[kind]}" + (
                " (tahmini: belgedeki süreden hesaplandı, belgeyle karşılaştırın)" if est else "")]
            body += [("Klasör: " if os.path.isdir(path) else "Dosya: ") + name, f"Yeri: {os.path.dirname(path.rstrip(chr(92)))}"]
            subj = (title or name) if kind == CAL_ANY else (
                f"{DUE_KINDS[kind]}: {os.path.splitext(name)[0]}" + (" (tahmini)" if est else ""))
            if x.get("snip"):
                body.append(f"Belgede geçen: “{x['snip']}”")
            body.append("Neredeydi ile eklendi.")
            out.append({"i": i, "op": "add", "path": path, "kind": kind, "due": float(x.get("due") or 0), "date": day, "time": tm,
                        "subj": subj, "title": title if kind == CAL_ANY else "",
                        "body": "\r\n".join(body), "priv": bool(p.get("private", True)), "rem": cal_reminder(day, tm)})
        return out

    @staticmethod
    def _cal_ps(items):
        fd, lst = tempfile.mkstemp(suffix=".jsonl", dir=APP_DIR)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                f.write("\n".join(json.dumps(x, ensure_ascii=False) for x in items))
            r = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File",
                                write_script("takvim.ps1", _CAL_PS), lst], capture_output=True, timeout=180, creationflags=NO_WINDOW)
        finally:
            try:
                os.remove(lst)
            except OSError:
                pass
        res = []
        for ln in r.stdout.decode("utf-8", "replace").splitlines():
            try:
                res.append(json.loads(ln))
            except ValueError:
                pass
        return res

    def cal_apply(self, p, remove=False):
        """Secilen son tarihleri takvime ekler / gunceller ya da (yalnizca Neredeydi'nin ekledigini) kaldirir."""
        con = cal_db()
        try:
            eids = {(r[0], r[1]): r[2] for r in con.execute("SELECT path, kind, eid FROM calev")}
        finally:
            con.close()
        if remove:
            items = [{"i": i, "op": "del", "path": x.get("path"), "kind": x.get("kind")} for i, x in enumerate(p.get("items") or [])
                     if (x.get("path"), x.get("kind")) in eids]
        else:
            try:
                items = self._cal_items(p)
            except ValueError as ex:
                return {"error": str(ex)}
        if not items:
            return {"error": "Takvim için uygun kayıt yok."}
        for x in items:
            x["eid"] = eids.get((x["path"], x["kind"])) or ""
        try:
            res = self._cal_ps(items)
        except (OSError, subprocess.SubprocessError) as ex:
            return {"error": f"Outlook takvimine ulaşılamadı: {ex}"}
        if any(r.get("closed") for r in res):
            return {"closed": True}
        fatal = [r["err"] for r in res if r.get("err") and "i" not in r]
        if fatal or not res:
            return {"error": "Outlook takvimine ulaşılamadı" + (f": {fatal[0]}" if fatal else ".")}
        by = {x["i"]: x for x in items}
        out = {"ok": True, "added": 0, "updated": 0, "removed": 0, "errors": []}
        con = db_connect()
        try:
            for r in res:
                x = by.get(r.get("i"))
                if not x:
                    continue
                if r.get("err"):
                    out["errors"].append(f"{os.path.basename(x['path'])}: {r['err']}")
                elif remove:
                    con.execute("DELETE FROM calev WHERE path=? AND kind=?", (x["path"], x["kind"]))
                    out["removed"] += 1
                else:
                    con.execute("INSERT OR REPLACE INTO calev(path, kind, due, day, eid, t, tm, title) VALUES(?,?,?,?,?,?,?,?)",
                                (x["path"], x["kind"], x["due"], x["date"], r.get("eid", ""), time.time(), x["time"], x["title"]))
                    want = f"{x['date']} {x['time'] or '00:00'}"
                    if r.get("st") and (r["st"] != want or bool(r.get("ad")) == bool(x["time"])):  # Outlook'un yazdigini geri oku
                        out["errors"].append(f"{os.path.basename(x['path'])}: takvimde {r['st']} görünüyor, {want} olmalıydı")
                    out["updated" if r.get("upd") else "added"] += 1
            con.commit()
        finally:
            con.close()
        return out

    def cal_ics(self, p):
        """Outlook kapaliyken: takvim dosyasi. Kendiliginden acilmaz (acmak Outlook'u baslatabilir)."""
        try:
            items = self._cal_items(p)
        except ValueError as ex:
            return {"error": str(ex)}
        if not items:
            return {"error": "Takvim için uygun kayıt yok."}
        dst = unique_target(out_folder(), f"Vadeler {datetime.now():%d.%m.%Y}.ics")
        with open(dst, "w", encoding="utf-8", newline="") as f:
            f.write(make_ics(items))
        self._touch([dst])
        return {"ok": True, "path": dst, "n": len(items)}

    # ---- e-posta ekleri: masaustu Outlook'tan Word / Excel / PDF ekleri Belgeler\E-posta ekleri'ne
    def mail_state(self):
        st = getattr(self, "_mail", None) or {"running": False}
        s = load_settings()
        out = dict(st, on=bool(s.get("mail_on")), months=s.get("mail_months", "3"), folder=mail_dir())
        try:
            con = _mail_db()
            out["total"] = con.execute("SELECT COUNT(*) FROM mailatt WHERE dup=0").fetchone()[0]
            con.close()
        except sqlite3.Error:
            out["total"] = 0
        return out

    def mail_sync(self, allow_start=False, since=None):
        st = getattr(self, "_mail", None)
        if st and st.get("running"):
            return {"ok": True, "already": True}
        s = load_settings()
        if not since:
            m = MAIL_MONTHS.get(str(s.get("mail_months", "3")), 3)
            d0 = datetime.now() - timedelta(days=31 * m) if m else datetime(2000, 1, 1)
            since = d0.strftime("%Y-%m-%d")
        self._mail = {"running": True, "phase": "Outlook'a bağlanılıyor", "new": 0, "since": since,
                      "started": time.time(), "last": (st or {}).get("last"), "error": None}
        threading.Thread(target=self._mail_job, args=(bool(allow_start), since), daemon=True).start()
        return {"ok": True}

    def _mail_job(self, allow_start, since):
        st = self._mail
        try:
            os.makedirs(mail_dir(), exist_ok=True)
            con = _mail_db()
            known = [r[0] for r in con.execute("SELECT key FROM mailatt")]
            con.close()
            skipf = os.path.join(APP_DIR, "mail_bilinen.txt")
            with open(skipf, "w", encoding="utf-8") as f:
                f.write("\n".join(known))
            script = write_script("eposta_ekleri.ps1", _MAILATT_PS)
            proc = subprocess.Popen(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script, since, mail_dir(),
                                     skipf, "1" if allow_start else "0", "3000"], stdout=subprocess.PIPE,
                                    stderr=subprocess.DEVNULL, creationflags=NO_WINDOW)
            con = _mail_db()
            saved = []
            for raw in proc.stdout:
                try:
                    j = json.loads(raw.decode("utf-8", "replace").strip() or "{}")
                except ValueError:
                    continue
                if j.get("notrunning"):
                    st.update(error=None, idle="Outlook kapalı — açılınca ekler alınır")
                    break
                if j.get("err"):
                    st["error"] = j["err"]
                    break
                if j.get("folder"):
                    st["phase"] = f"“{j['folder']}” klasörüne bakılıyor"
                    continue
                if j.get("done"):
                    st["seen"] = j.get("seen", 0)
                    continue
                p_ = j.get("path")
                if not p_ or not os.path.isfile(p_):
                    continue
                try:
                    with open(p_, "rb") as f:
                        h = hashlib.md5(f.read()).hexdigest()
                except OSError:
                    continue
                try:
                    ts = datetime.strptime(j.get("t", ""), "%Y-%m-%dT%H:%M:%S").timestamp()
                except ValueError:
                    ts = time.time()
                prev = con.execute("SELECT path FROM mailatt WHERE hash=? AND dup=0", (h,)).fetchone()
                if prev and prev[0] != p_ and os.path.isfile(prev[0]):
                    try:  # ayni ek daha once kaydedildi: yeni kopyaya gerek yok (az once kendimiz olusturduk)
                        os.remove(p_)
                    except OSError:
                        pass
                    con.execute("INSERT OR REPLACE INTO mailatt(key,path,hash,sender,subject,received,eid,dup,outgoing,recipients) "
                                "VALUES(?,?,?,?,?,?,?,1,?,?)", (j["key"], prev[0], h, j.get("from", ""), j.get("subj", ""), ts,
                                                                j.get("eid", ""), int(j.get("out") or 0), j.get("to", "")))
                else:
                    try:
                        os.utime(p_, (ts, ts))  # dosyanin tarihi = e-postanin geldigi an
                    except OSError:
                        pass
                    con.execute("INSERT OR REPLACE INTO mailatt(key,path,hash,sender,subject,received,eid,dup,outgoing,recipients) "
                                "VALUES(?,?,?,?,?,?,?,0,?,?)", (j["key"], p_, h, j.get("from", ""), j.get("subj", ""), ts,
                                                                j.get("eid", ""), int(j.get("out") or 0), j.get("to", "")))
                    st["new"] += 1
                    saved.append(p_)
                    if st["new"] % 20 == 0:
                        con.commit()
            con.commit()
            con.close()
            try:
                proc.wait(timeout=30)
            except subprocess.TimeoutExpired:
                proc.kill()
            if saved and getattr(self, "live", None):
                self.live.add(saved)  # dizine hemen eklensin, icerikleri okunsun
            elif saved:
                self.start_index()
        except Exception as ex:
            import traceback
            traceback.print_exc()
            st["error"] = f"E-posta ekleri alınamadı: {ex}"
        finally:
            st.update(running=False, last=time.time(), phase="")

    def _mail_loop(self):
        """Yalnizca klasik Outlook ZATEN aciksa 5 dakikada bir ekleri alir. Outlook'u asla kendisi acmaz:
        uzun sure kapali kalmis Outlook acilinca Giden Kutusu'ndaki eski postalari gonderebilir."""
        time.sleep(90)  # acilisi yavaslatmasin
        while True:
            try:
                if load_settings().get("mail_on"):
                    self.mail_sync(allow_start=False)
            except Exception:
                pass
            time.sleep(300)

    def mail_start(self, p):
        s = load_settings()
        s["mail_on"] = True
        if str(p.get("months")) in MAIL_MONTHS:
            s["mail_months"] = str(p["months"])
        save_settings(s)
        return self.mail_sync(allow_start=False, since=p.get("since"))

    @staticmethod
    def mail_info(path):
        try:
            con = _mail_db()
            r = con.execute("SELECT sender, subject, received, eid, outgoing, recipients FROM mailatt WHERE path=? "
                            "ORDER BY dup, received DESC LIMIT 1", (path,)).fetchone()
            n = con.execute("SELECT COUNT(*) FROM mailatt WHERE path=?", (path,)).fetchone()[0]
            con.close()
        except sqlite3.Error:
            return None
        if not r:
            return None
        return {"from": r[0], "subject": r[1], "received": r[2], "n": n, "out": bool(r[4]), "to": r[5] or ""}

    @staticmethod
    def mail_open(path):
        con = _mail_db()
        r = con.execute("SELECT eid FROM mailatt WHERE path=? ORDER BY received DESC LIMIT 1", (path,)).fetchone()
        con.close()
        if not r or not r[0]:
            return {"error": "Bu dosyanın geldiği e-posta bulunamadı."}
        script = write_script("eposta_ac.ps1", _MAILOPEN_PS)
        subprocess.Popen(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script, r[0]],
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=NO_WINDOW)
        return {"ok": True}

    def mail_list(self, p):
        con = _mail_db()
        try:
            rows = con.execute("SELECT f.path,f.name,f.ext,f.is_dir,f.size,f.mtime,f.orig,f.deleted,"
                               "CASE WHEN m.outgoing=1 THEN 'Gönderilenler' ELSE m.sender END,m.subject,m.received,m.outgoing,m.recipients "
                               "FROM mailatt m JOIN files f ON f.path = m.path WHERE m.dup = 0 AND f.deleted = 0 "
                               "ORDER BY m.received DESC").fetchall()
            pending = con.execute("SELECT COUNT(*) FROM mailatt WHERE dup=0").fetchone()[0] - len(rows)
        finally:
            con.close()
        by = p.get("mailby") or "date"
        senders = {}
        for r in rows:
            senders[r[8] or "?"] = senders.get(r[8] or "?", 0) + 1
        want = p.get("sender")
        out = []
        for r in rows:
            if want and (r[8] or "?") != want:
                continue
            d = row_dict(r[:8])
            dt = datetime.fromtimestamp(r[10]) if r[10] else None
            month = f"{self.TR_MONTHS[dt.month - 1]} {dt.year}" if dt else "Tarihsiz"
            who = f"Gönderildi → {(r[12] or '?').split(';')[0].strip()}" if r[11] else (r[8] or "?")
            if p.get("mdir") == "in" and r[11] or p.get("mdir") == "out" and not r[11]:
                continue
            d.update(hdr=(r[8] or "Gönderen bilinmiyor") if by == "sender" else month,
                     note=f"{who} · {r[9] or '(konusuz)'}"[:140])
            out.append(d)
        if by == "sender":
            out.sort(key=lambda d: (-senders.get(d["hdr"], 0), d["hdr"], -(d["mtime"] or 0)))
        top = sorted(senders.items(), key=lambda x: -x[1])[:12]
        n_out = sum(1 for r in rows if r[11])
        return {"rows": self.attach_marks(out[:MAX_RESULTS]), "special": "mail",
                "summary": {"state": self.mail_state(), "senders": top, "sender": want, "by": by, "pending": max(0, pending),
                            "n_in": len(rows) - n_out, "n_out": n_out, "mdir": p.get("mdir")}}

    # ---- telefona gonder
    @staticmethod
    def share_start(p):
        paths = [x for x in (p.get("paths") or []) if x and os.path.isfile(x)][:50]
        if not paths:
            return {"error": "Gönderilecek dosya yok (klasörler gönderilemez)."}
        ip = lan_ip()
        if not ip:
            return {"error": "Bilgisayar bir ağa (Wi-Fi ya da kablo) bağlı görünmüyor. Telefonla aynı Wi-Fi'ye bağlanıp tekrar deneyin."}
        try:
            port = share_server()
        except OSError as ex:
            return {"error": str(ex)}
        minutes = max(1, min(60, int(p.get("minutes") or 10)))
        tok = secrets.token_urlsafe(12)
        SHARES[tok] = {"paths": paths, "expires": time.time() + minutes * 60, "stopped": False, "downloads": {}, "seen": 0}
        url = f"http://{ip}:{port}/s/{tok}"
        return {"tok": tok, "url": url, "qr": qr_svg(url, scale=7), "ip": ip, "port": port, "minutes": minutes,
                "files": [{"name": os.path.basename(x), "size": os.path.getsize(x)} for x in paths], "net": net_category()}

    @staticmethod
    def share_status(tok):
        sh = SHARES.get(tok or "")
        if not sh:
            return {"gone": True}
        return {"left": max(0, int(sh["expires"] - time.time())), "stopped": sh["stopped"], "opened": bool(sh["seen"]),
                "downloads": {str(k): v for k, v in sh["downloads"].items()}}

    @staticmethod
    def share_stop(tok):
        sh = SHARES.get(tok or "")
        if sh:
            sh["stopped"] = True
        return {"ok": True}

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

    # ------------------------------------------------ fatura listesi ve mutabakat
    @staticmethod
    def pick_file(title=None):
        out = {}

        def run():
            root = tk.Tk()
            root.withdraw()
            root.attributes("-topmost", True)
            root.lift()
            root.focus_force()
            f = filedialog.askopenfilename(title=title or "Excel dosyasını seçin", parent=root, filetypes=[
                ("Excel ve CSV", "*.xlsx *.xlsm *.xls *.csv *.tsv *.txt"), ("Tüm dosyalar", "*.*")])
            root.destroy()
            out["path"] = os.path.normpath(f) if f else None
        t = threading.Thread(target=run)
        t.start()
        t.join()
        return out

    def recon_recent(self):
        """Son degisen / acilan Excel ve CSV dosyalari (secim kolayligi)."""
        con = db_connect()
        try:
            rs = con.execute("SELECT path, name, mtime, size FROM files WHERE is_dir=0 AND deleted=0 AND sys=0 AND ext IN "
                             "('xlsx','xlsm','xls','csv') AND npath NOT LIKE '%\\appdata\\%' AND name NOT LIKE '~$%' "
                             "ORDER BY mtime DESC LIMIT 14").fetchall()
        finally:
            con.close()
        seen, out = set(), []
        for p_, ts in sorted(recent_opened().items(), key=lambda x: -x[1]):
            if os.path.splitext(p_)[1].lower().lstrip(".") in ("xlsx", "xlsm", "xls", "csv") and os.path.isfile(p_):
                seen.add(p_.lower())
                out.append({"path": p_, "name": os.path.basename(p_), "mtime": ts, "how": "açıldı"})
            if len(out) >= 6:
                break
        for p_, nm, mt, _sz in rs:
            if p_.lower() not in seen and len(out) < 14:
                out.append({"path": p_, "name": nm, "mtime": mt, "how": "değişti"})
        return {"files": out}

    @staticmethod
    def recon_inspect(p):
        try:
            h = p.get("header")
            return table_inspect(p["path"], int(p.get("sheet") or 0), None if h is None else int(h))
        except (ValueError, OSError, KeyError) as ex:
            return {"error": str(ex) or "Dosya okunamadı"}

    @staticmethod
    def _recon_compute(p):
        a = load_records(p["a"])
        b = load_records(p["b"]) if p.get("b") and p["b"].get("path") else None
        tol = float(p.get("tol") or 0.01)
        chk = invoice_checks(a)
        rec = reconcile(a, b, tol=tol, firm_filter=p.get("firm_filter", True)) if b else None
        return a, b, chk, rec

    @staticmethod
    def _rj(r, short=True):
        return {"row": r["row"], "doc": r["doc"], "date": r["date"].strftime("%d.%m.%Y") if r["date"] else "",
                "firm": r["firm"] or r["vkn"], "amount": _money(r["amount"]) if r["amount"] is not None else None}

    def recon_run(self, p):
        try:
            a, b, chk, rec = self._recon_compute(p)
        except (ValueError, OSError, KeyError) as ex:
            return {"error": str(ex) or "Dosya okunamadı"}
        L = 800
        rj = self._rj
        out = {"a": {"name": a["name"], "roles": a["roles"], "count": len(a["recs"])},
               "check": {"count": chk["count"], "total": chk["total"], "currencies": chk["currencies"],
                         "dups": [[rj(x) for x in g] for g in chk["dups"][:L]], "dups_n": len(chk["dups"]),
                         "maybe_dups": [[rj(x) for x in g] for g in chk["maybe_dups"][:L]],
                         "bad": [dict(rj(r), why=w) for r, w in chk["bad"][:L]], "bad_n": len(chk["bad"]),
                         "firms": [{k: (_money(v) if isinstance(v, float) else v) for k, v in f.items()} for f in chk["firms"][:300]],
                         "firms_n": len(chk["firms"]),
                         "months": [{k: (_money(v) if isinstance(v, float) else v) for k, v in m.items()} for m in chk["months"]]}}
        if rec:
            out["b"] = {"name": b["name"], "roles": b["roles"], "count": len(b["recs"])}
            pair = lambda x, y, f: {"a": rj(x), "b": rj(y), "fark": f}
            vb = rec["vb"]
            out["rec"] = {"summary": rec["summary"],
                          "diff": [pair(*t) for t in rec["diff"][:L]], "maybe": [pair(*t) for t in rec["maybe"][:L]],
                          "match": [pair(*t) for t in rec["match"][:L]],
                          "only_a": [rj(r) for r in rec["only_a"][:L]],
                          "only_b": [dict(rj(r), pay=vb(r) < 0) for r in rec["only_b"][:L]]}
        return out

    def recon_export(self, p):
        try:
            a, b, chk, rec = self._recon_compute(p)
        except (ValueError, OSError, KeyError) as ex:
            return {"error": str(ex) or "Dosya okunamadı"}
        ha = a["header"]
        cells = lambda r, n: [r["cells"][i] if i < len(r["cells"]) else "" for i in range(n)]
        num = lambda x: x if x is not None else ""
        sheets = []
        if rec:
            s = rec["summary"]
            hb = b["header"]
            sheets.append(("Özet", [
                ["Mutabakat özeti", ""],
                ["Sizin liste", a["name"]], ["Karşı taraf", b["name"]], ["Hazırlanma", datetime.now().strftime("%d.%m.%Y %H:%M")],
                ["", ""],
                ["**Sizin listenin toplamı", s["a_total"]], ["**Karşı tarafın toplamı", s["b_total"]], ["**Fark", s["fark"]],
                ["", ""],
                ["Eşleşen kayıt", s["match"]], ["Tutarı farklı", s["diff"]], ["Tutar farklarının toplamı", s["diff_total"]],
                ["Belge no farklı, tutar ve tarih tutan (kontrol edin)", s["maybe"]],
                ["Yalnızca sizde", s["only_a"]], ["Yalnızca sizde olanların toplamı", s["only_a_total"]],
                ["Yalnızca karşı tarafta", s["only_b"]], ["Yalnızca karşı tarafta olanların toplamı", s["only_b_total"]],
                ["Yalnızca karşı tarafta olan ödeme / tahsilat satırı", s["only_b_pay"]],
                ["", ""], ["Fark = tutar farkları + yalnızca sizde olanlar − yalnızca karşı tarafta olanlar", ""],
                ["Borç / alacak yönü taraflar arasında ters olabilir; her liste kendi fatura yönüne göre çevrildi, ödemeler eksi yazıldı.", ""],
                [s["note"], ""],
            ], {"head": False, "widths": [52, 48]}))
            def pairs(name, lst, extra):
                rows = [["Durum", "Fark", "Sizde satır", "Sizde belge no", "Sizde tarih", "Sizde tutar",
                         "Karşı tarafta satır", "Karşı tarafta belge no", "Karşı tarafta tarih", "Karşı tarafta tutar"] + [f"Sizde: {h}" for h in ha]]
                for x, y, f in lst:
                    rows.append([extra, f, x["row"], x["doc"], x["date"] or "", num(x["amount"]),
                                 y["row"], y["doc"], y["date"] or "", num(y["amount"])] + cells(x, len(ha)))
                sheets.append((name, rows, {}))
            pairs("Tutarı farklı", rec["diff"], "Tutar farklı")
            pairs("Kontrol edin", rec["maybe"], "Belge no farklı, tutar ve tarih tutuyor")
            sheets.append(("Yalnızca sizde", [["Satır"] + ha] + [[r["row"]] + cells(r, len(ha)) for r in rec["only_a"]], {}))
            sheets.append(("Yalnızca karşı tarafta", [["Satır", "Tür"] + hb] + [[r["row"], "Ödeme / tahsilat" if rec["vb"](r) < 0 else "Fatura / borç"]
                                                              + cells(r, len(hb)) for r in rec["only_b"]], {}))
            pairs("Eşleşen", rec["match"], "Eşleşti")
        else:
            cur = ", ".join(f"{k}: {_cell_txt(v)}" for k, v in chk["currencies"].items())
            sheets.append(("Özet", [
                ["Fatura listesi kontrolü", ""], ["Dosya", a["name"]], ["Hazırlanma", datetime.now().strftime("%d.%m.%Y %H:%M")], ["", ""],
                ["**Kayıt sayısı", chk["count"]], ["**Toplam tutar", chk["total"]], ["Para birimine göre", cur], ["", ""],
                ["Mükerrer (aynı firma + aynı belge no)", len(chk["dups"])], ["Olası mükerrer (aynı firma, gün ve tutar)", len(chk["maybe_dups"])],
                ["Kontrol edilecek satır", len(chk["bad"])], ["Firma sayısı", len(chk["firms"])],
            ], {"head": False, "widths": [46, 40]}))
        dup_rows = [["Grup", "Tür", "Satır"] + ha]
        for gi, g in enumerate(chk["dups"], 1):
            for r in g:
                dup_rows.append([gi, "Mükerrer", r["row"]] + cells(r, len(ha)))
        for gi, g in enumerate(chk["maybe_dups"], len(chk["dups"]) + 1):
            for r in g:
                dup_rows.append([gi, "Olası mükerrer", r["row"]] + cells(r, len(ha)))
        sheets.append(("Mükerrer", dup_rows, {}))
        sheets.append(("Kontrol edilecek", [["Satır", "Neden"] + ha] + [[r["row"], w] + cells(r, len(ha)) for r, w in chk["bad"]], {}))
        sheets.append(("Firma toplamları", [["Firma", "VKN / TCKN", "Fatura sayısı", "Matrah", "KDV", "Toplam"]]
                       + [[f["firma"], f["vkn"], f["n"], _money(f["matrah"]), _money(f["kdv"]), _money(f["toplam"])] for f in chk["firms"]]
                       + [["**TOPLAM", "", sum(f["n"] for f in chk["firms"]), _money(sum(f["matrah"] for f in chk["firms"])),
                           _money(sum(f["kdv"] for f in chk["firms"])), _money(sum(f["toplam"] for f in chk["firms"]))]], {}))
        if chk["months"]:
            sheets.append(("Aylık toplamlar", [["Ay", "Fatura sayısı", "Matrah", "KDV", "Toplam"]]
                           + [[m["ay"], m["n"], _money(m["matrah"]), _money(m["kdv"]), _money(m["toplam"])] for m in chk["months"]], {}))
        base = os.path.splitext(a["name"])[0]
        dst = unique_target(out_folder(), (f"Mutabakat - {base}" if rec else f"Fatura kontrolü - {base}") + f" {datetime.now():%d.%m.%Y}.xlsx")
        write_xlsx(dst, sheets)
        self._touch([dst])
        if p.get("open", True):
            os.startfile(dst)
        return {"path": dst}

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
                out = e.import_auto(data.get("auto")) if data.get("auto") else e.import_data()
            elif route == "/api/recovered":
                out = e._recovery(done=True) or {"ok": True}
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
                out = e.compare_any(data.get("a"), data.get("b"))
            elif route == "/api/versions":
                out = e.version_op(data)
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
            elif route == "/api/share/start":
                out = e.share_start(data)
            elif route == "/api/share/status":
                out = e.share_status(data.get("tok"))
            elif route == "/api/share/stop":
                out = e.share_stop(data.get("tok"))
            elif route == "/api/cal/add":
                out = e.cal_apply(data)
            elif route == "/api/cal/remove":
                out = e.cal_apply(data, remove=True)
            elif route == "/api/prices/off":
                out = e.prices_off(data)
            elif route == "/api/prices":
                out = e.prices(data)
            elif route == "/api/radar/off":
                out = e.radar_off(data)
            elif route == "/api/cal/info":
                out = e.cal_info(data)
            elif route == "/api/cal/ics":
                out = e.cal_ics(data)
            elif route == "/api/mail/state":
                out = e.mail_state()
            elif route == "/api/mail/start":
                out = e.mail_start(data)
            elif route == "/api/mail/sync":
                out = e.mail_sync(allow_start=False, since=data.get("since"))
            elif route == "/api/mail/stop":
                s_ = load_settings()
                s_["mail_on"] = False
                save_settings(s_)
                out = {"ok": True}
            elif route == "/api/mail/open":
                out = e.mail_open(data.get("path", ""))
            elif route == "/api/pickfile":
                out = e.pick_file(data.get("title"))
            elif route == "/api/recon/recent":
                out = e.recon_recent()
            elif route == "/api/recon/inspect":
                out = e.recon_inspect(data)
            elif route == "/api/recon/run":
                out = e.recon_run(data)
            elif route == "/api/recon/export":
                out = e.recon_export(data)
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
        db_init(check=False, repair=False)  # onarim yalnizca ana uygulamanin isi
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
    try:
        auto_backup()
    except (OSError, sqlite3.Error):
        pass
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
