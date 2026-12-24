# 🔍 Neredeydi

**Windows için Türkçe dosya bulma ve düzenleme uygulaması.**
"O dosyayı nereye kaydetmiştim?" sorusuna saniyeler içinde cevap verir: adında, içinde, hatta fotoğraftaki yazıda arar.

> Her şey yalnızca sizin bilgisayarınızda çalışır. Hiçbir dosya ya da bilgi internete, buluta veya bir yapay zekâ servisine gönderilmez.

---

## ⬇️ İndir ve kullan

1. Sağdaki **[Releases](../../releases/latest)** bölümünden **Neredeydi.zip** dosyasını indirin.
2. Zip'e sağ tıklayıp **Tümünü ayıkla** deyin.
3. **Neredeydi.exe**'ye çift tıklayın. Kurulum gerekmez.

**"Windows bilgisayarınızı korudu" uyarısı çıkarsa:** **Ek bilgi → Yine de çalıştır** deyin. Uygulama dijital olarak imzalanmadığı için bu uyarı normaldir.

**İlk açılışta:** Uygulama diskleri bir kez tarar (genellikle 20–60 saniye) ve belgelerin içini arka planda okur. Bu sırada arama yapabilirsiniz. Sonraki açılışlar çok daha hızlıdır.

**Gereksinim:** Windows 10 veya 11. "E-postayla gönder", "E-posta ekleri", "Toplantı çantası" ve takvime ekleme için klasik Outlook gerekir; e-posta ekleri ve takvim yalnızca Outlook açıkken okunur.

---

## ✨ Özellikler

### Arama
- **Konuşur gibi arama:** "geçen ay indirdiğim pdf fatura" gibi yazdıklarınızı tarih, tür ve konum filtresine çevirir.
- **Türkçe karakterden bağımsız:** `sozlesme` yazınca `Sözleşme` de bulunur.
- **"Bunu mu demek istediniz?":** Yazım hatalarını düzeltir.
- **Belgelerin içinde arama:** Word, Excel, PowerPoint, PDF ve metin dosyalarında arar.
- **Resimlerdeki yazıda arama:** Taranmış belgelerde ve ekran görüntülerinde Windows'un yerleşik yazı tanıma özelliğini kullanır.
- **Arama ifadeleri:**

| İfade | Ne yapar |
|---|---|
| `fatura -taslak` | Hariç tutma: "taslak" geçmeyen faturalar |
| `teklif \| sözleşme` | Veya: ikisinden biri geçenler |
| `"proje yönetimi"` | Tam ifade |
| `uz:pdf,docx` | Uzantıya göre süzme |
| `boyut:>10mb` | Boyuta göre süzme |
| `klasör:muhasebe` | Klasör adına göre süzme |

- **Canlı takip:** Yeni indirilen ya da kaydedilen dosyalar birkaç saniyede aranabilir olur.
- **Kayıtlı aramalar, sık açılanlar, son açılanlar.**
- **Ağ ve sunucu klasörleri:** Ortak klasörleri (ör. `\\sunucu\muhasebe`) Ayarlar'dan ekleyip arayabilirsiniz.

### Dosyalarla iş görme
- **Belge karşılaştırma:** İki belge (ya da bir belgenin iki sürümü) arasında eklenen, silinen ve değişen yazıyı gösterir.
- **PDF araçları:** PDF birleştirme, sayfa ayırma, fotoğraflardan PDF yapma.
- **Resim küçültme:** WhatsApp ve e-posta için resimleri küçültür.
- **Toplu yeniden adlandırma:** Yeni adları önceden gösterir.
- **ZIP yapma, bir klasörde toplama** (kopyalama ya da taşıma).
- **E-postayla gönderme:** Seçili dosyalar ekli bir Outlook taslağı açar.
- **Yazdırma.**
- **Metni kopyalama:** Belgenin ya da resimdeki yazının tamamını panoya alır.
- **Telefona gönderme:** Ekrandaki QR kodu telefonla okutunca dosya aynı Wi-Fi üzerinden iner. Bağlantı 10 dakika geçerlidir, istediğiniz an durdurabilirsiniz.

### İş araçları
- **Erken uyarı:** Firmanın yeni belgesindeki IBAN öncekilerde yoksa, gönderdiğiniz ek sonradan değiştiyse, elinizdeki dosyanın yenisi e-postayla geldiyse ya da aynı dosyanın iki kopyası ayrı ayrı değiştiyse haber verir.
- **Toplantı çantası:** Outlook takviminizdeki yaklaşan toplantılar için son tutanağı, alınan kararları ve ilgili dosyaları bir araya getirir.
- **Fiyat hafızası:** Fatura, teklif ve siparişlerdeki birim fiyatları okur; bir malzemenin son fiyatını, firmasını ve değişimini gösterir. Yeni teklifi son fiyatla kıyaslar.
- **Vadeler ve süreler:** Ödeme, sözleşme, poliçe, garanti ve teklif tarihlerini belgelerin içinden bulur, isterseniz Outlook takviminize ekler.
- **Fatura ve mutabakat:** Excel ya da CSV fatura listesinde mükerrer kayıtları, KDV ve vergi numarası hatalarını bulur; iki listeyi eşleştirip farkları ayırır.
- **Firma dosyası:** Bir firmanın teklif, sipariş, fatura ve sözleşmelerini tarih sırasıyla tek ekranda gösterir.
- **E-posta ekleri:** Klasik Outlook'ta gelen ve gönderilen Word, Excel ve PDF eklerini aranabilir yapar.

Belgelerden okunan tarih, fiyat ve firma bilgileri yol göstericidir; taranmış belgelerde okuma hatası olabilir. Karar vermeden önce belgenin aslına bakın.

### Ofis çalışanları için
- **Belge türleri:** Fatura, teklif, sipariş, sözleşme, bordro, CV, dekont gibi belgeleri içeriğine bakarak tanır ve gruplar.
- **KVKK taraması:** TC kimlik numarası, IBAN ya da kart numarası içeren dosyaları risk düzeyine göre listeler. Sonuçlar yol göstericidir, hukuki denetim yerine geçmez.
- **Zaman tüneli:** Gün, hafta ve ay olarak hangi projede ne kadar çalıştığınızı dosya hareketlerinden tahmin eder; Excel'de açılan iş günlüğü raporu verir.

### Düzen ve temizlik
- **Kopya dosyalar ve benzer fotoğraflar:** Aynı karenin küçültülmüş ya da yeniden kaydedilmiş kopyalarını ve seri çekimleri bulur.
- **Disk alanı analizi:** Hangi klasörün ve hangi dosya türünün ne kadar yer kapladığını gösterir.
- **Temizlik:** Boş klasörleri, bozuk kısayolları ve eski geçici dosyaları bulur.
- **Düşük disk alanı uyarısı.**
- **İndirilenler klasörünü türlere göre, fotoğrafları yıl ve aya göre düzenler.**

### Kayıp dosyalar
- **Belgelerin önceki halleri:** Word, Excel ve PowerPoint dosyaları kaydedildikçe bir kopyasını saklar. Yanlışlıkla üzerine kaydettiğiniz belgenin eski halini açabilir, farkını görebilir ya da o hale dönebilirsiniz. Kurulumdan sonraki kayıtlar için ve uygulama açıkken çalışır.
- **Silinen dosyalar:** Geri Dönüşüm Kutusu'ndakileri asıl adlarıyla bulur ve asıl yerlerine geri yükler.
- **Kaybolan ve taşınan dosyalar:** Adı değişen ya da başka klasöre taşınan dosyanın yeni yerini bulur.
- **Nereden indirdim?:** Dosyanın indirildiği siteyi gösterir.
- **Klasör karşılaştırma ve yedek tamamlama:** Yedekte eksik olan dosyaları gösterir ve tek tıkla kopyalar.

- **Dosya geçmişi:** Adı değişen, taşınan ya da değiştirilen dosyada son işlemi adının altında gösterir.

### Kişisel düzen
- Yıldız, etiket, **dosyaya not** ve **hatırlatma** ("Bu faturayı Pazartesi hatırlat").
- Dosyanın adı değişse ya da taşınsa da notu, yıldızı ve hatırlatması onunla gider.
- **Otomatik yedek:** Notlar, etiketler ve hatırlatmalar değiştikçe yedeklenir; dosya listesi bozulursa kendiliğinden geri gelir.

### Ayarlar
- Saatin yanında simge olarak çalışma, Windows açılınca başlatma.
- Taranacak diskler, taranma sıklığı ve taranmayacak klasörler.
- Açık ve koyu tema, yazı boyutu, liste sıklığı.

### Güvenlik
- Silme işlemleri Geri Dönüşüm Kutusu'na gider; hiçbir dosya kalıcı olarak silinmez.
- Taşıma, yeniden adlandırma ve düzenleme işlemlerinin hepsi **Geri al** ile geri alınabilir.
- Sistem ve program dosyalarına dokunulmaz.

---

## 🔒 Gizlilik

- Dosya listesi, belge içerikleri, notlar ve hatırlatmalar yalnızca `%LOCALAPPDATA%\DosyaBulucu` klasöründe saklanır.
- Belgelerin önceki halleri de aynı klasörde, yalnızca bu bilgisayarda durur (varsayılan sınır 1 GB). Ayarlar › Veri ve gizlilik'ten kapatabilir ya da silebilirsiniz. Sunucudaki ve USB'deki dosyalar kopyalanmaz.
- Uygulama yalnızca bilgisayarın içinden (`127.0.0.1`) erişilebilen, her açılışta rastgele bir anahtarla korunan yerel bir sunucu kullanır.
- **Telefona gönder** kullanıldığında, yalnızca seçtiğiniz dosyalar için aynı ağdaki telefonun erişebildiği geçici bir adres açılır. Adres rastgele anahtarlıdır ve 10 dakika sonra kapanır.
- **Takvime ekle** dediğiniz kayıtlar Outlook takviminize yazılır; Outlook hesabınız eşitleniyorsa bu kayıtlar da eşitlenir.
- Uygulamanın kendisi internete yalnızca iki durumda çıkar: bir fotoğrafın konumunu "Haritada göster" ile açtığınızda ve güncelleme denetimini kullandığınızda. Güncelleme denetimi GitHub'daki sürüm numarasına bakar, dosyalarınızla ilgili hiçbir bilgi göndermez; otomatik denetimi Ayarlar'dan siz açarsınız.

---

## 🛠️ Kaynak koddan çalıştırma

[Python 3.10+](https://www.python.org/downloads/) gerekir.

```bat
pip install -r requirements.txt
pythonw neredeydi.pyw
```

ya da `Neredeydi.bat` dosyasına çift tıklayın.

### Exe oluşturma

```bat
build.bat
```

Çıktı: `dist\Neredeydi.exe`

### Yapı

| Dosya | Görevi |
|---|---|
| `neredeydi.pyw` | Tarama, dizin (SQLite), arama, belge okuma ve yerel sunucu |
| `arayuz.html` | Arayüz; Edge'in uygulama penceresinde açılır |
| `neredeydi.ico` | Uygulama simgesi |

---

## 📄 Lisans

[MIT](LICENSE): Özgürce kullanabilir, değiştirebilir ve paylaşabilirsiniz.

Geri bildirim ve hata bildirimleri için **[Issues](../../issues)** bölümünü kullanabilirsiniz. 🙏
