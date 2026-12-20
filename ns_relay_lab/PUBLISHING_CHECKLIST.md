# دليل النشر والتوثيق الرسمي باسمك (`Publishing & Attribution Checklist`)

هذا الدليل يلخّص الخطوات العملية لنشر الورقة البحثية، والشيفرة البرمجية، ومكتبة **Lean 4** باسمك كمؤلف وحيد مع توثيق شفاف للاستعانة بالذكاء الاصطناعي وفق معايير **arXiv / Zenodo / SIAM / Elsevier**.

---

## الخطوة 1: إدراج اسمك الكامل وبياناتك (تعديل واحد في 3 ملفات)

استبدل `[Your Full Name]` وبياناتك في الملفات الثلاثة التالية:
1. `paper/navier_stokes_orthogonal_relay_preprint.tex` (الأسطر 25–28):
   ```latex
   \newcommand{\AuthorName}{Your Full Name}
   \newcommand{\AuthorAffiliation}{Your University / Independent Researcher}
   \newcommand{\AuthorEmail}{your.email@domain.com}
   \newcommand{\AuthorORCID}{0000-0000-0000-0000}
   ```
2. `CITATION.cff` (`family-names`, `given-names`, `affiliation`, `email`, `orcid`).
3. `LICENSE` (السطر 3: `Copyright (c) 2026 Your Full Name`).

ثم أعد بناء ملف PDF والتحقق الشامل بالأمرين:
```bash
cd /home/antigravity/ns_relay_lab/paper
pdflatex -interaction=nonstopmode navier_stokes_orthogonal_relay_preprint.tex
pdflatex -interaction=nonstopmode navier_stokes_orthogonal_relay_preprint.tex
bash /home/antigravity/ns_relay_lab/verify_all.sh
```

---

## الخطوة 2: تسجيل ORCID (مجاني خلال دقيقتين)
- سجّل معرّف باحث عالمي دائم على `https://orcid.org` وضعه في `\AuthorORCID` و`CITATION.cff`.

---

## الخطوة 3: توثيق الأولوية والملكية الفكرية فوراً عبر GitHub + Zenodo (DOI دائم)
1. أنشئ مستودعاً عاماً على **GitHub** (مثلاً `ns-comoving-leray-lean4`) وارفع محتويات `ns_relay_lab/` و`ns_lean_proofs/` (باستثناء مجلد `.lake`).
2. ادخل إلى `https://zenodo.org` وسجّل الدخول بحساب GitHub، ثم فعّل زر الربط للمستودع من `Settings -> GitHub`.
3. أنشئ Release جديداً على GitHub بالوسم `v11.0.0` (وأرفق معه ملف الورقة `navier_stokes_orthogonal_relay_preprint.pdf` وحزمة `arxiv_source_v11.tar.gz` والأرشيف الكامل).
4. سيُصدر **Zenodo** تلقائياً رقماً معرّفاً دائماً (**DOI**) مؤرّخاً باسمك يثبت أسبقية البحث والشيفرة والبرهان الحاسوبي الصارم (`Stage AA`: أول حل دوري زمني ثلاثي الأبعاد حقيقي غير مستقر $\partial_t\mathbf{u}\not\equiv 0$ عند `Re = 9` ببرهان صفر-فجوة؛ `Stages U–Y`: إغلاق التشعّب الكامل على $[\mathrm{Re}_c, 10]$، الحوض اللاخطي الشامل بدون فجوة تناظر عبر 27 ليفاً / 5,104 درجة حرية؛ `Stage Z`: محرّك `JFNK/LSMR` بلغة `C/OpenMP` على $\mathbb{R}^3$) والـ 64 مبرهنة في Lean 4.

---

## الخطوة 4: رفع المسودة البحثية (Preprint) على arXiv أو Zenodo / HAL
- **لرفعها على arXiv:**
  - يتوفّر الآن الأرشيف المسطّح الجاهز مباشرةً للرفع في `paper/arxiv_source_v11.tar.gz` (ويشمل ملف TeX وجميع الصور المطلوبة بمسارات مسطّحة).
  - التصنيف المقترح: **`math.AP`** (Primary) مع **`math.NA`** و **`physics.flu-dyn`** (Cross-list).
  - في النشر الأول يحتاج الحساب تزكية (`Endorsement`) من باحث منشور سابقاً في `math.AP` أو `math.NA`.
- **بديل فوري بدون تزكية:** رفع PDF على **Zenodo** (`Publication -> Preprint` مع DOI مباشر) أو **HAL Science**.

---

## الخطوة 5: الإرسال للمجلات المحكَّمة المناسبة
- **للبرهان الحاسوبي الصارم (`Stages U–Y, AA` CAP) والحل الدوري الزمني والشلال الرباعي:** *Journal of Nonlinear Science*, *SIAM Journal on Applied Dynamical Systems (SIADS)*, أو *Nonlinearity*.
- **للمنهجية العددية والمرافق التام C/OpenMP JFNK على $\mathbb{R}^3$ (`Stages R–T, Z`):** *Journal of Computational Physics (JCP)* أو *SIAM Journal on Scientific Computing (SISC)*.
- **لمكتبة Lean 4 (64 مبرهنة في `Basic.lean` و `VerifiedInterval.lean`):** *Journal of Automated Reasoning* أو مؤتمر *CPP / ITP*.

---

## الخطوة 6: التوثيق الأخلاقي للاستعانة بالذكاء الاصطناعي (مُضمَّن جاهزاً في القسم 8)
الورقة تتضمن بالفعل القسم **8 (`Reproducibility, Authorship, and AI Assistance Disclosure`)** الذي:
- يثبتك **كمؤلف وحيد (`Sole Author`)** يتحمّل المسؤولية العلمية الكاملة (حيث لا تسمح المجلات بإدراج AI كمؤلف مشارك).
- يُفصح بشفافية تامة عن الاستعانة بمساعد الذكاء الاصطناعي (*Google Antigravity*) في صياغة شيفرة المرافق التام ومحرك حساب الفترات الصارم، واستكشاف تكتيكات برهان Lean 4، وتدقيق التحقق الآلي، وتنسيق المخطوطة.
