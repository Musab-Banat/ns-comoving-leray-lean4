# خطة الجولة الثالثة (`/plan` — المرحلة الثالثة): معادلة ليريه المتحرّكة في الزمن اللوغاريتمي على `R³`، بطولة التناظرات الدورانية `SO(3)`، وشهادة تقسيم الذيل اللانهائي بـ Lean 4

## 1. الهدف العلمي والتشخيص الدقيق لما بعد المرحلة Q (`Goal Description`)

كشف تحليل تقارير المراحل `N` حتى `Q` ([stage_n_crescent_report.json](file:///home/antigravity/ns_relay_lab/out/stage_n_crescent_report.json) و[stage_q_tworung_report.json](file:///home/antigravity/ns_relay_lab/out/stage_q_tworung_report.json)) **ثلاثة قيود بنيوية عميقة** منعت المحاكاة الأويلرية الكلاسيكية من الهبوط بباقي بوانكاريه تحت عتبة `~0.54`:

1. **فقدان الدقة المكانية بسبب انكماش الشبكة في الإحداثيات الثابتة (`Grid Shrinking`):** في الإحداثيات الفيزيائية الثابتة $\mathbf{x}$، عندما تنكمش الدوامة بمعامل $\lambda^2 \approx 2.87\times$ عبر درجتين (المرحلة `Q`)، تهبط نقاط الشبكة التي تغطي النواة من `48` نقطة إلى `16` نقطة فقط! الحل الجذري الذي تعتمده أحدث البراهين الحاسوبية العالمية هو الانتقال إلى **معادلة ليريه-نافييه-ستوكس المتحرّكة مع الانكماش (`Co-Moving Zoomed Leray PDE`)** في الزمن اللوغاريتمي $s = -\frac{1}{2}\ln\bigl(2(T_* - t)\bigr)$ والإحداثي الذاتي $\mathbf{y} = (\mathbf{x}-\mathbf{x}_*)/\sqrt{2(T_* - t)}$:
   $$\partial_s \boldsymbol{\Omega} + \boldsymbol{\Omega} + \frac{1}{2}(\mathbf{y}\cdot\nabla_{\mathbf{y}})\boldsymbol{\Omega} + \nabla_{\mathbf{y}}\times\bigl(\mathbf{U}_{\mathbb{R}^3}[\boldsymbol{\Omega}]\times\boldsymbol{\Omega}\bigr) = \tilde{\nu}\,\Delta_{\mathbf{y}}\boldsymbol{\Omega}$$
   حيث تظل الدوامة بحجم ثابت $\mathcal{O}(1)$ على الشبكة إلى ما لا نهاية ($s \to \infty$) دون أي خسارة في دقة الشبكة!
2. **القيد المزدوج الزائد على رقم رينولدز (`Over-Constrained Saddle Amplitude`):** تثبيت الطاقة $E_0 = 0.5$ واللزوجة $\nu = 0.004$ معاً في المراحل `M–Q` قفل السعة بعيداً عن نقطة السرج الحرجة $\mathrm{Re}_*$؛ في معادلة ليريه المتحرّكة يصبح $\tilde{\nu}$ (أو سعة القالب $\|\boldsymbol{\Omega}_0\|$) **معاملاً حراً يُضبَط بالمؤثر المرافق مباشرةً فوق متشعب السرج**، كما نُصلح عدم تطابق جداء `GMRES` في المرحلة `Q` بتنفيذه مباشرةً في فضاء الدوامية $L^2(\boldsymbol{\Omega})$ بدل السرعة!
3. **السؤال الهندسي الكبير حول أفضل توبولوجيا في `SO(3)` (مقارنة هندستنا بهندسة المراوح الحلزونية خريف 2026):** هل تتفوّق هندستنا المتعامدة `Q_bridge90` ($90^\circ$ صليب إعادة الارتباط) أم اللولب الثلاثي المتناوب `120°` ($x \to y \to z$) أم المروحة الحلزونية متعددة الأذرع $D_m$ ($R_z(2\pi/m)$ مع قلب أفقي $\pi$ — من نفس العائلة التناظرية لمسودة Alpöge–Buckmaster في نوفمبر 2026) عندما نختبرها جميعاً داخل **نفس حلاّل ليريه المتحرّك على الفضاء اللانهائي $\mathbb{R}^3$**؟

```mermaid
flowchart TD
    Diag["تشخيص سقف المرحلة Q: انكماش الشبكة الفيزيائية + تثبيت Re بعيداً عن السرج + غياب المقارنة مع التناظرات الحلزونية D_m"] --> StageR["المرحلة R: حلاّل معادلة ليريه المتحرّكة في الزمن اللوغاريتمي s على الفضاء المفتوح R^3 + مؤثر مرافق و GMRES مباشر على الدوامية مع تحرير nu_tilde"]
    StageR --> StageS["المرحلة S: البطولة الرباعية لتناظرات SO(3) على R^3: غير الدوّار I_3 مقابل جسر 90° مقابل لولب 120° مقابل المروحة الحلزونية D_5"]
    StageS --> StageT["المرحلة T: تحليل تقسيم الذيل اللانهائي (Galerkin + High-k Viscous Tail) وشهادة الفترات الثالثة بدقة 133-بت"]
    StageT --> Lean35["الركيزتان 12 و 13 في Lean 4 (رفع المكتبة من 30 إلى 35 مبرهنة بصفر sorry) + المحاكي v4.0 + الورقة v4 (12 صفحة) وأرشيف v4.0"]
```

---

## 2. نقاط تتطلب مراجعة المستخدم (`User Review Required`)

> [!IMPORTANT]
> **ضبط الميزانية الحسابية للجولة الثالثة على جهازنا (`2 vCPUs`, `7.8 GiB RAM`):**
> صُمِّم كل مختبر من المختبرات الثلاثة الجديدة (`Stage R`, `Stage S`, `Stage T`) ليعمل في حدود `90–180` ثانية عبر معادلة ليريه المتحرّكة على شبكات `32³` (مع التفاف حرّ مبطَّن `64³` على $\mathbb{R}^3$) وتحقق ختامي على `48³ / 96³` نقطة حرة (`884,736` نقطة في $\mathbb{R}^3$).

توضيح علمي واجب حول نطاق نتائج الجولة الثالثة:

> [!NOTE]
> **أهمية المقارنة التناظرية في المرحلة S:**
> اختبار المروحة الحلزونية الزوجية-الفردية $D_m$ (مثل $m = 5$ أذرع حلزونية، وهي أصغر عضو غير بديهي قابل للتمثيل بدقة عالية على شبكات ديكارتية بدون تشوّه اتجاهي مقارنةً بـ $m = 19$ الذي يتطلب إحداثيات أسطوانية خاصة) جنباً إلى جنب مع جسرنا المتعامد `Q_bridge90` ولولب `120°` سيمنح ورقتنا البحثية **أول مقارنة كمية موحَّدة ومحايدة في الأدبيات** بين هذه العائلات الهندسية الثلاث على الفضاء المفتوح $\mathbb{R}^3$!

---

## 3. أسئلة مفتوحة لاعتمادك (`Open Questions`)

1. **اختيار التناظرات الأربع في بطولة المرحلة `S`:** هل توافق على التشكيلة الرباعية المقترحة: **(1)** غير الدوّار $I_3$، **(2)** جسر إعادة الارتباط المتعامد $Q_{\mathrm{bridge90}}$، **(3)** اللولب الدوري المتعامد $120^\circ$ ($x \to y \to z$)، و**(4)** المروحة الحلزونية الديهدرالية $D_5$ ($2\pi/5$ دوران حول $z$ + قلب أفقي $\pi$)؟
2. **نطاق التنفيذ:** هل نعتمد **الحزمة الكاملة للجولة الثالثة** (المختبرات `R` و`S` و`T` + رفع براهين `Lean 4` إلى **35 مبرهنة عبر 13 ركيزة** + ترقية المحاكي إلى `v4.0` والورقة الأكاديمية إلى `v4` وأرشيف `v4.0`)؟

---

## 4. التغييرات المقترحة بالتفصيل التقني (`Proposed Changes`)

### المكوّن الأول: حلاّل معادلة ليريه المتحرّكة في الزمن اللوغاريتمي والمؤثر المرافق + `Vorticity-GMRES` (المرحلة R)

#### [NEW] [stage_r_comoving_leray_r3_solver.py](file:///home/antigravity/ns_relay_lab/stage_r_comoving_leray_r3_solver.py)
نبني حلاّلاً طيفياً وفي الفضاء المفتوح $\mathbb{R}^3$ لمعادلة ليريه المتحرّكة مع الانكماش:
$$\partial_s \boldsymbol{\Omega} = -\boldsymbol{\Omega} - \frac{1}{2}(\mathbf{y}\cdot\nabla_{\mathbf{y}})\boldsymbol{\Omega} - \nabla_{\mathbf{y}}\times\bigl(\mathbf{U}[\boldsymbol{\Omega}]\times\boldsymbol{\Omega}\bigr) + \tilde{\nu}\,\Delta_{\mathbf{y}}\boldsymbol{\Omega}$$
حيث:
- يُعامل الحدّ الشعاعي الخطي $-\boldsymbol{\Omega} - \frac{1}{2}(\mathbf{y}\cdot\nabla_{\mathbf{y}})\boldsymbol{\Omega}$ بدقة عالية ومرافق عكسي تام (`div(y Ω) = 3 Ω + y · ∇Ω`، فالمرافق العكسي لـ $\boldsymbol{\Omega} + \frac{1}{2}(\mathbf{y}\cdot\nabla)\boldsymbol{\Omega}$ هو ببساطة $-\frac{1}{2}\boldsymbol{\Omega} - \frac{1}{2}(\mathbf{y}\cdot\nabla)\boldsymbol{\Omega}$!).
- **تحرير معامل السرج $\tilde{\nu}$ (أو سعة القالب $A_0$) + الفترة اللوغاريتمية $S_* = 2\ln\lambda$:** يُحسَّن الثلاثي $(\boldsymbol{\Omega}_0, S_*, \tilde{\nu})$ معاً عبر المؤثر المرافق العكسي متبوعاً بخطوة **`Newton–GMRES` مباشرة في جداء الدوامية $L^2(\boldsymbol{\Omega})$** بحيث تُقبل خطوة البحث الخطي فعلياً وتخفض خطأ العودة المتحرّك $\mathcal{E}_{\mathrm{Leray}} = \|Q^T\boldsymbol{\Omega}(Q\mathbf{y}, S_*) - \boldsymbol{\Omega}_0\|_{L^2(W)} / \|\boldsymbol{\Omega}_0\|_{L^2(W)}$ بصورة ملموسة، مع اختبار الاستمرار عبر **4 فترات لوغاريتمية متتالية** ($s \in [0, 4 S_*]$ — أي انكماش مقاس $\lambda^4$ دون أي فقدان في دقة الشبكة!).

---

### المكوّن الثاني: البطولة الرباعية لتناظرات `SO(3)` في إحداثيات ليريه على `R³` (المرحلة S)

#### [NEW] [stage_s_so3_symmetry_tournament_3d.py](file:///home/antigravity/ns_relay_lab/stage_s_so3_symmetry_tournament_3d.py)
نُخضع أربع زمر تناظر متقطعة في $SO(3)$ لنفس ميزانية التحسين المرافق وتدقيق فلوكيه (`Arnoldi`) في معادلة ليريه المتحرّكة:
1. **`I_3` (نبض متناظر بلا دوران — مرجع NRS)**،
2. **`Q_bridge90` (جسر إعادة الارتباط المتعامد `x <-> y, z -> -z`، رتبة 2)**،
3. **`Q_screw120` (الدوران اللولبي الدوري `(x, y, z) -> (y, z, x)` حول القطر `(1,1,1)`، رتبة 3)**،
4. **`Q_spiral_D5` (المروحة الحلزونية خماسية الأذرع: دوران $2\pi/5 = 72^\circ$ حول $z$ مركّب مع قلب أفقي $\pi$ حول $x$، $\det = +1 \in SO(3)$!)**.
نخرج بتقرير مقارن شامل `out/stage_s_symmetry_tournament.json` ولوحة `out/S_so3_symmetry_tournament_3d.png` تقارن الباقي $\mathcal{E}_{\mathrm{Leray}}$، تطابق $\cos\Theta$، تضخيم الدوامية، ومعيار المعكوس الخطي $M_{\mathrm{emp}}$ لكل عائلة هندسية!

---

### المكوّن الثالث: شهادة تقسيم الذيل اللانهائي `Galerkin + Viscous Tail` بدقة 133-بت (المرحلة T)

#### [NEW] [stage_t_galerkin_tail_cap_certificate.py](file:///home/antigravity/ns_relay_lab/stage_t_galerkin_tail_cap_certificate.py)
نبني الجسر الكمي بين الفضاء المحدود الأبعاد ($|\mathbf{k}| \le K_{\mathrm{Gal}}$) والذيل اللانهائي للترددات العالية ($|\mathbf{k}| > K_{\mathrm{Gal}}$):
- في معادلة ليريه المتحرّكة، يتخمّد كل طور عالي التردد $|\mathbf{k}| > K_{\mathrm{Gal}}$ خلال فترة $S_*$ بمعامل لزج $e^{-\tilde{\nu} |\mathbf{k}|^2 S_*} \ll 1$!
- نحسب باستخدام **حساب الفترات الصارم بدقة `133-bit` (`mpmath.iv`)** حدّ التخميد اللزج للذيل $M_{\mathrm{tail}}(K_{\mathrm{Gal}}) = (1 - e^{-\tilde{\nu} K_{\mathrm{Gal}}^2 S_*})^{-1}$، وحدّ الاقتران، والحدّ الكلي للمعكوس اللانهائي الأبعاد $M_{\mathrm{total}}$، ونُصدر الشهادة الثالثة الموقّعة بـ `SHA-256`: `out/comoving_leray_tail_certificate_128bit.json` ولوحة `out/T_galerkin_tail_cap_budget.png` التي تحدد بدقة عدد الأطوار $K_{\mathrm{req}}$ اللازم لإغلاق البرهان الكامل على حاسوب فائق!

---

### المكوّن الرابع: الركيزتان 12 و 13 في Lean 4 (رفع البراهين من 30 إلى 35 مبرهنة بصفر `sorry`)

#### [MODIFY] [Basic.lean](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean)
إضافة خمس مبرهنات رسمية جديدة (المبرهنات `31` حتى `35`):
1. **`Theorem 31` (`leray_parabolic_comoving_autonomy_identity`):** إثبات أن اختيار أسّ التقليص البارابولي $L(s) = e^{-s}$ يجعل معامل اللزوجة الفعّال $e^{-2s} \cdot (L(s))^{-2} \equiv 1$ مستقلاً تماماً عن الزمن اللوغاريتمي $s$، بينما أي أسّ آخر $\alpha \ne 1$ إمّا يُلاشي اللزوجة أو يُفجّرها!
2. **`Theorem 32` (`cyclic_120deg_screw_so3_and_leray_equivariance`):** إثبات أن مصفوفة اللولب الثلاثي `screw120 (x, y, z) = (y, z, x)` تنتمي إلى $SO(3)$ (`cross3` و`dot3` محفوظان)، دوريتها `3` بالضبط، وتتبادل مع مسقط ضغط ليريه `lerayProj3`.
3. **`Theorem 33` (`dihedral_spiral_so3_and_leray_equivariance`):** إثبات أن تحويل المروحة الحلزونية الديهدرالية `spiralDm c s (x, y, z) = (c*x + s*y, s*x - c*y, -z)` لأي $c^2 + s^2 = 1$ هو دوران موجب في $SO(3)$ يحفظ `cross3` ويتبادل مع `lerayProj3`!
4. **`Theorem 34` (`comoving_dss_orbit_physical_blowup_rate`):** إثبات أن ثبات معيار المدار الدوري في الإحداثيات المتحرّكة $\|\boldsymbol{\Omega}(n S_*)\| = \Omega_0 > 0$ يكافئ في الزمن الفيزيائي $t_n = T_*(1 - e^{-2 n S_*}) \to T_*^-$ انفجار الدوامية بمعدل ليريه الدقيق $\frac{\Omega_0}{2(T_* - t_n)} = \frac{\Omega_0}{2 T_*} e^{2 n S_*} \to +\infty$.
5. **`Theorem 35` (`galerkin_viscous_tail_neumann_resolvent_bound`):** برهان متباينة سلسلة نيومان لتقسيم المعكوس بين فضاء غاليركين المحدود والذيل اللزج العالي التردد ($1 - \gamma_{\mathrm{couple}} > 0 \implies \|(I - L)^{-1}\| \le \frac{M_0}{1 - \gamma_{\mathrm{couple}}}$).

---

### المكوّن الخامس: ترقية المحاكي التفاعلي `v4.0`، الورقة الأكاديمية `v4` (12 صفحة)، وأرشيف `v4.0`

#### [MODIFY] [vortex_relay_simulator.html](file:///home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/vortex_relay_simulator.html)، [navier_stokes_orthogonal_relay_preprint.tex](file:///home/antigravity/ns_relay_lab/paper/navier_stokes_orthogonal_relay_preprint.tex)، و[verify_all.sh](file:///home/antigravity/ns_relay_lab/verify_all.sh)
- إضافة **التبويب الرابع** في المحاكي التفاعلي لاستعراض **معادلة ليريه المتحرّكة وبطولة تناظرات `SO(3)` الأربعة** حياً!
- تحديث الورقة الأكاديمية إلى `12` صفحة شاملةً المراحل `A–T` والـ `35` مبرهنة، وتحديث `verify_all.sh`، وإيداع إصدار `Git v4.0` والأرشيف الكامل `ns_vortex_relay_complete_v4_release.tar.gz`.

---

## 5. خطة التحقق والاختبار (`Verification Plan`)

### الاختبارات الآلية (`Automated Tests`)
```bash
python3 /home/antigravity/ns_relay_lab/stage_r_comoving_leray_r3_solver.py
python3 /home/antigravity/ns_relay_lab/stage_s_so3_symmetry_tournament_3d.py
python3 /home/antigravity/ns_relay_lab/stage_t_galerkin_tail_cap_certificate.py
bash /home/antigravity/ns_relay_lab/verify_all.sh
```
ويجب أن ينجح `verify_all.sh` بـ `exit code 0` مع تأكيد:
- `PASS: All 35 Lean 4 theorems verified by kernel with standard axioms only.`
- تفوّق حلاّل ليريه المتحرّك في المرحلة `R` وقبول خطوة `Vorticity-GMRES` فعلياً (`accepted_step > 0`)،
- اكتمال البطولة التناظرية الرباعية في المرحلة `S` وشهادة الـ `133-bit` الثالثة في المرحلة `T`.

### التحقق اليدوي والبصري (`Manual Verification`)
1. معاينة اللوحات الثلاث الجديدة (`R_comoving_leray_r3.png`, `S_so3_symmetry_tournament_3d.png`, `T_galerkin_tail_cap_budget.png`) والنسخة المحدَّثة من الورقة الأكاديمية `PDF`.
2. تجربة التبويب الرابع في المحاكي التفاعلي `v4.0` ومراجعة ملخص النتائج في [walkthrough.md](file:///home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/walkthrough.md).
