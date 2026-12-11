# خطة الجولة الخامسة (`v6.0`): تمديد البرهان الحاسوبي الصارم إلى الفرع المتصل الكامل $\mathrm{Re} \in [17/4, 5]$ والاستقرار الليابونوفي اللانهائي الأبعاد (Stage V + 45 مبرهنة في Lean 4)

## 1. الهدف العلمي: الانتقال من 3 نقاط متقطعة إلى **المتصل اللانهائي** + **تبادل الاستقرار اللانهائي الأبعاد**

بعد نجاح المرحلة `U` (`v5.0`) في إثبات وجود وتفرّد وتعدّدية الحلول ثلاثية الأبعاد الملساء عند 3 نقاط دقيقة $\mathrm{Re} \in \{17/4, 9/2, 5\}$، توسّع **الجولة الخامسة (المرحلة `V` والركيزة 15 في Lean 4)** البرهان الحاسوبي الصارم (`Zero-Gap CAP`) في اتجاهين جوهريين جديدين بالكامل:

1. **شهادة الفرع المتصل السلس عبر كامل المتصل $\mathrm{Re} \in [17/4,\; 5]$ (عدد غير معدود من قيم $\mathrm{Re}$ دفعةً واحدة):**
   - تقسيم المتصل $[17/4, 5]$ إلى فترات جزئية ثنائية دقيقة $I_j = [a_j, b_j]$ مع استكمال وتري خطي $\bar{\mathbf{u}}(s) = \bar{\mathbf{u}}_m + s\mathbf{v}_j$ ($|s| \le \delta_j$).
   - حصر معيار المؤثر المماسي المسبَق التكييف $W_1 = \|L_m^{-1} B_{\mathbf{v}}\|$ عبر الكتل المباشرة $(\beta_{11}, \beta_{12}, \beta_{21}, \beta_{22})$ بلا تضخيم $M_R$ (**مبرهنة Lean 43**).
   - إغلاق متباينة كانتوروفيتش المنتظمة في المعامل $\kappa_{\mathrm{cont}} = \frac{4 M_{\mathrm{tot}} K_{\mathrm{quad}} Y_0(\delta)}{(1 - Z_1)^2} < 1$ لإثبات الوجود، والتفرّد داخل كرة كبيرة $R_{\mathrm{uniq}}$، واتصال ليبشيتز الصريح (**مبرهنة Lean 41**).
   - **لصق الحدود الدقيق (`Exact Boundary Gluing`)** عند كل نقطة تلاقي داخلية عبر متباينة $\|\bar{\mathbf{u}}_j(b_j) - \bar{\mathbf{u}}_{j+1}(b_j)\| + r^*_{j+1} < R_{\mathrm{uniq}, j}$ (**مبرهنة Lean 42**) لإثبات منحنٍ واحد متصل وسلس عالمياً $\mathrm{Re} \mapsto \mathbf{u}^*_+(\mathrm{Re})$ وتوأمه $\mathbf{u}^*_-(\mathrm{Re}) = T_{\pi,\pi}\mathbf{u}^*_+(\mathrm{Re})$.
   - إثبات التعدّدية الثلاثية ولا-استوائية $u_z^* \not\equiv 0$ وعدم تلاشي المطّ الدوّامي ثلاثي الأبعاد $(\boldsymbol{\omega}^* \cdot \nabla)\mathbf{u}^* \not\equiv 0$ **بانتظام لكل $\mathrm{Re} \in [17/4, 5]$** (**مبرهنة Lean 45**).

2. **شهادة الاستقرار الطيفي والأسي الليابونوفي اللانهائي الأبعاد (تبادل الاستقرار عند التشعّب ثلاثي الأبعاد):**
   - بناء وزن ليابونوف متناظر وموجب التحديد تماماً $\mathcal{P} = (P_{11}, \alpha I_{22})$ حيث $D_{11} P_{11} = S_{11} = S_{11}^T \succ 0$ معتمد بتحليل تشوليسكي للفترات و$\alpha = 5/4$.
   - إثبات قسرية الكتل الليابونوفية اللانهائية الأبعاد بشرط سيلفستر $C_{\mathrm{lyap},\mathrm{eff}}^2 < 4(h_{\min,\mathrm{eff}} - \varepsilon)(h_{\mathrm{tail},\mathrm{eff}} - \varepsilon)$ **بانتظام على كل فترة $I_j$** (**مبرهنة Lean 44**).
   - **النتيجة البرهانية الصارمة:** لكل $\mathrm{Re} \in [17/4, 5]$، كل قيمة ذاتية **حقيقية أو مركّبة** $\lambda \in \sigma(\mathcal{L}_{\mathbf{u}^*_\pm(\mathrm{Re})})$ للمؤثر الخطي اللانهائي الأبعاد على $\mathcal{H}_{G_{16}}$ تحقق $\mathrm{Re}(\lambda) \le -\mu_{\mathrm{cert}}(\mathrm{Re}) < 0$ (مما ينفي بالكامل أي تشعّب ثانوي ثابت أو تشعّب هوبف `Hopf` في كامل المتصل)، مع تضاؤل أسي صريح لطاقة ليابونوف $\mathcal{V}(\mathbf{v}(t)) \le e^{-2\mu_{\mathrm{cert}} t}\mathcal{V}(\mathbf{v}(0))$.

---

## 2. المعمارية الهندسية الصارمة (`ZERO-BLAS IEEE-754 C Kernels` + `45 Lean 4 Theorems`)

- **نوى الفترات الصارمة في C ([iv_kernels.c](ns_relay_lab/iv_kernels.c)):** مترجَمة بخيارات `-O2 -fno-fast-math -ffp-contract=off` (منع FMA وإلزام IEEE-754) مع إزاحة خارجية دقيقة `bump_up`/`bump_down` مدقّقة بت-بـ-بت ضد `libm nextafter`، ومتطابقة غرام الدقيقة $M_{\mathrm{cross}}^T M_{\mathrm{cross}} = P_{11}^T G_{12,\mathrm{raw}} P_{11} + \alpha(P_{11}^T G_{\mathrm{mix}} + G_{\mathrm{mix}}^T P_{11}) + \alpha^2 G_{21}$ مع تدقيق استقلالي ضد `150-bit mpmath.iv`.
- **الركيزة 15 في Lean 4 ([Basic.lean](ns_lean_proofs/NsRelayProofs/Basic.lean#L2232-L2938)):** المبرهنات `41–45` (يرتفع الإجمالي إلى **45 مبرهنة رسمية بصفر `sorry` وبالمسلّمات القياسية فقط**).
- **محرك المرحلة V ([stage_v_continuous_branch_and_stability_cap.py](ns_relay_lab/stage_v_continuous_branch_and_stability_cap.py)):** يولّد الشهادة الموقّعة بـ `SHA-256` (`out/g16_3d_ns_continuous_branch_stability_cert_128bit.json`) واللوحة السداسية (`V_continuous_branch_stability_cap.png`).

---

## 3. التحقق الشامل والرفع (`Verify & Upload`)
1. `lake build` وتدقيق `#print axioms` لجميع الـ **45 مبرهنة** في Lean 4 (مُنجَز ومُلتزَم بـ `83298fb`).
2. إتمام شهادة المرحلة V عبر كامل $[17/4, 5]$، وتحديث الورقة الأكاديمية `v6.0` و`walkthrough.md`، وبناء أرشيفات `v6.0`، واجتياز `bash verify_all.sh` برمز `0`.
3. تهيئة خطوة الرفع على GitHub / Zenodo (مع طلب ربط إضافة GitHub من المستخدم لإتمام الدفع المباشر بأمان).
