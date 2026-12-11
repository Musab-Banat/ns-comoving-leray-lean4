# ملخص الإنجاز الشامل للإصدار السابع (`Walkthrough v7.0.0`): الإغلاق الكامل للتشعّب على $\mathbb{T}^3$ عبر $[\mathrm{Re}_c, 10]$، طيف السرج ذو الطبقتين، تعايش 5 حلول بكسر التناظر (`Stage W`)، و `50` مبرهنة رسمية في Lean 4

يوثّق هذا الملخص الحصيلة الكاملة **للإصدار السابع (`v7.0.0` — المرحلة `W` والركيزتان 16–17 في Lean 4)**: إغلاق الفجوة الركنية عند نقطة التشعّب $\mathrm{Re}_c$ حتى التقاء المرحلة `V`، وتمديد شهادة الفرع المتصل الأملس $\mathbf{u}^*_\pm(\mathrm{Re})$ والاستقرار الليابونوفي اللانهائي الأبعاد داخل $\mathcal{H}_{G_{16}}$ حتى $\mathrm{Re} = 10$ عبر قطوعات غاليركين المتصاعدة، وإثبات طيف السرج ذي الطبقتين في الفضاء الكامل $\dot{H}^1_\sigma(\mathbb{T}^3)$، وبرهنة تعايش **5 حلول ثابتة ملساء متمايزة ثلاثية الأبعاد** عند $\mathrm{Re}=5$، مع رفع مكتبة **Lean 4** إلى **50 مبرهنة رسمية عبر 17 ركيزة بصفر `sorry` وصفر مسلّمات مخصّصة**.

---

## 1. الاستعراض البصري لشهادات `Stage W` و `Stage V` و `Stage U`

````carousel
![المرحلة W (الإغلاق الكامل على T^3 عبر [Re_c, 10]): (W1) لصق كراندال-رابينويتز عبر 50 فترة؛ (W2) تمديد الاستقرار الليابونوفي عبر 94 فترة ثنائية حتى Re=10 (min mu = 0.00256)؛ مؤشرات الانكماش kappa <= 0.51 < 1؛ (W3a) طيف السرج ذو الطبقتين (-0.029 في G16 مقابل +0.246 و +0.371 في sb3/sb1)؛ (W3b) تعايش 5 حلول ثابتة عند Re=5؛ ولوحة النتائج](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/W_full_t3_cr_and_symbreak_cap.png)
<!-- slide -->
![المرحلة V (شهادة الفرع المتصل الكامل والاستقرار الليابونوفي اللانهائي الأبعاد عبر Re في [17/4, 5]): تغطية كاملة بـ 22 فترة ثنائية ملتصقة بدقة، انكماش كانتوروفيتش المنتظم max kappa = 0.331 < 1، اللصق الحدودي الدقيق بهامش أدنى 2.51x، وتبادل الاستقرار اللانهائي الأبعاد](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/V_continuous_branch_stability_cap.png)
<!-- slide -->
![المرحلة U (البرهان الحاسوبي النقطي الصارم في T^3): حصر Re_c، وتلاشي أطياف فورييه الأسي، وهوامش كانتوروفيتش 52.5x و 25.7x و 11.2x، والمطّ الدوّامي |(omega*·∇)u*| بقمّة 8.64](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/U_g16_3d_ns_cap_bifurcation.png)
````

---

## 2. الركائز الأربع للبرهان اللانهائي الأبعاد في المرحلة `W`

تنفّذ المرحلة **W** ([stage_w_crandall_rabinowitz_and_full_t3_cap.py](file:///home/antigravity/ns_relay_lab/stage_w_crandall_rabinowitz_and_full_t3_cap.py) مع [stage_w_sym_basis.py](file:///home/antigravity/ns_relay_lab/stage_w_sym_basis.py) ونوى C في [iv_kernels.c](file:///home/antigravity/ns_relay_lab/iv_kernels.c) و [stage_w_fp_helper.c](file:///home/antigravity/ns_relay_lab/stage_w_fp_helper.c)) الشهادة الموقّعة [stage_w_full_t3_cap_cert_128bit.json](file:///home/antigravity/ns_relay_lab/out/stage_w_full_t3_cap_cert_128bit.json) ببصمة `SHA-256: 5061698ff64d3e049b0a19629b3fa39762792e4b6f8b02c92e67b7bed800b472` وثابت إبشتاين-زيتا الصارم $K_{\mathrm{quad}} \le 2.957369$:

1. **الركيزة W1 (إغلاق كراندال–رابينويتز ولحامه بالمرحلة V):**
   - استكمال وتري منزوع الشذوذ على مدى السعة $a \in [0, 785/512]$ عبر **50 فترة جزئية ملتصقة** ($\max \kappa_{\mathrm{W1}} = 0.03423 < 1$، $\max Z_1 = 0.02466$، $\max r^* = 5.99\times 10^{-5}$).
   - حصر نقطة التشعّب الحرجة $\mathrm{Re}_c \in [4.09775930, 4.09781327]$، ولحام النهاية $a_{\mathrm{join}} = 785/512$ ($\mathrm{Re}_{\mathrm{join}} \in [4.260670, 4.260742]$) داخل فترة البداية $I_0 = [17/4, 273/64]$ للمرحلة `V` بمسافة إجمالية $1.799\times 10^{-3} < R_{\mathrm{uniq}}(I_0) = 4.725\times 10^{-3}$ (**هامش أمان $2.63\times$**).

2. **الركيزة W2 (تمديد الفرع والاستقرار الليابونوفي داخل $\mathcal{H}_{G_{16}}$ إلى $\mathrm{Re}=10$):**
   - **72 فترة ثنائية إضافية** على $[5, 10]$ (ليصبح المجموع **94 فترة** على $[17/4, 10]$ بالإضافة إلى **50 فترة CR** على $[\mathrm{Re}_c, \mathrm{Re}_{\mathrm{join}}]$) عبر ثلاثة قطوعات غاليركين متدرّجة: `K_cut = 8.5` ($d_{\mathrm{fin}} = 318$ على $[5,6]$)، ثم `K_cut = 9.5` ($d_{\mathrm{fin}} = 459$ على $[6,8]$)، ثم `K_cut = 10.5` ($d_{\mathrm{fin}} = 609$ على $[8,10]$).
   - **لحاما أبعاد معتمدان بين الفضاءات:** عند $\mathrm{Re}=6$ ($0.01420 < 0.02891$) وعند $\mathrm{Re}=8$ ($0.01906 < 0.02754$).
   - **الانكماش والاستقرار عبر كامل المتصل:** $\max \kappa_{\mathrm{W2}} = 0.50707 < 1$، ومعدّل التضاؤل الليابونوفي الموحّد داخل $\mathcal{H}_{G_{16}}$ يحقق $\mu_{\mathrm{cert}}(\mathrm{Re}) \ge 0.0025576$ على $[17/4, 10]$ (و $\mu_{\mathrm{cert}} \ge 0.02401$ على $[5, 10]$، أدنى هامش سيلفستر $13.16\times$).

3. **الركيزة W3a (مبرهنة الطيف ذي الطبقتين: جاذب داخل $\mathcal{H}_{G_{16}}$ وسرج غير مستقر في $\dot{H}^1_\sigma(\mathbb{T}^3)$):**
   - بالاعتماد على تفكيك كلاين $\langle T_{\pi,\pi}, S_{180}, Q_{\mathrm{bridge90}} \rangle \cong C_2^3$، تقع جميع أنماط غولدستون الصفرية للإزاحة الأفقية داخل $(-1,-1,\pm 1)$ ويساوي مسقطها الصفر تماماً في القطاعين المتعامدين $(+1,+1,-1)$ و $(+1,-1,+1)$.
   - عند $K_{\mathrm{cut}} = 9.5$ مع تمرير ريبة الفرع $u_+^*$ بالكامل، تثبت شهادة كانتوروفتش قيماً ذاتية حقيقية موجبة معزولة للمؤثر الخطي الكامل $\mathcal{L}_{\mathbf{u}^*_+(\mathrm{Re})}$:
     - `sb3_Re_17_4` في $(+1,+1,-1)$ عند $\mathrm{Re}=17/4$: $\lambda^* \in [0.04213, 0.04433] > 0$ ($\kappa = 0.0219$).
     - `sb3_Re_5_1` في $(+1,+1,-1)$ عند $\mathrm{Re}=5$: $\lambda^* \in [0.24575, 0.26759] > 0$ ($\kappa = 0.2720$).
     - `sb1_Re_5_1` في $(+1,-1,+1)$ عند $\mathrm{Re}=5$: $\lambda^* \in [0.37074, 0.38788] > 0$ ($\kappa = 0.1769$).

4. **الركيزة W3b (تفرّع كسر التناظر الثانوي داخل $G_8^{(3)}$ وتعايش 5 حلول عند $\mathrm{Re}=5$):**
   - داخل الزمرة المكسورة $G_8^{(3)} = \langle P_{\mathrm{inv}}, S_{180}\rangle$ ($K_{\mathrm{cut}} = 9.5$, $d_{\mathrm{fin}} = 930$, $M_k = 1{,}860$)، تُعتمد سلالة ثابتة ثلاثية الأبعاد $\mathbf{u}^*_{\mathrm{sb},\pm}$ بمعامل انكماش $\kappa = 0.01808 < 1$ ($r^* = 1.759\times 10^{-4}$، $R_{\mathrm{uniq}} = 9.716\times 10^{-3}$، $\|\mathbf{u}^*_{\mathrm{sb},\pm}\|_{\dot{H}^1} \approx 8.7648$).
   - يكسر هذا الزوج تناظر $Q_{\mathrm{bridge90}}$ بمكوّنة فردية معتمدة $\|P_{(-1)}\mathbf{u}^*_{\mathrm{sb},\pm}\|_{\dot{H}^1} \ge 2.99966$ (ومسافة $\ge 6.0001$ بين التوأمين)، ويحقق استقراراً خطياً داخلياً تشخيصياً في $G_8^{(3)}$ (أعلى قيمة ذاتية $\approx -0.40094$)، ممّا يثبت تعايش **5 حلول ثابتة ملساء متمايزة مثنى مثنى**: $\{\mathbf{u}_{\mathrm{lam}}, \mathbf{u}^*_+, \mathbf{u}^*_-, \mathbf{u}^*_{\mathrm{sb},+}, \mathbf{u}^*_{\mathrm{sb},-}\}$ عند $\mathrm{Re}=5$.

---

## 3. الركيزتان 16–17 في Lean 4: رفع المكتبة الرسمية إلى `50` مبرهنة بصفر `sorry`

أُضيفت المبرهنات الخمس الجديدة (`46–50`) عبر [Basic.lean](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L2960-L3306) و [VerifiedInterval.lean](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/VerifiedInterval.lean#L1-L394) (الالتزام `bc4423c`) واجتازت `lake build` وفحص `#print axioms` لجميع الـ **50/50** بالمسلّمات القياسية فقط `[propext, Classical.choice, Quot.sound]`:
- **المبرهنة 46** [`crandall_rabinowitz_blowup_chord_and_junction_weld`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L2960-L3170): استكمال وتر كراندال–رابينويتز منزوع الشذوذ وتفرّده ولحامه داخل كرة تفرد المرحلة `V`.
- **المبرهنة 47** [`complementary_sector_eigenpair_and_saddle_cap`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L3176-L3235): حصر كانتوروفتش للزوج الذاتي غير المستقر في القطاعات المتعامدة الخالية من أنماط غولدستون.
- **المبرهنة 48** [`secondary_symmetry_breaking_branch_separation_cap`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L3238-L3306): مبرهنة الفصل بالانعكاس المتساوي القياس لإثبات التمايز التام للحلول الخمسة.
- **المبرهنة 49** [`verified_qiv_arithmetic_and_epstein_prefix_kernel`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/VerifiedInterval.lean#L254-L276): سلامة حساب الفترات المنطقية (`QIv`) وسقف مجموع إبشتاين–زيتا داخل نواة Lean عبر `by decide`.
- **المبرهنة 50** [`verified_laminar_instability_witness_3d_ns_kernel`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/VerifiedInterval.lean#L366-L394): التحقق النووي الصرف (`by decide`) من شاهد عدم الاستقرار ثلاثي الأبعاد المكوَّن من 12 نمطاً متباعد-حرّاً داخل $G_{16}$ عند $\mathrm{Re}=17/4$.

---

## 4. الأمانة العلمية وحدود النطاق

- **نطاق البرهان:** تثبت المراحل `U–W` إغلاق التشعّب الكامل، والاستقرار في $\mathcal{H}_{G_{16}}$، وطيف السرج في $\dot{H}^1_\sigma(\mathbb{T}^3)$، وتعايش الحلول الخمسة لمعادلة نافييه–ستوكس **الثابتة القسرية على $\mathbb{T}^3$**، **ولا تدّعي حلّ مسألة الألفية لكلاي**؛ كما أن **المسار الرابع (`Track 4`: الحل الذاتي المتشابه بدون قوة خارجية $f \equiv 0$ على $\mathbb{R}^3$، المراحل `R–T`) لا يزال مفتوحاً بالكامل** ويتطلب موارد عناقيد `GPU` خارجية ($\ge 128^3$ Newton–GMRES). كما أن الفضاءات الدالية الكاملة لسوبوليف تبقى خارج Lean 4.
- **الورقة البحثية والتحقق الشامل:** [navier_stokes_orthogonal_relay_preprint.pdf](file:///home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/navier_stokes_orthogonal_relay_preprint.pdf) و [verify_all.sh](file:///home/antigravity/ns_relay_lab/verify_all.sh).
