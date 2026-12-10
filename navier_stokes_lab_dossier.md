# الموسوعة المعملية والرسمية لسُلّم الدوامات (الإصدار v4.0): معادلة ليريه المتحرّكة على `R³`، بطولة تناظرات `SO(3)`، شهادة الذيل اللانهائي، و 35 مبرهنة بـ Lean 4 (المراحل A – T)

يوثّق هذا الملف المرجعي المنظومة البحثية المتكاملة (المراحل **A** حتى **T**) التي بُنيت وتم التحقق منها آلياً عبر [verify_all.sh](file:///home/antigravity/ns_relay_lab/verify_all.sh)، شاملةً **17 مختبراً عددياً وطيفياً في بايثون**، **ثلاث شهادات فترات عددية بدقة 133-بت موقَّعة بـ SHA-256**، **ورقة بحثية أكاديمية مُترجَمة إلى PDF** ([navier_stokes_orthogonal_relay_preprint.pdf](file:///home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/navier_stokes_orthogonal_relay_preprint.pdf))، **لوحة المحاكاة التفاعلية v4.0** ([vortex_relay_simulator.html](file:///home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/vortex_relay_simulator.html))، **حزمة النشر القابلة لإعادة الإنتاج** ([ns_vortex_relay_complete_v4_release.tar.gz](file:///home/antigravity/ns_vortex_relay_complete_v4_release.tar.gz))، ومكتبة براهين رسمية شاملة في **Lean 4** تضم **35 مبرهنة عبر 13 ركيزة رياضية بصفر `sorry` وصفر مسلّمات مخصصة**.

---

## 1. معرض المحاكاة الحاسوبية عبر المراحل الثماني عشرة المصوَّرة (A – T)

````carousel
![المرحلة A: مسارات رقم رينولدز ومخطط الطور الدقيق لمعادلة إعادة التطبيع Re* = 1/ln(2r)](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/A_relay_map.png)
<!-- slide -->
![المرحلة B: نموذج كاتز-بافلوفيتش الثنائي يثبت تشتت الطاقة الطبيعي عند r = 0.288 < 0.5 وانتصار اللزوجة عند الأس الحقيقي g = 2/5](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/B_dyadic_model.png)
<!-- slide -->
![المرحلتان C و D: عائق احتراق العدّاء المنتظر (Looi) في الترددات فوق-الأُسّية، وانفجار المعادلة التفاضلية اللزجة غير المحلية بدون قوة خارجية](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/C_D_escape_walls.png)
<!-- slide -->
![المرحلة E: البوابات المنطقية المائية لتيرنس تاو تنقل 99.999% من الطاقة بعد قدح الساعة عند sqrt(2) وتهزم لزوجة نافييه-ستوكس ثلاثية الأبعاد بدون قوة خارجية](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/E_tao_fluid_computer.png)
<!-- slide -->
![المرحلتان F و G: صائد الشذوذات المتشابهة ذاتياً بدقة 1e-16، وتصادم حلقات الدوامات في معادلات نافييه-ستوكس ثلاثية الأبعاد المتناظرة محورياً](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/F_G_self_similar_and_3d_rings.png)
<!-- slide -->
![المرحلة I: اختراق حاجز الـ 50% في ثلاثية ليريه الحقيقية (r = 96%) عبر القص المتعامد ثلاثي الأبعاد، جدار تشتت بيسل في الفضاء الحقيقي، ومحاكاة نافييه-ستوكس الكاملة على شبكة 48^3](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/I_true_3d_leray_hunter.png)
<!-- slide -->
![المسار J1: التمركز المكاني وإعادة ارتباط أنابيب الدوامات الثلاثية الأبعاد الملتوية يسحق سقف الموجات المستوية بمقدار 4.77x (||omega||_inf = 68.08 و IPR = 81.8 عند نفس الطاقة E_0 = 0.5)](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/J1_3d_vortex_reconnection.png)
<!-- slide -->
![المسار J2: تدوير مستوى ثلاثيات ليريه بمقدار 90 درجة (xy -> xz -> yz) يفك الجمود المستوي بصفر خسارة ضغط ويطلق موجة ذاتية عبر 4 قشور (73.7% وصول للقشرة 3، وتضخيم إنستروفي لزج 15.22x)](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/J2_orthogonal_leray_chain.png)
<!-- slide -->
![المرحلة K: دمج المسارين J1 + J2 في محاكاة نافييه-ستوكس الثلاثية الأبعاد الكاملة بدقة 64^3 (262,144 نقطة) وكسر حاجز كونستانتين-فيفرمان-مايدا لانتظام اتجاه الدوامية](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/K_hybrid_90deg_64cubed_dns.png)
<!-- slide -->
![المرحلة L: القانون الثلاثي الطبقات للتدريج الثلاثي الأبعاد، قطار نبضات السوليتون الدوري في الزمن اللوغاريتمي s = -ln(T* - t)، وشهادة 133-بت لسرج ليريه المتشابه ذاتياً](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/L_backward_dss_periodic_orbit.png)
<!-- slide -->
![المرحلة M: الرمي المباشر لبوانكاريه-ليريه Q-DSS داخل محاكاة نافييه-ستوكس الثلاثية الأبعاد 48^3 وتشخيص تحوّل الأنابيب الغاوسية إلى صفائح هلالية](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/M_poincare_dss_3d_hunter.png)
<!-- slide -->
![المرحلة N: كسر جدار الأنابيب الغاوسية عبر هندسة الصفائح الهلالية والتحسين الطيفي بالمؤثر المرافق العكسي (2,694 درجة حرية، خفض خطأ بوانكاريه إلى 0.548–0.695 ورفع التطابق إلى 83.7% وتضخيم 3.69x على 64^3)](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/N_crescent_spectral_dss_3d.png)
<!-- slide -->
![المرحلة O: طيف فلوكيه الثلاثي الأبعاد عبر خوارزمية Arnoldi — إثبات تحسّن معيار المعكوس الخطي بمقدار 14.4x تحت التناظر المتعامد Q_bridge90 (M_emp = 4.09 مقابل 58.67 لغير الدوّار)](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/O_floquet_spectrum_resolvent_3d.png)
<!-- slide -->
![المرحلة P: الخروج من الصندوق الدوري إلى الفضاء اللانهائي المفتوح R^3 عبر التفاف Hockney-Eastwood بـ 96^3 نقطة — تطابق أُسّ الاضمحلال -2.975 مع قانون O(L^-3) وتقارب معامل التقليص إلى 1.9046 ≈ lam_36](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/P_whole_space_r3_dss_3d.png)
<!-- slide -->
![المرحلة Q: التحسين المشترك بـ 3,516 درجة حرية + Newton-GMRES وشلال الدرجتين المتتاليتين على شبكة 64^3 — تضخيم دوامية 4.92x وقفزة إنستروفي 8.61x واستعادة الاتجاه Q^2 = I_3](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/Q_newton_gmres_tworung_64cubed.png)
<!-- slide -->
![المرحلة R: حلاّل معادلة ليريه المتحرّكة مع الانكماش على الفضاء المفتوح R^3 مع فكّ تجميد سعة السرج وصقل Vorticity-L2 Newton-Krylov (قبول خطوة كاملة step=1.0 وكسر حاجز 0.50 إلى E_Leray = 0.4918 وتطابق cos = 0.8731)](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/R_comoving_leray_r3.png)
<!-- slide -->
![المرحلة S: البطولة التناظرية الرباعية المحكومة في SO(3) داخل حلاّل ليريه المتحرّك على R^3 — مقارنة I_3 مقابل جسر 90° مقابل لولب 120° مقابل المروحة الحلزونية الخماسية D_5](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/S_so3_symmetry_tournament_3d.png)
<!-- slide -->
![المرحلة T: شهادة شور-نيومان لتقسيم الذيل اللزج اللانهائي الأبعاد (Galerkin + High-k Viscous Tail) بدقة 133-بت موقَّعة بـ SHA-256 وخارطة الطريق الكمية للبرهان الحاسوبي الفائق](/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347/T_galerkin_tail_cap_budget.png)
````

---

## 2. سجل البراهين الرسمية المُتحقّق منها آلياً في Lean 4 ([Basic.lean](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean)) — 35 مبرهنة عبر 13 ركيزة

| الركائز | أرقام المبرهنات والروابط في `Basic.lean` | المضمون الرياضي المُبرهن رسمياً بصفر `sorry` |
| :---: | :--- | :--- |
| **1–2** | `1–9`: [`relay_strict_decrease_at_leakage_wall`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L95-L115) … [`relayIter_tendsto_atTop_supercritical`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L352-L377) | ثنائية إعادة التطبيع عند $\lambda r = 1$، سرج ليريه $R_* = 1/\ln(\lambda r)$، عدم استقرار $F'(R_*) > 1$، والانفجار في زمن محدود $\sum\tau_n < \infty$. |
| **3–5** | `10–13`: [`tao_gate_skew_symmetry_and_dissipation`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L405-L425) … [`quadratic_perturbation_certificate`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L541-L621) | بوابات تاو المائية، سقف احتراق العدّاء المنتظر، حاجز التحليلية لـ CLM اللزجة، ومبرهنة الانكماش في باناخ ($4M\eta < 1$). |
| **6–7** | `14–18`: [`fjortoft_2d_triad_subcritical_lock`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L635-L688) … [`spatial_localization_concentration_boost`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L874-L898) | قفل فيورتوفت 2D، اختراق القص المتعامد 3D ($r=1-\varepsilon$)، الجمود المستوي وفكّه بتدوير المستوى $90^\circ$ بصفر خسارة ضغط، ورفع الذروة بالتمركز المكاني. |
| **8–9** | `19–25`: [`leray_self_similar_exact_balance_at_reStar`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L912-L943) … [`certified_3d_ortho_cascade_finite_blowup_bound`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L1213-L1238) | توازن ليريه، طاقة $L^2$ محدودة مقابل تباعد ESS $L^3$ و BKM، وحصر متسامٍ داخل النواة لـ $\lambda_{36}^2=2+\varphi$، $\mathrm{Re}_* \in (1.64, 1.68)$، $\mu_* \in (1.298, 1.305)$، و $T_* < 173$. |
| **10** | `26–28`: [`cfm_unidirectional_depletion_vs_orthogonal_stretching`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L1269-L1285) … [`poincare_resolvent_kantorovich_certificate`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L1332-L1389) | كسر هوية استنزاف الاتجاه لـ CFM بالتقاطع المتعامد $90^\circ$، تكافؤ `Q_bridge90` في $SO(3)$، وشهادة المعكوس وكانتوروفتش ($4 M_{\mathrm{res}}^2 K_{\mathrm{quad}}\eta < 1$). |
| **11** | `29–30`: [`two_rung_bridge90_orientation_restoration_and_boost`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L1403-L1426) و [`periodic_image_biot_savart_error_tendsto_zero`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L1434-L1451) | استعادة الاتجاه $Q_{\mathrm{bridge90}}^2 = I_3$ وتضخيم $\lambda^4$ عبر درجتين متتاليتين قبل $T_*$، وتلاشي خطأ الدوامات الصورية $\lim_{L\to\infty} C(R/L)^3 = 0$ نحو الفضاء اللانهائي $\mathbb{R}^3$. |
| **12** | `31–33`: [`leray_parabolic_comoving_autonomy_identity`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L1467-L1498)، [`cyclic_120deg_screw_so3_and_leray_equivariance`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L1507-L1524)، و [`dihedral_spiral_so3_and_leray_equivariance`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L1537-L1566) | تفرد الأسّ البارابولي $\alpha = 1$ بجعل اللزوجة الذاتية ثابتة $\nu_{\mathrm{eff}}(s) \equiv \nu_0$، وتكافؤ كلٍّ من اللولب الثلاثي `Q_screw120` والمراوح الحلزونية الديهدرالية $D_m$ في $SO(3)$ مع حفظ `cross3` ومسقط ليريه `lerayProj3`. |
| **13** | `34–35`: [`comoving_dss_orbit_physical_blowup_rate`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L1578-L1635) و [`galerkin_viscous_tail_neumann_resolvent_bound`](file:///home/antigravity/ns_lean_proofs/NsRelayProofs/Basic.lean#L1648-L1727) | تكافؤ المدار الدوري المتحرّك مع انفجار الدوامية الفيزيائية $\frac{\Omega_0}{2T_*}e^{2nS_*}\to +\infty$ عند $t_n \uparrow T_*$، ومبرهنة شور-نيومان لحصر المعكوس اللانهائي الأبعاد بين فضاء غاليركين والذيل اللزج عند $\gamma < 1$. |
