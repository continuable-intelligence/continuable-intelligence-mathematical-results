import CommutingDilation.Main
import CommutingDilation.Reflect

set_option autoImplicit false

/-!
# The pair of `437 × 437` matrices at the angle `181 / 437`

The angle and the bound `2.591046794` are those of D. Shchukin and P. van Loock,
arXiv:2611.23265v1. The certificate is a list of integers: approximations of `cos` and `sin` with
the scale `10¹⁴` and a positive sequence.
-/

namespace CommutingDilation

/-! ## The trigonometric base point -/

/-- The Taylor polynomial of `cos` of degree 14. -/
noncomputable def cosPoly (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
    x ^ 12 / 479001600 - x ^ 14 / 87178291200

/-- The Taylor polynomial of `sin` of degree 15. -/
noncomputable def sinPoly (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
    x ^ 13 / 6227020800 - x ^ 15 / 1307674368000

theorem taylor_sum (x : ℝ) : ∑ m ∈ Finset.range 16, ((x : ℂ) * Complex.I) ^ m / m.factorial =
    (cosPoly x : ℂ) + (sinPoly x : ℂ) * Complex.I := by
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h : ∀ m, Complex.I ^ (m + 2) = -Complex.I ^ m := fun m => by
    rw [pow_add, h2]
    ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, h, pow_zero, pow_one,
    Nat.factorial, cosPoly, sinPoly]
  push_cast
  ring

theorem norm_exp_sub (x : ℝ) (hx : |x| ≤ 0.54) :
    ‖Complex.exp (x * Complex.I) - ((cosPoly x : ℂ) + (sinPoly x : ℂ) * Complex.I)‖ ≤ 1e-16 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound (x := (x : ℂ) * Complex.I) (by rw [hn]; linarith) (n := 16)
    (by norm_num)
  rw [taylor_sum, hn] at h
  refine h.trans ?_
  have h1 : |x| ^ 16 ≤ 0.54 ^ 16 := pow_le_pow_left₀ (abs_nonneg x) hx 16
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  norm_num [Nat.factorial]

theorem cos_sub_le (x : ℝ) (hx : |x| ≤ 0.54) : |Real.cos x - cosPoly x| ≤ 1e-16 := by
  refine le_trans ?_ (norm_exp_sub x hx)
  have h := Complex.abs_re_le_norm
    (Complex.exp (x * Complex.I) - ((cosPoly x : ℂ) + (sinPoly x : ℂ) * Complex.I))
  simpa [Complex.exp_ofReal_mul_I_re] using h

theorem sin_sub_le (x : ℝ) (hx : |x| ≤ 0.54) : |Real.sin x - sinPoly x| ≤ 1e-16 := by
  refine le_trans ?_ (norm_exp_sub x hx)
  have h := Complex.abs_im_le_norm
    (Complex.exp (x * Complex.I) - ((cosPoly x : ℂ) + (sinPoly x : ℂ) * Complex.I))
  simpa [Complex.exp_ofReal_mul_I_im] using h

theorem angle_sub_le : |75 * Real.pi / 437 - 0.53917494054744735214| ≤ 1e-18 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]
  constructor <;> linarith

theorem cos_angle : |Real.cos (75 * Real.pi / 437) - 0.85813258214447| ≤ 0.6e-14 := by
  have h1 := cos_sub_le 0.53917494054744735214 (by rw [abs_le]; norm_num)
  have h2 := (Real.abs_cos_sub_cos_le _ _).trans angle_sub_le
  have h3 : |cosPoly 0.53917494054744735214 - 0.85813258214447| ≤ 0.5e-14 := by
    rw [cosPoly, abs_le]
    norm_num
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem sin_angle : |Real.sin (75 * Real.pi / 437) - 0.51342815608619| ≤ 0.6e-14 := by
  have h1 := sin_sub_le 0.53917494054744735214 (by rw [abs_le]; norm_num)
  have h2 := (Real.abs_sin_sub_sin_le _ _).trans angle_sub_le
  have h3 : |sinPoly 0.53917494054744735214 - 0.51342815608619| ≤ 0.5e-14 := by
    rw [sinPoly, abs_le]
    norm_num
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ## The certificate -/

/-- The predicate `P` holds for all consecutive triples of the list. -/
def chkTriples {X : Type} (P : X → X → X → Bool) : List X → Bool
  | x :: y :: z :: l => P x y z && chkTriples P (y :: z :: l)
  | _ => true

theorem chkTriples_spec {X : Type} (P : X → X → X → Bool) (d : X) :
    ∀ (L : List X), chkTriples P L = true → ∀ i, i + 2 < L.length →
      P (L.getD i d) (L.getD (i + 1) d) (L.getD (i + 2) d) = true
  | x :: y :: z :: l, h, 0, _ => by
    rw [chkTriples, Bool.and_eq_true] at h
    exact h.1
  | x :: y :: z :: l, h, i + 1, hi => by
    rw [chkTriples, Bool.and_eq_true] at h
    exact chkTriples_spec P d (y :: z :: l) h.2 i (by simpa using hi)
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | [_, _], _, i, hi => by simp at hi

/-- The test of a triple: positivity, the rounding of the powers of the base point, the
supersolution inequality. -/
def tripleTest (x y z : ℤ × ℤ × ℤ) : Bool :=
  decide (0 < x.2.2) && decide (0 < y.2.2) &&
  decide (x.1 * (-85813258214447) - x.2.1 * 51342815608619 - 10 ^ 14 * y.1 ≤ 10 ^ 14) &&
  decide (-10 ^ 14 ≤ x.1 * (-85813258214447) - x.2.1 * 51342815608619 - 10 ^ 14 * y.1) &&
  decide (x.1 * 51342815608619 + x.2.1 * (-85813258214447) - 10 ^ 14 * y.2.1 ≤ 10 ^ 14) &&
  decide (-10 ^ 14 ≤ x.1 * 51342815608619 + x.2.1 * (-85813258214447) - 10 ^ 14 * y.2.1) &&
  decide ((x.2.2 + z.2.2) * 10 ^ 23 + 2 * (y.1 + 1100) * 10 ^ 9 * y.2.2 ≤
    2591046794 * 10 ^ 14 * y.2.2)

/-- The certificate: the integers `(c, s, a)`. -/
def certList : List (ℤ × ℤ × ℤ) :=
  [(100000000000000, 0, 10000000000), (-85813258214447, 51342815608619, 2955233970),
   (47278305707587, -88117885865583, 2729114618), (4671149101912, 99890842253270, 1535471406),
   (-55295236188398, -83321286925186, 1105915328), (90230138519365, 43110579940151, 2553043944),
   (-99563607321354, 9332100361612, 901910823), (80647412357218, -59126938700434, 1579799102),
   (-38848737097384, 92145404800990, 643288382), (-13972678200358, -99019009608808, 586810022),
   (62829557944478, 77797471992999, 1041149996), (-93859503387423, -34502081442521, 802558457),
   (98258238056816, -18582751517741, 2544871285), (-74777687693900, 66395010529057, 790230756),
   (30080102398302, -95368692135877, 684486155), (23152255809450, 97282953547545, 571516628),
   (-69815512518767, -71594652116914, 531702188), (96669676253488, 25592453830100, 1548569836),
   (-96095285278185, 27671215139640, 486719826), (68255314321869, -73083596427809, 647973619),
   (-21048932970031, 97759615490361, 307657281), (-32129763919952, -94697826112579, 278697942),
   (76192127522673, 64766964600550, 593552109), (-98636130340272, -16459459028080, 354743387),
   (93093626920599, -36518168447616, 1025414905), (-61137218560863, 79134319398358, 392962762),
   (11834051536930, -99297307235500, 473263004), (40826848155630, 91286189917627, 721271451),
   (-81903748794152, -57374000500788, 806640276), (99741702724445, 7182808477771, 2690108500),
   (-89279461018676, 45046396528630, 797236682), (53485526108401, -84494369616605, 799106274),
   (-2515884234839, 99968346622903, 418472677), (-49167601638763, -87077821223845, 306232590),
   (86900526139084, 49480284525762, 676124733), (-99976744132127, 2156532573174, 270526331),
   (84686077053915, -53181466256755, 565748485), (-45367019815796, 89116965349103, 237134071),
   (-6824241336458, -99766876919055, 263838311), (57079227494260, 82109450056973, 482493265),
   (-91138848416464, -41154711872651, 435517459), (99339203156327, -11477051723594, 1439804044),
   (-79353565408962, 60852375934598, 434502464), (36852556817198, -92961761257171, 375598566),
   (16104805928626, 98694656522029, 261855646), (-64492674210133, -76424439633050, 218538978),
   (94581724170061, 32469946920477, 586272334), (-97834644161327, 20697400847124, 191507109),
   (73328467464629, -67992174985720, 284652144), (-28016450098911, 95995200525105, 128577806),
   (-25244810132829, -96761043614449, 120544841), (71343238308973, 70072407890616, 244622150),
   (-97199104484426, -23501789026061, 164239869), (95476198717728, -29737106086719, 500210399),
   (-66663369393539, 74538548289462, 176664932), (18935819906528, -98190807739154, 193078299),
   (34164481330716, 93982914486640, 250488057), (-77571129070436, -63108794432613, 284792087),
   (98968145247434, 14328510958325, 929254441), (-92284450992023, 38517270218708, 283617883),
   (59416443195705, -80434360058197, 329083177), (-9689920650718, 99529419961049, 177992989),
   (-42785969938154, -90384516242836, 166599745), (83121990375885, 55594376657638, 396237379),
   (-99873406530338, -5030175745026, 201349053), (88287258091001, -46961261256198, 527655755),
   (-51650938981834, 85628152510110, 234126102), (359449186335, -99999353979325, 320832591),
   (51034028864996, 85997255176004, 594859694), (-87947375120644, -47594739303717, 613314976),
   (99906987345217, -4312062105621, 2073056953), (-83519506929008, 54995381281845, 615815100),
   (43434632935628, -90074594985198, 551200257), (8974159497913, 99596508278685, 333546942),
   (-58836670260669, -80859422658324, 253169408), (92005168053228, 39179702034312, 620339740),
   (-99068594603636, 13616664909614, 212670645), (78022809740055, -62549509672478, 352079491),
   (-34839235773164, 93734879584614, 150179168), (-18229443032124, -98324398837413, 141684309),
   (66125793813588, 75015860939690, 268588027), (-95259953351090, -30422710062521, 199027907),
   (97365545674678, -22802423456123, 626290376), (-71845140892343, 69557715101630, 204137679),
   (25939766862281, -96577059880339, 195965908), (27325622656833, 96194128440443, 201952959),
   (-72837781120708, -68517571771129, 216933851), (97683323724741, 21400193132013, 676152407),
   (-94812704520024, 31789165789599, 214032386), (65040418174997, -75958830978508, 284275307),
   (-16813899464508, 98576329738926, 152750539), (-36183308248205, -93224289775870, 162875131),
   (78914050939631, 61421271268978, 387133768), (-99254128352407, -12190898449418, 229200699),
   (91432351963468, -40498456938858, 661718280), (-57668032211499, 81696989301036, 275293155),
   (7541282814220, -99715239825796, 369091457), (44725191223402, 89440803160695, 625371620),
   (-84301570477107, -53788894904929, 691878368), (99958657481305, 2875203390233, 2333846267),
   (-87253991227147, 48854283486026, 689463727), (49792328107020, -86722108263596, 655755752),
   (1797153048223, 99983849900478, 356598000), (-52876719278581, -84876690312088, 255389128),
   (88953318251491, 45687056942300, 575209965), (-99790762084361, 6465586023134, 211670106),
   (82314090431743, -56783717000518, 395691608), (-41482043853769, 90990329363697, 162165470),
   (-11119903622013, -99379815573572, 159025815), (60566747070480, 79571786138684, 285244892),
   (-92828694489351, -37186469036501, 234529943), (98751907528014, -15749944748428, 757855333),
   (-76655764308062, 64217550547703, 232315492), (32809710395856, -94464400192559, 200251409),
   (20345601305245, 97908408768235, 155141464), (-67728157162560, -73572391067325, 138598456),
   (95893875474343, 28361323074057, 391713981), (-96851160782716, 24896840262177, 125091364),
   (70328397897979, -71090902716897, 174708472), (-23851018589837, 97113999568687, 81847123),
   (-29393725559433, -95582471707612, 76403998), (74298445816162, 66930866939721, 161035174),
   (-98122108755655, -19288643636689, 101552410), (94105111287740, -33826439799688, 301382604),
   (-63387215529027, 77343783896811, 112111150), (14684158586004, -98916002176701, 131230904),
   (38185305680975, 92422304829790, 189373954), (-80220268513986, -59705180005961, 214819825),
   (99493946639484, 10047615742041, 711892345), (-90537726160983, 42460807123735, 213146973),
   (55892798824543, -82921619856099, 226338281), (-5389137396190, 99854680401698, 120292504),
   (-46643610045896, -88455489608541, 98310682), (85441940454639, 51958395003563, 226146375),
   (-99997415925651, -718893728439, 101197455), (86180141017468, -50724582740618, 238450646),
   (-47910557956137, 87775728059254, 105645120), (-3952919395704, -99921841597578, 136511136),
   (54694815812225, 83716647826267, 258853971), (-89917887650018, -43758124737689, 251032210),
   (99628122407947, -8616102684361, 843027953), (-81070388222256, 58545641626794, 253506822),
   (39510160753291, -91863742560650, 224858014), (13260475685926, 99116899591257, 151427288),
   (-62268653234947, -78247139400149, 127337217), (93609044688401, 35175939966479, 337091740),
   (-98389289226122, 17875899014562, 114986540), (75253064949542, -65855722725519, 187112644),
   (-30764924652749, 95149983768318, 88215077), (-22452296486055, -97446879798703, 95735352),
   (69299018970052, 72094701398847, 202829270), (-96483195691644, -26286744741951, 148687389),
   (96291728734789, -26979677115681, 469343401), (-68778943945034, 72591024719358, 163525576),
   (21751176794655, -97605769850190, 179301346), (31448156930078, 94926357908127, 223052296),
   (-75724553014840, -65313031400352, 258345918), (98515255490643, 17168122658407, 837596649),
   (-93353748134775, 35847980545489, 261585236), (61704530388875, -78692762878737, 328582182),
   (-12547587850460, 99209667064937, 184286388), (-40169542465276, -91577332665519, 195159465),
   (81489174249038, 57961318827392, 478170246), (-99687488565019, -7899659714179, 264488047),
   (89600989690556, -44403408050210, 734453643), (-54091568726695, 84107682126461, 322360244),
   (3234485396812, -99947676832523, 449536259), (48540334115746, 87429033872807, 813328869),
   (-86542569902613, -50103728350813, 868251798), (99989663836149, -1437750303311, 2939167007),
   (-85066206928331, 52571289111331, 869541032), (46006503773140, -88788521840229, 793225643),
   (6106847171763, 99813357911762, 455872956), (-56487472837674, -82517667274432, 332283588),
   (90840634678254, 41808839869731, 780486572), (-99419143962511, 10762611846678, 271995730),
   (79788978768031, -60280335658948, 465098744), (-37519900791250, 92694428336419, 190901803),
   (-15394880072431, -98807882618525, 172789094), (63941597167970, 76886098558906, 310004172),
   (-94345855695952, -33149049956211, 234002984), (97980908358023, -19993538889787, 737852744),
   (-73815364084310, 67463264263609, 231898360), (28705829609183, -95791311435064, 205359995),
   (24548548714055, 96940026593944, 182298416), (-70837648600966, -70583479233365, 177480500),
   (97027639899924, 24199939988593, 529007890), (-95687509732445, 29049965253060, 166635956),
   (67197499711431, -74057383376224, 221653262), (-19641218149600, 98052141993944, 109787117),
   (-33487961217073, -94226092211895, 105937349), (77115439409521, 63664817636409, 235654028),
   (-98862581070323, -15039616488282, 141201986), (92558964533165, -37852847773305, 409398780),
   (-59993145400604, 80005140490738, 161698867), (10405181014013, -99457187814991, 203587023),
   (42135095698133, 90689766294273, 323437439), (-82720177954699, -56190498833375, 361893167),
   (99834664109299, 5748029417467, 1212962034), (-88622578244578, 46325356180868, 359035077),
   (52265179701341, -85254624453968, 353686935), (-1078328982135, 99994185864014, 187674097),
   (-50414481233660, -86361913375872, 136632920), (87602946899164, 48225757584334, 304113747),
   (-99935404818429, 3593725612436, 118514820), (83912707069819, -54393543662971, 239840227),
   (-44081051166683, 89760018538551, 100409576), (-8257934547202, -99658449300673, 108848876),
   (58253856559024, 81280306323250, 199600293), (-91721130150536, -39840108984655, 175775086),
   (99163923947553, -12904115131412, 578286970), (-78470458074847, 61986992260671, 175689411),
   (35512189672103, -93482000324626, 152661086), (17522124032995, 98452908384532, 111436017),
   (-65584800754283, -75489296658677, 97022934), (95038784808411, 31106741747429, 267219540),
   (-97526954868746, 22101879423032, 87430991), (72343330411998, -69039427466494, 129855815),
   (-26633382986010, 96388084900164, 61147459), (-26633382985943, -96388084900183, 61147459)]

theorem certList_test : chkTriples tripleTest certList = true := by decide +kernel

theorem certList_length : certList.length = 220 := by decide +kernel

/-- The entries of the certificate. -/
def certZ (m : ℕ) : ℤ × ℤ × ℤ := certList.getD m (0, 0, 0)

theorem certZ_test (i : ℕ) (hi : i < 218) :
    tripleTest (certZ i) (certZ (i + 1)) (certZ (i + 2)) = true :=
  chkTriples_spec tripleTest (0, 0, 0) certList certList_test i (by rw [certList_length]; omega)

/-- The base point `exp (2 π i 181 / 437)`. -/
noncomputable def basePoint : ℂ := Complex.exp ((2 * Real.pi * (181 / 437) : ℝ) * Complex.I)

theorem basePoint_re : basePoint.re = -Real.cos (75 * Real.pi / 437) := by
  rw [basePoint, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_sub]
  congr 1
  ring

theorem basePoint_im : basePoint.im = Real.sin (75 * Real.pi / 437) := by
  rw [basePoint, Complex.exp_ofReal_mul_I_im, ← Real.sin_pi_sub]
  congr 1
  ring

theorem norm_basePoint : ‖basePoint‖ = 1 := by
  rw [basePoint, Complex.norm_exp_ofReal_mul_I]

/-- The integer approximation of `10 ¹⁴ exp (2 π i 181 m / 437)`. -/
noncomputable def approx (m : ℕ) : ℂ := ⟨((certZ m).1 : ℝ), ((certZ m).2.1 : ℝ)⟩

theorem norm_le_of_re_im (z : ℂ) (a b : ℝ) (h1 : |z.re| ≤ a) (h2 : |z.im| ≤ b) : ‖z‖ ≤ a + b :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add h1 h2)

theorem approx_one : approx 1 = ⟨-85813258214447, 51342815608619⟩ := by
  have h : certZ 1 = (-85813258214447, 51342815608619, 2955233970) := by decide +kernel
  rw [approx, h]
  norm_num

theorem approx_one_sub : ‖approx 1 - 10 ^ 14 * basePoint‖ ≤ 1.2 := by
  have hc := cos_angle
  have hs := sin_angle
  have e : ∀ z : ℂ, (10 ^ 14 * z : ℂ) = ((10 ^ 14 : ℝ) : ℂ) * z := fun z => by push_cast; rfl
  refine (norm_le_of_re_im _ 0.6 0.6 ?_ ?_).trans (by norm_num)
  · rw [e, Complex.sub_re, Complex.re_ofReal_mul, basePoint_re, approx_one]
    rw [abs_le] at *
    constructor <;> linarith [hc.1, hc.2]
  · rw [e, Complex.sub_im, Complex.im_ofReal_mul, basePoint_im, approx_one]
    rw [abs_le] at *
    constructor <;> linarith [hs.1, hs.2]

theorem approx_step (m : ℕ) (hm : m < 218) :
    ‖10 ^ 14 * approx (m + 1) - approx m * approx 1‖ ≤ 2 * 10 ^ 14 := by
  have h := certZ_test m hm
  simp only [tripleTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩ := h
  have h3' : ((certZ m).1 * (-85813258214447) - (certZ m).2.1 * 51342815608619 -
    10 ^ 14 * (certZ (m + 1)).1 : ℝ) ≤ 10 ^ 14 := by exact_mod_cast h3
  have h4' : (-10 ^ 14 : ℝ) ≤ ((certZ m).1 * (-85813258214447) - (certZ m).2.1 * 51342815608619 -
    10 ^ 14 * (certZ (m + 1)).1 : ℝ) := by exact_mod_cast h4
  have h5' : ((certZ m).1 * 51342815608619 + (certZ m).2.1 * (-85813258214447) -
    10 ^ 14 * (certZ (m + 1)).2.1 : ℝ) ≤ 10 ^ 14 := by exact_mod_cast h5
  have h6' : (-10 ^ 14 : ℝ) ≤ ((certZ m).1 * 51342815608619 + (certZ m).2.1 * (-85813258214447) -
    10 ^ 14 * (certZ (m + 1)).2.1 : ℝ) := by exact_mod_cast h6
  have e : ∀ z : ℂ, (10 ^ 14 * z : ℂ) = ((10 ^ 14 : ℝ) : ℂ) * z := fun z => by push_cast; rfl
  refine (norm_le_of_re_im _ (10 ^ 14) (10 ^ 14) ?_ ?_).trans (by norm_num)
  · rw [e, Complex.sub_re, Complex.re_ofReal_mul, Complex.mul_re, approx_one]
    simp only [approx]
    rw [abs_le]
    constructor <;> linarith
  · rw [e, Complex.sub_im, Complex.im_ofReal_mul, Complex.mul_im, approx_one]
    simp only [approx]
    rw [abs_le]
    constructor <;> linarith

theorem approx_sub_le (m : ℕ) (hm : m ≤ 218) :
    ‖approx m - 10 ^ 14 * basePoint ^ m‖ ≤ 5 * m := by
  induction m with
  | zero =>
    have h : certZ 0 = (10 ^ 14, 0, 10 ^ 10) := by decide +kernel
    have e : approx 0 = 10 ^ 14 := by
      rw [approx, h]
      apply Complex.ext <;> simp <;> norm_num
    simp [e]
  | succ m ih =>
    have ih := ih (by omega)
    have h1 := approx_step m (by omega)
    have h2 := approx_one_sub
    have h3 : ‖approx 1‖ ≤ 10 ^ 14 + 1.2 := by
      have e : approx 1 = (approx 1 - 10 ^ 14 * basePoint) + 10 ^ 14 * basePoint := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_basePoint]
      norm_num at h2 ⊢
      linarith
    have key : 10 ^ 14 * (approx (m + 1) - 10 ^ 14 * basePoint ^ (m + 1)) =
        (10 ^ 14 * approx (m + 1) - approx m * approx 1) +
          (approx m - 10 ^ 14 * basePoint ^ m) * approx 1 +
          10 ^ 14 * basePoint ^ m * (approx 1 - 10 ^ 14 * basePoint) := by ring
    have h4 : 10 ^ 14 * ‖approx (m + 1) - 10 ^ 14 * basePoint ^ (m + 1)‖ ≤
        2 * 10 ^ 14 + 5 * m * (10 ^ 14 + 1.2) + 10 ^ 14 * 1.2 := by
      have e : 10 ^ 14 * ‖approx (m + 1) - 10 ^ 14 * basePoint ^ (m + 1)‖ =
          ‖10 ^ 14 * (approx (m + 1) - 10 ^ 14 * basePoint ^ (m + 1))‖ := by
        rw [norm_mul]
        norm_num
      rw [e, key]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 ?_)) ?_)
      · rw [norm_mul]
        exact mul_le_mul ih h3 (norm_nonneg _) (by positivity)
      · rw [norm_mul, norm_mul, norm_pow basePoint, norm_basePoint, one_pow, mul_one]
        refine mul_le_mul (by norm_num) h2 (norm_nonneg _) (by positivity)
    have hm' : (m : ℝ) ≤ 218 := by exact_mod_cast (by omega : m ≤ 218)
    have h5 : (10 ^ 14 : ℝ) * ‖approx (m + 1) - 10 ^ 14 * basePoint ^ (m + 1)‖ ≤
        10 ^ 14 * (5 * ((m : ℝ) + 1)) := by
      refine h4.trans ?_
      linarith
    push_cast
    exact le_of_mul_le_mul_left h5 (by norm_num)

theorem cos_le_cert (m : ℕ) (hm : m ≤ 218) :
    2 * Real.cos (2 * Real.pi * ((181 * m : ℕ) / ((2 * 218 + 1 : ℕ) : ℝ))) ≤
      2 * (((certZ m).1 : ℝ) + 1100) / 10 ^ 14 := by
  have h1 : (basePoint ^ m).re =
      Real.cos (2 * Real.pi * ((181 * m : ℕ) / ((2 * 218 + 1 : ℕ) : ℝ))) := by
    rw [basePoint, ← Complex.exp_nat_mul]
    have e : (m : ℂ) * ((2 * Real.pi * (181 / 437) : ℝ) * Complex.I) =
        ((2 * Real.pi * ((181 * m : ℕ) / ((2 * 218 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_ofReal_mul_I_re]
  have h2 := (Complex.abs_re_le_norm _).trans (approx_sub_le m hm)
  have e : ∀ z : ℂ, (10 ^ 14 * z : ℂ) = ((10 ^ 14 : ℝ) : ℂ) * z := fun z => by push_cast; rfl
  rw [e, Complex.sub_re, Complex.re_ofReal_mul, h1, abs_le] at h2
  have h3 : (approx m).re = (certZ m).1 := rfl
  rw [h3] at h2
  have hm' : (m : ℝ) ≤ 218 := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity)]
  linarith [h2.1]

theorem cert_pos (m : ℕ) (hm : m ≤ 218) : 0 < (certZ m).2.2 := by
  rcases Nat.lt_or_ge m 218 with h | h
  · have h := certZ_test m h
    simp only [tripleTest, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1
  · have : m = 217 + 1 := by omega
    subst this
    have h := certZ_test 217 (by omega)
    simp only [tripleTest, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.2

/-- The zero-phase Harper matrix at the angle `181 / 437`: the largest eigenvalue is at most
`2.591046794`. -/
theorem harper_437 : HarperSupersolution (2 * 218 + 1) ((181 : ℕ) : ZMod (2 * 218 + 1))
    (fun j => ((certZ (min j.val (2 * 218 + 1 - j.val))).2.2 : ℝ)) 2.591046794 := by
  refine harperSupersolution_of_half 218 181 (by norm_num) (fun m => ((certZ m).2.2 : ℝ))
    (fun m => 2 * (((certZ m).1 : ℝ) + 1100) / 10 ^ 14 ⊓ if m = 0 then 2 else 3) _ ?_ ?_ ?_ ?_ ?_
  · intro m hm
    exact_mod_cast cert_pos m hm
  · intro m hm
    refine le_inf (cos_le_cert m hm) ?_
    have := Real.cos_le_one (2 * Real.pi * ((181 * m : ℕ) / ((2 * 218 + 1 : ℕ) : ℝ)))
    split_ifs <;> linarith
  · have h0 : certZ 0 = (10 ^ 14, 0, 10 ^ 10) := by decide +kernel
    have h1 : certZ 1 = (-85813258214447, 51342815608619, 2955233970) := by decide +kernel
    simp only [h0, h1]
    norm_num
  · have h : (certZ (218 + 1)).2.2 = (certZ 218).2.2 := by decide +kernel
    simp only [h]
  · intro m hm
    have h := certZ_test m hm
    simp only [tripleTest, Bool.and_eq_true, decide_eq_true_eq] at h
    have h7 := h.2
    have hp := cert_pos (m + 1) (by omega)
    have h7' : (((certZ m).2.2 + (certZ (m + 2)).2.2) * 10 ^ 23 +
        2 * ((certZ (m + 1)).1 + 1100) * 10 ^ 9 * (certZ (m + 1)).2.2 : ℝ) ≤
        2591046794 * 10 ^ 14 * (certZ (m + 1)).2.2 := by exact_mod_cast h7
    have hp' : (0 : ℝ) < (certZ (m + 1)).2.2 := by exact_mod_cast hp
    have h8 := mul_le_mul_of_nonneg_right
      (inf_le_left (a := 2 * (((certZ (m + 1)).1 : ℝ) + 1100) / 10 ^ 14)
        (b := if m + 1 = 0 then 2 else 3)) hp'.le
    have h9 : 2 * (((certZ (m + 1)).1 : ℝ) + 1100) / 10 ^ 14 * (certZ (m + 1)).2.2 * 10 ^ 23 =
        2 * ((certZ (m + 1)).1 + 1100) * 10 ^ 9 * (certZ (m + 1)).2.2 := by ring
    nlinarith

theorem harper_437_witness : HasWitness 2 (4 / 2.591046794) :=
  (harper_437.hasWitness ((ZMod.isUnit_iff_coprime 181 (2 * 218 + 1)).2 (by norm_num))).2

/-- The bounds with the pair of `437 × 437` matrices. -/
theorem main437 : Statement437 := by
  have hpos : (0 : ℝ) < 4 / 2.591046794 := by norm_num
  have even : ∀ k : ℕ, √k * (4 / 2.591046794) ≤ universalConstant (2 * k) := fun k =>
    harper_437_witness.even_le hpos k
  have two : 4 / 2.591046794 ≤ universalConstant 2 := by simpa using even 1
  refine ⟨⟨two, lt_of_lt_of_le (by norm_num) two⟩, even,
    fun k => harper_437_witness.odd_le hpos k, fun d hd hev => ?_⟩
  obtain ⟨k, rfl⟩ := hev.two_dvd
  refine lt_of_lt_of_le ?_ (even k)
  have hk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k))
  have h2 : √2 ≤ (1.41421356238 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3 : 1.0916156 * √2 < (4 / 2.591046794 : ℝ) :=
    (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_lt (by norm_num)
  rw [Nat.cast_mul, Real.sqrt_mul (by norm_num), Nat.cast_ofNat]
  calc 1.0916156 * (√2 * √(k : ℝ)) = √(k : ℝ) * (1.0916156 * √2) := by ring
    _ < √(k : ℝ) * (4 / 2.591046794) := mul_lt_mul_of_pos_left h3 hk

end CommutingDilation
