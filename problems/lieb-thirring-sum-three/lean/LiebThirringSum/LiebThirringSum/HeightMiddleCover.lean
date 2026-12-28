import LiebThirringSum.NeumannRamp

/-!
# The middle of the height line of the trapezoid family

On the height line `a = 3/26` of the trapezoid family `φ_{A,a}` the inequality
`JointLattice φ_{A, 3/26}` holds on `[0, 763/50]` (`jointLattice_heightLine`) and on
`[82/5, ∞)` (`jointLattice_heightTail_ramp`). A form certificate of the zone type with thirteen
levels closes the middle `[763/50, 82/5]`, and with it the whole line.

* The potential `W = w₀ - d χ_Z` on `[0, 1]`, `Z = [0, 1/8] ∪ [7/8, 1]`, `w₀ = 11472/5`,
  `d = 8604/5`, the splitting weight `η = 299/2000`, thirteen test vectors in the first `34` sine
  modes and thirteen levels with `∑_i λ_i = -9162599/500`.
* A rational form on `34` modes with a factorization `L D Lᵀ` and a diagonally dominant residual,
  checked once by the kernel (`thirteenBox_table`); the deflated Dirichlet inequality with `P = 34`
  carries the tail, `35² π² - w₀ - d (1/η - 1) ≥ 0`.
* On the line the cone value `3 p² (A m + ∑ λ) - K₃^cl q³ A³` is concave in `A ≥ 0` and positive
  at `A = 763/50` and at `A = 82/5`; between them the chord `A₁³ + (A - A₁)(A₁² + A₁A₂ + A₂²)`
  bounds `A³` from above.

* `thirteenBox_certificate : BoxCertificate thirteenW thirteenE thirteenLam`;
* `jointLattice_trapezoid_thirteen`: the cone of the certificate on the family;
* `jointLattice_heightMiddle`: `JointLattice φ_{A, 3/26}` for `763/50 ≤ A ≤ 82/5`;
* `jointLattice_heightLine_all`: `JointLattice φ_{A, 3/26}` for every real `A`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- Numerators of the thirteen test vectors `ê_i` at the scale `10⁸`: coefficients in the
orthonormal sine basis `√2 sin(kπy)`, `k = 1, …, 34`. -/
def thirteenENum : List (List ℤ) :=
  [[
    97943715, 0, -18704868, 0, -7023018, 0, -2574644, 0, -432984, 0, 475156, 0, 661195, 0, 479466,
    0, 188533, 0, -48452, 0, -161697, 0, -156422, 0, -81513, 0, 4417, 0, 58928, 0, 67372, 0,
    40159, 0],
  [
    0, -93685856, 0, 33235665, 0, 10292339, 0, 2883691, 0, -268744, 0, -1309571, 0, -1231814, 0,
    -690188, 0, -120464, 0, 244110, 0, 346415, 0, 251091, 0, 75274, 0, -73937, 0, -137890, 0,
    -114425, 0, -41175],
  [
    -12944446, 0, -86899637, 0, 46343841, 0, 10939407, 0, 1714135, 0, -1549692, 0, -2158349, 0,
    -1554894, 0, -618199, 0, 135779, 0, 496084, 0, 484690, 0, 255822, 0, -8582, 0, -177466, 0,
    -205429, 0, -123883, 0],
  [
    0, -20922192, 0, -78028223, 0, 58021631, 0, 9303682, 0, -431440, 0, -3007687, 0, -2789180, 0,
    -1558434, 0, -302138, 0, 493326, 0, 722617, 0, 530966, 0, 167289, 0, -143988, 0, -280284, 0,
    -236096, 0, -88070],
  [
    7939400, 0, 25994348, 0, 67648050, 0, -67910585, 0, -5641757, 0, 3112328, 0, 4326207, 0,
    3059895, 0, 1241129, 0, -182141, 0, -861961, 0, -861883, 0, -467415, 0, -3906, 0, 296718, 0,
    353274, 0, 218402, 0],
  [
    0, 13880933, 0, 28728946, 0, 56441712, 0, -75641330, 0, -294994, 0, 5904487, 0, 5263063, 0,
    2908137, 0, 656774, 0, -738139, 0, -1159584, 0, -875068, 0, -299629, 0, 201639, 0, 429849, 0,
    372649, 0, 147957],
  [
    -6351470, 0, -18461783, 0, -29582985, 0, -45166717, 0, 80942400, 0, -6250983, 0, -8412487, 0,
    -5664164, 0, -2351177, 0, 98050, 0, 1265833, 0, 1326806, 0, 753788, 0, 55625, 0, -410262, 0,
    -515573, 0, -332704, 0],
  [
    0, -11951663, 0, -22040752, 0, -29154343, 0, -34681630, 0, 83648618, 0, -13309559, 0,
    -10288934, 0, -5469761, 0, -1475707, 0, 899726, 0, 1672761, 0, 1328734, 0, 514150, 0, -222127,
    0, -580024, 0, -530091, 0, -231729],
  [
    6169105, 0, 17311000, 0, 25152498, 0, 28325749, 0, 26040269, 0, -83640068, 0, 19881042, 0,
    11273500, 0, 4738082, 0, 437694, 0, -1612287, 0, -1892314, 0, -1168342, 0, -200422, 0, 483755,
    0, 681994, 0, 474768, 0],
  [
    0, 12925668, 0, 23217921, 0, 28829316, 0, 28554224, 0, 20911583, 0, -80474387, 0, 24204119, 0,
    11170989, 0, 3662761, 0, -519314, 0, -2073135, 0, -1873144, 0, -879886, 0, 115631, 0, 664317,
    0, 683074, 0, 350655],
  [
    -7494938, 0, -21029199, 0, -30540268, 0, -34360808, 0, -31857035, 0, -22174403, 0, 72439577,
    0, -22876907, 0, -9748860, 0, -2628982, 0, 984971, 0, 2046336, 0, 1575350, 0, 551189, 0,
    -312497, 0, -682259, 0, -572254, 0],
  [
    0, 15213571, 0, 27917576, 0, 36196833, 0, 39156851, 0, 37076358, 0, 31342841, 0, -59545147, 0,
    13663197, 0, 6952265, 0, 2151012, 0, -463341, 0, -1286752, 0, -1015476, 0, -351196, 0, 204187,
    0, 428591, 0, 343203],
  [
    6106648, 0, 17579148, 0, 26996145, 0, 33519379, 0, 37064804, 0, 38802093, 0, 45015842, 0,
    -53387274, 0, 4185198, 0, 4533778, 0, 2469728, 0, 702518, 0, -282638, 0, -571911, 0, -437276,
    0, -157074, 0, 74847, 0]]

/-- Numerators of the unit lower triangular factor `L` at the scale `10⁸`. -/
def thirteenLNum : List (List ℤ) :=
  [[
    100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0],
  [
    0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0],
  [
    154196731, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, 126453185, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0],
  [
    164850378, 0, 90006216, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, 95329627, 0, 71314923, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    69963156, 0, 50671574, 0, 107571951, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -13431304, 0, 47056615, 0, 144128926, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -119524534, 0, -34216974, 0, 154534179, 0, 176096824, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -180342388, 0, -1967847, 0, 230746394, 0, 170014062, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -363698904, 0, -146869605, 0, 197674738, 0, 287247194, 0, 170231106, 0, 100000000, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -370158909, 0, -65593387, 0, 315967737, 0, 272396409, 0, 179513775, 0, 100000000, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -611054157, 0, -261876296, 0, 242061785, 0, 411882442, 0, 286344069, 0, 200624357, 0,
    100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -546323707, 0, -118563303, 0, 425302144, 0, 406178066, 0, 329229058, 0, 216404855, 0,
    100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -815170190, 0, -338393342, 0, 409716033, 0, 659079532, 0, 488743444, 0, 403454370, 0,
    223356674, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -834182723, 0, -256840268, 0, 463414238, 0, 543806641, 0, 547894636, 0, 427337011, 0,
    154716541, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -1460114999, 0, -796656369, 0, -510705833, 0, -7431986, 0, 338530000, 0, 544218388, 0,
    365249123, 0, -128499530, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -953105215, 0, -793940202, 0, -812264894, 0, -127317031, 0, 433541139, 0, 583436878, 0,
    394459291, 0, -124830935, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -775958438, 0, -530602467, 0, -911007646, 0, -506896934, 0, 184814004, 0, 709685010, 0,
    653228696, 0, 605688582, 0, -94566032, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0],
  [
    0, -97092698, 0, -477996551, 0, -1005084770, 0, -302139787, 0, 506571281, 0, 856665209, 0,
    709158214, 0, -5929711, 0, -98206268, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    617503378, 0, 188531642, 0, -606200003, 0, -521298803, 0, 181457456, 0, 880025037, 0,
    883540664, 0, 677345892, 0, 13090719, 0, -94100331, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0],
  [
    0, 868486863, 0, 130962450, 0, -569074197, 0, -171957062, 0, 582181773, 0, 978069616, 0,
    754167158, 0, 91617540, 0, 17518998, 0, -44687541, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0],
  [
    1604003704, 0, 754469337, 0, -49129001, 0, -257648947, 0, 193162871, 0, 810488436, 0,
    827803671, 0, 354721566, 0, 105238387, 0, 22941584, 0, -57235421, 0, 100000000, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0],
  [
    0, 1252959066, 0, 555839279, 0, 35494374, 0, 32139171, 0, 451871773, 0, 739784810, 0,
    534275683, 0, 130786177, 0, 106115805, 0, 22836308, 0, -43615030, 0, 100000000, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0],
  [
    1560653419, 0, 810300314, 0, 387744765, 0, 58754779, 0, 110137695, 0, 400420797, 0, 461012292,
    0, 43745654, 0, 133406616, 0, 102927816, 0, 22229421, 0, -48399715, 0, 100000000, 0, 0, 0, 0,
    0, 0, 0, 0, 0],
  [
    0, 857966958, 0, 575427210, 0, 462570430, 0, 144398904, 0, 82703062, 0, 183322921, 0,
    194136713, 0, 107310363, 0, 124924620, 0, 68728717, 0, -2049628, 0, -47909427, 0, 100000000,
    0, 0, 0, 0, 0, 0, 0, 0],
  [
    594335100, 0, 375990269, 0, 518082998, 0, 261787711, 0, -67747424, 0, -203938884, 0,
    -52281767, 0, -40297024, 0, 93797612, 0, 110443619, 0, 75164811, 0, 11377754, 0, -34647820, 0,
    100000000, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -13535913, 0, 253456776, 0, 557220622, 0, 117195909, 0, -360262188, 0, -432247693, 0,
    -104424360, 0, 44412984, 0, 77711025, 0, 76969196, 0, 41414891, 0, 10912046, 0, -13449802, 0,
    100000000, 0, 0, 0, 0, 0, 0],
  [
    -647575639, 0, -239789540, 0, 355439412, 0, 285727241, 0, -244872804, 0, -702714842, 0,
    -468075007, 0, 72722658, 0, 17779315, 0, 57734140, 0, 83329106, 0, 62972308, 0, 24990265, 0,
    -15670616, 0, 100000000, 0, 0, 0, 0, 0],
  [
    0, -810836219, 0, -166649086, 0, 357083464, 0, 5024289, 0, -633133103, 0, -796314392, 0,
    -257823534, 0, -22115037, 0, 1531963, 0, 50971767, 0, 63963359, 0, 62359107, 0, 29717460, 0,
    -14335885, 0, 100000000, 0, 0, 0, 0],
  [
    -1423112355, 0, -660919826, 0, 49749148, 0, 163025158, 0, -307719779, 0, -833310946, 0,
    -600556658, 0, 211576319, 0, -50619683, 0, -13962707, 0, 52281722, 0, 80014797, 0, 67713659,
    0, 14948242, 0, -37853335, 0, 100000000, 0, 0, 0],
  [
    0, -1081713833, 0, -429983859, 0, 25130016, 0, -97272504, 0, -576512742, 0, -732517706, 0,
    -248018446, 0, -61727283, 0, -58897087, 0, 8389152, 0, 54468033, 0, 77336167, 0, 53054610, 0,
    -2648585, 0, -53027857, 0, 100000000, 0, 0],
  [
    -1328600524, 0, -665082738, 0, -215471766, 0, -14301552, 0, -207097374, 0, -531836560, 0,
    -416624328, 0, 219591189, 0, -78786399, 0, -62269511, 0, 3955415, 0, 56019399, 0, 70121904, 0,
    33373034, 0, -17059694, 0, -74092866, 0, 100000000, 0],
  [
    0, -717245141, 0, -410345044, 0, -251119335, 0, -121055419, 0, -218107146, 0, -297226565, 0,
    -127884186, 0, -61884076, 0, -75339971, 0, -28958859, 0, 19150939, 0, 49874266, 0, 45430573,
    0, 9503277, 0, -25308228, 0, -67710178, 0, 100000000]]

/-- Numerators of the diagonal factor `D` at the scale `10⁴`. -/
def thirteenDNum : List ℤ :=
  [
    12718, 32548, 24021, 15163, 13793, 16208, 27589, 30978, 32394, 31127, 34626, 41339, 47610,
    49825, 57786, 770863, 2410852, 3460198, 4715992, 8217184, 9200177, 15366135, 15930877,
    19096217, 22284660, 29034383, 35055158, 45715212, 43172293, 43713944, 36664284, 36068555,
    37909989, 57989937]

/-- Numerators of the thirteen levels `λ_i` at the scale `10⁴`. -/
def thirteenLamNum : List ℤ :=
  [
    -22800610, -22340866, -21576101, -20508756, -19142761, -17484370, -15543650, -13338378,
    -10902775, -8315875, -5777804, -3651772, -1868262]

/-- The test vector `ê_i`, coefficient of the mode `a + 1`. -/
def thirteenEQ (i a : ℕ) : ℚ := ((thirteenENum.getD i []).getD a 0 : ℚ) / 100000000

/-- The factor `L`. -/
def thirteenLQ (a c : ℕ) : ℚ := ((thirteenLNum.getD a []).getD c 0 : ℚ) / 100000000

/-- The factor `D`. -/
def thirteenDQ (c : ℕ) : ℚ := (thirteenDNum.getD c 0 : ℚ) / 10000

/-- The levels `λ_i`. -/
def thirteenLamQ (i : ℕ) : ℚ := (thirteenLamNum.getD i 0 : ℚ) / 10000

/-- The plateau level `w₀` of the potential. -/
def thirteenW0 : ℚ := 11472 / 5

/-- The depth `d` of the zone well. -/
def thirteenDepth : ℚ := 8604 / 5

/-- The splitting weight `η`. -/
def thirteenEta : ℚ := 299 / 2000

/-- The diagonal reserve that absorbs the enclosure errors of the zone Gram entries. -/
def thirteenReserve : ℚ := 1 / 50

/-- The rational form on the first `34` modes. -/
def thirteenFormT (a b : ℕ) : ℚ :=
  (if a = b then
      ((a + 1 : ℕ) : ℚ) * ((a + 1 : ℕ) : ℚ) * (piLoT * piLoT) - thirteenW0 - thirteenReserve
    else 0)
    + thirteenDepth * (1 - thirteenEta) * zoneGramT a b
    - sumTo (fun i ↦ thirteenLamQ i * thirteenEQ i a * thirteenEQ i b) 13

/-- The residual of the factorization. -/
def thirteenResidualT (a b : ℕ) : ℚ :=
  thirteenFormT a b - sumTo (fun c ↦ thirteenLQ a c * thirteenDQ c * thirteenLQ b c) 34

/-- The fixed certificate with thirteen levels, checked once by the kernel (`decide +kernel` on this
one table): `D ≥ 0`, `λ_i ≤ 0`, `∑_k ê_ik² ≤ 1`, the residual is diagonally dominant, and
`∑_i λ_i = -9162599/500`. -/
theorem thirteenBox_table :
    (∀ c < 34, 0 ≤ thirteenDQ c) ∧ (∀ i < 13, thirteenLamQ i ≤ 0) ∧
      (∀ i < 13, sumTo (fun a ↦ thirteenEQ i a * thirteenEQ i a) 34 ≤ 1) ∧
      (∀ a < 34, sumTo (fun b ↦ qabs (thirteenResidualT a b) + qabs (thirteenResidualT b a)) 34
        ≤ 4 * thirteenResidualT a a) ∧
      sumTo (fun i ↦ thirteenLamQ i) 13 = -9162599 / 500 := by
  decide +kernel

/-- The potential of the certificate: `w₀ - d` on `(-∞, 1/8] ∪ (7/8, ∞)` and `w₀` on
`(1/8, 7/8]`. -/
noncomputable def thirteenW (y : ℝ) : ℝ :=
  if y ≤ 1 / 8 then 11472 / 5 - 8604 / 5
  else if y ≤ 7 / 8 then 11472 / 5 else 11472 / 5 - 8604 / 5

/-- `∫₀¹ W f = w₀ ∫₀¹ f - d ∫_Z f` for a continuous `f`. -/
theorem integral_thirteenW_mul {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun y ↦ thirteenW y * f y) volume 0 1 ∧
      ∫ y in (0 : ℝ)..1, thirteenW y * f y
        = 11472 / 5 * (∫ y in (0 : ℝ)..1, f y)
          - 8604 / 5 * ((∫ y in (0 : ℝ)..1 / 8, f y) + ∫ y in (7 / 8 : ℝ)..1, f y) := by
  obtain ⟨i1, e1⟩ := integral_piece (F := fun y ↦ thirteenW y * f y)
    (G := fun y ↦ (11472 / 5 - 8604 / 5) * f y) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    ((hf.intervalIntegrable _ _).const_mul _) fun y hy ↦ by simp only [thirteenW, if_pos hy.2]
  obtain ⟨i2, e2⟩ := integral_piece (F := fun y ↦ thirteenW y * f y) (G := fun y ↦ 11472 / 5 * f y)
    (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8) ((hf.intervalIntegrable _ _).const_mul _)
    fun y hy ↦ by simp only [thirteenW, if_neg (not_le.2 hy.1), if_pos hy.2]
  obtain ⟨i3, e3⟩ := integral_piece (F := fun y ↦ thirteenW y * f y)
    (G := fun y ↦ (11472 / 5 - 8604 / 5) * f y) (by norm_num : (7 / 8 : ℝ) ≤ 1)
    ((hf.intervalIntegrable _ _).const_mul _) fun y hy ↦ by
      simp only [thirteenW, if_neg (not_le.2 (lt_trans (by norm_num : (1 / 8 : ℝ) < 7 / 8) hy.1)),
        if_neg (not_le.2 hy.1)]
  refine ⟨(i1.trans i2).trans i3, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2, e3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (7 / 8))
      (hf.intervalIntegrable (7 / 8) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (1 / 8))
      (hf.intervalIntegrable (1 / 8) (7 / 8))]
  ring

theorem thirteenW_intervalIntegrable : IntervalIntegrable thirteenW volume 0 1 := by
  have h := (integral_thirteenW_mul (f := fun _ ↦ (1 : ℝ)) continuous_const).1
  simpa using h

/-- The thirteen test functions `e_i(y) = √2 ∑_a ê_ia sin((a+1)πy)` on `[0, 1]`, extended by `0`
through the clamp `max 0 (min y 1)`. -/
noncomputable def thirteenE (i : Fin 13) (x : ℝ) : ℂ :=
  ((√2 * ∑ a ∈ Finset.range 34,
    (thirteenEQ i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * max 0 (min x 1)) : ℝ) : ℂ)

/-- The thirteen levels as real numbers. -/
noncomputable def thirteenLam (i : Fin 13) : ℝ := (thirteenLamQ i : ℝ)

theorem thirteenE_of_mem {i : Fin 13} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    thirteenE i x = ((√2 * ∑ a ∈ Finset.range 34,
      (thirteenEQ i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * x) : ℝ) : ℂ) := by
  rw [thirteenE, min_eq_left hx.2, max_eq_right hx.1]

theorem thirteenE_continuous (i : Fin 13) : Continuous (thirteenE i) := by
  have h : Continuous fun x : ℝ ↦ √2 * ∑ a ∈ Finset.range 34,
      (thirteenEQ i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * max 0 (min x 1)) := by fun_prop
  exact Complex.continuous_ofReal.comp h

theorem thirteenE_zero (i : Fin 13) (x : ℝ) (hx : x ∉ Ioo (0 : ℝ) 1) : thirteenE i x = 0 := by
  rcases le_or_gt x 0 with h | h
  · have hc : max 0 (min x 1) = 0 := by
      rw [min_eq_left (by linarith), max_eq_left h]
    rw [thirteenE, hc]
    simp
  · have h1 : 1 ≤ x := by
      by_contra h'
      exact hx ⟨h, not_le.1 h'⟩
    have hc : max 0 (min x 1) = 1 := by
      rw [min_eq_right h1, max_eq_right zero_le_one]
    have hs : ∀ a : ℕ, Real.sin (((a + 1 : ℕ) : ℝ) * π * 1) = 0 := fun a ↦ by
      rw [mul_one]
      exact Real.sin_nat_mul_pi _
    rw [thirteenE, hc]
    simp only [hs, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero]

theorem thirteenE_norm (i : Fin 13) : ∫ x in (0 : ℝ)..1, ‖thirteenE i x‖ ^ 2 ≤ 1 := by
  have h : ∫ x in (0 : ℝ)..1, ‖thirteenE i x‖ ^ 2 = ∫ x in (0 : ℝ)..1,
      (∑ a ∈ Finset.range 34,
        √2 * (thirteenEQ i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * x)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [thirteenE_of_mem hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h, integral_sine_sum_sq (fun a ↦ √2 * (thirteenEQ i a : ℝ)) 34]
  have h2 : ∀ a, (√2 * (thirteenEQ i a : ℝ)) ^ 2 / 2
      = (thirteenEQ i a : ℝ) * (thirteenEQ i a : ℝ) :=
    fun a ↦ by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
  simp_rw [h2]
  obtain ⟨-, -, hE, -, -⟩ := thirteenBox_table
  have h' : ((sumTo (fun a ↦ thirteenEQ i a * thirteenEQ i a) 34 : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast hE i i.2
  rw [sumTo_eq] at h'
  push_cast at h'
  simpa using h'

theorem thirteenE_inner (i : Fin 13) {v : ℝ → ℂ} (hv : Continuous v) :
    ∫ x in (0 : ℝ)..1, starRingEnd ℂ (thirteenE i x) * v x
      = ∑ a ∈ Finset.range 34, ((√2 * (thirteenEQ i a : ℝ) : ℝ) : ℂ) * sineCoeff v (a + 1) := by
  have h : ∀ x ∈ uIcc (0 : ℝ) 1, starRingEnd ℂ (thirteenE i x) * v x
      = ∑ a ∈ Finset.range 34, ((√2 * (thirteenEQ i a : ℝ) : ℝ) : ℂ)
        * ((Real.sin (((a + 1 : ℕ) : ℝ) * π * x) : ℂ) * v x) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    rw [thirteenE_of_mem hx, Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_finsetSum
    (f := fun a x ↦ ((√2 * (thirteenEQ i a : ℝ) : ℝ) : ℂ)
      * ((Real.sin (((a + 1 : ℕ) : ℝ) * π * x) : ℂ) * v x))
    fun a _ ↦ by apply Continuous.intervalIntegrable; fun_prop]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, sineCoeff]

theorem thirteenE_term {v : ℝ → ℂ} (hv : Continuous v) (i : Fin 13) :
    ‖∫ x in (0 : ℝ)..1, starRingEnd ℂ (thirteenE i x) * v x‖ ^ 2
      = 2 * (∑ a ∈ Finset.range 34, (thirteenEQ i a : ℝ) * (sineCoeff v (a + 1)).re) ^ 2
        + 2 * (∑ a ∈ Finset.range 34, (thirteenEQ i a : ℝ) * (sineCoeff v (a + 1)).im) ^ 2 := by
  rw [thirteenE_inner i hv]
  have h := norm_sq_real_comb 34 (fun a ↦ √2 * (thirteenEQ i a : ℝ)) (fun a ↦ sineCoeff v (a + 1))
  beta_reduce at h
  rw [h]
  have hs : ∀ w : ℕ → ℝ, (∑ a ∈ Finset.range 34, √2 * (thirteenEQ i a : ℝ) * w a) ^ 2
      = 2 * (∑ a ∈ Finset.range 34, (thirteenEQ i a : ℝ) * w a) ^ 2 := by
    intro w
    have e : ∑ a ∈ Finset.range 34, √2 * (thirteenEQ i a : ℝ) * w a
        = √2 * ∑ a ∈ Finset.range 34, (thirteenEQ i a : ℝ) * w a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [e, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs fun a ↦ (sineCoeff v (a + 1)).re, hs fun a ↦ (sineCoeff v (a + 1)).im]

/-- The diagonal of the rational form. -/
def thirteenDiagT (a : ℕ) : ℚ :=
  ((a + 1 : ℕ) : ℚ) * ((a + 1 : ℕ) : ℚ) * (piLoT * piLoT) - thirteenW0 - thirteenReserve

/-- The finite form of the certificate is nonnegative on every real vector of `34` modes. -/
theorem thirteenForm_nonneg (x : ℕ → ℝ) :
    0 ≤ ∑ k ∈ Finset.range 34, (((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
      - 11472 / 5 * ∑ k ∈ Finset.range 34, 2 * x k ^ 2
      + 8604 / 5 * (1701 / 2000) * ∑ k ∈ Finset.range 34, ∑ l ∈ Finset.range 34,
          2 * x k * x l * (zoneCos (natDist k l) - zoneCos (k + l + 2))
      - 2 * ∑ i : Fin 13,
          thirteenLam i * (∑ a ∈ Finset.range 34, (thirteenEQ i a : ℝ) * x a) ^ 2 := by
  obtain ⟨hD, -, -, hdom, -⟩ := thirteenBox_table
  have hF : 0 ≤ ∑ a ∈ Finset.range 34, ∑ b ∈ Finset.range 34,
      (thirteenFormT a b : ℝ) * x a * x b := by
    refine quad_nonneg_of_ldl 34 (fun a b ↦ (thirteenFormT a b : ℝ))
      (fun a c ↦ (thirteenLQ a c : ℝ))
      (fun c ↦ (thirteenDQ c : ℝ)) (fun c hc ↦ by exact_mod_cast hD c hc) (fun a ha ↦ ?_) x
    have h := hdom a ha
    simp only [sumTo_eq, thirteenResidualT, qabs_eq] at h
    exact_mod_cast h
  have hrow : ∀ a b, (thirteenFormT a b : ℝ) * x a * x b
      = (if a = b then (thirteenDiagT a : ℝ) * x a ^ 2 else 0)
        + 8604 / 5 * (1701 / 2000) * ((zoneGramT a b : ℝ) * x a * x b)
        - (∑ i ∈ Finset.range 13,
            (thirteenEQ i a : ℝ) * (thirteenLamQ i : ℝ) * (thirteenEQ i b : ℝ))
          * x a * x b := by
    intro a b
    have hq : thirteenFormT a b = (if a = b then thirteenDiagT a else 0)
        + thirteenDepth * (1 - thirteenEta) * zoneGramT a b
        - ∑ i ∈ Finset.range 13, thirteenEQ i a * thirteenLamQ i * thirteenEQ i b := by
      simp only [thirteenFormT, thirteenDiagT, sumTo_eq]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hq]
    split_ifs with h
    · subst h
      push_cast [thirteenDepth, thirteenEta]
      ring
    · push_cast [thirteenDepth, thirteenEta]
      ring
  have hi := sum_sum_ite_eq 34 (fun a _ ↦ (thirteenDiagT a : ℝ) * x a ^ 2)
  have hq := quad_gram 34 13 (fun a i ↦ (thirteenEQ i a : ℝ)) (fun i ↦ (thirteenLamQ i : ℝ)) x
  beta_reduce at hi hq
  have hexp : ∑ a ∈ Finset.range 34, ∑ b ∈ Finset.range 34, (thirteenFormT a b : ℝ) * x a * x b
      = ∑ a ∈ Finset.range 34, ∑ b ∈ Finset.range 34,
          (if a = b then (thirteenDiagT a : ℝ) * x a ^ 2 else 0)
        + 8604 / 5 * (1701 / 2000) * ∑ a ∈ Finset.range 34, ∑ b ∈ Finset.range 34,
            (zoneGramT a b : ℝ) * x a * x b
        - ∑ a ∈ Finset.range 34, ∑ b ∈ Finset.range 34,
            (∑ i ∈ Finset.range 13,
                (thirteenEQ i a : ℝ) * (thirteenLamQ i : ℝ) * (thirteenEQ i b : ℝ))
              * x a * x b := by
    simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hpert := quad_perturb 34 (fun a b ↦ zoneCos (natDist a b) - zoneCos (a + b + 2))
    (fun a b ↦ (zoneGramT a b : ℝ)) (ε := 2 / 10000000) (by norm_num)
    (fun a _ b _ ↦ zoneGram_enclosure a b) x
  beta_reduce at hpert
  simp only [Nat.cast_ofNat] at hpert
  have hA2 : ∑ k ∈ Finset.range 34, ∑ l ∈ Finset.range 34,
        2 * x k * x l * (zoneCos (natDist k l) - zoneCos (k + l + 2))
      = 2 * ∑ k ∈ Finset.range 34, ∑ l ∈ Finset.range 34,
        (zoneCos (natDist k l) - zoneCos (k + l + 2)) * x k * x l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hP2 : ∑ k ∈ Finset.range 34, 2 * x k ^ 2 = 2 * ∑ k ∈ Finset.range 34, x k ^ 2 := by
    rw [Finset.mul_sum]
  have hP4 : ∑ i : Fin 13, thirteenLam i * (∑ a ∈ Finset.range 34, (thirteenEQ i a : ℝ) * x a) ^ 2
      = ∑ i ∈ Finset.range 13,
        (thirteenLamQ i : ℝ) * (∑ a ∈ Finset.range 34, (thirteenEQ i a : ℝ) * x a) ^ 2 :=
    Fin.sum_univ_eq_sum_range
      (fun i ↦ (thirteenLamQ i : ℝ) * (∑ a ∈ Finset.range 34, (thirteenEQ i a : ℝ) * x a) ^ 2) 13
  have hpi : (3141592 / 1000000 : ℝ) ^ 2 ≤ π ^ 2 := by
    have h : (3141592 / 1000000 : ℝ) < π := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d6
    exact pow_le_pow_left₀ (by norm_num) h.le 2
  have hdiag : 0 ≤ ∑ k ∈ Finset.range 34, ((((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
      - 11472 / 5 * (2 * x k ^ 2) - 2 * ((thirteenDiagT k : ℝ) * x k ^ 2) - 1 / 25 * x k ^ 2) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hc : (thirteenDiagT k : ℝ)
        = ((k : ℝ) + 1) ^ 2 * (3141592 / 1000000) ^ 2 - 11472 / 5 - 1 / 50 := by
      simp only [thirteenDiagT, piLoT, thirteenW0, thirteenReserve]
      push_cast
      ring
    have hk : 0 ≤ ((k : ℝ) + 1) ^ 2 * x k ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left hpi hk
    rw [hc]
    nlinarith [h]
  have hdsplit : ∑ k ∈ Finset.range 34, ((((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
      - 11472 / 5 * (2 * x k ^ 2) - 2 * ((thirteenDiagT k : ℝ) * x k ^ 2) - 1 / 25 * x k ^ 2)
      = ∑ k ∈ Finset.range 34, (((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
        - 11472 / 5 * ∑ k ∈ Finset.range 34, 2 * x k ^ 2
        - 2 * ∑ k ∈ Finset.range 34, (thirteenDiagT k : ℝ) * x k ^ 2
        - 1 / 25 * ∑ k ∈ Finset.range 34, x k ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hx2 : 0 ≤ ∑ k ∈ Finset.range 34, x k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k)
  linarith [hF, hexp, hi, hq, hpert, hA2, hP2, hP4, hdiag, hdsplit, hx2]

/-- The certificate with thirteen levels: the thirteen test functions, the thirteen levels and the
potential `thirteenW` satisfy every clause of `BoxCertificate`. -/
theorem thirteenBox_certificate : BoxCertificate thirteenW thirteenE thirteenLam := by
  obtain ⟨-, hlam, -, -, -⟩ := thirteenBox_table
  unfold BoxCertificate
  refine ⟨thirteenW_intervalIntegrable, thirteenE_continuous, thirteenE_zero, thirteenE_norm,
    fun i ↦ ?_, ?_⟩
  · unfold thirteenLam
    exact_mod_cast hlam i i.2
  intro S v v' hS hv hd hi hi2 h0 h1
  have ht := sine_tail hS hv hd hi hi2 h0 h1 34
  have hb : ∀ k : ℕ, ‖sineCoeff v (k + 1)‖ ^ 2
      = (sineCoeff v (k + 1)).re ^ 2 + (sineCoeff v (k + 1)).im ^ 2 := fun k ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hT : ∑ k ∈ Finset.range 34, (((k : ℝ) + 1) * π) ^ 2 * (2 * ‖sineCoeff v (k + 1)‖ ^ 2)
      = ∑ k ∈ Finset.range 34, (((k : ℝ) + 1) * π) ^ 2 * (2 * (sineCoeff v (k + 1)).re ^ 2)
        + ∑ k ∈ Finset.range 34, (((k : ℝ) + 1) * π) ^ 2 * (2 * (sineCoeff v (k + 1)).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hb]; ring
  have hS2 : ∑ k ∈ Finset.range 34, 2 * ‖sineCoeff v (k + 1)‖ ^ 2
      = ∑ k ∈ Finset.range 34, 2 * (sineCoeff v (k + 1)).re ^ 2
        + ∑ k ∈ Finset.range 34, 2 * (sineCoeff v (k + 1)).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hb]; ring
  have hI := integral_norm_sq_split hv 0 1
  have h35 : (((34 : ℕ) : ℝ) + 1) * π = 35 * π := by norm_num
  rw [hT, hS2, hI, h35] at ht
  have hcr : Continuous fun y ↦ (v y).re := Complex.continuous_re.comp hv
  have hci : Continuous fun y ↦ (v y).im := Complex.continuous_im.comp hv
  have hη1 : (1 : ℝ) - 299 / 2000 = 1701 / 2000 := by norm_num
  have hη2 : (1 : ℝ) - 1 / (299 / 2000) = -(1701 / 299) := by norm_num
  have hzr := zone_lower (fun y ↦ (v y).re) hcr 34 (fun k ↦ (sineCoeff v (k + 1)).re)
    (fun k ↦ (sineCoeff_re hv (k + 1)).symm) (η := 299 / 2000) (by norm_num) (by norm_num)
  have hzi := zone_lower (fun y ↦ (v y).im) hci 34 (fun k ↦ (sineCoeff v (k + 1)).im)
    (fun k ↦ (sineCoeff_im hv (k + 1)).symm) (η := 299 / 2000) (by norm_num) (by norm_num)
  beta_reduce at hzr hzi
  rw [hη1, hη2] at hzr hzi
  have hRr : 0 ≤ (∫ y in (0 : ℝ)..1, (v y).re ^ 2)
      - ∑ k ∈ Finset.range 34, 2 * (sineCoeff v (k + 1)).re ^ 2 := by
    rw [← integral_sub_proj_sq (fun y ↦ (v y).re) hcr 34 (fun k ↦ (sineCoeff v (k + 1)).re)
      fun k ↦ (sineCoeff_re hv (k + 1)).symm]
    exact intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ sq_nonneg _
  have hRi : 0 ≤ (∫ y in (0 : ℝ)..1, (v y).im ^ 2)
      - ∑ k ∈ Finset.range 34, 2 * (sineCoeff v (k + 1)).im ^ 2 := by
    rw [← integral_sub_proj_sq (fun y ↦ (v y).im) hci 34 (fun k ↦ (sineCoeff v (k + 1)).im)
      fun k ↦ (sineCoeff_im hv (k + 1)).symm]
    exact intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ sq_nonneg _
  obtain ⟨-, hW⟩ := integral_thirteenW_mul (f := fun y ↦ ‖v y‖ ^ 2) (by fun_prop)
  have hI1 := integral_norm_sq_split hv 0 (1 / 8)
  have hI2 := integral_norm_sq_split hv (7 / 8) 1
  have hFr := thirteenForm_nonneg fun k ↦ (sineCoeff v (k + 1)).re
  have hFi := thirteenForm_nonneg fun k ↦ (sineCoeff v (k + 1)).im
  beta_reduce at hFr hFi
  have hlo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi : (9.8696 : ℝ) < π ^ 2 := by nlinarith
  have hκ : 0 ≤ 1225 * π ^ 2 - 11472 / 5 + 8604 / 5 * -(1701 / 299) := by linarith
  have hκr := mul_nonneg hκ hRr
  have hκi := mul_nonneg hκ hRi
  have hΛ : ∑ i : Fin 13,
      thirteenLam i * ‖∫ x in (0 : ℝ)..1, starRingEnd ℂ (thirteenE i x) * v x‖ ^ 2
      = 2 * ∑ i : Fin 13, thirteenLam i
          * (∑ a ∈ Finset.range 34, (thirteenEQ i a : ℝ) * (sineCoeff v (a + 1)).re) ^ 2
        + 2 * ∑ i : Fin 13, thirteenLam i
          * (∑ a ∈ Finset.range 34, (thirteenEQ i a : ℝ) * (sineCoeff v (a + 1)).im) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [thirteenE_term hv i]; ring
  rw [hΛ, hW]
  linarith [ht, hzr, hzi, hI, hI1, hI2, hFr, hFi, hκr, hκi]

/-- `∑_i λ_i = -9162599/500`. -/
theorem thirteenLam_sum : ∑ i : Fin 13, thirteenLam i = -9162599 / 500 := by
  obtain ⟨-, -, -, -, h⟩ := thirteenBox_table
  have h' : ((sumTo (fun i ↦ thirteenLamQ i) 13 : ℚ) : ℝ) = -9162599 / 500 := by
    rw [h]
    norm_num
  rw [sumTo_eq] at h'
  push_cast at h'
  rw [← h']
  exact Fin.sum_univ_eq_sum_range (fun i ↦ (thirteenLamQ i : ℝ)) 13

theorem trapPhi_thirteenW_integral {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha8 : a ≤ 1 / 8) :
    ∫ x in (0 : ℝ)..1, thirteenW x * trapPhi A a x ^ 2
      = 11472 / 5 * (A * (1 - 4 * a / 3)) - 8604 / 5 * (A * (1 / 4 - 4 * a / 3)) := by
  have e : ∫ x in (0 : ℝ)..1, thirteenW x * trapPhi A a x ^ 2
      = ∫ x in (0 : ℝ)..1, thirteenW x * (A * trapProfile a x ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    simp only [trapPhi_sq_of_mem hA ha hy]
  obtain ⟨-, hW⟩ := integral_thirteenW_mul (f := fun y ↦ A * trapProfile a y ^ 2)
    (continuous_const.mul ((trapProfile_continuous a).pow 2))
  have hp := integral_trapProfile ha (by linarith) (H := fun s ↦ A * s ^ 2) (by fun_prop)
  obtain ⟨z1, z2⟩ := integral_trapProfile_zone ha ha8 (H := fun s ↦ A * s ^ 2) (by fun_prop)
  have hu : ∫ u in (0 : ℝ)..1, A * u ^ 2 = A / 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [e, hW, hp, z1, z2, hu]
  ring

/-- The cone of the certificate with thirteen levels on the trapezoid family: for `a ≤ 1/8`,
`K₃^cl A³ q³ ≤ 3 p² (A (w₀ p - d (1/4 - 4a/3)) + ∑ λ)` gives `JointLattice φ_{A,a}`. -/
theorem jointLattice_trapezoid_thirteen {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha8 : a ≤ 1 / 8)
    (h : Kcl3 * A ^ 3 * (1 - 20 * a / 13) ^ 3
      ≤ 3 * (1 - 4 * a / 3) ^ 2 * (A * (11472 / 5 * (1 - 4 * a / 3)
        - 8604 / 5 * (1 / 4 - 4 * a / 3)) - 9162599 / 500)) :
    JointLattice (trapPhi A a) := by
  have ha2 : a ≤ 1 / 2 := by linarith
  refine jointLattice_of_boxCertificate (trapPhi_periodic A a) (trapPhi_zero ha)
    thirteenBox_certificate ?_
  rw [trapPhi_sq_integral hA ha ha2, trapPhi_rpow_integral hA ha ha2,
    trapPhi_thirteenW_integral hA ha ha8, thirteenLam_sum, mul_pow, rpow_five_thirds_pow_three hA]
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  calc Kcl3 * (A ^ 5 * (1 - 20 * a / 13) ^ 3)
      = A ^ 2 * (Kcl3 * A ^ 3 * (1 - 20 * a / 13) ^ 3) := by ring
    _ ≤ A ^ 2 * (3 * (1 - 4 * a / 3) ^ 2 * (A * (11472 / 5 * (1 - 4 * a / 3)
        - 8604 / 5 * (1 / 4 - 4 * a / 3)) - 9162599 / 500)) :=
      mul_le_mul_of_nonneg_left h hA2
    _ = _ := by ring


/-- The middle of the height line: `JointLattice φ_{A, 3/26}` for `763/50 ≤ A ≤ 82/5`, by the
certificate with thirteen levels. The cone inequality is concave in `A` and holds at both ends;
between them the chord `A₁³ + (A - A₁)(A₁² + A₁A₂ + A₂²)` bounds `A³` from above. -/
theorem jointLattice_heightMiddle {A : ℝ} (h1 : 763 / 50 ≤ A) (h2 : A ≤ 82 / 5) :
    JointLattice (trapPhi A (3 / 26)) := by
  have hA : 0 ≤ A := by linarith
  have hK := Kcl3_lt_sharp
  have hp : (1 - 4 * (3 / 26 : ℝ) / 3) = 11 / 13 := by norm_num
  have hq : (1 - 20 * (3 / 26 : ℝ) / 13) = 139 / 169 := by norm_num
  have hz : (1 / 4 - 4 * (3 / 26 : ℝ) / 3) = 5 / 52 := by norm_num
  refine jointLattice_trapezoid_thirteen hA (by norm_num) (by norm_num) ?_
  rw [hp, hq, hz]
  have hc : A ^ 3 ≤ (763 / 50) ^ 3
      + (A - 763 / 50) * ((763 / 50) ^ 2 + 763 / 50 * (82 / 5) + (82 / 5) ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))
      (by linarith : (0 : ℝ) ≤ A + 763 / 50 + 82 / 5)]
  have hKA : Kcl3 * A ^ 3 ≤ 91157 / 10000 * A ^ 3 :=
    mul_le_mul_of_nonneg_right hK.le (pow_nonneg hA 3)
  nlinarith [hc, hKA, h1, h2]

/-- The whole height line `a = 3/26`: `JointLattice φ_{A, 3/26}` for every real `A`. For `A ≤ 0`
the member is `φ_{0, 3/26}`; the stationary level and the zone certificates cover `[0, 763/50]`,
the certificate with thirteen levels `[763/50, 82/5]`, the Neumann window with ramps `[82/5, ∞)`. -/
theorem jointLattice_heightLine_all (A : ℝ) : JointLattice (trapPhi A (3 / 26)) := by
  rcases le_total A 0 with h0 | h0
  · have e : trapPhi A (3 / 26) = trapPhi 0 (3 / 26) := by
      funext y
      simp only [trapPhi, Real.sqrt_eq_zero'.2 h0, Real.sqrt_zero]
    rw [e]
    exact jointLattice_heightLine le_rfl (by norm_num)
  rcases le_total A (763 / 50) with h1 | h1
  · exact jointLattice_heightLine h0 h1
  rcases le_total A (82 / 5) with h2 | h2
  · exact jointLattice_heightMiddle h1 h2
  · exact jointLattice_heightTail_ramp h2

end LiebThirringSum
