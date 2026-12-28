import LiebThirringSum.SineTail

/-!
# A form certificate of the soft box

The soft box of period `1` is `φ(y) = √13 g(fract y)`, `g(t) = min(1, 26t/3, 26(1 - t)/3)`:
`∫₀¹ φ² = 11` and `∫₀¹ (φ²)^{5/3} = 13^{5/3} · 139/169`. The potential is `W = w₀ - d χ_Z`
on `[0, 1]` with `Z = [0, 1/8] ∪ [7/8, 1]`, `w₀ = 16731/10`, `d = 5746/5`, so
`∫₀¹ W φ² = 11 w₀ - 5d/4`.

The form inequality of `BoxCertificate W e λ` reduces to one quadratic form on `26` modes:
* the deflated Dirichlet inequality `sine_tail` with `P = 26`;
* the splitting `u² ≥ (1 - η) p² + (1 - 1/η) (u - p)²` on `Z`, `η = 1723/10000`, with the projection
  `p` of `u` on the first `26` sine modes and `∫₀¹ (u - p)² = ∫₀¹ u² - ∑_k 2 x_k²`;
* the zone Gram entries `Φ(|k - l|) - Φ(k + l)`, `Φ(m) = ∫_Z cos(mπy)`, in closed form
  `Φ(0) = 1/4`, `Φ(odd) = 0`, `Φ(2j) = sin(jπ/4)/(jπ)`, enclosed by rationals within `10⁻⁷`;
* a rational form with a factorization `L D Lᵀ` and a diagonally dominant residual, checked once by
  the kernel (`softBox_table`).

Main results: `softBox_certificate : BoxCertificate softW softE softLam` and
`jointLattice_softBox : JointLattice softPhi`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- Numerators of the eleven test vectors `ê_i` at the scale `10⁸`: coefficients in the
orthonormal sine basis `√2 sin(kπy)`, `k = 1, …, 26`. -/
def certENum : List (List ℤ) :=
  [[
    98257707, 0, -17166733, 0, -6585801, 0, -2528505, 0, -549594, 0, 321142, 0, 539283, 0, 416822,
    0, 181492, 0, -20880, 0, -124477, 0, -128451, 0, -70875, 0],
  [
    0, 94692570, 0, -30418552, 0, -9811445, 0, -3015123, 0, -50941, 0, 1005535, 0, 1037092, 0,
    622143, 0, 148109, 0, -171763, 0, -276199, 0, -210842, 0, -70197],
  [
    -12411304, 0, -89044033, 0, 42307486, 0, 10763419, 0, 2186460, 0, -993332, 0, -1741785, 0,
    -1347990, 0, -595993, 0, 46998, 0, 377784, 0, 396532, 0, 222532, 0],
  [
    0, -20409463, 0, -81743698, 0, 52839184, 0, 9800846, 0, 496578, 0, -2227885, 0, -2323001, 0,
    -1402975, 0, -365206, 0, 333364, 0, 569739, 0, 444267, 0, 156452],
  [
    7795887, 0, 26008615, 0, 73380736, 0, -61663436, 0, -7216825, 0, 1662211, 0, 3378417, 0,
    2625406, 0, 1198001, 0, -8731, 0, -636979, 0, -697321, 0, -406333, 0],
  [
    0, 14003054, 0, 29840534, 0, 64725381, 0, -68339619, 0, -3410874, 0, 3909377, 0, 4234090, 0,
    2593113, 0, 776207, 0, -445072, 0, -886842, 0, -723458, 0, -281138],
  [
    -6561397, 0, -19395237, 0, -32506542, 0, -56777937, 0, 72358662, 0, -1004464, 0, -5873403, 0,
    -4662050, 0, -2246823, 0, -224971, 0, 857475, 0, 1035766, 0, 648136, 0],
  [
    0, 12911398, 0, 24545979, 0, 34873263, 0, 50984489, 0, -72884215, 0, 5029695, 0, 7155317, 0,
    4590721, 0, 1670838, 0, -330699, 0, -1148585, 0, -1040140, 0, -475459],
  [
    6825017, 0, 19570412, 0, 29975936, 0, 37969447, 0, 49379386, 0, -68330483, 0, 7036094, 0,
    7289078, 0, 4027122, 0, 1039887, 0, -718888, 0, -1229399, 0, -905141, 0],
  [
    0, 13666567, 0, 25586888, 0, 34666469, 0, 41436433, 0, 53614223, 0, -57393926, 0, 5140323, 0,
    5766580, 0, 3054750, 0, 636046, 0, -686098, 0, -972857, 0, -629964],
  [
    -6004341, 0, -17358016, 0, -26978863, 0, -34550463, 0, -41703631, 0, -62292148, 0, 45887546,
    0, -466438, 0, -3217246, 0, -2123495, 0, -702555, 0, 201467, 0, 500536, 0]]

/-- Numerators of the unit lower triangular factor `L` at the scale `10⁸`. -/
def certLNum : List (List ℤ) :=
  [[
    100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    122236054, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, 111724835, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    140952536, 0, 93611942, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0],
  [
    0, 86868902, 0, 70447758, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0],
  [
    84992515, 0, 71213703, 0, 118501850, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0],
  [
    0, -8970919, 0, 51081834, 0, 148660765, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0],
  [
    -42802367, 0, 11010744, 0, 190218949, 0, 187418483, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -166272979, 0, 12074941, 0, 262321401, 0, 181568858, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0],
  [
    -216217679, 0, -69046870, 0, 298150360, 0, 341752494, 0, 178309155, 0, 100000000, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -361270847, 0, -22768041, 0, 444130466, 0, 331405490, 0, 180598811, 0, 100000000, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -301245496, 0, -52054177, 0, 657035509, 0, 709200771, 0, 374353404, 0, 214396442, 0,
    100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -596706115, 0, 67984811, 0, 1030395697, 0, 735491106, 0, 412337725, 0, 197190613, 0,
    100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -1350110326, 0, -749730728, 0, 164871897, 0, 579179811, 0, 445148060, 0, 311804329, 0,
    -257607168, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -1527706660, 0, -833181403, 0, -95249494, 0, 287542345, 0, 372986101, 0, 281863155, 0,
    -131273262, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -1603894381, 0, -1008080897, 0, -417365623, 0, 148210466, 0, 350993241, 0, 509090157, 0,
    464342995, 0, -64305374, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -1178613691, 0, -890071826, 0, -680973473, 0, -39438396, 0, 408589414, 0, 685987496, 0,
    107528050, 0, -84353255, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -651490646, 0, -495991992, 0, -576096254, 0, -215069612, 0, 243772329, 0, 766749595, 0,
    758584870, 0, 30894666, 0, -84923975, 0, 100000000, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -679420, 0, -324205019, 0, -712734223, 0, -175001627, 0, 499527466, 0, 1028709838, 0,
    189561872, 0, 10573241, 0, -40355608, 0, 100000000, 0, 0, 0, 0, 0, 0],
  [
    705255376, 0, 310461448, 0, -409232787, 0, -403866984, 0, 154236120, 0, 905020580, 0,
    623724176, 0, 113832087, 0, 16554304, 0, -47810026, 0, 100000000, 0, 0, 0, 0, 0],
  [
    0, 1122614521, 0, 356576468, 0, -396017939, 0, -155395063, 0, 511538139, 0, 1059486766, 0,
    152196815, 0, 94092725, 0, 39049906, 0, -20928151, 0, 100000000, 0, 0, 0, 0],
  [
    1559510997, 0, 860352607, 0, -102826677, 0, -379004282, 0, 68274373, 0, 757986946, 0,
    263491130, 0, 140067578, 0, 97900626, 0, 29934319, 0, -43214731, 0, 100000000, 0, 0, 0],
  [
    0, 1501488195, 0, 720912242, 0, 12686452, 0, -62536300, 0, 343943713, 0, 700629712, 0,
    60164012, 0, 120316409, 0, 85411133, 0, 2019681, 0, -60540180, 0, 100000000, 0, 0],
  [
    1444297655, 0, 854283944, 0, 167371165, 0, -185618646, 0, -25953795, 0, 319677353, 0,
    -89350889, 0, 99337531, 0, 113939458, 0, 74403867, 0, -7298149, 0, -79972843, 0, 100000000, 0],
  [
    0, 985622408, 0, 611877776, 0, 305157948, 0, 24931258, 0, 22870002, 0, 91052076, 0, -25039115,
    0, 81445698, 0, 78766797, 0, 20140933, 0, -27837435, 0, -79901506, 0, 100000000]]

/-- Numerators of the diagonal factor `D` at the scale `10⁴`. -/
def certDNum : List ℤ :=
  [
    9462, 19142, 20837, 14275, 14786, 16061, 29807, 32920, 34478, 31496, 32037, 37582, 83696,
    425364, 2567568, 3732108, 5061097, 7475906, 8817260, 16503496, 16422125, 19430611, 17477551,
    17066332, 17956496, 29454691]

/-- Numerators of the eleven levels `λ_i` at the scale `10⁴`. -/
def certLamNum : List ℤ :=
  [
    -16592284, -16146880, -15407178, -14377704, -13066212, -11486193, -9662157, -7644238,
    -5539740, -3550056, -1786042]

/-- The finite sum `f 0 + ⋯ + f (n - 1)` by structural recursion. -/
def sumTo (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- The absolute value of a rational number by one comparison. -/
def qabs (x : ℚ) : ℚ := if x < 0 then -x else x

/-- The test vector `ê_i`, coefficient of the mode `a + 1`. -/
def certE (i a : ℕ) : ℚ := ((certENum.getD i []).getD a 0 : ℚ) / 100000000

/-- The factor `L`. -/
def certL (a c : ℕ) : ℚ := ((certLNum.getD a []).getD c 0 : ℚ) / 100000000

/-- The factor `D`. -/
def certD (c : ℕ) : ℚ := (certDNum.getD c 0 : ℚ) / 10000

/-- The levels `λ_i`. -/
def certLam (i : ℕ) : ℚ := (certLamNum.getD i 0 : ℚ) / 10000

/-- Rational part of `sin(jπ/4)` by the residue `r` of `j` modulo `8`. -/
def sinQa (r : ℕ) : ℚ := if r = 2 then 1 else if r = 6 then -1 else 0

/-- Coefficient of `√2/2` in `sin(jπ/4)` by the residue `r` of `j` modulo `8`. -/
def sinQb (r : ℕ) : ℚ := if r = 1 ∨ r = 3 then 1 else if r = 5 ∨ r = 7 then -1 else 0

/-- A rational lower value of `√2/2`. -/
def sqrtHalfT : ℚ := 35355339 / 50000000

/-- A rational value of `1/π`. -/
def invPiT : ℚ := 159154943 / 500000000

/-- The rational value of the zone integral `Φ(m) = ∫_Z cos(mπy) dy`,
`Z = [0, 1/8] ∪ [7/8, 1]`. -/
def zoneCosT (m : ℕ) : ℚ :=
  if m = 0 then 1 / 4
  else if m % 2 = 1 then 0
  else (sinQa (m / 2 % 8) + sinQb (m / 2 % 8) * sqrtHalfT) * invPiT / ((m / 2 : ℕ) : ℚ)

/-- The distance of two natural numbers. -/
def natDist (a b : ℕ) : ℕ := if b ≤ a then a - b else b - a

/-- The rational zone Gram entry `Φ(k - l) - Φ(k + l)` of the modes `k = a + 1`, `l = b + 1`. -/
def zoneGramT (a b : ℕ) : ℚ := zoneCosT (natDist a b) - zoneCosT (a + b + 2)

/-- The plateau level `w₀ = 169 · 99/10` of the potential. -/
def softW0 : ℚ := 16731 / 10

/-- The depth `d = 169 · 68/10` of the zone well. -/
def softDepth : ℚ := 5746 / 5

/-- The splitting weight `η`. -/
def softEta : ℚ := 1723 / 10000

/-- The lower value `3.141592` of `π`. -/
def piLoT : ℚ := 3141592 / 1000000

/-- The diagonal reserve that absorbs the enclosure errors of the zone Gram entries. -/
def reserveT : ℚ := 3 / 500

/-- The rational form `F~` on the first `26` modes. -/
def formT (a b : ℕ) : ℚ :=
  (if a = b then ((a + 1 : ℕ) : ℚ) * ((a + 1 : ℕ) : ℚ) * (piLoT * piLoT) - softW0 - reserveT
    else 0)
    + softDepth * (1 - softEta) * zoneGramT a b
    - sumTo (fun i ↦ certLam i * certE i a * certE i b) 11

/-- The residual `F~ - L D Lᵀ`. -/
def residualT (a b : ℕ) : ℚ := formT a b - sumTo (fun c ↦ certL a c * certD c * certL b c) 26

/-- The fixed certificate of the soft box, checked once by the kernel (`decide +kernel` on this
one table): `D ≥ 0`, `λ_i ≤ 0`, `∑_k ê_ik² ≤ 1`, the residual `F~ - L D Lᵀ` is diagonally dominant,
and `∑_i λ_i = -115258684/10000`. -/
theorem softBox_table :
    (∀ c < 26, 0 ≤ certD c) ∧ (∀ i < 11, certLam i ≤ 0) ∧
      (∀ i < 11, sumTo (fun a ↦ certE i a * certE i a) 26 ≤ 1) ∧
      (∀ a < 26, sumTo (fun b ↦ qabs (residualT a b) + qabs (residualT b a)) 26
        ≤ 4 * residualT a a) ∧
      sumTo (fun i ↦ certLam i) 11 = -115258684 / 10000 := by
  decide +kernel

theorem sumTo_eq (f : ℕ → ℚ) (n : ℕ) : sumTo f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, Finset.sum_range_succ]

theorem qabs_eq (x : ℚ) : qabs x = |x| := by
  unfold qabs
  split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (not_lt.1 h)).symm

/-- The Gram identity `∑_{a,b} (∑_c L_ac D_c L_bc) x_a x_b = ∑_c D_c (∑_a L_ac x_a)²`. -/
theorem quad_gram (n r : ℕ) (L : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (x : ℕ → ℝ) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        (∑ c ∈ Finset.range r, L a c * D c * L b c) * x a * x b
      = ∑ c ∈ Finset.range r, D c * (∑ a ∈ Finset.range n, L a c * x a) ^ 2 := by
  calc _ = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range r,
          D c * (L a c * x a) * (L b c * x b) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
    _ = ∑ a ∈ Finset.range n, ∑ c ∈ Finset.range r, ∑ b ∈ Finset.range n,
          D c * (L a c * x a) * (L b c * x b) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c ∈ Finset.range r, ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
          D c * (L a c * x a) * (L b c * x b) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ ↦ by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- The diagonal sum of a double sum with a Kronecker factor. -/
theorem sum_sum_ite_eq (P : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P, (if k = l then f k l else 0)
      = ∑ k ∈ Finset.range P, f k k := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_ite_eq, if_pos hk]

/-- A diagonally dominant form is nonnegative: `∑_b (|R_ab| + |R_ba|) ≤ 4 R_aa` for every `a`
gives `∑_{a,b} R_ab x_a x_b ≥ 0`. -/
theorem quad_nonneg_of_dominant (n : ℕ) (R : ℕ → ℕ → ℝ)
    (hdom : ∀ a < n, ∑ b ∈ Finset.range n, (|R a b| + |R b a|) ≤ 4 * R a a) (x : ℕ → ℝ) :
    0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, R a b * x a * x b := by
  have hterm : ∀ a b, (if a = b then 2 * R a a * x a ^ 2 else 0)
      - |R a b| * x a ^ 2 / 2 - |R a b| * x b ^ 2 / 2 ≤ R a b * x a * x b := by
    intro a b
    split_ifs with h
    · subst h
      nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self (R a a))) (sq_nonneg (x a))]
    · have h4 : |x a| * |x b| ≤ x a ^ 2 / 2 + x b ^ 2 / 2 := by
        nlinarith [sq_nonneg (|x a| - |x b|), sq_abs (x a), sq_abs (x b)]
      have h3 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (R a b))
      have h5 := neg_abs_le (R a b * x a * x b)
      rw [abs_mul, abs_mul] at h5
      nlinarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.range n) ↦
    Finset.sum_le_sum fun b (_ : b ∈ Finset.range n) ↦ hterm a b
  have hsplit : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ((if a = b then 2 * R a a * x a ^ 2
        else 0) - |R a b| * x a ^ 2 / 2 - |R a b| * x b ^ 2 / 2)
      = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, (if a = b then 2 * R a a * x a ^ 2 else 0)
        - ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |R a b| * x a ^ 2 / 2
        - ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |R a b| * x b ^ 2 / 2 := by
    simp only [Finset.sum_sub_distrib]
  have hite : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      (if a = b then 2 * R a a * x a ^ 2 else 0)
      = ∑ a ∈ Finset.range n, 2 * R a a * x a ^ 2 :=
    sum_sum_ite_eq n fun a _ ↦ 2 * R a a * x a ^ 2
  have hswap : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |R a b| * x b ^ 2 / 2
      = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |R b a| * x a ^ 2 / 2 := Finset.sum_comm
  have hfin : ∑ a ∈ Finset.range n,
        x a ^ 2 / 2 * (4 * R a a - ∑ b ∈ Finset.range n, (|R a b| + |R b a|))
      = ∑ a ∈ Finset.range n, 2 * R a a * x a ^ 2
        - ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |R a b| * x a ^ 2 / 2
        - ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |R b a| * x a ^ 2 / 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul,
      ← Finset.sum_mul]
    ring
  have hnn : 0 ≤ ∑ a ∈ Finset.range n,
      x a ^ 2 / 2 * (4 * R a a - ∑ b ∈ Finset.range n, (|R a b| + |R b a|)) :=
    Finset.sum_nonneg fun a ha ↦
      mul_nonneg (by positivity) (sub_nonneg.2 (hdom a (Finset.mem_range.1 ha)))
  linarith

/-- A factorization `M = L D Lᵀ + R` with `D ≥ 0` and a diagonally dominant `R` makes the form of
`M` nonnegative. -/
theorem quad_nonneg_of_ldl (n : ℕ) (M L : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (hD : ∀ c < n, 0 ≤ D c)
    (hdom : ∀ a < n, ∑ b ∈ Finset.range n,
        (|M a b - ∑ c ∈ Finset.range n, L a c * D c * L b c|
          + |M b a - ∑ c ∈ Finset.range n, L b c * D c * L a c|)
      ≤ 4 * (M a a - ∑ c ∈ Finset.range n, L a c * D c * L a c)) (x : ℕ → ℝ) :
    0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, M a b * x a * x b := by
  have h1 := quad_nonneg_of_dominant n
    (fun a b ↦ M a b - ∑ c ∈ Finset.range n, L a c * D c * L b c) hdom x
  have h2 : 0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      (∑ c ∈ Finset.range n, L a c * D c * L b c) * x a * x b := by
    rw [quad_gram]
    exact Finset.sum_nonneg fun c hc ↦ mul_nonneg (hD c (Finset.mem_range.1 hc)) (sq_nonneg _)
  have h3 : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, M a b * x a * x b
      = (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
          (M a b - ∑ c ∈ Finset.range n, L a c * D c * L b c) * x a * x b)
        + ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
          (∑ c ∈ Finset.range n, L a c * D c * L b c) * x a * x b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  beta_reduce at h1
  linarith

/-- Entrywise closeness of two forms: `|A_ab - B_ab| ≤ ε` gives
`∑ A x x ≥ ∑ B x x - ε n ∑ x²`. -/
theorem quad_perturb (n : ℕ) (A B : ℕ → ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hAB : ∀ a < n, ∀ b < n, |A a b - B a b| ≤ ε) (x : ℕ → ℝ) :
    (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, B a b * x a * x b)
        - ε * n * ∑ a ∈ Finset.range n, x a ^ 2
      ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, A a b * x a * x b := by
  have hterm : ∀ a ∈ Finset.range n, ∀ b ∈ Finset.range n,
      B a b * x a * x b - ε * (|x a| * |x b|) ≤ A a b * x a * x b := by
    intro a ha b hb
    have h1 := hAB a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb)
    have h2 : |(A a b - B a b) * x a * x b| ≤ ε * (|x a| * |x b|) := by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h3 := neg_abs_le ((A a b - B a b) * x a * x b)
    have h4 : (A a b - B a b) * x a * x b = A a b * x a * x b - B a b * x a * x b := by ring
    linarith
  have hsum := Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hterm a ha b hb
  have hcs : (∑ a ∈ Finset.range n, |x a|) ^ 2 ≤ n * ∑ a ∈ Finset.range n, x a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun a ↦ |x a|)
    simpa [sq_abs] using this
  have hprod : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ε * (|x a| * |x b|)
      = ε * (∑ a ∈ Finset.range n, |x a|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
  simp only [Finset.sum_sub_distrib] at hsum
  rw [hprod] at hsum
  have h6 := mul_le_mul_of_nonneg_left hcs hε
  rw [← mul_assoc] at h6
  linarith

/-- `∫₀¹ cos(mπy) dy` is `1` for `m = 0` and `0` otherwise. -/
theorem integral_cos_nat_mul_pi (m : ℕ) :
    ∫ y in (0 : ℝ)..1, Real.cos (m * π * y) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm]
  · have hc : (m : ℝ) * π ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hm) Real.pi_ne_zero
    rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos]
    simp [Real.sin_nat_mul_pi]

/-- The product formula `sin(kπy) sin(lπy) = (cos(|k - l|πy) - cos((k + l)πy))/2`. -/
theorem sin_mul_sin_nat (k l : ℕ) (y : ℝ) :
    Real.sin (k * π * y) * Real.sin (l * π * y)
      = (Real.cos (natDist k l * π * y) - Real.cos (((k + l : ℕ) : ℝ) * π * y)) / 2 := by
  have hd : Real.cos (natDist k l * π * y) = Real.cos (k * π * y - l * π * y) := by
    unfold natDist
    split_ifs with h
    · rw [Nat.cast_sub h]
      congr 1
      ring
    · rw [Nat.cast_sub (by omega), ← Real.cos_neg]
      congr 1
      ring
  rw [hd, Real.cos_sub,
    show ((k + l : ℕ) : ℝ) * π * y = k * π * y + l * π * y by push_cast; ring, Real.cos_add]
  ring

/-- The zone integral `Φ(m) = ∫_Z cos(mπy) dy`, `Z = [0, 1/8] ∪ [7/8, 1]`. -/
noncomputable def zoneCos (m : ℕ) : ℝ :=
  (∫ y in (0 : ℝ)..1 / 8, Real.cos (m * π * y)) + ∫ y in (7 / 8 : ℝ)..1, Real.cos (m * π * y)

theorem zoneCos_zero : zoneCos 0 = 1 / 4 := by
  norm_num [zoneCos]

/-- `Φ(m) = (sin(mπ/8) + (-1)^m sin(mπ/8))/(mπ)` for `m ≠ 0`. -/
theorem zoneCos_pos {m : ℕ} (hm : m ≠ 0) :
    zoneCos m = (Real.sin (m * π / 8) + (-1) ^ m * Real.sin (m * π / 8)) / (m * π) := by
  have hc : (m : ℝ) * π ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hm) Real.pi_ne_zero
  have h1 : Real.sin (m * π * 1) = 0 := by rw [mul_one]; exact Real.sin_nat_mul_pi m
  have h7 : Real.sin (m * π * (7 / 8)) = -((-1) ^ m * Real.sin (m * π / 8)) := by
    rw [← Real.sin_nat_mul_pi_sub]
    congr 1
    ring
  have h8 : Real.sin (m * π * (1 / 8)) = Real.sin (m * π / 8) := by
    congr 1
    ring
  unfold zoneCos
  rw [intervalIntegral.integral_comp_mul_left Real.cos hc,
    intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos, integral_cos, h1, h7, h8,
    mul_zero, Real.sin_zero, smul_eq_mul, smul_eq_mul]
  ring

/-- `sin(jπ/4) = a_r + b_r √2/2` with `r = j mod 8`. -/
theorem sin_mul_pi_div_four (j : ℕ) :
    Real.sin (j * π / 4) = (sinQa (j % 8) : ℝ) + (sinQb (j % 8) : ℝ) * (√2 / 2) := by
  have hj : (j : ℝ) * π / 4 = ((j % 8 : ℕ) : ℝ) * π / 4 + ((j / 8 : ℕ) : ℝ) * (2 * π) := by
    have h' : (j : ℝ) = ((j % 8 : ℕ) : ℝ) + 8 * ((j / 8 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div j 8).symm
    rw [h']
    ring
  rw [hj, Real.sin_add_nat_mul_two_pi]
  have hr : j % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize j % 8 = r at hr ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨
      r = 5 ∨ r = 6 ∨ r = 7 := by omega
  · rw [show ((0 : ℕ) : ℝ) * π / 4 = 0 by simp, Real.sin_zero]
    norm_num [sinQa, sinQb]
  · rw [show ((1 : ℕ) : ℝ) * π / 4 = π / 4 by push_cast; ring, Real.sin_pi_div_four]
    norm_num [sinQa, sinQb]
  · rw [show ((2 : ℕ) : ℝ) * π / 4 = π / 2 by push_cast; ring, Real.sin_pi_div_two]
    norm_num [sinQa, sinQb]
  · rw [show ((3 : ℕ) : ℝ) * π / 4 = π - π / 4 by push_cast; ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
    norm_num [sinQa, sinQb]
  · rw [show ((4 : ℕ) : ℝ) * π / 4 = π by push_cast; ring, Real.sin_pi]
    norm_num [sinQa, sinQb]
  · rw [show ((5 : ℕ) : ℝ) * π / 4 = π / 4 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_four]
    norm_num [sinQa, sinQb]
  · rw [show ((6 : ℕ) : ℝ) * π / 4 = π / 2 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
    norm_num [sinQa, sinQb]
  · rw [show ((7 : ℕ) : ℝ) * π / 4 = 2 * π - π / 4 by push_cast; ring, Real.sin_two_pi_sub,
      Real.sin_pi_div_four]
    norm_num [sinQa, sinQb]

theorem sinQb_abs_le (r : ℕ) : |(sinQb r : ℝ)| ≤ 1 := by
  unfold sinQb
  split_ifs <;> norm_num

/-- `|1/π - 159154943/500000000| ≤ 7 · 10⁻⁸`. -/
theorem inv_pi_enclosure : |1 / π - 159154943 / 500000000| ≤ 7 / 100000000 := by
  have h1 : 1 / π < 1 / 3.141592 := one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_d6
  have h2 : 1 / 3.141593 < 1 / π := one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_d6
  rw [abs_le]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- `|√2/2 - 35355339/50000000| ≤ 10⁻⁸`. -/
theorem sqrt_half_enclosure : |√2 / 2 - 35355339 / 50000000| ≤ 1 / 100000000 := by
  have h1 : (141421356 / 100000000 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : √2 < 141421358 / 100000000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [abs_le]
  constructor <;> linarith

/-- The arithmetic of one enclosure: `|(2(A + Bs))/((J + J)π) - (A + B s~) p~ / J| ≤ 10⁻⁷`. -/
theorem enclosure_core {A B s sT pT J : ℝ} (hJ : 1 ≤ J) (hAB : |A + B * s| ≤ 1) (hB : |B| ≤ 1)
    (hp : |1 / π - pT| ≤ 7 / 100000000) (hs : |s - sT| ≤ 1 / 100000000) (hpT : 0 ≤ pT)
    (hpT1 : pT ≤ 1 / 3) :
    |(A + B * s + 1 * (A + B * s)) / ((J + J) * π) - (A + B * sT) * pT / J| ≤ 1 / 10000000 := by
  have hJ0 : 0 < J := by linarith
  have hJ' : J ≠ 0 := hJ0.ne'
  have hJJ : J + J ≠ 0 := by positivity
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hJπ : (J + J) * π ≠ 0 := mul_ne_zero hJJ hπ
  have key : (A + B * s + 1 * (A + B * s)) / ((J + J) * π) - (A + B * sT) * pT / J
      = ((A + B * s) * (1 / π - pT) + B * (s - sT) * pT) / J := by
    field_simp
    ring
  have hX : |(A + B * s) * (1 / π - pT)| ≤ 7 / 100000000 := by
    rw [abs_mul]
    calc |A + B * s| * |1 / π - pT| ≤ 1 * (7 / 100000000) :=
          mul_le_mul hAB hp (abs_nonneg _) zero_le_one
      _ = 7 / 100000000 := one_mul _
  have hY : |B * (s - sT) * pT| ≤ 1 / 100000000 * (1 / 3) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hpT]
    have h1 := mul_le_mul hB hs (abs_nonneg _) zero_le_one
    calc |B| * |s - sT| * pT ≤ 1 * (1 / 100000000) * (1 / 3) :=
          mul_le_mul h1 hpT1 hpT (by positivity)
      _ = 1 / 100000000 * (1 / 3) := by ring
  have hN : |(A + B * s) * (1 / π - pT) + B * (s - sT) * pT| ≤ 1 / 10000000 := by
    rw [abs_le] at hX hY ⊢
    constructor <;> linarith [hX.1, hX.2, hY.1, hY.2]
  rw [key, abs_div, abs_of_pos hJ0]
  calc |(A + B * s) * (1 / π - pT) + B * (s - sT) * pT| / J
      ≤ |(A + B * s) * (1 / π - pT) + B * (s - sT) * pT| := div_le_self (abs_nonneg _) hJ
    _ ≤ 1 / 10000000 := hN

/-- The rational values `zoneCosT m` enclose `Φ(m)` within `10⁻⁷` for every `m`. -/
theorem zoneCos_enclosure (m : ℕ) : |zoneCos m - (zoneCosT m : ℝ)| ≤ 1 / 10000000 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [zoneCos_zero]
    norm_num [zoneCosT]
  have hm0 : m ≠ 0 := hm.ne'
  rw [zoneCos_pos hm0]
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | hodd
  · have hj : j ≠ 0 := by omega
    have h3 : (j + j) / 2 = j := by omega
    have hodd' : ¬ (j + j) % 2 = 1 := by omega
    have hq : (zoneCosT (j + j) : ℝ) = ((sinQa (j % 8) : ℝ) + (sinQb (j % 8) : ℝ)
        * (35355339 / 50000000)) * (159154943 / 500000000) / j := by
      rw [zoneCosT, if_neg hm0, if_neg hodd', h3]
      first
        | (push_cast [sqrtHalfT, invPiT]; done)
        | (push_cast [sqrtHalfT, invPiT]; ring)
    have hsin : Real.sin (((j + j : ℕ) : ℝ) * π / 8) = Real.sin (j * π / 4) := by
      congr 1
      push_cast
      ring
    rw [Even.neg_one_pow (⟨j, rfl⟩ : Even (j + j)), hq, hsin, sin_mul_pi_div_four j, Nat.cast_add]
    have hJ : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    have hAB : |(sinQa (j % 8) : ℝ) + (sinQb (j % 8) : ℝ) * (√2 / 2)| ≤ 1 := by
      rw [← sin_mul_pi_div_four j]
      exact Real.abs_sin_le_one _
    exact enclosure_core hJ hAB (sinQb_abs_le _) inv_pi_enclosure sqrt_half_enclosure
      (by norm_num) (by norm_num)
  · have hmod : m % 2 = 1 := Nat.odd_iff.mp hodd
    rw [Odd.neg_one_pow hodd, zoneCosT, if_neg hm0, if_pos hmod]
    norm_num

/-- The square of a finite combination: `∫ (∑_k c_k f_k)² = ∑_{k,l} c_k c_l ∫ f_k f_l`. -/
theorem integral_sum_sq (a b : ℝ) (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ k, Continuous (f k))
    (P : ℕ) :
    ∫ y in a..b, (∑ k ∈ Finset.range P, c k * f k y) ^ 2
      = ∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P, c k * c l * ∫ y in a..b, f k y * f l y := by
  have hexp : ∀ y, (∑ k ∈ Finset.range P, c k * f k y) ^ 2
      = ∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P, c k * c l * (f k y * f l y) := by
    intro y
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum
    (f := fun k y ↦ ∑ l ∈ Finset.range P, c k * c l * (f k y * f l y)) fun k _ ↦
      (continuous_finsetSum _ fun l _ ↦
        continuous_const.mul ((hf k).mul (hf l))).intervalIntegrable a b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (f := fun l y ↦ c k * c l * (f k y * f l y)) fun l _ ↦
    (continuous_const.mul ((hf k).mul (hf l))).intervalIntegrable a b]
  exact Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _

/-- Orthogonality of the Dirichlet sine modes on `[0, 1]`. -/
theorem integral_sin_mul_sin (k l : ℕ) :
    ∫ y in (0 : ℝ)..1, Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * Real.sin (((l + 1 : ℕ) : ℝ) * π * y)
      = if k = l then 1 / 2 else 0 := by
  have h1 : natDist (k + 1) (l + 1) = 0 ↔ k = l := by
    unfold natDist
    split_ifs <;> omega
  have h2 : k + 1 + (l + 1) ≠ 0 := by omega
  simp_rw [sin_mul_sin_nat]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, integral_cos_nat_mul_pi,
    integral_cos_nat_mul_pi]
  · rw [if_neg h2]
    by_cases hkl : k = l
    · rw [if_pos (h1.2 hkl), if_pos hkl]
      ring
    · rw [if_neg (mt h1.1 hkl), if_neg hkl]
      ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

/-- `∫₀¹ (∑_k c_k sin((k+1)πy))² = ∑_k c_k²/2`. -/
theorem integral_sine_sum_sq (c : ℕ → ℝ) (P : ℕ) :
    ∫ y in (0 : ℝ)..1, (∑ k ∈ Finset.range P, c k * Real.sin (((k + 1 : ℕ) : ℝ) * π * y)) ^ 2
      = ∑ k ∈ Finset.range P, c k ^ 2 / 2 := by
  rw [integral_sum_sq 0 1 c (fun k y ↦ Real.sin (((k + 1 : ℕ) : ℝ) * π * y))
    (fun k ↦ by fun_prop) P]
  calc _ = ∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P, (if k = l then c k ^ 2 / 2 else 0) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          rw [integral_sin_mul_sin]
          split_ifs with h
          · subst h
            ring
          · ring
    _ = _ := sum_sum_ite_eq P fun k _ ↦ c k ^ 2 / 2

/-- The zone integral of a product of two sine modes. -/
theorem zone_sin_mul_sin (k l : ℕ) :
    (∫ y in (0 : ℝ)..1 / 8,
        Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * Real.sin (((l + 1 : ℕ) : ℝ) * π * y))
      + ∫ y in (7 / 8 : ℝ)..1,
        Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * Real.sin (((l + 1 : ℕ) : ℝ) * π * y)
      = (zoneCos (natDist k l) - zoneCos (k + l + 2)) / 2 := by
  have h1 : natDist (k + 1) (l + 1) = natDist k l := by
    unfold natDist
    split_ifs <;> omega
  have h2 : k + 1 + (l + 1) = k + l + 2 := by omega
  simp_rw [sin_mul_sin_nat, h1, h2]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_sub,
    intervalIntegral.integral_sub]
  · simp only [zoneCos]
    ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

/-- The projection on the first `P` sine modes: `∫₀¹ (u - p)² = ∫₀¹ u² - ∑_k 2 x_k²` with
`x_k = ∫₀¹ sin((k+1)πy) u(y) dy` and `p = ∑_k 2 x_k sin((k+1)πy)`. -/
theorem integral_sub_proj_sq (u : ℝ → ℝ) (hu : Continuous u) (P : ℕ) (x : ℕ → ℝ)
    (hx : ∀ k, ∫ y in (0 : ℝ)..1, Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * u y = x k) :
    ∫ y in (0 : ℝ)..1,
        (u y - ∑ k ∈ Finset.range P, 2 * x k * Real.sin (((k + 1 : ℕ) : ℝ) * π * y)) ^ 2
      = (∫ y in (0 : ℝ)..1, u y ^ 2) - ∑ k ∈ Finset.range P, 2 * x k ^ 2 := by
  have hs : ∀ k, Continuous fun y : ℝ ↦ Real.sin (((k + 1 : ℕ) : ℝ) * π * y) :=
    fun k ↦ by fun_prop
  have hp : Continuous fun y ↦
      ∑ k ∈ Finset.range P, 2 * x k * Real.sin (((k + 1 : ℕ) : ℝ) * π * y) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hs k)
  have hexp : ∀ y, (u y - ∑ k ∈ Finset.range P, 2 * x k * Real.sin (((k + 1 : ℕ) : ℝ) * π * y)) ^ 2
      = u y ^ 2 - 2 * ∑ k ∈ Finset.range P,
          2 * x k * (Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * u y)
        + (∑ k ∈ Finset.range P, 2 * x k * Real.sin (((k + 1 : ℕ) : ℝ) * π * y)) ^ 2 := by
    intro y
    have : ∑ k ∈ Finset.range P, 2 * x k * (Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * u y)
        = (∑ k ∈ Finset.range P, 2 * x k * Real.sin (((k + 1 : ℕ) : ℝ) * π * y)) * u y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [this]
    ring
  have hc1 : Continuous fun y ↦ ∑ k ∈ Finset.range P,
      2 * x k * (Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * u y) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul ((hs k).mul hu)
  have hc2 : Continuous fun y ↦ u y ^ 2 - 2 * ∑ k ∈ Finset.range P,
      2 * x k * (Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * u y) :=
    (hu.pow 2).sub (continuous_const.mul hc1)
  have hp2 : Continuous fun y ↦
      (∑ k ∈ Finset.range P, 2 * x k * Real.sin (((k + 1 : ℕ) : ℝ) * π * y)) ^ 2 := by fun_prop
  have hu2 : Continuous fun y ↦ u y ^ 2 := by fun_prop
  have hc3 : Continuous fun y ↦ 2 * ∑ k ∈ Finset.range P,
      2 * x k * (Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * u y) := by fun_prop
  simp_rw [hexp]
  rw [intervalIntegral.integral_add (hc2.intervalIntegrable 0 1) (hp2.intervalIntegrable 0 1),
    intervalIntegral.integral_sub (hu2.intervalIntegrable 0 1)
      (hc3.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum
      (f := fun k y ↦ 2 * x k * (Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * u y)) fun k _ ↦
        (continuous_const.mul ((hs k).mul hu)).intervalIntegrable 0 1,
    integral_sine_sum_sq]
  have h2 : ∑ k ∈ Finset.range P, ∫ y in (0 : ℝ)..1,
      2 * x k * (Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * u y)
      = ∑ k ∈ Finset.range P, 2 * x k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul, hx k]; ring
  rw [h2]
  have h3 : ∑ k ∈ Finset.range P, (2 * x k) ^ 2 / 2 = ∑ k ∈ Finset.range P, 2 * x k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h3]
  ring

/-- The splitting on the zone: `(1 - η) ∫_Z p² + (1 - 1/η) ∫₀¹ (u - p)² ≤ ∫_Z u²` for
`0 < η ≤ 1`. -/
theorem zone_split {u p : ℝ → ℝ} (hu : Continuous u) (hp : Continuous p) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    (1 - η) * ((∫ y in (0 : ℝ)..1 / 8, p y ^ 2) + ∫ y in (7 / 8 : ℝ)..1, p y ^ 2)
        + (1 - 1 / η) * ∫ y in (0 : ℝ)..1, (u y - p y) ^ 2
      ≤ (∫ y in (0 : ℝ)..1 / 8, u y ^ 2) + ∫ y in (7 / 8 : ℝ)..1, u y ^ 2 := by
  have hη0 : η ≠ 0 := hη.ne'
  have hpt : ∀ y, (1 - η) * p y ^ 2 + (1 - 1 / η) * (u y - p y) ^ 2 ≤ u y ^ 2 := by
    intro y
    have key : u y ^ 2 - ((1 - η) * p y ^ 2 + (1 - 1 / η) * (u y - p y) ^ 2)
        = (η * p y + (u y - p y)) ^ 2 / η := by
      field_simp
      ring
    have := div_nonneg (sq_nonneg (η * p y + (u y - p y))) hη.le
    linarith
  have hint : ∀ α β : ℝ, α ≤ β → (1 - η) * (∫ y in α..β, p y ^ 2)
      + (1 - 1 / η) * (∫ y in α..β, (u y - p y) ^ 2) ≤ ∫ y in α..β, u y ^ 2 := by
    intro α β hαβ
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_mono_on hαβ
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop) fun y _ ↦ hpt y
    all_goals (apply Continuous.intervalIntegrable; fun_prop)
  have h1 := hint 0 (1 / 8) (by norm_num)
  have h2 := hint (7 / 8) 1 (by norm_num)
  have hc : Continuous fun y ↦ (u y - p y) ^ 2 := by fun_prop
  have hq : (∫ y in (0 : ℝ)..1 / 8, (u y - p y) ^ 2) + (∫ y in (7 / 8 : ℝ)..1, (u y - p y) ^ 2)
      ≤ ∫ y in (0 : ℝ)..1, (u y - p y) ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 8))
      (hc.intervalIntegrable (1 / 8) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (1 / 8) (7 / 8))
      (hc.intervalIntegrable (7 / 8) 1)]
    have := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)
      fun y _ ↦ sq_nonneg (u y - p y)
    linarith
  have hη' : 1 - 1 / η ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hη]
    linarith
  have h3 := mul_le_mul_of_nonpos_left hq hη'
  linarith

/-- The zone lower bound in the sine coefficients `x_k` of `u`. -/
theorem zone_lower (u : ℝ → ℝ) (hu : Continuous u) (P : ℕ) (x : ℕ → ℝ)
    (hx : ∀ k, ∫ y in (0 : ℝ)..1, Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * u y = x k)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (1 - η) * (∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P,
        2 * x k * x l * (zoneCos (natDist k l) - zoneCos (k + l + 2)))
      + (1 - 1 / η) * ((∫ y in (0 : ℝ)..1, u y ^ 2) - ∑ k ∈ Finset.range P, 2 * x k ^ 2)
      ≤ (∫ y in (0 : ℝ)..1 / 8, u y ^ 2) + ∫ y in (7 / 8 : ℝ)..1, u y ^ 2 := by
  have hp : Continuous fun y ↦
      ∑ k ∈ Finset.range P, 2 * x k * Real.sin (((k + 1 : ℕ) : ℝ) * π * y) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (by fun_prop)
  have h := zone_split hu hp hη hη1
  beta_reduce at h
  rw [integral_sub_proj_sq u hu P x hx,
    integral_sum_sq 0 (1 / 8) (fun k ↦ 2 * x k) (fun k y ↦ Real.sin (((k + 1 : ℕ) : ℝ) * π * y))
      (fun k ↦ by fun_prop) P,
    integral_sum_sq (7 / 8) 1 (fun k ↦ 2 * x k) (fun k y ↦ Real.sin (((k + 1 : ℕ) : ℝ) * π * y))
      (fun k ↦ by fun_prop) P] at h
  have hz : ∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P, 2 * x k * (2 * x l) *
        (∫ y in (0 : ℝ)..1 / 8,
          Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * Real.sin (((l + 1 : ℕ) : ℝ) * π * y))
      + ∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P, 2 * x k * (2 * x l) *
        (∫ y in (7 / 8 : ℝ)..1,
          Real.sin (((k + 1 : ℕ) : ℝ) * π * y) * Real.sin (((l + 1 : ℕ) : ℝ) * π * y))
      = ∑ k ∈ Finset.range P, ∑ l ∈ Finset.range P,
        2 * x k * x l * (zoneCos (natDist k l) - zoneCos (k + l + 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_add, zone_sin_mul_sin]
    ring
  rw [hz] at h
  exact h

/-- The potential of the certificate: `w₀ - d` on `(-∞, 1/8] ∪ (7/8, ∞)` and `w₀` on
`(1/8, 7/8]`. -/
noncomputable def softW (y : ℝ) : ℝ :=
  if y ≤ 1 / 8 then 16731 / 10 - 5746 / 5
  else if y ≤ 7 / 8 then 16731 / 10 else 16731 / 10 - 5746 / 5

/-- A function equal on `(α, β]` to an integrable one is integrable with the same integral. -/
theorem integral_piece {F G : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hG : IntervalIntegrable G volume α β) (h : ∀ y ∈ Ioc α β, F y = G y) :
    IntervalIntegrable F volume α β ∧ ∫ y in α..β, F y = ∫ y in α..β, G y := by
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ] at hG ⊢
    exact hG.congr_fun (fun y hy ↦ (h y hy).symm) measurableSet_Ioc
  · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
    rw [uIoc_of_le hαβ] at hy
    exact h y hy

/-- `∫₀¹ W f = w₀ ∫₀¹ f - d ∫_Z f` for a continuous `f`. -/
theorem integral_softW_mul {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun y ↦ softW y * f y) volume 0 1 ∧
      ∫ y in (0 : ℝ)..1, softW y * f y
        = 16731 / 10 * (∫ y in (0 : ℝ)..1, f y)
          - 5746 / 5 * ((∫ y in (0 : ℝ)..1 / 8, f y) + ∫ y in (7 / 8 : ℝ)..1, f y) := by
  obtain ⟨i1, e1⟩ := integral_piece (F := fun y ↦ softW y * f y)
    (G := fun y ↦ (16731 / 10 - 5746 / 5) * f y) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    ((hf.intervalIntegrable _ _).const_mul _) fun y hy ↦ by simp only [softW, if_pos hy.2]
  obtain ⟨i2, e2⟩ := integral_piece (F := fun y ↦ softW y * f y) (G := fun y ↦ 16731 / 10 * f y)
    (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8) ((hf.intervalIntegrable _ _).const_mul _)
    fun y hy ↦ by simp only [softW, if_neg (not_le.2 hy.1), if_pos hy.2]
  obtain ⟨i3, e3⟩ := integral_piece (F := fun y ↦ softW y * f y)
    (G := fun y ↦ (16731 / 10 - 5746 / 5) * f y) (by norm_num : (7 / 8 : ℝ) ≤ 1)
    ((hf.intervalIntegrable _ _).const_mul _) fun y hy ↦ by
      simp only [softW, if_neg (not_le.2 (lt_trans (by norm_num : (1 / 8 : ℝ) < 7 / 8) hy.1)),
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

theorem softW_intervalIntegrable : IntervalIntegrable softW volume 0 1 := by
  have h := (integral_softW_mul (f := fun _ ↦ (1 : ℝ)) continuous_const).1
  simpa using h

/-- The eleven test functions `e_i(y) = √2 ∑_a ê_ia sin((a+1)πy)` on `[0, 1]`, extended by `0`
through the clamp `max 0 (min y 1)`. -/
noncomputable def softE (i : Fin 11) (x : ℝ) : ℂ :=
  ((√2 * ∑ a ∈ Finset.range 26,
    (certE i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * max 0 (min x 1)) : ℝ) : ℂ)

/-- The eleven levels as real numbers. -/
noncomputable def softLam (i : Fin 11) : ℝ := (certLam i : ℝ)

theorem softE_of_mem {i : Fin 11} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    softE i x = ((√2 * ∑ a ∈ Finset.range 26,
      (certE i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * x) : ℝ) : ℂ) := by
  rw [softE, min_eq_left hx.2, max_eq_right hx.1]

theorem softE_continuous (i : Fin 11) : Continuous (softE i) := by
  have h : Continuous fun x : ℝ ↦ √2 * ∑ a ∈ Finset.range 26,
      (certE i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * max 0 (min x 1)) := by fun_prop
  exact Complex.continuous_ofReal.comp h

theorem softE_zero (i : Fin 11) (x : ℝ) (hx : x ∉ Ioo (0 : ℝ) 1) : softE i x = 0 := by
  rcases le_or_gt x 0 with h | h
  · have hc : max 0 (min x 1) = 0 := by
      rw [min_eq_left (by linarith), max_eq_left h]
    rw [softE, hc]
    simp
  · have h1 : 1 ≤ x := by
      by_contra h'
      exact hx ⟨h, not_le.1 h'⟩
    have hc : max 0 (min x 1) = 1 := by
      rw [min_eq_right h1, max_eq_right zero_le_one]
    have hs : ∀ a : ℕ, Real.sin (((a + 1 : ℕ) : ℝ) * π * 1) = 0 := fun a ↦ by
      rw [mul_one]
      exact Real.sin_nat_mul_pi _
    rw [softE, hc]
    simp only [hs, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero]

theorem softE_norm (i : Fin 11) : ∫ x in (0 : ℝ)..1, ‖softE i x‖ ^ 2 ≤ 1 := by
  have h : ∫ x in (0 : ℝ)..1, ‖softE i x‖ ^ 2 = ∫ x in (0 : ℝ)..1,
      (∑ a ∈ Finset.range 26, √2 * (certE i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * x)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [softE_of_mem hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h, integral_sine_sum_sq (fun a ↦ √2 * (certE i a : ℝ)) 26]
  have h2 : ∀ a, (√2 * (certE i a : ℝ)) ^ 2 / 2 = (certE i a : ℝ) * (certE i a : ℝ) := fun a ↦ by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp_rw [h2]
  obtain ⟨-, -, hE, -, -⟩ := softBox_table
  have h' : ((sumTo (fun a ↦ certE i a * certE i a) 26 : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast hE i i.2
  rw [sumTo_eq] at h'
  push_cast at h'
  simpa using h'

theorem softE_inner (i : Fin 11) {v : ℝ → ℂ} (hv : Continuous v) :
    ∫ x in (0 : ℝ)..1, starRingEnd ℂ (softE i x) * v x
      = ∑ a ∈ Finset.range 26, ((√2 * (certE i a : ℝ) : ℝ) : ℂ) * sineCoeff v (a + 1) := by
  have h : ∀ x ∈ uIcc (0 : ℝ) 1, starRingEnd ℂ (softE i x) * v x
      = ∑ a ∈ Finset.range 26, ((√2 * (certE i a : ℝ) : ℝ) : ℂ)
        * ((Real.sin (((a + 1 : ℕ) : ℝ) * π * x) : ℂ) * v x) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    rw [softE_of_mem hx, Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_finsetSum
    (f := fun a x ↦ ((√2 * (certE i a : ℝ) : ℝ) : ℂ)
      * ((Real.sin (((a + 1 : ℕ) : ℝ) * π * x) : ℂ) * v x))
    fun a _ ↦ by apply Continuous.intervalIntegrable; fun_prop]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, sineCoeff]

theorem norm_sq_real_comb (n : ℕ) (c : ℕ → ℝ) (b : ℕ → ℂ) :
    ‖∑ a ∈ Finset.range n, (c a : ℂ) * b a‖ ^ 2
      = (∑ a ∈ Finset.range n, c a * (b a).re) ^ 2
        + (∑ a ∈ Finset.range n, c a * (b a).im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

theorem softE_term {v : ℝ → ℂ} (hv : Continuous v) (i : Fin 11) :
    ‖∫ x in (0 : ℝ)..1, starRingEnd ℂ (softE i x) * v x‖ ^ 2
      = 2 * (∑ a ∈ Finset.range 26, (certE i a : ℝ) * (sineCoeff v (a + 1)).re) ^ 2
        + 2 * (∑ a ∈ Finset.range 26, (certE i a : ℝ) * (sineCoeff v (a + 1)).im) ^ 2 := by
  rw [softE_inner i hv]
  have h := norm_sq_real_comb 26 (fun a ↦ √2 * (certE i a : ℝ)) (fun a ↦ sineCoeff v (a + 1))
  beta_reduce at h
  rw [h]
  have hs : ∀ w : ℕ → ℝ, (∑ a ∈ Finset.range 26, √2 * (certE i a : ℝ) * w a) ^ 2
      = 2 * (∑ a ∈ Finset.range 26, (certE i a : ℝ) * w a) ^ 2 := by
    intro w
    have e : ∑ a ∈ Finset.range 26, √2 * (certE i a : ℝ) * w a
        = √2 * ∑ a ∈ Finset.range 26, (certE i a : ℝ) * w a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [e, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs fun a ↦ (sineCoeff v (a + 1)).re, hs fun a ↦ (sineCoeff v (a + 1)).im]

theorem sineCoeff_re {v : ℝ → ℂ} (hv : Continuous v) (k : ℕ) :
    (sineCoeff v k).re = ∫ y in (0 : ℝ)..1, Real.sin (k * π * y) * (v y).re := by
  have hi : IntervalIntegrable (fun y : ℝ ↦ (Real.sin (k * π * y) : ℂ) * v y) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [sineCoeff, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hi]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]

theorem sineCoeff_im {v : ℝ → ℂ} (hv : Continuous v) (k : ℕ) :
    (sineCoeff v k).im = ∫ y in (0 : ℝ)..1, Real.sin (k * π * y) * (v y).im := by
  have hi : IntervalIntegrable (fun y : ℝ ↦ (Real.sin (k * π * y) : ℂ) * v y) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [sineCoeff, ← Complex.imCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM hi]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [Complex.imCLM_apply, Complex.im_ofReal_mul]

theorem integral_norm_sq_split {v : ℝ → ℂ} (hv : Continuous v) (a b : ℝ) :
    ∫ y in a..b, ‖v y‖ ^ 2 = (∫ y in a..b, (v y).re ^ 2) + ∫ y in a..b, (v y).im ^ 2 := by
  have h : ∀ y, ‖v y‖ ^ 2 = (v y).re ^ 2 + (v y).im ^ 2 := fun y ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp_rw [h]
  exact intervalIntegral.integral_add
    (((Complex.continuous_re.comp hv).pow 2).intervalIntegrable a b)
    (((Complex.continuous_im.comp hv).pow 2).intervalIntegrable a b)

/-- The diagonal of the rational form `F~`. -/
def diagT (a : ℕ) : ℚ := ((a + 1 : ℕ) : ℚ) * ((a + 1 : ℕ) : ℚ) * (piLoT * piLoT) - softW0 - reserveT

/-- The zone Gram entries are enclosed by the rational ones within `2 · 10⁻⁷`. -/
theorem zoneGram_enclosure (a b : ℕ) :
    |zoneCos (natDist a b) - zoneCos (a + b + 2) - (zoneGramT a b : ℝ)| ≤ 2 / 10000000 := by
  have h1 := zoneCos_enclosure (natDist a b)
  have h2 := zoneCos_enclosure (a + b + 2)
  rw [zoneGramT, Rat.cast_sub]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The finite form of the certificate is nonnegative on every real vector of `26` modes:
`∑_k ((k+1)π)² 2x_k² - w₀ ∑_k 2x_k² + d(1 - η) ∑_{k,l} 2x_k x_l (Φ(|k-l|) - Φ(k+l+2))
- 2 ∑_i λ_i (ê_i · x)² ≥ 0`. -/
theorem softForm_nonneg (x : ℕ → ℝ) :
    0 ≤ ∑ k ∈ Finset.range 26, (((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
      - 16731 / 10 * ∑ k ∈ Finset.range 26, 2 * x k ^ 2
      + 5746 / 5 * (8277 / 10000) * ∑ k ∈ Finset.range 26, ∑ l ∈ Finset.range 26,
          2 * x k * x l * (zoneCos (natDist k l) - zoneCos (k + l + 2))
      - 2 * ∑ i : Fin 11, softLam i * (∑ a ∈ Finset.range 26, (certE i a : ℝ) * x a) ^ 2 := by
  obtain ⟨hD, -, -, hdom, -⟩ := softBox_table
  have hF : 0 ≤ ∑ a ∈ Finset.range 26, ∑ b ∈ Finset.range 26, (formT a b : ℝ) * x a * x b := by
    refine quad_nonneg_of_ldl 26 (fun a b ↦ (formT a b : ℝ)) (fun a c ↦ (certL a c : ℝ))
      (fun c ↦ (certD c : ℝ)) (fun c hc ↦ by exact_mod_cast hD c hc) (fun a ha ↦ ?_) x
    have h := hdom a ha
    simp only [sumTo_eq, residualT, qabs_eq] at h
    exact_mod_cast h
  have hrow : ∀ a b, (formT a b : ℝ) * x a * x b
      = (if a = b then (diagT a : ℝ) * x a ^ 2 else 0)
        + 5746 / 5 * (8277 / 10000) * ((zoneGramT a b : ℝ) * x a * x b)
        - (∑ i ∈ Finset.range 11, (certE i a : ℝ) * (certLam i : ℝ) * (certE i b : ℝ))
          * x a * x b := by
    intro a b
    have hq : formT a b = (if a = b then diagT a else 0)
        + softDepth * (1 - softEta) * zoneGramT a b
        - ∑ i ∈ Finset.range 11, certE i a * certLam i * certE i b := by
      simp only [formT, diagT, sumTo_eq]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hq]
    split_ifs with h
    · subst h
      push_cast [softDepth, softEta]
      ring
    · push_cast [softDepth, softEta]
      ring
  have hi := sum_sum_ite_eq 26 (fun a _ ↦ (diagT a : ℝ) * x a ^ 2)
  have hq := quad_gram 26 11 (fun a i ↦ (certE i a : ℝ)) (fun i ↦ (certLam i : ℝ)) x
  beta_reduce at hi hq
  have hexp : ∑ a ∈ Finset.range 26, ∑ b ∈ Finset.range 26, (formT a b : ℝ) * x a * x b
      = ∑ a ∈ Finset.range 26, ∑ b ∈ Finset.range 26,
          (if a = b then (diagT a : ℝ) * x a ^ 2 else 0)
        + 5746 / 5 * (8277 / 10000) * ∑ a ∈ Finset.range 26, ∑ b ∈ Finset.range 26,
            (zoneGramT a b : ℝ) * x a * x b
        - ∑ a ∈ Finset.range 26, ∑ b ∈ Finset.range 26,
            (∑ i ∈ Finset.range 11, (certE i a : ℝ) * (certLam i : ℝ) * (certE i b : ℝ))
              * x a * x b := by
    simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hpert := quad_perturb 26 (fun a b ↦ zoneCos (natDist a b) - zoneCos (a + b + 2))
    (fun a b ↦ (zoneGramT a b : ℝ)) (ε := 2 / 10000000) (by norm_num)
    (fun a _ b _ ↦ zoneGram_enclosure a b) x
  beta_reduce at hpert
  simp only [Nat.cast_ofNat] at hpert
  have hA2 : ∑ k ∈ Finset.range 26, ∑ l ∈ Finset.range 26,
        2 * x k * x l * (zoneCos (natDist k l) - zoneCos (k + l + 2))
      = 2 * ∑ k ∈ Finset.range 26, ∑ l ∈ Finset.range 26,
        (zoneCos (natDist k l) - zoneCos (k + l + 2)) * x k * x l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hP2 : ∑ k ∈ Finset.range 26, 2 * x k ^ 2 = 2 * ∑ k ∈ Finset.range 26, x k ^ 2 := by
    rw [Finset.mul_sum]
  have hP4 : ∑ i : Fin 11, softLam i * (∑ a ∈ Finset.range 26, (certE i a : ℝ) * x a) ^ 2
      = ∑ i ∈ Finset.range 11,
        (certLam i : ℝ) * (∑ a ∈ Finset.range 26, (certE i a : ℝ) * x a) ^ 2 :=
    Fin.sum_univ_eq_sum_range
      (fun i ↦ (certLam i : ℝ) * (∑ a ∈ Finset.range 26, (certE i a : ℝ) * x a) ^ 2) 11
  have hpi : (3141592 / 1000000 : ℝ) ^ 2 ≤ π ^ 2 := by
    have h : (3141592 / 1000000 : ℝ) < π := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d6
    exact pow_le_pow_left₀ (by norm_num) h.le 2
  have hdiag : 0 ≤ ∑ k ∈ Finset.range 26, ((((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
      - 16731 / 10 * (2 * x k ^ 2) - 2 * ((diagT k : ℝ) * x k ^ 2) - 3 / 250 * x k ^ 2) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hc : (diagT k : ℝ)
        = ((k : ℝ) + 1) ^ 2 * (3141592 / 1000000) ^ 2 - 16731 / 10 - 3 / 500 := by
      simp only [diagT, piLoT, softW0, reserveT]
      push_cast
      ring
    have hk : 0 ≤ ((k : ℝ) + 1) ^ 2 * x k ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left hpi hk
    rw [hc]
    nlinarith [h]
  have hdsplit : ∑ k ∈ Finset.range 26, ((((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
      - 16731 / 10 * (2 * x k ^ 2) - 2 * ((diagT k : ℝ) * x k ^ 2) - 3 / 250 * x k ^ 2)
      = ∑ k ∈ Finset.range 26, (((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
        - 16731 / 10 * ∑ k ∈ Finset.range 26, 2 * x k ^ 2
        - 2 * ∑ k ∈ Finset.range 26, (diagT k : ℝ) * x k ^ 2
        - 3 / 250 * ∑ k ∈ Finset.range 26, x k ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hx2 : 0 ≤ ∑ k ∈ Finset.range 26, x k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k)
  linarith [hF, hexp, hi, hq, hpert, hA2, hP2, hP4, hdiag, hdsplit, hx2]

/-- The certificate of the soft box: the eleven test functions, the eleven levels and the
potential `softW` satisfy every clause of `BoxCertificate`. -/
theorem softBox_certificate : BoxCertificate softW softE softLam := by
  obtain ⟨-, hlam, -, -, -⟩ := softBox_table
  unfold BoxCertificate
  refine ⟨softW_intervalIntegrable, softE_continuous, softE_zero, softE_norm, fun i ↦ ?_, ?_⟩
  · unfold softLam
    exact_mod_cast hlam i i.2
  intro S v v' hS hv hd hi hi2 h0 h1
  have ht := sine_tail hS hv hd hi hi2 h0 h1 26
  have hb : ∀ k : ℕ, ‖sineCoeff v (k + 1)‖ ^ 2
      = (sineCoeff v (k + 1)).re ^ 2 + (sineCoeff v (k + 1)).im ^ 2 := fun k ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hT : ∑ k ∈ Finset.range 26, (((k : ℝ) + 1) * π) ^ 2 * (2 * ‖sineCoeff v (k + 1)‖ ^ 2)
      = ∑ k ∈ Finset.range 26, (((k : ℝ) + 1) * π) ^ 2 * (2 * (sineCoeff v (k + 1)).re ^ 2)
        + ∑ k ∈ Finset.range 26, (((k : ℝ) + 1) * π) ^ 2 * (2 * (sineCoeff v (k + 1)).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hb]; ring
  have hS2 : ∑ k ∈ Finset.range 26, 2 * ‖sineCoeff v (k + 1)‖ ^ 2
      = ∑ k ∈ Finset.range 26, 2 * (sineCoeff v (k + 1)).re ^ 2
        + ∑ k ∈ Finset.range 26, 2 * (sineCoeff v (k + 1)).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hb]; ring
  have hI := integral_norm_sq_split hv 0 1
  have h27 : (((26 : ℕ) : ℝ) + 1) * π = 27 * π := by norm_num
  rw [hT, hS2, hI, h27] at ht
  have hcr : Continuous fun y ↦ (v y).re := Complex.continuous_re.comp hv
  have hci : Continuous fun y ↦ (v y).im := Complex.continuous_im.comp hv
  have hη1 : (1 : ℝ) - 1723 / 10000 = 8277 / 10000 := by norm_num
  have hη2 : (1 : ℝ) - 1 / (1723 / 10000) = -(8277 / 1723) := by norm_num
  have hzr := zone_lower (fun y ↦ (v y).re) hcr 26 (fun k ↦ (sineCoeff v (k + 1)).re)
    (fun k ↦ (sineCoeff_re hv (k + 1)).symm) (η := 1723 / 10000) (by norm_num) (by norm_num)
  have hzi := zone_lower (fun y ↦ (v y).im) hci 26 (fun k ↦ (sineCoeff v (k + 1)).im)
    (fun k ↦ (sineCoeff_im hv (k + 1)).symm) (η := 1723 / 10000) (by norm_num) (by norm_num)
  beta_reduce at hzr hzi
  rw [hη1, hη2] at hzr hzi
  have hRr : 0 ≤ (∫ y in (0 : ℝ)..1, (v y).re ^ 2)
      - ∑ k ∈ Finset.range 26, 2 * (sineCoeff v (k + 1)).re ^ 2 := by
    rw [← integral_sub_proj_sq (fun y ↦ (v y).re) hcr 26 (fun k ↦ (sineCoeff v (k + 1)).re)
      fun k ↦ (sineCoeff_re hv (k + 1)).symm]
    exact intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ sq_nonneg _
  have hRi : 0 ≤ (∫ y in (0 : ℝ)..1, (v y).im ^ 2)
      - ∑ k ∈ Finset.range 26, 2 * (sineCoeff v (k + 1)).im ^ 2 := by
    rw [← integral_sub_proj_sq (fun y ↦ (v y).im) hci 26 (fun k ↦ (sineCoeff v (k + 1)).im)
      fun k ↦ (sineCoeff_im hv (k + 1)).symm]
    exact intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ sq_nonneg _
  obtain ⟨-, hW⟩ := integral_softW_mul (f := fun y ↦ ‖v y‖ ^ 2) (by fun_prop)
  have hI1 := integral_norm_sq_split hv 0 (1 / 8)
  have hI2 := integral_norm_sq_split hv (7 / 8) 1
  have hFr := softForm_nonneg fun k ↦ (sineCoeff v (k + 1)).re
  have hFi := softForm_nonneg fun k ↦ (sineCoeff v (k + 1)).im
  beta_reduce at hFr hFi
  have hlo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi : (9.8696 : ℝ) < π ^ 2 := by nlinarith
  have hκ : 0 ≤ 729 * π ^ 2 - 16731 / 10 + 5746 / 5 * -(8277 / 1723) := by linarith
  have hκr := mul_nonneg hκ hRr
  have hκi := mul_nonneg hκ hRi
  have hΛ : ∑ i : Fin 11, softLam i * ‖∫ x in (0 : ℝ)..1, starRingEnd ℂ (softE i x) * v x‖ ^ 2
      = 2 * ∑ i : Fin 11, softLam i
          * (∑ a ∈ Finset.range 26, (certE i a : ℝ) * (sineCoeff v (a + 1)).re) ^ 2
        + 2 * ∑ i : Fin 11, softLam i
          * (∑ a ∈ Finset.range 26, (certE i a : ℝ) * (sineCoeff v (a + 1)).im) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [softE_term hv i]; ring
  rw [hΛ, hW]
  linarith [ht, hzr, hzi, hI, hI1, hI2, hFr, hFi, hκr, hκi]

/-- The profile of the soft box on one period: `min(1, 26t/3, 26(1 - t)/3)`. -/
noncomputable def softProfile (t : ℝ) : ℝ := min 1 (min (26 / 3 * t) (26 / 3 * (1 - t)))

/-- The soft box of period `1`: `√13` times the profile of the fractional part. -/
noncomputable def softPhi (y : ℝ) : ℝ := √13 * softProfile (Int.fract y)

theorem softProfile_continuous : Continuous softProfile := by
  unfold softProfile
  fun_prop

theorem softProfile_zero : softProfile 0 = 0 := by
  rw [softProfile, mul_zero, min_eq_left (by norm_num : (0 : ℝ) ≤ 26 / 3 * (1 - 0)),
    min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem softProfile_one : softProfile 1 = 0 := by
  rw [softProfile, sub_self, mul_zero, min_eq_right (by norm_num : (0 : ℝ) ≤ 26 / 3 * 1),
    min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem softPhi_periodic : Function.Periodic softPhi 1 := fun y ↦ by
  simp only [softPhi, Int.fract_add_one]

theorem softPhi_zero : softPhi 0 = 0 := by
  rw [softPhi, Int.fract_zero, softProfile_zero, mul_zero]

theorem softPhi_eq {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : softPhi y = √13 * softProfile y := by
  rcases eq_or_lt_of_le hy.2 with h | h
  · rw [h, softPhi, Int.fract_one, softProfile_zero, softProfile_one]
  · rw [softPhi, Int.fract_eq_self.2 ⟨hy.1, h⟩]

theorem softPhi_sq {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : softPhi y ^ 2 = 13 * softProfile y ^ 2 := by
  rw [softPhi_eq hy, mul_pow, Real.sq_sqrt (by norm_num)]

theorem softProfile_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 26)) : softProfile t = 26 / 3 * t := by
  rw [softProfile, min_eq_left (by linarith [ht.2] : 26 / 3 * t ≤ 26 / 3 * (1 - t)),
    min_eq_right (by linarith [ht.2] : 26 / 3 * t ≤ 1)]

theorem softProfile_mid {t : ℝ} (ht : t ∈ Icc (3 / 26 : ℝ) (23 / 26)) : softProfile t = 1 := by
  rw [softProfile, min_eq_left (le_min (by linarith [ht.1]) (by linarith [ht.2]))]

theorem softProfile_right {t : ℝ} (ht : t ∈ Icc (23 / 26 : ℝ) 1) :
    softProfile t = 26 / 3 * (1 - t) := by
  rw [softProfile, min_eq_right (by linarith [ht.1] : 26 / 3 * (1 - t) ≤ 26 / 3 * t),
    min_eq_right (by linarith [ht.1] : 26 / 3 * (1 - t) ≤ 1)]

/-- The integrals of `H ∘ g` over `[0, 1]`, `[0, 1/8]` and `[7/8, 1]` through the slope integral
`S = ∫₀^{3/26} H(26s/3) ds`. -/
theorem integral_profile {H : ℝ → ℝ} (hH : Continuous H) :
    (∫ t in (0 : ℝ)..1, H (softProfile t))
        = 2 * (∫ s in (0 : ℝ)..3 / 26, H (26 / 3 * s)) + 10 / 13 * H 1 ∧
      (∫ t in (0 : ℝ)..1 / 8, H (softProfile t))
        = (∫ s in (0 : ℝ)..3 / 26, H (26 / 3 * s)) + 1 / 104 * H 1 ∧
      (∫ t in (7 / 8 : ℝ)..1, H (softProfile t))
        = (∫ s in (0 : ℝ)..3 / 26, H (26 / 3 * s)) + 1 / 104 * H 1 := by
  have hc : Continuous fun t ↦ H (softProfile t) := hH.comp softProfile_continuous
  have ii : ∀ α β : ℝ, IntervalIntegrable (fun t ↦ H (softProfile t)) volume α β :=
    fun α β ↦ hc.intervalIntegrable α β
  have hleft : ∫ t in (0 : ℝ)..3 / 26, H (softProfile t)
      = ∫ s in (0 : ℝ)..3 / 26, H (26 / 3 * s) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 26)] at ht
    simp only [softProfile_left ht]
  have hmid : ∀ α β : ℝ, 3 / 26 ≤ α → α ≤ β → β ≤ 23 / 26 →
      ∫ t in α..β, H (softProfile t) = (β - α) * H 1 := by
    intro α β h1 h2 h3
    have e : ∫ t in α..β, H (softProfile t) = ∫ _ in α..β, H 1 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le h2] at ht
      simp only [softProfile_mid (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
  have hright : ∫ t in (23 / 26 : ℝ)..1, H (softProfile t)
      = ∫ s in (0 : ℝ)..3 / 26, H (26 / 3 * s) := by
    have e : ∫ t in (23 / 26 : ℝ)..1, H (softProfile t)
        = ∫ t in (23 / 26 : ℝ)..1, H (26 / 3 * (1 - t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (23 / 26 : ℝ) ≤ 1)] at ht
      simp only [softProfile_right ht]
    rw [e, intervalIntegral.integral_comp_sub_left (fun s ↦ H (26 / 3 * s)) 1,
      show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 23 / 26 = 3 / 26 by norm_num]
  have h0 := intervalIntegral.integral_add_adjacent_intervals (ii 0 (3 / 26))
    (ii (3 / 26) (23 / 26))
  have h1 := intervalIntegral.integral_add_adjacent_intervals (ii 0 (23 / 26)) (ii (23 / 26) 1)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (ii 0 (3 / 26)) (ii (3 / 26) (1 / 8))
  have h3 := intervalIntegral.integral_add_adjacent_intervals (ii (7 / 8) (23 / 26))
    (ii (23 / 26) 1)
  have m1 := hmid (3 / 26) (23 / 26) le_rfl (by norm_num) le_rfl
  have m2 := hmid (3 / 26) (1 / 8) le_rfl (by norm_num) (by norm_num)
  have m3 := hmid (7 / 8) (23 / 26) (by norm_num) (by norm_num) le_rfl
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem integral_slope_sq : ∫ s in (0 : ℝ)..3 / 26, 13 * (26 / 3 * s) ^ 2 = 1 / 2 := by
  have e : ∀ s : ℝ, 13 * (26 / 3 * s) ^ 2 = 13 * (26 / 3) ^ 2 * s ^ 2 := fun s ↦ by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

theorem integral_sq_rpow_unit : ∫ u in (0 : ℝ)..1, (u ^ 2) ^ ((5 : ℝ) / 3) = 3 / 13 := by
  have h : ∀ u ∈ uIcc (0 : ℝ) 1, (u ^ 2) ^ ((5 : ℝ) / 3) = u ^ ((10 : ℝ) / 3) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1]
    norm_num
  rw [intervalIntegral.integral_congr h, integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]

theorem integral_slope_rpow :
    ∫ s in (0 : ℝ)..3 / 26, (13 * (26 / 3 * s) ^ 2) ^ ((5 : ℝ) / 3)
      = 3 / 26 * (13 ^ ((5 : ℝ) / 3) * (3 / 13)) := by
  rw [intervalIntegral.integral_comp_mul_left (fun u ↦ (13 * u ^ 2) ^ ((5 : ℝ) / 3))
      (by norm_num : (26 / 3 : ℝ) ≠ 0), mul_zero,
    show (26 / 3 : ℝ) * (3 / 26) = 1 by norm_num]
  have h : ∀ u ∈ uIcc (0 : ℝ) 1,
      (13 * u ^ 2) ^ ((5 : ℝ) / 3) = 13 ^ ((5 : ℝ) / 3) * (u ^ 2) ^ ((5 : ℝ) / 3) :=
    fun u _ ↦ Real.mul_rpow (by norm_num) (sq_nonneg u)
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    integral_sq_rpow_unit, smul_eq_mul, show ((26 : ℝ) / 3)⁻¹ = 3 / 26 by norm_num]

/-- `∫₀¹ φ² = 11` and `∫₀¹ W φ² = 11 w₀ - 5d/4`. -/
theorem softPhi_integrals :
    (∫ x in (0 : ℝ)..1, softPhi x ^ 2) = 11 ∧
      (∫ x in (0 : ℝ)..1, softW x * softPhi x ^ 2)
        = 16731 / 10 * 11 - 5746 / 5 * (5 / 8 + 5 / 8) := by
  obtain ⟨p1, p2, p3⟩ := integral_profile (H := fun s ↦ 13 * s ^ 2) (by fun_prop)
  have hs := integral_slope_sq
  have e1 : ∫ x in (0 : ℝ)..1, softPhi x ^ 2 = ∫ x in (0 : ℝ)..1, 13 * softProfile x ^ 2 := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    exact softPhi_sq hy
  have e2 : ∫ x in (0 : ℝ)..1, softW x * softPhi x ^ 2
      = ∫ x in (0 : ℝ)..1, softW x * (13 * softProfile x ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    simp only [softPhi_sq hy]
  obtain ⟨-, hW⟩ := integral_softW_mul (f := fun y ↦ 13 * softProfile y ^ 2)
    (continuous_const.mul (softProfile_continuous.pow 2))
  refine ⟨?_, ?_⟩
  · rw [e1]
    linarith
  · rw [e2, hW]
    linarith

/-- `∫₀¹ (φ²)^{5/3} = 13^{5/3} · 139/169`. -/
theorem integral_softPhi_rpow :
    ∫ x in (0 : ℝ)..1, (softPhi x ^ 2) ^ ((5 : ℝ) / 3) = 13 ^ ((5 : ℝ) / 3) * (139 / 169) := by
  have hH : Continuous fun s : ℝ ↦ (13 * s ^ 2) ^ ((5 : ℝ) / 3) :=
    (continuous_const.mul (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by norm_num)
  obtain ⟨p1, -, -⟩ := integral_profile hH
  have e : ∫ x in (0 : ℝ)..1, (softPhi x ^ 2) ^ ((5 : ℝ) / 3)
      = ∫ x in (0 : ℝ)..1, (13 * softProfile x ^ 2) ^ ((5 : ℝ) / 3) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    simp only [softPhi_sq hy]
  rw [e, p1, integral_slope_rpow, one_pow, mul_one]
  ring

theorem rpow_five_thirds_cube : ((13 : ℝ) ^ ((5 : ℝ) / 3)) ^ 3 = 371293 := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 13),
    show (5 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- `K₃^cl ≤ 46/5`. -/
theorem Kcl3_le : Kcl3 ≤ 46 / 5 := by
  have h6 : (0 : ℝ) ≤ 6 * Real.pi ^ 2 := by positivity
  have hy : ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) ^ 3 = (6 * Real.pi ^ 2) ^ 2 := by
    rw [← Real.rpow_mul_natCast h6]
    norm_num
  have hhi : Real.pi < 3.15 := Real.pi_lt_d2
  have hp2 : Real.pi ^ 2 < 9.9225 := by nlinarith [Real.pi_pos]
  have hp4 : (Real.pi ^ 2) ^ 2 < 98.46 := by nlinarith [pow_pos Real.pi_pos 2]
  refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by norm_num) ?_
  rw [Kcl3, mul_pow, hy]
  nlinarith

/-- `∑_i λ_i = -115258684/10000`. -/
theorem softLam_sum : ∑ i : Fin 11, softLam i = -115258684 / 10000 := by
  obtain ⟨-, -, -, -, h⟩ := softBox_table
  have h' : ((sumTo (fun i ↦ certLam i) 11 : ℚ) : ℝ) = -115258684 / 10000 := by
    rw [h]
    norm_num
  rw [sumTo_eq] at h'
  push_cast at h'
  rw [← h']
  exact Fin.sum_univ_eq_sum_range (fun i ↦ (certLam i : ℝ)) 11

/-- The joint lattice inequality holds at the soft box. -/
theorem jointLattice_softBox : JointLattice softPhi := by
  refine jointLattice_of_boxCertificate softPhi_periodic softPhi_zero softBox_certificate ?_
  obtain ⟨h1, h2⟩ := softPhi_integrals
  rw [h1, h2, integral_softPhi_rpow, softLam_sum, mul_pow, rpow_five_thirds_cube]
  have hK := Kcl3_le
  nlinarith

end LiebThirringSum
