import DualMeanValueTwo.ModeLe

set_option autoImplicit false

/-!
# The far orientation: reduction of the mode bound to its hard zone

`ModeBound K M` for `K > M` is reduced by `modeBound_of_sphere` to the boundary circle
`|x|² = D Re x`, `D = (K+M)/K`. With `z = x/D` the circle is the Fejér circle
`|z|² = Re z`, `q(x) = P(z) = ∑_{j ≤ K} e_j z^j` with `e_j = ec K M j` positive and
non-increasing, and on that circle
`|1 - z|² = 1 - |z|²`.

The quantitative Eneström–Kakeya bound (`qek`): for real `e_0 ≥ e_1 ≥ ... ≥ e_N ≥ 0` and every
complex `z`, `(1 - |z|) P(|z|) ≤ |1 - z| |P(z)|` (both sides come from the telescoped identity
`ek_identity`, at `z` and at the real point `|z|`). On the Fejér circle this gives `|P(z)| ≥ 1` at
every point where the real inequality `1 - r² ≤ ((1 - r) P(r))²`, `r = |z|`, holds
(`one_le_norm_of_real`).
So the mode bound needs a separate argument only on the hard zone of the circle, the set of points
where this real inequality fails (`HardZone`, `modeBound_of_hardZone`, `statement_of_hardZone`).
-/

namespace DualMeanValueTwo

open Finset Complex

/-- The telescoped identity at a real point. -/
lemma ek_identity_real (e : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    (1 - r) * ∑ j ∈ range (N + 1), e j * r ^ j
      = e 0 - ∑ j ∈ range N, (e j - e (j + 1)) * r ^ (j + 1) - e N * r ^ (N + 1) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    ring

/-- Quantitative Eneström–Kakeya: for real `e_0 ≥ e_1 ≥ ... ≥ e_N ≥ 0` and every complex `z`,
`(1 - |z|) ∑ e_j |z|^j ≤ |1 - z| |∑ e_j z^j|`. -/
lemma qek (e : ℕ → ℝ) (N : ℕ) (hN : 0 ≤ e N) (hmono : ∀ j < N, e (j + 1) ≤ e j) (z : ℂ) :
    (1 - ‖z‖) * ∑ j ∈ range (N + 1), e j * ‖z‖ ^ j
      ≤ ‖1 - z‖ * ‖∑ j ∈ range (N + 1), (e j : ℂ) * z ^ j‖ := by
  rw [ek_identity_real, ← norm_mul, ek_identity e z N]
  set A : ℂ := ∑ j ∈ range N, ((e j - e (j + 1) : ℝ) : ℂ) * z ^ (j + 1)
  set B : ℂ := (e N : ℂ) * z ^ (N + 1)
  have hA : ‖A‖ ≤ ∑ j ∈ range N, (e j - e (j + 1)) * ‖z‖ ^ (j + 1) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hmono j (Finset.mem_range.mp hj)))]
  have hB : ‖B‖ = e N * ‖z‖ ^ (N + 1) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN]
  have h0 : e 0 ≤ ‖((e 0 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  have tri : ‖((e 0 : ℝ) : ℂ)‖ ≤ ‖((e 0 : ℝ) : ℂ) - A - B‖ + ‖A‖ + ‖B‖ := by
    calc ‖((e 0 : ℝ) : ℂ)‖ = ‖(((e 0 : ℝ) : ℂ) - A - B + A) + B‖ := by congr 1; ring
      _ ≤ ‖((e 0 : ℝ) : ℂ) - A - B + A‖ + ‖B‖ := norm_add_le _ _
      _ ≤ ‖((e 0 : ℝ) : ℂ) - A - B‖ + ‖A‖ + ‖B‖ := by gcongr; exact norm_add_le _ _
  linarith

/-- The scaled radius `r = |x|/D`, `D = (K+M)/K`. -/
noncomputable def farRad (K M : ℕ) (x : ℂ) : ℝ := ‖x‖ / (((K : ℝ) + M) / K)

/-- The real polynomial `P(r) = ∑_{j ≤ K} e_j r^j`. -/
noncomputable def farP (K M : ℕ) (r : ℝ) : ℝ := ∑ j ∈ range (K + 1), ec K M j * r ^ j

/-- `q(x) = P(x/D)`. -/
lemma one_add_shiftedS_eq_ec (K M : ℕ) (hK : 1 ≤ K) (x : ℂ) :
    1 + shiftedS M K x
      = ∑ j ∈ range (K + 1), (ec K M j : ℂ) * (x / ((((K : ℝ) + M) / K : ℝ) : ℂ)) ^ j := by
  set D := ((K : ℝ) + M) / K with hDdef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hD : 0 < D := by positivity
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [one_add_shiftedS_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hKMc : ((K : ℂ) + M) ≠ 0 := by
    have : (0 : ℝ) < (K : ℝ) + M := by positivity
    exact_mod_cast this.ne'
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
  unfold qc ec
  rw [div_pow, hDdef]
  push_cast
  rw [div_pow x, div_pow ((K : ℂ) + M) (K : ℂ) j]
  field_simp

lemma ec_zero (K M : ℕ) : ec K M 0 = 1 := by simp [ec]

lemma ec_nonneg (K M j : ℕ) (hK : 1 ≤ K) : 0 ≤ ec K M j := by
  unfold ec
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  positivity

/-- On the boundary circle, `|q(x)| ≥ 1` at every point where the real inequality
`1 - r² ≤ ((1 - r) P(r))²` holds, `r = |x|/D`. -/
theorem one_le_norm_of_real (K M : ℕ) (hK : 1 ≤ K) (x : ℂ)
    (hx : Complex.normSq x = (((K : ℝ) + M) / K) * x.re)
    (h : 1 - farRad K M x ^ 2 ≤ ((1 - farRad K M x) * farP K M (farRad K M x)) ^ 2) :
    1 ≤ ‖1 + shiftedS M K x‖ := by
  set D := ((K : ℝ) + M) / K with hDdef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hD : 0 < D := by positivity
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  set z : ℂ := x / (D : ℂ) with hz
  have hzr : ‖z‖ = farRad K M x := by
    rw [hz, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]; rfl
  set r := farRad K M x with hrdef
  have hq : 1 + shiftedS M K x = ∑ j ∈ range (K + 1), (ec K M j : ℂ) * z ^ j :=
    one_add_shiftedS_eq_ec K M hK x
  -- the Fejér circle: normSq z = Re z
  have hzc : Complex.normSq z = z.re := by
    have e1 : Complex.normSq z = Complex.normSq x / (D * D) := by
      rw [hz, Complex.normSq_div, Complex.normSq_ofReal]
    have e2 : z.re = x.re / D := by
      rw [hz, Complex.div_ofReal_re]
    rw [e1, e2, hx]; field_simp
  have hr0 : 0 ≤ r := by rw [← hzr]; exact norm_nonneg _
  have hr1 : r ≤ 1 := by
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have hns : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [← hzr]
    nlinarith [norm_nonneg z]
  -- |1 - z|² = 1 - r²
  have h1z : ‖1 - z‖ ^ 2 = 1 - r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← hzr, ← Complex.normSq_eq_norm_sq]
    have : Complex.normSq (1 - z) = 1 - 2 * z.re + Complex.normSq z := by
      rw [Complex.normSq_apply, Complex.normSq_apply]; simp; ring
    rw [this, hzc]; ring
  have hP0 : 0 ≤ farP K M r := by
    unfold farP
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ec_nonneg K M j hK) (pow_nonneg hr0 j)
  have hqek := qek (ec K M) K (ec_nonneg K M K hK) (fun j hj => ec_succ_le K M j hK hj) z
  rw [hzr, ← hq] at hqek
  change (1 - r) * farP K M r ≤ ‖1 - z‖ * ‖1 + shiftedS M K x‖ at hqek
  by_cases hz1 : ‖1 - z‖ = 0
  · -- z = 1: every term of P(1) is nonnegative and the term j = 0 is 1
    have hz1' : z = 1 := by
      have := norm_eq_zero.mp hz1
      linear_combination -this
    rw [hq, hz1']
    simp only [one_pow, mul_one]
    have hsum : (1 : ℝ) ≤ ∑ j ∈ range (K + 1), ec K M j := by
      rw [Finset.sum_range_succ', ec_zero]
      have : 0 ≤ ∑ j ∈ range K, ec K M (j + 1) :=
        Finset.sum_nonneg fun j _ => ec_nonneg K M (j + 1) hK
      linarith
    have hc : (∑ j ∈ range (K + 1), (ec K M j : ℂ))
        = ((∑ j ∈ range (K + 1), ec K M j : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact hsum
  · have hpos : 0 < ‖1 - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz1)
    have hlhs : 0 ≤ (1 - r) * farP K M r := mul_nonneg (by linarith) hP0
    have hge : ‖1 - z‖ ≤ (1 - r) * farP K M r := by
      nlinarith [h, h1z, hlhs, norm_nonneg (1 - z)]
    have : ‖1 - z‖ * 1 ≤ ‖1 - z‖ * ‖1 + shiftedS M K x‖ := by linarith
    exact le_of_mul_le_mul_left this hpos

/-- The hard zone of the boundary circle: the mode bound at the points where the real inequality of
`one_le_norm_of_real` fails. -/
def HardZone (K M : ℕ) : Prop :=
  ∀ x : ℂ, Complex.normSq x = (((K : ℝ) + M) / K) * x.re →
    ((1 - farRad K M x) * farP K M (farRad K M x)) ^ 2 < 1 - farRad K M x ^ 2 →
      1 ≤ ‖1 + shiftedS M K x‖

/-- The mode bound follows from its hard zone. -/
theorem modeBound_of_hardZone (K M : ℕ) (hK : 1 ≤ K) (h : HardZone K M) : ModeBound K M := by
  refine modeBound_of_sphere K M hK fun x hx => ?_
  by_cases hr : ((1 - farRad K M x) * farP K M (farRad K M x)) ^ 2 < 1 - farRad K M x ^ 2
  · exact h x hx hr
  · exact one_le_norm_of_real K M hK x hx (not_lt.mp hr)

/-- `HardZone` is satisfiable: every pair `(K, M)` with `K ≤ M` (by `modeBound_of_le`). -/
theorem hardZone_of_le (K M : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M) : HardZone K M :=
  fun x hx _ => modeBound_of_le K M hK hKM x (le_of_eq hx)

/-- `Statement` from the hard zone of the far orientation. -/
theorem statement_of_hardZone (H : ∀ k m : ℕ, 4 ≤ k → k + 2 ≤ m → HardZone m k) : Statement :=
  statement_of_modeBound_far fun k m hk hkm => modeBound_of_hardZone m k (by omega) (H k m hk hkm)

end DualMeanValueTwo
