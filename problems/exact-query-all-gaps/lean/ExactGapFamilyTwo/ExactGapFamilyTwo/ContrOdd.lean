import ExactGapFamilyTwo.Contr

/-!
# The contraction of the odd row

For odd `m = 2K + 1` let `M₁(s) = Π_K(s + 1) = ∏_{j=1}^{K} ((s + 1)² - 4 j²)` (`L(s) / (s + 1)`,
`L` with the roots `-m, -m + 2, …, m - 2`; `Contr.piC` at the shifted argument), so that
`M₁(m) = Π_K(mm K)`. The remainder of `M₁` modulo `1 + X²` is `c₀ + c₁ X` (`cR`, a recursion in
`K`), with `c₀² + c₁² = nO K = ∏_{j=1}^{K} (4 + 16 j⁴)` (`cR_norm`), and the remainder term is
`W(s) = (s - m) ((m c₀ - c₁) s - (c₀ + m c₁)) / (1 + m²)` (`wO`).

Main result `contrOdd`: for every `K ≥ 3` (`m ≥ 7`) and `s ∈ [-m, m]`,
`(1 + m²) (M₁(s)² + W(s)²) ≤ (1 + s²) M₁(m)²`.

The proof is the proof of `Contr.contr` at the shifted argument `t = s + 1`: the bound `SO θ K`
on `t ∈ [-2K, 2K]` goes from `θ = 1` at `K = 1` to `θ = 1 / 4` at every `K ≥ 2` (`stepSO`
from the three parts `stepA`, `stepB`, `stepC`), one factor near the top (`oneFactor`),
`16 m² nO K ≤ 3 Π_K(mm K)²` for `K ≥ 3` (`qBoundO`), Lagrange's identity for `W` (`wBoundO`),
and `Contr.polyA` at the accepting end.
The polynomial inequalities `pA`, `pB`, `pC`, `pQ` are proved by the shift `M = u + M₀`, after
which every coefficient is nonnegative. The base `K = 1` of `SO` is one interval inequality of
degree four; the base `K = 3` of `qBoundO` is one numeral comparison (`norm_num`).

No `decide`, no `fin_cases`. `omega` is used 6 times, only on natural-number side conditions
of the induction index: `stepC` 1 (`K = K₀ + 1`), `SO_quarter` 3 (`K = K₀ + 1`, `1 ≤ K₀` twice),
`contrOdd` 2 (`2 ≤ K`, `K = K₀ + 1`).
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

namespace ContrOdd

open Finset Contr

/-- The odd number of variables `m = 2K + 1`. -/
noncomputable def mo (K : ℕ) : ℝ := 2 * K + 1

/-- `nO K = ∏_{j=1}^{K} (4 + 16 j⁴) = |M₁(i)|²`. -/
noncomputable def nO (K : ℕ) : ℝ := ∏ j ∈ range K, (4 + 16 * ((j : ℝ) + 1) ^ 4)

/-- The remainder `(c₀, c₁)` of `M₁ = Π_K(X + 1)` modulo `1 + X²`. -/
noncomputable def cR : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | K + 1 => (-2 * (cR K).2 - 4 * ((K : ℝ) + 1) ^ 2 * (cR K).1,
      2 * (cR K).1 - 4 * ((K : ℝ) + 1) ^ 2 * (cR K).2)

/-- `M₁(s) = Π_K(s + 1)`. -/
noncomputable def mO (K : ℕ) (s : ℝ) : ℝ := piC K (s + 1)

/-- The remainder term `W(s) = (s - m) ((m c₀ - c₁) s - (c₀ + m c₁)) / (1 + m²)`. -/
noncomputable def wO (K : ℕ) (s : ℝ) : ℝ :=
  (s - mo K) * ((mo K * (cR K).1 - (cR K).2) * s - ((cR K).1 + mo K * (cR K).2)) /
    (1 + mo K ^ 2)

theorem mm_eq (K : ℕ) : mm K = mo K + 1 := by simp only [mm, mo]; ring

theorem mo_succ (K : ℕ) : mo (K + 1) = mo K + 2 := by simp only [mo]; push_cast; ring

theorem nO_succ (K : ℕ) : nO (K + 1) = nO K * (4 + mm K ^ 4) := by
  rw [nO, nO, prod_range_succ]; simp only [mm]; ring

theorem nO_nonneg (K : ℕ) : 0 ≤ nO K := prod_nonneg fun _ _ => by positivity

/-- `c₀² + c₁² = nO K`. -/
theorem cR_norm (K : ℕ) : (cR K).1 ^ 2 + (cR K).2 ^ 2 = nO K := by
  induction K with
  | zero => simp [cR, nO]
  | succ K ih =>
    rw [nO_succ, ← ih]
    simp only [cR, mm]
    ring

/-! ### The remainder term -/

/-- Lagrange's identity in the form used for `W`. -/
theorem lagrange (m c0 c1 s : ℝ) :
    ((m * c0 - c1) * s - (c0 + m * c1)) ^ 2 ≤ (1 + m ^ 2) * (c0 ^ 2 + c1 ^ 2) * (1 + s ^ 2) := by
  nlinarith [sq_nonneg ((m * c0 - c1) + (c0 + m * c1) * s)]

/-- `(1 + m²) W(s)² ≤ nO (m - s)² (1 + s²)`. -/
theorem wBoundO (K : ℕ) (s : ℝ) :
    (1 + mo K ^ 2) * wO K s ^ 2 ≤ nO K * (mo K - s) ^ 2 * (1 + s ^ 2) := by
  have hpos : 0 < 1 + mo K ^ 2 := by positivity
  have key : (1 + mo K ^ 2) * wO K s ^ 2 * (1 + mo K ^ 2) =
      (s - mo K) ^ 2 * ((mo K * (cR K).1 - (cR K).2) * s - ((cR K).1 + mo K * (cR K).2)) ^ 2 := by
    rw [wO, div_pow]
    field_simp
  have hcs := lagrange (mo K) (cR K).1 (cR K).2 s
  rw [cR_norm] at hcs
  have h2 : (s - mo K) ^ 2 *
        ((mo K * (cR K).1 - (cR K).2) * s - ((cR K).1 + mo K * (cR K).2)) ^ 2 ≤
      nO K * (mo K - s) ^ 2 * (1 + s ^ 2) * (1 + mo K ^ 2) := by
    calc (s - mo K) ^ 2 *
          ((mo K * (cR K).1 - (cR K).2) * s - ((cR K).1 + mo K * (cR K).2)) ^ 2
        ≤ (s - mo K) ^ 2 * ((1 + mo K ^ 2) * nO K * (1 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = nO K * (mo K - s) ^ 2 * (1 + s ^ 2) * (1 + mo K ^ 2) := by ring
  rw [← key] at h2
  exact le_of_mul_le_mul_right h2 hpos

/-! ### Polynomial inequalities (shift `M = u + M₀`, nonnegative coefficients) -/

theorem pA (M : ℝ) (hM : 4 ≤ M) :
    (1 + (M + 1) ^ 2) * 16 * (M - 1) ^ 2 * (M + 2) ^ 2 ≤
      4 * (1 + (M - 1) ^ 2) * M ^ 4 * (M + 1) ^ 2 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ M = u + 4 := ⟨M - 4, by linarith, by ring⟩
  nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5, pow_nonneg hu 6,
    pow_nonneg hu 7, pow_nonneg hu 8]

theorem pB (M : ℝ) (hM : 4 ≤ M) :
    (1 + (M + 1) ^ 2) * (M + 2) ^ 2 ≤ 4 * (M + 1) ^ 2 * (1 + (M - 1) ^ 2) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ M = u + 4 := ⟨M - 4, by linarith, by ring⟩
  nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4]

theorem pC (M : ℝ) (hM : 4 ≤ M) :
    (1 + (M + 1) ^ 2) * (M + 2) ^ 2 ≤ 4 * (1 + (M - 3) ^ 2) * M ^ 2 * (M + 1) ^ 2 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ M = u + 4 := ⟨M - 4, by linarith, by ring⟩
  nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5, pow_nonneg hu 6]

theorem pQ (M : ℝ) (hM : 8 ≤ M) : (4 + M ^ 4) * (M + 2) ^ 2 ≤ 16 * (M - 1) ^ 2 * M ^ 4 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ M = u + 8 := ⟨M - 8, by linarith, by ring⟩
  nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5, pow_nonneg hu 6]

/-! ### The bound away from the accepting end -/

/-- The bound `(1 + m²) Π_K(t)² ≤ θ (1 + (t - 1)²) Π_K(mm K)²` on `t ∈ [-2K, 2K]`. -/
def SO (θ : ℝ) (K : ℕ) : Prop :=
  ∀ t : ℝ, -(2 * (K : ℝ)) ≤ t → t ≤ 2 * (K : ℝ) →
    (1 + mo K ^ 2) * piC K t ^ 2 ≤ θ * (1 + (t - 1) ^ 2) * piC K (mm K) ^ 2

theorem SO_mono {θ θ' : ℝ} (h : θ ≤ θ') {K : ℕ} (hS : SO θ K) : SO θ' K := fun t h1 h2 =>
  (hS t h1 h2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (by positivity))

/-- The base `K = 1`: `10 (t² - 4)² ≤ 144 (1 + (t - 1)²)` on `[-2, 2]`. -/
theorem SO_one : SO 1 1 := by
  intro t h1 h2
  have e1 : piC 1 t = t ^ 2 - 4 := by simp only [piC, prod_range_one]; norm_num
  have e2 : piC 1 (mm 1) = 12 := by simp only [piC, mm, prod_range_one]; norm_num
  have e3 : mo 1 = 3 := by simp only [mo]; norm_num
  rw [e1, e2, e3]
  norm_num at h1 h2
  have h4 : t ^ 2 ≤ 4 := by nlinarith
  have hq : (t ^ 2 - 4) ^ 2 ≤ 16 - 4 * t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sq_nonneg t)]
  nlinarith [sq_nonneg (t - 18 / 23)]

/-- One factor near the top: on `[2(K₀ + 1), mm (K₀ + 1)]`,
`0 ≤ Π(t) ≤ Π(mm) (t - 2(K₀ + 1)) / 2`. -/
theorem oneFactor (K0 : ℕ) {t : ℝ} (h1 : 2 * ((K0 : ℝ) + 1) ≤ t) (h2 : t ≤ mm (K0 + 1)) :
    0 ≤ piC (K0 + 1) t ∧
      piC (K0 + 1) t ≤ piC (K0 + 1) (mm (K0 + 1)) * ((t - 2 * ((K0 : ℝ) + 1)) / 2) := by
  have hm : mm (K0 + 1) = 2 * K0 + 4 := by simp only [mm]; push_cast; ring
  rw [hm] at h2 ⊢
  have hk0 : (0 : ℝ) ≤ K0 := by positivity
  obtain ⟨hP0, hP⟩ := piC_bounds K0 (s := t) (t := 2 * K0 + 4) (by nlinarith) (by nlinarith)
  rw [piC_succ, piC_succ]
  have hu : 0 ≤ t - 2 * ((K0 : ℝ) + 1) := by linarith
  have hf0 : 0 ≤ t ^ 2 - 4 * ((K0 : ℝ) + 1) ^ 2 := by nlinarith
  have hf : t ^ 2 - 4 * ((K0 : ℝ) + 1) ^ 2 ≤ (t - 2 * ((K0 : ℝ) + 1)) * (4 * K0 + 6) := by
    nlinarith [mul_nonneg hu (by linarith : (0 : ℝ) ≤ 2 * K0 + 4 - t)]
  have eT : (2 * (K0 : ℝ) + 4) ^ 2 - 4 * ((K0 : ℝ) + 1) ^ 2 = 2 * (4 * K0 + 6) := by ring
  rw [eT]
  refine ⟨mul_nonneg hP0 hf0, ?_⟩
  calc piC K0 t * (t ^ 2 - 4 * ((K0 : ℝ) + 1) ^ 2)
      ≤ piC K0 (2 * K0 + 4) * ((t - 2 * ((K0 : ℝ) + 1)) * (4 * K0 + 6)) :=
        mul_le_mul hP hf hf0 (hP0.trans hP)
    _ = piC K0 (2 * K0 + 4) * (2 * (4 * K0 + 6)) * ((t - 2 * ((K0 : ℝ) + 1)) / 2) := by ring

/-- Part of the step: `t ∈ [-mm, -(mm - 2))`, where every factor of `Π_K` lies between `0` and
its value at `mm`. -/
theorem stepA (K : ℕ) (hK : 1 ≤ K) (t : ℝ) (h1' : -mm K ≤ t) (ht : t < -(mm K - 2)) :
    (1 + (mm K + 1) ^ 2) * (piC K t * (t ^ 2 - mm K ^ 2)) ^ 2 * (mm K + 2) ^ 2 ≤
      4 * (1 + (t - 1) ^ 2) * mm K ^ 4 * (mm K + 1) ^ 2 * piC K (mm K) ^ 2 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2K : 2 * (K : ℝ) = mm K - 2 := by simp only [mm]; ring
  have hm4 : 4 ≤ mm K := by simp only [mm]; linarith
  have hPP : 0 ≤ piC K (mm K) ^ 2 := by have := piC_pos K; positivity
  obtain ⟨hQ0, hQ⟩ := piC_bounds K (s := t) (t := mm K) (by rw [h2K]; nlinarith) (by nlinarith)
  have hX : piC K t ^ 2 ≤ piC K (mm K) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
  have hY : (t ^ 2 - mm K ^ 2) ^ 2 ≤ 16 * (mm K - 1) ^ 2 := by
    have a0 : 0 ≤ mm K ^ 2 - t ^ 2 := by nlinarith
    have a1 : mm K ^ 2 - t ^ 2 ≤ 4 * (mm K - 1) := by nlinarith
    nlinarith
  have hZ : 1 + (mm K - 1) ^ 2 ≤ 1 + (t - 1) ^ 2 := by nlinarith
  have hpoly := pA (mm K) hm4
  calc (1 + (mm K + 1) ^ 2) * (piC K t * (t ^ 2 - mm K ^ 2)) ^ 2 * (mm K + 2) ^ 2
      = (1 + (mm K + 1) ^ 2) * (mm K + 2) ^ 2 * (piC K t ^ 2 * (t ^ 2 - mm K ^ 2) ^ 2) := by ring
    _ ≤ (1 + (mm K + 1) ^ 2) * (mm K + 2) ^ 2 * (piC K (mm K) ^ 2 * (16 * (mm K - 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hX hY (sq_nonneg _) hPP) (by positivity)
    _ = ((1 + (mm K + 1) ^ 2) * 16 * (mm K - 1) ^ 2 * (mm K + 2) ^ 2) * piC K (mm K) ^ 2 := by
        ring
    _ ≤ (4 * (1 + (mm K - 1) ^ 2) * mm K ^ 4 * (mm K + 1) ^ 2) * piC K (mm K) ^ 2 :=
        mul_le_mul_of_nonneg_right hpoly hPP
    _ = (1 + (mm K - 1) ^ 2) * (4 * mm K ^ 4 * (mm K + 1) ^ 2 * piC K (mm K) ^ 2) := by ring
    _ ≤ (1 + (t - 1) ^ 2) * (4 * mm K ^ 4 * (mm K + 1) ^ 2 * piC K (mm K) ^ 2) :=
        mul_le_mul_of_nonneg_right hZ (by positivity)
    _ = 4 * (1 + (t - 1) ^ 2) * mm K ^ 4 * (mm K + 1) ^ 2 * piC K (mm K) ^ 2 := by ring

/-- Part of the step: `t ∈ [-(mm - 2), mm - 2]`, the bound at `K` and `|t² - mm²| ≤ mm²`. -/
theorem stepB (K : ℕ) (hK : 1 ≤ K) (h : SO 1 K) (t : ℝ) (ht : -(mm K - 2) ≤ t)
    (ht' : t ≤ mm K - 2) :
    (1 + (mm K + 1) ^ 2) * (piC K t * (t ^ 2 - mm K ^ 2)) ^ 2 * (mm K + 2) ^ 2 ≤
      4 * (1 + (t - 1) ^ 2) * mm K ^ 4 * (mm K + 1) ^ 2 * piC K (mm K) ^ 2 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2K : 2 * (K : ℝ) = mm K - 2 := by simp only [mm]; ring
  have hm4 : 4 ≤ mm K := by simp only [mm]; linarith
  have hPP : 0 ≤ piC K (mm K) ^ 2 := by have := piC_pos K; positivity
  have hmoK : mo K = mm K - 1 := by simp only [mo, mm]; ring
  have hS := h t (by rw [h2K]; linarith) (by rw [h2K]; exact ht')
  rw [one_mul, hmoK] at hS
  have hY : (t ^ 2 - mm K ^ 2) ^ 2 ≤ mm K ^ 4 := by
    have a0 : 0 ≤ mm K ^ 2 - t ^ 2 := by nlinarith
    have a1 : mm K ^ 2 - t ^ 2 ≤ mm K ^ 2 := by nlinarith
    nlinarith
  have hpoly := pB (mm K) hm4
  have hD : 0 < 1 + (mm K - 1) ^ 2 := by positivity
  have key : (1 + (mm K + 1) ^ 2) * (piC K t * (t ^ 2 - mm K ^ 2)) ^ 2 * (mm K + 2) ^ 2 *
        (1 + (mm K - 1) ^ 2) ≤
      4 * (1 + (t - 1) ^ 2) * mm K ^ 4 * (mm K + 1) ^ 2 * piC K (mm K) ^ 2 *
        (1 + (mm K - 1) ^ 2) := by
    calc (1 + (mm K + 1) ^ 2) * (piC K t * (t ^ 2 - mm K ^ 2)) ^ 2 * (mm K + 2) ^ 2 *
          (1 + (mm K - 1) ^ 2)
        = ((1 + (mm K + 1) ^ 2) * (mm K + 2) ^ 2) * (t ^ 2 - mm K ^ 2) ^ 2 *
            ((1 + (mm K - 1) ^ 2) * piC K t ^ 2) := by ring
      _ ≤ (4 * (mm K + 1) ^ 2 * (1 + (mm K - 1) ^ 2)) * mm K ^ 4 *
            ((1 + (t - 1) ^ 2) * piC K (mm K) ^ 2) :=
          mul_le_mul (mul_le_mul hpoly hY (sq_nonneg _) (by positivity)) hS (by positivity)
            (by positivity)
      _ = 4 * (1 + (t - 1) ^ 2) * mm K ^ 4 * (mm K + 1) ^ 2 * piC K (mm K) ^ 2 *
            (1 + (mm K - 1) ^ 2) := by ring
  exact le_of_mul_le_mul_right key hD

/-- Part of the step: `t ∈ (mm - 2, mm]`, one factor of `Π_K` and `x (2 - x) ≤ 1`. -/
theorem stepC (K : ℕ) (hK : 1 ≤ K) (t : ℝ) (ht' : mm K - 2 < t) (h2' : t ≤ mm K) :
    (1 + (mm K + 1) ^ 2) * (piC K t * (t ^ 2 - mm K ^ 2)) ^ 2 * (mm K + 2) ^ 2 ≤
      4 * (1 + (t - 1) ^ 2) * mm K ^ 4 * (mm K + 1) ^ 2 * piC K (mm K) ^ 2 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2K : 2 * (K : ℝ) = mm K - 2 := by simp only [mm]; ring
  have hm4 : 4 ≤ mm K := by simp only [mm]; linarith
  have hPP : 0 ≤ piC K (mm K) ^ 2 := by have := piC_pos K; positivity
  obtain ⟨K0, rfl⟩ : ∃ K0, K = K0 + 1 := ⟨K - 1, by omega⟩
  have h2K' : 2 * ((K0 : ℝ) + 1) = mm (K0 + 1) - 2 := by push_cast at h2K; linarith
  obtain ⟨hA0, hA⟩ := oneFactor K0 (t := t) (by linarith) h2'
  have hx0 : 0 ≤ t - 2 * ((K0 : ℝ) + 1) := by linarith
  have hy0 : 0 ≤ mm (K0 + 1) - t := by linarith
  have hsum : mm (K0 + 1) - t = 2 - (t - 2 * ((K0 : ℝ) + 1)) := by linarith
  have hxy : (t - 2 * ((K0 : ℝ) + 1)) * (mm (K0 + 1) - t) ≤ 1 := by
    rw [hsum]; nlinarith [sq_nonneg (t - 2 * ((K0 : ℝ) + 1) - 1)]
  have b0 : 0 ≤ piC (K0 + 1) t * (mm (K0 + 1) ^ 2 - t ^ 2) := by
    refine mul_nonneg hA0 ?_
    rw [show mm (K0 + 1) ^ 2 - t ^ 2 = (mm (K0 + 1) - t) * (mm (K0 + 1) + t) by ring]
    exact mul_nonneg hy0 (by linarith)
  have b1 : piC (K0 + 1) t * (mm (K0 + 1) ^ 2 - t ^ 2) ≤
      piC (K0 + 1) (mm (K0 + 1)) * mm (K0 + 1) := by
    calc piC (K0 + 1) t * (mm (K0 + 1) ^ 2 - t ^ 2)
        = piC (K0 + 1) t * ((mm (K0 + 1) - t) * (mm (K0 + 1) + t)) := by ring
      _ ≤ (piC (K0 + 1) (mm (K0 + 1)) * ((t - 2 * ((K0 : ℝ) + 1)) / 2)) *
            ((mm (K0 + 1) - t) * (2 * mm (K0 + 1))) :=
          mul_le_mul hA (mul_le_mul_of_nonneg_left (by linarith) hy0)
            (mul_nonneg hy0 (by linarith)) (mul_nonneg (piC_pos (K0 + 1)).le (by linarith))
      _ = piC (K0 + 1) (mm (K0 + 1)) * mm (K0 + 1) *
            ((t - 2 * ((K0 : ℝ) + 1)) * (mm (K0 + 1) - t)) := by ring
      _ ≤ piC (K0 + 1) (mm (K0 + 1)) * mm (K0 + 1) * 1 :=
          mul_le_mul_of_nonneg_left hxy (mul_nonneg (piC_pos (K0 + 1)).le (by linarith))
      _ = piC (K0 + 1) (mm (K0 + 1)) * mm (K0 + 1) := by ring
  have hsq : (piC (K0 + 1) t * (t ^ 2 - mm (K0 + 1) ^ 2)) ^ 2 ≤
      mm (K0 + 1) ^ 2 * piC (K0 + 1) (mm (K0 + 1)) ^ 2 := by
    have e : (piC (K0 + 1) t * (t ^ 2 - mm (K0 + 1) ^ 2)) ^ 2 =
        (piC (K0 + 1) t * (mm (K0 + 1) ^ 2 - t ^ 2)) ^ 2 := by ring
    rw [e]
    calc (piC (K0 + 1) t * (mm (K0 + 1) ^ 2 - t ^ 2)) ^ 2
        ≤ (piC (K0 + 1) (mm (K0 + 1)) * mm (K0 + 1)) ^ 2 := pow_le_pow_left₀ b0 b1 2
      _ = mm (K0 + 1) ^ 2 * piC (K0 + 1) (mm (K0 + 1)) ^ 2 := by ring
  have hZ : 1 + (mm (K0 + 1) - 3) ^ 2 ≤ 1 + (t - 1) ^ 2 := by nlinarith
  have hpoly := pC (mm (K0 + 1)) hm4
  calc (1 + (mm (K0 + 1) + 1) ^ 2) * (piC (K0 + 1) t * (t ^ 2 - mm (K0 + 1) ^ 2)) ^ 2 *
        (mm (K0 + 1) + 2) ^ 2
      = ((1 + (mm (K0 + 1) + 1) ^ 2) * (mm (K0 + 1) + 2) ^ 2) *
          (piC (K0 + 1) t * (t ^ 2 - mm (K0 + 1) ^ 2)) ^ 2 := by ring
    _ ≤ ((1 + (mm (K0 + 1) + 1) ^ 2) * (mm (K0 + 1) + 2) ^ 2) *
          (mm (K0 + 1) ^ 2 * piC (K0 + 1) (mm (K0 + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ (4 * (1 + (mm (K0 + 1) - 3) ^ 2) * mm (K0 + 1) ^ 2 * (mm (K0 + 1) + 1) ^ 2) *
          (mm (K0 + 1) ^ 2 * piC (K0 + 1) (mm (K0 + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = (1 + (mm (K0 + 1) - 3) ^ 2) *
          (4 * mm (K0 + 1) ^ 4 * (mm (K0 + 1) + 1) ^ 2 * piC (K0 + 1) (mm (K0 + 1)) ^ 2) := by
        ring
    _ ≤ (1 + (t - 1) ^ 2) *
          (4 * mm (K0 + 1) ^ 4 * (mm (K0 + 1) + 1) ^ 2 * piC (K0 + 1) (mm (K0 + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_right hZ (by positivity)
    _ = 4 * (1 + (t - 1) ^ 2) * mm (K0 + 1) ^ 4 * (mm (K0 + 1) + 1) ^ 2 *
          piC (K0 + 1) (mm (K0 + 1)) ^ 2 := by ring


/-- The step `SO 1 K → SO (1/4) (K + 1)` for every `K ≥ 1`. -/
theorem stepSO (K : ℕ) (hK : 1 ≤ K) (h : SO 1 K) : SO (1 / 4) (K + 1) := by
  intro t h1 h2
  have hsh := piC_shift K
  have h2K : 2 * (K : ℝ) = mm K - 2 := by simp only [mm]; ring
  have hmo : mo (K + 1) = mm K + 1 := by simp only [mo, mm]; push_cast; ring
  have eS : piC (K + 1) t = piC K t * (t ^ 2 - mm K ^ 2) := by
    rw [piC_succ]; simp only [mm]; ring
  have eE : piC (K + 1) (mm K + 2) * (mm K + 2) = mm K ^ 2 * piC K (mm K) * (4 * mm K + 4) := by
    rw [piC_succ]
    have e4 : 4 * ((K : ℝ) + 1) ^ 2 = mm K ^ 2 := by simp only [mm]; ring
    rw [e4]
    linear_combination (4 * mm K + 4) * hsh
  have h1' : -mm K ≤ t := by push_cast at h1; linarith
  have h2' : t ≤ mm K := by push_cast at h2; linarith
  rw [hmo, mm_succ, eS]
  suffices hB : (1 + (mm K + 1) ^ 2) * (piC K t * (t ^ 2 - mm K ^ 2)) ^ 2 * (mm K + 2) ^ 2 ≤
      4 * (1 + (t - 1) ^ 2) * mm K ^ 4 * (mm K + 1) ^ 2 * piC K (mm K) ^ 2 by
    have e2 : piC (K + 1) (mm K + 2) ^ 2 * (mm K + 2) ^ 2 =
        (mm K ^ 2 * piC K (mm K) * (4 * mm K + 4)) ^ 2 := by
      rw [← eE]; ring
    have e : 4 * (1 + (t - 1) ^ 2) * mm K ^ 4 * (mm K + 1) ^ 2 * piC K (mm K) ^ 2 =
        1 / 4 * (1 + (t - 1) ^ 2) * piC (K + 1) (mm K + 2) ^ 2 * (mm K + 2) ^ 2 := by
      calc 4 * (1 + (t - 1) ^ 2) * mm K ^ 4 * (mm K + 1) ^ 2 * piC K (mm K) ^ 2
          = 1 / 4 * (1 + (t - 1) ^ 2) * (mm K ^ 2 * piC K (mm K) * (4 * mm K + 4)) ^ 2 := by ring
        _ = 1 / 4 * (1 + (t - 1) ^ 2) * (piC (K + 1) (mm K + 2) ^ 2 * (mm K + 2) ^ 2) := by
          rw [e2]
        _ = 1 / 4 * (1 + (t - 1) ^ 2) * piC (K + 1) (mm K + 2) ^ 2 * (mm K + 2) ^ 2 := by ring
    rw [e] at hB
    exact le_of_mul_le_mul_right hB (by have := mm_pos K; positivity)
  rcases lt_or_ge t (-(mm K - 2)) with ht | ht
  · exact stepA K hK t h1' ht
  rcases le_or_gt t (mm K - 2) with ht' | ht'
  · exact stepB K hK h t ht ht'
  · exact stepC K hK t ht' h2'

theorem SO_one_all (K : ℕ) (hK : 1 ≤ K) : SO 1 K := by
  induction K, hK using Nat.le_induction with
  | base => exact SO_one
  | succ K hK ih => exact SO_mono (by norm_num) (stepSO K hK ih)

/-- `SO (1/4)` at every `K ≥ 2`. -/
theorem SO_quarter (K : ℕ) (hK : 2 ≤ K) : SO (1 / 4) K := by
  obtain ⟨K0, rfl⟩ : ∃ K0, K = K0 + 1 := ⟨K - 1, by omega⟩
  exact stepSO K0 (by omega) (SO_one_all K0 (by omega))

/-! ### The remainder bound -/

/-- `16 m² nO K ≤ 3 Π_K(mm K)²` at every `K ≥ 3`. -/
theorem qBoundO (K : ℕ) (hK : 3 ≤ K) : 16 * mo K ^ 2 * nO K ≤ 3 * piC K (mm K) ^ 2 := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [nO, piC, mo, mm, prod_range_succ, prod_range_zero]
    norm_num
  | succ K hK ih =>
    have hsh := piC_shift K
    have hM8 : 8 ≤ mm K := by
      have : (3 : ℝ) ≤ K := by exact_mod_cast hK
      simp only [mm]; linarith
    have hmoK : mo K = mm K - 1 := by simp only [mo, mm]; ring
    have e2 : piC (K + 1) (mm (K + 1)) = piC K (mm K + 2) * (4 * mm K + 4) := by
      rw [mm_succ, piC_succ]
      have : 4 * ((K : ℝ) + 1) ^ 2 = mm K ^ 2 := by simp only [mm]; ring
      rw [this]; ring
    rw [nO_succ, e2, mo_succ, hmoK]
    rw [hmoK] at ih
    have hpoly := pQ (mm K) hM8
    have hn := nO_nonneg K
    have key : 16 * (mm K - 1 + 2) ^ 2 * (nO K * (4 + mm K ^ 4)) * (mm K + 2) ^ 2 ≤
        3 * (piC K (mm K + 2) * (4 * mm K + 4)) ^ 2 * (mm K + 2) ^ 2 := by
      calc 16 * (mm K - 1 + 2) ^ 2 * (nO K * (4 + mm K ^ 4)) * (mm K + 2) ^ 2
          = 16 * (mm K + 1) ^ 2 * nO K * ((4 + mm K ^ 4) * (mm K + 2) ^ 2) := by ring
        _ ≤ 16 * (mm K + 1) ^ 2 * nO K * (16 * (mm K - 1) ^ 2 * mm K ^ 4) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = (16 * (mm K - 1) ^ 2 * nO K) * (16 * (mm K + 1) ^ 2 * mm K ^ 4) := by ring
        _ ≤ (3 * piC K (mm K) ^ 2) * (16 * (mm K + 1) ^ 2 * mm K ^ 4) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ = 3 * (mm K ^ 2 * piC K (mm K)) ^ 2 * (4 * mm K + 4) ^ 2 := by ring
        _ = 3 * (piC K (mm K + 2) * (mm K + 2)) ^ 2 * (4 * mm K + 4) ^ 2 := by rw [hsh]
        _ = 3 * (piC K (mm K + 2) * (4 * mm K + 4)) ^ 2 * (mm K + 2) ^ 2 := by ring
    exact le_of_mul_le_mul_right key (by positivity)

/-! ### CONTR-ODD -/

/-- **Odd contraction**: for every odd `m = 2K + 1 ≥ 7` and `s ∈ [-m, m]`,
`(1 + m²) (M₁(s)² + W(s)²) ≤ (1 + s²) M₁(m)²`. -/
theorem contrOdd (K : ℕ) (hK : 3 ≤ K) (s : ℝ) (h1 : -mo K ≤ s) (h2 : s ≤ mo K) :
    (1 + mo K ^ 2) * (mO K s ^ 2 + wO K s ^ 2) ≤ (1 + s ^ 2) * mO K (mo K) ^ 2 := by
  have hW := wBoundO K s
  have hQ := qBoundO K hK
  have hMm : mO K (mo K) = piC K (mm K) := by rw [mO, mm_eq]
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hm6 : 6 ≤ mo K := by simp only [mo]; linarith
  rw [hMm, mO]
  have hWM : 16 * mo K ^ 2 * ((1 + mo K ^ 2) * wO K s ^ 2) ≤
      3 * piC K (mm K) ^ 2 * (mo K - s) ^ 2 * (1 + s ^ 2) := by
    calc 16 * mo K ^ 2 * ((1 + mo K ^ 2) * wO K s ^ 2)
        ≤ 16 * mo K ^ 2 * (nO K * (mo K - s) ^ 2 * (1 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = (16 * mo K ^ 2 * nO K) * ((mo K - s) ^ 2 * (1 + s ^ 2)) := by ring
      _ ≤ (3 * piC K (mm K) ^ 2) * ((mo K - s) ^ 2 * (1 + s ^ 2)) :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = 3 * piC K (mm K) ^ 2 * (mo K - s) ^ 2 * (1 + s ^ 2) := by ring
  rcases le_or_gt s (mo K - 2) with hs | hs
  · have hS := SO_quarter K (by omega) (s + 1) (by simp only [mo] at h1; linarith)
      (by simp only [mo] at hs; linarith)
    rw [add_sub_cancel_right] at hS
    have hx : (mo K - s) ^ 2 ≤ 4 * mo K ^ 2 := by nlinarith
    have hW' : 16 * mo K ^ 2 * ((1 + mo K ^ 2) * wO K s ^ 2) ≤
        16 * mo K ^ 2 * (3 / 4 * (1 + s ^ 2) * piC K (mm K) ^ 2) := by
      calc 16 * mo K ^ 2 * ((1 + mo K ^ 2) * wO K s ^ 2)
          ≤ 3 * piC K (mm K) ^ 2 * (mo K - s) ^ 2 * (1 + s ^ 2) := hWM
        _ ≤ 3 * piC K (mm K) ^ 2 * (4 * mo K ^ 2) * (1 + s ^ 2) := by gcongr
        _ = 16 * mo K ^ 2 * (3 / 4 * (1 + s ^ 2) * piC K (mm K) ^ 2) := by ring
    have hW'' := le_of_mul_le_mul_left hW' (by positivity)
    nlinarith
  · obtain ⟨K0, rfl⟩ : ∃ K0, K = K0 + 1 := ⟨K - 1, by omega⟩
    have hmo' : mo (K0 + 1) = 2 * ((K0 : ℝ) + 1) + 1 := by simp only [mo]; push_cast; ring
    obtain ⟨hA0, hA⟩ := oneFactor K0 (t := s + 1) (by rw [hmo'] at hs; linarith)
      (by rw [mm_eq]; linarith)
    have e : (s + 1 - 2 * ((K0 : ℝ) + 1)) / 2 = 1 - (mo (K0 + 1) - s) / 2 := by rw [hmo']; ring
    rw [e] at hA
    have hP := polyA (x := mo (K0 + 1) - s) hm6 (by linarith) (by linarith)
    rw [sub_sub_cancel] at hP
    have ha2 : piC (K0 + 1) (s + 1) ^ 2 ≤
        piC (K0 + 1) (mm (K0 + 1)) ^ 2 * (1 - (mo (K0 + 1) - s) / 2) ^ 2 := by
      calc piC (K0 + 1) (s + 1) ^ 2
          ≤ (piC (K0 + 1) (mm (K0 + 1)) * (1 - (mo (K0 + 1) - s) / 2)) ^ 2 :=
            pow_le_pow_left₀ hA0 hA 2
        _ = piC (K0 + 1) (mm (K0 + 1)) ^ 2 * (1 - (mo (K0 + 1) - s) / 2) ^ 2 := by ring
    have key : 16 * mo (K0 + 1) ^ 2 *
          ((1 + mo (K0 + 1) ^ 2) * (piC (K0 + 1) (s + 1) ^ 2 + wO (K0 + 1) s ^ 2)) ≤
        16 * mo (K0 + 1) ^ 2 * ((1 + s ^ 2) * piC (K0 + 1) (mm (K0 + 1)) ^ 2) := by
      calc 16 * mo (K0 + 1) ^ 2 *
            ((1 + mo (K0 + 1) ^ 2) * (piC (K0 + 1) (s + 1) ^ 2 + wO (K0 + 1) s ^ 2))
          = 16 * mo (K0 + 1) ^ 2 * (1 + mo (K0 + 1) ^ 2) * piC (K0 + 1) (s + 1) ^ 2 +
              16 * mo (K0 + 1) ^ 2 * ((1 + mo (K0 + 1) ^ 2) * wO (K0 + 1) s ^ 2) := by ring
        _ ≤ 16 * mo (K0 + 1) ^ 2 * (1 + mo (K0 + 1) ^ 2) *
              (piC (K0 + 1) (mm (K0 + 1)) ^ 2 * (1 - (mo (K0 + 1) - s) / 2) ^ 2) +
              3 * piC (K0 + 1) (mm (K0 + 1)) ^ 2 * (mo (K0 + 1) - s) ^ 2 * (1 + s ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left ha2 (by positivity)) hWM
        _ = piC (K0 + 1) (mm (K0 + 1)) ^ 2 * (16 * mo (K0 + 1) ^ 2 * (1 + mo (K0 + 1) ^ 2) *
              (1 - (mo (K0 + 1) - s) / 2) ^ 2 + 3 * (mo (K0 + 1) - s) ^ 2 * (1 + s ^ 2)) := by
            ring
        _ ≤ piC (K0 + 1) (mm (K0 + 1)) ^ 2 * (16 * mo (K0 + 1) ^ 2 * (1 + s ^ 2)) :=
            mul_le_mul_of_nonneg_left hP (by positivity)
        _ = 16 * mo (K0 + 1) ^ 2 * ((1 + s ^ 2) * piC (K0 + 1) (mm (K0 + 1)) ^ 2) := by ring
    exact le_of_mul_le_mul_left key (by positivity)

/-- Satisfiability witness of the side conditions of `contrOdd` (a regression guard on one
fixed instance, not evidence): `K = 3` (`m = 7`), `s = 0`. -/
theorem contrOdd_witness :
    (1 + mo 3 ^ 2) * (mO 3 0 ^ 2 + wO 3 0 ^ 2) ≤ (1 + 0 ^ 2) * mO 3 (mo 3) ^ 2 :=
  contrOdd 3 le_rfl 0 (by simp only [mo]; norm_num) (by simp only [mo]; norm_num)

end ContrOdd

end ExactGapFamilyTwo
