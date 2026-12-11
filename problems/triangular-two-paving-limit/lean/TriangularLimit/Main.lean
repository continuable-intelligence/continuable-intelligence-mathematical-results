import TriangularLimit.Beta
import TriangularLimit.Blocks

set_option autoImplicit false

/-!
# The main theorem
-/

namespace TriangularLimit

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ## The places of the blocks -/

/-- The rows of the blocks. -/
def yPos (m : ℕ) (a : Fin 3 × Fin m) : ℕ :=
  if a.1 = 0 then 2 * m + a.2 else if a.1 = 1 then m + a.2 else a.2

/-- The columns of the blocks. -/
def xPos (m : ℕ) (a : Fin 3 × Fin m) : ℕ :=
  if a.1 = 0 then 3 * m + a.2
  else if a.1 = 1 then if (a.2 : ℕ) = 0 then 2 * m else 4 * m + a.2
  else if (a.2 : ℕ) = 0 then 2 * m + 1 else if (a.2 : ℕ) = 1 then m else 5 * m + a.2

theorem fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  fin_cases t <;> simp

theorem yPos_zero (m : ℕ) (l : Fin m) : yPos m (0, l) = 2 * m + l := rfl

theorem yPos_one (m : ℕ) (l : Fin m) : yPos m (1, l) = m + l := rfl

theorem yPos_two (m : ℕ) (l : Fin m) : yPos m (2, l) = l := rfl

theorem xPos_zero (m : ℕ) (p : Fin m) : xPos m (0, p) = 3 * m + p := rfl

theorem xPos_one (m : ℕ) (p : Fin m) :
    xPos m (1, p) = if (p : ℕ) = 0 then 2 * m else 4 * m + p := rfl

theorem xPos_two (m : ℕ) (p : Fin m) : xPos m (2, p) =
    if (p : ℕ) = 0 then 2 * m + 1 else if (p : ℕ) = 1 then m else 5 * m + p := rfl

theorem yPos_lt {m : ℕ} (a : Fin 3 × Fin m) : yPos m a < 3 * m := by
  obtain ⟨t, l⟩ := a
  have := l.2
  rcases fin3_cases t with rfl | rfl | rfl
  · rw [yPos_zero]; omega
  · rw [yPos_one]; omega
  · rw [yPos_two]; omega

theorem xPos_lt {m : ℕ} (hm : 2 ≤ m) (a : Fin 3 × Fin m) : xPos m a < 6 * m := by
  obtain ⟨t, p⟩ := a
  have := p.2
  rcases fin3_cases t with rfl | rfl | rfl
  · rw [xPos_zero]; omega
  · rw [xPos_one]; split_ifs <;> omega
  · rw [xPos_two]; split_ifs <;> omega

theorem yPos_injective (m : ℕ) : Function.Injective (yPos m) := by
  rintro ⟨t, l⟩ ⟨s, k⟩ h
  have hl := l.2
  have hk := k.2
  rcases fin3_cases t with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl <;>
    simp only [yPos_zero, yPos_one, yPos_two] at h <;>
    first
      | (exfalso; omega)
      | exact Prod.ext rfl (Fin.ext (show (l : ℕ) = k by omega))

theorem xPos_injective {m : ℕ} (hm : 2 ≤ m) : Function.Injective (xPos m) := by
  rintro ⟨t, l⟩ ⟨s, k⟩ h
  have hl := l.2
  have hk := k.2
  rcases fin3_cases t with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl <;>
    simp only [xPos_zero, xPos_one, xPos_two] at h <;>
    (try split_ifs at h) <;>
    first
      | (exfalso; omega)
      | exact Prod.ext rfl (Fin.ext (show (l : ℕ) = k by omega))

theorem yPos_lt_xPos {m : ℕ} (t : Fin 3) (l p : Fin m) : yPos m (t, l) < xPos m (t, p) := by
  have hl := l.2
  have hp := p.2
  rcases fin3_cases t with rfl | rfl | rfl
  · rw [yPos_zero, xPos_zero]; omega
  · rw [yPos_one, xPos_one]; split_ifs <;> omega
  · rw [yPos_two, xPos_two]; split_ifs <;> omega

/-! ## Matrices with `β₂` near one -/

/-- For every order from `6 m` on. -/
theorem exists_matrix {m : ℕ} (hm : 2 ≤ m) {u : Matrix (Fin m) (Fin m) ℂ} (hu : uᴴ * u = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hgood : ∀ P R : Finset (Fin m), P.card = R.card →
      1 ≤ P.card → P.card < m → ¬ Good δ P R u) {n : ℕ} (hn : 6 * m ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, IsStrictUpper A ∧ A ≠ 0 ∧ √(1 - δ ^ 2) ≤ beta₂ A := by
  let x : Fin 3 × Fin m → Fin n := fun a => ⟨xPos m a, (xPos_lt hm a).trans_le hn⟩
  let y : Fin 3 × Fin m → Fin n := fun a => ⟨yPos m a, (yPos_lt a).trans_le (by omega)⟩
  have hx : Function.Injective x := fun a b h => xPos_injective hm (congrArg Fin.val h)
  have hy : Function.Injective y := fun a b h => yPos_injective m (congrArg Fin.val h)
  set A := blockMat u x y with hA
  have hpos : 0 < √(1 - δ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have key : ∀ S : Finset (Fin n), √(1 - δ ^ 2) ≤ max ‖compress A S‖ ‖compress A Sᶜ‖ := fun S =>
    le_max_compress hu hx hy hgood (p₁ := ⟨0, by omega⟩) (p₂ := ⟨0, by omega⟩)
      (p₃ := ⟨1, by omega⟩) (l₁ := ⟨0, by omega⟩) (l₂ := ⟨1, by omega⟩) (l₃ := ⟨0, by omega⟩)
      (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) S
  have h0 : A ≠ 0 := fun h0 => by
    have h1 := key ∅
    have h2 : ∀ S : Finset (Fin n), compress A S = 0 := fun S => by
      rw [h0]; rfl
    rw [h2, h2, norm_zero, norm_zero, max_self] at h1
    linarith
  refine ⟨A, fun i j hij => ?_, h0, ?_⟩
  · refine blockMat_eq_zero fun t l p h => ?_
    have h1 : y (t, l) < x (t, p) := yPos_lt_xPos t l p
    rw [← h.1, ← h.2] at h1
    exact absurd h1 (not_lt.2 hij)
  · have hn1 : ‖A‖ ≤ 1 := norm_blockMat_le hu hx hy
    have hn0 : 0 < ‖A‖ := norm_pos_iff.2 h0
    rw [beta₂, le_div_iff₀ hn0]
    refine le_trans (mul_le_of_le_one_right hpos.le hn1) ?_
    exact Finset.le_inf' _ _ fun S _ => key S

theorem bddAbove_beta₂ (n : ℕ) : BddAbove
    {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℂ, IsStrictUpper A ∧ A ≠ 0 ∧ beta₂ A = r} :=
  ⟨1, by rintro _ ⟨A, -, -, rfl⟩; exact beta₂_le_one A⟩

theorem supBeta₂_le_one (n : ℕ) : supBeta₂ n ≤ 1 :=
  Real.sSup_le (by rintro _ ⟨A, -, -, rfl⟩; exact beta₂_le_one A) zero_le_one

/-- The main theorem. -/
theorem main : Statement := by
  rw [Statement, Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2) (√(ε / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ2 : δ ^ 2 ≤ ε / 2 := by
    calc δ ^ 2 ≤ (√(ε / 2)) ^ 2 := pow_le_pow_left₀ hδ0.le (min_le_right _ _) 2
      _ = ε / 2 := Real.sq_sqrt (by positivity)
  obtain ⟨m, ⟨u, hu, hgood⟩, hm⟩ :=
    ((exists_unitary hδ0 hδ1.le).and (eventually_ge_atTop 2)).exists
  refine ⟨6 * m, fun n hn => ?_⟩
  obtain ⟨A, hA, hA0, hβ⟩ := exists_matrix hm hu hδ0 hδ1 hgood hn
  have h1 : beta₂ A ≤ supBeta₂ n := le_csSup (bddAbove_beta₂ n) ⟨A, hA, hA0, rfl⟩
  have h2 := supBeta₂_le_one n
  have h3 : 1 - δ ^ 2 ≤ √(1 - δ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h4 : 0 ≤ δ ^ 2 := sq_nonneg δ
    have h5 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    have h6 : 0 ≤ δ ^ 2 * (1 - δ ^ 2) := mul_nonneg h4 (by linarith)
    have h7 : (1 - δ ^ 2) ^ 2 = 1 - δ ^ 2 - δ ^ 2 * (1 - δ ^ 2) := by ring
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end TriangularLimit
