import MubTenMaximum.Turyn

set_option autoImplicit false

/-!
# An order-5 signed automorphism of `paley9` and its eigenspaces

The Moebius map `x ↦ -1/(x + 1 + t)` of `PG(1, 9)` (`t² = -1`; trace `1 + t`, an
element of order 5 of `PSL(2, 9)`; one fixed element) acts on the indices of `paley9` as the
permutation `etPerm = (0 1 6 4 9)(2 5 8 3 7)` with the signs `etSign`:
`s k * s l * C (p k) (p l) = C k l` (`paley9_etAut`). So `g e_k = s_k e_(p k)` commutes with
`turynTen` and `turynTenᴴ`.

* `EtRec μ x`: `x (p k) = s k μ x k`, i.e. `g x = μ⁻¹ x`. `etRec_mulVec`: preserved by every matrix
  with the automorphism law, in particular `turynTenᴴ` (`turynTenH_etAut`).
* `etA μ`, `etB μ` (`μ⁵ = 1`): the solutions supported on the cycles `A = (0 1 6 4 9)`,
  `B = (2 5 8 3 7)`, unimodular there; `etRec_eq`: every solution is `x 0 • etA μ + x 2 • etB μ`.
  Hence `turynTenᴴ` maps `span (etA μ, etB μ)` into itself (`etBlock_A`, `etBlock_B`).
* `etRec_hyps_witness`: the hypotheses are satisfiable (a check, not used in any proof).

Decide sites: none (`paley9_etAut` is checked by `fin_cases` and `rfl` on the one fixed certificate
`paley9`, one fixed permutation and sign vector).
-/

namespace MubTenMaximum

open Matrix Complex ComplexConjugate

/-- The permutation `(0 1 6 4 9)(2 5 8 3 7)` of the indices of `paley9` (the map `x ↦ -1/(x + 1 + t)`, index `0` the point at infinity). -/
def etPerm : Fin 10 → Fin 10 := ![1, 6, 5, 7, 9, 8, 4, 2, 3, 0]

/-- The inverse permutation. -/
def etPermInv : Fin 10 → Fin 10 := ![9, 0, 7, 8, 6, 2, 1, 3, 5, 4]

/-- The signs of the automorphism. -/
def etSign : Fin 10 → ℤ := ![1, -1, -1, 1, -1, -1, 1, 1, 1, 1]

theorem etPermInv_etPerm (k : Fin 10) : etPermInv (etPerm k) = k := by
  fin_cases k <;> rfl

theorem etPerm_etPermInv (k : Fin 10) : etPerm (etPermInv k) = k := by
  fin_cases k <;> rfl

/-- The permutation as an equivalence. -/
def etEquiv : Fin 10 ≃ Fin 10 := ⟨etPerm, etPermInv, etPermInv_etPerm, etPerm_etPermInv⟩

theorem etSign_sq (k : Fin 10) : etSign k * etSign k = 1 := by
  fin_cases k <;> rfl

theorem etSign_sq' (k : Fin 10) : (etSign k : ℂ) * etSign k = 1 := by
  exact_mod_cast etSign_sq k

/-- One fixed certificate (`fin_cases`, `rfl`): the signed permutation is an automorphism of
`paley9`. -/
theorem paley9_etAut :
    ∀ k l : Fin 10, etSign k * etSign l * paley9 (etPerm k) (etPerm l) = paley9 k l := by
  intro k l
  fin_cases k <;> fin_cases l <;> rfl

theorem turynG_etAut (k l : Fin 10) :
    (etSign k : GaussianInt) * etSign l * turynG paley9 (etPerm k) (etPerm l) =
      turynG paley9 k l := by
  rw [turynG_apply, turynG_apply]
  have h := paley9_etAut k l
  have hs : (etSign k : GaussianInt) * etSign k = 1 := by exact_mod_cast etSign_sq k
  by_cases hkl : k = l
  · subst hkl
    have h0 : paley9 k k = 0 := by
      have := paley9_isConference.entry k k
      simpa using this
    have h0' : paley9 (etPerm k) (etPerm k) = 0 := by
      have := paley9_isConference.entry (etPerm k) (etPerm k)
      simpa using this
    simp only [h0, h0', if_true, Int.cast_zero, zero_add]
    rw [hs, one_mul]
  · have hp : etPerm k ≠ etPerm l := fun hp => hkl (by
      simpa [etPermInv_etPerm] using congrArg etPermInv hp)
    simp only [hkl, hp, if_false, add_zero]
    exact_mod_cast h

theorem turynTen_apply (a b : Fin 10) :
    turynTen a b = ((Real.sqrt ((10 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
      GaussianInt.toComplex (turynG paley9 a b) := by
  rw [turynTen, turyn, Matrix.smul_apply, smul_eq_mul, map_apply]

theorem turynTen_etAut (k l : Fin 10) :
    (etSign k : ℂ) * etSign l * turynTen (etPerm k) (etPerm l) = turynTen k l := by
  rw [turynTen_apply, turynTen_apply, ← turynG_etAut k l, map_mul, map_mul, map_intCast,
    map_intCast]
  ring

theorem turynTenH_etAut (k l : Fin 10) :
    (etSign k : ℂ) * etSign l * turynTenᴴ (etPerm k) (etPerm l) = turynTenᴴ k l := by
  rw [conjTranspose_apply, conjTranspose_apply, ← turynTen_etAut l k, star_mul', star_mul',
    Complex.star_def, map_intCast, map_intCast]
  ring

/-- The eigen-recursion `x (p k) = s k μ x k` (`g x = μ⁻¹ x`). -/
def EtRec (μ : ℂ) (x : Fin 10 → ℂ) : Prop :=
  ∀ k, x (etPerm k) = (etSign k : ℂ) * μ * x k

theorem etRec_mulVec {M : Matrix (Fin 10) (Fin 10) ℂ}
    (hM : ∀ k l, (etSign k : ℂ) * etSign l * M (etPerm k) (etPerm l) = M k l) {μ : ℂ}
    {x : Fin 10 → ℂ} (hx : EtRec μ x) : EtRec μ (M *ᵥ x) := by
  intro k
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp etEquiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [etEquiv, Equiv.coe_fn_mk]
  rw [hx l, ← hM k l]
  linear_combination (-(M (etPerm k) (etPerm l) * etSign l * μ * x l)) * etSign_sq' k

/-- The solution supported on the cycle `A = (0 1 6 4 9)`. -/
def etA (μ : ℂ) : Fin 10 → ℂ := ![1, μ, 0, 0, -μ ^ 3, 0, -μ ^ 2, 0, 0, μ ^ 4]

/-- The solution supported on the cycle `B = (2 5 8 3 7)`. -/
def etB (μ : ℂ) : Fin 10 → ℂ := ![0, 0, 1, μ ^ 3, 0, -μ, 0, μ ^ 4, μ ^ 2, 0]

theorem etRec_A {μ : ℂ} (hμ : μ ^ 5 = 1) : EtRec μ (etA μ) := by
  intro k
  fin_cases k <;> simp [etA, etPerm, etSign, ← pow_succ', ← sq, hμ]

theorem etRec_B {μ : ℂ} (hμ : μ ^ 5 = 1) : EtRec μ (etB μ) := by
  intro k
  fin_cases k <;> simp [etB, etPerm, etSign, ← pow_succ', ← sq, hμ]

theorem etRec_eq {μ : ℂ} {x : Fin 10 → ℂ} (hx : EtRec μ x) :
    x = x 0 • etA μ + x 2 • etB μ := by
  have h0 : x 1 = μ * x 0 := by simpa [etPerm, etSign] using hx 0
  have h1 : x 6 = -(μ * x 1) := by simpa [etPerm, etSign] using hx 1
  have h6 : x 4 = μ * x 6 := by simpa [etPerm, etSign] using hx 6
  have h4 : x 9 = -(μ * x 4) := by simpa [etPerm, etSign] using hx 4
  have h2 : x 5 = -(μ * x 2) := by simpa [etPerm, etSign] using hx 2
  have h5 : x 8 = -(μ * x 5) := by simpa [etPerm, etSign] using hx 5
  have h8 : x 3 = μ * x 8 := by simpa [etPerm, etSign] using hx 8
  have h3 : x 7 = μ * x 3 := by simpa [etPerm, etSign] using hx 3
  funext j
  fin_cases j
  · change x 0 = x 0 * 1 + x 2 * 0
    ring
  · change x 1 = x 0 * μ + x 2 * 0
    linear_combination h0
  · change x 2 = x 0 * 0 + x 2 * 1
    ring
  · change x 3 = x 0 * 0 + x 2 * μ ^ 3
    linear_combination h8 + μ * h5 - μ ^ 2 * h2
  · change x 4 = x 0 * -μ ^ 3 + x 2 * 0
    linear_combination h6 + μ * h1 - μ ^ 2 * h0
  · change x 5 = x 0 * 0 + x 2 * -μ
    linear_combination h2
  · change x 6 = x 0 * -μ ^ 2 + x 2 * 0
    linear_combination h1 - μ * h0
  · change x 7 = x 0 * 0 + x 2 * μ ^ 4
    linear_combination h3 + μ * (h8 + μ * h5 - μ ^ 2 * h2)
  · change x 8 = x 0 * 0 + x 2 * μ ^ 2
    linear_combination h5 - μ * h2
  · change x 9 = x 0 * μ ^ 4 + x 2 * 0
    linear_combination h4 - μ * (h6 + μ * h1 - μ ^ 2 * h0)

/-- A check, not used in any proof: the hypotheses of `etRec_mulVec`,
`etRec_A`, `etRec_B`, `etRec_eq` are satisfiable (`M = turynTenᴴ`, `μ = 1`, `x = etA 1`). -/
theorem etRec_hyps_witness : (1 : ℂ) ^ 5 = 1 ∧ EtRec 1 (etA 1) ∧
    ∀ k l, (etSign k : ℂ) * etSign l * turynTenᴴ (etPerm k) (etPerm l) = turynTenᴴ k l :=
  ⟨one_pow 5, etRec_A (one_pow 5), turynTenH_etAut⟩

end MubTenMaximum
