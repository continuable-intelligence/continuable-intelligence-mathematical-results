import MubTenMaximum.Turyn

set_option autoImplicit false

/-!
# Relation (a) on MU triples through a Paley-Turyn pair

`ARel s`: the three matrices `s 0, s 1, s 2` pairwise anticommute (relation (a) of `KRel`). A sign
law for the MU quadruples `(1, H₁, H₂, H₃)` of `ℂ^10` asks for balanced signs with
`ARel ![signInv 1 e₀, signInv H₁ e₁, signInv H₂ e₂]`.

* `signInv_mul_left`, `anticomm_of_conj`: conjugation by a unitary moves relation (a) on a pair
  `(B, B K)` to the pair `(1, K)`.
* `not_aRel_turyn_zero_one`, `not_aRel_turyn_zero_two`, `not_aRel_turyn_one_two` (for every odd
  `m ≥ 3` and every conference matrix `C` of order `2 m`): if one of the three pairs of a triple
  has the transition `turyn C`, then no balance of signs gives relation (a) - every balance at once,
  by `turyn_not_anticomm`. At `d = 10` with `turynTen`: a sign law of this form has to show that
  the Paley-Turyn pair lies in no MU quadruple of `ℂ^10` (in any of the three positions).
* `not_aRel_turyn_one_two_hyps_witness`: the hypotheses are satisfiable (a check, not used in any
  proof).

Decide sites: none.
-/

namespace MubTenMaximum

open Matrix

/-- Relation (a): `s 0, s 1, s 2` pairwise anticommute. -/
def ARel {n : ℕ} (s : Fin 3 → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x y : Fin 3, x ≠ y → s x * s y = -(s y * s x)

theorem signInv_mul_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (e : Fin n → ℂ) :
    signInv (A * B) e = A * signInv B e * Aᴴ := by
  simp only [signInv, conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugation by a unitary preserves anticommutation (read backwards). -/
theorem anticomm_of_conj {n : ℕ} {U X Y : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (h : U * X * Uᴴ * (U * Y * Uᴴ) = -(U * Y * Uᴴ * (U * X * Uᴴ))) : X * Y = -(Y * X) := by
  have hs : star U * U = 1 := (mem_unitaryGroup_iff').1 hU
  have hs' : ∀ M : Matrix (Fin n) (Fin n) ℂ, star U * (U * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hs, Matrix.one_mul]
  rw [← star_eq_conjTranspose] at h
  have h2 := congrArg (fun M => star U * M * U) h
  simp only [Matrix.mul_assoc, hs, hs', Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul] at h2
  exact h2

/-- Pair `(0, 1)` with the transition `turyn C`: no balance gives relation (a). -/
theorem not_aRel_turyn_zero_one {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m)
    {C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ} (hC : IsConference C)
    (H₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (e : Fin 3 → Fin (2 * m) → ℂ)
    (he : ∀ x, BalancedSigns (e x)) :
    ¬ ARel ![signInv 1 (e 0), signInv (turyn C) (e 1), signInv H₂ (e 2)] := fun h =>
  turyn_not_anticomm hm h3 hC (e 0) (e 1) (he 0) (he 1) (by simpa using h 0 1 (by simp))

/-- Pair `(0, 2)` with the transition `turyn C`: no balance gives relation (a). -/
theorem not_aRel_turyn_zero_two {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m)
    {C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ} (hC : IsConference C)
    (H₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (e : Fin 3 → Fin (2 * m) → ℂ)
    (he : ∀ x, BalancedSigns (e x)) :
    ¬ ARel ![signInv 1 (e 0), signInv H₁ (e 1), signInv (turyn C) (e 2)] := fun h =>
  turyn_not_anticomm hm h3 hC (e 0) (e 2) (he 0) (he 2) (by simpa using h 0 2 (by simp))

/-- Pair `(1, 2)` with the transition `H₁ᴴ H₂ = turyn C`: no balance gives relation (a). -/
theorem not_aRel_turyn_one_two {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m)
    {C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ} (hC : IsConference C)
    {H₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hH₁ : H₁ ∈ unitaryGroup (Fin (2 * m)) ℂ)
    (e : Fin 3 → Fin (2 * m) → ℂ) (he : ∀ x, BalancedSigns (e x)) :
    ¬ ARel ![signInv 1 (e 0), signInv H₁ (e 1), signInv (H₁ * turyn C) (e 2)] := by
  intro h
  have h12 := h 1 2 (by simp)
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h12
  have e1 : signInv H₁ (e 1) = H₁ * signInv 1 (e 1) * H₁ᴴ := by
    rw [← signInv_mul_left, Matrix.mul_one]
  rw [e1, signInv_mul_left] at h12
  exact turyn_not_anticomm hm h3 hC (e 1) (e 2) (he 1) (he 2) (anticomm_of_conj hH₁ h12)

/-- At `d = 10`: in every triple with `turynTen` as the transition of the pair `(1, 2)`,
relation (a) fails for every balance (the pairs `(0, 1)`, `(0, 2)` are the two theorems above
at `m = 5`). -/
theorem not_aRel_turynTen_one_two {H₁ : Matrix (Fin 10) (Fin 10) ℂ}
    (hH₁ : H₁ ∈ unitaryGroup (Fin 10) ℂ) (e : Fin 3 → Fin 10 → ℂ)
    (he : ∀ x, BalancedSigns (e x)) :
    ¬ ARel ![signInv 1 (e 0), signInv H₁ (e 1), signInv (H₁ * turynTen) (e 2)] :=
  not_aRel_turyn_one_two (m := 5) ⟨2, rfl⟩ (by norm_num) paley9_isConference hH₁ e he

/-- A check, not used in any proof: the hypotheses of
`not_aRel_turynTen_one_two` are satisfiable (`H₁ = 1`, three balanced sign vectors of length 10). -/
theorem not_aRel_turynTen_one_two_hyps_witness :
    ∃ (H₁ : Matrix (Fin 10) (Fin 10) ℂ) (e : Fin 3 → Fin 10 → ℂ),
      H₁ ∈ unitaryGroup (Fin 10) ℂ ∧ ∀ x, BalancedSigns (e x) := by
  obtain ⟨e, he⟩ := balancedSigns_ten_witness
  exact ⟨1, fun _ => e, Submonoid.one_mem _, fun _ => he⟩

end MubTenMaximum
