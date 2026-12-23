import Mathlib

set_option autoImplicit false

/-!
# The cones of similarly ordered windows and their sign symmetry (node T4)

For a window length `N` the windows `x, y ∈ ℝ^N` are extended by the label `N` with the value `0`
(arXiv:2607.23599v1, Section 3.2, before (3)). A permutation `σ` of the labels `0, …, N` gives the
cone `C_σ × C_σ` of pairs that `σ` orders both:
`x_{σ(0)} ≤ x_{σ(1)} ≤ … ≤ x_{σ(N)}`, the same for `y`, and `x_N = y_N = 0`
(the cone `K_σ ℝ^{2N}_+` of the proof of Theorem 2 there).

Node T4 (sign symmetry). Put `σ'(k) = σ(N - k)`, that is `σ' = σ * Fin.revPerm`. A pair lies in
the cone of `σ'` iff its negative lies in the cone of `σ`. Every even form (`Q (-x) (-y) = Q x y`,
in particular every quadratic form `zᵀ P z`) that is nonnegative on the cone of `σ` is therefore
nonnegative on the cone of `σ'`, and `σ ↦ σ'` is an involution without fixed points when `N ≥ 1`,
so the `(N + 1)!` cones fall into `(N + 1)!/2` pairs and one certificate per pair suffices
(`360` pairs at `N = 5`).
-/

namespace G1AbsStability

/-- The cone of `σ`: both extended windows are ordered by `σ` and vanish at the label `N`. -/
def InCone {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (x y : Fin (N + 1) → ℝ) : Prop :=
  x (Fin.last N) = 0 ∧ y (Fin.last N) = 0 ∧ Monotone (x ∘ σ) ∧ Monotone (y ∘ σ)

/-- The partner `σ'(k) = σ(N - k)` of `σ`. -/
def partner {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) : Equiv.Perm (Fin (N + 1)) :=
  σ * Fin.revPerm

@[simp] theorem partner_apply {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (k : Fin (N + 1)) :
    partner σ k = σ (Fin.rev k) := rfl

/-- `σ ↦ σ'` is an involution. -/
theorem partner_partner {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) : partner (partner σ) = σ := by
  ext k
  simp

/-- `σ ↦ σ'` has no fixed point once the extended window has at least two labels. -/
theorem partner_ne {N : ℕ} (hN : 1 ≤ N) (σ : Equiv.Perm (Fin (N + 1))) : partner σ ≠ σ := by
  intro h
  have h0 := congrArg (fun τ : Equiv.Perm (Fin (N + 1)) => τ 0) h
  simp only [partner_apply] at h0
  have := σ.injective h0
  rw [Fin.rev_eq_iff] at this
  have h1 := congrArg Fin.val this
  simp [Fin.val_last] at h1
  omega

private theorem monotone_neg_rev {N : ℕ} {σ : Equiv.Perm (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hx : Monotone (x ∘ σ)) : Monotone ((fun i => -x i) ∘ partner σ) := by
  intro a b hab
  have : x (σ (Fin.rev b)) ≤ x (σ (Fin.rev a)) := hx (Fin.rev_le_rev.mpr hab)
  simp only [Function.comp_apply, partner_apply]
  linarith

/-- A pair lies in the cone of `σ'` iff its negative lies in the cone of `σ`. -/
theorem inCone_partner_iff {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (x y : Fin (N + 1) → ℝ) :
    InCone (partner σ) x y ↔ InCone σ (fun i => -x i) (fun i => -y i) := by
  constructor
  · rintro ⟨hx0, hy0, hx, hy⟩
    refine ⟨by simp [hx0], by simp [hy0], ?_, ?_⟩
    · have := monotone_neg_rev hx
      rwa [partner_partner] at this
    · have := monotone_neg_rev hy
      rwa [partner_partner] at this
  · rintro ⟨hx0, hy0, hx, hy⟩
    refine ⟨by simpa using hx0, by simpa using hy0, ?_, ?_⟩
    · simpa using monotone_neg_rev hx
    · simpa using monotone_neg_rev hy

/-- **T4.** An even form that is nonnegative on the cone of `σ` is nonnegative on the cone of
`σ' = partner σ`. -/
theorem nonneg_partner {N : ℕ} (Q : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) → ℝ)
    (heven : ∀ x y, Q (fun i => -x i) (fun i => -y i) = Q x y) (σ : Equiv.Perm (Fin (N + 1)))
    (h : ∀ x y, InCone σ x y → 0 ≤ Q x y) :
    ∀ x y, InCone (partner σ) x y → 0 ≤ Q x y := by
  intro x y hxy
  rw [← heven]
  exact h _ _ ((inCone_partner_iff σ x y).mp hxy)

/-- A quadratic form in the pair is even. -/
theorem quadForm_even {N : ℕ} (P : Matrix (Fin (N + 1) ⊕ Fin (N + 1)) (Fin (N + 1) ⊕ Fin (N + 1)) ℝ)
    (x y : Fin (N + 1) → ℝ) :
    (fun z => dotProduct z (P.mulVec z)) (Sum.elim (fun i => -x i) (fun i => -y i)) =
      (fun z => dotProduct z (P.mulVec z)) (Sum.elim x y) := by
  have : Sum.elim (fun i => -x i) (fun i => -y i) = -Sum.elim x y := by
    ext (i | i) <;> simp
  simp only [this, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- **T4, the reduction used by the certificate check.** If an even form is nonnegative on the
cones of a set `S` of permutations that meets every pair `{σ, σ'}`, it is nonnegative on every
cone. -/
theorem nonneg_of_pairs {N : ℕ} (Q : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) → ℝ)
    (heven : ∀ x y, Q (fun i => -x i) (fun i => -y i) = Q x y)
    (S : Set (Equiv.Perm (Fin (N + 1)))) (hS : ∀ σ, σ ∈ S ∨ partner σ ∈ S)
    (h : ∀ σ ∈ S, ∀ x y, InCone σ x y → 0 ≤ Q x y) :
    ∀ σ x y, InCone σ x y → 0 ≤ Q x y := by
  intro σ x y hxy
  rcases hS σ with hσ | hσ
  · exact h σ hσ x y hxy
  · have := nonneg_partner Q heven (partner σ) (h _ hσ)
    rw [partner_partner] at this
    exact this x y hxy

end G1AbsStability
