import CayleyPGroupTimesTwo.SchreierLoopRun

set_option autoImplicit false

/-!
# The coboundary form on all arcs of the base

The fibre law (`not_dist_of_fibreTrans_mem`)
refutes a walk whose transitions all lie in `H`. Read over
all arcs of the base `Sch(K \ M)` at once it becomes a coboundary condition: a transversal
`rep` constant on the right cosets of `K`, `θ` additive on `K` with zeros `H`, and a potential
`f` on the base vertices with `θ (rep y * s * (rep (y * s))⁻¹) = f (y * s) - f y` for every vertex
`y` and every label `s ∈ S`.

* `coboundary_closure`: the coboundary identity on the labels `S` extends to
  every element of `closure S` (closure induction: `1`, products, inverses).
* `le_of_coboundary`: if moreover `closure S = ⊤`, then `K ≤ H`.
* `not_coboundary_of_connected`: for a connected `mulCayley S` and a level
  `H < K` the coboundary identity fails at some vertex and some label. So the coboundary form of
  the obstruction over all base arcs holds at no level of any connected case.

Uniform in the group, the level, the transversal and the potential; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section Coboundary

variable {M : Type} [Group M] {p : ℕ}

/-- The coboundary identity on the labels extends to the closure of the labels. -/
theorem coboundary_closure (K : Subgroup M) (θ : M → ZMod p)
    (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b)
    (rep : M → M) (hrep : ∀ y, rep y * y⁻¹ ∈ K) (f : M → ZMod p) (S : Set M)
    (hcob : ∀ y, ∀ s ∈ S, θ (rep y * s * (rep (y * s))⁻¹) = f (y * s) - f y) :
    ∀ z ∈ Subgroup.closure S, ∀ y, rep y * z * (rep (y * z))⁻¹ ∈ K ∧
      θ (rep y * z * (rep (y * z))⁻¹) = f (y * z) - f y := by
  have hmemK : ∀ y z, rep y * z * (rep (y * z))⁻¹ ∈ K := by
    intro y z
    have hX : rep y * z * (rep (y * z))⁻¹ = (rep y * y⁻¹) * (rep (y * z) * (y * z)⁻¹)⁻¹ := by
      group
    rw [hX]
    exact K.mul_mem (hrep y) (K.inv_mem (hrep (y * z)))
  intro z hz
  induction hz using Subgroup.closure_induction with
  | mem s hs => exact fun y => ⟨hmemK y s, hcob y s hs⟩
  | one =>
    intro y
    refine ⟨hmemK y 1, ?_⟩
    rw [mul_one, mul_one, mul_inv_cancel, sub_self]
    exact theta_one K θ hθ
  | mul a b _ _ ha hb =>
    intro y
    refine ⟨hmemK y (a * b), ?_⟩
    rw [← mul_assoc y a b]
    have hX : rep y * (a * b) * (rep (y * a * b))⁻¹ =
        (rep y * a * (rep (y * a))⁻¹) * (rep (y * a) * b * (rep (y * a * b))⁻¹) := by
      group
    rw [hX, hθ _ (hmemK y a) _ (hmemK (y * a) b), (ha y).2, (hb (y * a)).2]
    ring
  | inv a _ ha =>
    intro y
    obtain ⟨hK', hθ'⟩ := ha (y * a⁻¹)
    rw [inv_mul_cancel_right] at hK' hθ'
    refine ⟨hmemK y a⁻¹, ?_⟩
    have hX : rep y * a⁻¹ * (rep (y * a⁻¹))⁻¹ = 1 * (rep (y * a⁻¹) * a * (rep y)⁻¹)⁻¹ := by
      group
    rw [hX, theta_sub K θ hθ K.one_mem hK', theta_one K θ hθ, hθ']
    ring

/-- A coboundary on all arcs of the base of a generating label set forces `K ≤ H`. -/
theorem le_of_coboundary (H K : Subgroup M) (θ : M → ZMod p)
    (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b) (hker : ∀ k ∈ K, k ∈ H ↔ θ k = 0)
    (rep : M → M) (hrep : ∀ y, rep y * y⁻¹ ∈ K)
    (hrepc : ∀ y y', y' * y⁻¹ ∈ K → rep y' = rep y) (hrep1 : rep 1 = 1)
    (f : M → ZMod p) (hfc : ∀ y y', y' * y⁻¹ ∈ K → f y' = f y)
    (S : Set M) (hS : Subgroup.closure S = ⊤)
    (hcob : ∀ y, ∀ s ∈ S, θ (rep y * s * (rep (y * s))⁻¹) = f (y * s) - f y) :
    K ≤ H := by
  intro k hk
  have hkS : k ∈ Subgroup.closure S := by
    rw [hS]
    exact Subgroup.mem_top k
  have h := (coboundary_closure K θ hθ rep hrep f S hcob k hkS 1).2
  have hk1 : k * (1 : M)⁻¹ ∈ K := by rwa [inv_one, mul_one]
  rw [one_mul, hrepc 1 k hk1, hrep1, hfc 1 k hk1, one_mul, inv_one, mul_one, sub_self] at h
  exact (hker k hk).2 h

end Coboundary

/-- **The coboundary case on all arcs is void.** For a connected `mulCayley S` on
`P × C2` and a level `H ≤ K` with some `k ∈ K \ H`, no transversal of the right cosets of
`K × 1` and no potential on them make `θ` a coboundary on every arc of the base. -/
theorem not_coboundary_of_connected {p : ℕ} {P : Type} [Group P] (S : Set (P × C2))
    (hconn : (mulCayley S).Connected) (H K : Subgroup P) (θ : P → ZMod p)
    (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b) (hker : ∀ k ∈ K, k ∈ H ↔ θ k = 0)
    {k : P} (hk : k ∈ K) (hkH : k ∉ H)
    (rep : P × C2 → P × C2) (hrep : ∀ y, rep y * y⁻¹ ∈ K.prod (⊥ : Subgroup C2))
    (hrepc : ∀ y y', y' * y⁻¹ ∈ K.prod (⊥ : Subgroup C2) → rep y' = rep y) (hrep1 : rep 1 = 1)
    (f : P × C2 → ZMod p) (hfc : ∀ y y', y' * y⁻¹ ∈ K.prod (⊥ : Subgroup C2) → f y' = f y) :
    ∃ y, ∃ s ∈ S, θ (rep y * s * (rep (y * s))⁻¹).1 ≠ f (y * s) - f y := by
  by_contra hne
  push Not at hne
  have hmem : ∀ z : P × C2, z ∈ K.prod (⊥ : Subgroup C2) ↔ z.1 ∈ K ∧ z.2 = 1 := by
    intro z
    rw [Subgroup.mem_prod, Subgroup.mem_bot]
  have hmemH : ∀ z : P × C2, z ∈ H.prod (⊥ : Subgroup C2) ↔ z.1 ∈ H ∧ z.2 = 1 := by
    intro z
    rw [Subgroup.mem_prod, Subgroup.mem_bot]
  have hθ' : ∀ a ∈ K.prod (⊥ : Subgroup C2), ∀ b ∈ K.prod (⊥ : Subgroup C2),
      θ (a * b).1 = θ a.1 + θ b.1 := by
    intro a ha b hb
    rw [Prod.fst_mul]
    exact hθ _ ((hmem a).1 ha).1 _ ((hmem b).1 hb).1
  have hker' : ∀ z ∈ K.prod (⊥ : Subgroup C2), z ∈ H.prod (⊥ : Subgroup C2) ↔ θ z.1 = 0 := by
    intro z hz
    rw [hmemH, ← hker z.1 ((hmem z).1 hz).1]
    exact ⟨fun h => h.1, fun h => ⟨h, ((hmem z).1 hz).2⟩⟩
  have hle := le_of_coboundary (H.prod ⊥) (K.prod ⊥) (fun z => θ z.1) hθ' hker' rep hrep hrepc
    hrep1 f hfc S ((connected_iff_closure_eq_top S).1 hconn) hne
  have hkK : ((k, 1) : P × C2) ∈ K.prod (⊥ : Subgroup C2) := (hmem _).2 ⟨hk, rfl⟩
  exact hkH ((hmemH _).1 (hle hkK)).1

end CayleyPGroupTimesTwo
