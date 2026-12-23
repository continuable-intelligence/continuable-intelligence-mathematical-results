import CayleyPGroupTimesTwo.Unfolding
import CayleyPGroupTimesTwo.CentralEven

set_option autoImplicit false

/-!
# The odd-label layer: a doubled step makes the reach automatic

`layer_transfer` (file `Unfolding.lean`) turns a Hamiltonian cycle of the Schreier graph of the
right cosets of a `p`-subgroup `A ≤ G` into a Hamiltonian cycle of `mulCayley S` on `G`, provided
every element of `A` is reachable in the layered digraph `D(A; m; T)`. This file takes for `A` the
cyclic subgroup `X = ⟨(x, 1)⟩` of an odd label `a = (x, ζ) ∈ S` of `G = P × ℤ₂` and shows that the
reach condition holds as soon as the coset cycle passes the step `X (1, ζ) → X` with the two labels
`a` and `a⁻¹` (both move `X (1, ζ)` to `X`, because `a² = (x², 1) ∈ X`):

* `mem_reachSubgroup_of_two_choices` (every layered digraph): two elements `t₁, t₂` of the last
  layer set of a trip give `t₂⁻¹ t₁` in the reach subgroup;
* `hasHamiltonianCycle_of_odd_layer`: with the layer sets of the doubled step containing
  `(x, 1)` and `(x, 1)⁻¹`, the reach subgroup contains `(x, 1)²`, hence (odd order) `(x, 1)`,
  hence all of `X`; `layer_transfer` gives the Hamiltonian cycle.

So for every odd prime `p`, finite `p`-group `P` and odd label `(x, ζ) ∈ S`, a Hamiltonian cycle of
the Schreier graph `X \ G` through the edge `X (1, ζ) — X` labelled `a` gives a Hamiltonian cycle of
`mulCayley S`; no voltage condition is left. Uniform in `p`, `P`, `x` and the coset cycle; no
`decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **Two choices in one trip.** In a layered digraph `D(A; m; S)` two elements `t₁, t₂` of the
layer set `S (m - 1)` give `t₂⁻¹ t₁` in the reach subgroup: the trips that agree before the last
layer and end with `t₁`, resp. `t₂`, have products `V t₁` and `V t₂`. -/
theorem mem_reachSubgroup_of_two_choices {A : Type} [Group A] [Finite A] {S : ℕ → Set A}
    {m : ℕ} (hm : 0 < m) (hS : ∀ j, S (j + m) = S j) (hne : ∀ j, (S j).Nonempty) {t₁ t₂ : A}
    (h₁ : t₁ ∈ S (m - 1)) (h₂ : t₂ ∈ S (m - 1)) :
    t₂⁻¹ * t₁ ∈ reachSubgroup S m hS hne := by
  classical
  let w : A → ℕ → A := fun t j => if j = m - 1 then t else (hne j).some
  have hw : ∀ t, t ∈ S (m - 1) → ∀ j, w t j ∈ S j := by
    intro t ht j
    by_cases hj : j = m - 1
    · simp only [w, if_pos hj]
      rw [hj]
      exact ht
    · simp only [w, if_neg hj]
      exact (hne j).some_mem
  have hprod : ∀ t, walkProd (w t) (1 * m) =
      walkProd (fun j => (hne j).some) (m - 1) * t := by
    intro t
    rw [one_mul, show m = (m - 1) + 1 by omega, walkProd_succ]
    congr 1
    · refine walkProd_congr (fun j hj => ?_)
      simp only [w]
      rw [if_neg (by omega)]
    · simp [w]
  have r₁ : walkProd (fun j => (hne j).some) (m - 1) * t₁ ∈ reachSubgroup S m hS hne :=
    ⟨1, w t₁, hw t₁ h₁, hprod t₁⟩
  have r₂ : walkProd (fun j => (hne j).some) (m - 1) * t₂ ∈ reachSubgroup S m hS hne :=
    ⟨1, w t₂, hw t₂ h₂, hprod t₂⟩
  have h := Subgroup.mul_mem _ (Subgroup.inv_mem _ r₂) r₁
  rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h

/-- **The odd-label layer lemma.** Let `p` be an odd prime, `P` a finite `p`-group, `x ∈ P`, and
`X = ⟨(x, 1)⟩ ≤ P × ℤ₂`, of index `m`. Let `R` be an `m`-periodic choice of representatives of the
right cosets of `X` with `R 0 = 1` and `R (m - 1) = (1, ζ)`, and `L` an `m`-periodic family of
nonempty label sets in `S ∪ S⁻¹` such that `L j` moves `X R j` to `X R (j + 1)` (a Hamiltonian
cycle of the Schreier graph of `X` with its admissible labels). If the last step
`X (1, ζ) → X` admits both `(x, ζ)` and `(x, ζ)⁻¹`, then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_odd_layer {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (h3 : 3 ≤ Fintype.card (P × C2)) {m : ℕ} (hm : 0 < m)
    (hcard : Fintype.card (P × C2) = m * Nat.card (Subgroup.zpowers ((x, 1) : P × C2)))
    (R : ℕ → P × C2) (hRper : ∀ j, R (j + m) = R j) (hR0 : R 0 = 1)
    (hRlast : R (m - 1) = ((1 : P), zeta))
    (hRdist : ∀ i j, i < m → j < m →
      R i * (R j)⁻¹ ∈ Subgroup.zpowers ((x, 1) : P × C2) → i = j)
    (L : ℕ → Set (P × C2)) (hLper : ∀ j, L (j + m) = L j) (hLne : ∀ j, (L j).Nonempty)
    (hLS : ∀ j, ∀ s ∈ L j, s ∈ S ∨ s⁻¹ ∈ S)
    (hLA : ∀ j, ∀ s ∈ L j, R j * s * (R (j + 1))⁻¹ ∈ Subgroup.zpowers ((x, 1) : P × C2))
    (hlast : ((x, zeta) : P × C2) ∈ L (m - 1))
    (hlast' : ((x, zeta) : P × C2)⁻¹ ∈ L (m - 1)) :
    HasHamiltonianCycle (mulCayley S) := by
  set X := Subgroup.zpowers ((x, 1) : P × C2) with hXdef
  have hsnd : ∀ g ∈ X, g.2 = 1 := by
    intro g hg
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    simp
  have hXp : IsPGroup p X := by
    intro g
    obtain ⟨k, hk⟩ := hP (g : P × C2).1
    refine ⟨k, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    ext
    · simpa using hk
    · simp [hsnd _ g.2]
  set T := layerSets X R L with hTdef
  have hTper : ∀ j, T (j + m) = T j := by
    intro j
    ext a
    simp only [hTdef, layerSets, Set.mem_ofPred_eq, hLper,
      show j + m + 1 = (j + 1) + m by ring, hRper]
  have hTne : ∀ j, (T j).Nonempty := by
    intro j
    obtain ⟨s, hs⟩ := hLne j
    exact ⟨⟨_, hLA j s hs⟩, s, hs, rfl⟩
  have hRm : R m = 1 := by
    have h := hRper 0
    rw [zero_add] at h
    rw [h, hR0]
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hgen : ((x, 1) : P × C2) ∈ X := Subgroup.mem_zpowers _
  let g₀ : X := ⟨(x, 1), hgen⟩
  have ht₁ : g₀ ∈ T (m - 1) := by
    refine ⟨(x, zeta), hlast, ?_⟩
    change ((x, 1) : P × C2) = R (m - 1) * (x, zeta) * (R (m - 1 + 1))⁻¹
    rw [hm1, hRm, hRlast]
    ext
    · simp
    · simp [zeta_mul_zeta]
  have ht₂ : g₀⁻¹ ∈ T (m - 1) := by
    refine ⟨((x, zeta) : P × C2)⁻¹, hlast', ?_⟩
    change ((x, 1) : P × C2)⁻¹ = R (m - 1) * ((x, zeta) : P × C2)⁻¹ * (R (m - 1 + 1))⁻¹
    rw [hm1, hRm, hRlast]
    ext
    · simp
    · simp
  have hsq : g₀ * g₀ ∈ reachSubgroup T m hTper hTne := by
    have h := mem_reachSubgroup_of_two_choices hm hTper hTne ht₁ ht₂
    rwa [inv_inv] at h
  have hodd : Odd (orderOf g₀) := odd_orderOf_of_isPGroup Fact.out hp2 hXp g₀
  have hg₀ : g₀ ∈ reachSubgroup T m hTper hTne := by
    obtain ⟨n, hn⟩ := hodd
    have h : (g₀ * g₀) ^ (n + 1) = g₀ := by
      rw [← pow_two, ← pow_mul, show 2 * (n + 1) = orderOf g₀ + 1 by omega, pow_succ,
        pow_orderOf_eq_one, one_mul]
    have h' := Subgroup.pow_mem _ hsq (n + 1)
    rwa [h] at h'
  have hreach : ∀ g : X, LayerReach T m g := by
    intro g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 g.2
    have hk' : g₀ ^ k = g := Subtype.ext (by rw [Subgroup.coe_zpow]; exact hk)
    have h := Subgroup.zpow_mem _ hg₀ k
    rw [hk'] at h
    exact h
  obtain ⟨s, hs⟩ := layer_transfer S X hXp hm hcard R hRper hR0 hRdist L hLper hLne hLS hLA
    hreach
  exact hasHamiltonianCycle_of_isHamWord hs h3

end CayleyPGroupTimesTwo
