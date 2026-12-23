import CayleyPGroupTimesTwo.EmptyCp2

set_option autoImplicit false

/-!
# Pairings and potentials of the voltage cochain

On the stratum `StratumCp2`: a one-cycle labelling of `(P ⧸ N) × C2` with non-zero pairing
against the voltage cochain gives a central lift, and the voltage cochain is no potential for a
character faithful on the kernel.

* `factorVolt_mem_ker'`: the voltage of every labelling lies in `ker φ`.
* **`factorVolt_ne_one_of_pairing`**, **`centralLift_of_pairing`**: a one-cycle labelling with
  non-zero pairing `Σ_q y_c (q, λ q)` (for any character `θ`) has voltage `≠ 1`, so at a central
  `N` of prime order it gives `CentralLift P S`.
* `sum_potential_eq_zero`: a potential `h (q φ x) - h q` sums to `0` over every labelling with
  bijective successor map.
* **`not_exists_centerPotential`** (multiplicative form): for `ker φ` central of odd order `> 1`
  and symmetric generating labels `T`, the edge voltage is never a potential
  `u q · (u (q φ x))⁻¹` on `T`.
* **`not_faithful_of_potential`**, **`not_faithful_of_fibrePotential`** (additive form): if the
  voltage cochain is a potential on `T` (in particular a potential pulled back from a quotient
  `Q → Q'`, a layer law), then `θ` kills a non-trivial element of `ker φ`; so for `θ` faithful on
  `ker φ` the layer law fails at every case.
* `not_faithful_of_fibrePotential_level`: the same at the level `N × 1` of `quotMap N`, for
  `N ≤ Z(P)` of odd prime order and `S` generating.

Uniform in the groups, sections, characters, labellings and potentials; no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open scoped IsMulCommutative

section VoltagePotential

variable {G Q : Type} [Group G] [Group Q]

/-- The voltage of a labelling lies in the kernel. -/
theorem factorVolt_mem_ker' [Fintype Q] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (lab : Q → G) :
    ((factorVolt φ s hs hker lab : Subgroup.center G) : G) ∈ φ.ker := by
  have h : factorVolt φ s hs hker lab ∈ φ.ker.subgroupOf (Subgroup.center G) := by
    refine prod_mem (fun q _ => ?_)
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact edgeVolt_map φ hs q (lab q)
  exact Subgroup.mem_subgroupOf.1 h

/-- A non-zero pairing against the voltage cochain gives voltage `≠ 1`. -/
theorem factorVolt_ne_one_of_pairing [Fintype Q] {n : ℕ} (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (θ : Subgroup.center G →* Multiplicative (ZMod n)) (lab : Q → G)
    (h : ∑ q, voltCochain φ s hs hker θ q (lab q) ≠ 0) :
    factorVolt φ s hs hker lab ≠ 1 := by
  intro h1
  apply h
  rw [sum_voltCochain, h1, map_one, toAdd_one]

/-- A potential sums to `0` over a labelling with bijective successor map. -/
theorem sum_potential_eq_zero [Fintype Q] {R : Type} [AddCommGroup R] (φ : G →* Q)
    (κ : Q → G) (hκ : Function.Bijective (succMap φ κ)) (h : Q → R) :
    ∑ q, (h (q * φ (κ q)) - h q) = 0 := by
  have h2 : ∑ q, h (q * φ (κ q)) = ∑ q, h q := Equiv.sum_comp (Equiv.ofBijective _ hκ) h
  rw [Finset.sum_sub_distrib, h2, sub_self]

/-- **No potential, multiplicative form.** The edge voltage is never a potential on symmetric
generating labels when the central kernel has odd order `> 1`. -/
theorem not_exists_centerPotential [Finite G] [Finite Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (hodd : Odd (Nat.card φ.ker)) (hnt : 1 < Nat.card φ.ker) (T : Set G)
    (hT : ∀ x ∈ T, x⁻¹ ∈ T) (hgen : Subgroup.closure T = ⊤) (t : G) (ht : t ∈ T) :
    ¬ ∃ u : Q → Subgroup.center G, ∀ q, ∀ x ∈ T,
      cVolt φ s hs hker q x = u q * (u (q * φ x))⁻¹ := by
  have : Fintype Q := Fintype.ofFinite Q
  rintro ⟨u, hu⟩
  obtain ⟨κ, hκT, hκb, hκv⟩ :=
    exists_factorVolt_ne_of_label φ s hs hker hodd hnt T hT hgen t ht 1
  apply hκv
  have h1 : factorVolt φ s hs hker κ = ∏ q, (u q * (u (q * φ (κ q)))⁻¹) :=
    Finset.prod_congr rfl (fun q _ => hu q (κ q) (hκT q))
  have h2 : ∏ q, u (q * φ (κ q)) = ∏ q, u q := Equiv.prod_comp (Equiv.ofBijective _ hκb) u
  rw [h1, Finset.prod_mul_distrib, Finset.prod_inv_distrib, h2, mul_inv_cancel]

/-- **No potential, additive form.** If the voltage cochain is a potential on symmetric generating
labels, the character kills a non-trivial element of the kernel. -/
theorem not_faithful_of_potential [Finite G] [Fintype Q] {n : ℕ} (φ : G →* Q)
    (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (hodd : Odd (Nat.card φ.ker)) (hnt : 1 < Nat.card φ.ker) (T : Set G)
    (hT : ∀ x ∈ T, x⁻¹ ∈ T) (hgen : Subgroup.closure T = ⊤) (t : G) (ht : t ∈ T)
    (θ : Subgroup.center G →* Multiplicative (ZMod n)) (h : Q → ZMod n)
    (hpot : ∀ q, ∀ x ∈ T, voltCochain φ s hs hker θ q x = h (q * φ x) - h q) :
    ∃ z : Subgroup.center G, (z : G) ∈ φ.ker ∧ z ≠ 1 ∧ θ z = 1 := by
  obtain ⟨κ, hκT, hκb, hκv⟩ :=
    exists_factorVolt_ne_of_label φ s hs hker hodd hnt T hT hgen t ht 1
  refine ⟨factorVolt φ s hs hker κ, factorVolt_mem_ker' φ s hs hker κ, hκv, ?_⟩
  have h0 : ∑ q, voltCochain φ s hs hker θ q (κ q) = 0 := by
    rw [Finset.sum_congr rfl (fun q _ => hpot q (κ q) (hκT q))]
    exact sum_potential_eq_zero φ κ hκb h
  rw [sum_voltCochain] at h0
  exact Multiplicative.toAdd.injective (by rw [h0, toAdd_one])

/-- **No potential, layer law.** A potential pulled back from a quotient map `π : Q → Q'` (the
layers of `Q → Q / ⟨c⟩`) is a potential, so the same conclusion holds. -/
theorem not_faithful_of_fibrePotential [Finite G] [Fintype Q] {n : ℕ} (φ : G →* Q)
    (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (hodd : Odd (Nat.card φ.ker)) (hnt : 1 < Nat.card φ.ker) (T : Set G)
    (hT : ∀ x ∈ T, x⁻¹ ∈ T) (hgen : Subgroup.closure T = ⊤) (t : G) (ht : t ∈ T)
    (θ : Subgroup.center G →* Multiplicative (ZMod n)) {Q' : Type} (π : Q → Q')
    (h' : Q' → ZMod n)
    (hpot : ∀ q, ∀ x ∈ T, voltCochain φ s hs hker θ q x = h' (π (q * φ x)) - h' (π q)) :
    ∃ z : Subgroup.center G, (z : G) ∈ φ.ker ∧ z ≠ 1 ∧ θ z = 1 :=
  not_faithful_of_potential φ s hs hker hodd hnt T hT hgen t ht θ (h' ∘ π) hpot

end VoltagePotential

section Stratum

variable {P : Type} [Group P]

/-- **Non-zero pairing at a central level.** A one-cycle labelling of `(P ⧸ N) × C2` with labels in
`S ∪ S⁻¹` and non-zero pairing against the voltage cochain gives `CentralLift P S`. -/
theorem centralLift_of_pairing {p : ℕ} (hp : p.Prime) (N : Subgroup P) [N.Normal]
    [Fintype (P ⧸ N)] (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p) (S : Set (P × C2))
    (s : (P ⧸ N) × C2 → P × C2) (hs : ∀ q, quotMap N (s q) = q) {n : ℕ}
    (θ : Subgroup.center (P × C2) →* Multiplicative (ZMod n)) (lab : (P ⧸ N) × C2 → P × C2)
    (hlab : ∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap (quotMap N) lab))
    (h : ∑ q, voltCochain (quotMap N) s hs (ker_quotMap_le_center N hNc) θ q (lab q) ≠ 0) :
    CentralLift P S :=
  ⟨(P ⧸ N) × C2, inferInstance, inferInstance, quotMap N, quotMap_surjective N,
    ker_quotMap_le_center N hNc, by rw [card_ker_quotMap, hNp]; exact hp,
    liftWordAt_of_oneCycle (quotMap N) (ker_quotMap_le_center N hNc) S s hs lab hlab hcyc
      (factorVolt_ne_one_of_pairing _ s hs _ θ lab h)⟩

/-- **At the level `N × 1`.** For `N ≤ Z(P)` of odd prime order and `S` generating, a
layer potential of the voltage cochain forces `θ` to kill a non-trivial element of
`ker (quotMap N)`. -/
theorem not_faithful_of_fibrePotential_level {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    [Finite P] (N : Subgroup P) [N.Normal] [Fintype (P ⧸ N)] (hNc : N ≤ Subgroup.center P)
    (hNp : Nat.card N = p) (S : Set (P × C2)) (hS : Subgroup.closure S = ⊤) (t : P × C2)
    (ht : t ∈ S) (s : (P ⧸ N) × C2 → P × C2) (hs : ∀ q, quotMap N (s q) = q) {n : ℕ}
    (θ : Subgroup.center (P × C2) →* Multiplicative (ZMod n)) {Q' : Type}
    (π : (P ⧸ N) × C2 → Q') (h' : Q' → ZMod n)
    (hpot : ∀ q x, (x ∈ S ∨ x⁻¹ ∈ S) →
      voltCochain (quotMap N) s hs (ker_quotMap_le_center N hNc) θ q x =
        h' (π (q * quotMap N x)) - h' (π q)) :
    ∃ z : Subgroup.center (P × C2), (z : P × C2) ∈ (quotMap N).ker ∧ z ≠ 1 ∧ θ z = 1 := by
  have hT : ∀ x ∈ {x : P × C2 | x ∈ S ∨ x⁻¹ ∈ S}, x⁻¹ ∈ {x : P × C2 | x ∈ S ∨ x⁻¹ ∈ S} := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inr (by rwa [inv_inv])
    · exact Or.inl hx
  have hgen : Subgroup.closure {x : P × C2 | x ∈ S ∨ x⁻¹ ∈ S} = ⊤ :=
    top_le_iff.1 (hS ▸ Subgroup.closure_mono (fun x hx => Or.inl hx))
  have hcard : Nat.card (quotMap N).ker = p := by rw [card_ker_quotMap, hNp]
  exact not_faithful_of_fibrePotential (quotMap N) s hs (ker_quotMap_le_center N hNc)
    (by rw [hcard]; exact hp.odd_of_ne_two hp2) (by rw [hcard]; exact hp.one_lt) _ hT hgen t
    (Or.inl ht) θ π h' (fun q x hx => hpot q x hx)

end Stratum

end CayleyPGroupTimesTwo
