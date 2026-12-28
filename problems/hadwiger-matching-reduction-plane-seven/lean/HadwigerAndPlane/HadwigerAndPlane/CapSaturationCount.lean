import HadwigerAndPlane.CapTwistPairs

set_option autoImplicit false

/-!
# Saturation at every subgroup of index sixteen: the double count

For `S : Finset V` in a finite ZMod 2-module `V` with `0 ∉ S`, saturation at an additive subgroup
`K` means that every `e ∉ K ∪ S` has some `u ∈ K ∩ S` with `u + e ∈ S`: no direction off `K` is
free (`CapTwistPairs.lean`). For `f : Fin 4 → Dual V` write `K f = {v | ∀ i, f i v = 0}`, the
kernel of `v ↦ (f i v)ᵢ`, and `N = |Fin 4 → Dual V|`.

* `two_mul_card_filter_dual_eq`: for `t ≠ 0`, `2 #{g | g t = 0} = |Dual V|`.
* `sixteen_mul_card_filter_pi_dual_eq`: for `t ≠ 0`, `16 #{f | t ∈ K f} = N`.
* `card_eq_or_le_of_pi_dual`: `|V| = 16 |K f|` or `|V| ≤ 8 |K f|` (the index divides `16`).
* `sixteen_mul_sum_card_ker`, `sixteen_mul_sum_card_ker_inter`: the double counts
  `16 Σ_f |K f| = (|V| + 15) N` and, for `0 ∉ S`, `16 Σ_f |K f ∩ S| = |S| N`.
* `fifteen_mul_card_le_of_saturated`: if `8 cm (capGraph S) < |V|` and no direction off any
  subgroup of index `16` is free, then `15 |V| ≤ |S|² + 16 |S| + 15`.
* `le_card_of_saturated_of_band`: with `64 |S| < 5 |V|`, `|V| = 2 ^ n` and `S` nonempty, also
  `176 ≤ |S|` and `12 ≤ n`.

No enumeration: one double count over all maps to `(ZMod 2)⁴` and one index law.
-/

namespace HadwigerAndPlane

open Finset

section SaturationCount

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- For `t ≠ 0`, exactly half of the functionals vanish at `t`. -/
theorem two_mul_card_filter_dual_eq [Fintype (Module.Dual (ZMod 2) V)] {t : V} (ht : t ≠ 0) :
    2 * (univ.filter fun g : Module.Dual (ZMod 2) V => g t = 0).card =
      Fintype.card (Module.Dual (ZMod 2) V) := by
  classical
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) ht
  have hbij : (univ.filter fun g : Module.Dual (ZMod 2) V => g t = 0).card =
      (univ.filter fun g : Module.Dual (ZMod 2) V => ¬ g t = 0).card := by
    refine card_nbij' (fun g => g + ψ) (fun g => g + ψ) ?_ ?_ ?_ ?_
    · intro g hg
      rw [mem_coe, mem_filter] at hg ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [LinearMap.add_apply, hg.2, hψ, zero_add]
      exact one_ne_zero
    · intro g hg
      rw [mem_coe, mem_filter] at hg ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [LinearMap.add_apply, hψ]
      rcases zmod_two_cases (g t) with h | h
      · exact absurd h hg.2
      · exact h
    · intro g _
      simp only [add_assoc, add_self_zmod_two, add_zero]
    · intro g _
      simp only [add_assoc, add_self_zmod_two, add_zero]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Module.Dual (ZMod 2) V)))
    (fun g => g t = 0)
  rw [card_univ] at h
  omega

/-- For `t ≠ 0`, one sixteenth of the maps `Fin 4 → Dual V` vanish at `t`. -/
theorem sixteen_mul_card_filter_pi_dual_eq [Fintype (Module.Dual (ZMod 2) V)] {t : V}
    (ht : t ≠ 0) :
    16 * (univ.filter fun f : Fin 4 → Module.Dual (ZMod 2) V => ∀ i, f i t = 0).card =
      Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) := by
  classical
  have hpi : (univ.filter fun f : Fin 4 → Module.Dual (ZMod 2) V => ∀ i, f i t = 0) =
      Fintype.piFinset fun _ => univ.filter fun g : Module.Dual (ZMod 2) V => g t = 0 := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, ← two_mul_card_filter_dual_eq ht]
  ring

/-- The kernel `K f` has index `16` or at most `8`: the index divides `16`. -/
theorem card_eq_or_le_of_pi_dual [Fintype V] (f : Fin 4 → Module.Dual (ZMod 2) V) :
    Fintype.card V = 16 * (univ.filter fun v : V => ∀ i, f i v = 0).card ∨
      Fintype.card V ≤ 8 * (univ.filter fun v : V => ∀ i, f i v = 0).card := by
  classical
  set Φ : V →+ (Fin 4 → ZMod 2) := (LinearMap.pi f).toAddMonoidHom with hΦ
  have hmem : ∀ v, v ∈ Φ.ker ↔ ∀ i, f i v = 0 := by
    intro v
    rw [AddMonoidHom.mem_ker, funext_iff]
    exact Iff.rfl
  have hK : Nat.card Φ.ker = (univ.filter fun v : V => ∀ i, f i v = 0).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem)
  have hidx := AddSubgroup.index_mul_card (H := Φ.ker)
  rw [AddSubgroup.index_ker, hK, Nat.card_eq_fintype_card (α := V)] at hidx
  have h16 : Nat.card (Fin 4 → ZMod 2) = 16 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  have hdvd : Nat.card Φ.range ∣ 16 := h16 ▸ AddSubgroup.card_addSubgroup_dvd_card Φ.range
  have hle : Nat.card Φ.range ≤ 16 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : Nat.card Φ.range <;> omega

/-- The double count of the kernels: `16 Σ_f |K f| = (|V| + 15) N`. -/
theorem sixteen_mul_sum_card_ker [Fintype V]
    [Fintype (Module.Dual (ZMod 2) V)] :
    16 * ∑ f : Fin 4 → Module.Dual (ZMod 2) V, (univ.filter fun v : V => ∀ i, f i v = 0).card =
      (Fintype.card V + 15) * Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) := by
  classical
  have hswap : ∑ f : Fin 4 → Module.Dual (ZMod 2) V,
      (univ.filter fun v : V => ∀ i, f i v = 0).card =
      ∑ v : V, (univ.filter fun f : Fin 4 → Module.Dual (ZMod 2) V => ∀ i, f i v = 0).card := by
    simp only [card_filter]
    exact sum_comm
  have hpt : ∀ v : V,
      16 * (univ.filter fun f : Fin 4 → Module.Dual (ZMod 2) V => ∀ i, f i v = 0).card =
        Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) +
          if v = 0 then 15 * Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) else 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      have hall : (univ.filter fun f : Fin 4 → Module.Dual (ZMod 2) V => ∀ i, f i 0 = 0) =
          univ := filter_true_of_mem fun f _ i => map_zero (f i)
      rw [hall, card_univ, if_pos rfl]
      ring
    · rw [if_neg hv, add_zero]
      exact sixteen_mul_card_filter_pi_dual_eq hv
  rw [hswap, mul_sum, sum_congr rfl fun v _ => hpt v, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul, sum_ite_eq' univ (0 : V), if_pos (mem_univ _)]
  ring

/-- The double count on `S`: for `0 ∉ S`, `16 Σ_f |K f ∩ S| = |S| N`. -/
theorem sixteen_mul_sum_card_ker_inter [Fintype (Module.Dual (ZMod 2) V)]
    {S : Finset V} (hS0 : (0 : V) ∉ S) :
    16 * ∑ f : Fin 4 → Module.Dual (ZMod 2) V, (S.filter fun v : V => ∀ i, f i v = 0).card =
      S.card * Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) := by
  classical
  have hswap : ∑ f : Fin 4 → Module.Dual (ZMod 2) V, (S.filter fun v : V => ∀ i, f i v = 0).card
      = ∑ v ∈ S,
        (univ.filter fun f : Fin 4 → Module.Dual (ZMod 2) V => ∀ i, f i v = 0).card := by
    simp only [card_filter]
    exact sum_comm
  rw [hswap, mul_sum, sum_congr rfl fun v hv =>
    sixteen_mul_card_filter_pi_dual_eq (fun h => hS0 (h ▸ hv)), sum_const, smul_eq_mul]

/-- If `8 cm (capGraph S) < |V|`, `0 ∉ S` and no direction off any subgroup of index `16` is
free, then `15 |V| ≤ |S|² + 16 |S| + 15`. -/
theorem fifteen_mul_card_le_of_saturated [Fintype V] {S : Finset V}
    (hS0 : (0 : V) ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S) :
    15 * Fintype.card V ≤ S.card * S.card + 16 * S.card + 15 := by
  classical
  have : Finite (Module.Dual (ZMod 2) V) :=
    Finite.of_injective (fun g : Module.Dual (ZMod 2) V => (g : V → ZMod 2))
      fun a b h => LinearMap.ext (congrFun h)
  let : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
  have hNpos : 0 < Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) := Fintype.card_pos
  have hpt : ∀ f : Fin 4 → Module.Dual (ZMod 2) V,
      Fintype.card V ≤ S.card + (univ.filter fun v : V => ∀ i, f i v = 0).card +
        (S.filter fun v : V => ∀ i, f i v = 0).card * S.card := by
    intro f
    set K := univ.filter fun v : V => ∀ i, f i v = 0 with hKdef
    have hK0 : (0 : V) ∈ K := mem_filter.2 ⟨mem_univ _, fun i => map_zero (f i)⟩
    have hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := by
      intro x hx y hy
      rw [hKdef, mem_filter] at hx hy ⊢
      exact ⟨mem_univ _, fun i => by rw [map_add, hx.2 i, hy.2 i, add_zero]⟩
    have hKS : K.filter (fun u => u ∈ S) = S.filter fun v : V => ∀ i, f i v = 0 := by
      ext v
      simp only [hKdef, mem_filter, mem_univ, true_and]
      exact and_comm
    have hsatK : ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S := by
      rcases card_eq_or_le_of_pi_dual f with h16 | h8
      · exact hsat K hK0 hKadd h16
      · rw [← hKdef] at h8
        intro e heK heS
        by_contra hno
        have hT : ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S) := fun u hu h => hno ⟨u, hu, h.1, h.2⟩
        have hle := card_le_cm_of_coset hK0 hKadd heS heK hT
        omega
    have h := card_le_of_saturated hsatK
    rw [hKS] at h
    exact h
  have hsum := sum_le_sum fun f (_ : f ∈ (univ : Finset (Fin 4 → Module.Dual (ZMod 2) V))) =>
    hpt f
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul, ← sum_mul] at hsum
  have h1 := sixteen_mul_sum_card_ker (V := V)
  have h2 := sixteen_mul_sum_card_ker_inter hS0
  generalize Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) = N at hsum h1 h2 hNpos
  generalize (∑ f : Fin 4 → Module.Dual (ZMod 2) V,
    (univ.filter fun v : V => ∀ i, f i v = 0).card) = A at hsum h1
  generalize (∑ f : Fin 4 → Module.Dual (ZMod 2) V,
    (S.filter fun v : V => ∀ i, f i v = 0).card) = B at hsum h2
  have h2' : 16 * B * S.card = S.card * N * S.card := by rw [h2]
  have key : N * (16 * Fintype.card V) ≤
      N * (16 * S.card + Fintype.card V + 15 + S.card * S.card) := by
    nlinarith [hsum, h1, h2']
  have := Nat.le_of_mul_le_mul_left key hNpos
  generalize S.card * S.card = Q at this ⊢
  omega

/-- With `64 |S| < 5 |V|`, `|V| = 2 ^ n` and `S` nonempty, a member saturated at every subgroup
of index `16` has `176 ≤ |S|` and `12 ≤ n`. -/
theorem le_card_of_saturated_of_band [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hne : S.Nonempty) (hS0 : (0 : V) ∉ S)
    (hband : 64 * S.card < 5 * Fintype.card V)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S) :
    176 ≤ S.card ∧ 12 ≤ n := by
  have h := fifteen_mul_card_le_of_saturated hS0 hcm hsat
  have hs1 : 1 ≤ S.card := card_pos.2 hne
  have hs : 176 ≤ S.card := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have p1 : S.card * S.card ≤ 175 * S.card := Nat.mul_le_mul_right _ (by omega)
    have hs15 : S.card < 15 := by
      generalize S.card * S.card = Q at h p1
      omega
    have p2 : S.card * S.card ≤ 14 * S.card := Nat.mul_le_mul_right _ (by omega)
    generalize S.card * S.card = Q at h p2
    omega
  refine ⟨hs, ?_⟩
  by_contra hn
  replace hn := not_le.1 hn
  have hp : 2 ^ n ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← hV] at hp
  norm_num at hp
  omega

end SaturationCount

end HadwigerAndPlane
