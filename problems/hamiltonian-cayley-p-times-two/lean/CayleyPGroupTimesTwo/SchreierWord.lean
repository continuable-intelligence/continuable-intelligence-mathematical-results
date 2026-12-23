import CayleyPGroupTimesTwo.RungWord

set_option autoImplicit false

/-!
# The Schreier word: doubled odd steps over a non-normal subgroup

`hasHamiltonianCycle_of_rung_word` (file `RungWord.lean`) runs a closed label word of
`G = P × ℤ₂` once through the cosets of `A = N × 1` for a normal subgroup `N ∋ x`. The law
`layer_transfer` (file `Unfolding.lean`) does not use normality, so `N` may be any subgroup of
`P`: the coset graph is then the Schreier graph of the right cosets of `A`, which is not a Cayley
graph. A step by the odd label `a = (x, ζ)` (or `a⁻¹`) from the coset `A g` is doubled (both
`a` and `a⁻¹` lead to the same coset) exactly when `g x g⁻¹ ∈ N`: then
`g (a a) g⁻¹ = (g x² g⁻¹, 1) ∈ A`. At a doubled step the two choices put
`(g x² g⁻¹, 1)`, hence (odd order) `(g x g⁻¹, 1)`, into the reach subgroup
(`mem_reachSubgroup_of_choice`); the trip product `V` is there too
(`walkProd_mem_reachSubgroup`). So `hasHamiltonianCycle_of_schreier_word`: a Hamiltonian cycle of
the Schreier coset graph of `N × 1` whose voltage and doubled-step conjugates of `x` generate a
subgroup containing `N` gives a Hamiltonian cycle of `mulCayley S`.

`N = ⟨x⟩` with one doubled step at the coset `A (1, ζ)` is `hasHamiltonianCycle_of_odd_layer`
(file `OddLayer.lean`); `N` normal with `x ∈ N` is `hasHamiltonianCycle_of_rung_word`; the
subgroups in between are the new
case. Uniform in `p`, `P`, `N` and the word; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **Schreier word.** Let `p` be an odd prime, `P` a finite `p`-group, `N ≤ P` a
subgroup (not necessarily normal) with `2 |P| = m |N|`, `(x, ζ) ∈ S`, and `s 0, …, s (m - 1) ∈
S ∪ S⁻¹` a closed word of `G = P × ℤ₂` whose prefix products `walkProd s j`, `j < m`, lie in
pairwise distinct right cosets of `A = N × 1` and whose product `V = walkProd s m` lies in `A`
(a Hamiltonian cycle of the Schreier coset graph `A \ G`). A step `s i = (x, ζ)^(±1)` whose
prefix product `g_i = (walkProd s i).1` satisfies `g_i x g_i⁻¹ ∈ N` is a doubled step: both
`(x, ζ)` and `(x, ζ)⁻¹` move the coset `A g_i` to the same coset. If the first coordinate of
`V` and the conjugates `g_i x g_i⁻¹` over the doubled steps generate a subgroup containing `N`,
then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_schreier_word {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (N : Subgroup P) (h3 : 3 ≤ 2 * Nat.card P) {m : ℕ}
    (hm0 : 0 < m) (hcardN : 2 * Nat.card P = m * Nat.card N) (s : ℕ → P × C2)
    (hs : ∀ j, j < m → s j ∈ S ∨ (s j)⁻¹ ∈ S)
    (hdist : ∀ i j, i < m → j < m →
      (walkProd s i * (walkProd s j)⁻¹).1 ∈ N → (walkProd s i * (walkProd s j)⁻¹).2 = 1 →
        i = j)
    (hclose1 : (walkProd s m).1 ∈ N) (hclose2 : (walkProd s m).2 = 1)
    (hgen : N ≤ Subgroup.closure
      {g | g = (walkProd s m).1 ∨ ∃ i, i < m ∧
        (s i = ((x, zeta) : P × C2) ∨ s i = ((x, zeta) : P × C2)⁻¹) ∧
          (walkProd s i).1 * x * ((walkProd s i).1)⁻¹ ∈ N ∧
          g = (walkProd s i).1 * x * ((walkProd s i).1)⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have := Fintype.ofFinite P
  set A : Subgroup (P × C2) := N.prod ⊥ with hAdef
  have hmemA : ∀ g : P × C2, g ∈ A ↔ g.1 ∈ N ∧ g.2 = 1 := by
    intro g
    rw [hAdef, Subgroup.mem_prod, Subgroup.mem_bot]
  -- cardinalities
  have hcardA : Nat.card A = Nat.card N := by
    rw [Nat.card_congr (Subgroup.prodEquiv N ⊥).toEquiv, Nat.card_prod, Subgroup.card_bot,
      mul_one]
  have hcard : Fintype.card (P × C2) = m * Nat.card A := by
    rw [hcardA, Fintype.card_prod, ← Nat.card_eq_fintype_card,
      show Fintype.card C2 = 2 from rfl, mul_comm, hcardN]
  have h3' : 3 ≤ Fintype.card (P × C2) := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, show Fintype.card C2 = 2 from rfl]
    omega
  have hm2 : 2 ≤ m := by
    by_contra h
    have h1 : m ≤ 1 := by omega
    have hle : Nat.card N ≤ Nat.card P := N.card_le_card_group
    have hpos : 0 < Nat.card P := Nat.card_pos
    have hmul : m * Nat.card N ≤ 1 * Nat.card N := Nat.mul_le_mul_right _ h1
    linarith
  have hAp : IsPGroup p A := by
    intro g
    obtain ⟨k, hk⟩ := hP (g : P × C2).1
    refine ⟨k, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    ext
    · simpa using hk
    · simp [((hmemA _).1 g.2).2]
  -- representatives, crossing steps and label sets
  set a : P × C2 := ((x, zeta) : P × C2) with hadef
  let rung : ℕ → Prop := fun k =>
    (s k = a ∨ s k = a⁻¹) ∧ (walkProd s k).1 * x * ((walkProd s k).1)⁻¹ ∈ N
  let R : ℕ → P × C2 := fun j => walkProd s (j % m)
  let L : ℕ → Set (P × C2) := fun j => if rung (j % m) then {a, a⁻¹} else {s (j % m)}
  have hRper : ∀ j, R (j + m) = R j := by
    intro j
    simp only [R, Nat.add_mod_right]
  have hR0 : R 0 = 1 := by
    simp only [R, Nat.zero_mod, walkProd_zero]
  have hRlt : ∀ j, j < m → R j = walkProd s j := by
    intro j hj
    simp only [R, Nat.mod_eq_of_lt hj]
  have hRdist : ∀ i j, i < m → j < m → R i * (R j)⁻¹ ∈ A → i = j := by
    intro i j hi hj hmem
    rw [hmemA, hRlt i hi, hRlt j hj] at hmem
    exact hdist i j hi hj hmem.1 hmem.2
  have hsL : ∀ j, s (j % m) ∈ L j := by
    intro j
    simp only [L]
    split_ifs with hr
    · rcases hr.1 with h | h
      · rw [h]
        exact Set.mem_insert _ _
      · rw [h]
        exact Set.mem_insert_of_mem _ rfl
    · exact rfl
  -- the base value of every layer
  have hbase : ∀ j, R j * s (j % m) * (R (j + 1))⁻¹ ∈ A := by
    intro j
    have hk := Nat.mod_lt j hm0
    by_cases hlast : j % m + 1 < m
    · have hn1 : (j + 1) % m = j % m + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt hlast]
      simp only [R, hn1, walkProd_succ, mul_inv_cancel]
      exact A.one_mem
    · have hjm : j % m = m - 1 := by omega
      have hn1 : (j + 1) % m = 0 := by
        rw [Nat.add_mod, hjm, Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [R, hn1, walkProd_zero, inv_one, mul_one]
      rw [hjm, ← walkProd_succ, Nat.sub_add_cancel (by omega), hmemA]
      exact ⟨hclose1, hclose2⟩
  -- two crossing labels differ by an element of `A` after conjugation by the representative
  have hrungA : ∀ j, rung (j % m) → ∀ u v : P × C2, (u = a ∨ u = a⁻¹) → (v = a ∨ v = a⁻¹) →
      R j * (u * v⁻¹) * (R j)⁻¹ ∈ A := by
    intro j hr u v hu hv
    set g : P := (R j).1 with hgdef
    have hc : g * x * g⁻¹ ∈ N := hr.2
    have hconj : ∀ w : P, (w = x ∨ w = x⁻¹) → g * w * g⁻¹ ∈ N := by
      intro w hw
      rcases hw with h | h
      · rw [h]
        exact hc
      · have e : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
        rw [h, e]
        exact N.inv_mem hc
    have hu1 : (u.1 = x ∨ u.1 = x⁻¹) ∧ u.2 = zeta := by
      rcases hu with rfl | rfl
      · exact ⟨Or.inl rfl, rfl⟩
      · refine ⟨Or.inr rfl, ?_⟩
        simp [hadef, inv_eq_of_mul_eq_one_right zeta_mul_zeta]
    have hv1 : (v.1 = x ∨ v.1 = x⁻¹) ∧ v.2 = zeta := by
      rcases hv with rfl | rfl
      · exact ⟨Or.inl rfl, rfl⟩
      · refine ⟨Or.inr rfl, ?_⟩
        simp [hadef, inv_eq_of_mul_eq_one_right zeta_mul_zeta]
    rw [hmemA]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.fst_inv]
      have e : g * (u.1 * (v.1)⁻¹) * g⁻¹ = (g * u.1 * g⁻¹) * (g * v.1 * g⁻¹)⁻¹ := by group
      rw [e]
      exact N.mul_mem (hconj _ hu1.1) (N.inv_mem (hconj _ hv1.1))
    · simp only [Prod.snd_mul, Prod.snd_inv, hu1.2, hv1.2, mul_inv_cancel, mul_one]
  have hLA : ∀ j, ∀ t ∈ L j, R j * t * (R (j + 1))⁻¹ ∈ A := by
    intro j t ht
    simp only [L] at ht
    split_ifs at ht with hr
    · have e : R j * t * (R (j + 1))⁻¹ =
          (R j * (t * (s (j % m))⁻¹) * (R j)⁻¹) * (R j * s (j % m) * (R (j + 1))⁻¹) := by
        group
      rw [e]
      refine A.mul_mem (hrungA j hr _ _ ?_ hr.1) (hbase j)
      rcases ht with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact hbase j
  have hLper : ∀ j, L (j + m) = L j := by
    intro j
    simp only [L, Nat.add_mod_right]
  have hLne : ∀ j, (L j).Nonempty := fun j => ⟨_, hsL j⟩
  have hLS : ∀ j, ∀ t ∈ L j, t ∈ S ∨ t⁻¹ ∈ S := by
    intro j t ht
    simp only [L] at ht
    split_ifs at ht
    · rcases ht with rfl | ht
      · exact Or.inl hx
      · rw [Set.mem_singleton_iff] at ht
        rw [ht, inv_inv]
        exact Or.inr hx
    · rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact hs _ (Nat.mod_lt j hm0)
  -- the layered digraph and its reach
  set T := layerSets A R L with hTdef
  have hTper : ∀ j, T (j + m) = T j := by
    intro j
    ext b
    simp only [hTdef, layerSets, Set.mem_ofPred_eq, hLper,
      show j + m + 1 = (j + 1) + m by ring, hRper]
  have hTne : ∀ j, (T j).Nonempty := by
    intro j
    exact ⟨⟨_, hbase j⟩, s (j % m), hsL j, rfl⟩
  set K := reachSubgroup T m hTper hTne with hKdef
  let w : ℕ → A := fun j => ⟨R j * s (j % m) * (R (j + 1))⁻¹, hbase j⟩
  have hw : ∀ j, w j ∈ T j := fun j => ⟨s (j % m), hsL j, rfl⟩
  have hwprod : ∀ i, i ≤ m → ((walkProd w i : A) : P × C2) = walkProd s i * (R i)⁻¹ := by
    intro i hi
    have h := map_walkProd A.subtype w i
    have h2 := walkProd_conj R (fun j => s (j % m)) i
    have h3 : walkProd (fun j => s (j % m)) i = walkProd s i :=
      walkProd_congr (fun j hj => by rw [Nat.mod_eq_of_lt (by omega)])
    calc ((walkProd w i : A) : P × C2) = A.subtype (walkProd w i) := rfl
      _ = walkProd (fun j => A.subtype (w j)) i := h
      _ = walkProd (fun j => R j * s (j % m) * (R (j + 1))⁻¹) i := rfl
      _ = walkProd s i * (R i)⁻¹ := by rw [h2, hR0, one_mul, h3]
  -- the voltage
  have hV : (⟨walkProd s m, (hmemA _).2 ⟨hclose1, hclose2⟩⟩ : A) ∈ K := by
    have h := walkProd_mem_reachSubgroup hTper hTne hw
    have e : walkProd w m = ⟨walkProd s m, (hmemA _).2 ⟨hclose1, hclose2⟩⟩ := by
      apply Subtype.ext
      rw [hwprod m le_rfl]
      simp only [R, Nat.mod_self, walkProd_zero, inv_one, mul_one]
    rwa [e] at h
  -- the crossing steps
  have hrungK : ∀ i, (hi : i < m) → (hr : rung i) →
      (⟨((walkProd s i).1 * x * ((walkProd s i).1)⁻¹, 1),
        (hmemA _).2 ⟨hr.2, rfl⟩⟩ : A) ∈ K := by
    intro i hi hr
    have hri : rung (i % m) := by rwa [Nat.mod_eq_of_lt hi]
    -- the second label of the case layer
    have hu : (s i)⁻¹ ∈ L i := by
      simp only [L, if_pos hri]
      rcases hr.1 with h | h
      · rw [h]
        exact Set.mem_insert_of_mem _ rfl
      · rw [h, inv_inv]
        exact Set.mem_insert _ _
    have hut : R i * (s i)⁻¹ * (R (i + 1))⁻¹ ∈ A := hLA i _ hu
    have hmem := mem_reachSubgroup_of_choice hTper hTne hw hi
      (t := ⟨R i * (s i)⁻¹ * (R (i + 1))⁻¹, hut⟩) ⟨(s i)⁻¹, hu, rfl⟩
    set c : A := ⟨((walkProd s i).1 * x * ((walkProd s i).1)⁻¹, 1),
      (hmemA _).2 ⟨hr.2, rfl⟩⟩ with hcdef
    -- the element of the two choices is `c⁻²` or `c²`
    have hval : ((walkProd w i * ⟨R i * (s i)⁻¹ * (R (i + 1))⁻¹, hut⟩ * (w i)⁻¹ *
        (walkProd w i)⁻¹ : A) : P × C2) = walkProd s i * ((s i)⁻¹ * (s i)⁻¹) *
          (walkProd s i)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hwprod i hi.le, hRlt i hi, w,
        Nat.mod_eq_of_lt hi]
      group
    have hsq : c * c ∈ K := by
      rcases hr.1 with h | h
      · have e : (c * c)⁻¹ = walkProd w i * ⟨R i * (s i)⁻¹ * (R (i + 1))⁻¹, hut⟩ * (w i)⁻¹ *
            (walkProd w i)⁻¹ := by
          apply Subtype.ext
          rw [hval, h]
          simp only [Subgroup.coe_inv, Subgroup.coe_mul, hcdef, hadef]
          ext
          · simp only [Prod.fst_mul, Prod.fst_inv, Prod.inv_mk, Prod.mk_mul_mk]
            group
          · simp only [Prod.snd_mul, Prod.snd_inv, Prod.inv_mk, Prod.mk_mul_mk]
            rw [inv_eq_of_mul_eq_one_right zeta_mul_zeta, zeta_mul_zeta]
            simp
        have h' := K.inv_mem hmem
        rwa [← e, inv_inv] at h'
      · have e : c * c = walkProd w i * ⟨R i * (s i)⁻¹ * (R (i + 1))⁻¹, hut⟩ * (w i)⁻¹ *
            (walkProd w i)⁻¹ := by
          apply Subtype.ext
          rw [hval, h, inv_inv]
          simp only [Subgroup.coe_mul, hcdef, hadef]
          ext
          · simp only [Prod.fst_mul, Prod.fst_inv, Prod.mk_mul_mk]
            group
          · simp only [Prod.snd_mul, Prod.mk_mul_mk]
            rw [zeta_mul_zeta]
            simp
        rw [e]
        exact hmem
    exact mem_of_sq_mem_of_odd K (odd_orderOf_of_isPGroup Fact.out hp2 hAp c) hsq
  -- every element of `A` is reachable
  set K' : Subgroup P := (K.map A.subtype).comap (MonoidHom.inl P C2) with hK'def
  have hMK' : N ≤ K' := by
    refine hgen.trans ((Subgroup.closure_le _).2 ?_)
    intro g hg
    rcases hg with hg | ⟨i, hi, hr1, hr2, hg⟩
    · refine ⟨_, hV, ?_⟩
      rw [hg]
      ext
      · rfl
      · exact hclose2
    · exact ⟨_, hrungK i hi ⟨hr1, hr2⟩, by rw [hg]; rfl⟩
  have hreach : ∀ g, LayerReach T m g := by
    intro g
    have hg := (hmemA _).1 g.2
    obtain ⟨k, hk, hkg⟩ := hMK' hg.1
    have hk' : (k : P × C2) = g := by
      rw [show (k : P × C2) = A.subtype k from rfl, hkg]
      ext
      · rfl
      · exact hg.2.symm
    rw [← Subtype.ext hk']
    exact hk
  obtain ⟨u, hu⟩ := layer_transfer S A hAp hm0 hcard R hRper hR0 hRdist L hLper hLne hLS hLA
    hreach
  exact hasHamiltonianCycle_of_isHamWord hu h3'

end CayleyPGroupTimesTwo
