import CayleyPGroupTimesTwo.PathRungAll

set_option autoImplicit false

/-!
# The crossing word: a coset cycle with any number of crossing edges

`hasHamiltonianCycle_of_path_rung_all` (file `PathRungAll.lean`) runs the coset cycle of
`A = N × 1` along a ladder: forward along a path of `P / N`, one case, back along the same
path, one case. Its reach subgroup contains `x` and one conjugate `g x g⁻¹`, and
`⟨x, g x g⁻¹⟩ ∩ P'` has order `p` of the case `P' ≅ C_p × C_p`. This file
takes an arbitrary closed label word `s 0, …, s (2n - 1)` of `G = P × ℤ₂` whose prefix products run
once through the `2n` cosets of `A` (a Hamiltonian cycle of the coset graph) and reads off its
reach subgroup:

* `mem_reachSubgroup_of_choice` (every layered digraph): for a choice `a j ∈ S j` and a second
  element `t ∈ S i`, `i < m`, the reach subgroup contains
  `(a 0 ⋯ a (i-1)) t (a i)⁻¹ (a 0 ⋯ a (i-1))⁻¹`; with `walkProd_mem_reachSubgroup` (the trip
  product itself) this is the two-choice law at an arbitrary layer;
* `hasHamiltonianCycle_of_rung_word`: with the representatives `R j = s 0 ⋯ s (j - 1)`, the
  layer of a case step `s i = (x, ζ)^(±1)` admits both `(x, ζ)` and `(x, ζ)⁻¹`, so the reach
  subgroup contains the voltage `V = s 0 ⋯ s (2n - 1)` and `(g_i x g_i⁻¹, 1)` for the first
  coordinate `g_i` of the prefix product at every case step `i`. If these generate a subgroup
  containing `N`, `layer_transfer` gives a Hamiltonian cycle of `mulCayley S`.

The ladder of `PathRungAll.lean` is the case of two crossing steps. Uniform in `p`, `P`, `N` and
the word; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- The trip product of a choice of one element per layer lies in the reach subgroup. -/
theorem walkProd_mem_reachSubgroup {A : Type} [Group A] [Finite A] {S : ℕ → Set A} {m : ℕ}
    (hS : ∀ j, S (j + m) = S j) (hne : ∀ j, (S j).Nonempty) {a : ℕ → A}
    (ha : ∀ j, a j ∈ S j) : walkProd a m ∈ reachSubgroup S m hS hne :=
  ⟨1, a, ha, by rw [one_mul]⟩

/-- **Two choices at an arbitrary layer.** In a layered digraph `D(A; m; S)`, a choice
`a j ∈ S j` and a second element `t ∈ S i` (`i < m`) give
`(a 0 ⋯ a (i-1)) t (a i)⁻¹ (a 0 ⋯ a (i-1))⁻¹` in the reach subgroup: the two trips that agree
off the layer `i` differ by this element on the left. -/
theorem mem_reachSubgroup_of_choice {A : Type} [Group A] [Finite A] {S : ℕ → Set A} {m : ℕ}
    (hS : ∀ j, S (j + m) = S j) (hne : ∀ j, (S j).Nonempty) {a : ℕ → A}
    (ha : ∀ j, a j ∈ S j) {i : ℕ} (hi : i < m) {t : A} (ht : t ∈ S i) :
    walkProd a i * t * (a i)⁻¹ * (walkProd a i)⁻¹ ∈ reachSubgroup S m hS hne := by
  classical
  let w : ℕ → A := fun j => if j = i then t else a j
  have hwS : ∀ j, w j ∈ S j := by
    intro j
    by_cases hj : j = i
    · simp only [w, if_pos hj]
      rw [hj]
      exact ht
    · simp only [w, if_neg hj]
      exact ha j
  have hsplit : ∀ u : ℕ → A, walkProd u m =
      walkProd u (i + 1) * walkProd (fun j => u (i + 1 + j)) (m - (i + 1)) := by
    intro u
    have h := walkProd_append u (fun j => u (i + 1 + j)) u (i + 1) (fun j _ => rfl)
      (fun j => rfl) (m - (i + 1))
    rwa [show i + 1 + (m - (i + 1)) = m by omega] at h
  have htail : walkProd (fun j => w (i + 1 + j)) (m - (i + 1)) =
      walkProd (fun j => a (i + 1 + j)) (m - (i + 1)) := by
    refine walkProd_congr (fun j _ => ?_)
    simp only [w]
    rw [if_neg (by omega)]
  have hhead : walkProd w i = walkProd a i := by
    refine walkProd_congr (fun j hj => ?_)
    simp only [w]
    rw [if_neg (by omega)]
  have hwi : w i = t := by simp [w]
  have r1 : walkProd w m ∈ reachSubgroup S m hS hne := walkProd_mem_reachSubgroup hS hne hwS
  have r2 : walkProd a m ∈ reachSubgroup S m hS hne := walkProd_mem_reachSubgroup hS hne ha
  have h := Subgroup.mul_mem _ r1 (Subgroup.inv_mem _ r2)
  have e : walkProd w m * (walkProd a m)⁻¹ =
      walkProd a i * t * (a i)⁻¹ * (walkProd a i)⁻¹ := by
    rw [hsplit w, hsplit a, htail, walkProd_succ, walkProd_succ, hhead, hwi]
    group
  rwa [e] at h

/-- In a subgroup, `c * c ∈ K` with `c` of odd order gives `c ∈ K`. -/
theorem mem_of_sq_mem_of_odd {M : Type} [Group M] (K : Subgroup M) {c : M}
    (hodd : Odd (orderOf c)) (hc : c * c ∈ K) : c ∈ K := by
  obtain ⟨q, hq⟩ := hodd
  have h : (c * c) ^ (q + 1) = c := by
    rw [← pow_two, ← pow_mul, show 2 * (q + 1) = orderOf c + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  have h' := Subgroup.pow_mem _ hc (q + 1)
  rwa [h] at h'

/-- **Case word.** Let `p` be an odd prime, `P` a finite `p`-group, `N ◁ P` with
`|P| = n |N|`, `n ≥ 2`, `x ∈ N` with `(x, ζ) ∈ S`, and `s 0, …, s (2n - 1) ∈ S ∪ S⁻¹` a
closed word of `G = P × ℤ₂` whose prefix products `walkProd s j`, `j < 2n`, lie in pairwise
distinct cosets of `A = N × 1` and whose product `V = walkProd s (2n)` lies in `A`. If the first
coordinate of `V` and the conjugates `g_i x g_i⁻¹`, `g_i = (walkProd s i).1`, over the crossing
steps
`s i = (x, ζ)^(±1)` generate a subgroup containing `N`, then `mulCayley S` has a Hamiltonian
cycle. -/
theorem hasHamiltonianCycle_of_rung_word {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (N : Subgroup P) (hNn : N.Normal) (hxN : x ∈ N)
    {n : ℕ} (hn : 2 ≤ n) (hcardN : Nat.card P = n * Nat.card N) (s : ℕ → P × C2)
    (hs : ∀ j, j < 2 * n → s j ∈ S ∨ (s j)⁻¹ ∈ S)
    (hdist : ∀ i j, i < 2 * n → j < 2 * n →
      (walkProd s i * (walkProd s j)⁻¹).1 ∈ N → (walkProd s i * (walkProd s j)⁻¹).2 = 1 →
        i = j)
    (hclose1 : (walkProd s (2 * n)).1 ∈ N) (hclose2 : (walkProd s (2 * n)).2 = 1)
    (hgen : N ≤ Subgroup.closure
      {g | g = (walkProd s (2 * n)).1 ∨ ∃ i, i < 2 * n ∧
        (s i = ((x, zeta) : P × C2) ∨ s i = ((x, zeta) : P × C2)⁻¹) ∧
          g = (walkProd s i).1 * x * ((walkProd s i).1)⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have := Fintype.ofFinite P
  set A : Subgroup (P × C2) := N.prod ⊥ with hAdef
  have hmemA : ∀ g : P × C2, g ∈ A ↔ g.1 ∈ N ∧ g.2 = 1 := by
    intro g
    rw [hAdef, Subgroup.mem_prod, Subgroup.mem_bot]
  set m := 2 * n with hmdef
  have hm0 : 0 < m := by omega
  -- cardinalities
  have hcardA : Nat.card A = Nat.card N := by
    rw [Nat.card_congr (Subgroup.prodEquiv N ⊥).toEquiv, Nat.card_prod, Subgroup.card_bot,
      mul_one]
  have hcard : Fintype.card (P × C2) = m * Nat.card A := by
    rw [hcardA, Fintype.card_prod, ← Nat.card_eq_fintype_card, hcardN]
    have h2 : Fintype.card C2 = 2 := rfl
    rw [h2, hmdef]
    ring
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    rw [hcard]
    have := Nat.card_pos (α := A)
    nlinarith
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
  let rung : ℕ → Prop := fun k => s k = a ∨ s k = a⁻¹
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
    · rcases hr with h | h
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
  -- two crossing labels differ by an element of `A` after conjugation
  have hrungA : ∀ g : P × C2, ∀ u v : P × C2, (u = a ∨ u = a⁻¹) → (v = a ∨ v = a⁻¹) →
      g * (u * v⁻¹) * g⁻¹ ∈ A := by
    intro g u v hu hv
    have hu1 : u.1 ∈ N ∧ u.2 = zeta := by
      rcases hu with rfl | rfl
      · exact ⟨hxN, rfl⟩
      · refine ⟨N.inv_mem hxN, ?_⟩
        simp [hadef, inv_eq_of_mul_eq_one_right zeta_mul_zeta]
    have hv1 : v.1 ∈ N ∧ v.2 = zeta := by
      rcases hv with rfl | rfl
      · exact ⟨hxN, rfl⟩
      · refine ⟨N.inv_mem hxN, ?_⟩
        simp [hadef, inv_eq_of_mul_eq_one_right zeta_mul_zeta]
    rw [hmemA]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.fst_inv]
      exact hNn.conj_mem _ (N.mul_mem hu1.1 (N.inv_mem hv1.1)) _
    · simp only [Prod.snd_mul, Prod.snd_inv, hu1.2, hv1.2, mul_inv_cancel, mul_one]
  have hLA : ∀ j, ∀ t ∈ L j, R j * t * (R (j + 1))⁻¹ ∈ A := by
    intro j t ht
    simp only [L] at ht
    split_ifs at ht with hr
    · have e : R j * t * (R (j + 1))⁻¹ =
          (R j * (t * (s (j % m))⁻¹) * (R j)⁻¹) * (R j * s (j % m) * (R (j + 1))⁻¹) := by
        group
      rw [e]
      refine A.mul_mem (hrungA _ _ _ ?_ hr) (hbase j)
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
  have hrungK : ∀ i, i < m → rung i →
      (⟨((walkProd s i).1 * x * ((walkProd s i).1)⁻¹, 1),
        (hmemA _).2 ⟨hNn.conj_mem _ hxN _, rfl⟩⟩ : A) ∈ K := by
    intro i hi hr
    have hri : rung (i % m) := by rwa [Nat.mod_eq_of_lt hi]
    -- the second label of the case layer
    have hu : (s i)⁻¹ ∈ L i := by
      simp only [L, if_pos hri]
      rcases hr with h | h
      · rw [h]
        exact Set.mem_insert_of_mem _ rfl
      · rw [h, inv_inv]
        exact Set.mem_insert _ _
    have hut : R i * (s i)⁻¹ * (R (i + 1))⁻¹ ∈ A := hLA i _ hu
    have hmem := mem_reachSubgroup_of_choice hTper hTne hw hi
      (t := ⟨R i * (s i)⁻¹ * (R (i + 1))⁻¹, hut⟩) ⟨(s i)⁻¹, hu, rfl⟩
    set c : A := ⟨((walkProd s i).1 * x * ((walkProd s i).1)⁻¹, 1),
      (hmemA _).2 ⟨hNn.conj_mem _ hxN _, rfl⟩⟩ with hcdef
    -- the element of the two choices is `c⁻²` or `c²`
    have hval : ((walkProd w i * ⟨R i * (s i)⁻¹ * (R (i + 1))⁻¹, hut⟩ * (w i)⁻¹ *
        (walkProd w i)⁻¹ : A) : P × C2) = walkProd s i * ((s i)⁻¹ * (s i)⁻¹) *
          (walkProd s i)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hwprod i hi.le, hRlt i hi, w,
        Nat.mod_eq_of_lt hi]
      group
    have hsq : c * c ∈ K := by
      rcases hr with h | h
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
    rcases hg with hg | ⟨i, hi, hr, hg⟩
    · refine ⟨_, hV, ?_⟩
      rw [hg]
      ext
      · rfl
      · exact hclose2
    · exact ⟨_, hrungK i hi hr, by rw [hg]; rfl⟩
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
  exact hasHamiltonianCycle_of_isHamWord hu h3

end CayleyPGroupTimesTwo
