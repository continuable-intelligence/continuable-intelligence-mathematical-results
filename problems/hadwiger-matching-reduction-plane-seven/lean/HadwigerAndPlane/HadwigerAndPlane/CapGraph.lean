import HadwigerAndPlane.Holes
import HadwigerAndPlane.TouchingMatchingLaw

set_option autoImplicit false

/-!
# Caps over `ZMod 2`: the class of caps of the decisive inequality and its laws

For a ZMod 2-module `V` and `S : Finset V`, `capGraph S` is the complement of the Cayley graph
`Cay(V, S)`: distinct `x, y` are adjacent iff `x + y ∉ S`. A cap is a set with no sum of two of its
elements inside it.

* `indepNum_capGraph_le_two`: for a cap, `α(capGraph S) ≤ 2` (an independent triple
  `x, y, z` gives `(x + y) + (y + z) = x + z` inside `S`).
* `card_le_cm_of_coset` (coset law): an outer `d` (`d ∉ S`), an additive subgroup `U∌ d` and
  `U ∩ S ∩ (S + d) = ∅` give `|U| ≤ cm` (the pairs `{x, x + d}`, `x ∈ U`, pairwise touch).
* `card_le_two_mul_cm_of_avoid`: a subgroup `U` avoiding `S` with `0 ≠ d ∈ U` gives
  `|U| ≤ 2 cm` (the pairs `{x, x + d}` inside the clique `U`).
* `card_le_eight_mul_cm_add_two_of_outer`: an outer `d ≠ 0` with `|S ∩ (S + d)| ≤ 7` gives
  `|V| ≤ 8 cm + 2` (the `d`-pairs are a perfect matching; `TouchingMatchingLaw.lean`).
* `card_le_four_mul_cm_of_affine`: `S ⊆ {φ = 1}` for a linear `φ` gives `|V| ≤ 4 cm`.
* `exists_linear_of_isotropic` (quadric law): `S ⊆ {Q = 1}` with the polar form `B` of `Q`
  vanishing on `S × S` lies in `{φ = 1}` for a linear `φ` (`B = 0` on `span S`, so `Q` is
  additive there, and the functional extends from `span S`).
* `card_le_four_mul_cm_of_quadric`: if `{Q = 1}` is a cap, then `|V| ≤ 4 cm`.
-/

namespace HadwigerAndPlane

open Finset

section Cap

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- In a ZMod 2-module every element is its own negative. -/
theorem add_self_zmod_two (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_smul]

/-- An element of `ZMod 2` is `0` or satisfies `a + 1 = 0`. -/
theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a + 1 = 0 := by
  have h2 : a ^ 2 = a := ZMod.pow_card a
  have h22 : a + a = 0 := CharTwo.add_self_eq_zero a
  have h : a * (a + 1) = 0 := by
    calc a * (a + 1) = a ^ 2 + a := by ring
      _ = 0 := by rw [h2, h22]
  exact mul_eq_zero.1 h

/-- The complement of the Cayley graph of `S`: distinct `x, y` are adjacent iff `x + y ∉ S`. -/
def capGraph (S : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x + y ∉ S
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Module (ZMod 2) V] in
theorem capGraph_adj {S : Finset V} {x y : V} : (capGraph S).Adj x y ↔ x ≠ y ∧ x + y ∉ S :=
  Iff.rfl

/-- For a cap `S`, the graph `capGraph S` has independence number at most two. -/
theorem indepNum_capGraph_le_two [Finite V] {S : Finset V}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) : (capGraph S).indepNum ≤ 2 := by
  classical
  rw [indepNum_le_two_iff_cliqueFree_compl]
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  have key : ∀ {x y : V}, (capGraph S)ᶜ.Adj x y → x + y ∈ S := fun {x y} h => by
    rw [SimpleGraph.compl_adj] at h
    by_contra hxy
    exact h.2 ⟨h.1, hxy⟩
  have hsum : (a + b) + (b + c) = a + c := by
    calc (a + b) + (b + c) = a + (b + b) + c := by abel
      _ = a + c := by rw [add_self_zmod_two, add_zero]
  exact hS _ (key hab) _ (key hbc) (by rw [hsum]; exact key hac)

/-- The pair `{x, x + d}` is the same set from each of its points. -/
theorem pair_eq_of_mem {d x z : V} [DecidableEq V] (hz : z ∈ ({x, x + d} : Finset V)) :
    ({z, z + d} : Finset V) = {x, x + d} := by
  rcases mem_insert.1 hz with rfl | hz
  · rfl
  · rw [mem_singleton] at hz
    subst hz
    rw [add_assoc, add_self_zmod_two, add_zero, pair_comm]

omit [Module (ZMod 2) V] in
/-- `x ≠ x + d` for `d ≠ 0`. -/
theorem ne_add_of_ne_zero {d : V} (hd0 : d ≠ 0) (x : V) : x ≠ x + d := fun h =>
  hd0 (by simpa using congrArg (fun z => z - x) h.symm)

/-- `x + (x + d) = d`. -/
theorem add_add_self_left (x d : V) : x + (x + d) = d := by
  rw [← add_assoc, add_self_zmod_two, zero_add]

/-- Coset law: for `d ∉ S`, an additive subgroup `U` (given as a finset with `0` and closed
under `+`) with `d ∉ U` and no `u ∈ U` in `S ∩ (S + d)`, the pairs `{x, x + d}` (`x ∈ U`)
form a touching matching of `capGraph S`: `|U| ≤ cm`. -/
theorem card_le_cm_of_coset [Finite V] {S U : Finset V} {d : V}
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) (hdS : d ∉ S) (hdU : d ∉ U)
    (hT : ∀ u ∈ U, ¬ (u ∈ S ∧ u + d ∈ S)) :
    U.card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  have hd0 : d ≠ 0 := fun h => hdU (h ▸ hU0)
  have hne : ∀ x ∈ U, ∀ y ∈ U, x + y ≠ d := fun x hx y hy h => hdU (h ▸ hUadd x hx y hy)
  refine card_le_connectedMatchingNumber_of_family U (fun x => ({x, x + d} : Finset V))
    (fun x _ => card_pair (ne_add_of_ne_zero hd0 x)) (fun x _ => ?_) (fun x hx y hy hxy => ?_)
    (fun x hx y hy hxy => ?_)
  · rw [coe_pair]
    exact SimpleGraph.isClique_pair.2 fun h => ⟨h, by rw [add_add_self_left]; exact hdS⟩
  · refine disjoint_left.2 fun z hzx hzy => ?_
    have hxy' : ({x, x + d} : Finset V) = {y, y + d} :=
      (pair_eq_of_mem hzx).symm.trans (pair_eq_of_mem hzy)
    have hy' : y ∈ ({x, x + d} : Finset V) := hxy' ▸ mem_insert_self y {y + d}
    rcases mem_insert.1 hy' with h | h
    · exact hxy h.symm
    · rw [mem_singleton] at h
      exact hne x hx y hy (by rw [h, add_add_self_left])
  · rcases not_and_or.1 (hT (x + y) (hUadd x hx y hy)) with h | h
    · exact ⟨x, mem_insert_self _ _, y, mem_insert_self _ _, hxy, h⟩
    · refine ⟨x, mem_insert_self _ _, y + d, mem_insert_of_mem (mem_singleton_self _), ?_, ?_⟩
      · intro hx'
        exact hne x hx y hy (by rw [hx', add_right_comm, add_self_zmod_two, zero_add])
      · rw [← add_assoc]
        exact h

/-- A subgroup `U` avoiding `S` and containing some `d ≠ 0` gives `|U| ≤ 2 cm`. -/
theorem card_le_two_mul_cm_of_avoid [Finite V] {S U : Finset V} {d : V}
    (hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) (hUS : ∀ u ∈ U, u ∉ S) (hdU : d ∈ U) (hd0 : d ≠ 0) :
    U.card ≤ 2 * connectedMatchingNumber (capGraph S) := by
  classical
  obtain ⟨M, hMdef⟩ : ∃ M : Finset (Finset V), M = U.image fun x => ({x, x + d} : Finset V) :=
    ⟨_, rfl⟩
  have hmem : ∀ e ∈ M, ∃ x ∈ U, e = {x, x + d} := fun e he => by
    rw [hMdef] at he
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    exact ⟨x, hx, rfl⟩
  have hM : IsTouchingMatching (capGraph S) M := by
    refine ⟨fun e he => ?_, fun e he f hf hef => ?_, fun e he f hf hef => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hmem e he
      refine ⟨card_pair (ne_add_of_ne_zero hd0 x), ?_⟩
      rw [coe_pair]
      exact SimpleGraph.isClique_pair.2 fun h => ⟨h, by
        rw [add_add_self_left]; exact hUS d hdU⟩
    · obtain ⟨x, hx, rfl⟩ := hmem e he
      obtain ⟨y, hy, rfl⟩ := hmem f hf
      exact disjoint_left.2 fun z hzx hzy =>
        hef ((pair_eq_of_mem hzx).symm.trans (pair_eq_of_mem hzy))
    · obtain ⟨x, hx, rfl⟩ := hmem e he
      obtain ⟨y, hy, rfl⟩ := hmem f hf
      refine ⟨x, mem_insert_self _ _, y, mem_insert_self _ _, fun h => hef (by rw [h]), ?_⟩
      exact hUS _ (hUadd x hx y hy)
  have hcm := card_le_connectedMatchingNumber hM
  have hsub : U ⊆ M.biUnion id := fun x hx =>
    mem_biUnion.2 ⟨_, hMdef ▸ mem_image_of_mem _ hx, mem_insert_self _ _⟩
  have htwo : ∀ e ∈ M, (id e).card = 2 := fun e he => by
    obtain ⟨x, -, rfl⟩ := hmem e he
    exact card_pair (ne_add_of_ne_zero hd0 x)
  have h1 := card_le_card hsub
  have h2 : (M.biUnion id).card ≤ ∑ e ∈ M, (id e).card := card_biUnion_le
  rw [sum_congr rfl htwo, sum_const, smul_eq_mul] at h2
  omega

/-- An outer `d ≠ 0` (`d ∉ S`) with at most `7` elements of `S ∩ (S + d)` gives
`|V| ≤ 8 cm + 2`: the pairs `{x, x + d}` form a perfect matching whose members have
`|S ∩ (S + d)|` common non-neighbours each. -/
theorem card_le_eight_mul_cm_add_two_of_outer [Fintype V] [DecidableEq V] {S : Finset V} {d : V}
    (hd0 : d ≠ 0) (hdS : d ∉ S) (h7 : (S.filter fun s => s + d ∈ S).card ≤ 7) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) + 2 := by
  classical
  have hxd := ne_add_of_ne_zero hd0
  obtain ⟨M, hMdef⟩ : ∃ M : Finset (Finset V),
      M = (univ : Finset V).image fun x => ({x, x + d} : Finset V) := ⟨_, rfl⟩
  have hmem : ∀ e ∈ M, ∃ x, e = {x, x + d} := fun e he => by
    rw [hMdef] at he
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    exact ⟨x, rfl⟩
  have hM1 : ∀ e ∈ M, e.card = 2 ∧ (capGraph S).IsClique (e : Set V) := fun e he => by
    obtain ⟨x, rfl⟩ := hmem e he
    refine ⟨card_pair (hxd x), ?_⟩
    rw [coe_pair]
    exact SimpleGraph.isClique_pair.2 fun h => ⟨h, by rw [add_add_self_left]; exact hdS⟩
  have hM2 : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f := fun e he f hf hef => by
    obtain ⟨x, rfl⟩ := hmem e he
    obtain ⟨y, rfl⟩ := hmem f hf
    exact disjoint_left.2 fun z hzx hzy =>
      hef ((pair_eq_of_mem hzx).symm.trans (pair_eq_of_mem hzy))
  have hcov : Fintype.card V ≤ 2 * M.card + 2 := by
    have hsub : (univ : Finset V) ⊆ M.biUnion id := fun x _ =>
      mem_biUnion.2 ⟨_, hMdef ▸ mem_image_of_mem _ (mem_univ x), mem_insert_self _ _⟩
    have htwo : ∀ e ∈ M, (id e).card = 2 := fun e he => (hM1 e he).1
    have h1 := card_le_card hsub
    have h2 : (M.biUnion id).card ≤ ∑ e ∈ M, (id e).card := card_biUnion_le
    rw [sum_congr rfl htwo, sum_const, smul_eq_mul] at h2
    rw [card_univ] at h1
    omega
  refine card_le_eight_mul_cm_add_two_of_matching hM1 hM2 hcov fun a b hab => ?_
  obtain ⟨x, hx⟩ := hmem _ hab
  have hab' : a ≠ b := by
    intro h
    have h2 := (hM1 _ hab).1
    rw [h, pair_eq_singleton, card_singleton] at h2
    omega
  have hb : b = a + d := by
    have ha : a ∈ ({x, x + d} : Finset V) := by rw [← hx]; exact mem_insert_self a {b}
    have hb' : b ∈ ({x, x + d} : Finset V) := by
      rw [← hx]; exact mem_insert_of_mem (mem_singleton_self b)
    rcases mem_insert.1 ha with ha | ha <;> rcases mem_insert.1 hb' with hb | hb
    · exact absurd (ha.trans hb.symm) hab'
    · rw [mem_singleton.1 hb, ha]
    · rw [hb, mem_singleton.1 ha, add_assoc, add_self_zmod_two, add_zero]
    · exact absurd ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm) hab'
  subst hb
  refine le_trans (card_le_card (t := (S.filter fun s => s + d ∈ S).image (fun s => a + s))
    ?_) (card_image_le.trans h7)
  intro v hv
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
  simp only [capGraph_adj, not_and_or, not_not] at h1 h2
  have hav : a ≠ v := by
    intro hav
    rw [← hav] at h2
    rcases h2 with h | h
    · exact hxd a h.symm
    · rw [add_right_comm, add_self_zmod_two, zero_add] at h
      exact hdS h
  have hbv : a + d ≠ v := by
    intro hbv
    rw [← hbv] at h1
    rcases h1 with h | h
    · exact hxd a h
    · rw [add_add_self_left] at h
      exact hdS h
  have hs1 : a + v ∈ S := h1.resolve_left hav
  have hs2 : a + d + v ∈ S := h2.resolve_left hbv
  refine mem_image.2 ⟨a + v, mem_filter.2 ⟨hs1, ?_⟩, ?_⟩
  · rw [add_right_comm]
    exact hs2
  · rw [← add_assoc, add_self_zmod_two, zero_add]

/-- A cap inside an affine hyperplane complement `{φ = 1}` (with `4 ≤ |V|` and `S` nonempty)
gives `|V| ≤ 4 cm`: `ker φ` is a subgroup of order at least `|V|/2` avoiding `S`. -/
theorem card_le_four_mul_cm_of_affine [Fintype V] {S : Finset V}
    (φ : V →ₗ[ZMod 2] ZMod 2) (hφ : ∀ s ∈ S, φ s = 1) (hSne : S.Nonempty)
    (h4 : 4 ≤ Fintype.card V) :
    Fintype.card V ≤ 4 * connectedMatchingNumber (capGraph S) := by
  classical
  obtain ⟨v, hv⟩ := hSne
  have hv1 := hφ v hv
  obtain ⟨U, hUdef⟩ : ∃ U : Finset V, U = (univ : Finset V).filter fun x => φ x = 0 :=
    ⟨_, rfl⟩
  have hmemU : ∀ x, x ∈ U ↔ φ x = 0 := fun x => by
    rw [hUdef, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ x, h⟩⟩
  have hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U := fun x hx y hy => by
    rw [hmemU] at hx hy ⊢
    rw [map_add, hx, hy, add_zero]
  have hUS : ∀ u ∈ U, u ∉ S := fun u hu huS => by
    rw [hmemU, hφ u huS] at hu
    exact one_ne_zero hu
  have hcov : Fintype.card V ≤ 2 * U.card := by
    have hsub : (univ : Finset V) ⊆ U ∪ U.image (fun x => x + v) := by
      intro x _
      rcases zmod_two_cases (φ x) with h | h
      · exact mem_union_left _ ((hmemU x).2 h)
      · refine mem_union_right _ (mem_image.2 ⟨x + v, (hmemU _).2 ?_, ?_⟩)
        · rw [map_add, hv1]
          exact h
        · rw [add_assoc, add_self_zmod_two, add_zero]
    have h1 := card_le_card hsub
    have h2 := card_union_le U (U.image fun x => x + v)
    have h3 : (U.image fun x => x + v).card ≤ U.card := card_image_le
    rw [card_univ] at h1
    omega
  have hU2 : 2 ≤ U.card := by omega
  obtain ⟨d, hdU, hd0⟩ : ∃ d ∈ U, d ≠ 0 := by
    by_contra h
    push Not at h
    have hsub : U ⊆ {0} := fun x hx => mem_singleton.2 (h x hx)
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have := card_le_two_mul_cm_of_avoid hUadd hUS hdU hd0
  omega

/-- Quadric law: a subset `S` of `{Q = 1}` on which the polar form `B` of `Q` vanishes lies in an
affine hyperplane complement `{φ = 1}`. -/
theorem exists_linear_of_isotropic {S : Finset V} (Q : V → ZMod 2)
    (B : LinearMap.BilinForm (ZMod 2) V) (hQ : ∀ x y, Q (x + y) = Q x + Q y + B x y)
    (hQ1 : ∀ s ∈ S, Q s = 1) (hB : ∀ x ∈ S, ∀ y ∈ S, B x y = 0) :
    ∃ φ : V →ₗ[ZMod 2] ZMod 2, ∀ s ∈ S, φ s = 1 := by
  have hB1 : ∀ x ∈ S, ∀ y ∈ Submodule.span (ZMod 2) (S : Set V), B x y = 0 :=
    fun x hx y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy => exact hB x hx y hy
      | zero => exact map_zero _
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul a y _ hy => rw [map_smul, hy, smul_zero]
  have hBW : ∀ x ∈ Submodule.span (ZMod 2) (S : Set V),
      ∀ y ∈ Submodule.span (ZMod 2) (S : Set V), B x y = 0 := fun x hx y hy => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hB1 x hx y hy
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, LinearMap.add_apply, hx, hz, add_zero]
    | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have hQ0 : Q 0 = 0 := by
    have h := hQ 0 0
    rw [add_zero, map_zero B, LinearMap.zero_apply, add_zero,
      CharTwo.add_self_eq_zero] at h
    exact h
  let f : Submodule.span (ZMod 2) (S : Set V) →+ ZMod 2 :=
    { toFun := fun w => Q w
      map_zero' := hQ0
      map_add' := fun w z => by
        change Q ((w : V) + (z : V)) = Q w + Q z
        rw [hQ, hBW w w.2 z z.2, add_zero] }
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (f.toZModLinearMap 2)
  refine ⟨φ, fun s hs => ?_⟩
  have h := LinearMap.congr_fun hφ ⟨s, Submodule.subset_span hs⟩
  exact h.trans (hQ1 s hs)

/-- If `{Q = 1}` is a nonempty cap (`Q` quadratic with polar form `B`) and `4 ≤ |V|`, then
`|V| ≤ 4 cm(capGraph {Q = 1})`: no quadric is a cap with `8 cm + 4 < |V|`. -/
theorem card_le_four_mul_cm_of_quadric [Fintype V] (Q : V → ZMod 2)
    (B : LinearMap.BilinForm (ZMod 2) V) (hQ : ∀ x y, Q (x + y) = Q x + Q y + B x y)
    (hcap : ∀ x y, Q x = 1 → Q y = 1 → Q (x + y) ≠ 1) (hne : ∃ s, Q s = 1)
    (h4 : 4 ≤ Fintype.card V) :
    Fintype.card V ≤ 4 * connectedMatchingNumber
      (capGraph ((univ : Finset V).filter fun v => Q v = 1)) := by
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Finset V, S = (univ : Finset V).filter fun v => Q v = 1 :=
    ⟨_, rfl⟩
  rw [← hSdef]
  have hmemS : ∀ x, x ∈ S ↔ Q x = 1 := fun x => by
    rw [hSdef, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ x, h⟩⟩
  have hQ1 : ∀ s ∈ S, Q s = 1 := fun s hs => (hmemS s).1 hs
  have c2 : (2 : ZMod 2) = 0 := rfl
  have hB : ∀ x ∈ S, ∀ y ∈ S, B x y = 0 := fun x hx y hy => by
    have hx1 := hQ1 x hx
    have hy1 := hQ1 y hy
    have hq : Q (x + y) = 0 := by
      rcases zmod_two_cases (Q (x + y)) with h | h
      · exact h
      · exact absurd (by linear_combination h - c2) (hcap x y hx1 hy1)
    linear_combination -(hQ x y) + hq - hx1 - hy1 - c2
  obtain ⟨φ, hφ⟩ := exists_linear_of_isotropic Q B hQ hQ1 hB
  obtain ⟨s, hs⟩ := hne
  exact card_le_four_mul_cm_of_affine φ hφ ⟨s, (hmemS s).2 hs⟩ h4

end Cap

end HadwigerAndPlane
