import HadwigerAndPlane.CapZeroFibration
import HadwigerAndPlane.CapThresholdQuadricFree

set_option autoImplicit false

/-!
# Triples on subgroups of index at least sixteen

The triple on a submodule `N` of a ZMod 2-module: `a, b, c ∈ S` outside `N` with
`a + b + c ∈ N`.

* `two_mul_card_le_card_of_cap_le`: a cap inside `N` has at most `|N| / 2` points.
* `exists_add_add_add_mem_of_representations` (representation law): a point `z ∈ S ∩ N` with `k`
  pairwise disjoint representations `z = x + y + w` by points of `S \ {z}` forces the triple
  when `|N| < 2 (k + 1)`.
* `exists_add_add_add_eq_of_aperiodic`: a complete cap with no nonzero period has every nonzero
  vector in `3 S`.
* `sevenCap` `= {x ∈ (ZMod 2)⁷ | wt x ≥ 5}` in the model of `K₈`: the edge `{s, t}` is
  `1 + e_s + e_t` (`e_7 = 0`), every point is `1` or an edge
  (`eq_one_or_edgeVec_of_mem_sevenCap`), an edge has the four paths `s, o_i, o_(i+1), t` and `1`
  has the four triangles `{i, i + 1, i + 3}` (mod 7) as disjoint representations.
* `exists_add_add_add_mem_sevenCap`, `exists_cap_triple_index_sixteen`: every submodule `N ≠ 0`
  of index at least `16` carries the triple on the complete aperiodic cap `sevenCap`.

`decide` is used only on the one fixed object, the model of `K₈` for `sevenCap`
(labels in `Fin 8`, `Fin 4`, `Fin 3`).
-/

namespace HadwigerAndPlane

open Finset

section Representations

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- A cap inside a submodule `N` of a finite space holds at most half of `N`. -/
theorem two_mul_card_le_card_of_cap_le [Finite V] {Z : Finset V}
    (hcap : ∀ x ∈ Z, ∀ y ∈ Z, x + y ∉ Z) (N : Submodule (ZMod 2) V) (hZN : ∀ x ∈ Z, x ∈ N) :
    2 * Z.card ≤ Nat.card N := by
  classical
  have := Fintype.ofFinite V
  set U := (univ : Finset V).filter fun x => x ∈ N with hU
  have hUc : U.card = Nat.card N := by
    rw [hU, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases Z.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  have hdisj : Disjoint Z (Z.image (· + s)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    exact hcap y hy s hs hx
  have hcard : (Z.image (· + s)).card = Z.card :=
    card_image_of_injective _ (add_left_injective s)
  have hsub : Z ∪ Z.image (· + s) ⊆ U := by
    intro x hx
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hx with hx | hx
    · exact hZN x hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact N.add_mem (hZN y hy) (hZN s hs)
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hcard, hUc] at h
  omega

/-- Representation law: a point `z` of a cap `S` in a submodule `N` with `k` pairwise disjoint
representations `z = r i 0 + r i 1 + r i 2` by points of `S` other than `z` gives the triple on
`N` when `|N| < 2 (k + 1)`: otherwise every representation meets `N`, and `S ∩ N`, a cap of
`N`, has `k + 1` points. -/
theorem exists_add_add_add_mem_of_representations [Finite V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (N : Submodule (ZMod 2) V) {z : V} (hzS : z ∈ S)
    (hzN : z ∈ N) {k : ℕ} (r : Fin k → Fin 3 → V) (hrS : ∀ i p, r i p ∈ S)
    (hrz : ∀ i p, r i p ≠ z) (hsum : ∀ i, r i 0 + r i 1 + r i 2 = z)
    (hinj : ∀ i i' p p', r i p = r i' p' → i = i') (hk : Nat.card N < 2 * (k + 1)) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ∉ N ∧ b ∉ N ∧ c ∉ N ∧ a + b + c ∈ N := by
  classical
  by_contra hno
  have hmeet : ∀ i, ∃ p, r i p ∈ N := by
    intro i
    by_contra h
    push Not at h
    refine hno ⟨r i 0, hrS i 0, r i 1, hrS i 1, r i 2, hrS i 2, h 0, h 1, h 2, ?_⟩
    rw [hsum i]
    exact hzN
  choose p hp using hmeet
  set Z := S.filter fun x => x ∈ N with hZ
  have hZcap : ∀ x ∈ Z, ∀ y ∈ Z, x + y ∉ Z := fun x hx y hy hxy =>
    hcap x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 (mem_filter.1 hxy).1
  have h2 := two_mul_card_le_card_of_cap_le hZcap N fun x hx => (mem_filter.1 hx).2
  have hsub : insert z ((univ : Finset (Fin k)).image fun i => r i (p i)) ⊆ Z := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_filter.2 ⟨hzS, hzN⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact mem_filter.2 ⟨hrS i (p i), hp i⟩
  have hznot : z ∉ (univ : Finset (Fin k)).image fun i => r i (p i) := by
    intro hz
    obtain ⟨i, -, hi⟩ := mem_image.1 hz
    exact hrz i (p i) hi
  have hinj' : Function.Injective fun i => r i (p i) := fun i i' h => hinj i i' (p i) (p i') h
  have hc := card_le_card hsub
  rw [card_insert_of_notMem hznot, card_image_of_injective _ hinj', card_univ,
    Fintype.card_fin] at hc
  omega

/-- In a complete cap with no nonzero period every nonzero vector is a sum of three points. -/
theorem exists_add_add_add_eq_of_aperiodic {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x)
    (hap : ∀ f : V, (∀ s ∈ S, s + f ∈ S) → f = 0) :
    ∀ f : V, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f := by
  intro f hf
  by_contra h
  push Not at h
  exact hf (hap f ((add_add_ne_iff_add_mem hcap hcomp f).1 h))

end Representations

section SevenCap

/-- The vertex vector of `K₈`: the unit vector `e_i` for `i < 7` and `0` for the last vertex. -/
def vertexVec (i : Fin 8) : Fin 7 → ZMod 2 := fun j => if (j : ℕ) = (i : ℕ) then 1 else 0

/-- The edge vector `1 + e_s + e_t` of `K₈`. -/
def edgeVec (s t : Fin 8) : Fin 7 → ZMod 2 := 1 + vertexVec s + vertexVec t

/-- The cap `{x ∈ (ZMod 2)⁷ | wt x ≥ 5}`. -/
def sevenCap : Finset (Fin 7 → ZMod 2) :=
  univ.filter fun x => 5 ≤ (univ.filter fun i => x i ≠ 0).card

theorem mem_sevenCap (x : Fin 7 → ZMod 2) :
    x ∈ sevenCap ↔ 5 ≤ (univ.filter fun i => x i ≠ 0).card := by
  rw [sevenCap, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem sevenCap_cap : ∀ x ∈ sevenCap, ∀ y ∈ sevenCap, x + y ∉ sevenCap :=
  cap_of_threshold (by norm_num) mem_sevenCap

theorem sevenCap_complete :
    ∀ x : Fin 7 → ZMod 2, x ≠ 0 → x ∈ sevenCap ∨ ∃ a ∈ sevenCap, ∃ b ∈ sevenCap, a + b = x :=
  complete_of_threshold (by norm_num) mem_sevenCap

theorem sevenCap_aperiodic :
    ∀ f : Fin 7 → ZMod 2, (∀ s ∈ sevenCap, s + f ∈ sevenCap) → f = 0 :=
  aperiodic_of_threshold (by norm_num) (by norm_num) mem_sevenCap

/-- The `k`-th vertex after `s` in the cyclic order of `Z/8` with `t` skipped. -/
def skipVertex (s t : Fin 8) (k : ℕ) : Fin 8 :=
  ⟨((s : ℕ) + if k + 1 < ((t : ℕ) + 8 - s) % 8 then k + 1 else k + 2) % 8,
    Nat.mod_lt _ (by norm_num)⟩

/-- The path `s, o_i, o_(i+1), t` of `K₈` as three edge vectors. -/
def pathRep (s t : Fin 8) (i : Fin 4) : Fin 3 → Fin 7 → ZMod 2 :=
  ![edgeVec s (skipVertex s t i), edgeVec (skipVertex s t i) (skipVertex s t ((i : ℕ) + 1)),
    edgeVec (skipVertex s t ((i : ℕ) + 1)) t]

/-- The vertex `i + d` (mod 7) of `K₈`. -/
def fanoVertex (i : Fin 4) (d : ℕ) : Fin 8 :=
  ⟨((i : ℕ) + d) % 7, (Nat.mod_lt _ (by norm_num)).trans (by norm_num)⟩

/-- The triangle `{i, i + 1, i + 3}` (mod 7) of `K₈` as three edge vectors. -/
def fanoRep (i : Fin 4) : Fin 3 → Fin 7 → ZMod 2 :=
  ![edgeVec (fanoVertex i 0) (fanoVertex i 1), edgeVec (fanoVertex i 1) (fanoVertex i 3),
    edgeVec (fanoVertex i 3) (fanoVertex i 0)]

/-- A walk of three edges sums to the edge of its ends. -/
theorem edgeVec_add_add (a b c d : Fin 8) :
    edgeVec a b + edgeVec b c + edgeVec c d = edgeVec a d := by
  unfold edgeVec
  have e : 1 + vertexVec a + vertexVec b + (1 + vertexVec b + vertexVec c) +
      (1 + vertexVec c + vertexVec d) = 1 + vertexVec a + vertexVec d + (1 + 1) +
        (vertexVec b + vertexVec b) + (vertexVec c + vertexVec c) := by abel
  rw [e, add_self_zmod_two, add_self_zmod_two, add_self_zmod_two, add_zero, add_zero, add_zero]

theorem edgeVec_self (a : Fin 8) : edgeVec a a = 1 := by
  unfold edgeVec
  rw [add_assoc, add_self_zmod_two, add_zero]

theorem pathRep_sum (s t : Fin 8) (i : Fin 4) :
    pathRep s t i 0 + pathRep s t i 1 + pathRep s t i 2 = edgeVec s t :=
  edgeVec_add_add s (skipVertex s t i) (skipVertex s t ((i : ℕ) + 1)) t

theorem fanoRep_sum (i : Fin 4) : fanoRep i 0 + fanoRep i 1 + fanoRep i 2 = 1 := by
  have h := edgeVec_add_add (fanoVertex i 0) (fanoVertex i 1) (fanoVertex i 3) (fanoVertex i 0)
  rw [edgeVec_self] at h
  exact h

/-- The path edges have weight at least five (`decide` on the fixed model of `K₈`). -/
theorem weight_pathRep : ∀ s t : Fin 8, s ≠ t → ∀ i : Fin 4, ∀ p : Fin 3,
    5 ≤ (univ.filter fun j => pathRep s t i p j ≠ 0).card := by
  decide

/-- The path edges differ from the edge `{s, t}` (`decide` on the fixed model of `K₈`). -/
theorem pathRep_ne : ∀ s t : Fin 8, s ≠ t → ∀ i : Fin 4, ∀ p : Fin 3,
    pathRep s t i p ≠ edgeVec s t := by
  decide

/-- The four paths are pairwise disjoint (`decide` on the fixed model of `K₈`). -/
theorem pathRep_inj : ∀ s t : Fin 8, s ≠ t → ∀ i i' : Fin 4, ∀ p p' : Fin 3,
    pathRep s t i p = pathRep s t i' p' → i = i' := by
  decide

/-- The triangle edges have weight at least five (`decide` on the fixed model of `K₈`). -/
theorem weight_fanoRep : ∀ i : Fin 4, ∀ p : Fin 3,
    5 ≤ (univ.filter fun j => fanoRep i p j ≠ 0).card := by
  decide

/-- The triangle edges differ from `1` (`decide` on the fixed model of `K₈`). -/
theorem fanoRep_ne : ∀ i : Fin 4, ∀ p : Fin 3, fanoRep i p ≠ 1 := by
  decide

/-- The four triangles are pairwise disjoint (`decide` on the fixed model of `K₈`). -/
theorem fanoRep_inj : ∀ i i' : Fin 4, ∀ p p' : Fin 3, fanoRep i p = fanoRep i' p' → i = i' := by
  decide

theorem vertexVec_castSucc (i : Fin 7) : vertexVec (Fin.castSucc i) = Pi.single i 1 := by
  funext j
  simp only [vertexVec, Pi.single_apply, Fin.val_castSucc, Fin.val_inj]

theorem vertexVec_last : vertexVec (Fin.last 7) = 0 := by
  funext j
  simp only [vertexVec, Fin.val_last, Pi.zero_apply]
  exact if_neg (Nat.ne_of_lt j.isLt)

/-- Every point of `sevenCap` is `1` or an edge vector: `1 + z` has weight at most two. -/
theorem eq_one_or_edgeVec_of_mem_sevenCap {z : Fin 7 → ZMod 2} (hz : z ∈ sevenCap) :
    z = 1 ∨ ∃ s t : Fin 8, s ≠ t ∧ z = edgeVec s t := by
  have hw := (mem_sevenCap z).1 hz
  have h1 := weight_one_add z
  have hle := weight_le z
  set A := univ.filter fun i => (1 + z) i ≠ 0 with hA
  have hA2 : A.card ≤ 2 := by omega
  have hz' : z = 1 + ∑ i ∈ A, Pi.single i (1 : ZMod 2) := by
    rw [hA, sum_single_support, ← add_assoc, add_self_zmod_two, zero_add]
  rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega) with h0 | h1' | h2
  · left
    rw [card_eq_zero.1 h0, sum_empty, add_zero] at hz'
    exact hz'
  · obtain ⟨i, hi⟩ := card_eq_one.1 h1'
    rw [hi, sum_singleton] at hz'
    refine Or.inr ⟨Fin.castSucc i, Fin.last 7, (Fin.castSucc_lt_last i).ne, ?_⟩
    rw [hz', edgeVec, vertexVec_castSucc, vertexVec_last, add_zero]
  · obtain ⟨i, j, hij, hij'⟩ := card_eq_two.1 h2
    rw [hij', sum_pair hij] at hz'
    refine Or.inr ⟨Fin.castSucc i, Fin.castSucc j, fun h => hij (Fin.castSucc_injective _ h), ?_⟩
    rw [hz', edgeVec, vertexVec_castSucc, vertexVec_castSucc, add_assoc]

/-- Every point of `sevenCap` has four pairwise disjoint representations by other points. -/
theorem exists_representations_sevenCap {z : Fin 7 → ZMod 2} (hz : z ∈ sevenCap) :
    ∃ r : Fin 4 → Fin 3 → Fin 7 → ZMod 2, (∀ i p, r i p ∈ sevenCap) ∧ (∀ i p, r i p ≠ z) ∧
      (∀ i, r i 0 + r i 1 + r i 2 = z) ∧ ∀ i i' p p', r i p = r i' p' → i = i' := by
  rcases eq_one_or_edgeVec_of_mem_sevenCap hz with rfl | ⟨s, t, hst, rfl⟩
  · exact ⟨fanoRep, fun i p => (mem_sevenCap _).2 (weight_fanoRep i p), fanoRep_ne, fanoRep_sum,
      fanoRep_inj⟩
  · exact ⟨pathRep s t, fun i p => (mem_sevenCap _).2 (weight_pathRep s t hst i p),
      pathRep_ne s t hst, pathRep_sum s t, pathRep_inj s t hst⟩

/-- Every submodule `N ≠ 0` of index at least `16` carries the triple on `sevenCap`: a point of
`sevenCap` in `N` has four disjoint representations and `|N| ≤ 8 < 10`; otherwise `N` misses
`sevenCap` and every nonzero vector lies in `3 sevenCap`. -/
theorem exists_add_add_add_mem_sevenCap (N : Submodule (ZMod 2) (Fin 7 → ZMod 2))
    (hN0 : N ≠ ⊥) (hN : 16 * Nat.card N ≤ 2 ^ 7) :
    ∃ a ∈ sevenCap, ∃ b ∈ sevenCap, ∃ c ∈ sevenCap,
      a ∉ N ∧ b ∉ N ∧ c ∉ N ∧ a + b + c ∈ N := by
  by_cases h : ∃ z ∈ sevenCap, z ∈ N
  · obtain ⟨z, hzS, hzN⟩ := h
    obtain ⟨r, hrS, hrz, hsum, hinj⟩ := exists_representations_sevenCap hzS
    have h128 : (2 : ℕ) ^ 7 = 128 := by norm_num
    exact exists_add_add_add_mem_of_representations sevenCap_cap N hzS hzN r hrS hrz hsum hinj
      (by omega)
  · push Not at h
    exact exists_add_add_add_mem_of_disjoint N
      (exists_add_add_add_eq_of_aperiodic sevenCap_cap sevenCap_complete sevenCap_aperiodic) h hN0

/-- The class of complete caps with no nonzero period and the triple on every submodule
`N ≠ 0` of index at least `16` is not empty: `sevenCap` in `(ZMod 2)⁷`. -/
theorem exists_cap_triple_index_sixteen :
    ∃ S : Finset (Fin 7 → ZMod 2), (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) ∧
      (∀ x : Fin 7 → ZMod 2, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) ∧
      (∀ f : Fin 7 → ZMod 2, (∀ s ∈ S, s + f ∈ S) → f = 0) ∧
      ∀ N : Submodule (ZMod 2) (Fin 7 → ZMod 2), N ≠ ⊥ → 16 * Nat.card N ≤ 2 ^ 7 →
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ∉ N ∧ b ∉ N ∧ c ∉ N ∧ a + b + c ∈ N :=
  ⟨sevenCap, sevenCap_cap, sevenCap_complete, sevenCap_aperiodic, exists_add_add_add_mem_sevenCap⟩

end SevenCap

end HadwigerAndPlane
