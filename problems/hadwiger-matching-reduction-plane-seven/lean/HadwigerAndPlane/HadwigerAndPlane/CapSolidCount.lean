import HadwigerAndPlane.CapSectionPencil

set_option autoImplicit false

/-!
# The solid law of an F₄-hyperplane section

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, P ⊆ W and X_P = pointBase ρ P.
Functionals f and g cut the F₄-hyperplane A = {w | f w = 0 ∧ f (ρ w) = 0} and its subspace
B = A ∩ {w | g w = 0 ∧ g (ρ w) = 0}, a solid of A when some point of A lies off B.

* exists_pair_free_of_solid_count: if P meets B in at most t points and A \ B in at most u
  points, and 8 (u² + (3t + 1) u) < |W|, some point a of A off X_P, a ≠ 0, lies on at most one
  pair {x, x + a} of X_P in A.
* card_le_eight_mul_cm_of_solid_count: at |W| = 4096 and u² + (3t + 1) u < 512, every union of
  shifted graphs over X_P has |W × U| ≤ 8 cm (capGraph S).
* card_le_eight_mul_cm_of_solid_ge_eleven: at |W| = 4096, a section with at most 22 points and
  a solid with at least 11 of them give the same bound.

Count of the pairs (y, z) of Y = X_P ∩ A with y + z ∈ A \ B. The map G = (g, g ∘ ρ) separates
the cosets of B in A; its zero fibre in Y has at most 1 + 3t elements and the three other fibres
hold at most 3u, so at most 2 (1 + 3t)(3u) + (2/3)(3u)² = 6u (u + 3t + 1) such pairs exist, while
the at least 3 |W| / 4 points of A \ B carry at least four each when every one of them lies on
two pairs.
-/

namespace HadwigerAndPlane

open Finset

section SolidCount

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]

/-- A section of P meeting the solid {g = g ∘ ρ = 0} in at most t points and the rest of the
section in at most u points, with 8 (u² + (3t + 1) u) < |W|, has a point off X_P on at most one
pair {x, x + a} of X_P. -/
theorem exists_pair_free_of_solid_count [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (f g : Module.Dual (ZMod 2) W) {t u : ℕ}
    (hw : ∃ w, f w = 0 ∧ f (ρ w) = 0 ∧ ¬ (g w = 0 ∧ g (ρ w) = 0))
    (ht : (P.filter fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ g p = 0 ∧ g (ρ p) = 0).card ≤ t)
    (hu : (P.filter fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ ¬ (g p = 0 ∧ g (ρ p) = 0)).card ≤ u)
    (hlaw : 8 * (u * u + (3 * t + 1) * u) < Fintype.card W) :
    ∃ A : Finset W, (0 : W) ∈ A ∧ (∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) ∧
      Fintype.card W ≤ 4 * A.card ∧ ∃ a ∈ A, a ≠ 0 ∧ a ∉ pointBase ρ P ∧
      ∀ x ∈ pointBase ρ P, x ∈ A → x + a ∈ pointBase ρ P → ∀ y ∈ pointBase ρ P, y ∈ A →
        y + a ∈ pointBase ρ P → y = x ∨ y = x + a := by
  classical
  obtain ⟨w0, hw1, hw2, hw3⟩ := hw
  set L : W →ₗ[ZMod 2] ZMod 2 × ZMod 2 := f.prod (f ∘ₗ ρ) with hL
  set M : Submodule (ZMod 2) W := LinearMap.ker L with hM
  have hmemM : ∀ w, w ∈ M ↔ f w = 0 ∧ f (ρ w) = 0 := fun w => by
    rw [hM, LinearMap.mem_ker, Prod.ext_iff]
    exact Iff.rfl
  have hMρ : ∀ y ∈ M, ρ y ∈ M := fun y hy => by
    rw [hmemM] at hy ⊢
    exact ⟨hy.2, by rw [hρ, map_add, hy.1, hy.2, add_zero]⟩
  set G : W →ₗ[ZMod 2] ZMod 2 × ZMod 2 := g.prod (g ∘ₗ ρ) with hG
  set Bm : Submodule (ZMod 2) W := M ⊓ LinearMap.ker G with hBm
  have hG0 : ∀ w, G w = 0 ↔ g w = 0 ∧ g (ρ w) = 0 := fun w => by
    rw [Prod.ext_iff]
    exact Iff.rfl
  have hmemB : ∀ w, w ∈ Bm ↔ (f w = 0 ∧ f (ρ w) = 0) ∧ G w = 0 := fun w => by
    rw [hBm, Submodule.mem_inf, hmemM, LinearMap.mem_ker]
  have hBρ : ∀ y ∈ Bm, ρ y ∈ Bm := fun y hy => by
    rw [hmemB, hG0] at hy ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
    exact ⟨⟨h2, by rw [hρ, map_add, h1, h2, add_zero]⟩, h4, by rw [hρ, map_add, h3, h4, add_zero]⟩
  have hBM : ∀ w, w ∈ Bm → w ∈ M := fun w h => (hmemM w).2 ((hmemB w).1 h).1
  have hw0M : w0 ∈ M := (hmemM w0).2 ⟨hw1, hw2⟩
  have hw0B : w0 ∉ Bm := fun h => by
    rw [hmemB, hG0] at h
    exact hw3 h.2
  have hle : Bm ⊔ fourLine ρ w0 ≤ M := sup_le (fun w h => hBM w h) (fourLine_le ρ hMρ hw0M)
  have h4B : 4 * Nat.card Bm ≤ Nat.card M := by
    rw [← natCard_sup_fourLine ρ hρ hBρ hw0B]
    exact Nat.card_le_card_of_injective _ (Submodule.inclusion_injective hle)
  set A : Finset W := univ.filter fun w => w ∈ M with hA
  have hmemA : ∀ w, w ∈ A ↔ w ∈ M := fun w => by simp [hA]
  have hA0 : (0 : W) ∈ A := (hmemA 0).2 M.zero_mem
  have hAadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A := fun x hx y hy =>
    (hmemA _).2 (M.add_mem ((hmemA x).1 hx) ((hmemA y).1 hy))
  have hker : A.card = Nat.card M := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w => hmemA w)
  have hA4 : Fintype.card W ≤ 4 * A.card := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hr2 : Module.finrank (ZMod 2) (LinearMap.range L) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range L)
      rwa [Module.finrank_prod, Module.finrank_self] at this
    rw [hker, natCard_submodule_eq_two_pow, Module.card_eq_pow_finrank (K := ZMod 2) (V := W),
      ZMod.card, ← hrk, pow_add]
    calc 2 ^ Module.finrank (ZMod 2) (LinearMap.range L) * 2 ^ Module.finrank (ZMod 2) M
        ≤ 2 ^ 2 * 2 ^ Module.finrank (ZMod 2) M :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hr2)
      _ = 4 * 2 ^ Module.finrank (ZMod 2) M := by norm_num
  have hBcard : (A.filter fun w => w ∈ Bm).card = Nat.card Bm := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w => by
      rw [mem_filter, hmemA]
      exact ⟨fun h => h.2, fun h => ⟨hBM w h, h⟩⟩)
  refine ⟨A, hA0, hAadd, hA4, ?_⟩
  set X := pointBase ρ P with hX
  set Y := X.filter fun x => x ∈ A with hY
  have hmemY : ∀ y, y ∈ Y ↔ y ∈ X ∧ y ∈ A := fun y => by rw [hY, mem_filter]
  have htrip : ∀ y ∈ Y, y ≠ 0 → ∃ p ∈ P, y ∈ ({p, ρ p, p + ρ p} : Finset W) ∧
      (f p = 0 ∧ f (ρ p) = 0) ∧ (p ∈ Bm → y ∈ Bm) ∧ (y ∈ Bm → p ∈ Bm) := by
    intro y hy hy0
    have hyX := ((hmemY y).1 hy).1
    rw [hX, pointBase, mem_insert] at hyX
    rcases hyX with h | hyX
    · exact absurd h hy0
    obtain ⟨p, hp, hyp⟩ := mem_biUnion.1 hyX
    have hyl : y ∈ fourLine ρ p := by
      rw [mem_insert, mem_insert, mem_singleton] at hyp
      rcases hyp with h | h | h <;> rw [h]
      · exact mem_fourLine_self ρ p
      · exact map_mem_fourLine ρ p
      · exact (fourLine ρ p).add_mem (mem_fourLine_self ρ p) (map_mem_fourLine ρ p)
    have hpl : p ∈ fourLine ρ y := mem_fourLine_of_mem ρ hρ hyl hy0
    have hpM : p ∈ M := fourLine_le ρ hMρ ((hmemA y).1 ((hmemY y).1 hy).2) hpl
    exact ⟨p, hp, hyp, (hmemM p).1 hpM, fun h => fourLine_le ρ hBρ h hyl,
      fun h => fourLine_le ρ hBρ h hpl⟩
  have hn0 : (Y.filter fun z => G z = 0).card ≤ 1 + 3 * t := by
    have hsub : (Y.filter fun z => G z = 0) ⊆ insert 0 ((P.filter fun p =>
        (f p = 0 ∧ f (ρ p) = 0) ∧ g p = 0 ∧ g (ρ p) = 0).biUnion
        fun p => ({p, ρ p, p + ρ p} : Finset W)) := by
      intro z hz
      rw [mem_filter] at hz
      by_cases hz0 : z = 0
      · rw [hz0]
        exact mem_insert_self _ _
      obtain ⟨p, hp, hzp, hpA, _, hpB⟩ := htrip z hz.1 hz0
      have hzB : z ∈ Bm :=
        (hmemB z).2 ⟨(hmemM z).1 ((hmemA z).1 ((hmemY z).1 hz.1).2), hz.2⟩
      have hpB' := (hmemB p).1 (hpB hzB)
      rw [hG0] at hpB'
      exact mem_insert_of_mem (mem_biUnion.2 ⟨p, mem_filter.2 ⟨hp, hpB'⟩, hzp⟩)
    have hc := (card_le_card hsub).trans (card_insert_le _ _)
    have hb := card_biUnion_le
      (s := P.filter fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ g p = 0 ∧ g (ρ p) = 0)
      (t := fun p => ({p, ρ p, p + ρ p} : Finset W))
    have h3 : ∑ p ∈ P.filter (fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ g p = 0 ∧ g (ρ p) = 0),
        ({p, ρ p, p + ρ p} : Finset W).card ≤
        ∑ _p ∈ P.filter (fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ g p = 0 ∧ g (ρ p) = 0), 3 :=
      sum_le_sum fun p _ => card_le_three
    rw [sum_const, smul_eq_mul] at h3
    omega
  have hs1' : (Y.filter fun z => ¬ G z = 0).card ≤ 3 * u := by
    have hsub : (Y.filter fun z => ¬ G z = 0) ⊆ (P.filter fun p =>
        (f p = 0 ∧ f (ρ p) = 0) ∧ ¬ (g p = 0 ∧ g (ρ p) = 0)).biUnion
        fun p => ({p, ρ p, p + ρ p} : Finset W) := by
      intro z hz
      rw [mem_filter] at hz
      have hz0 : z ≠ 0 := fun h => hz.2 (by rw [h, map_zero])
      obtain ⟨p, hp, hzp, hpA, hpB, _⟩ := htrip z hz.1 hz0
      refine mem_biUnion.2 ⟨p, mem_filter.2 ⟨hp, hpA, fun hg => hz.2 ?_⟩, hzp⟩
      exact ((hmemB z).1 (hpB ((hmemB p).2 ⟨hpA, (hG0 p).2 hg⟩))).2
    have hc := card_le_card hsub
    have hb := card_biUnion_le
      (s := P.filter fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ ¬ (g p = 0 ∧ g (ρ p) = 0))
      (t := fun p => ({p, ρ p, p + ρ p} : Finset W))
    have h3 : ∑ p ∈ P.filter (fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ ¬ (g p = 0 ∧ g (ρ p) = 0)),
        ({p, ρ p, p + ρ p} : Finset W).card ≤
        ∑ _p ∈ P.filter (fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ ¬ (g p = 0 ∧ g (ρ p) = 0)), 3 :=
      sum_le_sum fun p _ => card_le_three
    rw [sum_const, smul_eq_mul] at h3
    omega
  have hsplit0 : (Y.filter fun z => G z = 0).card + (Y.filter fun z => ¬ G z = 0).card =
      Y.card := card_filter_add_card_filter_not _
  by_contra hno
  push Not at hno
  have hfour : ∀ a ∈ A.erase 0, 4 ≤ (Y.filter fun y => y + a ∈ Y).card := by
    intro a ha
    rw [mem_erase] at ha
    obtain ⟨ha0, haA⟩ := ha
    by_cases haX : a ∈ X
    · obtain ⟨p, hp, hap⟩ := exists_of_mem_pointBase ρ haX ha0
      have hle' : fourLine ρ a ≤ fourLine ρ p :=
        fourLine_le ρ (fun _ hy => map_mem_fourLine_of_mem ρ hρ hy) hap
      have hlY : ∀ z ∈ fourLine ρ a, z ∈ Y := fun z hz =>
        (hmemY z).2 ⟨mem_pointBase_of_mem ρ hp (hle' hz),
          (hmemA z).2 (fourLine_le ρ hMρ ((hmemA a).1 haA) hz)⟩
      have hρa0 : ρ a ≠ 0 := fun h => ha0 (by
        have := hρ a
        rwa [h, map_zero, zero_add, eq_comm] at this)
      refine four_le_card_filter_of_two_pairs ha0 (hlY 0 (fourLine ρ a).zero_mem)
        (by rw [zero_add]; exact hlY a (mem_fourLine_self ρ a)) (hlY _ (map_mem_fourLine ρ a))
        (hlY _ ((fourLine ρ a).add_mem (map_mem_fourLine ρ a) (mem_fourLine_self ρ a)))
        hρa0 ?_
      rw [zero_add]
      intro h
      have h3 := hρ a
      rw [h, h, add_self_zmod_two] at h3
      exact ha0 h3
    · obtain ⟨x, hxX, hxA, hxa, y, hyX, hyA, hya, hyx, hyxa⟩ := hno a haA ha0 haX
      exact four_le_card_filter_of_two_pairs ha0 ((hmemY x).2 ⟨hxX, hxA⟩)
        ((hmemY _).2 ⟨hxa, hAadd _ hxA _ haA⟩) ((hmemY y).2 ⟨hyX, hyA⟩)
        ((hmemY _).2 ⟨hya, hAadd _ hyA _ haA⟩) hyx hyxa
  set D := A.filter fun d => d ∉ Bm with hD
  have hDA : ∀ d ∈ D, d ∈ A.erase 0 := fun d hd => by
    rw [hD, mem_filter] at hd
    refine mem_erase.2 ⟨fun h => hd.2 ?_, hd.1⟩
    rw [h]
    exact Bm.zero_mem
  have hlow : 4 * D.card ≤ ∑ d ∈ D, (Y.filter fun y => y + d ∈ Y).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun d hd => hfour d (hDA d hd)
  have hDcard : (A.filter fun w => w ∈ Bm).card + D.card = A.card :=
    card_filter_add_card_filter_not _
  have hswap : ∑ d ∈ D, (Y.filter fun y => y + d ∈ Y).card =
      ∑ y ∈ Y, (D.filter fun d => y + d ∈ Y).card := by
    simp only [card_filter]
    exact sum_comm
  have hpair2 : ∀ a b : ZMod 2 × ZMod 2, a + b = 0 → b = a := by decide
  have hfib : ∀ y ∈ Y, (D.filter fun d => y + d ∈ Y).card =
      (Y.filter fun z => ¬ G z = G y).card := by
    intro y hy
    have hyA := ((hmemY y).1 hy).2
    refine card_bij (fun d _ => y + d) (fun d hd => ?_) (fun d1 _ d2 _ h => add_left_cancel h)
      (fun z hz => ⟨y + z, ?_, add_add_self_left y z⟩)
    · rw [mem_filter, hD, mem_filter] at hd
      rw [mem_filter, map_add]
      refine ⟨hd.2, fun h => hd.1.2 ((hmemB d).2 ⟨(hmemM d).1 ((hmemA d).1 hd.1.1), ?_⟩)⟩
      exact add_left_cancel (h.trans (add_zero (G y)).symm)
    · rw [mem_filter] at hz
      have hzA := ((hmemY z).1 hz.1).2
      rw [mem_filter, hD, mem_filter, add_add_self_left]
      refine ⟨⟨hAadd y hyA z hzA, fun h => hz.2 ?_⟩, hz.1⟩
      have h2 := ((hmemB _).1 h).2
      rw [map_add] at h2
      exact hpair2 _ _ h2
  have hsplit : ∀ y ∈ Y, (Y.filter fun z => G z = G y).card +
      (Y.filter fun z => ¬ G z = G y).card = Y.card := fun y _ =>
    card_filter_add_card_filter_not _
  have hpairs : ∑ y ∈ Y, (Y.filter fun z => G z = G y).card +
      ∑ y ∈ Y, (Y.filter fun z => ¬ G z = G y).card = Y.card * Y.card := by
    rw [← sum_add_distrib, sum_congr rfl hsplit, sum_const, smul_eq_mul]
  have e1 : ∑ y ∈ Y, (Y.filter fun z => G z = G y).card =
      ∑ v ∈ Y.image G, (Y.filter fun z => G z = v).card • (Y.filter fun z => G z = v).card :=
    sum_comp (fun v => (Y.filter fun z => G z = v).card) G
  have e2 : ∑ v ∈ Y.image G, (Y.filter fun z => G z = v).card • (Y.filter fun z => G z = v).card =
      ∑ v : ZMod 2 × ZMod 2, (Y.filter fun z => G z = v).card ^ 2 := by
    simp only [smul_eq_mul, ← sq]
    refine sum_subset (subset_univ _) fun v _ hv => ?_
    have he : (Y.filter fun z => G z = v) = ∅ := filter_eq_empty_iff.2 fun z hz hzv =>
      hv (mem_image.2 ⟨z, hz, hzv⟩)
    rw [he, card_empty]
    norm_num
  have hsum1 : Y.card = ∑ v : ZMod 2 × ZMod 2, (Y.filter fun z => G z = v).card :=
    card_eq_sum_card_fiberwise fun z _ => by simp
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod 2 × ZMod 2))] at hsum1 e2
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod 2 × ZMod 2)).erase 0)
    (f := fun v => (Y.filter fun z => G z = v).card)
  have h3 : ((univ : Finset (ZMod 2 × ZMod 2)).erase 0).card = 3 := by decide
  rw [h3, Nat.cast_id] at hcs
  set n0 := (Y.filter fun z => G z = 0).card with hn0d
  set s1 := ∑ v ∈ (univ : Finset (ZMod 2 × ZMod 2)).erase 0, (Y.filter fun z => G z = v).card
    with hs1
  set s2 := ∑ v ∈ (univ : Finset (ZMod 2 × ZMod 2)).erase 0,
    (Y.filter fun z => G z = v).card ^ 2 with hs2
  have hT : ∑ y ∈ Y, (Y.filter fun z => ¬ G z = G y).card = ∑ d ∈ D,
      (Y.filter fun y => y + d ∈ Y).card := by
    rw [hswap]
    exact (sum_congr rfl hfib).symm
  rw [e1, e2, hT] at hpairs
  rw [← hker, ← hBcard] at h4B
  have hs1u : s1 ≤ 3 * u := by omega
  rw [sq] at hcs
  rw [hsum1] at hpairs
  have hm : n0 * s1 ≤ (1 + 3 * t) * (3 * u) := Nat.mul_le_mul hn0 hs1u
  have hq : s1 * s1 ≤ (3 * u) * (3 * u) := Nat.mul_le_mul hs1u hs1u
  have hexp : (n0 + s1) * (n0 + s1) = n0 ^ 2 + 2 * (n0 * s1) + s1 * s1 := by ring
  have hr1 : (1 + 3 * t) * (3 * u) = 3 * u + 9 * (t * u) := by ring
  have hr2 : (3 * u) * (3 * u) = 9 * (u * u) := by ring
  have hr3 : (3 * t + 1) * u = 3 * (t * u) + u := by ring
  rw [hexp] at hpairs
  rw [hr1] at hm
  rw [hr2] at hq
  rw [hr3] at hlaw
  generalize n0 ^ 2 = c at hpairs
  generalize n0 * s1 = a at hm hpairs
  generalize s1 * s1 = b at hcs hq hpairs
  generalize t * u = p at hm hlaw
  generalize u * u = r at hq hlaw
  omega

omit [Fintype W] in
/-- At |W| = 4096: a section of P meeting a solid {g = g ∘ ρ = 0} in at most t points and the
rest of the section in at most u points, with u² + (3t + 1) u < 512, gives
|W × U| ≤ 8 cm (capGraph S) for every union of shifted graphs over X_P and a nonempty cap C. -/
theorem card_le_eight_mul_cm_of_solid_count [Fintype W] [DecidableEq W] {U : Type}
    [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (f g : Module.Dual (ZMod 2) W) {t u : ℕ}
    (hw : ∃ w, f w = 0 ∧ f (ρ w) = 0 ∧ ¬ (g w = 0 ∧ g (ρ w) = 0))
    (ht : (P.filter fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ g p = 0 ∧ g (ρ p) = 0).card ≤ t)
    (hu : (P.filter fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ ¬ (g p = 0 ∧ g (ρ p) = 0)).card ≤ u)
    (hW : Fintype.card W = 4096) (hlaw : u * u + (3 * t + 1) * u < 512)
    {S : Finset (W × U)} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ pointBase ρ P ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) (hCne : C.Nonempty) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  obtain ⟨A, hA0, hAadd, hA4, a, haA, ha0, haX, hpair⟩ :=
    exists_pair_free_of_solid_count ρ hρ f g hw ht hu (by rw [hW]; omega)
  exact card_le_eight_mul_cm_of_shift_pair hS hC hCne hA0 hAadd hA4 haA ha0 haX hpair

omit [Fintype W] in
/-- At |W| = 4096: a section with at most 22 points of P and a solid {g = g ∘ ρ = 0} of it
holding at least 11 of them give |W × U| ≤ 8 cm (capGraph S). -/
theorem card_le_eight_mul_cm_of_solid_ge_eleven [Fintype W] [DecidableEq W] {U : Type}
    [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (f g : Module.Dual (ZMod 2) W)
    (hw : ∃ w, f w = 0 ∧ f (ρ w) = 0 ∧ ¬ (g w = 0 ∧ g (ρ w) = 0))
    (hk : sectionCount ρ P f ≤ 22)
    (ht : 11 ≤ (P.filter fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ g p = 0 ∧ g (ρ p) = 0).card)
    (hW : Fintype.card W = 4096)
    {S : Finset (W × U)} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ pointBase ρ P ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) (hCne : C.Nonempty) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hsplit := card_filter_add_card_filter_not (s := P.filter fun p =>
    f p = 0 ∧ f (ρ p) = 0) (fun p => g p = 0 ∧ g (ρ p) = 0)
  rw [filter_filter, filter_filter] at hsplit
  have hk' : (P.filter fun p => f p = 0 ∧ f (ρ p) = 0).card ≤ 22 := hk
  set t := (P.filter fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ g p = 0 ∧ g (ρ p) = 0).card with htd
  set u := (P.filter fun p => (f p = 0 ∧ f (ρ p) = 0) ∧ ¬ (g p = 0 ∧ g (ρ p) = 0)).card
    with hud
  have hu11 : u ≤ 11 := by omega
  have hmul : (t + u) * u ≤ 22 * u := Nat.mul_le_mul_right u (by omega)
  have hlaw : u * u + (3 * t + 1) * u < 512 := by nlinarith
  exact card_le_eight_mul_cm_of_solid_count ρ hρ f g hw le_rfl le_rfl hW hlaw hS hC hCne

end SolidCount

end HadwigerAndPlane
