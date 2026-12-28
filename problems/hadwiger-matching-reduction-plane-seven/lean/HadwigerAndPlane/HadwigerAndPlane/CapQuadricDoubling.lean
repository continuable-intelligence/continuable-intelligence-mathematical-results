import HadwigerAndPlane.CapCompleteSection
import HadwigerAndPlane.TouchingDomination

set_option autoImplicit false

/-!
# Caps refuting HadwigerFromSeven lie on no quadric; doubled caps are periodic

* `not_hadwigerFromSeven_of_card`: a graph on any finite vertex type with `α(G) ≤ 2` and
  `8 cm(G) + 4 < |V|` refutes `HadwigerFromSeven`.
* `not_hadwigerFromSeven_of_cap` and `capBound_of_hadwigerFromSeven`: a cap with
  `8 cm(capGraph S) + 4 < |V|` refutes `HadwigerFromSeven`; so `HadwigerFromSeven` gives
  `CapBound n` for every `n ≥ 3`.
* `card_le_four_mul_cm_of_quadric_piece` (quadric piece law): a quadratic function `Q` with
  polar form `B`, constant on `S` and equal to `1` at some `d ∉ S`, gives
  `|V| ≤ 4 cm`: for `s, s + d ∈ S` one has `B s d = 1`, so the subgroup `ker B (·, d)`
  of index at most two contains `d` and no point of `T_d`.
* `card_le_four_mul_cm_of_subset_quadric`: every nonempty cap inside `{Q = 1}` has
  `|V| ≤ 4 cm`; `eq_zero_of_const_of_lt`: on a cap with `8 cm + 4 < |V|` every
  quadratic function constant on `S` vanishes identically. Intersections of quadrics
  `{Q_1 = … = Q_k = 1}` lie inside `{Q_1 = 1}`.
* `add_mem_iff_of_doubling` (doubling law) and `eq_of_doubling_complete`: a complete set of
  the doubling form `(A × {0}) ∪ (K × {1})`, `K` a cap and `A ⊆ K`, has `A = K`, so the
  doubling direction is a period; `not_forall_mem_three_of_doubling`: such a cap has a nonzero
  element outside `3S`.
-/

namespace HadwigerAndPlane

open Finset

/-- A graph with independence number at most two and `8 cm(G) + 4 < |V|`, on any finite vertex
type, refutes `HadwigerFromSeven`. -/
theorem not_hadwigerFromSeven_of_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hα : G.indepNum ≤ 2) (hcm : 8 * connectedMatchingNumber G + 4 < Fintype.card V) :
    ¬ HadwigerFromSeven := by
  have h37 := (le_card_of_cm_lt hα hcm).1
  have hne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩
  have hchi : G.chromaticNumber = ↑(G.chromaticNumber.toNat) := (ENat.natCast_toNat hne).symm
  have hcol := G.colorable_chromaticNumber_of_fintype
  generalize G.chromaticNumber.toNat = k at hchi hcol
  have h2k : Fintype.card V ≤ 2 * k := card_le_two_mul_of_colorable hα hcol
  have hbdd : BddAbove {t : ℕ | HasCliqueMinor G t} :=
    ⟨Fintype.card V, fun _ ht => le_card_of_hasCliqueMinor ht⟩
  have hmin : HasCliqueMinor G (hadwigerNumber G) :=
    Nat.sSup_mem ⟨0, hasCliqueMinor_zero G⟩ hbdd
  have h3 := three_mul_le_of_hasCliqueMinor hmin
  have hhk : hadwigerNumber G < k := by omega
  exact not_hadwigerFromSeven_of_graph G k (by omega) hhk hchi

/-- A cap of a finite ZMod 2-module with `8 cm(capGraph S) + 4 < |V|` refutes
`HadwigerFromSeven`. -/
theorem not_hadwigerFromSeven_of_cap {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < Fintype.card V) :
    ¬ HadwigerFromSeven :=
  not_hadwigerFromSeven_of_card (capGraph S) (indepNum_capGraph_le_two hcap) hlt

/-- `HadwigerFromSeven` gives `CapBound n` for every `n ≥ 3`: one `n ≥ 3` with
`¬ CapBound n` refutes it. -/
theorem capBound_of_hadwigerFromSeven (hA : HadwigerFromSeven) : ∀ n, 3 ≤ n → CapBound n := by
  intro n hn W _ _ _ hW S hcap
  by_contra hlt
  have h8 : 2 ^ n = 8 * 2 ^ (n - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' hn]
  exact not_hadwigerFromSeven_of_cap hcap (by rw [hW]; omega) hA

section Quadric

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- A quadratic function vanishes at `0` and its polar form vanishes on the diagonal. -/
theorem quadratic_zero_and_polar_self (Q : V → ZMod 2) (B : LinearMap.BilinForm (ZMod 2) V)
    (hQ : ∀ x y, Q (x + y) = Q x + Q y + B x y) (x : V) : Q 0 = 0 ∧ B x x = 0 := by
  have hQ0 : Q 0 = 0 := by
    have h := hQ 0 0
    rw [add_zero, map_zero B, LinearMap.zero_apply, add_zero,
      CharTwo.add_self_eq_zero] at h
    exact h
  refine ⟨hQ0, ?_⟩
  have h := hQ x x
  rw [add_self_zmod_two, hQ0, CharTwo.add_self_eq_zero, zero_add] at h
  exact h.symm

/-- Quadric piece law: if a quadratic function `Q` with polar form `B` takes one value `ε`
on `S` and the value `1` at some `d ∉ S`, then `|V| ≤ 4 cm (capGraph S)`. For `s` and
`s + d` in `S` the identity `Q (s + d) = Q s + Q d + B s d` gives `B s d = 1`, so the subgroup
`ker B (·, d)` of index at most two contains `d` and no such `s`; the section law applies. -/
theorem card_le_four_mul_cm_of_quadric_piece [Fintype V] (Q : V → ZMod 2)
    (B : LinearMap.BilinForm (ZMod 2) V) (hQ : ∀ x y, Q (x + y) = Q x + Q y + B x y)
    {S : Finset V} (ε : ZMod 2) (hS : ∀ s ∈ S, Q s = ε) {d : V} (hdS : d ∉ S)
    (hd : Q d = 1) : Fintype.card V ≤ 4 * connectedMatchingNumber (capGraph S) := by
  classical
  have c2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨hQ0, hdd⟩ := quadratic_zero_and_polar_self Q B hQ d
  have hd0 : d ≠ 0 := fun h => by
    rw [h, hQ0] at hd
    exact zero_ne_one hd
  obtain ⟨H, hHdef⟩ : ∃ H : Finset V, H = (univ : Finset V).filter fun w => B w d = 0 :=
    ⟨_, rfl⟩
  have hmemH : ∀ w, w ∈ H ↔ B w d = 0 := fun w => by
    rw [hHdef, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ w, h⟩⟩
  have hH0 : (0 : V) ∈ H := (hmemH 0).2 (by rw [map_zero, LinearMap.zero_apply])
  have hHadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H := fun x hx y hy => by
    rw [hmemH] at hx hy ⊢
    rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  have hdH : d ∈ H := (hmemH d).2 hdd
  have hT : ∀ s ∈ S, s ∈ H → s + d ∉ S := fun s hs hsH hsd => by
    have h1 := hQ s d
    rw [hS (s + d) hsd, hS s hs, hd, (hmemH s).1 hsH, add_zero] at h1
    have h10 : (1 : ZMod 2) = 0 := by linear_combination -h1
    exact one_ne_zero h10
  have hsec := card_le_two_mul_cm_of_section hH0 hHadd hdH hd0 hdS hT
  have hcov : Fintype.card V ≤ 2 * H.card := by
    by_cases hall : ∀ w, B w d = 0
    · have hU : H = univ := eq_univ_of_forall fun w => (hmemH w).2 (hall w)
      rw [hU, card_univ]
      omega
    · push Not at hall
      obtain ⟨x0, hx0⟩ := hall
      have hx01 : B x0 d = 1 := by
        rcases zmod_two_cases (B x0 d) with h | h
        · exact absurd h hx0
        · linear_combination h - c2
      have hsub : (univ : Finset V) ⊆ H ∪ H.image (fun x => x + x0) := by
        intro x _
        rcases zmod_two_cases (B x d) with h | h
        · exact mem_union_left _ ((hmemH x).2 h)
        · refine mem_union_right _ (mem_image.2 ⟨x + x0, (hmemH _).2 ?_, ?_⟩)
          · rw [map_add, LinearMap.add_apply, hx01]
            exact h
          · exact add_add_cancel_two x x0
      have h1 := card_le_card hsub
      have h2 := card_union_le H (H.image fun x => x + x0)
      have h3 : (H.image fun x => x + x0).card ≤ H.card := card_image_le
      rw [card_univ] at h1
      omega
  omega

/-- Every nonempty cap inside a quadric `{Q = 1}` (with `4 ≤ |V|`) has `|V| ≤ 4 cm`: either
some `d ∉ S` has `Q d = 1` (quadric piece law), or `S = {Q = 1}` (quadric law). -/
theorem card_le_four_mul_cm_of_subset_quadric [Fintype V] (Q : V → ZMod 2)
    (B : LinearMap.BilinForm (ZMod 2) V) (hQ : ∀ x y, Q (x + y) = Q x + Q y + B x y)
    {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hS : ∀ s ∈ S, Q s = 1)
    (hne : S.Nonempty) (h4 : 4 ≤ Fintype.card V) :
    Fintype.card V ≤ 4 * connectedMatchingNumber (capGraph S) := by
  classical
  by_cases hd : ∃ d, d ∉ S ∧ Q d = 1
  · obtain ⟨d, hdS, hd1⟩ := hd
    exact card_le_four_mul_cm_of_quadric_piece Q B hQ 1 hS hdS hd1
  · push Not at hd
    have hmem : ∀ v, v ∈ S ↔ Q v = 1 := fun v =>
      ⟨hS v, fun h => by
        by_contra hv
        exact hd v hv h⟩
    have hSeq : (univ : Finset V).filter (fun v => Q v = 1) = S := by
      ext v
      rw [mem_filter, hmem]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ v, h⟩⟩
    have hcapQ : ∀ x y, Q x = 1 → Q y = 1 → Q (x + y) ≠ 1 := fun x y hx hy hxy =>
      hcap x ((hmem x).2 hx) y ((hmem y).2 hy) ((hmem _).2 hxy)
    obtain ⟨s, hs⟩ := hne
    have key := card_le_four_mul_cm_of_quadric Q B hQ hcapQ ⟨s, hS s hs⟩ h4
    rwa [hSeq] at key

/-- On a nonempty cap with `8 cm + 4 < |V|` every quadratic function constant on `S` vanishes
identically: such a cap lies on no quadric. -/
theorem eq_zero_of_const_of_lt [Fintype V] (Q : V → ZMod 2)
    (B : LinearMap.BilinForm (ZMod 2) V) (hQ : ∀ x y, Q (x + y) = Q x + Q y + B x y)
    {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hne : S.Nonempty) (ε : ZMod 2)
    (hS : ∀ s ∈ S, Q s = ε)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < Fintype.card V) (v : V) :
    Q v = 0 := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  rcases zmod_two_cases (Q v) with h | h
  · exact h
  · have hv1 : Q v = 1 := by linear_combination h - c2
    exfalso
    by_cases hvS : v ∈ S
    · have hε : ε = 1 := (hS v hvS).symm.trans hv1
      have hS1 : ∀ s ∈ S, Q s = 1 := fun s hs => (hS s hs).trans hε
      have key := card_le_four_mul_cm_of_subset_quadric Q B hQ hcap hS1 hne (by omega)
      omega
    · have key := card_le_four_mul_cm_of_quadric_piece Q B hQ ε hS hvS hv1
      omega

end Quadric

section Doubling

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Doubling law: let `φ c = 1`; if every point of `S` in `ker φ` stays in `S` after adding
`c`, no `a + b + c` with `a, b ∈ S` off `ker φ` lies in `S` (the set `(S  ker φ) + c` is a
cap), and every nonzero point outside `S` is a sum of two points of `S`, then `c` is a
period of `S`. -/
theorem add_mem_iff_of_doubling (φ : V →ₗ[ZMod 2] ZMod 2) {S : Finset V} {c : V}
    (hc : φ c = 1) (hsub : ∀ s ∈ S, φ s = 0 → s + c ∈ S)
    (hK : ∀ a ∈ S, ∀ b ∈ S, φ a = 1 → φ b = 1 → a + b + c ∉ S)
    (hcomp : ∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) (x : V) :
    x + c ∈ S ↔ x ∈ S := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  have c11 : (1 + 1 : ZMod 2) = 0 := rfl
  have hcc : c + c = 0 := add_self_zmod_two c
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := fun t =>
    (zmod_two_cases t).imp id fun h => by linear_combination h - c2
  have hup : ∀ s ∈ S, φ s = 1 → s + c ∈ S := by
    intro s hs hs1
    by_contra hz
    have hz0 : s + c ≠ 0 := by
      intro h0
      have hsc : s = c := by
        calc s = s + c + c := by rw [add_assoc, hcc, add_zero]
          _ = c := by rw [h0, zero_add]
      refine hK s hs s hs hs1 hs1 ?_
      rw [add_self_zmod_two, zero_add, ← hsc]
      exact hs
    rcases hcomp (s + c) hz0 with h | ⟨a, ha, b, hb, hab⟩
    · exact hz h
    · have hφ : φ a + φ b = 0 := by
        rw [← map_add, hab, map_add, hs1, hc]
        exact c11
      have hsum : a + b + c = s := by rw [hab, add_assoc, hcc, add_zero]
      rcases h01 (φ a) with ha0 | ha1
      · have hb0 : φ b = 0 := by rwa [ha0, zero_add] at hφ
        refine hK (a + c) (hsub a ha ha0) (b + c) (hsub b hb hb0) ?_ ?_ ?_
        · rw [map_add, ha0, hc, zero_add]
        · rw [map_add, hb0, hc, zero_add]
        · have he : a + c + (b + c) + c = a + b + c := by
            calc a + c + (b + c) + c = a + b + c + (c + c) := by abel
              _ = a + b + c := by rw [hcc, add_zero]
          rw [he, hsum]
          exact hs
      · have hb1 : φ b = 1 := by
          rw [ha1] at hφ
          linear_combination hφ - c2
        exact hK a ha b hb ha1 hb1 (by rw [hsum]; exact hs)
  have hfwd : ∀ y ∈ S, y + c ∈ S := fun y hy =>
    (h01 (φ y)).elim (hsub y hy) (hup y hy)
  refine ⟨fun h => ?_, hfwd x⟩
  have h' := hfwd (x + c) h
  rwa [add_assoc, hcc, add_zero] at h'

/-- A complete cap of doubling form has the nonzero element `c` outside `3S`; it is not in the
class of `capBound_of_section_complete`, whose members have every nonzero element in `3S`. -/
theorem not_forall_mem_three_of_doubling (φ : V →ₗ[ZMod 2] ZMod 2) {S : Finset V} {c : V}
    (hc : φ c = 1) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hsub : ∀ s ∈ S, φ s = 0 → s + c ∈ S)
    (hK : ∀ a ∈ S, ∀ b ∈ S, φ a = 1 → φ b = 1 → a + b + c ∉ S)
    (hcomp : ∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) :
    ¬ ∀ f : V, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ e ∈ S, a + b + e = f := by
  intro h3
  have hc0 : c ≠ 0 := fun h => by
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  obtain ⟨a, ha, b, hb, e, he, h⟩ := h3 c hc0
  have hab : a + b = e + c := by
    calc a + b = a + b + e + e := by rw [add_assoc (a + b), add_self_zmod_two, add_zero]
      _ = e + c := by rw [h, add_comm]
  exact hcap a ha b hb (hab ▸ (add_mem_iff_of_doubling φ hc hsub hK hcomp e).2 he)

end Doubling

/-- The doubling family in coordinates: for a cap `K` of `W` and `A ⊆ K`, if the set
`(A × {0}) ∪ (K × {1})` of `W × ZMod 2` is complete, then `A = K`. -/
theorem eq_of_doubling_complete {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    {A K : Finset W} (hAK : A ⊆ K) (hK : ∀ x ∈ K, ∀ y ∈ K, x + y ∉ K)
    (hcomp : ∀ x : W × ZMod 2, x ≠ 0 →
      x ∈ (A ×ˢ {0} ∪ K ×ˢ {1} : Finset (W × ZMod 2)) ∨
      ∃ a ∈ (A ×ˢ {0} ∪ K ×ˢ {1} : Finset (W × ZMod 2)),
        ∃ b ∈ (A ×ˢ {0} ∪ K ×ˢ {1} : Finset (W × ZMod 2)), a + b = x) :
    A = K := by
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  have c11 : (1 + 1 : ZMod 2) = 0 := rfl
  have hmem : ∀ p : W × ZMod 2, p ∈ (A ×ˢ {0} ∪ K ×ˢ {1} : Finset (W × ZMod 2)) ↔
      (p.1 ∈ A ∧ p.2 = 0) ∨ (p.1 ∈ K ∧ p.2 = 1) := fun p => by
    simp only [mem_union, mem_product, mem_singleton]
  have hsub : ∀ s ∈ (A ×ˢ {0} ∪ K ×ˢ {1} : Finset (W × ZMod 2)),
      LinearMap.snd (ZMod 2) W (ZMod 2) s = 0 →
      s + (0, 1) ∈ (A ×ˢ {0} ∪ K ×ˢ {1} : Finset (W × ZMod 2)) := by
    intro s hs hs0
    rw [LinearMap.snd_apply] at hs0
    rw [hmem] at hs ⊢
    rcases hs with ⟨hA, -⟩ | ⟨-, h1⟩
    · right
      refine ⟨by simpa using hAK hA, ?_⟩
      simp [hs0]
    · exact absurd (h1.symm.trans hs0) h10
  have hKK : ∀ a ∈ (A ×ˢ {0} ∪ K ×ˢ {1} : Finset (W × ZMod 2)),
      ∀ b ∈ (A ×ˢ {0} ∪ K ×ˢ {1} : Finset (W × ZMod 2)),
      LinearMap.snd (ZMod 2) W (ZMod 2) a = 1 → LinearMap.snd (ZMod 2) W (ZMod 2) b = 1 →
      a + b + (0, 1) ∉ (A ×ˢ {0} ∪ K ×ˢ {1} : Finset (W × ZMod 2)) := by
    intro a ha b hb ha1 hb1 habc
    rw [LinearMap.snd_apply] at ha1 hb1
    rw [hmem] at ha hb habc
    have haK : a.1 ∈ K := by
      rcases ha with ⟨-, h0⟩ | ⟨hK', -⟩
      · exact absurd (ha1.symm.trans h0) h10
      · exact hK'
    have hbK : b.1 ∈ K := by
      rcases hb with ⟨-, h0⟩ | ⟨hK', -⟩
      · exact absurd (hb1.symm.trans h0) h10
      · exact hK'
    have h2 : (a + b + ((0 : W), (1 : ZMod 2))).2 = 1 := by
      simp only [Prod.snd_add, ha1, hb1, c11, zero_add]
    have h1 : (a + b + ((0 : W), (1 : ZMod 2))).1 = a.1 + b.1 := by
      simp only [Prod.fst_add, add_zero]
    rcases habc with ⟨-, h0⟩ | ⟨hK', -⟩
    · exact h10 (h2.symm.trans h0)
    · rw [h1] at hK'
      exact hK a.1 haK b.1 hbK hK'
  refine Subset.antisymm hAK fun k hk => ?_
  have hk1 : ((k, 1) : W × ZMod 2) ∈ (A ×ˢ {0} ∪ K ×ˢ {1} : Finset (W × ZMod 2)) :=
    (hmem _).2 (Or.inr ⟨hk, rfl⟩)
  have hk0 := (add_mem_iff_of_doubling (LinearMap.snd (ZMod 2) W (ZMod 2)) (c := (0, 1))
    (by rw [LinearMap.snd_apply]) hsub hKK hcomp ((k, 1) : W × ZMod 2)).2 hk1
  rw [hmem] at hk0
  rcases hk0 with ⟨hA, -⟩ | ⟨-, h1⟩
  · simpa using hA
  · simp only [Prod.snd_add] at h1
    rw [c11] at h1
    exact absurd h1.symm h10

end HadwigerAndPlane
