import HadwigerAndPlane.CapAffineSecants

set_option autoImplicit false

/-!
# Secant counts at a base point

For `X ⊆ W` (`W` a finite ZMod 2-module) and `d ≠ 0` off `X`, let `T_d = {x ∈ X | x + d ∈ X}`
and let `R ⊆ T_d` hold one point of each pair `{x, x + d} ⊆ T_d`. The functionals `f` with
`f d = 0` act on `R` through the sign sums `s_f = ∑_(r ∈ R) (-1)^(f r)`.

* `sum_sgnTwo_dualAt`: `∑_f (-1)^(f x) = 0` over the functionals vanishing at `d`, for
  `x ∉ {0, d}`.
* `sum_signSum`, `sum_signSum_sq`, `sum_signSum_cube`: the first three moments of `s_f` are
  `0`, `|R|` and `0` (per functional) when `R` misses `0` and `d`, `a + b ≠ d` on `R` and no
  three points of `R` sum into `{0, d}`.
* `exists_dual_card_filter_le_four` (moment law): if moreover `|R| ≤ 13`, some `f` with
  `f d = 0` has at most four zeros on `R`, by
  `0 ≤ ∑_f (s_f - 4)² (s_f + |R| - 10) = (|R|² - 2|R| - 160) · #f`.
* `exists_dual_eq_one_of_odd_sum` (Farkas over ZMod 2): a set `Z` with no odd subset summing
  into `{0, d}` has a functional with `g d = 0` and `g = 1` on `Z`.
* `card_le_eight_mul_cm_of_base_dual`, `exists_odd_sum_of_base`: for `S ⊆ W × U` over `X`, a
  pair `f, g` vanishing at `d` with `g = 1` on the zeros of `f` in `R` gives
  `|W × U| ≤ 8 cm (capGraph S)`; so a set with `8 cm (capGraph S) < |W × U|` has, for every `f`
  with `f d = 0`, an odd subset of the zeros of `f` in `R` with sum in `{0, d}`.
* `card_le_eight_mul_cm_of_secant_count`, `fourteen_le_card_of_base`: `|R| ≤ 13` gives
  `|W × U| ≤ 8 cm (capGraph S)`; a set with `8 cm (capGraph S) < |W × U|` has `|R| ≥ 14`.
* `card_le_eight_mul_cm_nineCap_of_secant_count`: the hypotheses hold on the fixed set
  `nineImage` at `d = e₂`.

Orthogonality of the sign character over the functionals vanishing at `d`, a cubic moment
inequality, a dual vector separating a point from a span, the base coset law, and `decide` on
`ZMod 2` and on the one fixed set `nineImage`.
-/

namespace HadwigerAndPlane

open Finset

section Sign

/-- The sign character of `ZMod 2`: `0 ↦ 1`, `1 ↦ -1`. -/
def sgnTwo (u : ZMod 2) : ℤ := 1 - 2 * (u.val : ℤ)

/-- `sgnTwo` turns sums into products (`decide` on the fixed set `ZMod 2`). -/
theorem sgnTwo_add : ∀ u v : ZMod 2, sgnTwo (u + v) = sgnTwo u * sgnTwo v := by
  decide

/-- `sgnTwo 0 = 1` (`decide` on `ZMod 2`). -/
theorem sgnTwo_zero : sgnTwo 0 = 1 := by
  decide

/-- `sgnTwo 1 = -1` (`decide` on `ZMod 2`). -/
theorem sgnTwo_one : sgnTwo 1 = -1 := by
  decide

/-- Every element of `ZMod 2` is `0` or `1` (`decide` on `ZMod 2`). -/
theorem zmodTwo_cases : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by
  decide

/-- A nonzero element of `ZMod 2` is `1` (`decide` on `ZMod 2`). -/
theorem zmodTwo_eq_one_of_ne_zero : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by
  decide

end Sign

section Orthogonality

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The functionals of `W` that vanish at `d`. -/
def dualAt [Fintype (W →ₗ[ZMod 2] ZMod 2)] (d : W) : Finset (W →ₗ[ZMod 2] ZMod 2) :=
  univ.filter fun f => f d = 0

theorem mem_dualAt [Fintype (W →ₗ[ZMod 2] ZMod 2)] {d : W} {f : W →ₗ[ZMod 2] ZMod 2} :
    f ∈ dualAt d ↔ f d = 0 := by
  rw [dualAt, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ f, h⟩⟩

/-- A functional vanishing at `d` with value `1` at a point `x ∉ {0, d}`. -/
theorem exists_dual_eq_one_of_ne {d x : W} (hx0 : x ≠ 0) (hxd : x ≠ d) :
    ∃ f : W →ₗ[ZMod 2] ZMod 2, f d = 0 ∧ f x = 1 := by
  have hx : x ∉ Submodule.span (ZMod 2) {d} := fun h => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    rcases zmodTwo_cases c with rfl | rfl
    · exact hx0 (by rw [← hc, zero_smul])
    · exact hxd (by rw [← hc, one_smul])
  obtain ⟨f, hfx, hfd⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨f, ?_, zmodTwo_eq_one_of_ne_zero _ hfx⟩
  have h : f d ∈ (Submodule.span (ZMod 2) {d}).map f :=
    ⟨d, Submodule.mem_span_singleton_self d, rfl⟩
  rw [hfd] at h
  exact (Submodule.mem_bot _).1 h

/-- Orthogonality: `∑_(f d = 0) (-1)^(f x) = 0` for `x ∉ {0, d}`. -/
theorem sum_sgnTwo_dualAt [Fintype (W →ₗ[ZMod 2] ZMod 2)] {d x : W} (hx0 : x ≠ 0)
    (hxd : x ≠ d) : ∑ f ∈ dualAt d, sgnTwo (f x) = 0 := by
  obtain ⟨f0, hf0d, hf0x⟩ := exists_dual_eq_one_of_ne hx0 hxd
  have hff : f0 + f0 = 0 := by
    ext y
    rw [LinearMap.add_apply, LinearMap.zero_apply]
    rcases zmodTwo_cases (f0 y) with h | h <;> rw [h] <;> decide
  have hmem : ∀ f ∈ dualAt d, f + f0 ∈ dualAt d := fun f hf => by
    rw [mem_dualAt] at hf ⊢
    rw [LinearMap.add_apply, hf, hf0d, add_zero]
  have hinv : ∀ f : W →ₗ[ZMod 2] ZMod 2, f + f0 + f0 = f := fun f => by
    rw [add_assoc, hff, add_zero]
  have hsw : ∑ f ∈ dualAt d, sgnTwo (f x) = ∑ f ∈ dualAt d, sgnTwo ((f + f0) x) :=
    sum_nbij' (fun f => f + f0) (fun f => f + f0) hmem hmem (fun f _ => hinv f)
      (fun f _ => hinv f) (fun f _ => by rw [hinv f])
  have hneg : ∑ f ∈ dualAt d, sgnTwo ((f + f0) x) = - ∑ f ∈ dualAt d, sgnTwo (f x) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun f _ => ?_
    rw [LinearMap.add_apply, sgnTwo_add, hf0x, sgnTwo_one, mul_neg_one]
  linarith

/-- `∑_(f d = 0) (-1)^(f x)` is the number of such functionals for `x ∈ {0, d}`. -/
theorem sum_sgnTwo_dualAt_of_mem [Fintype (W →ₗ[ZMod 2] ZMod 2)] {d x : W}
    (hx : x = 0 ∨ x = d) : ∑ f ∈ dualAt d, sgnTwo (f x) = (dualAt d).card := by
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_congr rfl fun f hf => ?_
  rcases hx with rfl | rfl
  · rw [map_zero, sgnTwo_zero]
  · rw [mem_dualAt.1 hf, sgnTwo_zero]

end Orthogonality

section Moments

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The sign sum `s_f = ∑_(r ∈ R) (-1)^(f r)`. -/
def signSum (R : Finset W) (f : W →ₗ[ZMod 2] ZMod 2) : ℤ :=
  ∑ r ∈ R, sgnTwo (f r)

/-- `s_f = 2 |{r ∈ R | f r = 0}| - |R|`. -/
theorem signSum_eq (R : Finset W) (f : W →ₗ[ZMod 2] ZMod 2) :
    signSum R f = 2 * ((R.filter fun r => f r = 0).card : ℤ) - R.card := by
  have h := card_filter_add_card_filter_not (s := R) (fun r => f r = 0)
  have h' : ((R.filter fun r => f r = 0).card : ℤ) + (R.filter fun r => ¬ f r = 0).card =
      R.card := by
    exact_mod_cast h
  have hA : ∑ x ∈ R.filter (fun r => f r = 0), sgnTwo (f x) =
      ((R.filter fun r => f r = 0).card : ℤ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_congr rfl fun r hr => by rw [(mem_filter.1 hr).2, sgnTwo_zero]
  have hB : ∑ x ∈ R.filter (fun r => ¬ f r = 0), sgnTwo (f x) =
      -((R.filter fun r => ¬ f r = 0).card : ℤ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← sum_neg_distrib]
    exact sum_congr rfl fun r hr => by
      rw [zmodTwo_eq_one_of_ne_zero _ (mem_filter.1 hr).2, sgnTwo_one]
  rw [signSum, ← sum_filter_add_sum_filter_not R (fun r => f r = 0), hA, hB]
  linarith

/-- First moment: `∑_f s_f = 0` when `R` misses `0` and `d`. -/
theorem sum_signSum [Fintype (W →ₗ[ZMod 2] ZMod 2)] {d : W} {R : Finset W}
    (hR1 : ∀ r ∈ R, r ≠ 0 ∧ r ≠ d) : ∑ f ∈ dualAt d, signSum R f = 0 := by
  unfold signSum
  rw [sum_comm]
  exact sum_eq_zero fun r hr => sum_sgnTwo_dualAt (hR1 r hr).1 (hR1 r hr).2

/-- Second moment: `∑_f s_f² = |R| · #f` when `a + b ≠ d` on `R`. -/
theorem sum_signSum_sq [Fintype (W →ₗ[ZMod 2] ZMod 2)] {d : W} {R : Finset W}
    (hR2 : ∀ a ∈ R, ∀ b ∈ R, a + b ≠ d) :
    ∑ f ∈ dualAt d, signSum R f ^ 2 = (R.card : ℤ) * (dualAt d).card := by
  have hexp : ∀ f : W →ₗ[ZMod 2] ZMod 2,
      signSum R f ^ 2 = ∑ a ∈ R, ∑ b ∈ R, sgnTwo (f (a + b)) := fun f => by
    rw [sq, signSum, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [map_add, sgnTwo_add]
  rw [sum_congr rfl fun f _ => hexp f, sum_comm]
  have hrow : ∀ a ∈ R, ∑ f ∈ dualAt d, ∑ b ∈ R, sgnTwo (f (a + b)) = (dualAt d).card :=
    fun a ha => by
      rw [sum_comm, sum_eq_single a]
      · exact sum_sgnTwo_dualAt_of_mem (Or.inl (add_self_zmod_two a))
      · intro b hb hba
        exact sum_sgnTwo_dualAt (fun h => hba (eq_of_add_eq_zero_of_two h).symm) (hR2 a ha b hb)
      · intro ha'
        exact absurd ha ha'
  rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul]

/-- Third moment: `∑_f s_f³ = 0` when no three points of `R` sum into `{0, d}`. -/
theorem sum_signSum_cube [Fintype (W →ₗ[ZMod 2] ZMod 2)] {d : W} {R : Finset W}
    (hR3 : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a + b + c ≠ 0 ∧ a + b + c ≠ d) :
    ∑ f ∈ dualAt d, signSum R f ^ 3 = 0 := by
  have hexp : ∀ f : W →ₗ[ZMod 2] ZMod 2,
      signSum R f ^ 3 = ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R, sgnTwo (f (a + b + c)) := fun f => by
    rw [pow_succ, sq, signSum, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [map_add, map_add, sgnTwo_add, sgnTwo_add]
  rw [sum_congr rfl fun f _ => hexp f, sum_comm]
  refine sum_eq_zero fun a ha => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b hb => ?_
  rw [sum_comm]
  exact sum_eq_zero fun c hc => sum_sgnTwo_dualAt (hR3 a ha b hb c hc).1 (hR3 a ha b hb c hc).2

/-- Moment law: if `R` misses `0` and `d`, `a + b ≠ d` on `R`, no three distinct points of `R`
sum into `{0, d}` and `|R| ≤ 13`, then some functional with `f d = 0` has at most four zeros
on `R`. -/
theorem exists_dual_card_filter_le_four [Finite W] {d : W} {R : Finset W}
    (hR1 : ∀ r ∈ R, r ≠ 0 ∧ r ≠ d) (hR2 : ∀ a ∈ R, ∀ b ∈ R, a + b ≠ d)
    (hR3 : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c → b ≠ c →
      a + b + c ≠ 0 ∧ a + b + c ≠ d)
    (hs : R.card ≤ 13) :
    ∃ f : W →ₗ[ZMod 2] ZMod 2, f d = 0 ∧ (R.filter fun r => f r = 0).card ≤ 4 := by
  classical
  have := Fintype.ofFinite W
  let _ : Fintype (W →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofInjective (fun f : W →ₗ[ZMod 2] ZMod 2 => (f : W → ZMod 2)) DFunLike.coe_injective
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  have hall : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a + b + c ≠ 0 ∧ a + b + c ≠ d := by
    intro a ha b hb c hc
    by_cases hab : a = b
    · subst hab
      rw [add_self_zmod_two, zero_add]
      exact hR1 c hc
    by_cases hac : a = c
    · subst hac
      rw [add_right_comm, add_self_zmod_two, zero_add]
      exact hR1 b hb
    by_cases hbc : b = c
    · subst hbc
      rw [add_assoc, add_self_zmod_two, add_zero]
      exact hR1 a ha
    exact hR3 a ha b hb c hc hab hac hbc
  have h1 := sum_signSum (d := d) hR1
  have h2 := sum_signSum_sq (d := d) hR2
  have h3 := sum_signSum_cube hall
  have hlow : ∀ f ∈ dualAt d, 10 - (R.card : ℤ) ≤ signSum R f := fun f hf => by
    have h5 : 5 ≤ (R.filter fun r => f r = 0).card := hno f (mem_dualAt.1 hf)
    have h5' : (5 : ℤ) ≤ (R.filter fun r => f r = 0).card := by exact_mod_cast h5
    rw [signSum_eq]
    linarith
  have hpos : ∀ f ∈ dualAt d,
      0 ≤ (signSum R f - 4) ^ 2 * (signSum R f + (R.card : ℤ) - 10) := fun f hf =>
    mul_nonneg (sq_nonneg _) (by linarith [hlow f hf])
  have e : ∀ f : W →ₗ[ZMod 2] ZMod 2,
      (signSum R f - 4) ^ 2 * (signSum R f + (R.card : ℤ) - 10) =
        signSum R f ^ 3 + ((R.card : ℤ) - 18) * signSum R f ^ 2 +
          (96 - 8 * (R.card : ℤ)) * signSum R f + 16 * ((R.card : ℤ) - 10) := fun f => by
    ring
  have hsum : ∑ f ∈ dualAt d, (signSum R f - 4) ^ 2 * (signSum R f + (R.card : ℤ) - 10) =
      ((dualAt d).card : ℤ) * ((R.card : ℤ) ^ 2 - 2 * R.card - 160) := by
    rw [sum_congr rfl fun f _ => e f, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, h1, h2, h3, sum_const, nsmul_eq_mul]
    ring
  have hD : (1 : ℤ) ≤ (dualAt d).card := by
    have : 0 < (dualAt d).card := card_pos.2 ⟨0, mem_dualAt.2 (LinearMap.zero_apply d)⟩
    exact_mod_cast this
  have hs0 : (0 : ℤ) ≤ R.card := Nat.cast_nonneg _
  have hs13 : (R.card : ℤ) ≤ 13 := by exact_mod_cast hs
  have hneg : (R.card : ℤ) ^ 2 - 2 * R.card - 160 < 0 := by nlinarith
  have hnn := sum_nonneg hpos
  rw [hsum] at hnn
  nlinarith

end Moments

section Farkas

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- Farkas over `ZMod 2`: if no odd subset of `Z` sums into `{0, d}`, some functional has
`g d = 0` and `g = 1` on `Z`. -/
theorem exists_dual_eq_one_of_odd_sum (d : W) (Z : Finset W)
    (h : ∀ A ⊆ Z, Odd A.card → (∑ x ∈ A, x) ≠ 0 ∧ (∑ x ∈ A, x) ≠ d) :
    ∃ g : W →ₗ[ZMod 2] ZMod 2, g d = 0 ∧ ∀ z ∈ Z, g z = 1 := by
  classical
  set G : Finset (W × ZMod 2) := Z.image fun z => (z, 1) with hG
  set P : Submodule (ZMod 2) (W × ZMod 2) :=
    Submodule.span (ZMod 2) (insert ((d, 0) : W × ZMod 2) (G : Set (W × ZMod 2))) with hP
  have hnot : ((0 : W), (1 : ZMod 2)) ∉ P := by
    intro hmem
    obtain ⟨a, y, hy, hya⟩ := Submodule.mem_span_insert.1 hmem
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hy
    have hsum : ∑ p ∈ G, c p • p = ∑ z ∈ Z, c (z, 1) • ((z, 1) : W × ZMod 2) :=
      sum_image fun z _ z' _ hzz => (Prod.mk.inj hzz).1
    set A := Z.filter fun z => c (z, 1) = 1 with hA
    have hfst : (∑ z ∈ Z, c (z, 1) • ((z, 1) : W × ZMod 2)).1 = ∑ z ∈ A, z := by
      rw [Prod.fst_sum, hA, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      rcases zmodTwo_cases (c (z, 1)) with h0 | h1
      · rw [Prod.smul_fst, h0, zero_smul, if_neg zero_ne_one]
      · rw [Prod.smul_fst, h1, one_smul, if_pos rfl]
    have hsnd : (∑ z ∈ Z, c (z, 1) • ((z, 1) : W × ZMod 2)).2 = (A.card : ZMod 2) := by
      rw [Prod.snd_sum, card_eq_sum_ones, Nat.cast_sum, hA, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      rcases zmodTwo_cases (c (z, 1)) with h0 | h1
      · rw [Prod.smul_snd, h0, zero_smul, if_neg zero_ne_one]
      · rw [Prod.smul_snd, h1, one_smul, if_pos rfl, Nat.cast_one]
    have e1 := congrArg Prod.fst hya
    have e2 := congrArg Prod.snd hya
    simp only [Prod.fst_add, Prod.smul_fst] at e1
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add] at e2
    rw [← hc, hsum, hfst] at e1
    rw [← hc, hsum, hsnd] at e2
    have hodd : Odd A.card := ZMod.natCast_eq_one_iff_odd.1 e2.symm
    have hAd : a • d = ∑ z ∈ A, z := eq_of_add_eq_zero_of_two e1.symm
    have hAZ := h A (filter_subset _ _) hodd
    rcases zmodTwo_cases a with rfl | rfl
    · rw [zero_smul] at hAd
      exact hAZ.1 hAd.symm
    · rw [one_smul] at hAd
      exact hAZ.2 hAd.symm
  obtain ⟨F, hF1, hFP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hFv : ∀ v ∈ P, F v = 0 := fun v hv => by
    have hmem : F v ∈ P.map F := ⟨v, hv, rfl⟩
    rw [hFP] at hmem
    exact (Submodule.mem_bot _).1 hmem
  have hF01 : F ((0 : W), (1 : ZMod 2)) = 1 := zmodTwo_eq_one_of_ne_zero _ hF1
  refine ⟨F.comp (LinearMap.inl (ZMod 2) W (ZMod 2)), ?_, fun z hz => ?_⟩
  · exact hFv _ (Submodule.subset_span (Set.mem_insert _ _))
  · have hzP : ((z, 1) : W × ZMod 2) ∈ P :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (mem_coe.2 (mem_image_of_mem _ hz)))
    have h0 := hFv _ hzP
    have hsplit : ((z, 1) : W × ZMod 2) = (z, 0) + (0, 1) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit, map_add, hF01] at h0
    change F (z, 0) = 1
    rcases zmodTwo_cases (F (z, 0)) with h | h
    · rw [h, zero_add] at h0
      exact absurd h0 one_ne_zero
    · exact h

end Farkas

section BaseCount

/-- Closure at index `8`: for `S ⊆ W × U` over `X`, functionals `f, g` vanishing at `d` with
`g = 1` on the zeros of `f` in `R` give `|W × U| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_base_dual {W U : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Fintype W] [Fintype U] {S : Finset (W × U)} {X R : Finset W} {d : W}
    (hSX : ∀ p ∈ S, p.1 ∈ X) (hd0 : d ≠ 0) (hdX : d ∉ X)
    (hcov : ∀ x ∈ X, x + d ∈ X → x ∈ R ∨ x + d ∈ R) (f g : W →ₗ[ZMod 2] ZMod 2)
    (hfd : f d = 0) (hgd : g d = 0) (hfg : ∀ r ∈ R, f r = 0 → g r = 1) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hd0
  obtain ⟨σ, hσ⟩ : ∃ σ : W →+ ZMod 2 × ZMod 2 × ZMod 2, ∀ y, σ y = (f y, g y, ψ y) :=
    ⟨f.toAddMonoidHom.prod (g.toAddMonoidHom.prod ψ.toAddMonoidHom), fun _ => rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Finset W, K = (univ : Finset W).filter fun y => σ y = 0 :=
    ⟨_, rfl⟩
  have hmem : ∀ y, y ∈ K ↔ f y = 0 ∧ g y = 0 ∧ ψ y = 0 := fun y => by
    rw [hKdef, mem_filter, hσ, Prod.mk_eq_zero, Prod.mk_eq_zero]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ y, h⟩⟩
  have hK0 : (0 : W) ∈ K := (hmem 0).2 ⟨map_zero f, map_zero g, map_zero ψ⟩
  have hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := fun x hx y hy => by
    rw [hmem] at hx hy ⊢
    rw [map_add, map_add, map_add, hx.1, hy.1, hx.2.1, hy.2.1, hx.2.2, hy.2.2]
    exact ⟨add_zero 0, add_zero 0, add_zero 0⟩
  have hdK : d ∉ K := fun h => by
    rw [hmem, hψ] at h
    exact one_ne_zero h.2.2
  have hT : ∀ k ∈ K, ¬ (k ∈ X ∧ k + d ∈ X) := fun k hk h => by
    rw [hmem] at hk
    rcases hcov k h.1 h.2 with hkR | hkR
    · have hg1 := hfg k hkR hk.1
      rw [hk.2.1] at hg1
      exact zero_ne_one hg1
    · have hf' : f (k + d) = 0 := by rw [map_add, hk.1, hfd, add_zero]
      have hg1 := hfg _ hkR hf'
      rw [map_add, hk.2.1, hgd, add_zero] at hg1
      exact zero_ne_one hg1
  have hfib : ∀ c, ((univ : Finset W).filter fun y => σ y = c).card ≤ K.card := fun c => by
    by_cases hc : ∃ v, σ v = c
    · obtain ⟨v, hv⟩ := hc
      rw [hKdef]
      exact (card_fibre_eq_card_ker σ hv).le
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun y _ hy => hc ⟨y, hy⟩)]
      exact Nat.zero_le _
  have h8 : Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) = 8 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
  have hcov8 : Fintype.card W ≤ 8 * K.card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := σ) (t := univ) fun _ _ => mem_univ _]
    calc ∑ c ∈ (univ : Finset (ZMod 2 × ZMod 2 × ZMod 2)),
          ((univ : Finset W).filter fun y => σ y = c).card
        ≤ ∑ _c ∈ (univ : Finset (ZMod 2 × ZMod 2 × ZMod 2)), K.card :=
          sum_le_sum fun c _ => hfib c
      _ = 8 * K.card := by rw [sum_const, card_univ, h8, smul_eq_mul]
  exact card_le_eight_mul_cm_of_base_coset hSX hK0 hKadd hdX hdK hT hcov8

/-- Odd sums at index `8`: a set `S` over `X` with `8 cm (capGraph S) < |W × U|` has, for every
functional with `f d = 0`, an odd subset of the zeros of `f` in `R` with sum in `{0, d}`; `f = 0`
gives an odd subset of `R` itself. -/
theorem exists_odd_sum_of_base {W U : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Fintype W] [Fintype U] {S : Finset (W × U)} {X R : Finset W} {d : W}
    (hSX : ∀ p ∈ S, p.1 ∈ X)
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card (W × U)) (hd0 : d ≠ 0)
    (hdX : d ∉ X) (hcov : ∀ x ∈ X, x + d ∈ X → x ∈ R ∨ x + d ∈ R)
    (f : W →ₗ[ZMod 2] ZMod 2) (hfd : f d = 0) :
    ∃ A ⊆ R.filter fun r => f r = 0, Odd A.card ∧ ((∑ x ∈ A, x) = 0 ∨ (∑ x ∈ A, x) = d) := by
  classical
  by_contra hno
  simp only [not_exists, not_and, not_or] at hno
  obtain ⟨g, hgd, hg⟩ := exists_dual_eq_one_of_odd_sum d (R.filter fun r => f r = 0)
    fun A hA hodd => hno A hA hodd
  have h := card_le_eight_mul_cm_of_base_dual hSX hd0 hdX hcov f g hfd hgd
    fun r hr hfr => hg r (mem_filter.2 ⟨hr, hfr⟩)
  omega

/-- Secant count law: if `R` has at most `13` points, `a + b ≠ d` on `R` and no three distinct
points of `R` sum into `{0, d}`, then `|W × U| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_secant_count {W U : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Fintype W] [Fintype U] {S : Finset (W × U)} {X R : Finset W} {d : W}
    (hSX : ∀ p ∈ S, p.1 ∈ X) (hd0 : d ≠ 0) (hdX : d ∉ X)
    (hRX : ∀ r ∈ R, r ∈ X ∧ r + d ∈ X) (hcov : ∀ x ∈ X, x + d ∈ X → x ∈ R ∨ x + d ∈ R)
    (hR2 : ∀ a ∈ R, ∀ b ∈ R, a + b ≠ d)
    (hR3 : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c → b ≠ c →
      a + b + c ≠ 0 ∧ a + b + c ≠ d)
    (hs : R.card ≤ 13) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hR1 : ∀ r ∈ R, r ≠ 0 ∧ r ≠ d := fun r hr => by
    refine ⟨fun h => hdX ?_, fun h => hdX (h ▸ (hRX r hr).1)⟩
    have h2 := (hRX r hr).2
    rwa [h, zero_add] at h2
  obtain ⟨f, hfd, hf4⟩ := exists_dual_card_filter_le_four hR1 hR2 hR3 hs
  obtain ⟨g, hgd, hg⟩ := exists_dual_eq_one_of_odd_sum d (R.filter fun r => f r = 0)
    fun A hA hodd => by
      have hA4 : A.card ≤ 4 := (card_le_card hA).trans hf4
      have hAR : ∀ x ∈ A, x ∈ R := fun x hx => (mem_filter.1 (hA hx)).1
      obtain ⟨k, hk⟩ := hodd
      rcases (by omega : A.card = 1 ∨ A.card = 3) with h1 | h3
      · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
        rw [sum_singleton]
        exact hR1 a (hAR a (mem_singleton_self a))
      · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
        rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton,
          ← add_assoc]
        exact hR3 a (hAR a (by simp)) b (hAR b (by simp)) c (hAR c (by simp)) hab hac hbc
  exact card_le_eight_mul_cm_of_base_dual hSX hd0 hdX hcov f g hfd hgd
    fun r hr hfr => hg r (mem_filter.2 ⟨hr, hfr⟩)

/-- A set `S` over `X` with `8 cm (capGraph S) < |W × U|` has at least `14` representatives `R`
at every `d ≠ 0` off `X`, under the hypotheses of `card_le_eight_mul_cm_of_secant_count`. -/
theorem fourteen_le_card_of_base {W U : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Fintype W] [Fintype U] {S : Finset (W × U)} {X R : Finset W} {d : W}
    (hSX : ∀ p ∈ S, p.1 ∈ X)
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card (W × U)) (hd0 : d ≠ 0)
    (hdX : d ∉ X) (hRX : ∀ r ∈ R, r ∈ X ∧ r + d ∈ X)
    (hcov : ∀ x ∈ X, x + d ∈ X → x ∈ R ∨ x + d ∈ R) (hR2 : ∀ a ∈ R, ∀ b ∈ R, a + b ≠ d)
    (hR3 : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c → b ≠ c →
      a + b + c ≠ 0 ∧ a + b + c ≠ d) :
    14 ≤ R.card := by
  by_contra h
  have := card_le_eight_mul_cm_of_secant_count hSX hd0 hdX hRX hcov hR2 hR3 (by omega)
  omega

end BaseCount

section NineCount

/-- One point of each pair of `T_(e₂)` of `nineImage`: `e₁` and `e₃ + e₄`. -/
def nineSecantReps : Finset FourSpace :=
  {(1, 0, 0, 0), (0, 0, 1, 1)}

/-- The secant count law on the fixed set `nineImage` at `d = e₂` with two representatives
(`decide` on the fixed sets `nineImage` and `nineSecantReps`). -/
theorem card_le_eight_mul_cm_nineCap_of_secant_count :
    Fintype.card (FourSpace × ZMod 2) ≤ 8 * connectedMatchingNumber (capGraph nineCap) := by
  have h3 : ∀ a ∈ nineSecantReps, ∀ b ∈ nineSecantReps, ∀ c ∈ nineSecantReps,
      a + b + c ≠ 0 ∧ a + b + c ≠ ((0, 1, 0, 0) : FourSpace) := by
    decide
  exact card_le_eight_mul_cm_of_secant_count (R := nineSecantReps) (d := (0, 1, 0, 0))
    fst_mem_nineImage (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun a ha b hb c hc _ _ _ => h3 a ha b hb c hc) (by decide)

end NineCount

end HadwigerAndPlane
