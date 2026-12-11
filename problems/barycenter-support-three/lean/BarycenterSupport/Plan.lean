import BarycenterSupport.Statement

set_option autoImplicit false

/-!
# Plans of the three-marginal problem and an optimal plan on at most seven cells

A plan is a nonnegative weight on the cells `(a, b, c)` of `Fin 3 × Fin 3 × Fin 3` whose nine
slice sums are `1 / 3`. The plans form a compact set, so the linear value `V D` has a minimizer.
The slice map of weights carried by a set `s` of cells lands in a space of dimension seven, so for
`|s| > 7` it has a nonzero kernel vector; moving along it with the sign that does not raise `V D`
until a cell empties gives an optimal plan with a smaller support.
-/

namespace BarycenterSupport

open Finset

/-- A cell `(a, b, c)` of the three-marginal problem. -/
abbrev Cell := Fin 3 × Fin 3 × Fin 3

/-- A plan: a nonnegative weight on cells with all nine slice sums equal to `1 / 3`. -/
def IsPlan (g : Cell → ℝ) : Prop :=
  (∀ e, 0 ≤ g e) ∧ (∀ a, ∑ b, ∑ c, g (a, b, c) = 1 / 3) ∧
    (∀ b, ∑ a, ∑ c, g (a, b, c) = 1 / 3) ∧ (∀ c, ∑ a, ∑ b, g (a, b, c) = 1 / 3)

/-- The value of a weight `g` against the cost `D`. -/
def V (D g : Cell → ℝ) : ℝ := ∑ e, g e * D e

/-- The support of a weight. -/
noncomputable def supp (g : Cell → ℝ) : Finset Cell := univ.filter fun e => g e ≠ 0

theorem sum_cell (f : Cell → ℝ) : ∑ e, f e = ∑ a, ∑ b, ∑ c, f (a, b, c) := by
  simp only [Fintype.sum_prod_type]

theorem IsPlan.total {g : Cell → ℝ} (hg : IsPlan g) : ∑ e, g e = 1 := by
  rw [sum_cell]
  simp only [hg.2.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem IsPlan.le {g : Cell → ℝ} (hg : IsPlan g) (e : Cell) : g e ≤ 1 / 3 := by
  obtain ⟨a, b, c⟩ := e
  rw [← hg.2.1 a]
  calc g (a, b, c) ≤ ∑ c', g (a, b, c') :=
        single_le_sum (f := fun c' => g (a, b, c')) (fun _ _ => hg.1 _) (mem_univ c)
    _ ≤ ∑ b', ∑ c', g (a, b', c') :=
        single_le_sum (f := fun b' => ∑ c', g (a, b', c'))
          (fun _ _ => sum_nonneg fun _ _ => hg.1 _) (mem_univ b)

theorem isPlan_const : IsPlan fun _ => 1 / 27 := by
  refine ⟨fun _ => by norm_num, ?_, ?_, ?_⟩ <;> intro _ <;>
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] <;> norm_num

theorem isCompact_plans : IsCompact {g : Cell → ℝ | IsPlan g} := by
  refine (isCompact_Icc (a := (0 : Cell → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · simp only [IsPlan, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
      ((isClosed_iInter fun a => isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_iInter fun b => isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun c => isClosed_eq (by fun_prop) continuous_const)))
  · intro g hg
    exact ⟨fun e => hg.1 e, fun e => (hg.le e).trans (by norm_num)⟩

theorem exists_optimal (D : Cell → ℝ) :
    ∃ g, IsPlan g ∧ ∀ g', IsPlan g' → V D g ≤ V D g' := by
  have hc : Continuous (V D) := by unfold V; fun_prop
  obtain ⟨g, hg, hmin⟩ := isCompact_plans.exists_isMinOn ⟨_, isPlan_const⟩ hc.continuousOn
  exact ⟨g, hg, fun g' hg' => hmin hg'⟩

/-- One step: a kernel direction carried by the support of `g` that does not raise `V D` gives a
plan with no larger value and a strictly smaller support. -/
theorem reduce {D g k : Cell → ℝ} (hg : IsPlan g) (hk0 : ∀ e, g e = 0 → k e = 0)
    (hka : ∀ a, ∑ b, ∑ c, k (a, b, c) = 0) (hkb : ∀ b, ∑ a, ∑ c, k (a, b, c) = 0)
    (hkc : ∀ c, ∑ a, ∑ b, k (a, b, c) = 0) (hne : ∃ e, k e ≠ 0) (hV : V D k ≤ 0) :
    ∃ g', IsPlan g' ∧ V D g' ≤ V D g ∧ (supp g').card < (supp g).card := by
  have htot : ∑ e, k e = 0 := by simp only [sum_cell, hka, sum_const_zero]
  have hneg : ∃ e, k e < 0 := by
    by_contra h
    push Not at h
    obtain ⟨e, he⟩ := hne
    exact he ((sum_eq_zero_iff_of_nonneg fun i _ => h i).1 htot e (mem_univ e))
  obtain ⟨e0, he0T, he0⟩ := (univ.filter fun e => k e < 0).exists_min_image
    (fun e => g e / -k e) (let ⟨e, he⟩ := hneg; ⟨e, mem_filter.2 ⟨mem_univ e, he⟩⟩)
  have hk : k e0 < 0 := (mem_filter.1 he0T).2
  set t := g e0 / -k e0 with ht_def
  have ht : 0 ≤ t := div_nonneg (hg.1 e0) (by linarith)
  refine ⟨fun e => g e + t * k e, ⟨fun e => ?_, fun a => ?_, fun b => ?_, fun c => ?_⟩, ?_, ?_⟩
  · rcases le_or_gt 0 (k e) with h | h
    · exact add_nonneg (hg.1 e) (mul_nonneg ht h)
    · have h1 := he0 e (mem_filter.2 ⟨mem_univ e, h⟩)
      rw [le_div_iff₀ (by linarith)] at h1
      linarith
  · simp only [sum_add_distrib, ← mul_sum, hg.2.1 a, hka a, mul_zero, add_zero]
  · simp only [sum_add_distrib, ← mul_sum, hg.2.2.1 b, hkb b, mul_zero, add_zero]
  · simp only [sum_add_distrib, ← mul_sum, hg.2.2.2 c, hkc c, mul_zero, add_zero]
  · have h1 : V D (fun e => g e + t * k e) = V D g + t * V D k := by
      simp only [V, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [h1]
    nlinarith
  · refine card_lt_card ((ssubset_iff_of_subset fun e he => ?_).2 ⟨e0, ?_, ?_⟩)
    · simp only [supp, mem_filter, mem_univ, true_and] at he ⊢
      intro hge
      exact he (by rw [hge, hk0 e hge]; ring)
    · simp only [supp, mem_filter, mem_univ, true_and]
      intro hge
      exact hk.ne (hk0 e0 hge)
    · simp only [supp, mem_filter, mem_univ, true_and, not_not]
      rw [ht_def, div_neg, neg_mul, div_mul_cancel₀ _ hk.ne]
      ring

/-- Extension by zero of a weight on a set of cells. -/
noncomputable def extendL (s : Finset Cell) : (s → ℝ) →ₗ[ℝ] (Cell → ℝ) where
  toFun h e := if he : e ∈ s then h ⟨e, he⟩ else 0
  map_add' h h' := by
    ext e
    by_cases he : e ∈ s <;> simp [he]
  map_smul' r h := by
    ext e
    by_cases he : e ∈ s <;> simp [he]

/-- Seven of the nine slice sums; the other two follow from the total. -/
noncomputable def sliceL : (Cell → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) where
  toFun k := (fun a => ∑ b, ∑ c, k (a, b, c), fun b => ∑ a, ∑ c, k (a, b.castSucc, c),
    fun c => ∑ a, ∑ b, k (a, b, c.castSucc))
  map_add' k k' := by
    ext <;> simp [sum_add_distrib]
  map_smul' r k := by
    ext <;> simp [mul_sum]

/-- A set of more than seven cells carries a nonzero weight with all slice sums zero. -/
theorem exists_kernel (s : Finset Cell) (hs : 7 < s.card) :
    ∃ k : Cell → ℝ, (∀ e, e ∉ s → k e = 0) ∧ (∀ a, ∑ b, ∑ c, k (a, b, c) = 0) ∧
      (∀ b, ∑ a, ∑ c, k (a, b, c) = 0) ∧ (∀ c, ∑ a, ∑ b, k (a, b, c) = 0) ∧ ∃ e, k e ≠ 0 := by
  have hlt : Module.finrank ℝ ((Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) <
      Module.finrank ℝ (s → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_fin]
    omega
  obtain ⟨h, hker, hne⟩ :=
    (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := sliceL.comp (extendL s))
      hlt)
  have hz := LinearMap.mem_ker.1 hker
  set k := extendL s h with hk_def
  have hval : ∀ e (he : e ∈ s), k e = h ⟨e, he⟩ := fun e he => by
    simp [hk_def, extendL, he]
  have hrow : ∀ a, ∑ b, ∑ c, k (a, b, c) = 0 := fun a =>
    congrFun (congrArg Prod.fst hz) a
  have hcol2 : ∀ b : Fin 2, ∑ a, ∑ c, k (a, b.castSucc, c) = 0 := fun b =>
    congrFun (congrArg (fun p => p.2.1) hz) b
  have hcol3 : ∀ c : Fin 2, ∑ a, ∑ b, k (a, b, c.castSucc) = 0 := fun c =>
    congrFun (congrArg (fun p => p.2.2) hz) c
  have htot : ∑ a, ∑ b, ∑ c, k (a, b, c) = 0 := by simp only [hrow, sum_const_zero]
  refine ⟨k, fun e he => by simp [hk_def, extendL, he], hrow, fun b => ?_, fun c => ?_, ?_⟩
  · have h0 := hcol2 0
    have h1 := hcol2 1
    have ht : ∑ b, ∑ a, ∑ c, k (a, b, c) = 0 := by rw [sum_comm]; exact htot
    rw [Fin.sum_univ_three (fun b => ∑ a, ∑ c, k (a, b, c))] at ht
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
    fin_cases b
    · exact h0
    · exact h1
    · simp only [Fin.reduceFinMk, Fin.isValue]
      linarith
  · have h0 := hcol3 0
    have h1 := hcol3 1
    have ht : ∑ c, ∑ a, ∑ b, k (a, b, c) = 0 := by
      have : ∀ a, ∑ b, ∑ c, k (a, b, c) = ∑ c, ∑ b, k (a, b, c) := fun a => sum_comm
      rw [sum_comm]
      simp only [← this, htot]
    rw [Fin.sum_univ_three (fun c => ∑ a, ∑ b, k (a, b, c))] at ht
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
    fin_cases c
    · exact h0
    · exact h1
    · simp only [Fin.reduceFinMk, Fin.isValue]
      linarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact ⟨i.1, by rw [hval i.1 i.2]; exact hi⟩

/-- A plan with more than seven cells is not needed: there is one with no larger value and a
strictly smaller support. -/
theorem shrink (D : Cell → ℝ) {g : Cell → ℝ} (hg : IsPlan g) (h7 : 7 < (supp g).card) :
    ∃ g', IsPlan g' ∧ V D g' ≤ V D g ∧ (supp g').card < (supp g).card := by
  obtain ⟨k, hks, hka, hkb, hkc, hne⟩ := exists_kernel (supp g) h7
  have hk0 : ∀ e, g e = 0 → k e = 0 := fun e he =>
    hks e (by simp [supp, he])
  rcases le_total (V D k) 0 with hV | hV
  · exact reduce hg hk0 hka hkb hkc hne hV
  · refine reduce (k := -k) hg (fun e he => by simp [hk0 e he]) (fun a => ?_) (fun b => ?_)
      (fun c => ?_) (let ⟨e, he⟩ := hne; ⟨e, by simpa using he⟩) ?_
    · simp [hka a]
    · simp [hkb b]
    · simp [hkc c]
    · have : V D (-k) = -V D k := by simp [V, sum_neg_distrib]
      linarith

/-- Some optimal plan has at most seven cells. -/
theorem exists_optimal_card_le (D : Cell → ℝ) :
    ∃ g, IsPlan g ∧ (∀ g', IsPlan g' → V D g ≤ V D g') ∧ (supp g).card ≤ 7 := by
  obtain ⟨g0, hg0, hopt0⟩ := exists_optimal D
  suffices h : ∀ n g, IsPlan g → (∀ g', IsPlan g' → V D g ≤ V D g') → (supp g).card ≤ n →
      ∃ g, IsPlan g ∧ (∀ g', IsPlan g' → V D g ≤ V D g') ∧ (supp g).card ≤ 7 from
    h _ g0 hg0 hopt0 le_rfl
  intro n
  induction n with
  | zero => exact fun g hg hopt hc => ⟨g, hg, hopt, by omega⟩
  | succ n ih =>
    intro g hg hopt hc
    by_cases h7 : (supp g).card ≤ 7
    · exact ⟨g, hg, hopt, h7⟩
    · obtain ⟨g', hg', hV, hlt⟩ := shrink D hg (by omega)
      exact ih g' hg' (fun g'' h'' => hV.trans (hopt g'' h'')) (by omega)

end BarycenterSupport
