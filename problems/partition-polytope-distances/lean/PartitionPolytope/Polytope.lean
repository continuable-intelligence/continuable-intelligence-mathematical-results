import PartitionPolytope.Peel

/-!
# The edges of the partition polytope

`edge_iff`: the segment between the incidence matrices of two different partitions of the same
shape is a face of the partition polytope if and only if one partition is obtained from the other
by one cyclic exchange. So `exchangeGraph`, restricted to one shape, is the graph of the polytope
on these vertices.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Finset

variable {α β : Type*} [Fintype α] [DecidableEq β] [Fintype β] {p q : α → β}

/-- The partition polytope with cluster sizes `κ` (Section 1.1 of the source). -/
def partitionPolytope (α : Type*) [Fintype α] {β : Type*} [Fintype β] (κ : β → ℕ) :
    Set (β → α → ℝ) :=
  {y | (∀ v, ∑ j, y v j = κ v) ∧ (∀ j, ∑ v, y v j = 1) ∧ ∀ v j, 0 ≤ y v j}

omit [Fintype α] [Fintype β] in
/-- The incidence matrix of a partition. -/
def incidence (p : α → β) : β → α → ℝ := fun v j => if p j = v then 1 else 0

theorem incidence_mem (p : α → β) : incidence p ∈ partitionPolytope α (shape p) := by
  refine ⟨fun v => ?_, fun j => ?_, fun v j => ?_⟩
  · simp [incidence, shape]
  · simp [incidence]
  · unfold incidence
    split_ifs <;> norm_num

omit [DecidableEq β] in
theorem convex_partitionPolytope (κ : β → ℕ) : Convex ℝ (partitionPolytope α κ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v => ?_, fun j => ?_, fun v j => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx.1 v, hy.1 v, ← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx.2.1 j, hy.2.1 j, mul_one, mul_one, hab]
  · exact add_nonneg (mul_nonneg ha (hx.2.2 v j)) (mul_nonneg hb (hy.2.2 v j))

omit [Fintype α] [Fintype β] in
theorem incidence_injective : Function.Injective (incidence : (α → β) → β → α → ℝ) := by
  intro p q h
  funext j
  by_contra hne
  have h1 := congrFun (congrFun h (p j)) j
  rw [incidence, incidence, if_pos rfl, if_neg (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- The vertices: an incidence matrix is an extreme point. -/
theorem incidence_mem_extremePoints (p : α → β) :
    incidence p ∈ (partitionPolytope α (shape p)).extremePoints ℝ := by
  refine ⟨incidence_mem p, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hx⟩
  have hzero : ∀ v j, v ≠ p j → x₁ v j = 0 := by
    intro v j hv
    have e := congrFun (congrFun hx v) j
    rw [incidence, if_neg hv.symm] at e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    have n1 := mul_nonneg ha.le (hx₁.2.2 v j)
    have n2 := mul_nonneg hb.le (hx₂.2.2 v j)
    have n3 : a * x₁ v j = 0 := by linarith
    exact (mul_eq_zero.1 n3).resolve_left ha.ne'
  funext v j
  rw [incidence]
  split_ifs with hv
  · subst hv
    rw [← hx₁.2.1 j]
    exact (Finset.sum_eq_single (p j) (fun v _ hv => hzero v j hv)
      fun h => absurd (Finset.mem_univ _) h).symm
  · exact hzero v j (Ne.symm hv)

/-- The partition polytope is the convex hull of the incidence matrices (by the theorem of
Birkhoff: every cluster is split into as many rows as it has items). -/
theorem partitionPolytope_eq_convexHull (p : α → β) :
    partitionPolytope α (shape p) =
      convexHull ℝ (incidence '' {q : α → β | shape q = shape p}) := by
  classical
  refine Set.Subset.antisymm (fun y hy => ?_) (convexHull_min ?_ (convex_partitionPolytope _))
  · let k : β → ℝ := fun v => (shape p v : ℝ)
    have hk0 : ∀ i, k (p i) ≠ 0 := by
      intro i
      refine Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i, ?_⟩).ne'
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩
    let Y : Matrix α α ℝ := fun i j => y (p i) j / k (p i)
    have hfib : ∀ v j, ∑ i with p i = v, Y i j = y v j := by
      intro v j
      have e : ∑ i with p i = v, Y i j = ∑ i with p i = v, y v j / k v :=
        Finset.sum_congr rfl fun i hi => by rw [← (Finset.mem_filter.1 hi).2]
      rw [e, Finset.sum_const, nsmul_eq_mul]
      change k v * (y v j / k v) = y v j
      by_cases hv : k v = 0
      · have h0 : ∑ j, y v j = 0 := (hy.1 v).trans hv
        rw [hv, zero_mul]
        exact ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hy.2.2 v j).1 h0 j
          (Finset.mem_univ j)).symm
      · exact mul_div_cancel₀ _ hv
    have hY : Y ∈ doublyStochastic ℝ α := by
      refine mem_doublyStochastic_iff_sum.2 ⟨fun i j => div_nonneg (hy.2.2 _ _) (Nat.cast_nonneg _),
        fun i => ?_, fun j => ?_⟩
      · change ∑ j, y (p i) j / k (p i) = 1
        rw [← Finset.sum_div, hy.1]
        exact div_self (hk0 i)
      · rw [← hy.2.1 j, ← Finset.sum_fiberwise univ p fun i => Y i j]
        exact Finset.sum_congr rfl fun v _ => hfib v j
    obtain ⟨w, hw0, hw1, hwY⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hY
    have hsum : y = ∑ σ : Equiv.Perm α, w σ • incidence (p ∘ ⇑σ⁻¹) := by
      funext v j
      rw [← hfib v j, ← hwY]
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.smul_sum]
      congr 1
      simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
        Option.mem_some_iff, incidence, Function.comp_apply]
      have e : ∀ i, (σ i = j) ↔ (i = σ⁻¹ j) := fun i => (Equiv.eq_symm_apply σ).symm
      simp only [e]
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun σ _ => hw0 σ) hw1 fun σ _ => ?_
    refine subset_convexHull ℝ _ ⟨_, ?_, rfl⟩
    funext v
    exact Finset.card_equiv σ⁻¹ fun j => by simp
  · rintro _ ⟨q, hq, rfl⟩
    rw [← (show shape q = shape p from hq)]
    exact incidence_mem q

/-- The vertices of the partition polytope are the incidence matrices of its partitions. -/
theorem extremePoints_partitionPolytope (p : α → β) :
    (partitionPolytope α (shape p)).extremePoints ℝ =
      incidence '' {q : α → β | shape q = shape p} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [partitionPolytope_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨q, hq, rfl⟩
    rw [← (show shape q = shape p from hq)]
    exact incidence_mem_extremePoints q

/-- An extreme segment is a cyclic exchange. -/
theorem move_of_isExtreme (hs : shape p = shape q) (hpq : p ≠ q)
    (h : IsExtreme ℝ (partitionPolytope α (shape p)) (segment ℝ (incidence p) (incidence q))) :
    Move p q := by
  classical
  obtain ⟨π, hb, h1, h2, h3⟩ := exists_layer (κ := maxOutDegree p q - 1) hs fun v => by
    have := Finset.le_sup (f := outDegree p q) (Finset.mem_univ v)
    unfold maxOutDegree
    omega
  obtain ⟨j₀, hj₀⟩ : ∃ j, π j ≠ j := by
    by_contra hcon
    push Not at hcon
    have hπ : p ∘ π = p := funext fun j => by rw [Function.comp_apply, hcon j]
    rw [hπ] at h3
    have hle : maxOutDegree p q ≤ maxOutDegree p q - 1 := Finset.sup_le fun v _ => h3 v
    have hz : maxOutDegree p q = 0 := by omega
    refine hpq (funext fun j => ?_)
    by_contra hc
    have hpos : 0 < outDegree p q (p j) := Finset.card_pos.2
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl, fun h => hc h.symm⟩⟩
    have := Finset.le_sup (f := outDegree p q) (Finset.mem_univ (p j))
    unfold maxOutDegree at hz
    omega
  set c := π.cycleOf j₀ with hc
  have hcyc : c.IsCycle := π.isCycle_cycleOf hj₀
  have hcπ : ∀ j, c j ≠ j → c j = π j := fun j hj => by
    have hsame : π.SameCycle j₀ j := by
      by_contra hns
      exact hj (π.cycleOf_apply_of_not_sameCycle hns)
    exact hsame.cycleOf_apply
  have hπm : ∀ j, c j ≠ j → π j ≠ j := fun j hj => by
    rw [← hcπ j hj]
    exact hj
  have hcj : c j₀ ≠ j₀ := by
    rw [hc, π.cycleOf_apply_self]
    exact hj₀
  have hbc : Balanced p c := hb.mono hπm
  have hpc : ∀ j, c j ≠ j → p (c j) = q j := fun j hj => by
    rw [hcπ j hj]
    exact h2 j (hπm j hj)
  let q' : α → β := fun j => if c j = j then q j else p j
  have hsum : ∀ v j, incidence (p ∘ c) v j + incidence q' v j =
      incidence p v j + incidence q v j := by
    intro v j
    by_cases hj : c j = j
    · simp [incidence, q', hj]
    · have h4 := hpc j hj
      simp [incidence, q', hj, h4, add_comm]
  have hshape : shape (p ∘ c) = shape p := by
    funext v
    exact Finset.card_equiv c fun j => by simp
  have hm1 : incidence (p ∘ c) ∈ partitionPolytope α (shape p) := by
    rw [← hshape]
    exact incidence_mem _
  have hmq : incidence q ∈ partitionPolytope α (shape p) := by
    rw [hs]
    exact incidence_mem _
  have hm2 : incidence q' ∈ partitionPolytope α (shape p) := by
    refine ⟨fun v => ?_, (incidence_mem q').2.1, (incidence_mem q').2.2⟩
    have e : ∑ j, (incidence (p ∘ c) v j + incidence q' v j) =
        ∑ j, (incidence p v j + incidence q v j) :=
      Finset.sum_congr rfl fun j _ => hsum v j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hm1.1 v, (incidence_mem p).1 v,
      hmq.1 v] at e
    linarith
  have hx : (1 / 2 : ℝ) • incidence p + (1 / 2 : ℝ) • incidence q ∈
      segment ℝ (incidence p) (incidence q) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hx' : (1 / 2 : ℝ) • incidence p + (1 / 2 : ℝ) • incidence q ∈
      openSegment ℝ (incidence (p ∘ c)) (incidence q') := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext v j
    have := hsum v j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨a, b, -, -, hab, hseg⟩ := h.left_mem_of_mem_openSegment hm1 hm2 hx hx'
  have hne : p j₀ ≠ q j₀ := h1 j₀ hj₀
  have ha : a = 0 := by
    have e := congrFun (congrFun hseg (p j₀)) j₀
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, incidence, Function.comp_apply,
      hpc j₀ hcj, if_neg hne.symm, if_true] at e
    linarith
  have hb1 : b = 1 := by linarith
  rw [ha, hb1, zero_smul, one_smul, zero_add] at hseg
  exact ⟨c, hcyc, hbc, incidence_injective hseg⟩

/-- A cyclic exchange gives an extreme segment. -/
theorem isExtreme_of_move (hm : Move p q) :
    IsExtreme ℝ (partitionPolytope α (shape p)) (segment ℝ (incidence p) (incidence q)) := by
  classical
  obtain ⟨τ, hτ, hb, rfl⟩ := hm
  have hshape : shape (p ∘ τ) = shape p := by
    funext v
    exact Finset.card_equiv τ fun j => by simp
  have hmem : incidence (p ∘ τ) ∈ partitionPolytope α (shape p) := by
    rw [← hshape]
    exact incidence_mem _
  refine ⟨(convex_partitionPolytope _).segment_subset (incidence_mem p) hmem, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ x ⟨a, b, ha, hb', hab, hx⟩ ⟨a', b', ha', hb'', hab', hx'⟩
  have hmoved : ∀ j, τ j ≠ j → τ (τ j) ≠ τ j := fun j hj h => hj (τ.injective h)
  have hpne : ∀ j, τ j ≠ j → p (τ j) ≠ p j := fun j hj h => hj (hb (hmoved j hj) hj h)
  -- the support of `x₁`
  have hsupp : ∀ v j, v ≠ p j → v ≠ p (τ j) → x₁ v j = 0 := by
    intro v j h1 h2
    have e : x v j = 0 := by
      rw [← hx]
      simp [incidence, h1.symm, h2.symm]
    rw [← hx'] at e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    have n1 := mul_nonneg ha'.le (hx₁.2.2 v j)
    have n2 := mul_nonneg hb''.le (hx₂.2.2 v j)
    have n3 : a' * x₁ v j = 0 := by linarith
    exact (mul_eq_zero.1 n3).resolve_left ha'.ne'
  have hfixed : ∀ j, τ j = j → x₁ (p j) j = 1 := by
    intro j hj
    rw [← hx₁.2.1 j]
    refine (Finset.sum_eq_single (p j) (fun v _ hv => hsupp v j hv (by rwa [hj])) ?_).symm
    exact fun h => absurd (Finset.mem_univ _) h
  have hpair : ∀ j, τ j ≠ j → x₁ (p j) j + x₁ (p (τ j)) j = 1 := by
    intro j hj
    rw [← hx₁.2.1 j]
    refine (Finset.sum_eq_add (p j) (p (τ j)) (hpne j hj).symm
      (fun v _ hv => hsupp v j hv.1 hv.2) ?_ ?_).symm <;>
    exact fun h => absurd (Finset.mem_univ _) h
  -- the coefficient is constant along the cycle
  have hconst : ∀ j, τ j ≠ j → x₁ (p (τ j)) (τ j) = x₁ (p j) j := by
    intro j hj
    have hzero : ∑ i, (x₁ (p (τ j)) i - incidence p (p (τ j)) i) = 0 := by
      rw [Finset.sum_sub_distrib, hx₁.1, (incidence_mem p).1, sub_self]
    rw [Finset.sum_eq_add (τ j) j hj ?_ (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)] at hzero
    · have h4 := hpair j hj
      rw [incidence, incidence, if_pos rfl, if_neg (hpne j hj).symm] at hzero
      linarith
    · rintro i - ⟨hi1, hi2⟩
      rw [incidence]
      by_cases hi : τ i = i
      · by_cases hv : p i = p (τ j)
        · rw [if_pos hv, ← hv, hfixed i hi, sub_self]
        · rw [if_neg hv, hsupp _ i (Ne.symm hv) (by rw [hi]; exact Ne.symm hv), sub_self]
      · have hv : p i ≠ p (τ j) := fun h => hi1 (hb hi (hmoved j hj) h)
        have hv' : p (τ i) ≠ p (τ j) := fun h =>
          hi2 (τ.injective (hb (hmoved i hi) (hmoved j hj) h))
        rw [if_neg hv, hsupp _ i (Ne.symm hv) (Ne.symm hv'), sub_self]
  obtain ⟨j₀, hj₀, hall⟩ := hτ
  have hpow : ∀ i : ℕ, τ ((τ ^ i) j₀) ≠ (τ ^ i) j₀ ∧
      x₁ (p ((τ ^ i) j₀)) ((τ ^ i) j₀) = x₁ (p j₀) j₀ := by
    intro i
    induction i with
    | zero => exact ⟨by simpa using hj₀, by simp⟩
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨hmoved _ ih.1, (hconst _ ih.1).trans ih.2⟩
  have hval : ∀ j, τ j ≠ j → x₁ (p j) j = x₁ (p j₀) j₀ := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := (hall hj).exists_pow_eq'
    exact (hpow i).2
  have ht0 := hx₁.2.2 (p j₀) j₀
  have ht1 := hpair j₀ hj₀
  have ht2 := hx₁.2.2 (p (τ j₀)) j₀
  refine ⟨x₁ (p j₀) j₀, 1 - x₁ (p j₀) j₀, ht0, by linarith, by ring, ?_⟩
  funext v j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, incidence, Function.comp_apply]
  by_cases hj : τ j = j
  · by_cases hv : p j = v
    · have hv' : p (τ j) = v := by rw [hj, hv]
      rw [if_pos hv, if_pos hv', ← hv, hfixed j hj]
      ring
    · have hv' : p (τ j) ≠ v := by rwa [hj]
      rw [if_neg hv, if_neg hv', hsupp v j (Ne.symm hv) (Ne.symm hv')]
      ring
  · have h5 := hval j hj
    have h6 := hpair j hj
    by_cases hv : p j = v
    · subst hv
      rw [if_pos rfl, if_neg (hpne j hj), h5]
      ring
    · by_cases hv' : p (τ j) = v
      · subst hv'
        rw [if_neg hv, if_pos rfl]
        linarith
      · rw [if_neg hv, if_neg hv', hsupp v j (Ne.symm hv) (Ne.symm hv')]
        ring

/-- Two different partitions of the same shape are joined by an edge of the partition polytope if
and only if one is obtained from the other by one cyclic exchange. -/
theorem edge_iff (hs : shape p = shape q) (hpq : p ≠ q) :
    IsExtreme ℝ (partitionPolytope α (shape p)) (segment ℝ (incidence p) (incidence q)) ↔
      Move p q :=
  ⟨move_of_isExtreme hs hpq, isExtreme_of_move⟩

end PartitionPolytope
