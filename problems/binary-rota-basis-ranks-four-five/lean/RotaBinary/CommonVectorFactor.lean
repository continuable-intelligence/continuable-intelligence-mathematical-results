import RotaBinary.ColumnPairCoupling

/-!
# The factor law at a common vector

A vector `v` held by every row of a frame is placed by the rows in all columns of a placement but
at most one. Shifting the entries by multiples of `v` keeps the spans of the columns holding `v`
and moves the remaining column only modulo `v`, so the independence of the column normals depends
only on the rows modulo `v`.

* `linearIndependent_add_smul_self`: adding multiples of one member to the others keeps a family
  independent.
* **`linearIndependent_columnNormal_of_modCommon`** (the factor law): if `A` and `A'` hold `v` at
  the same slots and agree modulo `v`, a placement with independent column normals for `A` has
  independent column normals for `A'`.
* `exists_columnNormal_of_rows_eq`: rows that are one basis in any orders, by the cyclic placement
  `c ↦ c + (i + 1)` in the coordinates of the basis.
* **`exists_columnNormal_of_modCommon_rows_eq`**: every frame whose rows coincide modulo a common
  vector has a placement with independent column normals.
* **`endPairFrame_columnNormal`**, `endPairFrame_snoc_grid`: the end-pair frame, every `n ≥ 1`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Adding multiples of the member `x i0` to the other members keeps a family independent. -/
theorem linearIndependent_add_smul_self {ι K V : Type*} [Finite ι] [Field K]
    [AddCommGroup V] [Module K V] {x : ι → V} (hx : LinearIndependent K x) (i0 : ι)
    (δ : ι → K) (h0 : δ i0 = 0) : LinearIndependent K fun i => x i + δ i • x i0 := by
  classical
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hx ⊢
  intro l hl
  have hsum : ∑ i, (l i + if i = i0 then ∑ j, l j * δ j else 0) • x i = 0 := by
    rw [← hl]
    simp only [add_smul, smul_add, Finset.sum_add_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul, Finset.sum_smul]
  have hμ := hx _ hsum
  have hne : ∀ i, i ≠ i0 → l i = 0 := fun i hi => by
    simpa [hi] using hμ i
  have hs : ∑ j, l j * δ j = 0 := Finset.sum_eq_zero fun j _ => by
    by_cases hj : j = i0
    · rw [hj, h0, mul_zero]
    · rw [hne j hj, zero_mul]
  intro i
  by_cases hi : i = i0
  · have h := hμ i0
    rw [if_pos rfl, hs, add_zero] at h
    rw [hi]
    exact h
  · exact hne i hi

/-- **The factor law.** If `A` and `A'` hold `v` at the same slot of every row and agree
modulo `v`, a placement with independent column normals for `A` has independent column
normals for `A'`. -/
theorem linearIndependent_columnNormal_of_modCommon {n : ℕ}
    (A A' : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → ZMod 2)
    (κ : Fin n → Fin (n + 1)) (hκ : ∀ i, A i (κ i) = v) (hκ' : ∀ i, A' i (κ i) = v)
    (ε : Fin n → Fin (n + 1) → ZMod 2) (hε : ∀ i k, A' i k = A i k + ε i k • v)
    (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (h : LinearIndependent (ZMod 2) (columnNormal A σ)) :
    LinearIndependent (ZMod 2) (columnNormal A' σ) := by
  rw [linearIndependent_columnNormal_iff] at h ⊢
  obtain ⟨hind, htriv⟩ := h
  have hpv : ∀ i, A i (σ i ((σ i).symm (κ i))) = v := fun i => by
    rw [Equiv.apply_symm_apply, hκ]
  have hpv' : ∀ i, A' i (σ i ((σ i).symm (κ i))) = v := fun i => by
    rw [Equiv.apply_symm_apply, hκ']
  have hpinj : Function.Injective fun i => (σ i).symm (κ i) := by
    intro i i' hii'
    refine (hind ((σ i).symm (κ i))).injective ?_
    show A i (σ i ((σ i).symm (κ i))) = A i' (σ i' ((σ i).symm (κ i)))
    have e : (σ i).symm (κ i) = (σ i').symm (κ i') := hii'
    rw [hpv, e, hpv]
  have huniq : ∀ c1 c2 : Fin (n + 1), (∀ i, (σ i).symm (κ i) ≠ c1) →
      (∀ i, (σ i).symm (κ i) ≠ c2) → c1 = c2 := by
    intro c1 c2 h1 h2
    by_contra hne
    have hcard := Finset.card_le_card_of_injOn (fun i => (σ i).symm (κ i))
      (s := Finset.univ) (t := (Finset.univ.erase c1).erase c2)
      (fun i _ => Finset.mem_erase.2 ⟨h2 i, Finset.mem_erase.2 ⟨h1 i, Finset.mem_univ _⟩⟩)
      (fun i _ i' _ e => hpinj e)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin] at hcard
    have hv : (c1 : ℕ) ≠ c2 := fun e => hne (Fin.ext e)
    have := c1.isLt
    have := c2.isLt
    omega
  have hvS : ∀ c, (∃ i, (σ i).symm (κ i) = c) →
      v ∈ Submodule.span (ZMod 2) (Set.range fun i => A i (σ i c)) := by
    rintro c ⟨i0, rfl⟩
    rw [← hpv i0]
    exact Submodule.subset_span ⟨i0, rfl⟩
  have hle : ∀ c, (∃ i, (σ i).symm (κ i) = c) →
      Submodule.span (ZMod 2) (Set.range fun i => A' i (σ i c)) ≤
        Submodule.span (ZMod 2) (Set.range fun i => A i (σ i c)) := by
    intro c hc
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
    rw [SetLike.mem_coe, hε]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩)
      (Submodule.smul_mem _ _ (hvS c hc))
  have hexp : ∀ c (l : Fin n → ZMod 2), ∑ i, l i • A' i (σ i c) =
      ∑ i, l i • A i (σ i c) + (∑ i, l i * ε i (σ i c)) • v := by
    intro c l
    simp only [hε, smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_smul]
  have hother : ∀ c1, (∀ i, (σ i).symm (κ i) ≠ c1) → ∀ c, c ≠ c1 →
      ∃ i, (σ i).symm (κ i) = c := by
    intro c1 hc1 c hc
    by_contra h'
    simp only [not_exists] at h'
    exact hc (huniq c c1 h' hc1)
  have hmem : ∀ c (l : Fin n → ZMod 2),
      ∑ i, l i • A i (σ i c) ∈ Submodule.span (ZMod 2) (Set.range fun i => A i (σ i c)) :=
    fun c l => Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨fun c => ?_, fun z hz => ?_⟩
  · by_cases hc : ∃ i, (σ i).symm (κ i) = c
    · obtain ⟨i0, rfl⟩ := hc
      have e : (fun i => A' i (σ i ((σ i0).symm (κ i0)))) = fun i =>
          A i (σ i ((σ i0).symm (κ i0))) +
            (if i = i0 then 0 else ε i (σ i ((σ i0).symm (κ i0)))) •
              A i0 (σ i0 ((σ i0).symm (κ i0))) := by
        funext i
        by_cases hi : i = i0
        · subst hi
          rw [if_pos rfl, zero_smul, add_zero, hpv, hpv']
        · rw [if_neg hi, hpv, hε]
      rw [e]
      exact linearIndependent_add_smul_self (hind _) i0 _ (if_pos rfl)
    · simp only [not_exists] at hc
      rw [Fintype.linearIndependent_iff]
      intro l hl
      rw [hexp] at hl
      have hw : ∑ i, l i • A i (σ i c) = -((∑ i, l i * ε i (σ i c)) • v) :=
        eq_neg_of_add_eq_zero_left hl
      have hw0 : ∑ i, l i • A i (σ i c) = 0 := by
        refine htriv _ fun c' => ?_
        by_cases hcc : c' = c
        · rw [hcc]
          exact hmem c l
        · rw [hw]
          exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hvS c' (hother c hc c' hcc)))
      exact (Fintype.linearIndependent_iff.1 (hind c)) l hw0
  · by_cases hall : ∀ c, ∃ i, (σ i).symm (κ i) = c
    · exact htriv z fun c => hle c (hall c) (hz c)
    · simp only [not_forall, not_exists] at hall
      obtain ⟨c1, hc1⟩ := hall
      obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 (hz c1)
      rw [hexp] at hμ
      have hw0 : ∑ i, μ i • A i (σ i c1) = 0 := by
        refine htriv _ fun c' => ?_
        by_cases hcc : c' = c1
        · rw [hcc]
          exact hmem c1 μ
        · have hw : ∑ i, μ i • A i (σ i c1) = z - (∑ i, μ i * ε i (σ i c1)) • v :=
            eq_sub_of_add_eq hμ
          rw [hw]
          exact Submodule.sub_mem _ (hle c' (hother c1 hc1 c' hcc) (hz c'))
            (Submodule.smul_mem _ _ (hvS c' (hother c1 hc1 c' hcc)))
      have hμ0 := (Fintype.linearIndependent_iff.1 (hind c1)) μ hw0
      rw [← hμ]
      simp [hμ0]

/-- **Rows that are one basis in any orders.** The cyclic placement `c ↦ c + (i + 1)` in the
coordinates of the basis: column `c` holds the basis vectors at all indices but `c` and one more. -/
theorem exists_columnNormal_of_rows_eq {n : ℕ} (b : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (hb : LinearIndependent (ZMod 2) b) (π : Fin n → Equiv.Perm (Fin (n + 1))) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)),
      LinearIndependent (ZMod 2) (columnNormal (fun i k => b (π i k)) σ) := by
  have hunit : IsUnit (colMat b).det := isUnit_iff_ne_zero.2 (det_colMat_ne_zero hb)
  have hcoord : ∀ k, (colMat b)⁻¹ *ᵥ b k = Pi.single k 1 := fun k => by
    rw [← colMat_mulVec_single b k, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec]
  have hval : ∀ (i : Fin n) c, b (π i (((Equiv.addRight i.succ).trans (π i).symm) c)) =
      b (c + i.succ) := fun i c => by
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.apply_symm_apply]
  refine ⟨fun i => (Equiv.addRight i.succ).trans (π i).symm,
    (linearIndependent_columnNormal_iff_coord _ _).2
      ⟨fun c => ?_, (colMat b)⁻¹, (Matrix.isUnit_nonsing_inv_det _ hunit).ne_zero,
        fun i c => ?_⟩⟩
  · simp only [hval]
    have hinj : Function.Injective fun i : Fin n => c + i.succ := fun i i' e =>
      Fin.succ_injective _ (add_left_cancel (show c + i.succ = c + i'.succ from e))
    exact hb.comp _ hinj
  · simp only [hval]
    rw [hcoord, Pi.single_apply, if_neg]
    intro e
    have e' : c + i.succ = c + 0 := e.symm.trans (add_zero c).symm
    exact Fin.succ_ne_zero i (add_left_cancel e')

/-- **Rows equal modulo a common vector.** If every row of `A` is, modulo a vector `v` held by
every row at the slot `κ i`, one basis `b` in some order, then some placement has independent
column normals. -/
theorem exists_columnNormal_of_modCommon_rows_eq {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (b : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (hb : LinearIndependent (ZMod 2) b) (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (v : Fin (n + 1) → ZMod 2) (κ : Fin n → Fin (n + 1)) (hκ : ∀ i, A i (κ i) = v)
    (hbκ : ∀ i, b (π i (κ i)) = v) (ε : Fin n → Fin (n + 1) → ZMod 2)
    (hε : ∀ i k, A i k = b (π i k) + ε i k • v) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨σ, hσ⟩ := exists_columnNormal_of_rows_eq b hb π
  exact ⟨σ, linearIndependent_columnNormal_of_modCommon _ A v κ hbκ hκ ε hε σ hσ⟩

/-- **The end-pair frame has a placement with independent column normals** for every `n ≥ 1`:
modulo `e_0 + e_n` every row is its row `0`. -/
theorem endPairFrame_columnNormal {n : ℕ} (hn : 1 ≤ n) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)),
      LinearIndependent (ZMod 2) (columnNormal (endPairFrame (n := n)) σ) := by
  have h0l := zero_ne_last_of_pos hn
  refine exists_columnNormal_of_modCommon_rows_eq endPairFrame
    (fun t => if t = Fin.last n then endPairVector n else Pi.single t 1)
    (linearIndependent_update_single (Fin.last n) (endPairVector n) (endPairVector_last hn))
    (fun i => Equiv.swap (endPairIndex i) (Fin.last n)) (endPairVector n) endPairIndex
    endPairFrame_common (fun i => by simp)
    (fun i k => if k = Fin.last n ∧ endPairIndex i ≠ Fin.last n then 1 else 0)
    (fun i k => ?_)
  show endPairFrame i k =
    (if Equiv.swap (endPairIndex i) (Fin.last n) k = Fin.last n then endPairVector n
      else Pi.single (Equiv.swap (endPairIndex i) (Fin.last n) k) 1) +
    (if k = Fin.last n ∧ endPairIndex i ≠ Fin.last n then (1 : ZMod 2) else 0) • endPairVector n
  by_cases hi : (i : ℕ) = 0
  · have hk : endPairIndex i = Fin.last n := by simp [endPairIndex, hi]
    rw [hk, Equiv.swap_self, Equiv.refl_apply,
      if_neg (show ¬(k = Fin.last n ∧ Fin.last n ≠ Fin.last n) from fun h => h.2 rfl), zero_smul,
      add_zero]
    simp only [endPairFrame, hk]
  · have hk : endPairIndex i = 0 := by simp [endPairIndex, hi]
    rw [hk]
    by_cases hk0 : k = 0
    · subst hk0
      rw [Equiv.swap_apply_left, if_pos rfl,
        if_neg (show ¬((0 : Fin (n + 1)) = Fin.last n ∧ (0 : Fin (n + 1)) ≠ Fin.last n) from
          fun h => h0l h.1), zero_smul, add_zero]
      simp only [endPairFrame, hk, ↓reduceIte]
    by_cases hkl : k = Fin.last n
    · subst hkl
      rw [Equiv.swap_apply_right, if_neg h0l,
        if_pos (show Fin.last n = Fin.last n ∧ (0 : Fin (n + 1)) ≠ Fin.last n from ⟨rfl, h0l⟩),
        one_smul]
      simp only [endPairFrame, hk, if_neg (Ne.symm h0l), endPairVector]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · rw [Equiv.swap_apply_of_ne_of_ne hk0 hkl, if_neg hkl,
        if_neg (show ¬(k = Fin.last n ∧ (0 : Fin (n + 1)) ≠ Fin.last n) from fun h => hkl h.1),
        zero_smul, add_zero]
      simp only [endPairFrame, hk, if_neg hk0]

/-- Every basis of `𝔽₂ⁿ⁺¹` as a last row completes the end-pair frame to a grid whose columns
are bases (`exists_matching_of_normals`). -/
theorem endPairFrame_snoc_grid {n : ℕ} (hn : 1 ≤ n) (b : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (hb : LinearIndependent (ZMod 2) b) :
    ∃ (σ : Fin n → Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin (n + 1))), ∀ c,
      LinearIndependent (ZMod 2) (Fin.snoc (α := fun _ => Fin (n + 1) → ZMod 2)
        (fun i => endPairFrame i (σ i c)) (b (τ c))) := by
  obtain ⟨σ, hσ⟩ := endPairFrame_columnNormal hn
  obtain ⟨τ, hτ⟩ := exists_matching_of_normals endPairFrame σ hσ b hb
  exact ⟨σ, τ, hτ⟩

end RotaBinary
