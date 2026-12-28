import RotaBinary.KFreeWindow

/-!
# Frames adapted to a half-dimensional subspace

Let `V = 𝔽₂^(2a+2)` and let `W` be the span of its first `a + 1` coordinates. A frame of `2a + 1`
bases of `V` is adapted to `W` when every row holds `a + 1` vectors of `W`: in its own order the
row is a block upper-triangular matrix `[[P, X], [0, Q]]`, `P` its part in `W` and `Q` its part in
`V / W`, read in the last `a + 1` coordinates (`headMap`, `tailMap`).

* `exists_columnNormal_of_blockTriangular`: with `R2' a`, every frame adapted to `W` has a
  placement with linearly independent column normals. The last `a` rows put their vectors of `W`
  in the first `a + 1` columns by `R2' a` on their parts in `W`, and their other vectors in the
  last `a + 1` columns by `R2' a` on their parts in `V / W`; the first `a + 1` rows put their
  vectors of `W` in the last columns and their other vectors in the first columns, both by
  `VectorStatementAt (a + 1)`. A column among the first meets `W` in a hyperplane of `W`, a
  column among the last contains `W`: the normal matrix is block triangular, and its off-diagonal
  block is whatever the columns ask.
* `exists_columnNormal_of_blockTriangular_mulVec`: the same for every frame that an invertible
  change of coordinates makes adapted to `W`.
* `exists_columnNormal_blockTriangular_two`, `exists_columnNormal_blockTriangular_three`: `R2' 5`
  on the frames of five bases of `𝔽₂⁶` adapted to one subspace of dimension three, `R2' 7` on
  the frames of seven bases of `𝔽₂⁸` adapted to one subspace of dimension four.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset Submodule

/-- The first `a + 1` coordinates of `𝔽₂^(2a+2)`. -/
def headMap (a : ℕ) : (Fin (a + 1 + a + 1) → ZMod 2) →ₗ[ZMod 2] (Fin (a + 1) → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2)
    (fun s : Fin (a + 1) => (Fin.castAdd (a + 1) s : Fin (a + 1 + a + 1)))

/-- The last `a + 1` coordinates of `𝔽₂^(2a+2)`. -/
def tailMap (a : ℕ) : (Fin (a + 1 + a + 1) → ZMod 2) →ₗ[ZMod 2] (Fin (a + 1) → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2)
    (fun s : Fin (a + 1) => (Fin.natAdd (a + 1) s : Fin (a + 1 + a + 1)))

theorem headMap_apply {a : ℕ} (x : Fin (a + 1 + a + 1) → ZMod 2) (s : Fin (a + 1)) :
    headMap a x s = x (Fin.castAdd (a + 1) s) := rfl

theorem tailMap_apply {a : ℕ} (x : Fin (a + 1 + a + 1) → ZMod 2) (s : Fin (a + 1)) :
    tailMap a x s = x (Fin.natAdd (a + 1) s) := rfl

/-- A vector with both parts zero is zero. -/
theorem eq_zero_of_headMap_tailMap {a : ℕ} {x : Fin (a + 1 + a + 1) → ZMod 2}
    (h1 : headMap a x = 0) (h2 : tailMap a x = 0) : x = 0 := by
  funext k
  induction k using Fin.addCases (m := a + 1) (n := a + 1) with
  | left s => exact congrFun h1 s
  | right s => exact congrFun h2 s

/-- **A row adapted to `W`.** Its vectors in `W` read in the first coordinates, and its other
vectors read in the last coordinates, are two bases of `𝔽₂^(a+1)`. -/
theorem blockTriangular_row {a : ℕ} (v : Fin (a + 1 + a + 1) → Fin (a + 1 + a + 1) → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) (π : Equiv.Perm (Fin (a + 1 + a + 1)))
    (hW : ∀ t : Fin (a + 1), tailMap a (v (π (Fin.castAdd (a + 1) t))) = 0) :
    LinearIndependent (ZMod 2) (fun t : Fin (a + 1) => headMap a (v (π (Fin.castAdd (a + 1) t)))) ∧
      LinearIndependent (ZMod 2)
        (fun t : Fin (a + 1) => tailMap a (v (π (Fin.natAdd (a + 1) t)))) := by
  have hs : LinearIndependent (ZMod 2)
      (Sum.elim (fun t : Fin (a + 1) => v (π (Fin.castAdd (a + 1) t)))
        (fun t : Fin (a + 1) => v (π (Fin.natAdd (a + 1) t)))) := by
    have h1 := hv.comp (fun s : Fin (a + 1) ⊕ Fin (a + 1) =>
      π (finSumFinEquiv (m := a + 1) (n := a + 1) s))
      (π.injective.comp finSumFinEquiv.injective)
    convert h1 using 1
    funext s
    rcases s with t | t <;> simp
  obtain ⟨hl0, hr0, hd0⟩ := linearIndependent_sum.1 hs
  have hl : LinearIndependent (ZMod 2) (fun t : Fin (a + 1) => v (π (Fin.castAdd (a + 1) t))) :=
    hl0
  have hr : LinearIndependent (ZMod 2) (fun t : Fin (a + 1) => v (π (Fin.natAdd (a + 1) t))) :=
    hr0
  have hd : Disjoint
      (span (ZMod 2) (Set.range fun t : Fin (a + 1) => v (π (Fin.castAdd (a + 1) t))))
      (span (ZMod 2) (Set.range fun t : Fin (a + 1) => v (π (Fin.natAdd (a + 1) t)))) := hd0
  have hP : LinearIndependent (ZMod 2)
      (fun t : Fin (a + 1) => headMap a (v (π (Fin.castAdd (a + 1) t)))) := by
    rw [Fintype.linearIndependent_iff] at hl ⊢
    intro g hg
    refine hl g (eq_zero_of_headMap_tailMap ?_ ?_)
    · rw [map_sum]
      simpa only [map_smul] using hg
    · rw [map_sum]
      simp only [map_smul, hW, smul_zero, Finset.sum_const_zero]
  refine ⟨hP, ?_⟩
  rw [Fintype.linearIndependent_iff] at hr ⊢
  intro g hg
  set y : Fin (a + 1 + a + 1) → ZMod 2 :=
    ∑ t : Fin (a + 1), g t • v (π (Fin.natAdd (a + 1) t)) with hy
  have hspan := hP.span_eq_top_of_card_eq_finrank (by simp)
  obtain ⟨α, hα⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).1
    (hspan ▸ Submodule.mem_top : headMap a y ∈ span (ZMod 2) (Set.range
      fun t : Fin (a + 1) => headMap a (v (π (Fin.castAdd (a + 1) t)))))
  set x : Fin (a + 1 + a + 1) → ZMod 2 := ∑ t, α t • v (π (Fin.castAdd (a + 1) t)) with hx
  have hxy : x = y := by
    have h0 : x + y = 0 := by
      refine eq_zero_of_headMap_tailMap ?_ ?_
      · rw [map_add, hx, map_sum]
        simp only [map_smul]
        rw [hα]
        exact CharTwo.add_self_eq_zero _
      · rw [map_add, hx, hy, map_sum, map_sum]
        simp only [map_smul, hW, smul_zero, Finset.sum_const_zero, zero_add]
        simpa only [map_smul] using hg
    rw [← sub_eq_zero, sub_eq_add_neg, CharTwo.neg_eq]
    exact h0
  have hy0 : y = 0 := by
    refine (Submodule.disjoint_def.1 hd) y ?_ ?_
    · rw [← hxy, hx]
      exact Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (subset_span (Set.mem_range_self t))
    · rw [hy]
      exact Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (subset_span (Set.mem_range_self t))
  exact hr g hy0

/-- An appended family whose first part is independent in the last coordinates and whose second
part lies in `W` and is independent in the first coordinates is independent. -/
theorem linearIndependent_append_tail_head {a m k : ℕ}
    (u : Fin m → Fin (a + 1 + a + 1) → ZMod 2) (w : Fin k → Fin (a + 1 + a + 1) → ZMod 2)
    (hw0 : ∀ j, tailMap a (w j) = 0)
    (hu : LinearIndependent (ZMod 2) fun i => tailMap a (u i))
    (hw : LinearIndependent (ZMod 2) fun j => headMap a (w j)) :
    LinearIndependent (ZMod 2) (Fin.append u w) := by
  rw [Fintype.linearIndependent_iff] at hu hw ⊢
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right] at hg
  have ht := congrArg (tailMap a) hg
  rw [map_add, map_sum, map_sum, map_zero] at ht
  simp only [map_smul, hw0, smul_zero, Finset.sum_const_zero, add_zero] at ht
  have hu0 := hu (fun i => g (Fin.castAdd k i)) ht
  have hh := congrArg (headMap a) hg
  rw [map_add, map_sum, map_sum, map_zero] at hh
  simp only [map_smul, hu0, zero_smul, map_zero, Finset.sum_const_zero, zero_add] at hh
  have hw1 := hw (fun j => g (Fin.natAdd m j)) hh
  intro i
  induction i using Fin.addCases with
  | left i => exact hu0 i
  | right j => exact hw1 j

/-- An appended family whose first part lies in `W` and is independent in the first coordinates
and whose second part is independent in the last coordinates is independent. -/
theorem linearIndependent_append_head_tail {a m k : ℕ}
    (u : Fin m → Fin (a + 1 + a + 1) → ZMod 2) (w : Fin k → Fin (a + 1 + a + 1) → ZMod 2)
    (hu0 : ∀ i, tailMap a (u i) = 0)
    (hu : LinearIndependent (ZMod 2) fun i => headMap a (u i))
    (hw : LinearIndependent (ZMod 2) fun j => tailMap a (w j)) :
    LinearIndependent (ZMod 2) (Fin.append u w) := by
  rw [Fintype.linearIndependent_iff] at hu hw ⊢
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right] at hg
  have ht := congrArg (tailMap a) hg
  rw [map_add, map_sum, map_sum, map_zero] at ht
  simp only [map_smul, hu0, smul_zero, Finset.sum_const_zero, zero_add] at ht
  have hw1 := hw (fun j => g (Fin.natAdd m j)) ht
  have hh := congrArg (headMap a) hg
  rw [map_add, map_sum, map_sum, map_zero] at hh
  simp only [map_smul, hw1, zero_smul, map_zero, Finset.sum_const_zero, add_zero] at hh
  have hu1 := hu (fun i => g (Fin.castAdd k i)) hh
  intro i
  induction i using Fin.addCases with
  | left i => exact hu1 i
  | right j => exact hw1 j

/-- In the span of an appended family whose first part lies in `W`, the last coordinates lie in
the span of the last coordinates of the second part. -/
theorem tailMap_mem_span_append {a m k : ℕ}
    (u : Fin m → Fin (a + 1 + a + 1) → ZMod 2) (w : Fin k → Fin (a + 1 + a + 1) → ZMod 2)
    (hu0 : ∀ i, tailMap a (u i) = 0) {z : Fin (a + 1 + a + 1) → ZMod 2}
    (hz : z ∈ span (ZMod 2) (Set.range (Fin.append u w))) :
    tailMap a z ∈ span (ZMod 2) (Set.range fun j => tailMap a (w j)) := by
  obtain ⟨g, rfl⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).1 hz
  rw [Fin.sum_univ_add, map_add, map_sum, map_sum]
  simp only [Fin.append_left, Fin.append_right, map_smul, hu0, smul_zero,
    Finset.sum_const_zero, zero_add]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (subset_span (Set.mem_range_self j))

/-- In the span of an appended family whose first part is independent in the last coordinates and
whose second part lies in `W`, a vector of `W` has its first coordinates in the span of the first
coordinates of the second part. -/
theorem headMap_mem_span_append {a m k : ℕ}
    (u : Fin m → Fin (a + 1 + a + 1) → ZMod 2) (w : Fin k → Fin (a + 1 + a + 1) → ZMod 2)
    (hw0 : ∀ j, tailMap a (w j) = 0)
    (hu : LinearIndependent (ZMod 2) fun i => tailMap a (u i))
    {z : Fin (a + 1 + a + 1) → ZMod 2} (hz0 : tailMap a z = 0)
    (hz : z ∈ span (ZMod 2) (Set.range (Fin.append u w))) :
    headMap a z ∈ span (ZMod 2) (Set.range fun j => headMap a (w j)) := by
  obtain ⟨g, rfl⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).1 hz
  rw [Fin.sum_univ_add] at hz0 ⊢
  simp only [Fin.append_left, Fin.append_right] at hz0 ⊢
  rw [map_add, map_sum, map_sum] at hz0
  simp only [map_smul, hw0, smul_zero, Finset.sum_const_zero, add_zero] at hz0
  have hg := (Fintype.linearIndependent_iff.1 hu) (fun i => g (Fin.castAdd k i)) hz0
  rw [map_add, map_sum, map_sum]
  simp only [map_smul, hg, zero_smul, map_zero, Finset.sum_const_zero, zero_add]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (subset_span (Set.mem_range_self j))


/-- **Equal grades.** With `R2' a`, every frame of `2a + 1` bases of `𝔽₂^(2a+2)` in which every
row holds `a + 1` vectors of the span `W` of the first `a + 1` coordinates has a placement with
linearly independent column normals. -/
theorem exists_columnNormal_of_blockTriangular {a : ℕ} (h : R2' a)
    (A : Fin (a + 1 + a) → Fin (a + 1 + a + 1) → Fin (a + 1 + a + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i))
    (π : Fin (a + 1 + a) → Equiv.Perm (Fin (a + 1 + a + 1)))
    (hW : ∀ i (t s : Fin (a + 1)),
      A i (π i (Fin.castAdd (a + 1) t)) (Fin.natAdd (a + 1) s) = 0) :
    ∃ σ : Fin (a + 1 + a) → Equiv.Perm (Fin (a + 1 + a + 1)),
      LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hW' : ∀ i (t : Fin (a + 1)), tailMap a (A i (π i (Fin.castAdd (a + 1) t))) = 0 :=
    fun i t => funext fun s => hW i t s
  have hrow := fun i => blockTriangular_row (A i) (hA i) (π i) (hW' i)
  obtain ⟨ρ, hρ⟩ := h (fun (j : Fin a) (t : Fin (a + 1)) =>
    headMap a (A (Fin.natAdd (a + 1) j) (π (Fin.natAdd (a + 1) j) (Fin.castAdd (a + 1) t))))
    fun j => (hrow _).1
  obtain ⟨ρ', hρ'⟩ := h (fun (j : Fin a) (t : Fin (a + 1)) =>
    tailMap a (A (Fin.natAdd (a + 1) j) (π (Fin.natAdd (a + 1) j) (Fin.natAdd (a + 1) t))))
    fun j => (hrow _).2
  obtain ⟨τ, hτ⟩ := vectorStatementAt_of_r2' h (fun (j : Fin (a + 1)) (t : Fin (a + 1)) =>
    headMap a (A (Fin.castAdd a j) (π (Fin.castAdd a j) (Fin.castAdd (a + 1) t))))
    fun j => (hrow _).1
  obtain ⟨τ', hτ'⟩ := vectorStatementAt_of_r2' h (fun (j : Fin (a + 1)) (t : Fin (a + 1)) =>
    tailMap a (A (Fin.castAdd a j) (π (Fin.castAdd a j) (Fin.natAdd (a + 1) t))))
    fun j => (hrow _).2
  rw [linearIndependent_columnNormal_iff] at hρ hρ'
  obtain ⟨σ, hσ1, hσ2, hσ3, hσ4⟩ : ∃ σ : Fin (a + 1 + a) → Equiv.Perm (Fin (a + 1 + a + 1)),
      (∀ (j c : Fin (a + 1)), σ (Fin.castAdd a j) (Fin.castAdd (a + 1) c) =
        π (Fin.castAdd a j) (Fin.natAdd (a + 1) (τ' j c))) ∧
      (∀ (j c : Fin (a + 1)), σ (Fin.castAdd a j) (Fin.natAdd (a + 1) c) =
        π (Fin.castAdd a j) (Fin.castAdd (a + 1) (τ j c))) ∧
      (∀ (j : Fin a) (c : Fin (a + 1)), σ (Fin.natAdd (a + 1) j) (Fin.castAdd (a + 1) c) =
        π (Fin.natAdd (a + 1) j) (Fin.castAdd (a + 1) (ρ j c))) ∧
      (∀ (j : Fin a) (c : Fin (a + 1)), σ (Fin.natAdd (a + 1) j) (Fin.natAdd (a + 1) c) =
        π (Fin.natAdd (a + 1) j) (Fin.natAdd (a + 1) (ρ' j c))) := by
    refine ⟨Fin.append (α := Equiv.Perm (Fin (a + 1 + a + 1)))
      (fun j => (finSumFinEquiv.symm.trans (((Equiv.sumCongr (τ' j) (τ j)).trans
        (Equiv.sumComm _ _)).trans finSumFinEquiv)).trans (π (Fin.castAdd a j)))
      (fun j => (finSumFinEquiv.symm.trans ((Equiv.sumCongr (ρ j) (ρ' j)).trans
        finSumFinEquiv)).trans (π (Fin.natAdd (a + 1) j))), ?_, ?_, ?_, ?_⟩
    · intro j c
      simp only [Fin.append_left, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl,
        finSumFinEquiv_apply_right]
    · intro j c
      simp only [Fin.append_left, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr,
        finSumFinEquiv_apply_left]
    · intro j c
      simp only [Fin.append_right, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
    · intro j c
      simp only [Fin.append_right, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  have hcolU : ∀ c : Fin (a + 1), (fun i => A i (σ i (Fin.castAdd (a + 1) c))) =
      Fin.append
        (fun j : Fin (a + 1) =>
          A (Fin.castAdd a j) (π (Fin.castAdd a j) (Fin.natAdd (a + 1) (τ' j c))))
        (fun j : Fin a =>
          A (Fin.natAdd (a + 1) j) (π (Fin.natAdd (a + 1) j) (Fin.castAdd (a + 1) (ρ j c)))) := by
    intro c
    funext i
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left, hσ1]
    | right j => rw [Fin.append_right, hσ3]
  have hcolL : ∀ c : Fin (a + 1), (fun i => A i (σ i (Fin.natAdd (a + 1) c))) =
      Fin.append
        (fun j : Fin (a + 1) =>
          A (Fin.castAdd a j) (π (Fin.castAdd a j) (Fin.castAdd (a + 1) (τ j c))))
        (fun j : Fin a =>
          A (Fin.natAdd (a + 1) j) (π (Fin.natAdd (a + 1) j) (Fin.natAdd (a + 1) (ρ' j c)))) := by
    intro c
    funext i
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left, hσ2]
    | right j => rw [Fin.append_right, hσ4]
  refine ⟨σ, (linearIndependent_columnNormal_iff A σ).2 ⟨fun c => ?_, fun z hz => ?_⟩⟩
  · induction c using Fin.addCases (m := a + 1) (n := a + 1) with
    | left c =>
      rw [hcolU c]
      exact linearIndependent_append_tail_head _ _ (fun j => hW' _ _) (hτ' c) (hρ.1 c)
    | right c =>
      rw [hcolL c]
      exact linearIndependent_append_head_tail _ _ (fun j => hW' _ _) (hτ c) (hρ'.1 c)
  · have hz0 : tailMap a z = 0 := hρ'.2 _ fun c => by
      have h1 := hz (Fin.natAdd (a + 1) c)
      rw [hcolL c] at h1
      exact tailMap_mem_span_append _ _ (fun j => hW' _ _) h1
    have hz1 : headMap a z = 0 := hρ.2 _ fun c => by
      have h1 := hz (Fin.castAdd (a + 1) c)
      rw [hcolU c] at h1
      exact headMap_mem_span_append _ _ (fun j => hW' _ _) (hτ' c) hz0 h1
    exact eq_zero_of_headMap_tailMap hz1 hz0

/-- **Equal grades after a change of coordinates.** If an invertible `P` sends every row of a
frame of `2a + 1` bases of `𝔽₂^(2a+2)` to a row adapted to `W`, `R2' a` places the frame. -/
theorem exists_columnNormal_of_blockTriangular_mulVec {a : ℕ} (h : R2' a)
    (A : Fin (a + 1 + a) → Fin (a + 1 + a + 1) → Fin (a + 1 + a + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i))
    (P : Matrix (Fin (a + 1 + a + 1)) (Fin (a + 1 + a + 1)) (ZMod 2)) (hP : P.det ≠ 0)
    (π : Fin (a + 1 + a) → Equiv.Perm (Fin (a + 1 + a + 1)))
    (hW : ∀ i (t s : Fin (a + 1)),
      (P *ᵥ A i (π i (Fin.castAdd (a + 1) t))) (Fin.natAdd (a + 1) s) = 0) :
    ∃ σ : Fin (a + 1 + a) → Equiv.Perm (Fin (a + 1 + a + 1)),
      LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hker : LinearMap.ker (Matrix.mulVecLin P) = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  obtain ⟨σ, hσ⟩ := exists_columnNormal_of_blockTriangular h (fun i k => P *ᵥ A i k)
    (fun i => (hA i).map' (Matrix.mulVecLin P) hker) π hW
  exact ⟨σ, linearIndependent_columnNormal_of_mulVec A σ P hP hσ⟩

/-- **`R2' 5` on the frames adapted to a subspace of dimension three**: five bases of `𝔽₂⁶`, each
holding three vectors of the span of the first three coordinates. -/
theorem exists_columnNormal_blockTriangular_two (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (π : Fin 5 → Equiv.Perm (Fin 6))
    (hW : ∀ i (t s : Fin 3), A i (π i (Fin.castAdd 3 t)) (Fin.natAdd 3 s) = 0) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  exists_columnNormal_of_blockTriangular r2'_two A hA π hW

/-- **`R2' 7` on the frames adapted to a subspace of dimension four**: seven bases of `𝔽₂⁸`, each
holding four vectors of the span of the first four coordinates. -/
theorem exists_columnNormal_blockTriangular_three (A : Fin 7 → Fin 8 → Fin 8 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (π : Fin 7 → Equiv.Perm (Fin 8))
    (hW : ∀ i (t s : Fin 4), A i (π i (Fin.castAdd 4 t)) (Fin.natAdd 4 s) = 0) :
    ∃ σ : Fin 7 → Equiv.Perm (Fin 8), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  exists_columnNormal_of_blockTriangular r2'_three A hA π hW

end RotaBinary
