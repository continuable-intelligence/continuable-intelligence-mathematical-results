import RotaBinary.RaiseChain

/-!
# Frames triangular in one flag of equal grades

Grade the coordinates of `𝔽₂^(n+1)` by `e : Fin (n + 1) ≃ Fin (q + 1) × Fin (m + 1)`: the coordinate
`x` has level `(e x).1`, and `W_j` is the span of the coordinates of level at most `j`, a flag of
`q + 1` steps of dimension `m + 1`. A frame of `n` bases is triangular in this flag when every row,
in its own order `π i`, puts at the slot `e.symm (j, t)` a vector of `W_j`. The part at level `j`
(`levelPart`) of the `m + 1` vectors of level `j` of a row is then a basis of `𝔽₂^(m+1)`
(`graded_row`: the row is a block-triangular matrix, its determinant the product of the
determinants of its diagonal blocks).

* `coeff_eq_zero_of_graded`: in a family triangular in the flag whose members of each level have
  independent parts at that level, a combination vanishing at every coordinate of level at least
  `p` has zero coefficients on the members of level at least `p`.
* `exists_columnNormal_of_graded`: with `R2' m` and `n = m + q (m + 1)` (the labelling `eR` of
  the rows), every frame triangular in the flag has a placement with linearly independent column
  normals. The columns split into `q + 1` groups by the level `(e c).1`; the `m` rows `inl t` put
  their vectors of level `k` in the group `k` by `R2' m` on their parts at level `k`, and the
  `m + 1` rows `inr (s, t)` put their vectors of level `j` in the group `j + s + 1` by
  `VectorStatementAt (m + 1)` on their parts at level `j`. A column of the group `k` holds a
  basis at every level but `k` and a hyperplane at level `k`; a vector in all spans vanishes
  level by level from the top.
* `exists_columnNormal_of_graded_mulVec`: the same after an invertible change of coordinates.
* `exists_columnNormal_graded_three_two`: `R2' 5` on the frames of five bases of `𝔽₂⁶`
  triangular in the flag `2 < 4 < 6` of the coordinates.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset Submodule

/-- `R2'` in dimension two. -/
theorem r2'_one : R2' 1 :=
  r2'_succ_of_kFree (kFree_of_r2'_dvd r2'_zero (by norm_num) (by norm_num))

section Graded

variable {n q m : ℕ}

/-- The part at level `j` of a vector, the coordinates graded by `e`. -/
def levelPart (e : Fin (n + 1) ≃ Fin (q + 1) × Fin (m + 1)) (j : Fin (q + 1)) :
    (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) fun t => e.symm (j, t)

theorem levelPart_apply (e : Fin (n + 1) ≃ Fin (q + 1) × Fin (m + 1)) (j : Fin (q + 1))
    (x : Fin (n + 1) → ZMod 2) (t : Fin (m + 1)) : levelPart e j x t = x (e.symm (j, t)) :=
  rfl

/-- **Descent through the levels.** For a family triangular in the flag whose members of each
level have independent parts at that level, a combination vanishing at every coordinate of level
at least `p` has zero coefficients on the members of level at least `p`. -/
theorem coeff_eq_zero_of_graded {ι : Type*} [Fintype ι]
    (e : Fin (n + 1) ≃ Fin (q + 1) × Fin (m + 1)) (ℓ : ι → Fin (q + 1))
    (u : ι → Fin (n + 1) → ZMod 2) (hT : ∀ i x, ℓ i < (e x).1 → u i x = 0)
    (hI : ∀ (j : Fin (q + 1)) (g : ι → ZMod 2), (∀ i, ℓ i ≠ j → g i = 0) →
      ∑ i, g i • levelPart e j (u i) = 0 → ∀ i, g i = 0)
    (g : ι → ZMod 2) (p : ℕ) (hz : ∀ x, p ≤ ((e x).1 : ℕ) → (∑ i, g i • u i) x = 0) :
    ∀ i, p ≤ (ℓ i : ℕ) → g i = 0 := by
  classical
  have key : ∀ k : ℕ, ∀ i, p ≤ (ℓ i : ℕ) → q + 1 ≤ (ℓ i : ℕ) + k → g i = 0 := by
    intro k
    induction k with
    | zero =>
      intro i _ hi
      have := (ℓ i).isLt
      omega
    | succ k ih =>
      intro i hpi hi
      by_cases hk : q + 1 ≤ (ℓ i : ℕ) + k
      · exact ih i hpi hk
      · have hsum : ∀ t, ∑ i', g i' * u i' (e.symm (ℓ i, t)) = 0 := fun t => by
          have h0 := hz (e.symm (ℓ i, t)) (by rw [Equiv.apply_symm_apply]; exact hpi)
          rw [Finset.sum_apply] at h0
          simpa only [Pi.smul_apply, smul_eq_mul] using h0
        have hs : ∑ i', (if ℓ i' = ℓ i then g i' else 0) • levelPart e (ℓ i) (u i') = 0 := by
          funext t
          rw [Pi.zero_apply, Finset.sum_apply]
          refine (Finset.sum_congr rfl fun i' _ => ?_).trans (hsum t)
          rw [Pi.smul_apply, levelPart_apply, smul_eq_mul]
          by_cases h1 : ℓ i' = ℓ i
          · rw [if_pos h1]
          · rw [if_neg h1, zero_mul]
            rcases lt_or_gt_of_ne h1 with h2 | h2
            · rw [hT i' _ (by rw [Equiv.apply_symm_apply]; exact h2), mul_zero]
            · have h3 := Fin.lt_def.1 h2
              rw [ih i' (by omega) (by omega), zero_mul]
        have h0 := hI (ℓ i) (fun i' => if ℓ i' = ℓ i then g i' else 0)
          (fun i' hi' => if_neg hi') hs i
        simpa using h0
  exact fun i hi => key (q + 1) i hi (by omega)

/-- A family triangular in the flag with independent parts at each level is independent. -/
theorem linearIndependent_of_graded {ι : Type*} [Fintype ι]
    (e : Fin (n + 1) ≃ Fin (q + 1) × Fin (m + 1)) (ℓ : ι → Fin (q + 1))
    (u : ι → Fin (n + 1) → ZMod 2) (hT : ∀ i x, ℓ i < (e x).1 → u i x = 0)
    (hI : ∀ (j : Fin (q + 1)) (g : ι → ZMod 2), (∀ i, ℓ i ≠ j → g i = 0) →
      ∑ i, g i • levelPart e j (u i) = 0 → ∀ i, g i = 0) :
    LinearIndependent (ZMod 2) u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  exact coeff_eq_zero_of_graded e ℓ u hT hI g 0 (fun x _ => by rw [hg, Pi.zero_apply]) i
    (Nat.zero_le _)

/-- **The span law.** The part at level `j` of a combination vanishing above `j` is the
combination of the parts at level `j` of the members of level `j`. -/
theorem levelPart_sum_of_graded {ι : Type*} [Fintype ι]
    (e : Fin (n + 1) ≃ Fin (q + 1) × Fin (m + 1)) (ℓ : ι → Fin (q + 1))
    (u : ι → Fin (n + 1) → ZMod 2) (hT : ∀ i x, ℓ i < (e x).1 → u i x = 0)
    (hI : ∀ (j : Fin (q + 1)) (g : ι → ZMod 2), (∀ i, ℓ i ≠ j → g i = 0) →
      ∑ i, g i • levelPart e j (u i) = 0 → ∀ i, g i = 0)
    (g : ι → ZMod 2) (j : Fin (q + 1)) (hz : ∀ x, j < (e x).1 → (∑ i, g i • u i) x = 0) :
    levelPart e j (∑ i, g i • u i) =
      ∑ i, (if ℓ i = j then g i else 0) • levelPart e j (u i) := by
  have hg := coeff_eq_zero_of_graded e ℓ u hT hI g ((j : ℕ) + 1) fun x hx =>
    hz x (Fin.lt_def.2 (by omega))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  by_cases h1 : ℓ i = j
  · rw [if_pos h1]
  · rw [if_neg h1, zero_smul]
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · have h3 : levelPart e j (u i) = 0 := funext fun t => by
        rw [levelPart_apply, Pi.zero_apply]
        exact hT i _ (by rw [Equiv.apply_symm_apply]; exact h2)
      rw [h3, smul_zero]
    · have h3 := Fin.lt_def.1 h2
      rw [hg i (by omega), zero_smul]

/-- Independence at one level from an injective labelling of its members whose parts at that
level are independent. -/
theorem graded_level_of_embedding {ι κ : Type*} [Fintype ι] [Finite κ]
    (e : Fin (n + 1) ≃ Fin (q + 1) × Fin (m + 1)) (ℓ : ι → Fin (q + 1))
    (u : ι → Fin (n + 1) → ZMod 2) (j : Fin (q + 1)) (φ : κ → ι) (hφ : Function.Injective φ)
    (hcov : ∀ i, ℓ i = j → ∃ y, φ y = i)
    (hli : LinearIndependent (ZMod 2) fun y => levelPart e j (u (φ y)))
    (g : ι → ZMod 2) (hg : ∀ i, ℓ i ≠ j → g i = 0)
    (hs : ∑ i, g i • levelPart e j (u i) = 0) : ∀ i, g i = 0 := by
  have := Fintype.ofFinite κ
  have hs' : ∑ y, g (φ y) • levelPart e j (u (φ y)) = 0 := by
    rw [← hs]
    refine Fintype.sum_of_injective φ hφ _ _ (fun i hi => ?_) fun y => rfl
    rw [hg i (fun h => hi (hcov i h)), zero_smul]
  have h0 := Fintype.linearIndependent_iff.1 hli _ hs'
  intro i
  by_cases h1 : ℓ i = j
  · obtain ⟨y, rfl⟩ := hcov i h1
    exact h0 y
  · exact hg i h1

/-- **A row triangular in the flag.** The parts at level `j` of its vectors of level `j` are a
basis of `𝔽₂^(m+1)`: the transposed row matrix is block triangular for the levels, and its
determinant is the product of the determinants of its diagonal blocks. -/
theorem graded_row (e : Fin (n + 1) ≃ Fin (q + 1) × Fin (m + 1))
    (v : Fin (n + 1) → Fin (n + 1) → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (π : Equiv.Perm (Fin (n + 1)))
    (hW : ∀ (j : Fin (q + 1)) (t : Fin (m + 1)) x, j < (e x).1 → v (π (e.symm (j, t))) x = 0)
    (j : Fin (q + 1)) :
    LinearIndependent (ZMod 2) fun t => levelPart e j (v (π (e.symm (j, t)))) := by
  classical
  let M : Matrix (Fin (q + 1) × Fin (m + 1)) (Fin (q + 1) × Fin (m + 1)) (ZMod 2) :=
    Matrix.of fun p p' => v (π (e.symm p)) (e.symm p')
  have hrows : LinearIndependent (ZMod 2) M.row := by
    have hinj : Function.Injective (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm) :=
      LinearMap.funLeft_injective_of_surjective (ZMod 2) (ZMod 2) _ e.symm.surjective
    exact (hv.comp _ (π.injective.comp e.symm.injective)).map' _ (LinearMap.ker_eq_bot.2 hinj)
  have hdet : M.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det M).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hrows)).ne_zero
  have hbt : Mᵀ.BlockTriangular Prod.fst := by
    intro p p' hp
    exact hW p'.1 p'.2 (e.symm p) (by rw [Equiv.apply_symm_apply]; exact hp)
  have hblock : (Mᵀ.toSquareBlock Prod.fst j).det ≠ 0 := by
    have h1 : Mᵀ.det ≠ 0 := by rwa [det_transpose]
    rw [hbt.det_fintype] at h1
    exact Finset.prod_ne_zero_iff.1 h1 j (Finset.mem_univ j)
  let fe : Fin (m + 1) ≃ {p : Fin (q + 1) × Fin (m + 1) // p.1 = j} :=
    { toFun := fun t => ⟨(j, t), rfl⟩
      invFun := fun p => p.1.2
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext p.2.symm rfl) }
  have hN : (Matrix.of fun t t' => levelPart e j (v (π (e.symm (j, t)))) t') =
      ((Mᵀ.toSquareBlock Prod.fst j).submatrix fe fe)ᵀ := by
    ext t t'
    rfl
  refine (linearIndependent_iff_det_ne_zero
    (Matrix.of fun t t' => levelPart e j (v (π (e.symm (j, t)))) t')).2 ?_
  rw [hN, det_transpose, det_submatrix_equiv_self]
  exact hblock

/-- **Equal grades in one flag.** With `R2' m`, every frame of `n = m + q (m + 1)` bases of
`𝔽₂^(n+1)` triangular in the flag of `q + 1` steps of dimension `m + 1` given by `e` has a
placement with linearly independent column normals. -/
theorem exists_columnNormal_of_graded (h : R2' m)
    (e : Fin (n + 1) ≃ Fin (q + 1) × Fin (m + 1)) (eR : Fin n ≃ Fin m ⊕ Fin q × Fin (m + 1))
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hW : ∀ i (j : Fin (q + 1)) (t : Fin (m + 1)) x,
      j < (e x).1 → A i (π i (e.symm (j, t))) x = 0) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  classical
  have hrow : ∀ x j, LinearIndependent (ZMod 2)
      fun t => levelPart e j (A (eR.symm x) (π (eR.symm x) (e.symm (j, t)))) :=
    fun x j => graded_row e _ (hA _) _ (hW _) j
  choose ρ hρ using fun k : Fin (q + 1) => h (fun t t' =>
    levelPart e k (A (eR.symm (Sum.inl t)) (π (eR.symm (Sum.inl t)) (e.symm (k, t')))))
    fun t => hrow (Sum.inl t) k
  choose τ hτ using fun (s : Fin q) (j : Fin (q + 1)) => vectorStatementAt_of_r2' h (fun t t' =>
    levelPart e j (A (eR.symm (Sum.inr (s, t))) (π (eR.symm (Sum.inr (s, t))) (e.symm (j, t')))))
    fun t => hrow (Sum.inr (s, t)) j
  obtain ⟨σ', hσl, hσr⟩ : ∃ σ' : Fin m ⊕ Fin q × Fin (m + 1) → Equiv.Perm (Fin (n + 1)),
      (∀ t c, σ' (Sum.inl t) c =
        π (eR.symm (Sum.inl t)) (e.symm ((e c).1, ρ (e c).1 t (e c).2))) ∧
      (∀ s t c, σ' (Sum.inr (s, t)) c = π (eR.symm (Sum.inr (s, t)))
        (e.symm ((e c).1 - s.succ, τ s ((e c).1 - s.succ) t (e c).2))) :=
    ⟨Sum.elim
      (fun t => (e.trans ((Equiv.prodShear (Equiv.refl _) fun k => ρ k t).trans e.symm)).trans
        (π (eR.symm (Sum.inl t))))
      (fun p => (e.trans ((Equiv.prodShear (Equiv.subRight p.1.succ)
        fun k => τ p.1 (k - p.1.succ) p.2).trans e.symm)).trans (π (eR.symm (Sum.inr p)))),
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨G, hGl, hGr⟩ : ∃ G : Fin (q + 1) → Fin (m + 1) → Fin m ⊕ Fin q × Fin (m + 1) →
      Fin (n + 1) → ZMod 2,
      (∀ k u t, G k u (Sum.inl t) =
        A (eR.symm (Sum.inl t)) (π (eR.symm (Sum.inl t)) (e.symm (k, ρ k t u)))) ∧
      (∀ k u s t, G k u (Sum.inr (s, t)) = A (eR.symm (Sum.inr (s, t)))
        (π (eR.symm (Sum.inr (s, t))) (e.symm (k - s.succ, τ s (k - s.succ) t u)))) :=
    ⟨fun k u => Sum.elim
      (fun t => A (eR.symm (Sum.inl t)) (π (eR.symm (Sum.inl t)) (e.symm (k, ρ k t u))))
      (fun p => A (eR.symm (Sum.inr p))
        (π (eR.symm (Sum.inr p)) (e.symm (k - p.1.succ, τ p.1 (k - p.1.succ) p.2 u)))),
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨ℓ, hℓl, hℓr⟩ : ∃ ℓ : Fin (q + 1) → Fin m ⊕ Fin q × Fin (m + 1) → Fin (q + 1),
      (∀ k t, ℓ k (Sum.inl t) = k) ∧ (∀ k s t, ℓ k (Sum.inr (s, t)) = k - s.succ) :=
    ⟨fun k => Sum.elim (fun _ => k) (fun p => k - p.1.succ), fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hcol : ∀ c, (fun i => A i (σ' (eR i) c)) = G (e c).1 (e c).2 ∘ eR := by
    intro c
    funext i
    obtain ⟨x, rfl⟩ := eR.symm.surjective i
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    rcases x with t | ⟨s, t⟩
    · rw [hσl, hGl]
    · rw [hσr, hGr]
  have hT : ∀ k u x y, ℓ k x < (e y).1 → G k u x y = 0 := by
    rintro k u (t | ⟨s, t⟩) y hy
    · rw [hℓl] at hy
      rw [hGl]
      exact hW _ _ _ y hy
    · rw [hℓr] at hy
      rw [hGr]
      exact hW _ _ _ y hy
  have hI : ∀ (k : Fin (q + 1)) (u : Fin (m + 1)) (j : Fin (q + 1))
      (g : Fin m ⊕ Fin q × Fin (m + 1) → ZMod 2), (∀ x, ℓ k x ≠ j → g x = 0) →
      ∑ x, g x • levelPart e j (G k u x) = 0 → ∀ x, g x = 0 := by
    intro k u j
    by_cases hj : k = j
    · subst hj
      refine graded_level_of_embedding e (ℓ k) (G k u) k Sum.inl Sum.inl_injective ?_ ?_
      · rintro (t | ⟨s, t⟩) hx
        · exact ⟨t, rfl⟩
        · rw [hℓr] at hx
          exact absurd (sub_eq_self.1 hx) (Fin.succ_ne_zero s)
      · simp only [hGl]
        exact ((linearIndependent_columnNormal_iff _ _).1 (hρ k)).1 u
    · have hne : k - j ≠ 0 := sub_ne_zero.2 hj
      have hs0 : (Fin.pred (k - j) hne).succ = k - j := Fin.succ_pred _ _
      have hks : k - (Fin.pred (k - j) hne).succ = j := by rw [hs0, sub_sub_cancel]
      refine graded_level_of_embedding e (ℓ k) (G k u) j
        (fun t => Sum.inr (Fin.pred (k - j) hne, t)) (fun t t' htt => by simpa using htt) ?_ ?_
      · rintro (t | ⟨s, t⟩) hx
        · rw [hℓl] at hx
          exact absurd hx hj
        · rw [hℓr] at hx
          have hs : s = Fin.pred (k - j) hne := by
            apply Fin.succ_injective
            rw [hs0, ← hx, sub_sub_cancel]
          exact ⟨t, by rw [hs]⟩
      · simp only [hGr, hks]
        exact hτ _ j u
  refine ⟨fun i => σ' (eR i),
    (linearIndependent_columnNormal_iff A _).2 ⟨fun c => ?_, fun z hz => ?_⟩⟩
  · have h1 := (linearIndependent_equiv eR).2
      (linearIndependent_of_graded e (ℓ (e c).1) (G (e c).1 (e c).2) (hT _ _) (hI _ _))
    rw [← hcol c] at h1
    exact h1
  · have hzG : ∀ c, z ∈ span (ZMod 2) (Set.range (G (e c).1 (e c).2)) := fun c => by
      have h1 : z ∈ span (ZMod 2) (Set.range fun i => A i (σ' (eR i) c)) := hz c
      rwa [hcol c, eR.surjective.range_comp] at h1
    have key : ∀ k' : ℕ, ∀ y, q + 1 ≤ ((e y).1 : ℕ) + k' → z y = 0 := by
      intro k'
      induction k' with
      | zero =>
        intro y hy
        have := (e y).1.isLt
        omega
      | succ k' ih =>
        intro y hy
        by_cases hk : q + 1 ≤ ((e y).1 : ℕ) + k'
        · exact ih y hk
        · have habove : ∀ x, (e y).1 < (e x).1 → z x = 0 := fun x hx => by
            have := Fin.lt_def.1 hx
            exact ih x (by omega)
          have hmem : ∀ u, levelPart e (e y).1 z ∈ span (ZMod 2) (Set.range fun t =>
              levelPart e (e y).1 (A (eR.symm (Sum.inl t))
                (π (eR.symm (Sum.inl t)) (e.symm ((e y).1, ρ (e y).1 t u))))) := by
            intro u
            have hc := hzG (e.symm ((e y).1, u))
            rw [Equiv.apply_symm_apply] at hc
            obtain ⟨g, hg⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).1 hc
            rw [← hg, levelPart_sum_of_graded e (ℓ (e y).1) (G (e y).1 u) (hT _ _) (hI _ _) g
              (e y).1 fun x hx => by rw [hg]; exact habove x hx]
            refine Submodule.sum_mem _ fun x _ => ?_
            rcases x with t | ⟨s, t⟩
            · rw [hℓl, if_pos rfl, hGl]
              exact Submodule.smul_mem _ _ (subset_span ⟨t, rfl⟩)
            · rw [hℓr, if_neg (fun h1 => Fin.succ_ne_zero s (sub_eq_self.1 h1)), zero_smul]
              exact Submodule.zero_mem _
          have h0 := ((linearIndependent_columnNormal_iff _ _).1 (hρ (e y).1)).2 _ hmem
          have h1 := congrFun h0 (e y).2
          rwa [levelPart_apply, Pi.zero_apply, Prod.mk.eta, Equiv.symm_apply_apply] at h1
    funext y
    exact key (q + 1) y (by omega)

/-- **Equal grades in one flag after a change of coordinates.** If an invertible `P` makes a
frame triangular in the flag given by `e`, `R2' m` places the frame. -/
theorem exists_columnNormal_of_graded_mulVec (h : R2' m)
    (e : Fin (n + 1) ≃ Fin (q + 1) × Fin (m + 1)) (eR : Fin n ≃ Fin m ⊕ Fin q × Fin (m + 1))
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i))
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (hP : P.det ≠ 0)
    (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hW : ∀ i (j : Fin (q + 1)) (t : Fin (m + 1)) x,
      j < (e x).1 → (P *ᵥ A i (π i (e.symm (j, t)))) x = 0) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hker : LinearMap.ker (Matrix.mulVecLin P) = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  obtain ⟨σ, hσ⟩ := exists_columnNormal_of_graded h e eR (fun i k => P *ᵥ A i k)
    (fun i => (hA i).map' (Matrix.mulVecLin P) hker) π hW
  exact ⟨σ, linearIndependent_columnNormal_of_mulVec A σ P hP hσ⟩

end Graded

/-- **`R2' 5` on the frames triangular in the flag `2 < 4 < 6`**: five bases of `𝔽₂⁶`, each, in
its order `π i`, putting at the slot `k` a vector whose coordinates `x` with `k / 2 < x / 2`
vanish (two vectors in the span of the first two coordinates, four in the span of the first
four). -/
theorem exists_columnNormal_graded_three_two (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (π : Fin 5 → Equiv.Perm (Fin 6))
    (hW : ∀ i (k x : Fin 6), (k : ℕ) / 2 < (x : ℕ) / 2 → A i (π i k) x = 0) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  exists_columnNormal_of_graded r2'_one (finProdFinEquiv (m := 3) (n := 2)).symm
    ((finSumFinEquiv (m := 1) (n := 4)).symm.trans
      (Equiv.sumCongr (Equiv.refl (Fin 1)) (finProdFinEquiv (m := 2) (n := 2)).symm))
    A hA π fun i j t x hx => hW i _ x (by
      have h1 : ((finProdFinEquiv (m := 3) (n := 2) (j, t) : Fin 6) : ℕ) = t + 2 * j := rfl
      have h2 : (((finProdFinEquiv (m := 3) (n := 2)).symm x).1 : ℕ) = (x : ℕ) / 2 := rfl
      have h3 : (j : ℕ) < (x : ℕ) / 2 := lt_of_lt_of_eq (Fin.lt_def.1 hx) h2
      have h4 := t.isLt
      change ((finProdFinEquiv (m := 3) (n := 2) (j, t) : Fin 6) : ℕ) / 2 < (x : ℕ) / 2
      rw [h1]
      omega)

end RotaBinary
