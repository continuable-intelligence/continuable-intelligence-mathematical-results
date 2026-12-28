import RotaBinary.GradedArrangement
import RotaBinary.ComplementFrame

/-!
# A pair of bases adapted to no common subspace

The coordinate basis `e_t` and the complement basis `J + e_t` (`complementBasis`) of `𝔽₂ᴺ` share no
subspace `W` with `0 < dim W ≤ N - 2` holding `dim W` vectors of the first and one vector of the
second: `dim W` vectors of the first span a coordinate subspace, and a vector of the second has
`N - 1` nonzero coordinates. So no frame of `𝔽₂⁶` with these two rows is, after any invertible
change of coordinates and in any orders, adapted to a subspace of dimension three or triangular in a
flag `2 < 4 < 6`. The frame `complementFrame` of five bases of `𝔽₂⁶` (rows `0`, `1` the coordinate
basis, rows `2`, `3`, `4` the complement basis) is such a frame, and the ladder
`exists_columnNormal_of_r2'_dvd` places it.

* `linearIndependent_snoc_single_complementBasis`: `k ≤ N - 2` distinct coordinate vectors and one
  vector of the complement basis are independent.
* `false_of_independent_support`: no `k + 1` independent vectors vanish off `k` coordinates.
* `not_blockTriangular_of_complementPair`, `not_graded_of_complementPair`: for a frame of `𝔽₂⁶`
  with one row the coordinate basis and one row the complement basis, the hypothesis of
  `exists_columnNormal_of_blockTriangular_mulVec` at `a = 2` fails for every invertible change of
  coordinates and all orders, and so does the hypothesis of `exists_columnNormal_of_graded_mulVec`
  for every grading of the coordinates into three levels of two.
* `complementFrame_not_blockTriangular`, `complementFrame_not_graded`,
  `exists_columnNormal_complementFrame`: the frame lies outside both classes and is placed.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset Submodule

/-- At most `N - 2` distinct coordinate vectors and one vector of the complement basis are
independent: a coordinate outside all their indices sees only the last one. -/
theorem linearIndependent_snoc_single_complementBasis {N k : ℕ} (hk : k + 2 ≤ N)
    (a : Fin k → Fin N) (ha : Function.Injective a) (x : Fin N) :
    LinearIndependent (ZMod 2) (Fin.snoc (α := fun _ => Fin N → ZMod 2)
      (fun s => (Pi.single (a s) 1 : Fin N → ZMod 2)) (complementBasis x)) := by
  classical
  obtain ⟨y, hyx, hya⟩ : ∃ y : Fin N, y ≠ x ∧ ∀ s, a s ≠ y := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin N)) ⊆ insert x (Finset.univ.image a) := by
      intro y _
      by_cases hyx : y = x
      · rw [hyx]
        exact Finset.mem_insert_self _ _
      · obtain ⟨s, hs⟩ := hcon y hyx
        exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨s, Finset.mem_univ _, hs⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le x (Finset.univ.image a)
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := a)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h3
    omega
  rw [linearIndependent_finSnoc]
  refine ⟨(Pi.linearIndependent_single_one (Fin N) (ZMod 2)).comp a ha, fun hmem => ?_⟩
  have hle : span (ZMod 2) (Set.range fun s => (Pi.single (a s) 1 : Fin N → ZMod 2)) ≤
      LinearMap.ker (LinearMap.proj y : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have hne : y ≠ a s := fun h => hya s h.symm
    simp [hne]
  have h1 := hle hmem
  rw [LinearMap.mem_ker, LinearMap.proj_apply] at h1
  simp [complementBasis, hyx] at h1

/-- No `k + 1` independent vectors vanish at every coordinate outside the range of `b`. -/
theorem false_of_independent_support {N k : ℕ} (b : Fin k → Fin N)
    (w : Fin (k + 1) → Fin N → ZMod 2) (hw : LinearIndependent (ZMod 2) w)
    (h0 : ∀ i y, (∀ s, b s ≠ y) → w i y = 0) : False := by
  classical
  have hR : LinearIndependent (ZMod 2) fun i => LinearMap.funLeft (ZMod 2) (ZMod 2) b (w i) := by
    rw [Fintype.linearIndependent_iff] at hw ⊢
    intro g hg
    refine hw g (funext fun y => ?_)
    by_cases hy : ∃ s, b s = y
    · obtain ⟨s, rfl⟩ := hy
      have h1 := congrFun hg s
      simpa [Finset.sum_apply, LinearMap.funLeft_apply] using h1
    · push Not at hy
      rw [Finset.sum_apply, Pi.zero_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [Pi.smul_apply, h0 i y hy, smul_zero]
  have h1 := hR.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1
  omega

/-- **No subspace of dimension three.** For a frame of `𝔽₂⁶` whose row `i0` is the coordinate basis
and whose row `i1` is the complement basis, no invertible change of coordinates and no orders make
every row hold three vectors of the span of the first three coordinates. -/
theorem not_blockTriangular_of_complementPair (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (i0 i1 : Fin 5)
    (hA0 : A i0 = fun t => Pi.single t 1) (hA1 : A i1 = complementBasis)
    (P : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hP : P.det ≠ 0) (π : Fin 5 → Equiv.Perm (Fin 6)) :
    ¬ ∀ i (t s : Fin 3), (P *ᵥ A i (π i (Fin.castAdd 3 t))) (Fin.natAdd 3 s) = 0 := by
  intro hW
  have hli := linearIndependent_snoc_single_complementBasis (k := 3) (by norm_num)
    (fun t => π i0 (Fin.castAdd 3 t)) ((π i0).injective.comp (Fin.castAdd_injective 3 3))
    (π i1 (Fin.castAdd 3 0))
  have hker : LinearMap.ker (Matrix.mulVecLin P) = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  refine false_of_independent_support (Fin.castAdd 3 : Fin 3 → Fin 6) _
    (hli.map' (Matrix.mulVecLin P) hker) fun i y hy => ?_
  have hy3 : 3 ≤ (y : ℕ) := by
    by_contra hlt
    exact hy ⟨y, by omega⟩ (Fin.ext rfl)
  have hys : y = Fin.natAdd 3 (⟨(y : ℕ) - 3, by omega⟩ : Fin 3) := Fin.ext (by simp; omega)
  rw [hys]
  induction i using Fin.lastCases with
  | last =>
    simp only [Function.comp_apply, Fin.snoc_last, Matrix.mulVecLin_apply]
    rw [show complementBasis (π i1 (Fin.castAdd 3 0)) = A i1 (π i1 (Fin.castAdd 3 0)) by
      rw [hA1]]
    exact hW i1 0 _
  | cast t =>
    simp only [Function.comp_apply, Fin.snoc_castSucc, Matrix.mulVecLin_apply]
    rw [show (Pi.single (π i0 (Fin.castAdd 3 t)) 1 : Fin 6 → ZMod 2) =
      A i0 (π i0 (Fin.castAdd 3 t)) by rw [hA0]]
    exact hW i0 t _

/-- **No flag `2 < 4 < 6`.** For a frame of `𝔽₂⁶` whose row `i0` is the coordinate basis and whose
row `i1` is the complement basis, no grading of the coordinates into three levels of two, no
invertible change of coordinates and no orders make the frame triangular in the flag: the two
vectors of level `0` of row `i0` and one of row `i1` would be three independent vectors of a
plane. -/
theorem not_graded_of_complementPair (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (i0 i1 : Fin 5)
    (hA0 : A i0 = fun t => Pi.single t 1) (hA1 : A i1 = complementBasis)
    (e : Fin 6 ≃ Fin 3 × Fin 2) (P : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hP : P.det ≠ 0)
    (π : Fin 5 → Equiv.Perm (Fin 6)) :
    ¬ ∀ i (j : Fin 3) (t : Fin 2) x, j < (e x).1 → (P *ᵥ A i (π i (e.symm (j, t)))) x = 0 := by
  intro hW
  have hli := linearIndependent_snoc_single_complementBasis (k := 2) (by norm_num)
    (fun t => π i0 (e.symm (0, t))) (fun t t' htt => by simpa using htt) (π i1 (e.symm (0, 0)))
  have hker : LinearMap.ker (Matrix.mulVecLin P) = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  refine false_of_independent_support (fun t : Fin 2 => e.symm (0, t)) _
    (hli.map' (Matrix.mulVecLin P) hker) fun i y hy => ?_
  have hlev : (0 : Fin 3) < (e y).1 := by
    by_contra hle
    have h0 : (e y).1 = 0 := Fin.le_zero_iff.1 (not_lt.1 hle)
    exact hy (e y).2 (by rw [← h0, Prod.mk.eta, Equiv.symm_apply_apply])
  induction i using Fin.lastCases with
  | last =>
    simp only [Function.comp_apply, Fin.snoc_last, Matrix.mulVecLin_apply]
    rw [show complementBasis (π i1 (e.symm (0, 0))) = A i1 (π i1 (e.symm (0, 0))) by rw [hA1]]
    exact hW i1 0 0 y hlev
  | cast t =>
    simp only [Function.comp_apply, Fin.snoc_castSucc, Matrix.mulVecLin_apply]
    rw [show (Pi.single (π i0 (e.symm (0, t))) 1 : Fin 6 → ZMod 2) =
      A i0 (π i0 (e.symm (0, t))) by rw [hA0]]
    exact hW i0 0 t y hlev

/-- The frame `complementFrame` of five bases of `𝔽₂⁶` is adapted to no subspace of dimension
three. -/
theorem complementFrame_not_blockTriangular (P : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (hP : P.det ≠ 0) (π : Fin 5 → Equiv.Perm (Fin 6)) :
    ¬ ∀ i (t s : Fin 3),
      (P *ᵥ (complementFrame i : Fin 6 → Fin 6 → ZMod 2) (π i (Fin.castAdd 3 t)))
        (Fin.natAdd 3 s) = 0 :=
  not_blockTriangular_of_complementPair complementFrame 0 2
    (complementFrame_of_lt (by norm_num)) (complementFrame_of_le (by norm_num)) P hP π

/-- The frame `complementFrame` of five bases of `𝔽₂⁶` is triangular in no flag `2 < 4 < 6`. -/
theorem complementFrame_not_graded (e : Fin 6 ≃ Fin 3 × Fin 2)
    (P : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hP : P.det ≠ 0) (π : Fin 5 → Equiv.Perm (Fin 6)) :
    ¬ ∀ i (j : Fin 3) (t : Fin 2) x, j < (e x).1 →
      (P *ᵥ (complementFrame i : Fin 6 → Fin 6 → ZMod 2) (π i (e.symm (j, t)))) x = 0 :=
  not_graded_of_complementPair complementFrame 0 2
    (complementFrame_of_lt (by norm_num)) (complementFrame_of_le (by norm_num)) e P hP π

/-- **The frame is placed** by the ladder: two rows other than the complement basis. -/
theorem exists_columnNormal_complementFrame :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2)
        (columnNormal (complementFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2) σ) :=
  exists_columnNormal_of_r2'_dvd r2'_two (by norm_num) complementFrame
    (Fin.castLE (by norm_num : 2 ≤ 5)) (Fin.castLE_injective _) complementBasis
    (linearIndependent_complementBasis ⟨3, rfl⟩) (fun _ => 1)
    (fun i hi t => by
      have h2 : 2 ≤ (i : ℕ) := by
        by_contra h
        exact hi ⟨i, by omega⟩ (Fin.ext rfl)
      rw [Equiv.Perm.one_apply, complementFrame_of_le h2])
    fun _ => complementFrame_indep ⟨3, rfl⟩ _

end RotaBinary
