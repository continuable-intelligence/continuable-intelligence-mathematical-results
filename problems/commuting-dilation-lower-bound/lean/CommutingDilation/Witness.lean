import CommutingDilation.Core

set_option autoImplicit false

/-!
# The witness inequality

A commuting family of normal operators of norm at most `c` generates a commutative C⋆-algebra; its
characters take values in the polydisc of radius `c`, and the polydisc is the convex hull of the
torus. This gives the witness inequality for an arbitrary dilation space.
-/

namespace CommutingDilation

open Matrix
open scoped InnerProduct InnerProductSpace ComplexOrder

theorem rePart_add {n : Type*} (M N : Matrix n n ℂ) : rePart (M + N) = rePart M + rePart N := by
  simp only [rePart, conjTranspose_add, ← smul_add]
  congr 1
  abel

theorem rePart_smul {n : Type*} (r : ℝ) (M : Matrix n n ℂ) : rePart ((r : ℂ) • M) = (r :
    ℂ) • rePart M := by
  simp only [rePart, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add,
    smul_comm (r : ℂ)]

theorem rePart_isHermitian {n : Type*} (M : Matrix n n ℂ) : (rePart M).IsHermitian := by
  rw [IsHermitian, rePart, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
    add_comm]
  congr 1
  simp

variable {n d : Type*} [DecidableEq n] [Fintype d]

/-- The bound on the torus extends to the polydisc of radius `c`. -/
theorem posSemidef_polydisc (A : d → Matrix n n ℂ) (m c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ z : d → Circle, ((m : ℂ) • (1 : Matrix n n ℂ) -
      rePart (∑ i, (z i : ℂ) • A i)).PosSemidef) (z : d → ℂ) (hz : ∀ i, ‖z i‖ ≤ c) :
    (((c * m : ℝ) : ℂ) • (1 : Matrix n n ℂ) - rePart (∑ i, z i • A i)).PosSemidef := by
  let S : Set (d → ℂ) := {z | (((c * m : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
    rePart (∑ i, z i • A i)).PosSemidef}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hx' : (((c * m : ℝ) : ℂ) • (1 : Matrix n n ℂ) - rePart (∑ i, x i • A i)).PosSemidef := hx
    have hy' : (((c * m : ℝ) : ℂ) • (1 : Matrix n n ℂ) - rePart (∑ i, y i • A i)).PosSemidef := hy
    have ha' : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast ha
    have hb' : (0 : ℂ) ≤ (b : ℂ) := by exact_mod_cast hb
    have h := (hx'.smul ha').add (hy'.smul hb')
    change (((c * m : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      rePart (∑ i, (a • x + b • y) i • A i)).PosSemidef
    convert h using 1
    have e : ∑ i, (a • x + b • y) i • A i =
        (a : ℂ) • ∑ i, x i • A i + (b : ℂ) • ∑ i, y i • A i := by
      simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
        smul_smul, Complex.real_smul]
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    rw [e, rePart_add, rePart_smul, rePart_smul, smul_sub, smul_sub]
    have : ((c * m : ℝ) : ℂ) • (1 : Matrix n n ℂ) = (a : ℂ) • ((c * m : ℝ) : ℂ) • (1 : Matrix n n ℂ)
        + (b : ℂ) • ((c * m : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      rw [← add_smul, hab', one_smul]
    rw [sub_add_sub_comm, ← this]
  have hsub : Set.univ.pi (fun _ : d => Metric.sphere (0 : ℂ) c) ⊆ S := by
    intro x hx
    have hu : ∀ i, ∃ u : Circle, x i = (c : ℂ) * (u : ℂ) := by
      intro i
      have hi : ‖x i‖ = c := by simpa using hx i (Set.mem_univ i)
      rcases eq_or_ne c 0 with h0 | h0
      · refine ⟨1, ?_⟩
        rw [h0] at hi ⊢
        simpa using hi
      · have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast h0
        refine ⟨⟨x i / c, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
        · rw [norm_div, hi, Complex.norm_real, Real.norm_of_nonneg hc, div_self h0]
        · change x i = c * (x i / c)
          field_simp
    choose u hu using hu
    have hc' : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
    have h := (hA u).smul hc'
    change (((c * m : ℝ) : ℂ) • (1 : Matrix n n ℂ) - rePart (∑ i, x i • A i)).PosSemidef
    convert h using 1
    have e : ∑ i, x i • A i = (c : ℂ) • ∑ i, (u i : ℂ) • A i := by
      simp only [Finset.smul_sum, smul_smul, hu]
    rw [e, rePart_smul, smul_sub, smul_smul, Complex.ofReal_mul]
  have h := convexHull_min hsub hconv
  rw [convexHull_pi] at h
  refine h fun i _ => ?_
  rw [convexHull_sphere_eq_closedBall _ hc]
  simpa using hz i

/-- **The witness inequality.** The dilation space `K` is an arbitrary Hilbert space. -/
theorem witness_le [Fintype n] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (U A : d → Matrix n n ℂ) (m c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ z : d → Circle, ((m : ℂ) • (1 : Matrix n n ℂ) -
      rePart (∑ i, (z i : ℂ) • A i)).PosSemidef)
    (J : EuclideanSpace ℂ n →ₗᵢ[ℂ] K) (N : d → K →L[ℂ] K)
    (hcomm : ∀ i j, Commute (N i) (N j)) (hnormal : ∀ i, IsStarNormal (N i))
    (hN : ∀ i, ‖N i‖ ≤ c)
    (hU : ∀ i, toEuclideanCLM (𝕜 := ℂ) (U i) =
      (J.toContinuousLinearMap)† ∘L N i ∘L J.toContinuousLinearMap) :
    (∑ i, (A i * U i).trace).re ≤ c * m * Fintype.card n := by
  let s : Set (K →L[ℂ] K) := Set.range N
  have hs : IsMulCommutative (StarAlgebra.adjoin ℂ s) := by
    refine StarAlgebra.isMulCommutative_adjoin ℂ ?_ ?_
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hcomm i j
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact (hnormal j).commute_star_right (hcomm i j)
  let B := (StarAlgebra.adjoin ℂ s).topologicalClosure
  have hcl : IsClosed (B : Set (K →L[ℂ] K)) := StarSubalgebra.isClosed_topologicalClosure _
  let iB : CStarAlgebra B := StarSubalgebra.cstarAlgebra B
  let iC : CommCStarAlgebra B :=
    { iB with
      mul_comm := (StarSubalgebra.commRingTopologicalClosure (StarAlgebra.adjoin ℂ s)
        fun x y => hs.is_comm.comm x y).mul_comm }
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  have hmem : ∀ i, N i ∈ B := fun i =>
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ s ⟨i, rfl⟩)
  let x : d → B := fun i => ⟨N i, hmem i⟩
  have h := form_le (C := B) (B.subtype : B →⋆ₐ[ℂ] (K →L[ℂ] K)) x c (c * m) hN A
    (fun z hz => posSemidef_polydisc A m c hc hA z hz)
    (fun a => J (EuclideanSpace.single a (1 : ℂ)))
  have e : ∑ i, (A i * U i).trace = ∑ i, ∑ a, ∑ b, A i a b *
      ⟪J (EuclideanSpace.single b (1 : ℂ)), N i (J (EuclideanSpace.single a (1 : ℂ)))⟫_ℂ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have h1 : ⟪EuclideanSpace.single b (1 : ℂ),
        toEuclideanCLM (𝕜 := ℂ) (U i) (EuclideanSpace.single a (1 : ℂ))⟫_ℂ = U i b a := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul, ofLp_toEuclideanCLM]
      simp [EuclideanSpace.single]
    rw [← h1, hU i]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have e2 : ∑ a : n, ‖J (EuclideanSpace.single a (1 : ℂ))‖ ^ 2 = Fintype.card n := by
    simp
  rw [e2] at h
  rw [e]
  exact h

end CommutingDilation
