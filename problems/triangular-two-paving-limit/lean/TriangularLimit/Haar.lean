import TriangularLimit.Frames
import TriangularLimit.Net

set_option autoImplicit false

/-!
# Haar measure of the unitary group

The measure of the unitary matrices with a well conditioned `k × k` submatrix in given rows and
columns.
-/

namespace TriangularLimit

open Finset Matrix MeasureTheory
open scoped ENNReal

variable {m : ℕ}

/-- The space `ℂ^m`. -/
abbrev Sp (m : ℕ) : Type := EuclideanSpace ℂ (Fin m)

/-- The operator of a matrix. -/
noncomputable def op (u : Matrix (Fin m) (Fin m) ℂ) : Sp m →L[ℂ] Sp m :=
  toEuclideanCLM (𝕜 := ℂ) u

theorem op_apply (u : Matrix (Fin m) (Fin m) ℂ) (x : Sp m) (i : Fin m) :
    op u x i = ∑ j, u i j * x j := rfl

theorem op_mul (u v : Matrix (Fin m) (Fin m) ℂ) (x : Sp m) : op (u * v) x = op u (op v x) := by
  rw [op, map_mul]; rfl

theorem adjoint_op (u : Matrix (Fin m) (Fin m) ℂ) :
    ContinuousLinearMap.adjoint (op u) = op uᴴ :=
  (map_star (toEuclideanCLM (𝕜 := ℂ) (n := Fin m)) u).symm

theorem op_one (x : Sp m) : op (1 : Matrix (Fin m) (Fin m) ℂ) x = x := by
  rw [op, map_one]; rfl

theorem norm_op {u : Matrix (Fin m) (Fin m) ℂ} (hu : uᴴ * u = 1) (x : Sp m) : ‖op u x‖ = ‖x‖ := by
  have h1 : (inner ℂ (op u x) (op u x) : ℂ) = inner ℂ x x := by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_op, ← op_mul, hu, op_one]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖op u x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
  nlinarith [norm_nonneg (op u x), norm_nonneg x, sq_nonneg (‖op u x‖ - ‖x‖)]

/-- The restriction of a vector to the coordinates in `R`. -/
noncomputable def restr (R : Finset (Fin m)) : Sp m →ₗ[ℂ] Sp m where
  toFun x := WithLp.toLp 2 fun i => if i ∈ R then x i else 0
  map_add' x y := by
    ext i
    by_cases h : i ∈ R <;> simp [h]
  map_smul' c x := by
    ext i
    by_cases h : i ∈ R <;> simp [h]

theorem restr_apply (R : Finset (Fin m)) (x : Sp m) (i : Fin m) :
    restr R x i = if i ∈ R then x i else 0 := rfl

theorem norm_restr_sq (R : Finset (Fin m)) (x : Sp m) : ‖restr R x‖ ^ 2 = ∑ i ∈ R, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_filter_add_sum_filter_not univ (fun i => i ∈ R),
    sum_eq_zero (s := univ.filter fun i => i ∉ R) fun i hi => by
      rw [restr_apply, if_neg (mem_filter.1 hi).2, norm_zero, zero_pow two_ne_zero], add_zero,
    filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun i hi => by rw [restr_apply, if_pos hi]

theorem norm_restr_add (R : Finset (Fin m)) (x : Sp m) :
    ‖restr R x‖ ^ 2 + ‖restr Rᶜ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_restr_sq, norm_restr_sq, EuclideanSpace.norm_sq_eq]
  exact sum_add_sum_compl R _

/-- The submatrix of `u` with the rows in `R` and the columns in `P` is bounded below by `δ`. -/
def Good (δ : ℝ) (P R : Finset (Fin m)) (u : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ x : Sp m, (∀ i, i ∉ P → x i = 0) → δ * ‖x‖ ≤ ‖restr R (op u x)‖

/-- The matrix with the vectors of a basis as columns. -/
noncomputable def colMat (b : Frame (Fin m)) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => b j i

theorem colMat_star_mul (b : Frame (Fin m)) : (colMat b)ᴴ * colMat b = 1 := by
  ext j k
  rw [Matrix.mul_apply, one_apply, ← b.inner_eq_ite j k, PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by
    rw [conjTranspose_apply, RCLike.inner_apply, mul_comm]; rfl

theorem op_colMat (b : Frame (Fin m)) (x : Sp m) : op (colMat b) x = ∑ j, x j • b j := by
  ext i
  rw [op_apply, WithLp.ofLp_sum, Finset.sum_apply]
  exact sum_congr rfl fun j _ => by
    rw [PiLp.smul_apply, smul_eq_mul, mul_comm]; rfl

theorem op_colMat_single (b : Frame (Fin m)) (j : Fin m) :
    op (colMat b) (EuclideanSpace.single j 1) = b j := by
  rw [op_colMat, sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · exact fun h => absurd (mem_univ _) h

/-! ## The bad vectors -/

theorem card_bad_le {u : Matrix (Fin m) (Fin m) ℂ} (hu : uᴴ * u = 1) (F : Finset (Sp m))
    (hF : ∀ ν ∈ F, ‖ν‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (b : Frame (Fin m)) {Q : Finset (Fin m)} {D : ℕ}
    (hD : 0 < D) (hQ : D ≤ Q.card) :
    (open Classical in ((univ.filter fun ε : Fin m → ℤˣ =>
      ∃ ν ∈ F, t ≤ ‖(inner ℂ ν (op u (mix b Q ε)) : ℂ)‖).card : ℝ)) ≤
      F.card * (4 * (cardSigns (Fin m) * Real.exp (-(t ^ 2 * D / 4)))) := by
  classical
  have hone : ∀ ν ∈ F, ((univ.filter fun ε : Fin m → ℤˣ =>
      t ≤ ‖(inner ℂ ν (op u (mix b Q ε)) : ℂ)‖).card : ℝ) ≤
      4 * (cardSigns (Fin m) * Real.exp (-(t ^ 2 * D / 4))) := fun ν hν => by
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have hQr : (0 : ℝ) < Q.card := by exact_mod_cast hD.trans_le hQ
    set a : Fin m → ℂ := fun q => if q ∈ Q then
      ((√(Q.card : ℝ))⁻¹ : ℂ) * inner ℂ ν (op u (b q)) else 0 with ha
    have hval : ∀ ε : Fin m → ℤˣ, (inner ℂ ν (op u (mix b Q ε)) : ℂ) =
        ∑ q, (sg ε q : ℂ) * a q := fun ε => by
      rw [mix, map_smul, inner_smul_right, map_sum, inner_sum, mul_sum,
        ← sum_filter_add_sum_filter_not univ (fun q => q ∈ Q) fun q => (sg ε q : ℂ) * a q,
        sum_eq_zero (s := univ.filter fun q => q ∉ Q) fun q hq => by
          rw [ha]; simp only [if_neg (mem_filter.1 hq).2, mul_zero], add_zero,
        filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun q hq => ?_
      rw [ha]
      simp only [if_pos hq]
      rw [map_smul, inner_smul_right]
      ring
    have hsum : ∑ q, ‖a q‖ ^ 2 ≤ 1 / D := by
      have h1 : ∀ q, ‖a q‖ ^ 2 ≤
          (Q.card : ℝ)⁻¹ * ‖(inner ℂ (ContinuousLinearMap.adjoint (op u) ν) (b q) : ℂ)‖ ^ 2 :=
        fun q => by
          rw [ha, ContinuousLinearMap.adjoint_inner_left]
          simp only
          split_ifs
          · rw [norm_mul, mul_pow, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hQr.le]
          · rw [norm_zero, zero_pow two_ne_zero]; positivity
      have h2 : ∑ q, ‖(inner ℂ (ContinuousLinearMap.adjoint (op u) ν) (b q) : ℂ)‖ ^ 2 =
          ‖ContinuousLinearMap.adjoint (op u) ν‖ ^ 2 := by
        rw [← b.sum_sq_norm_inner_right]
        exact sum_congr rfl fun q _ => by rw [norm_inner_symm]
      have h3 : ‖ContinuousLinearMap.adjoint (op u) ν‖ ≤ 1 := by
        have h4 : uᴴᴴ * uᴴ = 1 := by
          rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hu
        rw [adjoint_op, norm_op h4]
        exact hF ν hν
      calc ∑ q, ‖a q‖ ^ 2 ≤ (Q.card : ℝ)⁻¹ * ‖ContinuousLinearMap.adjoint (op u) ν‖ ^ 2 := by
            rw [← h2, mul_sum]
            exact sum_le_sum fun q _ => h1 q
        _ ≤ (Q.card : ℝ)⁻¹ * 1 := by
            refine mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) h3) (by positivity)
        _ ≤ 1 / D := by
            rw [mul_one, inv_eq_one_div]
            exact one_div_le_one_div_of_le hDr (by exact_mod_cast hQ)
    have h := card_norm_le a (by positivity : (0 : ℝ) < 1 / D) ht hsum
    have he : t ^ 2 / (4 * (1 / (D : ℝ))) = t ^ 2 * D / 4 := by
      field_simp
    rw [he] at h
    simp_rw [hval]
    convert h
  have hsub : (univ.filter fun ε : Fin m → ℤˣ =>
      ∃ ν ∈ F, t ≤ ‖(inner ℂ ν (op u (mix b Q ε)) : ℂ)‖) ⊆
      F.biUnion fun ν => univ.filter fun ε : Fin m → ℤˣ =>
        t ≤ ‖(inner ℂ ν (op u (mix b Q ε)) : ℂ)‖ := fun ε hε => by
    obtain ⟨ν, hν, h⟩ := (mem_filter.1 hε).2
    exact mem_biUnion.2 ⟨ν, hν, mem_filter.2 ⟨mem_univ _, h⟩⟩
  have h1 : ((univ.filter fun ε : Fin m → ℤˣ =>
      ∃ ν ∈ F, t ≤ ‖(inner ℂ ν (op u (mix b Q ε)) : ℂ)‖).card : ℝ) ≤
      ∑ ν ∈ F, ((univ.filter fun ε : Fin m → ℤˣ =>
        t ≤ ‖(inner ℂ ν (op u (mix b Q ε)) : ℂ)‖).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine h1.trans ((sum_le_sum hone).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul]

/-! ## From a well conditioned submatrix to bad vectors -/

/-- The vectors supported in `R`. -/
noncomputable def coordSub (R : Finset (Fin m)) : Submodule ℂ (Sp m) where
  carrier := {x | ∀ i, i ∉ R → x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' i _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

theorem mem_coordSub {R : Finset (Fin m)} {x : Sp m} :
    x ∈ coordSub R ↔ ∀ i, i ∉ R → x i = 0 := Iff.rfl

theorem restr_mem (R : Finset (Fin m)) (x : Sp m) : restr R x ∈ coordSub R := fun i hi => by
  rw [restr_apply, if_neg hi]

theorem inner_restr {R : Finset (Fin m)} {ν : Sp m} (hν : ν ∈ coordSub R) (x : Sp m) :
    (inner ℂ ν (restr R x) : ℂ) = inner ℂ ν x := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R
  · rw [restr_apply, if_pos hi]
  · rw [hν i hi, inner_zero_left, inner_zero_left]

theorem finrank_coordSub (R : Finset (Fin m)) : Module.finrank ℂ (coordSub R) = R.card := by
  let φ : coordSub R ≃ₗ[ℂ] (R → ℂ) :=
    { toFun := fun x i => (x : Sp m) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨WithLp.toLp 2 fun i => if h : i ∈ R then y ⟨i, h⟩ else 0,
        fun i hi => dif_neg hi⟩
      left_inv := fun x => by
        ext i
        by_cases hi : i ∈ R
        · simp [hi]
        · simp [hi, x.2 i hi]
      right_inv := fun y => by
        ext i
        simp }
  rw [φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The test vectors for given rows and columns. -/
theorem exists_test {n J : ℕ} (hn : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (N : Submodule ℂ E) [FiniteDimensional ℂ N], Module.finrank ℂ N = J →
      ∃ F : Finset E, F.card ≤ n ∧ (∀ ν ∈ F, ν ∈ N ∧ ‖ν‖ ≤ 1) ∧
        ∀ w ∈ N, ∃ ν ∈ F, ‖w‖ / 2 ≤ ‖(inner ℂ ν w : ℂ)‖)
    {δ : ℝ} (hδ : 0 < δ) (u : Matrix (Fin m) (Fin m) ℂ) {P R X Y : Finset (Fin m)}
    (hcard : P.card = R.card) (hXY : Disjoint X Y) (hP : X ∪ Y = P) (hY : Y.card = J) :
    ∃ F : Finset (Sp m), F.card ≤ n ∧ (∀ ν ∈ F, ‖ν‖ ≤ 1) ∧ ∀ b : Frame (Fin m),
      (∀ p ∈ X, b p = EuclideanSpace.single p 1) → Good δ P R (u * colMat b) → ∀ p ∈ Y,
        ∃ ν ∈ F, δ / 2 ≤ ‖(inner ℂ ν (op u (b p)) : ℂ)‖ := by
  classical
  set f : X → Sp m := fun p => restr R (op u (EuclideanSpace.single (p : Fin m) 1)) with hf
  -- the image of a combination of the fixed vectors
  have himg : ∀ (b : Frame (Fin m)), (∀ p ∈ X, b p = EuclideanSpace.single p 1) → ∀ c : X → ℂ,
      restr R (op (u * colMat b) (∑ p : X, c p • EuclideanSpace.single (p : Fin m) 1)) =
        ∑ p : X, c p • f p := fun b hb c => by
    rw [op_mul, map_sum, map_sum, map_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul, map_smul, op_colMat_single, hb p p.2]
  have hsupp : ∀ c : X → ℂ, ∀ i, i ∉ X →
      (∑ p : X, c p • EuclideanSpace.single (p : Fin m) (1 : ℂ) : Sp m) i = 0 := fun c i hi => by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine sum_eq_zero fun p _ => ?_
    have : i ≠ p := fun h => hi (h ▸ p.2)
    simp [this]
  have hval : ∀ c : X → ℂ, ∀ p : X,
      (∑ p : X, c p • EuclideanSpace.single (p : Fin m) (1 : ℂ) : Sp m) p = c p := fun c p => by
    rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single p]
    · simp
    · intro q _ hq
      have : (p : Fin m) ≠ q := fun h => hq (Subtype.ext h.symm)
      simp [this]
    · exact fun h => absurd (mem_univ _) h
  by_cases hli : LinearIndependent ℂ f
  · set L := Submodule.span ℂ (Set.range f) with hL
    have hLR : L ≤ coordSub R := by
      rw [hL, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact restr_mem R _
    have hLc : Module.finrank ℂ L = X.card := by
      rw [hL, finrank_span_eq_card hli, Fintype.card_coe]
    have hcXY : X.card + Y.card = P.card := by rw [← hP, card_union_of_disjoint hXY]
    set N : Submodule ℂ (Sp m) := Lᗮ ⊓ coordSub R with hN
    have hNc : Module.finrank ℂ N = J := by
      have h := Submodule.finrank_add_inf_finrank_orthogonal hLR
      rw [hLc, finrank_coordSub] at h
      change X.card + Module.finrank ℂ N = R.card at h
      omega
    obtain ⟨F, hFc, hFN, hFw⟩ := hn (Sp m) N hNc
    refine ⟨F, hFc, fun ν hν => (hFN ν hν).2, fun b hb hgood p hp => ?_⟩
    set y := restr R (op u (b p)) with hy
    set l : Sp m := L.starProjection y with hl
    have hlL : l ∈ L := Submodule.starProjection_apply_mem L y
    have hwL : y - l ∈ Lᗮ := Submodule.sub_starProjection_mem_orthogonal y
    have hwN : y - l ∈ N := ⟨hwL, (coordSub R).sub_mem (restr_mem R _) (hLR hlL)⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hlL
    have hpX : p ∉ X := fun h => disjoint_left.1 hXY h hp
    set x : Sp m := EuclideanSpace.single p 1 -
      ∑ q : X, c q • EuclideanSpace.single (q : Fin m) (1 : ℂ) with hx
    have hxP : ∀ i, i ∉ P → x i = 0 := fun i hi => by
      rw [← hP, mem_union, not_or] at hi
      have h1 : i ≠ p := fun h => hi.2 (h ▸ hp)
      have h2 := hsupp c i hi.1
      rw [hx, PiLp.sub_apply, h2]
      simp [h1]
    have hxp : x p = 1 := by
      rw [hx, PiLp.sub_apply, hsupp c p hpX]
      simp
    have hxn : 1 ≤ ‖x‖ := by
      have := PiLp.norm_apply_le x p
      rwa [hxp, norm_one] at this
    have hw : restr R (op (u * colMat b) x) = y - l := by
      rw [hx, map_sub, map_sub, himg b hb c, hc, op_mul, op_colMat_single]
    have hδw : δ ≤ ‖y - l‖ := by
      have := hgood x hxP
      rw [hw] at this
      nlinarith
    obtain ⟨ν, hν, hνw⟩ := hFw _ hwN
    refine ⟨ν, hν, ?_⟩
    have hνN := (hFN ν hν).1
    have h1 : (inner ℂ ν l : ℂ) = 0 :=
      (Submodule.mem_orthogonal' L ν).1 hνN.1 l hlL
    have h2 : (inner ℂ ν (y - l) : ℂ) = inner ℂ ν (op u (b p)) := by
      rw [inner_sub_right, h1, sub_zero, hy, inner_restr hνN.2]
    rw [h2] at hνw
    linarith
  · refine ⟨∅, Nat.zero_le _, fun ν hν => absurd hν (notMem_empty _), fun b hb hgood => ?_⟩
    refine absurd (Fintype.linearIndependent_iff.2 fun c hc p => ?_) hli
    set x : Sp m := ∑ q : X, c q • EuclideanSpace.single (q : Fin m) (1 : ℂ) with hx
    have hxP : ∀ i, i ∉ P → x i = 0 := fun i hi => by
      rw [← hP, mem_union, not_or] at hi
      exact hsupp c i hi.1
    have h1 := hgood x hxP
    rw [hx, himg b hb c, hc, norm_zero] at h1
    have h2 : ‖x‖ = 0 := by
      have := norm_nonneg x
      nlinarith
    have h3 : x = 0 := norm_eq_zero.1 h2
    have h4 := hval c p
    rw [← hx, h3] at h4
    simpa using h4.symm

end TriangularLimit
