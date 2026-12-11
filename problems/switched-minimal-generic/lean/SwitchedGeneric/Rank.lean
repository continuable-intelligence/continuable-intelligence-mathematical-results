import SwitchedGeneric.Analytic

/-!
# Analytic families of subspaces

A family of subspaces of `ℝⁿ` is analytic if it is generically the column space of an analytic
matrix. Such a family is also generically the kernel of an analytic matrix, so analytic families are
closed under sums, intersections, images and preimages; their dimensions are generically constant.
-/

set_option autoImplicit false

namespace SwitchedGeneric

open Matrix

section Algebra

variable {I J : Type*} [Fintype I] [Fintype J] {r : ℕ}

theorem mem_range_mul {M : Matrix I J ℝ} {a : Matrix J (Fin r) ℝ} {b : Matrix (Fin r) I ℝ}
    (hr : M.rank ≤ r) (hd : (b * M * a).det ≠ 0) (x : J → ℝ) : ∃ z, M *ᵥ x = M *ᵥ (a *ᵥ z) := by
  have hle : LinearMap.range (M * a).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have h1 : r ≤ (M * a).rank := by
    have h := rank_mul_le_right b (M * a)
    rw [← Matrix.mul_assoc,
      rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)),
      Fintype.card_fin] at h
    exact h
  have heq := Submodule.eq_of_le_of_finrank_le hle (hr.trans h1)
  have hx : M *ᵥ x ∈ LinearMap.range (M * a).mulVecLin := by
    rw [heq]
    exact ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := hx
  refine ⟨z, ?_⟩
  rw [mulVec_mulVec]
  exact hz.symm

theorem eq_zero_of_mul {M : Matrix I J ℝ} {a : Matrix J (Fin r) ℝ} {b : Matrix (Fin r) I ℝ}
    (hr : M.rank ≤ r) (hd : (b * M * a).det ≠ 0) {x : J → ℝ} (hx : b *ᵥ (M *ᵥ x) = 0) :
    M *ᵥ x = 0 := by
  obtain ⟨z, hz⟩ := mem_range_mul hr hd x
  rw [hz, mulVec_mulVec, mulVec_mulVec] at hx
  rw [hz, eq_zero_of_mulVec_eq_zero hd hx, mulVec_zero, mulVec_zero]

/-- The column space as a kernel, with entries polynomial in the entries of the matrix. -/
theorem ker_eq_range [DecidableEq I] {M : Matrix I J ℝ} {a : Matrix J (Fin r) ℝ}
    {b : Matrix (Fin r) I ℝ}
    (hr : M.rank ≤ r) (hd : (b * M * a).det ≠ 0) :
    LinearMap.ker ((b * M * a).det • (1 : Matrix I I ℝ)
      - M * a * (b * M * a).adjugate * b).mulVecLin = LinearMap.range M.mulVecLin := by
  set d := (b * M * a).det with hd'
  have hval : ∀ y : I → ℝ, (d • (1 : Matrix I I ℝ) - M * a * (b * M * a).adjugate * b) *ᵥ y =
      d • y - M *ᵥ (a *ᵥ ((b * M * a).adjugate *ᵥ (b *ᵥ y))) := fun y => by
    simp only [sub_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  ext y
  rw [LinearMap.mem_ker, mulVecLin_apply, hval, LinearMap.mem_range]
  constructor
  · intro h
    refine ⟨d⁻¹ • (a *ᵥ ((b * M * a).adjugate *ᵥ (b *ᵥ y))), ?_⟩
    rw [mulVecLin_apply, mulVec_smul, ← sub_eq_zero.1 h, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · rintro ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := mem_range_mul hr hd x
    have h1 : (b * M * a).adjugate *ᵥ (b *ᵥ (M *ᵥ (a *ᵥ z))) = d • z := by
      have : b *ᵥ (M *ᵥ (a *ᵥ z)) = (b * M * a) *ᵥ z := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [this, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rw [mulVecLin_apply, hz, h1, mulVec_smul, mulVec_smul, sub_self]

/-- The kernel as a column space, with entries polynomial in the entries of the matrix. -/
theorem range_eq_ker [DecidableEq J] {M : Matrix I J ℝ} {a : Matrix J (Fin r) ℝ}
    {b : Matrix (Fin r) I ℝ}
    (hr : M.rank ≤ r) (hd : (b * M * a).det ≠ 0) :
    LinearMap.range ((b * M * a).det • (1 : Matrix J J ℝ)
      - a * (b * M * a).adjugate * b * M).mulVecLin = LinearMap.ker M.mulVecLin := by
  set d := (b * M * a).det with hd'
  have hval : ∀ x : J → ℝ, (d • (1 : Matrix J J ℝ) - a * (b * M * a).adjugate * b * M) *ᵥ x =
      d • x - a *ᵥ ((b * M * a).adjugate *ᵥ (b *ᵥ (M *ᵥ x))) := fun x => by
    simp only [sub_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine eq_zero_of_mul hr hd ?_
    have h1 : b *ᵥ (M *ᵥ (a *ᵥ ((b * M * a).adjugate *ᵥ (b *ᵥ (M *ᵥ x))))) =
        d • (b *ᵥ (M *ᵥ x)) := by
      have : ∀ z, b *ᵥ (M *ᵥ (a *ᵥ z)) = (b * M * a) *ᵥ z := fun z => by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [this, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    rw [mulVecLin_apply, hval, mulVec_sub, mulVec_sub, h1, mulVec_smul, mulVec_smul, sub_self]
  · intro h
    refine ⟨d⁻¹ • x, ?_⟩
    rw [mulVecLin_apply, mulVec_smul, hval, h, mulVec_zero, mulVec_zero, mulVec_zero, sub_zero,
      smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- A compression of a matrix to an identity matrix of the size of its rank. -/
theorem exists_compression (M : Matrix I J ℝ) : ∃ (a : Matrix J (Fin M.rank) ℝ)
    (b : Matrix (Fin M.rank) I ℝ), b * M * a = 1 := by
  classical
  let T : (J → ℝ) →ₗ[ℝ] (I → ℝ) := Matrix.toLin' M
  have hT : Module.finrank ℝ (LinearMap.range T) = Module.finrank ℝ (Fin M.rank → ℝ) := by
    rw [Module.finrank_fin_fun]
    rfl
  let φ := LinearEquiv.ofFinrankEq _ _ hT
  obtain ⟨β, hβ⟩ := φ.toLinearMap.exists_extend
  have hs : LinearMap.range (β ∘ₗ T) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro z
    obtain ⟨x, hx⟩ := (φ.symm z).2
    refine ⟨x, ?_⟩
    have h := LinearMap.congr_fun hβ (φ.symm z)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at h
    rw [LinearMap.comp_apply, hx, h]
  obtain ⟨α, hα⟩ := (β ∘ₗ T).exists_rightInverse_of_surjective hs
  refine ⟨LinearMap.toMatrix' α, LinearMap.toMatrix' β, ?_⟩
  have hM : M = LinearMap.toMatrix' T := (LinearMap.toMatrix'_toLin' M).symm
  have h := congrArg LinearMap.toMatrix' hα
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← hM] at h
  exact h

end Algebra

section Analytic

variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]

/-- A matrix with analytic entries. -/
def AnMat {I J : Type*} (M : Ω → Matrix I J ℝ) : Prop :=
  ∀ i j x, AnalyticAt ℝ (fun x => M x i j) x

variable {I J K : Type*}

theorem AnMat.const (M : Matrix I J ℝ) : AnMat fun _ : Ω => M := fun _ _ _ => analyticAt_const

theorem AnMat.sub {M N : Ω → Matrix I J ℝ} (hM : AnMat M) (hN : AnMat N) :
    AnMat fun x => M x - N x := fun i j x => (hM i j x).sub (hN i j x)

theorem AnMat.smul {f : Ω → ℝ} (hf : ∀ x, AnalyticAt ℝ f x) {M : Ω → Matrix I J ℝ}
    (hM : AnMat M) : AnMat fun x => f x • M x := fun i j x => (hf x).mul (hM i j x)

theorem AnMat.mul [Fintype J] {M : Ω → Matrix I J ℝ} {N : Ω → Matrix J K ℝ} (hM : AnMat M)
    (hN : AnMat N) : AnMat fun x => M x * N x := fun i k x =>
  Finset.analyticAt_fun_sum _ fun j _ => (hM i j x).mul (hN j k x)

theorem AnMat.fromCols {M : Ω → Matrix I J ℝ} {N : Ω → Matrix I K ℝ} (hM : AnMat M)
    (hN : AnMat N) : AnMat fun x => Matrix.fromCols (M x) (N x) := fun i j x => by
  cases j with
  | inl j => exact hM i j x
  | inr j => exact hN i j x

theorem AnMat.fromRows {M : Ω → Matrix I J ℝ} {N : Ω → Matrix K J ℝ} (hM : AnMat M)
    (hN : AnMat N) : AnMat fun x => Matrix.fromRows (M x) (N x) := fun i j x => by
  cases i with
  | inl i => exact hM i j x
  | inr i => exact hN i j x

theorem AnMat.det [Fintype I] [DecidableEq I] {M : Ω → Matrix I I ℝ} (hM : AnMat M) (x : Ω) :
    AnalyticAt ℝ (fun x => (M x).det) x := by
  simp only [det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hM _ _ x)

theorem AnMat.adjugate [Fintype I] [DecidableEq I] {M : Ω → Matrix I I ℝ} (hM : AnMat M) :
    AnMat fun x => (M x).adjugate := fun i j x => by
  simp only [adjugate_apply]
  refine AnMat.det (M := fun x => (M x).updateRow j (Pi.single i 1)) (fun k l x => ?_) x
  by_cases h : k = j
  · subst h
    simpa using analyticAt_const
  · simpa [updateRow_ne h] using hM k l x

/-- The rank of an analytic matrix is generically constant, and it is generically realized by one
compression to a square matrix. -/
theorem AnMat.exists_compression [Fintype I] [Fintype J]
    {M : Ω → Matrix I J ℝ} (hM : AnMat M) : ∃ (r : ℕ) (a : Matrix J (Fin r) ℝ)
      (b : Matrix (Fin r) I ℝ), Generic fun x => (M x).rank = r ∧ (b * M x * a).det ≠ 0 := by
  classical
  have hb : BddAbove (Set.range fun x => (M x).rank) :=
    ⟨Fintype.card I, by
      rintro _ ⟨x, rfl⟩
      exact (M x).rank_le_card_height⟩
  obtain ⟨x₀, h0⟩ : sSup (Set.range fun x => (M x).rank) ∈ Set.range fun x => (M x).rank :=
    Nat.sSup_mem ⟨_, 0, rfl⟩ hb
  obtain ⟨a, b, hab⟩ := SwitchedGeneric.exists_compression (M x₀)
  refine ⟨_, a, b, fun x => (b * M x * a).det,
    (((AnMat.const b).mul hM).mul (AnMat.const a)).det, ⟨x₀, ?_⟩, fun x hx => ⟨?_, hx⟩⟩
  · change (b * M x₀ * a).det ≠ 0
    rw [hab, det_one]
    exact one_ne_zero
  · refine le_antisymm ((le_csSup hb ⟨x, rfl⟩).trans h0.ge) ?_
    have h1 := rank_mul_le_right b (M x)
    have h2 := rank_mul_le_left (b * M x) a
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx)),
      Fintype.card_fin] at h2
    exact h2.trans h1

/-- An analytic family of subspaces. -/
def AnSub {n : ℕ} (V : Ω → Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (M : Ω → Matrix (Fin n) J ℝ), AnMat M ∧
    Generic fun x => V x = LinearMap.range (M x).mulVecLin

variable {n l : ℕ}

theorem AnSub.exists_ker {V : Ω → Submodule ℝ (Fin n → ℝ)} (h : AnSub V) :
    ∃ T : Ω → Matrix (Fin n) (Fin n) ℝ, AnMat T ∧
      Generic fun x => V x = LinearMap.ker (T x).mulVecLin := by
  classical
  obtain ⟨J, _, M, hM, hV⟩ := h
  obtain ⟨r, a, b, hr⟩ := hM.exists_compression
  have hD : AnMat fun x => b * M x * a := ((AnMat.const b).mul hM).mul (AnMat.const a)
  refine ⟨_, (AnMat.smul hD.det (AnMat.const 1)).sub
    (((hM.mul (AnMat.const a)).mul hD.adjugate).mul (AnMat.const b)), (hV.and hr).mono ?_⟩
  rintro x ⟨hx, hrx, hdx⟩
  rw [hx]
  exact (ker_eq_range hrx.le hdx).symm

theorem AnSub.of_ker {I : Type} [Finite I] {V : Ω → Submodule ℝ (Fin n → ℝ)}
    {T : Ω → Matrix I (Fin n) ℝ} (hT : AnMat T)
    (hV : Generic fun x => V x = LinearMap.ker (T x).mulVecLin) : AnSub V := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨r, a, b, hr⟩ := hT.exists_compression
  have hD : AnMat fun x => b * T x * a := ((AnMat.const b).mul hT).mul (AnMat.const a)
  refine ⟨Fin n, inferInstance, _, (AnMat.smul hD.det (AnMat.const 1)).sub
    ((((AnMat.const a).mul hD.adjugate).mul (AnMat.const b)).mul hT), (hV.and hr).mono ?_⟩
  rintro x ⟨hx, hrx, hdx⟩
  rw [hx]
  exact (range_eq_ker hrx.le hdx).symm

/-- The dimension of an analytic family is generically constant. -/
theorem AnSub.finrank {V : Ω → Submodule ℝ (Fin n → ℝ)} (h : AnSub V) :
    ∃ r : ℕ, Generic fun x => Module.finrank ℝ ↥(V x) = r := by
  obtain ⟨J, _, M, hM, hV⟩ := h
  obtain ⟨r, a, b, hr⟩ := hM.exists_compression
  refine ⟨r, (hV.and hr).mono ?_⟩
  rintro x ⟨hx, hrx, -⟩
  rw [hx]
  exact hrx

theorem AnSub.const (V : Submodule ℝ (Fin n → ℝ)) : AnSub fun _ : Ω => V := by
  obtain ⟨V', h⟩ := V.exists_isCompl
  refine ⟨Fin n, inferInstance, _, AnMat.const (LinearMap.toMatrix' (V.projection V' h)),
    Generic.of_forall fun x => ?_⟩
  rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  exact (Submodule.range_projection h).symm

theorem AnSub.sup {V W : Ω → Submodule ℝ (Fin n → ℝ)} (hV : AnSub V) (hW : AnSub W) :
    AnSub fun x => V x ⊔ W x := by
  obtain ⟨J, _, M, hM, hV⟩ := hV
  obtain ⟨K, _, N, hN, hW⟩ := hW
  refine ⟨J ⊕ K, inferInstance, _, hM.fromCols hN, (hV.and hW).mono ?_⟩
  rintro x ⟨h1, h2⟩
  ext y
  change y ∈ V x ⊔ W x ↔ _
  rw [h1, h2, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    refine ⟨Sum.elim u v, ?_⟩
    simp [fromCols_mulVec]
  · rintro ⟨w, rfl⟩
    refine ⟨_, ⟨w ∘ Sum.inl, rfl⟩, _, ⟨w ∘ Sum.inr, rfl⟩, ?_⟩
    simp [fromCols_mulVec]

theorem AnSub.inf {V W : Ω → Submodule ℝ (Fin n → ℝ)} (hV : AnSub V) (hW : AnSub W) :
    AnSub fun x => V x ⊓ W x := by
  obtain ⟨S, hS, hV⟩ := hV.exists_ker
  obtain ⟨T, hT, hW⟩ := hW.exists_ker
  refine AnSub.of_ker (hS.fromRows hT) ((hV.and hW).mono ?_)
  rintro x ⟨h1, h2⟩
  ext y
  rw [h1, h2, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker,
    mulVecLin_apply, mulVecLin_apply, mulVecLin_apply, fromRows_mulVec]
  constructor
  · rintro ⟨hu, hv⟩
    rw [hu, hv]
    ext i
    cases i <;> rfl
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩

/-- An analytic family of linear maps. -/
def AnLin (T : Ω → (Fin n → ℝ) →ₗ[ℝ] (Fin l → ℝ)) : Prop :=
  ∀ v i x, AnalyticAt ℝ (fun x => T x v i) x

theorem AnLin.const (T : (Fin n → ℝ) →ₗ[ℝ] (Fin l → ℝ)) : AnLin fun _ : Ω => T :=
  fun _ _ _ => analyticAt_const

theorem AnLin.anMat {T : Ω → (Fin n → ℝ) →ₗ[ℝ] (Fin l → ℝ)} (hT : AnLin T) :
    AnMat fun x => LinearMap.toMatrix' (T x) := fun i j x => by
  simpa only [LinearMap.toMatrix'_apply] using hT _ i x

theorem AnSub.map {V : Ω → Submodule ℝ (Fin n → ℝ)} (hV : AnSub V)
    {T : Ω → (Fin n → ℝ) →ₗ[ℝ] (Fin l → ℝ)} (hT : AnLin T) : AnSub fun x => (V x).map (T x) := by
  obtain ⟨J, _, M, hM, hV⟩ := hV
  refine ⟨J, inferInstance, _, hT.anMat.mul hM, hV.mono fun x hx => ?_⟩
  change (V x).map (T x) = _
  rw [hx, mulVecLin_mul, LinearMap.range_comp, ← Matrix.toLin'_apply' (LinearMap.toMatrix' (T x)),
    Matrix.toLin'_toMatrix']

theorem AnSub.comap {V : Ω → Submodule ℝ (Fin l → ℝ)} (hV : AnSub V)
    {T : Ω → (Fin n → ℝ) →ₗ[ℝ] (Fin l → ℝ)} (hT : AnLin T) :
    AnSub fun x => (V x).comap (T x) := by
  obtain ⟨S, hS, hV⟩ := hV.exists_ker
  refine AnSub.of_ker (hS.mul hT.anMat) (hV.mono fun x hx => ?_)
  rw [hx, mulVecLin_mul, LinearMap.ker_comp, ← Matrix.toLin'_apply' (LinearMap.toMatrix' (T x)),
    Matrix.toLin'_toMatrix']

theorem AnSub.sup_range {V : ℕ → Ω → Submodule ℝ (Fin n → ℝ)} (hV : ∀ j, AnSub (V j)) (N : ℕ) :
    AnSub fun x => ⨆ j < N, V j x := by
  induction N with
  | zero => simpa using AnSub.const (Ω := Ω) (⊥ : Submodule ℝ (Fin n → ℝ))
  | succ N ih =>
    simpa only [Nat.iSup_lt_succ] using ih.sup (hV N)

theorem AnSub.inf_range {V : ℕ → Ω → Submodule ℝ (Fin n → ℝ)} (hV : ∀ j, AnSub (V j)) (N : ℕ) :
    AnSub fun x => ⨅ j < N, V j x := by
  induction N with
  | zero => simpa using AnSub.const (Ω := Ω) (⊤ : Submodule ℝ (Fin n → ℝ))
  | succ N ih => simpa only [Nat.iInf_lt_succ] using ih.inf (hV N)

end Analytic

end SwitchedGeneric
