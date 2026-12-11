import CommutingDilation.Universal

set_option autoImplicit false

/-!
# Witnesses and anticommuting blocks

A witness of value `v` for `d`-tuples is a tuple of unitary matrices with a test tuple whose symbol
is at most `1` and whose normalised pairing is at least `v`; it gives `C_d ≥ v`. Two witnesses
combine to one of value `√(v² + v'²)` by the Pauli matrices.
-/

namespace CommutingDilation

open Matrix
open scoped InnerProduct InnerProductSpace ComplexOrder Kronecker

/-- A finite witness for `C_d ≥ v`. -/
def HasWitness (d : ℕ) (v : ℝ) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Nonempty n)
    (U A : Fin d → Matrix n n ℂ),
    (∀ i, (U i)ᴴ * U i = 1) ∧
    (∀ z : Fin d → Circle, ((1 : Matrix n n ℂ) - rePart (∑ i, (z i : ℂ) • A i)).PosSemidef) ∧
    v * Fintype.card n ≤ (∑ i, (A i * U i).trace).re

theorem norm_toEuclideanCLM_le_one {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) : ‖toEuclideanCLM (𝕜 := ℂ) U‖ ≤ 1 := by
  have h : ‖toEuclideanCLM (𝕜 := ℂ) U‖ * ‖toEuclideanCLM (𝕜 := ℂ) U‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, ← map_star, ← map_mul, star_eq_conjTranspose, hU, map_one]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (toEuclideanCLM (𝕜 := ℂ) U)]

theorem HasWitness.le_of_isUniversalBound {d : ℕ} {v c : ℝ} (hd : 0 < d) (h : HasWitness d v)
    (hc : IsUniversalBound d c) : v ≤ c := by
  obtain ⟨n, _, _, _, U, A, hU, hA, hv⟩ := h
  obtain ⟨K, _, _, _, J, N, h1, h2, h3, h4⟩ := hc (EuclideanSpace ℂ n)
    (fun i => toEuclideanCLM (𝕜 := ℂ) (U i)) fun i => norm_toEuclideanCLM_le_one _ (hU i)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (h3 ⟨0, hd⟩)
  have h5 := witness_le U A 1 c hc0 (fun z => by simpa using hA z) J N h1 h2 h3 h4
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [mul_one] at h5
  exact le_of_mul_le_mul_right (hv.trans h5) hn

theorem HasWitness.le_universalConstant {d : ℕ} {v : ℝ} (hd : 0 < d) (h : HasWitness d v) :
    v ≤ universalConstant d :=
  le_csInf (universalSet_nonempty d) fun _ hc => h.le_of_isUniversalBound hd hc

theorem hasWitness_one : HasWitness 1 1 := by
  refine ⟨Unit, inferInstance, inferInstance, inferInstance, fun _ => 1, fun _ => 1,
    by simp, ?_, ?_⟩
  · intro z
    have e : (1 : Matrix Unit Unit ℂ) - rePart (∑ i : Fin 1, (z i : ℂ) • (1 : Matrix Unit Unit ℂ)) =
        ((1 - (z 0 : ℂ).re : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
      ext a b
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.re_eq_add_conj]
      simp [rePart]
      ring
    rw [e]
    refine PosSemidef.one.smul ?_
    have : (z 0 : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans (Circle.norm_coe _).le
    exact_mod_cast sub_nonneg.2 this
  · simp

section algebra

variable {n m : Type*}

/-- If `-1 ≤ R ≤ 1` then `R² ≤ 1`. -/
theorem posSemidef_one_sub_sq [Fintype n] [DecidableEq n] (R : Matrix n n ℂ)
    (hR : R.IsHermitian) (h1 : (1 - R).PosSemidef)
    (h2 : (1 + R).PosSemidef) : (1 - R * R).PosSemidef := by
  have a := h1.conjTranspose_mul_mul_same (1 + R)
  have b := h2.conjTranspose_mul_mul_same (1 - R)
  have half : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp]
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h := (a.add b).smul half
  convert h using 1
  rw [conjTranspose_add, conjTranspose_sub, conjTranspose_one, hR.eq]
  have : (1 + R) * (1 - R) * (1 + R) + (1 - R) * (1 + R) * (1 - R) = (2 : ℂ) • (1 - R * R) := by
    rw [two_smul]
    noncomm_ring
  rw [this, smul_smul]
  norm_num

/-- A selfadjoint combination of anticommuting selfadjoint contractions. -/
theorem posSemidef_one_sub_anticommute [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ)
    (a b : ℝ) (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (hXY : X * Y = -(Y * X)) (hX2 : (1 - X * X).PosSemidef)
    (hY2 : (1 - Y * Y).PosSemidef) (hab : a ^ 2 + b ^ 2 = 1) :
    (1 - ((a : ℂ) • X + (b : ℂ) • Y)).PosSemidef := by
  set Z := (a : ℂ) • X + (b : ℂ) • Y with hZ
  have hZh : Zᴴ = Z := by
    rw [hZ, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hX.eq, hY.eq]
    simp
  have ha : (0 : ℂ) ≤ ((a ^ 2 : ℝ) : ℂ) := by exact_mod_cast sq_nonneg a
  have hb : (0 : ℂ) ≤ ((b ^ 2 : ℝ) : ℂ) := by exact_mod_cast sq_nonneg b
  have half : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp]
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h := (((hX2.smul ha).add (hY2.smul hb)).add
    (posSemidef_conjTranspose_mul_self (1 - Z))).smul half
  convert h using 1
  have hab' : ((a ^ 2 : ℝ) : ℂ) + ((b ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hab
  have hZ2 : Z * Z = ((a ^ 2 : ℝ) : ℂ) • (X * X) + ((b ^ 2 : ℝ) : ℂ) • (Y * Y) := by
    rw [hZ, add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, hXY, smul_neg, mul_comm (b : ℂ) (a : ℂ)]
    push_cast
    simp only [sq]
    abel
  have e : ((a ^ 2 : ℝ) : ℂ) • (1 - X * X) + ((b ^ 2 : ℝ) : ℂ) • (1 - Y * Y) = 1 - Z * Z := by
    rw [hZ2, smul_sub, smul_sub]
    have : (1 : Matrix n n ℂ) = ((a ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) +
        ((b ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by rw [← add_smul, hab', one_smul]
    nth_rewrite 3 [this]
    abel
  rw [e, conjTranspose_sub, conjTranspose_one, hZh]
  have : 1 - Z * Z + (1 - Z) * (1 - Z) = (2 : ℂ) • (1 - Z) := by
    rw [two_smul]
    noncomm_ring
  rw [this, smul_smul]
  norm_num

/-- The first Pauli matrix used. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The second Pauli matrix used. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem sigmaX_sq : sigmaX * sigmaX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaX]

theorem sigmaZ_sq : sigmaZ * sigmaZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaZ]

theorem sigmaX_conj : sigmaXᴴ = sigmaX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaX]

theorem sigmaZ_conj : sigmaZᴴ = sigmaZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaZ]

theorem sigma_anticomm : sigmaX * sigmaZ = -(sigmaZ * sigmaX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaX, sigmaZ]

/-- The matrix `M ⊗ 1 ⊗ σ_x`. -/
def liftX {n : Type*} (m : Type*) [DecidableEq m] (M : Matrix n n ℂ) :
    Matrix ((n × m) × Fin 2) ((n × m) × Fin 2) ℂ :=
  (M ⊗ₖ (1 : Matrix m m ℂ)) ⊗ₖ sigmaX

/-- The matrix `1 ⊗ M ⊗ σ_z`. -/
def liftZ {m : Type*} (n : Type*) [DecidableEq n] (M : Matrix m m ℂ) :
    Matrix ((n × m) × Fin 2) ((n × m) × Fin 2) ℂ :=
  ((1 : Matrix n n ℂ) ⊗ₖ M) ⊗ₖ sigmaZ

theorem liftX_mul [Fintype n] [Fintype m] [DecidableEq m] (M N : Matrix n n ℂ) :
    liftX m M * liftX m N = ((M * N) ⊗ₖ (1 : Matrix m m ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [liftX, liftX, ← mul_kronecker_mul, ← mul_kronecker_mul, sigmaX_sq, one_mul]

theorem liftZ_mul [Fintype n] [DecidableEq n] [Fintype m] (M N : Matrix m m ℂ) :
    liftZ n M * liftZ n N = ((1 : Matrix n n ℂ) ⊗ₖ (M * N)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [liftZ, liftZ, ← mul_kronecker_mul, ← mul_kronecker_mul, sigmaZ_sq, one_mul]

theorem lift_anticomm [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (M : Matrix n n ℂ) (N : Matrix m m ℂ) :
    liftX m M * liftZ n N = -(liftZ n N * liftX m M) := by
  rw [liftX, liftZ, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, sigma_anticomm, one_mul, one_mul, mul_one, mul_one]
  ext a b
  simp [kroneckerMap_apply]

theorem liftX_conj [DecidableEq m] (M : Matrix n n ℂ) : (liftX m M)ᴴ = liftX m Mᴴ := by
  rw [liftX, conjTranspose_kronecker, conjTranspose_kronecker, sigmaX_conj, conjTranspose_one,
    liftX]

theorem liftZ_conj [DecidableEq n] (M : Matrix m m ℂ) : (liftZ n M)ᴴ = liftZ n Mᴴ := by
  rw [liftZ, conjTranspose_kronecker, conjTranspose_kronecker, sigmaZ_conj, conjTranspose_one,
    liftZ]

theorem liftX_add [DecidableEq m] (M N : Matrix n n ℂ) :
    liftX m (M + N) = liftX m M + liftX m N := by
  rw [liftX, add_kronecker, add_kronecker, liftX, liftX]

theorem liftZ_add [DecidableEq n] (M N : Matrix m m ℂ) :
    liftZ n (M + N) = liftZ n M + liftZ n N := by
  rw [liftZ, kronecker_add, add_kronecker, liftZ, liftZ]

theorem liftX_smul [DecidableEq m] (c : ℂ) (M : Matrix n n ℂ) :
    liftX m (c • M) = c • liftX m M := by
  rw [liftX, smul_kronecker, smul_kronecker, liftX]

theorem liftZ_smul [DecidableEq n] (c : ℂ) (M : Matrix m m ℂ) :
    liftZ n (c • M) = c • liftZ n M := by
  rw [liftZ, kronecker_smul, smul_kronecker, liftZ]

theorem liftX_zero [DecidableEq m] : liftX m (0 : Matrix n n ℂ) = 0 := by
  rw [← zero_smul ℂ (0 : Matrix n n ℂ), liftX_smul, zero_smul]

theorem liftZ_zero [DecidableEq n] : liftZ n (0 : Matrix m m ℂ) = 0 := by
  rw [← zero_smul ℂ (0 : Matrix m m ℂ), liftZ_smul, zero_smul]

theorem liftX_sum [DecidableEq m] {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    liftX m (∑ i ∈ s, f i) = ∑ i ∈ s, liftX m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftX_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, liftX_add, ih]

theorem liftZ_sum [DecidableEq n] {ι : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ) :
    liftZ n (∑ i ∈ s, f i) = ∑ i ∈ s, liftZ n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftZ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, liftZ_add, ih]

theorem rePart_liftX [DecidableEq m] (M : Matrix n n ℂ) :
    rePart (liftX m M) = liftX m (rePart M) := by
  rw [rePart, rePart, liftX_conj, ← liftX_add, ← liftX_smul]

theorem rePart_liftZ [DecidableEq n] (M : Matrix m m ℂ) :
    rePart (liftZ n M) = liftZ n (rePart M) := by
  rw [rePart, rePart, liftZ_conj, ← liftZ_add, ← liftZ_smul]

theorem one_kron [DecidableEq n] [DecidableEq m] :
    ((1 : Matrix n n ℂ) ⊗ₖ (1 : Matrix m m ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
    1 := by
  rw [one_kronecker_one, one_kronecker_one]

theorem posSemidef_liftX [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (R : Matrix n n ℂ) (h : (1 - R * R).PosSemidef) :
    (1 - liftX m R * liftX m R).PosSemidef := by
  have h' := (h.kronecker (PosSemidef.one (n := m) (R := ℂ))).kronecker
    (PosSemidef.one (n := Fin 2) (R := ℂ))
  have e : 1 - liftX m R * liftX m R =
      ((1 - R * R) ⊗ₖ (1 : Matrix m m ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [liftX_mul, sub_eq_iff_eq_add, ← add_kronecker, ← add_kronecker, sub_add_cancel, one_kron]
  rw [e]
  exact h'

theorem posSemidef_liftZ [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (R : Matrix m m ℂ) (h : (1 - R * R).PosSemidef) :
    (1 - liftZ n R * liftZ n R).PosSemidef := by
  have h' := ((PosSemidef.one (n := n) (R := ℂ)).kronecker h).kronecker
    (PosSemidef.one (n := Fin 2) (R := ℂ))
  have e : 1 - liftZ n R * liftZ n R =
      ((1 : Matrix n n ℂ) ⊗ₖ (1 - R * R)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [liftZ_mul, sub_eq_iff_eq_add, ← add_kronecker, ← kronecker_add, sub_add_cancel, one_kron]
  rw [e]
  exact h'

theorem trace_liftX [Fintype n] [Fintype m] [DecidableEq m] (M N : Matrix n n ℂ) :
    (liftX m M * liftX m N).trace = (M * N).trace * Fintype.card m * 2 := by
  rw [liftX_mul, trace_kronecker, trace_kronecker, trace_one, trace_one, Fintype.card_fin]
  norm_num

theorem trace_liftZ [Fintype n] [DecidableEq n] [Fintype m] (M N : Matrix m m ℂ) :
    (liftZ n M * liftZ n N).trace = Fintype.card n * (M * N).trace * 2 := by
  rw [liftZ_mul, trace_kronecker, trace_kronecker, trace_one, trace_one, Fintype.card_fin]
  norm_num

/-- The symbol of a test tuple is bounded on both sides. -/
theorem symbol_sq [Fintype n] [DecidableEq n] {d : ℕ} (A : Fin d → Matrix n n ℂ)
    (hA : ∀ z : Fin d → Circle, ((1 : Matrix n n ℂ) - rePart (∑ i, (z i : ℂ) • A i)).PosSemidef)
    (z : Fin d → Circle) :
    (1 - rePart (∑ i, (z i : ℂ) • A i) * rePart (∑ i, (z i : ℂ) • A i)).PosSemidef := by
  refine posSemidef_one_sub_sq _ (rePart_isHermitian _) (hA z) ?_
  have h := hA fun i => -z i
  have e : ∑ i, ((-z i : Circle) : ℂ) • A i = ((-1 : ℝ) : ℂ) • ∑ i, (z i : ℂ) • A i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    push_cast
    rw [neg_one_mul]
  rw [e, rePart_smul] at h
  simpa using h

end algebra

/-- **Anticommuting blocks.** -/
theorem HasWitness.add {d d' : ℕ} {v v' : ℝ} (h : HasWitness d v) (h' : HasWitness d' v')
    (hv : 0 < v) (hv' : 0 < v') : HasWitness (d + d') √(v ^ 2 + v' ^ 2) := by
  obtain ⟨n, _, _, _, U, A, hU, hA, hval⟩ := h
  obtain ⟨m, _, _, _, U', A', hU', hA', hval'⟩ := h'
  set s := √(v ^ 2 + v' ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = v ^ 2 + v' ^ 2 := Real.sq_sqrt (by positivity)
  set a := v / s with ha
  set b := v' / s with hb
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [ha, hb, div_pow, div_pow, ← add_div, ← hs2, div_self (by positivity)]
  have hav : a * v + b * v' = s := by
    rw [ha, hb]
    field_simp
    rw [hs2]
  refine ⟨(n × m) × Fin 2, inferInstance, inferInstance, inferInstance,
    Fin.addCases (fun i => liftX m (U i)) (fun j => liftZ n (U' j)),
    Fin.addCases (fun i => (a : ℂ) • liftX m (A i)) (fun j => (b : ℂ) • liftZ n (A' j)),
    ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, liftX_conj, liftX_mul, hU, one_kron]
    · simp only [Fin.addCases_right, liftZ_conj, liftZ_mul, hU', one_kron]
  · intro z
    have e : ∑ i, (z i : ℂ) • (Fin.addCases (fun i => (a : ℂ) • liftX m (A i))
        (fun j => (b : ℂ) • liftZ n (A' j)) i : Matrix ((n × m) × Fin 2) ((n × m) × Fin 2) ℂ) =
        (a : ℂ) • liftX m (∑ i, (z (Fin.castAdd d' i) : ℂ) • A i) +
        (b : ℂ) • liftZ n (∑ j, (z (Fin.natAdd d j) : ℂ) • A' j) := by
      rw [Fin.sum_univ_add, liftX_sum, liftZ_sum, Finset.smul_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.addCases_left, liftX_smul, smul_comm]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.addCases_right, liftZ_smul, smul_comm]
    rw [e, rePart_add, rePart_smul, rePart_smul, rePart_liftX, rePart_liftZ]
    refine posSemidef_one_sub_anticommute _ _ a b ?_ ?_ (lift_anticomm _ _)
      (posSemidef_liftX _ (symbol_sq A hA _)) (posSemidef_liftZ _ (symbol_sq A' hA' _)) hab
    · rw [IsHermitian, liftX_conj, (rePart_isHermitian _).eq]
    · rw [IsHermitian, liftZ_conj, (rePart_isHermitian _).eq]
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, smul_mul_assoc, trace_smul, smul_eq_mul,
      trace_liftX, trace_liftZ]
    have e1 : (∑ i, (a : ℂ) * ((A i * U i).trace * Fintype.card m * 2) +
        ∑ j, (b : ℂ) * (Fintype.card n * (A' j * U' j).trace * 2)).re =
        2 * (a * (∑ i, (A i * U i).trace).re * Fintype.card m +
          b * (∑ j, (A' j * U' j).trace).re * Fintype.card n) := by
      have e2 : ∑ i, (a : ℂ) * ((A i * U i).trace * Fintype.card m * 2) =
          ((2 * a * Fintype.card m : ℝ) : ℂ) * ∑ i, (A i * U i).trace := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      have e3 : ∑ j, (b : ℂ) * (Fintype.card n * (A' j * U' j).trace * 2) =
          ((2 * b * Fintype.card n : ℝ) : ℂ) * ∑ j, (A' j * U' j).trace := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [e2, e3, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      ring
    rw [e1]
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have hc : (Fintype.card ((n × m) × Fin 2) : ℝ) = Fintype.card n * Fintype.card m * 2 := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    have t1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hval ha0)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card m))
    have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hval' hb0)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
    rw [hc, ← hav]
    nlinarith [t1, t2]

theorem HasWitness.two_mul {v : ℝ} (hv : 0 < v) (h : HasWitness 2 v) (k : ℕ) :
    HasWitness (2 * (k + 1)) (√((k + 1 : ℕ) : ℝ) * v) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hp : 0 < √((k + 1 : ℕ) : ℝ) * v := by positivity
    have h2 := ih.add h hp hv
    have e : √((√((k + 1 : ℕ) : ℝ) * v) ^ 2 + v ^ 2) = √((k + 1 + 1 : ℕ) : ℝ) * v := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : ((k + 1 : ℕ) : ℝ) * v ^ 2 + v ^ 2 = ((k + 1 + 1 : ℕ) : ℝ) * v ^ 2 := by
        push_cast
        ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hv.le]
    rw [e] at h2
    exact h2

theorem HasWitness.even_le {v : ℝ} (hv : 0 < v) (h : HasWitness 2 v) (k : ℕ) :
    √k * v ≤ universalConstant (2 * k) := by
  rcases k with _ | k
  · simp [universalConstant_zero]
  · exact (h.two_mul hv k).le_universalConstant (by omega)

theorem HasWitness.odd_le {v : ℝ} (hv : 0 < v) (h : HasWitness 2 v) (k : ℕ) :
    √(k * v ^ 2 + 1) ≤ universalConstant (2 * k + 1) := by
  rcases k with _ | k
  · simpa using hasWitness_one.le_universalConstant one_pos
  · have hp : 0 < √((k + 1 : ℕ) : ℝ) * v := by positivity
    have h2 := ((h.two_mul hv k).add hasWitness_one hp one_pos).le_universalConstant (by omega)
    rwa [mul_pow, Real.sq_sqrt (by positivity), one_pow] at h2

end CommutingDilation
