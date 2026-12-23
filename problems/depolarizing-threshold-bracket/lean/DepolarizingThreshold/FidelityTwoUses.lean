import DepolarizingThreshold.FidelityOneUse

/-! The fidelity bound fails at two uses: for every `p ∈ [0, 1121/5000)` the condition
`FidelityBound p 2` fails (`not_fidelityBound_two`), so `∀ m, FidelityBound p₀ m` fails on this
segment, which strictly contains `[0, 3(2 - √2)/8)`.

Certificate (principal minors of the positive block in place of the fidelity dual).
The unnormalised GHZ pair `α = |00⟩ + s|11⟩`, `β = s|00⟩ + |11⟩`, `s = 1/14`, and the Hermitian
contraction `M = 1 - R`, `R = (1 + ZZ)(1 - XX)/2` (`R² = 2R`, so `R ⪰ 0` and `2 - R ⪰ 0`).
With `η = 1 - 4p/3`, `u = (1 + η)/2`, `v = (1 - η)/2`, every quantity is a trace against a
string operator, `tr(T N(|a⟩⟨b|)) = ∏ᵢ D†(Tᵢ)(bᵢ, aᵢ)` (`trace_tensorStr_krausMap_pair`): the left
side of `FidelityBound p 2` is `t = s(1 - η²) + (1 + s²)η²`; the diagonals are
`ρ₀₀ = u² + s²v² = σ₁₁`, `ρ₁₁ = v² + s²u² = σ₀₀`,
`ρ₀₁ = ρ₁₀ = σ₀₁ = σ₁₀ = uv(1 + s²)`. For a positive block `[[ρ, X], [Xᴴ, σ]]` the four `2 × 2`
principal minors at real weights (`blockOp_diag_minor`: `(L, 2ρ₀₀)` at `00`, `(2ρ₀₀, L)` at `11`,
`(1, 1)` at `01`, `10`, `L = t - 2ρ₀₁`) and `Re tr X ≥ t` give `L² ≤ 4ρ₀₀ρ₁₁`, while
`L² - 4ρ₀₀ρ₁₁ = Q(η²) > 0` for `η > 2629/3750`,
`Q(b) = (17385/9604)b² - (28953/38416)b - 183/2744`.

The hypotheses `0 ≤ p`, `p < 1121/5000` are data (witness `not_fidelityBound_two_zero`); the refuted
predicate is satisfiable at another instance (`fidelityBound_threeQuarter 2`).

Decide sites: none. `omega` sites: none. `fin_cases` sites: two, each on fixed site labels of
`Fin 2`: in `adjointMap_depol_single_apply` (`fin_cases j <;> fin_cases k <;> fin_cases l`,
8 cases of one `2 × 2` closed form) and in `zz_xx_comm` (`fin_cases i <;> fin_cases j`, the
4 entries of the fixed identity `ZX = -XZ`). -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section Strings

/-- `|a⟩⟨b|` is the string operator of the site units. -/
theorem vecMulVec_single_eq_tensorStr {m : ℕ} (a b : Fin m → Fin 2) :
    vecMulVec (Pi.single a (1 : ℂ)) (star (Pi.single b (1 : ℂ))) =
      tensorStr fun i => Matrix.single (a i) (b i) (1 : ℂ) := by
  ext y x
  simp only [vecMulVec_apply, tensorStr, of_apply, Matrix.single_apply, Pi.star_apply,
    Pi.single_apply]
  rw [Finset.prod_ite_zero]
  by_cases hy : y = a
  · by_cases hx : x = b
    · subst hy hx
      simp
    · have hn : ¬ ∀ i ∈ Finset.univ, a i = y i ∧ b i = x i :=
        fun h => hx (funext fun i => (h i (Finset.mem_univ i)).2.symm)
      rw [if_neg hn]
      simp [hx]
  · have hn : ¬ ∀ i ∈ Finset.univ, a i = y i ∧ b i = x i :=
      fun h => hy (funext fun i => (h i (Finset.mem_univ i)).1.symm)
    rw [if_neg hn]
    simp [hy]

/-- Heisenberg duality on a string operator. -/
theorem trace_tensorStr_krausMap {m : ℕ} {p : ℝ} (Q : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (Y : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    (tensorStr Q * krausMap (krausPow (depolarizing p) m) Y).trace =
      (tensorStr (fun i => adjointMap (depolarizing p) (Q i)) * Y).trace := by
  rw [← trace_adjointMap_mul, adjointMap_krausPow_tensorStr]

/-- A diagonal entry as a trace against a string of site projectors. -/
theorem apply_self_eq_trace_tensorStr {m : ℕ} (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (x : Fin m → Fin 2) :
    A x x = (tensorStr (fun i => Matrix.single (x i) (x i) (1 : ℂ)) * A).trace := by
  rw [← vecMulVec_single_eq_tensorStr, trace_mul_comm, trace_mul_vecMulVec_single]

/-- The trace against a rank-one operator of two two-term vectors. -/
theorem trace_mul_vecMulVec_pair {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (a b : n) (c0 c1 d0 d1 : ℂ) :
    (A * vecMulVec (c0 • Pi.single a 1 + c1 • Pi.single b 1)
      (star (d0 • Pi.single a 1 + d1 • Pi.single b 1))).trace =
      c0 * star d0 * A a a + c0 * star d1 * A b a + c1 * star d0 * A a b +
        c1 * star d1 * A b b := by
  have hv : vecMulVec (c0 • Pi.single a 1 + c1 • Pi.single b 1)
      (star (d0 • Pi.single a 1 + d1 • Pi.single b 1)) =
      (c0 * star d0) • vecMulVec (Pi.single a (1 : ℂ)) (star (Pi.single a 1)) +
      (c0 * star d1) • vecMulVec (Pi.single a (1 : ℂ)) (star (Pi.single b 1)) +
      (c1 * star d0) • vecMulVec (Pi.single b (1 : ℂ)) (star (Pi.single a 1)) +
      (c1 * star d1) • vecMulVec (Pi.single b (1 : ℂ)) (star (Pi.single b 1)) := by
    ext i j
    simp only [vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, Pi.star_apply, star_add, smul_eq_mul, star_mul']
    ring
  rw [hv]
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
    trace_mul_vecMulVec_single, smul_eq_mul]

/-- The trace over two qubits as four diagonal entries. -/
theorem trace_two_sites (A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    A.trace = A ![0, 0] ![0, 0] + A ![0, 1] ![0, 1] + A ![1, 0] ![1, 0] +
      A ![1, 1] ![1, 1] := by
  rw [Matrix.trace, ← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, diag_apply, piFinTwoEquiv_symm_apply]
  rw [add_assoc, add_assoc, add_assoc]
  rfl

end Strings

/-- A 2 × 2 principal minor of a positive block operator, at real weights. -/
theorem blockOp_diag_minor {ι : Type*} {ρ X σ : Matrix ι ι ℂ}
    (hB : (blockOp ρ X σ).PosSemidef) (x : ι) (a c : ℝ) :
    2 * a * c * (X x x).re ≤ a ^ 2 * (ρ x x).re + c ^ 2 * (σ x x).re := by
  have hS := hB.submatrix (![((0 : Fin 2), x), (1, x)] : Fin 2 → Fin 2 × ι)
  have h := hS.dotProduct_mulVec_nonneg ![(a : ℂ), -(c : ℂ)]
  simp only [dotProduct, Nat.succ_eq_add_one, Nat.reduceAdd, Pi.star_apply, RCLike.star_def,
    mulVec, blockOp, cons_val', cons_val_fin_one, Fin.isValue, submatrix_apply, of_apply,
    Fin.sum_univ_two, cons_val_zero, cons_val_one, mul_neg, Complex.conj_ofReal, map_neg,
    conjTranspose_apply, neg_mul, le_add_neg_iff_add_le, zero_add] at h
  have hre := (Complex.le_def.mp h).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re, Complex.add_im, Complex.mul_im, neg_mul,
    zero_add, Complex.neg_im, zero_mul] at hre
  nlinarith [hre]

/-- A Hermitian matrix with `A * A = 2 A` is positive. -/
theorem posSemidef_of_mul_self_eq_add {n : Type*} [Fintype n] {A : Matrix n n ℂ} (hA : Aᴴ = A)
    (h2 : A * A = A + A) : A.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self A
  rw [hA, h2, ← two_smul ℂ A] at h
  have h2' := h.smul (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [smul_smul] at h2'
  convert h2' using 1
  rw [show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by push_cast; norm_num, one_smul]


section GHZTwo

variable {p : ℝ}

/-- The site map on a unit projector, entrywise. -/
theorem adjointMap_depol_single_apply (h0 : 0 ≤ p) (h1 : p ≤ 1) (j k l : Fin 2) :
    adjointMap (depolarizing p) (Matrix.single j j (1 : ℂ)) k l =
      ((if k = l then (if j = k then (1 + (1 - 4 * p / 3)) / 2 else (1 - (1 - 4 * p / 3)) / 2)
        else 0 : ℝ) : ℂ) := by
  rw [adjointMap_depolarizing h0 h1]
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [trace, one_apply] <;> ring

/-- The trace of a two-qubit string operator against the output of a rank-one operator of two
two-term vectors. -/
theorem trace_tensorStr_krausMap_pair (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (c0 c1 d0 d1 : ℂ)
    (a b : Fin 2 → Fin 2) :
    (tensorStr Q * krausMap (krausPow (depolarizing p) 2)
      (vecMulVec (c0 • Pi.single a 1 + c1 • Pi.single b 1)
        (star (d0 • Pi.single a 1 + d1 • Pi.single b 1)))).trace =
      c0 * star d0 * (adjointMap (depolarizing p) (Q 0) (a 0) (a 0) *
          adjointMap (depolarizing p) (Q 1) (a 1) (a 1)) +
        c0 * star d1 * (adjointMap (depolarizing p) (Q 0) (b 0) (a 0) *
          adjointMap (depolarizing p) (Q 1) (b 1) (a 1)) +
        c1 * star d0 * (adjointMap (depolarizing p) (Q 0) (a 0) (b 0) *
          adjointMap (depolarizing p) (Q 1) (a 1) (b 1)) +
        c1 * star d1 * (adjointMap (depolarizing p) (Q 0) (b 0) (b 0) *
          adjointMap (depolarizing p) (Q 1) (b 1) (b 1)) := by
  rw [trace_tensorStr_krausMap, trace_mul_vecMulVec_pair]
  simp only [tensorStr, of_apply, Fin.prod_univ_two]

/-- Diagonal entries of the output of a rank-one operator of a two-term vector. -/
theorem krausMap_pair_apply_self (c0 c1 : ℂ) (a b x : Fin 2 → Fin 2) :
    krausMap (krausPow (depolarizing p) 2)
      (vecMulVec (c0 • Pi.single a 1 + c1 • Pi.single b 1)
        (star (c0 • Pi.single a 1 + c1 • Pi.single b 1))) x x =
      c0 * star c0 * (adjointMap (depolarizing p) (Matrix.single (x 0) (x 0) 1) (a 0) (a 0) *
          adjointMap (depolarizing p) (Matrix.single (x 1) (x 1) 1) (a 1) (a 1)) +
        c0 * star c1 * (adjointMap (depolarizing p) (Matrix.single (x 0) (x 0) 1) (b 0) (a 0) *
          adjointMap (depolarizing p) (Matrix.single (x 1) (x 1) 1) (b 1) (a 1)) +
        c1 * star c0 * (adjointMap (depolarizing p) (Matrix.single (x 0) (x 0) 1) (a 0) (b 0) *
          adjointMap (depolarizing p) (Matrix.single (x 1) (x 1) 1) (a 1) (b 1)) +
        c1 * star c1 * (adjointMap (depolarizing p) (Matrix.single (x 0) (x 0) 1) (b 0) (b 0) *
          adjointMap (depolarizing p) (Matrix.single (x 1) (x 1) 1) (b 1) (b 1)) := by
  rw [apply_self_eq_trace_tensorStr (krausMap (krausPow (depolarizing p) 2) _) x]
  exact trace_tensorStr_krausMap_pair _ _ _ _ _ _ _

/-- `ZZ` and `XX` commute. -/
theorem zz_xx_comm :
    pauliStr (fun _ : Fin 2 => (3 : Fin 4)) * pauliStr (fun _ => (1 : Fin 4)) =
      pauliStr (fun _ : Fin 2 => (1 : Fin 4)) * pauliStr (fun _ => (3 : Fin 4)) := by
  rw [pauliStr_mul, pauliStr_mul]
  have e : pauli 3 * pauli 1 = -(pauli 1 * pauli 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli, mul_apply, Fin.sum_univ_two]
  ext y x
  simp only [tensorStr, of_apply, Fin.prod_univ_two, e, Matrix.neg_apply, neg_mul_neg]

/-- `FidelityBound p 2` fails at every `p ∈ [0, 1121/5000)`. -/
theorem not_fidelityBound_two (h0 : 0 ≤ p) (hp : p < 1121 / 5000) : ¬ FidelityBound p 2 := by
  intro hfb
  have hp1 : p ≤ 1 := by linarith
  set ZZ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := pauliStr fun _ => (3 : Fin 4) with hZZ
  set XX : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := pauliStr fun _ => (1 : Fin 4) with hXX
  have hc : ZZ * XX = XX * ZZ := zz_xx_comm
  have hZ2 : ZZ * ZZ = 1 := pauliStr_mul_self _
  have hX2 : XX * XX = 1 := pauliStr_mul_self _
  have hZH : ZZᴴ = ZZ := pauliStr_conjTranspose _
  have hXH : XXᴴ = XX := pauliStr_conjTranspose _
  have hAB : (1 + ZZ) * (1 - XX) = (1 - XX) * (1 + ZZ) := by
    simp only [mul_add, mul_sub, add_mul, sub_mul, one_mul, mul_one, hc]
    abel
  have hA2 : (1 + ZZ) * (1 + ZZ) = (2 : ℂ) • (1 + ZZ) := by
    rw [two_smul]
    simp only [mul_add, add_mul, one_mul, mul_one, hZ2]
    abel
  have hB2 : (1 - XX) * (1 - XX) = (2 : ℂ) • (1 - XX) := by
    rw [two_smul]
    simp only [mul_sub, sub_mul, one_mul, mul_one, hX2]
    abel
  set R : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := (1 / 2 : ℂ) • ((1 + ZZ) * (1 - XX))
    with hR
  have hRH : Rᴴ = R := by
    rw [hR, conjTranspose_smul, conjTranspose_mul, conjTranspose_sub, conjTranspose_add,
      conjTranspose_one, hZH, hXH, ← hAB]
    congr 1
    simp
  have hR2 : R * R = R + R := by
    have e : (1 + ZZ) * (1 - XX) * ((1 + ZZ) * (1 - XX)) =
        (4 : ℂ) • ((1 + ZZ) * (1 - XX)) := by
      calc (1 + ZZ) * (1 - XX) * ((1 + ZZ) * (1 - XX))
          = (1 + ZZ) * ((1 - XX) * (1 + ZZ)) * (1 - XX) := by simp only [Matrix.mul_assoc]
        _ = (1 + ZZ) * (1 + ZZ) * ((1 - XX) * (1 - XX)) := by
            rw [← hAB]
            simp only [Matrix.mul_assoc]
        _ = (4 : ℂ) • ((1 + ZZ) * (1 - XX)) := by
            rw [hA2, hB2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            norm_num
    rw [hR, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, smul_smul, ← add_smul]
    norm_num
  have hM1 : (1 - (1 - R)).PosSemidef := by
    rw [sub_sub_cancel]
    exact posSemidef_of_mul_self_eq_add hRH hR2
  have hM2 : (1 + (1 - R)).PosSemidef := by
    refine posSemidef_of_mul_self_eq_add ?_ ?_
    · rw [conjTranspose_add, conjTranspose_sub, conjTranspose_one, hRH]
    · simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, hR2]
      abel
  set s : ℂ := ((1 / 14 : ℝ) : ℂ) with hs
  set e0 : Fin 2 → Fin 2 := ![0, 0] with he0
  set e1 : Fin 2 → Fin 2 := ![1, 1] with he1
  obtain ⟨X, hB, hX⟩ := hfb ((1 : ℂ) • Pi.single e0 1 + s • Pi.single e1 1)
    (s • Pi.single e0 1 + (1 : ℂ) • Pi.single e1 1) (1 - R) hM1 hM2
  set η : ℝ := 1 - 4 * p / 3 with hη
  have hηe : 2629 / 3750 < η := by linarith
  have hη1 : η ≤ 1 := by linarith
  -- the left side of `FidelityBound p 2`: Re tr(M N(Γ))/2 = s(1 - b) + (1 + s²) b, b = η²
  have hT0 : (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) =
      tensorStr fun _ => pauli 0 := by
    rw [← pauliStr_zero]
    rfl
  have hT31 : ZZ * XX = tensorStr fun _ => pauli 3 * pauli 1 := pauliStr_mul _ _
  have hMexp : 1 - R = (1 / 2 : ℂ) • ((1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) - ZZ +
      XX + ZZ * XX) := by
    rw [hR]
    simp only [mul_sub, add_mul, one_mul, mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    ring
  have hMt : ((1 - R) * krausMap (krausPow (depolarizing p) 2)
      (vecMulVec ((1 : ℂ) • Pi.single e0 1 + s • Pi.single e1 1)
        (star (s • Pi.single e0 1 + (1 : ℂ) • Pi.single e1 1)) +
       vecMulVec (s • Pi.single e0 1 + (1 : ℂ) • Pi.single e1 1)
        (star ((1 : ℂ) • Pi.single e0 1 + s • Pi.single e1 1)))).trace =
      ((2 * (1 / 14) * (1 - η ^ 2) + 2 * (1 + (1 / 14) ^ 2) * η ^ 2 : ℝ) : ℂ) := by
    rw [hMexp, krausMap_add, hT31, hT0]
    simp only [hZZ, hXX, pauliStr, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, trace_smul, trace_add, trace_sub, trace_tensorStr_krausMap_pair,
      adjointMap_depolarizing_pauli h0 hp1, adjointMap_depolarizing_pauli_mul h0 hp1]
    simp only [one_div, hs, Complex.ofReal_inv, Complex.ofReal_ofNat, star_inv₀, star_ofNat,
      one_mul, depolSiteC, Fin.isValue, ↓reduceIte, Complex.ofReal_one, pauli, cons_val_zero, he0,
      Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, cons_val_one, cons_val_fin_one,
      star_one, he1, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne, mul_zero, add_zero,
      zero_ne_one, Fin.reduceEq, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
      cons_val, of_apply, cons_val', mul_neg, neg_sub, zero_add, depolSiteA, cons_mul,
      Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, one_smul, tail_cons, zero_smul,
      empty_vecMul, neg_smul, neg_cons, neg_zero, neg_empty, empty_mul, Equiv.symm_apply_apply,
      inv_pow, Complex.ofReal_add, Complex.ofReal_pow]
    rw [hη]
    push_cast
    ring
  rw [hMt, Complex.ofReal_re, trace_two_sites, Complex.add_re, Complex.add_re,
    Complex.add_re, ← he0, ← he1] at hX
  set ρ := krausMap (krausPow (depolarizing p) 2)
    (vecMulVec ((1 : ℂ) • Pi.single e0 1 + s • Pi.single e1 1)
      (star ((1 : ℂ) • Pi.single e0 1 + s • Pi.single e1 1))) with hρ
  set σ := krausMap (krausPow (depolarizing p) 2)
    (vecMulVec (s • Pi.single e0 1 + (1 : ℂ) • Pi.single e1 1)
      (star (s • Pi.single e0 1 + (1 : ℂ) • Pi.single e1 1))) with hσ
  obtain ⟨r00, hr00⟩ : ∃ r : ℝ, r = ((1 + η) / 2) ^ 2 + (1 / 14) ^ 2 * ((1 - η) / 2) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨r11, hr11⟩ : ∃ r : ℝ, r = ((1 - η) / 2) ^ 2 + (1 / 14) ^ 2 * ((1 + η) / 2) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨r01, hr01⟩ : ∃ r : ℝ, r = (1 + η) / 2 * ((1 - η) / 2) * (1 + (1 / 14) ^ 2) :=
    ⟨_, rfl⟩
  have hρ00 : ρ e0 e0 = (r00 : ℂ) := by
    rw [hρ, krausMap_pair_apply_self, hr00]
    simp only [star_one, mul_one, he0, Fin.isValue, cons_val_zero,
      adjointMap_depol_single_apply h0 hp1, ↓reduceIte, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, cons_val_one, cons_val_fin_one, one_mul, hs, one_div,
      Complex.ofReal_inv, star_inv₀, star_ofNat, he1, one_ne_zero, Complex.ofReal_zero, mul_zero,
      add_zero, zero_ne_one, sub_sub_cancel, inv_pow, Complex.ofReal_pow]
    rw [hη]
    push_cast
    ring
  have hρ11 : ρ e1 e1 = (r11 : ℂ) := by
    rw [hρ, krausMap_pair_apply_self, hr11]
    simp only [star_one, mul_one, he1, Fin.isValue, cons_val_zero, he0,
      adjointMap_depol_single_apply h0 hp1, ↓reduceIte, one_ne_zero, sub_sub_cancel,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, cons_val_one, cons_val_fin_one,
      one_mul, hs, one_div, Complex.ofReal_inv, star_inv₀, star_ofNat, Complex.ofReal_zero,
      mul_zero, add_zero, zero_ne_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub,
      inv_pow, Complex.ofReal_pow]
    rw [hη]
    push_cast
    ring
  have hρ01 : ρ ![0, 1] ![0, 1] = (r01 : ℂ) := by
    rw [hρ, krausMap_pair_apply_self, hr01]
    simp only [star_one, mul_one, Fin.isValue, cons_val_zero, he0,
      adjointMap_depol_single_apply h0 hp1, ↓reduceIte, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, cons_val_one, cons_val_fin_one, one_ne_zero, sub_sub_cancel, one_mul,
      hs, one_div, Complex.ofReal_inv, star_inv₀, star_ofNat, he1, Complex.ofReal_zero, mul_zero,
      add_zero, zero_ne_one, inv_pow, Complex.ofReal_pow]
    rw [hη]
    push_cast
    ring
  have hρ10 : ρ ![1, 0] ![1, 0] = (r01 : ℂ) := by
    rw [hρ, krausMap_pair_apply_self, hr01]
    simp only [star_one, mul_one, Fin.isValue, cons_val_zero, he0,
      adjointMap_depol_single_apply h0 hp1, ↓reduceIte, one_ne_zero, sub_sub_cancel,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, cons_val_one, cons_val_fin_one,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub, one_mul, hs, one_div,
      Complex.ofReal_inv, star_inv₀, star_ofNat, he1, Complex.ofReal_zero, mul_zero, add_zero,
      zero_ne_one, inv_pow, Complex.ofReal_pow]
    rw [hη]
    push_cast
    ring
  have hσ00 : σ e0 e0 = (r11 : ℂ) := by
    rw [hσ, krausMap_pair_apply_self, hr11]
    simp only [hs, one_div, Complex.ofReal_inv, Complex.ofReal_ofNat, star_inv₀, star_ofNat, he0,
      Fin.isValue, cons_val_zero, adjointMap_depol_single_apply h0 hp1, ↓reduceIte,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub,
      Complex.ofReal_mul, cons_val_one, cons_val_fin_one, star_one, mul_one, he1, one_ne_zero,
      Complex.ofReal_zero, mul_zero, add_zero, one_mul, zero_ne_one, sub_sub_cancel, inv_pow,
      Complex.ofReal_pow]
    rw [hη]
    push_cast
    ring
  have hσ11 : σ e1 e1 = (r00 : ℂ) := by
    rw [hσ, krausMap_pair_apply_self, hr00]
    simp only [hs, one_div, Complex.ofReal_inv, Complex.ofReal_ofNat, star_inv₀, star_ofNat, he1,
      Fin.isValue, cons_val_zero, he0, adjointMap_depol_single_apply h0 hp1, ↓reduceIte,
      one_ne_zero, sub_sub_cancel, Complex.ofReal_div, Complex.ofReal_mul, cons_val_one,
      cons_val_fin_one, star_one, mul_one, Complex.ofReal_zero, mul_zero, add_zero, one_mul,
      zero_ne_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub, inv_pow,
      Complex.ofReal_pow]
    rw [hη]
    push_cast
    ring
  have hσ01 : σ ![0, 1] ![0, 1] = (r01 : ℂ) := by
    rw [hσ, krausMap_pair_apply_self, hr01]
    simp only [hs, one_div, Complex.ofReal_inv, Complex.ofReal_ofNat, star_inv₀, star_ofNat,
      Fin.isValue, cons_val_zero, he0, adjointMap_depol_single_apply h0 hp1, ↓reduceIte,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub,
      Complex.ofReal_mul, cons_val_one, cons_val_fin_one, one_ne_zero, sub_sub_cancel, star_one,
      mul_one, he1, Complex.ofReal_zero, mul_zero, add_zero, one_mul, zero_ne_one, inv_pow,
      Complex.ofReal_pow]
    rw [hη]
    push_cast
    ring
  have hσ10 : σ ![1, 0] ![1, 0] = (r01 : ℂ) := by
    rw [hσ, krausMap_pair_apply_self, hr01]
    simp only [hs, one_div, Complex.ofReal_inv, Complex.ofReal_ofNat, star_inv₀, star_ofNat,
      Fin.isValue, cons_val_zero, he0, adjointMap_depol_single_apply h0 hp1, ↓reduceIte,
      one_ne_zero, sub_sub_cancel, Complex.ofReal_div, Complex.ofReal_mul, cons_val_one,
      cons_val_fin_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub, star_one,
      mul_one, he1, Complex.ofReal_zero, mul_zero, add_zero, one_mul, zero_ne_one, inv_pow,
      Complex.ofReal_pow]
    rw [hη]
    push_cast
    ring
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (1 / 14) * (1 - η ^ 2) + (1 + (1 / 14) ^ 2) * η ^ 2 - 2 * r01 :=
    ⟨_, rfl⟩
  have hb : 6911641 / 14062500 < η ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hηe) (by linarith : (0 : ℝ) < η + 2629 / 3750)]
  have hLpos : 0 < L := by
    rw [hL, hr01]
    nlinarith [hb]
  have hr00pos : 0 < r00 := by
    rw [hr00]
    nlinarith [sq_nonneg ((1 - η) / 2), mul_pos (by linarith : (0 : ℝ) < (1 + η) / 2)
      (by linarith : (0 : ℝ) < (1 + η) / 2)]
  have hQ : 0 < L ^ 2 - 4 * r00 * r11 := by
    rw [hL, hr00, hr11, hr01]
    nlinarith [hb, sq_nonneg (η ^ 2 - 6911641 / 14062500)]
  have m00 := blockOp_diag_minor hB e0 L (2 * r00)
  have m11 := blockOp_diag_minor hB e1 (2 * r00) L
  have m01 := blockOp_diag_minor hB ![0, 1] 1 1
  have m10 := blockOp_diag_minor hB ![1, 0] 1 1
  rw [hρ00, hσ00, Complex.ofReal_re, Complex.ofReal_re] at m00
  rw [hρ11, hσ11, Complex.ofReal_re, Complex.ofReal_re] at m11
  rw [hρ01, hσ01, Complex.ofReal_re] at m01
  rw [hρ10, hσ10, Complex.ofReal_re] at m10
  have hsum : L ≤ (X e0 e0).re + (X e1 e1).re := by
    rw [hL]
    linarith
  have h4 : 4 * L * r00 * L ≤ 4 * L * r00 * ((X e0 e0).re + (X e1 e1).re) :=
    mul_le_mul_of_nonneg_left hsum (mul_pos (mul_pos four_pos hLpos) hr00pos).le
  have hkey : r00 * (L ^ 2 - 4 * r00 * r11) ≤ 0 := by
    linarith
  have := mul_pos hr00pos hQ
  linarith

/-- The fidelity bound fails on `[0, 1121/5000)` at one `m`, namely `m = 2`. -/
theorem exists_not_fidelityBound_two (h0 : 0 ≤ p) (hp : p < 1121 / 5000) :
    ∃ m : ℕ, ¬ FidelityBound p m :=
  ⟨2, not_fidelityBound_two h0 hp⟩

/-- Satisfiability witness of the hypotheses of `not_fidelityBound_two`. -/
theorem not_fidelityBound_two_zero : ¬ FidelityBound 0 2 :=
  not_fidelityBound_two le_rfl (by norm_num)

end GHZTwo

end DepolarizingThreshold
