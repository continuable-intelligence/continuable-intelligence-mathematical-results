import IsoholonomicMixed.Necessity
import IsoholonomicMixed.Carpenter

/-! # The criteria, the threshold and the full-rank nondegenerate case -/

namespace IsoholonomicMixed

open Matrix Set NormedSpace
open scoped ComplexOrder

section Total

variable {N l : ℕ} {m : Fin l → ℕ}

/-- All frames as one matrix. -/
def total (E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ) : Matrix (Fin N) (Σ j, Fin (m j)) ℂ :=
  Matrix.of fun r x => E x.1 r x.2

theorem total_gram {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E) :
    (total E)ᴴ * total E = 1 := by
  ext ⟨j, a⟩ ⟨k, b⟩
  have e : ((total E)ᴴ * total E) ⟨j, a⟩ ⟨k, b⟩ = ((E j)ᴴ * E k) a b := rfl
  rw [e]
  by_cases h : j = k
  · subst h
    rw [hE.1]
    simp [Matrix.one_apply]
  · rw [hE.2 j k h, Matrix.zero_apply, Matrix.one_apply_ne fun h' => h (congrArg Sigma.fst h')]

theorem total_comp (E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (j k : Fin l) (a : Fin (m j)) (b : Fin (m k)) :
    ((total E)ᴴ * R * total E) ⟨j, a⟩ ⟨k, b⟩ = ((E j)ᴴ * R * E k) a b := rfl

theorem frames_mul {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E)
    {U : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ} (hU : ∀ j, (U j)ᴴ * U j = 1) :
    IsFrames fun j => E j * U j := by
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (E j)ᴴ, hE.1, Matrix.one_mul, hU]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (E j)ᴴ, hE.2 j k hjk,
      Matrix.zero_mul, Matrix.mul_zero]

end Total

theorem StrongCriterion.spectral {N l : ℕ} {m : Fin l → ℕ}
    {Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ}
    (hΓ : ∀ j, Γ j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ)) (h : StrongCriterion N Γ) :
    SpectralCriterion N Γ := by
  obtain ⟨S, h0, h1, hr, hb⟩ := h
  exact ⟨S, h0, h1, hr, fun j => by rw [hb]; exact (spectralLog_isUnitLog (Γ j) (hΓ j)).2.2⟩

theorem strong_of_attained {N l : ℕ} {m : Fin l → ℕ} {p : Fin l → ℝ} (hp : ∀ j, 0 < p j)
    (hinj : Function.Injective p) {T : ℝ} (hT : 0 < T)
    {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E)
    {Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ} (h : Attained p T E Γ) : StrongCriterion N Γ := by
  obtain ⟨F, F', hL, rfl, hFT, hlen⟩ := h
  have hΓ : (fun j => (F 0 j)ᴴ * F T j) = Γ := by
    funext j
    rw [hFT, ← Matrix.mul_assoc, hE.1, Matrix.one_mul]
  have h := (loop_analysis hp hinj hT hL).2
  rw [hΓ] at h
  exact h hlen

theorem projection_of_spectral {N l : ℕ} {m : Fin l → ℕ}
    {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E)
    {Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ} (h : SpectralCriterion N Γ) :
    ProjectionCriterion E Γ := by
  classical
  obtain ⟨S, h0, h1, hr, hb⟩ := h
  have hS := h0.isHermitian
  set u := eigenUnit hS
  set U : Matrix (Σ j, Fin (m j)) (Σ j, Fin (m j)) ℂ := u.1
  have hUU : Uᴴ * U = 1 := u.inv_mul
  have hUU' : U * Uᴴ = 1 := u.mul_inv
  have hSU : S = U * diagonal (fun x => (hS.eigenvalues x : ℂ)) * Uᴴ := eq_conj_diagonal hS
  have hq := fun x => eigenvalues_mem_unit hS h0 h1 x
  let H : Finset (Σ j, Fin (m j)) :=
    Finset.univ.filter fun x => hS.eigenvalues x - hS.eigenvalues x ^ 2 ≠ 0
  have hcard : (S - S * S).rank = H.card := by
    rw [sub_mul_self_conj_diagonal hS, rank_units_conj, rank_diagonal, Fintype.card_subtype]
    congr 1
    refine Finset.filter_congr fun x _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero
  have hgram : (total E * U)ᴴ * (total E * U) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (total E)ᴴ, total_gram hE,
      Matrix.one_mul, hUU]
  obtain ⟨R, hR, hRR, hd, ho⟩ := exists_grouped_projection (total E * U) hgram hS.eigenvalues
    (fun x => (hq x).1) (fun x => (hq x).2) id H
    (fun g hg => by
      have hg' : hS.eigenvalues g - hS.eigenvalues g ^ 2 = 0 := by
        by_contra hne
        exact hg (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      have hsum : ∑ x, (if id x = g then hS.eigenvalues x else 0) = hS.eigenvalues g := by simp
      rw [hsum]
      have hz : hS.eigenvalues g * (1 - hS.eigenvalues g) = 0 := by linarith
      rcases mul_eq_zero.1 hz with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · exact ⟨1, by push_cast; linarith⟩)
    (by rw [← hcard, Fintype.card_sigma]; simpa using hr)
  have hdiag : (total E * U)ᴴ * R * (total E * U) =
      diagonal (fun x => (hS.eigenvalues x : ℂ)) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [hd, diagonal_apply_eq]
    · rw [ho x y hxy, diagonal_apply_ne _ hxy]
  have hcomp : (total E)ᴴ * R * total E = S := by
    rw [hSU, ← hdiag, conjTranspose_mul]
    calc (total E)ᴴ * R * total E = (U * Uᴴ) * ((total E)ᴴ * R * total E) * (U * Uᴴ) := by
          rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨R, hR, hRR, fun j => ?_⟩
  rw [← hb j]
  congr 2
  ext a b
  rw [submatrix_apply, ← hcomp, total_comp]

/-- Sufficiency of the threshold. -/
theorem projection_of_threshold {N l : ℕ} {m : Fin l → ℕ}
    {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E)
    (hN : ∑ j, m j + Finset.univ.sup m ≤ N) {Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ}
    (hΓ : ∀ j, Γ j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ)) : ProjectionCriterion E Γ := by
  choose U q hUU hUU' hq0 hq1 hPU hΓU hiso using fun j => block_phases (hΓ j)
  let γ : (Σ j, Fin (m j)) → Fin (Finset.univ.sup m) := fun x =>
    ⟨x.2, x.2.2.trans_le (Finset.le_sup (Finset.mem_univ x.1))⟩
  obtain ⟨R, hR, hRR, hd, ho⟩ := exists_grouped_projection (total fun j => E j * U j)
    (total_gram (frames_mul hE hUU)) (fun x => q x.1 x.2) (fun x => hq0 x.1 x.2)
    (fun x => hq1 x.1 x.2) γ Finset.univ (fun g hg => absurd (Finset.mem_univ g) hg)
    (by rw [Fintype.card_sigma, Finset.card_univ, Fintype.card_fin]; simpa using hN)
  refine ⟨R, hR, hRR, fun j => ?_⟩
  have hj : (E j * U j)ᴴ * R * (E j * U j) = diagonal fun a => (q j a : ℂ) := by
    ext a b
    rw [← total_comp (fun j => E j * U j) R j j a b]
    by_cases hab : a = b
    · subst hab
      rw [hd, diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hab]
      refine ho _ _ fun h => hab ?_
      have := congrArg Fin.val h
      exact Fin.ext this
  have hcomp : (E j)ᴴ * R * E j = spectralLog (Γ j) := by
    rw [hPU j, ← hj, conjTranspose_mul]
    calc (E j)ᴴ * R * E j = (U j * (U j)ᴴ) * ((E j)ᴴ * R * E j) * (U j * (U j)ᴴ) := by
          rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hcomp]
  exact (spectralLog_isUnitLog (Γ j) (hΓ j)).2.2

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_factor {X : Type*} [Fintype X] {S : Matrix X X ℂ}
    (h : S.PosSemidef) : ∃ C : Matrix X X ℂ, S = Cᴴ * C := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨B, hB⟩

open scoped Matrix.Norms.L2Operator in
theorem spectralLog_scalar {k : ℕ} (z : ℂ) :
    spectralLog (z • (1 : Matrix (Fin k) (Fin k) ℂ)) = spectralAngle z • 1 := by
  have h := cfc_algebraMap (A := Matrix (Fin k) (Fin k) ℂ) (p := IsStarNormal) z spectralAngle
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  exact h

theorem spectralAngle_one : spectralAngle 1 = 0 := by simp [spectralAngle]

theorem spectralAngle_neg_one : spectralAngle (-1) = 1 / 2 := by
  have e : -(Complex.arg (-1)) / (2 * Real.pi) = -(1 / 2 : ℝ) := by
    rw [Complex.arg_neg_one]
    field_simp
  unfold spectralAngle
  rw [e]
  have h : Int.fract (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, -1, by norm_num⟩
  rw [h]
  push_cast
  ring

/-- Necessity of the threshold. -/
theorem threshold_of_strong {N l : ℕ} {m : Fin l → ℕ} (hle : ∑ j, m j ≤ N)
    (h : ∀ Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ,
      (∀ j, Γ j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ)) → StrongCriterion N Γ) :
    ∑ j, m j + Finset.univ.sup m ≤ N := by
  classical
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    simp
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty m
  rw [ha]
  let z : Fin l → ℂ := fun j => if j = a then -1 else 1
  obtain ⟨S, h0, -, hr, hb⟩ := h (fun j => z j • 1) (fun j => by
    have hz : star (z j) * z j = 1 := by
      simp only [z]; split_ifs <;> simp
    have hu : (z j • (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ))ᴴ * (z j • 1) = 1 := by
      rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul, hz, one_smul]
    exact Unitary.mem_iff.2 ⟨hu, mul_eq_one_comm.1 hu⟩)
  let d : (Σ j, Fin (m j)) → ℂ := fun x => if x.1 = a then 1 / 2 else 0
  have hdiagblock : ∀ j x y, S ⟨j, x⟩ ⟨j, y⟩ = if x = y then d ⟨j, x⟩ else 0 := by
    intro j x y
    have e := congrFun (congrFun (hb j) x) y
    rw [submatrix_apply, spectralLog_scalar] at e
    rw [e, Matrix.smul_apply, Matrix.one_apply]
    simp only [z, d]
    split_ifs <;> simp [spectralAngle_one, spectralAngle_neg_one]
  obtain ⟨C, hC⟩ := exists_factor h0
  have hzero : ∀ x : Σ j, Fin (m j), x.1 ≠ a → ∀ r, C r x = 0 := by
    rintro ⟨j, x⟩ hj r
    have e := hdiagblock j x x
    rw [if_pos rfl, hC, Matrix.mul_apply] at e
    simp only [d, if_neg hj, conjTranspose_apply] at e
    have e' : ∑ r, (Complex.normSq (C r ⟨j, x⟩) : ℂ) = 0 := by
      rw [← e]
      exact Finset.sum_congr rfl fun r _ => by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    have e2 : ∑ r, Complex.normSq (C r ⟨j, x⟩) = 0 := by exact_mod_cast e'
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun r _ => Complex.normSq_nonneg _).1 e2 r (Finset.mem_univ r))
  have hS : S = diagonal d := by
    ext ⟨j, x⟩ ⟨k, y⟩
    by_cases hj : j = a
    · by_cases hk : k = a
      · have hjk : j = k := hj.trans hk.symm
        subst hjk
        rw [hdiagblock, diagonal_apply]
        simp
      · rw [diagonal_apply_ne _ fun h => hk ((congrArg Sigma.fst h).symm.trans hj), hC,
          Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ => by rw [hzero ⟨k, y⟩ hk, mul_zero]
    · have hd : diagonal d ⟨j, x⟩ ⟨k, y⟩ = 0 := by
        rw [diagonal_apply]
        split_ifs <;> simp [d, hj]
      rw [hd, hC, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun r _ => by
        rw [conjTranspose_apply, hzero ⟨j, x⟩ hj, star_zero, zero_mul]
  have hrank : (S - S * S).rank = m a := by
    rw [hS, diagonal_mul_diagonal, diagonal_sub, rank_diagonal]
    have e : ∀ x : Σ j, Fin (m j), d x - d x * d x ≠ 0 ↔ x.1 = a := by
      intro x
      simp only [d]
      split_ifs with hx <;> simp [hx]
      norm_num
    rw [Fintype.card_congr (Equiv.subtypeEquivRight e), Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_sigma, Finset.sum_eq_single a]
    · simp
    · intro j _ hj
      simp [hj]
    · exact fun h => absurd (Finset.mem_univ _) h
  omega

/-! ### Full rank and simple spectrum -/

theorem exp_fin_one (M : Matrix (Fin 1) (Fin 1) ℂ) : (exp M) 0 0 = Complex.exp (M 0 0) := by
  have e : M = Matrix.diagonal fun _ => M 0 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hi, hj, diagonal_apply_eq]
  conv_lhs => rw [e]
  rw [Matrix.exp_diagonal, diagonal_apply_eq, Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem projection_trace {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : Rᴴ = R) (hRR : R * R = R) :
    ∃ z : ℤ, R.trace = z := by
  have hH : R.IsHermitian := hR
  have hv : ∀ i, ∃ z : ℤ, (hH.eigenvalues i : ℂ) = z := by
    intro i
    have h1 := hH.mulVec_eigenvectorBasis i
    have h2 : R *ᵥ (R *ᵥ ⇑(hH.eigenvectorBasis i)) = R *ᵥ ⇑(hH.eigenvectorBasis i) := by
      rw [mulVec_mulVec, hRR]
    rw [h1, mulVec_smul, h1, smul_smul] at h2
    have hne : (⇑(hH.eigenvectorBasis i) : Fin N → ℂ) ≠ 0 := fun h =>
      hH.eigenvectorBasis.toBasis.ne_zero i (by
        ext r
        simpa using congrFun h r)
    have h3 : (hH.eigenvalues i * hH.eigenvalues i - hH.eigenvalues i) •
        (⇑(hH.eigenvectorBasis i) : Fin N → ℂ) = 0 := by rw [sub_smul, h2, sub_self]
    have h4 := (smul_eq_zero.1 h3).resolve_right hne
    have h5 : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h | h
    · exact ⟨0, by rw [h]; simp⟩
    · exact ⟨1, by rw [sub_eq_zero.1 h]; simp⟩
  choose z hz using hv
  refine ⟨∑ i, z i, ?_⟩
  rw [hH.trace_eq_sum_eigenvalues, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hz i

theorem fullrank_iff {l : ℕ} {E : Fin l → Matrix (Fin l) (Fin 1) ℂ}
    (hE : IsFrames (m := fun _ => 1) E) {Γ : Fin l → Matrix (Fin 1) (Fin 1) ℂ}
    (hΓ : ∀ j, Γ j ∈ unitary (Matrix (Fin 1) (Fin 1) ℂ)) :
    ProjectionCriterion (m := fun _ => 1) E Γ ↔ ∏ j, Γ j 0 0 = 1 := by
  have htrace : ∀ R : Matrix (Fin l) (Fin l) ℂ, ∑ j, ((E j)ᴴ * R * E j) 0 0 = R.trace := by
    intro R
    let e : (Σ _ : Fin l, Fin 1) ≃ Fin l := Equiv.sigmaUnique (Fin l) fun _ => Fin 1
    let W : Matrix (Fin l) (Fin l) ℂ := (total (m := fun _ => 1) E).submatrix id e.symm
    have hW : Wᴴ * W = 1 := by
      have := congrArg (fun M => M.submatrix e.symm e.symm) (total_gram hE)
      simpa [W, conjTranspose_submatrix, ← submatrix_mul_equiv _ _ _ (Equiv.refl _) _] using this
    have hW' : W * Wᴴ = 1 := mul_eq_one_comm.1 hW
    have h1 : ∑ j, ((E j)ᴴ * R * E j) 0 0 = (Wᴴ * R * W).trace := rfl
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW', Matrix.one_mul]
  constructor
  · rintro ⟨R, hR, hRR, h⟩
    obtain ⟨z, hz⟩ := projection_trace hR hRR
    have e : ∀ j, Γ j 0 0 = Complex.exp (-(2 * Real.pi * Complex.I) * ((E j)ᴴ * R * E j) 0 0) := by
      intro j
      rw [← h j, exp_fin_one]
      rfl
    simp only [e]
    rw [← Complex.exp_sum, ← Finset.mul_sum, htrace, hz]
    refine Complex.exp_eq_one_iff.2 ⟨-z, ?_⟩
    push_cast
    ring
  · intro hprod
    have hlog := fun j => spectralLog_isUnitLog (Γ j) (hΓ j)
    let q : Fin l → ℝ := fun j => (spectralLog (Γ j) 0 0).re
    have hre : ∀ j, spectralLog (Γ j) 0 0 = q j := by
      intro j
      have h := (hlog j).1.diag_nonneg (i := 0)
      exact (Complex.eq_re_of_ofReal_le (r := 0) (by simpa using h))
    have h0 : ∀ j, 0 ≤ q j := by
      intro j
      have h := (hlog j).1.diag_nonneg (i := 0)
      rw [hre] at h
      exact_mod_cast h
    have h1 : ∀ j, q j ≤ 1 := by
      intro j
      have h := (hlog j).2.1.diag_nonneg (i := 0)
      rw [Matrix.sub_apply, hre, Matrix.one_apply_eq] at h
      have h' : (q j : ℂ) ≤ 1 := sub_nonneg.1 h
      exact_mod_cast h'
    have hexp : ∀ j, Complex.exp (-(2 * Real.pi * Complex.I) * q j) = Γ j 0 0 := by
      intro j
      rw [← hre, ← (hlog j).2.2, exp_fin_one]
      rw [(hlog j).2.2]
      rfl
    have hint : ∃ z : ℤ, ∑ j, q j = z := by
      simp only [← hexp] at hprod
      rw [← Complex.exp_sum, ← Finset.mul_sum] at hprod
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hprod
      refine ⟨-n, ?_⟩
      have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      have h3 : ((∑ j, q j : ℝ) : ℂ) = ((-n : ℤ) : ℂ) := by
        refine mul_left_cancel₀ h2 ?_
        push_cast
        linear_combination -hn
      exact_mod_cast h3
    obtain ⟨z, hz⟩ := hint
    obtain ⟨R, hR, hRR, hd, -⟩ := exists_grouped_projection (total (m := fun _ => 1) E)
      (total_gram hE) (fun x => q x.1) (fun x => h0 x.1) (fun x => h1 x.1)
      (fun _ => (() : Unit)) ∅ (fun _ _ => ⟨z, by
        rw [Fintype.sum_sigma]
        simpa using hz⟩) (by simp)
    refine ⟨R, hR, hRR, fun j => ?_⟩
    have e : (E j)ᴴ * R * E j = spectralLog (Γ j) := by
      ext a b
      have ha : a = 0 := Subsingleton.elim _ _
      have hb : b = 0 := Subsingleton.elim _ _
      rw [ha, hb, hre, ← total_comp (m := fun _ => 1) E R j j 0 0, hd]
    rw [e]
    exact (hlog j).2.2

/-- The main theorem. -/
theorem main : Statement := by
  refine ⟨?_, ?_⟩
  · intro N l m p hp hinj E hE T hT
    have hcycle : ∀ Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ,
        (∀ j, Γ j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ)) →
        (Attained p T E Γ ↔ ProjectionCriterion E Γ) ∧
        (Attained p T E Γ ↔ SpectralCriterion N Γ) := by
      intro Γ hΓ
      have a1 : Attained p T E Γ → SpectralCriterion N Γ := fun h =>
        (strong_of_attained hp hinj hT hE h).spectral hΓ
      have a2 : SpectralCriterion N Γ → ProjectionCriterion E Γ := projection_of_spectral hE
      have a3 : ProjectionCriterion E Γ → Attained p T E Γ :=
        attained_of_projection p hp hT E hE Γ
      exact ⟨⟨fun h => a2 (a1 h), a3⟩, ⟨a1, fun h => a3 (a2 h)⟩⟩
    refine ⟨?_, hcycle, ?_⟩
    · rintro F F' hL rfl
      have hfr := hL.2.2.1
      have m0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
      have mT : T ∈ Icc 0 T := right_mem_Icc.2 hT.le
      have hfact := fun j =>
        holonomy_facts hp hinj (hfr 0 m0) (hfr T mT) hL.2.2.2.2 j
      exact ⟨fun j => (hfact j).2, fun j => (hfact j).1, (loop_analysis hp hinj hT hL).1⟩
    · constructor
      · intro h
        refine threshold_of_strong ?_ fun Γ hΓ => strong_of_attained hp hinj hT hE (h Γ hΓ)
        have hr := rank_le_card_height (total E)
        rw [Fintype.card_fin, ← rank_conjTranspose_mul_self, total_gram hE, rank_one,
          Fintype.card_sigma] at hr
        simpa using hr
      · intro hN Γ hΓ
        exact attained_of_projection p hp hT E hE Γ (projection_of_threshold hE hN hΓ)
  · intro l p hp hinj E hE T hT Γ hΓ
    rw [← fullrank_iff hE hΓ]
    exact ⟨fun h => projection_of_spectral hE ((strong_of_attained hp hinj hT hE h).spectral hΓ),
      attained_of_projection p hp hT E hE Γ⟩

end IsoholonomicMixed
