import DepolarizingThreshold.NormErasureMono

/-! The form test of a pair of maps, and the norm test beside a fixed channel.

`PairFormTest K Ψ₁ Ψ₂` is the inequality `N(H₁ + iH₂) N(H₁ + iH₂)ᴴ ≤ Ψ₁(H₁²) + Ψ₂(H₂²)` for all
Hermitian `H₁, H₂`, with `N` the Heisenberg map of `K`. For a trace-preserving `K` and `Ψᵢ(1) ≤ 1`
the shift `H ↦ H + a 1`, `a` real, turns the test into a quadratic in `a` with leading
coefficient `-xᴴ(1 - Ψᵢ(1))x ≤ 0`, so its linear coefficient `2 xᴴ(Ψᵢ(H) - N(H))x` vanishes
(`dotProduct_eq_of_forall_form`). The test is therefore the symmetrized Schwarz test
(`pairFormTest_iff_schwarzTest`), and beside the half-erasure channel it fails for every pair
`Ψ₁, Ψ₂` whenever `y³ - 4y + 2 > 0`, `y = 2 - 4p/3` (`not_pairFormTest_halfErasure_of_cubic`).

The norm test of `K ⊗ E` gives the norm test of `K` for a trace-preserving `E`: test at `A ⊗ 1`,
`B ⊗ 1` and restrict to the vectors `x ⊗ |c₀⟩` (`normTest_of_tensor_right`). So the norm test of
every `D_p^{⊗m} ⊗ E` is the norm law at `p` with `E` added (`normLaw_of_forall_normTest_tensor`),
and at one `p < 1/4` it refutes `Statement` (`not_statement_of_forall_normTest_halfErasure`).

Tactic marks: `decide`: none; `fin_cases`: 1 site (`blockOp_kronecker_one_submatrix`, the four
blocks of one identity); `omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-! ### The right factor of the norm test -/

section Right

variable {κ μ α γ : Type*}

/-- `1 - Y ⊗ 1 = (1 - Y) ⊗ 1`. -/
theorem one_sub_kronecker_one [DecidableEq α] [DecidableEq γ] (Y : Matrix α α ℂ) :
    (1 : Matrix (α × γ) (α × γ) ℂ) - Y ⊗ₖ (1 : Matrix γ γ ℂ) =
      (1 - Y) ⊗ₖ (1 : Matrix γ γ ℂ) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases hab : a = b <;> by_cases hxy : x = y <;>
    simp [kroneckerMap_apply, one_apply, hab, hxy]

/-- The block operator of `T ⊗ 1` restricted to the vectors `x ⊗ |c₀⟩`. -/
theorem blockOp_kronecker_one_submatrix [DecidableEq α] [DecidableEq γ] (c₀ : γ)
    (T : Matrix α α ℂ) :
    (blockOp 1 (T ⊗ₖ (1 : Matrix γ γ ℂ)) 1).submatrix (fun z : Fin 2 × α => (z.1, (z.2, c₀)))
      (fun z : Fin 2 × α => (z.1, (z.2, c₀))) = blockOp 1 T 1 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    simp [blockOp, one_apply, kroneckerMap_apply, conjTranspose_apply]

/-- The test of `K ⊗ N` gives the test of `K` for a trace-preserving `N`: apply it at `A ⊗ 1`,
`B ⊗ 1` and restrict to the vectors `x ⊗ |c₀⟩`. -/
theorem normTest_of_tensor_right [Fintype κ] [Fintype μ] [Fintype α] [Fintype γ] [DecidableEq α]
    [DecidableEq γ] [Nonempty γ] {K : κ → Matrix α α ℂ} {N : μ → Matrix γ γ ℂ}
    (hN : IsTracePreserving N) (h : NormTest (tensor K N)) : NormTest K := by
  intro A B ha1 ha2 hb1 hb2 c s hcs
  obtain ⟨c₀⟩ := ‹Nonempty γ›
  have hs : ∀ {Y : Matrix α α ℂ}, (1 - Y).PosSemidef →
      (1 - Y ⊗ₖ (1 : Matrix γ γ ℂ)).PosSemidef := fun hY => by
    rw [one_sub_kronecker_one]
    exact hY.kronecker PosSemidef.one
  have ha : ∀ {Y : Matrix α α ℂ}, (1 + Y).PosSemidef →
      (1 + Y ⊗ₖ (1 : Matrix γ γ ℂ)).PosSemidef := fun hY => by
    rw [← one_kronecker_one, ← add_kronecker]
    exact hY.kronecker PosSemidef.one
  have hk : ∀ Y : Matrix α α ℂ,
      adjointMap (tensor K N) (Y ⊗ₖ (1 : Matrix γ γ ℂ)) = adjointMap K Y ⊗ₖ 1 := fun Y => by
    rw [adjointMap_tensor_kronecker, adjointMap_one hN]
  have H := h _ _ (hs ha1) (ha ha2) (hs hb1) (ha hb2) c s hcs
  rw [hk, hk, ← smul_kronecker, ← smul_kronecker, ← add_kronecker] at H
  have H2 := H.submatrix (fun z : Fin 2 × α => (z.1, (z.2, c₀)))
  rwa [blockOp_kronecker_one_submatrix] at H2

end Right

/-- The norm test of every `D_p^{⊗m} ⊗ E`, `E` trace preserving, gives the norm law at `p`. -/
theorem normLaw_of_forall_normTest_tensor {μ γ : Type*} [Fintype μ] [Fintype γ] [DecidableEq γ]
    [Nonempty γ] {E : μ → Matrix γ γ ℂ} (hE : IsTracePreserving E) {p : ℝ}
    (h : ∀ m : ℕ, NormTest (tensor (krausPow (depolarizing p) m) E)) : NormLaw p :=
  normLaw_iff_forall_normTest.mpr fun m => normTest_of_tensor_right hE (h m)

/-- The norm test of every `D_p^{⊗m} ⊗ E` beside the half-erasure channel at one `p ∈ [0, 1/4)`
refutes `Statement`. -/
theorem not_statement_of_forall_normTest_halfErasure {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1 / 4)
    (h : ∀ m : ℕ, NormTest (tensor (krausPow (depolarizing p) m) halfErasure)) : ¬ Statement :=
  not_statement_of_normLaw h0 h1
    (normLaw_of_forall_normTest_tensor isTracePreserving_halfErasure h)

/-! ### The form test of a pair of maps -/

/-- A real quadratic `q + 2a d - a² r` that is `≥ 0` for every real `a`, with `r ≥ 0`, has
`d = 0`. -/
theorem eq_zero_of_forall_quadratic_nonneg {q d r : ℂ} (hr : 0 ≤ r)
    (h : ∀ a : ℝ, 0 ≤ q + ((2 * a : ℝ) : ℂ) * d - ((a ^ 2 : ℝ) : ℂ) * r) : d = 0 := by
  have hre : ∀ a : ℝ, 0 ≤ q.re + 2 * a * d.re - a ^ 2 * r.re := fun a => by
    have h1 := (Complex.le_def.mp (h a)).1
    simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at h1
    linarith
  have him : ∀ a : ℝ, 0 = q.im + 2 * a * d.im - a ^ 2 * r.im := fun a => by
    have h1 := (Complex.le_def.mp (h a)).2
    simp only [Complex.zero_im, Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul] at h1
    linarith
  have hri : 0 = r.im := by
    have h1 := (Complex.le_def.mp hr).2
    simp only [Complex.zero_im] at h1
    exact h1
  have hrr : 0 ≤ r.re := by
    have h1 := (Complex.le_def.mp hr).1
    simp only [Complex.zero_re] at h1
    exact h1
  have hdi : d.im = 0 := by
    have i0 := him 0
    have i1 := him 1
    norm_num at i0 i1
    linarith
  have hdr : d.re = 0 := by
    by_contra hd
    set a : ℝ := -(q.re + 1) / (2 * d.re) with ha
    have e : 2 * a * d.re = -(q.re + 1) := by
      rw [ha]
      field_simp
    have key := hre a
    nlinarith [mul_nonneg (sq_nonneg a) hrr]
  exact Complex.ext hdr hdi

section Form

variable {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]

/-- The Heisenberg map of a Kraus family as a linear map. -/
noncomputable def adjointLinear (K : κ → Matrix β α ℂ) : Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun := adjointMap K
  map_add' := adjointMap_add K
  map_smul' := adjointMap_smul K

/-- The form test of a pair of maps: `N(H₁ + iH₂) N(H₁ + iH₂)ᴴ ≤ Ψ₁(H₁²) + Ψ₂(H₂²)` for all
Hermitian `H₁, H₂`, `N` the Heisenberg map of `K`. -/
def PairFormTest (K : κ → Matrix β α ℂ) (Ψ₁ Ψ₂ : Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ) : Prop :=
  ∀ H₁ H₂ : Matrix β β ℂ, H₁ᴴ = H₁ → H₂ᴴ = H₂ →
    (Ψ₁ (H₁ * H₁) + Ψ₂ (H₂ * H₂) -
      adjointMap K (H₁ + Complex.I • H₂) * (adjointMap K (H₁ + Complex.I • H₂))ᴴ).PosSemidef

/-- The shift `H ↦ H + a 1`: if `Ψ(H²) - N(H) N(H)ᴴ ⪰ 0` for every Hermitian `H` and
`Ψ(1) ≤ 1`, then `Ψ` and `N` have the same quadratic forms on Hermitian matrices. -/
theorem dotProduct_eq_of_forall_form [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K)
    {Ψ : Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ} (hΨ : (1 - Ψ 1).PosSemidef)
    (h : ∀ H : Matrix β β ℂ, Hᴴ = H →
      (Ψ (H * H) - adjointMap K H * (adjointMap K H)ᴴ).PosSemidef)
    {H : Matrix β β ℂ} (hH : Hᴴ = H) (x : α → ℂ) :
    star x ⬝ᵥ (Ψ H *ᵥ x) = star x ⬝ᵥ (adjointMap K H *ᵥ x) := by
  have hG : (adjointMap K H)ᴴ = adjointMap K H := by
    rw [← adjointMap_conjTranspose, hH]
  have key : ∀ a : ℝ, Ψ ((H + (a : ℂ) • 1) * (H + (a : ℂ) • 1)) -
      adjointMap K (H + (a : ℂ) • 1) * (adjointMap K (H + (a : ℂ) • 1))ᴴ =
      (Ψ (H * H) - adjointMap K H * adjointMap K H) +
        ((2 * a : ℝ) : ℂ) • (Ψ H - adjointMap K H) - ((a ^ 2 : ℝ) : ℂ) • (1 - Ψ 1) := by
    intro a
    have hA : adjointMap K (H + (a : ℂ) • 1) = adjointMap K H + (a : ℂ) • 1 := by
      rw [adjointMap_add, adjointMap_smul, adjointMap_one hK]
    have hS : (H + (a : ℂ) • 1) * (H + (a : ℂ) • 1) =
        H * H + ((2 * a : ℝ) : ℂ) • H + ((a ^ 2 : ℝ) : ℂ) • 1 := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.one_mul]
      push_cast
      module
    rw [hA, hS, map_add, map_add, map_smul, map_smul, conjTranspose_add, conjTranspose_smul,
      conjTranspose_one, hG, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.one_mul]
    push_cast
    module
  have hpos : ∀ a : ℝ, 0 ≤ star x ⬝ᵥ ((Ψ (H * H) - adjointMap K H * adjointMap K H) *ᵥ x) +
      ((2 * a : ℝ) : ℂ) * (star x ⬝ᵥ ((Ψ H - adjointMap K H) *ᵥ x)) -
      ((a ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ ((1 - Ψ 1) *ᵥ x)) := by
    intro a
    have hHa : (H + (a : ℂ) • 1)ᴴ = H + (a : ℂ) • 1 := by
      rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hH, Complex.star_def,
        Complex.conj_ofReal]
    have hP := (h _ hHa).dotProduct_mulVec_nonneg x
    rw [key a] at hP
    simpa only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul] using hP
  have hd := eq_zero_of_forall_quadratic_nonneg (hΨ.dotProduct_mulVec_nonneg x) hpos
  rw [sub_mulVec, dotProduct_sub, sub_eq_zero] at hd
  exact hd

/-- The form test of a pair gives the single form of the first map. -/
theorem form_left_of_pairFormTest {K : κ → Matrix β α ℂ}
    {Ψ₁ Ψ₂ : Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ} (h : PairFormTest K Ψ₁ Ψ₂) (H : Matrix β β ℂ)
    (hH : Hᴴ = H) : (Ψ₁ (H * H) - adjointMap K H * (adjointMap K H)ᴴ).PosSemidef := by
  have h1 := h H 0 hH (by simp)
  simpa using h1

/-- The form test of a pair gives the single form of the second map: `(iX)(iX)ᴴ = X Xᴴ`. -/
theorem form_right_of_pairFormTest {K : κ → Matrix β α ℂ}
    {Ψ₁ Ψ₂ : Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ} (h : PairFormTest K Ψ₁ Ψ₂) (H : Matrix β β ℂ)
    (hH : Hᴴ = H) : (Ψ₂ (H * H) - adjointMap K H * (adjointMap K H)ᴴ).PosSemidef := by
  have h1 := h 0 H (by simp) hH
  have e : adjointMap K (0 + Complex.I • H) * (adjointMap K (0 + Complex.I • H))ᴴ =
      adjointMap K H * (adjointMap K H)ᴴ := by
    rw [zero_add, adjointMap_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [e] at h1
  simpa using h1

/-- The form test of a pair of maps with `Ψᵢ(1) ≤ 1` gives the symmetrized Schwarz test. -/
theorem schwarzTest_of_pairFormTest [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K)
    {Ψ₁ Ψ₂ : Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ} (h₁ : (1 - Ψ₁ 1).PosSemidef)
    (h₂ : (1 - Ψ₂ 1).PosSemidef) (h : PairFormTest K Ψ₁ Ψ₂) : SchwarzTest K := by
  intro L
  obtain ⟨X, Y, hX, hY, rfl⟩ : ∃ X Y : Matrix β β ℂ, Xᴴ = X ∧ Yᴴ = Y ∧
      L = X + Complex.I • Y := by
    refine ⟨((1 / 2 : ℝ) : ℂ) • (L + Lᴴ), (((1 / 2 : ℝ) : ℂ) * -Complex.I) • (L - Lᴴ), ?_, ?_, ?_⟩
    · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, Complex.star_def,
        Complex.conj_ofReal, add_comm]
    · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def,
        map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I]
      module
    · match_scalars <;>
        first | ring1 | linear_combination (1 / 2 : ℂ) * Complex.I_sq |
          linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  have hXX : (X * X)ᴴ = X * X := by rw [conjTranspose_mul, hX]
  have hYY : (Y * Y)ᴴ = Y * Y := by rw [conjTranspose_mul, hY]
  have hW := h X Y hX hY
  have hZ : (adjointMap K (X * X) + adjointMap K (Y * Y) -
      adjointMap K (X + Complex.I • Y) * (adjointMap K (X + Complex.I • Y))ᴴ).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · unfold Matrix.IsHermitian
      rw [conjTranspose_sub, conjTranspose_add, ← adjointMap_conjTranspose,
        ← adjointMap_conjTranspose, hXX, hYY, conjTranspose_mul, conjTranspose_conjTranspose]
    · have hv := hW.dotProduct_mulVec_nonneg v
      have e1 := dotProduct_eq_of_forall_form hK h₁ (form_left_of_pairFormTest h) hXX v
      have e2 := dotProduct_eq_of_forall_form hK h₂ (form_right_of_pairFormTest h) hYY v
      simp only [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add] at hv ⊢
      rw [← e1, ← e2]
      exact hv
  rw [mul_conjTranspose_add_swap hX hY, adjointMap_smul, adjointMap_add, ← smul_sub]
  exact hZ.smul zero_le_two

/-- The symmetrized Schwarz test gives the form test of the pair `(N, N)`. -/
theorem pairFormTest_adjointLinear_of_schwarzTest {K : κ → Matrix β α ℂ} (h : SchwarzTest K) :
    PairFormTest K (adjointLinear K) (adjointLinear K) := by
  intro X Y hX hY
  have h2 := h (X + Complex.I • Y)
  rw [mul_conjTranspose_add_swap hX hY, adjointMap_smul, ← smul_sub] at h2
  have h3 := h2.smul (Complex.zero_le_real.mpr (show (0 : ℝ) ≤ 1 / 2 by norm_num))
  rw [smul_smul] at h3
  have e : ((1 / 2 : ℝ) : ℂ) * 2 = 1 := by push_cast; norm_num
  rw [e, one_smul, adjointMap_add] at h3
  exact h3

/-- The form test with maps `Ψᵢ(1) ≤ 1` exists exactly when the symmetrized Schwarz test holds. -/
theorem pairFormTest_iff_schwarzTest [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K) :
    (∃ Ψ₁ Ψ₂ : Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ, (1 - Ψ₁ 1).PosSemidef ∧
      (1 - Ψ₂ 1).PosSemidef ∧ PairFormTest K Ψ₁ Ψ₂) ↔ SchwarzTest K := by
  constructor
  · rintro ⟨Ψ₁, Ψ₂, h₁, h₂, h⟩
    exact schwarzTest_of_pairFormTest hK h₁ h₂ h
  · intro h
    have h1 : (1 - adjointLinear K 1).PosSemidef := by
      change (1 - adjointMap K 1).PosSemidef
      rw [adjointMap_one hK, sub_self]
      exact PosSemidef.zero
    exact ⟨adjointLinear K, adjointLinear K, h1, h1, pairFormTest_adjointLinear_of_schwarzTest h⟩

end Form

/-! ### Beside the half-erasure channel -/

/-- No pair `Ψ₁, Ψ₂` with `Ψᵢ(1) ≤ 1` passes the form test of `D_p ⊗ E` when `y³ - 4y + 2 > 0`,
`y = 2 - 4p/3`. -/
theorem not_pairFormTest_halfErasure_of_cubic {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hc : 0 < (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2)
    {Ψ₁ Ψ₂ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ →ₗ[ℂ]
      Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (h₁ : (1 - Ψ₁ 1).PosSemidef) (h₂ : (1 - Ψ₂ 1).PosSemidef) :
    ¬ PairFormTest (tensor (depolarizing p) halfErasure) Ψ₁ Ψ₂ := fun h =>
  absurd ((HalfErasure.schwarzTest_halfErasure_iff h0 hp).mp
    (schwarzTest_of_pairFormTest (isTracePreserving_tensor
      (depolarizing_isTracePreserving h0 (by linarith)) isTracePreserving_halfErasure) h₁ h₂ h))
    (not_le.mpr hc)

/-- At the rational point `p = 4427/20000` no pair passes the form test of `D_p ⊗ E`. -/
theorem not_pairFormTest_halfErasure_point
    {Ψ₁ Ψ₂ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ →ₗ[ℂ]
      Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (h₁ : (1 - Ψ₁ 1).PosSemidef) (h₂ : (1 - Ψ₂ 1).PosSemidef) :
    ¬ PairFormTest (tensor (depolarizing (4427 / 20000)) halfErasure) Ψ₁ Ψ₂ :=
  not_pairFormTest_halfErasure_of_cubic (by norm_num) (by norm_num) (by norm_num) h₁ h₂

end DepolarizingThreshold
