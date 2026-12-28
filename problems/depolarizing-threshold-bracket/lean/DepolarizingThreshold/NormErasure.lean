import DepolarizingThreshold.ErasureAssisted
import DepolarizingThreshold.NormSchwarz

/-! The norm test beside the half-erasure channel.

`NormTest K` is the operator-norm law of `NormLaw` for one square Kraus family: for Hermitian
contractions `A, B` and `c² + s² ≤ 1` the block operator `[[1, T], [Tᴴ, 1]]`,
`T = c K†(A) + i s K†(B)`, is positive. `NormLaw p` is the norm test on every power of `D_p`
(`normLaw_iff_forall_normTest`), and the symmetrized Schwarz test gives the norm test for every
trace-preserving family (`normTest_of_schwarzTest`).

Law. In the steering form (`posSemidef_steering_of_normTest`, the Clifford conjugation of
`kappaLaw_of_normLaw`) the test bounds `c ψᴴ (Z ⊗ K†(A)) ψ + s ψᴴ (X ⊗ K†(B)) ψ` by `|ψ|²`.
Beside the half-erasure channel `E` one use of `D_p` fails the test at `p₁ = 4423/20000`, a
point above the frontier `3(2 - √2)/8` of the norm law (`kappaLaw_frontier`): the input is
`ψ = |0⟩ a + |1⟩ b` with integer `a, b`, the contractions are `A = 2P - 1`, `B = 2Q - 1` with
`P, Q` exact orthogonal projectors (`P = Pᴴ P` from the integer identities `projA_symm`,
`projA_sq`), and `c = s = 7071067/10⁷`; the value exceeds `|ψ|²` by the factor `1.0000117`.
The test of `D_p ⊗ E` is monotone in `p` (`D_{p'} = D_q ∘ D_p`, closure under post-composition
by a channel), so it fails for every `p ≤ p₁` (`not_normTest_halfErasure_of_le`). Consumer:
`half_lt_normErasure_value`, the erasure value of an invariant with the max law that certifies
the norm test. The power indicator of the depolarizing powers has the erasure value `1`
(`powerIndicator_halfErasure`): `ℂ³` is no power of `ℂ²`.

Tactic marks: `decide +kernel` 12 uses, each on one fixed integer certificate
(`projA_symm`, `projA_sq`, `projB_symm`, `projB_sq`, four bilinear values, four inner
products); `decide` 2 uses (`denA ≠ 0`, `denB ≠ 0`); `fin_cases` 2 sites
(`scaleKernel_normSite`: 16 cases of one fixed identity, `mulVec_kronecker_blockInput`: the
two block rows); `omega` 2 sites (the bound in `six`, `m ≠ 0` from `1 ≤ m` in
`not_isDepolarizingPower_halfErasure`).
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-! ### The norm test of one family -/

section Test

variable {κ α : Type*} [Fintype κ] [Fintype α] [DecidableEq α]

/-- The operator-norm test of a square Kraus family: `‖c K†(A) + i s K†(B)‖ ≤ 1` for Hermitian
contractions `A, B` and `c² + s² ≤ 1`, written as positivity of `[[1, T], [Tᴴ, 1]]`. -/
def NormTest (K : κ → Matrix α α ℂ) : Prop :=
  ∀ A B : Matrix α α ℂ, (1 - A).PosSemidef → (1 + A).PosSemidef → (1 - B).PosSemidef →
    (1 + B).PosSemidef → ∀ c s : ℝ, c ^ 2 + s ^ 2 ≤ 1 →
      (blockOp 1 ((c : ℂ) • adjointMap K A + ((s : ℂ) * Complex.I) • adjointMap K B) 1).PosSemidef

/-- The symmetrized Schwarz test gives the norm test. -/
theorem normTest_of_schwarzTest {K : κ → Matrix α α ℂ} (hK : IsTracePreserving K)
    (hS : SchwarzTest K) : NormTest K :=
  fun _ _ ha1 ha2 hb1 hb2 _ _ hcs =>
    blockOp_one_posSemidef (posSemidef_one_sub_mul_conjTranspose hK hS ha1 ha2 hb1 hb2 hcs)

/-- The norm test in the steering form: the pair `(Z, X)` on the first factor. -/
theorem posSemidef_steering_of_normTest {K : κ → Matrix α α ℂ} (h : NormTest K)
    {A B : Matrix α α ℂ} (ha1 : (1 - A).PosSemidef) (ha2 : (1 + A).PosSemidef)
    (hb1 : (1 - B).PosSemidef) (hb2 : (1 + B).PosSemidef) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 ≤ 1) :
    (1 - ((c : ℂ) • (pauli 3 ⊗ₖ adjointMap K A) +
      (s : ℂ) • (pauli 1 ⊗ₖ adjointMap K B))).PosSemidef := by
  obtain ⟨U, hU, hZ, hX⟩ := exists_clifford (a := 1) (b := 2) (by simp) (by simp) (by simp)
  rw [pauli_transpose.1] at hZ
  rw [pauli_transpose.2] at hX
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hZ' : U * pauli 1 * Uᴴ = pauli 3 := by
    rw [← hZ]; simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hX' : U * pauli 2 * Uᴴ = -pauli 1 := by
    have : U * (-pauli 2) * Uᴴ = pauli 1 := by
      rw [← hX]; simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [Matrix.mul_neg, Matrix.neg_mul] at this
    rw [← this, neg_neg]
  have hA : (adjointMap K A)ᴴ = adjointMap K A := by
    rw [← adjointMap_conjTranspose, conjTranspose_eq_of_one_sub ha1]
  have hB : (adjointMap K B)ᴴ = adjointMap K B := by
    rw [← adjointMap_conjTranspose, conjTranspose_eq_of_one_sub hb1]
  have hn := h A B ha1 ha2 hb1 hb2 (-c) (-s) (by nlinarith)
  rw [blockOp_one_eq hA hB] at hn
  have hP := hn.conjTranspose_mul_mul_same (Uᴴ ⊗ₖ (1 : Matrix α α ℂ))
  convert hP using 1
  simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul, hUU,
    one_kronecker_one, hZ', hX']
  rw [neg_kronecker]
  push_cast
  simp only [neg_neg, neg_smul, smul_neg]

/-- The norm test passes to a family whose Heisenberg map is that of `N` after a channel
`D`: the map of a channel sends Hermitian contractions to Hermitian contractions. -/
theorem normTest_of_adjointMap_eq {μ ν : Type*} [Fintype μ] [Fintype ν]
    {M : μ → Matrix α α ℂ} {N : κ → Matrix α α ℂ} {D : ν → Matrix α α ℂ}
    (hD : IsTracePreserving D) (hN : NormTest N)
    (key : ∀ X, adjointMap M X = adjointMap N (adjointMap D X)) : NormTest M := by
  intro A B ha1 ha2 hb1 hb2 c s hcs
  have h1 : ∀ {Y : Matrix α α ℂ}, (1 - Y).PosSemidef → (1 - adjointMap D Y).PosSemidef :=
    fun hY => by
      have := posSemidef_adjointMap D hY
      rwa [adjointMap_sub, adjointMap_one hD] at this
  have h2 : ∀ {Y : Matrix α α ℂ}, (1 + Y).PosSemidef → (1 + adjointMap D Y).PosSemidef :=
    fun hY => by
      have := posSemidef_adjointMap D hY
      rwa [adjointMap_add, adjointMap_one hD] at this
  rw [key A, key B]
  exact hN _ _ (h1 ha1) (h2 ha2) (h1 hb1) (h2 hb2) c s hcs

end Test

/-- The norm law is the norm test on every power of `D_p`. -/
theorem normLaw_iff_forall_normTest {p : ℝ} :
    NormLaw p ↔ ∀ m : ℕ, NormTest (krausPow (depolarizing p) m) :=
  Iff.rfl

/-! ### Monotonicity in the noise beside a fixed channel -/

/-- The norm test of `D_p ⊗ E` is monotone in the noise on `[0, 3/4]`: `D_{p'} = D_q ∘ D_p`. -/
theorem normTest_tensor_depolarizing_mono {μ γ : Type*} [Fintype μ] [Fintype γ] [DecidableEq γ]
    {E : μ → Matrix γ γ ℂ} {p p' : ℝ} (h0 : 0 ≤ p) (hpp' : p ≤ p') (hp' : p' ≤ 3 / 4)
    (h : NormTest (tensor (depolarizing p) E)) : NormTest (tensor (depolarizing p') E) := by
  classical
  rcases eq_or_lt_of_le (le_trans hpp' hp') with hp | hp
  · have : p' = p := by linarith
    rw [this]
    exact h
  · have hη : 0 < 1 - 4 * p / 3 := by linarith
    set q := 3 / 4 * (1 - (1 - 4 * p' / 3) / (1 - 4 * p / 3)) with hq
    have hρ0 : 0 ≤ (1 - 4 * p' / 3) / (1 - 4 * p / 3) := div_nonneg (by linarith) hη.le
    have hρ1 : (1 - 4 * p' / 3) / (1 - 4 * p / 3) ≤ 1 := (div_le_one hη).mpr (by linarith)
    have hq0 : 0 ≤ q := by rw [hq]; linarith
    have hq1 : q ≤ 1 := by rw [hq]; linarith
    have hrel : 1 - 4 * p' / 3 = (1 - 4 * p / 3) * (1 - 4 * q / 3) := by
      have hc : (1 - 4 * p / 3) * ((1 - 4 * p' / 3) / (1 - 4 * p / 3)) = 1 - 4 * p' / 3 :=
        mul_div_cancel₀ _ hη.ne'
      rw [hq]
      linear_combination -hc
    have hD : heisKernel (comp (depolarizing q) (depolarizing p)) =
        heisKernel (depolarizing p') :=
      heisKernel_eq_of_adjointMap fun X => adjointMap_depolarizing_comp h0 (by linarith) hq0 hq1
        (by linarith) (by linarith) hrel X
    have hI : heisKernel (comp (idKraus (ξ := γ)) E) = heisKernel E :=
      heisKernel_eq_of_adjointMap fun X => by rw [adjointMap_comp, adjointMap_idKraus]
    have key : ∀ X, adjointMap (tensor (depolarizing p') E) X =
        adjointMap (tensor (depolarizing p) E)
          (adjointMap (tensor (depolarizing q) (idKraus (ξ := γ))) X) := fun X => by
      rw [← adjointMap_comp]
      refine adjointMap_congr_of_heisKernel ?_ X
      rw [heisKernel_comp_tensor]
      funext y y' a a'
      rw [heisKernel_tensor, heisKernel_tensor, hD, hI]
    exact normTest_of_adjointMap_eq (isTracePreserving_tensor
      (depolarizing_isTracePreserving hq0 hq1) isTracePreserving_idKraus) h key

/-! ### Projectors from integer tables -/

section Projector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A symmetric integer table `T` with `T² = d T` gives the orthogonal projector `T/d`:
`P = Pᴴ P` and `1 - P = (1 - P)ᴴ (1 - P)`. -/
theorem posSemidef_proj_of_table (T : ι → ι → ℤ) (d : ℤ) (hd : d ≠ 0)
    (hs : ∀ y y', T y' y = T y y') (hsq : ∀ y y', ∑ k, T y k * T k y' = d * T y y') :
    ((1 / (d : ℂ)) • of fun y y' => (T y y' : ℂ)).PosSemidef ∧
      (1 - (1 / (d : ℂ)) • of fun y y' => (T y y' : ℂ)).PosSemidef := by
  set P : Matrix ι ι ℂ := (1 / (d : ℂ)) • of fun y y' => (T y y' : ℂ) with hP
  have hd' : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hH : Pᴴ = P := by
    ext y y'
    simp [hP, conjTranspose_apply, hs]
  have hPP : P * P = P := by
    ext y y'
    simp only [hP, Matrix.mul_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
    have e : ∑ k, 1 / (d : ℂ) * (T y k : ℂ) * (1 / (d : ℂ) * (T k y' : ℂ)) =
        (1 / (d : ℂ)) ^ 2 * ((∑ k, T y k * T k y' : ℤ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e, hsq]
    push_cast
    field_simp
  have h1 : P = Pᴴ * P := by rw [hH, hPP]
  have h2 : 1 - P = (1 - P)ᴴ * (1 - P) := by
    rw [conjTranspose_sub, conjTranspose_one, hH, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hPP]
    abel
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact posSemidef_conjTranspose_mul_self P
  · rw [h2]
    exact posSemidef_conjTranspose_mul_self (1 - P)

omit [Fintype ι] in
/-- A projector `P` gives the Hermitian contraction `2P - 1`. -/
theorem contraction_of_proj {P : Matrix ι ι ℂ} (h1 : P.PosSemidef) (h2 : (1 - P).PosSemidef) :
    (1 - ((2 : ℂ) • P - 1)).PosSemidef ∧ (1 + ((2 : ℂ) • P - 1)).PosSemidef := by
  have e1 : 1 - ((2 : ℂ) • P - 1) = (2 : ℂ) • (1 - P) := by module
  have e2 : 1 + ((2 : ℂ) • P - 1) = (2 : ℂ) • P := by module
  rw [e1, e2]
  exact ⟨h2.smul (by norm_num), h1.smul (by norm_num)⟩

end Projector

/-! ### The steering value of a pair input -/

section Pair

variable {α : Type*} [Fintype α]

/-- The input `|0⟩ u + |1⟩ w` on `ℂ² ⊗ ℂ^α`. -/
def blockInput (u w : α → ℂ) : Fin 2 × α → ℂ := fun i => if i.1 = 0 then u i.2 else w i.2

theorem dotProduct_blockInput (u w u' w' : α → ℂ) :
    star (blockInput u w) ⬝ᵥ blockInput u' w' = star u ⬝ᵥ u' + star w ⬝ᵥ w' := by
  simp [dotProduct, blockInput, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem mulVec_kronecker_blockInput (P : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix α α ℂ)
    (u w : α → ℂ) :
    (P ⊗ₖ Q) *ᵥ blockInput u w =
      blockInput (P 0 0 • (Q *ᵥ u) + P 0 1 • (Q *ᵥ w)) (P 1 0 • (Q *ᵥ u) + P 1 1 • (Q *ᵥ w)) := by
  funext ⟨r, x⟩
  fin_cases r <;>
    simp [mulVec, dotProduct, blockInput, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Finset.mul_sum, mul_assoc]

/-- The steering value: `ψᴴ (1 - (c Z ⊗ M + s X ⊗ N)) ψ` for `ψ = |0⟩ u + |1⟩ w`. -/
theorem blockInput_steering [DecidableEq α] (u w : α → ℂ) (M N : Matrix α α ℂ) (c s : ℂ) :
    star (blockInput u w) ⬝ᵥ ((1 - (c • (pauli 3 ⊗ₖ M) + s • (pauli 1 ⊗ₖ N))) *ᵥ blockInput u w) =
      star u ⬝ᵥ u + star w ⬝ᵥ w - c * (star u ⬝ᵥ (M *ᵥ u) - star w ⬝ᵥ (M *ᵥ w)) -
        s * (star u ⬝ᵥ (N *ᵥ w) + star w ⬝ᵥ (N *ᵥ u)) := by
  rw [sub_mulVec, add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    mulVec_kronecker_blockInput, mulVec_kronecker_blockInput, dotProduct_sub, dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_blockInput, dotProduct_blockInput,
    dotProduct_blockInput]
  simp only [pauli, dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp
  ring

end Pair

/-! ### The certificate at `p₁ = 4423/20000` -/

/-- The site kernel of `D_{4423/20000}` times `30000`:
`21154 [y = a][y' = b] + 4423 [y = y'][a = b]`. -/
def normSiteKernel (y y' a b : Fin 2) : ℤ :=
  (if y = a ∧ y' = b then 21154 else 0) + (if y = y' ∧ a = b then 4423 else 0)

/-- `χ_{10577/15000} = k / 30000`, one fixed identity on `Fin 2⁴` (16 cases). -/
theorem scaleKernel_normSite (y y' a b : Fin 2) :
    scaleKernel (1 - 4 * (4423 / 20000) / 3) y y' a b =
      (normSiteKernel y y' a b : ℂ) / 30000 := by
  fin_cases y <;> fin_cases y' <;> fin_cases a <;> fin_cases b <;>
    simp [scaleKernel, normSiteKernel] <;> norm_num

/-- The kernel of `D_{p₁} ⊗ E` times `60000`. -/
def normErasureKernel (y y' a a' : Fin 2 × Fin 3) : ℤ :=
  normSiteKernel y.1 y'.1 a.1 a'.1 * erasureKernel y.2 y'.2 a.2 a'.2

theorem heisKernel_normErasure (y y' a a' : Fin 2 × Fin 3) :
    heisKernel (tensor (depolarizing (4423 / 20000)) halfErasure) y y' a a' =
      (normErasureKernel y y' a a' : ℂ) / 60000 := by
  rw [heisKernel_tensor, heisKernel_depolarizing (by norm_num) (by norm_num),
    scaleKernel_normSite, heisKernel_halfErasure, normErasureKernel]
  push_cast
  ring

/-- The integer bilinear value `60000 xᴴ Φ(X) w` of `D_{p₁} ⊗ E`. -/
def normBilinear (Xd : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℤ) (xd wd : Fin 2 × Fin 3 → ℤ) : ℤ :=
  ∑ a, ∑ b, ∑ y, ∑ y', Xd y y' * xd a * wd b * normErasureKernel y y' a b

theorem normBilinear_eq (Xd : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℤ) (xd wd : Fin 2 × Fin 3 → ℤ) :
    star (fun s => (xd s : ℂ)) ⬝ᵥ
        (adjointMap (tensor (depolarizing (4423 / 20000)) halfErasure)
          (of fun y y' => (Xd y y' : ℂ)) *ᵥ fun s => (wd s : ℂ)) =
      (((normBilinear Xd xd wd : ℝ) / 60000 : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, adjointMap_apply, of_apply, Pi.star_apply, star_intCast,
    heisKernel_normErasure, normBilinear]
  push_cast
  simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

theorem isTracePreserving_normErasure :
    IsTracePreserving (tensor (depolarizing (4423 / 20000)) halfErasure) :=
  isTracePreserving_tensor (depolarizing_isTracePreserving (by norm_num) (by norm_num))
    isTracePreserving_halfErasure

/-- The bilinear value of the contraction `2 T/d - 1` between two integer vectors. -/
theorem normBilinear_contraction (T : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℤ) (d : ℤ)
    (xd wd : Fin 2 × Fin 3 → ℤ) :
    star (fun s => (xd s : ℂ)) ⬝ᵥ
        (adjointMap (tensor (depolarizing (4423 / 20000)) halfErasure)
          ((2 : ℂ) • ((1 / (d : ℂ)) • of fun y y' => (T y y' : ℂ)) - 1) *ᵥ fun s => (wd s : ℂ)) =
      (((2 * (normBilinear T xd wd : ℝ) / (60000 * d) -
        ((∑ s, xd s * wd s : ℤ) : ℝ)) : ℝ) : ℂ) := by
  rw [adjointMap_sub, adjointMap_smul, adjointMap_smul,
    adjointMap_one isTracePreserving_normErasure,
    sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, normBilinear_eq]
  simp only [dotProduct, Pi.star_apply, star_intCast, smul_eq_mul]
  push_cast
  ring

/-- The index of `Fin 2 × Fin 3` in `Fin 6`. -/
def six (y : Fin 2 × Fin 3) : Fin 6 :=
  ⟨3 * y.1.val + y.2.val, by have h1 := y.1.isLt; have h2 := y.2.isLt; omega⟩

/-- The input `a` on the first block, integer (scale `10⁶`). -/
def inputA (y : Fin 2 × Fin 3) : ℤ := ![629546, -178654, 0, 257096, 75210, 0] (six y)

/-- The input `b` on the second block, integer (scale `10⁶`). -/
def inputB (y : Fin 2 × Fin 3) : ℤ := ![257148, -75035, 0, -629424, -179084, 0] (six y)

/-- The common denominator of the first projector. -/
def denA : ℤ := 125000765298557603275876275834

/-- The common denominator of the second projector. -/
def denB : ℤ := 250003316998547353091623472930

/-- The first projector times `denA`: positive eigenvectors of `Φ(a aᵀ - b bᵀ)`, rounded. -/
def tabA : Fin 6 → Fin 6 → ℤ :=
  ![![96469551249773615185541412689, -34030211038628337154975539374,
      0, 37995532705589883062692972810,
      12275082361527987597719789577, 0],
    ![-34030211038628337154975539374, 12103049086669710903413127833,
      0, -12244099339344262783720444681,
      -7644172232496689882924461014, 0],
    ![0, 0,
      110530306740487500165401730522, 0,
      0, 39992802141122856686173389192],
    ![37995532705589883062692972810, -12244099339344262783720444681,
      0, 28577456483792209186549188809,
      -34087452786383653701813192942, 0],
    ![12275082361527987597719789577, -7644172232496689882924461014,
      0, -34087452786383653701813192942,
      112851473776879671276248822337, 0],
    ![0, 0,
      39992802141122856686173389192, 0,
      0, 14470458558070103110474545312]]

/-- The second projector times `denB`: positive eigenvectors of `Φ(a bᵀ + b aᵀ)`, rounded. -/
def tabB : Fin 6 → Fin 6 → ℤ :=
  ![![191433314609140190572732419240, -68060554552347565501879440640,
      0, -77312526701386714179784564720,
      -24551656219973459608194332260, 0],
    ![-68060554552347565501879440640, 24525722640111164095971878402,
      0, 24486710524600890121609935016,
      17267393043126713010847678880, 0],
    ![0, 0,
      219470731613951870268881076125, 0,
      0, -81859690033756081010583136425],
    ![-77312526701386714179784564720, 24486710524600890121609935016,
      0, 58663552050366793390570446528,
      -68175101635966076015766411560, 0],
    ![-24551656219973459608194332260, 17267393043126713010847678880,
      0, -68175101635966076015766411560,
      225384044697476558123972201690, 0],
    ![0, 0,
      -81859690033756081010583136425, 0,
      0, 30532585384595482822742396805]]

/-- The first projector table on `Fin 2 × Fin 3`. -/
def projA (y y' : Fin 2 × Fin 3) : ℤ := tabA (six y) (six y')

/-- The second projector table on `Fin 2 × Fin 3`. -/
def projB (y y' : Fin 2 × Fin 3) : ℤ := tabB (six y) (six y')

theorem projA_symm : ∀ y y', projA y' y = projA y y' := by
  decide +kernel

theorem projA_sq : ∀ y y', ∑ k, projA y k * projA k y' = denA * projA y y' := by
  decide +kernel

theorem projB_symm : ∀ y y', projB y' y = projB y y' := by
  decide +kernel

theorem projB_sq : ∀ y y', ∑ k, projB y k * projB k y' = denB * projB y y' := by
  decide +kernel

theorem bilinear_AA :
    normBilinear projA inputA inputA = 3200862074143174064467846749205237945683425912 := by
  decide +kernel

theorem bilinear_BB :
    normBilinear projA inputB inputB = 549162981259042736798196988604616374742527202 := by
  decide +kernel

theorem bilinear_AB :
    normBilinear projB inputA inputB = 2651724086824918001777727783485290128134357532 := by
  decide +kernel

theorem bilinear_BA :
    normBilinear projB inputB inputA = 2651724086824918001777727783485290128134357532 := by
  decide +kernel

theorem inner_AA : ∑ s, inputA s * inputA s = 500000315148 := by
  decide +kernel

theorem inner_BB : ∑ s, inputB s * inputB s = 500000995961 := by
  decide +kernel

theorem inner_AB : ∑ s, inputA s * inputB s = 497354 := by
  decide +kernel

theorem inner_BA : ∑ s, inputB s * inputA s = 497354 := by
  decide +kernel

/-- One use of `D_{4423/20000}` beside the half-erasure channel fails the norm test. -/
theorem not_normTest_halfErasure :
    ¬ NormTest (tensor (depolarizing (4423 / 20000)) halfErasure) := by
  intro h
  obtain ⟨hPA, hPA'⟩ := posSemidef_proj_of_table projA denA (by decide) projA_symm projA_sq
  obtain ⟨hPB, hPB'⟩ := posSemidef_proj_of_table projB denB (by decide) projB_symm projB_sq
  obtain ⟨ha1, ha2⟩ := contraction_of_proj hPA hPA'
  obtain ⟨hb1, hb2⟩ := contraction_of_proj hPB hPB'
  have H := posSemidef_steering_of_normTest h ha1 ha2 hb1 hb2
    (c := 7071067 / 10000000) (s := 7071067 / 10000000) (by norm_num)
  have hv := H.dotProduct_mulVec_nonneg
    (blockInput (fun s => (inputA s : ℂ)) (fun s => (inputB s : ℂ)))
  rw [blockInput_steering, normBilinear_contraction, normBilinear_contraction,
    normBilinear_contraction, normBilinear_contraction] at hv
  have hn : ∀ xd wd : Fin 2 × Fin 3 → ℤ,
      star (fun s => (xd s : ℂ)) ⬝ᵥ (fun s => (wd s : ℂ)) = (((∑ s, xd s * wd s : ℤ) : ℝ) : ℂ) :=
    fun xd wd => by
      simp only [dotProduct, Pi.star_apply, star_intCast]
      push_cast
      rfl
  rw [hn, hn, bilinear_AA, bilinear_AB, bilinear_BA, bilinear_BB, inner_AA, inner_AB, inner_BA,
    inner_BB] at hv
  have hre := (Complex.nonneg_iff.mp hv).1
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im] at hre
  norm_num [denA, denB] at hre

/-- No `p ≤ 4423/20000` passes the norm test beside the half-erasure channel. -/
theorem not_normTest_halfErasure_of_le {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 4423 / 20000) :
    ¬ NormTest (tensor (depolarizing p) halfErasure) := fun h =>
  not_normTest_halfErasure (normTest_tensor_depolarizing_mono h0 hp (by norm_num) h)

/-- Frontier: every `p` with the norm test beside the half-erasure channel exceeds
`4423/20000`. -/
theorem lt_of_normTest_halfErasure {p : ℝ} (h0 : 0 ≤ p)
    (h : NormTest (tensor (depolarizing p) halfErasure)) : 4423 / 20000 < p := by
  by_contra hp
  exact not_normTest_halfErasure_of_le h0 (not_lt.mp hp) h

/-- The erasure value of a max-law invariant that certifies the norm test: at most `1/2` at
`D_p`, `p ≤ 4423/20000`, forces more than `1/2` at the half-erasure channel. -/
theorem half_lt_normErasure_value {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 4423 / 20000)
    (Λ : ∀ {κ α : Type} [Fintype κ] [Fintype α], (κ → Matrix α α ℂ) → ℝ)
    (hten : ∀ {κ α μ β : Type} [Fintype κ] [Fintype α] [Fintype μ] [Fintype β]
        (K : κ → Matrix α α ℂ) (L : μ → Matrix β β ℂ), Λ (tensor K L) ≤ max (Λ K) (Λ L))
    (hnt : ∀ {κ α : Type} [Fintype κ] [Fintype α] [DecidableEq α] (K : κ → Matrix α α ℂ),
        Λ K ≤ 1 / 2 → NormTest K)
    (hD : Λ (depolarizing p) ≤ 1 / 2) : 1 / 2 < Λ halfErasure := by
  by_contra hE
  exact not_normTest_halfErasure_of_le h0 hp
    (hnt _ ((hten _ _).trans (max_le hD (not_lt.mp hE))))

/-- The half-erasure channel acts on `ℂ³`, which is no power of `ℂ²`. -/
theorem not_isDepolarizingPower_halfErasure (p₀ : ℝ) :
    ¬ IsDepolarizingPower p₀ halfErasure := by
  rintro ⟨m, _, f, hm, -⟩
  have hc := Fintype.card_congr f
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ] at hc
  have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  rw [hc] at h2
  norm_num at h2

/-- The power indicator has the erasure value `1`. -/
theorem powerIndicator_halfErasure (p₀ : ℝ) : powerIndicator p₀ halfErasure = 1 :=
  powerIndicator_of_not (not_isDepolarizingPower_halfErasure p₀)

end DepolarizingThreshold
