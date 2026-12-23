import DepolarizingThreshold.ConcatKernel

/-! Concatenated codes for `D_p`: the closure of the codes over `D_p` under the nesting step
"tensor power of a code followed by an outer code", and its iterate with the outer code
"bit-flip code after the Hadamard channel".
On the Pauli eigenvalues one level is `L(x, y, z) = (z³, (3z²y - y³)/2, (3x - x³)/2)`; two levels
map the box `1 - δ ≤ x, z`, `1 - 2δ ≤ y` into the box of `(27/2) δ²`. At `p = 1/20`, `δ₀ = 1/15`,
so `δ_k ≤ (9/10)^k / 15` and the entanglement fidelity `(1 + x + y + z)/4 ≥ 1 - δ_k` tends to `1`:
the capacity is positive on `[0, 1/20]`. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-- A code of one qubit over `m` uses of `N` (trace-preserving encoder and decoder) whose
composite channel has the Heisenberg kernel `χ`. -/
def CodeKer {κ : Type*} [Fintype κ] (N : κ → Matrix (Fin 2) (Fin 2) ℂ)
    (χ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : Prop :=
  ∃ (m r s : ℕ) (E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ)
    (D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ),
    IsTracePreserving E ∧ IsTracePreserving D ∧ heisKernel (comp D (comp (krausPow N m) E)) = χ

/-! ### Reindexing `n · m` sites as `n` blocks of `m` sites -/

section Flat

/-- Strings on `n · m` sites as `n` blocks of `m` sites. -/
def flatEquiv (n m : ℕ) (β : Type*) : (Fin (n * m) → β) ≃ (Fin n → Fin m → β) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl β)).trans (Equiv.curry (Fin n) (Fin m) β)

theorem flatEquiv_symm_apply (n m : ℕ) {β : Type*} (Y : Fin n → Fin m → β) (i : Fin n)
    (j : Fin m) : (flatEquiv n m β).symm Y (finProdFinEquiv (i, j)) = Y i j := by
  simp [flatEquiv]

/-- The Kraus family (one operator) of a relabelling of the basis. -/
def reindexKraus {α β : Type*} [DecidableEq β] (e : α ≃ β) : Fin 1 → Matrix β α ℂ :=
  fun _ => of fun y x => if y = e x then 1 else 0

theorem adjointMap_reindexKraus {α β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β)
    (X : Matrix β β ℂ) : adjointMap (reindexKraus e) X = X.submatrix e e := by
  ext x x'
  simp [adjointMap, reindexKraus, mul_apply, conjTranspose_apply]

theorem reindexKraus_isTracePreserving {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : IsTracePreserving (reindexKraus e) := by
  rw [IsTracePreserving]
  ext x x'
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    reindexKraus, mul_apply, conjTranspose_apply, of_apply, one_apply]
  rw [Finset.sum_eq_single (e x) (fun y _ hy => by simp [hy]) (by simp)]
  by_cases h : x = x'
  · subst h
    simp
  · have h' : e x ≠ e x' := fun hh => h (e.injective hh)
    simp [h, h']

/-- `(N^{⊗m})^{⊗n}` is `N^{⊗ n m}` read through the block relabelling. -/
theorem adjointMap_krausPow_krausPow {κ α β : Type*} [Fintype κ] [Fintype β]
    (N : κ → Matrix β α ℂ) (n m : ℕ) (Z : Matrix (Fin n → Fin m → β) (Fin n → Fin m → β) ℂ) :
    adjointMap (krausPow (krausPow N m) n) Z =
      (adjointMap (krausPow N (n * m)) (Z.submatrix (flatEquiv n m β) (flatEquiv n m β))).submatrix
        (flatEquiv n m α).symm (flatEquiv n m α).symm := by
  ext A B
  rw [adjointMap_krausPow_apply, submatrix_apply, adjointMap_krausPow_apply]
  simp only [heisKernel_krausPow, submatrix_apply]
  rw [← (flatEquiv n m β).symm.sum_comp]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← (flatEquiv n m β).symm.sum_comp]
  refine Finset.sum_congr rfl fun Y' _ => ?_
  simp only [Equiv.apply_symm_apply]
  congr 1
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [flatEquiv_symm_apply]

end Flat

/-! ### Nesting: a tensor power of a code followed by an outer code -/

/-- Two Kraus families with the same kernel have the same Heisenberg-picture map. -/
theorem adjointMap_eq_of_heisKernel {κ μ α β : Type*} [Fintype κ] [Fintype μ] [Fintype β]
    {K : κ → Matrix β α ℂ} {K' : μ → Matrix β α ℂ} (h : heisKernel K = heisKernel K')
    (X : Matrix β β ℂ) : adjointMap K X = adjointMap K' X := by
  ext a b
  rw [adjointMap_apply, adjointMap_apply, h]

/-- The codes over `N` are closed under the nesting step: if a code over `N^{⊗m}` has the
kernel `χ`, `K` has the kernel `χ`, and `(E_c, D_c)` is any code over `n` uses, then
`D_c ∘ K^{⊗n} ∘ E_c` is realized by a code over `N^{⊗ n m}`. -/
theorem codeKer_nest {κ : Type*} [Fintype κ] {N : κ → Matrix (Fin 2) (Fin 2) ℂ}
    {χ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ} (h : CodeKer N χ) {n : ℕ} {ι ο : Type*}
    [Fintype ι] [Fintype ο] {Ec : ι → Matrix (Fin n → Fin 2) (Fin 2) ℂ}
    {Dc : ο → Matrix (Fin 2) (Fin n → Fin 2) ℂ} (hEc : IsTracePreserving Ec)
    (hDc : IsTracePreserving Dc) {ν : Type*} [Fintype ν] {K : ν → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : heisKernel K = χ) :
    CodeKer N (heisKernel (comp Dc (comp (krausPow K n) Ec))) := by
  obtain ⟨m, r, s, E, D, hE, hD, hχ⟩ := h
  set e := flatEquiv n m (Fin 2)
  set E' := comp (reindexKraus e.symm) (comp (krausPow E n) Ec)
  set D' := comp Dc (comp (krausPow D n) (reindexKraus e))
  have hE' : IsTracePreserving E' :=
    isTracePreserving_comp (reindexKraus_isTracePreserving _)
      (isTracePreserving_comp (isTracePreserving_krausPow hE n) hEc)
  have hD' : IsTracePreserving D' :=
    isTracePreserving_comp hDc
      (isTracePreserving_comp (isTracePreserving_krausPow hD n) (reindexKraus_isTracePreserving _))
  refine ⟨n * m, _, _, finKraus E', finKraus D', isTracePreserving_finKraus hE',
    isTracePreserving_finKraus hD', heisKernel_eq_of_adjointMap fun X => ?_⟩
  have hKK : ∀ Y, adjointMap K Y = adjointMap (comp D (comp (krausPow N m) E)) Y :=
    adjointMap_eq_of_heisKernel (hK.trans hχ.symm)
  simp only [adjointMap_comp, adjointMap_finKraus, E', D', adjointMap_reindexKraus]
  rw [adjointMap_krausPow_congr hKK, adjointMap_krausPow_comp, adjointMap_krausPow_comp,
    adjointMap_krausPow_krausPow]

/-- The trivial code realizes the kernel of one use. -/
theorem codeKer_self {κ : Type*} [Fintype κ] (N : κ → Matrix (Fin 2) (Fin 2) ℂ) :
    CodeKer N (heisKernel N) := by
  refine ⟨1, 1, 1, encOne, decOne, encOne_isTracePreserving, decOne_isTracePreserving, ?_⟩
  funext b b' a a'
  simp only [heisKernel_comp, heisKernel_krausPow, sum_qubits_one]
  simp [heisKernel, encOne, decOne]

/-! ### One level of the concatenation -/

/-- One level on the Pauli eigenvalues `(x, y, z)`: the Hadamard channel exchanges `x` and `z`,
then the bit-flip code acts. -/
noncomputable def concatLevel (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.2.2 ^ 3, (3 * v.2.2 ^ 2 * v.2.1 - v.2.1 ^ 3) / 2, (3 * v.1 - v.1 ^ 3) / 2)

/-- The outer code of one level over three uses of `K` is the bit-flip code over three uses of
the Hadamard conjugate of `K`. -/
theorem adjointMap_outer_concatLevel {ν : Type*} [Fintype ν] (K : ν → Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap (comp (comp bitFlipDecoder (krausPow hadamardKraus 3))
      (comp (krausPow K 3) (comp (krausPow hadamardKraus 3) bitFlipEncoder))) X =
      adjointMap (comp bitFlipDecoder
        (comp (krausPow (comp hadamardKraus (comp K hadamardKraus)) 3) bitFlipEncoder)) X := by
    simp only [adjointMap_comp]
    rw [adjointMap_krausPow_comp hadamardKraus (comp K hadamardKraus),
      adjointMap_krausPow_comp K hadamardKraus]

/-- One level of the concatenated code: the outer code has encoder `H^{⊗3} ∘ V` and decoder
`D ∘ H^{⊗3}`, its kernel is `pauliKer` at `concatLevel v`. -/
theorem codeKer_concatLevel {κ : Type*} [Fintype κ] {N : κ → Matrix (Fin 2) (Fin 2) ℂ}
    {v : ℝ × ℝ × ℝ} (h : CodeKer N (pauliKer v.1 v.2.1 v.2.2)) :
    CodeKer N (pauliKer (concatLevel v).1 (concatLevel v).2.1 (concatLevel v).2.2) := by
  obtain ⟨m, r, s, E, D, hE, hD, hχ⟩ := h
  have hN := codeKer_nest ⟨m, r, s, E, D, hE, hD, hχ⟩
    (isTracePreserving_comp (isTracePreserving_krausPow hadamardKraus_isTracePreserving 3)
      bitFlipEncoder_isTracePreserving)
    (isTracePreserving_comp bitFlipDecoder_isTracePreserving
      (isTracePreserving_krausPow hadamardKraus_isTracePreserving 3)) hχ
  rw [heisKernel_eq_of_adjointMap (adjointMap_outer_concatLevel _)] at hN
  convert hN using 1
  funext b b' a a'
  rw [heisKernel_bitFlipCode]
  simp only [heisKernel_hadamardConj hχ]
  rw [bitFlipCode_pauliKer]
  rfl

/-- One level in error coordinates: with errors at most `A, B, C` in `[0, 1]` on `x, y, z`, the
next errors are at most `3C`, `3C + (3/2) B² + (3/2) B C²`, `(3/2) A²`, and the next eigenvalues
stay at most `1`. -/
theorem concatLevel_bounds {x y z A B C : ℝ} (hA1 : A ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hC1 : C ≤ 1)
    (hx0 : 1 - A ≤ x) (hx1 : x ≤ 1) (hy0 : 1 - B ≤ y) (hy1 : y ≤ 1)
    (hz0 : 1 - C ≤ z) (hz1 : z ≤ 1) :
    (1 - 3 * C ≤ z ^ 3 ∧ z ^ 3 ≤ 1) ∧
      (1 - (3 * C + 3 / 2 * B ^ 2 + 3 / 2 * B * C ^ 2) ≤ (3 * z ^ 2 * y - y ^ 3) / 2 ∧
        (3 * z ^ 2 * y - y ^ 3) / 2 ≤ 1) ∧
      (1 - 3 / 2 * A ^ 2 ≤ (3 * x - x ^ 3) / 2 ∧ (3 * x - x ^ 3) / 2 ≤ 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = 1 - a := ⟨1 - x, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = 1 - b := ⟨1 - y, by ring⟩
  obtain ⟨c, rfl⟩ : ∃ c, z = 1 - c := ⟨1 - z, by ring⟩
  have ha0 : 0 ≤ a := by linarith
  have haA : a ≤ A := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hbB : b ≤ B := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hcC : c ≤ C := by linarith
  have hc1 : c ≤ 1 := by linarith
  have ez : (1 - c) ^ 3 = 1 - (3 * c - 3 * c ^ 2 + c ^ 3) := by ring
  have ey : (3 * (1 - c) ^ 2 * (1 - b) - (1 - b) ^ 3) / 2 =
      1 - (3 * c - 3 / 2 * c ^ 2 + 3 / 2 * b ^ 2 - 3 * b * c + 3 / 2 * b * c ^ 2
        - 1 / 2 * b ^ 3) := by
    ring
  have ex : (3 * (1 - a) - (1 - a) ^ 3) / 2 = 1 - (3 / 2 * a ^ 2 - 1 / 2 * a ^ 3) := by ring
  have hc2 : c ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hc0 hcC 2
  have hb2 : b ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hb0 hbB 2
  have ha2 : a ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ha0 haA 2
  have hbc : b * c ^ 2 ≤ B * C ^ 2 := mul_le_mul hbB hc2 (sq_nonneg c) hB0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [ez]
    nlinarith [mul_nonneg (sq_nonneg c) (by linarith : (0 : ℝ) ≤ 3 - c)]
  · rw [ez]
    nlinarith [mul_nonneg hc0 (by nlinarith [sq_nonneg (c - 3 / 2)] : (0 : ℝ) ≤ 3 - 3 * c + c ^ 2)]
  · rw [ey]
    nlinarith [mul_nonneg hb0 hc0, pow_nonneg hb0 3, sq_nonneg c]
  · rw [ey]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - b)
      (mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ 2 - c)),
      mul_nonneg (sq_nonneg b) (by linarith : (0 : ℝ) ≤ 3 - b)]
  · rw [ex]
    nlinarith [pow_nonneg ha0 3]
  · rw [ex]
    nlinarith [mul_nonneg (sq_nonneg a) (by linarith : (0 : ℝ) ≤ 3 - a)]

/-- The invariant box: `1 - δ ≤ x, z ≤ 1` and `1 - 2δ ≤ y ≤ 1`. -/
def InBox (δ : ℝ) (v : ℝ × ℝ × ℝ) : Prop :=
  1 - δ ≤ v.1 ∧ v.1 ≤ 1 ∧ 1 - 2 * δ ≤ v.2.1 ∧ v.2.1 ≤ 1 ∧ 1 - δ ≤ v.2.2 ∧ v.2.2 ≤ 1

theorem inBox_mono {δ δ' : ℝ} (h : δ ≤ δ') {v : ℝ × ℝ × ℝ} (hv : InBox δ v) : InBox δ' v := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  exact ⟨by linarith, h2, by linarith, h4, by linarith, h6⟩

/-- Two levels square the box: from `δ ≤ 1/15` to `(27/2) δ²`. -/
theorem inBox_two {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 15) {v : ℝ × ℝ × ℝ} (hv : InBox δ v) :
    InBox (27 / 2 * δ ^ 2) (concatLevel (concatLevel v)) := by
  obtain ⟨x, y, z⟩ := v
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩ := hv
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := concatLevel_bounds (A := δ) (B := 2 * δ) (C := δ)
    (by linarith) (by linarith) (by linarith) (by linarith) hx0 hx1 hy0 hy1 hz0 hz1
  set B1 := 3 * δ + 3 / 2 * (2 * δ) ^ 2 + 3 / 2 * (2 * δ) * δ ^ 2 with hB1def
  have hB1 : B1 ≤ 256 / 75 * δ := by
    rw [hB1def]
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
  have hB10 : 0 ≤ B1 := by positivity
  have hδ2 : δ ^ 2 ≤ 1 / 225 := by nlinarith
  obtain ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩, ⟨c1', c2'⟩⟩ := concatLevel_bounds (A := 3 * δ) (B := B1)
    (C := 3 / 2 * δ ^ 2) (by linarith) hB10 (by linarith) (by nlinarith) a1 a2 b1 b2 c1 c2
  have hsq : B1 ^ 2 ≤ (256 / 75) ^ 2 * δ ^ 2 := by
    rw [mul_pow] at *
    have := pow_le_pow_left₀ hB10 hB1 2
    rwa [mul_pow] at this
  have htail : B1 * (3 / 2 * δ ^ 2) ^ 2 ≤ δ ^ 2 := by
    have hb : B1 ≤ 1 := by linarith
    have hd4 : (3 / 2 * δ ^ 2) ^ 2 ≤ δ ^ 2 := by nlinarith
    calc B1 * (3 / 2 * δ ^ 2) ^ 2 ≤ 1 * δ ^ 2 :=
          mul_le_mul hb hd4 (by positivity) (by norm_num)
      _ = δ ^ 2 := one_mul _
  refine ⟨?_, a2', ?_, b2', ?_, c2'⟩
  · simp only [concatLevel]
    linarith [sq_nonneg δ]
  · simp only [concatLevel]
    linarith
  · simp only [concatLevel]
    linarith

/-- The iterate at `p = 1/20` (start `η = 14/15`) stays in the box of `(9/10)^k / 15` after
`2k` levels. -/
theorem inBox_iter (k : ℕ) :
    InBox ((9 / 10) ^ k / 15)
      (concatLevel^[2 * k] ((14 / 15 : ℝ), (14 / 15 : ℝ), (14 / 15 : ℝ))) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  | succ k ih =>
    have hδ0 : 0 ≤ (9 / 10 : ℝ) ^ k / 15 := by positivity
    have hpow : (9 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hδ1 : (9 / 10 : ℝ) ^ k / 15 ≤ 1 / 15 := by linarith
    have h2 := inBox_two hδ0 hδ1 ih
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    refine inBox_mono ?_ h2
    have ht : ((9 / 10 : ℝ) ^ k) ^ 2 ≤ (9 / 10 : ℝ) ^ k := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) k]
    have e1 : 27 / 2 * ((9 / 10 : ℝ) ^ k / 15) ^ 2 = 3 / 50 * ((9 / 10 : ℝ) ^ k) ^ 2 := by ring
    have e2 : (9 / 10 : ℝ) ^ (k + 1) / 15 = 3 / 50 * (9 / 10 : ℝ) ^ k := by
      rw [pow_succ]
      ring
    rw [e1, e2]
    linarith

/-- The concatenated code of `k` levels over `D_{1/20}`. -/
theorem codeKer_iter (k : ℕ) :
    CodeKer (depolarizing (1 / 20))
      (pauliKer (concatLevel^[k] ((14 / 15 : ℝ), (14 / 15 : ℝ), (14 / 15 : ℝ))).1
        (concatLevel^[k] ((14 / 15 : ℝ), (14 / 15 : ℝ), (14 / 15 : ℝ))).2.1
        (concatLevel^[k] ((14 / 15 : ℝ), (14 / 15 : ℝ), (14 / 15 : ℝ))).2.2) := by
  induction k with
  | zero =>
    have h := codeKer_self (depolarizing (1 / 20))
    rw [heisKernel_depolarizing_eq_pauliKer (by norm_num) (by norm_num)] at h
    convert h using 2 <;> norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact codeKer_concatLevel ih

/-- The capacity of `D_{1/20}` is positive: concatenated codes reach every fidelity below `1`. -/
theorem positiveCapacity_one_twentieth : PositiveCapacity (1 / 20) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (9 / 10 : ℝ) < 1)
  obtain ⟨m, r, s, E, D, hE, hD, hχ⟩ := codeKer_iter (2 * k)
  refine ⟨m, r, s, E, D, hE, hD, ?_⟩
  rw [entanglementFidelity_of_pauliKer hχ]
  obtain ⟨hx0, -, hy0, -, hz0, -⟩ := inBox_iter k
  have hp : 0 ≤ (9 / 10 : ℝ) ^ k := by positivity
  linarith

/-- The capacity of `D_p` is positive for every `p ∈ [0, 1/20]`. -/
theorem positiveCapacity_of_le_one_twentieth {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 20) :
    PositiveCapacity p :=
  positiveCapacity_anti h0 h1 (by norm_num) positiveCapacity_one_twentieth

end DepolarizingThreshold
