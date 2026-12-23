import DepolarizingThreshold.Statement

/-! Checks of the definitions: `D_p` is a channel for `0 ≤ p ≤ 1` and acts by the quoted formula;
the tensor
power and the composition of channels are channels; `comp` is the composition of the maps; the
entanglement fidelity has the Kraus form `(1/4) ∑ ‖tr K_k‖²`; the trace-preserving encoder and
decoder of the trivial code exist (models of the hypotheses under the existential prefix of
`ZeroCapacity`); at `p = 0` the identity code has fidelity `1`, so `PositiveCapacity 0` holds and
`ZeroCapacity 0` fails (neither side is automatic); at `p = 3/4` the channel replaces every input by
the maximally mixed state; `ZeroCapacity p ↔ ¬ PositiveCapacity p` for every `p`; every tensor
power of `D_{3/4}` is completely depolarizing, so every code over it has fidelity exactly `1/4` and
`ZeroCapacity (3/4)` holds (the zero side is not empty). Every instance is one fixed object; no
statement here is evidence for `Statement` or its negation. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-! ### The single-qubit channel -/

theorem pauli_conjTranspose (k : Fin 4) : (pauli k)ᴴ = pauli k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli]

theorem pauli_mul_self (k : Fin 4) : pauli k * pauli k = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, mul_apply, Fin.sum_univ_two]

theorem depolWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : Fin 4) :
    0 ≤ depolWeight p k := by
  fin_cases k <;> simp [depolWeight] <;> linarith

theorem sum_depolWeight (p : ℝ) : ∑ k, depolWeight p k = 1 := by
  simp [depolWeight, Fin.sum_univ_four]
  ring

theorem sqrt_mul_star {w : ℝ} (hw : 0 ≤ w) :
    (Real.sqrt w : ℂ) * star (Real.sqrt w : ℂ) = (w : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hw]

/-- `D_p` is a channel for `0 ≤ p ≤ 1`. -/
theorem depolarizing_isTracePreserving {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsTracePreserving (depolarizing p) := by
  have h : ∀ k, (depolarizing p k)ᴴ * depolarizing p k = (depolWeight p k : ℂ) • 1 := by
    intro k
    rw [depolarizing, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pauli_conjTranspose, pauli_mul_self, mul_comm, sqrt_mul_star (depolWeight_nonneg h0 h1 k)]
  rw [IsTracePreserving, Finset.sum_congr rfl fun k _ => h k, ← Finset.sum_smul,
    ← Complex.ofReal_sum, sum_depolWeight, Complex.ofReal_one, one_smul]

/-- `D_p(σ) = (1 - p) σ + (p/3) (X σ X + Y σ Y + Z σ Z)`: the formula of the quotation. -/
theorem krausMap_depolarizing {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    krausMap (depolarizing p) σ = ((1 - p : ℝ) : ℂ) • σ +
      ((p / 3 : ℝ) : ℂ) • (pauli 1 * σ * pauli 1 + pauli 2 * σ * pauli 2 +
        pauli 3 * σ * pauli 3) := by
  have h : ∀ k, depolarizing p k * σ * (depolarizing p k)ᴴ =
      (depolWeight p k : ℂ) • (pauli k * σ * pauli k) := by
    intro k
    have hc := sqrt_mul_star (depolWeight_nonneg h0 h1 k)
    rw [mul_comm] at hc
    rw [depolarizing, conjTranspose_smul, pauli_conjTranspose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc]
  rw [krausMap, Finset.sum_congr rfl fun k _ => h k, Fin.sum_univ_four]
  have e0 : pauli 0 * σ * pauli 0 = σ := by simp [pauli]
  rw [e0]
  simp only [depolWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, smul_add]
  abel

/-- At `p = 3/4` the channel is completely depolarizing: `D_{3/4}(σ) = (tr σ / 2) 1`. -/
theorem krausMap_depolarizing_three_quarters (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    krausMap (depolarizing (3 / 4)) σ = (σ.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [krausMap_depolarizing (by norm_num) (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, trace] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

/-! ### Tensor powers -/

section Pow

variable {κ α β : Type*} [Fintype κ] [Fintype β] [DecidableEq α]

/-- The tensor power of a channel is a channel. -/
theorem isTracePreserving_krausPow {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) (n : ℕ) :
    IsTracePreserving (krausPow K n) := by
  have hK' : ∀ a b : α, ∑ q : κ × β, star (K q.1 q.2 a) * K q.1 q.2 b = (1 : Matrix α α ℂ) a b := by
    intro a b
    rw [← hK, Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_apply]
  ext x y
  rw [Matrix.sum_apply]
  simp only [krausPow, mul_apply, conjTranspose_apply, of_apply, star_prod]
  rw [one_apply]
  calc ∑ s : Fin n → κ, ∑ z : Fin n → β,
        (∏ i, star (K (s i) (z i) (x i))) * ∏ i, K (s i) (z i) (y i)
      = ∑ f : Fin n → κ × β, ∏ i, star (K (f i).1 (f i).2 (x i)) * K (f i).1 (f i).2 (y i) := by
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ fun sz => ?_
        rw [← Finset.prod_mul_distrib]
        rfl
    _ = ∏ i, ∑ q : κ × β, star (K q.1 q.2 (x i)) * K q.1 q.2 (y i) := by
        rw [Fintype.prod_sum]
    _ = ∏ i, (1 : Matrix α α ℂ) (x i) (y i) := by simp only [hK']
    _ = if x = y then 1 else 0 := by
        simp only [one_apply]
        rw [Finset.prod_boole]
        simp [funext_iff]

end Pow

theorem depolarizing_zero (k : Fin 4) : depolarizing 0 k = if k = 0 then 1 else 0 := by
  fin_cases k <;> simp [depolarizing, depolWeight, pauli]

/-- At `p = 0` every Kraus operator of the tensor power vanishes except the identity. -/
theorem krausPow_depolarizing_zero (n : ℕ) (s : Fin n → Fin 4) :
    krausPow (depolarizing 0) n s = if s = 0 then 1 else 0 := by
  ext y x
  simp only [krausPow, of_apply, depolarizing_zero]
  by_cases hs : s = 0
  · subst hs
    simp only [Pi.zero_apply, if_true, one_apply]
    rw [Finset.prod_boole]
    simp [funext_iff]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
    rw [if_neg hs, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [if_neg (show s i ≠ 0 from hi)]; rfl)]
    rfl

/-! ### Composition of channels -/

section Comp

variable {κ μ α β γ : Type*} [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]

/-- `comp K L` is the Kraus family of the composed map: `(K ∘ L)(ρ) = K(L(ρ))`. -/
theorem krausMap_comp (K : κ → Matrix γ β ℂ) (L : μ → Matrix β α ℂ) (ρ : Matrix α α ℂ) :
    krausMap (comp K L) ρ = krausMap K (krausMap L ρ) := by
  simp only [krausMap, comp, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul,
    conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype α] in
/-- The composition of two channels is a channel. -/
theorem isTracePreserving_comp [Fintype γ] [DecidableEq α] [DecidableEq β] {K : κ → Matrix γ β ℂ}
    {L : μ → Matrix β α ℂ} (hK : IsTracePreserving K) (hL : IsTracePreserving L) :
    IsTracePreserving (comp K L) := by
  rw [IsTracePreserving] at hK hL ⊢
  simp only [comp, conjTranspose_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc ∑ l, ∑ k, (L l)ᴴ * (K k)ᴴ * (K k * L l)
      = ∑ l, (L l)ᴴ * (∑ k, (K k)ᴴ * K k) * L l := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by simp only [hK, Matrix.mul_one, hL]

end Comp

/-! ### The Kraus form of the entanglement fidelity -/

/-- `⟨w|N(|v⟩⟨v|)|w⟩ = ∑_k |⟨w|K_k|v⟩|²`. -/
theorem quad_krausMap_pure {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]
    (N : κ → Matrix β α ℂ) (v : α → ℂ) (w : β → ℂ) :
    star w ⬝ᵥ (krausMap N (pure v) *ᵥ w) =
      ∑ k, (star w ⬝ᵥ (N k *ᵥ v)) * star (star w ⬝ᵥ (N k *ᵥ v)) := by
  simp only [krausMap, pure, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, vecMulVec_mulVec, dotProduct_smul,
    star_dotProduct (N k *ᵥ v) w]
  simp

/-- `⟨Φ|(1 ⊗ K)|Φ⟩ = tr K / 2`. -/
theorem bell_dot_kron (K : Matrix (Fin 2) (Fin 2) ℂ) :
    star bell ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ K) *ᵥ bell) = K.trace / 2 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply,
    bell, one_apply, Pi.star_apply, trace, diag, Fin.isValue]
  simp
  linear_combination (K 0 0 + K 1 1) * h2

/-- The entanglement fidelity in Kraus form: `F_e(N) = (1/4) ∑_k ‖tr K_k‖²`. -/
theorem entanglementFidelity_eq {κ : Type*} [Fintype κ] (N : κ → Matrix (Fin 2) (Fin 2) ℂ) :
    entanglementFidelity N = (1 / 4) * ∑ k, ‖(N k).trace‖ ^ 2 := by
  rw [entanglementFidelity, quad_krausMap_pure, Complex.re_sum, Finset.mul_sum,
    Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [tensor, idKraus, bell_dot_kron]
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [norm_div]
  simp
  ring

/-! ### The hypotheses under the prefix are satisfiable; the bound fails at zero noise -/

/-- The trivial encoder of one qubit into one use of the channel (the identity, written on the
basis `Fin 1 → Fin 2`). -/
def encOne : Fin 1 → Matrix (Fin 1 → Fin 2) (Fin 2) ℂ :=
  fun _ => of fun y x => if y 0 = x then 1 else 0

/-- The trivial decoder of one use of the channel back to one qubit. -/
def decOne : Fin 1 → Matrix (Fin 2) (Fin 1 → Fin 2) ℂ :=
  fun _ => of fun x y => if y 0 = x then 1 else 0

theorem sum_qubits_one (f : (Fin 1 → Fin 2) → ℂ) : ∑ y, f y = ∑ a : Fin 2, f (fun _ => a) :=
  (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun y => by
    simp only [Equiv.funUnique_apply]
    congr 1
    funext i
    rw [Subsingleton.elim i default]).trans rfl

/-- Witness of the first hypothesis under the prefix: the trivial encoder is trace preserving. -/
theorem encOne_isTracePreserving : IsTracePreserving encOne := by
  rw [IsTracePreserving]
  ext x x'
  simp only [Finset.univ_unique, Finset.sum_singleton, encOne, mul_apply, conjTranspose_apply,
    of_apply, sum_qubits_one, one_apply]
  fin_cases x <;> fin_cases x' <;> simp

/-- Witness of the second hypothesis under the prefix: the trivial decoder is trace preserving. -/
theorem decOne_isTracePreserving : IsTracePreserving decOne := by
  rw [IsTracePreserving]
  ext y y'
  simp only [Finset.univ_unique, Finset.sum_singleton, decOne, mul_apply, conjTranspose_apply,
    of_apply, one_apply, Fin.sum_univ_two]
  have : y = y' ↔ y 0 = y' 0 := ⟨fun h => h ▸ rfl, fun h => funext fun i => by
    rw [Subsingleton.elim i 0]; exact h⟩
  rw [if_congr this rfl rfl]
  rcases Fin.exists_fin_two.mp ⟨y 0, rfl⟩ with h | h <;>
    rcases Fin.exists_fin_two.mp ⟨y' 0, rfl⟩ with h' | h' <;> simp [h, h']

theorem decOne_mul_encOne : decOne 0 * encOne 0 = 1 := by
  ext x x'
  simp only [decOne, encOne, mul_apply, of_apply, sum_qubits_one, one_apply]
  fin_cases x <;> fin_cases x' <;> simp

/-- At `p = 0` the identity code (one use, trivial encoder and decoder) has fidelity `1`. -/
theorem fidelity_identity_code :
    entanglementFidelity (comp decOne (comp (krausPow (depolarizing 0) 1) encOne)) = 1 := by
  rw [entanglementFidelity_eq]
  have h : ∀ k : Fin 1 × (Fin 1 → Fin 4) × Fin 1,
      comp decOne (comp (krausPow (depolarizing 0) 1) encOne) k =
        if k.2.1 = 0 then 1 else 0 := by
    rintro ⟨a, s, b⟩
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [comp, krausPow_depolarizing_zero]
    split_ifs
    · rw [Matrix.one_mul, decOne_mul_encOne]
    · simp
  simp only [h, apply_ite, trace_one, trace_zero, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton]
  simp
  norm_num

/-- The bound of the statement fails at zero noise for every `c < 1`: the statement is not
satisfied by a bound that holds for every channel. -/
theorem not_bounded_zero_noise (c : ℝ) (hc : c < 1) :
    ¬ ∀ m r s : ℕ, ∀ E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ,
      ∀ D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ,
        IsTracePreserving E → IsTracePreserving D →
          entanglementFidelity (comp D (comp (krausPow (depolarizing 0) m) E)) ≤ c := fun h => by
  have := h 1 1 1 encOne decOne encOne_isTracePreserving decOne_isTracePreserving
  rw [fidelity_identity_code] at this
  linarith

/-! ### The two sides of the threshold -/

/-- The hypotheses of both conjuncts of `Statement` are satisfiable: `p = 0`, `ε = 1` on the
positive side, `p = 1` on the zero side. Under the existential prefix of `ZeroCapacity` the
hypotheses have the models `encOne_isTracePreserving` and `decOne_isTracePreserving`. -/
theorem statement_witness :
    (∃ (p : ℝ) (_ : 0 ≤ p) (_ : p < 1 / 4) (ε : ℝ) (_ : 0 < ε), True) ∧
      ∃ (p : ℝ) (_ : 1 / 4 ≤ p) (_ : p ≤ 1), True :=
  ⟨⟨0, le_rfl, by norm_num, 1, one_pos, trivial⟩, ⟨1, by norm_num, le_rfl, trivial⟩⟩

/-- At `p = 0` (the identity channel) the capacity is positive: the identity code has fidelity
`1`. -/
theorem positiveCapacity_zero : PositiveCapacity 0 := fun ε hε =>
  ⟨1, 1, 1, encOne, decOne, encOne_isTracePreserving, decOne_isTracePreserving, by
    rw [fidelity_identity_code]
    linarith⟩

/-- At `p = 0` the capacity does not vanish: `ZeroCapacity` is not automatic. -/
theorem not_zeroCapacity_zero : ¬ ZeroCapacity 0 := by
  rintro ⟨c, hc, h⟩
  exact not_bounded_zero_noise c hc h

/-- The two sides are complementary at every `p`: zero capacity is exactly the failure of positive
capacity, so a value with both sides is the threshold. -/
theorem zeroCapacity_iff_not_positiveCapacity (p : ℝ) : ZeroCapacity p ↔ ¬ PositiveCapacity p := by
  constructor
  · rintro ⟨c, hc, h⟩ hpos
    obtain ⟨m, r, s, E, D, hE, hD, hF⟩ := hpos ((1 - c) / 2) (by linarith)
    have := h m r s E D hE hD
    linarith
  · intro hpos
    simp only [PositiveCapacity, not_forall, not_exists, not_and, not_le] at hpos
    obtain ⟨ε, hε, h⟩ := hpos
    refine ⟨1 - ε, by linarith, fun m r s E D hE hD => ?_⟩
    exact (h m r s E D hE hD).le

/-! ### Zero capacity at `p = 3/4`

At `p = 3/4` every tensor power of `D_p` is the completely depolarizing channel
`Y ↦ (tr Y / 2^m) 1`, so every code `D ∘ D_{3/4}^{⊗m} ∘ E` replaces its input by one fixed state and
has entanglement fidelity exactly `1/4`. Hence `ZeroCapacity (3/4)` holds with the constant `1/4`:
the zero side of `Statement` is not empty. A model of the conjunct, not evidence for it. -/

section ThreeQuarters

variable {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]

/-- A trace-preserving Kraus family preserves the trace. -/
theorem trace_krausMap [DecidableEq α] {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K)
    (X : Matrix α α ℂ) : (krausMap K X).trace = X.trace := by
  rw [krausMap, trace_sum]
  have h : ∀ k, (K k * X * (K k)ᴴ).trace = ((K k)ᴴ * K k * X).trace := fun k => by
    rw [trace_mul_comm, Matrix.mul_assoc]
  simp only [h, ← trace_sum, ← Finset.sum_mul]
  rw [hK, Matrix.one_mul]

omit [Fintype β] in
theorem krausMap_smul (K : κ → Matrix β α ℂ) (c : ℂ) (X : Matrix α α ℂ) :
    krausMap K (c • X) = c • krausMap K X := by
  simp only [krausMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

end ThreeQuarters

/-- `∑_{i,j} N(E_{ij})_{ij} = ∑_k tr K_k · conj (tr K_k)` for a qubit Kraus family. -/
theorem sum_krausMap_single {κ : Type*} [Fintype κ] (N : κ → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i, ∑ j, krausMap N (Matrix.single i j 1) i j = ∑ k, (N k).trace * star (N k).trace := by
  have e : ∀ k (i j : Fin 2), (N k * Matrix.single i j 1 * (N k)ᴴ : Matrix (Fin 2) (Fin 2) ℂ) i j =
      N k i i * star (N k j j) := fun k i j => by
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Matrix.single_apply, Fin.sum_univ_two]
  simp only [krausMap, Matrix.sum_apply, e]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul_sum]

/-- The entries of one use of `D_{3/4}` on matrix units:
`∑_k K_k(y, x) conj K_k(y', x') = [y = y'] [x = x'] / 2`. -/
theorem choi_depolarizing_three_quarters (y x y' x' : Fin 2) :
    ∑ k, depolarizing (3 / 4) k y x * star (depolarizing (3 / 4) k y' x') =
      if y = y' ∧ x = x' then 1 / 2 else 0 := by
  have h := congrFun (congrFun
    (krausMap_depolarizing_three_quarters (Matrix.single x x' 1)) y) y'
  rw [krausMap, Matrix.sum_apply] at h
  have e : ∀ k, (depolarizing (3 / 4) k * Matrix.single x x' 1 * (depolarizing (3 / 4) k)ᴴ :
      Matrix (Fin 2) (Fin 2) ℂ) y y' =
      depolarizing (3 / 4) k y x * star (depolarizing (3 / 4) k y' x') := fun k => by
    fin_cases x <;> fin_cases x' <;> simp [mul_apply, Matrix.single_apply, Fin.sum_univ_two]
  simp only [e] at h
  rw [h]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;>
    simp [hx, hy, Matrix.trace_single_eq_same, Matrix.trace_single_eq_of_ne, one_apply]

/-- Every tensor power of `D_{3/4}` is completely depolarizing: `Y ↦ (tr Y / 2^m) 1`. -/
theorem krausMap_krausPow_three_quarters (m : ℕ) (Y : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    krausMap (krausPow (depolarizing (3 / 4)) m) Y = (Y.trace / 2 ^ m) • 1 := by
  ext y y'
  have key : ∀ x x' : Fin m → Fin 2, ∑ s : Fin m → Fin 4,
      ∏ i, (depolarizing (3 / 4) (s i) (y i) (x i) *
        star (depolarizing (3 / 4) (s i) (y' i) (x' i))) =
        if y = y' ∧ x = x' then (1 / 2) ^ m else 0 := fun x x' => by
    rw [← Fintype.prod_sum (fun i k =>
      depolarizing (3 / 4) k (y i) (x i) * star (depolarizing (3 / 4) k (y' i) (x' i)))]
    simp only [choi_depolarizing_three_quarters]
    rw [Finset.prod_ite_zero]
    simp [funext_iff, forall_and]
  have step : ∀ (s : Fin m → Fin 4) (x x' : Fin m → Fin 2),
      (∏ i, depolarizing (3 / 4) (s i) (y i) (x i)) * Y x x' *
          ∏ i, star (depolarizing (3 / 4) (s i) (y' i) (x' i)) =
        Y x x' * ∏ i, (depolarizing (3 / 4) (s i) (y i) (x i) *
          star (depolarizing (3 / 4) (s i) (y' i) (x' i))) := fun s x x' => by
    rw [Finset.prod_mul_distrib]
    ring
  rw [krausMap, Matrix.sum_apply]
  simp only [krausPow, mul_apply, conjTranspose_apply, of_apply, star_prod, Finset.sum_mul, step]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x' _ => Finset.sum_comm]
  simp only [← Finset.mul_sum, key]
  by_cases hy : y = y'
  · subst hy
    simp [trace, one_apply, div_eq_mul_inv, Finset.sum_mul]
  · simp [hy, one_apply]

/-- Every code of one qubit over `m` uses of `D_{3/4}` has entanglement fidelity exactly `1/4`. -/
theorem entanglementFidelity_three_quarters {m r s : ℕ}
    (E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ) (D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ)
    (hE : IsTracePreserving E) (hD : IsTracePreserving D) :
    entanglementFidelity (comp D (comp (krausPow (depolarizing (3 / 4)) m) E)) = 1 / 4 := by
  set N := comp D (comp (krausPow (depolarizing (3 / 4)) m) E) with hNdef
  have hN : ∀ i j : Fin 2, krausMap N (Matrix.single i j 1) =
      ((Matrix.single i j (1 : ℂ)).trace / 2 ^ m) • krausMap D 1 := fun i j => by
    rw [hNdef, krausMap_comp, krausMap_comp, krausMap_krausPow_three_quarters, trace_krausMap hE,
      krausMap_smul]
  have htr : (krausMap D (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)).trace = 2 ^ m := by
    rw [trace_krausMap hD, trace_one]
    simp
  have hsum : ∑ i, ∑ j, krausMap N (Matrix.single i j 1) i j = 1 := by
    simp only [hN, Matrix.smul_apply, smul_eq_mul]
    simp only [trace, Fin.sum_univ_two, diag] at htr ⊢
    simp
    field_simp
    linear_combination htr
  have hC : ((∑ k, ‖(N k).trace‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← hsum, sum_krausMap_single]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hR : ∑ k, ‖(N k).trace‖ ^ 2 = 1 := by exact_mod_cast hC
  rw [entanglementFidelity_eq, hR]
  norm_num

/-- The zero side of `Statement` is not empty: `ZeroCapacity (3/4)` with the constant `1/4`. -/
theorem zeroCapacity_three_quarters : ZeroCapacity (3 / 4) :=
  ⟨1 / 4, by norm_num, fun _ _ _ E D hE hD => (entanglementFidelity_three_quarters E D hE hD).le⟩

end DepolarizingThreshold
