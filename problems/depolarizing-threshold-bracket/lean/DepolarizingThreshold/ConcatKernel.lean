import DepolarizingThreshold.PositiveSide

/-! Kernels of Pauli channels and two outer codes for concatenation. A qubit Pauli channel with
eigenvalues `x, y, z` on `X, Y, Z` has the
Heisenberg kernel `pauliKer x y z`; `D_p` has `x = y = z = η`; the entanglement fidelity is
`(1 + x + y + z)/4`. The bit-flip code of three qubits (`|b⟩ ↦ |bbb⟩`, syndrome decoder) maps the
eigenvalues `(x, y, z)` of the inner channel to `(x³, (3x²y - y³)/2, (3z - z³)/2)`, and the Hadamard
gate times the phase `(1 + i)/√2` (entries `±(1 + i)/2`) maps them to `(z, y, x)`. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-- The Heisenberg kernel of the qubit Pauli channel with eigenvalues `x, y, z` on `X, Y, Z`:
`χ(b, b', a, a')` is `(1 ± z)/2` when `b = b'` and `a = a'` (sign `+` for `a = b`), and `(x ± y)/2`
when `b ≠ b'` and `a ≠ a'` (sign `+` for `a = b`); all other entries vanish. -/
noncomputable def pauliKer (x y z : ℝ) (b b' a a' : Fin 2) : ℂ :=
  if b = b' then
    (if a = a' then (if a = b then (((1 + z) / 2 : ℝ) : ℂ) else (((1 - z) / 2 : ℝ) : ℂ)) else 0)
  else
    (if a = a' then 0 else (if a = b then (((x + y) / 2 : ℝ) : ℂ) else (((x - y) / 2 : ℝ) : ℂ)))

/-- `D_p` is the Pauli channel with the three eigenvalues `η = 1 - 4p/3`. -/
theorem heisKernel_depolarizing_eq_pauliKer {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    heisKernel (depolarizing p) =
      pauliKer (1 - 4 * p / 3) (1 - 4 * p / 3) (1 - 4 * p / 3) := by
  funext b b' a a'
  rw [heisKernel_eq_adjointMap_single, adjointMap_depolarizing h0 h1]
  have ht : (Matrix.single b b' (1 : ℂ)).trace = if b = b' then 1 else 0 := by
    split_ifs with h
    · rw [h, trace_single_eq_same]
    · exact trace_single_eq_of_ne b b' 1 h
  rw [ht]
  fin_cases b <;> fin_cases b' <;> fin_cases a <;> fin_cases a' <;>
    simp [pauliKer, one_apply] <;> ring

/-- The entanglement fidelity of a Pauli channel: `F_e = (1 + x + y + z)/4`. -/
theorem entanglementFidelity_of_pauliKer {κ : Type*} [Fintype κ]
    {K : κ → Matrix (Fin 2) (Fin 2) ℂ} {x y z : ℝ} (h : heisKernel K = pauliKer x y z) :
    entanglementFidelity K = (1 + x + y + z) / 4 := by
  rw [entanglementFidelity_eq]
  have e := sum_norm_trace_sq_eq_heisKernel K
  rw [h] at e
  simp only [Fin.sum_univ_two, pauliKer, Fin.isValue, if_true, if_false, one_ne_zero,
    zero_ne_one] at e
  have e2 : (∑ k, ‖(K k).trace‖ ^ 2 : ℝ) = 1 + x + y + z := by
    apply Complex.ofReal_injective
    rw [e]
    push_cast
    ring
  rw [e2]
  ring

/-! ### The bit-flip code of three qubits -/

/-- The flip patterns `000, 100, 010, 001` of the four syndromes. -/
def bitFlipPattern : Fin 4 → Fin 3 → Fin 2 := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Encoder of the bit-flip code: `|b⟩ ↦ |bbb⟩`. -/
def bitFlipEncoder : Fin 1 → Matrix (Fin 3 → Fin 2) (Fin 2) ℂ :=
  fun _ => of fun w b => if w = (fun _ => b) then 1 else 0

/-- Decoder of the bit-flip code: `D_s = ∑_b |b⟩⟨bbb + x_s|`, one operator per syndrome. -/
def bitFlipDecoder : Fin 4 → Matrix (Fin 2) (Fin 3 → Fin 2) ℂ :=
  fun s => of fun b w => if w = (fun i => b + bitFlipPattern s i) then 1 else 0

/-- Majority of three bits. -/
def bitFlipMajority (w : Fin 3 → Fin 2) : Fin 2 := if w 0 = w 1 then w 0 else w 2

/-- Syndrome of three bits: `0` for no flip, `1, 2, 3` for the flipped position `0, 1, 2`. -/
def bitFlipSyndrome (w : Fin 3 → Fin 2) : Fin 4 :=
  if w 0 = w 1 ∧ w 1 = w 2 then 0 else if w 1 = w 2 then 1 else if w 0 = w 2 then 2 else 3

/-- Each string of three bits is `bbb + x_s` for exactly one syndrome `s` and one bit `b`, namely
`bitFlipSyndrome w` and `bitFlipMajority w` (`decide` on this one fixed table of `8 × 4 × 2` cases).
-/
theorem bitFlip_iff : ∀ (w : Fin 3 → Fin 2) (s : Fin 4) (b : Fin 2),
    (w = fun i => b + bitFlipPattern s i) ↔ (s = bitFlipSyndrome w ∧ b = bitFlipMajority w) := by
  decide

theorem bitFlip_self (w : Fin 3 → Fin 2) :
    w = fun i => bitFlipMajority w + bitFlipPattern (bitFlipSyndrome w) i :=
  (bitFlip_iff w _ _).mpr ⟨rfl, rfl⟩

theorem bitFlipEncoder_isTracePreserving : IsTracePreserving bitFlipEncoder := by
  rw [IsTracePreserving]
  ext b b'
  simp only [Finset.univ_unique, Finset.sum_singleton, bitFlipEncoder, mul_apply,
    conjTranspose_apply, of_apply, one_apply]
  rw [Finset.sum_eq_single (fun _ => b) (fun w _ hw => by simp [hw]) (by simp)]
  by_cases h : b = b'
  · subst h
    simp
  · have h' : ¬ ((fun _ : Fin 3 => b) = fun _ => b') := fun e => h (congrFun e 0)
    simp [h, h']

theorem bitFlipDecoder_isTracePreserving : IsTracePreserving bitFlipDecoder := by
  rw [IsTracePreserving]
  ext w w'
  rw [Matrix.sum_apply]
  simp only [mul_apply, conjTranspose_apply, bitFlipDecoder, of_apply, one_apply]
  rw [← Fintype.sum_prod_type', Finset.sum_eq_single (bitFlipSyndrome w, bitFlipMajority w)]
  · rw [← bitFlip_self w]
    by_cases hw : w = w'
    · simp [hw]
    · simp [hw, Ne.symm hw]
  · intro sb _ hsb
    have hn : ¬ (w = fun i => sb.2 + bitFlipPattern sb.1 i) := fun e => by
      obtain ⟨h1, h2⟩ := (bitFlip_iff w sb.1 sb.2).mp e
      exact hsb (Prod.ext h1 h2)
    simp [hn]
  · simp

/-- The kernel of the bit-flip code over three uses of `K`: a sum over the syndromes of products
of single-site kernels at the flipped outputs. -/
theorem heisKernel_bitFlipCode {κ : Type*} [Fintype κ] (K : κ → Matrix (Fin 2) (Fin 2) ℂ)
    (b b' a a' : Fin 2) :
    heisKernel (comp bitFlipDecoder (comp (krausPow K 3) bitFlipEncoder)) b b' a a' =
      ∑ s : Fin 4, ∏ i : Fin 3,
        heisKernel K (b + bitFlipPattern s i) (b' + bitFlipPattern s i) a a' := by
  have hentry : ∀ (k : Fin 4 × (Fin 3 → κ) × Fin 1) (c d : Fin 2),
      comp bitFlipDecoder (comp (krausPow K 3) bitFlipEncoder) k c d =
        ∏ i, K (k.2.1 i) (c + bitFlipPattern k.1 i) d := by
    rintro ⟨s, t, u⟩ c d
    simp [comp, bitFlipDecoder, bitFlipEncoder, krausPow, mul_apply]
  simp only [heisKernel, hentry, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [star_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

/-- The bit-flip code maps the eigenvalues `(x, y, z)` to `(x³, (3x²y - y³)/2, (3z - z³)/2)`. -/
theorem bitFlipCode_pauliKer (x y z : ℝ) (b b' a a' : Fin 2) :
    ∑ s : Fin 4, ∏ i : Fin 3,
        pauliKer x y z (b + bitFlipPattern s i) (b' + bitFlipPattern s i) a a' =
      pauliKer (x ^ 3) ((3 * x ^ 2 * y - y ^ 3) / 2) ((3 * z - z ^ 3) / 2) b b' a a' := by
  fin_cases b <;> fin_cases b' <;> fin_cases a <;> fin_cases a' <;>
    simp [Fin.sum_univ_four, Fin.prod_univ_three, pauliKer, bitFlipPattern] <;> ring

/-! ### The Hadamard channel with rational Kraus operators -/

/-- `(1/2) [[1, 1], [1, -1]]`; two equal copies of it are the Kraus family of the Hadamard
channel `ρ ↦ H ρ H`, `H = [[1, 1], [1, -1]]/√2` (rational entries, as for `cloner`). -/
noncomputable def halfHadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun c a => ((if c = 1 ∧ a = 1 then -(1 / 2) else 1 / 2 : ℝ) : ℂ)

/-- The Hadamard channel, two Kraus operators. -/
noncomputable def hadamardKraus : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => halfHadamard

theorem hadamardKraus_isTracePreserving : IsTracePreserving hadamardKraus := by
  rw [IsTracePreserving]
  ext c c'
  fin_cases c <;> fin_cases c' <;>
    simp [hadamardKraus, halfHadamard, mul_apply, Fin.sum_univ_two, conjTranspose_apply, one_apply]
  norm_num

/-- The kernel of a composition is the composition of the kernels. -/
theorem heisKernel_comp {κ μ α β γ : Type*} [Fintype κ] [Fintype μ] [Fintype β]
    [Finite γ] (A : κ → Matrix γ β ℂ) (B : μ → Matrix β α ℂ) (y y' : γ)
    (a b : α) :
    heisKernel (comp A B) y y' a b = ∑ z, ∑ z', heisKernel A y y' z z' * heisKernel B z z' a b := by
  classical
  have := Fintype.ofFinite γ
  rw [heisKernel_eq_adjointMap_single, adjointMap_comp, adjointMap_apply]
  simp only [← heisKernel_eq_adjointMap_single]

/-- Conjugation by the Hadamard channel exchanges the eigenvalues of `X` and `Z`. -/
theorem heisKernel_hadamardConj {κ : Type*} [Fintype κ] {K : κ → Matrix (Fin 2) (Fin 2) ℂ}
    {x y z : ℝ} (h : heisKernel K = pauliKer x y z) :
    heisKernel (comp hadamardKraus (comp K hadamardKraus)) = pauliKer z y x := by
  funext b b' a a'
  simp only [heisKernel_comp, h]
  have hH : ∀ c c' d d' : Fin 2,
      heisKernel hadamardKraus c c' d d' = 2 * (halfHadamard c d * halfHadamard c' d') := by
    intro c c' d d'
    simp only [heisKernel, hadamardKraus, halfHadamard, of_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.conj_ofReal]
    ring
  simp only [hH]
  fin_cases b <;> fin_cases b' <;> fin_cases a <;> fin_cases a' <;>
    simp [Fin.sum_univ_two, pauliKer, halfHadamard] <;> ring

end DepolarizingThreshold
