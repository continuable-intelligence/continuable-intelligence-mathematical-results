import Mathlib

/-!
# An exact superactivation certificate for a qutrit channel: definitions and the statement

A quantum channel is given by a finite Kraus family `K : κ → Matrix β α ℂ`, from operators on
`ℂ^α` to operators on `ℂ^β`. Logarithms are natural.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace QutritSuperactivation

/-! ### General notions -/

section General

variable {κ μ α β γ δ ξ : Type*} [Fintype κ] [Fintype μ] [Fintype α] [Fintype β] [Fintype γ]
  [Fintype δ] [Fintype ξ] [DecidableEq α] [DecidableEq β] [DecidableEq ξ]

/-- The map `ρ ↦ ∑ K_k ρ K_k^*` of a Kraus family. -/
noncomputable def krausMap (K : κ → Matrix β α ℂ) (ρ : Matrix α α ℂ) : Matrix β β ℂ :=
  ∑ k, K k * ρ * (K k)ᴴ

/-- `∑ K_k^* K_k = 1`: the Kraus map preserves the trace. -/
def IsTracePreserving (K : κ → Matrix β α ℂ) : Prop :=
  ∑ k, (K k)ᴴ * K k = 1

/-- The complementary map of a Kraus family, `(k, l) ↦ tr (K_k ρ K_l^*)`: the state of the
environment. -/
noncomputable def complement (K : κ → Matrix β α ℂ) (ρ : Matrix α α ℂ) : Matrix κ κ ℂ :=
  of fun k l => (K k * ρ * (K l)ᴴ).trace

/-- The Kraus family of the tensor product of two channels. -/
noncomputable def tensor (K : κ → Matrix β α ℂ) (L : μ → Matrix δ γ ℂ) :
    κ × μ → Matrix (β × δ) (α × γ) ℂ :=
  fun k => K k.1 ⊗ₖ L k.2

/-- The Kraus family of the identity channel on `ℂ^ξ`. -/
def idKraus : Unit → Matrix ξ ξ ℂ := fun _ => 1

/-- The Choi matrix `∑ |a⟩⟨a'| ⊗ Φ(|a⟩⟨a'|)`. -/
noncomputable def choi (K : κ → Matrix β α ℂ) : Matrix (α × β) (α × β) ℂ :=
  of fun s t => krausMap K (single s.1 t.1 1) s.2 t.2

/-- The partial transpose in the second factor. -/
def partialTranspose (M : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  of fun s t => M (s.1, t.2) (t.1, s.2)

/-- The partial trace over the first factor. -/
def traceLeft (M : Matrix (ξ × α) (ξ × α) ℂ) : Matrix α α ℂ :=
  of fun i j => ∑ x, M (x, i) (x, j)

/-- The operator `|φ⟩⟨φ|` of a vector. -/
def pure (φ : α → ℂ) : Matrix α α ℂ := vecMulVec φ (star φ)

open Classical in
/-- The von Neumann entropy `-∑ λ log λ` over the eigenvalues of a Hermitian matrix (zero for a
matrix that is not Hermitian; it is used for density matrices only). -/
noncomputable def entropy (M : Matrix α α ℂ) : ℝ :=
  if h : M.IsHermitian then ∑ i, Real.negMulLog (h.eigenvalues i) else 0

/-- The coherent information `S(N(tr_X φ)) - S((id_X ⊗ N)(φ))` of the channel `N` at the pure
state `φ` on `X ⊗ A`. -/
noncomputable def coherentInfo (N : κ → Matrix β α ℂ) (φ : ξ × α → ℂ) : ℝ :=
  entropy (krausMap N (traceLeft (pure φ)))
    - entropy (krausMap (tensor (idKraus (ξ := ξ)) N) (pure φ))

/-- The Holevo quantity of the ensemble `(p x, ρ x)` behind the map `T`. -/
noncomputable def holevo (T : Matrix α α ℂ → Matrix β β ℂ) (p : ξ → ℝ) (ρ : ξ → Matrix α α ℂ) : ℝ :=
  entropy (T (∑ x, (p x : ℂ) • ρ x)) - ∑ x, p x * entropy (T (ρ x))

/-- The private information of the ensemble `(p x, ρ x)`: Holevo quantity of the channel output
minus Holevo quantity of the environment. -/
noncomputable def privateInfo [DecidableEq κ] (K : κ → Matrix β α ℂ) (p : ξ → ℝ)
    (ρ : ξ → Matrix α α ℂ) : ℝ :=
  holevo (krausMap K) p ρ - holevo (complement K) p ρ

/-- The Shannon mutual information of the joint distribution with probabilities proportional to
the entries of a table of natural numbers. -/
noncomputable def mutualInfo (T : α → β → ℕ) : ℝ :=
  let n : ℝ := ∑ x, ∑ y, (T x y : ℝ)
  (∑ x, Real.negMulLog ((∑ y, (T x y : ℝ)) / n)) + (∑ y, Real.negMulLog ((∑ x, (T x y : ℝ)) / n))
    - ∑ x, ∑ y, Real.negMulLog ((T x y : ℝ) / n)

end General

/-! ### The qutrit channel -/

/-- The joint distribution of `(a, b)`, multiplied by `381`. -/
def table : Fin 3 → Fin 3 → ℕ := ![![72, 72, 1], ![36, 36, 6], ![144, 12, 2]]

/-- The symbol of the environment at `(a, b)`. -/
def symbol : Fin 3 → Fin 3 → Fin 4 := ![![0, 1, 3], ![1, 0, 2], ![3, 2, 0]]

/-- The probability of `b` given `a`. -/
noncomputable def cond (a b : Fin 3) : ℝ := (table a b : ℝ) / ∑ b', (table a b' : ℝ)

/-- The four Kraus operators of the qutrit channel,
`K_e |a⟩ = ∑_{b : symbol a b = e} √(cond a b) |b⟩`. -/
noncomputable def qutrit (e : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun b a => if symbol a b = e then (Real.sqrt (cond a b) : ℂ) else 0

/-! ### The erasure channel -/

/-- The Kraus operators of the erasure channel on `ℂ^4` with probability `1/2`. The output space is
`ℂ^4 ⊕ ℂ`; the second summand is the erasure flag. -/
noncomputable def erasure : Fin 4 ⊕ Unit → Matrix (Fin 4 ⊕ Unit) (Fin 4) ℂ
  | Sum.inl i => (Real.sqrt (1 / 2) : ℂ) • single (Sum.inr ()) i 1
  | Sum.inr () => (Real.sqrt (1 / 2) : ℂ) • fromRows 1 0

/-! ### The input state -/

/-- The weights of the four terms of the input state. -/
noncomputable def weight : Fin 4 → ℝ := ![435 / 1143, 234 / 1143, 316 / 1143, 158 / 1143]

/-- The reference symbol of the four terms. -/
def refSymbol : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- The qutrit symbol of the four terms. -/
def inSymbol : Fin 4 → Fin 3 := ![0, 1, 2, 2]

/-- The input vector `∑_c √(weight c) |refSymbol c⟩ |inSymbol c⟩ |c⟩` on `ℂ^2 ⊗ (ℂ^3 ⊗ ℂ^4)`. -/
noncomputable def input (s : Fin 2 × (Fin 3 × Fin 4)) : ℂ :=
  if s.1 = refSymbol s.2.2 ∧ s.2.1 = inSymbol s.2.2 then (Real.sqrt (weight s.2.2) : ℂ) else 0

/-- The joint distribution of the reference and the output of the qutrit channel, times `1143`. -/
def tableXB : Fin 2 → Fin 3 → ℕ := ![![504, 240, 7], ![252, 120, 20]]

/-- The joint distribution of the reference and the environment, times `1143`. -/
def tableXE : Fin 2 → Fin 4 → ℕ := ![![220, 216, 24, 291], ![110, 108, 30, 144]]

/-! ### The ensemble of the private information -/

/-- The probabilities of the two states of the ensemble. -/
noncomputable def ensembleProb : Fin 2 → ℝ := ![751 / 1143, 392 / 1143]

/-- The two diagonal states of the ensemble. -/
noncomputable def ensembleState : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![diagonal ![435 / 751, 0, 316 / 751], diagonal ![0, 234 / 392, 158 / 392]]

/-! ### The statement -/

/-- 1. The qutrit family is a channel; its Choi matrix is positive, equals its partial transpose and
has rank four.
2. The erasure family is a channel, with the output `ρ/2 ⊕ tr ρ/2`, and it is its own complement.
3. The input is a unit vector, and the coherent information of the tensor product of the two
channels at this input is half the difference of two mutual informations of integer tables, and is
at least `3/2000`.
4. The private information of the qutrit channel at the ensemble of two diagonal states is that
difference, and is at least `3/1000`.
Zero quantum capacity of the two channels (positive partial transpose; antidegradability) is in the
literature and not in the statement. -/
def Statement : Prop :=
  (IsTracePreserving qutrit ∧ (choi qutrit).PosSemidef ∧
      partialTranspose (choi qutrit) = choi qutrit ∧ (choi qutrit).rank = 4) ∧
  (IsTracePreserving erasure ∧
      (∀ ρ : Matrix (Fin 4) (Fin 4) ℂ, krausMap erasure ρ =
        fromBlocks ((1 / 2 : ℂ) • ρ) 0 0 ((1 / 2 : ℂ) • of fun _ _ => ρ.trace)) ∧
      ∀ ρ : Matrix (Fin 4) (Fin 4) ℂ, complement erasure ρ = krausMap erasure ρ) ∧
  (∑ s, ‖input s‖ ^ 2 = 1 ∧
      coherentInfo (tensor qutrit erasure) input = (mutualInfo tableXB - mutualInfo tableXE) / 2 ∧
      3 / 2000 ≤ coherentInfo (tensor qutrit erasure) input) ∧
  (∑ x, ensembleProb x = 1 ∧ (∀ x, 0 ≤ ensembleProb x) ∧
      (∀ x, (ensembleState x).PosSemidef ∧ (ensembleState x).trace = 1) ∧
      privateInfo qutrit ensembleProb ensembleState = mutualInfo tableXB - mutualInfo tableXE ∧
      3 / 1000 ≤ privateInfo qutrit ensembleProb ensembleState)

end QutritSuperactivation
