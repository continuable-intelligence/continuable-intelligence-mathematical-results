import Mathlib

set_option autoImplicit false

/-!
# The similarity constant of CAR-valued Foguel-Hankel operators

`R = [[S^*, Y], [0, S]]`, `Y = [α_{i+j} C_{i+j}]`, on two copies of `ℓ²_L(H)`, where `L ≤ ∞` is the
length (`L = ∞`: the operators of Davidson and Paulsen, if `C` is the infinite CAR family; `L < ∞`:
their compressions, which are matrices if `H` is finite dimensional).
-/

namespace FoguelHankel

open Matrix

/-- The indices `0 ≤ i < L`. -/
abbrev Idx (L : ℕ∞) : Type := {i : ℕ // (i : ℕ∞) < L}

/-- `ℓ²_L(H)`. -/
abbrev Seq (L : ℕ∞) (H : Type) [NormedAddCommGroup H] : Type := lp (fun _ : Idx L => H) 2

/-- The Hilbert space `ℓ²_L(H) ⊕ ℓ²_L(H)`. -/
abbrev Pair (L : ℕ∞) (H : Type) [NormedAddCommGroup H] : Type := WithLp 2 (Seq L H × Seq L H)

/-- The entry number `n` of a sequence of length `L`, and `0` if `n ≥ L`. -/
noncomputable def entry {L : ℕ∞} {H : Type} [Zero H] (x : Idx L → H) (n : ℕ) : H :=
  open Classical in if h : (n : ℕ∞) < L then x ⟨n, h⟩ else 0

/-- `R` is the operator `[[S^*, Y], [0, S]]`, with `Y = [α_{i+j} C_{i+j}]` and the (compressed)
forward shift `S`. -/
structure IsFoguelHankel {L : ℕ∞} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : ℕ → H →L[ℂ] H) (α : ℕ → ℂ) (R : Pair L H →L[ℂ] Pair L H) : Prop where
  fst : ∀ (u : Pair L H) (i : Idx L), HasSum (fun j : Idx L => α (i + j) • C (i + j) (u.snd j))
    ((R u).fst i - entry u.fst (i + 1))
  snd : ∀ (u : Pair L H) (i : Idx L), (R u).snd i = if (i : ℕ) = 0 then 0 else entry u.snd (i - 1)

/-- Pisier's condition (1.5): `‖∑ b_k C_k‖ ≤ ‖b‖₂`, i.e. `e_k ↦ C_k` is a contraction from `ℓ²` (not
the row condition `∑ C_k C_k* ≤ 1`). -/
def IsRow {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : ℕ → H →L[ℂ] H) : Prop :=
  ∀ (s : Finset ℕ) (b : ℕ → ℂ), ‖∑ k ∈ s, b k • C k‖ ^ 2 ≤ ∑ k ∈ s, ‖b k‖ ^ 2

/-- The matrices with indices in `K` satisfy the canonical anticommutation relations, the others
vanish. -/
structure IsCAR {D : Type} [Fintype D] [DecidableEq D] (K : Finset ℕ) (c : ℕ → Matrix D D ℂ) :
    Prop where
  anti : ∀ k ∈ K, ∀ l ∈ K, c k * c l + c l * c k = 0
  star : ∀ k ∈ K, ∀ l ∈ K, c k * (c l)ᴴ + (c l)ᴴ * c k = if k = l then 1 else 0
  zero : ∀ k, k ∉ K → c k = 0

/-- The operators of the matrices on `ℂ^D`. -/
noncomputable def ops {D : Type} [Fintype D] [DecidableEq D] (c : ℕ → Matrix D D ℂ) (k : ℕ) :
    EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D :=
  toEuclideanCLM (𝕜 := ℂ) (c k)

/-- `T` is similar to a contraction with the similarity constant `κ`: `‖V⁻¹ T V‖ ≤ 1` for an
invertible `V` with `‖V‖ ‖V⁻¹‖ ≤ κ`. -/
def IsSimilar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (κ : ℝ) :
    Prop :=
  ∃ V : E ≃L[ℂ] E, ‖(V : E →L[ℂ] E)‖ * ‖(V.symm : E →L[ℂ] E)‖ ≤ κ ∧
    ‖(V.symm : E →L[ℂ] E) ∘L T ∘L (V : E →L[ℂ] E)‖ ≤ 1

/-- `B² = ∑ (k+1)² |α_k|²`. -/
noncomputable def energy (α : ℕ → ℂ) : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2

/-- `A ≤ 1`: `(k+1) (∑_{i ≥ k} |α_i|²)^{1/2} ≤ 1` for all `k`. -/
def TailLe (α : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, Summable (fun i => ‖α (k + i)‖ ^ 2) ∧ ((k : ℝ) + 1) ^ 2 * ∑' i, ‖α (k + i)‖ ^ 2 ≤ 1

/-- The length `L` leaves room for the coefficients: `α_k = 0` unless `k + 1 < L`. -/
def Fits (L : ℕ∞) (α : ℕ → ℂ) : Prop := ∀ k : ℕ, ¬ ((k + 1 : ℕ) : ℕ∞) < L → α k = 0

/-- The indices `2^j - 1`, `0 ≤ j ≤ m`. -/
def dyadicSet (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).image fun j => 2 ^ j - 1

/-- 1. For an `ℓ²`-contractive family and finite `B` the operator `R` exists, is unique and is
similar to a contraction with the constant `2B + √(1 + 4B²)`.
2. For the CAR, every similarity of `R` to a contraction has a constant of at least `B / 2`.
3. CAR matrices with any finite set `K` of indices exist, of order `2^|K|`.
4. For `A ≤ 1` and coefficients with indices in `K ⊆ {0, …, 2^m - 1}` the constant is at most
`1 + 8 √(m+1)`; and if `K` contains all `2^j - 1`, for some such coefficients it is at least
`(√3/4) √(m+1)`. -/
def Statement : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : ℕ → H →L[ℂ] H), IsRow C → ∀ (L : ℕ∞) (α : ℕ → ℂ), Fits L α →
      Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2) →
      (∃! R : Pair L H →L[ℂ] Pair L H, IsFoguelHankel C α R) ∧
      ∀ R : Pair L H →L[ℂ] Pair L H, IsFoguelHankel C α R →
        IsSimilar R (2 * √(energy α) + √(1 + 4 * energy α))) ∧
  (∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (K : Finset ℕ)
    (c : ℕ → Matrix D D ℂ), IsCAR K c → IsRow (ops c) ∧
    ∀ (L : ℕ∞) (α : ℕ → ℂ), Fits L α → (∀ k, k ∉ K → α k = 0) →
      ∀ R : Pair L (EuclideanSpace ℂ D) →L[ℂ] Pair L (EuclideanSpace ℂ D),
        IsFoguelHankel (ops c) α R → ∀ κ : ℝ, IsSimilar R κ → √(energy α) / 2 ≤ κ) ∧
  (∀ K : Finset ℕ, ∃ c : ℕ → Matrix (Fin (2 ^ K.card)) (Fin (2 ^ K.card)) ℂ, IsCAR K c) ∧
  ∀ (m : ℕ) (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (K : Finset ℕ)
    (c : ℕ → Matrix D D ℂ), IsCAR K c → K ⊆ Finset.range (2 ^ m) →
    ∀ L : ℕ∞, ((2 ^ m : ℕ) : ℕ∞) < L →
      (∀ α : ℕ → ℂ, (∀ k, k ∉ K → α k = 0) → TailLe α →
        ∀ R : Pair L (EuclideanSpace ℂ D) →L[ℂ] Pair L (EuclideanSpace ℂ D),
          IsFoguelHankel (ops c) α R → IsSimilar R (1 + 8 * √(m + 1))) ∧
      (dyadicSet m ⊆ K → ∃ α : ℕ → ℂ, (∀ k, k ∉ K → α k = 0) ∧ TailLe α ∧
        ∃ R : Pair L (EuclideanSpace ℂ D) →L[ℂ] Pair L (EuclideanSpace ℂ D),
          IsFoguelHankel (ops c) α R ∧ ∀ κ : ℝ, IsSimilar R κ → √3 / 4 * √(m + 1) ≤ κ)

end FoguelHankel
