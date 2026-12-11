import Mathlib

/-!
# The matrix truncated moment problem on two crossing lines

Matrix-valued moments of order `q` and degree `2k` on the union `x y = 0` of the two axes: the
total mass `S₀`, the moments `a_j` of `x^j` and `b_j` of `y^j` for `1 ≤ j ≤ 2k`; the moments of
`x^i y^j` with `i, j ≥ 1` are zero.
-/

set_option autoImplicit false

namespace CrossRank

open Matrix
open scoped ComplexOrder

/-- The monomials `1`, `x, …, x^k`, `y, …, y^k`; the index `i` of the last two kinds stands for the
exponent `i + 1`. -/
abbrev Mon (k : ℕ) := Unit ⊕ (Fin k ⊕ Fin k)

/-- The moment of the product of two monomials. -/
def moment {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ) (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Mon k → Mon k → Matrix (Fin q) (Fin q) ℂ
  | Sum.inl _, Sum.inl _ => S₀
  | Sum.inl _, Sum.inr (Sum.inl j) => a (j + 1)
  | Sum.inl _, Sum.inr (Sum.inr j) => b (j + 1)
  | Sum.inr (Sum.inl i), Sum.inl _ => a (i + 1)
  | Sum.inr (Sum.inr i), Sum.inl _ => b (i + 1)
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => a (i + 1 + (j + 1))
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => b (i + 1 + (j + 1))
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0

/-- The moment matrix. -/
def momentMatrix {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) : Matrix (Mon k × Fin q) (Mon k × Fin q) ℂ :=
  Matrix.of fun s t => moment k S₀ a b s.1 t.1 s.2 t.2

/-- Multiplication by `x` of a vector polynomial `f` whose coefficient at `x^k` is zero; since
`x y = 0`, the terms with `y` disappear. -/
def mulX {q k : ℕ} (f : Mon k × Fin q → ℂ) : Mon k × Fin q → ℂ
  | (Sum.inl _, _) => 0
  | (Sum.inr (Sum.inl i), p) =>
      if h : 0 < i.1 then f (Sum.inr (Sum.inl ⟨i.1 - 1, by omega⟩), p) else f (Sum.inl (), p)
  | (Sum.inr (Sum.inr _), _) => 0

/-- Multiplication by `y`. -/
def mulY {q k : ℕ} (f : Mon k × Fin q → ℂ) : Mon k × Fin q → ℂ
  | (Sum.inl _, _) => 0
  | (Sum.inr (Sum.inr i), p) =>
      if h : 0 < i.1 then f (Sum.inr (Sum.inr ⟨i.1 - 1, by omega⟩), p) else f (Sum.inl (), p)
  | (Sum.inr (Sum.inl _), _) => 0

/-- Recursiveness along the `x`-axis: a vector polynomial in the kernel of the moment matrix without
a term `x^k` stays in the kernel after multiplication by `x`. Terms `y^k` are allowed. -/
def RecursiveX {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ f : Mon k × Fin q → ℂ, momentMatrix k S₀ a b *ᵥ f = 0 →
    (∀ (i : Fin k) (p : Fin q), i.1 + 1 = k → f (Sum.inr (Sum.inl i), p) = 0) →
      momentMatrix k S₀ a b *ᵥ mulX f = 0

/-- Recursiveness along the `y`-axis. -/
def RecursiveY {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ f : Mon k × Fin q → ℂ, momentMatrix k S₀ a b *ᵥ f = 0 →
    (∀ (i : Fin k) (p : Fin q), i.1 + 1 = k → f (Sum.inr (Sum.inr i), p) = 0) →
      momentMatrix k S₀ a b *ᵥ mulY f = 0

/-! ### The least total rank -/

/-- There is a finitely atomic representing measure, with positive semidefinite masses `A l` at the
points `(t l, 0)` and `B l` at the points `(0, r l)`, whose masses have ranks with the sum `N`.
Repeated points are allowed. -/
def HasTotalRank {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) (N : ℕ) : Prop :=
  ∃ (n m : ℕ) (t : Fin n → ℝ) (A : Fin n → Matrix (Fin q) (Fin q) ℂ) (r : Fin m → ℝ)
    (B : Fin m → Matrix (Fin q) (Fin q) ℂ),
    (∀ l, (A l).PosSemidef) ∧ (∀ l, (B l).PosSemidef) ∧ ∑ l, A l + ∑ l, B l = S₀ ∧
      (∀ j, 1 ≤ j → j ≤ 2 * k →
        ∑ l, ((t l : ℂ) ^ j) • A l = a j ∧ ∑ l, ((r l : ℂ) ^ j) • B l = b j) ∧
      ∑ l, (A l).rank + ∑ l, (B l).rank = N

/-- The shifted block Hankel matrix `(a_{i+j+1})`, `0 ≤ i, j < k`, of order `k q`. -/
def shifted {q : ℕ} (k : ℕ) (a : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ :=
  Matrix.of fun s t => a (s.1.1 + t.1.1 + 1) s.2 t.2

/-- The block Hankel matrix `(a_{i+j+2})`, `0 ≤ i, j < k`, of order `k q`. -/
def core {q : ℕ} (k : ℕ) (a : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ :=
  Matrix.of fun s t => a (s.1.1 + 1 + (t.1.1 + 1)) s.2 t.2

/-- The vector polynomial `∑_{i < k} g_i x^i`. -/
def polyX {q k : ℕ} (g : Fin k × Fin q → ℂ) : Mon k × Fin q → ℂ
  | (Sum.inl _, p) => if h : 0 < k then g (⟨0, h⟩, p) else 0
  | (Sum.inr (Sum.inl i), p) => if h : i.1 + 1 < k then g (⟨i.1 + 1, h⟩, p) else 0
  | (Sum.inr (Sum.inr _), _) => 0

/-- The vector polynomial `∑_{i < k} g_i y^i`. -/
def polyY {q k : ℕ} (g : Fin k × Fin q → ℂ) : Mon k × Fin q → ℂ
  | (Sum.inl _, p) => if h : 0 < k then g (⟨0, h⟩, p) else 0
  | (Sum.inr (Sum.inr i), p) => if h : i.1 + 1 < k then g (⟨i.1 + 1, h⟩, p) else 0
  | (Sum.inr (Sum.inl _), _) => 0

theorem polyX_add {q k : ℕ} (g g' : Fin k × Fin q → ℂ) :
    polyX (g + g') = polyX g + polyX g' := by
  funext ⟨s, p⟩
  rcases s with _ | i | i
  · by_cases h : 0 < k <;> simp [polyX, h]
  · by_cases h : i.1 + 1 < k <;> simp [polyX, h]
  · simp [polyX]

theorem polyX_smul {q k : ℕ} (z : ℂ) (g : Fin k × Fin q → ℂ) :
    polyX (z • g) = z • polyX g := by
  funext ⟨s, p⟩
  rcases s with _ | i | i
  · by_cases h : 0 < k <;> simp [polyX, h]
  · by_cases h : i.1 + 1 < k <;> simp [polyX, h]
  · simp [polyX]

theorem polyY_add {q k : ℕ} (g g' : Fin k × Fin q → ℂ) :
    polyY (g + g') = polyY g + polyY g' := by
  funext ⟨s, p⟩
  rcases s with _ | i | i
  · by_cases h : 0 < k <;> simp [polyY, h]
  · simp [polyY]
  · by_cases h : i.1 + 1 < k <;> simp [polyY, h]

theorem polyY_smul {q k : ℕ} (z : ℂ) (g : Fin k × Fin q → ℂ) :
    polyY (z • g) = z • polyY g := by
  funext ⟨s, p⟩
  rcases s with _ | i | i
  · by_cases h : 0 < k <;> simp [polyY, h]
  · simp [polyY]
  · by_cases h : i.1 + 1 < k <;> simp [polyY, h]

/-- The kernel of the shifted block Hankel matrix. -/
def kerShifted {q : ℕ} (k : ℕ) (a : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Submodule ℂ (Fin k × Fin q → ℂ) :=
  LinearMap.ker (shifted k a).mulVecLin

/-- The common kernel of the matrices `(a_{i+j+1})` and `(a_{i+j+2})`. -/
def kerBoth {q : ℕ} (k : ℕ) (a : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Submodule ℂ (Fin k × Fin q → ℂ) :=
  kerShifted k a ⊓ LinearMap.ker (core k a).mulVecLin

/-- The value of the moment form on a polynomial in `x` and a polynomial in `y`. -/
def pairing {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ) (a b : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (g g' : Fin k × Fin q → ℂ) : ℂ :=
  star (polyX g) ⬝ᵥ (momentMatrix k S₀ a b *ᵥ polyY g')

/-- The vectors of `U` that are orthogonal to `U'` with respect to the pairing. -/
def perpPart {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ) (a b : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (U U' : Submodule ℂ (Fin k × Fin q → ℂ)) : Submodule ℂ (Fin k × Fin q → ℂ) where
  carrier := {g | g ∈ U ∧ ∀ g' ∈ U', pairing k S₀ a b g g' = 0}
  add_mem' := fun {g h} hg hh => ⟨U.add_mem hg.1 hh.1, fun g' hg' => by
    rw [pairing, polyX_add, star_add, add_dotProduct]
    have h1 := hg.2 g' hg'
    have h2 := hh.2 g' hg'
    rw [pairing] at h1 h2
    rw [h1, h2, add_zero]⟩
  zero_mem' := ⟨U.zero_mem, fun g' _ => by
    rw [pairing, show polyX (0 : Fin k × Fin q → ℂ) = 0 by
      simpa using polyX_smul (0 : ℂ) (0 : Fin k × Fin q → ℂ), star_zero, zero_dotProduct]⟩
  smul_mem' := fun z g hg => ⟨U.smul_mem z hg.1, fun g' hg' => by
    have h1 := hg.2 g' hg'
    rw [pairing] at h1
    rw [pairing, polyX_smul, star_smul, smul_dotProduct, h1, smul_zero]⟩

/-- The rank of the pairing on `U × U'`. -/
noncomputable def rho {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) (U U' : Submodule ℂ (Fin k × Fin q → ℂ)) : ℕ :=
  Module.finrank ℂ U - Module.finrank ℂ (perpPart k S₀ a b U U')

/-- The vectors `g` of the kernel of `(a_{i+j+1})` such that the polynomial `∑ g_i x^i` plus a
polynomial in `y` without constant term is in the kernel of the moment matrix. -/
def nullX {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ) (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Submodule ℂ (Fin k × Fin q → ℂ) where
  carrier := {g | g ∈ kerShifted k a ∧ ∃ w : Mon k × Fin q → ℂ, (∀ p, w (Sum.inl (), p) = 0) ∧
    (∀ i p, w (Sum.inr (Sum.inl i), p) = 0) ∧ momentMatrix k S₀ a b *ᵥ (polyX g + w) = 0}
  add_mem' := by
    rintro g h ⟨hg, w, w1, w2, w3⟩ ⟨hh, v, v1, v2, v3⟩
    refine ⟨Submodule.add_mem _ hg hh, w + v, fun p => by simp [w1, v1],
      fun i p => by simp [w2, v2], ?_⟩
    rw [polyX_add, add_add_add_comm, mulVec_add, w3, v3, add_zero]
  zero_mem' := ⟨Submodule.zero_mem _, 0, fun _ => rfl, fun _ _ => rfl, by
    rw [show polyX (0 : Fin k × Fin q → ℂ) = 0 by
      simpa using polyX_smul (0 : ℂ) (0 : Fin k × Fin q → ℂ), add_zero, mulVec_zero]⟩
  smul_mem' := by
    rintro z g ⟨hg, w, w1, w2, w3⟩
    refine ⟨Submodule.smul_mem _ z hg, z • w, fun p => by simp [w1], fun i p => by simp [w2], ?_⟩
    rw [polyX_smul, ← smul_add, mulVec_smul, w3, smul_zero]

/-- The vectors `g` of the kernel of `(b_{i+j+1})` such that the polynomial `∑ g_i y^i` plus a
polynomial in `x` without constant term is in the kernel of the moment matrix. -/
def nullY {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ) (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Submodule ℂ (Fin k × Fin q → ℂ) where
  carrier := {g | g ∈ kerShifted k b ∧ ∃ v : Mon k × Fin q → ℂ, (∀ p, v (Sum.inl (), p) = 0) ∧
    (∀ i p, v (Sum.inr (Sum.inr i), p) = 0) ∧ momentMatrix k S₀ a b *ᵥ (polyY g + v) = 0}
  add_mem' := by
    rintro g h ⟨hg, w, w1, w2, w3⟩ ⟨hh, v, v1, v2, v3⟩
    refine ⟨Submodule.add_mem _ hg hh, w + v, fun p => by simp [w1, v1],
      fun i p => by simp [w2, v2], ?_⟩
    rw [polyY_add, add_add_add_comm, mulVec_add, w3, v3, add_zero]
  zero_mem' := ⟨Submodule.zero_mem _, 0, fun _ => rfl, fun _ _ => rfl, by
    rw [show polyY (0 : Fin k × Fin q → ℂ) = 0 by
      simpa using polyY_smul (0 : ℂ) (0 : Fin k × Fin q → ℂ), add_zero, mulVec_zero]⟩
  smul_mem' := by
    rintro z g ⟨hg, w, w1, w2, w3⟩
    refine ⟨Submodule.smul_mem _ z hg, z • w, fun p => by simp [w1], fun i p => by simp [w2], ?_⟩
    rw [polyY_smul, ← smul_add, mulVec_smul, w3, smul_zero]

/-- The number `n_x`: the dimension of `kerShifted k a` minus the dimension of `nullX`. -/
noncomputable def dimX {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) : ℕ :=
  Module.finrank ℂ (kerShifted k a) - Module.finrank ℂ (nullX k S₀ a b)

/-- The number `n_y`: the dimension of `kerShifted k b` minus the dimension of `nullY`. -/
noncomputable def dimY {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) : ℕ :=
  Module.finrank ℂ (kerShifted k b) - Module.finrank ℂ (nullY k S₀ a b)

/-- `max (0, n_x + n_y + rho(L_x, L_y) - r - rho(N_x, L_y) - rho(L_x, N_y))`, as a truncated
subtraction of natural numbers. -/
noncomputable def excess {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) : ℕ :=
  (dimX k S₀ a b + dimY k S₀ a b + rho k S₀ a b (kerBoth k a) (kerBoth k b)) -
    (((momentMatrix k S₀ a b).rank - (core k a).rank - (core k b).rank) +
      rho k S₀ a b (kerShifted k a) (kerBoth k b) + rho k S₀ a b (kerBoth k a) (kerShifted k b))

/-- For all data with a positive semidefinite moment matrix that is recursive along both axes the
least total rank of the masses of a representing measure is the rank of the moment matrix plus
`max (0, n_x + n_y + rho(L_x, L_y) - rho(N_x, L_y) - rho(L_x, N_y) - r)`, where `N` are the kernels
of `(a_{i+j+1})`, `(b_{i+j+1})`, `L` their intersections with the kernels of `(a_{i+j+2})`,
`(b_{i+j+2})`, and `r` is the rank of the moment matrix minus the ranks of the last two matrices. -/
def Statement : Prop :=
  ∀ (q k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ) (a b : ℕ → Matrix (Fin q) (Fin q) ℂ),
    (momentMatrix k S₀ a b).PosSemidef → RecursiveX k S₀ a b → RecursiveY k S₀ a b →
      IsLeast {N | HasTotalRank k S₀ a b N} ((momentMatrix k S₀ a b).rank + excess k S₀ a b)

end CrossRank
