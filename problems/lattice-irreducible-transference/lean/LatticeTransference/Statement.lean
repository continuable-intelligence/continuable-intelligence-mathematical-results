import Mathlib

set_option autoImplicit false

/-!
# Transference for lattices with a large group of isometries

`E` is a Euclidean space of dimension `N` and `L` a full lattice of `E`. The dual lattice `L*`
consists of the vectors whose inner products with the vectors of `L` are integers, `λ_i(L)` is the
`i`-th successive minimum and `γ_N` is the Hermite constant.

* If some group of linear isometries acts irreducibly on `L` (no invariant subgroup of `L` other
  than `0` has smaller rank), all successive minima of `L` coincide, those of `L*` coincide, and
  `λ_1(L) λ_N(L*) ≤ γ_N`.
* The ideals of `ℤ[x]/(x^n + 1)`, `n = 2 ^ k`, in the coefficient embedding are an example.
* If every invariant subgroup has rank `0`, `n` or `2n = N` and `L*` is isometric to `L / q`, then
  `λ_1(L) λ_N(L*) ≤ γ_N` again.
* The NTRU lattices over `ℤ[x]/(x^n + 1)`, `n = 2 ^ k`, are an example.
-/

namespace LatticeTransference

open Module Submodule Polynomial
open scoped RealInnerProductSpace

universe u

section Lattices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `i`-th successive minimum (`i ≥ 1`) of `L`: the infimum of the radii `r` such that the
vectors of `L` of norm at most `r` span a space of dimension at least `i`. -/
noncomputable def successiveMinimum (L : Submodule ℤ E) (i : ℕ) : ℝ :=
  sInf {r : ℝ | i ≤ finrank ℝ (span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ r})}

/-- The dual lattice: the vectors whose inner product with every vector of `L` is an integer. -/
def dualLattice (L : Submodule ℤ E) : Submodule ℤ E where
  carrier := {x | ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫ = m}
  add_mem' {a b} ha hb y hy := by
    obtain ⟨m, hm⟩ := ha y hy
    obtain ⟨m', hm'⟩ := hb y hy
    exact ⟨m + m', by rw [inner_add_left, hm, hm', Int.cast_add]⟩
  zero_mem' y _ := ⟨0, by simp⟩
  smul_mem' c a ha y hy := by
    obtain ⟨m, hm⟩ := ha y hy
    exact ⟨c * m, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hm, Int.cast_mul]⟩

/-- Every isometry of the group `G` maps `L` into itself. -/
def Preserves (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (L : Submodule ℤ E) : Prop :=
  ∀ g ∈ G, ∀ x ∈ L, g x ∈ L

/-- `G` acts irreducibly on `L`: it preserves `L`, and every nonzero subgroup of `L` preserved by
`G` has the rank of `L`. Equivalently, the `ℚ`-linear representation of `G` on the rational span of
`L` is irreducible. -/
def ActsIrreducibly (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (L : Submodule ℤ E) : Prop :=
  Preserves G L ∧ ∀ M ≤ L, Preserves G M → M ≠ ⊥ → finrank ℤ M = finrank ℤ L

end Lattices

/-- The values of `λ_1(L)² / covol(L)^(2/N)` on the full lattices `L` of the Euclidean space of
dimension `N`. -/
def hermiteInvariants (N : ℕ) : Set ℝ :=
  {c | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin N))) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), c = successiveMinimum L 1 ^ 2 / ZLattice.covolume L ^ (2 / N : ℝ)}

/-- The Hermite constant of dimension `N` (the version for squared norms). -/
noncomputable def hermiteConstant (N : ℕ) : ℝ := sSup (hermiteInvariants N)

section Cyclotomic

/-- The polynomial `x^n + 1` with `n = 2 ^ k`. -/
noncomputable def twoPowPoly (k : ℕ) : ℤ[X] := X ^ 2 ^ k + 1

theorem twoPowPoly_monic (k : ℕ) : (twoPowPoly k).Monic :=
  monic_X_pow_add_C (R := ℤ) 1 (pow_ne_zero k two_ne_zero)

/-- The ring `ℤ[x]/(x^n + 1)` with `n = 2 ^ k`. -/
abbrev TwoPowRing (k : ℕ) : Type := AdjoinRoot (twoPowPoly k)

/-- The coefficient embedding: the class of `a_0 + a_1 x + ⋯ + a_{n-1} x^{n-1}` goes to
`(a_0, …, a_{n-1})`. -/
noncomputable def coeffEmbedding (k : ℕ) :
    TwoPowRing k →ₗ[ℤ] EuclideanSpace ℝ (Fin (2 ^ k)) where
  toFun f := WithLp.toLp 2 fun i => ((AdjoinRoot.modByMonicHom (twoPowPoly_monic k) f).coeff i : ℝ)
  map_add' f g := by ext i; simp
  map_smul' c f := by
    ext i
    simpa [-zsmul_eq_mul] using (zsmul_eq_mul _ c).symm

/-- The lattice of an ideal in the coefficient embedding. -/
noncomputable def idealLattice {k : ℕ} (I : Ideal (TwoPowRing k)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (2 ^ k))) :=
  (I.restrictScalars ℤ).map (coeffEmbedding k)

/-- The coefficient embedding of pairs: the coefficients of `f` followed by those of `g`. -/
noncomputable def pairEmbedding (k : ℕ) :
    TwoPowRing k × TwoPowRing k →ₗ[ℤ] EuclideanSpace ℝ (Fin (2 ^ k) ⊕ Fin (2 ^ k)) where
  toFun p := WithLp.toLp 2 (Sum.elim (coeffEmbedding k p.1) (coeffEmbedding k p.2))
  map_add' p p' := by ext (i | i) <;> simp
  map_smul' c p := by ext (i | i) <;> simp [-zsmul_eq_mul]

/-- The pairs `(f, g)` with `g ≡ h f` modulo `q`. -/
def ntruModule {k : ℕ} (q : ℕ) (h : TwoPowRing k) :
    Submodule (TwoPowRing k) (TwoPowRing k × TwoPowRing k) where
  carrier := {p | (q : TwoPowRing k) ∣ p.2 - h * p.1}
  add_mem' {a b} ha hb := by
    have := dvd_add ha hb
    rwa [show a.2 - h * a.1 + (b.2 - h * b.1) = (a + b).2 - h * (a + b).1 by
      simp only [Prod.fst_add, Prod.snd_add]; ring] at this
  zero_mem' := by simp
  smul_mem' c a ha := by
    have := Dvd.dvd.mul_left ha c
    rwa [show c * (a.2 - h * a.1) = (c • a).2 - h * (c • a).1 by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring] at this

/-- The NTRU lattice of the modulus `q` and the public key `h`. -/
noncomputable def ntruLattice {k : ℕ} (q : ℕ) (h : TwoPowRing k) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (2 ^ k) ⊕ Fin (2 ^ k))) :=
  ((ntruModule q h).restrictScalars ℤ).map (pairEmbedding k)

end Cyclotomic

/-- The Hermite constant of dimension `N ≥ 1` is the least upper bound of its defining values, and
it is at most `4 vol(B)^(-2/N) = (4 / π) Γ(N / 2 + 1)^(2 / N)`, `B` the unit ball. -/
def HermiteStatement : Prop :=
  ∀ N : ℕ, 1 ≤ N → IsLUB (hermiteInvariants N) (hermiteConstant N) ∧
    hermiteConstant N ≤ 4 / Real.pi * Real.Gamma (N / 2 + 1) ^ (2 / N : ℝ)

/-- Let a group of linear isometries act irreducibly on the full lattice `L` of a Euclidean space
of dimension `N ≥ 1`. Then the successive minima of `L` coincide, those of the dual lattice
coincide, and `λ_1(L) λ_N(L*) ≤ γ_N`. -/
def Statement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (G : Subgroup (E ≃ₗᵢ[ℝ] E)), ActsIrreducibly G L →
    successiveMinimum L 1 = successiveMinimum L (finrank ℝ E) ∧
    successiveMinimum (dualLattice L) 1 = successiveMinimum (dualLattice L) (finrank ℝ E) ∧
    successiveMinimum L 1 * successiveMinimum (dualLattice L) (finrank ℝ E) ≤
      hermiteConstant (finrank ℝ E)

/-- The lattice of a nonzero ideal of `ℤ[x]/(x^n + 1)`, `n = 2 ^ k`, has equal successive minima,
its dual lattice has equal successive minima, and `λ_1(I) λ_n(I*) ≤ γ_n`. -/
def IdealStatement : Prop :=
  ∀ (k : ℕ) (I : Ideal (TwoPowRing k)), I ≠ ⊥ →
    successiveMinimum (idealLattice I) 1 = successiveMinimum (idealLattice I) (2 ^ k) ∧
    successiveMinimum (dualLattice (idealLattice I)) 1 =
      successiveMinimum (dualLattice (idealLattice I)) (2 ^ k) ∧
    successiveMinimum (idealLattice I) 1 *
      successiveMinimum (dualLattice (idealLattice I)) (2 ^ k) ≤ hermiteConstant (2 ^ k)

/-- Let a group of linear isometries preserve a full lattice `L` of a Euclidean space of dimension
`2n`, and let every subgroup of `L` it preserves have rank `0`, `n` or `2n`. If the dual lattice is
the image of `L` under a linear isometry followed by division by `q > 0`, then
`λ_1(L) λ_{2n}(L*) ≤ γ_{2n}`. -/
def TwoBlockStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (n : ℕ) (φ : E ≃ₗᵢ[ℝ] E) (q : ℝ),
    finrank ℝ E = 2 * n → Preserves G L →
    (∀ M ≤ L, Preserves G M → finrank ℤ M = 0 ∨ finrank ℤ M = n ∨ finrank ℤ M = 2 * n) →
    0 < q → (∀ x : E, x ∈ dualLattice L ↔ ∃ y ∈ L, x = q⁻¹ • φ y) →
    successiveMinimum L 1 * successiveMinimum (dualLattice L) (2 * n) ≤ hermiteConstant (2 * n)

/-- The NTRU lattice `M` of the modulus `q ≥ 1` and the public key `h` over `ℤ[x]/(x^n + 1)`,
`n = 2 ^ k`, satisfies `λ_1(M) = ⋯ = λ_n(M)`, `λ_{n+1}(M) = ⋯ = λ_{2n}(M)` and
`λ_1(M) λ_{2n}(M*) ≤ γ_{2n}`. -/
def NTRUStatement : Prop :=
  ∀ (k q : ℕ) (h : TwoPowRing k), 1 ≤ q →
    successiveMinimum (ntruLattice q h) 1 = successiveMinimum (ntruLattice q h) (2 ^ k) ∧
    successiveMinimum (ntruLattice q h) (2 ^ k + 1) =
      successiveMinimum (ntruLattice q h) (2 * 2 ^ k) ∧
    successiveMinimum (ntruLattice q h) 1 *
      successiveMinimum (dualLattice (ntruLattice q h)) (2 * 2 ^ k) ≤
      hermiteConstant (2 * 2 ^ k)

end LatticeTransference
