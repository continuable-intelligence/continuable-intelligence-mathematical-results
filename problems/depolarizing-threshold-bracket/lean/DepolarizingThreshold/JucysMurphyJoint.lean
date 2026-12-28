import DepolarizingThreshold.JucysMurphyOrthogonal

/-!
Commuting transposition sums, the internal direct sum of their joint eigenspaces, and the transfer
of positivity to joint eigenvectors.

* `transpositionSum_apply_comp`: a transposition sum `transpositionSum k S` is invariant under the
  simultaneous permutation of positions by a `σ` that fixes `k` and maps `S` onto itself.
* `commute_transpositionSum`: `transpositionSum j T` and `transpositionSum k S` commute when
  `j ≠ k` and every `i ∈ T` satisfies `i ≠ k` and `i ∈ S ↔ j ∈ S`.
* `jucysMurphy_commute`, `youngJucysMurphy_commute`: the Jucys-Murphy elements commute
  pairwise, and so do the Jucys-Murphy elements of a Young subgroup given by a group label `g`.
* `directSum_isInternal_transpositionOp`, `directSum_isInternal_jucysMurphy`: over `ℝ` the
  space `EuclideanSpace ℝ (Fin n → A)` is the internal direct sum of the joint eigenspaces of a
  pairwise commuting family of transposition sums, an instance of
  `LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute`.
* `dotProduct_mulVec_nonneg_iff_joint`: for such a family and a matrix `M` invariant under the
  exchanges of the family, `0 ≤ x ⬝ᵥ M *ᵥ x` holds for every `x` iff it holds for every joint
  eigenvector; `dotProduct_mulVec_nonneg_iff_jucysMurphy` and
  `dotProduct_mulVec_nonneg_iff_youngJucysMurphy` are the Jucys-Murphy cases.
* `dotProduct_mulVec_nonneg_iff_blocks`: the same through one matrix of columns `C γ` per
  eigenvalue function, whose columns are joint eigenvectors spanning the joint eigenspace:
  `M` is nonnegative iff every `(C γ)ᵀ * M * C γ` is.
-/

set_option autoImplicit false

open Matrix

open scoped Function

namespace DepolarizingThreshold

section Commuting

variable {n : ℕ} {A : Type*} [DecidableEq A]

/-- A transposition sum is invariant under the simultaneous permutation of positions by a `σ` that
fixes `k` and maps `S` onto itself. -/
theorem transpositionSum_apply_comp {K : Type*} [AddCommMonoid K] [One K] (k : Fin n)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (hk : σ k = k) (hS : ∀ i, σ i ∈ S ↔ i ∈ S)
    (t s : Fin n → A) :
    (transpositionSum k S : Matrix (Fin n → A) (Fin n → A) K) (t ∘ σ) (s ∘ σ) =
      transpositionSum k S t s := by
  simp only [transpositionSum, Matrix.sum_apply]
  refine Finset.sum_equiv σ (fun i => (hS i).symm) fun i _ => ?_
  simp only [swapMatrix]
  refine if_congr ?_ rfl rfl
  have hsw : Equiv.swap (σ i) k = σ * Equiv.swap i k * σ⁻¹ := by
    rw [← Equiv.swap_apply_apply, hk]
  constructor
  · intro h
    funext q
    have hq := congrFun h (σ⁻¹ q)
    simp only [Function.comp_apply] at hq
    rw [hsw]
    simpa using hq
  · intro h
    funext q
    rw [h, hsw]
    simp

/-- `transpositionSum j T` and `transpositionSum k S` commute when `j ≠ k` and every `i ∈ T`
satisfies `i ≠ k` and `i ∈ S ↔ j ∈ S`. -/
theorem commute_transpositionSum [Fintype A] {K : Type*} [Semiring K] {j k : Fin n}
    {T S : Finset (Fin n)} (hjk : j ≠ k) (hT : ∀ i ∈ T, i ≠ k ∧ (i ∈ S ↔ j ∈ S)) :
    Commute (transpositionSum j T : Matrix (Fin n → A) (Fin n → A) K) (transpositionSum k S) := by
  have key : (transpositionSum j T : Matrix (Fin n → A) (Fin n → A) K) * transpositionSum k S =
      transpositionSum k S * transpositionSum j T :=
    transpositionSum_mul_comm (A := A) (K := K) j T (F := transpositionSum k S) fun i hi t s => by
      have hS : ∀ q, Equiv.swap i j q ∈ S ↔ q ∈ S := by
        intro q
        by_cases hqi : q = i
        · rw [hqi, Equiv.swap_apply_left]
          exact (hT i hi).2.symm
        by_cases hqj : q = j
        · rw [hqj, Equiv.swap_apply_right]
          exact (hT i hi).2
        rw [Equiv.swap_apply_of_ne_of_ne hqi hqj]
      exact transpositionSum_apply_comp k S (Equiv.swap i j)
        (Equiv.swap_apply_of_ne_of_ne (hT i hi).1.symm hjk.symm) hS t s
  exact key

/-- The Jucys-Murphy elements commute pairwise. -/
theorem jucysMurphy_commute [Fintype A] {K : Type*} [Semiring K] (j k : Fin n) :
    Commute (jucysMurphy j : Matrix (Fin n → A) (Fin n → A) K) (jucysMurphy k) := by
  have key : ∀ a b : Fin n, a < b →
      Commute (jucysMurphy a : Matrix (Fin n → A) (Fin n → A) K) (jucysMurphy b) := by
    intro a b hab
    refine commute_transpositionSum hab.ne fun i hi => ?_
    have hia : i < a := (Finset.mem_filter.mp hi).2
    exact ⟨(hia.trans hab).ne, by simp [hia.trans hab, hab]⟩
  rcases lt_trichotomy j k with h | h | h
  · exact key j k h
  · subst h
    exact Commute.refl _
  · exact (key k j h).symm

/-- The Jucys-Murphy element of the position `k` in the Young subgroup with group label `g`: the
transposition sum over the earlier positions of the same group. -/
def youngJucysMurphy {K : Type*} [AddCommMonoid K] [One K] (g : Fin n → ℕ) (k : Fin n) :
    Matrix (Fin n → A) (Fin n → A) K :=
  transpositionSum k (Finset.univ.filter fun i => i < k ∧ g i = g k)

/-- The Jucys-Murphy elements of a Young subgroup commute pairwise. -/
theorem youngJucysMurphy_commute [Fintype A] {K : Type*} [Semiring K] (g : Fin n → ℕ)
    (j k : Fin n) :
    Commute (youngJucysMurphy g j : Matrix (Fin n → A) (Fin n → A) K) (youngJucysMurphy g k) := by
  have key : ∀ a b : Fin n, a < b → Commute
      (youngJucysMurphy g a : Matrix (Fin n → A) (Fin n → A) K) (youngJucysMurphy g b) := by
    intro a b hab
    refine commute_transpositionSum hab.ne fun i hi => ?_
    have hia : i < a ∧ g i = g a := (Finset.mem_filter.mp hi).2
    exact ⟨(hia.1.trans hab).ne, by simp [hia.1.trans hab, hab, hia.2]⟩
  rcases lt_trichotomy j k with h | h | h
  · exact key j k h
  · subst h
    exact Commute.refl _
  · exact (key k j h).symm

/-- Commuting transposition sums act as commuting operators on `EuclideanSpace ℝ (Fin n → A)`. -/
theorem commute_transpositionOp [Fintype A] {j k : Fin n} {T S : Finset (Fin n)}
    (h : Commute (transpositionSum j T : Matrix (Fin n → A) (Fin n → A) ℝ)
      (transpositionSum k S)) :
    Commute (transpositionOp (A := A) j T) (transpositionOp k S) :=
  h.map (Matrix.toLpLinAlgEquiv 2)

/-- Over `ℝ` the space `EuclideanSpace ℝ (Fin n → A)` is the internal direct sum of the joint
eigenspaces of a pairwise commuting family of transposition sums. -/
theorem directSum_isInternal_transpositionOp [Fintype A] {κ : Type*} [DecidableEq (κ → ℝ)]
    (k : κ → Fin n) (S : κ → Finset (Fin n))
    (hC : Pairwise fun a b => Commute
      (transpositionSum (k a) (S a) : Matrix (Fin n → A) (Fin n → A) ℝ)
      (transpositionSum (k b) (S b))) :
    DirectSum.IsInternal (fun γ : κ → ℝ =>
      ⨅ j, Module.End.eigenspace (transpositionOp (A := A) (k j) (S j)) (γ j)) :=
  LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute
    (fun j => transpositionOp_isSymmetric (k j) (S j)) fun _ _ hab =>
      commute_transpositionOp (hC hab)

/-- Over `ℝ` the space `EuclideanSpace ℝ (Fin n → A)` is the internal direct sum of the joint
eigenspaces of the Jucys-Murphy elements. -/
theorem directSum_isInternal_jucysMurphy [Fintype A] :
    DirectSum.IsInternal (fun γ : Fin n → ℝ =>
      ⨅ k, Module.End.eigenspace
        (transpositionOp (A := A) k (Finset.univ.filter (· < k))) (γ k)) :=
  directSum_isInternal_transpositionOp id (fun k => Finset.univ.filter (· < k))
    fun a b _ => jucysMurphy_commute a b

/-- For a pairwise commuting family of transposition sums and a matrix `M` invariant under the
exchanges of the family, `0 ≤ x ⬝ᵥ M *ᵥ x` holds for every `x` iff it holds for every joint
eigenvector of the family. -/
theorem dotProduct_mulVec_nonneg_iff_joint [Fintype A] {κ : Type*} (k : κ → Fin n)
    (S : κ → Finset (Fin n))
    (hC : Pairwise fun a b => Commute
      (transpositionSum (k a) (S a) : Matrix (Fin n → A) (Fin n → A) ℝ)
      (transpositionSum (k b) (S b)))
    {M : Matrix (Fin n → A) (Fin n → A) ℝ}
    (hM : ∀ j, ∀ i ∈ S j, ∀ t s, M (t ∘ Equiv.swap i (k j)) (s ∘ Equiv.swap i (k j)) = M t s) :
    (∀ x : (Fin n → A) → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) ↔
      ∀ (γ : κ → ℝ) (x : (Fin n → A) → ℝ),
        (∀ j, transpositionSum (k j) (S j) *ᵥ x = γ j • x) → 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  classical
  refine ⟨fun h _ x _ => h x, fun h x => ?_⟩
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
    (T := fun j => transpositionOp (A := A) (k j) (S j))
    (fun j => transpositionOp_isSymmetric (k j) (S j))
    (fun _ _ hab => commute_transpositionOp (hC hab))
  have hx := htop.ge (Submodule.mem_top (x := WithLp.toLp 2 x))
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  have heig : ∀ γ j, transpositionSum (k j) (S j) *ᵥ
      WithLp.ofLp (μ γ : EuclideanSpace ℝ (Fin n → A)) =
        γ j • WithLp.ofLp (μ γ : EuclideanSpace ℝ (Fin n → A)) := by
    intro γ j
    have hm := (Submodule.mem_iInf _).mp (μ γ).2 j
    rw [Module.End.mem_eigenspace_iff] at hm
    have hm' := congrArg WithLp.ofLp hm
    simpa [transpositionOp, Matrix.toLpLin_apply] using hm'
  have hxs : x = ∑ γ ∈ s, WithLp.ofLp (μ γ : EuclideanSpace ℝ (Fin n → A)) := by
    have hμ' := congrArg WithLp.ofLp hμ
    rw [WithLp.ofLp_sum, WithLp.ofLp_toLp] at hμ'
    exact hμ'.symm
  rw [hxs, mulVec_sum, dotProduct_sum]
  refine Finset.sum_nonneg fun β hβ => ?_
  rw [sum_dotProduct, Finset.sum_eq_single_of_mem β hβ fun α _ hαβ =>
    dotProduct_mulVec_eq_zero_of_content_ne k S hM (heig α) (heig β) hαβ]
  exact h β _ (heig β)

/-- The transfer of positivity for the Jucys-Murphy elements and a matrix invariant under every
simultaneous permutation of positions. -/
theorem dotProduct_mulVec_nonneg_iff_jucysMurphy [Fintype A]
    {M : Matrix (Fin n → A) (Fin n → A) ℝ}
    (hM : ∀ σ : Equiv.Perm (Fin n), ∀ t s, M (t ∘ σ) (s ∘ σ) = M t s) :
    (∀ x : (Fin n → A) → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) ↔
      ∀ (γ : Fin n → ℝ) (x : (Fin n → A) → ℝ),
        (∀ k, jucysMurphy k *ᵥ x = γ k • x) → 0 ≤ x ⬝ᵥ (M *ᵥ x) :=
  dotProduct_mulVec_nonneg_iff_joint id (fun k => Finset.univ.filter (· < k))
    (fun a b _ => jucysMurphy_commute a b) fun _ _ _ t s => hM _ t s

/-- The transfer of positivity for the Jucys-Murphy elements of a Young subgroup with group label
`g` and a matrix invariant under the exchanges of positions in one group. -/
theorem dotProduct_mulVec_nonneg_iff_youngJucysMurphy [Fintype A] (g : Fin n → ℕ)
    {M : Matrix (Fin n → A) (Fin n → A) ℝ}
    (hM : ∀ i k, g i = g k → ∀ t s, M (t ∘ Equiv.swap i k) (s ∘ Equiv.swap i k) = M t s) :
    (∀ x : (Fin n → A) → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) ↔
      ∀ (γ : Fin n → ℝ) (x : (Fin n → A) → ℝ),
        (∀ k, youngJucysMurphy g k *ᵥ x = γ k • x) → 0 ≤ x ⬝ᵥ (M *ᵥ x) :=
  dotProduct_mulVec_nonneg_iff_joint id (fun k => Finset.univ.filter fun i => i < k ∧ g i = g k)
    (fun a b _ => youngJucysMurphy_commute g a b)
    fun _ i hi t s => hM i _ (Finset.mem_filter.mp hi).2.2 t s

/-- Block form of the transfer: if every joint eigenvector with the eigenvalue function `γ` is
`C γ *ᵥ c` for some `c`, then `M` is nonnegative iff every block `(C γ)ᵀ * M * C γ` is. -/
theorem dotProduct_mulVec_nonneg_iff_blocks [Fintype A] {κ : Type*} (k : κ → Fin n)
    (S : κ → Finset (Fin n))
    (hC : Pairwise fun a b => Commute
      (transpositionSum (k a) (S a) : Matrix (Fin n → A) (Fin n → A) ℝ)
      (transpositionSum (k b) (S b)))
    {M : Matrix (Fin n → A) (Fin n → A) ℝ}
    (hM : ∀ j, ∀ i ∈ S j, ∀ t s, M (t ∘ Equiv.swap i (k j)) (s ∘ Equiv.swap i (k j)) = M t s)
    {ι : (κ → ℝ) → Type*} [∀ γ, Fintype (ι γ)] (C : ∀ γ : κ → ℝ, Matrix (Fin n → A) (ι γ) ℝ)
    (hspan : ∀ γ x, (∀ j, transpositionSum (k j) (S j) *ᵥ x = γ j • x) →
      ∃ c, x = C γ *ᵥ c) :
    (∀ x : (Fin n → A) → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) ↔
      ∀ (γ : κ → ℝ) (c : ι γ → ℝ), 0 ≤ c ⬝ᵥ (((C γ)ᵀ * M * C γ) *ᵥ c) := by
  have hform : ∀ γ (c : ι γ → ℝ),
      c ⬝ᵥ (((C γ)ᵀ * M * C γ) *ᵥ c) = (C γ *ᵥ c) ⬝ᵥ (M *ᵥ (C γ *ᵥ c)) := by
    intro γ c
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c (C γ)ᵀ, vecMul_transpose]
  constructor
  · intro h γ c
    rw [hform]
    exact h _
  · intro h
    refine (dotProduct_mulVec_nonneg_iff_joint k S hC hM).mpr fun γ x hx => ?_
    obtain ⟨c, rfl⟩ := hspan γ x hx
    rw [← hform]
    exact h γ c

end Commuting

end DepolarizingThreshold
