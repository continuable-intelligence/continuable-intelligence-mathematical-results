import CrossMoments.Statement

/-! # One line: Gram columns with a shift -/

set_option autoImplicit false

namespace CrossMoments

open Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A symmetric operator on a subspace extends to the whole space. -/
theorem exists_symmetric_extension (D : Submodule ℂ E) (T : D →ₗ[ℂ] E)
    (hT : ∀ x y : D, inner ℂ (T x) (y : E) = inner ℂ (x : E) (T y)) :
    ∃ S : E →ₗ[ℂ] E, S.IsSymmetric ∧ ∀ x : D, S x = T x := by
  let P : E →ₗ[ℂ] D := D.orthogonalProjectionOnto.toLinearMap
  let ι : D →ₗ[ℂ] E := D.subtype
  let K : E →ₗ[ℂ] E := T ∘ₗ P
  let Q : E →ₗ[ℂ] E := ι ∘ₗ P
  have hP : ∀ x : D, P (x : E) = x := fun x => D.orthogonalProjectionOnto_mem_subspace_eq_self x
  have hQ : ∀ x y : E, inner ℂ (Q x) y = inner ℂ x (Q y) := fun x y =>
    (Submodule.inner_starProjection_left_eq_right D x y)
  have hKQ : ∀ x y : E, inner ℂ (K x) (Q y) = inner ℂ (Q x) (K y) := fun x y => hT (P x) (P y)
  let S : E →ₗ[ℂ] E := K + K.adjoint - Q ∘ₗ K
  refine ⟨S, ?_, fun x => ?_⟩
  · intro x y
    have h1 : inner ℂ (S x) y = inner ℂ (K x) y + inner ℂ x (K y) - inner ℂ (K x) (Q y) := by
      simp only [S, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, inner_sub_left,
        inner_add_left, LinearMap.adjoint_inner_left, hQ]
    have h2 : inner ℂ x (S y) = inner ℂ x (K y) + inner ℂ (K x) y - inner ℂ (Q x) (K y) := by
      simp only [S, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, inner_sub_right,
        inner_add_right, LinearMap.adjoint_inner_right, hQ]
    rw [h1, h2, hKQ]
    ring
  · have hKx : K (x : E) = T x := by
      change T (P (x : E)) = T x
      rw [hP]
    have hQx : Q (x : E) = x := by
      change ((P (x : E) : D) : E) = x
      rw [hP]
    have hadj : K.adjoint (x : E) = Q (K (x : E)) := by
      refine ext_inner_right ℂ fun y => ?_
      rw [LinearMap.adjoint_inner_left, hQ, hKQ, hQx]
    change K (x : E) + K.adjoint (x : E) - Q (K (x : E)) = T x
    rw [hadj, add_sub_cancel_right, hKx]

/-- **One line.** Gram columns `Y 0, …, Y k` of a block Hankel matrix on which the shift is well
defined have a representing measure with masses of rank at most one, as many as the dimension of the
space. -/
theorem exists_atoms_rank {q k : ℕ} (Y : ℕ → Fin q → E) (H : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hH : ∀ i j, i ≤ k → j ≤ k → ∀ p r, inner ℂ (Y i p) (Y j r) = H (i + j) p r)
    (hR : ∀ c : Fin k → Fin q → ℂ, ∑ i, ∑ p, c i p • Y i.1 p = 0 →
      ∑ i, ∑ p, c i p • Y (i.1 + 1) p = 0) :
    ∃ (t : Fin (Module.finrank ℂ E) → ℝ)
      (A : Fin (Module.finrank ℂ E) → Matrix (Fin q) (Fin q) ℂ),
      (∀ l, (A l).PosSemidef) ∧ (∀ l, (A l).rank ≤ 1) ∧
        ∀ j, j ≤ 2 * k → ∑ l, ((t l : ℂ) ^ j) • A l = H j := by
  classical
  let L : (Fin k → Fin q → ℂ) →ₗ[ℂ] E :=
    { toFun := fun c => ∑ i, ∑ p, c i p • Y i.1 p
      map_add' := fun c d => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun z c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let L' : (Fin k → Fin q → ℂ) →ₗ[ℂ] E :=
    { toFun := fun c => ∑ i, ∑ p, c i p • Y (i.1 + 1) p
      map_add' := fun c d => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun z c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hker : ∀ c, L c = 0 → L' c = 0 := hR
  have hsym : ∀ c d, inner ℂ (L' c) (L d) = inner ℂ (L c) (L' d) := by
    intro c d
    simp only [L, L', LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
    rw [hH _ _ (by omega) (by omega), hH _ _ (by omega) (by omega),
      show j.1 + 1 + i.1 = j.1 + (i.1 + 1) by omega]
  obtain ⟨g, hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 L.surjective_rangeRestrict)
  have hg' : ∀ z : LinearMap.range L, L (g z) = z := fun z =>
    congrArg Subtype.val (LinearMap.congr_fun hg z)
  have hTL : ∀ z : LinearMap.range L, ∀ c, L c = z → L' (g z) = L' c := by
    intro z c hc
    have h1 : L (g z - c) = 0 := by rw [map_sub, hg', hc, sub_self]
    have h2 := hker _ h1
    rwa [map_sub, sub_eq_zero] at h2
  obtain ⟨S, hS, hST⟩ := exists_symmetric_extension (LinearMap.range L) (L' ∘ₗ g) (by
    intro x y
    change inner ℂ (L' (g x)) (y : E) = inner ℂ (x : E) (L' (g y))
    conv_lhs => rw [← hg' y]
    conv_rhs => rw [← hg' x]
    exact hsym _ _)
  have hSL : ∀ c, S (L c) = L' c := by
    intro c
    have h1 := hST ⟨L c, ⟨c, rfl⟩⟩
    change S (L c) = L' (g ⟨L c, _⟩) at h1
    rw [h1]
    exact hTL _ c rfl
  have hSY : ∀ i : ℕ, i < k → ∀ p, S (Y i p) = Y (i + 1) p := by
    intro i hi p
    let c : Fin k → Fin q → ℂ := fun i' p' => if i' = ⟨i, hi⟩ ∧ p' = p then 1 else 0
    have e1 : ∀ Z : ℕ → Fin q → E, ∑ i' : Fin k, ∑ p', c i' p' • Z i'.1 p' = Z i p := by
      intro Z
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · rw [Finset.sum_eq_single p]
        · simp [c]
        · intro b _ hb
          simp [c, hb]
        · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun p' _ => ?_
        simp [c, hb]
      · simp
    have h1 := hSL c
    have h2 : L c = Y i p := e1 Y
    have h3 : L' c = Y (i + 1) p := e1 fun i' p' => Y (i' + 1) p'
    rw [h2, h3] at h1
    exact h1
  have hSpow : ∀ i : ℕ, i ≤ k → ∀ p, (S ^ i) (Y 0 p) = Y i p := by
    intro i
    induction i with
    | zero => intro _ p; simp
    | succ i ih =>
      intro hi p
      rw [pow_succ', Module.End.mul_apply, ih (by omega) p, hSY i (by omega)]
  have hpowsym : ∀ i : ℕ, ∀ x y : E, inner ℂ ((S ^ i) x) y = inner ℂ x ((S ^ i) y) := by
    intro i
    induction i with
    | zero => intro x y; simp
    | succ i ih =>
      intro x y
      rw [pow_succ', Module.End.mul_apply, hS, ih, ← Module.End.mul_apply, ← pow_succ, pow_succ']
  have hmom : ∀ j, j ≤ 2 * k → ∀ p r, inner ℂ (Y 0 p) ((S ^ j) (Y 0 r)) = H j p r := by
    intro j hj p r
    obtain ⟨i, i', hi, hi', rfl⟩ : ∃ i i', i ≤ k ∧ i' ≤ k ∧ j = i + i' :=
      ⟨min j k, j - min j k, by omega, by omega, by omega⟩
    rw [pow_add, Module.End.mul_apply, ← hpowsym, hSpow i hi, hSpow i' hi', hH i i' hi hi']
  let n := Module.finrank ℂ E
  let e := hS.eigenvectorBasis (rfl : Module.finrank ℂ E = n)
  let lam := hS.eigenvalues (rfl : Module.finrank ℂ E = n)
  have he : ∀ (l : Fin n) (j : ℕ), (S ^ j) (e l) = ((lam l : ℂ) ^ j) • e l := by
    intro l j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hS.apply_eigenvectorBasis, smul_smul,
        pow_succ]
      rfl
  let w : Fin n → Fin q → ℂ := fun l p => inner ℂ (Y 0 p) (e l)
  refine ⟨lam, fun l => Matrix.vecMulVec (w l) (star (w l)), fun l =>
    Matrix.posSemidef_vecMulVec_self_star (w l), fun l => Matrix.rank_vecMulVec_le _ _,
    fun j hj => ?_⟩
  ext p r
  rw [← hmom j hj p r, Matrix.sum_apply]
  have h1 : (S ^ j) (Y 0 r) = ∑ l, inner ℂ (e l) (Y 0 r) • ((lam l : ℂ) ^ j) • e l := by
    conv_lhs => rw [← e.sum_repr' (Y 0 r), map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, he]
  rw [h1, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_right, inner_smul_right]
  change (lam l : ℂ) ^ j * vecMulVec (w l) (star (w l)) p r = _
  rw [Matrix.vecMulVec_apply]
  have h2 : star (w l) r = inner ℂ (e l) (Y 0 r) := by
    simp only [w, Pi.star_apply]
    exact inner_conj_symm (e l) (Y 0 r)
  rw [h2]
  ring

theorem exists_atoms {q k : ℕ} (Y : ℕ → Fin q → E) (H : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hH : ∀ i j, i ≤ k → j ≤ k → ∀ p r, inner ℂ (Y i p) (Y j r) = H (i + j) p r)
    (hR : ∀ c : Fin k → Fin q → ℂ, ∑ i, ∑ p, c i p • Y i.1 p = 0 →
      ∑ i, ∑ p, c i p • Y (i.1 + 1) p = 0) :
    ∃ (n : ℕ) (t : Fin n → ℝ) (A : Fin n → Matrix (Fin q) (Fin q) ℂ),
      (∀ l, (A l).PosSemidef) ∧ ∀ j, j ≤ 2 * k → ∑ l, ((t l : ℂ) ^ j) • A l = H j := by
  obtain ⟨t, A, h1, -, h2⟩ := exists_atoms_rank Y H hH hR
  exact ⟨_, t, A, h1, h2⟩

end CrossMoments
