import LaplacianSignedForts.Kalman

set_option autoImplicit false

/-!
# From an eigenvector to a signed fort

The sign vector of an eigenvector of a symmetric matrix whose nonzero off-diagonal entries are
negative and sit exactly on the edges of `G` is a signed fort. The weighted Laplacians are such
matrices.
-/

namespace LaplacianSignedForts

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A symmetric matrix with negative entries on the edges of `G`, zero entries at the other
off-diagonal places and an arbitrary diagonal. -/
def IsOneSign (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  A.IsSymm ∧ ∀ u v, u ≠ v → (G.Adj u v → A u v < 0) ∧ (¬ G.Adj u v → A u v = 0)

omit [DecidableEq V] in
/-- The signs of an eigenvector of a one-sign matrix form a signed fort. -/
theorem isSignedFort_of_eigenvector {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : IsOneSign G A)
    {μ : ℝ} {x : V → ℝ} (hx : A *ᵥ x = μ • x) (hx0 : x ≠ 0) :
    IsSignedFort G (fun v => SignType.sign (x v)) := by
  refine ⟨fun h => hx0 (funext fun v => by simpa using congrFun h v), fun v hv => ?_⟩
  have hv0 : x v = 0 := by simpa using hv
  have hrow : ∑ u, A v u * x u = 0 := by
    have := congrFun hx v
    simpa [mulVec, dotProduct, hv0] using this
  -- a nonzero term of the row belongs to a neighbour
  have hadj : ∀ u, A v u * x u ≠ 0 → G.Adj v u ∧ A v u < 0 := fun u hu => by
    have huv : v ≠ u := fun h => hu (by rw [← h, hv0, mul_zero])
    have hG : G.Adj v u := by
      by_contra hn
      exact hu (by rw [(hA.2 v u huv).2 hn, zero_mul])
    exact ⟨hG, (hA.2 v u huv).1 hG⟩
  by_cases hall : ∀ u, G.Adj v u → x u = 0
  · exact Or.inl fun u hu => by simp [hall u hu]
  push Not at hall
  obtain ⟨u, hu, hxu⟩ := hall
  have hAu : A v u < 0 := (hA.2 v u hu.ne).1 hu
  have hne : ∃ i ∈ Finset.univ, A v i * x i ≠ 0 :=
    ⟨u, Finset.mem_univ u, mul_ne_zero hAu.ne hxu⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hrow hne
  have hneg : ∃ b, A v b * x b < 0 := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_pos' (fun i _ => hcon i) ⟨a, Finset.mem_univ a, ha⟩
    rw [hrow] at this
    exact lt_irrefl _ this
  obtain ⟨b, hb⟩ := hneg
  obtain ⟨hGa, hAa⟩ := hadj a ha.ne'
  obtain ⟨hGb, hAb⟩ := hadj b hb.ne
  refine Or.inr ⟨⟨b, hGb, sign_eq_one_iff.2 ?_⟩, ⟨a, hGa, sign_eq_neg_one_iff.2 ?_⟩⟩
  · exact pos_of_mul_neg_right hb hAb.le
  · exact neg_of_mul_pos_right ha hAa.le

theorem weightedLaplacian_isSymm (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    (weightedLaplacian G w).IsSymm := by
  classical
  rw [Matrix.IsSymm, weightedLaplacian, transpose_sub, diagonal_transpose]
  congr 1
  ext u v
  exact if_congr (G.adj_comm v u) (by rw [Sym2.eq_swap]) rfl

/-- The weighted Laplacian with positive weights is a one-sign matrix. -/
theorem weightedLaplacian_isOneSign {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) : IsOneSign G (weightedLaplacian G w) := by
  refine ⟨weightedLaplacian_isSymm G w, fun u v huv => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := hw s(u, v) h
    simp [weightedLaplacian, huv, h, this]
  · simp [weightedLaplacian, huv, h]

/-- The weighted Laplacian as a sum over the neighbours. -/
theorem weightedLaplacian_mulVec (G : SimpleGraph V) (w : Sym2 V → ℝ) (x : V → ℝ) (v : V)
    [DecidableRel G.Adj] :
    (weightedLaplacian G w *ᵥ x) v = ∑ u, if G.Adj v u then w s(v, u) * (x v - x u) else 0 := by
  classical
  rw [weightedLaplacian, sub_mulVec, Pi.sub_apply, mulVec_diagonal, Finset.sum_mul]
  simp only [mulVec, dotProduct, of_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj v u <;> simp [h, mul_sub]

/-- The columns of the input matrix read off the leader coordinates. -/
theorem leaderInput_transpose_mulVec_eq_zero {S : Finset V} {x : V → ℝ} :
    (leaderInput S)ᵀ *ᵥ x = 0 ↔ ∀ s ∈ S, x s = 0 := by
  constructor
  · intro h s hs
    simpa [leaderInput, mulVec, dotProduct] using congrFun h ⟨s, hs⟩
  · intro h
    ext ⟨s, hs⟩
    simpa [leaderInput, mulVec, dotProduct] using h s hs

/-- Leaders that meet every signed fort control every one-sign matrix. -/
theorem controllable_of_forall_signedFort {G : SimpleGraph V} {S : Finset V}
    (hS : ∀ σ : V → SignType, IsSignedFort G σ → ∃ s ∈ S, σ s ≠ 0)
    {A : Matrix V V ℝ} (hA : IsOneSign G A) : Controllable A (leaderInput S) := by
  rw [controllable_iff hA.1]
  intro μ x hx hB
  by_contra hx0
  obtain ⟨s, hs, hne⟩ := hS _ (isSignedFort_of_eigenvector hA hx hx0)
  exact hne (by rw [leaderInput_transpose_mulVec_eq_zero.1 hB s hs, sign_zero])

end LaplacianSignedForts
