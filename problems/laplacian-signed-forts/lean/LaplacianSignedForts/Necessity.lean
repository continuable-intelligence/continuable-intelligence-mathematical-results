import LaplacianSignedForts.AntiMaximum
import LaplacianSignedForts.Sufficiency

set_option autoImplicit false

/-!
# From a signed fort to weights and an eigenvector

Let `σ` be a signed fort. An edge between the supports of the two signs carries the flow `1`; at a
zero vertex `z` the `p` positive neighbours receive the flow `1 / p` each and the `q` negative
neighbours the flow `1 / q` each, so the two flows balance. Edges between vertices of the same sign
have weight one. The absolute values `y` of the eigenvector solve `E + L y = μ y`, where `E v` is
the total flow at `v` along the edges that leave the sign component of `v` and `L` is the Laplacian
of the graph of the edges with equal signs. The anti-maximum principle gives `y > 0` when every
sign component has such an edge; otherwise a sign component is a connected component of `G` and its
indicator is an eigenvector with eigenvalue zero.
-/

namespace LaplacianSignedForts

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph of the edges of `G` between vertices of the same nonzero sign. -/
def sameSign (G : SimpleGraph V) (σ : V → SignType) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ σ u = σ v ∧ σ u ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem sign_eq_of_reachable {G : SimpleGraph V} {σ : V → SignType} {u v : V}
    (h : (sameSign G σ).Reachable u v) : σ u = σ v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact hadj.2.1.trans ih

section Construction

open Classical in
/-- The number of neighbours of `z` of sign `s`. -/
noncomputable def signCount (G : SimpleGraph V) (σ : V → SignType) (s : SignType) (z : V) : ℝ :=
  ∑ u, if G.Adj z u ∧ σ u = s then 1 else 0

omit [DecidableEq V] in
theorem signCount_pos {G : SimpleGraph V} {σ : V → SignType} {s : SignType} {z u : V}
    (h : G.Adj z u) (hu : σ u = s) : 0 < signCount G σ s z := by
  classical
  refine Finset.sum_pos' (fun i _ => ?_) ⟨u, Finset.mem_univ u, ?_⟩
  · split_ifs <;> norm_num
  · simp [h, hu]

/-- The flow through the edge from `v` to `u`, for `v` of nonzero sign: it vanishes along edges with
equal signs. -/
noncomputable def channel (G : SimpleGraph V) (σ : V → SignType) (v u : V) : ℝ :=
  if σ v = 0 then 0 else if σ u = 0 then 1 / signCount G σ (σ v) u
    else if σ u = σ v then 0 else 1

omit [DecidableEq V] in
theorem channel_pos {G : SimpleGraph V} {σ : V → SignType} {v u : V} (h : G.Adj v u)
    (hv : σ v ≠ 0) (hu : σ u ≠ σ v) : 0 < channel G σ v u := by
  rw [channel, if_neg hv, if_neg hu]
  split_ifs
  · exact one_div_pos.2 (signCount_pos h.symm rfl)
  · exact one_pos

omit [DecidableEq V] in
theorem channel_nonneg (G : SimpleGraph V) (σ : V → SignType) (v u : V) :
    0 ≤ channel G σ v u := by
  classical
  rw [channel]
  split_ifs
  · exact le_rfl
  · exact one_div_nonneg.2 (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)
  · exact le_rfl
  · exact zero_le_one

open Classical in
/-- The total flow at `v` along the edges that leave its sign component. -/
noncomputable def outflow (G : SimpleGraph V) (σ : V → SignType) (v : V) : ℝ :=
  ∑ u, if G.Adj v u then channel G σ v u else 0

/-- The weight of the pair `u`, `v`: the flow divided by the difference of the potentials. -/
noncomputable def pairWeight (G : SimpleGraph V) (σ : V → SignType) (y : V → ℝ) (u v : V) : ℝ :=
  if σ u = σ v then 1
  else if σ u = 0 then channel G σ v u / y v
  else if σ v = 0 then channel G σ u v / y u
  else 1 / (y u + y v)

omit [DecidableEq V] in
theorem pairWeight_comm (G : SimpleGraph V) (σ : V → SignType) (y : V → ℝ) (u v : V) :
    pairWeight G σ y u v = pairWeight G σ y v u := by
  by_cases h : σ u = σ v
  · rw [pairWeight, pairWeight, if_pos h, if_pos h.symm]
  · rw [pairWeight, pairWeight, if_neg h, if_neg (Ne.symm h), add_comm]
    by_cases hu : σ u = 0
    · have hv : σ v ≠ 0 := fun hv => h (hu.trans hv.symm)
      rw [if_pos hu, if_neg hv, if_pos hu]
    · by_cases hv : σ v = 0
      · rw [if_neg hu, if_pos hv, if_pos hv]
      · rw [if_neg hu, if_neg hv, if_neg hv, if_neg hu]

/-- The weights of the construction. -/
noncomputable def fortWeight (G : SimpleGraph V) (σ : V → SignType) (y : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨pairWeight G σ y, pairWeight_comm G σ y⟩

omit [DecidableEq V] in
theorem fortWeight_pos {G : SimpleGraph V} {σ : V → SignType} {y : V → ℝ}
    (hy : ∀ v, σ v ≠ 0 → 0 < y v) : ∀ e ∈ G.edgeSet, 0 < fortWeight G σ y e := by
  refine Sym2.ind fun u v h => ?_
  have hadj : G.Adj u v := h
  change 0 < pairWeight G σ y u v
  rw [pairWeight]
  split_ifs with h1 h2 h3
  · exact one_pos
  · have hv : σ v ≠ 0 := fun hv => h1 (h2.trans hv.symm)
    exact div_pos (channel_pos hadj.symm hv h1) (hy v hv)
  · exact div_pos (channel_pos hadj h2 (Ne.symm h1)) (hy u h2)
  · exact one_div_pos.2 (add_pos (hy u h2) (hy v h3))

omit [Fintype V] [DecidableEq V] in
theorem sign_cases {s : SignType} (h : s ≠ 0) : s = 1 ∨ s = -1 := by
  rcases SignType.trichotomy s with h1 | h1 | h1
  · exact Or.inr h1
  · exact absurd h1 h
  · exact Or.inl h1

omit [DecidableEq V] in
/-- The flow of the weights and the potential `σ y` out of a vertex of nonzero sign. -/
theorem pairWeight_mul_of_ne_zero {G : SimpleGraph V} {σ : V → SignType} {y : V → ℝ}
    (hy : ∀ v, σ v ≠ 0 → 0 < y v) {v u : V} (hv : σ v ≠ 0) :
    pairWeight G σ y v u * ((σ v : ℝ) * y v - (σ u : ℝ) * y u) =
      (σ v : ℝ) * (channel G σ v u + if σ v = σ u then y v - y u else 0) := by
  have hyv := hy v hv
  by_cases h : σ v = σ u
  · have hu : σ u ≠ 0 := h ▸ hv
    have hch : channel G σ v u = 0 := by rw [channel, if_neg hv, if_neg hu, if_pos h.symm]
    rw [pairWeight, if_pos h, hch, if_pos h, ← h]
    ring
  rw [pairWeight, if_neg h, if_neg hv, if_neg h, add_zero]
  by_cases hu : σ u = 0
  · rw [if_pos hu, hu, SignType.coe_zero, zero_mul, sub_zero]
    field_simp
  · have hyu := hy u hu
    have hyvu : y v + y u ≠ 0 := (add_pos hyv hyu).ne'
    rw [if_neg hu, channel, if_neg hv, if_neg hu, if_neg (Ne.symm h), mul_one]
    have hneg : (σ u : ℝ) = -(σ v : ℝ) := by
      rcases sign_cases hv with h1 | h1 <;> rcases sign_cases hu with h2 | h2
      · exact absurd (h1.trans h2.symm) h
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (h1.trans h2.symm) h
    rw [hneg]
    field_simp
    ring

omit [DecidableEq V] in
/-- The flow of the weights and the potential `σ y` into a vertex of sign zero. -/
theorem pairWeight_mul_of_eq_zero {G : SimpleGraph V} {σ : V → SignType} {y : V → ℝ}
    (hy : ∀ v, σ v ≠ 0 → 0 < y v) {z u : V} (hz : σ z = 0) :
    pairWeight G σ y z u * ((σ z : ℝ) * y z - (σ u : ℝ) * y u) =
      (if σ u = -1 then 1 / signCount G σ (-1) z else 0) -
        if σ u = 1 then 1 / signCount G σ 1 z else 0 := by
  by_cases hu : σ u = 0
  · simp [hz, hu]
  have hyu := hy u hu
  have h : σ z ≠ σ u := fun h => hu (h.symm.trans hz)
  rw [pairWeight, if_neg h, if_pos hz, channel, if_neg hu, if_pos hz, hz, SignType.coe_zero,
    zero_mul, zero_sub]
  have hflow : 1 / signCount G σ (σ u) z / y u * -((σ u : ℝ) * y u) =
      -((σ u : ℝ) * (1 / signCount G σ (σ u) z)) := by
    field_simp
  rw [hflow]
  rcases sign_cases hu with h1 | h1
  · simp [h1]
  · simp [h1]

/-- The vector `σ y` is an eigenvector of the Laplacian of the constructed weights. -/
theorem fortWeight_mulVec {G : SimpleGraph V} {σ : V → SignType} (hσ : IsSignedFort G σ)
    [DecidableRel (sameSign G σ).Adj] {y : V → ℝ} (hy : ∀ v, σ v ≠ 0 → 0 < y v) {μ : ℝ}
    (heq : ∀ v, outflow G σ v + ((sameSign G σ).lapMatrix ℝ *ᵥ y) v = μ * y v) :
    weightedLaplacian G (fortWeight G σ y) *ᵥ (fun v => (σ v : ℝ) * y v) =
      μ • fun v => (σ v : ℝ) * y v := by
  classical
  ext v
  rw [weightedLaplacian_mulVec, Pi.smul_apply, smul_eq_mul]
  change (∑ u, if G.Adj v u then
    pairWeight G σ y v u * ((σ v : ℝ) * y v - (σ u : ℝ) * y u) else 0) = _
  by_cases hv : σ v = 0
  · simp only [pairWeight_mul_of_eq_zero hy hv]
    rw [hv, SignType.coe_zero, zero_mul, mul_zero]
    rcases hσ.2 v hv with h0 | ⟨⟨a, ha, ha1⟩, b, hb, hb1⟩
    · refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : G.Adj v u
      · simp [h0 u hu]
      · simp [hu]
    · have hterm : ∀ u, (if G.Adj v u then (if σ u = -1 then 1 / signCount G σ (-1) v else 0) -
          (if σ u = 1 then 1 / signCount G σ 1 v else 0) else 0) =
          1 / signCount G σ (-1) v * (if G.Adj v u ∧ σ u = -1 then 1 else 0) -
            1 / signCount G σ 1 v * (if G.Adj v u ∧ σ u = 1 then 1 else 0) := fun u => by
        by_cases hu : G.Adj v u <;> simp [hu]
      rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      change 1 / signCount G σ (-1) v * signCount G σ (-1) v -
        1 / signCount G σ 1 v * signCount G σ 1 v = 0
      rw [one_div_mul_cancel (signCount_pos hb hb1).ne',
        one_div_mul_cancel (signCount_pos ha ha1).ne', sub_self]
  · have hL : ((sameSign G σ).lapMatrix ℝ *ᵥ y) v =
        ∑ u, if G.Adj v u then (if σ v = σ u then y v - y u else 0) else 0 := by
      rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.degree_eq_sum_if_adj, Finset.sum_mul,
        SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : (sameSign G σ).Adj v u ↔ G.Adj v u ∧ σ v = σ u :=
        ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hv⟩⟩
      by_cases h1 : G.Adj v u <;> by_cases h2 : σ v = σ u <;> simp [hiff, h1, h2]
    have hsum : ∀ u, (if G.Adj v u then
        pairWeight G σ y v u * ((σ v : ℝ) * y v - (σ u : ℝ) * y u) else 0) =
        (σ v : ℝ) * ((if G.Adj v u then channel G σ v u else 0) +
          if G.Adj v u then (if σ v = σ u then y v - y u else 0) else 0) := fun u => by
      by_cases hu : G.Adj v u
      · simp only [if_pos hu]
        exact pairWeight_mul_of_ne_zero hy hv
      · simp [hu]
    rw [Finset.sum_congr rfl fun u _ => hsum u, ← Finset.mul_sum, Finset.sum_add_distrib, ← hL]
    change (σ v : ℝ) * (outflow G σ v + _) = _
    rw [heq v]
    ring

end Construction

/-- **The converse.** A signed fort is realized by positive weights: some weighted Laplacian has an
eigenvector that vanishes at every zero of the fort. -/
theorem exists_weights_of_isSignedFort {G : SimpleGraph V} {σ : V → SignType}
    (hσ : IsSignedFort G σ) :
    ∃ w : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < w e) ∧ ∃ (μ : ℝ) (x : V → ℝ), x ≠ 0 ∧
      weightedLaplacian G w *ᵥ x = μ • x ∧ ∀ v, σ v = 0 → x v = 0 := by
  classical
  by_cases hcase : ∀ v, σ v ≠ 0 → ∃ u, (sameSign G σ).Reachable v u ∧ 0 < outflow G σ u
  · have hE : 0 ≤ outflow G σ := fun v => Finset.sum_nonneg fun u _ => by
      split_ifs
      · exact channel_nonneg G σ v u
      · exact le_rfl
    obtain ⟨μ, -, y, heq, hpos⟩ := exists_positive_solution (sameSign G σ) hE
    have hy : ∀ v, σ v ≠ 0 → 0 < y v := fun v hv => hpos v (hcase v hv)
    refine ⟨fortWeight G σ y, fortWeight_pos hy, μ, _, fun h0 => hσ.1 (funext fun v => ?_),
      fortWeight_mulVec hσ hy heq, fun v hv => by simp [hv]⟩
    by_contra hv
    have h1 : (σ v : ℝ) * y v = 0 := congrFun h0 v
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases sign_cases hv with h3 | h3 <;> simp [h3] at h2
    · exact (hy v hv).ne' h2
  · push Not at hcase
    obtain ⟨v₀, hv₀, hout⟩ := hcase
    -- no edge leaves the sign component of `v₀`
    have hclosed : ∀ a b, (sameSign G σ).Reachable v₀ a → G.Adj a b →
        (sameSign G σ).Reachable v₀ b := fun a b ha hab => by
      have hσa : σ a ≠ 0 := sign_eq_of_reachable ha ▸ hv₀
      by_cases hsame : σ a = σ b
      · exact ha.trans (SimpleGraph.Adj.reachable ⟨hab, hsame, hσa⟩)
      · refine absurd (hout a ha) (not_le.2 ?_)
        refine Finset.sum_pos' (fun u _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩
        · split_ifs
          · exact channel_nonneg G σ a u
          · exact le_rfl
        · rw [if_pos hab]
          exact channel_pos hab hσa (Ne.symm hsame)
    refine ⟨fun _ => 1, fun _ _ => one_pos, 0,
      fun v => if (sameSign G σ).Reachable v₀ v then 1 else 0, fun h0 => ?_, ?_, fun v hv => ?_⟩
    · have := congrFun h0 v₀
      simp at this
    · ext v
      rw [weightedLaplacian_mulVec, zero_smul, Pi.zero_apply]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases huv : G.Adj v u
      · have hiff : (sameSign G σ).Reachable v₀ v ↔ (sameSign G σ).Reachable v₀ u :=
          ⟨fun h => hclosed v u h huv, fun h => hclosed u v h huv.symm⟩
        simp [huv, hiff]
      · simp [huv]
    · exact if_neg fun h => hv₀ ((sign_eq_of_reachable h).trans hv)

/-- **The criterion.** The leaders in `S` control the weighted Laplacian for all positive weights
if and only if no signed fort vanishes on `S`. -/
theorem main : Statement := by
  intro V _ _ G S
  constructor
  · intro h σ hσ
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw, μ, x, hx0, hx, hzero⟩ := exists_weights_of_isSignedFort hσ
    exact hx0 ((controllable_iff (weightedLaplacian_isSymm G w) _).1 (h w hw) μ x hx
      (leaderInput_transpose_mulVec_eq_zero.2 fun s hs => hzero s (hcon s hs)))
  · intro h w hw
    exact controllable_of_forall_signedFort h (weightedLaplacian_isOneSign hw)

end LaplacianSignedForts
