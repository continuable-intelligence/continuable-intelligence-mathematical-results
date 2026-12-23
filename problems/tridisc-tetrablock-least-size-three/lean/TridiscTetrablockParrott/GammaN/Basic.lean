import TridiscTetrablockParrott.GammaN.RowVar
import TridiscTetrablockParrott.Statement

/-!
# The closed symmetrized polydisc `Γ_n` and its variance row

`π_n(z) = (e₁(z), …, e_n(z))` (`symmetrizeN`; the coordinates `s₁, …, s_n` are numbered
`0, …, n − 1`), `G_n = π_n(𝔻ⁿ)` and `Γ_n = π_n(𝔻̄ⁿ)`. The weighted circle action
`ζ · s = (ζ^{j+1} s_j)_j` keeps `Γ_n` for `|ζ| ≤ 1` (`wactN_mem`), since `ζ · π_n(z) = π_n(ζ z)`.
With `n = m + 2`: `s₁ = ∑ zᵢ` and `2 s₂ = (∑ zᵢ)² − ∑ zᵢ²` (Newton's identity), so the points
`π_n(1, …, 1)` and `π_n(−1, 1, …, 1)` have `(s₁, 2 s₂) = (n, n² − n)` and
`(n − 2, (n − 2)² − n)`. The polynomial `V(s) = ((n − 1)/n) s₁² − 2 s₂` (`varN`) is the complex
variance `∑ (zᵢ − s₁/n)²` at `s = π_n(z)`, so for odd `n` the variance row (`rowv_odd`) reads
`|V(s)|² ≤ (n² − 1)(1 − |s₁/n|²)` on `Γ_n` (`rowgN`). `Γ_n` is compact, the closure of `G_n`,
and a closed boundary of `G_n`, so the distinguished boundary of `G_n` lies in `Γ_n`.
-/

set_option autoImplicit false

open MvPolynomial Set

namespace TridiscTetrablockParrott.GammaN

/-- The symmetrization map `π_n(z) = (e₁(z), …, e_n(z))`, coordinate `j` being `e_{j+1}`. -/
noncomputable def symmetrizeN (n : ℕ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j => eval z (esymm (Fin n) ℂ (j.val + 1))

/-- The open symmetrized polydisc `G_n = π_n(𝔻ⁿ)`. -/
noncomputable def symmetrizedPolydisc (n : ℕ) : Set (Fin n → ℂ) :=
  symmetrizeN n '' {z | ∀ i, ‖z i‖ < 1}

/-- The closed symmetrized polydisc `Γ_n = π_n(𝔻̄ⁿ)`. -/
noncomputable def closedSymmetrizedPolydisc (n : ℕ) : Set (Fin n → ℂ) :=
  symmetrizeN n '' {z | ∀ i, ‖z i‖ ≤ 1}

/-- The weighted circle action `ζ · s = (ζ^{j+1} s_j)_j`. -/
def wactN {n : ℕ} (ζ : ℂ) (s : Fin n → ℂ) : Fin n → ℂ := fun j => ζ ^ (j.val + 1) * s j

/-- `e_k(ζ z) = ζ^k e_k(z)`. -/
theorem eval_esymm_smul {n : ℕ} (ζ : ℂ) (z : Fin n → ℂ) (k : ℕ) :
    eval (fun i => ζ * z i) (esymm (Fin n) ℂ k) = ζ ^ k * eval z (esymm (Fin n) ℂ k) := by
  simp only [esymm, map_sum, map_prod, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 ht).2]

/-- `ζ · π_n(z) = π_n(ζ z)`. -/
theorem wactN_symmetrizeN {n : ℕ} (ζ : ℂ) (z : Fin n → ℂ) :
    wactN ζ (symmetrizeN n z) = symmetrizeN n fun i => ζ * z i := by
  funext j
  simp only [wactN, symmetrizeN, eval_esymm_smul]

/-- `Γ_n` is `(1, 2, …, n)`-balanced. -/
theorem wactN_mem {n : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {s : Fin n → ℂ}
    (hs : s ∈ closedSymmetrizedPolydisc n) : wactN ζ s ∈ closedSymmetrizedPolydisc n := by
  obtain ⟨z, hz, rfl⟩ := hs
  refine ⟨fun i => ζ * z i, fun i => ?_, (wactN_symmetrizeN ζ z).symm⟩
  rw [norm_mul]
  exact mul_le_one₀ hζ (norm_nonneg _) (hz i)

/-- `π_n(0) = 0`. -/
theorem symmetrizeN_zero_point (n : ℕ) : symmetrizeN n 0 = 0 := by
  funext j
  have e := eval_esymm_smul 0 (0 : Fin n → ℂ) (j.val + 1)
  have h0 : (fun i => (0 : ℂ) * (0 : Fin n → ℂ) i) = 0 := by
    funext i
    simp
  rw [h0, zero_pow (Nat.succ_ne_zero _), zero_mul] at e
  exact e

theorem zero_mem_closedSymmetrizedPolydisc (n : ℕ) :
    (0 : Fin n → ℂ) ∈ closedSymmetrizedPolydisc n :=
  ⟨0, fun i => by simp, symmetrizeN_zero_point n⟩

theorem zero_mem_symmetrizedPolydisc (n : ℕ) : (0 : Fin n → ℂ) ∈ symmetrizedPolydisc n :=
  ⟨0, fun i => by simp, symmetrizeN_zero_point n⟩

/-! ## The first two coordinates -/

/-- `s₁ = ∑ zᵢ`. -/
theorem symmetrizeN_zero {m : ℕ} (z : Fin (m + 2) → ℂ) : symmetrizeN (m + 2) z 0 = ∑ i, z i := by
  simp [symmetrizeN, esymm_one]

/-- `2 s₂ = (∑ zᵢ)² − ∑ zᵢ²` (Newton's identity at order two). -/
theorem two_mul_symmetrizeN_one {m : ℕ} (z : Fin (m + 2) → ℂ) :
    2 * symmetrizeN (m + 2) z 1 = (∑ i, z i) ^ 2 - ∑ i, z i ^ 2 := by
  have h := congrArg (eval z) (mul_esymm_eq_sum (Fin (m + 2)) ℂ 2)
  have e1 : symmetrizeN (m + 2) z 1 = eval z (esymm (Fin (m + 2)) ℂ 2) := by
    simp [symmetrizeN]
  rw [e1]
  simp only [Nat.cast_ofNat, map_mul, eval_ofNat, Nat.reduceAdd, Order.lt_two_iff,
    Nat.one_le_ofNat, Finset.Nat.antidiagonal_filter_fst_le_of_le, Nat.add_one_sub_one, psum,
    Finset.sum_map, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_fst,
    Function.Embedding.refl_apply, Prod.map_snd, map_pow, map_neg, map_one, map_sum, eval_X] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, esymm_one, esymm_zero] at h
  linear_combination h

/-- The point `π_n(1, …, 1)` of `Γ_n`. -/
theorem ones_mem (n : ℕ) : symmetrizeN n (fun _ => 1) ∈ closedSymmetrizedPolydisc n :=
  ⟨fun _ => 1, fun i => by simp, rfl⟩

/-- The point `(−1, 1, …, 1)` of the closed polydisc. -/
noncomputable def ptQ (m : ℕ) : Fin (m + 2) → ℂ := fun i => if i = 0 then -1 else 1

/-- The point `π_n(−1, 1, …, 1)` of `Γ_n`. -/
theorem ptQ_mem (m : ℕ) : symmetrizeN (m + 2) (ptQ m) ∈ closedSymmetrizedPolydisc (m + 2) := by
  refine ⟨ptQ m, fun i => ?_, rfl⟩
  unfold ptQ
  split_ifs <;> simp

theorem ones_coord_zero (m : ℕ) : symmetrizeN (m + 2) (fun _ => 1) 0 = (m : ℂ) + 2 := by
  rw [symmetrizeN_zero]
  simp

theorem ones_coord_one (m : ℕ) :
    2 * symmetrizeN (m + 2) (fun _ => 1) 1 = ((m : ℂ) + 2) ^ 2 - ((m : ℂ) + 2) := by
  rw [two_mul_symmetrizeN_one]
  simp

theorem sum_ptQ (m : ℕ) : ∑ i, ptQ m i = (m : ℂ) := by
  rw [Fin.sum_univ_succ]
  simp [ptQ, Fin.succ_ne_zero]

theorem sum_sq_ptQ (m : ℕ) : ∑ i, ptQ m i ^ 2 = (m : ℂ) + 2 := by
  have h : ∀ i, ptQ m i ^ 2 = 1 := fun i => by
    unfold ptQ
    split_ifs <;> norm_num
  simp only [h]
  simp

theorem ptQ_coord_zero (m : ℕ) : symmetrizeN (m + 2) (ptQ m) 0 = (m : ℂ) := by
  rw [symmetrizeN_zero, sum_ptQ]

theorem ptQ_coord_one (m : ℕ) :
    2 * symmetrizeN (m + 2) (ptQ m) 1 = (m : ℂ) ^ 2 - ((m : ℂ) + 2) := by
  rw [two_mul_symmetrizeN_one, sum_ptQ, sum_sq_ptQ]

/-! ## The variance row on `Γ_n` -/

/-- `V(s) = ((n − 1)/n) s₁² − 2 s₂` with `n = m + 2`. -/
noncomputable def varN (m : ℕ) (s : Fin (m + 2) → ℂ) : ℂ :=
  (((m + 2 : ℕ) : ℂ) - 1) / ((m + 2 : ℕ) : ℂ) * s 0 ^ 2 - 2 * s 1

/-- `V(π_n(z)) = ∑ (zᵢ − s₁/n)²`. -/
theorem varN_symmetrizeN {m : ℕ} (z : Fin (m + 2) → ℂ) :
    varN m (symmetrizeN (m + 2) z) =
      ∑ i, (z i - (∑ j, z j) / ((m + 2 : ℕ) : ℂ)) ^ 2 := by
  have h2 := two_mul_symmetrizeN_one z
  have h0 := symmetrizeN_zero z
  set S := ∑ j, z j with hS
  set N : ℂ := ((m + 2 : ℕ) : ℂ) with hN
  have hN0 : N ≠ 0 := by
    rw [hN]
    exact_mod_cast (show m + 2 ≠ 0 by omega)
  have hsq : ∀ i, (z i - S / N) ^ 2 = z i ^ 2 - 2 * (S / N) * z i + (S / N) ^ 2 := fun i => by
    ring
  have hsum : ∑ i, (z i - S / N) ^ 2 = ∑ i, z i ^ 2 - 2 * (S / N) * S + N * (S / N) ^ 2 := by
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hN]
  rw [hsum, varN, h0, ← hN]
  have e1 : symmetrizeN (m + 2) z 1 = (S ^ 2 - ∑ i, z i ^ 2) / 2 := by
    rw [← h2]
    ring
  rw [e1]
  field_simp
  ring

/-- **The variance row on `Γ_n`.** For odd `n = m + 2` and `s ∈ Γ_n`: `|V(s)|² ≤ (n² − 1)(1 − |s₁/n|²)`. -/
theorem rowgN {m : ℕ} (hodd : Odd (m + 2)) {s : Fin (m + 2) → ℂ}
    (hs : s ∈ closedSymmetrizedPolydisc (m + 2)) :
    ‖varN m s‖ ^ 2 ≤ (((m + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 - ‖s 0 / ((m + 2 : ℕ) : ℂ)‖ ^ 2) := by
  obtain ⟨z, hz, rfl⟩ := hs
  rw [varN_symmetrizeN, symmetrizeN_zero]
  exact rowv_odd hodd (by omega) z hz

/-! ## Compactness, closure and the distinguished boundary -/

theorem continuous_symmetrizeN (n : ℕ) : Continuous (symmetrizeN n) :=
  continuous_pi fun _ => MvPolynomial.continuous_eval _

theorem closedPolydisc_eqN (n : ℕ) :
    {z : Fin n → ℂ | ∀ i, ‖z i‖ ≤ 1} = Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1 := by
  ext z
  simp [Set.mem_pi]

theorem openPolydisc_eqN (n : ℕ) :
    {z : Fin n → ℂ | ∀ i, ‖z i‖ < 1} = Set.univ.pi fun _ => Metric.ball (0 : ℂ) 1 := by
  ext z
  simp [Set.mem_pi]

/-- `Γ_n` is compact. -/
theorem isCompact_closedSymmetrizedPolydisc (n : ℕ) :
    IsCompact (closedSymmetrizedPolydisc n) := by
  unfold closedSymmetrizedPolydisc
  rw [closedPolydisc_eqN]
  exact (isCompact_univ_pi fun _ => isCompact_closedBall 0 1).image (continuous_symmetrizeN n)

/-- `Γ_n` is the closure of `G_n`. -/
theorem closure_symmetrizedPolydisc (n : ℕ) :
    closure (symmetrizedPolydisc n) = closedSymmetrizedPolydisc n := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (isCompact_closedSymmetrizedPolydisc n).isClosed
    exact image_mono fun z hz i => (hz i).le
  · unfold closedSymmetrizedPolydisc symmetrizedPolydisc
    rw [closedPolydisc_eqN, openPolydisc_eqN]
    have h : (Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) =
        closure (Set.univ.pi fun _ : Fin n => Metric.ball (0 : ℂ) 1) := by
      rw [closure_pi_set]
      simp [closure_ball (0 : ℂ) one_ne_zero]
    rw [h]
    exact image_closure_subset_closure_image (continuous_symmetrizeN n)

/-- `Γ_n` is a closed boundary of `G_n`. -/
theorem isClosedBoundary_closedSymmetrizedPolydisc (n : ℕ) :
    IsClosedBoundary (symmetrizedPolydisc n) (closedSymmetrizedPolydisc n) := by
  refine ⟨(isCompact_closedSymmetrizedPolydisc n).isClosed,
    (closure_symmetrizedPolydisc n).symm.subset, fun f hf => ?_⟩
  have hc := hf.continuousOn
  rw [closure_symmetrizedPolydisc] at hc ⊢
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedSymmetrizedPolydisc n).exists_isMaxOn
    ⟨0, zero_mem_closedSymmetrizedPolydisc n⟩ hc.norm
  exact ⟨z, hz, fun x hx => hmax hx⟩

/-- The distinguished boundary of `G_n` lies in `Γ_n`. -/
theorem distinguishedBoundary_subset_closedSymmetrizedPolydisc (n : ℕ) :
    distinguishedBoundary (symmetrizedPolydisc n) ⊆ closedSymmetrizedPolydisc n :=
  sInter_subset_of_mem (isClosedBoundary_closedSymmetrizedPolydisc n)

end TridiscTetrablockParrott.GammaN
