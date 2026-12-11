import TriangularLimit.Count
import TriangularLimit.Measure

set_option autoImplicit false

/-!
# A unitary matrix without well conditioned proper square submatrices
-/

namespace TriangularLimit

open Finset Matrix MeasureTheory Filter Topology
open scoped ENNReal

variable {m : ℕ}

/-! ## The complementary submatrix -/

theorem inner_adjoint_op (u : Matrix (Fin m) (Fin m) ℂ) (x y : Sp m) :
    (inner ℂ x (op u y) : ℂ) = inner ℂ (op uᴴ x) y := by
  rw [← adjoint_op, ContinuousLinearMap.adjoint_inner_left]

theorem inner_restr_left {P : Finset (Fin m)} {y : Sp m} (hy : y ∈ coordSub P) (x : Sp m) :
    (inner ℂ (restr P x) y : ℂ) = inner ℂ x y := by
  rw [← inner_conj_symm, inner_restr hy, inner_conj_symm]

theorem restr_eq_self {R : Finset (Fin m)} {x : Sp m} (hx : x ∈ coordSub R) : restr R x = x := by
  ext i
  rw [restr_apply]
  split_ifs with h
  · rfl
  · exact (hx i h).symm

theorem norm_inner_self_eq (r : Sp m) : ‖(inner ℂ r r : ℂ)‖ = ‖r‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  simp

theorem good_compl {u : Matrix (Fin m) (Fin m) ℂ} (hu : uᴴ * u = 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {P R : Finset (Fin m)} (hcard : P.card = R.card) (h : Good δ P R u) :
    Good δ Pᶜ Rᶜ u := by
  have hu' : uᴴᴴ * uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hu
  -- the block is bijective
  let T : coordSub P →ₗ[ℂ] coordSub R :=
    LinearMap.codRestrict (coordSub R) ((restr R ∘ₗ (op u : Sp m →ₗ[ℂ] Sp m)) ∘ₗ
      (coordSub P).subtype) fun x => restr_mem R _
  have hTn : ∀ x : coordSub P, δ * ‖(x : Sp m)‖ ≤ ‖((T x : coordSub R) : Sp m)‖ :=
    fun x => h x x.2
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx => by
    have h1 := hTn x
    rw [hx] at h1
    have h2 : ‖((0 : coordSub R) : Sp m)‖ = 0 := by simp
    rw [h2] at h1
    have h3 : ‖(x : Sp m)‖ = 0 := by
      have := norm_nonneg (x : Sp m)
      nlinarith
    exact Subtype.ext (norm_eq_zero.1 h3)
  have hsurj : Function.Surjective T := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    rw [finrank_coordSub, finrank_coordSub, hcard]
  -- the adjoint block
  have hadj : ∀ r ∈ coordSub R, δ * ‖r‖ ≤ ‖restr P (op uᴴ r)‖ := fun r hr => by
    obtain ⟨x, hx⟩ := hsurj ⟨r, hr⟩
    have hxr : restr R (op u (x : Sp m)) = r := congrArg Subtype.val hx
    have h1 : δ * ‖(x : Sp m)‖ ≤ ‖r‖ := by
      have := hTn x
      rwa [hx] at this
    have h2 : (inner ℂ r r : ℂ) = inner ℂ (restr P (op uᴴ r)) (x : Sp m) := by
      conv_lhs => rw [← hxr, inner_restr (hxr ▸ hr)]
      rw [inner_restr_left x.2, ← inner_adjoint_op, hxr]
    have h3 : ‖r‖ ^ 2 ≤ ‖restr P (op uᴴ r)‖ * ‖(x : Sp m)‖ := by
      have h4 := norm_inner_le_norm (𝕜 := ℂ) (restr P (op uᴴ r)) (x : Sp m)
      rwa [← h2, norm_inner_self_eq] at h4
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hpos : 0 < ‖r‖ := norm_pos_iff.2 hr0
      have h6 : δ * ‖r‖ ^ 2 ≤ ‖restr P (op uᴴ r)‖ * ‖r‖ := by
        have h7 := mul_le_mul_of_nonneg_left h3 hδ.le
        have h8 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (restr P (op uᴴ r)))
        nlinarith
      rw [sq, ← mul_assoc] at h6
      exact le_of_mul_le_mul_right h6 hpos
  intro y hy
  set r := restr R (op u y) with hr
  have hrR : r ∈ coordSub R := restr_mem R _
  have hyc : y ∈ coordSub Pᶜ := hy
  have h1 : (inner ℂ r r : ℂ) = inner ℂ (restr Pᶜ (op uᴴ r)) y := by
    conv_lhs => rw [hr, inner_restr (hr ▸ hrR), ← hr]
    rw [inner_restr_left hyc, ← inner_adjoint_op]
  have h2 : ‖r‖ ^ 2 ≤ ‖restr Pᶜ (op uᴴ r)‖ * ‖y‖ := by
    have h4 := norm_inner_le_norm (𝕜 := ℂ) (restr Pᶜ (op uᴴ r)) y
    rwa [← h1, norm_inner_self_eq] at h4
  have h3 := norm_restr_add P (op uᴴ r)
  rw [norm_op hu'] at h3
  have h4 := hadj r hrR
  have h5 : δ ^ 2 * ‖r‖ ^ 2 ≤ ‖restr P (op uᴴ r)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h4 2
  have h6 := norm_restr_add R (op u y)
  rw [norm_op hu, ← hr] at h6
  -- `‖r‖² ≤ (1 - δ²) ‖y‖²`
  have h7 : ‖r‖ ^ 2 ≤ (1 - δ ^ 2) * ‖y‖ ^ 2 := by
    rcases eq_or_ne r 0 with h0 | h0
    · rw [h0, norm_zero, zero_pow two_ne_zero]
      have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
      exact mul_nonneg (by linarith) (by positivity)
    · have hpos : 0 < ‖r‖ ^ 2 := by
        have := norm_pos_iff.2 h0
        positivity
      have h9 : ‖restr Pᶜ (op uᴴ r)‖ ^ 2 ≤ (1 - δ ^ 2) * ‖r‖ ^ 2 := by linarith
      have h10 : (‖r‖ ^ 2) ^ 2 ≤ (1 - δ ^ 2) * ‖y‖ ^ 2 * ‖r‖ ^ 2 := by
        calc (‖r‖ ^ 2) ^ 2 ≤ (‖restr Pᶜ (op uᴴ r)‖ * ‖y‖) ^ 2 :=
              pow_le_pow_left₀ hpos.le h2 2
          _ = ‖restr Pᶜ (op uᴴ r)‖ ^ 2 * ‖y‖ ^ 2 := by ring
          _ ≤ (1 - δ ^ 2) * ‖r‖ ^ 2 * ‖y‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h9 (by positivity)
          _ = _ := by ring
      rw [sq (‖r‖ ^ 2)] at h10
      exact le_of_mul_le_mul_right h10 hpos
  have h8 : (δ * ‖y‖) ^ 2 ≤ ‖restr Rᶜ (op u y)‖ ^ 2 := by
    rw [mul_pow]
    linarith
  exact le_of_sq_le_sq h8 (norm_nonneg _)

/-! ## Existence -/

theorem exists_net_uniform (J : ℕ) : ∃ n : ℕ, 0 < n ∧ ∀ i ≤ J, ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (N : Submodule ℂ E) [FiniteDimensional ℂ N],
    Module.finrank ℂ N = i → ∃ F : Finset E, F.card ≤ n ∧ (∀ ν ∈ F, ν ∈ N ∧ ‖ν‖ ≤ 1) ∧
      ∀ w ∈ N, ∃ ν ∈ F, ‖w‖ / 2 ≤ ‖(inner ℂ ν w : ℂ)‖ := by
  choose f hf using exists_net
  refine ⟨∑ i ∈ range (J + 1), f i + 1, Nat.succ_pos _, fun i hi E _ _ N _ hN => ?_⟩
  obtain ⟨F, hF, h⟩ := hf i E N hN
  refine ⟨F, hF.trans ?_, h⟩
  exact (single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (mem_range.2 (Nat.lt_succ_of_le hi))).trans (Nat.le_succ _)

/-- **A unitary matrix all of whose proper square submatrices are nearly singular.** -/
theorem exists_unitary {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ m : ℕ in atTop, ∃ u : Matrix (Fin m) (Fin m) ℂ, uᴴ * u = 1 ∧
      ∀ P R : Finset (Fin m), P.card = R.card → 1 ≤ P.card → P.card < m → ¬ Good δ P R u := by
  set θ : ℝ := δ ^ 2 / 32 with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨J, hJ⟩ := exists_nat_ge (2 / θ + 1)
  have hJ1 : 1 ≤ J := by
    have h1 : (1 : ℝ) ≤ J := by
      have : 0 ≤ 2 / θ := by positivity
      linarith
    exact_mod_cast h1
  have hθJ : 2 ≤ θ * J := by
    have h1 : 2 / θ ≤ J := by linarith
    rw [div_le_iff₀ hθ0] at h1
    linarith
  obtain ⟨n, hn0, hn⟩ := exists_net_uniform J
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  filter_upwards [exists_m (4 * n) θ (by positivity) hθ0 J hJ1 hθJ] with m hm
  set β : ℝ := 4 * n * Real.exp (-(θ * m)) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hlt := hm β hβ0 le_rfl
  rw [← sum_pairs] at hlt
  -- the bad set of a pair
  set B : Finset (Fin m) → Finset (Fin m) → Set (UG m) := fun P R =>
    if P.card = R.card ∧ 1 ≤ P.card ∧ 2 * P.card ≤ m then
      {h : UG m | Good δ P R ((h⁻¹ : UG m) : Matrix (Fin m) (Fin m) ℂ)} else ∅ with hB
  have hBm : ∀ P R, haarU m (B P R) ≤
      ENNReal.ofReal (if P.card = R.card then weight β J m P.card else 0) *
        haarU m Set.univ := fun P R => by
    simp only [hB]
    split_ifs with h1 h2 h2
    · have hmin : min P.card J ≤ J := min_le_right _ _
      have h3 := measure_good_le (n := n) (J := min P.card J) (hn _ hmin) hδ h2
        (min_le_left _ _) (D := m + 1 - P.card) (by omega) (by omega)
      refine h3.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      rw [weight, if_pos h1.2]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have h4 : (m : ℝ) / 2 ≤ ((m + 1 - P.card : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have : (2 * (P.card : ℝ)) ≤ m := by exact_mod_cast h1.2.2
        push_cast
        linarith
      have h5 : Real.exp (-(δ ^ 2 * ((m + 1 - P.card : ℕ) : ℝ) / 16)) ≤
          Real.exp (-(θ * m)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [hθ]
        have := mul_le_mul_of_nonneg_left h4 (sq_nonneg δ)
        linarith
      rw [hβ]
      nlinarith
    · exact absurd h1.1 h2
    · simp
    · simp
  -- the union is not everything
  have hunion : haarU m (⋃ P, ⋃ R, B P R) < haarU m Set.univ := by
    have h1 : haarU m (⋃ P, ⋃ R, B P R) ≤ ∑ P, ∑ R, haarU m (B P R) :=
      (measure_iUnion_fintype_le _ _).trans
        (sum_le_sum fun P _ => measure_iUnion_fintype_le _ _)
    have h2 : ∑ P : Finset (Fin m), ∑ R : Finset (Fin m), haarU m (B P R) ≤
        ENNReal.ofReal (∑ P : Finset (Fin m), ∑ R : Finset (Fin m),
          (if P.card = R.card then weight β J m P.card else 0)) * haarU m Set.univ := by
      have hnn : ∀ P R : Finset (Fin m),
          0 ≤ (if P.card = R.card then weight β J m P.card else 0) := fun P R => by
        split_ifs
        · exact weight_nonneg hβ0 _ _ _
        · exact le_rfl
      rw [ENNReal.ofReal_sum_of_nonneg fun P _ => sum_nonneg fun R _ => hnn P R, sum_mul]
      refine sum_le_sum fun P _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun R _ => hnn P R, sum_mul]
      exact sum_le_sum fun R _ => hBm P R
    have hpos : 0 < haarU m Set.univ := isOpen_univ.measure_pos _ ⟨1, trivial⟩
    have hfin : haarU m Set.univ ≠ ∞ := (isCompact_univ.measure_lt_top).ne
    refine (h1.trans h2).trans_lt ?_
    calc ENNReal.ofReal _ * haarU m Set.univ < 1 * haarU m Set.univ :=
          ENNReal.mul_lt_mul_left hpos.ne' hfin (ENNReal.ofReal_lt_one.2 hlt)
      _ = haarU m Set.univ := one_mul _
  obtain ⟨h, hh⟩ : ∃ h : UG m, h ∉ ⋃ P, ⋃ R, B P R := by
    by_contra hcon
    push Not at hcon
    rw [Set.eq_univ_of_forall hcon] at hunion
    exact lt_irrefl _ hunion
  set u : Matrix (Fin m) (Fin m) ℂ := ((h⁻¹ : UG m) : Matrix (Fin m) (Fin m) ℂ) with hu
  have huu : uᴴ * u = 1 := Matrix.mem_unitaryGroup_iff'.1 (h⁻¹).2
  have hsmall : ∀ P R : Finset (Fin m), P.card = R.card → 1 ≤ P.card → 2 * P.card ≤ m →
      ¬ Good δ P R u := fun P R h1 h2 h3 hgood => by
    refine hh (Set.mem_iUnion₂.2 ⟨P, R, ?_⟩)
    have hc : P.card = R.card ∧ 1 ≤ P.card ∧ 2 * P.card ≤ m := ⟨h1, h2, h3⟩
    simp only [hB]
    rw [if_pos hc]
    exact hgood
  refine ⟨u, huu, fun P R h1 h2 h3 hgood => ?_⟩
  by_cases h4 : 2 * P.card ≤ m
  · exact hsmall P R h1 h2 h4 hgood
  · have h5 := good_compl huu hδ hδ1 h1 hgood
    refine hsmall Pᶜ Rᶜ ?_ ?_ ?_ h5
    · rw [card_compl, card_compl, h1]
    · rw [card_compl, Fintype.card_fin]; omega
    · rw [card_compl, Fintype.card_fin]; omega

end TriangularLimit
