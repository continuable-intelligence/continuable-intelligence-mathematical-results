import AdversarialRadius.Main
import AdversarialRadius.Quadratic

set_option autoImplicit false

/-!
# The formula of Mo and Murray and the closed form of the worst-case error

For `K ⊆ {1, …, m}` let `H_K`, `G_K` be the rows indexed by `K`, `F_K = G_K G_Kᵀ` and
`P_K = (H_Kᵀ F_K⁻¹ H_K)⁻¹`. If `G` has full rank and every `H_K` with `|K| = m - 2 l` has full
column rank, then

* (Theorem 2 of Mo and Murray) the largest diameter of a compatible set is
  `2 δ max_{|K| = m - 2 l} √σ(P_K)`, `σ` the spectral radius: `moMurray_diameter`;
* with `AdversarialRadius.main`, the best worst-case error is `e* = δ max_{|K| = m - 2 l} √σ(P_K)`:
  `worstCase_closedForm`.

A support of size at most `2 l` is the complement of a zero set of size `m - 2 l`, so `γ` is the
largest of the numbers `γ_K` (`gain_eq_iSup_gainK`). For fixed `K`, a pair with `H_K z = G_K v`
has `zᵀ P_K⁻¹ z ≤ ‖v‖²`, and the minimum-norm solution of `G_K v = H_K z` attains equality; so
`γ_K` is the largest `‖z‖` with `zᵀ P_K⁻¹ z ≤ δ²`, attained at an eigenvector of `P_K` for its
largest eigenvalue, which is `σ(P_K)` (`gainK_eq`). Every compatible set has diameter at most
`2 γ`, so the largest diameter is `2 γ` (`iSup_ediam_eq_two_mul_gain`).
-/

namespace AdversarialRadius

open Matrix Finset
open scoped ENNReal

variable {m n : ℕ}

/-- `P_K = (H_Kᵀ F_K⁻¹ H_K)⁻¹` with `F_K = G_K G_Kᵀ`, where `H_K` and `G_K` are the rows of `H`
and `G` indexed by `K`. -/
noncomputable def PK (H : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (K : Finset (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  ((H.submatrix ((↑) : K → Fin m) id)ᵀ *
      ((G.submatrix ((↑) : K → Fin m) id) * (G.submatrix ((↑) : K → Fin m) id)ᵀ)⁻¹ *
        H.submatrix ((↑) : K → Fin m) id)⁻¹

/-- The largest `‖z‖` over pairs with `‖v‖ ≤ δ` and `H z = G v` on the rows of `K`. -/
noncomputable def gainK (H : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (δ : ℝ)
    (K : Finset (Fin m)) : ℝ≥0∞ :=
  ⨆ (z : V n) (v : V m) (_ : ‖v‖ ≤ δ ∧ ∀ i ∈ K, (H.mulVec z.ofLp - G.mulVec v.ofLp) i = 0),
    ENNReal.ofReal ‖z‖

theorem norm_sq_eq_dotProduct {k : ℕ} (z : V k) : ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Full rank of a square matrix makes it a unit. -/
theorem isUnit_of_rank_eq {G : Matrix (Fin m) (Fin m) ℝ} (h : G.rank = m) : IsUnit G := by
  refine mulVec_surjective_iff_isUnit.1 ?_
  have htop : LinearMap.range G.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun ℝ).symm)
  exact LinearMap.range_eq_top.1 htop

/-- Full column rank makes `mulVec` injective. -/
theorem mulVec_injective_of_rank_eq {k : Type*} {A : Matrix k (Fin n) ℝ}
    (h : A.rank = n) : Function.Injective A.mulVec := by
  have e := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [← Matrix.rank, h, Module.finrank_fin_fun] at e
  have hk : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  exact LinearMap.ker_eq_bot.1 hk

variable (H : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (δ : ℝ) (l : ℕ)

/-- A support of size at most `2 l` is the complement of a zero set of size `m - 2 l`. -/
theorem gain_eq_iSup_gainK :
    gain H G δ l = ⨆ K : {K : Finset (Fin m) // K.card = m - 2 * l}, gainK H G δ K.1 := by
  classical
  refine le_antisymm (iSup_le fun z => iSup_le fun v => iSup_le fun h => ?_)
    (iSup_le fun K => iSup_le fun z => iSup_le fun v => iSup_le fun h => ?_)
  · set d := H.mulVec z.ofLp - G.mulVec v.ofLp
    have hc := card_filter_add_card_filter_not (s := univ) (fun i => d i ≠ 0)
    simp only [card_univ, Fintype.card_fin, not_not] at hc
    obtain ⟨K, hKs, hK⟩ := exists_subset_card_eq (s := univ.filter fun i => d i = 0)
      (n := m - 2 * l) (by have := h.2; omega)
    refine le_iSup_of_le ⟨K, hK⟩
      (le_iSup₂_of_le z v (le_iSup_of_le ⟨h.1, fun i hi => ?_⟩ le_rfl))
    exact (mem_filter.1 (hKs hi)).2
  · refine le_iSup₂_of_le z v (le_iSup_of_le ⟨h.1, ?_⟩ le_rfl)
    calc (univ.filter fun i => (H.mulVec z.ofLp - G.mulVec v.ofLp) i ≠ 0).card
        ≤ (univ \ K.1).card := card_le_card fun i hi => by
          simp only [mem_filter, mem_univ, true_and, mem_sdiff] at hi ⊢
          exact fun hK => hi (h.2 i hK)
      _ ≤ 2 * l := by rw [card_univ_sdiff, Fintype.card_fin, K.2]; omega

/-- The value of `gainK`: the largest `‖z‖` with `zᵀ P_K⁻¹ z ≤ δ²` is `δ √σ(P_K)`. -/
theorem gainK_eq {K : Finset (Fin m)} (hG : IsUnit G)
    (hH : Function.Injective (H.submatrix ((↑) : K → Fin m) id).mulVec) :
    gainK H G δ K = ENNReal.ofReal (δ * √(spectralRadius ℝ (PK H G K)).toReal) := by
  classical
  set A := H.submatrix ((↑) : K → Fin m) id with hA
  set B := G.submatrix ((↑) : K → Fin m) id with hB
  have hBv : Function.Injective B.vecMul :=
    vecMul_injective_iff.2
      ((linearIndependent_rows_iff_isUnit.2 hG).comp _ Subtype.val_injective)
  have hF : (B * Bᵀ).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.mul_conjTranspose_self B hBv
  have hFu : IsUnit (B * Bᵀ).det := (isUnit_iff_isUnit_det _).1 hF.isUnit
  have hM : (Aᵀ * (B * Bᵀ)⁻¹ * A).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hF.inv.conjTranspose_mul_mul_same hH
  have hP : (PK H G K).PosDef := hM.inv
  have hPinv : (PK H G K)⁻¹ = Aᵀ * (B * Bᵀ)⁻¹ * A :=
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hM.isUnit)
  have hrow : ∀ (z : V n) (v : V m), (∀ i ∈ K, (H.mulVec z.ofLp - G.mulVec v.ofLp) i = 0) ↔
      A *ᵥ z.ofLp = B *ᵥ v.ofLp := fun z v => by
    constructor
    · intro h
      funext i
      exact sub_eq_zero.1 (h i.1 i.2)
    · intro h i hi
      exact sub_eq_zero.2 (congrFun h ⟨i, hi⟩)
  set s := (spectralRadius ℝ (PK H G K)).toReal
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have hs : s = 0 := by simp [s]
    rw [hs, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero]
    refine le_antisymm (iSup_le fun z => iSup_le fun v => iSup_le fun _ => ?_) zero_le
    rw [Subsingleton.elim z 0, norm_zero, ENNReal.ofReal_zero]
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max hP.1.eigenvalues
  have hμ0 := hP.eigenvalues_pos j₀
  have hs : s = hP.1.eigenvalues j₀ := by
    simp only [s, spectralRadius_eq_eigenvalue hP hj₀, ENNReal.toReal_ofReal hμ0.le]
  have hs0 : 0 ≤ s := hs ▸ hμ0.le
  refine le_antisymm (iSup_le fun z => iSup_le fun v => iSup_le fun h => ?_) ?_
  · have hδ : 0 ≤ δ := (norm_nonneg _).trans h.1
    have h1 := dotProduct_le_mul_inv hP (c := s) (fun j => hs ▸ hj₀ j) z.ofLp
    rw [hPinv] at h1
    have h2 := quad_le_of_eq A B hFu ((hrow z v).1 h.2)
    rw [← norm_sq_eq_dotProduct] at h1 h2
    have h3 : ‖z‖ ^ 2 ≤ (δ * √s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs0]
      have : ‖v‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.1 2
      nlinarith [mul_le_mul_of_nonneg_left (h2.trans this) hs0]
    exact ENNReal.ofReal_le_ofReal
      ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3)
  · rcases lt_or_ge δ 0 with hδ | hδ
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hδ.le (Real.sqrt_nonneg _))]
      exact zero_le
    set c := δ * √s with hc
    have hc0 : 0 ≤ c := mul_nonneg hδ (Real.sqrt_nonneg _)
    set u := hP.1.eigenvectorBasis j₀
    let z : V n := c • u
    let v : V m := WithLp.toLp 2 (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (A *ᵥ z.ofLp)))
    obtain ⟨he, hw⟩ := eq_of_minNorm A B hFu z.ofLp
    have hz : z.ofLp = c • ⇑u := rfl
    have hquad : z.ofLp ⬝ᵥ ((Aᵀ * (B * Bᵀ)⁻¹ * A) *ᵥ z.ofLp) = δ ^ 2 := by
      rw [← hPinv, hz, mulVec_smul, inv_mulVec_eigenvectorBasis hP j₀]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [eigenvectorBasis_dotProduct_self, ← hs]
      have hsne : s ≠ 0 := hs ▸ hμ0.ne'
      calc δ * √s * (s⁻¹ * (δ * √s * 1)) = δ ^ 2 * (√s * √s) * s⁻¹ := by ring
        _ = δ ^ 2 := by rw [Real.mul_self_sqrt hs0, mul_assoc, mul_inv_cancel₀ hsne, mul_one]
    have hv : ‖v‖ ≤ δ := by
      have : ‖v‖ ^ 2 = δ ^ 2 := by rw [norm_sq_eq_dotProduct, ← hquad]; exact hw
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ two_ne_zero).1 this.le
    have hnz : ‖z‖ = c := by
      rw [norm_smul, Real.norm_of_nonneg hc0, hP.1.eigenvectorBasis.orthonormal.1 j₀, mul_one]
    refine le_iSup₂_of_le z v (le_iSup_of_le ⟨hv, (hrow z v).2 he⟩ ?_)
    rw [hnz]

variable {H G δ l}

/-- Every compatible set has diameter at most `2 γ`. -/
theorem ediam_le_two_mul_gain (y : V m) :
    Metric.ediam (compatible H G δ l y) ≤ 2 * gain H G δ l := by
  refine Metric.ediam_le fun x hx x' hx' => ?_
  obtain ⟨w, a, hw, ha, hy⟩ := hx
  obtain ⟨w', a', hw', ha', hy'⟩ := hx'
  have ht : 1 / 2 * ‖w - w'‖ ≤ δ := by
    have := _root_.norm_sub_le w w'
    linarith
  have h := ofReal_mul_le_gain (H := H) (G := G) ha hy ha' hy' (by norm_num) ht
  calc edist x x' = ENNReal.ofReal (2 * (1 / 2 * ‖x - x'‖)) := by
        rw [edist_dist, dist_eq_norm]
        congr 1
        ring
    _ = 2 * ENNReal.ofReal (1 / 2 * ‖x - x'‖) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ 2 * gain H G δ l := mul_le_mul_right h 2

/-- The largest diameter is `2 γ`. -/
theorem iSup_ediam_eq_two_mul_gain :
    ⨆ y : V m, Metric.ediam (compatible H G δ l y) = 2 * gain H G δ l := by
  refine le_antisymm (iSup_le ediam_le_two_mul_gain) ?_
  have h := gain_le (H := H) (G := G) (δ := δ) (l := l)
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)] at h
  rwa [mul_comm]

/-- The value of `γ`: `δ max_{|K| = m - 2 l} √σ(P_K)`. -/
theorem gain_eq (hG : G.rank = m)
    (hH : ∀ K : Finset (Fin m), K.card = m - 2 * l →
      (H.submatrix ((↑) : K → Fin m) id).rank = n) :
    gain H G δ l = ENNReal.ofReal (δ * ⨆ K : {K : Finset (Fin m) // K.card = m - 2 * l},
      √(spectralRadius ℝ (PK H G K)).toReal) := by
  classical
  have hne : Nonempty {K : Finset (Fin m) // K.card = m - 2 * l} := by
    obtain ⟨K, -, hK⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m)))
      (n := m - 2 * l) (by simp)
    exact ⟨⟨K, hK⟩⟩
  rw [gain_eq_iSup_gainK]
  simp_rw [fun K : {K : Finset (Fin m) // K.card = m - 2 * l} =>
    gainK_eq H G δ (isUnit_of_rank_eq hG) (mulVec_injective_of_rank_eq (hH K.1 K.2))]
  set f := fun K : {K : Finset (Fin m) // K.card = m - 2 * l} =>
    √(spectralRadius ℝ (PK H G K)).toReal
  obtain ⟨K₀, hK₀⟩ := exists_eq_ciSup_of_finite (f := f)
  change ⨆ K, ENNReal.ofReal (δ * f K) = ENNReal.ofReal (δ * ⨆ K, f K)
  rw [← hK₀]
  refine le_antisymm (iSup_le fun K => ?_) (le_iSup_of_le K₀ le_rfl)
  rcases lt_or_ge δ 0 with hδ | hδ
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hδ.le (Real.sqrt_nonneg _))]
    exact zero_le
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hδ)
    rw [hK₀]
    exact le_ciSup (Set.finite_range f).bddAbove K

/-- **Theorem 2 of Mo and Murray.** If `G` has full rank and `H_K` has full column rank for every
`K` of size `m - 2 l`, the largest diameter of a compatible set is `2 δ max_K √σ(P_K)`. -/
theorem moMurray_diameter {m n l : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) (δ : ℝ) (hG : G.rank = m)
    (hH : ∀ K : Finset (Fin m), K.card = m - 2 * l →
      (H.submatrix ((↑) : K → Fin m) id).rank = n) :
    ⨆ y : V m, Metric.ediam (compatible H G δ l y) =
      ENNReal.ofReal (2 * δ * ⨆ K : {K : Finset (Fin m) // K.card = m - 2 * l},
        √(spectralRadius ℝ (PK H G K)).toReal) := by
  rw [iSup_ediam_eq_two_mul_gain, gain_eq hG hH, mul_assoc,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- **The closed form of the best worst-case error.** Under the hypotheses of Mo and Murray,
`e* = δ max_{|K| = m - 2 l} √σ(P_K)`. -/
theorem worstCase_closedForm {m n l : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hG : G.rank = m) (_ : 2 * l ≤ m)
    (hH : ∀ K : Finset (Fin m), K.card = m - 2 * l →
      (H.submatrix ((↑) : K → Fin m) id).rank = n) :
    ⨆ y : V m, chebRadius (compatible H G δ l y) =
      ENNReal.ofReal (δ * ⨆ K : {K : Finset (Fin m) // K.card = m - 2 * l},
        √(spectralRadius ℝ (PK H G K)).toReal) := by
  rw [main m n l H G δ hδ, iSup_ediam_eq_two_mul_gain, gain_eq hG hH,
    mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-- The hypotheses of Mo and Murray hold for `m = n = 1`, `l = 0`, `H = G = 1`. -/
theorem fullRank_one :
    ∀ K : Finset (Fin 1), K.card = 1 - 2 * 0 →
      ((1 : Matrix (Fin 1) (Fin 1) ℝ).submatrix ((↑) : K → Fin 1) id).rank = 1 := by
  intro K hK
  obtain rfl := Finset.eq_univ_of_card K (by simpa using hK)
  exact (rank_submatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (Equiv.subtypeUnivEquiv mem_univ)
    (Equiv.refl (Fin 1))).trans (by rw [rank_one, Fintype.card_fin])

/-- The hypotheses of `moMurray_diameter` are satisfiable. -/
theorem moMurray_diameter_witness :
    ∃ (m n l : ℕ) (H : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (_δ : ℝ)
      (_ : G.rank = m) (_ : ∀ K : Finset (Fin m), K.card = m - 2 * l →
        (H.submatrix ((↑) : K → Fin m) id).rank = n), True :=
  ⟨1, 1, 0, 1, 1, 1, by rw [rank_one, Fintype.card_fin], fullRank_one, trivial⟩

/-- The hypotheses of `worstCase_closedForm` are satisfiable. -/
theorem worstCase_closedForm_witness :
    ∃ (m n l : ℕ) (H : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (δ : ℝ)
      (_ : 0 ≤ δ) (_ : G.rank = m) (_ : 2 * l ≤ m) (_ : ∀ K : Finset (Fin m),
        K.card = m - 2 * l → (H.submatrix ((↑) : K → Fin m) id).rank = n), True :=
  ⟨1, 1, 0, 1, 1, 1, zero_le_one, by rw [rank_one, Fintype.card_fin], by norm_num,
    fullRank_one, trivial⟩

end AdversarialRadius
