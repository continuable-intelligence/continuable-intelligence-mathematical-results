import HyperplaneCells.Statement

set_option autoImplicit false

/-!
# Proof
-/

namespace HyperplaneCells

open scoped RealInnerProductSpace

section Vectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Type*}

/-- Unit vectors in a ball of radius `r` with a convex combination of norm at most `s` satisfy
`1 - s ^ 2 ≤ r ^ 2`. -/
theorem radius_bound {t : Finset κ} {w : κ → ℝ} {q : κ → E} {y : E} {r : ℝ}
    (hw : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hq : ∀ i ∈ t, ‖q i‖ = 1)
    (hr : ∀ i ∈ t, ‖q i - y‖ ≤ r) : 1 - ‖∑ i ∈ t, w i • q i‖ ^ 2 ≤ r ^ 2 := by
  have h1 : ∑ i ∈ t, w i * ‖q i - y‖ ^ 2 ≤ r ^ 2 := by
    calc ∑ i ∈ t, w i * ‖q i - y‖ ^ 2 ≤ ∑ i ∈ t, w i * r ^ 2 :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hr i hi) 2) (hw i hi)
      _ = r ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]
  have h2 : ∑ i ∈ t, w i * ‖q i - y‖ ^ 2 = 1 - 2 * ⟪∑ i ∈ t, w i • q i, y⟫ + ‖y‖ ^ 2 := by
    have h3 : ∀ i ∈ t, w i * ‖q i - y‖ ^ 2 = w i - 2 * (w i * ⟪q i, y⟫) + w i * ‖y‖ ^ 2 :=
      fun i hi => by rw [norm_sub_sq_real, hq i hi]; ring
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw1,
      ← Finset.mul_sum, ← Finset.sum_mul, hw1, sum_inner]
    simp only [real_inner_smul_left]
    ring
  have h4 := norm_sub_sq_real (∑ i ∈ t, w i • q i) y
  have h5 := sq_nonneg ‖∑ i ∈ t, w i • q i - y‖
  linarith

/-- Choice of the ends of segments. -/
theorem exists_choice (t : Finset κ) (w : κ → ℝ) (p p' : κ → E) (α : κ → ℝ)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i ≤ 1) (hp : ∀ i, ‖p i‖ = 1) (hp' : ∀ i, ‖p' i‖ = 1) :
    ∀ u : E, ∃ σ : κ → Bool, ‖u + ∑ i ∈ t, w i • (if σ i then p i else p' i)‖ ^ 2 ≤
      ‖u + ∑ i ∈ t, w i • (α i • p i + (1 - α i) • p' i)‖ ^ 2 +
        ∑ i ∈ t, w i ^ 2 * (1 - ‖α i • p i + (1 - α i) • p' i‖ ^ 2) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact fun u => ⟨fun _ => true, by simp⟩
  | insert i t hi ih =>
    intro u
    set μ := α i • p i + (1 - α i) • p' i with hμ
    set v := u + ∑ j ∈ t, w j • (α j • p j + (1 - α j) • p' j) with hv
    -- the identity of the mean
    have key : α i * ‖v + w i • p i‖ ^ 2 + (1 - α i) * ‖v + w i • p' i‖ ^ 2 =
        ‖v + w i • μ‖ ^ 2 + w i ^ 2 * (1 - ‖μ‖ ^ 2) := by
      have e1 : ∀ x : E, ‖v + w i • x‖ ^ 2 = ‖v‖ ^ 2 + 2 * w i * ⟪v, x⟫ + w i ^ 2 * ‖x‖ ^ 2 :=
        fun x => by
          rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
            sq_abs]
          ring
      rw [e1, e1, e1, hp, hp', hμ, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have hor : ‖v + w i • p i‖ ^ 2 ≤ ‖v + w i • μ‖ ^ 2 + w i ^ 2 * (1 - ‖μ‖ ^ 2) ∨
        ‖v + w i • p' i‖ ^ 2 ≤ ‖v + w i • μ‖ ^ 2 + w i ^ 2 * (1 - ‖μ‖ ^ 2) := by
      by_contra hcon
      push Not at hcon
      have h0 := hα0 i
      have h1 := hα1 i
      rcases h0.eq_or_lt with h | h
      · rw [← h, zero_mul, zero_add, sub_zero, one_mul] at key
        linarith [hcon.2]
      · have a1 := mul_lt_mul_of_pos_left hcon.1 h
        have a2 := mul_le_mul_of_nonneg_left hcon.2.le (sub_nonneg.2 h1)
        linarith
    obtain ⟨s, hs⟩ : ∃ s : Bool, ‖v + w i • (if s then p i else p' i)‖ ^ 2 ≤
        ‖v + w i • μ‖ ^ 2 + w i ^ 2 * (1 - ‖μ‖ ^ 2) := by
      rcases hor with h | h
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using h⟩
    obtain ⟨σ, hσ⟩ := ih (u + w i • (if s then p i else p' i))
    refine ⟨fun j => if j = i then s else σ j, ?_⟩
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    have e2 : ∑ j ∈ t, w j • (if (if j = i then s else σ j) then p j else p' j) =
        ∑ j ∈ t, w j • (if σ j then p j else p' j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have : j ≠ i := fun h => hi (h ▸ hj)
      rw [if_neg this]
    simp only [e2]
    rw [← add_assoc]
    refine hσ.trans ?_
    have e3 : u + w i • (if s then p i else p' i) +
        ∑ j ∈ t, w j • (α j • p j + (1 - α j) • p' j) = v + w i • (if s then p i else p' i) := by
      rw [hv]; abel
    have e4 : u + (w i • μ + ∑ j ∈ t, w j • (α j • p j + (1 - α j) • p' j)) = v + w i • μ := by
      rw [hv]; abel
    rw [e3, e4]
    linarith

/-- The level of water filling. -/
theorem exists_level {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ} (ht0 : ∀ i, 0 ≤ t i)
    (ht : ∑ i, t i < 1) : ∃ τ : ℝ, 0 < τ ∧ n * τ ≤ 1 ∧ ∑ i, max (t i) τ = 1 := by
  have hcont : ContinuousOn (fun τ : ℝ => ∑ i, max (t i) τ) (Set.Icc 0 1) := by fun_prop
  have h0 : ∑ i, max (t i) 0 = ∑ i, t i :=
    Finset.sum_congr rfl fun i _ => max_eq_left (ht0 i)
  have h1 : 1 ≤ ∑ i, max (t i) 1 := by
    have : ∑ _i : Fin n, (1 : ℝ) ≤ ∑ i, max (t i) 1 :=
      Finset.sum_le_sum fun i _ => le_max_right _ _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨τ, ⟨hτ0, -⟩, hτ⟩ := intermediate_value_Icc zero_le_one hcont
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by simp only [h0]; exact ht.le, h1⟩)
  simp only at hτ
  refine ⟨τ, lt_of_le_of_ne hτ0 fun h => ?_, ?_, hτ⟩
  · rw [← h, h0] at hτ
    linarith
  · rw [← hτ]
    have : ∑ _i : Fin n, τ ≤ ∑ i, max (t i) τ := Finset.sum_le_sum fun i _ => le_max_right _ _
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

/-- The ends of the chord of the unit sphere through an interior point. -/
theorem exists_ends {c w : E} (hc : ‖c‖ < 1) (hw : w ≠ 0) :
    ∃ s s' : ℝ, 0 < s ∧ s' < 0 ∧ ‖c + s • w‖ = 1 ∧ ‖c + s' • w‖ = 1 := by
  have key : ∀ w : E, w ≠ 0 → ∃ s : ℝ, 0 < s ∧ ‖c + s • w‖ = 1 := by
    intro w hw
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hcont : ContinuousOn (fun s : ℝ => ‖c + s • w‖) (Set.Icc 0 (2 / ‖w‖)) := by fun_prop
    have h1 : 1 ≤ ‖c + (2 / ‖w‖) • w‖ := by
      have h2 := norm_sub_le (c + (2 / ‖w‖) • w) c
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hwn.ne'] at h2
      linarith
    obtain ⟨s, ⟨hs0, -⟩, hs⟩ := intermediate_value_Icc (by positivity) hcont
      (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by simpa using hc.le, h1⟩)
    refine ⟨s, lt_of_le_of_ne hs0 fun h => ?_, hs⟩
    rw [← h] at hs
    simp only [zero_smul, add_zero] at hs
    linarith
  obtain ⟨s, hs, h⟩ := key w hw
  obtain ⟨s', hs', h'⟩ := key (-w) (neg_ne_zero.2 hw)
  exact ⟨s, -s', hs, by linarith, h, by rwa [neg_smul, ← smul_neg]⟩

end Vectors

section Cells

variable {n m : ℕ}

/-- The closed cell with sign vector `ε` of the unit ball cut by the hyperplanes
`⟪a i, x⟫ = b i`. -/
def cell (a : Fin m → Space n) (b : Fin m → ℝ) (ε : Fin m → Bool) : Set (Space n) :=
  {x | ‖x‖ ≤ 1 ∧ ∀ i, if ε i then b i ≤ ⟪a i, x⟫ else ⟪a i, x⟫ ≤ b i}

/-- The sign vector `ε` has a point in the unit ball off the hyperplanes. -/
def Open (a : Fin m → Space n) (b : Fin m → ℝ) (ε : Fin m → Bool) : Prop :=
  ∃ z : Space n, ‖z‖ ≤ 1 ∧ ∀ i, if ε i then b i < ⟪a i, z⟫ else ⟪a i, z⟫ < b i

/-- Each closed cell with a point off the hyperplanes lies in a ball of radius `ρ`. -/
def CellsBounded (a : Fin m → Space n) (b : Fin m → ℝ) (ρ : ℝ) : Prop :=
  ∀ ε : Fin m → Bool, Open a b ε → ∃ y : Space n, cell a b ε ⊆ Metric.closedBall y ρ

/-- A decoder bounds the closed cells. -/
theorem cellsBounded_of_recovers {a : Fin m → Space n} {τ : Fin m → ℝ} {ρ : ℝ}
    (h : Recovers a τ ρ) : CellsBounded a (fun i => -τ i) ρ := by
  obtain ⟨Δ, hΔ⟩ := h
  rintro ε ⟨z, hz, hzε⟩
  refine ⟨Δ ε, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have key : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖(1 - s) • x + s • z - Δ ε‖ ≤ ρ := by
    intro s hs
    have hbits : bits a τ ((1 - s) • x + s • z) = ε := by
      funext i
      have h1 := hx.2 i
      have h2 := hzε i
      have h3 : ⟪a i, (1 - s) • x + s • z⟫ + τ i =
          (1 - s) * (⟪a i, x⟫ + τ i) + s * (⟪a i, z⟫ + τ i) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        ring
      have h0 : 0 ≤ 1 - s := by linarith [hs.2]
      simp only [bits, h3]
      cases hε : ε i
      · simp only [hε, Bool.false_eq_true, if_false] at h1 h2
        rw [decide_eq_false_iff_not, not_le]
        have h4 : (1 - s) * (⟪a i, x⟫ + τ i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
        have h5 : s * (⟪a i, z⟫ + τ i) < 0 := mul_neg_of_pos_of_neg hs.1 (by linarith)
        linarith
      · simp only [hε, if_true] at h1 h2
        rw [decide_eq_true_eq]
        have h4 : 0 ≤ (1 - s) * (⟪a i, x⟫ + τ i) := mul_nonneg h0 (by linarith)
        have h5 : 0 ≤ s * (⟪a i, z⟫ + τ i) := mul_nonneg hs.1.le (by linarith)
        linarith
    have hnorm : ‖(1 - s) • x + s • z‖ ≤ 1 := by
      have h0 : 0 ≤ 1 - s := by linarith [hs.2]
      calc ‖(1 - s) • x + s • z‖ ≤ ‖(1 - s) • x‖ + ‖s • z‖ := norm_add_le _ _
        _ = (1 - s) * ‖x‖ + s * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg hs.1.le]
        _ ≤ (1 - s) * 1 + s * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.1 h0)
          (mul_le_mul_of_nonneg_left hz hs.1.le)
        _ = 1 := by ring
    have := hΔ _ hnorm
    rwa [hbits] at this
  have hcont : Continuous fun s : ℝ => ‖(1 - s) • x + s • z - Δ ε‖ := by fun_prop
  have hlim : Filter.Tendsto (fun s : ℝ => ‖(1 - s) • x + s • z - Δ ε‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖x - Δ ε‖) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using key s hs

/-- The signs of the normals can be chosen so that the centre lies on the same side of all
hyperplanes. -/
theorem exists_flip {a : Fin m → Space n} {b : Fin m → ℝ} {ρ : ℝ} (h : CellsBounded a b ρ) :
    ∃ (a' : Fin m → Space n) (b' : Fin m → ℝ), (∀ i, b' i ≤ 0) ∧
      (∀ x, (∀ i, ⟪a' i, x⟫ = 0) → ∀ i, ⟪a i, x⟫ = 0) ∧ CellsBounded a' b' ρ := by
  classical
  refine ⟨fun i => if b i ≤ 0 then a i else -a i, fun i => if b i ≤ 0 then b i else -b i,
    fun i => ?_, fun x hx i => ?_, fun ε hε => ?_⟩
  · by_cases hb : b i ≤ 0
    · simp only [if_pos hb]
      exact hb
    · simp only [if_neg hb]
      linarith [not_le.1 hb]
  · have := hx i
    by_cases hb : b i ≤ 0
    · simpa only [if_pos hb] using this
    · simp only [if_neg hb, inner_neg_left] at this
      linarith
  · obtain ⟨z, hz, hzε⟩ := hε
    have hopen : Open a b fun i => if b i ≤ 0 then ε i else !ε i := by
      refine ⟨z, hz, fun i => ?_⟩
      have hz2 := hzε i
      by_cases hb : b i ≤ 0
      · simp only [if_pos hb] at hz2 ⊢
        exact hz2
      · simp only [if_neg hb] at hz2 ⊢
        cases hε : ε i
        · simp only [hε, Bool.false_eq_true, if_false, inner_neg_left] at hz2
          simp only [Bool.not_false, if_true]
          linarith
        · simp only [hε, if_true, inner_neg_left] at hz2
          simp only [Bool.not_true, Bool.false_eq_true, if_false]
          linarith
    obtain ⟨y, hy⟩ := h _ hopen
    refine ⟨y, fun x hx => hy ⟨hx.1, fun i => ?_⟩⟩
    have hx2 := hx.2 i
    by_cases hb : b i ≤ 0
    · simp only [if_pos hb] at hx2 ⊢
      exact hx2
    · simp only [if_neg hb] at hx2 ⊢
      cases hε : ε i
      · simp only [hε, Bool.false_eq_true, if_false, inner_neg_left] at hx2
        simp only [Bool.not_false, if_true]
        linarith
      · simp only [hε, if_true, inner_neg_left] at hx2
        simp only [Bool.not_true, Bool.false_eq_true, if_false]
        linarith

theorem mem_cell_true {a : Fin m → Space n} {b : Fin m → ℝ} {x : Space n} (hx : ‖x‖ ≤ 1)
    (h : ∀ i, b i ≤ ⟪a i, x⟫) : x ∈ cell a b fun _ => true :=
  ⟨hx, fun i => by simpa using h i⟩

/-- Two antipodal points of the sphere in a ball of radius `ρ`. -/
theorem one_le_of_antipodal {v y : Space n} {ρ : ℝ} (hv : ‖v‖ = 1) (d1 : ‖v - y‖ ≤ ρ)
    (d2 : ‖-v - y‖ ≤ ρ) : 1 ≤ ρ := by
  have h3 : ‖v - y - (-v - y)‖ ≤ ‖v - y‖ + ‖-v - y‖ := norm_sub_le _ _
  have h4 : v - y - (-v - y) = (2 : ℝ) • v := by rw [two_smul]; abel
  rw [h4, norm_smul, hv, Real.norm_eq_abs, abs_two] at h3
  linarith

/-- If some vector is orthogonal to all normals, the error is at least one. -/
theorem one_le_of_orthogonal {a : Fin m → Space n} {τ : Fin m → ℝ} {ρ : ℝ} (h : Recovers a τ ρ)
    {v : Space n} (hv0 : v ≠ 0) (hv : ∀ i, ⟪a i, v⟫ = 0) : 1 ≤ ρ := by
  obtain ⟨Δ, hΔ⟩ := h
  have h1 : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv0
  have hb : ∀ r : ℝ, bits a τ (r • v) = bits a τ 0 := fun r => by
    funext i
    simp only [bits, real_inner_smul_right, hv i, mul_zero, inner_zero_right]
  have d1 := hΔ (‖v‖⁻¹ • v) h1.le
  have d2 := hΔ (-(‖v‖⁻¹ • v)) (by rw [norm_neg, h1])
  rw [hb] at d1
  rw [← neg_smul, hb, neg_smul] at d2
  exact one_le_of_antipodal h1 d1 d2

/-- Fewer measurements than the dimension. -/
theorem one_le_of_lt (hmn : m < n) {a : Fin m → Space n} {τ : Fin m → ℝ} {ρ : ℝ}
    (h : Recovers a τ ρ) : 1 ≤ ρ := by
  let φ : Space n →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i => (innerSL ℝ (a i)).toLinearMap
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := φ) (by simpa using hmn))
  exact one_le_of_orthogonal h hv0 fun i => congrFun hv i

/-- The lower bound for `n` hyperplanes. -/
theorem lower_bound (hn : 2 ≤ n) {a₀ : Fin n → Space n} {τ : Fin n → ℝ} {ρ : ℝ}
    (hrec : Recovers a₀ τ ρ) : √(1 - 1 / (n : ℝ)) ≤ ρ := by
  classical
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hle1 : √(1 - 1 / (n : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  obtain ⟨a, b, hb, hflip, hρ⟩ := exists_flip (cellsBounded_of_recovers hrec)
  let φ : Space n →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => (innerSL ℝ (a i)).toLinearMap
  have hφ : ∀ x i, φ x i = ⟪a i, x⟫ := fun x i => rfl
  by_cases hker : ∃ v, v ≠ 0 ∧ φ v = 0
  · obtain ⟨v, hv0, hv⟩ := hker
    exact hle1.trans (one_le_of_orthogonal hrec hv0 (hflip v fun i => congrFun hv i))
  push Not at hker
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra h0
    exact hker v h0 hv
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  obtain ⟨c, hc⟩ := hsurj b
  choose w hw using fun i => hsurj (Pi.single i 1)
  have hcb : ∀ i, ⟪a i, c⟫ = b i := fun i => by rw [← hφ, hc]
  have hwb : ∀ i j, ⟪a j, w i⟫ = if j = i then 1 else 0 := fun i j => by
    rw [← hφ, hw, Pi.single_apply]
  have hw0 : ∀ i, w i ≠ 0 := fun i h => by
    have := hwb i i
    rw [h, inner_zero_right, if_pos rfl] at this
    exact zero_ne_one this
  have hcomb : ∀ (r : Fin n → ℝ) (j : Fin n), ⟪a j, ∑ i, r i • w i⟫ = r j := fun r j => by
    rw [inner_sum]
    have : ∀ i, ⟪a j, r i • w i⟫ = if j = i then r j else 0 := fun i => by
      rw [real_inner_smul_right, hwb]
      split_ifs with h
      · rw [h, mul_one]
      · rw [mul_zero]
    simp only [this]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  -- points off the hyperplanes
  have hopen : ∀ (p : Space n) (ε : Fin n → Bool), ‖p‖ < 1 →
      (∀ i, if ε i then b i ≤ ⟪a i, p⟫ else ⟪a i, p⟫ ≤ b i) → Open a b ε := by
    intro p ε hp hpε
    set d : Space n := ∑ i, (if ε i then (1 : ℝ) else -1) • w i with hd
    have hcont : Continuous fun s : ℝ => ‖p + s • d‖ := by fun_prop
    have hlim : Filter.Tendsto (fun s : ℝ => ‖p + s • d‖) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ‖p‖) := by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    obtain ⟨s, hs1, hs2⟩ := ((hlim.eventually (gt_mem_nhds hp)).and self_mem_nhdsWithin).exists
    refine ⟨p + s • d, hs1.le, fun j => ?_⟩
    have h1 : ⟪a j, p + s • d⟫ = ⟪a j, p⟫ + s * (if ε j then 1 else -1) := by
      rw [inner_add_right, real_inner_smul_right, hd, hcomb]
    have h2 := hpε j
    have h3 : 0 < s := hs2
    rw [h1]
    cases hε : ε j
    · simp only [hε, Bool.false_eq_true, if_false] at h2 ⊢
      linarith
    · simp only [hε, if_true] at h2 ⊢
      linarith
  have hopen0 : Open a b fun _ => true :=
    hopen 0 _ (by simp) fun i => by simpa using hb i
  -- the common point outside the open ball
  rcases le_or_gt 1 ‖c‖ with hc1 | hc1
  · have hc0 : 0 < ‖c‖ := by linarith
    have hinv : ‖c‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    have hinv0 : 0 < ‖c‖⁻¹ := inv_pos.2 hc0
    have hv1 : ‖‖c‖⁻¹ • c‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hc0)
    obtain ⟨y, hy⟩ := hρ _ hopen0
    have d1 := hy (mem_cell_true (x := ‖c‖⁻¹ • c) hv1.le fun i => by
      rw [real_inner_smul_right, hcb]
      nlinarith [hb i])
    have d2 := hy (mem_cell_true (x := -(‖c‖⁻¹ • c)) (by rw [norm_neg, hv1]) fun i => by
      rw [inner_neg_right, real_inner_smul_right, hcb]
      nlinarith [hb i])
    rw [Metric.mem_closedBall, dist_eq_norm] at d1 d2
    exact hle1.trans (one_le_of_antipodal hv1 d1 d2)
  -- the ends of the chords
  choose s s' hs hs' hns hns' using fun i => exists_ends hc1 (hw0 i)
  let t : Fin n → ℝ := fun i => -b i / s i
  have ht0 : ∀ i, 0 ≤ t i := fun i => div_nonneg (by linarith [hb i]) (hs i).le
  have hts : ∀ i, t i * s i = -b i := fun i => div_mul_cancel₀ _ (hs i).ne'
  have hsum0 : ∑ i, t i • (s i • w i) = -c := by
    refine hinj (funext fun j => ?_)
    rw [hφ, hφ, inner_sum, inner_neg_right, hcb]
    have : ∀ i, ⟪a j, t i • (s i • w i)⟫ = if j = i then -b j else 0 := fun i => by
      rw [real_inner_smul_right, real_inner_smul_right, hwb, ← mul_assoc, hts]
      split_ifs with h
      · rw [h, mul_one]
      · rw [mul_zero]
    simp only [this]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  -- the ends belong to the cells
  have hend : ∀ (ε : Fin n → Bool) (i : Fin n),
      (if ε i then c + s i • w i else c + s' i • w i) ∈ cell a b ε := by
    intro ε i
    refine ⟨?_, fun j => ?_⟩
    · split_ifs
      · exact (hns i).le
      · exact (hns' i).le
    · have h1 : ∀ r : ℝ, ⟪a j, c + r • w i⟫ = b j + if j = i then r else 0 := fun r => by
        rw [inner_add_right, hcb, real_inner_smul_right, hwb, mul_ite, mul_one, mul_zero]
      by_cases hji : j = i
      · subst hji
        cases hε : ε j
        · simp only [Bool.false_eq_true, if_false, h1, if_true]
          linarith [hs' j]
        · simp only [if_true, h1]
          linarith [hs j]
      · have h2 : ⟪a j, if ε i then c + s i • w i else c + s' i • w i⟫ = b j := by
          split_ifs
          · rw [h1, if_neg hji, add_zero]
          · rw [h1, if_neg hji, add_zero]
        rw [h2]
        simp
  rcases le_or_gt 1 (∑ i, t i) with hT | hT
  · -- the centre lies beyond the simplex
    have hc0 : c ≠ 0 := by
      rintro rfl
      have : ∀ i, b i = 0 := fun i => by rw [← hcb, inner_zero_right]
      have h0 : ∑ i, t i = 0 := Finset.sum_eq_zero fun i _ => by simp [t, this]
      linarith
    have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc0
    obtain ⟨y, hy⟩ := hρ _ hopen0
    set T := ∑ i, t i with hTdef
    set W := T + (T - 1) * ‖c‖ with hW
    have hW1 : 0 < W := by
      have : 0 ≤ (T - 1) * ‖c‖ := mul_nonneg (by linarith) hcn.le
      linarith
    let q : Option (Fin n) → Space n := fun o => o.elim (-(‖c‖⁻¹ • c)) fun i => c + s i • w i
    let wt : Option (Fin n) → ℝ := fun o => o.elim ((T - 1) * ‖c‖ / W) fun i => t i / W
    have hwt0 : ∀ o ∈ Finset.univ, 0 ≤ wt o := by
      intro o _
      rcases o with - | i
      · exact div_nonneg (mul_nonneg (by linarith) hcn.le) hW1.le
      · exact div_nonneg (ht0 i) hW1.le
    have hwt1 : ∑ o, wt o = 1 := by
      rw [Fintype.sum_option]
      simp only [wt, Option.elim_none, Option.elim_some]
      rw [← Finset.sum_div, ← hTdef, ← add_div, div_eq_one_iff_eq hW1.ne', hW]
      ring
    have hq1 : ∀ o ∈ Finset.univ, ‖q o‖ = 1 := by
      intro o _
      rcases o with - | i
      · simp only [q, Option.elim_none]
        rw [norm_neg]
        exact norm_smul_inv_norm (𝕜 := ℝ) hc0
      · exact hns i
    have hqr : ∀ o ∈ Finset.univ, ‖q o - y‖ ≤ ρ := by
      intro o _
      rcases o with - | i
      · have h1 : q none ∈ cell a b fun _ => true := by
          refine mem_cell_true (hq1 none (Finset.mem_univ _)).le fun i => ?_
          simp only [q, Option.elim_none]
          rw [inner_neg_right, real_inner_smul_right, hcb]
          have : 0 < ‖c‖⁻¹ := inv_pos.2 hcn
          nlinarith [hb i]
        have := hy h1
        rwa [Metric.mem_closedBall, dist_eq_norm] at this
      · have := hy (by simpa using hend (fun _ => true) i)
        rwa [Metric.mem_closedBall, dist_eq_norm] at this
    have hsumq : ∑ o, wt o • q o = 0 := by
      rw [Fintype.sum_option]
      simp only [wt, q, Option.elim_none, Option.elim_some]
      have h1 : ∑ i, (t i / W) • (c + s i • w i) = ((T - 1) / W) • c := by
        have h2 : ∀ i, (t i / W) • (c + s i • w i) =
            (1 / W) • (t i • c + t i • (s i • w i)) := fun i => by module
        simp only [h2]
        rw [← Finset.smul_sum, Finset.sum_add_distrib, hsum0, ← Finset.sum_smul, ← hTdef]
        rw [smul_add, smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul]
        congr 1
        ring
      rw [h1, smul_neg, smul_smul]
      have h3 : (T - 1) * ‖c‖ / W * ‖c‖⁻¹ = (T - 1) / W := by field_simp
      rw [h3, neg_add_cancel]
    have hfin := radius_bound hwt0 hwt1 hq1 hqr
    rw [hsumq, norm_zero] at hfin
    have hρ1 : 1 ≤ ρ := by
      have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hqr none (Finset.mem_univ _))
      nlinarith
    exact hle1.trans hρ1
  · -- water filling
    obtain ⟨τ, hτ0, hτn, hτ1⟩ := exists_level (by omega) ht0 hT
    let lam : Fin n → ℝ := fun i => max (t i) τ
    have hlam0 : ∀ i, 0 < lam i := fun i => lt_of_lt_of_le hτ0 (le_max_right _ _)
    let k : Fin n → ℝ := fun i => t i / lam i
    have hk0 : ∀ i, 0 ≤ k i := fun i => div_nonneg (ht0 i) (hlam0 i).le
    have hk1 : ∀ i, k i ≤ 1 := fun i => (div_le_one (hlam0 i)).2 (le_max_left _ _)
    let α : Fin n → ℝ := fun i => (k i * s i - s' i) / (s i - s' i)
    have hd : ∀ i, 0 < s i - s' i := fun i => by linarith [hs i, hs' i]
    have hα0 : ∀ i, 0 ≤ α i := fun i => div_nonneg (by nlinarith [hs i, hs' i, hk0 i]) (hd i).le
    have hα1 : ∀ i, α i ≤ 1 := fun i => (div_le_one (hd i)).2 (by nlinarith [hs i, hk1 i])
    have hμ : ∀ i, α i • (c + s i • w i) + (1 - α i) • (c + s' i • w i) =
        c + (k i * s i) • w i := fun i => by
      have h1 : α i * s i + (1 - α i) * s' i = k i * s i := by
        have h2 : α i * (s i - s' i) = k i * s i - s' i := div_mul_cancel₀ _ (hd i).ne'
        linarith
      rw [← h1]
      module
    obtain ⟨σ, hσ⟩ := exists_choice Finset.univ lam (fun i => c + s i • w i)
      (fun i => c + s' i • w i) α hα0 hα1 hns hns' 0
    simp only [hμ, zero_add] at hσ
    have hmean : ∑ i, lam i • (c + (k i * s i) • w i) = 0 := by
      have h1 : ∀ i, lam i • (c + (k i * s i) • w i) = lam i • c + t i • (s i • w i) := fun i => by
        rw [smul_add, smul_smul, smul_smul]
        congr 2
        have : lam i * k i = t i := mul_div_cancel₀ _ (hlam0 i).ne'
        rw [← mul_assoc, this]
      simp only [h1]
      rw [Finset.sum_add_distrib, hsum0, ← Finset.sum_smul, hτ1, one_smul, add_neg_cancel]
    rw [hmean, norm_zero, zero_pow two_ne_zero, zero_add] at hσ
    have hterm : ∀ i, lam i ^ 2 * (1 - ‖c + (k i * s i) • w i‖ ^ 2) ≤ τ ^ 2 := fun i => by
      rcases le_total τ (t i) with h | h
      · have h1 : lam i = t i := max_eq_left h
        have h2 : k i = 1 := by
          simp only [k]
          rw [h1]
          exact div_self (lt_of_lt_of_le hτ0 h).ne'
        rw [h2, one_mul, hns i]
        nlinarith [sq_nonneg τ]
      · have h1 : lam i = τ := max_eq_right h
        rw [h1]
        nlinarith [sq_nonneg τ, sq_nonneg (τ * ‖c + (k i * s i) • w i‖)]
    have hbound : ‖∑ i, lam i • (if σ i then c + s i • w i else c + s' i • w i)‖ ^ 2 ≤
        1 / (n : ℝ) := by
      refine hσ.trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        le_div_iff₀ (by linarith)]
      have h1 : (n * τ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hτn
      linarith [show (n : ℝ) * τ ^ 2 * n = (n * τ) ^ 2 by ring]
    obtain ⟨y, hy⟩ := hρ σ (hopen c σ hc1 fun i => by rw [hcb]; simp)
    have hfin := radius_bound (t := Finset.univ) (w := lam)
      (q := fun i => if σ i then c + s i • w i else c + s' i • w i) (y := y) (r := ρ)
      (fun i _ => (hlam0 i).le) hτ1 (fun i _ => by
        split_ifs
        · exact hns i
        · exact hns' i) fun i _ => by
          have := hy (hend σ i)
          rwa [Metric.mem_closedBall, dist_eq_norm] at this
    have hρ0' : 0 ≤ ρ := by
      have := hy (hend σ ⟨0, by omega⟩)
      rw [Metric.mem_closedBall] at this
      exact dist_nonneg.trans this
    rw [Real.sqrt_le_left hρ0']
    linarith

/-- The coordinate hyperplanes. -/
theorem upper_bound (hn : 2 ≤ n) : √(1 - 1 / (n : ℝ)) ∈ errors n n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  refine ⟨fun i => EuclideanSpace.single i 1, fun _ => 0,
    fun ε => WithLp.toLp 2 fun i => if ε i then 1 / (n : ℝ) else -(1 / n), fun x hx => ?_⟩
  set ε := bits (fun i => EuclideanSpace.single i 1) (fun _ => 0) x with hεdef
  set y : Space n := WithLp.toLp 2 fun i => if ε i then 1 / (n : ℝ) else -(1 / n) with hydef
  have hy : ‖y‖ ^ 2 = 1 / n := by
    rw [EuclideanSpace.norm_sq_eq]
    have : ∀ i, ‖y i‖ ^ 2 = (1 / (n : ℝ)) ^ 2 := fun i => by
      simp only [hydef]
      rw [Real.norm_eq_abs, sq_abs]
      split_ifs <;> ring
    simp only [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hx2 : ∀ i, ‖x i‖ ^ 2 ≤ n * (x i * y i) := fun i => by
    have h1 : ε i = decide (0 ≤ x i) := by
      simp [hεdef, bits, EuclideanSpace.inner_single_left]
    have h2 : ‖x i‖ ≤ 1 := (PiLp.norm_apply_le x i).trans hx
    rw [Real.norm_eq_abs] at h2 ⊢
    have h3 := abs_le.1 h2
    rw [sq_abs]
    simp only [hydef]
    cases hε : ε i
    · rw [hε, eq_comm, decide_eq_false_iff_not, not_le] at h1
      simp only [Bool.false_eq_true, if_false]
      have : (n : ℝ) * (x i * -(1 / n)) = -x i := by field_simp
      rw [this]
      nlinarith [h3.1]
    · rw [hε, eq_comm, decide_eq_true_eq] at h1
      simp only [if_true]
      have : (n : ℝ) * (x i * (1 / n)) = x i := by field_simp
      rw [this]
      nlinarith [h3.2]
  have hinner : ‖x‖ ^ 2 ≤ n * ⟪x, y⟫ := by
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (hx2 i).trans (le_of_eq ?_)
    simp [mul_comm]
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sub_sq_real, hy]
  have hx1 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have h1 : ‖x‖ ^ 2 / n ≤ ⟪x, y⟫ := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 : ‖x‖ ^ 2 - 2 * (‖x‖ ^ 2 / n) ≤ 1 - 2 / n := by
    have h3 : 0 ≤ (1 - ‖x‖ ^ 2) * (1 - 2 / n) := mul_nonneg (by linarith) (by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hn')
    have h4 : ‖x‖ ^ 2 * (2 / (n : ℝ)) = 2 * (‖x‖ ^ 2 / n) := by ring
    nlinarith
  have h5 : (2 : ℝ) / n = 1 / n + 1 / n := by ring
  linarith

end Cells

/-- The smallest worst-case error of `m ≤ n` one-bit measurements on the unit ball of `ℝⁿ`. -/
theorem main : Statement := by
  intro n hn
  refine ⟨⟨upper_bound hn, ?_⟩, fun m hm => ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, fun x hx => ?_⟩,
    ?_⟩⟩
  · rintro ρ ⟨a, τ, h⟩
    exact lower_bound hn h
  · simpa using hx
  · rintro ρ ⟨a, τ, h⟩
    exact one_le_of_lt hm h

end HyperplaneCells
