import BlockJacobi.Partial

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# The inequality for graded contractions

`S` raises the level by one and is a contraction, `W` preserves the level. The eigenvalues above `2`
of a form bounded by `S + S* + W W*` satisfy `∑ (E² - 4)^{1/2} ≤ ∑ |W_ir|²`.
-/

namespace BlockJacobi

open Finset Matrix
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Birman-Schwinger matrix. -/
noncomputable def bs (S : Matrix ι ι ℂ) (W : Matrix ι κ ℂ) (n : ℕ) (μ : ℝ) : Matrix κ κ ℂ :=
  Wᴴ * poisson S n μ * W

theorem isHermitian_bs (S : Matrix ι ι ℂ) (W : Matrix ι κ ℂ) (n : ℕ) (μ : ℝ) :
    (bs S W n μ).IsHermitian :=
  isHermitian_conjTranspose_mul_mul W (isHermitian_poisson S n μ)

section

variable {S : Matrix ι ι ℂ} {W : Matrix ι κ ℂ} {ℓ : ι → ℕ} {ℓ' : κ → ℕ} {n n' : ℕ}

theorem bs_apply (S : Matrix ι ι ℂ) (W : Matrix ι κ ℂ) (n : ℕ) (μ : ℝ) (r t : κ) :
    bs S W n μ r t = ∑ j, ∑ i, star (W i r) * poisson S n μ i j * W j t := by
  simp only [bs, mul_apply, conjTranspose_apply, sum_mul]

theorem bs_multiplier (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1)
    (hW : ∀ i r, W i r ≠ 0 → ℓ i = ℓ' r) (ρ ν : ℝ) :
    bs S W n (ρ * ν) = (multiplier ℓ' ρ).hadamard (bs S W n ν) := by
  ext r t
  rw [hadamard_apply, bs_apply, bs_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : W i r = 0
  · simp [h1]
  by_cases h2 : W j t = 0
  · simp [h2]
  rw [poisson_multiplier hS, hadamard_apply]
  simp only [multiplier, of_apply, hW i r h1, hW j t h2]
  ring

theorem trace_bs (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1) (hn : ∀ i, ℓ i < n)
    (hW : ∀ i r, W i r ≠ 0 → ℓ i = ℓ' r) (μ : ℝ) :
    ((bs S W n μ).trace).re = ∑ r, ∑ i, ‖W i r‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [diag_apply, bs_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h2 : W j r = 0
  · simp [h2]
  have h : ∀ i, star (W i r) * poisson S n μ i j * W j r =
      if i = j then star (W j r) * W j r else 0 := by
    intro i
    by_cases h1 : W i r = 0
    · by_cases hij : i = j
      · subst hij; simp [h1]
      · simp [h1, hij]
    rw [poisson_level hS hn μ ((hW i r h1).trans (hW j r h2).symm)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [sum_congr rfl fun i _ => h i, sum_ite_eq' univ j, if_pos (mem_univ _), Complex.star_def,
    mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem posSemidef_bs (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1) (hn : ∀ i, ℓ i < n)
    (hc : ∀ z, ‖act Sᴴ z‖ ≤ ‖z‖) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    (bs S W n μ).PosSemidef :=
  (posSemidef_poisson (pow_eq_zero_of_graded hS hn) hc h0 h1).conjTranspose_mul_mul_same W

theorem above_bs_mono (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1)
    (hW : ∀ i r, W i r ≠ 0 → ℓ i = ℓ' r) (hn' : ∀ r, ℓ' r < n') {μ ν : ℝ} (h0 : 0 < μ)
    (h1 : μ ≤ ν) (c : ℝ) :
    above (isHermitian_bs S W n μ) c ≤ above (isHermitian_bs S W n ν) c := by
  have hν : 0 < ν := h0.trans_le h1
  have key := bs_multiplier (n := n) hS hW (μ / ν) ν
  rw [div_mul_cancel₀ _ hν.ne'] at key
  have hH : ((multiplier ℓ' (μ / ν)).hadamard (bs S W n ν)).IsHermitian := by
    rw [← key]; exact isHermitian_bs S W n μ
  have h := above_hadamard_le (isHermitian_bs S W n ν)
    (posSemidef_multiplier ℓ' hn' (div_pos h0 hν) ((div_le_one hν).mpr h1))
    (fun i => by simp [multiplier]) hH c
  simpa only [← key] using h

theorem two_lt {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : 2 < m + 1 / m := by
  have : m + 1 / m - 2 = (1 - m) ^ 2 / m := by field_simp; ring
  have : 0 < (1 - m) ^ 2 / m := div_pos (pow_pos (by linarith) 2) h0
  linarith

/-- The Birman-Schwinger principle in variational form. -/
theorem birman_schwinger (hn : S ^ n = 0) (hc : ∀ z, ‖act Sᴴ z‖ ≤ ‖z‖) {m : ℝ} (h0 : 0 < m)
    (h1 : m < 1) {y : EuclideanSpace ℂ ι} (hy : y ≠ 0)
    (h : (m + 1 / m) * ‖y‖ ^ 2 ≤ 2 * (inner ℂ (act Sᴴ y) y).re + ‖act Wᴴ y‖ ^ 2) :
    act Wᴴ y ≠ 0 ∧ (1 / m - m) * ‖act Wᴴ y‖ ^ 2 ≤
      (inner ℂ (act Wᴴ y) (act (bs S W n m) (act Wᴴ y))).re := by
  set φ := act Wᴴ y with hφ
  constructor
  · intro h2
    rw [h2, norm_zero] at h
    have h3 : (inner ℂ (act Sᴴ y) y).re ≤ ‖y‖ * ‖y‖ :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hc y) (norm_nonneg _)))
    have h4 := two_lt h0 h1
    have h5 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    nlinarith [mul_pos h5 h5]
  · have h2 := poisson_variational hn hc h0 h1 (act W φ) y
    have h3 : (inner ℂ (act W φ) y).re = ‖φ‖ ^ 2 := by
      rw [inner_act', ← hφ]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) φ
    have h4 : inner ℂ (act W φ) (act (poisson S n m) (act W φ)) =
        inner ℂ φ (act (bs S W n m) φ) := by
      rw [inner_act', act_act, act_act, bs]
    rw [h3, h4] at h2
    refine le_trans (mul_le_mul_of_nonneg_left (by linarith) ?_) h2
    have : 1 < 1 / m := by rw [lt_div_iff₀ h0]; linarith
    linarith

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Extension by zero. -/
def extend (t : Finset σ) : (t → ℂ) →ₗ[ℂ] (σ → ℂ) where
  toFun α i := if h : i ∈ t then α ⟨i, h⟩ else 0
  map_add' α β := by ext i; by_cases h : i ∈ t <;> simp [h]
  map_smul' c α := by ext i; by_cases h : i ∈ t <;> simp [h]

theorem extend_ne_zero (t : Finset σ) {α : t → ℂ} (hα : α ≠ 0) : extend t α ≠ 0 := by
  intro h
  apply hα
  ext i
  have := congrFun h i.1
  simpa [extend] using this

theorem partial_sums (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1) (hn : ∀ i, ℓ i < n)
    (hc : ∀ z, ‖act Sᴴ z‖ ≤ ‖z‖) (hW : ∀ i r, W i r ≠ 0 → ℓ i = ℓ' r) (hn' : ∀ r, ℓ' r < n')
    (μ : σ → ℝ) (hμ0 : ∀ i, 0 < μ i) (hμ1 : ∀ i, μ i < 1)
    (f : (σ → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ι) (hf0 : ∀ α, α ≠ 0 → f α ≠ 0)
    (hf : ∀ α : σ → ℂ, ∀ a, (∀ i, α i ≠ 0 → μ i ≤ μ a) →
      (μ a + 1 / μ a) * ‖f α‖ ^ 2 ≤
        2 * (inner ℂ (act Sᴴ (f α)) (f α)).re + ‖act Wᴴ (f α)‖ ^ 2)
    (s : Finset σ) : ∀ m c : ℝ, (∀ i ∈ s, μ i ≤ m) → c ≤ 1 / m - m →
      ∑ i ∈ s, (1 / μ i - μ i - c) ≤ above (isHermitian_bs S W n m) c := by
  induction s using Finset.induction_on_max_value μ with
  | empty =>
    intro m c _ _
    rw [sum_empty]
    exact sum_nonneg fun i _ => le_max_right _ _
  | insert a s ha hmax ih =>
    intro m c hm hcm
    have ham : μ a ≤ m := hm a (mem_insert_self a s)
    have hγ : c ≤ 1 / μ a - μ a := by
      have := one_div_le_one_div_of_le (hμ0 a) ham
      linarith
    refine le_trans ?_ (above_bs_mono hS hW hn' (hμ0 a) ham c)
    have hcard : #(insert a s) ≤
        #{i | 1 / μ a - μ a ≤ (isHermitian_bs S W n (μ a)).eigenvalues i} := by
      rw [← Fintype.card_coe]
      refine card_le_of_form (isHermitian_bs S W n (μ a))
        ({ toFun := act Wᴴ, map_add' := act_add _, map_smul' := act_smul _ } ∘ₗ f ∘ₗ
          extend (insert a s)) fun α hα => ?_
      refine birman_schwinger (pow_eq_zero_of_graded hS hn) hc (hμ0 a) (hμ1 a)
        (hf0 _ (extend_ne_zero _ hα)) (hf _ a fun i hi => ?_)
      have his : i ∈ insert a s := by
        by_contra h
        exact hi (by simp only [extend, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h])
      rcases mem_insert.mp his with rfl | his
      · exact le_rfl
      · exact hmax i his
    have h1 := above_add_le (isHermitian_bs S W n (μ a)) hγ hcard
    have h2 := ih (μ a) (1 / μ a - μ a) hmax le_rfl
    have h3 : ∑ i ∈ insert a s, (1 / μ i - μ i - c) =
        ∑ i ∈ s, (1 / μ i - μ i - (1 / μ a - μ a)) +
          #(insert a s) * (1 / μ a - μ a - c) := by
      rw [sum_insert ha, card_insert_of_notMem ha]
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
      push_cast
      ring
    linarith

end

/-! ## The parameter of an energy -/

/-- The `μ < 1` with `μ + 1/μ = E`. -/
noncomputable def root (E : ℝ) : ℝ := (E - √(E ^ 2 - 4)) / 2

theorem root_spec {E : ℝ} (hE : 2 < E) :
    0 < root E ∧ root E < 1 ∧ root E + 1 / root E = E ∧ 1 / root E - root E = √(E ^ 2 - 4) := by
  have h4 : 0 < E ^ 2 - 4 := by nlinarith
  have hs := Real.sq_sqrt h4.le
  have hs0 := Real.sqrt_pos.mpr h4
  set s := √(E ^ 2 - 4) with hsdef
  have h1 : s < E := by nlinarith
  have h2 : E - 2 < s := by nlinarith
  have hr : root E = (E - s) / 2 := rfl
  have h0 : 0 < root E := by rw [hr]; linarith
  have hinv : 1 / root E = (E + s) / 2 := by
    rw [div_eq_iff h0.ne', hr]
    nlinarith
  refine ⟨h0, by rw [hr]; linarith, ?_, ?_⟩
  · rw [hinv, hr]; ring
  · rw [hinv, hr]; ring

theorem root_le {E E' : ℝ} (hE : 2 < E) (hE' : 2 < E') (h : root E ≤ root E') : E' ≤ E := by
  obtain ⟨a0, a1, a2, -⟩ := root_spec hE
  obtain ⟨b0, b1, b2, -⟩ := root_spec hE'
  have key : E - E' = (root E' - root E) * (1 - root E * root E') / (root E * root E') := by
    conv_lhs => rw [← a2, ← b2]
    have ha := a0.ne'
    have hb := b0.ne'
    generalize root E = x at *
    generalize root E' = y at *
    field_simp
    ring
  have : 0 ≤ (root E' - root E) * (1 - root E * root E') / (root E * root E') := by
    refine div_nonneg (mul_nonneg (by linarith) ?_) (mul_pos a0 b0).le
    nlinarith
  linarith

variable {S : Matrix ι ι ℂ} {W : Matrix ι κ ℂ} {ℓ : ι → ℕ} {ℓ' : κ → ℕ} {n n' : ℕ}
  {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The inequality for graded contractions. The vectors `f α` need not be eigenvectors; on the span
of those with `E i ≥ e` the form of `S + S* + W W*` is at least `e`. -/
theorem core (hS : ∀ i j, S i j ≠ 0 → ℓ j = ℓ i + 1) (hn : ∀ i, ℓ i < n)
    (hc : ∀ z, ‖act Sᴴ z‖ ≤ ‖z‖) (hW : ∀ i r, W i r ≠ 0 → ℓ i = ℓ' r) (hn' : ∀ r, ℓ' r < n')
    (E : σ → ℝ) (hE : ∀ i, 2 < E i)
    (f : (σ → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ι) (hf0 : ∀ α, α ≠ 0 → f α ≠ 0)
    (hf : ∀ α : σ → ℂ, ∀ a, (∀ i, α i ≠ 0 → E a ≤ E i) →
      E a * ‖f α‖ ^ 2 ≤ 2 * (inner ℂ (act Sᴴ (f α)) (f α)).re + ‖act Wᴴ (f α)‖ ^ 2) :
    ∑ i, √(E i ^ 2 - 4) ≤ ∑ r, ∑ i, ‖W i r‖ ^ 2 := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · rw [univ_eq_empty, sum_empty]
    positivity
  obtain ⟨a, -, ha⟩ := exists_max_image (univ : Finset σ) (fun i => root (E i)) univ_nonempty
  obtain ⟨h0, h1, -, h3⟩ := root_spec (hE a)
  have h := partial_sums hS hn hc hW hn' (fun i => root (E i)) (fun i => (root_spec (hE i)).1)
    (fun i => (root_spec (hE i)).2.1) f hf0 (fun α b hb => by
      rw [(root_spec (hE b)).2.2.1]
      exact hf α b fun i hi => root_le (hE i) (hE b) (hb i hi)) univ (root (E a)) 0
    (fun i hi => ha i hi) (by rw [h3]; positivity)
  rw [above_zero (posSemidef_bs hS hn hc h0.le h1.le), trace_bs hS hn hW] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
  rw [(root_spec (hE i)).2.2.2, sub_zero]

end BlockJacobi
