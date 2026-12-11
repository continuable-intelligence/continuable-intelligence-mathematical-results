import Mathlib

set_option autoImplicit false

/-!
# Sums with signs

The number of choices of signs for which `|∑ ε_q a_q| ≥ t` is at most `4 exp(-t² / (4 s))` times
the number of all choices, if `∑ |a_q|² ≤ s`.
-/

namespace TriangularLimit

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign as a real number. -/
def sg (ε : ι → ℤˣ) (i : ι) : ℝ := ((ε i : ℤ) : ℝ)

omit [Fintype ι] [DecidableEq ι] in
theorem sg_sq (ε : ι → ℤˣ) (i : ι) : sg ε i * sg ε i = 1 := by
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [sg, h]

/-- The number of all choices of signs. -/
noncomputable def cardSigns (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ :=
  (Fintype.card (ι → ℤˣ) : ℝ)

theorem cardSigns_eq : cardSigns ι = 2 ^ Fintype.card ι := by
  rw [cardSigns, Fintype.card_fun, Fintype.card_units_int]
  push_cast
  rfl

theorem cardSigns_pos : 0 < cardSigns ι := by
  rw [cardSigns_eq]
  positivity

/-- The exponential moment. -/
theorem sum_exp (a : ι → ℝ) (l : ℝ) :
    ∑ ε : ι → ℤˣ, Real.exp (l * ∑ i, sg ε i * a i) = ∏ i, (2 * Real.cosh (l * a i)) := by
  have h1 : ∀ i, 2 * Real.cosh (l * a i) = ∑ s : ℤˣ, Real.exp (l * (((s : ℤ) : ℝ) * a i)) :=
    fun i => by
      have : (univ : Finset ℤˣ) = {1, -1} := rfl
      rw [this, sum_pair (by decide), Real.cosh_eq]
      simp
      ring
  simp_rw [h1]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun ε _ => ?_
  rw [mul_sum, Real.exp_sum]
  rfl

theorem sum_exp_le (a : ι → ℝ) (l : ℝ) {s : ℝ} (hs : ∑ i, a i ^ 2 ≤ s) :
    ∑ ε : ι → ℤˣ, Real.exp (l * ∑ i, sg ε i * a i) ≤
      cardSigns ι * Real.exp (l ^ 2 * s / 2) := by
  rw [sum_exp, prod_mul_distrib, prod_const, card_univ, cardSigns_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∏ i, Real.cosh (l * a i) ≤ ∏ i, Real.exp ((l * a i) ^ 2 / 2) :=
        prod_le_prod (fun i _ => (Real.cosh_pos _).le) fun i _ => Real.cosh_le_exp_half_sq _
    _ = Real.exp (∑ i, (l * a i) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (l ^ 2 * s / 2) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : ∑ i, (l * a i) ^ 2 / 2 = l ^ 2 / 2 * ∑ i, a i ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
        rw [h1]
        have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ l ^ 2 / 2)
        linarith

/-- One-sided tail. -/
theorem card_le (a : ι → ℝ) {s t : ℝ} (hs0 : 0 < s) (ht : 0 ≤ t) (hs : ∑ i, a i ^ 2 ≤ s) :
    ((univ.filter fun ε : ι → ℤˣ => t ≤ ∑ i, sg ε i * a i).card : ℝ) ≤
      cardSigns ι * Real.exp (-(t ^ 2 / (2 * s))) := by
  set F := univ.filter fun ε : ι → ℤˣ => t ≤ ∑ i, sg ε i * a i with hF
  have h1 : (F.card : ℝ) * Real.exp (t / s * t) ≤
      ∑ ε : ι → ℤˣ, Real.exp (t / s * ∑ i, sg ε i * a i) := by
    calc (F.card : ℝ) * Real.exp (t / s * t) = ∑ ε ∈ F, Real.exp (t / s * t) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ε ∈ F, Real.exp (t / s * ∑ i, sg ε i * a i) := by
          refine sum_le_sum fun ε hε => Real.exp_le_exp.2 ?_
          exact mul_le_mul_of_nonneg_left (mem_filter.1 hε).2 (by positivity)
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun ε => (Real.exp_pos _).le
  have h2 := h1.trans (sum_exp_le a (t / s) hs)
  have h3 : cardSigns ι * Real.exp ((t / s) ^ 2 * s / 2) =
      cardSigns ι * Real.exp (-(t ^ 2 / (2 * s))) * Real.exp (t / s * t) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [h3] at h2
  exact le_of_mul_le_mul_right h2 (Real.exp_pos _)

/-- Two-sided tail for real coefficients. -/
theorem card_abs_le (a : ι → ℝ) {s t : ℝ} (hs0 : 0 < s) (ht : 0 ≤ t) (hs : ∑ i, a i ^ 2 ≤ s) :
    ((univ.filter fun ε : ι → ℤˣ => t ≤ |∑ i, sg ε i * a i|).card : ℝ) ≤
      2 * (cardSigns ι * Real.exp (-(t ^ 2 / (2 * s)))) := by
  have h1 := card_le a hs0 ht hs
  have h2 := card_le (fun i => -a i) hs0 ht (by simpa using hs)
  have hsub : (univ.filter fun ε : ι → ℤˣ => t ≤ |∑ i, sg ε i * a i|) ⊆
      (univ.filter fun ε : ι → ℤˣ => t ≤ ∑ i, sg ε i * a i) ∪
        (univ.filter fun ε : ι → ℤˣ => t ≤ ∑ i, sg ε i * -a i) := fun ε hε => by
    rw [mem_filter] at hε
    rw [mem_union, mem_filter, mem_filter]
    rcases le_abs.1 hε.2 with h | h
    · exact Or.inl ⟨mem_univ _, h⟩
    · refine Or.inr ⟨mem_univ _, ?_⟩
      simpa using h
  have h3 : ((univ.filter fun ε : ι → ℤˣ => t ≤ |∑ i, sg ε i * a i|).card : ℝ) ≤
      ((univ.filter fun ε : ι → ℤˣ => t ≤ ∑ i, sg ε i * a i).card : ℝ) +
        ((univ.filter fun ε : ι → ℤˣ => t ≤ ∑ i, sg ε i * -a i).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith

/-- The tail for complex coefficients. -/
theorem card_norm_le (a : ι → ℂ) {s t : ℝ} (hs0 : 0 < s) (ht : 0 ≤ t) (hs : ∑ i, ‖a i‖ ^ 2 ≤ s) :
    ((univ.filter fun ε : ι → ℤˣ => t ≤ ‖∑ i, (sg ε i : ℂ) * a i‖).card : ℝ) ≤
      4 * (cardSigns ι * Real.exp (-(t ^ 2 / (4 * s)))) := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : ∑ i, (a i).re ^ 2 ≤ s := le_trans (sum_le_sum fun i _ => by
    rw [hsq]; linarith [sq_nonneg (a i).im]) hs
  have him : ∑ i, (a i).im ^ 2 ≤ s := le_trans (sum_le_sum fun i _ => by
    rw [hsq]; linarith [sq_nonneg (a i).re]) hs
  have ht' : 0 ≤ t / √2 := by positivity
  have h1 := card_abs_le (fun i => (a i).re) hs0 ht' hre
  have h2 := card_abs_le (fun i => (a i).im) hs0 ht' him
  have hexp : (t / √2) ^ 2 / (2 * s) = t ^ 2 / (4 * s) := by
    rw [div_pow, Real.sq_sqrt (by norm_num), div_div]
    ring_nf
  rw [hexp] at h1 h2
  have hRe : ∀ ε : ι → ℤˣ, (∑ i, (sg ε i : ℂ) * a i).re = ∑ i, sg ε i * (a i).re := fun ε => by
    rw [Complex.re_sum]
    exact sum_congr rfl fun i _ => Complex.re_ofReal_mul _ _
  have hIm : ∀ ε : ι → ℤˣ, (∑ i, (sg ε i : ℂ) * a i).im = ∑ i, sg ε i * (a i).im := fun ε => by
    rw [Complex.im_sum]
    exact sum_congr rfl fun i _ => Complex.im_ofReal_mul _ _
  have hsub : (univ.filter fun ε : ι → ℤˣ => t ≤ ‖∑ i, (sg ε i : ℂ) * a i‖) ⊆
      (univ.filter fun ε : ι → ℤˣ => t / √2 ≤ |∑ i, sg ε i * (a i).re|) ∪
        (univ.filter fun ε : ι → ℤˣ => t / √2 ≤ |∑ i, sg ε i * (a i).im|) := fun ε hε => by
    rw [mem_filter] at hε
    rw [mem_union, mem_filter, mem_filter]
    by_contra hcon
    push Not at hcon
    have h3 := hcon.1 (mem_univ _)
    have h4 := hcon.2 (mem_univ _)
    rw [← hRe] at h3
    rw [← hIm] at h4
    set z := ∑ i, (sg ε i : ℂ) * a i
    have h5 : z.re ^ 2 < (t / √2) ^ 2 := by
      rw [← sq_abs z.re]; exact pow_lt_pow_left₀ h3 (abs_nonneg _) two_ne_zero
    have h6 : z.im ^ 2 < (t / √2) ^ 2 := by
      rw [← sq_abs z.im]; exact pow_lt_pow_left₀ h4 (abs_nonneg _) two_ne_zero
    have h7 : (t / √2) ^ 2 = t ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
    have h8 : t ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ ht hε.2 2
    rw [hsq] at h8
    linarith
  have h3 : ((univ.filter fun ε : ι → ℤˣ => t ≤ ‖∑ i, (sg ε i : ℂ) * a i‖).card : ℝ) ≤
      ((univ.filter fun ε : ι → ℤˣ => t / √2 ≤ |∑ i, sg ε i * (a i).re|).card : ℝ) +
        ((univ.filter fun ε : ι → ℤˣ => t / √2 ≤ |∑ i, sg ε i * (a i).im|).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith

end TriangularLimit
