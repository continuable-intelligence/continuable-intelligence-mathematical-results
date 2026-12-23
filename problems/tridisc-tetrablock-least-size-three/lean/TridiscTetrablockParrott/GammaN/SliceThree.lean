import TridiscTetrablockParrott.GammaN.Slice

/-!
# The order-three Schur condition of the weighted slices of `Γ_n`, `n ≥ 3`

With `n = m + 3` the monomials of weighted degree three are `s₁³`, `s₁ s₂` and `s₃`
(`wdegN_eq_three`), so for a quotient `P / Q` with `P(0) = 0 ≠ Q(0)` the slice through `s` is
`ζ (h₁ + ζ (h₂ + ζ φ₃))` with `h₁ = t₁ s₁`, `h₂ = t₂ s₂ + b s₁²` and
`h₃ = φ₃(0) = t₃ s₃ + c s₁ s₂ + d s₁³` (`t_j = P_{e_j}/Q₀`; `b`, `c`, `d` independent of `s`:
`bN3`, `cN3`, `dN3`). When the slice is defined and bounded by one on the disc the order-three
Schur conditions hold (`slice_schur3`), and `|h₁| < 1` gives `|h₃| ≤ 1 − |h₁|²` (`norm_third_le`).
A bound `a r³ + b r² ≤ 1` for every `r ∈ (0, 1)` passes to `r = 1` (`add_le_one_of_radius`).
-/

set_option autoImplicit false

open MvPolynomial Metric
open scoped ComplexConjugate

namespace TridiscTetrablockParrott.GammaN

/-- Above weighted degree three only `s₁, s₂, s₃` are left. -/
theorem tail_three_zero {m : ℕ} {d : Fin (m + 3) →₀ ℕ} (h : wdegN d ≤ 3) (i : Fin (m + 3))
    (hi : 3 ≤ i.val) : d i = 0 := by
  have hle : (i.val + 1) * d i ≤ wdegN d :=
    Finset.single_le_sum (f := fun j : Fin (m + 3) => (j.val + 1) * d j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ _)
  by_contra hne
  have h1 : 1 ≤ d i := Nat.one_le_iff_ne_zero.2 hne
  nlinarith

theorem eq_of_tail_three {m : ℕ} {d : Fin (m + 3) →₀ ℕ}
    (h : ∀ i : Fin (m + 3), 3 ≤ i.val → d i = 0) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) := by
  ext i
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.ext_iff, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val) with h0 | h0 | h0 | h0
  · have e : i = 0 := Fin.ext h0
    subst e
    simp
  · have e : i = 1 := Fin.ext h0
    subst e
    simp
  · have e : i = 2 := Fin.ext h0
    subst e
    have v2 : (2 : ℕ) % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)
    simp [v2]
  · rw [h i h0]
    have a0 : (0 : ℕ) ≠ i.val := by omega
    have a1 : (1 : ℕ) ≠ i.val := by omega
    have a2 : (2 : ℕ) ≠ i.val := by omega
    simp [a0, a1, a2]

theorem wdegN_le_three {m : ℕ} {d : Fin (m + 3) →₀ ℕ} (h : wdegN d ≤ 3) :
    wdegN d = d 0 + 2 * d 1 + 3 * d 2 := by
  have e := eq_of_tail_three (tail_three_zero h)
  conv_lhs => rw [e]
  rw [wdegN_add, wdegN_add, wdegN_single, wdegN_single, wdegN_single]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- The monomials of weighted degree three are `s₁³`, `s₁ s₂` and `s₃`. -/
theorem wdegN_eq_three {m : ℕ} {d : Fin (m + 3) →₀ ℕ} (h : wdegN d = 3) :
    d = Finsupp.single 0 3 ∨ d = Finsupp.single 0 1 + Finsupp.single 1 1 ∨
      d = Finsupp.single 2 1 := by
  have e := eq_of_tail_three (tail_three_zero (d := d) (by omega))
  have hl := wdegN_le_three (d := d) (by omega)
  rcases (by omega : (d 0 = 3 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 0) ∨
      (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1)) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left
    rw [e, h0, h1, h2, Finsupp.single_zero, Finsupp.single_zero, add_zero, add_zero]
  · right; left
    rw [e, h0, h1, h2, Finsupp.single_zero, add_zero]
  · right; right
    rw [e, h0, h1, h2, Finsupp.single_zero, Finsupp.single_zero, zero_add, zero_add]

theorem prod_pow_pair {k : ℕ} (s : Fin k → ℂ) (i j : Fin k) :
    ∏ l, s l ^ (Finsupp.single i 1 + Finsupp.single j 1 : Fin k →₀ ℕ) l = s i * s j := by
  simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [prod_pow_single, prod_pow_single, pow_one, pow_one]

theorem fin_three_ne (m : ℕ) :
    (0 : Fin (m + 3)) ≠ 1 ∧ (0 : Fin (m + 3)) ≠ 2 ∧ (1 : Fin (m + 3)) ≠ 2 := by
  have v2 : (2 : ℕ) % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := congrArg Fin.val e
    simp at this
  · have := congrArg Fin.val e
    simp [v2] at this
  · have := congrArg Fin.val e
    simp [v2] at this

/-- The coefficient of `X³` of a slice. -/
theorem coeff_slPoly_three {m : ℕ} (F : MvPolynomial (Fin (m + 3)) ℂ) (s : Fin (m + 3) → ℂ) :
    (slPoly F s).coeff 3 = coeff (Finsupp.single 0 3) F * s 0 ^ 3 +
      coeff (Finsupp.single 0 1 + Finsupp.single 1 1) F * (s 0 * s 1) +
        coeff (Finsupp.single 2 1) F * s 2 := by
  obtain ⟨n01, n02, n12⟩ := fin_three_ne m
  have w1 : wdegN (Finsupp.single (0 : Fin (m + 3)) 3) = 3 := by simp [wdegN_single]
  have w2 : wdegN (Finsupp.single (0 : Fin (m + 3)) 1 + Finsupp.single 1 1) = 3 := by
    rw [wdegN_add, wdegN_single, wdegN_single]
    simp
  have w3 : wdegN (Finsupp.single (2 : Fin (m + 3)) 1) = 3 := by simp [wdegN_single]
  have d12 : (Finsupp.single (0 : Fin (m + 3)) 3) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro e
    have := DFunLike.congr_fun e 0
    simp at this
  have d13 : (Finsupp.single (0 : Fin (m + 3)) 3) ≠ Finsupp.single 2 1 := by
    intro e
    have := DFunLike.congr_fun e 0
    simp [n02.symm] at this
  have d23 : (Finsupp.single (0 : Fin (m + 3)) 1 + Finsupp.single 1 1) ≠
      Finsupp.single 2 1 := by
    intro e
    have := DFunLike.congr_fun e 0
    simp [n02.symm] at this
  rw [coeff_slPoly, ← Finset.sum_filter,
    Finset.sum_subset (s₂ := {Finsupp.single 0 3, Finsupp.single 0 1 + Finsupp.single 1 1,
      Finsupp.single 2 1}) ?_ ?_]
  · rw [Finset.sum_insert (by simp [d12, d13]), Finset.sum_pair d23, prod_pow_single,
      prod_pow_single, prod_pow_pair, pow_one]
    ring
  · intro d hd
    rw [Finset.mem_filter] at hd
    rcases wdegN_eq_three hd.2.symm with e | e | e <;> simp [e]
  · intro d hd hnot
    rw [Finset.mem_filter, not_and] at hnot
    have hw : wdegN d = 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with e | e | e <;> rw [e] <;> assumption
    have hns : d ∉ F.support := fun hs => hnot hs hw.symm
    rw [notMem_support_iff.1 hns, zero_mul]

/-! ## The order-three slice condition of a quotient -/

/-- The coefficient `b` of `s₁²` in `h₂`. -/
noncomputable def bN3 {m : ℕ} (P Q : MvPolynomial (Fin (m + 3)) ℂ) : ℂ :=
  (coeff (Finsupp.single 0 2) P - tN P Q 0 * coeff (Finsupp.single 0 1) Q) / coeff 0 Q

/-- The coefficient `c` of `s₁ s₂` in `h₃`. -/
noncomputable def cN3 {m : ℕ} (P Q : MvPolynomial (Fin (m + 3)) ℂ) : ℂ :=
  (coeff (Finsupp.single 0 1 + Finsupp.single 1 1) P - tN P Q 0 * coeff (Finsupp.single 1 1) Q -
    tN P Q 1 * coeff (Finsupp.single 0 1) Q) / coeff 0 Q

/-- The coefficient `d` of `s₁³` in `h₃`. -/
noncomputable def dN3 {m : ℕ} (P Q : MvPolynomial (Fin (m + 3)) ℂ) : ℂ :=
  (coeff (Finsupp.single 0 3) P - tN P Q 0 * coeff (Finsupp.single 0 2) Q -
    bN3 P Q * coeff (Finsupp.single 0 1) Q) / coeff 0 Q

/-- **The order-three slice bound.** If `P(0) = 0 ≠ Q(0)` and the slice of `P / Q` through `s` is
defined and bounded by one on the open disc, then `|h₂| ≤ 1 − |h₁|²` and
`|h₃ (1 − |h₁|²) + h̄₁ h₂²| ≤ (1 − |h₁|²)² − |h₂|²`. -/
theorem slice_schur3 {m : ℕ} {P Q : MvPolynomial (Fin (m + 3)) ℂ} (hP0 : coeff 0 P = 0)
    (hQ0 : coeff 0 Q ≠ 0) {s : Fin (m + 3) → ℂ}
    (hQ : ∀ ζ ∈ ball (0 : ℂ) 1, eval (wactN ζ s) Q ≠ 0)
    (hb : ∀ ζ ∈ ball (0 : ℂ) 1, ‖eval (wactN ζ s) P / eval (wactN ζ s) Q‖ ≤ 1) :
    ‖tN P Q 1 * s 1 + bN3 P Q * s 0 ^ 2‖ ≤ 1 - ‖tN P Q 0 * s 0‖ ^ 2 ∧
      ‖(tN P Q 2 * s 2 + cN3 P Q * (s 0 * s 1) + dN3 P Q * s 0 ^ 3) *
          ((1 - ‖tN P Q 0 * s 0‖ ^ 2 : ℝ) : ℂ) +
        conj (tN P Q 0 * s 0) * (tN P Q 1 * s 1 + bN3 P Q * s 0 ^ 2) ^ 2‖ ≤
        (1 - ‖tN P Q 0 * s 0‖ ^ 2) ^ 2 - ‖tN P Q 1 * s 1 + bN3 P Q * s 0 ^ 2‖ ^ 2 := by
  have c0P : (slPoly P s).coeff 0 = 0 := by rw [coeff_slPoly_zero, hP0]
  have hκ : (slPoly Q s).coeff 0 ≠ 0 := by rw [coeff_slPoly_zero]; exact hQ0
  have hD : ∀ ζ ∈ ball (0 : ℂ) 1, (slPoly Q s).coeff 0 + ζ * ((slPoly Q s).coeff 1 +
      ζ * ((slPoly Q s).coeff 2 + ζ * ((slPoly Q s).coeff 3 +
        ζ * (slPoly Q s).divX.divX.divX.divX.eval ζ))) ≠ 0 := fun ζ hζ => by
    rw [← poly_expand, eval_slPoly]
    exact hQ ζ hζ
  obtain ⟨φ₃, hφ, hφ0, hφe⟩ := Tridisc.quot_expand (π₁ := (slPoly P s).coeff 1)
    (π₂ := (slPoly P s).coeff 2) (π₃ := (slPoly P s).coeff 3) (κ₀ := (slPoly Q s).coeff 0)
    (κ₁ := (slPoly Q s).coeff 1) (κ₂ := (slPoly Q s).coeff 2) (κ₃ := (slPoly Q s).coeff 3)
    (ρN := fun ζ => (slPoly P s).divX.divX.divX.divX.eval ζ)
    (ρD := fun ζ => (slPoly Q s).divX.divX.divX.divX.eval ζ)
    (Polynomial.differentiable (p := _)) (Polynomial.differentiable (p := _)) hκ hD
  have hs := Tridisc.schur_three (h₁ := (slPoly P s).coeff 1 / (slPoly Q s).coeff 0)
    (h₂ := ((slPoly P s).coeff 2 - (slPoly P s).coeff 1 / (slPoly Q s).coeff 0 *
      (slPoly Q s).coeff 1) / (slPoly Q s).coeff 0) hφ fun ζ hζ => by
        rw [← hφe ζ hζ]
        have e := hb ζ hζ
        rw [← eval_slPoly P s ζ, ← eval_slPoly Q s ζ, poly_expand (slPoly P s) ζ,
          poly_expand (slPoly Q s) ζ, c0P, zero_add] at e
        exact e
  rw [hφ0] at hs
  have q1 : (slPoly Q s).coeff 1 = coeff (Finsupp.single 0 1) Q * s 0 :=
    coeff_slPoly_one (m := m + 1) Q s
  have p1 : (slPoly P s).coeff 1 = coeff (Finsupp.single 0 1) P * s 0 :=
    coeff_slPoly_one (m := m + 1) P s
  have q2 : (slPoly Q s).coeff 2 =
      coeff (Finsupp.single 0 2) Q * s 0 ^ 2 + coeff (Finsupp.single 1 1) Q * s 1 :=
    coeff_slPoly_two (m := m + 1) Q s
  have p2 : (slPoly P s).coeff 2 =
      coeff (Finsupp.single 0 2) P * s 0 ^ 2 + coeff (Finsupp.single 1 1) P * s 1 :=
    coeff_slPoly_two (m := m + 1) P s
  rw [p1, p2, q1, q2, coeff_slPoly_three P s, coeff_slPoly_zero Q s] at hs
  have e1 : coeff (Finsupp.single 0 1) P * s 0 / coeff 0 Q = tN P Q 0 * s 0 := by
    simp only [tN]
    ring
  have e2 : (coeff (Finsupp.single 0 2) P * s 0 ^ 2 + coeff (Finsupp.single 1 1) P * s 1 -
      coeff (Finsupp.single 0 1) P * s 0 / coeff 0 Q * (coeff (Finsupp.single 0 1) Q * s 0)) /
        coeff 0 Q = tN P Q 1 * s 1 + bN3 P Q * s 0 ^ 2 := by
    simp only [tN, bN3]
    ring
  have e3 : (coeff (Finsupp.single 0 3) P * s 0 ^ 3 +
      coeff (Finsupp.single 0 1 + Finsupp.single 1 1) P * (s 0 * s 1) +
        coeff (Finsupp.single 2 1) P * s 2 -
      coeff (Finsupp.single 0 1) P * s 0 / coeff 0 Q *
        (coeff (Finsupp.single 0 2) Q * s 0 ^ 2 + coeff (Finsupp.single 1 1) Q * s 1) -
      (coeff (Finsupp.single 0 2) P * s 0 ^ 2 + coeff (Finsupp.single 1 1) P * s 1 -
        coeff (Finsupp.single 0 1) P * s 0 / coeff 0 Q * (coeff (Finsupp.single 0 1) Q * s 0)) /
          coeff 0 Q * (coeff (Finsupp.single 0 1) Q * s 0)) / coeff 0 Q =
      tN P Q 2 * s 2 + cN3 P Q * (s 0 * s 1) + dN3 P Q * s 0 ^ 3 := by
    simp only [tN, bN3, cN3, dN3]
    field_simp
    ring
  rw [e3, e2, e1] at hs
  exact hs

/-- From the order-three Schur conditions with `|h₁| < 1`: `|h₃| ≤ 1 − |h₁|²`. -/
theorem norm_third_le {h₁ h₂ h₃ : ℂ} (h1 : ‖h₁‖ < 1)
    (hs : ‖h₃ * ((1 - ‖h₁‖ ^ 2 : ℝ) : ℂ) + conj h₁ * h₂ ^ 2‖ ≤
      (1 - ‖h₁‖ ^ 2) ^ 2 - ‖h₂‖ ^ 2) : ‖h₃‖ ≤ 1 - ‖h₁‖ ^ 2 := by
  have ha : 0 < 1 - ‖h₁‖ ^ 2 := by nlinarith [norm_nonneg h₁]
  have hn : ‖h₃ * ((1 - ‖h₁‖ ^ 2 : ℝ) : ℂ)‖ = ‖h₃‖ * (1 - ‖h₁‖ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hc : ‖conj h₁ * h₂ ^ 2‖ = ‖h₁‖ * ‖h₂‖ ^ 2 := by
    rw [norm_mul, Complex.norm_conj, norm_pow]
  have ht := norm_sub_le (h₃ * ((1 - ‖h₁‖ ^ 2 : ℝ) : ℂ) + conj h₁ * h₂ ^ 2) (conj h₁ * h₂ ^ 2)
  rw [add_sub_cancel_right, hn, hc] at ht
  have hq : ‖h₁‖ * ‖h₂‖ ^ 2 ≤ ‖h₂‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) h1.le
  have key : ‖h₃‖ * (1 - ‖h₁‖ ^ 2) ≤ (1 - ‖h₁‖ ^ 2) * (1 - ‖h₁‖ ^ 2) := by nlinarith
  exact le_of_mul_le_mul_right key ha

/-- A bound `a r³ + b r² ≤ 1` on `(0, 1)` holds at `r = 1`. -/
theorem add_le_one_of_radius {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ r : ℝ, 0 < r → r < 1 → a * r ^ 3 + b * r ^ 2 ≤ 1) : a + b ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  set ε := a + b - 1 with hε
  have hε0 : 0 < ε := by linarith
  set K := 3 * (a + b) + ε + 1 with hK
  have hK0 : 0 < K := by positivity
  set δ := ε / K with hδ
  have hδ0 : 0 < δ := div_pos hε0 hK0
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one hK0]
    linarith
  have hδK : δ * K = ε := by
    rw [hδ]
    field_simp
  have h3 : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by nlinarith [sq_nonneg δ]
  have h2 : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith [sq_nonneg δ]
  have hr := h (1 - δ) (by linarith) (by linarith)
  have hA : a * (1 - 3 * δ) ≤ a * (1 - δ) ^ 3 := mul_le_mul_of_nonneg_left h3 ha
  have hB : b * (1 - 2 * δ) ≤ b * (1 - δ) ^ 2 := mul_le_mul_of_nonneg_left h2 hb
  have hlow : 3 * δ * (a + b) < ε := by
    have : 3 * δ * (a + b) < δ * K := by
      rw [hK]
      nlinarith
    linarith
  nlinarith

end TridiscTetrablockParrott.GammaN
