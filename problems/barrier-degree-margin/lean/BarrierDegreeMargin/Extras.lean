import BarrierDegreeMargin.Sanity

set_option autoImplicit false

/-!
# Further forms of the theorems

The lower bound solved for the margin, the same bound from the inequalities on the arc alone, the
case of algebraic irrational `lam`, and the explicit value `lam = √2 - 1`.
-/

namespace BarrierDegreeMargin

open Real MvPolynomial

/-- The least margin reached by degree `d`: `exp (-C (d + 1)² log (d + 2)) ≤ δ`. -/
theorem margin_lower {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) (ha1 : a < 1)
    (hirr : Irrational lam) (hL : ¬ Liouville lam) :
    ∃ Cl : ℝ, 0 < Cl ∧ ∀ δ : ℝ, 0 < δ → ∀ B : MvPolynomial (Fin 2) ℝ,
      Separates lam a δ (polyFun B) →
        exp (-(Cl * (B.totalDegree + 1 : ℝ) ^ 2 * log (B.totalDegree + 2))) ≤ δ := by
  obtain ⟨κ, hκ, hκ1, ν, hdio⟩ := exists_diophantine hirr hL
  obtain ⟨Cl, hCl, h⟩ := log_margin_le hl ha ha1 hκ hκ1 hdio
  refine ⟨Cl, hCl, fun δ hδ B hB => ?_⟩
  have h1 := (h δ hδ B hB).2
  rw [one_div, log_inv] at h1
  rw [← le_log_iff_exp_le hδ]
  linarith

/-- Both bounds hold for an exponential barrier of any rate, since it separates. -/
theorem barrier_bounds {lam a : ℝ} (hl : 0 < lam) (hl1 : lam < 1) (ha : 0 < a) (ha1 : a < 1)
    (hirr : Irrational lam) (hL : ¬ Liouville lam) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 3 →
      (∃ B : MvPolynomial (Fin 2) ℝ, IsBarrier lam a δ lam B ∧
        (B.totalDegree : ℝ) ≤ C * log (1 / δ)) ∧
      ∀ (mu : ℝ) (B : MvPolynomial (Fin 2) ℝ), IsBarrier lam a δ mu B →
        c * √(log (1 / δ) / log (log (1 / δ))) ≤ (B.totalDegree : ℝ) := by
  obtain ⟨c, C, hc, hC, h⟩ := main lam a hl hl1 ha ha1 hirr hL
  exact ⟨c, C, hc, hC, fun δ hδ hδ3 => ⟨(h δ hδ hδ3).1, fun _ B hB =>
    (h δ hδ hδ3).2 B (hB.separates hl.le)⟩⟩

/-- The two-sided bound for every algebraic irrational `lam` in `(0, 1)`. -/
theorem main_algebraic {lam a : ℝ} (hl : 0 < lam) (hl1 : lam < 1) (ha : 0 < a) (ha1 : a < 1)
    (hirr : Irrational lam) (halg : IsAlgebraic ℤ lam) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 3 →
      (∃ B : MvPolynomial (Fin 2) ℝ, IsBarrier lam a δ lam B ∧
        (B.totalDegree : ℝ) ≤ C * log (1 / δ)) ∧
      ∀ B : MvPolynomial (Fin 2) ℝ, Separates lam a δ (polyFun B) →
        c * √(log (1 / δ) / log (log (1 / δ))) ≤ (B.totalDegree : ℝ) :=
  main lam a hl hl1 ha ha1 hirr fun h => h.transcendental halg

/-- The explicit margin for `lam = √2 - 1`, where the Diophantine condition has exponent `1`. -/
theorem margin_lower_sqrt_two {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ Cl : ℝ, 0 < Cl ∧ ∀ δ : ℝ, 0 < δ → ∀ B : MvPolynomial (Fin 2) ℝ,
      Separates (√2 - 1) a δ (polyFun B) →
        1 ≤ B.totalDegree ∧
        log (1 / δ) ≤ Cl * (B.totalDegree + 1 : ℝ) ^ 2 * log (B.totalDegree + 2) := by
  have h1 : 1 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  refine log_margin_le (κ := 1 / 4) (ν := 1) (by linarith) ha ha1 (by norm_num)
    (by norm_num) fun i j hj => ?_
  rw [pow_one]
  exact diophantine_sqrt_two_sub_one i j hj

/-- For every irrational `lam > 0` the polynomials of degree at most `d` satisfy the condition of
`StatementClass` on the arc: only the zero polynomial vanishes there. -/
theorem eq_zero_of_arc {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) (ha1 : a < 1)
    (hirr : Irrational lam) (B : MvPolynomial (Fin 2) ℝ)
    (h : ∀ x, a ≤ x → x ≤ 1 → polyFun B (x, x ^ lam) = 0) : B = 0 := by
  by_contra hne
  have hsupp : B.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact fun h0 => hne (support_eq_empty.1 h0)
  obtain ⟨η, hη, hgap⟩ := exists_gap hirr B.totalDegree
  set τ := log (1 / a) / (B.support.card : ℝ) with hτ
  have hcard : (0 : ℝ) < B.support.card := by exact_mod_cast Finset.card_pos.2 hsupp
  have hApos : 0 < log (1 / a) := log_pos (by rw [lt_div_iff₀ ha]; linarith)
  have hτ0 : 0 < τ := div_pos hApos hcard
  obtain ⟨m, hm⟩ := hsupp
  have hT : ∀ m ∈ B.support, expo lam m ≤ (1 + lam) * B.totalDegree := by
    intro m hm
    have h := add_le_totalDegree hm
    have e0 : (m 0 : ℝ) ≤ B.totalDegree := by exact_mod_cast (by omega : m 0 ≤ B.totalDegree)
    have e1 : (m 1 : ℝ) ≤ B.totalDegree := by exact_mod_cast (by omega : m 1 ≤ B.totalDegree)
    unfold expo
    nlinarith
  have hb := abs_coeff_le B.support (fun m => B.coeff m) (fun m => exp (-(τ * expo lam m))) 0
    (τ * exp (-(τ * ((1 + lam) * B.totalDegree))) * η) (by positivity) ?_ ?_ ?_ m hm
  · rw [mul_zero] at hb
    exact (mem_support_iff.1 hm) (abs_nonpos_iff.1 hb)
  · intro i _
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (by linarith [mul_nonneg hτ0.le (expo_nonneg hl.le i)])
  · intro n hn
    have hn' : (n : ℝ) ≤ B.support.card := by exact_mod_cast hn.le
    have hnτ : n * τ ≤ log (1 / a) := by
      rw [hτ, mul_div_assoc', div_le_iff₀ hcard, mul_comm]
      exact mul_le_mul_of_nonneg_left hn' hApos.le
    have hxa : a ≤ exp (-(n * τ)) := by
      rw [one_div, log_inv] at hnτ
      calc a = exp (log a) := (exp_log ha).symm
        _ ≤ _ := exp_le_exp.2 (by linarith)
    have hx1 : exp (-(n * τ)) ≤ 1 := exp_le_one_iff.2 (by
      have : 0 ≤ n * τ := by positivity
      linarith)
    have h0 := h _ hxa hx1
    have e1 := polyFun_arc B lam 1 (exp_pos (-(n * τ)))
    rw [one_mul, h0] at e1
    rw [abs_nonpos_iff, e1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, ← exp_mul, ← exp_nat_mul]
    congr 2
    ring
  · intro i hi j hj hij
    refine le_trans ?_ (exp_gap hτ0.le (hT i hi) (hT j hj))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdi := add_le_totalDegree hi
    have hdj := add_le_totalDegree hj
    have e : expo lam i - expo lam j =
        (((i 0 : ℤ) - j 0 : ℤ) : ℝ) + lam * (((i 1 : ℤ) - j 1 : ℤ) : ℝ) := by
      unfold expo; push_cast; ring
    rw [e]
    refine hgap _ _ (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩) fun h0 => ?_
    rw [Prod.mk.injEq] at h0
    apply hij
    ext k
    fin_cases k
    · change i 0 = j 0
      omega
    · change i 1 = j 1
      omega

end BarrierDegreeMargin
