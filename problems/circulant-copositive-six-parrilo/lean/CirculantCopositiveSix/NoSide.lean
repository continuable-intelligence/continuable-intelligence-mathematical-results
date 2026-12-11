import CirculantCopositiveSix.Sanity

/-!
# A zero-pattern obstruction at level `r = 0` on the T-type curve

For `t : ℝ` put `ttype t = circ(1, -t, 2t² - 1, -(4t³ - 3t), 2t² - 1, -t)`, i.e. the entries are
`cos(d (π - θ))`, `d` the cyclic distance, `t = cos θ`. With `g_s = e_s + 2t e_{s+1} + e_{s+2}`
(indices in `ℤ/6`) every vector `x` with `x ∘ x = g_s` is a zero of the form
`p_M = (x ∘ x)ᵀ M (x ∘ x)` (`eval_pt`).

`ttype_not_mem_parrilo_zero`: for `0 ≤ t`, `t ≠ 1/2`, `t ≠ 1`, the matrix `ttype t` is not in
`K_6^(0)`. Proof (the Horn argument of the package `copositive-hierarchy-strictness`, with a
circulant system in place of the odd cycle): if `p_M = ∑ q_k²`, each `q_k` is a quadratic
form vanishing at these zeros; the
parallelogram law gives `D_s + 2t D_{s+1} + D_{s+2} = 0` for `D_i = q_k(e_i)`, and the matrix
`circ(1, 2t, 1, 0, 0, 0)` is invertible (determinant `-4 (t² - 1)(4t² - 1)²`), so `q_k(e_0) = 0`,
while `p_M(e_0) = 1`.

The copositivity of `ttype t` is not used and not proved here. At `t = 1` the matrix is the
alternating matrix and at `t = 1/2` the PSD vertex `circ(1, -1/2, -1/2, 1, -1/2, -1/2)`, both in
`K_6^(0)`, so the two excluded values are needed.

The lemmas `coeff_of_sq_le`, `coeff_line`, `eval_line`, `isHomogeneous_of_sq_le` are copied from
the package `copositive-hierarchy-strictness` (`Closed.lean`), `parallelogram` from its
`HornExclusion.lean`.
-/

set_option autoImplicit false

namespace CirculantCopositiveSix

namespace NoSide

open MvPolynomial Filter

/-- A univariate polynomial bounded by `c * t ^ (2 * d)` is a monomial of degree `d`. -/
theorem coeff_of_sq_le (d : ℕ) : ∀ (p : Polynomial ℝ) (c : ℝ),
    (∀ t, p.eval t ^ 2 ≤ c * t ^ (2 * d)) → ∀ k, k ≠ d → p.coeff k = 0 := by
  induction d with
  | zero =>
    intro p c h k hk
    have hb : IsBoundedUnder (· ≤ ·) atTop fun x => |p.eval x| :=
      ⟨Real.sqrt c, eventually_map.mpr (Eventually.of_forall fun t =>
        Real.abs_le_sqrt (by simpa using h t))⟩
    have hd := Polynomial.isBoundedUnder_abs_atTop_iff p |>.1 hb
    rw [Polynomial.eq_C_of_degree_le_zero hd, Polynomial.coeff_C, if_neg hk]
  | succ d ih =>
    intro p c h k hk
    have h0 : p.eval 0 = 0 := by
      have := h 0
      rw [zero_pow (by omega), mul_zero] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    obtain ⟨q, rfl⟩ : Polynomial.X ∣ p := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, h0]
    have hq : ∀ t, q.eval t ^ 2 ≤ c * t ^ (2 * d) := by
      have hcl : IsClosed {t : ℝ | q.eval t ^ 2 ≤ c * t ^ (2 * d)} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have hsub : ({0}ᶜ : Set ℝ) ⊆ {t : ℝ | q.eval t ^ 2 ≤ c * t ^ (2 * d)} := by
        intro t ht
        have ht' : t ≠ 0 := ht
        have := h t
        simp only [Polynomial.eval_mul, Polynomial.eval_X] at this
        have h2 : 0 < t ^ 2 := by positivity
        refine le_of_mul_le_mul_left ?_ h2
        calc t ^ 2 * q.eval t ^ 2 = (t * q.eval t) ^ 2 := by ring
          _ ≤ c * t ^ (2 * (d + 1)) := this
          _ = t ^ 2 * (c * t ^ (2 * d)) := by ring
      intro t
      have hd : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
      exact hcl.closure_subset_iff.2 hsub (hd t)
    cases k with
    | zero => simp
    | succ k => rw [Polynomial.coeff_X_mul]; exact ih q c hq k (by omega)

/-- Restriction to the line through `x`; its coefficients are the homogeneous components. -/
theorem coeff_line {n : ℕ} (x : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    (aeval (fun i => Polynomial.C (x i) * Polynomial.X) f).coeff k =
      eval x (homogeneousComponent k f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]
  | monomial m a =>
    have h1 : (aeval (fun i => Polynomial.C (x i) * Polynomial.X) (monomial m a) : Polynomial ℝ) =
        Polynomial.C (a * ∏ i, x i ^ m i) * Polynomial.X ^ (∑ i, m i) := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Polynomial.algebraMap_eq]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
        map_pow]
      ring
    have h2 : m.degree = ∑ i, m i := Finsupp.degree_eq_sum m
    have h3 : (monomial m a : MvPolynomial (Fin n) ℝ).IsHomogeneous (∑ i, m i) :=
      isHomogeneous_monomial a h2
    rw [h1, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k = ∑ i, m i
    · rw [if_pos hk, homogeneousComponent_eq_self (hk ▸ h3), eval_monomial,
        Finsupp.prod_fintype _ _ (by simp)]
    · rw [if_neg hk, homogeneousComponent_of_mem (m := k) (n := ∑ i, m i) h3, if_neg hk, map_zero]

theorem eval_line {n : ℕ} (x : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    (aeval (fun i => Polynomial.C (x i) * Polynomial.X) f).eval t = eval (fun i => x i * t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- A polynomial whose square is below a form of degree `2d` is a form of degree `d`. -/
theorem isHomogeneous_of_sq_le {n d : ℕ} {f G : MvPolynomial (Fin n) ℝ}
    (hG : G.IsHomogeneous (2 * d)) (h : ∀ x, eval x f ^ 2 ≤ eval x G) : f.IsHomogeneous d := by
  have hk : ∀ k, k ≠ d → homogeneousComponent k f = 0 := by
    intro k hk
    refine MvPolynomial.funext fun x => ?_
    rw [← coeff_line, map_zero]
    refine coeff_of_sq_le d _ (eval x G) (fun t => ?_) k hk
    rw [eval_line]
    refine (h _).trans (le_of_eq ?_)
    rw [← eval_line]
    have : (aeval (fun i => Polynomial.C (x i) * Polynomial.X) G : Polynomial ℝ) =
        Polynomial.C (eval x G) * Polynomial.X ^ (2 * d) := by
      ext j
      rw [coeff_line, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j = 2 * d
      · rw [if_pos hj, hj, homogeneousComponent_eq_self hG]
      · rw [if_neg hj, homogeneousComponent_of_mem (m := j) (n := 2 * d) hG, if_neg hj, map_zero]
    simp [this]
  have hf : f = homogeneousComponent d f := by
    conv_lhs => rw [← sum_homogeneousComponent f]
    by_cases hd : d ∈ Finset.range (f.totalDegree + 1)
    · exact Finset.sum_eq_single_of_mem d hd fun k _ hkd => hk k hkd
    · rw [Finset.sum_eq_zero fun k hkm => hk k fun hkd => hd (hkd ▸ hkm)]
      rw [homogeneousComponent_eq_zero]
      simpa using hd
  rw [hf]; exact homogeneousComponent_isHomogeneous d f

section Cone

variable (n d : ℕ)

/-- The exponents of degree `d`. -/
abbrev Exponent := {m : Fin n →₀ ℕ // m ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag d}

/-- The grid `{0, …, 2d}ⁿ`. -/
abbrev Grid := Fin n → Fin (2 * d + 1)

variable {n d}

/-- The form with given coefficients. -/
noncomputable def form (v : Exponent n d → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ m, monomial m.1 (v m)

theorem isHomogeneous_form (v : Exponent n d → ℝ) : (form v).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_monomial _ ?_
  have := (Finset.mem_finsuppAntidiag.1 m.2).1
  rw [Finsupp.degree_eq_sum]
  exact this

theorem coeff_form (v : Exponent n d → ℝ) (m : Exponent n d) : (form v).coeff m.1 = v m := by
  classical
  simp only [form, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    rw [if_neg fun h => hb (Subtype.ext h)]
  · simp

theorem exists_form {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous d) :
    ∃ v : Exponent n d → ℝ, form v = f := by
  classical
  refine ⟨fun m => f.coeff m.1, ?_⟩
  ext m
  by_cases hm : m ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag d
  · exact coeff_form _ ⟨m, hm⟩
  · have hd : m.degree ≠ d := by
      rw [Finsupp.degree_eq_sum]
      intro h
      exact hm (Finset.mem_finsuppAntidiag.2 ⟨h, Finset.subset_univ _⟩)
    rw [(isHomogeneous_form _).coeff_eq_zero hd, hf.coeff_eq_zero hd]

end Cone

theorem parallelogram {n : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous 2)
    (x y : Fin n → ℝ) :
    eval (x + y) f + eval (x - y) f = 2 * eval x f + 2 * eval y f := by
  have hsplit : ∀ (k : ℕ) (m : Fin n →₀ ℕ), m.degree = k + 1 →
      ∃ i m', m = Finsupp.single i 1 + m' ∧ m'.degree = k := by
    intro k m hm
    have hne : m ≠ 0 := by
      rintro rfl; simp at hm
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 (by simpa using hi)
    refine ⟨i, m - Finsupp.single i 1, (add_tsub_cancel_of_le hle).symm, ?_⟩
    have := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, hm] at this
    omega
  obtain ⟨v, rfl⟩ := exists_form hf
  simp only [form, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : m.1.degree = 1 + 1 := by
    rw [Finsupp.degree_eq_sum]
    exact (Finset.mem_finsuppAntidiag.1 m.2).1
  obtain ⟨i, m', h1, h2⟩ := hsplit 1 _ hm
  obtain ⟨j, m'', h3, h4⟩ := hsplit 0 _ h2
  have h5 : m'' = 0 := (Finsupp.degree_eq_zero_iff m'').1 h4
  have he : ∀ z : Fin n → ℝ, eval z (monomial m.1 (v m)) = v m * (z i * z j) := by
    intro z
    rw [h1, h3, h5, add_zero, eval_monomial, Finsupp.prod_add_index' (by simp) (by
      intro a b c; exact pow_add _ _ _)]
    simp
  simp only [he, Pi.add_apply, Pi.sub_apply]
  ring

/-! ### New in this module -/

/-- A form of degree `k` scales by `c ^ k`. -/
theorem eval_mul_of_isHomogeneous {n k : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous k)
    (x : Fin n → ℝ) (c : ℝ) : eval (fun i => x i * c) f = c ^ k * eval x f := by
  rw [← eval_line]
  have h : (aeval (fun i => Polynomial.C (x i) * Polynomial.X) f : Polynomial ℝ) =
      Polynomial.C (eval x f) * Polynomial.X ^ k := by
    ext j
    rw [coeff_line, Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j = k
    · rw [if_pos hj, hj, homogeneousComponent_eq_self hf]
    · rw [if_neg hj, homogeneousComponent_of_mem (m := j) (n := k) hf, if_neg hj, map_zero]
  rw [h]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- The T-type circulant `circ(1, -t, 2t² - 1, -(4t³ - 3t), 2t² - 1, -t)`. -/
def ttype (t : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := circ6 (-t) (2 * t ^ 2 - 1) (-(4 * t ^ 3 - 3 * t))

/-- The point `e_s + u e_{s+1} + v e_{s+2}`. -/
noncomputable def pt (s : Fin 6) (u v : ℝ) : Fin 6 → ℝ :=
  Pi.single s 1 + Pi.single (s + 1) u + Pi.single (s + 2) v

theorem eval_biquadratic (M : Matrix (Fin 6) (Fin 6) ℝ) (x : Fin 6 → ℝ) :
    eval x (biquadratic M) = ∑ i, ∑ j, M i j * (x i ^ 2 * x j ^ 2) := by
  simp [biquadratic]

/-- `x ∘ x = g_s` is a zero of `p_{ttype t}`: `g_sᵀ M g_s = 0`. -/
theorem eval_pt (t : ℝ) (s : Fin 6) (u v : ℝ) (hu : u ^ 2 = 2 * t) (hv : v ^ 2 = 1) :
    eval (pt s u v) (biquadratic (ttype t)) = 0 := by
  rw [eval_biquadratic]
  fin_cases s <;>
    simp [pt, ttype, circ6_eq, Fin.sum_univ_six, Pi.single_apply, hu, hv] <;> ring

theorem eval_single_zero (t : ℝ) : eval (Pi.single 0 1) (biquadratic (ttype t)) = 1 := by
  rw [eval_biquadratic]
  simp [ttype, circ6_eq, Pi.single_apply]

theorem isHomogeneous_biquadratic (M : Matrix (Fin 6) (Fin 6) ℝ) :
    (biquadratic M).IsHomogeneous (2 * 2) := by
  refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact IsHomogeneous.C_mul (((isHomogeneous_X ℝ i).pow 2).mul ((isHomogeneous_X ℝ j).pow 2)) _

/-- The circulant relation `D_s + 2t D_{s+1} + D_{s+2} = 0` for a quadratic form vanishing at the
points `pt s (±√(2t)) (±1)`. -/
theorem rel {t : ℝ} (ht : 0 ≤ t) {a : MvPolynomial (Fin 6) ℝ} (hh : a.IsHomogeneous 2)
    (hz : ∀ s u v, u ^ 2 = 2 * t → v ^ 2 = 1 → eval (pt s u v) a = 0) (s : Fin 6) :
    eval (Pi.single s 1) a + 2 * t * eval (Pi.single (s + 1) 1) a +
      eval (Pi.single (s + 2) 1) a = 0 := by
  set r := Real.sqrt (2 * t) with hr
  have hr2 : r ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have hnr : (-r) ^ 2 = 2 * t := by rw [neg_sq, hr2]
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hpar : ∀ u : ℝ, u ^ 2 = 2 * t →
      eval (Pi.single s 1 + Pi.single (s + 1) u) a = - eval (Pi.single (s + 2) 1) a := by
    intro u hu
    have := parallelogram hh (Pi.single s 1 + Pi.single (s + 1) u) (Pi.single (s + 2) 1)
    have e1 : Pi.single s 1 + Pi.single (s + 1) u + Pi.single (s + 2) (1 : ℝ) = pt s u 1 := rfl
    have e2 : Pi.single s 1 + Pi.single (s + 1) u - Pi.single (s + 2) (1 : ℝ) = pt s u (-1) := by
      simp [pt, sub_eq_add_neg, Pi.single_neg]
    rw [e1, e2, hz s u 1 hu h1, hz s u (-1) hu hm1] at this
    linarith
  have hscale : eval (Pi.single (s + 1) r) a = r ^ 2 * eval (Pi.single (s + 1) 1) a := by
    have hfun : (Pi.single (s + 1) r : Fin 6 → ℝ) =
        fun i => (Pi.single (s + 1) (1 : ℝ) : Fin 6 → ℝ) i * r := by
      funext i
      by_cases hi : i = s + 1
      · subst hi; simp
      · simp [hi]
    rw [hfun, eval_mul_of_isHomogeneous hh]
  have hp := parallelogram hh (Pi.single s 1) (Pi.single (s + 1) r)
  have hneg : (Pi.single s (1 : ℝ) - Pi.single (s + 1) r : Fin 6 → ℝ) =
      Pi.single s 1 + Pi.single (s + 1) (-r) := by
    simp [sub_eq_add_neg, Pi.single_neg]
  rw [hneg, hpar r hr2, hpar (-r) hnr, hscale, hr2] at hp
  linarith

/-- On the T-type curve, away from `t = 1/2` and `t = 1`, the matrix lies outside `K_6^(0)`. -/
theorem ttype_not_mem_parrilo_zero (t : ℝ) (ht : 0 ≤ t) (h1 : t ≠ 1 / 2) (h2 : t ≠ 1) :
    ttype t ∉ parrilo 6 0 := by
  rintro ⟨-, h⟩
  rw [pow_zero, one_mul] at h
  set Q := biquadratic (ttype t)
  have hQ := isHomogeneous_biquadratic (ttype t)
  have hzQ : ∀ s u v, u ^ 2 = 2 * t → v ^ 2 = 1 → eval (pt s u v) Q = 0 :=
    fun s u v hu hv => eval_pt t s u v hu hv
  have key : ∀ F : MvPolynomial (Fin 6) ℝ, IsSumSq F →
      (∀ x, eval x F ≤ eval x Q) → eval (Pi.single 0 1) F = 0 := by
    intro F hF
    induction hF with
    | zero => simp
    | @sq_add a s hs ih =>
      intro hle
      have hs0 : ∀ x, 0 ≤ eval x s := fun x => by
        clear ih hle
        induction hs with
        | zero => simp
        | sq_add b _ ih => simpa using add_nonneg (mul_self_nonneg (eval x b)) ih
      have ha : ∀ x, eval x a ^ 2 ≤ eval x Q := fun x => by
        have hx := hle x
        rw [map_add, map_mul] at hx
        nlinarith [hs0 x]
      have hh := isHomogeneous_of_sq_le hQ ha
      have hz : ∀ s u v, u ^ 2 = 2 * t → v ^ 2 = 1 → eval (pt s u v) a = 0 := by
        intro s u v hu hv
        have := ha (pt s u v)
        rw [hzQ s u v hu hv] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
      have E0 := rel ht hh hz 0
      have E1 := rel ht hh hz 1
      have E2 := rel ht hh hz 2
      have E3 := rel ht hh hz 3
      have E4 := rel ht hh hz 4
      have E5 := rel ht hh hz 5
      simp only [show (0 : Fin 6) + 1 = 1 from rfl, show (0 : Fin 6) + 2 = 2 from rfl,
        show (1 : Fin 6) + 1 = 2 from rfl, show (1 : Fin 6) + 2 = 3 from rfl,
        show (2 : Fin 6) + 1 = 3 from rfl, show (2 : Fin 6) + 2 = 4 from rfl,
        show (3 : Fin 6) + 1 = 4 from rfl, show (3 : Fin 6) + 2 = 5 from rfl,
        show (4 : Fin 6) + 1 = 5 from rfl, show (4 : Fin 6) + 2 = 0 from rfl,
        show (5 : Fin 6) + 1 = 0 from rfl, show (5 : Fin 6) + 2 = 1 from rfl] at E0 E1 E2 E3 E4 E5
      set D0 := eval (Pi.single (0 : Fin 6) (1 : ℝ)) a
      set D1 := eval (Pi.single (1 : Fin 6) (1 : ℝ)) a
      set D2 := eval (Pi.single (2 : Fin 6) (1 : ℝ)) a
      set D3 := eval (Pi.single (3 : Fin 6) (1 : ℝ)) a
      set D4 := eval (Pi.single (4 : Fin 6) (1 : ℝ)) a
      set D5 := eval (Pi.single (5 : Fin 6) (1 : ℝ)) a
      have h2t : 2 * t - 1 ≠ 0 := fun h => h1 (by linarith)
      have hA : (2 * t - 1) * ((D1 + D4) - (D2 + D5)) = 0 := by
        linear_combination (E0 + E3) - (E1 + E4)
      have hB : (2 * t - 1) * ((D2 + D5) - (D0 + D3)) = 0 := by
        linear_combination (E1 + E4) - (E2 + E5)
      have hA' := (mul_eq_zero.1 hA).resolve_left h2t
      have hB' := (mul_eq_zero.1 hB).resolve_left h2t
      have hP : (2 + 2 * t) * (D0 + D3) = 0 := by
        linear_combination (E0 + E3) - (2 * t) * (hA' + hB') - hB'
      have hP0 : D0 + D3 = 0 := (mul_eq_zero.1 hP).resolve_left (by positivity)
      have hQ0 : (2 + 6 * t - 8 * t ^ 3) * (D0 - D3) = 0 := by
        linear_combination (1 + 2 * t) * (E0 - E3) - (2 * t + 1) * (E1 - E4) +
          (4 * t ^ 2 - 1) * (E2 - E5)
      have hdet : 2 + 6 * t - 8 * t ^ 3 ≠ 0 := by
        have hf : 2 + 6 * t - 8 * t ^ 3 = -2 * (t - 1) * (2 * t + 1) ^ 2 := by ring
        rw [hf]
        have : t - 1 ≠ 0 := sub_ne_zero.2 h2
        have : (2 * t + 1) ^ 2 ≠ 0 := by positivity
        have : (-2 : ℝ) ≠ 0 := by norm_num
        simp_all
      have hQ0' : D0 - D3 = 0 := (mul_eq_zero.1 hQ0).resolve_left hdet
      have e0 : D0 = 0 := by linarith
      rw [map_add, map_mul, ih fun x => ?_]
      · change D0 * D0 + 0 = 0
        rw [e0]; ring
      · have hx := hle x
        rw [map_add, map_mul] at hx
        nlinarith [mul_self_nonneg (eval x a)]
  have := key _ h fun _ => le_rfl
  rw [eval_single_zero] at this
  exact one_ne_zero this

end NoSide

end CirculantCopositiveSix
