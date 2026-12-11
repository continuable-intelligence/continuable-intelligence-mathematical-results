import RidgeDepthSeparation.Network
import RidgeDepthSeparation.Scaling

set_option autoImplicit false

/-!
# The two statements read back

Satisfiability of the hypotheses, degenerate cases, and consequences in the form of the sources.
-/

namespace RidgeDepthSeparation

open MeasureTheory Metric

/-! ## Satisfiability -/

theorem statement_witness : ∃ _ : ℕ, True := ⟨2, trivial⟩

theorem ridge_witness : ∃ (d _m r : ℕ) (_ : 1 ≤ d) (φ : ℝ → ℝ)
    (_ : MemLp (fun x : Space d => φ ‖x‖) 2 (uniformBall d 1))
    (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (_ : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (uniformBall d 1)), True :=
  ⟨2, 1, 1, one_le_two, id, memLp_of_continuous 1 continuous_norm,
    fun _ => EuclideanSpace.single 0 1, fun _ t => max 0 t,
    fun _ => memLp_of_continuous 1 (by fun_prop), trivial⟩

/-! ## The law -/

/-- The law of `Statement` is a probability law, absolutely continuous, carried by the ball. -/
theorem uniformBall_spec (d C : ℕ) (hC : 1 ≤ C) (hd : 1 ≤ d) :
    IsProbabilityMeasure (uniformBall d (C * d ^ 3)) ∧
      uniformBall d (C * d ^ 3) ≪ volume ∧
      ∀ᵐ x ∂uniformBall d (C * d ^ 3), ‖x‖ ≤ C * d ^ 3 := by
  refine ⟨uniformBall_isProbabilityMeasure d ?_, uniformBall_absolutelyContinuous d _, ?_⟩
  · have : 0 < C := hC
    have : 0 < d := hd
    positivity
  · exact (ae_mem_closedBall d _).mono fun x hx => by simpa using hx

/-- The integral in the network clause of `Statement` is an integral of an integrable function:
the Bochner convention for functions that are not integrable plays no part. -/
theorem integrable_network_error {d n : ℕ} {N f : Space d → ℝ} (hN : IsDepthTwo n N)
    (hf : LipschitzWith 1 f) (R : ℝ) : Integrable (fun x => (N x - f x) ^ 2) (uniformBall d R) :=
  (memLp_of_continuous R (hN.continuous.sub hf.continuous)).integrable_sq

/-- The same for the ridge clause. -/
theorem integrable_ridge_error {d r : ℕ} {f : Space d → ℝ} (hf : LipschitzWith 1 f) (R : ℝ)
    (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (hg : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (uniformBall d R)) :
    Integrable (fun x => (∑ j, g j (inner ℝ (w j) x) - f x) ^ 2) (uniformBall d R) := by
  have h1 : MemLp (fun x => ∑ j, g j (inner ℝ (w j) x)) 2 (uniformBall d R) :=
    memLp_finsetSum _ fun j _ => hg j
  exact (h1.sub (memLp_of_continuous R hf.continuous)).integrable_sq

/-! ## The network clause follows from the ridge clause -/

/-- A bound for all sums of at most `n ≥ 1` ridge functions bounds all networks of width `n`. -/
theorem network_bound_of_ridge_bound {d n : ℕ} (hn : 1 ≤ n) {f : Space d → ℝ} {R ε : ℝ}
    (h : ∀ r : ℕ, r ≤ n → ∀ (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (uniformBall d R)) →
      ε ≤ ∫ x, (∑ j, g j (inner ℝ (w j) x) - f x) ^ 2 ∂uniformBall d R)
    {N : Space d → ℝ} (hN : IsDepthTwo n N) :
    ε ≤ ∫ x, (N x - f x) ^ 2 ∂uniformBall d R := by
  obtain ⟨r, hr, w, g, hg, hN⟩ := hN.exists_ridge hn
  simp only [hN]
  refine h r hr w g fun j => memLp_of_continuous R ((hg j).comp (by fun_prop))

/-! ## The form of the source -/

/-- The width `2 ^ d / (2 d)` of the source lies below `2 ^ d`. -/
theorem source_width {d n : ℕ} (hd : 2 ≤ d) (hn : (n : ℝ) ≤ 2 ^ d / (2 * d)) : n ≤ 2 ^ d := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h : (n : ℝ) ≤ 2 ^ d := hn.trans (div_le_self (by positivity) (by linarith))
  exact_mod_cast h

/-- The case `k = 2` of the hierarchy of the source (width at most `C d⁴` at depth three, error at
least `1 / 24` for every network of depth two of width at most `2 ^ d / (2 d)`), with a law
carried by a ball of radius `C d³`. -/
theorem Statement.source_form (h : Statement) :
    ∃ C : ℕ, ∀ d : ℕ, 2 ≤ d → ∃ (f : Space d → ℝ) (D : Measure (Space d)),
      IsProbabilityMeasure D ∧ D ≪ volume ∧ (∀ᵐ x ∂D, ‖x‖ ≤ C * d ^ 3) ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ LipschitzWith 1 f ∧ IsDepthThree (C * d ^ 4) f ∧
      ∀ (n : ℕ) (N : Space d → ℝ), (n : ℝ) ≤ 2 ^ d / (2 * d) → IsDepthTwo n N →
        1 / 24 ≤ ∫ x, (N x - f x) ^ 2 ∂D := by
  obtain ⟨C, hC⟩ := h 2
  have hC1 : 1 ≤ C := by
    by_contra hlt
    obtain rfl : C = 0 := by omega
    obtain ⟨f, -, -, -, -, h5⟩ := hC 2 le_rfl
    have h0 := h5 0 (Nat.zero_le _) (fun _ => 0) (fun _ _ => 0) (fun j => j.elim0)
    have : uniformBall 2 ((0 : ℕ) * (2 : ℕ) ^ 3 : ℝ) = 0 := by
      unfold uniformBall ProbabilityTheory.cond
      simp
    rw [this] at h0
    norm_num at h0
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨f, h1, h2, h3, h4, -⟩ := hC d hd
  obtain ⟨p1, p2, p3⟩ := uniformBall_spec d C hC1 (by omega)
  refine ⟨f, uniformBall d (C * d ^ 3), p1, p2, p3, h1, h2, h3.mono ?_, ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  · exact fun n N hn hN => h4 N (hN.mono (source_width hd hn))

/-! ## The ridge inequality -/

/-- Radial functions are the functions `x ↦ φ ‖x‖`. -/
theorem radial_iff {d : ℕ} (F : Space d → ℝ) :
    (∀ x y, ‖x‖ = ‖y‖ → F x = F y) ↔ ∃ φ : ℝ → ℝ, F = fun x => φ ‖x‖ := by
  constructor
  · intro h
    refine ⟨Function.extend (fun x : Space d => ‖x‖) F 0, funext fun x => ?_⟩
    exact (Function.FactorsThrough.extend_apply (fun a b hab => h a b hab) 0 x).symm
  · rintro ⟨φ, rfl⟩ x y h
    simp [h]

/-- The squared distance to the radial polynomials is bounded by each competitor; in particular
the infimum in `RidgeStatement` is the infimum of a nonempty set of nonnegative numbers. -/
theorem iInf_radial_le {d m : ℕ} (φ : ℝ → ℝ) (q : Polynomial.degreeLT ℝ m) :
    0 ≤ (⨅ q : Polynomial.degreeLT ℝ m,
        ∫ x, (φ ‖x‖ - (q : Polynomial ℝ).eval (‖x‖ ^ 2)) ^ 2 ∂uniformBall d 1) ∧
      (⨅ q : Polynomial.degreeLT ℝ m,
        ∫ x, (φ ‖x‖ - (q : Polynomial ℝ).eval (‖x‖ ^ 2)) ^ 2 ∂uniformBall d 1) ≤
        ∫ x, (φ ‖x‖ - (q : Polynomial ℝ).eval (‖x‖ ^ 2)) ^ 2 ∂uniformBall d 1 :=
  ⟨Real.iInf_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _,
    ciInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact integral_nonneg fun _ => sq_nonneg _⟩ q⟩

/-- The ridge inequality with a lower bound `E` in place of the infimum. The condition
`r ≤ binom (m + d - 1) m` cannot be dropped when `E` may be negative. -/
theorem RidgeStatement.of_le (h : RidgeStatement) {d m r : ℕ} (hd : 1 ≤ d)
    (hr : r ≤ (m + d - 1).choose m) {φ : ℝ → ℝ} {E : ℝ}
    (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (uniformBall d 1))
    (hE : ∀ q : Polynomial ℝ, q.degree < m →
      E ≤ ∫ x : Space d, (φ ‖x‖ - q.eval (‖x‖ ^ 2)) ^ 2 ∂uniformBall d 1)
    (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (hg : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (uniformBall d 1)) :
    (1 - r / (m + d - 1).choose m : ℝ) * E ≤
      ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂uniformBall d 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) (h d m r hd φ hφ w g hg)
  · exact le_ciInf fun q => hE _ (Polynomial.mem_degreeLT.1 q.2)
  · rw [sub_nonneg]
    exact div_le_one_of_le₀ (by exact_mod_cast hr) (by positivity)

/-- No ridge functions: the inequality compares with the polynomial `0`. -/
theorem ridge_zero {d m : ℕ} (φ : ℝ → ℝ) :
    (⨅ q : Polynomial.degreeLT ℝ m,
        ∫ x, (φ ‖x‖ - (q : Polynomial ℝ).eval (‖x‖ ^ 2)) ^ 2 ∂uniformBall d 1) ≤
      ∫ x, (φ ‖x‖) ^ 2 ∂uniformBall d 1 := by
  simpa using (iInf_radial_le (d := d) φ (0 : Polynomial.degreeLT ℝ m)).2

/-- As many ridge functions as the dimension of the homogeneous polynomials: nothing is claimed. -/
theorem ridge_many {d m r : ℕ} (hr : (m + d - 1).choose m ≤ r) (hd : 1 ≤ d) (φ : ℝ → ℝ)
    (w : Fin r → Space d) (g : Fin r → ℝ → ℝ) :
    (1 - r / (m + d - 1).choose m : ℝ) *
        (⨅ q : Polynomial.degreeLT ℝ m,
          ∫ x, (φ ‖x‖ - (q : Polynomial ℝ).eval (‖x‖ ^ 2)) ^ 2 ∂uniformBall d 1) ≤
      ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂uniformBall d 1 := by
  refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ (iInf_radial_le φ 0).1)
    (integral_nonneg fun _ => sq_nonneg _)
  have hpos : 0 < (m + d - 1).choose m := Nat.choose_pos (by omega)
  rw [sub_nonpos, one_le_div (by exact_mod_cast hpos)]
  exact_mod_cast hr

end RidgeDepthSeparation
