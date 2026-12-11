import GaussianRidge.Basic
import GaussianRidge.Moments

set_option autoImplicit false

/-!
# The statements read back: satisfiability and degenerate cases
-/

namespace GaussianRidge

open MeasureTheory

variable {d : ℕ}

/-! ## Satisfiability -/

theorem memLp_norm : MemLp (fun x : Space d => id ‖x‖) 2 (gauss d) := by
  simpa using memLp_norm_pow (d := d) 1

/-- A neuron with a rectified linear unit is a square integrable ridge function. -/
theorem memLp_neuron (w : Space d) (a b : ℝ) :
    MemLp (fun x : Space d => (fun t => a * max 0 (t + b)) (inner ℝ w x)) 2 (gauss d) := by
  have h : MemLp (fun x : Space d => |inner ℝ w x ^ 1 + b|) 2 (gauss d) :=
    ((memLp_ridge_pow w 1).add (memLp_const b)).norm
  refine (h.mono' (by fun_prop) ?_).const_mul a
  filter_upwards with x
  rw [pow_one, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (le_abs_self _)

theorem statement_witness : ∃ (d _m r : ℕ) (_ : 1 ≤ d) (φ : ℝ → ℝ)
    (_ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (_ : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)), True :=
  ⟨2, 1, 1, one_le_two, id, memLp_norm, fun _ => EuclideanSpace.single 0 1,
    fun _ t => 1 * max 0 (t + 0), fun _ => memLp_neuron _ _ _, trivial⟩

theorem chaos_witness : ∃ (d r : ℕ) (_ : 1 ≤ d) (φ : ℝ → ℝ)
    (_ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (_ : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)), True :=
  ⟨2, 1, one_le_two, id, memLp_norm, fun _ => EuclideanSpace.single 0 1,
    fun _ t => 1 * max 0 (t + 0), fun _ => memLp_neuron _ _ _, trivial⟩

/-- A model of the hypotheses of `SineStatement` behind its existential quantifiers. -/
theorem sine_model : ∃ (_c : ℝ) (_d₀ d : ℕ) (r : ℕ) (_ : 8 * r ≤ 2 ^ d)
    (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (_ : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)), True :=
  ⟨1, 0, 3, 1, le_rfl, fun _ => EuclideanSpace.single 0 1,
    fun _ t => 1 * max 0 (t + 0), fun _ => memLp_neuron _ _ _, trivial⟩

/-- `SineStatement` begins with existential quantifiers, so its outer telescope has no hypotheses;
the model of the inner ones is `sine_model`. -/
theorem sine_witness : True := trivial

/-! ## Radial functions -/

/-- Radial functions are the functions `x ↦ φ ‖x‖`. -/
theorem radial_iff (F : Space d → ℝ) :
    (∀ x y, ‖x‖ = ‖y‖ → F x = F y) ↔ ∃ φ : ℝ → ℝ, F = fun x => φ ‖x‖ := by
  constructor
  · intro h
    refine ⟨Function.extend (fun x : Space d => ‖x‖) F 0, funext fun x => ?_⟩
    exact (Function.FactorsThrough.extend_apply (fun a b hab => h a b hab) 0 x).symm
  · rintro ⟨φ, rfl⟩ x y h
    simp [h]

/-! ## The distance to the polynomials -/

theorem mem_polyLT {n : ℕ} {P : MvPolynomial (Fin d) ℝ} :
    P ∈ polyLT d n ↔ ∀ s ∈ P.support, s.degree < n := by
  simp [polyLT, MvPolynomial.mem_restrictSupport_iff, Set.subset_def]

/-- Every polynomial of degree `< n` is a competitor. -/
theorem polyDist_le (F : Space d → ℝ) {n : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ polyLT d n) :
    polyDist F n ≤ ∫ x, (F x - MvPolynomial.eval (fun i => x i) P) ^ 2 ∂gauss d :=
  ciInf_le (f := fun P : polyLT d n =>
    ∫ x, (F x - MvPolynomial.eval (fun i => x i) (P : MvPolynomial (Fin d) ℝ)) ^ 2 ∂gauss d)
    ⟨0, by rintro _ ⟨q, rfl⟩; exact integral_nonneg fun _ => sq_nonneg _⟩ ⟨P, hP⟩

theorem polyDist_nonneg (F : Space d → ℝ) (n : ℕ) : 0 ≤ polyDist F n :=
  Real.iInf_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem polyLT_mono {m n : ℕ} (h : m ≤ n) : polyLT d m ≤ polyLT d n := fun _ hP =>
  mem_polyLT.2 fun s hs => (mem_polyLT.1 hP s hs).trans_le h

theorem polyDist_antitone (F : Space d → ℝ) : Antitone (polyDist F) := fun _ _ h =>
  le_ciInf fun P => polyDist_le F (polyLT_mono h P.2)

/-- For `n = 0` the distance is the norm. -/
theorem polyDist_zero (F : Space d → ℝ) : polyDist F 0 = ∫ x, F x ^ 2 ∂gauss d := by
  refine le_antisymm (by simpa using polyDist_le F (zero_mem (polyLT d 0))) (le_ciInf fun P => ?_)
  have : (P : MvPolynomial (Fin d) ℝ) = 0 := by
    rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun s hs => by simpa using mem_polyLT.1 P.2 s hs
  simp [this]

/-- The integrals in the statements are integrals of integrable functions. -/
theorem integrable_error {φ : ℝ → ℝ} (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) {r : ℕ}
    (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (hg : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)) :
    Integrable (fun x => (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2) (gauss d) :=
  (hφ.sub (memLp_finsetSum _ fun j _ => hg j)).integrable_sq

/-- The moment of `WidthStatement` for the order `d`, `d` even: `2^(1-d)` bounds it. -/
theorem sphereMoment_even_le {k : ℕ} (hk : 1 ≤ k) : sphereMoment (2 * k) k ≤ 2 / 2 ^ (2 * k) := by
  have h := sphereMoment_half_le (d := 2 * k) (by omega)
  rwa [show (2 * k + 1) / 2 = k by omega] at h

end GaussianRidge
