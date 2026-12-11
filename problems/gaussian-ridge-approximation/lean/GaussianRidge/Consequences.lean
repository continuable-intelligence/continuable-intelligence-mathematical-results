import GaussianRidge.Sine

set_option autoImplicit false

/-!
# A model of the premises of `WidthStatement`, and ReLU networks
-/

namespace GaussianRidge

open MeasureTheory Polynomial

/-- In dimension one the squared distance from `x ↦ ‖x‖²` to the constants is at least `2`. -/
theorem two_le_polyDist {φ : ℝ → ℝ} (hφs : ∀ s, φ s = s ^ 2) :
    2 ≤ polyDist (fun x : Space 1 => φ ‖x‖) 1 := by
  have hsq : MemLp (fun x : Space 1 => ‖x‖ ^ 2) 2 (gauss 1) := memLp_norm_pow 2
  have hφ : MemLp (fun x : Space 1 => φ ‖x‖) 2 (gauss 1) := by simpa only [hφs] using hsq
  refine le_polyDist_iff (n := 1) le_rfl hφ fun q hq => ?_
  have hq0 : q = C (q.coeff 0) := by
    refine eq_C_of_degree_le_zero ?_
    refine (degree_le_iff_coeff_zero _ _).2 fun m hm => (degree_lt_iff_coeff_zero _ _).1 hq m ?_
    exact_mod_cast hm
  have hmem : MemLp (fun _ : Space 1 => (1 : ℝ)) 2 (gauss 1) := memLp_const 1
  have h := integral_add_mul_sq hsq hmem (-q.coeff 0)
  have n1 := integral_norm_pow_succ (d := 1) le_rfl 0
  have n2 := integral_norm_pow_succ (d := 1) le_rfl 1
  norm_num at n1 n2
  rw [n1] at n2
  have e : ∀ x : Space 1, (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 := fun x => by ring
  simp only [e, mul_one, n1, n2, integral_const, probReal_univ, smul_eq_mul] at h
  have e2 : ∀ x : Space 1, φ ‖x‖ - q.eval (‖x‖ ^ 2) = ‖x‖ ^ 2 + -q.coeff 0 := fun x => by
    rw [hφs, hq0, eval_C, sub_eq_add_neg, coeff_C_zero]
  simp only [e2]
  rw [h]
  nlinarith [sq_nonneg (q.coeff 0 - 1)]

theorem width_witness : ∃ (d r : ℕ) (_ : 1 ≤ d) (φ : ℝ → ℝ)
    (_ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (_ : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)),
    (∃ (m : ℕ) (_ : 0 < polyDist (fun x : Space d => φ ‖x‖) (2 * m))
      (_ : ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d ≤
          polyDist (fun x : Space d => φ ‖x‖) (2 * m) / 2), True) ∧
      ∃ (_ : 0 < polyDist (fun x : Space d => φ ‖x‖) d)
        (_ : ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d ≤
          polyDist (fun x : Space d => φ ‖x‖) d / 2), True := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ s, φ s = s ^ 2 := ⟨fun s => s ^ 2, fun _ => rfl⟩
  have h1 := two_le_polyDist hφ
  have h2 : 2 ≤ polyDist (fun x : Space 1 => φ ‖x‖) (2 * 0) :=
    h1.trans (polyDist_antitone _ (by norm_num))
  have h3 : ∀ x : Space 1, ‖x‖ ^ 2 - ∑ _j : Fin 1,
      inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x ^ 2 = 0 := fun x => by
    simp [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_single_left]
  have h4 : ∫ x : Space 1, (φ ‖x‖ - ∑ _j : Fin 1,
      inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x ^ 2) ^ 2 ∂gauss 1 = 0 := by
    simp only [hφ, h3]
    simp
  refine ⟨1, 1, le_rfl, φ, by simpa only [hφ] using memLp_norm_pow 2,
    fun _ => EuclideanSpace.single 0 1,
    fun _ s => s ^ 2, fun _ => memLp_ridge_pow _ 2, ⟨0, by linarith, ?_, trivial⟩,
    by linarith, ?_, trivial⟩
  · exact h4.le.trans (by linarith)
  · exact h4.le.trans (by linarith)

/-- The oscillating target against ReLU networks with one hidden layer of width `r`, arbitrary
weights and an output bias. -/
theorem sine_network : ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ r : ℕ, 8 * (r + 1) ≤ 2 ^ d →
    ∀ (w : Fin r → Space d) (a b : Fin r → ℝ) (β : ℝ),
      c ≤ ∫ x, (Real.sin (4 * Real.pi * √d * ‖x‖ ^ 2) -
        (β + ∑ j, a j * max 0 (inner ℝ (w j) x + b j))) ^ 2 ∂gauss d := by
  obtain ⟨c, hc, d₀, h⟩ := sine_main
  refine ⟨c, hc, d₀, fun d hd r hr w a b β => ?_⟩
  have h1 := h d hd (r + 1) hr (Fin.cons 0 w)
    (Fin.cons (fun _ => β) fun j t => a j * max 0 (t + b j)) (by
      refine Fin.cases ?_ fun j => ?_
      · simpa using memLp_const β
      · simpa using memLp_neuron (w j) (a j) (b j))
  simpa [Fin.sum_univ_succ] using h1

end GaussianRidge
