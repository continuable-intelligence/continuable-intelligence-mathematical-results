import BarrierDegreeMargin.Statement

set_option autoImplicit false

/-!
# The trajectory and exponential barriers

The trajectory solves the equation, the function `exp (mu * t) * B` does not increase along it, and
an exponential barrier of any rate therefore separates.
-/

namespace BarrierDegreeMargin

open Real MvPolynomial

theorem hasDerivAt_polyFun (B : MvPolynomial (Fin 2) ℝ) {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => polyFun B (x s, y s))
      (polyFun (pderiv 0 B) (x t, y t) * x' + polyFun (pderiv 1 B) (x t, y t) * y') t := by
  induction B using MvPolynomial.induction_on with
  | C c => simpa [polyFun] using hasDerivAt_const t c
  | add P Q hP hQ =>
    refine ((hP.add hQ).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp [polyFun]; ring
    · simp [polyFun]
  | mul_X P i hP =>
    fin_cases i
    · refine ((hP.mul hx).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · simp [polyFun, Derivation.leibniz]; ring
      · simp [polyFun]
    · refine ((hP.mul hy).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · simp [polyFun, Derivation.leibniz]; ring
      · simp [polyFun]

theorem hasDerivAt_exp_neg (lam t : ℝ) :
    HasDerivAt (fun t => exp (-(lam * t))) (-(lam * exp (-(lam * t)))) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(lam * t)) (-lam) t := by
    simpa using ((hasDerivAt_id' t).const_mul lam).fun_neg
  exact h1.exp.congr_deriv (by ring)

/-- The trajectory solves `x' = -x`, `y' = -lam * y`, with value `(1, 1)` at time `0`. -/
theorem trajectory_solves (lam : ℝ) :
    (exp (-(0 : ℝ)), exp (-(lam * 0))) = ((1 : ℝ), (1 : ℝ)) ∧ ∀ t : ℝ,
      HasDerivAt (fun t => exp (-t)) (-exp (-t)) t ∧
      HasDerivAt (fun t => exp (-(lam * t))) (-(lam * exp (-(lam * t)))) t :=
  ⟨by simp, fun t => ⟨by simpa using hasDerivAt_exp_neg 1 t, hasDerivAt_exp_neg lam t⟩⟩

theorem mem_stateSet_of_trajectory {lam t : ℝ} (hl : 0 ≤ lam) (ht : 0 ≤ t) :
    (exp (-t), exp (-(lam * t))) ∈ stateSet := by
  have h2 : exp (-(lam * t)) ≤ 1 := exp_le_one_iff.2 (by linarith [mul_nonneg hl ht])
  exact ⟨⟨(exp_pos _).le, exp_le_one_iff.2 (by linarith)⟩, (exp_pos _).le, by linarith⟩

/-- An exponential barrier separates the trajectory from the unsafe arc. -/
theorem IsBarrier.separates {lam a δ mu : ℝ} {B : MvPolynomial (Fin 2) ℝ} (hl : 0 ≤ lam)
    (h : IsBarrier lam a δ mu B) : Separates lam a δ (polyFun B) := by
  refine ⟨?_, h.2.1⟩
  rintro _ ⟨t, ht, rfl⟩
  have hder : ∀ s : ℝ, HasDerivAt
      (fun s => exp (mu * s) * polyFun B (exp (-s), exp (-(lam * s))))
      (exp (mu * s) * (mu * polyFun B (exp (-s), exp (-(lam * s))) +
        lieDerivative lam B (exp (-s), exp (-(lam * s))))) s := by
    intro s
    obtain ⟨h1, h2⟩ := (trajectory_solves lam).2 s
    have h3 : HasDerivAt (fun s : ℝ => exp (mu * s)) (mu * exp (mu * s)) s := by
      simpa using hasDerivAt_exp_neg (-mu) s
    refine (h3.mul (hasDerivAt_polyFun B h1 h2)).congr_deriv ?_
    simp only [lieDerivative]
    ring
  have hanti : AntitoneOn (fun s => exp (mu * s) * polyFun B (exp (-s), exp (-(lam * s))))
      (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s _ => (hder s).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    have h4 := h.2.2 _ (mem_stateSet_of_trajectory hl (Set.mem_Ioi.1 hs).le)
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
  have h5 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have h6 : exp (mu * t) * polyFun B (exp (-t), exp (-(lam * t))) ≤ 0 :=
    h5.trans (by simpa using h.1)
  exact nonpos_of_mul_nonpos_right h6 (exp_pos _)

end BarrierDegreeMargin
