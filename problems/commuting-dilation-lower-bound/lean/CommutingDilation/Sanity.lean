import CommutingDilation.Symbol

set_option autoImplicit false

/-!
# Checks of the definitions

* `isUniversalBound_two_mul` (file `Universal`): `2 d` serves all `d`-tuples of contractions.
* `symbolMax_pos`: a test tuple with `symbolMax A > 0`.
* `harperSupersolution_one`: the vector `1` is a supersolution with `t = 4` for all `r` and `p`.
* `statement_witness`, `statement437_witness`: objects for all hypotheses of the statements.
* `witness_le_unitary`: the form with commuting unitaries scaled by `c`.
-/

namespace CommutingDilation

open Matrix
open scoped InnerProduct ComplexOrder

theorem one_le_symbolMax : 1 ≤ symbolMax fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have h := (posSemidef_symbolMax (fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ))
    fun _ => 1).diag_nonneg (i := 0)
  have e : (((symbolMax fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ)) : ℂ) •
      (1 : Matrix (Fin 1) (Fin 1) ℂ) - rePart (∑ i : Fin 1, (((fun _ => 1 : Fin 1 → Circle) i :
        Circle) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) 0 0 =
      (((symbolMax fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ)) - 1 : ℝ) : ℂ) := by
    simp [rePart]
    norm_num
  rw [e] at h
  have h' : (0 : ℝ) ≤ (symbolMax fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ)) - 1 := by
    exact_mod_cast h
  linarith

theorem symbolMax_pos : 0 < symbolMax fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  lt_of_lt_of_le one_pos one_le_symbolMax

theorem harperSupersolution_one (r : ℕ) (p : ZMod r) : HarperSupersolution r p (fun _ => 1) 4 := by
  refine ⟨fun _ => one_pos, fun j => ?_⟩
  have := Real.cos_le_one (2 * Real.pi * ((p * j).val / r))
  linarith

theorem statement_witness :
    (∃ (d n : ℕ) (_ A : Fin d → Matrix (Fin n) (Fin n) ℂ), ∃ _ : 0 < symbolMax A, True) ∧
    (∃ r : ℕ, ∃ _ : NeZero r, ∃ (p : ZMod r) (w : ZMod r → ℝ) (t : ℝ),
      ∃ (_ : IsUnit p) (_ : HarperSupersolution r p w t), (∃ _ : ℕ, True) ∧ ∃ _ : ℕ, True) ∧
    (∃ _ : ℕ, True) ∧ (∃ _ : ℕ, True) ∧ ∃ d : ℕ, ∃ (_ : 0 < d) (_ : Even d), True :=
  ⟨⟨1, 1, fun _ => 1, fun _ => 1, symbolMax_pos, trivial⟩,
    ⟨1, inferInstance, 1, fun _ => 1, 4, isUnit_one, harperSupersolution_one 1 1,
      ⟨0, trivial⟩, 0, trivial⟩, ⟨0, trivial⟩, ⟨0, trivial⟩, 2, two_pos, even_two, trivial⟩

theorem statement437_witness :
    (∃ _ : ℕ, True) ∧ (∃ _ : ℕ, True) ∧ ∃ d : ℕ, ∃ (_ : 0 < d) (_ : Even d), True :=
  ⟨⟨0, trivial⟩, ⟨0, trivial⟩, 2, two_pos, even_two, trivial⟩

/-- The witness inequality for dilations to `c` times commuting unitaries. -/
theorem witness_le_unitary {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {d n : ℕ} (U A : Fin d → Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (J : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] K) (V : Fin d → K →L[ℂ] K)
    (hcomm : ∀ i j, Commute (V i) (V j)) (hV : ∀ i, V i ∈ unitary (K →L[ℂ] K))
    (hU : ∀ i, toEuclideanCLM (𝕜 := ℂ) (U i) =
      (J.toContinuousLinearMap)† ∘L ((c : ℂ) • V i) ∘L J.toContinuousLinearMap) :
    (∑ i, (A i * U i).trace).re ≤ c * symbolMax A * n := by
  have h := witness_le U A (symbolMax A) c hc (posSemidef_symbolMax A) J (fun i => (c : ℂ) • V i)
    (fun i j => ((hcomm i j).smul_left _).smul_right _) (fun i => ?_) (fun i => ?_) hU
  · rwa [Fintype.card_fin] at h
  · refine ⟨?_⟩
    rw [star_smul]
    refine (Commute.smul_left ?_ _).smul_right _
    rw [Commute, SemiconjBy, (Unitary.mem_iff.1 (hV i)).1, (Unitary.mem_iff.1 (hV i)).2]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
    refine mul_le_of_le_one_right hc ?_
    have h1 : ‖V i‖ * ‖V i‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, (Unitary.mem_iff.1 (hV i)).1]
      exact ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (V i)]

end CommutingDilation
