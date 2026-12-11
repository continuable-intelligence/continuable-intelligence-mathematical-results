import CommutingDilation.Universal

set_option autoImplicit false

/-!
# The largest eigenvalue of the symbol
-/

namespace CommutingDilation

open Matrix
open scoped ComplexOrder

section bound

variable {n : ℕ}

open scoped Matrix.Norms.L2Operator in
theorem le_of_mem_spectrum {d : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (z : Fin d → Circle)
    (x : ℝ) (hx : x ∈ spectrum ℝ (rePart (∑ i, (z i : ℂ) • A i))) :
    x ≤ (∑ i, ‖A i‖) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
  have h1 := spectrum.algebraMap_mem ℂ hx
  have h2 := spectrum.norm_le_norm_mul_of_mem h1
  have h3 : ‖(algebraMap ℝ ℂ) x‖ = |x| := by simp
  rw [h3] at h2
  refine (le_abs_self x).trans (h2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  have h4 : ‖∑ i, (z i : ℂ) • A i‖ ≤ ∑ i, ‖A i‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [norm_smul, Circle.norm_coe, one_mul]
  have h5 : ‖rePart (∑ i, (z i : ℂ) • A i)‖ ≤ ‖∑ i, (z i : ℂ) • A i‖ := by
    rw [rePart, norm_smul]
    have h6 := norm_add_le (∑ i, (z i : ℂ) • A i) (∑ i, (z i : ℂ) • A i)ᴴ
    rw [l2_opNorm_conjTranspose] at h6
    have h7 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h7]
    linarith
  exact h5.trans h4

end bound

theorem bddAbove_symbol {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Fin d → Circle,
      ∀ x ∈ spectrum ℝ (rePart (∑ i, (z i : ℂ) • A i)), x ≤ M := by
  refine ⟨_, le_max_left 0 _, fun z x hx => (le_of_mem_spectrum A z x hx).trans (le_max_right _ _)⟩

theorem posSemidef_symbolMax {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin d → Circle) :
    ((symbolMax A : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      rePart (∑ i, (z i : ℂ) • A i)).PosSemidef := by
  obtain ⟨M, hM, hb⟩ := bddAbove_symbol A
  set R := rePart (∑ i, (z i : ℂ) • A i) with hR
  have hle : ∀ x ∈ spectrum ℝ R, x ≤ symbolMax A := by
    intro x hx
    refine (le_csSup ⟨M, fun y hy => hb z y hy⟩ hx).trans ?_
    refine le_ciSup (f := fun z : Fin d → Circle =>
      sSup (spectrum ℝ (rePart (∑ i, (z i : ℂ) • A i)))) ⟨M, ?_⟩ z
    rintro _ ⟨z', rfl⟩
    exact Real.sSup_le (hb z') hM
  have e : (symbolMax A : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - R =
      algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (symbolMax A) - R := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext a b
    simp
  have hH : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (symbolMax A) - R).IsHermitian := by
    have hRh : Rᴴ = R := (rePart_isHermitian _).eq
    rw [← e, IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hRh]
    simp
  rw [e, hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have hi : hH.eigenvalues i ∈
      spectrum ℝ (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (symbolMax A) - R) := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact ⟨i, rfl⟩
  rw [← spectrum.singleton_sub_eq] at hi
  obtain ⟨_, rfl, y, hy, hxy⟩ := hi
  have := hle y hy
  change 0 ≤ hH.eigenvalues i
  rw [← hxy]
  exact sub_nonneg.2 this

theorem symbolMax_zero {n : ℕ} (A : Fin 0 → Matrix (Fin n) (Fin n) ℂ) : symbolMax A ≤ 0 := by
  refine ciSup_le fun z => Real.sSup_le (fun x hx => ?_) le_rfl
  by_contra hx0
  refine hx ?_
  have e : rePart (∑ i, (z i : ℂ) • A i) = 0 := by simp [rePart]
  rw [e, spectrum.mem_resolventSet_iff, sub_zero]
  exact (IsUnit.mk0 x (by rintro rfl; exact hx0 le_rfl)).map (algebraMap ℝ _)

/-- The witness inequality for the dilation constant of a tuple of matrices. -/
theorem witness_le_dilationConstant (d n : ℕ) (U A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hA : 0 < symbolMax A) :
    (∑ i, (A i * U i).trace).re / n / symbolMax A ≤
      dilationConstant fun i => toEuclideanCLM (𝕜 := ℂ) (U i) := by
  refine le_csInf (dilationSet_nonempty _) ?_
  rintro c ⟨K, _, _, _, J, N, h1, h2, h3, h4⟩
  have hc : 0 ≤ c := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      exact absurd (symbolMax_zero A) (not_le.2 hA)
    · exact (norm_nonneg _).trans (h3 ⟨0, hd⟩)
  have h := witness_le U A (symbolMax A) c hc (posSemidef_symbolMax A) J N h1 h2 h3 h4
  rw [Fintype.card_fin] at h
  rw [div_le_iff₀ hA]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simpa using mul_nonneg hc hA.le
  · rwa [div_le_iff₀ (by exact_mod_cast hn)]

end CommutingDilation
