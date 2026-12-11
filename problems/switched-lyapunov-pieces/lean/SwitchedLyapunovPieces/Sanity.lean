import SwitchedLyapunovPieces.Main

set_option autoImplicit false

/-!
# Sanity checks for the definitions

Transitions without switching, the range of the factor, one piece, dimension one, the trivial
system, the values in dimension three, and witnesses that the hypotheses of the statements are
satisfiable.
-/

namespace SwitchedLyapunovPieces

open Matrix

variable {n m N : ℕ}

/-- Without switching the transitions are the matrices `exp (t • A)`. -/
theorem transition_iff_of_single (A : Fin 1 → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (Φ : Matrix (Fin n) (Fin n) ℝ) :
    Transition A t Φ ↔ 0 ≤ t ∧ Φ = NormedSpace.exp (t • A 0) := by
  constructor
  · intro h
    refine ⟨h.nonneg, ?_⟩
    induction h with
    | nil => simp
    | @arc t Φ i s hs _ ih =>
      rw [Subsingleton.elim i 0, ih, ← Matrix.exp_add_of_commute _ _
        (((Commute.refl (A 0)).smul_left s).smul_right t), ← add_smul, add_comm]
  · rintro ⟨ht, rfl⟩
    exact Transition.single A 0 ht

/-- A larger factor is weaker. -/
theorem HasQuad.mono {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {κ κ' a : ℝ} (h : HasQuad A κ a)
    (hκ : κ ≤ κ') : HasQuad A κ' a := by
  obtain ⟨P, hP, hdecay⟩ := h
  exact ⟨P, hP, fun t Φ hΦ x => (hdecay t Φ hΦ x).trans (mul_le_mul_of_nonneg_right hκ
    (mul_nonneg (Real.exp_pos _).le (quad_nonneg hP.posSemidef x)))⟩

/-- The factor is never below one. -/
theorem HasQuad.one_le (hn : 1 ≤ n) {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {κ a : ℝ}
    (h : HasQuad A κ a) : 1 ≤ κ := by
  obtain ⟨P, hP, hdecay⟩ := h
  have hx : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℝ) ≠ 0 := fun h => by
    have := congrFun h ⟨0, hn⟩
    rw [Pi.single_eq_same] at this
    exact one_ne_zero this
  have h1 := hdecay 0 1 Transition.nil (Pi.single ⟨0, hn⟩ 1)
  rw [one_mulVec, mul_zero, Real.exp_zero, one_mul] at h1
  exact (le_mul_iff_one_le_left (quad_pos hP hx)).1 h1

/-- One piece is one quadratic form. -/
theorem hasMaxQuad_one_iff {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {a : ℝ} :
    HasMaxQuad A 1 a ↔ HasQuad A 1 a := by
  have hmax : ∀ (Q : Fin 1 → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
      maxQuad Q x = quad (Q 0) x := fun Q x => ciSup_unique
  constructor
  · rintro ⟨Q, hQ, hV⟩
    refine ⟨Q 0, hQ 0, fun t Φ hΦ x => ?_⟩
    have := hV t Φ hΦ x
    rwa [hmax, hmax, ← one_mul (Real.exp _ * _)] at this
  · rintro ⟨P, hP, hdecay⟩
    refine ⟨fun _ => P, fun _ => hP, fun t Φ hΦ x => ?_⟩
    have := hdecay t Φ hΦ x
    rw [one_mul] at this
    rw [hmax, hmax]
    exact this

/-- In dimension one a certificate with any number of pieces gives a common quadratic form. -/
theorem hasQuad_one_of_dim_one (hm : 1 ≤ m) {A : Fin N → Matrix (Fin 1) (Fin 1) ℝ} {a : ℝ}
    (h : HasMaxQuad A m a) : HasQuad A 1 a := by
  have := h.hasQuad_min hm
  rwa [min_eq_right hm, Nat.cast_one] at this

/-- The system with the single matrix `-a` has a common quadratic form of rate `a`: the hypotheses
of the three properties are satisfiable for every rate. -/
theorem trivial_hasQuad (n N : ℕ) (a : ℝ) :
    HasQuad (fun _ : Fin N => (-a) • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 a := by
  refine ⟨1, Matrix.PosDef.one, fun t Φ hΦ x => ?_⟩
  have hscalar : Φ = Real.exp (-a * t) • 1 := by
    induction hΦ with
    | nil => simp
    | @arc t Φ i s hs _ ih =>
      have h1 : s • (-a) • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal fun _ => -a * s := by
        rw [smul_smul, smul_one_eq_diagonal, mul_comm]
      have h2 : NormedSpace.exp (fun _ : Fin n => -a * s) = fun _ => Real.exp (-a * s) := by
        ext l
        rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
      rw [ih, h1, Matrix.exp_diagonal, h2, ← smul_one_eq_diagonal, smul_mul_smul_comm, one_mul,
        ← Real.exp_add]
      congr 2
      ring
  rw [hscalar, smul_mulVec, one_mulVec, quad_smul, one_mul, ← Real.exp_nat_mul]
  refine le_of_eq ?_
  congr 2
  push_cast
  ring

/-- The trivial system has a certificate with every number of pieces. -/
theorem trivial_hasMaxQuad (n N : ℕ) (hm : 1 ≤ m) (a : ℝ) :
    HasMaxQuad (fun _ : Fin N => (-a) • (1 : Matrix (Fin n) (Fin n) ℝ)) m a := by
  obtain ⟨P, hP, hdecay⟩ := trivial_hasQuad n N a
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨fun _ => P, fun _ => hP, fun t Φ hΦ x => ?_⟩
  have := hdecay t Φ hΦ x
  rw [one_mul] at this
  simpa only [maxQuad, ciSup_const] using this

/-- In dimension three: the factors for two and for three or more pieces. -/
theorem ratio_dim_three (a : ℝ) :
    IsLeast {κ : ℝ | ∀ A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ, HasMaxQuad A 2 a → HasQuad A κ a} 2 ∧
      ∀ m, 3 ≤ m → IsLeast {κ : ℝ | ∀ A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ,
        HasMaxQuad A m a → HasQuad A κ a} 3 := by
  refine ⟨?_, fun m hm => ?_⟩
  · have := ratio_main 3 2 2 (by norm_num) (by norm_num) le_rfl a
    norm_num at this
    exact this
  · have := ratio_main 3 m 2 (by norm_num) (by omega) le_rfl a
    rw [min_eq_right hm] at this
    norm_num at this
    exact this

/-- The hypotheses of the statement on the ratio have a model. -/
theorem ratio_witness : ∃ (n m N : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ m) (_ : 2 ≤ N) (_ : ℝ), True :=
  ⟨1, 1, 2, le_rfl, le_rfl, le_rfl, 0, trivial⟩

/-- The hypotheses of the statement on the time span have a model. -/
theorem dwell_witness :
    ∃ (n m N : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ m) (_ : 2 ≤ N) (a : ℝ) (_ : 0 < a), True :=
  ⟨1, 1, 2, le_rfl, le_rfl, le_rfl, 1, one_pos, trivial⟩

/-- The hypotheses of the statement on bounded solutions have a model. -/
theorem stable_witness : ∃ (n N : ℕ) (_ : 1 ≤ n) (_ : 2 ≤ N) (_ : ℝ), True :=
  ⟨1, 2, le_rfl, le_rfl, 0, trivial⟩

end SwitchedLyapunovPieces
