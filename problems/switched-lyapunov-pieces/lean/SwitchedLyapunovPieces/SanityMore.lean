import SwitchedLyapunovPieces.Pieces
import SwitchedLyapunovPieces.Sanity

set_option autoImplicit false

/-!
# Sanity checks for maxima of `m'` forms
-/

namespace SwitchedLyapunovPieces

open Matrix

variable {n m N : ℕ}

/-- The factor one is the certificate itself. -/
theorem hasMaxQuadFactor_one_iff {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {a : ℝ} :
    HasMaxQuadFactor A m 1 a ↔ HasMaxQuad A m a := by
  simp only [HasMaxQuadFactor, HasMaxQuad, one_mul]

/-- One piece is one form, with the same factor. -/
theorem hasMaxQuadFactor_single_iff {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {κ a : ℝ} :
    HasMaxQuadFactor A 1 κ a ↔ HasQuad A κ a := by
  refine ⟨fun ⟨Q, hQ, hdecay⟩ => ⟨Q 0, hQ 0, fun t Φ hΦ x => ?_⟩, fun h =>
    h.hasMaxQuadFactor le_rfl⟩
  have hmax : ∀ x : Fin n → ℝ, maxQuad Q x = quad (Q 0) x := fun x => ciSup_unique
  have := hdecay t Φ hΦ x
  rwa [hmax, hmax] at this

/-- One piece is one form, with the same time span. -/
theorem hasSpanMaxQuad_single_iff {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {τ : ℝ} :
    HasSpanMaxQuad A 1 τ ↔ HasDwellQuad A τ := by
  constructor
  · rintro ⟨Q, hQ, hdecay⟩
    have hmax : ∀ x : Fin n → ℝ, maxQuad Q x = quad (Q 0) x := fun x => ciSup_unique
    refine ⟨Q 0, hQ 0, fun t Φ hΦ ht x => ?_⟩
    have := hdecay t Φ hΦ ht x
    rwa [hmax, hmax] at this
  · rintro ⟨P, hP, hdecay⟩
    have hmax : ∀ x : Fin n → ℝ, maxQuad (fun _ : Fin 1 => P) x = quad P x := fun x => ciSup_unique
    refine ⟨fun _ => P, fun _ => hP, fun t Φ hΦ ht x => ?_⟩
    rw [hmax, hmax]
    exact hdecay t Φ hΦ ht x

/-- In dimension three: three pieces against two lose the factor two. -/
theorem pieces_three_two (a : ℝ) :
    IsLeast {κ : ℝ | ∀ A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ,
      HasMaxQuad A 3 a → HasMaxQuadFactor A 2 κ a} 2 := by
  have h := pieces_main 3 3 2 2 (by norm_num) (by norm_num) le_rfl le_rfl a
  have hceil : ⌈((3 : ℕ) : ℝ) / (2 : ℕ)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  rw [hceil] at h
  exact_mod_cast h

/-- The hypotheses of the statement on the factor have a model. -/
theorem pieces_witness : ∃ (n m m' N : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ m') (_ : m ≤ n) (_ : 2 ≤ N) (_ : ℝ),
    True :=
  ⟨1, 1, 1, 2, le_rfl, le_rfl, le_rfl, le_rfl, 0, trivial⟩

/-- The hypotheses of the statement on the time span have a model. -/
theorem pieces_span_witness : ∃ (n m m' N : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ m') (_ : m ≤ n) (_ : 2 ≤ N)
    (a : ℝ) (_ : 0 < a), True :=
  ⟨1, 1, 1, 2, le_rfl, le_rfl, le_rfl, le_rfl, 1, one_pos, trivial⟩

end SwitchedLyapunovPieces
