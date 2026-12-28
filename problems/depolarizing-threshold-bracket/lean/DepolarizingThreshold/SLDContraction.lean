import DepolarizingThreshold.FidelityLaw
import DepolarizingThreshold.NearQuarter

/-! The SLD form of a state, its data-processing inequality under trace-preserving Kraus maps, and
a variational form of the symmetrized Schwarz test on rank-one inputs.

For a state `ρ` and a matrix `Y`, the SLD gain of a test matrix `L` is
`2 Re tr(Lᴴ Y) - Re tr(ρ (L Lᴴ + Lᴴ L))`; for `ρ > 0` its supremum over `L` is the SLD form
`∑ |Y_kl|² / (r_k + r_l)` in the eigenbasis of `ρ`, attained at `L = J_ρ⁻¹ Y` with
`J_ρ L = ρ L + L ρ`.

* `sldGain_krausMap_le` (data processing): for a trace-preserving Kraus family `K` and a positive
  semidefinite `ρ`, the gain of `L` at the images `N ρ`, `N Y` is at most the gain of the
  Heisenberg image `Φ L` at `ρ`, `Y` (`N = krausMap K`, `Φ = adjointMap K`). The law is
  Kadison-Schwarz for `L` and `Lᴴ` (`kadisonSchwarz`) paired with `ρ ≥ 0`. Hence every bound on
  the gain at `ρ`, `Y` holds at `N ρ`, `N Y` (`sldGain_krausMap_le_of_forall`).
* `schwarzTest_iff_sldGain`: the symmetrized Schwarz test of `K` holds exactly when for all vectors
  `x`, `v` and every `L` the gain at `N(x xᴴ)`, `2 N(x vᴴ)` is at most `2 |v|²`.
  This is an absolute bound on the gain, also when `x` and `v` are parallel.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-- The SLD gain `2 Re tr(Lᴴ Y) - Re tr(ρ (L Lᴴ + Lᴴ L))` of the test matrix `L` at `ρ`, `Y`. -/
noncomputable def sldGain {α : Type*} [Fintype α] (ρ Y L : Matrix α α ℂ) : ℝ :=
  2 * (Lᴴ * Y).trace.re - (ρ * (L * Lᴴ + Lᴴ * L)).trace.re

theorem trace_mul_vecMulVec_star {α : Type*} [Fintype α] (M : Matrix α α ℂ) (x v : α → ℂ) :
    (M * vecMulVec x (star v)).trace = star v ⬝ᵥ (M *ᵥ x) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

section DataProcessing

variable {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α]

/-- Data processing for the SLD gain: `gain(N ρ, N Y; L) ≤ gain(ρ, Y; Φ L)`. -/
theorem sldGain_krausMap_le {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K)
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (Y : Matrix α α ℂ) (L : Matrix β β ℂ) :
    sldGain (krausMap K ρ) (krausMap K Y) L ≤ sldGain ρ Y (adjointMap K L) := by
  have e1 : (Lᴴ * krausMap K Y).trace = ((adjointMap K L)ᴴ * Y).trace := by
    rw [← adjointMap_conjTranspose, trace_adjointMap_mul]
  have e2 : (krausMap K ρ * (L * Lᴴ + Lᴴ * L)).trace =
      (ρ * adjointMap K (L * Lᴴ + Lᴴ * L)).trace := by
    rw [trace_mul_comm, ← trace_adjointMap_mul, trace_mul_comm]
  have hP : (adjointMap K (L * Lᴴ + Lᴴ * L) -
      (adjointMap K L * (adjointMap K L)ᴴ + (adjointMap K L)ᴴ * adjointMap K L)).PosSemidef := by
    have P1 := kadisonSchwarz hK L
    have P2 := kadisonSchwarz hK Lᴴ
    rw [conjTranspose_conjTranspose, adjointMap_conjTranspose, conjTranspose_conjTranspose]
      at P2
    convert P1.add P2 using 1
    rw [adjointMap_add]
    abel
  have h := trace_mul_nonneg_of_posSemidef hρ hP
  rw [Matrix.mul_sub, trace_sub] at h
  have h' := (Complex.nonneg_iff.mp h).1
  rw [Complex.sub_re] at h'
  unfold sldGain
  rw [e1, e2]
  linarith

/-- Every bound on the SLD gain at `ρ`, `Y` holds at `N ρ`, `N Y`. -/
theorem sldGain_krausMap_le_of_forall {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K)
    {ρ Y : Matrix α α ℂ} (hρ : ρ.PosSemidef) {c : ℝ} (h : ∀ L, sldGain ρ Y L ≤ c)
    (L : Matrix β β ℂ) : sldGain (krausMap K ρ) (krausMap K Y) L ≤ c :=
  (sldGain_krausMap_le hK hρ Y L).trans (h _)

end DataProcessing

section PureInputs

variable {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]

/-- The gain at a pure input `x` and direction `v` in Heisenberg form. -/
theorem sldGain_pure (K : κ → Matrix β α ℂ) (x v : α → ℂ) (L : Matrix β β ℂ) :
    sldGain (krausMap K (vecMulVec x (star x))) ((2 : ℂ) • krausMap K (vecMulVec x (star v))) L =
      4 * (star v ⬝ᵥ (adjointMap K Lᴴ *ᵥ x)).re -
        (star x ⬝ᵥ (adjointMap K (L * Lᴴ + Lᴴ * L) *ᵥ x)).re := by
  have e1 : (Lᴴ * ((2 : ℂ) • krausMap K (vecMulVec x (star v)))).trace =
      2 * (star v ⬝ᵥ (adjointMap K Lᴴ *ᵥ x)) := by
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← trace_adjointMap_mul,
      trace_mul_vecMulVec_star]
  have e2 : (krausMap K (vecMulVec x (star x)) * (L * Lᴴ + Lᴴ * L)).trace =
      star x ⬝ᵥ (adjointMap K (L * Lᴴ + Lᴴ * L) *ᵥ x) := by
    rw [trace_mul_comm, ← trace_adjointMap_mul, trace_mul_vecMulVec_star]
  unfold sldGain
  rw [e1, e2]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring

/-- The symmetrized Schwarz test has this variational form. It holds exactly
when `gain(N(x xᴴ), 2 N(x vᴴ); L) ≤ 2 |v|²` for all `x`, `v`, `L`. -/
theorem schwarzTest_iff_sldGain (K : κ → Matrix β α ℂ) :
    SchwarzTest K ↔ ∀ (x v : α → ℂ) (L : Matrix β β ℂ),
      sldGain (krausMap K (vecMulVec x (star x))) ((2 : ℂ) • krausMap K (vecMulVec x (star v)))
        L ≤ 2 * (star v ⬝ᵥ v).re := by
  constructor
  · intro hT x v L
    rw [sldGain_pure]
    have h1 := (hT L).dotProduct_mulVec_nonneg x
    rw [adjointMap_conjTranspose]
    generalize adjointMap K L = M at h1 ⊢
    have hw : star (Mᴴ *ᵥ x) = star x ᵥ* M := by
      rw [star_mulVec, conjTranspose_conjTranspose]
    have e1 : star x ⬝ᵥ (M * Mᴴ) *ᵥ x = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, hw]
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, e1] at h1
    set w := Mᴴ *ᵥ x
    have h2 := dotProduct_star_self_nonneg (v - w)
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at h2
    have hre : (star v ⬝ᵥ w).re = (star w ⬝ᵥ v).re := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h1' := (Complex.nonneg_iff.mp h1).1
    have h2' := (Complex.nonneg_iff.mp h2).1
    simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero] at h1' h2'
    nlinarith [hre]
  · intro h L
    have hH : (adjointMap K (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)).IsHermitian := by
      simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, ← adjointMap_conjTranspose,
        conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, star_ofNat]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    have him := hH.im_star_dotProduct_mulVec_self x
    refine Complex.nonneg_iff.mpr ⟨?_, him.symm⟩
    have hx := h x ((adjointMap K L)ᴴ *ᵥ x) L
    rw [sldGain_pure, adjointMap_conjTranspose] at hx
    generalize adjointMap K L = M at hx ⊢
    have hw : star (Mᴴ *ᵥ x) = star x ᵥ* M := by
      rw [star_mulVec, conjTranspose_conjTranspose]
    have e1 : star x ⬝ᵥ (M * Mᴴ) *ᵥ x = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, hw]
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, e1]
    simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]
    linarith

end PureInputs

end DepolarizingThreshold
