import BalancedNymanPositive.AH.JetL2
import BalancedNymanPositive.AH.JetRemainder

/-! # The transformed half-line jet at every pole order -/
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace ArithmeticHeight.AbelPacket
open PacketLocalization (LogSpace)
open CriticalSymbols

private abbrev FT := Lp.fourierTransformₗᵢ ℝ ℂ
private def Represents (g : LogSpace) (f : ℝ → ℂ) := ⇑(FT g) =ᵐ[volume] f

private theorem represents_add {u v : LogSpace} {f g : ℝ → ℂ}
    (hu : Represents u f) (hv : Represents v g) : Represents (u+v) (fun x => f x+g x) := by
  unfold Represents at *
  rw [map_add]
  filter_upwards [Lp.coeFn_add (FT u) (FT v),hu,hv] with x h hf hg
  simpa only [Pi.add_apply,hf,hg] using h

private theorem represents_smul (c : ℂ) {u : LogSpace} {f : ℝ → ℂ} (hu : Represents u f) :
    Represents (c • u) (fun x => c*f x) := by
  unfold Represents at *
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (FT u),hu] with x h hf
  simpa only [Pi.smul_apply,smul_eq_mul,hf] using h

private theorem represents_sum {α : Type*} (S : Finset α)
    (u : α → LogSpace) (f : α → ℝ → ℂ) (h : ∀ i, Represents (u i) (f i)) :
    Represents (∑ i ∈ S, u i) (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold Represents
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure ℝ))] with x hx
    exact hx
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using represents_add (h i) ih

/-- Scalar for the physical lower-order jet. Multiplying the whole expansion by k!
restores the raw polynomial wave y^k rather than its factorial normalization. -/
def physicalCoeff (ν δ : ℝ) (k j i : ℕ) : ℂ :=
  JetRemainder.principal ν δ j i / ((k-i).factorial:ℂ)

theorem physicalCoeff_limit (ν : ℝ) (k j i : ℕ) : Tendsto (fun δ : ℝ => physicalCoeff ν δ k j i)
    (𝓝 0) (𝓝 (physicalCoeff ν 0 k j i)) :=
  (JetRemainder.principal_limit ν j i).div_const _

/-- V of the exact damped polynomial jet, as a finite sum of genuine lower-order
damped jets plus the strongly convergent L² regular component. -/
theorem V_jetL2 (k : ℕ) (ν δ : ℝ) (hd : 0 < δ) :
    V (jetL2 k ν δ hd) = (k.factorial:ℂ) •
      ((∑ j ∈ Finset.range (k+1), ∑ i ∈ Finset.range (j+1),
        physicalCoeff ν δ k j i • jetL2 (k-i) ν δ hd) + JetRemainder.regular ν k δ) := by
  let z := fun ξ : ℝ => (δ:ℂ)+↑(2*Real.pi*(ξ-ν))*I
  have hj (r : ℕ) := jet_fourier_rep r ν δ hd
  have hsum (j i : ℕ) : Represents (physicalCoeff ν δ k j i • jetL2 (k-i) ν δ hd)
      (fun ξ => JetRemainder.principal ν δ j i / (z ξ)^(k-i+1)) := by
    apply (represents_smul _ (hj (k-i))).trans
    apply ae_of_all
    intro ξ
    change physicalCoeff ν δ k j i * (((k-i).factorial:ℂ) / (z ξ)^(k-i+1)) = _
    unfold physicalCoeff
    have hfact : ((k-i).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k-i)
    field_simp [hfact]
  have hreg : Represents (JetRemainder.regular ν k δ) (JetRemainder.regularFn ν k δ) := by
    change ⇑(FT (FT.symm _)) =ᵐ[volume] _
    rw [FT.apply_symm_apply]
    exact (JetRemainder.regular_memLp ν k δ).coeFn_toLp
  have rhs := represents_smul (k.factorial:ℂ) (represents_add
    (represents_sum (Finset.range (k+1)) _ _ fun j => represents_sum (Finset.range (j+1)) _ _
        (hsum j)) hreg)
  apply FT.injective
  apply Lp.ext
  filter_upwards [fourier_unitaryMultiplier v v_continuous.measurable v_norm (jetL2 k ν δ hd),
      hj k,rhs]
    with ξ hV hhk hrhs
  change FT (V _) ξ = v ξ * FT _ ξ at hV
  rw [hV,hhk,hrhs]
  have hsp := JetRemainder.split ν δ hd k ξ
  change v ξ / (z ξ)^(k+1) = _ at hsp
  change v ξ * ((k.factorial:ℂ)/(z ξ)^(k+1)) = (k.factorial:ℂ) * _
  rw [←hsp]
  ring

end ArithmeticHeight.AbelPacket
