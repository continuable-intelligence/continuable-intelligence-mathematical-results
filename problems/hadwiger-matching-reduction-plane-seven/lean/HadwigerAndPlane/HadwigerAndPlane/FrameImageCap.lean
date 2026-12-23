import Mathlib
import HadwigerAndPlane.FrameComponentCap
import HadwigerAndPlane.ReferenceCap

set_option autoImplicit false

/-!
# The reference image cap over all components

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Lemma lem:frame-images (c) with eq:reference-image-cap (Section 4) and the
end of its proof: componentwise, with a fixed total conditioning factor, the bound is
`4 ^ |ℰ| 2 ^ (-t₊ N - (N - 2(d + h)) t₋)`, and for large `N` this is at most `2 ^ (-(1 - ε) t N)`.
Definitions and proofs are ours, from mathlib alone; the Lean code of the claim is not used.

* `CompRaw`: the raw law of one component, raw frames of both endpoints over `ZMod 2`.
* `CompEv`: the event that the plus images of a nominal basis `Ap` and the minus images of a
  nominal basis `Am` equal prescribed vectors.
* `card_compEv_le`: `|CompEv| 2 ^ (|tp| N + (N - 2(d + h)) |tm|) ≤ 16 |CompRaw|`.
* `reference_image_cap_components`: under the uniform law on independent components, the probability
  that all prescribed images are attained is at most `2 ^ (-(1 - ε) (t₊ + t₋) N)` once
  `N ≥ (4(d + h) + 8 |ℰ|) / ε`.
* `reference_image_cap_components_witness`: one fixed instance of the hypotheses (regression
  guard, not evidence).
-/

namespace HadwigerAndPlane

open Matrix

section ImageCap

variable {d : ℕ}

/-- The raw law of one component over `ZMod 2`: raw frames of both endpoints. -/
abbrev CompRaw (h N : ℕ) (E₁ E₂ : Matrix (Fin d) (Fin d) (ZMod 2)) :=
  {z : (PlusFrame (ZMod 2) d h N × PlusFrame (ZMod 2) d h N) ×
      (PlusFrame (ZMod 2) d h N × PlusFrame (ZMod 2) d h N) // IsRawPair E₁ z.1 ∧ IsRawPair E₂ z.2}

/-- The prescribed-image event of one component: plus images of the nominal basis `Ap` equal `B`
and minus images of the nominal basis `Am` equal `b`. -/
def CompEv {h N : ℕ} {tp tm : Type*} (Ap : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) tp (ZMod 2))
    (B : Matrix (Fin N) tp (ZMod 2)) (Am : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) tm (ZMod 2))
    (b : tm → Fin N → ZMod 2)
    (z : (PlusFrame (ZMod 2) d h N × PlusFrame (ZMod 2) d h N) ×
      (PlusFrame (ZMod 2) d h N × PlusFrame (ZMod 2) d h N)) : Prop :=
  PlusEv Ap B (z.1.1, z.2.1) ∧ MinusEv Am b (z.1.2, z.2.2)

/-- On `CompRaw` over `ZMod 2`. -/
theorem card_compEv_le {h N : ℕ} (E₁ E₂ : Matrix (Fin d) (Fin d) (ZMod 2))
    {tp tm : Type*} [Fintype tp] [DecidableEq tp] [Fintype tm] [DecidableEq tm]
    (Ap : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) tp (ZMod 2))
    (Ap' : Matrix tp ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (ZMod 2)) (hAp : Ap' * Ap = 1)
    (B : Matrix (Fin N) tp (ZMod 2)) (Am : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) tm (ZMod 2))
    (Am' : Matrix tm ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (ZMod 2)) (hAm : Am' * Am = 1)
    (b : tm → Fin N → ZMod 2) (hN : 2 * 2 ^ (d + h) ≤ 2 ^ (N - 2 * (d + h))) :
    Nat.card {x : CompRaw h N E₁ E₂ // CompEv Ap B Am b x.1} *
        2 ^ (Fintype.card tp * N + (N - 2 * (d + h)) * Fintype.card tm) ≤
      16 * Nat.card (CompRaw h N E₁ E₂) := by
  have hK : Nat.card (ZMod 2) = 2 := by simp
  have h1 := component_prescription_le E₁ E₂ Ap Ap' hAp B Am Am' hAm b (by rwa [hK])
  rw [hK] at h1
  rwa [Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
    (fun z => IsRawPair E₁ z.1 ∧ IsRawPair E₂ z.2) (CompEv Ap B Am b)).trans
      (Equiv.subtypeEquivRight fun _ => and_assoc))]

/-- Eq:reference-image-cap (Section 4, proof 150-158): on independent components with the uniform
raw law, the probability that the plus images of the nominal bases `Ap e` (total rank `t₊`) and the
minus images of the nominal bases `Am e` (total rank `t₋`) all equal prescribed vectors is at most
`2 ^ (-(1 - ε) (t₊ + t₋) N)`, for every `N ≥ (4(d + h) + 8 |ℰ|) / ε` and `t₊ + t₋ ≥ 1`. -/
theorem reference_image_cap_components {h N : ℕ} {ι : Type*} [Fintype ι]
    (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    {tp tm : ι → Type*} [∀ e, Fintype (tp e)] [∀ e, DecidableEq (tp e)]
    [∀ e, Fintype (tm e)] [∀ e, DecidableEq (tm e)]
    (Ap : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (tp e) (ZMod 2))
    (Ap' : ∀ e, Matrix (tp e) ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (ZMod 2))
    (hAp : ∀ e, Ap' e * Ap e = 1) (B : ∀ e, Matrix (Fin N) (tp e) (ZMod 2))
    (Am : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (tm e) (ZMod 2))
    (Am' : ∀ e, Matrix (tm e) ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (ZMod 2))
    (hAm : ∀ e, Am' e * Am e = 1) (b : ∀ e, tm e → Fin N → ZMod 2) {ε : ℝ} (hε : 0 < ε)
    (hNε : (2 * ((2 * (d + h) : ℕ) : ℝ) + 8 * (Fintype.card ι : ℝ)) / ε ≤ (N : ℝ))
    (hN : 2 * 2 ^ (d + h) ≤ 2 ^ (N - 2 * (d + h)))
    (ht : 1 ≤ ∑ e, Fintype.card (tp e) + ∑ e, Fintype.card (tm e)) :
    (Nat.card {f : ∀ e, CompRaw h N (E₁ e) (E₂ e) //
        ∀ e, CompEv (Ap e) (B e) (Am e) (b e) (f e).1} : ℝ) /
        Nat.card (∀ e, CompRaw h N (E₁ e) (E₂ e)) ≤
      (2 : ℝ) ^ (-(1 - ε) *
        ((∑ e, Fintype.card (tp e) + ∑ e, Fintype.card (tm e) : ℕ) : ℝ) * N) := by
  classical
  set s := 2 * (d + h) with hs
  set TP := ∑ e, Fintype.card (tp e) with hTP
  set TM := ∑ e, Fintype.card (tm e) with hTM
  set Q := TP * N + (N - s) * TM with hQ
  -- the count bound over all components
  have hfin : ∀ e, Finite (CompRaw h N (E₁ e) (E₂ e)) := fun _ => Subtype.finite
  have hcount := card_pi_prescription_le
    (fun e (x : CompRaw h N (E₁ e) (E₂ e)) => CompEv (Ap e) (B e) (Am e) (b e) x.1) 2 N s 16
    (fun e => Fintype.card (tp e)) (fun e => Fintype.card (tm e))
    fun e => card_compEv_le (E₁ e) (E₂ e) (Ap e) (Ap' e) (hAp e) (B e) (Am e) (Am' e) (hAm e)
      (b e) hN
  set num := Nat.card {f : ∀ e, CompRaw h N (E₁ e) (E₂ e) //
    ∀ e, CompEv (Ap e) (B e) (Am e) (b e) (f e).1}
  set tot := Nat.card (∀ e, CompRaw h N (E₁ e) (E₂ e))
  -- `s < N` from the injectivity margin
  have hsN : s ≤ N := by
    by_contra hlt
    have h0 : N - s = 0 := by omega
    rw [h0, pow_zero] at hN
    have := Nat.one_le_two_pow (n := d + h)
    omega
  -- the assembly at `E := 2 |ℰ|`
  have hth := assembly_threshold (N := (N : ℝ)) (s := (s : ℝ)) (E := 2 * Fintype.card ι) hε
    (Nat.cast_nonneg _) (by
      convert hNε using 2
      push_cast
      ring)
  have hA := reference_cap_assembly (tp := TP) (tm := TM) hε.le (Nat.cast_nonneg _) hth.1 hth.2 ht
  have hQr : (2 : ℝ) ^ (-((TP : ℝ) * N + ((N : ℝ) - s) * TM)) = ((2 : ℝ) ^ Q)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast]
    congr 2
    rw [hQ]
    push_cast [Nat.cast_sub hsN]
    ring
  rw [hQr] at hA
  have h16 : (16 : ℝ) ^ Fintype.card ι = (4 : ℝ) ^ (2 * Fintype.card ι) := by
    rw [pow_mul]
    norm_num
  have hnum : (num : ℝ) * 2 ^ Q ≤ 16 ^ Fintype.card ι * tot := by exact_mod_cast hcount
  rcases Nat.eq_zero_or_pos tot with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    have h2 : (0 : ℝ) < 2 ^ Q := by positivity
    calc (num : ℝ) = num * 2 ^ Q * ((2 : ℝ) ^ Q)⁻¹ := by field_simp
      _ ≤ 16 ^ Fintype.card ι * tot * ((2 : ℝ) ^ Q)⁻¹ :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (4 ^ (2 * Fintype.card ι) * ((2 : ℝ) ^ Q)⁻¹) * tot := by rw [h16]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)

/-- Satisfiability witness of the hypotheses of `reference_image_cap_components` (regression guard,
one fixed instance): `d = 0`, `h = 1`, one component, `N = 24`, `ε = 1/2`, identity bases of both
signs (total rank `4`): `0 < 1/2`, `(2 · 2 + 8 · 1) / (1/2) ≤ 24`, `2 · 2 ^ 1 ≤ 2 ^ 22`,
`1 ≤ 2 + 2`, and the identity is its own left inverse. -/
theorem reference_image_cap_components_witness :
    (0 : ℝ) < 1 / 2 ∧
      (2 * ((2 * (0 + 1) : ℕ) : ℝ) + 8 * (Fintype.card Unit : ℝ)) / (1 / 2) ≤ ((24 : ℕ) : ℝ) ∧
      2 * 2 ^ (0 + 1) ≤ 2 ^ (24 - 2 * (0 + 1)) ∧
      1 ≤ ∑ _e : Unit, Fintype.card (Fin 0 ⊕ Fin 1 ⊕ (Fin 0 ⊕ Fin 1)) +
        ∑ _e : Unit, Fintype.card (Fin 0 ⊕ Fin 1 ⊕ (Fin 0 ⊕ Fin 1)) ∧
      (1 : Matrix ((Fin 0 ⊕ Fin 1) ⊕ (Fin 0 ⊕ Fin 1)) ((Fin 0 ⊕ Fin 1) ⊕ (Fin 0 ⊕ Fin 1))
        (ZMod 2)) * 1 = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by simp, Matrix.one_mul 1⟩

end ImageCap

end HadwigerAndPlane
