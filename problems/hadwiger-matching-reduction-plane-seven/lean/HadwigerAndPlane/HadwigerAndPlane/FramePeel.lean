import Mathlib
import HadwigerAndPlane.FrameImageCap
import HadwigerAndPlane.PeelProc

set_option autoImplicit false

/-!
# The frame-law instance of the peeling constraints

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: pin spaces and the rank modulo the pins (Section 4), the peeling procedure,
and eq:reference-image-cap. Definitions and proofs are ours, from mathlib alone; the Lean code of
the claim is not used.

* `FramePin`: a pin state; at each component a nominal plus basis `Ap e` (with a left inverse)
  with prescribed images `B e`, and a nominal minus basis `Am e` with prescribed images `b e`.
* `FrameSpace`: pairs of raw vertices over independent components; `frameNu` the uniform law.
* `framePin`, `framePinRank`, `frameConstraints`: the pinned event, the nominal rank of the pins,
  and every move of the procedure (rank `t ≥ 1` added, conditioning stays inside the new pins).
* `framePinRoot`: no pins; rank `0` and the whole space (`mem_framePin_root`).
* `frame_peelConstraints`: the frame law satisfies `PeelConstraints` for every
  `N ≥ (4(d + h) + 8 |ℰ|) / ε`, uniformly in the rank.
* `frame_peelConstraints_witness`: one fixed instance of the hypotheses (regression guard).
-/

namespace HadwigerAndPlane

open Matrix

section FramePeel

variable {ι : Type*} {d h N : ℕ}

/-- A pin state (Section 4): at each component, a basis of the plus pin space in the joint nominal
plus space of both endpoints with its exact images, and the same for minus. -/
structure FramePin (ι : Type*) (d h N : ℕ) where
  /-- plus rank at each component -/
  rp : ι → ℕ
  /-- minus rank at each component -/
  rm : ι → ℕ
  /-- plus pin basis -/
  Ap : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (Fin (rp e)) (ZMod 2)
  /-- a left inverse of the plus pin basis -/
  Ap' : ∀ e, Matrix (Fin (rp e)) ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (ZMod 2)
  hAp : ∀ e, Ap' e * Ap e = 1
  /-- prescribed plus images -/
  B : ∀ e, Matrix (Fin N) (Fin (rp e)) (ZMod 2)
  /-- minus pin basis -/
  Am : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (Fin (rm e)) (ZMod 2)
  /-- a left inverse of the minus pin basis -/
  Am' : ∀ e, Matrix (Fin (rm e)) ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (ZMod 2)
  hAm : ∀ e, Am' e * Am e = 1
  /-- prescribed minus images -/
  b : ∀ e, Fin (rm e) → Fin N → ZMod 2

/-- Pairs of raw vertices over independent components. -/
abbrev FrameSpace (h N : ℕ) (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2)) :=
  ∀ e, CompRaw h N (E₁ e) (E₂ e)

instance frameSpace_finite [Finite ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2)) :
    Finite (FrameSpace h N E₁ E₂) := by
  have : ∀ e, Finite (CompRaw h N (E₁ e) (E₂ e)) := fun _ => Subtype.finite
  exact Pi.finite

/-- The uniform law `μ²` on pairs of raw vertices. -/
noncomputable def frameNu (h N : ℕ) (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    (_x : FrameSpace h N E₁ E₂) : ℝ :=
  (Nat.card (FrameSpace h N E₁ E₂) : ℝ)⁻¹

theorem frameNu_nonneg (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    (x : FrameSpace h N E₁ E₂) : 0 ≤ frameNu h N E₁ E₂ x := by
  unfold frameNu
  positivity

/-- The pinned event of a pin state. -/
noncomputable def framePin [Finite ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    (p : FramePin ι d h N) :
    Finset (FrameSpace h N E₁ E₂) :=
  (Set.toFinite {x : FrameSpace h N E₁ E₂ |
    ∀ e, CompEv (p.Ap e) (p.B e) (p.Am e) (p.b e) (x e).1}).toFinset

/-- The rank of the pins (Section 4), nominal: the sum over components and signs. -/
def framePinRank [Fintype ι] (p : FramePin ι d h N) : ℕ :=
  ∑ e, p.rp e + ∑ e, p.rm e

/-- The moves of the procedure (Section 4): a constraint at `p` adds rank `t ≥ 1` modulo the pins,
and conditioning on it inside `Pin p` stays inside the extended pins `p'`. -/
def frameConstraints [Fintype ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    [DecidableEq (FrameSpace h N E₁ E₂)] (p : FramePin ι d h N) :
    Set (Finset (FrameSpace h N E₁ E₂) × ℕ × FramePin ι d h N) :=
  {c | 1 ≤ c.2.1 ∧ framePinRank c.2.2 = framePinRank p + c.2.1 ∧
    c.1 ∩ framePin E₁ E₂ p ⊆ framePin E₁ E₂ c.2.2}

/-- No pins. -/
def framePinRoot : FramePin ι d h N where
  rp _ := 0
  rm _ := 0
  Ap _ := 0
  Ap' _ := 0
  hAp _ := Matrix.ext fun i => i.elim0
  B _ := 0
  Am _ := 0
  Am' _ := 0
  hAm _ := Matrix.ext fun i => i.elim0
  b _ := 0

theorem framePinRank_root [Fintype ι] : framePinRank (framePinRoot : FramePin ι d h N) = 0 := by
  simp [framePinRank, framePinRoot]

theorem mem_framePin_root [Finite ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    (x : FrameSpace h N E₁ E₂) : x ∈ framePin E₁ E₂ (framePinRoot : FramePin ι d h N) := by
  rw [framePin, Set.Finite.mem_toFinset]
  intro e
  refine ⟨?_, ?_⟩
  · unfold PlusEv
    exact Matrix.ext fun _ j => j.elim0
  · funext j
    exact j.elim0

/-- The mass of a pinned event under the uniform law. -/
theorem sum_frameNu_framePin [Finite ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    (p : FramePin ι d h N) :
    ∑ x ∈ framePin E₁ E₂ p, frameNu h N E₁ E₂ x =
      (Nat.card {x : FrameSpace h N E₁ E₂ //
        ∀ e, CompEv (p.Ap e) (p.B e) (p.Am e) (p.b e) (x e).1} : ℝ) /
        Nat.card (FrameSpace h N E₁ E₂) := by
  simp only [framePin, frameNu, Finset.sum_const, nsmul_eq_mul]
  rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq, div_eq_mul_inv]
  rfl

/-- The frame law satisfies the peeling constraints (Section 4, with eq:reference-image-cap): every
move to a pin state `p'` of rank `rk p' ≥ 1` has pinned mass at most `2 ^ (-(1 - ε) rk p' N)`, for
every `N ≥ (4(d + h) + 8 |ℰ|) / ε`. -/
theorem frame_peelConstraints [Fintype ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    [DecidableEq (FrameSpace h N E₁ E₂)] {ε : ℝ} (hε : 0 < ε)
    (hNε : (2 * ((2 * (d + h) : ℕ) : ℝ) + 8 * (Fintype.card ι : ℝ)) / ε ≤ (N : ℝ))
    (hN : 2 * 2 ^ (d + h) ≤ 2 ^ (N - 2 * (d + h))) :
    PeelConstraints (frameNu h N E₁ E₂) framePinRank (framePin E₁ E₂)
      (frameConstraints E₁ E₂) ε N := by
  intro p c hc
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨h1, h2, h3, ?_⟩
  have hrk : ∑ e, Fintype.card (Fin (c.2.2.rp e)) + ∑ e, Fintype.card (Fin (c.2.2.rm e)) =
      framePinRank c.2.2 := by
    simp [framePinRank]
  have hcap := reference_image_cap_components E₁ E₂ c.2.2.Ap c.2.2.Ap' c.2.2.hAp c.2.2.B
    c.2.2.Am c.2.2.Am' c.2.2.hAm c.2.2.b hε hNε hN (by rw [hrk, h2]; omega)
  rw [hrk] at hcap
  rw [sum_frameNu_framePin]
  exact hcap

/-- Satisfiability witness of the hypotheses of `frame_peelConstraints` (regression guard, one
fixed instance): `d = 0`, `h = 1`, one component, `N = 24`, `ε = 1/2`. -/
theorem frame_peelConstraints_witness :
    (0 : ℝ) < 1 / 2 ∧
      (2 * ((2 * (0 + 1) : ℕ) : ℝ) + 8 * (Fintype.card Unit : ℝ)) / (1 / 2) ≤ ((24 : ℕ) : ℝ) ∧
      2 * 2 ^ (0 + 1) ≤ 2 ^ (24 - 2 * (0 + 1)) :=
  ⟨reference_image_cap_components_witness.1, reference_image_cap_components_witness.2.1,
    reference_image_cap_components_witness.2.2.1⟩

end FramePeel

end HadwigerAndPlane
