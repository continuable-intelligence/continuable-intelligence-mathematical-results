import Mathlib
import HadwigerAndPlane.RawFrame

set_option autoImplicit false

/-!
# Fibre invariance of the raw frame law under the general linear group

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the proof of lem:frame-images (a) (Section 4): the raw law is invariant
under `L` on the plus side and `L⁻ᵀ` on the minus side, and the action is transitive on injective
plus frames. Definitions and proofs are ours, from mathlib alone; the Lean code of the claim is not
used.

* `RawCompletions E P X`: the completions `(Q, Y)` with `IsRawFrame E P Q X Y`.
* `card_rawFrame_transport`: mutually inverse `L, M` with `L P = P'`, `L X = X'` make the completion
  sets equinumerous through `(Q, Y) ↦ (Mᵀ Q, Mᵀ Y)`.
* `exists_frame_transport`: two injective plus frames differ by an invertible matrix (complements of
  the two ranges have equal dimension).
* `card_rawFrame_eq`: over a field, the number of raw completions of an injective plus frame does
  not depend on the plus frame. Hence the plus marginal of the uniform raw law is uniform on
  injective plus frames.

Witnesses: `frame_transport_witness` and `plusFrame_injective_witness` (injective plus frames exist
once `2(d + h) ≤ N`, the paper's own hypothesis, by `rawFrame_nonempty`).
-/

namespace HadwigerAndPlane

open Matrix

section Transport

variable {F : Type*} [CommRing F] {d h N : ℕ}

/-- The raw completions `(Q, Y)` of a plus frame `(P, X)`. -/
def RawCompletions (E : Matrix (Fin d) (Fin d) F) (P : Matrix (Fin N) (Fin d) F)
    (X : Matrix (Fin N) (Fin h) F) : Set (Matrix (Fin N) (Fin d) F × Matrix (Fin N) (Fin h) F) :=
  {QY | IsRawFrame E P QY.1 X QY.2}

theorem transpose_transport {k : Type*} {L M : Matrix (Fin N) (Fin N) F}
    (hML : M * L = 1) {m : Type*} (A : Matrix (Fin N) m F) (B : Matrix (Fin N) k F) :
    (L * A)ᵀ * (Mᵀ * B) = Aᵀ * B := by
  have hT : Lᵀ * Mᵀ = 1 := by rw [← transpose_mul, hML, transpose_one]
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, hT, Matrix.one_mul]

theorem isRawFrame_transport {E : Matrix (Fin d) (Fin d) F} {P P' Q : Matrix (Fin N) (Fin d) F}
    {X X' Y : Matrix (Fin N) (Fin h) F} {L M : Matrix (Fin N) (Fin N) F} (hML : M * L = 1)
    (hP : L * P = P') (hX : L * X = X') (hQY : IsRawFrame E P Q X Y) :
    IsRawFrame E P' (Mᵀ * Q) X' (Mᵀ * Y) where
  plus_inj := by
    intro a b hab
    apply hQY.plus_inj
    have key : ∀ uv : (Fin d → F) × (Fin h → F),
        P' *ᵥ uv.1 + X' *ᵥ uv.2 = L *ᵥ (P *ᵥ uv.1 + X *ᵥ uv.2) := by
      intro uv
      rw [← hP, ← hX, mulVec_add, mulVec_mulVec, mulVec_mulVec]
    have hab' : L *ᵥ (P *ᵥ a.1 + X *ᵥ a.2) = L *ᵥ (P *ᵥ b.1 + X *ᵥ b.2) := by
      rw [← key a, ← key b]
      exact hab
    have := congrArg (M *ᵥ ·) hab'
    simpa only [mulVec_mulVec, hML, one_mulVec] using this
  minus_inj := by
    intro a b hab
    apply hQY.minus_inj
    have key : ∀ uv : (Fin d → F) × (Fin h → F),
        (Mᵀ * Q) *ᵥ uv.1 + (Mᵀ * Y) *ᵥ uv.2 = Mᵀ *ᵥ (Q *ᵥ uv.1 + Y *ᵥ uv.2) := by
      intro uv
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
    have hab' : Mᵀ *ᵥ (Q *ᵥ a.1 + Y *ᵥ a.2) = Mᵀ *ᵥ (Q *ᵥ b.1 + Y *ᵥ b.2) := by
      rw [← key a, ← key b]
      exact hab
    have hT : Lᵀ * Mᵀ = 1 := by rw [← transpose_mul, hML, transpose_one]
    have := congrArg (Lᵀ *ᵥ ·) hab'
    simpa only [mulVec_mulVec, hT, one_mulVec] using this
  gram := by rw [← hP, transpose_transport hML, hQY.gram]
  chan_left := by rw [← hX, transpose_transport hML, hQY.chan_left]
  chan_right := by rw [← hP, transpose_transport hML, hQY.chan_right]

/-- A pair of mutually inverse matrices carrying `[P, X]` to `[P', X']` makes the two completion
sets equinumerous, through `(Q, Y) ↦ (L⁻ᵀ Q, L⁻ᵀ Y)` (Section 4). -/
theorem card_rawFrame_transport (E : Matrix (Fin d) (Fin d) F) {P P' : Matrix (Fin N) (Fin d) F}
    {X X' : Matrix (Fin N) (Fin h) F} {L M : Matrix (Fin N) (Fin N) F} (hML : M * L = 1)
    (hLM : L * M = 1) (hP : L * P = P') (hX : L * X = X') :
    Nat.card (RawCompletions E P X) = Nat.card (RawCompletions E P' X') := by
  have hP' : M * P' = P := by rw [← hP, ← Matrix.mul_assoc, hML, Matrix.one_mul]
  have hX' : M * X' = X := by rw [← hX, ← Matrix.mul_assoc, hML, Matrix.one_mul]
  have hT1 : Lᵀ * Mᵀ = 1 := by rw [← transpose_mul, hML, transpose_one]
  have hT2 : Mᵀ * Lᵀ = 1 := by rw [← transpose_mul, hLM, transpose_one]
  refine Nat.card_congr
    { toFun := fun QY => ⟨(Mᵀ * QY.1.1, Mᵀ * QY.1.2), isRawFrame_transport hML hP hX QY.2⟩
      invFun := fun QY => ⟨(Lᵀ * QY.1.1, Lᵀ * QY.1.2), isRawFrame_transport hLM hP' hX' QY.2⟩
      left_inv := fun QY => ?_
      right_inv := fun QY => ?_ }
  · ext1
    simp only [← Matrix.mul_assoc, hT1, Matrix.one_mul]
  · ext1
    simp only [← Matrix.mul_assoc, hT2, Matrix.one_mul]

/-- Satisfiability witness of the hypotheses of `card_rawFrame_transport` (regression guard):
the identity transport. -/
theorem frame_transport_witness (P : Matrix (Fin N) (Fin d) F) (X : Matrix (Fin N) (Fin h) F) :
    (1 : Matrix (Fin N) (Fin N) F) * 1 = 1 ∧ (1 : Matrix (Fin N) (Fin N) F) * 1 = 1 ∧
      (1 : Matrix (Fin N) (Fin N) F) * P = P ∧ (1 : Matrix (Fin N) (Fin N) F) * X = X := by
  simp

end Transport

section Field

variable {K : Type*} [Field K] {d h N : ℕ}

/-- Two injective linear maps of one space into a finite-dimensional space differ by an
automorphism of the target (basis extension). -/
theorem exists_linearEquiv_comp {W V : Type*} [AddCommGroup W] [Module K W] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f f' : W →ₗ[K] V) (hf : Function.Injective f)
    (hf' : Function.Injective f') : ∃ g : V ≃ₗ[K] V, ∀ w, g (f w) = f' w := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range f)
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (LinearMap.range f')
  let e1 : LinearMap.range f ≃ₗ[K] LinearMap.range f' :=
    (LinearEquiv.ofInjective f hf).symm.trans (LinearEquiv.ofInjective f' hf')
  have hc : Module.finrank K C = Module.finrank K C' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := Submodule.finrank_add_eq_of_isCompl hC'
    have h3 := LinearEquiv.finrank_eq e1
    omega
  let e2 : C ≃ₗ[K] C' := LinearEquiv.ofFinrankEq C C' hc
  refine ⟨((Submodule.prodEquivOfIsCompl _ _ hC).symm.trans (e1.prodCongr e2)).trans
    (Submodule.prodEquivOfIsCompl _ _ hC'), fun w => ?_⟩
  have hs := Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hC
    (⟨f w, LinearMap.mem_range_self f w⟩ : LinearMap.range f)
  have he : e1 ⟨f w, LinearMap.mem_range_self f w⟩ = ⟨f' w, LinearMap.mem_range_self f' w⟩ := by
    have : (⟨f w, LinearMap.mem_range_self f w⟩ : LinearMap.range f) =
        LinearEquiv.ofInjective f hf w := rfl
    simp only [e1, this, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  simp only [LinearEquiv.trans_apply]
  rw [hs, LinearEquiv.prodCongr_apply, he, map_zero, Submodule.coe_prodEquivOfIsCompl']
  simp

/-- The plus map `(u, v) ↦ P u + X v` of a frame. -/
def plusMap (P : Matrix (Fin N) (Fin d) K) (X : Matrix (Fin N) (Fin h) K) :
    ((Fin d → K) × (Fin h → K)) →ₗ[K] (Fin N → K) :=
  (Matrix.toLin' P).coprod (Matrix.toLin' X)

theorem plusMap_apply (P : Matrix (Fin N) (Fin d) K) (X : Matrix (Fin N) (Fin h) K)
    (uv : (Fin d → K) × (Fin h → K)) : plusMap P X uv = P *ᵥ uv.1 + X *ᵥ uv.2 := by
  simp [plusMap]

/-- Two injective plus frames differ by an invertible matrix (Section 4: the action is transitive on
injective plus frames). -/
theorem exists_frame_transport {P P' : Matrix (Fin N) (Fin d) K} {X X' : Matrix (Fin N) (Fin h) K}
    (hPX : Function.Injective fun uv : (Fin d → K) × (Fin h → K) => P *ᵥ uv.1 + X *ᵥ uv.2)
    (hPX' : Function.Injective fun uv : (Fin d → K) × (Fin h → K) => P' *ᵥ uv.1 + X' *ᵥ uv.2) :
    ∃ L M : Matrix (Fin N) (Fin N) K, M * L = 1 ∧ L * M = 1 ∧ L * P = P' ∧ L * X = X' := by
  have hf : Function.Injective (plusMap P X) := by
    intro a b hab
    exact hPX (by simpa only [plusMap_apply] using hab)
  have hf' : Function.Injective (plusMap P' X') := by
    intro a b hab
    exact hPX' (by simpa only [plusMap_apply] using hab)
  obtain ⟨g, hg⟩ := exists_linearEquiv_comp _ _ hf hf'
  refine ⟨LinearMap.toMatrix' (g : (Fin N → K) →ₗ[K] (Fin N → K)),
    LinearMap.toMatrix' (g.symm : (Fin N → K) →ₗ[K] (Fin N → K)), ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext x
    simp
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext x
    simp
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun u => ?_
    have := hg (u, 0)
    simp only [plusMap_apply, mulVec_zero, add_zero] at this
    simpa [Matrix.toLin'_mul] using this
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have := hg (0, v)
    simp only [plusMap_apply, mulVec_zero, zero_add] at this
    simpa [Matrix.toLin'_mul] using this

/-- (lem:frame-images (a), Section 4): for every `E` and any two injective plus frames the sets of
raw completions are equinumerous. -/
theorem card_rawFrame_eq (E : Matrix (Fin d) (Fin d) K) {P P' : Matrix (Fin N) (Fin d) K}
    {X X' : Matrix (Fin N) (Fin h) K}
    (hPX : Function.Injective fun uv : (Fin d → K) × (Fin h → K) => P *ᵥ uv.1 + X *ᵥ uv.2)
    (hPX' : Function.Injective fun uv : (Fin d → K) × (Fin h → K) => P' *ᵥ uv.1 + X' *ᵥ uv.2) :
    Nat.card (RawCompletions E P X) = Nat.card (RawCompletions E P' X') := by
  obtain ⟨L, M, hML, hLM, hP, hX⟩ := exists_frame_transport hPX hPX'
  exact card_rawFrame_transport E hML hLM hP hX

/-- Satisfiability witness of the hypotheses of `card_rawFrame_eq` (regression guard): injective
plus frames exist once `2(d + h) ≤ N` (Section 2), by `rawFrame_nonempty`. -/
theorem plusFrame_injective_witness (hN : 2 * (d + h) ≤ N) :
    ∃ (P : Matrix (Fin N) (Fin d) K) (X : Matrix (Fin N) (Fin h) K),
      Function.Injective fun uv : (Fin d → K) × (Fin h → K) => P *ᵥ uv.1 + X *ᵥ uv.2 := by
  obtain ⟨P, _, X, _, hR⟩ := rawFrame_nonempty (0 : Matrix (Fin d) (Fin d) K) hN
  exact ⟨P, X, hR.plus_inj⟩

end Field

end HadwigerAndPlane
