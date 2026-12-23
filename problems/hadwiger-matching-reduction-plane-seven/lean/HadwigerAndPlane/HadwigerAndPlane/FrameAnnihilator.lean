import HadwigerAndPlane.FrameImage
import HadwigerAndPlane.FrameMinus

set_option autoImplicit false

/-!
# The minus translation space and prescribed minus images

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the proof of Lemma lem:frame-images (c), minus part (Section 4), with the
pairing of `V^-` and `V^+` by the dot product (Section 2). Definitions and proofs are ours, from
mathlib alone; the Lean code of the claim is not used.

* `natCard_dualAnnihilator`: for `S ≤ K^N`, `|S.dualAnnihilator| = |K| ^ (N - finrank S)`.
* `dotPerp`, `mem_dotPerp`, `natCard_dotPerp`, `pow_le_natCard_dotPerp`: the paper's `S^⊥`
  under the dot product, of size `|K| ^ (N - finrank S) ≥ |K| ^ (N - s)` when `finrank S ≤ s`.
* `colComb_coe`, `card_colComb_fiber_le`: columns `c₀ + c` with `c` in a submodule `W`
  (the translation space of the minus columns) and a coefficient matrix with a left inverse: every
  prescribed image has at most `|W| ^ k / |W| ^ t` solutions.
* `minus_image_prob_le`: over `ZMod 2`, prescribed minus images of a rank-`t` tuple have
  probability at most `2 ^ (-(N - s) t)` under uniform `S^⊥`-parts, for every remaining part.
* Fixed instance (regression guard, not evidence): `minus_image_witness`.
-/

namespace HadwigerAndPlane

open Module

section FrameAnnihilator

variable {K : Type*} [Field K] {N : ℕ}

/-- The dual annihilator of `S ≤ K^N` has `|K| ^ (N - finrank S)` elements. -/
theorem natCard_dualAnnihilator [Finite K] (S : Submodule K (Fin N → K)) :
    Nat.card S.dualAnnihilator = Nat.card K ^ (N - finrank K S) := by
  rw [Module.natCard_eq_pow_finrank (K := K)]
  congr 1
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  rw [Module.finrank_fin_fun] at h
  omega

/-- The annihilator `S^⊥` of `S ≤ K^N` under the dot product (Section 4). -/
def dotPerp (S : Submodule K (Fin N → K)) : Submodule K (Fin N → K) :=
  S.dualAnnihilator.comap (dotProductEquiv K (Fin N)).toLinearMap

theorem mem_dotPerp {S : Submodule K (Fin N → K)} {w : Fin N → K} :
    w ∈ dotPerp S ↔ ∀ v ∈ S, w ⬝ᵥ v = 0 := by
  simp [dotPerp, Submodule.mem_dualAnnihilator]

theorem natCard_dotPerp [Finite K] (S : Submodule K (Fin N → K)) :
    Nat.card (dotPerp S) = Nat.card K ^ (N - finrank K S) := by
  rw [← natCard_dualAnnihilator S]
  exact Nat.card_congr ((dotProductEquiv K (Fin N)).ofSubmodules (dotPerp S) S.dualAnnihilator
    (Submodule.map_comap_eq_of_surjective (dotProductEquiv K (Fin N)).surjective _)).toEquiv

theorem pow_le_natCard_dotPerp [Finite K] (S : Submodule K (Fin N → K)) {s : ℕ}
    (hS : finrank K S ≤ s) : Nat.card K ^ (N - s) ≤ Nat.card (dotPerp S) := by
  rw [natCard_dotPerp]
  exact Nat.pow_le_pow_right Nat.card_pos (by omega)

end FrameAnnihilator

section AffineFiber

variable {F M : Type*} [CommRing F] [AddCommGroup M] [Module F M] {k t : Type*} [Fintype k]

/-- `colComb` commutes with the inclusion of a submodule. -/
theorem colComb_coe (W : Submodule F M) (A : Matrix k t F) (c : k → W) :
    colComb A (fun i => (c i : M)) = fun j => (colComb (W := ↥W) A c j : M) := by
  ext j
  simp [colComb_apply]

/-- Lemma lem:frame-images (c), minus part (Section 4), affine form: columns `c₀ + c` with `c` in
the translation space `W`; when `A` has a left inverse, every prescribed image `b` has at most
`|W| ^ k / |W| ^ t` solutions `c`. -/
theorem card_colComb_fiber_le [Fintype t] [DecidableEq t] (W : Submodule F M)
    [Finite W] (A : Matrix k t F) (A' : Matrix t k F) (hA : A' * A = 1) (c₀ : k → M) (b : t → M) :
    Nat.card {c : k → W // colComb A (c₀ + fun i => (c i : M)) = b} * Nat.card W ^ Fintype.card t ≤
      Nat.card W ^ Fintype.card k := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hinj : Function.Injective fun (x : t → W) (j : t) => (x j : M) :=
    fun x y h => funext fun j => Subtype.ext (congrFun h j)
  by_cases h : ∃ b' : t → W, (fun j => (b' j : M)) = b - colComb A c₀
  · obtain ⟨b', hb'⟩ := h
    have e : {c : k → W // colComb A (c₀ + fun i => (c i : M)) = b} ≃
        {c : k → W // colComb A (0 + c) = b'} :=
      Equiv.subtypeEquivRight fun c => by
        rw [zero_add, map_add, ← eq_sub_iff_add_eq', ← hb', colComb_coe]
        exact hinj.eq_iff
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      card_colComb_fiber A A' hA 0 b']
  · have : IsEmpty {c : k → W // colComb A (c₀ + fun i => (c i : M)) = b} :=
      ⟨fun c => h ⟨colComb A c.1, by
        rw [← colComb_coe, eq_sub_iff_add_eq, add_comm, ← map_add]
        exact c.2⟩⟩
    rw [Nat.card_of_isEmpty, zero_mul]
    exact Nat.zero_le _

/-- Prescribed minus images (Section 4): over `ZMod 2`, with `finrank S ≤ s` and a coefficient
matrix with a left inverse, uniform `S^⊥`-parts meet every prescribed image with probability at most
`2 ^ (-(N - s) t)`, whatever the remaining parts `c₀`. -/
theorem minus_image_prob_le [Fintype t] [DecidableEq t] {N s : ℕ}
    (S : Submodule (ZMod 2) (Fin N → ZMod 2)) (hS : finrank (ZMod 2) S ≤ s)
    (A : Matrix k t (ZMod 2)) (A' : Matrix t k (ZMod 2)) (hA : A' * A = 1)
    (c₀ : k → Fin N → ZMod 2) (b : t → Fin N → ZMod 2) :
    (Nat.card {c : k → dotPerp S // colComb A (c₀ + fun i => (c i : Fin N → ZMod 2)) = b} : ℝ) /
        Nat.card (k → dotPerp S) ≤ ((2 : ℝ) ^ ((N - s) * Fintype.card t))⁻¹ := by
  have hfib := card_colComb_fiber_le (dotPerp S) A A' hA c₀ b
  have hlow := pow_le_natCard_dotPerp S hS
  rw [Nat.card_zmod] at hlow
  set w := Nat.card (dotPerp S)
  set f := Nat.card {c : k → dotPerp S // colComb A (c₀ + fun i => (c i : Fin N → ZMod 2)) = b}
  have hw : 0 < w := Nat.card_pos
  have key : f * 2 ^ ((N - s) * Fintype.card t) ≤ w ^ Fintype.card k := by
    calc f * 2 ^ ((N - s) * Fintype.card t) = f * (2 ^ (N - s)) ^ Fintype.card t := by
          rw [pow_mul]
      _ ≤ f * w ^ Fintype.card t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlow _)
      _ ≤ w ^ Fintype.card k := hfib
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := k), div_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast key

/-- Fixed instance of the hypotheses of `minus_image_prob_le` (regression guard, not evidence):
`S = ⊥`, `s = 0`, and the column with a left inverse of `image_fiber_witness`. -/
theorem minus_image_witness :
    ∃ (S : Submodule (ZMod 2) (Fin 2 → ZMod 2)) (s : ℕ), finrank (ZMod 2) S ≤ s ∧
      ∃ (A : Matrix (Fin 2) (Fin 1) (ZMod 2)) (A' : Matrix (Fin 1) (Fin 2) (ZMod 2)), A' * A = 1 :=
  ⟨⊥, 0, by simp, _, _, image_fiber_witness⟩

end AffineFiber

end HadwigerAndPlane
