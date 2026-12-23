import Mathlib
import HadwigerAndPlane.CutProfile

set_option autoImplicit false

/-!
# The kernel of the cut map

Lemma lem:cut-kernel of the preprint (OpenAI, "A counterexample to Hadwiger's conjecture",
23 September 2026, Section 2), read as literature and credited. Definitions and proofs are ours,
from mathlib alone; the Lean code of the claim is not used.

* `entry_eq_zero_of_mem_at`: a matrix of `W_l` vanishes on every row and column of a coordinate of
  `O_{d,t}` with `l ∉ I_d` (Section 2).
* `oMask`, `zeroO`, `oProj` (the coordinate projection setting all `O`-variables to zero, on both
  matrix factors), `oProj_pointMoment`, `oProj_mem_star` and `oProj_eq_self` (Section 2).
* `card_tagWindow_le`, `exists_mem_not_window` (a strict majority of tags leaves every window).
* `mem_star_iff_forall_mem_at`: the intersection of `W_l` over a strict majority of tags is `W_*`
  (first sentence of lem:cut-kernel), with `univ_strict_majority` (all tags are a strict majority;
  the satisfiability witness of its hypothesis at every `g ≥ 1`).
* `cut_rep_diff_const` and `cutMap_const`: two representations of one cut profile differ by a
  constant tuple with value in `W_*`, and every constant tuple is in the kernel of the cut map
  (second sentence of lem:cut-kernel).
-/

namespace HadwigerAndPlane

open Matrix

section CutKernel

variable {g n b j : ℕ}

/-- In `W_l`, every row and column of a coordinate of `O_{d,t}` with `l ∉ I_d` vanishes (Section 2).
-/
theorem entry_eq_zero_of_mem_at {l : ZMod g} {M : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)}
    (hM : M ∈ momentSpaceAt (n := n) (b := b) j l) {d t : ZMod g} (hd : l ∉ tagWindow g d)
    (u : SelMono b j) (i : Fin n) (a : Coord g n b j) :
    M (u, some (Sum.inl (d, t), i)) a = 0 ∧ M a (u, some (Sum.inl (d, t), i)) = 0 := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, z, hz, rfl⟩ := hx
    have h0 := hz d t i hd
    simp [pointMoment, vecMulVec_apply, pointVec, h0]
  | zero => simp
  | add x y _ _ hx hy => simp [hx.1, hy.1, hx.2, hy.2]
  | smul r x _ hx => simp [hx.1, hx.2]

/-- The mask of the coordinate projection: `0` on the `O`-coordinates, `1` elsewhere. -/
def oMask : Coord g n b j → ZMod 2
  | (_, some (Sum.inl _, _)) => 0
  | (_, some (Sum.inr _, _)) => 1
  | (_, none) => 1

/-- The base value with every `O`-block set to zero. -/
def zeroO (z : BaseCoord g n → ZMod 2) : BaseCoord g n → ZMod 2
  | (Sum.inl _, _) => 0
  | (Sum.inr k, i) => z (Sum.inr k, i)

theorem oFree_zeroO (z : BaseCoord g n → ZMod 2) : OFree (zeroO z) := fun _ _ _ => rfl

theorem oMask_mul_pointVec (s : Fin b → ZMod 2) (z : BaseCoord g n → ZMod 2)
    (a : Coord g n b j) : oMask a * pointVec s z a = pointVec s (zeroO z) a := by
  rcases a with ⟨u, _ | ⟨p | k, i⟩⟩ <;> simp [oMask, pointVec, zeroO]

/-- The coordinate projection setting all `O`-variables to zero, applied on both matrix factors
(Section 2). -/
def oProj (g n b j : ℕ) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) →ₗ[ZMod 2]
      Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) where
  toFun M := Matrix.of fun a c => oMask a * oMask c * M a c
  map_add' M N := by
    ext a c
    simp [mul_add]
  map_smul' r M := by
    ext a c
    simp only [of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem oProj_apply (M : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) (a c : Coord g n b j) :
    oProj g n b j M a c = oMask a * oMask c * M a c := rfl

/-- The projection sends a point moment to the point moment of the `O`-free base value. -/
theorem oProj_pointMoment (s : Fin b → ZMod 2) (z : BaseCoord g n → ZMod 2) :
    oProj g n b j (pointMoment s z) = pointMoment s (zeroO z) := by
  ext a c
  rw [oProj_apply, pointMoment, pointMoment, vecMulVec_apply, vecMulVec_apply,
    ← oMask_mul_pointVec, ← oMask_mul_pointVec]
  ring

/-- The projection maps `W` into `W_*` (Section 2). -/
theorem oProj_mem_star {M : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)}
    (hM : M ∈ momentSpace g n b j) : oProj g n b j M ∈ momentSpaceStar g n b j := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, z, rfl⟩ := hx
    rw [oProj_pointMoment]
    exact Submodule.subset_span ⟨s, zeroO z, oFree_zeroO z, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

/-- A matrix vanishing on every `O` row and column is fixed by the projection (Section 2). -/
theorem oProj_eq_self {M : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)}
    (h : ∀ (u : SelMono b j) (d t : ZMod g) (i : Fin n) (a : Coord g n b j),
      M (u, some (Sum.inl (d, t), i)) a = 0 ∧ M a (u, some (Sum.inl (d, t), i)) = 0) :
    oProj g n b j M = M := by
  ext a c
  rw [oProj_apply]
  rcases a with ⟨u, _ | ⟨⟨d, t⟩ | k, i⟩⟩ <;> rcases c with ⟨u', _ | ⟨⟨d', t'⟩ | k', i'⟩⟩ <;>
    simp [oMask, h]

/-- A window has at most `(g - 1) / 2` tags. -/
theorem card_tagWindow_le (d : ZMod g) : (tagWindow g d).card ≤ (g - 1) / 2 := by
  unfold tagWindow
  exact Finset.card_image_le.trans (by simp)

/-- A strict majority of tags is not inside any window (Section 2). -/
theorem exists_mem_not_window {T : Finset (ZMod g)} (hT : g < 2 * T.card) (d : ZMod g) :
    ∃ l ∈ T, l ∉ tagWindow g d := by
  by_contra h
  have hs : T ⊆ tagWindow g d := fun l hl => by
    by_contra hn
    exact h ⟨l, hl, hn⟩
  have h1 := Finset.card_le_card hs
  have h2 := card_tagWindow_le (g := g) d
  omega

/-- lem:cut-kernel, first sentence (Section 2): the intersection of `W_l` over a strict majority `T`
of tags is `W_*`. -/
theorem mem_star_iff_forall_mem_at {T : Finset (ZMod g)} (hT : g < 2 * T.card)
    (M : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    (∀ l ∈ T, M ∈ momentSpaceAt (n := n) (b := b) j l) ↔ M ∈ momentSpaceStar g n b j := by
  constructor
  · intro h
    obtain ⟨l0, hl0⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    have hW : M ∈ momentSpace g n b j := momentSpaceAt_le l0 (h l0 hl0)
    have hfix : oProj g n b j M = M := oProj_eq_self fun u d t i a => by
      obtain ⟨l, hl, hld⟩ := exists_mem_not_window hT d
      exact entry_eq_zero_of_mem_at (h l hl) hld u i a
    rw [← hfix]
    exact oProj_mem_star hW
  · intro h l _
    exact momentSpaceStar_le_at l h

/-- All tags form a strict majority (the hypothesis of `mem_star_iff_forall_mem_at` holds at
`T = univ` for every `g ≥ 1`). -/
theorem univ_strict_majority (g : ℕ) [NeZero g] :
    g < 2 * (Finset.univ : Finset (ZMod g)).card := by
  rw [Finset.card_univ, ZMod.card]
  have := NeZero.pos g
  omega

/-- Over `ZMod 2` every matrix is its own negative. -/
theorem neg_eq_self_zmod_two {α β : Type*} (A : Matrix α β (ZMod 2)) : -A = A := by
  ext a c
  exact ZMod.neg_eq_self_mod_two (A a c)

/-- lem:cut-kernel, second sentence (Section 2): two representations of one cut profile differ by a
constant tuple with value in `W_*`. -/
theorem cut_rep_diff_const [NeZero g]
    {w w' : ZMod g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)}
    (hw : ∀ l, w l ∈ momentSpaceAt (n := n) (b := b) j l)
    (hw' : ∀ l, w' l ∈ momentSpaceAt (n := n) (b := b) j l)
    (h : cutMap g n b j w = cutMap g n b j w') :
    ∃ c ∈ momentSpaceStar g n b j, ∀ l, w l - w' l = c := by
  have hpair : ∀ l l', w l - w' l = w l' - w' l' := by
    intro l l'
    by_cases hll : l = l'
    · rw [hll]
    · have he : ({l, l'} : Finset (ZMod g)).card = 2 := Finset.card_pair hll
      have hc := congrFun h ⟨{l, l'}, he⟩
      rw [cutMap_apply, cutMap_apply, Finset.sum_pair hll, Finset.sum_pair hll] at hc
      have h1 : w l - w' l = w' l' - w l' := by
        rw [sub_eq_sub_iff_add_eq_add, hc, add_comm]
      rw [h1, ← neg_sub, neg_eq_self_zmod_two]
  refine ⟨w 0 - w' 0, ?_, fun l => hpair l 0⟩
  refine (mem_star_iff_forall_mem_at (univ_strict_majority g) _).1 fun l _ => ?_
  rw [← hpair l 0]
  exact sub_mem (hw l) (hw' l)

/-- lem:cut-kernel, converse (Section 2): every constant tuple lies in the kernel of the cut map. -/
theorem cutMap_const (c : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    cutMap g n b j (fun _ => c) = 0 := by
  funext e
  rw [cutMap_apply, Finset.sum_const, e.2, two_nsmul, Pi.zero_apply]
  ext a a'
  rw [Matrix.add_apply, Matrix.zero_apply]
  exact CharTwo.add_self_eq_zero (c a a')

end CutKernel

end HadwigerAndPlane
