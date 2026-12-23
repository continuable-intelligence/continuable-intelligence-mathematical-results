import Mathlib

set_option autoImplicit false

/-!
# Moment matrices and cut profiles

The objects of Section 2 of the preprint (OpenAI, "A counterexample to Hadwiger's conjecture",
23 September 2026) are read as literature and credited. Definitions and proofs are ours, from
mathlib alone; the Lean code of the claim is not used. The field is `F = ZMod 2`.

* `Component g` (`ℰ = binom(ℐ, 2)` with tags `ℐ = ℤ/gℤ`), `tagWindow g d`
  (`I_d = {d + 1, …, d + (g - 1)/2}`), `Block g` (the `g ^ 2 + 3` blocks `O_{d,t}`, `S`, `#`, `Z`),
  `BaseCoord g n` (their `n` bits each), `SelMono b j` (squarefree selector monomials of degree at
  most `j_*`), `Coord g n b j` (the coordinates of `ℬ = F^{p_*} ⊗ F^{1 + (g²+3) n}`), `selEval`,
  `pointVec` (`v(s, z) = p_s ⊗ (1, z)`, eq:point-evaluation), `pointMoment` (`v vᵀ`): Section 2-155.
* `momentSpace` (`W`), `momentSpaceAt` (`W_l`), `momentSpaceStar` (`W_*`), `cutMap` and
  `cutProfileSpace` (`𝒳`, eq:cut-profile-space): Section 2-169.
* `card_selMono` (`p_* = ∑_{i ≤ j_*} binom(b, i)`), `card_coord` (`dim ℬ = p_* (1 + (g² + 3) n)`),
  `momentSpaceStar_le_at`, `momentSpaceAt_le`, `transpose_eq_of_mem_momentSpace` (every element
  of `W` is symmetric), `mem_cutProfileSpace_iff` (the displayed form of `𝒳`) and
  `mem_momentSpace_of_mem_cutProfileSpace`.
-/

namespace HadwigerAndPlane

open Matrix

section CutProfile

/-- Components (Section 2): two-element sets of tags `ℤ/gℤ`. -/
abbrev Component (g : ℕ) := {e : Finset (ZMod g) // e.card = 2}

/-- The tag window `I_d = {d + 1, …, d + (g - 1)/2}` (Section 2). -/
def tagWindow (g : ℕ) (d : ZMod g) : Finset (ZMod g) :=
  (Finset.range ((g - 1) / 2)).image fun i => d + ((i + 1 : ℕ) : ZMod g)

/-- The `g ^ 2 + 3` blocks of base variables (Section 2): `O_{d,t}` on the left; `S`, `#`, `Z` as
`0`, `1`, `2` on the right. -/
abbrev Block (g : ℕ) := (ZMod g × ZMod g) ⊕ Fin 3

/-- Base coordinates: `n` bits in each block. -/
abbrev BaseCoord (g n : ℕ) := Block g × Fin n

/-- Squarefree selector monomials of degree at most `j` in `b` selector bits (Section 2). -/
abbrev SelMono (b j : ℕ) := {u : Finset (Fin b) // u.card ≤ j}

/-- Coordinates of `ℬ = F^{p_*} ⊗ F^{1 + (g ^ 2 + 3) n}` (Section 2): a selector monomial and either
the constant (`none`) or one base variable. -/
abbrev Coord (g n b j : ℕ) := SelMono b j × Option (BaseCoord g n)

variable {g n b j : ℕ}

/-- The evaluation `p_s` of a selector monomial at a label `s`. -/
def selEval (s : Fin b → ZMod 2) (u : SelMono b j) : ZMod 2 := ∏ i ∈ u.1, s i

/-- The evaluation vector `v(s, z) = p_s ⊗ (1, z)` (eq:point-evaluation, Section 2). -/
def pointVec (s : Fin b → ZMod 2) (z : BaseCoord g n → ZMod 2) : Coord g n b j → ZMod 2
  | (u, none) => selEval s u
  | (u, some c) => selEval s u * z c

/-- The point moment `v(s, z) v(s, z)ᵀ` (Section 2). -/
def pointMoment (s : Fin b → ZMod 2) (z : BaseCoord g n → ZMod 2) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) :=
  vecMulVec (pointVec s z) (pointVec s z)

/-- Admissibility of a base value at tag `l`: `O_{d,t} = 0` whenever `l ∉ I_d` (Section 2). -/
def AdmissibleAt (l : ZMod g) (z : BaseCoord g n → ZMod 2) : Prop :=
  ∀ (d t : ZMod g) (i : Fin n), l ∉ tagWindow g d → z (Sum.inl (d, t), i) = 0

/-- Every `O`-block is zero (Section 2). -/
def OFree (z : BaseCoord g n → ZMod 2) : Prop :=
  ∀ (d t : ZMod g) (i : Fin n), z (Sum.inl (d, t), i) = 0

/-- `W`: the span of the point moments (Section 2). -/
def momentSpace (g n b j : ℕ) :
    Submodule (ZMod 2) (Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :=
  Submodule.span (ZMod 2) {M | ∃ (s : Fin b → ZMod 2) (z : BaseCoord g n → ZMod 2),
    M = pointMoment s z}

/-- `W_l`: the span of the point moments admissible at tag `l` (Section 2). -/
def momentSpaceAt (j : ℕ) (l : ZMod g) :
    Submodule (ZMod 2) (Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :=
  Submodule.span (ZMod 2) {M | ∃ (s : Fin b → ZMod 2) (z : BaseCoord g n → ZMod 2),
    AdmissibleAt l z ∧ M = pointMoment s z}

/-- `W_*`: the span of the point moments with every `O`-block zero (Section 2). -/
def momentSpaceStar (g n b j : ℕ) :
    Submodule (ZMod 2) (Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :=
  Submodule.span (ZMod 2) {M | ∃ (s : Fin b → ZMod 2) (z : BaseCoord g n → ZMod 2),
    OFree z ∧ M = pointMoment s z}

/-- The cut map `w ↦ (w_l + w_{l'})_{\{l, l'\}}` (Section 2). -/
def cutMap (g n b j : ℕ) :
    (ZMod g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) →ₗ[ZMod 2]
      (Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :=
  LinearMap.pi fun e => ∑ l ∈ e.1, LinearMap.proj l

theorem cutMap_apply (w : ZMod g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (e : Component g) : cutMap g n b j w e = ∑ l ∈ e.1, w l := by
  simp [cutMap, LinearMap.pi_apply, LinearMap.sum_apply]

/-- The cut-profile space `𝒳` (eq:cut-profile-space, Section 2). -/
def cutProfileSpace (g n b j : ℕ) :
    Submodule (ZMod 2) (Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :=
  (Submodule.pi Set.univ fun l : ZMod g => momentSpaceAt (n := n) (b := b) j l).map
    (cutMap g n b j)

/-- The displayed form of `𝒳` (Section 2): `x ∈ 𝒳` iff `x_e = ∑_{l ∈ e} w_l` for a tuple with
`w_l ∈ W_l`. -/
theorem mem_cutProfileSpace_iff
    (x : Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    x ∈ cutProfileSpace g n b j ↔
      ∃ w : ZMod g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2),
        (∀ l, w l ∈ momentSpaceAt (n := n) (b := b) j l) ∧ ∀ e, x e = ∑ l ∈ e.1, w l := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, fun l => hw l (Set.mem_univ l), fun e => cutMap_apply w e⟩
  · rintro ⟨w, hw, hx⟩
    refine ⟨w, fun l _ => hw l, ?_⟩
    funext e
    rw [cutMap_apply, hx e]

/-- `W_* ≤ W_l`: an `O`-free base value is admissible at every tag. -/
theorem momentSpaceStar_le_at (l : ZMod g) :
    momentSpaceStar g n b j ≤ momentSpaceAt (n := n) (b := b) j l := by
  refine Submodule.span_mono ?_
  rintro M ⟨s, z, hz, rfl⟩
  exact ⟨s, z, fun d t i _ => hz d t i, rfl⟩

/-- `W_l ≤ W`. -/
theorem momentSpaceAt_le (l : ZMod g) :
    momentSpaceAt (n := n) (b := b) j l ≤ momentSpace g n b j := by
  refine Submodule.span_mono ?_
  rintro M ⟨s, z, _, rfl⟩
  exact ⟨s, z, rfl⟩

/-- Every element of `W` is a symmetric matrix. -/
theorem transpose_eq_of_mem_momentSpace {M : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)}
    (hM : M ∈ momentSpace g n b j) : Mᵀ = M := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, z, rfl⟩ := hx
    simp [pointMoment, transpose_vecMulVec]
  | zero => simp
  | add x y _ _ hx hy => rw [transpose_add, hx, hy]
  | smul a x _ hx => rw [transpose_smul, hx]

/-- Every component of a cut profile lies in `W`. -/
theorem mem_momentSpace_of_mem_cutProfileSpace
    {x : Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)}
    (hx : x ∈ cutProfileSpace g n b j) (e : Component g) : x e ∈ momentSpace g n b j := by
  obtain ⟨w, hw, hxe⟩ := (mem_cutProfileSpace_iff x).1 hx
  rw [hxe e]
  exact Submodule.sum_mem _ fun l _ => momentSpaceAt_le l (hw l)

/-- `p_* = ∑_{i ≤ j_*} binom(b, i)` (Section 2). -/
theorem card_selMono (b j : ℕ) :
    Fintype.card (SelMono b j) = ∑ i ∈ Finset.range (j + 1), b.choose i := by
  classical
  rw [Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (j + 1))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.filter_filter]
    have h : (Finset.univ.filter fun u : Finset (Fin b) => u.card ≤ j ∧ u.card = i) =
        if i ≤ j then Finset.powersetCard i (Finset.univ : Finset (Fin b)) else ∅ := by
      split_ifs with hi
      · ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨h ▸ hi, h⟩
      · ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro h1 h2
        omega
    have hi : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ‹_›)
    rw [h, if_pos hi, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hu))

/-- `dim ℬ = p_* (1 + (g ^ 2 + 3) n)` (Section 2; Section 5). -/
theorem card_coord (g n b j : ℕ) [NeZero g] :
    Fintype.card (Coord g n b j) = Fintype.card (SelMono b j) * (1 + (g ^ 2 + 3) * n) := by
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_prod, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  ring

end CutProfile

end HadwigerAndPlane
