import Mathlib
import HadwigerAndPlane.MixerActive
import HadwigerAndPlane.MixerCodimSum
import HadwigerAndPlane.MixerFactor

set_option autoImplicit false

/-!
# The codimension of the active read-off

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: "After restriction to the free `Z` directions, the resulting list remains
uniform on a linear subspace of codimension at most `r_e r_f` in the space of all lists.... Over all
matrices the domination factor is at most `2^{2JK^2}`" (Section 5). Definitions and proofs are ours,
from mathlib alone; the Lean code of the claim is not used.

* `actSel_surjective` (G5a): the selection of the active rows is onto.
* `finrank_add_range_le_of_surjective` (G5b): composing with a surjection `π : Y → W` loses at most
  `dim Y - dim W` of the range.
* `codim_actRead`: `card (ActRow J r l) * n ≤ 2 J K^2 + dim range (actRead Z l s)` when
  `rank Z_e = r_e` and `∑ r_e ≤ K`.
* `codim_actRead_hyps_witness`: the hypotheses hold at the factorization of every cut profile, with
  `K = ∑ rank x_e` (regression guard, not evidence).

No `decide`, `fin_cases` or `omega` in this module.
-/

namespace HadwigerAndPlane

open Matrix

section MixerActiveCodim

variable {g n b j : ℕ}

/-- G5a: the selection of the active rows is onto: the forward rows of an active index are read
from the first read-off of its matrix, the reverse rows from the transposed second one. -/
theorem actSel_surjective {J : ℕ} {r : Component g → ℕ} (l : ZMod g) :
    Function.Surjective (actSel (g := g) (n := n) (J := J) (r := r) l) := by
  intro M
  refine ⟨fun k =>
    (Matrix.of fun c t => if h : mixActive l (k.1, k.2.2.1, k.2.2.2, true) then
        M ⟨⟨(k.1, k.2.2.1, k.2.2.2, true), h⟩, cond k.2.1 (Sum.inl c) (Sum.inr c)⟩ t else 0,
      Matrix.of fun t c => if h : mixActive l (k.1, k.2.2.1, k.2.2.2, false) then
        M ⟨⟨(k.1, k.2.2.1, k.2.2.2, false), h⟩, cond k.2.1 (Sum.inl c) (Sum.inr c)⟩ t else 0),
    ?_⟩
  ext ⟨⟨⟨i, e, f, _ | _⟩, hk⟩, c | c⟩ t <;>
    simp [actSel, actEntry, dif_pos hk] <;> rfl

variable {F : Type*} [Field F]

/-- G5b: for a surjection `π : Y → W` and any `f : X → Y`,
`dim W + dim range f ≤ dim Y + dim range (π ∘ f)`. -/
theorem finrank_add_range_le_of_surjective {X Y W : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [AddCommGroup W] [Module F W]
    (π : Y →ₗ[F] W) (hπ : Function.Surjective π) (f : X →ₗ[F] Y) :
    Module.finrank F W + Module.finrank F (LinearMap.range f) ≤
      Module.finrank F Y + Module.finrank F (LinearMap.range (π ∘ₗ f)) := by
  set p := LinearMap.range f
  have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict p)
  have h2 := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.2 hπ, finrank_top] at h2
  have h3 : LinearMap.range (π.domRestrict p) = LinearMap.range (π ∘ₗ f) := by
    rw [LinearMap.range_domRestrict, LinearMap.range_comp]
  have h4 : Module.finrank F (LinearMap.ker (π.domRestrict p)) ≤
      Module.finrank F (LinearMap.ker π) := by
    let i : LinearMap.ker (π.domRestrict p) →ₗ[F] LinearMap.ker π :=
      (p.subtype ∘ₗ (LinearMap.ker (π.domRestrict p)).subtype).codRestrict (LinearMap.ker π)
        fun x => LinearMap.mem_ker.2 (LinearMap.mem_ker.1 x.2)
    refine LinearMap.finrank_le_finrank_of_injective (f := i) fun x y hxy => ?_
    have := congrArg (fun z : LinearMap.ker π => (z : Y)) hxy
    exact Subtype.ext (Subtype.ext this)
  rw [h3] at h1
  linarith

/-- `reindexMats` is onto. -/
theorem reindexMats_surjective [NeZero g] {J : ℕ} :
    Function.Surjective (reindexMats (g := g) (n := n) (b := b) (j := j) (J := J)) := by
  intro z
  refine ⟨fun k => reindex (Fintype.equivFin (Coord g n b j)).symm
    (Fintype.equivFin (Coord g n b j)).symm (z k), ?_⟩
  funext k
  ext c c'
  simp [reindexMats]

/-- The rank of a matrix read on `Fin (card Coord)` rows. -/
theorem coordRows_rank [NeZero g] {m : ℕ} (M : Matrix (Coord g n b j) (Fin m) (ZMod 2)) :
    (coordRows M).rank = M.rank :=
  rank_submatrix M (Fintype.equivFin (Coord g n b j)).symm (Equiv.refl _)

/-- (Section 5): the active read-off has range of codimension at most `2 J K^2` in the space of its
row lists, when `rank Z_e = r_e` and `∑_e r_e ≤ K`. -/
theorem codim_actRead [NeZero g] {J K : ℕ} {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (hZ : ∀ e, (Z e).rank = r e) (hK : ∑ e, r e ≤ K) (l : ZMod g) (s : Fin b → ZMod 2) :
    Fintype.card (ActRow J r l) * n ≤
      2 * J * K ^ 2 + Module.finrank (ZMod 2) (LinearMap.range (actRead (J := J) Z l s)) := by
  set f := readPairPi (r := fun k : MatIdx g J => r k.2.2.1) (r' := fun k => r k.2.2.2)
    (fun k => coordRows (Z k.2.2.1)) (fun k => coordRows (Z k.2.2.2))
    (coordRows (zDir (g := g) (n := n) (j := j) s))
  have hcod := codim_readoff_family_le (F := ZMod 2) (J := J) r hK
    (fun k : MatIdx g J => coordRows (Z k.2.2.1)) (fun k => coordRows (Z k.2.2.2))
    (coordRows (zDir (g := g) (n := n) (j := j) s))
    (fun k => (coordRows_rank _).trans (hZ _)) (fun k => (coordRows_rank _).trans (hZ _))
    ((coordRows_rank _).trans (zDir_rank s)) (fun _ => le_rfl) (fun _ => le_rfl)
  have hre : LinearMap.range (f ∘ₗ reindexMats (g := g) (n := n) (b := b) (j := j) (J := J)) =
      LinearMap.range f :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 reindexMats_surjective)
  have hG5b := finrank_add_range_le_of_surjective (actSel (g := g) (n := n) (J := J) (r := r) l)
    (actSel_surjective l) (f ∘ₗ reindexMats (g := g) (n := n) (b := b) (j := j) (J := J))
  rw [hre] at hG5b
  have hY : Module.finrank (ZMod 2) ((k : MatIdx g J) →
      Matrix (Fin (r k.2.2.1)) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin (r k.2.2.2)) (ZMod 2)) =
      ∑ k : MatIdx g J, (r k.2.2.1 * n + n * r k.2.2.2) := by
    simp [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_matrix]
  have hW : Module.finrank (ZMod 2) (Matrix (ActRow J r l) (Fin n) (ZMod 2)) =
      Fintype.card (ActRow J r l) * n := by
    simp [Module.finrank_matrix]
  have hact : actRead (J := J) Z l s = actSel l ∘ₗ (f ∘ₗ reindexMats) := rfl
  rw [hY, hW] at hG5b
  rw [hact]
  linarith

/-- Satisfiability of the hypotheses of `codim_actRead` (regression guard, not evidence): the
factorization of every cut profile (`exists_profile_factor`) has `rank Z_e = rank x_e`, with
`K = ∑_e rank x_e`. -/
theorem codim_actRead_hyps_witness [NeZero g] (x : cutProfileSpace g n b j) :
    ∃ Z : (e : Component g) → Matrix (Coord g n b j) (Fin (x.1 e).rank) (ZMod 2),
      (∀ e, (Z e).rank = (x.1 e).rank) ∧ ∑ e, (x.1 e).rank ≤ ∑ e, (x.1 e).rank := by
  obtain ⟨Z, _, hZH⟩ := exists_profile_factor x
  exact ⟨Z, fun e => (hZH e).1, le_rfl⟩

end MixerActiveCodim

end HadwigerAndPlane
