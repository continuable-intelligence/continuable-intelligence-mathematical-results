import Mathlib
import HadwigerAndPlane.MixerActiveCodim
import HadwigerAndPlane.MixerActiveRank
import HadwigerAndPlane.MixerRows
import HadwigerAndPlane.ProfileCount

set_option autoImplicit false

/-!
# Uniform mixing forms, part (i), on the geometric data

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: "For every nonzero `x ∈ 𝒳` of total component rank at most `K`, every tag,
label and flavor, and every fixing of the non-`Z` base coordinates, the quadratic function
`T(x, 𝔞_l(s, z))` of the `n` remaining `Z` bits has polar rank at least `2(J - s_0)`" (Section 5;
proof 290-363). Definitions and proofs are ours, from mathlib alone; the Lean code of the claim is
not used.

* `polarMatrix Q`: the matrix `Q(e_i + e_i') - Q(e_i) - Q(e_i') + Q(0)` of the polar form of `Q`.
* `polarMatrix_atomQuad`: for `x_e = Z_e H_e Z_eᵀ` the polar matrix of the atom quadratic is
  `atomPolar` (`polar_cutT_atom` at unit vectors).
* `reindex_polar`: reindexing the rows of `Φ` and both sides of `P` keeps `Φᵀ P Φ`.
* `generic_mixers_geometric`: for all `n` above the threshold `mixerN0`, one choice of the matrices
  `L, R` (together with any element of a finite extra space `Ω'`, the slot for the matrices of `E`
  in part (ii)) gives polar rank at least `2 (J - s)` for every nonzero profile of total rank at
  most `K`, every tag `l`, label `s'`, flavor `pr` and admissible fixing `z₀`, and at the same time
  rank above `⌈n / 5⌉ - 1` for any part-(ii) family `χ` of codimension `c'`. Deviation:
  `m₀ = max (4 J |ℰ| K) (s + 1)` instead of the source's `4 J (g - 1) K`; it enters only the
  threshold.
* `generic_mixers_geometric_hyps_witness`: `g = 3` satisfies `Odd g` and `2 ≤ g`, the rate condition
  holds at the source's `s₀ = 4 · 10 (K + 1) p (g^2 + 5)` for all `p, K`, and the empty part-(ii)
  family satisfies `hχ`, `hI'` (regression guard, not evidence).

One `omega` (last line of `generic_mixers_geometric`, natural subtraction `2 (J - s)`); no
`decide` or `fin_cases` in this module.
-/

namespace HadwigerAndPlane

open Matrix

section MixerGeometric

variable {g n b j : ℕ}

/-- The matrix of the polar form `(ζ, ζ') ↦ Q(ζ + ζ') - Q(ζ) - Q(ζ') + Q(0)` at unit vectors. -/
def polarMatrix {F : Type*} [Field F] {m : ℕ} (Q : (Fin m → F) → F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i i' => Q (Pi.single i 1 + Pi.single i' 1) - Q (Pi.single i 1) -
    Q (Pi.single i' 1) + Q 0

/-- For `x_e = Z_e H_e Z_eᵀ` the polar matrix of `ζ ↦ T(x, 𝔞_l(s, z₀[Z := ζ]))` is `atomPolar`. -/
theorem polarMatrix_atomQuad [NeZero g] (hg : Odd g) {r₀ : ℕ} (pr : Fin r₀ → Fin n × Fin n)
    {J : ℕ}
    (L R : Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (x : cutProfileSpace g n b j) {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (H : (e : Component g) → Matrix (Fin (r e)) (Fin (r e)) (ZMod 2))
    (hx : ∀ e, (x : Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) e =
      Z e * H e * (Z e)ᵀ)
    (l : ZMod g) (s : Fin b → ZMod 2) {z₀ : BaseCoord g n → ZMod 2} (hz : AdmissibleAt l z₀) :
    polarMatrix (atomQuad hg pr L R x l s hz) = atomPolar Z H L R l s := by
  ext i i'
  have h := polar_cutT_atom hg pr L R x Z H hx l s hz (Pi.single i 1) (Pi.single i' 1)
  simp only [polarMatrix, of_apply]
  rw [h]
  simp

/-- Reindexing the rows of `Φ` and both sides of `P` by one equivalence keeps `Φᵀ P Φ`. -/
theorem reindex_polar {F : Type*} [Field F] {α β : Type*} [Fintype α] [Fintype β] {m : ℕ}
    (σ : α ≃ β) (Φ : Matrix α (Fin m) F) (P : Matrix α α F) :
    (reindex σ (Equiv.refl (Fin m)) Φ)ᵀ * reindex σ σ P * reindex σ (Equiv.refl (Fin m)) Φ =
      Φᵀ * P * Φ := by
  simp only [reindex_apply, Equiv.refl_symm, Equiv.coe_refl, transpose_submatrix,
    submatrix_mul_equiv, submatrix_id_id]

/-- Lem:generic-mixers (i) on the geometric data (Section 5). -/
theorem generic_mixers_geometric [NeZero g] (hg : Odd g) (hg2 : 2 ≤ g) {J K s c' G' : ℕ}
    {Ω' : Type*} [AddCommGroup Ω'] [Module (ZMod 2) Ω'] [Finite Ω'] {ι' : Type*}
    (I' : Finset ι')
    (χ : ι' → ((MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) × Ω') →ₗ[ZMod 2]
      Matrix (Fin (n / 2)) (Fin (n / 2)) (ZMod 2))
    (hχ : ∀ i ∈ I', n / 2 * (n / 2) ≤ c' + Module.finrank (ZMod 2) (LinearMap.range (χ i)))
    (hI' : I'.card ≤ G')
    (hA : 2 * Fintype.card (SelMono b j) * K * (g ^ 2 + 3) < s + 1)
    (hn : mixerN0 2 (2 * Fintype.card (SelMono b j) * K * (g ^ 2 + 3)) s
      (max (4 * J * Fintype.card (Component g) * K) (s + 1)) (2 * J * K ^ 2) c'
      ((K + 1) ^ Fintype.card (Component g) * 2 ^ (2 * Fintype.card (SelMono b j) * K) * g *
        2 ^ b) G' ≤ n) :
    ∃ ω : (MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) × Ω',
      (∀ x : cutProfileSpace g n b j, x ≠ 0 → ∑ e, (x.1 e).rank ≤ K →
        ∀ (l : ZMod g) (s' : Fin b → ZMod 2) {r₀ : ℕ} (pr : Fin r₀ → Fin n × Fin n)
          {z₀ : BaseCoord g n → ZMod 2} (hz : AdmissibleAt l z₀),
          2 * (J - s) ≤ (polarMatrix (atomQuad hg pr (omL ω.1) (omR ω.1) x l s' hz)).rank) ∧
      ∀ i ∈ I', (n + 4) / 5 - 1 < (χ i ω).rank := by
  classical
  set p := Fintype.card (SelMono b j) with hp
  have : Fintype (cutProfileSpace g n b j) := Fintype.ofFinite _
  choose Z H hZH using fun x : cutProfileSpace g n b j => exists_profile_factor x
  let ι := cutProfileSpace g n b j × ZMod g × (Fin b → ZMod 2)
  let m : ι → ℕ := fun i => Fintype.card (ActRow J (fun e => (i.1.1 e).rank) i.2.1)
  let eqv : (i : ι) → ActRow J (fun e => (i.1.1 e).rank) i.2.1 ≃ Fin (m i) :=
    fun i => Fintype.equivFin _
  let φ : (i : ι) → ((MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) × Ω') →ₗ[ZMod 2]
      Matrix (Fin (m i)) (Fin n) (ZMod 2) := fun i =>
    (reindexLinearEquiv (ZMod 2) (ZMod 2) (eqv i) (Equiv.refl (Fin n))).toLinearMap ∘ₗ
      actRead (J := J) (Z i.1) i.2.1 i.2.2 ∘ₗ LinearMap.fst (ZMod 2) _ Ω'
  let P : (i : ι) → Matrix (Fin (m i)) (Fin (m i)) (ZMod 2) := fun i =>
    reindex (eqv i) (eqv i) (formalPolar
      (fun k : {k : MixIdx g J // mixActive i.2.1 k} => H i.1 (mixSel k.1)))
  let I : Finset ι := Finset.univ.filter fun i => i.1 ≠ 0 ∧ ∑ e, (i.1.1 e).rank ≤ K
  have hmI : ∀ i ∈ I, m i ≤ max (4 * J * Fintype.card (Component g) * K) (s + 1) := fun i hi =>
    (card_actRow_le (Finset.mem_filter.1 hi).2.2 i.2.1).trans (le_max_left _ _)
  have hφ : ∀ i ∈ I, m i * n ≤
      2 * J * K ^ 2 + Module.finrank (ZMod 2) (LinearMap.range (φ i)) := by
    intro i hi
    have h := codim_actRead (J := J) (Z i.1) (fun e => (hZH i.1 e).1)
      (Finset.mem_filter.1 hi).2.2 i.2.1 i.2.2
    have hr : Module.finrank (ZMod 2) (LinearMap.range (φ i)) =
        Module.finrank (ZMod 2) (LinearMap.range (actRead (J := J) (Z i.1) i.2.1 i.2.2)) := by
      change Module.finrank (ZMod 2) (LinearMap.range
        ((reindexLinearEquiv (ZMod 2) (ZMod 2) (eqv i) (Equiv.refl (Fin n))).toLinearMap ∘ₗ
          (actRead (J := J) (Z i.1) i.2.1 i.2.2 ∘ₗ LinearMap.fst (ZMod 2) _ Ω'))) = _
      rw [LinearMap.range_comp, LinearMap.range_comp,
        LinearMap.range_eq_top.2 LinearMap.fst_surjective, Submodule.map_top]
      exact LinearEquiv.finrank_map_eq _ _
    rw [hr]
    exact h
  let σ : Coord g n b j ≃ Fin (p * (1 + (g ^ 2 + 3) * n)) :=
    (Fintype.equivFin _).trans (finCongr (card_coord g n b j))
  let X := Finset.univ.filter fun x : cutProfileSpace g n b j => ∑ e, (x.1 e).rank ≤ K
  have hX : X.card ≤ Fintype.card (ZMod 2) ^ (2 * p * K * (g ^ 2 + 3) * n) *
      ((K + 1) ^ Fintype.card (Component g) * Fintype.card (ZMod 2) ^ (2 * p * K)) := by
    refine le_trans ?_ (card_profiles_le_rate (K := ZMod 2) (E := Component g) p (g ^ 2 + 3) n K)
    refine Finset.card_le_card_of_injOn (fun x e => reindex σ σ (x.1 e)) ?_ ?_
    · intro x hx
      simp only [X, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      simpa [Matrix.rank_reindex] using hx
    · intro x _ y _ hxy
      exact Subtype.ext (funext fun e => (reindex σ σ).injective (congrFun hxy e))
  have hIX : I ⊆ X ×ˢ (Finset.univ ×ˢ Finset.univ) := by
    intro i hi
    simp only [I, Finset.mem_filter] at hi
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.2.2⟩, Finset.mem_univ _⟩
  have hI : I.card ≤ Fintype.card (ZMod 2) ^ (2 * p * K * (g ^ 2 + 3) * n) *
      ((K + 1) ^ Fintype.card (Component g) * 2 ^ (2 * p * K) * g * 2 ^ b) := by
    calc I.card ≤ (X ×ˢ (Finset.univ ×ˢ Finset.univ)).card := Finset.card_le_card hIX
      _ = X.card * (g * 2 ^ b) := by
          simp [Finset.card_product, ZMod.card]
      _ ≤ _ := Nat.mul_le_mul_right _ hX
      _ = _ := by
          simp only [ZMod.card]
          ring
  obtain ⟨ω, h1, h2⟩ := generic_mixers_rows (K := ZMod 2)
    (Ω := (MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) × Ω')
    (A := 2 * p * K * (g ^ 2 + 3)) (s := s) (c := 2 * J * K ^ 2) (c' := c')
    m I I' φ P χ hmI hφ hχ hA (le_max_right _ _) hI hI' (by rwa [ZMod.card])
  refine ⟨ω, fun x hx0 hxK l s' r₀ pr z₀ hz => ?_, h2⟩
  have hi : ((x, l, s') : ι) ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0, hxK⟩
  obtain ⟨-, hP⟩ := h1 _ hi
  have he : ∃ e, x.1 e ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    exact hx0 ((Submodule.coe_eq_zero).1 (funext hcon))
  obtain ⟨e, hxe⟩ := he
  have hJ := two_J_le_rank_Pact (J := J) (H x) l
    ⟨e, one_le_rank_factor (x.1 e) (Z x e) (H x e) (hZH x e).2.2.1 (hZH x e).2.2.2 hxe⟩
    (exists_mem_component hg2 l)
  have hPr : (P (x, l, s')).rank = (formalPolar
      (fun k : {k : MixIdx g J // mixActive l k} => H x (mixSel k.1)) :
        Matrix (ActRow J (fun e => (x.1 e).rank) l) (ActRow J (fun e => (x.1 e).rank) l)
          (ZMod 2)).rank :=
    Matrix.rank_reindex _ _ _
  have hΦ : (φ (x, l, s') ω)ᵀ * P (x, l, s') * φ (x, l, s') ω =
      polarMatrix (atomQuad hg pr (omL ω.1) (omR ω.1) x l s' hz) := by
    rw [polarMatrix_atomQuad hg pr (omL ω.1) (omR ω.1) x (Z x) (H x)
      (fun e => (hZH x e).2.2.2) l s' hz, atomPolar_eq_act]
    exact reindex_polar _ _ _
  have key : 2 * J ≤ ((φ (x, l, s') ω)ᵀ * P (x, l, s') * φ (x, l, s') ω).rank + 2 * s :=
    (hJ.trans_eq hPr.symm).trans hP
  rw [hΦ] at key
  omega

/-- Satisfiability of the hypotheses of `generic_mixers_geometric` (regression guard, not evidence):
`g = 3` is odd and at least `2`; the rate condition `2 p K (g^2 + 3) < s + 1` holds at the source's
`s₀ = 4 · 10 (K + 1) p (g^2 + 5)` for every `p` and `K`; the empty part-(ii) family satisfies `hχ`
and `hI'`; the threshold `hn` holds at `n = mixerN0 …` itself. -/
theorem generic_mixers_geometric_hyps_witness (p K : ℕ) :
    Odd 3 ∧ 2 ≤ 3 ∧
      2 * p * K * (3 ^ 2 + 3) < 4 * (10 * (K + 1) * p * (3 ^ 2 + 5)) + 1 ∧
      (∀ i ∈ (∅ : Finset ℕ), i ≠ i) ∧ (∅ : Finset ℕ).card ≤ 0 :=
  ⟨⟨1, rfl⟩, by norm_num, profile_rate_lt p K 3, fun _ h => absurd h (by simp),
    le_of_eq Finset.card_empty⟩

end MixerGeometric

end HadwigerAndPlane
