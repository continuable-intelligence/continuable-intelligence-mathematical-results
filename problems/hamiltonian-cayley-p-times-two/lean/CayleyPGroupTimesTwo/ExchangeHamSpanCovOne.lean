import CayleyPGroupTimesTwo.ExchangeHamSpanCov
import CayleyPGroupTimesTwo.ExchangeHamSpanEdge

set_option autoImplicit false

/-!
# The Hamiltonian span step without the label `1`, and the exact strength

Step `HamSpanCOV`.

* **`HamSpanCOVOne`**: `HamSpanCOV` with the law taken at `S \ {1}`. `HamSpanCOV` fails at every
  case with `1 ∈ S` (`not_hamSpanLaw_of_one_mem`), which
  `CollisionRemainder` admits; the step at `S \ {1}` is implied by it
  (`hamSpanCovOne_of_hamSpanCov`) and still gives `JointCOV` and `Statement`
  (`jointCov_of_hamSpanCovOne`, `statement_of_hamSpanCovOne`): both are implications
  from `HamSpanCOVOne`.
* **`jointCoverAt_of_hamSpan_sdiff`**: at `S \ {1}` gives `JointCoverAt` at `S`.
* **`HamSpanKappa`**: the annihilator of the one-cycle labellings kills `χ_κ` for one `κ` of
  voltage `≠ 1`. **`hamSpanKappa_iff`**: given one one-cycle labelling, `HamSpanKappa`
  holds iff some one-cycle labelling has voltage `≠ 1`; the dual form is itself.

Uniform in the groups, the labellings and the functionals; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeHamSpanCovOne

variable {G Q : Type} [Group G] [Group Q]

/-- **`HamSpanLaw` at `S \ {1}` gives `JointCoverAt` at `S`.** -/
theorem jointCoverAt_of_hamSpan_sdiff [Fintype Q] [Finite G] [DecidableEq Q] [DecidableEq G]
    (φ : G →* Q) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime)
    (hodd : Odd (Nat.card φ.ker)) (hgen : Subgroup.closure S = ⊤) (t : G) (ht : t ∈ S)
    (ht1 : t ≠ 1) (ℓ : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S)
    (hcyc : IsOneCycle (succMap φ ℓ)) (hQ : 2 ≤ Fintype.card Q)
    (hHS : HamSpanLaw (Nat.card φ.ker) φ (S \ {1})) :
    JointCoverAt (Nat.card φ.ker) φ S s hs hker ℓ := by
  have hgen' : Subgroup.closure (S \ {1}) = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    intro x hx
    by_cases h1 : x = 1
    · rw [h1]
      exact one_mem _
    · exact Subgroup.subset_closure ⟨hx, h1⟩
  have hℓ' : ∀ q, ℓ q ∈ S \ {1} ∨ (ℓ q)⁻¹ ∈ S \ {1} := fun q => by
    have hne := label_ne_one_of_isOneCycle φ ℓ hcyc hQ q
    rcases hℓ q with h | h
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, fun h' => hne (inv_eq_one.1 h')⟩
  have hJ := jointCoverAt_of_hamSpan_gen φ (S \ {1}) s hs hker hp hodd hgen' t ⟨ht, ht1⟩ ℓ hℓ'
    hcyc hHS
  obtain ⟨lab, hlab, hc, hv⟩ := (jointCoverAt_iff φ (S \ {1}) s hs hker hp ℓ hℓ' hcyc).1 hJ
  exact (jointCoverAt_iff φ S s hs hker hp ℓ hℓ hcyc).2
    ⟨lab, fun q => (hlab q).imp (fun h => h.1) (fun h => h.1), hc, hv⟩

/-- **`HamSpanKappa`**: the annihilator of the one-cycle labellings kills `χ_κ` for one `κ` with
`V(κ) ≠ 1`. -/
def HamSpanKappa [Fintype Q] (n : ℕ) (φ : G →* Q) (S : Set G) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) : Prop :=
  ∃ κ : Q → G, factorVolt φ s hs hker κ ≠ 1 ∧
    ∀ y : Q → G → ZMod n,
      (∀ lab : Q → G, (∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) → IsOneCycle (succMap φ lab) →
        ∑ q, y q (lab q) = 0) → ∑ q, y q (κ q) = 0

/-- **Exact strength of `HamSpanKappa`**: with one one-cycle labelling given, it holds iff
some
one-cycle labelling has voltage `≠ 1`. -/
theorem hamSpanKappa_iff [Fintype Q] [Finite G]
    (φ : G →* Q) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime) (ℓ : Q → G)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ)) :
    HamSpanKappa (Nat.card φ.ker) φ S s hs hker ↔
      ∃ lab : Q → G, (∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) ∧ IsOneCycle (succMap φ lab) ∧
        factorVolt φ s hs hker lab ≠ 1 := by
  classical
  constructor
  · rintro ⟨κ, hκ, hann⟩
    exact (jointCoverAt_iff φ S s hs hker hp ℓ hℓ hcyc).1
      (jointCoverAt_of_annihilator φ S s hs hker hp ℓ hℓ hcyc κ hκ hann)
  · rintro ⟨lab, hl, hc, hv⟩
    exact ⟨lab, hv, fun y hy => hy lab hl hc⟩

end ExchangeHamSpanCovOne

/-- **`HamSpanCOVOne`**: for every case of `CollisionRemainder` an admissible `N` with the span law
`HamSpanLaw` for `quotMap N` at `S \ {1}`. -/
def HamSpanCOVOne : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      (∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
        Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
          AllCayleyHamiltonian (Q × C2)) →
      3 ≤ Fintype.card (P × C2) →
      ∀ S : Set (P × C2), (mulCayley S).Connected → ((1 : P), zeta) ∉ S →
        Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤ →
        (∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1) →
        ¬ (Nat.card (commutator P) ≤ p ^ 2 ∧ ∀ e ∈ commutator P, e ^ p = 1) →
        ¬ CutSquareConfig p P S → ¬ TwoCosetPlusConfig p P S → ¬ ParallelLadderConfig P S →
        ¬ CollisionConfig p P S →
        ∃ N : Subgroup P, N ≤ Subgroup.center P ∧ Nat.card N = p ∧ N ≠ ⊤ ∧
          ∀ [N.Normal] [Fintype (P ⧸ N)] [DecidableEq (P ⧸ N)],
            HamSpanLaw p (quotMap N) (S \ {1})

/-- The quotient `(P ⧸ N) × C2` has at least two elements. -/
theorem two_le_card_quot_prod {P : Type} [Group P] (N : Subgroup P) [Fintype (P ⧸ N)] :
    2 ≤ Fintype.card ((P ⧸ N) × C2) := by
  rw [Fintype.card_prod, show Fintype.card C2 = 2 from rfl]
  have hpos : 0 < Fintype.card (P ⧸ N) := Fintype.card_pos
  omega

/-- **`HamSpanCOV` implies `HamSpanCOVOne`.** -/
theorem hamSpanCovOne_of_hamSpanCov (h : HamSpanCOV) : HamSpanCOVOne := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  obtain ⟨N, hNc, hNp, hNtop, hlaw⟩ := h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  refine ⟨N, hNc, hNp, hNtop, ?_⟩
  intro _ _ _
  exact hamSpanLaw_sdiff_one (quotMap N) S (two_le_card_quot_prod N) hlaw

/-- **`HamSpanCOVOne` gives `JointCOV`.** -/
theorem jointCov_of_hamSpanCovOne (h : HamSpanCOVOne) : JointCOV := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  obtain ⟨N, hNc, hNp, hNtop, hlaw⟩ := h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  refine ⟨N, hNc, hNp, hNtop, ?_⟩
  intro _ _ _ s hs hker ℓ hℓ hcyc _
  have hgen : Subgroup.closure S = ⊤ := (connected_iff_closure_eq_top S).1 hconn
  obtain ⟨t, ht, ht1⟩ : ∃ t ∈ S, t ≠ 1 := by
    by_contra hne
    have hbot : Subgroup.closure S = ⊥ := by
      rw [eq_bot_iff, Subgroup.closure_le]
      intro x hx
      by_cases hx1 : x = 1
      · rw [hx1]
        exact one_mem _
      · exact absurd ⟨x, hx, hx1⟩ hne
    rw [hbot] at hgen
    have h1 : ∀ x : P × C2, x = 1 := fun x =>
      Subgroup.mem_bot.1 (hgen ▸ Subgroup.mem_top x)
    have : Fintype.card (P × C2) ≤ 1 :=
      Fintype.card_le_one_iff.2 (fun a b => by rw [h1 a, h1 b])
    omega
  have hcard : Nat.card (quotMap N).ker = p := (card_ker_quotMap N).trans hNp
  have hHS := hlaw
  rw [← hcard] at hHS hp hp2 ⊢
  exact jointCoverAt_of_hamSpan_sdiff (quotMap N) S s hs hker hp (hp.odd_of_ne_two hp2) hgen t ht
    ht1 ℓ hℓ hcyc (two_le_card_quot_prod N) hHS

/-- **Assembly (Hamiltonian span form, label `1` removed).** `HamSpanCOVOne` implies
`Statement`. -/
theorem statement_of_hamSpanCovOne (h : HamSpanCOVOne) : Statement :=
  statement_of_jointCov (jointCov_of_hamSpanCovOne h)

end CayleyPGroupTimesTwo
