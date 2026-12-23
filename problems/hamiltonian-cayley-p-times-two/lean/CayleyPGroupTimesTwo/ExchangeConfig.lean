import CayleyPGroupTimesTwo.Collision

set_option autoImplicit false

/-!
# The quotient map of an admissible subgroup (`ExchangeConfig`)

Step `ExchangeConfig`. For a finite `p`-group `P` and an
admissible `N` (central, of order `p`, proper) the quotient map
`quotMap N: P × ℤ₂ → (P / N) × ℤ₂` is the setting of `Exchange.lean` and its successors:

* `quotMap`, `quotMap_surjective`, `mem_ker_quotMap`, `ker_quotMap_le_center`, `card_ker_quotMap`,
  `normal_of_le_center_adm`: the map, its surjectivity, its kernel `N × 1`, central, of order `|N|`.
* **`exchangeConfig`**: with the induction hypothesis of `CollisionRemainder` on the smaller
  group `P / N`, a connected `mulCayley S` gives a labelling `ℓ` of the quotient with labels in
  `S ∪ S⁻¹` whose successor map is one cycle (`exists_oneCycle_of_isHamWord`).

Uniform in `p`, `P`, `N` and `S`; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeConfig

variable {P : Type} [Group P]

/-- The quotient map `P × ℤ₂ → (P / N) × ℤ₂`. -/
def quotMap (N : Subgroup P) [N.Normal] : P × C2 →* (P ⧸ N) × C2 :=
  MonoidHom.prodMap (QuotientGroup.mk' N) (MonoidHom.id C2)

/-- A central subgroup is normal. -/
theorem normal_of_le_center_adm (N : Subgroup P) (hNc : N ≤ Subgroup.center P) : N.Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.1 (hNc hn) g, mul_inv_cancel_right]
    exact hn⟩

theorem quotMap_surjective (N : Subgroup P) [N.Normal] : Function.Surjective (quotMap N) :=
  fun q => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩

theorem mem_ker_quotMap (N : Subgroup P) [N.Normal] (x : P × C2) :
    x ∈ (quotMap N).ker ↔ x.1 ∈ N ∧ x.2 = 1 := by
  rw [MonoidHom.mem_ker, Prod.ext_iff]
  exact and_congr (QuotientGroup.eq_one_iff _) Iff.rfl

theorem ker_quotMap_le_center (N : Subgroup P) [N.Normal] (hNc : N ≤ Subgroup.center P) :
    (quotMap N).ker ≤ Subgroup.center (P × C2) := by
  intro x hx
  obtain ⟨hx1, -⟩ := (mem_ker_quotMap N x).1 hx
  rw [Subgroup.mem_center_iff]
  intro g
  exact Prod.ext (Subgroup.mem_center_iff.1 (hNc hx1) g.1) (mul_comm _ _)

theorem card_ker_quotMap (N : Subgroup P) [N.Normal] :
    Nat.card (quotMap N).ker = Nat.card N := by
  refine Nat.card_congr (Equiv.ofBijective (fun x => (⟨x.1.1, ((mem_ker_quotMap N x).1 x.2).1⟩ : N))
    ⟨fun x y hxy => ?_, fun y => ⟨⟨(y.1, 1), (mem_ker_quotMap N _).2 ⟨y.2, rfl⟩⟩, rfl⟩⟩)
  have h1 := congrArg Subtype.val hxy
  exact Subtype.ext (Prod.ext h1
    (((mem_ker_quotMap N x).1 x.2).2.trans ((mem_ker_quotMap N y).1 y.2).2.symm))

/-- **`ExchangeConfig`.** For an admissible `N` the quotient map is surjective with central kernel
of order `p`, and the induction hypothesis gives a one-cycle labelling of the quotient. -/
theorem exchangeConfig {p : ℕ} (hp : p.Prime) [Fintype P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) (N : Subgroup P) [N.Normal]
    [Fintype (P ⧸ N)] (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p)
    (hNtop : N ≠ ⊤) :
    Function.Surjective (quotMap N) ∧ (quotMap N).ker ≤ Subgroup.center (P × C2) ∧
      Nat.card (quotMap N).ker = p ∧
      ∃ ℓ : (P ⧸ N) × C2 → P × C2, (∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) ∧
        IsOneCycle (succMap (quotMap N) ℓ) := by
  classical
  refine ⟨quotMap_surjective N, ker_quotMap_le_center N hNc, (card_ker_quotMap N).trans hNp, ?_⟩
  have hQp : IsPGroup p (P ⧸ N) := hP.to_quotient N
  have hcardQ : Nat.card P = Nat.card (P ⧸ N) * p := by
    rw [← hNp, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  have hQ2 : 1 < Nat.card (P ⧸ N) := Subgroup.one_lt_index_of_ne_top hNtop
  have hlt : Fintype.card (P ⧸ N) < Fintype.card P := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardQ]
    have := hp.two_le
    nlinarith
  have h3Q : 3 ≤ Fintype.card ((P ⧸ N) × C2) := by
    rw [card_prod_C2, ← Nat.card_eq_fintype_card]
    omega
  have hconnQ : (mulCayley (quotMap N '' S)).Connected := by
    rw [connected_iff_closure_eq_top, ← MonoidHom.map_closure,
      (connected_iff_closure_eq_top S).1 hconn,
      Subgroup.map_top_of_surjective _ (quotMap_surjective N)]
  obtain ⟨s, hs⟩ :=
    exists_isHamWord_of_hasHamiltonianCycle (hIH (P ⧸ N) hQp hlt h3Q (quotMap N '' S) hconnQ)
  obtain ⟨ℓ, hℓ, hcyc, -⟩ := exists_oneCycle_of_isHamWord (quotMap N) S s hs
  exact ⟨ℓ, hℓ, hcyc⟩

end ExchangeConfig

end CayleyPGroupTimesTwo
