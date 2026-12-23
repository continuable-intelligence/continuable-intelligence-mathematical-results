import CayleyPGroupTimesTwo.RungAllRanks

set_option autoImplicit false

/-!
# The induction hypothesis is used on subquotients only

`IsSubquotient Q P`: some subgroup of `P` maps onto `Q`. Every use of the strong-induction
hypothesis `hIH` in the proofs of (`hasHamiltonianCycle_of_central_even`)
(`hasHamiltonianCycle_of_centralizing`), class two (`hasHamiltonianCycle_of_class_two`) and the
case `P' ≅ C_p²` (`hasHamiltonianCycle_of_rung`) is at a subquotient of `P`: `P / ⟨t⟩` with `t`
central, a subgroup of `P / N` with `N` central of order `p`, a subgroup of `P / P'`. The
`_subq` theorems below are those theorems with `hIH` asked only for subquotients; their proofs are
the proofs of the originals with the three call sites of `hIH` given the subquotient witness
(`isSubquotient_quotient`, `isSubquotient_subgroup_quotient`).

`commutator_of_isSubquotient`: `|Q'| ≤ |P'|`, and every exponent law of `P'` holds on `Q'`. So any
class of `p`-groups cut out by `|P'| ≤ m` and `P'` of exponent `n` is closed under subquotients,
and a strong induction inside such a class needs nothing outside it
(`CayleyPGroupTimesTwo.SmallCommutator`).
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph
open scoped commutatorElement

/-- `Q` is a subquotient of `P`: some subgroup of `P` maps onto `Q`. -/
def IsSubquotient (Q P : Type) [Group Q] [Group P] : Prop :=
  ∃ H : Subgroup P, ∃ f : H →* Q, Function.Surjective f

/-- A quotient of `P` is a subquotient of `P`. -/
theorem isSubquotient_quotient {P : Type} [Group P] (N : Subgroup P) [N.Normal] :
    IsSubquotient (P ⧸ N) P :=
  ⟨⊤, (QuotientGroup.mk' N).comp (⊤ : Subgroup P).subtype, fun q => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨⟨y, Subgroup.mem_top y⟩, rfl⟩⟩

/-- A subgroup of a quotient of `P` is a subquotient of `P`. -/
theorem isSubquotient_subgroup_quotient {P : Type} [Group P] (N : Subgroup P) [N.Normal]
    (K : Subgroup (P ⧸ N)) : IsSubquotient K P :=
  ⟨K.comap (QuotientGroup.mk' N), (QuotientGroup.mk' N).subgroupComap K,
    (QuotientGroup.mk' N).subgroupComap_surjective_of_surjective K
      (QuotientGroup.mk'_surjective N)⟩

/-- **Commutator subgroups of subquotients.** If `Q` is a subquotient of the finite group `P`, then
`|Q'| ≤ |P'|`, and `e ^ n = 1` on `Q'` whenever `e ^ n = 1` on `P'`. -/
theorem commutator_of_isSubquotient {Q P : Type} [Group Q] [Group P] [Finite P]
    (h : IsSubquotient Q P) :
    Nat.card (commutator Q) ≤ Nat.card (commutator P) ∧
      ∀ n : ℕ, (∀ e ∈ commutator P, e ^ n = 1) → ∀ e ∈ commutator Q, e ^ n = 1 := by
  obtain ⟨H, f, hf⟩ := h
  have hQ : commutator Q = (commutator H).map f := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective f hf]
  have hH : (commutator H).map H.subtype ≤ commutator P := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  refine ⟨?_, fun n hn e he => ?_⟩
  · rw [hQ]
    calc Nat.card ((commutator H).map f) ≤ Nat.card (commutator H) :=
          Nat.le_of_dvd Nat.card_pos (Subgroup.card_map_dvd _ f)
      _ = Nat.card ((commutator H).map H.subtype) :=
          (Subgroup.card_map_of_injective H.subtype_injective).symm
      _ ≤ Nat.card (commutator P) := Subgroup.card_le_of_le hH
  · rw [hQ] at he
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 he
    have hgP : (g : P) ∈ commutator P := hH (Subgroup.mem_map_of_mem _ hg)
    have h1 : g ^ n = 1 := Subtype.ext (by rw [Subgroup.coe_pow]; exact hn _ hgP)
    rw [← map_pow, h1, map_one]

/-- **Even central label with the induction hypothesis on subquotients.**
`hasHamiltonianCycle_of_central_even`
with `hIH` asked only for subquotients `Q` of `P`; the proof applies it to `P / ⟨t⟩` only. -/
theorem hasHamiltonianCycle_of_central_even_subq {p : ℕ} {P : Type} [Group P] [Fintype P]
    [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → IsSubquotient Q P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) {t : P}
    (ht : t ∈ Subgroup.center P) (ht1 : t ≠ 1) (htS : (t, (1 : C2)) ∈ S) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have hcenP : ∀ g : P, g * t = t * g := fun g => Subgroup.mem_center_iff.1 ht g
  have hcen : ∀ g : P × C2, g * (t, 1) = (t, 1) * g := fun g =>
    Prod.ext (hcenP g.1) (mul_comm _ _)
  have hs1 : ((t, 1) : P × C2) ≠ 1 := fun h => ht1 (congrArg Prod.fst h)
  have hord : orderOf ((t, 1) : P × C2) = orderOf t := by
    rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_right]
  -- the quotient `Q = P / ⟨t⟩`
  have hnormal : (Subgroup.zpowers t).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [((show Commute g t from hcenP g).zpow_right k).eq, mul_inv_cancel_right]
    exact hn⟩
  let _inst : Fintype (P ⧸ Subgroup.zpowers t) := Fintype.ofFinite _
  let φ : P × C2 →* (P ⧸ Subgroup.zpowers t) × C2 :=
    MonoidHom.prodMap (QuotientGroup.mk' (Subgroup.zpowers t)) (MonoidHom.id C2)
  have hφs : φ (t, 1) = 1 :=
    Prod.ext ((QuotientGroup.eq_one_iff t).2 (Subgroup.mem_zpowers t)) rfl
  have hφsurj : Function.Surjective φ := fun q => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩
  set n := Fintype.card ((P ⧸ Subgroup.zpowers t) × C2) with hndef
  have hcardP : Fintype.card P = Fintype.card (P ⧸ Subgroup.zpowers t) * orderOf t := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers t), Nat.card_zpowers]
  have hcardG : Fintype.card (P × C2) = n * orderOf ((t, 1) : P × C2) := by
    rw [card_prod_C2, hord, hndef, card_prod_C2, hcardP]
    ring
  have ht2 : 2 ≤ orderOf t := by
    have h0 := orderOf_pos t
    by_contra h
    have h1 : orderOf t = 1 := by omega
    exact ht1 (orderOf_eq_one_iff.1 h1)
  have hQpos : 0 < Fintype.card (P ⧸ Subgroup.zpowers t) := Fintype.card_pos
  have hn2 : 2 ≤ n := by rw [hndef, card_prod_C2]; omega
  have hneven : Even n := ⟨Fintype.card (P ⧸ Subgroup.zpowers t), by
    rw [hndef, card_prod_C2]; ring⟩
  have hcl : Subgroup.closure (φ '' S) = ⊤ := by
    rw [← MonoidHom.map_closure, (connected_iff_closure_eq_top S).1 hconn,
      ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.2 hφsurj
  -- a Hamiltonian path word of the quotient
  have hpath : ∃ u : ℕ → (P ⧸ Subgroup.zpowers t) × C2,
      (∀ i, i < n → u i ∈ φ '' S ∨ (u i)⁻¹ ∈ φ '' S) ∧
      ∀ i j, i < n → j < n → walkProd u i = walkProd u j → i = j := by
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hQpos.ne') with hQ1 | hQ1
    · -- `P = ⟨t⟩`: the quotient is `ℤ₂`, one edge
      have hn : n = 2 := by rw [hndef, card_prod_C2, ← hQ1]
      obtain ⟨y, hyS, hy1⟩ : ∃ y ∈ φ '' S, y ≠ 1 := by
        by_contra h
        push Not at h
        have hle : Subgroup.closure (φ '' S) ≤ ⊥ :=
          (Subgroup.closure_le _).2 fun y hy => (h y hy : y = 1)
        rw [hcl, le_bot_iff] at hle
        have h2 : Fintype.card ((P ⧸ Subgroup.zpowers t) × C2) = 1 := by
          rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top, hle, Subgroup.card_bot]
        omega
      refine ⟨fun _ => y, fun _ _ => Or.inl hyS, fun i j hi hj h => ?_⟩
      rw [walkProd_const, walkProd_const] at h
      rw [hn] at hi hj
      interval_cases i <;> interval_cases j
      · rfl
      · rw [pow_zero, pow_one] at h
        exact absurd h.symm hy1
      · rw [pow_zero, pow_one] at h
        exact absurd h hy1
      · rfl
    · -- `|Q| ≥ 2`: the induction hypothesis on `Q × ℤ₂`
      have hQp : IsPGroup p (P ⧸ Subgroup.zpowers t) := hP.to_quotient _
      have hlt : Fintype.card (P ⧸ Subgroup.zpowers t) < Fintype.card P := by
        rw [hcardP]
        nlinarith
      have h3Q : 3 ≤ Fintype.card ((P ⧸ Subgroup.zpowers t) × C2) := by
        rw [card_prod_C2]; omega
      obtain ⟨u, hu⟩ := exists_isHamWord_of_hasHamiltonianCycle
        (hIH (P ⧸ Subgroup.zpowers t) hQp hlt (isSubquotient_quotient _) h3Q (φ '' S)
          ((connected_iff_closure_eq_top _).2 hcl))
      exact ⟨u, fun i hi => hu.mem i hi, hu.inj⟩
  obtain ⟨u, humem, huinj⟩ := hpath
  -- lifted labels
  have hlift : ∀ i, ∃ l : P × C2, i < n → (l ∈ S ∨ l⁻¹ ∈ S) ∧ φ l = u i := by
    intro i
    by_cases hi : i < n
    · rcases humem i hi with ⟨y, hy, hφy⟩ | ⟨y, hy, hφy⟩
      · exact ⟨y, fun _ => ⟨Or.inl hy, hφy⟩⟩
      · exact ⟨y⁻¹, fun _ => ⟨Or.inr (by rwa [inv_inv]), by rw [map_inv, hφy, inv_inv]⟩⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose l hl using hlift
  have hφx : ∀ i, i ≤ n → φ (walkProd l i) = walkProd u i := fun i hi => by
    rw [map_walkProd]
    exact walkProd_congr fun j hj => (hl j (by omega)).2
  refine hasHamiltonianCycle_of_central_snake_even S htS hcen hs1 n hn2 hneven hcardG
    (walkProd l) (fun i hi => ?_) (fun i i' hi hi' hmem => ?_)
  · rw [walkProd_succ, inv_mul_cancel_left]
    exact (hl i (by omega)).1
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
    have h1 : φ (walkProd l i) = φ (walkProd l i') := by
      have h2 := congrArg φ hk
      rw [map_zpow, hφs, one_zpow, map_mul, map_inv, eq_comm, inv_mul_eq_one] at h2
      exact h2
    rw [hφx i hi.le, hφx i' hi'.le] at h1
    exact huinj i i' hi hi' h1

/-- **Even central label with the induction hypothesis on subquotients.**
`hasHamiltonianCycle_of_centralizing` with `hIH` asked only for subquotients `Q` of `P`; the proof
applies it to a subgroup `K₁` of `P / N` only. -/
theorem hasHamiltonianCycle_of_centralizing_subq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → IsSubquotient Q P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (N : Subgroup P) [N.Normal] (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p)
    (S T : Set (P × C2)) (hTS : T ⊆ S) {o c : P × C2} (hoT : o ∈ T) (ho : o.2 = zeta)
    (hcS : c ∈ S) (hnc : c.1 ∉ Subgroup.center P)
    (hcomm : ∀ x ∈ T, c.1⁻¹ * x.1⁻¹ * c.1 * x.1 ∈ N)
    (hcK : MonoidHom.prodMap (QuotientGroup.mk' N) (MonoidHom.id C2) c ∉
      Subgroup.closure (MonoidHom.prodMap (QuotientGroup.mk' N) (MonoidHom.id C2) '' T))
    (hgen : Subgroup.closure
      (MonoidHom.prodMap (QuotientGroup.mk' N) (MonoidHom.id C2) '' insert c T) = ⊤) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set φ : P × C2 →* (P ⧸ N) × C2 := MonoidHom.prodMap (QuotientGroup.mk' N) (MonoidHom.id C2)
    with hφdef
  have hφ : Function.Surjective φ := fun q => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩
  have hmemker : ∀ x : P × C2, x ∈ φ.ker ↔ x.1 ∈ N ∧ x.2 = 1 := by
    intro x
    rw [MonoidHom.mem_ker, Prod.ext_iff]
    exact and_congr (QuotientGroup.eq_one_iff _) Iff.rfl
  have hker : φ.ker ≤ Subgroup.center (P × C2) := by
    intro x hx
    obtain ⟨hx1, -⟩ := (hmemker x).1 hx
    rw [Subgroup.mem_center_iff]
    intro g
    exact Prod.ext (Subgroup.mem_center_iff.1 (hNc hx1) g.1) (mul_comm _ _)
  have hcardker : Nat.card φ.ker = p := by
    rw [← hNp]
    refine Nat.card_congr (Equiv.ofBijective (fun x => (⟨x.1.1, ((hmemker x).1 x.2).1⟩ : N))
      ⟨fun x y hxy => ?_, fun y => ⟨⟨(y.1, 1), (hmemker _).2 ⟨y.2, rfl⟩⟩, rfl⟩⟩)
    have h1 := congrArg Subtype.val hxy
    exact Subtype.ext (Prod.ext h1 (((hmemker x).1 x.2).2.trans ((hmemker y).1 y.2).2.symm))
  -- the odd generator gives `(1, ζ)` in `⟨φ T⟩`
  have hQodd : Odd (Nat.card (P ⧸ N)) := by
    obtain ⟨m, hm⟩ := (hP.to_quotient N).exists_card_eq
    rw [hm]
    exact (hp.odd_of_ne_two hp2).pow
  have hzK : ((1 : P ⧸ N), zeta) ∈ Subgroup.closure (φ '' T) := by
    have h := (Subgroup.closure (φ '' T)).pow_mem (Subgroup.subset_closure ⟨o, hoT, rfl⟩)
      (Nat.card (P ⧸ N))
    have hφo : φ o = ((o.1 : P ⧸ N), zeta) := Prod.ext rfl ho
    rwa [hφo, Prod.pow_mk, pow_card_eq_one', zeta_pow_odd hQodd] at h
  -- `φ c` commutes with `φ T`
  have hcomm' : ∀ x ∈ T, φ c * φ x = φ x * φ c := by
    intro x hx
    refine mul_comm_of_commutator_eq_one ?_
    have h1 : φ (c⁻¹ * x⁻¹ * c * x) = 1 :=
      (MonoidHom.mem_ker).1 ((hmemker _).2 ⟨hcomm x hx, by simp⟩)
    simpa only [map_mul, map_inv] using h1
  have hnc' : ∃ g : P × C2, c * g ≠ g * c := by
    rw [Subgroup.mem_center_iff] at hnc
    push Not at hnc
    obtain ⟨h, hh⟩ := hnc
    exact ⟨(h, 1), fun he => hh (congrArg Prod.fst he).symm⟩
  have hcardQ : Nat.card P = Nat.card (P ⧸ N) * p := by
    rw [← hNp, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  have hQpos : 0 < Nat.card (P ⧸ N) := Nat.card_pos
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    rw [card_prod_C2, ← Nat.card_eq_fintype_card, hcardQ]
    have := hp.two_le
    nlinarith
  refine hasHamiltonianCycle_of_layer φ hφ hker hp hp2 hcardker S T hTS hcS hnc' hzK hcomm' hcK
    hgen (fun h3K => ?_) h3
  -- the cycle of `K₁ × ℤ₂` from the induction hypothesis
  set K₁ := (Subgroup.closure (φ '' T)).comap (MonoidHom.inl (P ⧸ N) C2)
  let _instK : Fintype K₁ := Fintype.ofFinite _
  have hK₁p : IsPGroup p K₁ := (hP.to_quotient N).to_subgroup K₁
  have hlt : Fintype.card K₁ < Fintype.card P := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardQ]
    have h1 := Subgroup.card_le_card_group K₁
    have := hp.two_le
    nlinarith
  exact hIH K₁ hK₁p hlt (isSubquotient_subgroup_quotient N _) (by rwa [← Nat.card_eq_fintype_card])

/-- **The case `P' ≅ C_p × C_p`, class two, induction hypothesis on subquotients.**
`hasHamiltonianCycle_of_class_two` with `hIH` asked only for subquotients `Q` of `P`; the proof
applies it to `P / ⟨t⟩`, to a subgroup of `P / N` and to a subgroup of `P / P'`. -/
theorem hasHamiltonianCycle_of_class_two_subq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → IsSubquotient Q P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (hcen : commutator P ≤ Subgroup.center P) (hcard : Nat.card (commutator P) = p ^ 2)
    (hexp : ∀ x ∈ commutator P, x ^ p = 1) : AllCayleyHamiltonian (P × C2) := by
  classical
  intro S hconn
  have : Fact p.Prime := ⟨hp⟩
  have h3p : 3 ≤ p := by have := hp.two_le; omega
  have hPcard : Nat.card P = Nat.card (P ⧸ commutator P) * p ^ 2 := by
    rw [← hcard, Subgroup.card_eq_card_quotient_mul_card_subgroup]
  have hQpos : 0 < Nat.card (P ⧸ commutator P) := Nat.card_pos
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    rw [card_prod_C2, ← Nat.card_eq_fintype_card, hPcard]
    have : 9 ≤ p ^ 2 := by nlinarith
    nlinarith
  -- central labels:
  by_cases hc : ∃ x ∈ S, x.1 ∈ Subgroup.center P ∧ x ≠ 1
  · obtain ⟨⟨t, ε⟩, hx, ht, hne⟩ := hc
    rcases C2_eq_one_or_zeta ε with rfl | rfl
    · exact hasHamiltonianCycle_of_central_even_subq hP hIH S hconn ht
        (fun h => hne (Prod.ext h rfl)) hx
    · exact hasHamiltonianCycle_of_central_odd hp hp2 hP h3 S hconn ht hx
  push Not at hc
  -- the quotient `Q = (P / P') × ℤ₂` is commutative; the twists lie in the central `P' × 1`
  set φ₂ : P × C2 →* (P ⧸ commutator P) × C2 :=
    MonoidHom.prodMap (QuotientGroup.mk' (commutator P)) (MonoidHom.id C2) with hφ₂def
  have hφ₂ : Function.Surjective φ₂ := fun q => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩
  have hmem₂ : ∀ x : P × C2, φ₂ x = 1 ↔ x.1 ∈ commutator P ∧ x.2 = 1 := by
    intro x
    rw [Prod.ext_iff]
    exact and_congr (QuotientGroup.eq_one_iff _) Iff.rfl
  have htw : ∀ a x : P × C2, φ₂ (a⁻¹ * x⁻¹ * a * x) = 1 := by
    intro a x
    rw [hmem₂]
    refine ⟨?_, ?_⟩
    · change a.1⁻¹ * x.1⁻¹ * a.1 * x.1 ∈ commutator P
      have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top a.1⁻¹)
        (Subgroup.mem_top x.1⁻¹)
      rw [← commutator_def, commutatorElement_def, inv_inv, inv_inv] at h
      exact h
    · simp only [Prod.snd_mul, Prod.snd_inv]
      rw [mul_comm a.2⁻¹ x.2⁻¹, mul_assoc, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
  have hQcomm : ∀ a b : (P ⧸ commutator P) × C2, a * b = b * a := by
    intro a b
    obtain ⟨x, rfl⟩ := hφ₂ a
    obtain ⟨y, rfl⟩ := hφ₂ b
    apply mul_comm_of_commutator_eq_one
    have h := htw x y
    simpa only [map_mul, map_inv] using h
  have hcenG : ∀ x, φ₂ x = 1 → ∀ g : P × C2, g * x = x * g := by
    intro x hx g
    rw [hmem₂] at hx
    exact Prod.ext (Subgroup.mem_center_iff.1 (hcen hx.1) g.1) (mul_comm _ _)
  have hexpG : ∀ x, φ₂ x = 1 → x ^ p = 1 := by
    intro x hx
    rw [hmem₂] at hx
    exact Prod.ext (by rw [Prod.pow_fst]; exact hexp _ hx.1)
      (by rw [Prod.pow_snd, hx.2, one_pow]; rfl)
  -- a minimal generating set `S₀ ⊆ S`
  have hgen : Subgroup.closure S = ⊤ := (connected_iff_closure_eq_top S).1 hconn
  obtain ⟨S₀, ⟨hS₀S, hS₀gen⟩, hmin⟩ := (wellFounded_lt (α := Set (P × C2))).has_min
    {A | A ⊆ S ∧ Subgroup.closure A = ⊤} ⟨S, subset_rfl, hgen⟩
  have hmin' : ∀ A, A ⊆ S₀ → Subgroup.closure A = ⊤ → A = S₀ := by
    intro A hA hAgen
    by_contra hne
    exact hmin A ⟨hA.trans hS₀S, hAgen⟩ (lt_of_le_of_ne hA hne)
  obtain ⟨o, hoS₀, ho⟩ :=
    exists_odd_of_connected S₀ ((connected_iff_closure_eq_top S₀).2 hS₀gen)
  -- a second element `c ∈ S₀` (else `P × ℤ₂` is cyclic and `P' = 1`)
  obtain ⟨c, hcS₀, hco⟩ : ∃ c ∈ S₀, c ≠ o := by
    by_contra h
    push Not at h
    have hle : Subgroup.closure S₀ ≤ Subgroup.zpowers o := by
      rw [Subgroup.closure_le]
      intro x hx
      rw [h x hx]
      exact Subgroup.mem_zpowers o
    have hall : ∀ g : P × C2, g ∈ Subgroup.zpowers o := fun g =>
      hle (by rw [hS₀gen]; exact Subgroup.mem_top g)
    have hbot : commutator P = ⊥ := by
      rw [commutator_def, eq_bot_iff, Subgroup.commutator_le]
      intro a _ b _
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hall (a, 1))
      obtain ⟨m', hm'⟩ := Subgroup.mem_zpowers_iff.1 (hall (b, 1))
      have hab : (a, (1 : C2)) * (b, 1) = (b, 1) * (a, 1) := by
        rw [← hm, ← hm']
        exact (Commute.zpow_zpow_self o m m').eq
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact congrArg Prod.fst hab
    rw [hbot, Subgroup.card_bot] at hcard
    have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
    omega
  set T := S₀ \ {c} with hTdef
  have hTS₀ : T ⊆ S₀ := Set.sdiff_subset
  have hTS : T ⊆ S := hTS₀.trans hS₀S
  have hoT : o ∈ T := ⟨hoS₀, fun h => hco (Set.mem_singleton_iff.1 h).symm⟩
  have hcS : c ∈ S := hS₀S hcS₀
  have hinsert : insert c T = S₀ := Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hcS₀)
  -- `(1, ζ)` and Burnside's basis theorem
  have hPodd : Odd (Nat.card P) := by
    obtain ⟨m, hm⟩ := hP.exists_card_eq
    rw [hm]
    exact (hp.odd_of_ne_two hp2).pow
  have hzeta : ∀ A : Set (P × C2), o ∈ A → ((1 : P), zeta) ∈ Subgroup.closure A := by
    intro A hoA
    have h := (Subgroup.closure A).pow_mem (Subgroup.subset_closure hoA) (Nat.card P)
    have ho' : o ^ Nat.card P = ((1 : P), zeta) :=
      Prod.ext (by rw [Prod.pow_fst]; exact pow_card_eq_one')
        (by rw [Prod.pow_snd, ho, zeta_pow_odd hPodd])
    rwa [ho'] at h
  have hgenQ : ∀ A : Set (P × C2), o ∈ A → Subgroup.closure (φ₂ '' A) = ⊤ →
      Subgroup.closure A = ⊤ := by
    intro A hoA hA
    apply eq_top_of_map_commutator hp hP (hzeta A hoA)
    rw [MonoidHom.map_closure]
    exact hA
  have hQgen : Subgroup.closure (φ₂ '' S₀) = ⊤ := by
    rw [← MonoidHom.map_closure, hS₀gen, Subgroup.map_top_of_surjective _ hφ₂]
  have hcK : φ₂ c ∉ Subgroup.closure (φ₂ '' T) := by
    intro hc'
    have hT : Subgroup.closure T = ⊤ := by
      apply hgenQ T hoT
      rw [eq_top_iff, ← hQgen, Subgroup.closure_le, ← hinsert, Set.image_insert_eq,
        Set.insert_subset_iff]
      exact ⟨hc', Subgroup.subset_closure⟩
    have hcT : c ∈ T := (hmin' T hTS₀ hT) ▸ hcS₀
    exact hcT.2 rfl
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hcK (by rw [map_one]; exact Subgroup.one_mem _)
  have hnc : c.1 ∉ Subgroup.center P := fun h => hc1 (hc c hcS h)
  -- the twists `[c, x]`, `x ∈ T`: one line or two
  by_cases hNB : ∃ b ∈ T, ∃ b' ∈ T, c⁻¹ * b⁻¹ * c * b ≠ 1 ∧
      c⁻¹ * b'⁻¹ * c * b' ∉ Subgroup.zpowers (c⁻¹ * b⁻¹ * c * b)
  swap
  · push Not at hNB
    obtain ⟨N, hNc, hNP', hNp, hNT⟩ : ∃ N : Subgroup P, N ≤ Subgroup.center P ∧
        N ≤ commutator P ∧ Nat.card N = p ∧ ∀ x ∈ T, c.1⁻¹ * x.1⁻¹ * c.1 * x.1 ∈ N := by
      by_cases hb : ∃ b ∈ T, c⁻¹ * b⁻¹ * c * b ≠ 1
      · obtain ⟨b, hbT, hb1⟩ := hb
        have hd := (hmem₂ _).1 (htw c b)
        have hd1 : (c⁻¹ * b⁻¹ * c * b).1 ≠ 1 := fun h => hb1 (Prod.ext h hd.2)
        refine ⟨Subgroup.zpowers (c⁻¹ * b⁻¹ * c * b).1, ((Subgroup.zpowers_le).2 hd.1).trans hcen,
          (Subgroup.zpowers_le).2 hd.1, by
            rw [Nat.card_zpowers, orderOf_eq_prime (hexp _ hd.1) hd1], ?_⟩
        intro x hx
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hNB b hbT x hx hb1)
        exact Subgroup.mem_zpowers_iff.2 ⟨m, congrArg Prod.fst hm⟩
      · push Not at hb
        obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := commutator P) p
          (by rw [hcard]; exact dvd_pow_self p two_ne_zero)
        refine ⟨Subgroup.zpowers (g : P), ((Subgroup.zpowers_le).2 g.2).trans hcen,
          (Subgroup.zpowers_le).2 g.2, by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hg], ?_⟩
        intro x hx
        have h1 : (c⁻¹ * x⁻¹ * c * x).1 = 1 := congrArg Prod.fst (hb x hx)
        change (c⁻¹ * x⁻¹ * c * x).1 ∈ Subgroup.zpowers (g : P)
        rw [h1]
        exact Subgroup.one_mem _
    have : N.Normal := normal_of_le_center hNc
    refine hasHamiltonianCycle_of_centralizing_subq hp hp2 hP hIH N hNc hNp S T hTS hoT ho hcS hnc
      hNT ?_ ?_
    · intro h
      apply hcK
      have h' := Subgroup.mem_map_of_mem (MonoidHom.prodMap
        (QuotientGroup.map N (commutator P) (MonoidHom.id P) hNP') (MonoidHom.id C2)) h
      rw [MonoidHom.map_closure, Set.image_image] at h'
      exact h'
    · rw [hinsert, ← MonoidHom.map_closure, hS₀gen, Subgroup.map_top_of_surjective]
      intro q
      obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
      exact ⟨(y, q.2), Prod.ext hy rfl⟩
  -- : two labels with independent twists, `b ≠ o`
  obtain ⟨b, b', hbT, hb'T, hbo, hb1, hb'⟩ : ∃ b b', b ∈ T ∧ b' ∈ T ∧ b ≠ o ∧
      c⁻¹ * b⁻¹ * c * b ≠ 1 ∧ c⁻¹ * b'⁻¹ * c * b' ∉ Subgroup.zpowers (c⁻¹ * b⁻¹ * c * b) := by
    obtain ⟨b, hbT, b', hb'T, hb1, hb'⟩ := hNB
    by_cases hbo : b = o
    · refine ⟨b', b, hb'T, hbT, ?_, ?_, ?_⟩
      · intro h
        apply hb'
        rw [h, ← hbo]
        exact Subgroup.mem_zpowers _
      · intro h
        apply hb'
        rw [h]
        exact Subgroup.one_mem _
      · intro h
        exact hb' (mem_zpowers_symm hp (hexpG _ (htw c b)) (hexpG _ (htw c b')) hb1 h)
    · exact ⟨b, b', hbT, hb'T, hbo, hb1, hb'⟩
  set T' := T \ {b} with hT'def
  have hT'T : T' ⊆ T := Set.sdiff_subset
  have hoT' : o ∈ T' := ⟨hoT, fun h => hbo (Set.mem_singleton_iff.1 h).symm⟩
  have hb'T' : b' ∈ T' := ⟨hb'T, fun h => hb' (by
    rw [Set.mem_singleton_iff.1 h]
    exact Subgroup.mem_zpowers _)⟩
  set K' := Subgroup.closure (φ₂ '' T') with hK'def
  set K := Subgroup.closure (φ₂ '' T) with hKdef
  have hφz : φ₂ ((1 : P), zeta) = ((1 : P ⧸ commutator P), zeta) :=
    Prod.ext (map_one (QuotientGroup.mk' (commutator P))) rfl
  have hzK' : ((1 : P ⧸ commutator P), zeta) ∈ K' := by
    have h := Subgroup.mem_map_of_mem φ₂ (hzeta T' hoT')
    rwa [MonoidHom.map_closure, hφz] at h
  have hK'K : K' ⊔ Subgroup.zpowers (φ₂ b) = K := by
    rw [Subgroup.zpowers_eq_closure, ← Subgroup.closure_union,
      ← Set.image_singleton (f := φ₂) (a := b), ← Set.image_union, Set.sdiff_union_self,
      Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.2 hbT)]
  have hKtop : K ⊔ Subgroup.zpowers (φ₂ c) = ⊤ := by
    rw [Subgroup.zpowers_eq_closure, ← Subgroup.closure_union,
      ← Set.image_singleton (f := φ₂) (a := c), ← Set.image_union, Set.union_singleton,
      hinsert, hQgen]
  have hK'leK : K' ≤ K := hK'K ▸ le_sup_left
  have hzK : ((1 : P ⧸ commutator P), zeta) ∈ K := hK'leK hzK'
  have hbK : φ₂ b ∈ K := Subgroup.subset_closure ⟨b, hbT, rfl⟩
  -- the cycle of `K'` (induction hypothesis)
  obtain ⟨k', hk', hK'card, t, ht, htper, htK, htclose, htinj⟩ :=
    exists_cycle_word φ₂ T' hzK' (fun h3K => by
      set K₁ := K'.comap (MonoidHom.inl (P ⧸ commutator P) C2)
      let _instK : Fintype K₁ := Fintype.ofFinite _
      have hK₁p : IsPGroup p K₁ := (hP.to_quotient (commutator P)).to_subgroup K₁
      have hlt : Fintype.card K₁ < Fintype.card P := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hPcard]
        have h1 := Subgroup.card_le_card_group K₁
        have : 9 ≤ p ^ 2 := by nlinarith
        nlinarith
      exact hIH K₁ hK₁p hlt (isSubquotient_subgroup_quotient (commutator P) _)
        (by rwa [← Nat.card_eq_fintype_card]))
  -- the indices `R' = [K : K']` and `R = [Q : K]`
  obtain ⟨R', hR'0, hR'K, hR'pow, hR'dvd, hKcard⟩ :=
    exists_index K' K (φ₂ b) (fun _ _ => hQcomm _ _) hK'K
  obtain ⟨R, hR0, hRK, hRpow, hRdvd, hQcard⟩ :=
    exists_index K ⊤ (φ₂ c) (fun _ _ => hQcomm _ _) hKtop
  have hpowH : ∀ H : Subgroup ((P ⧸ commutator P) × C2),
      ((1 : P ⧸ commutator P), zeta) ∈ H → ∀ g : P × C2, φ₂ g ^ Nat.card P ∈ H := by
    intro H hzH g
    rw [← map_pow]
    have hg : g ^ Nat.card P = ((1 : P), g.2 ^ Nat.card P) :=
      Prod.ext (by rw [Prod.pow_fst]; exact pow_card_eq_one') (by rw [Prod.pow_snd])
    rw [hg]
    rcases C2_eq_one_or_zeta (g.2 ^ Nat.card P) with h | h
    · rw [h, show ((1 : P), (1 : C2)) = 1 from rfl, map_one]
      exact H.one_mem
    · rw [h, hφz]
      exact hzH
  have hindex : ∀ n : ℕ, n ∣ Nat.card P → n ≠ 1 → 3 ≤ n ∧ n % 2 = 1 := by
    intro n hdvd hn1
    obtain ⟨m, hm⟩ := hP.exists_card_eq
    rw [hm] at hdvd
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    have hi : i ≠ 0 := by
      rintro rfl
      exact hn1 (pow_zero p)
    exact ⟨le_trans h3p (le_self_pow hp.one_lt.le hi),
      Nat.odd_iff.1 ((hp.odd_of_ne_two hp2).pow)⟩
  -- `φ₂ b ∉ K'` (minimality of `S₀`), so `R' ≥ 3` is odd
  have hbK' : φ₂ b ∉ K' := by
    intro hb'
    have hS₀b : Subgroup.closure (S₀ \ {b}) = ⊤ := by
      apply hgenQ (S₀ \ {b}) ⟨hoS₀, fun h => hbo (Set.mem_singleton_iff.1 h).symm⟩
      rw [eq_top_iff, ← hQgen, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxb : x = b
      · rw [hxb]
        refine Subgroup.closure_mono (Set.image_mono ?_) hb'
        exact Set.sdiff_subset_sdiff_left hTS₀
      · exact Subgroup.subset_closure ⟨x, ⟨hx, hxb⟩, rfl⟩
    have hE := hmin' _ Set.sdiff_subset hS₀b
    have hbS₀ : b ∈ S₀ \ {b} := by
      rw [hE]
      exact hTS₀ hbT
    exact hbS₀.2 rfl
  obtain ⟨hR'3, hR'odd⟩ := hindex R' (hR'dvd _ (hpowH K' hzK' b))
    (fun h => hbK' (by rw [h, pow_one] at hR'pow; exact hR'pow))
  obtain ⟨hR3, -⟩ := hindex R (hRdvd _ (hpowH K hzK c))
    (fun h => hcK (by rw [h, pow_one] at hRpow; exact hRpow))
  -- the prism over the cycle of `K'` (Missing 2a)
  set r := R' - 2 with hrdef
  have hR'r : R' = r + 2 := by omega
  have hrodd : r % 2 = 1 := by omega
  have hb'K' : φ₂ b' ∈ K' := Subgroup.subset_closure ⟨b', hb'T', rfl⟩
  obtain ⟨q, -, hpar1, hpar2, hlt1, hlt2, hlab1, hlab0, hlab2, htq1, hnot0, hnot2⟩ :=
    exists_mixed_prism φ₂ hcenG hp hexpG (c := c) (b := b) (b' := b') K' hk' hK'card t htK
      (fun _ => hQcomm _ _) (hQcomm _ _) htinj hrodd hb1 hb'K' hb'
  have hper : 2 * (k' * R') = 2 * k' * (r + 2) := by rw [hR'r]; ring
  -- the band layer (Missing 1)
  refine hasHamiltonianCycle_of_band_layer hp hp2 (commutator P) hcen hcard hexp S hcS K
    (k := k' * R') (R := R) (by nlinarith) (prismWord t b r k') ?_ ?_ ?_ (fun _ => hQcomm _ _)
    ?_ ?_ hRK ?_ hR3 (j₁ := (r + 1) * (q + 1)) (j₀ := 0) (j₂ := (r + 1) * (2 * k'))
    (by rw [hper]; exact hlt1) (by rw [hper]; positivity) (by rw [hper]; exact hlt2)
    (by rw [hpar1]) (by rw [hpar1, hpar2]) (by positivity) ?_ ?_ ?_
  · exact prismWord_mem S (fun j => (ht j).imp (fun h => hTS (hT'T h)) (fun h => hTS (hT'T h)))
      (hTS hbT) r k'
  · intro j
    rw [hper]
    exact prismWord_periodic t b r k' j
  · intro j
    rcases prismWord_mem {x | φ₂ x ∈ K} (fun i => Or.inl (hK'leK (htK i))) hbK r k' j with h | h
    · exact h
    · have h' : φ₂ (prismWord t b r k' j)⁻¹ ∈ K := h
      rw [map_inv] at h'
      have h'' := K.inv_mem h'
      rwa [inv_inv] at h''
  · rw [hper]
    exact prism_closes φ₂ t b hk' (fun _ => hQcomm _ _)
  · intro n n' hn hn' h
    rw [hper] at hn hn'
    exact prism_inj φ₂ t b hk' (fun _ => hQcomm _ _) K' htK htinj (fun e he heR => hR'K e he
      (by omega)) n n' hn hn' h
  · rw [← Subgroup.card_top, hQcard, hKcard, hK'card]
    ring
  · rw [twist, hlab1]
    exact htq1
  · rw [twist, twist, hlab0, hlab1]
    exact hnot0
  · rw [twist, twist, hlab2, hlab1]
    exact hnot2

/-- **The case with a generating odd/even pair, induction hypothesis on subquotients.** -/
theorem hasHamiltonianCycle_of_rung_two_labels_subq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → IsSubquotient Q P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (hcard : Nat.card (commutator P) = p ^ 2) (hexp : ∀ e ∈ commutator P, e ^ p = 1)
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) (x y : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hy : ((y, 1) : P × C2) ∈ S)
    (hgen : Subgroup.closure {x, y} = ⊤) :
    HasHamiltonianCycle (mulCayley S) := by
  by_cases hcen : commutator P ≤ Subgroup.center P
  · exact hasHamiltonianCycle_of_class_two_subq hp hp2 hP hIH hcen hcard hexp S hconn
  · exact hasHamiltonianCycle_of_two_labels_rung hp hp2 hP hcard hexp hcen S x y hx hy hgen

/-- **Of the case, every rank, induction hypothesis on subquotients.** -/
theorem hasHamiltonianCycle_of_rung_offcentral_label_subq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → IsSubquotient Q P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (hcard : Nat.card (commutator P) = p ^ 2) (hexp : ∀ e ∈ commutator P, e ^ p = 1)
    (hnc : ¬ commutator P ≤ Subgroup.center P) (S : Set (P × C2))
    (hconn : (mulCayley S).Connected)
    (hodd : Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S)
    (hxC : x ∈ Subgroup.centralizer (commutator P : Set P))
    (hxW : ∃ h : P, ⁅h, x⁆ ∉ ⁅commutator P, (⊤ : Subgroup P)⁆) :
    HasHamiltonianCycle (mulCayley S) := by
  have : Fact p.Prime := ⟨hp⟩
  set W := ⁅commutator P, (⊤ : Subgroup P)⁆ with hWdef
  have hcP' : ∀ g h : P, ⁅g, h⁆ ∈ commutator P := by
    intro g h
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
  -- a label whose value lies outside `γ₃`
  obtain ⟨E, hE, hEW⟩ : ∃ E ∈ S, ⁅E.1, x⁆ ∉ W := by
    by_contra hall
    push Not at hall
    obtain ⟨h, hh⟩ := hxW
    apply hh
    have hle : Subgroup.closure (Prod.fst '' S) ≤ commPreimage x W := by
      rw [Subgroup.closure_le]
      rintro _ ⟨s, hs, rfl⟩
      exact hall s hs
    rw [(connected_iff_closure_eq_top _).1 (connected_fst S hconn)] at hle
    exact hle (Subgroup.mem_top h)
  by_cases hM : Subgroup.zpowers E.1 ⊔
      Subgroup.normalClosure (insert x (commutator P : Set P)) = ⊤
  · -- `⟨E.1, x⟩ = P`
    set F := frattini P with hFdef
    set H := Subgroup.closure ({x, E.1} : Set P) ⊔ F with hHdef
    have hxH : x ∈ H := le_sup_left (b := F) (Subgroup.subset_closure (Set.mem_insert _ _))
    have hEH : E.1 ∈ H :=
      le_sup_left (b := F) (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hP'H : commutator P ≤ H := (BurnsideBasis.commutator_le_frattini hP).trans le_sup_right
    have hNH : Subgroup.normalClosure (insert x (commutator P : Set P)) ≤ H := by
      refine (Subgroup.closure_le H).2 ?_
      intro a ha
      obtain ⟨b, hb, hba⟩ := Group.mem_conjugatesOfSet_iff.1 ha
      obtain ⟨c, rfl⟩ := isConj_iff.1 hba
      have heq : c * b * c⁻¹ = ⁅c, b⁆ * b := by rw [commutatorElement_def]; group
      rw [SetLike.mem_coe, heq]
      have hbH : b ∈ H := by
        rcases hb with hb | hb
        · rw [hb]
          exact hxH
        · exact hP'H hb
      exact H.mul_mem (hP'H (hcP' c b)) hbH
    have hHtop : H = ⊤ := by
      rw [eq_top_iff, ← hM]
      exact sup_le ((Subgroup.zpowers_le).2 hEH) hNH
    have hgen : Subgroup.closure ({x, E.1} : Set P) = ⊤ := frattini_nongenerating hHtop
    rcases C2_eq_one_or_zeta E.2 with h2 | h2
    · have hy : ((E.1, 1) : P × C2) ∈ S := by
        rwa [show ((E.1, 1) : P × C2) = E from Prod.ext rfl h2.symm]
      exact hasHamiltonianCycle_of_rung_two_labels_subq hp hp2 hP hIH hcard hexp S hconn x E.1 hx hy
        hgen
    · exfalso
      apply hodd
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact Subgroup.subset_closure ⟨(z, zeta), ⟨hx, rfl⟩, rfl⟩
      · exact Subgroup.subset_closure ⟨E, ⟨hE, h2⟩, rfl⟩
  · exact hasHamiltonianCycle_of_snake_offcentral hp hp2 hP hcard hnc S hconn x hx hxC E hE hEW hM

/-- **Step with the induction hypothesis on subquotients.** The residual case of `Statement`
for a finite `p`-group `P` with `|P'| = p²` and `P'` of exponent `p`, with `hIH` asked only for
subquotients of `P`. -/
theorem hasHamiltonianCycle_of_rung_subq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → IsSubquotient Q P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (hcard : Nat.card (commutator P) = p ^ 2) (hexp : ∀ e ∈ commutator P, e ^ p = 1)
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected)
    (hodd : Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤)
    (hc : ∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1) :
    HasHamiltonianCycle (mulCayley S) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hcen : commutator P ≤ Subgroup.center P
  · exact hasHamiltonianCycle_of_class_two_subq hp hp2 hP hIH hcen hcard hexp S hconn
  obtain ⟨⟨x, ε⟩, hxS, hε⟩ := exists_odd_of_connected S hconn
  simp only at hε
  subst hε
  have hxZ : x ∉ Subgroup.center P := by
    intro h
    have h1 := hc _ hxS h
    exact zeta_ne_one (congrArg Prod.snd h1)
  by_cases hor : (∀ g : P, ⁅g, x⁆ ∈ ⁅commutator P, (⊤ : Subgroup P)⁆) ∨
      x ∉ Subgroup.centralizer (commutator P : Set P) ∨
      ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.zpowers x
  · exact hasHamiltonianCycle_of_odd_label_rung hp hp2 hP hcard hcen S hconn x hxS hxZ hor
  · push Not at hor
    obtain ⟨⟨h, hh⟩, hxC, -⟩ := hor
    exact hasHamiltonianCycle_of_rung_offcentral_label_subq hp hp2 hP hIH hcard hexp hcen S hconn
      hodd x hxS hxC ⟨h, hh⟩

end CayleyPGroupTimesTwo
