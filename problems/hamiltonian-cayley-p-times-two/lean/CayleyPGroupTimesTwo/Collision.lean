import CayleyPGroupTimesTwo.OddChords
import CayleyPGroupTimesTwo.LadderRemainder

set_option autoImplicit false

/-!
# From the induction cycle to a one-cycle labelling; the collision class

steps.

* `exists_lift_label`, **`exists_oneCycle_of_isHamWord`** (bridge): a Hamiltonian label word `s` of
  `Cay(Q; φ S)` (for instance the cycle given by the induction hypothesis on the quotient) is the
  orbit word of a labelling `ℓ : Q → G` with labels in `S ∪ S⁻¹` whose successor map is one cycle,
  with `φ (ℓ (f^[i] 1)) = s i`. This is the form in which the ladder laws (`OddChords.lean`,
  `SingleLadder.lean`) take the cycle of the quotient.
* `exists_label_of_not_mem_closure`: a Hamiltonian label word uses every essential label (a label
  `x` outside the closure of the other labels) at some step, as `x` or `x⁻¹`.
* **`hasHamiltonianCycle_of_collision`**: two distinct labels `a ≠ b` of `S ∪ S⁻¹` with
  `φ a = φ b`, `φ a` essential in `φ S`, and a Hamiltonian cycle of `Cay(Q; φ S)` give a
  Hamiltonian cycle of `mulCayley S` (the ladder with `m = 1`,
  `hasHamiltonianCycle_of_parallel_label`).
* `CollisionConfig p P S` (a central `N ≤ P` of order `p`, `N ≠ P`, labels `a ≠ b` with
  `a⁻¹ b ∈ N × 1` and `a` outside `⟨labels not congruent to a^{±1} mod N × 1⟩ (N × 1)`),
  `hasHamiltonianCycle_of_collisionConfig` (through the induction hypothesis on `(P / N) × ℤ₂`),
  `CollisionRemainder` (= `LadderRemainder` plus `¬ CollisionConfig p P S`),
  **`statement_iff_collisionRemainder`**.

Uniform in the groups, the sets and the words; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section Bridge

variable {G Q : Type} [Group G] [Group Q]

/-- A label of `Cay(Q; φ S)` lifts to a label of `S ∪ S⁻¹`. -/
theorem exists_lift_label (φ : G →* Q) (S : Set G) {x : Q} (hx : x ∈ φ '' S ∨ x⁻¹ ∈ φ '' S) :
    ∃ g : G, (g ∈ S ∨ g⁻¹ ∈ S) ∧ φ g = x := by
  rcases hx with ⟨g, hg, rfl⟩ | ⟨g, hg, hgx⟩
  · exact ⟨g, Or.inl hg, rfl⟩
  · exact ⟨g⁻¹, Or.inr (by rwa [inv_inv]), by rw [map_inv, hgx, inv_inv]⟩

/-- **Bridge**: a Hamiltonian label word of the quotient is the orbit word of a one-cycle
labelling with lifted labels. -/
theorem exists_oneCycle_of_isHamWord [Fintype Q] (φ : G →* Q) (S : Set G) (s : ℕ → Q)
    (hs : IsHamWord (φ '' S) s) :
    ∃ ℓ : Q → G, (∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) ∧ IsOneCycle (succMap φ ℓ) ∧
      ∀ i, i < Fintype.card Q → φ (ℓ ((succMap φ ℓ)^[i] 1)) = s i := by
  have hlift : ∀ i : Fin (Fintype.card Q), ∃ g : G, (g ∈ S ∨ g⁻¹ ∈ S) ∧ φ g = s i :=
    fun i => exists_lift_label φ S (hs.mem i i.isLt)
  choose sel hsel using hlift
  have hinj : Function.Injective (fun i : Fin (Fintype.card Q) => walkProd s i) :=
    fun i j h => Fin.ext (hs.inj i j i.isLt j.isLt h)
  have hbij : Function.Bijective (fun i : Fin (Fintype.card Q) => walkProd s i) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, Fintype.card_fin _⟩
  set e := Equiv.ofBijective _ hbij with he
  have hℓ : ∀ i (hi : i < Fintype.card Q), sel (e.symm (walkProd s i)) = sel ⟨i, hi⟩ := by
    intro i hi
    rw [show e.symm (walkProd s i) = ⟨i, hi⟩ from e.symm_apply_eq.2 rfl]
  have hit : ∀ i, i ≤ Fintype.card Q →
      (succMap φ (fun q => sel (e.symm q)))^[i] 1 = walkProd s i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), walkProd_succ]
      simp only [succMap]
      rw [hℓ i (by omega), (hsel _).2]
  refine ⟨fun q => sel (e.symm q), fun q => (hsel _).1, ⟨fun i j hi hj h => ?_, ?_⟩,
    fun i hi => ?_⟩
  · rw [hit i hi.le, hit j hj.le] at h
    exact hs.inj i j hi hj h
  · rw [hit _ le_rfl, hs.close]
  · rw [hit i hi.le]
    change φ (sel (e.symm (walkProd s i))) = s i
    rw [hℓ i hi, (hsel _).2]

/-- A Hamiltonian label word uses every essential label. -/
theorem exists_label_of_not_mem_closure [Fintype Q] (T : Set Q) (s : ℕ → Q) (hs : IsHamWord T s)
    (x : Q) (hx : x ∉ Subgroup.closure (T \ {x, x⁻¹})) :
    ∃ i, i < Fintype.card Q ∧ (s i = x ∨ s i = x⁻¹) := by
  by_contra hno
  push Not at hno
  apply hx
  set K := Subgroup.closure (T \ {x, x⁻¹}) with hK
  have hsK : ∀ i, i < Fintype.card Q → s i ∈ K := by
    intro i hi
    obtain ⟨h1, h2⟩ := hno i hi
    rcases hs.mem i hi with h | h
    · refine Subgroup.subset_closure ⟨h, fun hm => ?_⟩
      rcases Set.mem_insert_iff.1 hm with hm | hm
      · exact h1 hm
      · exact h2 (Set.mem_singleton_iff.1 hm)
    · have hi' : (s i)⁻¹ ∈ K := by
        refine Subgroup.subset_closure ⟨h, fun hm => ?_⟩
        rcases Set.mem_insert_iff.1 hm with hm | hm
        · exact h2 (inv_eq_iff_eq_inv.1 hm)
        · exact h1 (inv_inj.1 (Set.mem_singleton_iff.1 hm))
      simpa using K.inv_mem hi'
  have hwK : ∀ i, i ≤ Fintype.card Q → walkProd s i ∈ K := by
    intro i
    induction i with
    | zero => intro _; exact K.one_mem
    | succ i ih =>
      intro hi
      rw [walkProd_succ]
      exact K.mul_mem (ih (by omega)) (hsK i (by omega))
  have hinj : Function.Injective (fun i : Fin (Fintype.card Q) => walkProd s i) :=
    fun i j h => Fin.ext (hs.inj i j i.isLt j.isLt h)
  have hbij : Function.Bijective (fun i : Fin (Fintype.card Q) => walkProd s i) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, Fintype.card_fin _⟩
  obtain ⟨i, hi⟩ := hbij.2 x
  rw [← hi]
  exact hwK i i.isLt.le

/-- **The collision law**: two distinct lifts of an essential label of the quotient. -/
theorem hasHamiltonianCycle_of_collision [Fintype G] [Fintype Q] [DecidableEq G] (φ : G →* Q)
    (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : ℕ → Q) (hs : IsHamWord (φ '' S) s)
    {a b : G} (ha : a ∈ S ∨ a⁻¹ ∈ S) (hb : b ∈ S ∨ b⁻¹ ∈ S) (hab : a ≠ b) (hφab : φ a = φ b)
    (hess : φ a ∉ Subgroup.closure (φ '' S \ {φ a, (φ a)⁻¹})) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  obtain ⟨ℓ, hℓ, hcyc, himg⟩ := exists_oneCycle_of_isHamWord φ S s hs
  obtain ⟨i, hi, hsi⟩ := exists_label_of_not_mem_closure (φ '' S) s hs (φ a) hess
  have hq := himg i hi
  rcases hsi with hsi | hsi
  · by_cases hla : ℓ ((succMap φ ℓ)^[i] 1) = a
    · exact hasHamiltonianCycle_of_parallel_label φ hφ hker hp S ℓ hℓ hcyc _ b hb
        (by rw [hla, ← hφab]) (by rw [hla]; exact Ne.symm hab) h3
    · exact hasHamiltonianCycle_of_parallel_label φ hφ hker hp S ℓ hℓ hcyc _ a ha
        (by rw [hq, hsi]) (Ne.symm hla) h3
  · have ha' : a⁻¹ ∈ S ∨ a⁻¹⁻¹ ∈ S := by rw [inv_inv]; exact ha.symm
    have hb' : b⁻¹ ∈ S ∨ b⁻¹⁻¹ ∈ S := by rw [inv_inv]; exact hb.symm
    by_cases hla : ℓ ((succMap φ ℓ)^[i] 1) = a⁻¹
    · exact hasHamiltonianCycle_of_parallel_label φ hφ hker hp S ℓ hℓ hcyc _ b⁻¹ hb'
        (by rw [hla, map_inv, map_inv, hφab])
        (by rw [hla]; exact fun h => hab (inv_inj.1 h).symm) h3
    · exact hasHamiltonianCycle_of_parallel_label φ hφ hker hp S ℓ hℓ hcyc _ a⁻¹ ha'
        (by rw [hq, hsi, map_inv]) (Ne.symm hla) h3

end Bridge

/-- **The collision class**: a central `N ≤ P` of order `p`, `N ≠ P`, two distinct labels `a`, `b`
of `S ∪ S⁻¹` congruent modulo `N × 1`, and `a` essential modulo `N × 1`. -/
def CollisionConfig (p : ℕ) (P : Type) [Group P] (S : Set (P × C2)) : Prop :=
  ∃ (N : Subgroup P) (a b : P × C2), N ≤ Subgroup.center P ∧ Nat.card N = p ∧ N ≠ ⊤ ∧
    (a ∈ S ∨ a⁻¹ ∈ S) ∧ (b ∈ S ∨ b⁻¹ ∈ S) ∧ a ≠ b ∧ a⁻¹ * b ∈ N.prod ⊥ ∧
    a ∉ Subgroup.closure {g ∈ S | g⁻¹ * a ∉ N.prod ⊥ ∧ g * a ∉ N.prod ⊥} ⊔ N.prod ⊥

/-- **The collision class lifts** (induction hypothesis on `(P / N) × ℤ₂`). -/
theorem hasHamiltonianCycle_of_collisionConfig {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (h3 : 3 ≤ Fintype.card (P × C2)) (S : Set (P × C2)) (hconn : (mulCayley S).Connected)
    (h : CollisionConfig p P S) : HasHamiltonianCycle (mulCayley S) := by
  classical
  obtain ⟨N, a, b, hNc, hNp, hNtop, ha, hb, hab, habN, hess⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have : N.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.1 (hNc hn) g, mul_inv_cancel_right]
    exact hn⟩
  set φ : P × C2 →* (P ⧸ N) × C2 := MonoidHom.prodMap (QuotientGroup.mk' N) (MonoidHom.id C2)
    with hφdef
  have hφ : Function.Surjective φ := fun q => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩
  have hmemker : ∀ x : P × C2, x ∈ φ.ker ↔ x.1 ∈ N ∧ x.2 = 1 := by
    intro x
    rw [MonoidHom.mem_ker, Prod.ext_iff]
    exact and_congr (QuotientGroup.eq_one_iff _) Iff.rfl
  have hkerN : ∀ x : P × C2, x ∈ φ.ker ↔ x ∈ N.prod ⊥ := by
    intro x
    rw [hmemker, Subgroup.mem_prod, Subgroup.mem_bot]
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
  have hφab : φ a = φ b := by
    have h1 := (hkerN _).2 habN
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1
  have hessQ : φ a ∉ Subgroup.closure (φ '' S \ {φ a, (φ a)⁻¹}) := by
    intro hmem
    apply hess
    have hsub : φ '' S \ {φ a, (φ a)⁻¹} ⊆
        φ '' {g ∈ S | g⁻¹ * a ∉ N.prod ⊥ ∧ g * a ∉ N.prod ⊥} := by
      rintro y ⟨⟨g, hg, rfl⟩, hy⟩
      refine ⟨g, ⟨hg, fun h => ?_, fun h => ?_⟩, rfl⟩
      · have h1 := (hkerN _).2 h
        rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h1
        exact hy (Set.mem_insert_iff.2 (Or.inl h1))
      · have h1 := (hkerN _).2 h
        rw [MonoidHom.mem_ker, map_mul, mul_eq_one_iff_eq_inv] at h1
        exact hy (Set.mem_insert_iff.2 (Or.inr (Set.mem_singleton_iff.2 h1)))
    have h2 := Subgroup.closure_mono hsub hmem
    rw [← MonoidHom.map_closure] at h2
    obtain ⟨g, hg, hga⟩ := Subgroup.mem_map.1 h2
    have hk : g⁻¹ * a ∈ N.prod ⊥ :=
      (hkerN _).1 (by rw [MonoidHom.mem_ker, map_mul, map_inv, hga, inv_mul_cancel])
    have h4 := Subgroup.mul_mem_sup hg hk
    rwa [mul_inv_cancel_left] at h4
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
  have hconnQ : (mulCayley (φ '' S)).Connected := by
    rw [connected_iff_closure_eq_top, ← MonoidHom.map_closure,
      (connected_iff_closure_eq_top S).1 hconn, Subgroup.map_top_of_surjective φ hφ]
  obtain ⟨s, hs⟩ :=
    exists_isHamWord_of_hasHamiltonianCycle (hIH (P ⧸ N) hQp hlt h3Q (φ '' S) hconnQ)
  exact hasHamiltonianCycle_of_collision φ hφ hker (hcardker ▸ hp) S s hs ha hb hab hφab hessQ h3

/-- **The remainder of `LadderRemainder` outside the collision class.** -/
def CollisionRemainder : Prop :=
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
        HasHamiltonianCycle (mulCayley S)

/-- `LadderRemainder` from its remainder outside the collision class. -/
theorem ladderRemainder_of_collisionRemainder (h : CollisionRemainder) : LadderRemainder := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD hC hT hL
  by_cases hK : CollisionConfig p P S
  · exact hasHamiltonianCycle_of_collisionConfig hp hP hIH h3 S hconn hK
  exact h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hC hT hL hK

/-- The converse: `CollisionRemainder` is a case of `Statement`. -/
theorem collisionRemainder_of_statement (h : Statement) : CollisionRemainder := by
  intro p hp hp2 P _ _ _ hP _ h3 S hconn _ _ _ _ _ _ _ _
  exact h p hp hp2 P hP h3 S hconn

/-- **`Statement` is equivalent to its remainder outside the collision class.** -/
theorem statement_iff_collisionRemainder : Statement ↔ CollisionRemainder :=
  ⟨collisionRemainder_of_statement, fun h =>
    statement_iff_ladderRemainder.2 (ladderRemainder_of_collisionRemainder h)⟩

end CayleyPGroupTimesTwo
