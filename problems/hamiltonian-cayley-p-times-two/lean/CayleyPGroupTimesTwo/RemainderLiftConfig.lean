import CayleyPGroupTimesTwo.RemainderLift

set_option autoImplicit false

/-!
# The configurations of `CollisionRemainder` are central lifts

The lifts of the four
configurations excluded by `CollisionRemainder`, stopped before the Factor Group Lemma, as
`LiftWordAt` / `CentralLift` (`RemainderLift.lean`).

* `liftWordAt_of_merge`, `liftWordAt_of_merge_ne`, `liftWordAt_of_merge_trivial` (connected sums);
  `centralLift_of_quotCycle_pair`, `centralLift_of_quotCycle_rev`, **`centralLift_of_cut_square`**,
  **`centralLift_of_two_cosets_plus`**.
* `liftWordAt_of_parallel_label`, `liftWordAt_of_collision`, **`centralLift_of_collisionConfig`**
  (through the induction hypothesis on `(P / N) × ℤ₂`).
* **`not_configs_of_not_centralLift`**: without a central lift every configuration is
  excluded. **`NoLiftRemainder`** (the clauses of `CollisionRemainder` with the four negated
  configurations replaced by `¬ CentralLift P S`) and **`statement_iff_noLiftRemainder`**.

Uniform in the groups, the sets and the words; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section Lift

variable {G Q : Type} [Group G] [Group Q]

/-- A connected sum with period product `≠ 1` is a lift word. -/
theorem liftWordAt_of_merge [Fintype Q] {φ : G →* Q} {S : Set G} {u v : ℕ → G} {m n : ℕ}
    {a b : G} (h : IsMerge φ S u v m n a b) (hcard : Fintype.card Q = n + m)
    (hW : walkProd (mergeWord a b u v m n) (n + m) ≠ 1) : LiftWordAt φ S := by
  refine ⟨mergeWord a b u v m n, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard]; exact h.mem
  · rw [hcard]; exact mergeWord_periodic a b u v m n
  · rw [hcard]; exact h.inj
  · rw [hcard]; exact h.close
  · rw [hcard]; exact hW

/-- Two connected sums with equal merged products and distinct square values: one is a lift
word (the proof of `hasHamiltonianCycle_of_merge_ne` stopped before the Factor Group Lemma). -/
theorem liftWordAt_of_merge_ne [Fintype Q] {φ : G →* Q} (hker : φ.ker ≤ Subgroup.center G)
    {S : Set G} {u v u' v' : ℕ → G} {m n m' n' : ℕ} {a b a' b' : G}
    (h : IsMerge φ S u v m n a b) (h' : IsMerge φ S u' v' m' n' a' b')
    (hcard : Fintype.card Q = n + m) (hcard' : Fintype.card Q = n' + m')
    (hπ : walkProd u' m' * walkProd v' n' = walkProd u m * walkProd v n)
    (hne : a' * (v' 0)⁻¹ * b' * (u' 0)⁻¹ ≠ a * (v 0)⁻¹ * b * (u 0)⁻¹) : LiftWordAt φ S := by
  by_cases hW : walkProd (mergeWord a b u v m n) (n + m) = 1
  · refine liftWordAt_of_merge h' hcard' ?_
    rw [h'.voltage_central hker, hπ]
    rw [h.voltage_central hker] at hW
    intro hW'
    exact hne (mul_left_cancel (hW'.trans hW.symm))
  · exact liftWordAt_of_merge h hcard hW

/-- A connected sum with trivial merged product and square value `≠ 1` is a lift word. -/
theorem liftWordAt_of_merge_trivial [Fintype Q] {φ : G →* Q} (hker : φ.ker ≤ Subgroup.center G)
    {S : Set G} {u v : ℕ → G} {m n : ℕ} {a b : G} (h : IsMerge φ S u v m n a b)
    (hcard : Fintype.card Q = n + m) (hπ : walkProd u m * walkProd v n = 1)
    (hc : a * (v 0)⁻¹ * b * (u 0)⁻¹ ≠ 1) : LiftWordAt φ S := by
  refine liftWordAt_of_merge h hcard ?_
  rw [h.voltage_central hker, hπ, one_mul]
  exact hc

/-- **A parallel label at one vertex of a one-cycle labelling gives a lift word.** The switched
labelling has the same successor map; its voltage differs by `r (ℓ q)⁻¹ ≠ 1`. -/
theorem liftWordAt_of_parallel_label [Fintype Q] (φ : G →* Q) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center G) (S : Set G) (ℓ : Q → G)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc₀ : IsOneCycle (succMap φ ℓ)) (q : Q) (r : G)
    (hr : r ∈ S ∨ r⁻¹ ∈ S) (hφr : φ r = φ (ℓ q)) (hne : r ≠ ℓ q) : LiftWordAt φ S := by
  classical
  set s : Q → G := Function.surjInv hφ with hsdef
  have hs : ∀ q, φ (s q) = q := Function.surjInv_eq hφ
  by_cases hν : factorVolt φ s hs hker ℓ = 1
  · have hsucc : succMap φ (Function.update ℓ q r) = succMap φ ℓ := by
      funext q'
      by_cases h : q' = q
      · subst h
        simp only [succMap, Function.update_self, hφr]
      · simp only [succMap, Function.update_of_ne h]
    have hv := factorVolt_ladder φ s hs hker ℓ (Function.update ℓ q r) 1 (fun _ => q)
      (fun _ => r) (fun _ => rfl) (fun i j hi hj _ => by omega) (fun _ => by rw [hφr])
      (fun _ _ => by simp) (fun q' hq' => by rw [Function.update_of_ne (Ne.symm (hq' 0 one_pos))])
    refine liftWordAt_of_oneCycle φ hker S s hs (Function.update ℓ q r) ?_
      (by rw [hsucc]; exact hcyc₀) ?_
    · intro q'
      by_cases h : q' = q
      · subst h
        rw [Function.update_self]
        exact hr
      · rw [Function.update_of_ne h]
        exact hℓ q'
    · intro h1
      apply hne
      rw [h1, hν] at hv
      simp only [Subgroup.coe_one, one_mul, walkProd_succ, walkProd_zero] at hv
      exact mul_inv_eq_one.1 hv.symm
  · exact liftWordAt_of_oneCycle φ hker S s hs ℓ hℓ hcyc₀ hν

/-- **The collision law ends in a lift word** (the proof of `hasHamiltonianCycle_of_collision`
stopped before the Factor Group Lemma). -/
theorem liftWordAt_of_collision [Fintype Q] (φ : G →* Q)
    (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G) (S : Set G) (s : ℕ → Q)
    (hs : IsHamWord (φ '' S) s)
    {a b : G} (ha : a ∈ S ∨ a⁻¹ ∈ S) (hb : b ∈ S ∨ b⁻¹ ∈ S) (hab : a ≠ b) (hφab : φ a = φ b)
    (hess : φ a ∉ Subgroup.closure (φ '' S \ {φ a, (φ a)⁻¹})) :
    LiftWordAt φ S := by
  classical
  obtain ⟨ℓ, hℓ, hcyc, himg⟩ := exists_oneCycle_of_isHamWord φ S s hs
  obtain ⟨i, hi, hsi⟩ := exists_label_of_not_mem_closure (φ '' S) s hs (φ a) hess
  have hq := himg i hi
  rcases hsi with hsi | hsi
  · by_cases hla : ℓ ((succMap φ ℓ)^[i] 1) = a
    · exact liftWordAt_of_parallel_label φ hφ hker S ℓ hℓ hcyc _ b hb
        (by rw [hla, ← hφab]) (by rw [hla]; exact Ne.symm hab)
    · exact liftWordAt_of_parallel_label φ hφ hker S ℓ hℓ hcyc _ a ha
        (by rw [hq, hsi]) (Ne.symm hla)
  · have ha' : a⁻¹ ∈ S ∨ a⁻¹⁻¹ ∈ S := by rw [inv_inv]; exact ha.symm
    have hb' : b⁻¹ ∈ S ∨ b⁻¹⁻¹ ∈ S := by rw [inv_inv]; exact hb.symm
    by_cases hla : ℓ ((succMap φ ℓ)^[i] 1) = a⁻¹
    · exact liftWordAt_of_parallel_label φ hφ hker S ℓ hℓ hcyc _ b⁻¹ hb'
        (by rw [hla, map_inv, map_inv, hφab])
        (by rw [hla]; exact fun h => hab (inv_inj.1 h).symm)
    · exact liftWordAt_of_parallel_label φ hφ hker S ℓ hℓ hcyc _ a⁻¹ ha'
        (by rw [hq, hsi, map_inv]) (Ne.symm hla)

end Lift

/-- **A cycle and its reversal, one square, as a central lift.** -/
theorem centralLift_of_quotCycle_rev {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Finite P] (N : Subgroup P) (hNc : N ≤ Subgroup.center P)
    (hNp : Nat.card N = p) (S : Set (P × C2)) (T : Set P) (hTS : ∀ t ∈ T, (t, (1 : C2)) ∈ S)
    {U : ℕ → P} (hNn : N.Normal)
    (hU : IsQuotCycle (QuotientGroup.mk' N) T U (Nat.card (P ⧸ N))) (j : ℕ)
    {a b : P × C2} (ha : a ∈ S ∨ a⁻¹ ∈ S) (hb : b ∈ S ∨ b⁻¹ ∈ S) (ha2 : a.2 = zeta)
    (hb2 : b.2 = zeta) (hc : a.1 * U j * b.1 * (U 0)⁻¹ ∈ N)
    (hc1 : a.1 * U j * b.1 * (U 0)⁻¹ ≠ 1) :
    CentralLift P S := by
  classical
  let _ : Fintype (P ⧸ N) := Fintype.ofFinite _
  have hUc : walkProd U (Nat.card (P ⧸ N)) ∈ Subgroup.center P :=
    hNc ((QuotientGroup.eq_one_iff _).1 hU.close)
  obtain ⟨V, hV, hV0, hπ⟩ := hU.exists_rev_partner hUc j
  have hsq : a.1 * (V 0)⁻¹ * b.1 * (U 0)⁻¹ ∈ N := by rw [hV0, inv_inv]; exact hc
  have hM := isMerge_lift N S T hTS hU hV ha hb ha2 hb2 hsq
  have hcardQ : Fintype.card ((P ⧸ N) × C2) = Nat.card (P ⧸ N) + Nat.card (P ⧸ N) := by
    rw [card_prod_C2, Nat.card_eq_fintype_card]
    omega
  refine ⟨(P ⧸ N) × C2, inferInstance, inferInstance, quotProd N, quotProd_surjective N,
    ker_quotProd_le_center N hNc, by rw [card_ker_quotProd, hNp]; exact hp,
    liftWordAt_of_merge_trivial (ker_quotProd_le_center N hNc) hM hcardQ ?_ ?_⟩
  · rw [walkProd_lift, walkProd_lift, Prod.mk_mul_mk, hπ, mul_one]
    rfl
  · change a * ((V 0, (1 : C2)))⁻¹ * b * ((U 0, (1 : C2)))⁻¹ ≠ 1
    rw [odd_square_eq a b ha2 hb2]
    intro h
    apply hc1
    have h1 := congrArg Prod.fst h
    rw [hV0, inv_inv] at h1
    exact h1

/-- **Two cosets, two squares with distinct values, as a central lift.** -/
theorem centralLift_of_quotCycle_pair {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Finite P] (N : Subgroup P) (hNc : N ≤ Subgroup.center P)
    (hNp : Nat.card N = p) (S : Set (P × C2)) (T : Set P) (hTS : ∀ t ∈ T, (t, (1 : C2)) ∈ S)
    {U V : ℕ → P} (hNn : N.Normal)
    (hU : IsQuotCycle (QuotientGroup.mk' N) T U (Nat.card (P ⧸ N)))
    (hV : IsQuotCycle (QuotientGroup.mk' N) T V (Nat.card (P ⧸ N)))
    {a b a' b' : P × C2} (ha : a ∈ S ∨ a⁻¹ ∈ S) (hb : b ∈ S ∨ b⁻¹ ∈ S)
    (ha' : a' ∈ S ∨ a'⁻¹ ∈ S) (hb' : b' ∈ S ∨ b'⁻¹ ∈ S) (ha2 : a.2 = zeta) (hb2 : b.2 = zeta)
    (ha'2 : a'.2 = zeta) (hb'2 : b'.2 = zeta)
    (hc : a.1 * (V 0)⁻¹ * b.1 * (U 0)⁻¹ ∈ N) (hc' : a'.1 * (V 0)⁻¹ * b'.1 * (U 0)⁻¹ ∈ N)
    (hne : a'.1 * (V 0)⁻¹ * b'.1 * (U 0)⁻¹ ≠ a.1 * (V 0)⁻¹ * b.1 * (U 0)⁻¹) :
    CentralLift P S := by
  classical
  let _ : Fintype (P ⧸ N) := Fintype.ofFinite _
  have hM := isMerge_lift N S T hTS hU hV ha hb ha2 hb2 hc
  have hM' := isMerge_lift N S T hTS hU hV ha' hb' ha'2 hb'2 hc'
  have hcardQ : Fintype.card ((P ⧸ N) × C2) = Nat.card (P ⧸ N) + Nat.card (P ⧸ N) := by
    rw [card_prod_C2, Nat.card_eq_fintype_card]
    omega
  refine ⟨(P ⧸ N) × C2, inferInstance, inferInstance, quotProd N, quotProd_surjective N,
    ker_quotProd_le_center N hNc, by rw [card_ker_quotProd, hNp]; exact hp,
    liftWordAt_of_merge_ne (ker_quotProd_le_center N hNc) hM hM' hcardQ hcardQ rfl ?_⟩
  change a' * ((V 0, (1 : C2)))⁻¹ * b' * ((U 0, (1 : C2)))⁻¹ ≠
    a * ((V 0, (1 : C2)))⁻¹ * b * ((U 0, (1 : C2)))⁻¹
  rw [odd_square_eq a' b' ha'2 hb'2, odd_square_eq a b ha2 hb2]
  intro h
  exact hne (congrArg Prod.fst h)

/-- **Step "cut square" as a central lift.** -/
theorem centralLift_of_cut_square {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] (hP : IsPGroup p P)
    (N : Subgroup P) (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p)
    (S : Set (P × C2)) (T : Set P) (hTS : ∀ t ∈ T, (t, (1 : C2)) ∈ S) {σ : P} (hσ : σ ∈ T)
    (hgen : Subgroup.closure T ⊔ N = ⊤) (hcut : Subgroup.closure (T \ {σ}) ⊔ N ≠ ⊤)
    {a b : P × C2} (ha : a ∈ S ∨ a⁻¹ ∈ S) (hb : b ∈ S ∨ b⁻¹ ∈ S) (ha2 : a.2 = zeta)
    (hb2 : b.2 = zeta) (hc : a.1 * σ * b.1 * σ⁻¹ ∈ N) (hc1 : a.1 * σ * b.1 * σ⁻¹ ≠ 1) :
    CentralLift P S := by
  have hNn : N.Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_center_iff.1 (hNc hx) g, mul_inv_cancel_right]
    exact hx⟩
  obtain ⟨t, ht⟩ :=
    exists_quotCycle hp hP N T hσ hgen (three_le_card_quot_of_cut hp hp2 hP N _ hcut)
  obtain ⟨i, -, hi⟩ := ht.exists_label_of_ne_top le_rfl (map_closure_ne_top_of_cut N _ hcut)
  obtain ⟨U, hU, hU0⟩ := ht.exists_first hi
  refine centralLift_of_quotCycle_rev hp N hNc hNp S T hTS hNn hU 0 ha hb ha2 hb2 ?_ ?_
  · rw [hU0]; exact hc
  · rw [hU0]; exact hc1

/-- **⁺ as a central lift.** -/
theorem centralLift_of_two_cosets_plus {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] (hP : IsPGroup p P)
    (N : Subgroup P) (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p)
    (S : Set (P × C2)) (T : Set P) (hTS : ∀ t ∈ T, (t, (1 : C2)) ∈ S) {σ τ : P} (hσ : σ ∈ T)
    (hgen : Subgroup.closure T ⊔ N = ⊤) (hcutσ : Subgroup.closure (T \ {σ}) ⊔ N ≠ ⊤)
    (hcutτ : Subgroup.closure (T \ {τ}) ⊔ N ≠ ⊤)
    {a b a' b' : P × C2} (ha : a ∈ S ∨ a⁻¹ ∈ S) (hb : b ∈ S ∨ b⁻¹ ∈ S)
    (ha' : a' ∈ S ∨ a'⁻¹ ∈ S) (hb' : b' ∈ S ∨ b'⁻¹ ∈ S) (ha2 : a.2 = zeta) (hb2 : b.2 = zeta)
    (ha'2 : a'.2 = zeta) (hb'2 : b'.2 = zeta)
    (hc : a.1 * τ * b.1 * σ⁻¹ ∈ N) (hc' : a'.1 * τ * b'.1 * σ⁻¹ ∈ N)
    (hne : a'.1 * τ * b'.1 * σ⁻¹ ≠ a.1 * τ * b.1 * σ⁻¹) :
    CentralLift P S := by
  have hNn : N.Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_center_iff.1 (hNc hx) g, mul_inv_cancel_right]
    exact hx⟩
  obtain ⟨t, ht⟩ :=
    exists_quotCycle hp hP N T hσ hgen (three_le_card_quot_of_cut hp hp2 hP N _ hcutσ)
  obtain ⟨i, -, hi⟩ := ht.exists_label_of_ne_top le_rfl (map_closure_ne_top_of_cut N _ hcutσ)
  obtain ⟨U, hU, hU0⟩ := ht.exists_first hi
  obtain ⟨j, -, hj⟩ := hU.exists_label_of_ne_top le_rfl (map_closure_ne_top_of_cut N _ hcutτ)
  obtain ⟨V, hV, hV0⟩ := hU.exists_first (g := τ⁻¹) (hj.symm.imp (fun h => by rw [h])
    (fun h => by rw [h, inv_inv]))
  refine centralLift_of_quotCycle_pair hp N hNc hNp S T hTS hNn hU hV ha hb ha' hb'
    ha2 hb2 ha'2 hb'2 ?_ ?_ ?_
  · rw [hV0, hU0, inv_inv]; exact hc
  · rw [hV0, hU0, inv_inv]; exact hc'
  · rw [hV0, hU0, inv_inv]; exact hne

/-- **The collision class as a central lift** (through the induction hypothesis). -/
theorem centralLift_of_collisionConfig {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Fintype P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected)
    (h : CollisionConfig p P S) : CentralLift P S := by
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
  exact ⟨(P ⧸ N) × C2, inferInstance, inferInstance, φ, hφ, hker, hcardker ▸ hp,
    liftWordAt_of_collision φ hφ hker S s hs ha hb hab hφab hessQ⟩

/-- Without a central lift, the four configurations excluded by
`CollisionRemainder` fail. -/
theorem not_configs_of_not_centralLift {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type} [Group P]
    [Fintype P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) (hL : ¬ CentralLift P S) :
    ¬ CutSquareConfig p P S ∧ ¬ TwoCosetPlusConfig p P S ∧ ¬ ParallelLadderConfig P S ∧
      ¬ CollisionConfig p P S := by
  refine ⟨fun h => hL ?_, fun h => hL ?_, fun h => hL (centralLift_of_parallelLadderConfig S h),
    fun h => hL (centralLift_of_collisionConfig hp hP hIH S hconn h)⟩
  · obtain ⟨N, T, σ, a, b, hNc, hNp, hTS, hσ, hgen, hcut, ha, hb, ha2, hb2, hc, hc1⟩ := h
    exact centralLift_of_cut_square hp hp2 hP N hNc hNp S T hTS hσ hgen hcut ha hb ha2 hb2 hc hc1
  · obtain ⟨N, T, σ, τ, a, b, a', b', hNc, hNp, hTS, hσ, hgen, hcutσ, hcutτ, ha, hb, ha', hb',
      ha2, hb2, ha'2, hb'2, hc, hc', hne⟩ := h
    exact centralLift_of_two_cosets_plus hp hp2 hP N hNc hNp S T hTS hσ hgen hcutσ hcutτ
      ha hb ha' hb' ha2 hb2 ha'2 hb'2 hc hc' hne

/-- **The remainder without a central lift**: the clauses of `CollisionRemainder` with the four
negated configurations replaced by `¬ CentralLift P S`. -/
def NoLiftRemainder : Prop :=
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
        ¬ CentralLift P S →
        HasHamiltonianCycle (mulCayley S)

/-- `CollisionRemainder` from the remainder without a central lift. -/
theorem collisionRemainder_of_noLiftRemainder (h : NoLiftRemainder) : CollisionRemainder := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD _ _ _ _
  by_cases hL : CentralLift P S
  · exact hasHamiltonianCycle_of_centralLift S h3 hL
  · exact h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hL

/-- The remainder without a central lift from `CollisionRemainder` (by
`not_configs_of_not_centralLift`). -/
theorem noLiftRemainder_of_collisionRemainder (h : CollisionRemainder) : NoLiftRemainder := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD hL
  obtain ⟨hC, hT, hPL, hK⟩ := not_configs_of_not_centralLift hp hp2 hP hIH S hconn hL
  exact h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hC hT hPL hK

/-- **`Statement` is equivalent to its remainder without a central lift.** -/
theorem statement_iff_noLiftRemainder : Statement ↔ NoLiftRemainder :=
  statement_iff_collisionRemainder.trans
    ⟨noLiftRemainder_of_collisionRemainder, collisionRemainder_of_noLiftRemainder⟩

end CayleyPGroupTimesTwo
