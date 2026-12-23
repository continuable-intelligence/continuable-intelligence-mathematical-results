import CayleyPGroupTimesTwo.Central

set_option autoImplicit false

/-!
# Even generators with central projection

For an odd prime `p`, a finite `p`-group `P` and `S ⊆ P × ℤ₂` with `mulCayley S` connected:

* `hasHamiltonianCycle_of_central_snake_even` (prism lemma, even number of cosets; every finite
  group): a central `s ∈ S`, `s ≠ 1`, `|G| = n |s|` with `n` even, and a path through `n` distinct
  cosets of `⟨s⟩` give a Hamiltonian cycle (columns `x i * s ^ j`, `j ≥ 1`, alternately up and
  down, return along the spine `j = 0`). Mirror of `hasHamiltonianCycle_of_central_snake`.
* `hasHamiltonianCycle_of_central_even`: if `(t, 1) ∈ S` with `1 ≠ t ∈ Z(P)`, then
  `mulCayley S` has a Hamiltonian cycle, given the induction hypothesis "every connected Cayley
  graph on `Q × ℤ₂` with at least three vertices is Hamiltonian, for every `p`-group `Q` with
  `|Q| < |P|`". The hypothesis is the form of the strong induction on `|P|` that
  `statement_of_residual` runs; it is discharged there, never assumed.
* `odd_orderOf_of_isPGroup`, `three_le_card_of_isPGroup`: small facts on odd `p`-groups.

Every statement is uniform in `p` and `P`; no group, set or cycle is inspected case by case.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **Prism lemma, even number of cosets (snake along the cosets).** Let `s ∈ S` be central with
`s ≠ 1` in a finite group `G`, `|G| = n · |s|` with `n` even, `n ≥ 2`, and let
`x 0, ..., x (n - 1)` be a path of `mulCayley S` through `n` distinct left cosets of `⟨s⟩`. Then
`mulCayley S` has a Hamiltonian cycle: column `i` is `x i * s ^ j`, `j = 1, ..., |s| - 1`,
traversed up for even `i` and down for odd `i`; `n` even makes the last column end at `j = 1`,
and the return runs along the spine `j = 0` (`i = n - 1, ..., 0`). -/
theorem hasHamiltonianCycle_of_central_snake_even {G : Type} [Group G] [Fintype G]
    [DecidableEq G] (S : Set G) {s : G} (hsS : s ∈ S) (hcen : ∀ g, g * s = s * g) (hs1 : s ≠ 1)
    (n : ℕ) (hn : 2 ≤ n) (hne : Even n) (hcard : Fintype.card G = n * orderOf s) (x : ℕ → G)
    (hstep : ∀ i, i + 1 < n → (x i)⁻¹ * x (i + 1) ∈ S ∨ ((x i)⁻¹ * x (i + 1))⁻¹ ∈ S)
    (hdist : ∀ i i', i < n → i' < n → (x i)⁻¹ * x i' ∈ Subgroup.zpowers s → i = i') :
    HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨k, hkdef⟩ : ∃ k, orderOf s = k := ⟨_, rfl⟩
  rw [hkdef] at hcard
  have hk0 : 0 < k := hkdef ▸ orderOf_pos s
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : k = 1 := by omega
    rw [hk1, orderOf_eq_one_iff] at hkdef
    exact hs1 hkdef
  have hne2 : n % 2 = 0 := Nat.even_iff.1 hne
  obtain ⟨r, hrdef⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  obtain ⟨K, hKdef⟩ : ∃ K, K = n * r := ⟨_, rfl⟩
  have hnk : n * k = K + n := by rw [hKdef, hrdef]; ring
  have hK2 : 2 ≤ K := by rw [hKdef]; nlinarith
  have hpow : ∀ j g, g * s ^ j = s ^ j * g := fun j g =>
    ((show Commute g s from hcen g).pow_right j).eq
  -- the two kinds of edges
  have hadjX : ∀ i j, i + 1 < n → (mulCayley S).Adj (x i * s ^ j) (x (i + 1) * s ^ j) := by
    intro i j hi
    have hne : (x i)⁻¹ * x (i + 1) ≠ 1 := fun h => by
      have := hdist i (i + 1) (by omega) hi (h ▸ Subgroup.one_mem _)
      omega
    have h1 := adj_mul_label (x i * s ^ j) _ (hstep i hi) hne
    have he : x i * s ^ j * ((x i)⁻¹ * x (i + 1)) = x (i + 1) * s ^ j := by
      rw [mul_assoc, ← hpow j, ← mul_assoc, mul_inv_cancel_left]
    rwa [he] at h1
  have hadjS : ∀ i j, (mulCayley S).Adj (x i * s ^ j) (x i * s ^ (j + 1)) := by
    intro i j
    have h1 := adj_mul_label (x i * s ^ j) s (Or.inl hsS) hs1
    rwa [mul_assoc, ← pow_succ] at h1
  -- vertex injectivity
  have hvinj : ∀ i i' j j', i < n → i' < n → j < k → j' < k →
      x i * s ^ j = x i' * s ^ j' → i = i' ∧ j = j' := by
    intro i i' j j' hi hi' hj hj' h
    have hq : (x i)⁻¹ * x i' = s ^ j * (s ^ j')⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
    have hii : i = i' := hdist i i' hi hi' (by
      rw [hq]
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers s) _)
        (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers s) _)))
    subst hii
    have h2 := (pow_inj_mod).1 (mul_left_cancel h)
    rw [hkdef, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2
    exact ⟨rfl, h2⟩
  -- the snake
  let g : ℕ → G := fun m =>
    if m < K then
      (if (m / r) % 2 = 0 then x (m / r) * s ^ (m % r + 1) else x (m / r) * s ^ (r - m % r))
    else x (n - 1 - (m - K)) * s ^ 0
  have hgE : ∀ m, m < K → (m / r) % 2 = 0 → g m = x (m / r) * s ^ (m % r + 1) :=
    fun m hm he => by simp only [g, if_pos hm, if_pos he]
  have hgO : ∀ m, m < K → (m / r) % 2 = 1 → g m = x (m / r) * s ^ (r - m % r) :=
    fun m hm ho => by simp only [g, if_pos hm, if_neg (show ¬ (m / r) % 2 = 0 by omega)]
  have hgS : ∀ m, K ≤ m → g m = x (n - 1 - (m - K)) * s ^ 0 :=
    fun m hm => by simp only [g, if_neg (show ¬ m < K by omega)]
  have hdivK : ∀ m, m < K → m / r < n := fun m hm =>
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [hKdef] at hm; exact hm)
  have hmodr : ∀ m, m % r < r := fun m => Nat.mod_lt _ (by omega)
  have hdm : ∀ m, r * (m / r) + m % r = m := fun m => Nat.div_add_mod m r
  refine hasHamiltonianCycle_of_cyclic _ (fun m => g (m % (n * k))) (by rw [hcard]; nlinarith)
    ?_ ?_ ?_
  · simp only [hcard, Nat.mod_self, Nat.zero_mod]
  · intro m m' hm hm' hgm
    rw [hcard] at hm hm'
    simp only [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm'] at hgm
    rcases lt_or_ge m K with h1 | h1 <;> rcases lt_or_ge m' K with h2 | h2
    · have hq := hdivK m h1
      have hq' := hdivK m' h2
      have hm1 := hmodr m
      have hm1' := hmodr m'
      rcases Nat.mod_two_eq_zero_or_one (m / r) with he | he <;>
        rcases Nat.mod_two_eq_zero_or_one (m' / r) with he' | he'
      · rw [hgE m h1 he, hgE m' h2 he'] at hgm
        obtain ⟨hi, hj⟩ := hvinj _ _ _ _ hq hq' (by omega) (by omega) hgm
        rw [← hdm m, ← hdm m', hi, show m % r = m' % r by omega]
      · rw [hgE m h1 he, hgO m' h2 he'] at hgm
        obtain ⟨hi, -⟩ := hvinj _ _ _ _ hq hq' (by omega) (by omega) hgm
        omega
      · rw [hgO m h1 he, hgE m' h2 he'] at hgm
        obtain ⟨hi, -⟩ := hvinj _ _ _ _ hq hq' (by omega) (by omega) hgm
        omega
      · rw [hgO m h1 he, hgO m' h2 he'] at hgm
        obtain ⟨hi, hj⟩ := hvinj _ _ _ _ hq hq' (by omega) (by omega) hgm
        rw [← hdm m, ← hdm m', hi, show m % r = m' % r by omega]
    · have hq := hdivK m h1
      have hm1 := hmodr m
      rcases Nat.mod_two_eq_zero_or_one (m / r) with he | he
      · rw [hgE m h1 he, hgS m' h2] at hgm
        obtain ⟨-, hj⟩ := hvinj _ _ _ _ hq (by omega) (by omega) (by omega) hgm
        omega
      · rw [hgO m h1 he, hgS m' h2] at hgm
        obtain ⟨-, hj⟩ := hvinj _ _ _ _ hq (by omega) (by omega) (by omega) hgm
        omega
    · have hq' := hdivK m' h2
      have hm1' := hmodr m'
      rcases Nat.mod_two_eq_zero_or_one (m' / r) with he | he
      · rw [hgS m h1, hgE m' h2 he] at hgm
        obtain ⟨-, hj⟩ := hvinj _ _ _ _ (by omega) hq' (by omega) (by omega) hgm
        omega
      · rw [hgS m h1, hgO m' h2 he] at hgm
        obtain ⟨-, hj⟩ := hvinj _ _ _ _ (by omega) hq' (by omega) (by omega) hgm
        omega
    · rw [hgS m h1, hgS m' h2] at hgm
      obtain ⟨hi, -⟩ := hvinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) hgm
      omega
  · intro m hm
    rw [hcard] at hm
    simp only [Nat.mod_eq_of_lt hm]
    rcases lt_or_ge (m + 1) K with h1 | h1
    · -- inside the columns
      rw [Nat.mod_eq_of_lt (by omega)]
      obtain ⟨q, hqdef⟩ : ∃ q, m / r = q := ⟨_, rfl⟩
      obtain ⟨ρ, hρdef⟩ : ∃ ρ, m % r = ρ := ⟨_, rfl⟩
      have hρ : ρ < r := hρdef ▸ hmodr m
      have hdmm : r * q + ρ = m := by rw [← hqdef, ← hρdef]; exact hdm m
      rcases lt_or_eq_of_le (show ρ + 1 ≤ r by omega) with h2 | h2
      · obtain ⟨hq1, hρ1⟩ := div_mod_of_eq (m := m + 1) (r := r) (q := q) (ρ := ρ + 1)
          (by omega) h2 (by omega)
        rcases Nat.mod_two_eq_zero_or_one q with he | he
        · rw [hgE m (by omega) (by rw [hqdef]; exact he), hgE (m + 1) h1 (by rw [hq1]; exact he),
            hq1, hρ1, hqdef, hρdef]
          exact hadjS _ _
        · rw [hgO m (by omega) (by rw [hqdef]; exact he), hgO (m + 1) h1 (by rw [hq1]; exact he),
            hq1, hρ1, hqdef, hρdef]
          have := hadjS q (r - (ρ + 1))
          rw [show r - (ρ + 1) + 1 = r - ρ by omega] at this
          exact this.symm
      · obtain ⟨hq1, hρ1⟩ := div_mod_of_eq (m := m + 1) (r := r) (q := q + 1) (ρ := 0)
          (by omega) (by omega) (by rw [mul_add, mul_one]; omega)
        have hqn : q + 1 < n := by
          have := hdivK (m + 1) h1
          rw [hq1] at this
          exact this
        rcases Nat.mod_two_eq_zero_or_one q with he | he
        · rw [hgE m (by omega) (by rw [hqdef]; exact he), hgO (m + 1) h1 (by rw [hq1]; omega),
            hq1, hρ1, hqdef, hρdef, show ρ + 1 = r by omega, Nat.sub_zero]
          exact hadjX _ _ hqn
        · rw [hgO m (by omega) (by rw [hqdef]; exact he), hgE (m + 1) h1 (by rw [hq1]; omega),
            hq1, hρ1, hqdef, hρdef, show r - ρ = 1 by omega]
          exact hadjX _ _ hqn
    · rcases eq_or_lt_of_le h1 with h1 | h1
      · -- from the last column to the spine
        rw [Nat.mod_eq_of_lt (by omega)]
        obtain ⟨hq1, hρ1⟩ := div_mod_of_eq (m := m) (r := r) (q := n - 1) (ρ := r - 1)
          (by omega) (by omega) (by
            have : r * (n - 1) + r = K := by
              rw [hKdef, mul_comm n r, ← Nat.mul_succ]
              congr 1
              omega
            omega)
        have hodd : (m / r) % 2 = 1 := by
          rw [hq1]
          omega
        rw [hgO m (by omega) hodd, hgS (m + 1) (by omega), hq1, hρ1,
          show r - (r - 1) = 1 by omega, show m + 1 - K = 0 by omega, Nat.sub_zero]
        exact (hadjS (n - 1) 0).symm
      · rcases lt_or_ge (m + 1) (n * k) with h3 | h3
        · -- back along the spine
          rw [Nat.mod_eq_of_lt h3, hgS m (by omega), hgS (m + 1) (by omega)]
          have := hadjX (n - 1 - (m + 1 - K)) 0 (by omega)
          rw [show n - 1 - (m + 1 - K) + 1 = n - 1 - (m - K) by omega] at this
          exact this.symm
        · -- closing edge `x 0 → x 0 * s`
          have hm' : m + 1 = n * k := by omega
          rw [hm', Nat.mod_self, hgS m (by omega), hgE 0 (by omega) (by simp),
            show n - 1 - (m - K) = 0 by omega, Nat.zero_div, Nat.zero_mod]
          exact hadjS 0 0

/-- The order of an element of a finite group of odd prime-power order is odd. -/
theorem odd_orderOf_of_isPGroup {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type} [Group P]
    (hP : IsPGroup p P) (t : P) : Odd (orderOf t) := by
  obtain ⟨b, hb⟩ := hP t
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hb)
  rw [hc]
  exact (hp.odd_of_ne_two hp2).pow

/-- A nontrivial finite group of odd prime-power order has at least three elements. -/
theorem three_le_card_of_isPGroup {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type} [Group P]
    [Fintype P] (hP : IsPGroup p P) (h3 : 3 ≤ Fintype.card (P × C2)) : 3 ≤ Fintype.card P := by
  have : Fact p.Prime := ⟨hp⟩
  rw [card_prod_C2] at h3
  obtain ⟨a, ha⟩ := hP.exists_card_eq
  rw [Nat.card_eq_fintype_card] at ha
  have hodd : Odd (Fintype.card P) := by rw [ha]; exact (hp.odd_of_ne_two hp2).pow
  obtain ⟨b, hb⟩ := hodd
  omega

/-- **Even central label.** For an odd prime `p` and a finite `p`-group `P`, if `S ⊆ P × ℤ₂`
gives a connected Cayley graph and contains an even element `(t, 1)` with `1 ≠ t` in the center
of `P`, and every connected Cayley graph with at least three vertices on `Q × ℤ₂` has a
Hamiltonian cycle for every `p`-group `Q` smaller than `P` (the induction hypothesis of the
strong induction on `|P|` in `statement_of_residual`), then `mulCayley S` has a Hamiltonian
cycle. The element `s = (t, 1)` is central of odd order `|t|`; the quotient by `⟨s⟩` is
`(P / ⟨t⟩) × ℤ₂`, of even order `n`, whose Hamiltonian cycle (or, for `P = ⟨t⟩`, its single
edge) lifts to a path through `n` cosets of `⟨s⟩`, and `hasHamiltonianCycle_of_central_snake_even`
closes it. -/
theorem hasHamiltonianCycle_of_central_even {p : ℕ} {P : Type} [Group P] [Fintype P]
    [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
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
        (hIH (P ⧸ Subgroup.zpowers t) hQp hlt h3Q (φ '' S)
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

end CayleyPGroupTimesTwo
