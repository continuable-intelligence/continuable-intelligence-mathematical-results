import CayleyPGroupTimesTwo.Witte

set_option autoImplicit false

/-!
# Odd generators with central projection

For an odd prime `p`, a finite `p`-group `P` and `S ⊆ P × ℤ₂` with `mulCayley S` connected:

* `hasHamiltonianCycle_of_central_snake` (prism lemma, every finite group): a central `s ∈ S` of
  even order `k`, `|G| = n k`, `n ≥ 2`, and a path through `n` distinct cosets of `⟨s⟩` give a
  Hamiltonian cycle (rows `x i * s ^ j` traversed alternately, return along `i = 0`).
* `hasHamiltonianCycle_of_central_odd`: if `(t, ζ) ∈ S` with `t ∈ Z(P)`, then
  `mulCayley S` has a Hamiltonian cycle (quotient `P / ⟨t⟩` through `main_pgroup`). For `t = 1`
  this is (`z ∈ S`).
* `exists_odd_of_connected`, `hamiltonian_of_commGroup`: `Statement` for commutative `P`.

Every statement is uniform in `p` and `P`; no group, set or cycle is inspected case by case.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- Conjugation by a central element is trivial on quotients `a⁻¹ b`. -/
theorem mul_central_inv_mul {G : Type} [Group G] {c : G} (hc : ∀ g, g * c = c * g) (a b : G) :
    (a * c)⁻¹ * (b * c) = a⁻¹ * b := by
  calc (a * c)⁻¹ * (b * c) = c⁻¹ * ((a⁻¹ * b) * c) := by group
    _ = c⁻¹ * (c * (a⁻¹ * b)) := by rw [hc]
    _ = a⁻¹ * b := by group

/-- Division with remainder by `r > 0`, read off a decomposition `m = r q + ρ`, `ρ < r`. -/
theorem div_mod_of_eq {m r q ρ : ℕ} (hr : 0 < r) (hρ : ρ < r) (hm : m = r * q + ρ) :
    m / r = q ∧ m % r = ρ :=
  (Nat.div_mod_unique hr).2 ⟨by rw [hm]; ring, hρ⟩

/-- **Prism lemma (snake).** Let `s ∈ S` be central of even order `k` in a finite group `G`,
`|G| = n k` with `n ≥ 2`, and let `x 0, ..., x (n - 1)` be a path of `mulCayley S` through `n`
distinct left cosets of `⟨s⟩` (consecutive quotients `(x i)⁻¹ x (i+1)` in `S ∪ S⁻¹`). Then
`mulCayley S` has a Hamiltonian cycle: the vertices `x i * s ^ j` are traversed row by row
(`j = 0, ..., k - 1`, row `j` along `i = 1, ..., n - 1`, alternating direction), then back along
the spine `i = 0` (`j = k - 1, ..., 0`); `k` even makes the last row end at `i = 1`. -/
theorem hasHamiltonianCycle_of_central_snake {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) {s : G} (hsS : s ∈ S) (hcen : ∀ g, g * s = s * g) (hk : Even (orderOf s))
    (n : ℕ) (hn : 2 ≤ n) (hcard : Fintype.card G = n * orderOf s) (x : ℕ → G)
    (hstep : ∀ i, i + 1 < n → (x i)⁻¹ * x (i + 1) ∈ S ∨ ((x i)⁻¹ * x (i + 1))⁻¹ ∈ S)
    (hdist : ∀ i i', i < n → i' < n → (x i)⁻¹ * x i' ∈ Subgroup.zpowers s → i = i') :
    HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨k, hkdef⟩ : ∃ k, orderOf s = k := ⟨_, rfl⟩
  rw [hkdef] at hk hcard
  have hk0 : 0 < k := hkdef ▸ orderOf_pos s
  have hke : k % 2 = 0 := Nat.even_iff.1 hk
  have hk2 : 2 ≤ k := by omega
  have hs1 : s ≠ 1 := fun h => by rw [h, orderOf_one] at hkdef; omega
  obtain ⟨r, hrdef⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  obtain ⟨K, hKdef⟩ : ∃ K, K = k * r := ⟨_, rfl⟩
  have hnk : n * k = K + k := by rw [hKdef, hrdef]; ring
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
      (if (m / r) % 2 = 0 then x (m % r + 1) * s ^ (m / r) else x (r - m % r) * s ^ (m / r))
    else x 0 * s ^ (k - 1 - (m - K))
  have hgE : ∀ m, m < K → (m / r) % 2 = 0 → g m = x (m % r + 1) * s ^ (m / r) :=
    fun m hm he => by simp only [g, if_pos hm, if_pos he]
  have hgO : ∀ m, m < K → (m / r) % 2 = 1 → g m = x (r - m % r) * s ^ (m / r) :=
    fun m hm ho => by simp only [g, if_pos hm, if_neg (show ¬ (m / r) % 2 = 0 by omega)]
  have hgS : ∀ m, K ≤ m → g m = x 0 * s ^ (k - 1 - (m - K)) :=
    fun m hm => by simp only [g, if_neg (show ¬ m < K by omega)]
  have hdivK : ∀ m, m < K → m / r < k := fun m hm =>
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
      rcases Nat.mod_two_eq_zero_or_one (m / r) with he | he <;>
        rcases Nat.mod_two_eq_zero_or_one (m' / r) with he' | he'
      · rw [hgE m h1 he, hgE m' h2 he'] at hgm
        obtain ⟨hi, hj⟩ := hvinj _ _ _ _ (by have := hmodr m; omega)
          (by have := hmodr m'; omega) hq hq' hgm
        rw [← hdm m, ← hdm m', hj, show m % r = m' % r by omega]
      · rw [hgE m h1 he, hgO m' h2 he'] at hgm
        obtain ⟨-, hj⟩ := hvinj _ _ _ _ (by have := hmodr m; omega) (by omega) hq hq' hgm
        omega
      · rw [hgO m h1 he, hgE m' h2 he'] at hgm
        obtain ⟨-, hj⟩ := hvinj _ _ _ _ (by omega) (by have := hmodr m'; omega) hq hq' hgm
        omega
      · rw [hgO m h1 he, hgO m' h2 he'] at hgm
        obtain ⟨hi, hj⟩ := hvinj _ _ _ _ (by omega) (by omega) hq hq' hgm
        have := hmodr m
        have := hmodr m'
        rw [← hdm m, ← hdm m', hj, show m % r = m' % r by omega]
    · have hq := hdivK m h1
      rcases Nat.mod_two_eq_zero_or_one (m / r) with he | he
      · rw [hgE m h1 he, hgS m' h2] at hgm
        obtain ⟨hi, -⟩ := hvinj _ _ _ _ (by have := hmodr m; omega) (by omega) hq
          (by omega) hgm
        omega
      · rw [hgO m h1 he, hgS m' h2] at hgm
        obtain ⟨hi, -⟩ := hvinj _ _ _ _ (by omega) (by omega) hq (by omega) hgm
        have := hmodr m
        omega
    · have hq' := hdivK m' h2
      rcases Nat.mod_two_eq_zero_or_one (m' / r) with he | he
      · rw [hgS m h1, hgE m' h2 he] at hgm
        obtain ⟨hi, -⟩ := hvinj _ _ _ _ (by omega) (by have := hmodr m'; omega) (by omega)
          hq' hgm
        omega
      · rw [hgS m h1, hgO m' h2 he] at hgm
        obtain ⟨hi, -⟩ := hvinj _ _ _ _ (by omega) (by omega) (by omega) hq' hgm
        have := hmodr m'
        omega
    · rw [hgS m h1, hgS m' h2] at hgm
      obtain ⟨-, hj⟩ := hvinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) hgm
      omega
  · intro m hm
    rw [hcard] at hm
    simp only [Nat.mod_eq_of_lt hm]
    rcases lt_or_ge (m + 1) K with h1 | h1
    · -- inside the rows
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
          exact hadjX _ _ (by omega)
        · rw [hgO m (by omega) (by rw [hqdef]; exact he), hgO (m + 1) h1 (by rw [hq1]; exact he),
            hq1, hρ1, hqdef, hρdef]
          have := hadjX (r - (ρ + 1)) q (by omega)
          rw [show r - (ρ + 1) + 1 = r - ρ by omega] at this
          exact this.symm
      · obtain ⟨hq1, hρ1⟩ := div_mod_of_eq (m := m + 1) (r := r) (q := q + 1) (ρ := 0)
          (by omega) (by omega) (by rw [mul_add, mul_one]; omega)
        rcases Nat.mod_two_eq_zero_or_one q with he | he
        · rw [hgE m (by omega) (by rw [hqdef]; exact he), hgO (m + 1) h1 (by rw [hq1]; omega),
            hq1, hρ1, hqdef, hρdef, show ρ + 1 = r by omega, Nat.sub_zero]
          exact hadjS _ _
        · rw [hgO m (by omega) (by rw [hqdef]; exact he), hgE (m + 1) h1 (by rw [hq1]; omega),
            hq1, hρ1, hqdef, hρdef, show r - ρ = 1 by omega]
          exact hadjS _ _
    · rcases eq_or_lt_of_le h1 with h1 | h1
      · -- from the last row to the spine
        rw [Nat.mod_eq_of_lt (by omega)]
        have hrk : r * (k - 1) + r = K := by
          rw [hKdef, mul_comm k r, ← Nat.mul_succ]
          congr 1
          omega
        obtain ⟨hq1, hρ1⟩ := div_mod_of_eq (m := m) (r := r) (q := k - 1) (ρ := r - 1)
          (by omega) (by omega) (by omega)
        have hodd : (m / r) % 2 = 1 := by
          rw [hq1]
          omega
        rw [hgO m (by omega) hodd, hgS (m + 1) (by omega), hq1, hρ1,
          show r - (r - 1) = 1 by omega, show m + 1 - K = 0 by omega, Nat.sub_zero]
        exact (hadjX 0 (k - 1) (by omega)).symm
      · rcases lt_or_ge (m + 1) (n * k) with h3 | h3
        · -- down the spine
          rw [Nat.mod_eq_of_lt h3, hgS m (by omega), hgS (m + 1) (by omega)]
          have := hadjS 0 (k - 1 - (m + 1 - K))
          rw [show k - 1 - (m + 1 - K) + 1 = k - 1 - (m - K) by omega] at this
          exact this.symm
        · -- closing edge `x 0 → x 1`
          have hm' : m + 1 = n * k := by omega
          rw [hm', Nat.mod_self, hgS m (by omega), hgE 0 (by omega) (by simp),
            show k - 1 - (m - K) = 0 by omega, Nat.zero_div, Nat.zero_mod]
          exact hadjX 0 0 (by omega)

/-- **K, central odd label.** For an odd prime `p` and a finite `p`-group `P`, if `S ⊆ P × ℤ₂`
gives a connected Cayley graph and contains an odd element `(t, ζ)` with `t` in the center of
`P`, then `mulCayley S` has a Hamiltonian cycle. The element `s = (t, ζ)` is central of order
`2 |t|`; the quotient `P / ⟨t⟩` is a `p`-group whose Cayley graph has a Hamiltonian cycle
(`main_pgroup`), and the prism lemma `hasHamiltonianCycle_of_central_snake` lifts its path.
For `t = 1` this is. -/
theorem hasHamiltonianCycle_of_central_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P) (h3 : 3 ≤ Fintype.card (P × C2))
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) {t : P} (ht : t ∈ Subgroup.center P)
    (htS : (t, zeta) ∈ S) : HasHamiltonianCycle (mulCayley S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hcenP : ∀ g : P, g * t = t * g := fun g => Subgroup.mem_center_iff.1 ht g
  have hcen : ∀ g : P × C2, g * (t, zeta) = (t, zeta) * g := fun g =>
    Prod.ext (hcenP g.1) (mul_comm _ _)
  -- the order of `(t, ζ)`
  have htodd : Odd (orderOf t) := by
    obtain ⟨b, hb⟩ := hP t
    obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hb)
    rw [hc]
    exact (hp.odd_of_ne_two hp2).pow
  have hord : orderOf ((t, zeta) : P × C2) = 2 * orderOf t := by
    rw [Prod.orderOf_mk, orderOf_C2_of_ne_one zeta_ne_one,
      Nat.Coprime.lcm_eq_mul (Nat.coprime_two_right.2 htodd), mul_comm]
  -- the quotient `Q = P / ⟨t⟩`
  have hnormal : (Subgroup.zpowers t).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [((show Commute g t from hcenP g).zpow_right k).eq, mul_inv_cancel_right]
    exact hn⟩
  let φ : P × C2 →* P ⧸ Subgroup.zpowers t :=
    (QuotientGroup.mk' (Subgroup.zpowers t)).comp (MonoidHom.fst P C2)
  have hφs : φ (t, zeta) = 1 :=
    (QuotientGroup.eq_one_iff t).2 (Subgroup.mem_zpowers t)
  have hφsurj : Function.Surjective φ := fun q => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨(y, 1), rfl⟩
  set n := Nat.card (P ⧸ Subgroup.zpowers t) with hndef
  have hcardG : Fintype.card (P × C2) = n * orderOf ((t, zeta) : P × C2) := by
    rw [card_prod_C2, hord, ← Nat.card_eq_fintype_card,
      Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers t), Nat.card_zpowers]
    ring
  have hn1 : 1 ≤ n := Nat.card_pos
  rcases eq_or_lt_of_le hn1 with hn | hn
  · -- `P = ⟨t⟩`: the powers of `(t, ζ)` form the Hamiltonian cycle
    rw [← hn, one_mul] at hcardG
    refine hasHamiltonianCycle_of_isHamWord (s := fun _ => (t, zeta))
      ⟨fun _ _ => Or.inl htS, by rw [walkProd_const, hcardG, pow_orderOf_eq_one], ?_⟩ h3
    intro i j hi hj h
    rw [walkProd_const, walkProd_const] at h
    have h2 := (pow_inj_mod).1 h
    rw [hcardG] at hi hj
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  -- `|Q| ≥ 3`: a Hamiltonian label word of `Cay(Q; φ(S))` by Witte's theorem
  let _inst : Fintype (P ⧸ Subgroup.zpowers t) := Fintype.ofFinite _
  have hQp : IsPGroup p (P ⧸ Subgroup.zpowers t) := hP.to_quotient _
  have h3Q : 3 ≤ Fintype.card (P ⧸ Subgroup.zpowers t) := by
    rw [← Nat.card_eq_fintype_card]
    obtain ⟨a, ha⟩ := hQp.exists_card_eq
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [← hndef, pow_zero] at ha
      omega
    have := Nat.le_self_pow ha0 p
    have := hp.two_le
    rw [ha]
    omega
  have hconnQ : (mulCayley (φ '' S)).Connected := by
    rw [connected_iff_closure_eq_top, ← MonoidHom.map_closure,
      (connected_iff_closure_eq_top S).1 hconn, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.2 hφsurj
  obtain ⟨u, hu⟩ := exists_isHamWord_of_hasHamiltonianCycle
    (main_pgroup p hp _ hQp h3Q (φ '' S) hconnQ)
  have hcardQ : Fintype.card (P ⧸ Subgroup.zpowers t) = n := by
    rw [hndef, Nat.card_eq_fintype_card]
  -- lifted labels
  have hlift : ∀ i, ∃ l : P × C2, i < n → (l ∈ S ∨ l⁻¹ ∈ S) ∧ φ l = u i := by
    intro i
    by_cases hi : i < n
    · rcases hu.mem i (by rwa [hcardQ]) with ⟨y, hy, hφy⟩ | ⟨y, hy, hφy⟩
      · exact ⟨y, fun _ => ⟨Or.inl hy, hφy⟩⟩
      · exact ⟨y⁻¹, fun _ => ⟨Or.inr (by rwa [inv_inv]), by rw [map_inv, hφy, inv_inv]⟩⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose l hl using hlift
  have hφx : ∀ i, i ≤ n → φ (walkProd l i) = walkProd u i := fun i hi => by
    rw [map_walkProd]
    exact walkProd_congr fun j hj => (hl j (by omega)).2
  refine hasHamiltonianCycle_of_central_snake S htS hcen ⟨orderOf t, by rw [hord]; ring⟩ n
    (by omega) hcardG (walkProd l) (fun i hi => ?_) (fun i i' hi hi' hmem => ?_)
  · rw [walkProd_succ, inv_mul_cancel_left]
    exact (hl i (by omega)).1
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
    have h1 : φ (walkProd l i) = φ (walkProd l i') := by
      have h2 := congrArg φ hk
      rw [map_zpow, hφs, one_zpow, map_mul, map_inv, eq_comm, inv_mul_eq_one] at h2
      exact h2
    rw [hφx i hi.le, hφx i' hi'.le] at h1
    exact hu.inj i i' (by rwa [hcardQ]) (by rwa [hcardQ]) h1

/-- A connected Cayley graph on `P × ℤ₂` has an odd generator. -/
theorem exists_odd_of_connected {P : Type} [Group P] (S : Set (P × C2))
    (hconn : (mulCayley S).Connected) : ∃ x ∈ S, x.2 = zeta := by
  by_contra h
  push Not at h
  have hle : Subgroup.closure S ≤ (MonoidHom.snd P C2).ker := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases C2_eq_one_or_zeta x.2 with h1 | h1
    · exact h1
    · exact absurd h1 (h x hx)
  have hz : ((1 : P), zeta) ∈ (MonoidHom.snd P C2).ker :=
    hle ((connected_iff_closure_eq_top S).1 hconn ▸ Subgroup.mem_top _)
  exact zeta_ne_one hz

/-- **`Statement` for commutative `P`** (through the proof: every odd generator is central). For
an odd prime `p` and a finite commutative `p`-group `P`, every connected Cayley graph on `P × ℤ₂`
with at least three vertices has a Hamiltonian cycle. -/
theorem hamiltonian_of_commGroup (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (P : Type) [CommGroup P]
    [Fintype P] [DecidableEq P] (hP : IsPGroup p P) (h3 : 3 ≤ Fintype.card (P × C2)) :
    AllCayleyHamiltonian (P × C2) := by
  intro S hconn
  obtain ⟨⟨t, c⟩, hx, hc⟩ := exists_odd_of_connected S hconn
  simp only at hc
  subst hc
  exact hasHamiltonianCycle_of_central_odd hp hp2 hP h3 S hconn
    (Subgroup.mem_center_iff.2 fun g => mul_comm g t) hx

end CayleyPGroupTimesTwo
