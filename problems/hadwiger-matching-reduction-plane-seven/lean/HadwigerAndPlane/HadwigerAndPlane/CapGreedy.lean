import HadwigerAndPlane.CapCount

set_option autoImplicit false

/-!
# Greedy energy law for direction pairs of `capGraph S`

Pairs `{x, x + d}` with directions in a set `D` of outer directions are added one at a time. Two
pairs `{x, x + d}` and `{y, y + e}` are disjoint iff `y ∉ {x, x + d, x + e, x + d + e}`, and they
fail to touch in `capGraph S` iff `x + y` lies in the plane set `capPlanes S d e`, whose sizes sum
over `e` to `|S ∩ (S + d)| ^ 2`. The new direction is the one of least conflict mass, the new base
lies outside the forbidden translates; the step works while `k (B + 4 |D|) ≤ |V| |D|`.

* `sum_card_capPlanes`: `∑ e, |capPlanes S d e| = |T_d| * |T_d|`, `T_d = S ∩ (S + d)`.
* `le_cm_of_directions`: `|T_d| ^ 2 ≤ B` on `D` and `k (B + 4 |D|) ≤ |V| |D|` give
  `k ≤ cm (capGraph S)`; no cap hypothesis is used.
* `two_pow_le_eight_mul_cm_of_sq_le`: `|V| = 2 ^ n`, `4 |S| + 4 ≤ 2 ^ n` and
  `|S| ^ 2 ≤ 2 ^ (n / 2) * 2 ^ (n - 1)` give `2 ^ n ≤ 8 cm` (Markov over the outer directions
  with `|T_d| ≤ 2 ^ (n / 2)`).
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- `a + b + b = a` over `ZMod 2`. -/
theorem add_add_cancel_two (a b : V) : a + b + b = a := by
  rw [add_assoc, add_self_zmod_two, add_zero]

/-- The planes of `S` in directions `d, e`: base points `a` with
`a, a + d, a + e, a + d + e ∈ S`. -/
def capPlanes [DecidableEq V] (S : Finset V) (d e : V) : Finset V :=
  S.filter fun a => a + d ∈ S ∧ a + e ∈ S ∧ a + d + e ∈ S

omit [Module (ZMod 2) V] in
theorem capPlanes_eq [DecidableEq V] (S : Finset V) (d e : V) :
    capPlanes S d e = (S.filter fun s => s + d ∈ S).filter
      fun a => a + e ∈ S.filter fun s => s + d ∈ S := by
  ext a
  simp only [capPlanes, mem_filter, add_right_comm a e d]
  tauto

omit [Module (ZMod 2) V] in
theorem capPlanes_comm [DecidableEq V] (S : Finset V) (d e : V) :
    capPlanes S d e = capPlanes S e d := by
  ext a
  simp only [capPlanes, mem_filter, add_right_comm a d e]
  tauto

/-- The conflict mass of one direction: `∑ e, |capPlanes S d e| = |T_d| * |T_d|`. -/
theorem sum_card_capPlanes [Fintype V] [DecidableEq V] (S : Finset V) (d : V) :
    ∑ e : V, (capPlanes S d e).card =
      (S.filter fun s => s + d ∈ S).card * (S.filter fun s => s + d ∈ S).card := by
  simp only [capPlanes_eq]
  exact sum_card_filter_add_mem _

/-- A family of direction pairs `p = (x, d)` standing for `{x, x + d}`: directions in `D`,
any two pairs disjoint and touching (the plane condition). -/
def IsPairFamily [DecidableEq V] (S D : Finset V) (P : Finset (V × V)) : Prop :=
  (∀ p ∈ P, p.2 ∈ D) ∧
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    q.1 ∉ ({p.1, p.1 + p.2, p.1 + q.2, p.1 + p.2 + q.2} : Finset V) ∧
      p.1 + q.1 ∉ capPlanes S p.2 q.2

/-- The disjointness condition read from the other pair. -/
theorem notMem_quad_symm [DecidableEq V] {x y d e : V}
    (h : x ∉ ({y, y + d, y + e, y + d + e} : Finset V)) :
    y ∉ ({x, x + e, x + d, x + e + d} : Finset V) := by
  intro hy
  apply h
  simp only [mem_insert, mem_singleton] at hy ⊢
  rcases hy with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl (add_add_cancel_two x e).symm))
  · exact Or.inr (Or.inl (add_add_cancel_two x d).symm)
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [add_add_cancel_two, add_add_cancel_two]

/-- Greedy step: a family of `i` pairs with `i (B + 4 |D|) < |V| |D|` extends by one pair. -/
theorem exists_insert_pairFamily [Fintype V] [DecidableEq V] {S D : Finset V} {B : ℕ}
    {P : Finset (V × V)} (hP : IsPairFamily S D P) (hDne : D.Nonempty)
    (hB : ∀ d ∈ D,
      (S.filter fun s => s + d ∈ S).card * (S.filter fun s => s + d ∈ S).card ≤ B)
    (hlt : P.card * B + 4 * P.card * D.card < Fintype.card V * D.card) :
    ∃ q, q ∉ P ∧ IsPairFamily S D (insert q P) := by
  obtain ⟨e, heD, hemin⟩ :=
    exists_min_image D (fun e => ∑ p ∈ P, (capPlanes S p.2 e).card) hDne
  have hsum : ∑ e' ∈ D, ∑ p ∈ P, (capPlanes S p.2 e').card ≤ P.card * B := by
    calc ∑ e' ∈ D, ∑ p ∈ P, (capPlanes S p.2 e').card
        ≤ ∑ e' : V, ∑ p ∈ P, (capPlanes S p.2 e').card := sum_le_sum_of_subset (subset_univ D)
      _ = ∑ p ∈ P, ∑ e' : V, (capPlanes S p.2 e').card := sum_comm
      _ = ∑ p ∈ P, (S.filter fun s => s + p.2 ∈ S).card *
            (S.filter fun s => s + p.2 ∈ S).card :=
          sum_congr rfl fun p _ => sum_card_capPlanes S p.2
      _ ≤ ∑ _p ∈ P, B := sum_le_sum fun p hp => hB p.2 (hP.1 p hp)
      _ = P.card * B := by rw [sum_const, smul_eq_mul]
  have hmin : D.card * ∑ p ∈ P, (capPlanes S p.2 e).card ≤
      ∑ e' ∈ D, ∑ p ∈ P, (capPlanes S p.2 e').card := by
    calc D.card * ∑ p ∈ P, (capPlanes S p.2 e).card
        = ∑ _e' ∈ D, ∑ p ∈ P, (capPlanes S p.2 e).card := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ e' ∈ D, ∑ p ∈ P, (capPlanes S p.2 e').card := sum_le_sum fun e' he' => hemin e' he'
  have hcard4 : ∀ a b c d : V, ({a, b, c, d} : Finset V).card ≤ 4 := by
    intro a b c d
    have h1 := card_insert_le a ({b, c, d} : Finset V)
    have h2 := card_insert_le b ({c, d} : Finset V)
    have h3 := card_insert_le c ({d} : Finset V)
    rw [card_singleton] at h3
    omega
  have hFb : (P.biUnion fun p => (capPlanes S p.2 e).image (fun a => a + p.1) ∪
      ({p.1, p.1 + p.2, p.1 + e, p.1 + p.2 + e} : Finset V)).card ≤
      ∑ p ∈ P, (capPlanes S p.2 e).card + 4 * P.card := by
    calc (P.biUnion fun p => (capPlanes S p.2 e).image (fun a => a + p.1) ∪
          ({p.1, p.1 + p.2, p.1 + e, p.1 + p.2 + e} : Finset V)).card
        ≤ ∑ p ∈ P, ((capPlanes S p.2 e).image (fun a => a + p.1) ∪
          ({p.1, p.1 + p.2, p.1 + e, p.1 + p.2 + e} : Finset V)).card := card_biUnion_le
      _ ≤ ∑ p ∈ P, ((capPlanes S p.2 e).card + 4) := sum_le_sum fun p _ =>
          (card_union_le _ _).trans (Nat.add_le_add card_image_le (hcard4 _ _ _ _))
      _ = ∑ p ∈ P, (capPlanes S p.2 e).card + 4 * P.card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  have hFblt : (P.biUnion fun p => (capPlanes S p.2 e).image (fun a => a + p.1) ∪
      ({p.1, p.1 + p.2, p.1 + e, p.1 + p.2 + e} : Finset V)).card < (univ : Finset V).card := by
    rw [card_univ]
    by_contra hge
    rw [not_lt] at hge
    have h := Nat.mul_le_mul_right D.card (hge.trans hFb)
    nlinarith [hmin, hsum, hlt, h]
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card hFblt
  have key : ∀ p ∈ P, x ∉ ({p.1, p.1 + p.2, p.1 + e, p.1 + p.2 + e} : Finset V) ∧
      p.1 + x ∉ capPlanes S p.2 e := by
    intro p hp
    refine ⟨fun h => hx (mem_biUnion.2 ⟨p, hp, mem_union_right _ h⟩), fun h => hx ?_⟩
    refine mem_biUnion.2 ⟨p, hp, mem_union_left _ (mem_image.2 ⟨p.1 + x, h, ?_⟩)⟩
    rw [add_comm p.1 x, add_add_cancel_two]
  refine ⟨(x, e), fun hq => hx (mem_biUnion.2 ⟨(x, e), hq, mem_union_right _
    (mem_insert_self _ _)⟩), fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · rcases mem_insert.1 hp with rfl | hp
    · exact heD
    · exact hP.1 p hp
  · rcases mem_insert.1 hp with rfl | hp' <;> rcases mem_insert.1 hq with rfl | hq'
    · exact absurd rfl hpq
    · obtain ⟨h1, h2⟩ := key q hq'
      refine ⟨notMem_quad_symm h1, ?_⟩
      rwa [capPlanes_comm, add_comm]
    · exact key p hp'
    · exact hP.2 p hp' q hq' hpq

/-- A pair family is a touching matching of `capGraph S`. -/
theorem le_cm_of_pairFamily [Finite V] [DecidableEq V] {S D : Finset V} {P : Finset (V × V)}
    (hD : ∀ d ∈ D, d ≠ 0 ∧ d ∉ S) (hP : IsPairFamily S D P) :
    P.card ≤ connectedMatchingNumber (capGraph S) := by
  have hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      Disjoint ({p.1, p.1 + p.2} : Finset V) {q.1, q.1 + q.2} := by
    intro p hp q hq hpq
    refine disjoint_left.2 fun z hzp hzq => (hP.2 p hp q hq hpq).1 ?_
    simp only [mem_insert, mem_singleton] at hzp hzq ⊢
    rcases hzp with rfl | rfl <;> rcases hzq with h | h
    · exact Or.inl h.symm
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [h, add_add_cancel_two]
    · exact Or.inr (Or.inl h.symm)
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [h, add_add_cancel_two]
  refine card_le_connectedMatchingNumber_of_family P (fun p => ({p.1, p.1 + p.2} : Finset V))
    (fun p hp => card_pair (ne_add_of_ne_zero (hD p.2 (hP.1 p hp)).1 p.1)) (fun p hp => ?_)
    hdisj (fun p hp q hq hpq => ?_)
  · rw [coe_pair]
    exact SimpleGraph.isClique_pair.2 fun h => ⟨h, by
      rw [add_add_self_left]; exact (hD p.2 (hP.1 p hp)).2⟩
  · have hd := hdisj p hp q hq hpq
    have hne : ∀ v ∈ ({p.1, p.1 + p.2} : Finset V), ∀ w ∈ ({q.1, q.1 + q.2} : Finset V),
        v ≠ w := fun v hv w hw hvw => disjoint_left.1 hd hv (hvw ▸ hw)
    have hT := (hP.2 p hp q hq hpq).2
    simp only [capPlanes, mem_filter, not_and_or] at hT
    have hp1 : p.1 ∈ ({p.1, p.1 + p.2} : Finset V) := mem_insert_self _ _
    have hp2 : p.1 + p.2 ∈ ({p.1, p.1 + p.2} : Finset V) :=
      mem_insert_of_mem (mem_singleton_self _)
    have hq1 : q.1 ∈ ({q.1, q.1 + q.2} : Finset V) := mem_insert_self _ _
    have hq2 : q.1 + q.2 ∈ ({q.1, q.1 + q.2} : Finset V) :=
      mem_insert_of_mem (mem_singleton_self _)
    rcases hT with h | h | h | h
    · exact ⟨p.1, hp1, q.1, hq1, hne _ hp1 _ hq1, h⟩
    · refine ⟨p.1 + p.2, hp2, q.1, hq1, hne _ hp2 _ hq1, ?_⟩
      rwa [add_right_comm]
    · refine ⟨p.1, hp1, q.1 + q.2, hq2, hne _ hp1 _ hq2, ?_⟩
      rwa [← add_assoc]
    · refine ⟨p.1 + p.2, hp2, q.1 + q.2, hq2, hne _ hp2 _ hq2, ?_⟩
      have e : p.1 + p.2 + (q.1 + q.2) = p.1 + q.1 + p.2 + q.2 := by abel
      rwa [e]

/-- Greedy energy law: directions `D` (outer, nonempty) with `|T_d| ^ 2 ≤ B` and
`k (B + 4 |D|) ≤ |V| |D|` give a touching matching of `k` direction pairs. -/
theorem le_cm_of_directions [Fintype V] [DecidableEq V] {S D : Finset V} {B k : ℕ}
    (hD : ∀ d ∈ D, d ≠ 0 ∧ d ∉ S) (hDne : D.Nonempty)
    (hB : ∀ d ∈ D,
      (S.filter fun s => s + d ∈ S).card * (S.filter fun s => s + d ∈ S).card ≤ B)
    (hk : k * (B + 4 * D.card) ≤ Fintype.card V * D.card) :
    k ≤ connectedMatchingNumber (capGraph S) := by
  have hstep : ∀ i, i ≤ k → ∃ P : Finset (V × V), IsPairFamily S D P ∧ P.card = i := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨∅, ⟨fun p hp => absurd hp (notMem_empty p),
        fun p hp => absurd hp (notMem_empty p)⟩, card_empty⟩
    | succ i ih =>
      intro hi
      obtain ⟨P, hP, hPc⟩ := ih (Nat.le_of_succ_le hi)
      have hDpos : 0 < D.card := card_pos.2 hDne
      have hlt : P.card * B + 4 * P.card * D.card < Fintype.card V * D.card := by
        rw [hPc]
        nlinarith [Nat.mul_le_mul_right (B + 4 * D.card) hi, hk, hDpos]
      obtain ⟨q, hqP, hq⟩ := exists_insert_pairFamily hP hDne hB hlt
      exact ⟨insert q P, hq, by rw [card_insert_of_notMem hqP, hPc]⟩
  obtain ⟨P, hP, hPc⟩ := hstep k le_rfl
  exact hPc ▸ le_cm_of_pairFamily hD hP

/-- Markov form of the greedy law: `|V| = 2 ^ n`, `4 |S| + 4 ≤ 2 ^ n` and
`|S| * |S| ≤ 2 ^ (n / 2) * 2 ^ (n - 1)` give `2 ^ n ≤ 8 cm`. At most `2 ^ (n - 1) - 1` outer
directions have `|T_d| > 2 ^ (n / 2)` (their masses sum to at most `|S| * |S|`), so at least
`2 ^ (n - 2)` outer directions have `|T_d| ^ 2 ≤ 2 ^ n`, and `le_cm_of_directions` runs to
`k = 2 ^ (n - 3)`. -/
theorem two_pow_le_eight_mul_cm_of_sq_le [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : 3 ≤ n) (hS4 : 4 * S.card + 4 ≤ 2 ^ n)
    (hSq : S.card * S.card ≤ 2 ^ (n / 2) * 2 ^ (n - 1)) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  rw [e1] at hSq
  have p8 : (2 : ℕ) ^ (m + 3) = 8 * 2 ^ m := by ring
  have p4 : (2 : ℕ) ^ (m + 2) = 4 * 2 ^ m := by ring
  have ha : 0 < 2 ^ m := by positivity
  rw [p4] at hSq
  have hββ : 2 ^ ((m + 3) / 2) * 2 ^ ((m + 3) / 2) ≤ 8 * 2 ^ m := by
    rw [← pow_add, ← p8]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  set β := 2 ^ ((m + 3) / 2) with hβ
  set O := (univ : Finset V).filter fun d => d ≠ 0 ∧ d ∉ S with hO
  set D := O.filter fun d => (S.filter fun s => s + d ∈ S).card ≤ β with hDdef
  set Bad := O.filter fun d => ¬ (S.filter fun s => s + d ∈ S).card ≤ β with hBad
  have hsplit : D.card + Bad.card = O.card := card_filter_add_card_filter_not _
  have hOc : Fintype.card V ≤ O.card + 1 + S.card := by
    have hsub : (univ : Finset V) ⊆ O ∪ insert 0 S := by
      intro d _
      by_cases h0 : d = 0
      · exact mem_union_right _ (h0 ▸ mem_insert_self _ _)
      · by_cases hS : d ∈ S
        · exact mem_union_right _ (mem_insert_of_mem hS)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h0, hS⟩)
    have h1 := card_le_card hsub
    rw [card_univ] at h1
    have h2 := card_union_le O (insert 0 S)
    have h3 := card_insert_le (0 : V) S
    omega
  have hBadc : (β + 1) * Bad.card ≤ S.card * S.card := by
    calc (β + 1) * Bad.card = ∑ _d ∈ Bad, (β + 1) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ d ∈ Bad, (S.filter fun s => s + d ∈ S).card := sum_le_sum fun d hd => by
          have := (mem_filter.1 hd).2
          omega
      _ ≤ ∑ d : V, (S.filter fun s => s + d ∈ S).card := sum_le_sum_of_subset (subset_univ _)
      _ = S.card * S.card := sum_card_filter_add_mem S
  have hBadlt : Bad.card < 4 * 2 ^ m := by
    by_contra hge
    rw [not_lt] at hge
    have h := Nat.mul_le_mul_left (β + 1) hge
    nlinarith [hBadc, hSq, ha, h]
  have hD2 : 2 * 2 ^ m ≤ D.card := by
    rw [p8] at hV hS4
    rw [hV] at hOc
    generalize 2 ^ m = a at *
    omega
  have hDne : D.Nonempty := card_pos.1 (by omega)
  have hD : ∀ d ∈ D, d ≠ 0 ∧ d ∉ S := fun d hd => (mem_filter.1 (mem_filter.1 hd).1).2
  have hB : ∀ d ∈ D,
      (S.filter fun s => s + d ∈ S).card * (S.filter fun s => s + d ∈ S).card ≤ β * β :=
    fun d hd => Nat.mul_le_mul (mem_filter.1 hd).2 (mem_filter.1 hd).2
  have hk : 2 ^ m * (β * β + 4 * D.card) ≤ Fintype.card V * D.card := by
    rw [hV, p8]
    nlinarith [Nat.mul_le_mul_left (2 ^ m) hββ, Nat.mul_le_mul_left (4 * 2 ^ m) hD2]
  have hcm := le_cm_of_directions hD hDne hB hk
  rw [p8]
  exact Nat.mul_le_mul_left 8 hcm

end HadwigerAndPlane
