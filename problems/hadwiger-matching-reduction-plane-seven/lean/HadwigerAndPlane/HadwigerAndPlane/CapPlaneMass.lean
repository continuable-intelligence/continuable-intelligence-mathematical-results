import HadwigerAndPlane.CapPlaneCount
import HadwigerAndPlane.CapGreedy
import HadwigerAndPlane.CapSeventeen

set_option autoImplicit false

/-!
# The plane mass of a set of directions, the choice of the subgroup, and Markov's threshold

For `S : Finset V` in a finite
ZMod 2-module `V`, `T_e = {s ∈ S | s + e ∈ S}`,
`P(d, f) = {w ∈ S | w + d ∈ S, w + f ∈ S, w + d + f ∈ S}` and, for a subgroup `K`,
`D_K = {e ∉ K ∪ S | K ∩ T_e = ∅}`.

* `sum_card_plane_le_mul`: `∑_{d ∈ D} |P(d, f)| ≤ |T_f|²` for every set `D`.
* `exists_directions_of_plane_mass`: a nonempty `D` with `|T_e|² ≤ M` on `D` carries a
  sequence `d 0, d 1, …` in `D` with `|D| ∑_{b < a} |P(d a, d b)| ≤ a M` (least mass first).
* `mul_card_le_cm_of_plane_mass`: `K` closed under `+`, a nonempty `D ⊆ D_K` with
  `|T_e|² ≤ M` on `D` and `(r - 1)(4 |D| + M) |K| < |D| |V|` give `r |K| ≤ cm (capGraph S)`.
* `card_le_eight_mul_cm_of_mass_le_four`: `|V| = 8 r |K|` and `|T_e|² ≤ 4 |D|` on a nonempty
  `D ⊆ D_K` give `|V| ≤ 8 cm`; at index sixteen `|T_e|² ≤ M < 12 |D|` suffices
  (`card_le_eight_mul_cm_of_mass_sixteen`).
* `mem_directions_of_subset`, `mem_directions_zero_iff`, `exists_mass_iff_outer`: `D_K`
  shrinks as `K` grows and `D_{0}` is the set of outer directions, so the premise at any `K` is
  the premise at `K = {0}` (`two_pow_le_eight_mul_cm_of_mass_outer`).
* `two_pow_le_eight_mul_cm_of_markov`: for every `β ≥ 1`,
  `(β + 1)(β² + 4 |S| + 4) + 4 |S|² ≤ 4 (β + 1) 2 ^ n` gives `2 ^ n ≤ 8 cm`.
* `exists_mass_of_lt`, `markov_of_lt`: the necessary conditions of a set with `8 cm < |V|`;
  `mass_le_of_thick`: if `12 |V| ≤ |T_e|²` on `D`, no instance of the plane-mass law with
  `16 |K| ≤ |V|` fires on `D`.
* `capBound_of_admission`: the bound for every cap follows from the bound on the complete caps of
  the section class that pass both tests.

No enumeration: a double count, the choice of a minimiser, and Markov's inequality on one
threshold.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The plane mass through one direction: for every set `D`,
`∑_{d ∈ D} |P(d, f)| ≤ |T_f|²` (the planes of `(d, f)` are those of `(f, d)`, and their sizes
sum over all `d` to `|T_f|²`). -/
theorem sum_card_plane_le_mul [Finite V] [DecidableEq V] (S D : Finset V) (f : V) :
    ∑ d ∈ D, (S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S).card ≤
      (S.filter fun s => s + f ∈ S).card * (S.filter fun s => s + f ∈ S).card := by
  have := Fintype.ofFinite V
  calc ∑ d ∈ D, (S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S).card
      = ∑ d ∈ D, (capPlanes S f d).card :=
        sum_congr rfl fun d _ => by rw [capPlanes_comm S f d]; rfl
    _ ≤ ∑ d : V, (capPlanes S f d).card := sum_le_sum_of_subset (subset_univ D)
    _ = _ := sum_card_capPlanes S f

/-- One step of the least-mass choice: a nonempty `D` and directions `d b` (`b ∈ B`) with
`|T_(d b)|² ≤ M` give `e ∈ D` with `|D| ∑_{b ∈ B} |P(e, d b)| ≤ |B| M`. -/
theorem exists_direction_of_plane_mass [Finite V] [DecidableEq V] {ι : Type} {S D : Finset V}
    {B : Finset ι} {d : ι → V} {M : ℕ} (hDne : D.Nonempty)
    (hM : ∀ b ∈ B,
      (S.filter fun s => s + d b ∈ S).card * (S.filter fun s => s + d b ∈ S).card ≤ M) :
    ∃ e ∈ D, D.card * ∑ b ∈ B,
      (S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S).card ≤ B.card * M := by
  obtain ⟨e, heD, hemin⟩ := exists_min_image D (fun e => ∑ b ∈ B,
    (S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S).card) hDne
  refine ⟨e, heD, ?_⟩
  calc D.card * ∑ b ∈ B, (S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S).card
      = ∑ _e' ∈ D, ∑ b ∈ B,
          (S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S).card := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ e' ∈ D, ∑ b ∈ B,
          (S.filter fun w => w + e' ∈ S ∧ w + d b ∈ S ∧ w + e' + d b ∈ S).card :=
        sum_le_sum fun e' he' => hemin e' he'
    _ = ∑ b ∈ B, ∑ e' ∈ D,
          (S.filter fun w => w + e' ∈ S ∧ w + d b ∈ S ∧ w + e' + d b ∈ S).card := sum_comm
    _ ≤ ∑ _b ∈ B, M :=
        sum_le_sum fun b hb => (sum_card_plane_le_mul S D (d b)).trans (hM b hb)
    _ = B.card * M := by rw [sum_const, smul_eq_mul]

/-- The least-mass sequence: a nonempty `D` with `|T_e|² ≤ M` on `D` carries, for every `r`,
a sequence `d` with `d a ∈ D` and `|D| ∑_{b < a} |P(d a, d b)| ≤ a M` for every `a < r`. -/
theorem exists_directions_of_plane_mass [Finite V] [DecidableEq V] {S D : Finset V} {M : ℕ}
    (hDne : D.Nonempty)
    (hM : ∀ e ∈ D, (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card ≤ M)
    (r : ℕ) :
    ∃ d : ℕ → V, ∀ a < r, d a ∈ D ∧ D.card * ∑ b ∈ range a,
      (S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧ w + d a + d b ∈ S).card ≤ a * M := by
  induction r with
  | zero => exact ⟨fun _ => 0, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ r ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨e, heD, he⟩ := exists_direction_of_plane_mass (B := range r) (d := d) (M := M) hDne
      (fun b hb => hM (d b) (hd b (mem_range.1 hb)).1)
    obtain ⟨d', hagree, hr⟩ : ∃ d' : ℕ → V, (∀ i < r, d' i = d i) ∧ d' r = e :=
      ⟨fun i => if i = r then e else d i, fun i hi => if_neg (by omega), if_pos rfl⟩
    have hsum : ∀ a ≤ r, ∀ x : V, ∑ b ∈ range a,
        (S.filter fun w => w + x ∈ S ∧ w + d' b ∈ S ∧ w + x + d' b ∈ S).card =
        ∑ b ∈ range a, (S.filter fun w => w + x ∈ S ∧ w + d b ∈ S ∧ w + x + d b ∈ S).card := by
      intro a ha x
      refine sum_congr rfl fun b hb => ?_
      rw [hagree b (by rw [mem_range] at hb; omega)]
    refine ⟨d', fun a ha => ?_⟩
    by_cases har : a < r
    · rw [hagree a har, hsum a har.le (d a)]
      exact hd a har
    · have har' : a = r := by omega
      rw [har', hr, hsum r le_rfl e]
      rw [card_range] at he
      exact ⟨heD, he⟩

/-- The plane-mass law on one subgroup: `K` closed under `+`, a nonempty `D` of directions
`e ∉ S ∪ K` with `K ∩ T_e = ∅` and `|T_e|² ≤ M`, and `(r - 1)(4 |D| + M) |K| < |D| |V|` give
`r |K| ≤ cm (capGraph S)`. -/
theorem mul_card_le_cm_of_plane_mass [Fintype V] [DecidableEq V] {S K D : Finset V} {M r : ℕ}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hDne : D.Nonempty)
    (hD : ∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hM : ∀ e ∈ D, (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card ≤ M)
    (hcount : (r - 1) * (4 * D.card + M) * K.card < D.card * Fintype.card V) :
    r * K.card ≤ connectedMatchingNumber (capGraph S) := by
  obtain ⟨d, hd⟩ := exists_directions_of_plane_mass hDne hM r
  refine mul_card_le_cm_of_plane_count hKadd (fun a ha => (hD _ (hd a ha).1).1)
    (fun a ha => (hD _ (hd a ha).1).2.1) (fun a ha => (hD _ (hd a ha).1).2.2) fun a ha => ?_
  have hg := (hd a ha).2
  have har : a ≤ r - 1 := by omega
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  generalize (∑ b ∈ range a,
    (S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧ w + d a + d b ∈ S).card) = Q at hg ⊢
  have h0 := Nat.mul_le_mul_right (4 * D.card + M) har
  have h1 : D.card * (a * 4 + Q) ≤ (r - 1) * (4 * D.card + M) := by nlinarith
  have h2 : D.card * ((a * 4 + Q) * K.card) < D.card * Fintype.card V := by
    calc D.card * ((a * 4 + Q) * K.card) = D.card * (a * 4 + Q) * K.card := by ring
      _ ≤ (r - 1) * (4 * D.card + M) * K.card := Nat.mul_le_mul_right _ h1
      _ < D.card * Fintype.card V := hcount
  exact Nat.lt_of_mul_lt_mul_left h2

/-- The plane-mass law at the scale of the bound: `|V| ≤ 8 r |K|` turns it into `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_plane_mass [Fintype V] [DecidableEq V] {S K D : Finset V}
    {M r : ℕ} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hDne : D.Nonempty)
    (hD : ∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hM : ∀ e ∈ D, (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card ≤ M)
    (hcount : (r - 1) * (4 * D.card + M) * K.card < D.card * Fintype.card V)
    (hr : Fintype.card V ≤ 8 * (r * K.card)) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h := mul_card_le_cm_of_plane_mass hKadd hDne hD hM hcount
  omega

/-- The plane-mass law with constant four: `|V| = 8 r |K|` and `|T_e|² ≤ 4 |D|` on a nonempty
`D ⊆ D_K` give `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_mass_le_four [Fintype V] [DecidableEq V] {S K D : Finset V}
    {r : ℕ} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hDne : D.Nonempty)
    (hD : ∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hmass : ∀ e ∈ D,
      (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card ≤ 4 * D.card)
    (hV : Fintype.card V = 8 * r * K.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨0⟩
  have hpos : 0 < D.card := card_pos.2 hDne
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at hV
      omega
    · omega⟩
  have hK : 0 < K.card := by
    rcases Nat.eq_zero_or_pos K.card with h | h
    · rw [h] at hV
      omega
    · exact h
  refine card_le_eight_mul_cm_of_plane_mass (r := q + 1) hKadd hDne hD hmass ?_ ?_
  · rw [hV, Nat.add_sub_cancel]
    nlinarith [Nat.mul_pos hpos hK]
  · rw [hV]
    exact le_of_eq (by ring)

/-- The plane-mass law at index sixteen: `|V| = 16 |K|` and `|T_e|² ≤ M < 12 |D|` on a nonempty
`D ⊆ D_K` give `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_mass_sixteen [Fintype V] [DecidableEq V] {S K D : Finset V}
    {M : ℕ} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hDne : D.Nonempty)
    (hD : ∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hM : ∀ e ∈ D, (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card ≤ M)
    (hM12 : M < 12 * D.card) (hV : Fintype.card V = 16 * K.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨0⟩
  have hK : 0 < K.card := by omega
  refine card_le_eight_mul_cm_of_plane_mass (r := 2) hKadd hDne hD hM ?_ (by omega)
  rw [hV]
  have h16 : 4 * D.card + M < D.card * 16 := by omega
  have := Nat.mul_lt_mul_of_pos_right h16 hK
  calc (2 - 1) * (4 * D.card + M) * K.card = (4 * D.card + M) * K.card := by ring
    _ < D.card * 16 * K.card := this
    _ = D.card * (16 * K.card) := by ring

omit [Module (ZMod 2) V] in
/-- `D_K` shrinks as `K` grows: `K ⊆ L` and `e ∈ D_L` give `e ∈ D_K`. -/
theorem mem_directions_of_subset {S K L : Finset V} {e : V} (hKL : K ⊆ L)
    (he : e ∉ S ∧ e ∉ L ∧ ∀ u ∈ L, ¬ (u ∈ S ∧ u + e ∈ S)) :
    e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S) :=
  ⟨he.1, fun h => he.2.1 (hKL h), fun u hu => he.2.2 u (hKL hu)⟩

omit [Module (ZMod 2) V] in
/-- `D_{0}` is the set of outer directions. -/
theorem mem_directions_zero_iff {S : Finset V} {e : V} :
    (e ∉ S ∧ e ∉ ({0} : Finset V) ∧ ∀ u ∈ ({0} : Finset V), ¬ (u ∈ S ∧ u + e ∈ S)) ↔
      e ≠ 0 ∧ e ∉ S := by
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨fun h => h2 (by rw [h]; exact mem_singleton_self 0), h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun h => h1 (mem_singleton.1 h), fun u hu h => h2 ?_⟩
    rw [mem_singleton.1 hu, zero_add] at h
    exact h.2

omit [Module (ZMod 2) V] in
/-- The premise of the plane-mass law with constant four at any subgroup is the premise at
`K = {0}`: some `K` closed under `+` with `0 ∈ K` carries a nonempty `D ⊆ D_K` with
`|T_e|² ≤ 4 |D|` on `D` iff some nonempty set of outer directions does. -/
theorem exists_mass_iff_outer [DecidableEq V] {S : Finset V} :
    (∃ K D : Finset V, (0 : V) ∈ K ∧ (∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) ∧ D.Nonempty ∧
      (∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S)) ∧
      ∀ e ∈ D, (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card ≤
        4 * D.card) ↔
    ∃ D : Finset V, D.Nonempty ∧ (∀ e ∈ D, e ≠ 0 ∧ e ∉ S) ∧
      ∀ e ∈ D, (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card ≤
        4 * D.card := by
  constructor
  · rintro ⟨K, D, hK0, -, hDne, hD, hm⟩
    exact ⟨D, hDne, fun e he => mem_directions_zero_iff.1
      (mem_directions_of_subset (singleton_subset_iff.2 hK0) (hD e he)), hm⟩
  · rintro ⟨D, hDne, hD, hm⟩
    refine ⟨{0}, D, mem_singleton_self 0, fun x hx z hz => ?_, hDne,
      fun e he => mem_directions_zero_iff.2 (hD e he), hm⟩
    rw [mem_singleton.1 hx, mem_singleton.1 hz, add_zero]
    exact mem_singleton_self 0

/-- The plane-mass law at `K = {0}`: `|V| = 2 ^ n`, `n ≥ 3` and a nonempty set `D` of outer
directions with `|T_e|² ≤ 4 |D|` on `D` give `2 ^ n ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_mass_outer [Fintype V] [DecidableEq V] {S D : Finset V}
    {n : ℕ} (hV : Fintype.card V = 2 ^ n) (hn : 3 ≤ n) (hDne : D.Nonempty)
    (hD : ∀ e ∈ D, e ≠ 0 ∧ e ∉ S)
    (hmass : ∀ e ∈ D,
      (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card ≤ 4 * D.card) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h8 : 2 ^ n = 8 * 2 ^ (n - 3) * ({0} : Finset V).card := by
    rw [card_singleton, mul_one, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add,
      Nat.add_sub_cancel' hn]
  rw [← hV] at h8 ⊢
  refine card_le_eight_mul_cm_of_mass_le_four (fun x hx z hz => ?_) hDne
    (fun e he => mem_directions_zero_iff.2 (hD e he)) hmass h8
  rw [mem_singleton.1 hx, mem_singleton.1 hz, add_zero]
  exact mem_singleton_self 0

/-- Markov's inequality on one threshold `β ≥ 1`: `|V| = 2 ^ n`, `n ≥ 3` and
`(β + 1)(β² + 4 |S| + 4) + 4 |S|² ≤ 4 (β + 1) 2 ^ n` give `2 ^ n ≤ 8 cm`; the outer directions
with `|T_e| ≤ β` number at least `β² / 4`, and the plane-mass law runs on them at `K = {0}`. -/
theorem two_pow_le_eight_mul_cm_of_markov [Fintype V] {S : Finset V} {n β : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : 3 ≤ n) (hβ : 1 ≤ β)
    (h : (β + 1) * (β * β + 4 * S.card + 4) + 4 * (S.card * S.card) ≤ 4 * (β + 1) * 2 ^ n) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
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
  have hD4 : β * β ≤ 4 * D.card := by
    rw [hV] at hOc
    have e1 : (β + 1) * (4 * D.card) + 4 * ((β + 1) * Bad.card) = 4 * (β + 1) * O.card := by
      rw [← hsplit]
      ring
    have e2 : 4 * (β + 1) * 2 ^ n ≤ 4 * (β + 1) * (O.card + 1 + S.card) :=
      Nat.mul_le_mul_left _ hOc
    have e3 : (β + 1) * (β * β) ≤ (β + 1) * (4 * D.card) := by nlinarith
    exact Nat.le_of_mul_le_mul_left e3 (by omega)
  have hDne : D.Nonempty := card_pos.1 (by nlinarith)
  have hD : ∀ d ∈ D, d ≠ 0 ∧ d ∉ S := fun d hd => (mem_filter.1 (mem_filter.1 hd).1).2
  have hB : ∀ d ∈ D,
      (S.filter fun s => s + d ∈ S).card * (S.filter fun s => s + d ∈ S).card ≤ β * β :=
    fun d hd => Nat.mul_le_mul (mem_filter.1 hd).2 (mem_filter.1 hd).2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have p8 : (2 : ℕ) ^ (m + 3) = 8 * 2 ^ m := by ring
  have hk : 2 ^ m * (β * β + 4 * D.card) ≤ Fintype.card V * D.card := by
    rw [hV, p8]
    nlinarith [Nat.mul_le_mul_left (2 ^ m) hD4]
  have hcm := le_cm_of_directions hD hDne hB hk
  rw [p8]
  exact Nat.mul_le_mul_left 8 hcm

/-- A set with `8 cm < |V|` fails the plane-mass law on every subgroup: for every `K` closed under
`+`, every nonempty `D ⊆ D_K` and every `r` with `|V| ≤ 8 r |K|`, some `e ∈ D` has
`|D| |V| ≤ (r - 1)(4 |D| + |T_e|²) |K|`. -/
theorem exists_mass_of_lt [Fintype V] [DecidableEq V] {S K D : Finset V} {r : ℕ}
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hDne : D.Nonempty)
    (hD : ∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hr : Fintype.card V ≤ 8 * (r * K.card)) :
    ∃ e ∈ D, D.card * Fintype.card V ≤ (r - 1) * (4 * D.card +
      (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card) * K.card := by
  obtain ⟨e, heD, hemax⟩ := exists_max_image D
    (fun e => (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card) hDne
  refine ⟨e, heD, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have h := mul_card_le_cm_of_plane_mass hKadd hDne hD hemax hcon
  omega

/-- A set with `8 cm < 2 ^ n` fails Markov's test on every threshold `β ≥ 1`. -/
theorem markov_of_lt [Fintype V] {S : Finset V} {n : ℕ} (hV : Fintype.card V = 2 ^ n)
    (hn : 3 ≤ n) (hlt : 8 * connectedMatchingNumber (capGraph S) < 2 ^ n) {β : ℕ} (hβ : 1 ≤ β) :
    4 * (β + 1) * 2 ^ n < (β + 1) * (β * β + 4 * S.card + 4) + 4 * (S.card * S.card) := by
  by_contra hcon
  rw [not_lt] at hcon
  have h := two_pow_le_eight_mul_cm_of_markov hV hn hβ hcon
  omega

omit [Module (ZMod 2) V] in
/-- Thick directions escape the plane-mass law above index eight: if `12 |V| ≤ |T_e|²` for every
`e ∈ D`, then for every `K` with `16 |K| ≤ |V|` and every `r` with `|V| ≤ 8 r |K|`, every
`e ∈ D` has `|D| |V| ≤ (r - 1)(4 |D| + |T_e|²) |K|`. -/
theorem mass_le_of_thick [Fintype V] [DecidableEq V] {S K D : Finset V} {r : ℕ}
    (hK16 : 16 * K.card ≤ Fintype.card V) (hr : Fintype.card V ≤ 8 * (r * K.card))
    (hthick : ∀ e ∈ D, 12 * Fintype.card V ≤
      (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card) :
    ∀ e ∈ D, D.card * Fintype.card V ≤ (r - 1) * (4 * D.card +
      (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card) * K.card := by
  intro e he
  have hDV : D.card ≤ Fintype.card V := card_le_univ D
  have ht := hthick e he
  generalize (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card = t at ht ⊢
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · rw [hr0] at hr
    have hV0 : Fintype.card V = 0 := by omega
    rw [hV0]
    simp
  · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have e1 : q * (4 * D.card + t) * K.card = 4 * D.card * (q * K.card) + t * (q * K.card) := by
      ring
    have e2 : 8 * ((q + 1) * K.card) = 8 * (q * K.card) + 8 * K.card := by ring
    rw [e1]
    rw [e2] at hr
    generalize q * K.card = x at hr ⊢
    have h16 : Fintype.card V ≤ 16 * x := by omega
    nlinarith [Nat.mul_le_mul_left D.card h16, Nat.mul_le_mul_left x ht,
      Nat.mul_le_mul_left (Fintype.card V) h16, Nat.mul_le_mul_left (Fintype.card V) hDV]

/-- The bound for every cap and every `n ≥ 3` follows from the bound on the complete caps of the
section class in dimensions `n ≥ 18` that fail the plane-mass law on every subgroup and Markov's
test on every threshold. -/
theorem capBound_of_admission
    (hsec : ∀ n, 18 ≤ n → ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
      [DecidableEq W], Fintype.card W = 2 ^ n → ∀ S : Finset W,
      (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) →
      (∀ x : W, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) →
      (∀ f : W, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f) →
      64 * S.card < 5 * 2 ^ n →
      (∀ H : Finset W, (0 : W) ∈ H → (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) → 2 ^ n ≤ 4 * H.card →
        ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s ∈ H ∧ s + d ∈ S) →
      (∀ (K D : Finset W) (r : ℕ), (∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) → D.Nonempty →
        (∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S)) →
        2 ^ n ≤ 8 * (r * K.card) → ∃ e ∈ D, D.card * 2 ^ n ≤ (r - 1) * (4 * D.card +
          (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card) * K.card) →
      (∀ β, 1 ≤ β →
        4 * (β + 1) * 2 ^ n < (β + 1) * (β * β + 4 * S.card + 4) + 4 * (S.card * S.card)) →
      2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S)) :
    ∀ n, 3 ≤ n → CapBound n := by
  refine capBound_of_section_complete_of_eighteen ?_
  intro n hn W _ _ _ hW S h1 h2 h3 h4 h5
  classical
  by_contra hcon
  rw [not_le] at hcon
  have hb := hsec n hn W hW S h1 h2 h3 h4 h5 (fun K D r hKadd hDne hD hr => by
      rw [← hW] at hr ⊢
      exact exists_mass_of_lt (by rw [hW]; exact hcon) hKadd hDne hD hr)
    (fun β hβ => markov_of_lt hW (by omega) hcon hβ)
  omega

end HadwigerAndPlane
