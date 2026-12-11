import Mathlib

/-!
# One leg

Positions on a leg of length `L` are `1, …, L`. A token set on the leg is valid when every `k`
consecutive positions contain a token. Moving single tokens one position down leads from a valid set
to every valid set of the same size that dominates it in the cumulative order.
-/

set_option autoImplicit false

namespace SpiderPathCovers

open Finset

/-- The number of tokens at positions at most `x`. -/
def cnt (A : Finset ℕ) (x : ℕ) : ℕ := (A.filter (· ≤ x)).card

theorem cnt_mono (A : Finset ℕ) {x y : ℕ} (h : x ≤ y) : cnt A x ≤ cnt A y :=
  card_le_card fun z hz => by
    simp only [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩

theorem cnt_le_card (A : Finset ℕ) (x : ℕ) : cnt A x ≤ A.card := card_filter_le _ _

theorem cnt_succ (A : Finset ℕ) (x : ℕ) : cnt A (x + 1) = cnt A x + if x + 1 ∈ A then 1 else 0 := by
  unfold cnt
  have h : A.filter (· ≤ x + 1) = A.filter (· ≤ x) ∪ A.filter (· = x + 1) := by
    ext z
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : z ≤ x
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, by omega⟩
  rw [h, card_union_of_disjoint]
  · congr 1
    rw [filter_eq']
    split <;> simp
  · rw [disjoint_filter]
    intro z _ h1 h2
    omega

theorem cnt_lt_iff {A : Finset ℕ} {x y : ℕ} :
    cnt A x < cnt A y ↔ ∃ z ∈ A, x < z ∧ z ≤ y := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine absurd h (not_lt.mpr (card_le_card fun z hz => ?_))
    simp only [mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    by_contra hx
    exact absurd hz.2 (not_le.mpr (hc z hz.1 (not_le.mp hx)))
  · rintro ⟨z, hz, hxz, hzy⟩
    apply card_lt_card
    refine ⟨fun w hw => ?_, fun hs => ?_⟩
    · simp only [mem_filter] at hw ⊢
      exact ⟨hw.1, by omega⟩
    · have := hs (mem_filter.mpr ⟨hz, hzy⟩)
      simp only [mem_filter] at this
      omega

theorem cnt_pos_iff {A : Finset ℕ} {x : ℕ} : 0 < cnt A x ↔ ∃ z ∈ A, z ≤ x := by
  simp [cnt, card_pos, Finset.Nonempty, mem_filter]

/-- Every `k` consecutive positions of the leg contain a token. -/
def Valid (L k : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Icc 1 L ∧ ∀ s, s + k ≤ L → cnt A s < cnt A (s + k)

theorem cnt_zero {L k : ℕ} {A : Finset ℕ} (h : Valid L k A) : cnt A 0 = 0 := by
  rw [cnt, card_eq_zero, filter_eq_empty_iff]
  intro z hz
  have := mem_Icc.mp (h.1 hz)
  omega

theorem cnt_top {L k : ℕ} {A : Finset ℕ} (h : Valid L k A) {x : ℕ} (hx : L ≤ x) :
    cnt A x = A.card := by
  rw [cnt, filter_true_of_mem]
  intro z hz
  have := mem_Icc.mp (h.1 hz)
  omega

theorem cnt_le_self {L k : ℕ} {A : Finset ℕ} (h : Valid L k A) (x : ℕ) : cnt A x ≤ x := by
  induction x with
  | zero => rw [cnt_zero h]
  | succ x ih =>
    rw [cnt_succ]
    split <;> omega

theorem card_le {L k : ℕ} {A : Finset ℕ} (h : Valid L k A) : A.card ≤ L := by
  simpa using card_le_card h.1

theorem cnt_add_mul {L k : ℕ} {A : Finset ℕ} (h : Valid L k A) (x j : ℕ) (hj : x + j * k ≤ L) :
    cnt A x + j ≤ cnt A (x + j * k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : x + (j + 1) * k = x + j * k + k := by ring
    rw [e] at hj ⊢
    have := ih (by omega)
    have := h.2 _ hj
    omega

theorem cnt_add_div {L k : ℕ} {A : Finset ℕ} (h : Valid L k A) {x : ℕ} (hx : x ≤ L) :
    cnt A x + (L - x) / k ≤ A.card := by
  have h1 := Nat.div_mul_le_self (L - x) k
  exact (cnt_add_mul h x ((L - x) / k) (by omega)).trans (cnt_le_card _ _)

theorem div_le_card {L k : ℕ} {A : Finset ℕ} (h : Valid L k A) : L / k ≤ A.card := by
  have := cnt_add_div h (Nat.zero_le L)
  simp only [Nat.sub_zero] at this
  omega

/-! ### Moving one token one position down -/

theorem cnt_eq_of_forall {A : Finset ℕ} (f : ℕ → ℕ) (h0 : cnt A 0 = f 0)
    (hs : ∀ x, f (x + 1) = f x + if x + 1 ∈ A then 1 else 0) (x : ℕ) : cnt A x = f x := by
  induction x with
  | zero => exact h0
  | succ x ih => rw [cnt_succ, hs, ih]

theorem cnt_down {A : Finset ℕ} {x : ℕ} (hx : x + 2 ∈ A) (hy : x + 1 ∉ A) (y : ℕ) :
    cnt (insert (x + 1) (A.erase (x + 2))) y = cnt A y + if y = x + 1 then 1 else 0 := by
  refine cnt_eq_of_forall (fun y => cnt A y + if y = x + 1 then 1 else 0) ?_ ?_ y
  · simp only [cnt, filter_insert, filter_erase]
    simp
  · intro z
    simp only [cnt_succ A z, mem_insert, mem_erase]
    rcases lt_trichotomy z x with h | h | h
    · simp [show z ≠ x by omega, show z ≠ x + 1 by omega]
    · subst h
      simp [hy]
    · by_cases h2 : z = x + 1
      · subst h2
        simp [hx]
      · simp [show z ≠ x by omega, h2]

theorem card_down {A : Finset ℕ} {x : ℕ} (hx : x + 2 ∈ A) (hy : x + 1 ∉ A) :
    (insert (x + 1) (A.erase (x + 2))).card = A.card := by
  rw [card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)), card_erase_of_mem hx]
  have : 0 < A.card := card_pos.mpr ⟨_, hx⟩
  omega

/-- A sequence of `m` moves of single tokens one position down between valid sets. -/
inductive Down (L k : ℕ) : ℕ → Finset ℕ → Finset ℕ → Prop
  | nil {A : Finset ℕ} : Valid L k A → Down L k 0 A A
  | cons {m x : ℕ} {A B : Finset ℕ} : Valid L k A → x + 2 ∈ A → x + 1 ∉ A →
      Down L k m (insert (x + 1) (A.erase (x + 2))) B → Down L k (m + 1) A B

theorem exists_down {L k : ℕ} (hk : 2 ≤ k) {A B : Finset ℕ} (hA : Valid L k A) (hB : Valid L k B)
    (hc : A.card = B.card) (hle : ∀ x, cnt A x ≤ cnt B x) (hne : A ≠ B) :
    ∃ x, x + 2 ∈ A ∧ x + 1 ∉ A ∧ cnt A (x + 1) < cnt B (x + 1) ∧
      Valid L k (insert (x + 1) (A.erase (x + 2))) := by
  classical
  -- the movable tokens
  let D : Finset ℕ := A.filter fun y => 2 ≤ y ∧ y - 1 ∉ A ∧ cnt A (y - 1) < cnt B (y - 1)
  have hDne : D.Nonempty := by
    have hex : ∃ x, cnt A x < cnt B x := by
      by_contra hcon
      push Not at hcon
      have heq : ∀ x, cnt A x = cnt B x := fun x => le_antisymm (hle x) (hcon x)
      apply hne
      ext z
      cases z with
      | zero =>
        have a0 : 0 ∉ A := fun h => by
          have := mem_Icc.mp (hA.1 h)
          omega
        have b0 : 0 ∉ B := fun h => by
          have := mem_Icc.mp (hB.1 h)
          omega
        simp [a0, b0]
      | succ z =>
        have h1 := heq (z + 1)
        rw [cnt_succ, cnt_succ, heq z] at h1
        by_cases ha : z + 1 ∈ A <;> by_cases hb : z + 1 ∈ B <;> simp_all
    let x := Nat.find hex
    have hx : cnt A x < cnt B x := Nat.find_spec hex
    have hmin : ∀ z, z < x → ¬ cnt A z < cnt B z := fun z hz => Nat.find_min hex hz
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, cnt_zero hA, cnt_zero hB] at hx
      omega
    obtain ⟨w, hw⟩ : ∃ w, x = w + 1 := ⟨x - 1, by omega⟩
    have hwA : w + 1 ∉ A := by
      intro hmem
      have h1 := hmin w (by omega)
      rw [hw, cnt_succ, cnt_succ, if_pos hmem] at hx
      split at hx <;> omega
    -- the first token of `A` beyond `x`
    have hbeyond : ∃ y, y ∈ A ∧ x < y := by
      have : cnt A x < cnt A (x + L) := by
        rw [cnt_top hA (by omega : L ≤ x + L), hc]
        exact hx.trans_le (cnt_le_card _ _)
      obtain ⟨y, hy, hxy, _⟩ := cnt_lt_iff.mp this
      exact ⟨y, hy, hxy⟩
    let y := Nat.find hbeyond
    obtain ⟨hyA, hxy⟩ : y ∈ A ∧ x < y := Nat.find_spec hbeyond
    have hymin : ∀ z, z < y → ¬ (z ∈ A ∧ x < z) := fun z hz => Nat.find_min hbeyond hz
    have hy1 : y - 1 ∉ A := by
      intro hmem
      by_cases he : y - 1 = x
      · exact hwA (by rwa [he, hw] at hmem)
      · exact hymin (y - 1) (by omega) ⟨hmem, by omega⟩
    have hcy : cnt A (y - 1) = cnt A x := by
      refine le_antisymm ?_ (cnt_mono _ (by omega))
      by_contra hcon
      obtain ⟨z, hz, hxz, hzy⟩ := cnt_lt_iff.mp (not_le.mp hcon)
      exact hymin z (by omega) ⟨hz, hxz⟩
    refine ⟨y, mem_filter.mpr ⟨hyA, by omega, hy1, ?_⟩⟩
    rw [hcy]
    exact hx.trans_le (cnt_mono _ (by omega))
  obtain ⟨y, hmem, hmax⟩ := D.exists_max_image id hDne
  obtain ⟨hyA, hy2, hy1, hylt⟩ := mem_filter.mp hmem
  obtain ⟨x, rfl⟩ : ∃ x, y = x + 2 := ⟨y - 2, by omega⟩
  simp only [show x + 2 - 1 = x + 1 from rfl] at hy1 hylt
  have hyL := (mem_Icc.mp (hA.1 hyA)).2
  refine ⟨x, hyA, hy1, hylt, ?_, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_Icc.mpr ⟨by omega, by omega⟩
    · exact hA.1 (mem_of_mem_erase hz)
  · intro s hs
    rw [cnt_down hyA hy1, cnt_down hyA hy1]
    have hv := hA.2 s hs
    by_cases hs1 : s = x + 1
    · subst hs1
      rw [if_pos rfl, if_neg (by omega)]
      by_contra hcon
      -- the window has exactly one token, at its first position
      have h1 : cnt A (x + 1 + k) = cnt A (x + 1) + 1 := by omega
      have hstep : cnt A (x + 2) = cnt A (x + 1) + 1 := by
        rw [cnt_succ, if_pos hyA]
      by_cases hL : x + 2 + k ≤ L
      · have h2 := hA.2 (x + 2) hL
        have e : x + 2 + k = x + 1 + k + 1 := by omega
        have hin : x + 2 + k ∈ A := by
          rw [e, cnt_succ A (x + 1 + k)] at h2
          by_contra hn
          rw [e] at hn
          rw [if_neg hn] at h2
          omega
        have hnot : x + 1 + k ∉ A := by
          intro hm
          have h3 : cnt A (x + 2) < cnt A (x + 1 + k) :=
            cnt_lt_iff.mpr ⟨_, hm, by omega, le_rfl⟩
          omega
        have hB2 := hB.2 (x + 1) (by omega)
        have hD : x + 2 + k ∈ D := by
          refine mem_filter.mpr ⟨hin, by omega, ?_, ?_⟩
          · rw [e]
            simpa using hnot
          · rw [e]
            simp only [Nat.add_one_sub_one]
            omega
        have := hmax _ hD
        simp only [id] at this
        omega
      · have hLe : L = x + 1 + k := by omega
        have h2 : cnt A (x + 1 + k) = A.card := cnt_top hA (by omega)
        have h3 : cnt B (x + 1 + k) = B.card := cnt_top hB (by omega)
        have h4 := hB.2 (x + 1) (by omega)
        omega
    · rw [if_neg hs1]
      split <;> omega

/-- Monotone connection: a valid set descends to every dominating valid set of the same size; the
number of moves is the total gap of the cumulative functions. -/
theorem down_of_le {L k : ℕ} (hk : 2 ≤ k) {B : Finset ℕ} (hB : Valid L k B) :
    ∀ (m : ℕ) (A : Finset ℕ), Valid L k A → A.card = B.card → (∀ x, cnt A x ≤ cnt B x) →
      ∑ x ∈ range (L + 1), cnt A x + m = ∑ x ∈ range (L + 1), cnt B x → Down L k m A B := by
  intro m
  induction m with
  | zero =>
    intro A hA hc hle hsum
    by_cases hne : A = B
    · subst hne
      exact Down.nil hA
    · obtain ⟨x, hx, hx1, hlt, hv⟩ := exists_down hk hA hB hc hle hne
      exfalso
      have hxL := (mem_Icc.mp (hA.1 hx)).2
      have : ∑ x ∈ range (L + 1), cnt A x < ∑ x ∈ range (L + 1), cnt B x :=
        sum_lt_sum (fun i _ => hle i) ⟨x + 1, mem_range.mpr (by omega), hlt⟩
      omega
  | succ m ih =>
    intro A hA hc hle hsum
    by_cases hne : A = B
    · subst hne
      omega
    · obtain ⟨x, hx, hx1, hlt, hv⟩ := exists_down hk hA hB hc hle hne
      have hxL := (mem_Icc.mp (hA.1 hx)).2
      refine Down.cons hA hx hx1 (ih _ hv (by rw [card_down hx hx1, hc]) ?_ ?_)
      · intro y
        rw [cnt_down hx hx1]
        split
        · subst_vars
          omega
        · simpa using hle y
      · have : ∑ y ∈ range (L + 1), cnt (insert (x + 1) (A.erase (x + 2))) y =
            ∑ y ∈ range (L + 1), cnt A y + 1 := by
          rw [sum_congr rfl fun y _ => cnt_down hx hx1 y, sum_add_distrib, sum_ite_eq',
            if_pos (mem_range.mpr (by omega))]
        omega

/-! ### The packed set -/

/-- The cumulative function of the packed set with `t` tokens. -/
def pk (L k t x : ℕ) : ℕ := min x (t - (L - x) / k)

/-- The packed set with `t` tokens. -/
def packed (L k t : ℕ) : Finset ℕ := (Icc 1 L).filter fun x => pk L k t (x - 1) < pk L k t x

theorem div_succ_le (a k : ℕ) : (a + 1) / k ≤ a / k + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.succ_div]
    split <;> omega

theorem pk_step {L k t x : ℕ} (hx : x < L) (ht : L / k ≤ t) :
    pk L k t x ≤ pk L k t (x + 1) ∧ pk L k t (x + 1) ≤ pk L k t x + 1 := by
  have h1 : (L - (x + 1)) / k ≤ (L - x) / k := Nat.div_le_div_right (by omega)
  have h2 : (L - x) / k ≤ (L - (x + 1)) / k + 1 := by
    have := div_succ_le (L - (x + 1)) k
    rwa [show L - (x + 1) + 1 = L - x by omega] at this
  have h3 : (L - x) / k ≤ L / k := Nat.div_le_div_right (by omega)
  unfold pk
  omega

theorem cnt_packed {L k t : ℕ} (ht : L / k ≤ t) {x : ℕ} (hx : x ≤ L) :
    cnt (packed L k t) x = pk L k t x := by
  induction x with
  | zero =>
    have h0 : pk L k t 0 = 0 := by simp [pk]
    rw [h0, cnt, card_eq_zero, filter_eq_empty_iff]
    intro z hz
    have := mem_Icc.mp (mem_filter.mp hz).1
    omega
  | succ x ih =>
    have hs := pk_step (k := k) (t := t) (show x < L by omega) ht
    rw [cnt_succ, ih (by omega)]
    by_cases hm : x + 1 ∈ packed L k t
    · have := (mem_filter.mp hm).2
      simp only [Nat.add_one_sub_one] at this
      rw [if_pos hm]
      omega
    · rw [if_neg hm]
      have : ¬ pk L k t x < pk L k t (x + 1) := fun h =>
        hm (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hx⟩, by simpa using h⟩)
      omega

theorem packed_valid {L k t : ℕ} (hk : 1 ≤ k) (ht : L / k ≤ t) : Valid L k (packed L k t) := by
  refine ⟨filter_subset _ _, fun s hs => ?_⟩
  rw [cnt_packed ht hs, cnt_packed ht (by omega)]
  have h1 : (L - s) / k = (L - (s + k)) / k + 1 := by
    rw [show L - s = L - (s + k) + k by omega, Nat.add_div_right _ (by omega)]
  have h3 : (L - s) / k ≤ L / k := Nat.div_le_div_right (by omega)
  unfold pk
  omega

theorem card_packed {L k t : ℕ} (hk : 1 ≤ k) (ht : L / k ≤ t) (htL : t ≤ L) :
    (packed L k t).card = t := by
  rw [← cnt_top (packed_valid hk ht) le_rfl, cnt_packed ht le_rfl]
  simp [pk, htL]

theorem cnt_le_packed {L k : ℕ} (hk : 1 ≤ k) {A : Finset ℕ} (hA : Valid L k A) (x : ℕ) :
    cnt A x ≤ cnt (packed L k A.card) x := by
  have ht := div_le_card hA
  rcases le_total x L with hx | hx
  · rw [cnt_packed ht hx]
    have h1 := cnt_add_div hA hx
    have h2 := cnt_le_self hA x
    unfold pk
    omega
  · rw [cnt_top hA hx, cnt_top (packed_valid hk ht) hx, card_packed hk ht (card_le hA)]

/-- Every valid set descends to the packed set with at most `L ^ 2` moves. -/
theorem down_packed {L k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ} (hA : Valid L k A) :
    ∃ m, m ≤ L ^ 2 ∧ Down L k m A (packed L k A.card) := by
  have hk1 : 1 ≤ k := by omega
  have ht := div_le_card hA
  have hB := packed_valid hk1 ht
  have hle := cnt_le_packed hk1 hA
  have hs : ∑ x ∈ range (L + 1), cnt A x ≤ ∑ x ∈ range (L + 1), cnt (packed L k A.card) x :=
    sum_le_sum fun i _ => hle i
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hs
  refine ⟨m, ?_, down_of_le hk hB m A hA (card_packed hk1 ht (card_le hA)).symm hle hm.symm⟩
  rw [sum_range_succ, sum_range_succ, cnt_top hA le_rfl, cnt_top hB le_rfl,
    card_packed hk1 ht (card_le hA)] at hm
  have : ∑ x ∈ range L, cnt (packed L k A.card) x ≤ ∑ x ∈ range L, L :=
    sum_le_sum fun i hi => (cnt_le_self hB i).trans (mem_range.mp hi).le
  rw [sum_const, card_range, smul_eq_mul, ← sq] at this
  omega

/-! ### Opening and closing the first position -/

theorem one_mem_packed {L k t : ℕ} (ht : L / k < t) (htL : t ≤ L) : 1 ∈ packed L k t := by
  have h1 : (L - 1) / k ≤ L / k := Nat.div_le_div_right (by omega)
  have h0 := Nat.zero_le (L / k)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
  simp only [pk, Nat.sub_self]
  omega

theorem cnt_erase_one {A : Finset ℕ} (h1 : 1 ∈ A) {x : ℕ} (hx : 1 ≤ x) :
    cnt (A.erase 1) x + 1 = cnt A x := by
  rw [cnt, cnt, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨h1, hx⟩)]
  have : 0 < (A.filter (· ≤ x)).card := card_pos.mpr ⟨1, mem_filter.mpr ⟨h1, hx⟩⟩
  omega

theorem erase_one_valid {L k t : ℕ} (hk : 2 ≤ k) (ht : L / k < t) (htL : t ≤ L) :
    Valid L k ((packed L k t).erase 1) := by
  have hv := packed_valid (k := k) (by omega) ht.le
  have h1 := one_mem_packed ht htL
  refine ⟨(erase_subset _ _).trans hv.1, fun s hs => ?_⟩
  have e2 := cnt_erase_one h1 (show 1 ≤ s + k by omega)
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · have h0 : cnt ((packed L k t).erase 1) 0 = 0 := by
      have := cnt_zero hv
      rw [cnt, card_eq_zero, filter_eq_empty_iff] at this ⊢
      intro z hz
      exact this (mem_of_mem_erase hz)
    rw [cnt_packed ht.le hs] at e2
    have h2 : L / k = (L - (0 + k)) / k + 1 := by
      rw [← Nat.add_div_right _ (show 0 < k by omega)]
      congr 1
      omega
    rw [h0]
    unfold pk at e2
    omega
  · have e1 := cnt_erase_one h1 (show 1 ≤ s from hs0)
    have := hv.2 s hs
    omega

/-- After the first token of a packed leg has left, at most `L` moves pack the leg again. -/
theorem down_erase_one {L k t : ℕ} (hk : 2 ≤ k) (ht : L / k < t) (htL : t ≤ L) :
    ∃ m, m ≤ L ∧ Down L k m ((packed L k t).erase 1) (packed L k (t - 1)) := by
  have hk1 : 1 ≤ k := by omega
  have hA := erase_one_valid hk ht htL
  have h1 := one_mem_packed ht htL
  have hcard : ((packed L k t).erase 1).card = t - 1 := by
    rw [card_erase_of_mem h1, card_packed hk1 ht.le htL]
  have ht' : L / k ≤ t - 1 := by omega
  have hB := packed_valid hk1 ht'
  have hle := cnt_le_packed hk1 hA
  rw [hcard] at hle
  have hs : ∑ x ∈ range (L + 1), cnt ((packed L k t).erase 1) x ≤
      ∑ x ∈ range (L + 1), cnt (packed L k (t - 1)) x := sum_le_sum fun i _ => hle i
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hs
  refine ⟨m, ?_, down_of_le hk hB m _ hA
    (by rw [hcard, card_packed hk1 ht' (by omega)]) hle hm.symm⟩
  rw [sum_range_succ', sum_range_succ', cnt_zero hA, cnt_zero hB] at hm
  have : ∑ x ∈ range L, cnt (packed L k (t - 1)) (x + 1) ≤
      ∑ x ∈ range L, (cnt ((packed L k t).erase 1) (x + 1) + 1) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have e := cnt_erase_one h1 (show 1 ≤ i + 1 by omega)
    rw [cnt_packed ht.le (by omega)] at e
    rw [cnt_packed ht' (by omega)]
    have h3 : (L - (i + 1)) / k ≤ L / k := Nat.div_le_div_right (by omega)
    unfold pk at e ⊢
    omega
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at this
  omega

end SpiderPathCovers
