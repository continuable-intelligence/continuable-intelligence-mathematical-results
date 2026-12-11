import SpiderPathCovers.Encode

/-!
# Packed states and transfers through the center

A state with an empty center and prescribed numbers of tokens on the legs exists exactly when the
number vector is good. Any two good vectors of equal total are joined by single transfers through
the center, one for each token that changes its leg.
-/

set_option autoImplicit false

namespace SpiderPathCovers

open Finset

variable {ι : Type} {L : ι → ℕ} {k : ℕ}

/-- The packed legs with `t a` tokens on leg `a`. -/
def packs (L : ι → ℕ) (k : ℕ) (t : ι → ℕ) (a : ι) : Finset ℕ := packed (L a) k (t a)

/-- Admissible numbers of tokens on the legs. -/
def Vec (L : ι → ℕ) (k : ℕ) (t : ι → ℕ) : Prop := ∀ a, L a / k ≤ t a ∧ t a ≤ L a

/-- The number vectors that admit an empty center. -/
def Good (L : ι → ℕ) (k : ℕ) (t : ι → ℕ) : Prop :=
  (∀ a, t a = L a / k → L a % k + 1 < k) ∧
    ∀ a b, a ≠ b → t a = L a / k → t b = L b / k → L a % k + L b % k + 1 < k

theorem pk_pos {l t m : ℕ} (ht : l / k < t) (hm : 1 ≤ m) : 0 < pk l k t m := by
  have : (l - m) / k ≤ l / k := Nat.div_le_div_right (by omega)
  unfold pk
  omega

theorem pk_pos_iff {l m : ℕ} (hk : 1 ≤ k) (hm : m ≤ l) : 0 < pk l k (l / k) m ↔ l % k < m := by
  have h1 : (l - m) / k < l / k ↔ l - m < l / k * k := Nat.div_lt_iff_lt_mul hk
  have h2 := Nat.div_add_mod' l k
  unfold pk
  constructor
  · intro h
    have := h1.mp (by omega)
    omega
  · intro h
    have := h1.mpr (by omega)
    omega

theorem packs_valid (hk : 1 ≤ k) {t : ι → ℕ} (ht : Vec L k t) (a : ι) :
    Valid (L a) k (packs L k t a) := packed_valid hk (ht a).1

theorem packs_card (hk : 1 ≤ k) {t : ι → ℕ} (ht : Vec L k t) (a : ι) :
    (packs L k t a).card = t a := card_packed hk (ht a).1 (ht a).2

theorem packs_legal_true (hk : 1 ≤ k) {t : ι → ℕ} (ht : Vec L k t) :
    Legal L k true (packs L k t) := ⟨packs_valid hk ht, fun h => by simp at h⟩

/-- An empty center is possible with these numbers exactly when the vector is good. -/
theorem packs_legal_false_iff (hk : 2 ≤ k) {t : ι → ℕ} (ht : Vec L k t) :
    Legal L k false (packs L k t) ↔ Good L k t := by
  have hk1 : 1 ≤ k := by omega
  have hc : ∀ a m, m ≤ L a → cnt (packs L k t a) m = pk (L a) k (t a) m :=
    fun a m hm => cnt_packed (ht a).1 hm
  have hr : ∀ a, L a % k ≤ L a := fun a => Nat.mod_le _ _
  have hzero : ∀ a, t a = L a / k → ¬ 0 < cnt (packs L k t a) (L a % k) := by
    intro a ha
    rw [hc a _ (hr a), ha, pk_pos_iff hk1 (hr a)]
    omega
  have hposi : ∀ a m, m ≤ L a → t a = L a / k → L a % k < m → 0 < cnt (packs L k t a) m := by
    intro a m hm ha h
    rw [hc a _ hm, ha, pk_pos_iff hk1 hm]
    exact h
  have hposi' : ∀ a m, m ≤ L a → t a ≠ L a / k → 1 ≤ m → 0 < cnt (packs L k t a) m := by
    intro a m hm ha h
    rw [hc a _ hm]
    have := (ht a).1
    exact pk_pos (by omega) h
  constructor
  · rintro ⟨_, hdoor⟩
    obtain ⟨h1, h2⟩ := hdoor rfl
    constructor
    · intro a ha
      by_contra hcon
      exact hzero a ha (h1 a _ (hr a) (by omega))
    · intro a b hab ha hb
      by_contra hcon
      rcases h2 a b hab _ _ (hr a) (hr b) (by omega) with h | h
      · exact hzero a ha h
      · exact hzero b hb h
  · rintro ⟨h1, h2⟩
    refine ⟨packs_valid hk1 ht, fun _ => ⟨fun a m hm hkm => ?_, fun a b hab m n hm hn hkm => ?_⟩⟩
    · by_cases ha : t a = L a / k
      · have := h1 a ha
        exact hposi a m hm ha (by omega)
      · exact hposi' a m hm ha (by omega)
    · by_cases ha : t a = L a / k <;> by_cases hb : t b = L b / k
      · have := h2 a b hab ha hb
        by_cases hma : L a % k < m
        · exact Or.inl (hposi a m hm ha hma)
        · exact Or.inr (hposi b n hn hb (by omega))
      · have := h1 a ha
        by_cases hma : L a % k < m
        · exact Or.inl (hposi a m hm ha hma)
        · exact Or.inr (hposi' b n hn hb (by omega))
      · have := h1 b hb
        by_cases hnb : L b % k < n
        · exact Or.inr (hposi b n hn hb hnb)
        · exact Or.inl (hposi' a m hm ha (by omega))
      · by_cases hma : 1 ≤ m
        · exact Or.inl (hposi' a m hm ha hma)
        · exact Or.inr (hposi' b n hn hb (by omega))

theorem Legal.vec {b : Bool} {A : ι → Finset ℕ} (h : Legal L k b A) :
    Vec L k fun a => (A a).card := fun a => ⟨div_le_card (h.1 a), card_le (h.1 a)⟩

theorem Legal.packs (hk : 1 ≤ k) {b : Bool} {A : ι → Finset ℕ} (h : Legal L k b A) :
    Legal L k b (packs L k fun a => (A a).card) :=
  h.mono (packs_valid hk h.vec) fun a x => cnt_le_packed hk (h.1 a) x

theorem Legal.good (hk : 2 ≤ k) {A : ι → Finset ℕ} (h : Legal L k false A) :
    Good L k fun a => (A a).card :=
  (packs_legal_false_iff hk h.vec).mp (h.packs (by omega))

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sum_sq_le (L : ι → ℕ) : ∑ a, L a ^ 2 ≤ (∑ a, L a) ^ 2 := by
  rw [sq, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [sq]
  exact Nat.mul_le_mul_left _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a))

/-- Every state descends to its packed state. -/
theorem within_packs (hk : 2 ≤ k) {b : Bool} {A : ι → Finset ℕ} (h : Legal L k b A) :
    Within (graph L) k ((∑ a, L a) ^ 2) (cfg L b A) (cfg L b (packs L k fun a => (A a).card)) := by
  have hk1 : 1 ≤ k := by omega
  have key : ∀ s : Finset ι, Within (graph L) k (∑ a ∈ s, L a ^ 2) (cfg L b A)
      (cfg L b fun a => if a ∈ s then packs L k (fun a => (A a).card) a else A a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Within.refl (h.pvc hk) 0
    | @insert a s ha ih =>
      have hl : Legal L k b
          (fun a => if a ∈ s then packs L k (fun a => (A a).card) a else A a) := by
        refine h.mono (fun c => ?_) fun c x => ?_
        · split
          · exact packs_valid hk1 h.vec c
          · exact h.1 c
        · split
          · exact cnt_le_packed hk1 (h.1 c) x
          · exact le_rfl
      obtain ⟨m, hm, hd⟩ := down_packed hk (h.1 a)
      have hw := within_of_down hk hd
        (fun a => if a ∈ s then packs L k (fun a => (A a).card) a else A a) (by simp [ha]) hl
      have he : Function.update
          (fun a => if a ∈ s then packs L k (fun a => (A a).card) a else A a) a
            (packed (L a) k (A a).card) =
          fun c => if c ∈ insert a s then packs L k (fun a => (A a).card) c else A c := by
        funext c
        by_cases hc : c = a
        · subst hc
          simp [packs]
        · simp [hc]
      rw [he] at hw
      rw [sum_insert ha]
      exact (ih.trans hw).mono (by omega)
  have := key univ
  simp only [mem_univ, if_true] at this
  exact this.mono (sum_sq_le L)

/-- The token next to an empty center steps on the center, and its leg is packed again. -/
theorem within_out (hk : 2 ≤ k) {t : ι → ℕ} (ht : Vec L k t) (hg : Good L k t) {a : ι}
    (ha : L a / k < t a) :
    Within (graph L) k (1 + L a) (cfg L false (packs L k t))
      (cfg L true (packs L k (Function.update t a (t a - 1)))) := by
  have hk1 : 1 ≤ k := by omega
  have hA := (packs_legal_false_iff hk ht).mpr hg
  have hv := erase_one_valid hk ha (ht a).2
  have hB : Legal L k true (Function.update (packs L k t) a ((packs L k t a).erase 1)) := by
    refine ⟨fun c => ?_, fun h => by simp at h⟩
    by_cases hc : c = a
    · subst hc
      rw [Function.update_self]
      exact hv
    · rw [Function.update_of_ne hc]
      exact packs_valid hk1 ht c
  have h1 := (slide_out hk hA (one_mem_packed ha (ht a).2) hB).within
  obtain ⟨m, hm, hd⟩ := down_erase_one hk ha (ht a).2
  have h2 := within_of_down hk hd _ (by simp [packs]) hB
  rw [Function.update_idem] at h2
  have he : Function.update (packs L k t) a (packed (L a) k (t a - 1)) =
      packs L k (Function.update t a (t a - 1)) := by
    funext c
    by_cases hc : c = a
    · subst hc
      simp [packs]
    · simp [packs, hc]
  rw [he] at h2
  exact (h1.trans h2).mono (by omega)

omit [Fintype ι] in
/-- One token less on `A`, one more on `B`. -/
def shift (t : ι → ℕ) (A B : ι) (i : ι) : ℕ :=
  if i = A then t A - 1 else if i = B then t B + 1 else t i

omit [Fintype ι] in
theorem shift_vec {t : ι → ℕ} (ht : Vec L k t) {A B : ι} (hA : L A / k < t A) (hB : t B < L B) :
    Vec L k (shift t A B) := by
  intro i
  have hi := ht i
  unfold shift
  split
  · subst_vars
    omega
  · split
    · subst_vars
      omega
    · exact hi

omit [Fintype ι] in
theorem shift_good {t : ι → ℕ} (ht : Vec L k t) (hg : Good L k t) {A B : ι} (hAB : A ≠ B)
    (hA : L A / k < t A)
    (hc : L A / k + 2 ≤ t A ∨ t B = L B / k ∧ L A % k ≤ L B % k) : Good L k (shift t A B) := by
  have hz : ∀ i, shift t A B i = L i / k →
      (i = A ∧ t B = L B / k ∧ L A % k ≤ L B % k) ∨ (i ≠ A ∧ i ≠ B ∧ t i = L i / k) := by
    intro i hi
    unfold shift at hi
    split at hi
    · subst_vars
      rcases hc with hc | hc
      · omega
      · exact Or.inl ⟨rfl, hc⟩
    · split at hi
      · have := (ht i).1
        subst_vars
        omega
      · exact Or.inr ⟨by assumption, by assumption, hi⟩
  constructor
  · intro i hi
    rcases hz i hi with ⟨rfl, h1, h2⟩ | ⟨_, _, h⟩
    · have := hg.1 B h1
      omega
    · exact hg.1 i h
  · intro i j hij hi hj
    rcases hz i hi with ⟨rfl, h1, h2⟩ | ⟨_, hiB, h⟩
    · rcases hz j hj with ⟨rfl, _⟩ | ⟨_, hjB, h'⟩
      · exact absurd rfl hij
      · have := hg.2 B j (Ne.symm hjB) h1 h'
        omega
    · rcases hz j hj with ⟨rfl, h1, h2⟩ | ⟨_, _, h'⟩
      · have := hg.2 i B hiB h h1
        omega
      · exact hg.2 i j hij h h'

omit [Fintype ι] in
/-- Exchange: of two good vectors, one admits a transfer toward the other. -/
theorem exchange {t t' : ι → ℕ} (ht : Vec L k t) (ht' : Vec L k t') (hg : Good L k t)
    (hg' : Good L k t') {A B : ι} (hA : t' A < t A) (hB : t B < t' B) :
    (Vec L k (shift t A B) ∧ Good L k (shift t A B)) ∨
      (Vec L k (shift t' B A) ∧ Good L k (shift t' B A)) := by
  have hAB : A ≠ B := by
    rintro rfl
    omega
  have mA := ht' A
  have mB := ht B
  have mA' := ht A
  have mB' := ht' B
  have hcases : (L A / k + 2 ≤ t A ∨ t B = L B / k ∧ L A % k ≤ L B % k) ∨
      (L B / k + 2 ≤ t' B ∨ t' A = L A / k ∧ L B % k ≤ L A % k) := by omega
  rcases hcases with hc | hc
  · exact Or.inl ⟨shift_vec ht (by omega) (by omega), shift_good ht hg hAB (by omega) hc⟩
  · exact Or.inr ⟨shift_vec ht' (by omega) (by omega),
      shift_good ht' hg' hAB.symm (by omega) hc⟩

theorem within_shift (hk : 2 ≤ k) {t : ι → ℕ} (ht : Vec L k t) (hg : Good L k t) {A B : ι}
    (hAB : A ≠ B) (hA : L A / k < t A) (hB : t B < L B) (hg' : Good L k (shift t A B)) :
    Within (graph L) k (∑ a, L a + 2) (cfg L false (packs L k t))
      (cfg L false (packs L k (shift t A B))) := by
  have hv := shift_vec ht hA hB
  have h1 := within_out hk ht hg hA
  have hsB : shift t A B B = t B + 1 := by simp [shift, Ne.symm hAB]
  have hBm := (ht B).1
  have h2 := within_out hk hv hg' (a := B) (by omega)
  have he : Function.update (shift t A B) B (shift t A B B - 1) =
      Function.update t A (t A - 1) := by
    funext i
    by_cases hiB : i = B
    · subst hiB
      simp [hsB, Ne.symm hAB]
    · by_cases hiA : i = A
      · subst hiA
        simp [hAB, shift]
      · simp [hiA, hiB, shift]
  rw [he] at h2
  have hsum : L A + L B ≤ ∑ a, L a := by
    rw [← sum_pair hAB]
    exact sum_le_sum_of_subset (subset_univ _)
  exact (h1.trans h2.symm).mono (by omega)

theorem sum_shift {t : ι → ℕ} {A B : ι} (hAB : A ≠ B) (hA : 0 < t A) :
    ∑ i, shift t A B i = ∑ i, t i := by
  have h : ∀ i, shift t A B i + (if i = A then 1 else 0) = t i + if i = B then 1 else 0 := by
    intro i
    unfold shift
    by_cases h1 : i = A
    · subst h1
      simp only [if_true, if_neg hAB]
      omega
    · by_cases h2 : i = B
      · subst h2
        simp [h1]
      · simp [h1, h2]
  have hs := Fintype.sum_congr _ _ h
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] at hs
  omega

theorem sum_shift_sub {t t' : ι → ℕ} {A B : ι} (hAB : A ≠ B) (hA : t' A < t A) (hB : t B < t' B) :
    ∑ i, (shift t A B i - t' i) + 1 = ∑ i, (t i - t' i) := by
  have h : ∀ i, (shift t A B i - t' i) + (if i = A then 1 else 0) = t i - t' i := by
    intro i
    unfold shift
    by_cases h1 : i = A
    · subst h1
      simp only [if_true]
      omega
    · by_cases h2 : i = B
      · subst h2
        simp only [h1, if_true, if_false]
        omega
      · simp [h1, h2]
  have hs := Fintype.sum_congr _ _ h
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] at hs
  exact hs

theorem sum_sub_shift {t t' : ι → ℕ} {A B : ι} (hAB : A ≠ B) (hA : t' A < t A) (hB : t B < t' B) :
    ∑ i, (t i - shift t' B A i) + 1 = ∑ i, (t i - t' i) := by
  have h : ∀ i, (t i - shift t' B A i) + (if i = A then 1 else 0) = t i - t' i := by
    intro i
    unfold shift
    by_cases h2 : i = B
    · subst h2
      simp only [if_true, if_neg (Ne.symm hAB)]
      omega
    · by_cases h1 : i = A
      · subst h1
        simp only [h2, if_true, if_false]
        omega
      · simp [h1, h2]
  have hs := Fintype.sum_congr _ _ h
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] at hs
  exact hs

/-- Good vectors of equal total are joined by transfers, one per token that changes its leg. -/
theorem connect (hk : 2 ≤ k) : ∀ (N : ℕ) (t t' : ι → ℕ), Vec L k t → Vec L k t' → Good L k t →
    Good L k t' → ∑ i, t i = ∑ i, t' i → ∑ i, (t i - t' i) = N →
      Within (graph L) k (N * (∑ a, L a + 2)) (cfg L false (packs L k t))
        (cfg L false (packs L k t')) := by
  intro N
  induction N with
  | zero =>
    intro t t' ht ht' hg hg' hs hN
    have hle : ∀ i, t i ≤ t' i := by
      intro i
      have := (sum_eq_zero_iff.mp hN) i (mem_univ i)
      omega
    have heq : t = t' := by
      funext i
      exact (sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hs i (mem_univ i)
    subst heq
    simpa using Within.refl (((packs_legal_false_iff hk ht).mpr hg).pvc hk) 0
  | succ N ih =>
    intro t t' ht ht' hg hg' hs hN
    obtain ⟨A, hA⟩ : ∃ A, t' A < t A := by
      by_contra hcon
      push Not at hcon
      have : ∑ i, (t i - t' i) = 0 := sum_eq_zero fun i _ => by
        have := hcon i
        omega
      omega
    obtain ⟨B, hB⟩ : ∃ B, t B < t' B := by
      by_contra hcon
      push Not at hcon
      have : ∑ i, t' i < ∑ i, t i := sum_lt_sum (fun i _ => hcon i) ⟨A, mem_univ A, hA⟩
      omega
    have hAB : A ≠ B := by
      rintro rfl
      omega
    have mA := ht' A
    have mB := ht B
    have mA' := ht A
    have mB' := ht' B
    -- a transfer at one of the two ends
    rcases exchange ht ht' hg hg' hA hB with ⟨_, hgs⟩ | ⟨_, hgs⟩
    · have hA' : L A / k < t A := by omega
      have hB' : t B < L B := by omega
      have h1 := within_shift hk ht hg hAB hA' hB' hgs
      have h2 := ih _ _ (shift_vec ht hA' hB') ht' hgs hg'
        (by rw [sum_shift hAB (by omega), hs])
        (by have := sum_shift_sub hAB hA hB; omega)
      exact (h1.trans h2).mono (by ring_nf; omega)
    · have hB' : L B / k < t' B := by omega
      have hA' : t' A < L A := by omega
      have h1 := within_shift hk ht' hg' hAB.symm hB' hA' hgs
      have h2 := ih _ _ ht (shift_vec ht' hB' hA') hg hgs
        (by rw [sum_shift hAB.symm (by omega), hs])
        (by have := sum_sub_shift hAB hA hB; omega)
      exact (h2.trans h1.symm).mono (by ring_nf; omega)

end SpiderPathCovers
