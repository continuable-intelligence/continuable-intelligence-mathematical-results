import SpiderPathCovers.Transfer

/-!
# The bound on the explicit spider

A sequence of slides either keeps the center occupied, and then the numbers of tokens on the legs do
not change, or it shows a state with an empty center, hence a good vector next to the first state.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false

namespace SpiderPathCovers

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ι → ℕ} {k : ℕ}

/-- The numbers of tokens on the legs. -/
noncomputable def num (S : Finset (Vertex L)) (a : ι) : ℕ := (pos S a).card

omit [Fintype ι] in
theorem pos_insert (S : Finset (Vertex L)) (a : ι) (i : Fin (L a)) :
    pos (insert (some ⟨a, i⟩) S) = Function.update (pos S) a (insert (i.val + 1) (pos S a)) := by
  funext c
  ext x
  by_cases hc : c = a
  · subst hc
    rw [Function.update_self, mem_insert, mem_pos, mem_pos]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases mem_insert.mp hj with h | h
      · left
        have : j = i := by simpa using h
        rw [this]
      · exact Or.inr ⟨j, h, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, mem_insert_self _ _, rfl⟩
      · exact ⟨j, mem_insert_of_mem hj, rfl⟩
  · rw [Function.update_of_ne hc, mem_pos, mem_pos]
    simp [hc]

omit [Fintype ι] in
theorem pos_insert_none (S : Finset (Vertex L)) : pos (insert none S) = pos S := by
  funext c
  ext x
  rw [mem_pos, mem_pos]
  simp

omit [Fintype ι] in
theorem pos_erase (S : Finset (Vertex L)) (a : ι) (i : Fin (L a)) :
    pos (S.erase (some ⟨a, i⟩)) = Function.update (pos S) a ((pos S a).erase (i.val + 1)) := by
  funext c
  ext x
  by_cases hc : c = a
  · subst hc
    rw [Function.update_self, mem_erase, mem_pos, mem_pos]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨h1, h2⟩ := mem_erase.mp hj
      refine ⟨fun he => h1 ?_, j, h2, rfl⟩
      rw [show j = i from Fin.ext (by omega)]
    · rintro ⟨h1, j, hj, rfl⟩
      refine ⟨j, mem_erase.mpr ⟨fun he => h1 ?_, hj⟩, rfl⟩
      have : j = i := by simpa using he
      rw [this]
  · rw [Function.update_of_ne hc, mem_pos, mem_pos]
    simp [hc]

omit [Fintype ι] in
theorem pos_erase_none (S : Finset (Vertex L)) : pos (S.erase none) = pos S := by
  funext c
  ext x
  rw [mem_pos, mem_pos]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem mem_pos_val {S : Finset (Vertex L)} {a : ι} {i : Fin (L a)} :
    i.val + 1 ∈ pos S a ↔ (some ⟨a, i⟩ : Vertex L) ∈ S := by
  rw [mem_pos]
  constructor
  · rintro ⟨j, hj, he⟩
    rwa [show i = j from Fin.ext (by omega)]
  · exact fun h => ⟨i, h, rfl⟩

omit [Fintype ι] in
theorem slide_cases {X X' : Finset (Vertex L)} (h : Slide (graph L) k X X')
    (hX : (none : Vertex L) ∈ X) :
    ((none : Vertex L) ∈ X' ∧ num X' = num X) ∨
      ((none : Vertex L) ∉ X' ∧ ∃ a, num X' = Function.update (num X) a (num X a + 1)) := by
  obtain ⟨_, _, u, v, huv, hu, hv, rfl⟩ := h
  cases v with
  | none => exact absurd hX hv
  | some v =>
    obtain ⟨a, i⟩ := v
    have hi : i.val + 1 ∉ pos X a := fun h => hv (mem_pos_val.mp h)
    cases u with
    | none =>
      refine Or.inr ⟨by simp, a, ?_⟩
      funext c
      unfold num
      rw [pos_insert, pos_erase_none]
      by_cases hc : c = a
      · subst hc
        rw [Function.update_self, Function.update_self, card_insert_of_notMem hi]
      · rw [Function.update_of_ne hc, Function.update_of_ne hc]
    | some u =>
      obtain ⟨b, j⟩ := u
      have hab : b = a := huv.1
      subst hab
      refine Or.inl ⟨mem_insert_of_mem (mem_erase.mpr ⟨by simp, hX⟩), ?_⟩
      funext c
      unfold num
      rw [pos_insert, pos_erase]
      by_cases hc : c = b
      · subst hc
        have hj : j.val + 1 ∈ pos X c := mem_pos_val.mpr hu
        rw [Function.update_self, Function.update_self,
          card_insert_of_notMem (fun h => hi (mem_of_mem_erase h)), card_erase_of_mem hj]
        have : 0 < (pos X c).card := card_pos.mpr ⟨_, hj⟩
        omega
      · rw [Function.update_of_ne hc, Function.update_of_ne hc]

omit [Fintype ι] in
theorem slide_card {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}
    (h : Slide G k X Y) : Y.card = X.card := by
  obtain ⟨_, _, u, v, _, hu, hv, rfl⟩ := h
  rw [card_insert_of_notMem (fun h => hv (mem_of_mem_erase h)), card_erase_of_mem hu]
  have : 0 < X.card := card_pos.mpr ⟨_, hu⟩
  omega

theorem route_card {V : Type} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} {X Y : Finset V}
    (h : Route G k n X Y) : Y.card = X.card := by
  induction h with
  | nil _ => rfl
  | cons hs _ ih => rw [ih, slide_card hs]

/-- A good vector is next to the state `X`. -/
def Near (k : ℕ) (X : Finset (Vertex L)) (t : ι → ℕ) : Prop :=
  Vec L k t ∧ Good L k t ∧ (((none : Vertex L) ∉ X ∧ t = num X) ∨
    ((none : Vertex L) ∈ X ∧ ∃ a, t = Function.update (num X) a (num X a + 1)))

omit [DecidableEq ι] in
theorem near_of_vacant (hk : 2 ≤ k) {X : Finset (Vertex L)} (h : IsPVC (graph L) k X)
    (hX : (none : Vertex L) ∉ X) : Vec L k (num X) ∧ Good L k (num X) := by
  classical
  have hl := legal_of_pvc hk h
  rw [decide_eq_false hX] at hl
  exact ⟨hl.vec, hl.good hk⟩

theorem route_cases (hk : 2 ≤ k) {n : ℕ} {X Y : Finset (Vertex L)}
    (h : Route (graph L) k n X Y) :
    ((none : Vertex L) ∈ X ∧ (none : Vertex L) ∈ Y ∧ num X = num Y) ∨ ∃ t, Near k X t := by
  induction h with
  | @nil S hS =>
    by_cases hX : (none : Vertex L) ∈ S
    · exact Or.inl ⟨hX, hX, rfl⟩
    · obtain ⟨h1, h2⟩ := near_of_vacant hk hS hX
      exact Or.inr ⟨_, h1, h2, Or.inl ⟨hX, rfl⟩⟩
  | @cons m S T U hs hr ih =>
    by_cases hX : (none : Vertex L) ∈ S
    · rcases slide_cases hs hX with ⟨hT, he⟩ | ⟨hT, a, he⟩
      · rcases ih with ⟨_, hU, hn⟩ | ⟨t, ht, hg, hc⟩
        · exact Or.inl ⟨hX, hU, he ▸ hn⟩
        · rcases hc with ⟨hT', _⟩ | ⟨_, a, hta⟩
          · exact absurd hT hT'
          · exact Or.inr ⟨t, ht, hg, Or.inr ⟨hX, a, he ▸ hta⟩⟩
      · obtain ⟨h1, h2⟩ := near_of_vacant hk hs.2.1 hT
        exact Or.inr ⟨_, h1, h2, Or.inr ⟨hX, a, he⟩⟩
    · obtain ⟨h1, h2⟩ := near_of_vacant hk hs.1 hX
      exact Or.inr ⟨_, h1, h2, Or.inl ⟨hX, rfl⟩⟩

theorem within_num (hk : 2 ≤ k) {X : Finset (Vertex L)} (h : IsPVC (graph L) k X) :
    Within (graph L) k ((∑ a, L a) ^ 2) X
      (cfg L (decide ((none : Vertex L) ∈ X)) (packs L k (num X))) := by
  have := within_packs hk (legal_of_pvc hk h)
  rwa [cfg_pos] at this

theorem sum_update_succ (f : ι → ℕ) (a : ι) :
    ∑ i, Function.update f a (f a + 1) i = 1 + ∑ i, f i := by
  rw [sum_update_of_mem (mem_univ a), sdiff_singleton_eq_erase,
    ← add_sum_erase univ f (mem_univ a)]
  ring

theorem near_within (hk : 2 ≤ k) {X : Finset (Vertex L)} {t : ι → ℕ} (h : IsPVC (graph L) k X)
    (hn : Near k X t) :
    ∑ i, t i = X.card ∧ Within (graph L) k ((∑ a, L a) ^ 2 + (∑ a, L a + 1)) X
      (cfg L false (packs L k t)) := by
  obtain ⟨hv, hg, hc⟩ := hn
  have hw := within_num hk h
  have hcard := card_eq X
  change X.card = _ + ∑ a, num X a at hcard
  rcases hc with ⟨hX, rfl⟩ | ⟨hX, a, rfl⟩
  · rw [decide_eq_false hX] at hw
    rw [if_neg hX] at hcard
    exact ⟨by omega, hw.mono (by omega)⟩
  · rw [decide_eq_true hX] at hw
    rw [if_pos hX] at hcard
    refine ⟨by rw [sum_update_succ]; omega, ?_⟩
    have hd := div_le_card ((legal_of_pvc hk h).1 a)
    change L a / k ≤ num X a at hd
    have ho := within_out hk hv hg (a := a) (by simp; omega)
    rw [Function.update_idem, Function.update_self, Nat.add_sub_cancel,
      Function.update_eq_self] at ho
    have hL : L a ≤ ∑ a, L a := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
    exact (hw.trans ho.symm).mono (by omega)

theorem arith_pack (M : ℕ) : M ^ 2 + M ^ 2 ≤ 3 * (M + 1) ^ 2 := by
  have : 3 * (M + 1) ^ 2 = M ^ 2 + M ^ 2 + (M ^ 2 + 6 * M + 3) := by ring
  omega

theorem arith_total {M N : ℕ} (h : N ≤ M) :
    M ^ 2 + (M + 1) + N * (M + 2) + (M ^ 2 + (M + 1)) ≤ 3 * (M + 1) ^ 2 := by
  have h1 := Nat.mul_le_mul_right (M + 2) h
  have h2 : M * (M + 2) = M ^ 2 + 2 * M := by ring
  have h3 : 3 * (M + 1) ^ 2 = 3 * M ^ 2 + 6 * M + 3 := by ring
  omega

/-- The quadratic bound on the explicit spider. -/
theorem model_bound (hk : 2 ≤ k) {n : ℕ} {X Y : Finset (Vertex L)}
    (h : Route (graph L) k n X Y) :
    Within (graph L) k (3 * (∑ a, L a + 1) ^ 2) X Y := by
  have hX := h.pvc_left
  have hY := h.pvc_right
  rcases route_cases hk h with ⟨hc, hc', hnum⟩ | ⟨t, ht⟩
  · have h1 := within_num hk hX
    have h2 := within_num hk hY
    rw [decide_eq_true hc] at h1
    rw [decide_eq_true hc', ← hnum] at h2
    exact (h1.trans h2.symm).mono (arith_pack _)
  · rcases route_cases hk h.reverse with ⟨hc, hc', hnum⟩ | ⟨t', ht'⟩
    · have h1 := within_num hk hX
      have h2 := within_num hk hY
      rw [decide_eq_true hc'] at h1
      rw [decide_eq_true hc, hnum] at h2
      exact (h1.trans h2.symm).mono (arith_pack _)
    · obtain ⟨s1, w1⟩ := near_within hk hX ht
      obtain ⟨s2, w2⟩ := near_within hk hY ht'
      have w := connect hk _ t t' ht.1 ht'.1 ht.2.1 ht'.2.1
        (by rw [s1, s2, route_card h]) rfl
      have hN : ∑ i, (t i - t' i) ≤ ∑ a, L a :=
        sum_le_sum fun i _ => (Nat.sub_le _ _).trans (ht.1 i).2
      exact ((w1.trans w).trans w2.symm).mono (arith_total hN)

end SpiderPathCovers
