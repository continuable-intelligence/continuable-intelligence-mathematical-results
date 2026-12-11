import SpiderPathCovers.Leg
import SpiderPathCovers.Model

/-!
# States of the explicit spider

A state is written as the occupation bit of the center and the set of token positions of every leg.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false

namespace SpiderPathCovers

open Finset

/-! ### Routes -/

section Routes

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem Slide.reverse {S T : Finset V} (h : Slide G k S T) : Slide G k T S := by
  obtain ⟨hS, hT, u, v, huv, hu, hv, rfl⟩ := h
  have hne : u ≠ v := by
    intro he
    exact hv (he ▸ hu)
  refine ⟨hT, hS, v, u, huv.symm, mem_insert_self _ _, ?_, ?_⟩
  · simp [hne]
  · rw [erase_insert (fun h => hv (mem_of_mem_erase h)), insert_erase hu]

theorem Route.append {n m : ℕ} {S T U : Finset V} (h : Route G k n S T) (h' : Route G k m T U) :
    Route G k (n + m) S U := by
  induction h with
  | nil _ => simpa using h'
  | @cons n S T X hs _ ih => simpa [Nat.add_right_comm] using Route.cons hs (ih h')

theorem Route.reverse {n : ℕ} {S T : Finset V} (h : Route G k n S T) : Route G k n T S := by
  induction h with
  | nil hS => exact Route.nil hS
  | cons hs _ ih => exact ih.append (Route.cons hs.reverse (Route.nil hs.1))

theorem Route.pvc_left {n : ℕ} {S T : Finset V} (h : Route G k n S T) : IsPVC G k S := by
  cases h with
  | nil hS => exact hS
  | cons hs _ => exact hs.1

theorem Route.pvc_right {n : ℕ} {S T : Finset V} (h : Route G k n S T) : IsPVC G k T :=
  h.reverse.pvc_left

/-- At most `n` slides suffice. -/
def Within (G : SimpleGraph V) (k n : ℕ) (S T : Finset V) : Prop := ∃ m, m ≤ n ∧ Route G k m S T

theorem Within.refl {S : Finset V} (h : IsPVC G k S) (n : ℕ) : Within G k n S S :=
  ⟨0, Nat.zero_le n, Route.nil h⟩

theorem Within.trans {n m : ℕ} {S T U : Finset V} (h : Within G k n S T) (h' : Within G k m T U) :
    Within G k (n + m) S U := by
  obtain ⟨a, ha, r⟩ := h
  obtain ⟨b, hb, s⟩ := h'
  exact ⟨a + b, by omega, r.append s⟩

theorem Within.symm {n : ℕ} {S T : Finset V} (h : Within G k n S T) : Within G k n T S := by
  obtain ⟨a, ha, r⟩ := h
  exact ⟨a, ha, r.reverse⟩

theorem Within.mono {n m : ℕ} {S T : Finset V} (h : Within G k n S T) (hnm : n ≤ m) :
    Within G k m S T := by
  obtain ⟨a, ha, r⟩ := h
  exact ⟨a, ha.trans hnm, r⟩

theorem Slide.within {S T : Finset V} (h : Slide G k S T) : Within G k 1 S T :=
  ⟨1, le_rfl, Route.cons h (Route.nil h.2.1)⟩

end Routes

/-! ### Encoding -/

variable {ι : Type} {L : ι → ℕ}

theorem pvc_iff_cover {k : ℕ} (hk : 1 ≤ k) (S : Finset (Vertex L)) :
    IsPVC (graph L) k S ↔ Cover k S := by
  rw [cover_iff_exact]
  constructor
  · intro h p hp hlen
    have hch : List.IsChain (graph L).Adj p := hp.2
    have hne : p ≠ [] := by
      intro he
      simp [he] at hlen
      omega
    obtain ⟨x, hx, hS⟩ := h _ _ (SimpleGraph.Walk.ofSupport p hne hch)
      (by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
        exact hp.1)
      (by
        rw [SimpleGraph.Walk.length_ofSupport]
        omega)
    rw [SimpleGraph.Walk.support_ofSupport] at hx
    exact ⟨x, hx, hS⟩
  · intro h u v p hp hlen
    exact h p.support ⟨hp.support_nodup, p.isChain_adj_support⟩
      (by rw [SimpleGraph.Walk.length_support, hlen])

variable [Fintype ι]

open Classical in
/-- The token set with center bit `b` and leg positions `A`. -/
noncomputable def cfg (L : ι → ℕ) (b : Bool) (A : ι → Finset ℕ) : Finset (Vertex L) :=
  univ.filter fun v => Option.elim v (b = true) fun p => p.2.val + 1 ∈ A p.1

@[simp] theorem none_mem_cfg {b : Bool} {A : ι → Finset ℕ} :
    (none : Vertex L) ∈ cfg L b A ↔ b = true := by simp [cfg]

@[simp] theorem some_mem_cfg {b : Bool} {A : ι → Finset ℕ} {p : Σ a : ι, Fin (L a)} :
    (some p : Vertex L) ∈ cfg L b A ↔ p.2.val + 1 ∈ A p.1 := by simp [cfg]

open Classical in
/-- The positions of the tokens of leg `a`. -/
noncomputable def pos (S : Finset (Vertex L)) (a : ι) : Finset ℕ :=
  ((univ : Finset (Fin (L a))).filter fun i => (some ⟨a, i⟩ : Vertex L) ∈ S).image
    fun i => i.val + 1

omit [Fintype ι] in
theorem mem_pos {S : Finset (Vertex L)} {a : ι} {x : ℕ} :
    x ∈ pos S a ↔ ∃ i : Fin (L a), some ⟨a, i⟩ ∈ S ∧ i.val + 1 = x := by simp [pos]

omit [Fintype ι] in
theorem pos_subset (S : Finset (Vertex L)) (a : ι) : pos S a ⊆ Icc 1 (L a) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_pos.mp hx
  exact mem_Icc.mpr ⟨by omega, i.isLt⟩

theorem cfg_pos (S : Finset (Vertex L)) [Decidable ((none : Vertex L) ∈ S)] :
    cfg L (decide ((none : Vertex L) ∈ S)) (pos S) = S := by
  ext v
  cases v with
  | none => simp
  | some p =>
    obtain ⟨a, i⟩ := p
    rw [some_mem_cfg, mem_pos]
    constructor
    · rintro ⟨j, hj, he⟩
      have : j = i := Fin.ext (by simpa using he)
      exact this ▸ hj
    · exact fun h => ⟨i, h, rfl⟩

theorem pos_cfg {b : Bool} {A : ι → Finset ℕ} (hA : ∀ a, A a ⊆ Icc 1 (L a)) (a : ι) :
    pos (cfg L b A) a = A a := by
  ext x
  rw [mem_pos]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact some_mem_cfg.mp hi
  · intro hx
    have := mem_Icc.mp (hA a hx)
    refine ⟨⟨x - 1, by omega⟩, ?_, ?_⟩
    · rw [some_mem_cfg]
      change x - 1 + 1 ∈ A a
      rwa [show x - 1 + 1 = x by omega]
    · change x - 1 + 1 = x
      omega

theorem card_eq (S : Finset (Vertex L)) [Decidable ((none : Vertex L) ∈ S)] :
    S.card = (if (none : Vertex L) ∈ S then 1 else 0) + ∑ a, (pos S a).card := by
  classical
  have h1 : S = (if (none : Vertex L) ∈ S then {none} else ∅) ∪
      ((univ : Finset ι).sigma fun a =>
        (univ : Finset (Fin (L a))).filter fun i => (some ⟨a, i⟩ : Vertex L) ∈ S).map
          Function.Embedding.some := by
    ext v
    cases v with
    | none => by_cases h : (none : Vertex L) ∈ S <;> simp [h]
    | some p =>
      obtain ⟨a, i⟩ := p
      by_cases h : (none : Vertex L) ∈ S <;> simp [h]
  conv_lhs => rw [h1]
  rw [card_union_of_disjoint, card_map, card_sigma]
  · congr 1
    · split <;> simp
    · refine sum_congr rfl fun a _ => ?_
      rw [pos, card_image_of_injective]
      intro i j hij
      exact Fin.ext (by simpa using hij)
  · rw [disjoint_left]
    intro v hv hv'
    obtain ⟨p, _, rfl⟩ := mem_map.mp hv'
    split at hv <;> simp at hv

/-! ### Legal states -/

omit [Fintype ι] in
/-- The condition at an empty center. -/
def Door (L : ι → ℕ) (k : ℕ) (A : ι → Finset ℕ) : Prop :=
  (∀ a m, m ≤ L a → k ≤ m + 1 → 0 < cnt (A a) m) ∧
    ∀ a b, a ≠ b → ∀ m n, m ≤ L a → n ≤ L b → k ≤ m + 1 + n → 0 < cnt (A a) m ∨ 0 < cnt (A b) n

omit [Fintype ι] in
/-- The covering condition in terms of positions. -/
def Legal (L : ι → ℕ) (k : ℕ) (b : Bool) (A : ι → Finset ℕ) : Prop :=
  (∀ a, Valid (L a) k (A a)) ∧ (b = false → Door L k A)

theorem exists_tip_iff {b : Bool} {A : ι → Finset ℕ} (hA : ∀ a, A a ⊆ Icc 1 (L a)) (a : ι)
    (s m : ℕ) :
    (∃ d, ∃ hd : d < L a, s ≤ d ∧ d < m ∧ tip a d hd ∈ cfg L b A) ↔
      ∃ z ∈ A a, s < z ∧ z ≤ m := by
  constructor
  · rintro ⟨d, hd, h1, h2, h3⟩
    exact ⟨d + 1, some_mem_cfg.mp h3, by omega, by omega⟩
  · rintro ⟨z, hz, h1, h2⟩
    have := mem_Icc.mp (hA a hz)
    refine ⟨z - 1, by omega, by omega, by omega, some_mem_cfg.mpr ?_⟩
    change z - 1 + 1 ∈ A a
    rwa [show z - 1 + 1 = z by omega]

theorem pvc_iff_legal {k : ℕ} (hk : 2 ≤ k) {b : Bool} {A : ι → Finset ℕ}
    (hA : ∀ a, A a ⊆ Icc 1 (L a)) :
    IsPVC (graph L) k (cfg L b A) ↔ Legal L k b A := by
  have hpos : ∀ a m, (∃ d, ∃ hd : d < L a, d < m ∧ tip a d hd ∈ cfg L b A) ↔ 0 < cnt (A a) m := by
    intro a m
    have h := exists_tip_iff (b := b) hA a 0 m
    simp only [Nat.zero_le, true_and] at h
    rw [h, cnt_pos_iff]
    constructor
    · rintro ⟨z, hz, _, hm⟩
      exact ⟨z, hz, hm⟩
    · rintro ⟨z, hz, hm⟩
      exact ⟨z, hz, (mem_Icc.mp (hA a hz)).1, hm⟩
  rw [pvc_iff_cover (by omega), cover_iff_intervals_prefixes hk]
  have hroot : (root : Vertex L) ∉ cfg L b A ↔ b = false := by
    rw [show (root : Vertex L) = none from rfl, none_mem_cfg]
    simp
  simp only [hroot, hpos, exists_tip_iff hA, ← cnt_lt_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun a => ⟨hA a, h1 a⟩, fun hb => ⟨h2 hb, h3 hb⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a => (h1 a).2, fun hb => (h2 hb).1, fun hb => (h2 hb).2⟩

theorem Legal.pvc {k : ℕ} (hk : 2 ≤ k) {b : Bool} {A : ι → Finset ℕ} (h : Legal L k b A) :
    IsPVC (graph L) k (cfg L b A) := (pvc_iff_legal hk fun a => (h.1 a).1).mpr h

theorem legal_of_pvc {k : ℕ} (hk : 2 ≤ k) {S : Finset (Vertex L)} (h : IsPVC (graph L) k S)
    [Decidable ((none : Vertex L) ∈ S)] :
    Legal L k (decide ((none : Vertex L) ∈ S)) (pos S) := by
  rw [← pvc_iff_legal hk (pos_subset S), cfg_pos]
  exact h

omit [Fintype ι] in
theorem Legal.mono {k : ℕ} {b : Bool} {A B : ι → Finset ℕ} (h : Legal L k b A)
    (hB : ∀ a, Valid (L a) k (B a)) (hle : ∀ a x, cnt (A a) x ≤ cnt (B a) x) : Legal L k b B := by
  refine ⟨hB, fun hb => ⟨fun a m hm hk => ((h.2 hb).1 a m hm hk).trans_le (hle _ _), ?_⟩⟩
  intro a c hac m n hm hn hk
  rcases (h.2 hb).2 a c hac m n hm hn hk with h' | h'
  · exact Or.inl (h'.trans_le (hle _ _))
  · exact Or.inr (h'.trans_le (hle _ _))

/-! ### Elementary slides of states -/

variable [DecidableEq ι]

theorem slide_down {k : ℕ} (hk : 2 ≤ k) {b : Bool} {A : ι → Finset ℕ} {a : ι} {x : ℕ}
    (hA : Legal L k b A) (hx : x + 2 ∈ A a) (hx1 : x + 1 ∉ A a)
    (hB : Legal L k b (Function.update A a (insert (x + 1) ((A a).erase (x + 2))))) :
    Slide (graph L) k (cfg L b A)
      (cfg L b (Function.update A a (insert (x + 1) ((A a).erase (x + 2))))) := by
  have hxL := (mem_Icc.mp ((hA.1 a).1 hx)).2
  refine ⟨hA.pvc hk, hB.pvc hk, tip a (x + 1) (by omega), tip a x (by omega), ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, Or.inr rfl⟩
  · exact some_mem_cfg.mpr hx
  · exact fun h => hx1 (some_mem_cfg.mp h)
  · ext v
    cases v with
    | none => simp
    | some p =>
      obtain ⟨c, i⟩ := p
      rw [some_mem_cfg, mem_insert, mem_erase, some_mem_cfg]
      by_cases hc : c = a
      · subst hc
        simp [Fin.ext_iff]
      · simp [hc]

theorem slide_out {k : ℕ} (hk : 2 ≤ k) {A : ι → Finset ℕ} {a : ι} (hA : Legal L k false A)
    (h1 : 1 ∈ A a) (hB : Legal L k true (Function.update A a ((A a).erase 1))) :
    Slide (graph L) k (cfg L false A) (cfg L true (Function.update A a ((A a).erase 1))) := by
  have hL := (mem_Icc.mp ((hA.1 a).1 h1)).2
  refine ⟨hA.pvc hk, hB.pvc hk, tip a 0 (by omega), none, rfl, ?_, ?_, ?_⟩
  · exact some_mem_cfg.mpr h1
  · simp
  · ext v
    cases v with
    | none => simp
    | some p =>
      obtain ⟨c, i⟩ := p
      rw [some_mem_cfg, mem_insert, mem_erase, some_mem_cfg]
      by_cases hc : c = a
      · subst hc
        simp [Fin.ext_iff]
      · simp [hc]

theorem cnt_le_of_down {L' k m : ℕ} {B C : Finset ℕ} (h : Down L' k m B C) (x : ℕ) :
    cnt B x ≤ cnt C x := by
  induction h with
  | nil _ => exact le_rfl
  | cons _ hx hx1 _ ih =>
    rw [cnt_down hx hx1] at ih
    omega

theorem Down.valid_left {L' k m : ℕ} {B C : Finset ℕ} (h : Down L' k m B C) : Valid L' k B := by
  cases h with
  | nil h => exact h
  | cons h _ _ _ => exact h

theorem Down.valid_right {L' k m : ℕ} {B C : Finset ℕ} (h : Down L' k m B C) : Valid L' k C := by
  induction h with
  | nil h => exact h
  | cons _ _ _ _ ih => exact ih

omit [Fintype ι] in
theorem Legal.update {k : ℕ} {b : Bool} {A : ι → Finset ℕ} {a : ι} {B : Finset ℕ}
    (h : Legal L k b A) (hB : Valid (L a) k B) (hle : ∀ x, cnt (A a) x ≤ cnt B x) :
    Legal L k b (Function.update A a B) := by
  refine h.mono (fun c => ?_) fun c x => ?_
  · by_cases hc : c = a
    · subst hc
      simpa using hB
    · simpa [hc] using h.1 c
  · by_cases hc : c = a
    · subst hc
      simpa using hle x
    · simp [hc]

/-- Moves toward the center on one leg are slides of the spider. -/
theorem within_of_down {k : ℕ} (hk : 2 ≤ k) {b : Bool} {a : ι} {m : ℕ} {B C : Finset ℕ}
    (h : Down (L a) k m B C) : ∀ A : ι → Finset ℕ, A a = B → Legal L k b A →
      Within (graph L) k m (cfg L b A) (cfg L b (Function.update A a C)) := by
  induction h with
  | nil _ =>
    intro A hAB hA
    subst hAB
    rw [Function.update_eq_self]
    exact Within.refl (hA.pvc hk) 0
  | @cons m x B C hv hx hx1 hd ih =>
    intro A hAB hA
    subst hAB
    have hB : Legal L k b (Function.update A a (insert (x + 1) ((A a).erase (x + 2)))) := by
      refine hA.update hd.valid_left fun y => ?_
      rw [cnt_down hx hx1]
      omega
    have h1 := (slide_down hk hA hx hx1 hB).within
    have h2 := ih _ (by simp) hB
    rw [Function.update_idem] at h2
    exact (h1.trans h2).mono (by omega)

end SpiderPathCovers
