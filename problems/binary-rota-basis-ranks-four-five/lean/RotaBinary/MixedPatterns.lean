import RotaBinary.MixedAllClasses

/-!
# The Y-lemma of the mixed-plane case: the predicate on the off-plane triples and the line rules

Coordinates of the pivot row (row 0 the coordinate basis, P = span (e 0, e 1)). The three vectors
of row 1 off P are x 0, x 1, x 2, those of row 2 are y 0, y 1, y 2; their classes are the
coordinates 2, 3 (three nonzero classes, the points of PG(1, 2)) and their P-parts the
coordinates 0, 1.

* YGood x y: some choice of x (σ 0) for column 1 and y (τ 0) for column 0 with distinct classes
  (minor2 2 3 /= 0) and an ordering of the remaining pairs in columns 2, 3 with flatY /= 0.
* NoTwo x y: no two vectors y k, y l on an edge span (x i, x j); a consequence of no shared
  plane.
* The line rules used after the failure equations have forced pairings om to vanish:
  pz_or_pz_of_om (a pair of one class with a zero pairing has exactly one zero P-part),
  peq_of_om (two nonzero dependent P-parts are equal), k22_left (two distinct P-parts each
  dependent with two distinct P-parts: one of them is zero), abg_line (the all-classes rule:
  three P-parts dependent with a nonzero one, nonzero sum, at most one zero: all equal to it).
* Membership in an edge from a vector identity (mem_of_eq_left, mem_of_eq_right,
  mem_of_eq_add) and the vector identity from its four coordinates (vec_eq4).

## decide sites

None in this module.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- Columns 1, 0 by a pair of distinct classes, columns 2, 3 by the remaining pairs, Y /= 0. -/
def YGood (x y : Fin 3 → Fin 4 → ZMod 2) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin 3), minor2 2 3 (x (σ 0)) (y (τ 0)) ≠ 0 ∧
    flatY (x (σ 1)) (y (τ 1)) (x (σ 2)) (y (τ 2)) ≠ 0

/-- No two vectors of y on an edge of x. -/
def NoTwo (x y : Fin 3 → Fin 4 → ZMod 2) : Prop :=
  ∀ i j k l : Fin 3, i ≠ j → k ≠ l →
    ¬ (y k ∈ Submodule.span (ZMod 2) {x i, x j} ∧ y l ∈ Submodule.span (ZMod 2) {x i, x j})

/-- A permutation of Fin 3 given by its table. -/
noncomputable def perm3 (f : Fin 3 → Fin 3) (hf : Function.Bijective f) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective f hf

/-- Equal P-parts. -/
def PEq (s t : Fin 4 → ZMod 2) : Prop := s 0 = t 0 ∧ s 1 = t 1

/-- The failures of a non-good pair of triples. -/
theorem flatY_eq_zero_of_not_yGood {x y : Fin 3 → Fin 4 → ZMod 2} (h : ¬ YGood x y)
    (σ τ : Equiv.Perm (Fin 3)) (hm : minor2 2 3 (x (σ 0)) (y (τ 0)) ≠ 0) :
    flatY (x (σ 1)) (y (τ 1)) (x (σ 2)) (y (τ 2)) = 0 := by
  by_contra h'
  exact h ⟨σ, τ, hm, h'⟩

theorem om_swap_zero {s t : Fin 4 → ZMod 2} (h : om s t = 0) : om t s = 0 := by
  unfold om at *
  linear_combination -h

theorem om_pz_left {s : Fin 4 → ZMod 2} (h : PZ s) (t : Fin 4 → ZMod 2) : om s t = 0 := by
  unfold om
  rw [h.1, h.2]
  ring

theorem om_pz_right {s : Fin 4 → ZMod 2} (h : PZ s) (t : Fin 4 → ZMod 2) : om t s = 0 :=
  om_swap_zero (om_pz_left h t)

theorem pz_peq {s t : Fin 4 → ZMod 2} (hs : PZ s) (ht : PZ t) : PEq s t :=
  ⟨by rw [hs.1, ht.1], by rw [hs.2, ht.2]⟩

/-- A zero pairing of two distinct P-parts: exactly one of them is zero. -/
theorem pz_or_pz_of_om (a b : Fin 4 → ZMod 2) (h : om a b = 0) (hab : ¬ PEq a b) :
    (PZ a ∧ ¬ PZ b) ∨ (PZ b ∧ ¬ PZ a) := by
  rcases om_eq_zero_cases a b h with ha | hb | he
  · exact Or.inl ⟨ha, fun hb => hab (pz_peq ha hb)⟩
  · exact Or.inr ⟨hb, fun ha => hab (pz_peq ha hb)⟩
  · exact absurd he hab

/-- Two nonzero dependent P-parts are equal. -/
theorem peq_of_om (c u : Fin 4 → ZMod 2) (h : om c u = 0) (hc : ¬ PZ c) (hu : ¬ PZ u) :
    PEq c u := by
  rcases om_eq_zero_cases c u h with h1 | h1 | h1
  exacts [absurd h1 hc, absurd h1 hu, h1]

/-- **K22.** Distinct P-parts a, b, each dependent with the distinct P-parts p, q: one of a, b is
zero. -/
theorem k22_left (a b p q : Fin 4 → ZMod 2) (hap : om a p = 0) (haq : om a q = 0)
    (hbp : om b p = 0) (hbq : om b q = 0) (hab : ¬ PEq a b) (hpq : ¬ PEq p q) :
    (PZ a ∧ ¬ PZ b) ∨ (PZ b ∧ ¬ PZ a) := by
  by_cases ha : PZ a
  · exact Or.inl ⟨ha, fun hb => hab (pz_peq ha hb)⟩
  · by_cases hb : PZ b
    · exact Or.inr ⟨hb, ha⟩
    · exfalso
      have key : ∀ t : Fin 4 → ZMod 2, om a t = 0 → om b t = 0 → PZ t := by
        intro t h1 h2
        by_contra ht
        have e1 := peq_of_om a t h1 ha ht
        have e2 := peq_of_om b t h2 hb ht
        exact hab ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
      exact hpq (pz_peq (key p hap hbp) (key q haq hbq))

/-- **The all-classes line rule.** Three P-parts dependent with a nonzero P-part u, with nonzero
sum and at most one zero, are all equal to u. -/
theorem abg_line (a b c u : Fin 4 → ZMod 2) (hu : ¬ PZ u) (ha : om a u = 0) (hb : om b u = 0)
    (hc : om c u = 0) (hs : ¬ (a 0 + b 0 + c 0 = 0 ∧ a 1 + b 1 + c 1 = 0))
    (q1 : ¬ (PZ a ∧ PZ b)) (q2 : ¬ (PZ a ∧ PZ c)) (q3 : ¬ (PZ b ∧ PZ c)) :
    PEq a u ∧ PEq b u ∧ PEq c u := by
  have key : ∀ s : Fin 4 → ZMod 2, om s u = 0 → PZ s ∨ PEq s u := by
    intro s h
    rcases om_eq_zero_cases s u h with h1 | h1 | h1
    exacts [Or.inl h1, absurd h1 hu, Or.inr h1]
  have two : ∀ s t : Fin 4 → ZMod 2, PEq s u → PEq t u → s 0 + t 0 = 0 ∧ s 1 + t 1 = 0 := by
    intro s t hs' ht'
    rw [hs'.1, hs'.2, ht'.1, ht'.2, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
    exact ⟨rfl, rfl⟩
  rcases key a ha with ha' | ha'
  · rcases key b hb with hb' | hb'
    · exact absurd ⟨ha', hb'⟩ q1
    · rcases key c hc with hc' | hc'
      · exact absurd ⟨ha', hc'⟩ q2
      · exfalso
        apply hs
        rw [ha'.1, ha'.2, zero_add, zero_add]
        exact two b c hb' hc'
  · rcases key b hb with hb' | hb'
    · rcases key c hc with hc' | hc'
      · exact absurd ⟨hb', hc'⟩ q3
      · exfalso
        apply hs
        rw [hb'.1, hb'.2, add_zero, add_zero]
        exact two a c ha' hc'
    · rcases key c hc with hc' | hc'
      · exfalso
        apply hs
        rw [hc'.1, hc'.2, add_zero, add_zero]
        exact two a b ha' hb'
      · exact ⟨ha', hb', hc'⟩

/-- Distinct vectors of one class have distinct P-parts. -/
theorem not_peq_of_ne (s t : Fin 4 → ZMod 2) (h : s ≠ t) (h2 : s 2 = t 2) (h3 : s 3 = t 3) :
    ¬ PEq s t := by
  rintro ⟨h0, h1⟩
  apply h
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- A nonzero sum of three vectors with class sum zero has a nonzero P-part sum. -/
theorem not_psum_of_ne (a b c : Fin 4 → ZMod 2) (h : a + b + c ≠ 0)
    (h2 : a 2 + b 2 + c 2 = 0) (h3 : a 3 + b 3 + c 3 = 0) :
    ¬ (a 0 + b 0 + c 0 = 0 ∧ a 1 + b 1 + c 1 = 0) := by
  rintro ⟨h0, h1⟩
  apply h
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- A vector from its four coordinates. -/
theorem vec_eq4 (u w : Fin 4 → ZMod 2) (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2)
    (h3 : u 3 = w 3) : u = w := by
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem mem_of_eq_left {y a b : Fin 4 → ZMod 2} (h : y = a) :
    y ∈ Submodule.span (ZMod 2) {a, b} := by
  rw [h]
  exact Submodule.subset_span (Set.mem_insert a {b})

theorem mem_of_eq_right {y a b : Fin 4 → ZMod 2} (h : y = b) :
    y ∈ Submodule.span (ZMod 2) {a, b} := by
  rw [h]
  exact Submodule.subset_span (Set.mem_insert_of_mem a rfl)

theorem mem_of_eq_add {y a b : Fin 4 → ZMod 2} (h : y = a + b) :
    y ∈ Submodule.span (ZMod 2) {a, b} := by
  rw [h]
  exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert a {b}))
    (Submodule.subset_span (Set.mem_insert_of_mem a rfl))

end RotaBinary
