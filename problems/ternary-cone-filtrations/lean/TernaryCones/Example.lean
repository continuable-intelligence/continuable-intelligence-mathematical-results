import TernaryCones.Main

set_option autoImplicit false

/-!
# Ternary decics

The order of the example and its ten strict inclusions.
-/

namespace TernaryCones

open scoped MonomialOrder

/-- The sequence that is compared lexicographically. -/
noncomputable def key : (Fin 3 →₀ ℕ) →+ ℕ ×ₗ ℕ ×ₗ ℕ where
  toFun α := toLex (α 0 + α 1, toLex (α 0, α 2))
  map_zero' := rfl
  map_add' α β := by
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, add_add_add_comm]
    rfl

/-- The exponent with a given sequence. -/
noncomputable def unkey (k : ℕ ×ₗ ℕ ×ₗ ℕ) : Fin 3 →₀ ℕ :=
  mon (ofLex (ofLex k).2).1 ((ofLex k).1 - (ofLex (ofLex k).2).1) (ofLex (ofLex k).2).2

theorem unkey_key : Function.LeftInverse unkey key := by
  intro α
  change mon (α 0) (α 0 + α 1 - α 0) (α 2) = α
  rw [Nat.add_sub_cancel_left, ← eq_mon]

/-- The order of the example: compare first `α₀ + α₁`, then `α₀`, then `α₂`. -/
noncomputable def exampleOrder : MonomialOrder.{0, 0} (Fin 3) where
  syn := AddMonoidHom.mrange key
  toSyn := AddEquiv.ofLeftInverse' key unkey_key
  toSyn_monotone := by
    intro α β h
    change key α ≤ key β
    have h0 : α 0 ≤ β 0 := h 0
    have h1 : α 1 ≤ β 1 := h 1
    have h2 : α 2 ≤ β 2 := h 2
    exact Prod.Lex.toLex_mono ⟨add_le_add h0 h1, Prod.Lex.toLex_mono ⟨h0, h2⟩⟩

theorem example_lt {α β : Fin 3 →₀ ℕ} : α ≺[exampleOrder] β ↔ key α < key β := Iff.rfl

theorem example_le {α β : Fin 3 →₀ ℕ} : α ≼[exampleOrder] β ↔ key α ≤ key β := Iff.rfl

theorem key_mon (a b c : ℕ) : key (mon a b c) = toLex (a + b, toLex (a, c)) := by
  change toLex (mon a b c 0 + mon a b c 1, toLex (mon a b c 0, mon a b c 2)) = _
  rw [mon_zero, mon_one, mon_two]

/-- The comparison of two monomials of the example. -/
theorem key_lt {a b c a' b' c' : ℕ} (h : a + b < a' + b' ∨ a + b = a' + b' ∧ a < a') :
    key (mon a b c) < key (mon a' b' c') := by
  rw [key_mon, key_mon, Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl h2⟩

theorem key_strictAnti : StrictAnti fun i : Fin 21 => key (exampleMonomial i) := by
  rw [Fin.strictAnti_iff_succ_lt]
  intro i
  fin_cases i <;> exact key_lt (by norm_num)

theorem exists_index (β : Exponent 5) : ∃ i : Fin 21, β.1 = exampleMonomial i := by
  have hs := sum_exponent β
  rw [eq_mon β.1]
  generalize β.1 0 = a at hs ⊢
  generalize β.1 1 = b at hs ⊢
  generalize β.1 2 = c at hs ⊢
  obtain rfl : a = 5 - b - c := by omega
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hb : b ≤ 5 := by omega
    interval_cases b
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  · have hb : b ≤ 4 := by omega
    interval_cases b
    exacts [⟨6, rfl⟩, ⟨7, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩]
  · have hb : b ≤ 3 := by omega
    interval_cases b
    exacts [⟨11, rfl⟩, ⟨12, rfl⟩, ⟨13, rfl⟩, ⟨14, rfl⟩]
  · have hb : b ≤ 2 := by omega
    interval_cases b
    exacts [⟨15, rfl⟩, ⟨16, rfl⟩, ⟨17, rfl⟩]
  · have hb : b ≤ 1 := by omega
    interval_cases b
    exacts [⟨18, rfl⟩, ⟨19, rfl⟩]
  · obtain rfl : b = 0 := by omega
    exact ⟨20, rfl⟩

theorem degree_exampleMonomial (j : Fin 21) : (exampleMonomial j).degree = 5 := by
  fin_cases j <;> exact (degree_mon _ _ _).trans (by norm_num)

theorem exists_exampleExponent (j : Fin 21) : ∃ α : Exponent 5, α.1 = exampleMonomial j :=
  exists_exponent (degree_exampleMonomial j)

theorem above_eq {α : Exponent 5} {j : Fin 21} (h : α.1 = exampleMonomial j) :
    above exampleOrder α = exampleSet j := by
  ext β
  constructor
  · intro hβ
    obtain ⟨i, hi⟩ := exists_index β
    refine ⟨i, ?_, hi⟩
    have h1 : key (exampleMonomial j) ≤ key (exampleMonomial i) := by
      rw [← h, ← hi]
      exact hβ
    exact (key_strictAnti.le_iff_ge).1 h1
  · rintro ⟨i, hij, hi⟩
    change key α.1 ≤ key β.1
    rw [h, hi]
    exact key_strictAnti.antitone (Fin.le_def.2 hij)

theorem strictlyAbove_eq {α : Exponent 5} {j : ℕ} (hj : j + 1 < 21)
    (h : α.1 = exampleMonomial ⟨j + 1, hj⟩) : strictlyAbove exampleOrder α = exampleSet j := by
  ext β
  constructor
  · intro hβ
    obtain ⟨i, hi⟩ := exists_index β
    refine ⟨i, ?_, hi⟩
    have h1 : key (exampleMonomial ⟨j + 1, hj⟩) < key (exampleMonomial i) := by
      rw [← h, ← hi]
      exact hβ
    have h2 := (key_strictAnti.lt_iff_gt).1 h1
    rw [Fin.lt_def] at h2
    exact Nat.lt_succ_iff.1 h2
  · rintro ⟨i, hij, hi⟩
    change key α.1 < key β.1
    rw [h, hi]
    exact key_strictAnti (Fin.lt_def.2 (Nat.lt_succ_of_le hij))

theorem example_order_one : mon 0 0 1 ≺[exampleOrder] mon 0 1 0 := key_lt (by norm_num)

theorem example_order_zero : mon 0 1 0 ≺[exampleOrder] mon 1 0 0 := key_lt (by norm_num)

theorem example_order_cube : mon 1 0 2 ≺[exampleOrder] mon 0 3 0 := key_lt (by norm_num)

theorem example_equality {j : ℕ} (hj : j ≤ 10) : cone (exampleSet j) = sumsOfSquares 5 := by
  refine cone_eq_sumsOfSquares ?_
  rintro α ⟨i, hij, hi⟩
  have h10 : i ≤ 10 := Fin.le_def.2 (hij.trans hj)
  have h1 : key (exampleMonomial 10) ≤ key (exampleMonomial i) := key_strictAnti.antitone h10
  rw [← hi, eq_mon α.1, show exampleMonomial 10 = mon 0 4 1 from rfl, key_mon, key_mon,
    Prod.Lex.toLex_le_toLex] at h1
  have h2 : 4 ≤ α.1 0 + α.1 1 := by
    rcases h1 with h | h
    · change 0 + 4 < α.1 0 + α.1 1 at h
      omega
    · have h3 : 0 + 4 = α.1 0 + α.1 1 := h.1
      omega
  have := sum_exponent α
  omega

theorem example_strict {j : ℕ} (hj : 11 ≤ j + 1) (hj' : j + 1 < 21) :
    cone (exampleSet j) ⊂ cone (exampleSet (j + 1)) := by
  obtain ⟨α, hα⟩ := exists_exampleExponent ⟨j + 1, hj'⟩
  have hmain := main exampleOrder example_order_one example_order_zero 5 (by norm_num)
  have e1 := strictlyAbove_eq hj' hα
  have e2 : above exampleOrder α = exampleSet (j + 1) := above_eq hα
  rw [← e1, ← e2]
  rcases eq_or_lt_of_le hj with h | h
  · refine hmain.2.2 α ?_ example_order_cube
    obtain rfl : j = 10 := by omega
    rw [hα]
    rfl
  · refine hmain.2.1 α ?_
    rw [hα]
    have : (11 : Fin 21) < ⟨j + 1, hj'⟩ := Fin.lt_def.2 h
    exact key_strictAnti this

/-- The answer for the example. -/
theorem example_main : ExampleStatement := by
  refine ⟨fun i hi => example_equality ?_, fun i hi hi' => ?_⟩
  · unfold exampleIndex
    split_ifs <;> omega
  · have e1 : exampleIndex i = i + 2 := by
      unfold exampleIndex
      rw [if_neg (by omega), if_neg (by omega)]
    have e2 : exampleIndex (i + 1) = i + 2 + 1 := by
      unfold exampleIndex
      rw [if_neg (by omega), if_neg (by omega)]
    rw [e1, e2]
    exact example_strict (by omega) (by omega)

end TernaryCones
