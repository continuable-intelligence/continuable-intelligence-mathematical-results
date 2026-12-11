import TernaryCones.Equality
import TernaryCones.RowOne
import TernaryCones.RowZero

set_option autoImplicit false

/-!
# The theorem
-/

namespace TernaryCones

open scoped MonomialOrder

variable {d : ℕ} {m : MonomialOrder.{0, 0} (Fin 3)}

/-- A strict inclusion from a triangle. -/
theorem strict_of_triangle {α : Exponent d} (π κ c : Exponent d) (hπ : α.1 ≼[m] π.1)
    (hκ : α.1 ≼[m] κ.1) (hc : α.1 ≼[m] c.1) (h : α.1 + π.1 + κ.1 = c.1 + c.1 + c.1)
    (k11 k12 k21 k22 : ℤ) (hdet : k11 * k22 - k12 * k21 ≠ 0)
    (hμ1 : k11 * α.1 1 + k21 * α.1 2 = k11 * c.1 1 + k21 * c.1 2 + 1)
    (hμ2 : k12 * α.1 1 + k22 * α.1 2 = k12 * c.1 1 + k22 * c.1 2)
    (hπ1 : k11 * π.1 1 + k21 * π.1 2 = k11 * c.1 1 + k21 * c.1 2)
    (hπ2 : k12 * π.1 1 + k22 * π.1 2 = k12 * c.1 1 + k22 * c.1 2 + 1) :
    cone (strictlyAbove m α) ⊂ cone (above m α) :=
  strict_of_exists α ⟨triangleForm α π κ c,
    triangle_mem (show α ∈ above m α from le_refl _) hπ hκ hc h,
    triangle_notMem (fun _ hβ _ hγ => add_ne α hβ hγ) h k11 k12 k21 k22 hdet hμ1 hμ2 hπ1 hπ2⟩

variable (h21 : mon 0 0 1 ≺[m] mon 0 1 0) (h10 : mon 0 1 0 ≺[m] mon 1 0 0)

include h21 h10

/-- The equalities. -/
theorem part_one (hd : 2 ≤ d) (α : Exponent d) (hα : mon (d - 2) 0 2 ≺[m] α.1) :
    cone (above m α) = sumsOfSquares d := by
  refine cone_eq_sumsOfSquares fun β hβ => ?_
  by_contra hb
  push Not at hb
  have hs := sum_exponent β
  have h1 : β.1 ≼[m] mon (d - 2) 0 2 := by
    rw [eq_mon β.1]
    exact dominance_le h21 h10 (by omega) (by omega) (by omega)
  exact absurd (lt_of_lt_of_le hα (le_trans hβ h1)) (lt_irrefl _)

/-- The exponent of the last variable is at least two. -/
theorem case_two {a b : ℕ} (h : a + b ≤ d) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    cone (strictlyAbove m (ex d a b h)) ⊂ cone (above m (ex d a b h)) := by
  refine strict_of_triangle (ex d (a + 1) (b - 1) (by omega)) (ex d (a - 1) (b - 2) (by omega))
    (ex d a (b - 1) (by omega)) ?_ ?_ ?_ ?_ 0 1 1 0 (by norm_num) ?_ ?_ ?_ ?_
  · exact dominance_le h21 h10 (by omega) (by omega) (by omega)
  · exact dominance_le h21 h10 (by omega) (by omega) (by omega)
  · exact dominance_le h21 h10 (by omega) (by omega) (by omega)
  · simp only [ex_val, mon_add]
    rw [mon_inj]
    omega
  all_goals simp only [ex_val, mon_one, mon_two]
  all_goals omega

theorem case_column {b : ℕ} (h : 0 + b ≤ d) (hb : 3 ≤ b) :
    cone (strictlyAbove m (ex d 0 b h)) ⊂ cone (above m (ex d 0 b h)) := by
  refine strict_of_triangle (ex d 1 (b - 3) (by omega)) (ex d 2 (b - 3) (by omega))
    (ex d 1 (b - 2) (by omega)) ?_ ?_ ?_ ?_ (-1) (-2) 0 (-1) (by norm_num) ?_ ?_ ?_ ?_
  · exact dominance_le h21 h10 (by omega) (by omega) (by omega)
  · exact dominance_le h21 h10 (by omega) (by omega) (by omega)
  · exact dominance_le h21 h10 (by omega) (by omega) (by omega)
  · simp only [ex_val, mon_add]
    rw [mon_inj]
    omega
  all_goals simp only [ex_val, mon_one, mon_two]
  all_goals omega

/-- The monomial `x₀ ^ (d - 2) * x₂ ^ 2`. -/
theorem case_corner (hd : 3 ≤ d) (h3 : mon 1 0 2 ≺[m] mon 0 3 0) :
    cone (strictlyAbove m (ex d 0 2 (by omega))) ⊂ cone (above m (ex d 0 2 (by omega))) := by
  refine strict_of_triangle (ex d 3 0 (by omega)) (ex d 0 1 (by omega))
    (ex d 1 1 (by omega)) ?_ ?_ ?_ ?_ 1 1 2 1 (by norm_num) ?_ ?_ ?_ ?_
  · refine le_of_lt (trade m (γ := mon 1 0 2) (δ := mon 0 3 0) ?_ h3)
    simp only [ex_val, mon_add]
    rw [mon_inj]
    omega
  · exact dominance_le h21 h10 (by omega) (by omega) (by omega)
  · exact dominance_le h21 h10 (by omega) (by omega) (by omega)
  · simp only [ex_val, mon_add]
    rw [mon_inj]
    omega
  all_goals simp only [ex_val, mon_one, mon_two]
  all_goals norm_num

theorem case_one {a : ℕ} (h : a + 1 ≤ d) (hd : 3 ≤ d) (hv : (ex d a 1 h).1 ≺[m] mon (d - 2) 0 2) :
    cone (strictlyAbove m (ex d a 1 h)) ⊂ cone (above m (ex d a 1 h)) := by
  have ha : 2 ≤ a := by
    by_contra hcon
    have h1 : mon (d - 2) 0 2 ≼[m] (ex d a 1 h).1 :=
      dominance_le h21 h10 (by omega) (by omega) (by omega)
    exact absurd (lt_of_lt_of_le hv h1) (lt_irrefl _)
  refine strict_of_exists _ ⟨rowForm (a := a) h (by omega), rowForm_mem ha h (by omega) ?_ ?_ ?_,
    rowForm_notMem ha h (by omega) fun _ hβ _ hγ => add_ne _ hβ hγ⟩
  · exact dominance_le h21 h10 (by omega) (by omega) (by omega)
  · change (ex d a 1 h).1 ≼[m] mon (d - 0 - 2) 0 2
    rw [Nat.sub_zero]
    exact hv.le
  · intro i
    exact dominance_le h21 h10 (by omega) (by omega) (by omega)

theorem case_zero {a : ℕ} (h : a + 0 ≤ d) (hd : 3 ≤ d)
    (hv : (ex d a 0 h).1 ≺[m] mon (d - 2) 0 2) :
    cone (strictlyAbove m (ex d a 0 h)) ⊂ cone (above m (ex d a 0 h)) := by
  have ha : 3 ≤ a := by
    by_contra hcon
    have h1 : mon (d - 2) 0 2 ≼[m] (ex d a 0 h).1 :=
      dominance_le h21 h10 (by omega) (by omega) (by omega)
    exact absurd (lt_of_lt_of_le hv h1) (lt_irrefl _)
  have hhalf : ∀ k (hk : k + 1 ≤ d), 2 * k ≤ a → (ex d a 0 h).1 ≼[m] (ex d k 1 hk).1 := by
    intro k hk hka
    by_contra hcon
    have hlt : m.toSyn (ex d k 1 hk).1 < m.toSyn (ex d a 0 h).1 := not_le.1 hcon
    have h1 : m.toSyn (mon (d - 2) 0 2 + (ex d a 0 h).1) ≤
        m.toSyn ((ex d k 1 hk).1 + (ex d k 1 hk).1) := by
      rw [ex_add, ex_val, mon_add]
      exact dominance_le h21 h10 (by omega) (by omega) (by omega)
    rw [map_add, map_add] at h1
    have h2 : m.toSyn (ex d a 0 h).1 + m.toSyn (ex d a 0 h).1 <
        m.toSyn (mon (d - 2) 0 2) + m.toSyn (ex d a 0 h).1 := by
      exact add_lt_add_of_lt_of_le hv le_rfl
    exact absurd ((add_lt_add hlt hlt).trans (h2.trans_le h1)) (lt_irrefl _)
  have hcorner : (ex d a 0 h).1 ≼[m] (ex d 0 2 (by omega)).1 := by
    change (ex d a 0 h).1 ≼[m] mon (d - 0 - 2) 0 2
    rw [Nat.sub_zero]
    exact hv.le
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hd' : 2 * j + 4 ≤ d := by omega
    refine strict_of_exists _ ⟨zeroForm hd', zeroForm_mem hd' ?_ ?_ ?_,
      zeroForm_notMem hd' fun _ hβ _ hγ => add_ne (m := m) (ex d (2 * (j + 2)) 0 h) hβ hγ⟩
    · intro i
      exact dominance_le h21 h10 (by omega) (by omega) (by omega)
    · intro i
      exact hhalf _ _ (by omega)
    · exact hcorner
  · refine strict_of_triangle (ex d 0 2 (by omega)) (ex d (k - 1) 1 (by omega))
      (ex d k 1 (by omega)) hcorner (hhalf _ _ (by omega)) (hhalf _ _ (by omega)) ?_
      1 1 k (k + 1) (by ring_nf; norm_num) ?_ ?_ ?_ ?_
    · simp only [ex_val, mon_add]
      rw [mon_inj]
      omega
    all_goals simp only [ex_val, mon_one, mon_two]
    all_goals push_cast
    all_goals ring

/-- The strict inclusions after `x₀ ^ (d - 2) * x₂ ^ 2`. -/
theorem part_two (hd : 3 ≤ d) (α : Exponent d) (hα : α.1 ≺[m] mon (d - 2) 0 2) :
    cone (strictlyAbove m α) ⊂ cone (above m α) := by
  obtain ⟨a, b, h, rfl⟩ : ∃ a b, ∃ h : a + b ≤ d, α = ex d a b h := ⟨_, _, _, eq_ex α⟩
  rcases b with _ | _ | b
  · exact case_zero h21 h10 h hd hα
  · exact case_one h21 h10 h hd hα
  · rcases a with _ | a
    · rcases b with _ | b
      · refine absurd hα ?_
        change ¬mon (d - 0 - 2) 0 2 ≺[m] mon (d - 2) 0 2
        rw [Nat.sub_zero]
        exact lt_irrefl _
      · exact case_column h21 h10 h (by omega)
    · exact case_two h21 h10 h (by omega) (by omega)

theorem part_three (hd : 3 ≤ d) (α : Exponent d) (hα : α.1 = mon (d - 2) 0 2)
    (h3 : mon 1 0 2 ≺[m] mon 0 3 0) : cone (strictlyAbove m α) ⊂ cone (above m α) := by
  obtain rfl : α = ex d 0 2 (by omega) := Subtype.ext (by rw [hα, ex_val, Nat.sub_zero])
  exact case_corner h21 h10 hd h3

omit h21 h10

/-- The main theorem. -/
theorem main : Statement := fun _ h21 h10 _ hd =>
  ⟨part_one h21 h10 (by omega), part_two h21 h10 hd, part_three h21 h10 hd⟩

end TernaryCones
