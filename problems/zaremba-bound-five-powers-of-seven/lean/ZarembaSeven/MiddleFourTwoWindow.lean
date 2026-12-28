import ZarembaSeven.MiddleSemiconvergent

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The window law of the size bound at the inner point `(c, t) = (4, 2)`.

At a cut `γ = W ++ 4 :: τ` of a word with `q_γ = 7 ^ 4` the inner Stern-Brocot point `t = 2` has
`Q_2 E_2 = (2 q_W + b_W)(2 q_τ + a_τ) = 7 ^ 4 (2 + y)(2 + x) / (4 + x + y)`, where
`x = a_τ / q_τ` and `y = b_W / q_W`. The bound `Q_2 E_2 ≤ 3400` of `semiconvergent_sixteen_gap`
holds as soon as `x ≤ 1 / 2` or `y ≤ 1 / 2`: as soon as one of the two letters next to the
letter `4` is at least two, or the cut is at an end of the word. It fails only near
`x = y = 1`, where `9 > 6 · 3400 / 2401`.

* `four_two_window_size`: `2 α ≤ v ∨ 2 β ≤ u` gives
  `2401 (2 u + β)(2 v + α) ≤ 3400 (u (4 v + α) + β v)`.
* `tail_head_window`: `2 ≤ e` gives `2 a_τ ≤ q_τ` for `τ = e :: τ'`.
* `prefix_last_window`: `2 ≤ f` gives `2 b_W ≤ q_W` for `W = W' ++ [f]`.
* `semiconvergent_four_two_window`: `16 ∤ 6 (2 b_τ + s_τ) - (6 b_γ + 1)(2 q_τ + a_τ)`
  when `2 a_τ ≤ q_τ ∨ 2 b_W ≤ q_W`.
* `semiconvergent_four_two_letters`: the same law at `γ = W' ++ [f] ++ 4 :: e :: τ'`
  when `2 ≤ e ∨ 2 ≤ f`.
-/

/-- The size bound at `(c, t) = (4, 2)` on the window: with `0 ≤ β ≤ u`, `0 ≤ α ≤ v` and
`2 α ≤ v` or `2 β ≤ u`, `2401 (2 u + β)(2 v + α) ≤ 3400 (u (4 v + α) + β v)`. -/
theorem four_two_window_size (u β v α : ℤ) (hu : 0 ≤ u) (hβ0 : 0 ≤ β) (hβ : β ≤ u)
    (hv : 0 ≤ v) (hα0 : 0 ≤ α) (hα : α ≤ v) (hwin : 2 * α ≤ v ∨ 2 * β ≤ u) :
    2401 * ((2 * u + β) * (2 * v + α)) ≤ 3400 * (u * (4 * v + α) + β * v) := by
  have p0 : 0 ≤ u * v := mul_nonneg hu hv
  rcases hwin with h | h
  · have p1 : 0 ≤ u * (v - 2 * α) := mul_nonneg hu (by linarith)
    have p2 : 0 ≤ v * (u - β) := mul_nonneg hv (by linarith)
    have p3 : 0 ≤ α * (u - β) := mul_nonneg hα0 (by linarith)
    nlinarith
  · have p1 : 0 ≤ v * (u - 2 * β) := mul_nonneg hv (by linarith)
    have p2 : 0 ≤ u * (v - α) := mul_nonneg hu (by linarith)
    have p3 : 0 ≤ β * (v - α) := mul_nonneg hβ0 (by linarith)
    nlinarith

/-- A first letter `e ≥ 2` of `τ = e :: τ'` gives `2 a_τ ≤ q_τ`. -/
theorem tail_head_window (e : ℕ) (τ' : List ℕ) (hP : Pos τ') (he : 2 ≤ e) :
    2 * (mat (e :: τ')).a ≤ (mat (e :: τ')).q := by
  have hq : (mat (e :: τ')).q = (e : ℤ) * (mat τ').q + (mat τ').a := rfl
  have ha : (mat (e :: τ')).a = (mat τ').q := rfl
  rw [hq, ha]
  have h1 := one_le_mat_q τ' hP
  obtain ⟨h2, -⟩ := mat_a_le_q τ' hP
  have he' : (2 : ℤ) ≤ e := by exact_mod_cast he
  nlinarith

/-- A last letter `f ≥ 2` of `W = W' ++ [f]` gives `2 b_W ≤ q_W`. -/
theorem prefix_last_window (W' : List ℕ) (f : ℕ) (hP : Pos W') (hf : 2 ≤ f) :
    2 * (mat (W' ++ [f])).b ≤ (mat (W' ++ [f])).q := by
  obtain ⟨hq, -⟩ := semiconvergent_entries W' f
  have hb : (mat (W' ++ [f])).b = (mat W').q := by
    rw [mat_append]
    simp [mul, mat]
  rw [hq, hb]
  have h1 := one_le_mat_q W' hP
  obtain ⟨h2, -⟩ := b_le_q W' hP
  have hf' : (2 : ℤ) ≤ f := by exact_mod_cast hf
  nlinarith

/-- The middle law at the inner point `t = 2` of a letter `4` on the window: at a cut
`γ = W ++ 4 :: τ` of a word of `7 ^ 4` with `b_γ ≡ b_U (mod 7 ^ 4)`, if `2 a_τ ≤ q_τ` or
`2 b_W ≤ q_W` then `16 ∤ 6 (2 b_τ + s_τ) - (6 b_γ + 1)(2 q_τ + a_τ)`. Read on the word of
`b_γ / 7 ^ 4`: `16 ∤ 2 X_i + X_(i-1)` at a letter `4` unless both of its neighbours are `1`. -/
theorem semiconvergent_four_two_window (bU bV d k : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV) (hb : bU % 4 = 1)
    (hdk : (2 * bU + 2401) * d - 19208 * k = -1) (W τ : List ℕ)
    (hP : Pos (W ++ 4 :: τ)) (hγ : (mat (W ++ 4 :: τ)).q = 7 ^ 4)
    (hB : (7 ^ 4 : ℤ) ∣ (mat (W ++ 4 :: τ)).b - bU)
    (hwin : 2 * (mat τ).a ≤ (mat τ).q ∨ 2 * (mat W).b ≤ (mat W).q) :
    ¬ (16 : ℤ) ∣ 6 * (2 * (mat τ).b + (mat τ).s) -
      (6 * (mat (W ++ 4 :: τ)).b + 1) * (2 * (mat τ).q + (mat τ).a) := by
  have hPW : Pos W := fun x hx => hP x (List.mem_append_left _ hx)
  have hPc : Pos (4 :: τ) := fun x hx => hP x (List.mem_append_right _ hx)
  have hPt : Pos τ := fun x hx => hPc x (List.mem_cons_of_mem _ hx)
  obtain ⟨-, hqrow⟩ := prefix_rows W (4 :: τ)
  have hq2 : (mat (4 :: τ)).q = ((4 : ℕ) : ℤ) * (mat τ).q + (mat τ).a := rfl
  have ha2 : (mat (4 :: τ)).a = (mat τ).q := rfl
  rw [ha2, hq2, hγ] at hqrow
  have hq1 := one_le_mat_q W hPW
  have hqt := one_le_mat_q τ hPt
  obtain ⟨hb0, hb1⟩ := b_le_q W hPW
  obtain ⟨hat, haq⟩ := mat_a_le_q τ hPt
  have hsz := four_two_window_size (mat W).q (mat W).b (mat τ).q (mat τ).a (by linarith) hb0
    hb1 (by linarith) hat haq hwin
  have e2 : ((4 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = 2 := by norm_num
  have hS : (((2 : ℕ) : ℤ) * (mat W).q + (mat W).b) *
      ((((4 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) * (mat τ).q + (mat τ).a) ≤ 3400 := by
    rw [e2]
    push_cast at hqrow ⊢
    nlinarith
  have h := semiconvergent_sixteen_gap bU bV d k w hw hV hq ha hb hdk W τ 4 2 hP hγ hB
    (by norm_num) (by norm_num) hS
  rw [e2] at h
  exact h

/-- The letter form of the window law: at `γ = W' ++ [f] ++ 4 :: e :: τ'` with `2 ≤ e` or
`2 ≤ f`, `16 ∤ 6 (2 b_τ + s_τ) - (6 b_γ + 1)(2 q_τ + a_τ)` for `τ = e :: τ'`. -/
theorem semiconvergent_four_two_letters (bU bV d k : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV) (hb : bU % 4 = 1)
    (hdk : (2 * bU + 2401) * d - 19208 * k = -1) (W' τ' : List ℕ) (e f : ℕ)
    (hP : Pos (W' ++ [f] ++ 4 :: e :: τ')) (hγ : (mat (W' ++ [f] ++ 4 :: e :: τ')).q = 7 ^ 4)
    (hB : (7 ^ 4 : ℤ) ∣ (mat (W' ++ [f] ++ 4 :: e :: τ')).b - bU) (hef : 2 ≤ e ∨ 2 ≤ f) :
    ¬ (16 : ℤ) ∣ 6 * (2 * (mat (e :: τ')).b + (mat (e :: τ')).s) -
      (6 * (mat (W' ++ [f] ++ 4 :: e :: τ')).b + 1) *
        (2 * (mat (e :: τ')).q + (mat (e :: τ')).a) := by
  have hPW' : Pos W' := fun x hx => hP x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hPt' : Pos τ' := fun x hx =>
    hP x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
  have hwin : 2 * (mat (e :: τ')).a ≤ (mat (e :: τ')).q ∨
      2 * (mat (W' ++ [f])).b ≤ (mat (W' ++ [f])).q := by
    rcases hef with h | h
    · exact Or.inl (tail_head_window e τ' hPt' h)
    · exact Or.inr (prefix_last_window W' f hPW' h)
  exact semiconvergent_four_two_window bU bV d k w hw hV hq ha hb hdk (W' ++ [f]) (e :: τ') hP hγ hB
    hwin

end ZarembaSeven
