import ZarembaSeven.MiddleSixteen

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The middle law of the fold value at the inner points of the Stern-Brocot path.

Let `γ = W ++ c :: τ` be a word with `q_γ = 7 ^ 4`. For `0 ≤ t ≤ c` the word `W ++ [t]` has
the first column `(Q_t, A_t) = (t q_W + b_W, t a_W + s_W)`, and `mat γ = mat (W ++ [t]) N_t`
with `N_t = [[1, 0], [c - t, 1]] mat τ`. Hence `a_γ Q_t - q_γ A_t = -det W ((c - t) q_τ + a_τ)`:
the error of the fraction `A_t / Q_t` against `a_γ / 7 ^ 4` is the continuant
`E_t = (c - t) q_τ + a_τ`, and with `7 ^ 4 = q_W (c q_τ + a_τ) + b_W q_τ` the product `Q_t E_t` is
at most `4 · 7 ^ 4 / 3 < 3400` whenever `t (c - t) ≤ 3`. So the middle gap
`middle_sixteen_gap` acts at these inner points as well.

* `mat_a_le_q`: `0 ≤ a_w ≤ q_w` for a word with positive letters.
* `semiconvergent_entries`: `Q_t = t q_W + b_W`, `A_t = t a_W + s_W`.
* `semiconvergent_rows`: `Q_t det τ = q_γ s' - b_γ a'` and `A_t det τ = a_γ s' - s_γ a'` with
  `a' = (c - t) q_τ + a_τ`, `s' = (c - t) b_τ + s_τ`.
* `semiconvergent_error`: `a_γ Q_t - q_γ A_t = -det W ((c - t) q_τ + a_τ)`.
* `semiconvergent_size`: `3 Q_t E_t ≤ 4 (q_W (c q_τ + a_τ) + b_W q_τ)` for
  `(c, t) ∈ {(2, 1), (3, 1), (3, 2), (4, 1), (4, 3)}`.
* `semiconvergent_sixteen_gap`: `Q_t E_t ≤ 3400` gives `16 ∤ 6 s' - (6 b_γ + 1) a'`.
* `semiconvergent_sixteen_continuant`: the same at the five inner points above, with no size
  hypothesis.
-/

/-- A word with positive letters has `0 ≤ a_w ≤ q_w`. -/
theorem mat_a_le_q (w : List ℕ) (hw : Pos w) : 0 ≤ (mat w).a ∧ (mat w).a ≤ (mat w).q := by
  rcases w with _ | ⟨y, l⟩
  · simp [mat]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := mat_bounds (y :: l) (List.cons_ne_nil _ _) hw
    exact ⟨by linarith, h5⟩

/-- The first column of `mat (W ++ [t])`: `Q_t = t q_W + b_W` and `A_t = t a_W + s_W`. -/
theorem semiconvergent_entries (W : List ℕ) (t : ℕ) :
    (mat (W ++ [t])).q = t * (mat W).q + (mat W).b ∧
      (mat (W ++ [t])).a = t * (mat W).a + (mat W).s := by
  have ht : mat [t] = ⟨(t : ℤ) * 1 + 0, (t : ℤ) * 0 + 1, 1, 0⟩ := rfl
  rw [mat_append, ht]
  simp only [mul]
  constructor <;> ring

/-- The rows of `N_t⁻¹` at a cut `γ = W ++ c :: τ`: with `a' = (c - t) q_τ + a_τ` and
`s' = (c - t) b_τ + s_τ`, `Q_t det τ = q_γ s' - b_γ a'` and `A_t det τ = a_γ s' - s_γ a'`. -/
theorem semiconvergent_rows (W τ : List ℕ) (c t : ℕ) :
    (mat (W ++ [t])).q * det (mat τ) =
        (mat (W ++ c :: τ)).q * (((c : ℤ) - t) * (mat τ).b + (mat τ).s) -
          (mat (W ++ c :: τ)).b * (((c : ℤ) - t) * (mat τ).q + (mat τ).a) ∧
      (mat (W ++ [t])).a * det (mat τ) =
        (mat (W ++ c :: τ)).a * (((c : ℤ) - t) * (mat τ).b + (mat τ).s) -
          (mat (W ++ c :: τ)).s * (((c : ℤ) - t) * (mat τ).q + (mat τ).a) := by
  have hm : mat (c :: τ) =
      ⟨c * (mat τ).q + (mat τ).a, c * (mat τ).b + (mat τ).s, (mat τ).q, (mat τ).b⟩ := rfl
  have ht : mat [t] = ⟨(t : ℤ) * 1 + 0, (t : ℤ) * 0 + 1, 1, 0⟩ := rfl
  rw [mat_append W (c :: τ), mat_append W [t], hm, ht]
  simp only [mul, det]
  constructor <;> ring

/-- The error of the inner point `A_t / Q_t` against `a_γ / q_γ`:
`a_γ Q_t - q_γ A_t = -det W ((c - t) q_τ + a_τ)`. -/
theorem semiconvergent_error (W τ : List ℕ) (c t : ℕ) :
    (mat (W ++ c :: τ)).a * (mat (W ++ [t])).q - (mat (W ++ c :: τ)).q * (mat (W ++ [t])).a =
      -det (mat W) * (((c : ℤ) - t) * (mat τ).q + (mat τ).a) := by
  have hm : mat (c :: τ) =
      ⟨c * (mat τ).q + (mat τ).a, c * (mat τ).b + (mat τ).s, (mat τ).q, (mat τ).b⟩ := rfl
  have ht : mat [t] = ⟨(t : ℤ) * 1 + 0, (t : ℤ) * 0 + 1, 1, 0⟩ := rfl
  rw [mat_append W (c :: τ), mat_append W [t], hm, ht]
  simp only [mul, det]
  ring

/-- The size of the inner points: for `(c, t) ∈ {(2, 1), (3, 1), (3, 2), (4, 1), (4, 3)}`,
`0 ≤ β ≤ u` and `0 ≤ α ≤ v`, `3 (t u + β)((c - t) v + α) ≤ 4 (u (c v + α) + β v)`. -/
theorem semiconvergent_size (u β v α : ℤ) (c t : ℕ)
    (hct : (c = 2 ∧ t = 1) ∨ (c = 3 ∧ (t = 1 ∨ t = 2)) ∨ (c = 4 ∧ (t = 1 ∨ t = 3)))
    (hu : 0 ≤ u) (hβ0 : 0 ≤ β) (hβ : β ≤ u) (hv : 0 ≤ v) (hα0 : 0 ≤ α) (hα : α ≤ v) :
    3 * (((t : ℤ) * u + β) * (((c : ℤ) - t) * v + α)) ≤ 4 * (u * ((c : ℤ) * v + α) + β * v) := by
  have p1 : 0 ≤ u * v := mul_nonneg hu hv
  have p2 : 0 ≤ (u - β) * v := mul_nonneg (by linarith) hv
  have p3 : 0 ≤ (u - β) * α := mul_nonneg (by linarith) hα0
  have p4 : 0 ≤ u * (v - α) := mul_nonneg hu (by linarith)
  have p5 : 0 ≤ β * (v - α) := mul_nonneg hβ0 (by linarith)
  have p6 : 0 ≤ u * α := mul_nonneg hu hα0
  rcases hct with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> push_cast <;> nlinarith

/-- The middle law at an inner point of the Stern-Brocot path: at a cut `γ = W ++ c :: τ` of a
word of `7 ^ 4` with `b_γ ≡ b_U (mod 7 ^ 4)`, every `1 ≤ t ≤ c` with
`Q_t ((c - t) q_τ + a_τ) ≤ 3400` has
`16 ∤ 6 ((c - t) b_τ + s_τ) - (6 b_γ + 1)((c - t) q_τ + a_τ)`. -/
theorem semiconvergent_sixteen_gap (bU bV d k : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV) (hb : bU % 4 = 1)
    (hdk : (2 * bU + 2401) * d - 19208 * k = -1) (W τ : List ℕ) (c t : ℕ)
    (hP : Pos (W ++ c :: τ)) (hγ : (mat (W ++ c :: τ)).q = 7 ^ 4)
    (hB : (7 ^ 4 : ℤ) ∣ (mat (W ++ c :: τ)).b - bU) (ht1 : 1 ≤ t) (htc : t ≤ c)
    (hS : ((t : ℤ) * (mat W).q + (mat W).b) * (((c : ℤ) - t) * (mat τ).q + (mat τ).a) ≤ 3400) :
    ¬ (16 : ℤ) ∣ 6 * (((c : ℤ) - t) * (mat τ).b + (mat τ).s) -
      (6 * (mat (W ++ c :: τ)).b + 1) * (((c : ℤ) - t) * (mat τ).q + (mat τ).a) := by
  obtain ⟨L, t', hL, hLt⟩ := fold_middle_residue bU d k (W ++ c :: τ) hb hdk hγ hB
  have hdk' : (2 * bU + 7 ^ 4) * d - 8 * 7 ^ 4 * k = -1 := by linear_combination hdk
  have hPW : Pos W := fun x hx => hP x (List.mem_append_left _ hx)
  have hPc : Pos (c :: τ) := fun x hx => hP x (List.mem_append_right _ hx)
  have hPt : Pos τ := fun x hx => hPc x (List.mem_cons_of_mem _ hx)
  obtain ⟨-, hqrow⟩ := prefix_rows W (c :: τ)
  have hq2 : (mat (c :: τ)).q = c * (mat τ).q + (mat τ).a := rfl
  have ha2 : (mat (c :: τ)).a = (mat τ).q := rfl
  rw [ha2, hq2, hγ] at hqrow
  have hq1 := one_le_mat_q W hPW
  have hqt := one_le_mat_q τ hPt
  obtain ⟨hb0, -⟩ := b_le_q W hPW
  obtain ⟨hat, -⟩ := mat_a_le_q τ hPt
  obtain ⟨hSq, -⟩ := semiconvergent_entries W t
  have ht1' : (1 : ℤ) ≤ t := by exact_mod_cast ht1
  have htc' : (t : ℤ) ≤ c := by exact_mod_cast htc
  have hεε : det (mat (W ++ c :: τ)) * det (mat (W ++ c :: τ)) = 1 := by
    rcases det_mat_unit (W ++ c :: τ) with h | h <;> rw [h] <;> norm_num
  have hdd : det (mat τ) * det (mat τ) = 1 := by
    rcases det_mat_unit τ with h | h <;> rw [h] <;> norm_num
  have hcopS : IsCoprime (mat (W ++ [t])).q (mat (W ++ [t])).a := (a_coprime_q (W ++ [t])).symm
  have hQ1 : 1 ≤ (mat (W ++ [t])).q := by
    rw [hSq]
    nlinarith
  have e0 : (t : ℤ) ≤ (c : ℤ) * (mat τ).q + (mat τ).a := by
    have h := mul_le_mul_of_nonneg_left hqt (show (0 : ℤ) ≤ c by positivity)
    linarith
  have e1 : (t : ℤ) * (mat W).q ≤ (mat W).q * ((c : ℤ) * (mat τ).q + (mat τ).a) := by
    have h := mul_le_mul_of_nonneg_left e0 (show (0 : ℤ) ≤ (mat W).q by linarith)
    nlinarith
  have e2 : (mat W).b ≤ (mat W).b * (mat τ).q := le_mul_of_one_le_right hb0 hqt
  have hQle : (mat (W ++ [t])).q ≤ 7 ^ 4 := by
    rw [hSq]
    linarith
  have herr := semiconvergent_error W τ c t
  rw [hγ] at herr
  have hE0 : 0 ≤ ((c : ℤ) - t) * (mat τ).q + (mat τ).a := by nlinarith
  have habs : |(mat (W ++ c :: τ)).a * (mat (W ++ [t])).q - 7 ^ 4 * (mat (W ++ [t])).a| =
      ((c : ℤ) - t) * (mat τ).q + (mat τ).a := by
    rw [herr]
    rcases det_mat_unit W with h | h <;> rw [h]
    · rw [neg_mul, one_mul, abs_neg, abs_of_nonneg hE0]
    · rw [neg_neg, one_mul, abs_of_nonneg hE0]
  have hD : (mat (W ++ [t])).q *
      |(mat (W ++ c :: τ)).a * (mat (W ++ [t])).q - 7 ^ 4 * (mat (W ++ [t])).a| ≤ 3400 := by
    rw [habs, hSq]
    exact hS
  have hgap : ¬ (16 : ℤ) ∣ L * (mat (W ++ [t])).q + det (mat (W ++ c :: τ)) * (mat (W ++ [t])).a :=
    fun h16 => middle_sixteen_gap bU bV d k (mat (W ++ c :: τ)).a (det (mat (W ++ c :: τ))) L
      (mat (W ++ [t])).q (mat (W ++ [t])).a w hw hV hq ha hdk' hεε hL hcopS hQ1 hQle h16 hD
  obtain ⟨F1, F2⟩ := semiconvergent_rows W τ c t
  have hid := middle_split_identity (mat (W ++ [t])).q (mat (W ++ [t])).a (mat (W ++ c :: τ)).q
    (mat (W ++ c :: τ)).b (mat (W ++ c :: τ)).a (mat (W ++ c :: τ)).s (det (mat τ))
    (((c : ℤ) - t) * (mat τ).b + (mat τ).s) (((c : ℤ) - t) * (mat τ).q + (mat τ).a)
    (det (mat (W ++ c :: τ))) L t' F1 F2 hγ rfl hεε hLt
  exact fun h16 => hgap (sixteen_dvd_of_unit_mul _ _ _ _ hdd hid h16)

/-- The inner points where the size bound holds for every word of `7 ^ 4`: at a cut
`γ = W ++ c :: τ` with `(c, t) ∈ {(2, 1), (3, 1), (3, 2), (4, 1), (4, 3)}`,
`16 ∤ 6 ((c - t) b_τ + s_τ) - (6 b_γ + 1)((c - t) q_τ + a_τ)`. Read on the word of
`b_γ / 7 ^ 4`, whose convergents are `p_i / q_i = b_τ / q_τ` with previous `s_τ / a_τ`: with
`X_i = 6 p_i - (6 b_γ + 1) q_i` and the next letter `c`, `16 ∤ s X_i + X_(i-1)` for `s = c - t`. -/
theorem semiconvergent_sixteen_continuant (bU bV d k : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV) (hb : bU % 4 = 1)
    (hdk : (2 * bU + 2401) * d - 19208 * k = -1) (W τ : List ℕ) (c t : ℕ)
    (hP : Pos (W ++ c :: τ)) (hγ : (mat (W ++ c :: τ)).q = 7 ^ 4)
    (hB : (7 ^ 4 : ℤ) ∣ (mat (W ++ c :: τ)).b - bU)
    (hct : (c = 2 ∧ t = 1) ∨ (c = 3 ∧ (t = 1 ∨ t = 2)) ∨ (c = 4 ∧ (t = 1 ∨ t = 3))) :
    ¬ (16 : ℤ) ∣ 6 * (((c : ℤ) - t) * (mat τ).b + (mat τ).s) -
      (6 * (mat (W ++ c :: τ)).b + 1) * (((c : ℤ) - t) * (mat τ).q + (mat τ).a) := by
  have hPW : Pos W := fun x hx => hP x (List.mem_append_left _ hx)
  have hPc : Pos (c :: τ) := fun x hx => hP x (List.mem_append_right _ hx)
  have hPt : Pos τ := fun x hx => hPc x (List.mem_cons_of_mem _ hx)
  obtain ⟨-, hqrow⟩ := prefix_rows W (c :: τ)
  have hq2 : (mat (c :: τ)).q = c * (mat τ).q + (mat τ).a := rfl
  have ha2 : (mat (c :: τ)).a = (mat τ).q := rfl
  rw [ha2, hq2, hγ] at hqrow
  have hq1 := one_le_mat_q W hPW
  have hqt := one_le_mat_q τ hPt
  obtain ⟨hb0, hb1⟩ := b_le_q W hPW
  obtain ⟨hat, haq⟩ := mat_a_le_q τ hPt
  have hsz := semiconvergent_size (mat W).q (mat W).b (mat τ).q (mat τ).a c t hct (by linarith) hb0
    hb1 (by linarith) hat haq
  have ht1 : 1 ≤ t := by
    rcases hct with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ <;> norm_num
  have htc : t ≤ c := by
    rcases hct with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> norm_num
  refine semiconvergent_sixteen_gap bU bV d k w hw hV hq ha hb hdk W τ c t hP hγ hB ht1 htc ?_
  have e : (7 : ℤ) ^ 4 = 2401 := by norm_num
  rw [← hqrow, e] at hsz
  linarith

end ZarembaSeven
