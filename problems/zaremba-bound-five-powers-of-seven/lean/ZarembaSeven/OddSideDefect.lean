import ZarembaSeven.OddSideDepth

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The odd row at a name without the side condition.

* `odd_demand_defect`: at every name `U` (no side condition) the odd productions of
  `P = X 1 U`, `Q = Y 1 U` carry every field of an `OddRow` except the link denominator, which is
  replaced by the defect law `s P s Q ∣ s U · s (Y 1 P) s (Y 1 Q)` (the link `(Y 1 P, Y 1 Q)` of
  `hprod` with `m = s P s Q` and `n = 7 s U - x s P s Q`, and `m` prime to seven).
* `defect_gap_depth_two` (obstruction, fixed certificate): at a name with cofactor `2` and odd
  halves of cofactors `(2, 12)` (the left child triple `(2, 2, 12)` of `odd_row_side_gap_two`) the
  grandchild data `(f₁, L₁, f₂, L₂) = (1, 3, 8, 4)` meet every field of `odd_demand_defect`; the
  child triple `(2, 1, 3)` is side-coprime while `(12, 8, 4)` is not: the row calculus with the
  defect law does not restore the side condition two layers down.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`); the fixed data of
`defect_gap_depth_two` are checked by `norm_num` on their numerals. -/

/-- (Odd row with the gcd defect) At every name `U` the odd productions of `X 1 U` and `Y 1 U`
satisfy the equal `κ`, the defect law of the link denominator, the cofactor laws of the link, the
odd height windows and the gcd-closed triples. -/
theorem odd_demand_defect {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (U : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n) :
    s (Y 1 U) * s (X 1 (X 1 U)) * s (Y 1 (Y 1 U)) =
        s (X 1 U) * s (X 1 (Y 1 U)) * s (Y 1 (X 1 U)) ∧
      s (X 1 U) * s (Y 1 U) ∣ s U * (s (Y 1 (X 1 U)) * s (Y 1 (Y 1 U))) ∧
      s (Y 1 (X 1 U)) ∣ s (X 1 U) * s (Y 1 U) * s (Y 1 (Y 1 U)) ∧
      s (Y 1 (Y 1 U)) ∣ s (X 1 U) * s (Y 1 U) * s (Y 1 (X 1 U)) ∧
      13 * (s (X 1 (X 1 U)) * s (Y 1 (X 1 U))) ≤ 294 * s (X 1 U) ∧
      13 * (s (X 1 (Y 1 U)) * s (Y 1 (Y 1 U))) ≤ 294 * s (Y 1 U) ∧
      294 * s (X 1 U) ≤ 239 * (s (X 1 (X 1 U)) * s (Y 1 (X 1 U))) ∧
      294 * s (Y 1 U) ≤ 239 * (s (X 1 (Y 1 U)) * s (Y 1 (Y 1 U))) ∧
      GcdClosed (s (X 1 U)) (s (X 1 (X 1 U))) (s (Y 1 (X 1 U))) ∧
      GcdClosed (s (Y 1 U)) (s (X 1 (Y 1 U))) (s (Y 1 (Y 1 U))) := by
  set P := X 1 U with hP
  set Q := Y 1 U with hQ
  have hl : (Y 1 P, Y 1 Q, 7 * s U + s P * s Q * (-x 1 U), s P * s Q) ∈ Λ := by
    have := hprod 1 (by norm_num) 1 (by norm_num) U
    have e : (7 : ℤ) ^ 1 * s U - x 1 U * s (X 1 U) * s (Y 1 U) =
        7 * s U + s P * s Q * (-x 1 U) := by rw [hP, hQ]; ring
    rw [e] at this
    exact this
  have hL := hlink N₀ le_rfl _ _ _ _ hl
  have h1 : s P * s Q ∣ (7 * s U + s P * s Q * (-x 1 U)) * s (Y 1 P) * s (Y 1 Q) * 7 ^ N₀ :=
    ⟨s (Y 1 Q) * (W N₀ (Y 1 P)).a - s (Y 1 P) * (W N₀ (Y 1 Q)).a, by linear_combination -hL⟩
  have h2 : s P * s Q ∣ (s U * (s (Y 1 P) * s (Y 1 Q))) * (7 * 7 ^ N₀) := by
    have e : (s U * (s (Y 1 P) * s (Y 1 Q))) * (7 * 7 ^ N₀) =
        (7 * s U + s P * s Q * (-x 1 U)) * s (Y 1 P) * s (Y 1 Q) * 7 ^ N₀ +
          s P * s Q * (x 1 U * s (Y 1 P) * s (Y 1 Q) * 7 ^ N₀) := by ring
    rw [e]
    exact dvd_add h1 (dvd_mul_right _ _)
  have h7PQ : IsCoprime (s P * s Q) 7 := (h7 P).mul_left (h7 Q)
  have hden := (h7PQ.mul_right h7PQ.pow_right).dvd_of_dvd_mul_right h2
  have hcA := isCoprime_a_cofactor (W N₀ (Y 1 P)) (s (Y 1 P)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  have hcB := isCoprime_a_cofactor (W N₀ (Y 1 Q)) (s (Y 1 Q)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  obtain ⟨hlA, hlB⟩ := link_cofactor_law _ _ _ _ _ _ _ hL hcA hcB
  have hk := hlam 1 (by norm_num) 1 (by norm_num) U
  have hkap : s Q * s (X 1 P) * s (Y 1 Q) = s P * s (X 1 Q) * s (Y 1 P) := by
    refine eq_of_signed _ _ (ε (Y 1 P)) (ε (Y 1 Q)) ?_ ?_ (hε _) (hε _) ?_
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · linear_combination hk
  obtain ⟨loP, upP, gP⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends P
  obtain ⟨loQ, upQ, gQ⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends Q
  exact ⟨hkap, hden, hlA, hlB, loP, loQ, upP, upQ, gP, gQ⟩

/-- (Obstruction, depth two; fixed certificate) The data `s U = 2`, `(s P, s Q) = (2, 12)`,
`(f₁, L₁, f₂, L₂) = (1, 3, 8, 4)` meet every field of `odd_demand_defect`; the child triple
`(2, 1, 3)` is side-coprime and `(12, 8, 4)` is not. Checked by `norm_num`. -/
theorem defect_gap_depth_two :
    ((12 : ℤ) * 1 * 4 = 2 * 8 * 3 ∧ (2 : ℤ) * 12 ∣ 2 * (3 * 4) ∧ (3 : ℤ) ∣ 2 * 12 * 4 ∧
      (4 : ℤ) ∣ 2 * 12 * 3 ∧ (13 : ℤ) * (1 * 3) ≤ 294 * 2 ∧ (13 : ℤ) * (8 * 4) ≤ 294 * 12 ∧
      (294 : ℤ) * 2 ≤ 239 * (1 * 3) ∧ (294 : ℤ) * 12 ≤ 239 * (8 * 4) ∧
      GcdClosed 2 1 3 ∧ GcdClosed 12 8 4) ∧
    (IsCoprime ((1 : ℤ) * 3) 2 ∧ IsCoprime (1 : ℤ) 3) ∧ ¬ IsCoprime (12 : ℤ) 4 := by
  refine ⟨⟨by norm_num, ⟨1, by norm_num⟩, ⟨32, by norm_num⟩, ⟨18, by norm_num⟩, by norm_num,
    by norm_num, by norm_num, by norm_num,
    fun d => ⟨fun _ h => h.trans ⟨3, by norm_num⟩, fun h2 h3 => ?_,
      fun h _ => h.trans ⟨2, by norm_num⟩⟩,
    fun d => ⟨fun h12 h8 => ?_, fun _ h => h.trans ⟨2, by norm_num⟩,
      fun _ h => h.trans ⟨3, by norm_num⟩⟩⟩, ⟨⟨-1, 2, by norm_num⟩, ⟨1, 0, by norm_num⟩⟩, ?_⟩
  · have := dvd_sub h3 h2
    norm_num at this
    exact this
  · have := dvd_sub h12 h8
    norm_num at this
    exact this
  · intro h
    have hu := h.isUnit_of_dvd' ⟨3, by norm_num⟩ (dvd_refl 4)
    rw [Int.isUnit_iff] at hu
    omega

end ZarembaSeven
