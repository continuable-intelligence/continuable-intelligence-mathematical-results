import ZarembaSeven.OddSideDepthForm

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The links of the gap row at every depth and the composed tree recursion.

* `gap_link_depth`: at a name `U` with `(s U, s (X 1 U), s (Y 1 U)) = (1, 2, 3)` (the gap
  row), for each `γ < 2` and every bit path `π`: `6 ∣ s (D_π (Y γ P)) s (D_π (Y γ Q))` and
  each of the two cofactors divides `6` times the other, `P = X 1 U`, `Q = Y 1 U`,
  `D_π = xDesc X π` (any connector `x 1 U`).
* `gap_half_link_depth`: at a name `P` with `(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` (the
  gap half): the same with `12` for the pairs `(Y γ (X 1 P), Y γ (Y 1 P))`.
* `pathShift`, `tree_ends_path` (TR^d): `a (W (pathLevel π j) V) / (s V 7 ^ pathLevel π j)` equals
  `a (W j (D_π V)) / (s (D_π V) 7 ^ j)` plus the explicit shift `pathShift π V j`, for every path.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (LP at the gap row) At a name `U` with `(s U, s (X 1 U), s (Y 1 U)) = (1, 2, 3)` the member
`(Y γ (X 1 U), Y γ (Y 1 U))` of the link set carries `(c₂, c₁) = (7 - 6 x 1 U, 6)`, `c₁` prime to
`c₂ 7 ^ N₀`; so along every common `X`-path `6` divides the product of the two cofactors and each
divides `6` times the other, at every depth. -/
theorem gap_link_depth {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (U : ι) (hU : s U = 1) (hP : s (X 1 U) = 2) (hQ : s (Y 1 U) = 3) (γ : ℕ) (hγ : γ < 2)
    (π : List ℕ) (hπ : ∀ g ∈ π, g < 2) :
    s (xDesc X π (Y γ (X 1 U))) ∣ 6 * s (xDesc X π (Y γ (Y 1 U))) ∧
      s (xDesc X π (Y γ (Y 1 U))) ∣ 6 * s (xDesc X π (Y γ (X 1 U))) ∧
      6 ∣ s (xDesc X π (Y γ (X 1 U))) * s (xDesc X π (Y γ (Y 1 U))) := by
  have hl : ∀ n, N₀ ≤ n → 6 * (s (Y γ (Y 1 U)) * (W n (Y γ (X 1 U))).a -
      s (Y γ (X 1 U)) * (W n (Y γ (Y 1 U))).a) =
      (7 - 6 * x 1 U) * s (Y γ (X 1 U)) * s (Y γ (Y 1 U)) * 7 ^ n := by
    intro n hn
    have h := hlink n hn _ _ _ _ (hprod 1 (by norm_num) γ hγ U)
    rw [hU, hP, hQ] at h
    linear_combination h
  have hc : IsCoprime (6 : ℤ) ((7 - 6 * x 1 U) * 7 ^ N₀) := by
    apply IsCoprime.mul_right
    · exact ⟨x 1 U - 1, 1, by ring⟩
    · exact IsCoprime.pow_right ⟨-1, 1, by norm_num⟩
  obtain ⟨d1, d2, d3⟩ := link_path_cofactor N₀ s ε x X Y W hW hq hdet hs hε 6 (7 - 6 * x 1 U)
    π hπ _ _ hl
  exact ⟨d1, d2, d3 hc⟩

/-- (LP at the gap half) At a name `P` with `(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` the member
`(Y γ (X 1 P), Y γ (Y 1 P))` carries `(c₂, c₁) = (14 - 24 x 1 P, 24)`, i.e. the reduced link
`(7 - 12 x 1 P, 12)` with `12` prime to `(7 - 12 x 1 P) 7 ^ N₀`; so along every common `X`-path `12`
divides the product of the two cofactors and each divides `12` times the other, at every depth. -/
theorem gap_half_link_depth {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (P : ι) (hP : s P = 2) (hA' : s (X 1 P) = 2) (hA : s (Y 1 P) = 12) (γ : ℕ) (hγ : γ < 2)
    (π : List ℕ) (hπ : ∀ g ∈ π, g < 2) :
    s (xDesc X π (Y γ (X 1 P))) ∣ 12 * s (xDesc X π (Y γ (Y 1 P))) ∧
      s (xDesc X π (Y γ (Y 1 P))) ∣ 12 * s (xDesc X π (Y γ (X 1 P))) ∧
      12 ∣ s (xDesc X π (Y γ (X 1 P))) * s (xDesc X π (Y γ (Y 1 P))) := by
  have hl : ∀ n, N₀ ≤ n → 12 * (s (Y γ (Y 1 P)) * (W n (Y γ (X 1 P))).a -
      s (Y γ (X 1 P)) * (W n (Y γ (Y 1 P))).a) =
      (7 - 12 * x 1 P) * s (Y γ (X 1 P)) * s (Y γ (Y 1 P)) * 7 ^ n := by
    intro n hn
    have h := hlink n hn _ _ _ _ (hprod 1 (by norm_num) γ hγ P)
    rw [hP, hA', hA] at h
    have h2 : (2 : ℤ) * (12 * (s (Y γ (Y 1 P)) * (W n (Y γ (X 1 P))).a -
        s (Y γ (X 1 P)) * (W n (Y γ (Y 1 P))).a) -
        (7 - 12 * x 1 P) * s (Y γ (X 1 P)) * s (Y γ (Y 1 P)) * 7 ^ n) = 0 := by
      linear_combination h
    linear_combination (mul_eq_zero.1 h2).resolve_left (by norm_num)
  have hc : IsCoprime (12 : ℤ) ((7 - 12 * x 1 P) * 7 ^ N₀) := by
    apply IsCoprime.mul_right
    · exact ⟨7 * x 1 P - 4, 7, by ring⟩
    · exact IsCoprime.pow_right ⟨3, -5, by norm_num⟩
  obtain ⟨d1, d2, d3⟩ := link_path_cofactor N₀ s ε x X Y W hW hq hdet hs hε 12
    (7 - 12 * x 1 P) π hπ _ _ hl
  exact ⟨d1, d2, d3 hc⟩

/-- The shift of the composed tree recursion along the bit path `π` from the level `j`. -/
def pathShift {ι : Type*} (s ε : ι → ℤ) (X Y : ℕ → ι → ι) : List ℕ → ι → ℕ → ℚ
  | [], _, _ => 0
  | γ :: π, V, j => (ε (X γ V) * s (Y γ V) : ℚ) /
      (s (X γ V) * s V * 7 ^ (2 * pathLevel π j + γ)) + pathShift s ε X Y π (X γ V) j

/-- (TR^d, the composed tree recursion) For every bit path `π` and `j ≥ N₀` the ratio of the lower
left entry of `V` at the top level `pathLevel π j` to its denominator equals that of the
`X`-descendant `xDesc X π V` at the level `j` plus the explicit shift `pathShift π V j`;
`tree_ends` is the case of one bit. -/
theorem tree_ends_path {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (j : ℕ) (hj : N₀ ≤ j) (π : List ℕ) (hπ : ∀ g ∈ π, g < 2) :
    ∀ V : ι, ((W (pathLevel π j) V).a : ℚ) / (s V * 7 ^ pathLevel π j) =
      ((W j (xDesc X π V)).a : ℚ) / (s (xDesc X π V) * 7 ^ j) + pathShift s ε X Y π V j := by
  induction π with
  | nil => intro V; simp [pathLevel, xDesc, pathShift]
  | cons γ π ih =>
    intro V
    have hγ : γ < 2 := hπ γ (by simp)
    have hπ' : ∀ g ∈ π, g < 2 := fun g hg => hπ g (by simp [hg])
    have hm : N₀ ≤ pathLevel π j := le_trans hj (le_pathLevel π j)
    obtain ⟨ha, -, -⟩ := tree_ends N₀ s ε x X Y W hW hq hdet V (pathLevel π j) γ hγ hm
    have haQ : ((s (X γ V) : ℚ)) * ((W (2 * pathLevel π j + γ) V).a : ℚ) =
        7 ^ γ * s V * 7 ^ pathLevel π j * ((W (pathLevel π j) (X γ V)).a : ℚ) +
          ε (X γ V) * s (Y γ V) := by exact_mod_cast ha
    have hIH := ih hπ' (X γ V)
    have hsX : (s (X γ V) : ℚ) ≠ 0 := by exact_mod_cast (hs (X γ V)).ne'
    have hsV : (s V : ℚ) ≠ 0 := by exact_mod_cast (hs V).ne'
    have h7 : (7 : ℚ) ^ pathLevel π j ≠ 0 := pow_ne_zero _ (by norm_num)
    have h7γ : (7 : ℚ) ^ γ ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [pathLevel, xDesc, pathShift]
    have e : (7 : ℚ) ^ (2 * pathLevel π j + γ) =
        7 ^ γ * 7 ^ pathLevel π j * 7 ^ pathLevel π j := by ring
    have key : ((W (2 * pathLevel π j + γ) V).a : ℚ) / (s V * 7 ^ (2 * pathLevel π j + γ)) =
        ((W (pathLevel π j) (X γ V)).a : ℚ) / (s (X γ V) * 7 ^ pathLevel π j) +
          (ε (X γ V) * s (Y γ V) : ℚ) / (s (X γ V) * s V * 7 ^ (2 * pathLevel π j + γ)) := by
      rw [e]
      field_simp
      linear_combination haQ
    rw [key, hIH]
    ring

end ZarembaSeven
