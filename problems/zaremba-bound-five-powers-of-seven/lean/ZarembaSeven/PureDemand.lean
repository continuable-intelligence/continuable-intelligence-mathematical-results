import ZarembaSeven.LetteredLaws

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The demand rows of a pure name.

A lettered binary carried system (letters and connectors at most five, both end bounds of every
word, determinants `± 1`, cofactors prime to seven) with a pure name `*` (`s * = 1`, `ε * = 1`,
`X 0 * = Y 0 * = *`) is constrained near `*` by the laws G, L, H of `LetteredLaws`.

* `GcdClosed`: a triple of integers in which every common divisor of two divides the third.
* `Row m p q f₁ L₁ f₂ L₂`: the arithmetic data of two even productions with cofactors `p`, `q`
  whose halves `L₁`, `L₂` carry a link of the denominator `m` and whose other halves `f₁`, `f₂`
  carry the equal `κ` (or `λ`): `q f₁ L₂ = p f₂ L₁`, `m ∣ L₁ L₂`, `L₁ ∣ m L₂`, `L₂ ∣ m L₁`,
  both height windows and both gcd-closed triples.
* `even_row_data`: the even production of every name at the base level gives its height window and
  its gcd-closed triple.
* `pure_odd_demand`: the odd production `* = F(P, x, Q)` of the pure name forces
  `2 ≤ s_P s_Q ≤ 22`, `IsCoprime s_P s_Q` and a `Row` with `m = s_P s_Q` on the even productions of
  `P` and `Q` (the demand link `(Y 0 P, Y 0 Q)`).
* `link_parent_row`: every link `(A, B, n, m)` of the system with `m > 0` prime to `7 n` gives a
  `Row` on the even productions of `A` and `B` (the X-parent link and the `κ` of the link).
* `row_product_bound`, `row_closed_form`: in a `Row` with `m = p q` and `L₁ L₂ = t m`,
  `f₁ f₂ t ≤ 10`, `L₁ ^ 2 f₂ = t f₁ q ^ 2` and `L₂ ^ 2 f₁ = t f₂ p ^ 2`: a row is determined by
  `(p, q, f₁, f₂, t)` from a set fixed by the height law, independent of the level.
* `pure_suffix_exclusion`: the mirror of `pure_prefix_exclusion`: no lettered system has a pure
  name with `Y 1 * = *`. -/

/-- A triple of integers in which every common divisor of two of them divides the third. -/
def GcdClosed (s u v : ℤ) : Prop :=
  ∀ d : ℤ, (d ∣ s → d ∣ u → d ∣ v) ∧ (d ∣ s → d ∣ v → d ∣ u) ∧ (d ∣ u → d ∣ v → d ∣ s)

/-- `GcdClosed` is symmetric in its last two entries. -/
theorem GcdClosed.swap {s u v : ℤ} (h : GcdClosed s u v) : GcdClosed s v u :=
  fun d => ⟨(h d).2.1, (h d).1, fun hv hu => (h d).2.2 hu hv⟩

/-- The arithmetic data of two even productions (cofactors `p`, `q`) whose halves `L₁`, `L₂` carry
a link of the denominator `m` and whose other halves `f₁`, `f₂` carry the equal `κ`. -/
structure Row (m p q f₁ L₁ f₂ L₂ : ℤ) : Prop where
  /-- positivity of the link denominator and of the cofactors -/
  pos : 0 < m ∧ 0 < p ∧ 0 < q ∧ 0 < f₁ ∧ 0 < L₁ ∧ 0 < f₂ ∧ 0 < L₂
  /-- the equal `κ` (or `λ`) of the two productions -/
  kappa : q * f₁ * L₂ = p * f₂ * L₁
  /-- the link denominator divides the product of the linked cofactors -/
  link_den : m ∣ L₁ * L₂
  /-- the cofactor law of the link, left side -/
  link_left : L₁ ∣ m * L₂
  /-- the cofactor law of the link, right side -/
  link_right : L₂ ∣ m * L₁
  /-- the lower height of the left production -/
  height_left : 13 * (f₁ * L₁) ≤ 42 * p
  /-- the lower height of the right production -/
  height_right : 13 * (f₂ * L₂) ≤ 42 * q
  /-- the upper height of the left production (connector at most five) -/
  upper_left : 42 * p ≤ 239 * (f₁ * L₁)
  /-- the upper height of the right production (connector at most five) -/
  upper_right : 42 * q ≤ 239 * (f₂ * L₂)
  /-- the cofactor triple of the left production is gcd-closed -/
  gcd_left : GcdClosed p f₁ L₁
  /-- the cofactor triple of the right production is gcd-closed -/
  gcd_right : GcdClosed q f₂ L₂

/-- A numerator of a word of determinant `± 1` and denominator `s 7 ^ n` is prime to `s`. -/
theorem isCoprime_a_cofactor (M : Mat) (s : ℤ) (n : ℕ) (hd : det M = 1 ∨ det M = -1)
    (hq : M.q = s * 7 ^ n) : IsCoprime M.a s := by
  have h : IsCoprime M.a M.q := by
    rcases hd with h | h
    · exact ⟨-M.b, M.s, by unfold det at h; linear_combination h⟩
    · exact ⟨M.b, -M.s, by unfold det at h; linear_combination -h⟩
  rw [hq] at h
  exact h.of_mul_right_left

/-- Equal moduli from a signed equation of positive numbers with signs `± 1`. -/
theorem eq_of_signed (a b e f : ℤ) (ha : 0 < a) (hb : 0 < b) (he : e = 1 ∨ e = -1)
    (hf : f = 1 ∨ f = -1) (h : a * e = b * f) : a = b := by
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> linarith

/-- The even production of a name at the base level: the height window of a lettered fold and the
gcd-closed cofactor triple `(s_U, s_(X 0 U), s_(Y 0 U))`. -/
theorem even_row_data {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q) (U : ι) :
    13 * (s (X 0 U) * s (Y 0 U)) ≤ 42 * s U ∧ 42 * s U ≤ 239 * (s (X 0 U) * s (Y 0 U)) ∧
      GcdClosed (s U) (s (X 0 U)) (s (Y 0 U)) := by
  have hUq := hq (2 * N₀ + 0) (by omega) U
  rw [hW N₀ le_rfl 0 (by norm_num) U, pow_seven_bits, pow_zero] at hUq
  have hR : (0 : ℤ) < 7 ^ N₀ := by positivity
  have hX := hq N₀ le_rfl (X 0 U)
  have hY := hq N₀ le_rfl (Y 0 U)
  have lo := fold_height_lower _ _ (x 0 U) (7 ^ N₀) 1 (s U) (s (X 0 U)) (s (Y 0 U)) hR (hs _)
    (hs _) hX hY hUq (hx 0 U).1 (hends N₀ le_rfl _).1 (hends N₀ le_rfl _).2
  have up := fold_height_upper _ _ (x 0 U) (7 ^ N₀) 1 (s U) (s (X 0 U)) (s (Y 0 U)) hR (hs _)
    (hs _) hX hY hUq (hends N₀ le_rfl _).2 (hends N₀ le_rfl _).1
  have hpos := mul_pos (hs (X 0 U)) (hs (Y 0 U))
  have hx5 := (hx 0 U).2
  refine ⟨by linarith, by nlinarith, fun d => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · refine fold_cofactor_dvd_right _ _ (x 0 U) (7 ^ N₀) 1 (s U) (s (X 0 U)) (s (Y 0 U)) d
      hR.ne' hX hY hUq ?_ h1 h2
    rw [hdet N₀ le_rfl]
    exact hε _
  · refine fold_cofactor_dvd_left _ _ (x 0 U) (7 ^ N₀) 1 (s U) (s (X 0 U)) (s (Y 0 U)) d
      hR.ne' hX hY hUq ?_ h1 h2
    rw [hdet N₀ le_rfl]
    exact hε _
  · refine fold_cofactor_dvd_parent _ _ (x 0 U) (7 ^ N₀) 1 (s U) (s (X 0 U)) (s (Y 0 U)) d
      hR.ne' hX hY hUq ?_ h1 h2
    rw [one_mul]
    exact ((h7 (X 0 U)).of_isCoprime_of_dvd_left h1).pow_right

/-- The odd production `* = F(P, x, Q)` of a pure name of a lettered system: `2 ≤ s_P s_Q ≤ 22`,
`s_P` and `s_Q` are coprime, and the even productions of `P` and `Q` form a `Row` with
`m = s_P s_Q` (the demand link `(Y 0 P, Y 0 Q)` and the `λ` of the odd production). -/
theorem pure_odd_demand {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (star : ι)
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
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h1 : s star = 1) :
    2 ≤ s (X 1 star) * s (Y 1 star) ∧ s (X 1 star) * s (Y 1 star) ≤ 22 ∧
      IsCoprime (s (X 1 star)) (s (Y 1 star)) ∧
      Row (s (X 1 star) * s (Y 1 star)) (s (X 1 star)) (s (Y 1 star)) (s (X 0 (X 1 star)))
        (s (Y 0 (X 1 star))) (s (X 0 (Y 1 star))) (s (Y 0 (Y 1 star))) := by
  set P := X 1 star with hP
  set Q := Y 1 star with hQ
  have hR : (0 : ℤ) < 7 ^ N₀ := by positivity
  -- the odd production of the pure name
  have hSq := hq (2 * N₀ + 1) (by omega) star
  rw [hW N₀ le_rfl 1 (by norm_num) star, pow_seven_bits, pow_one, h1] at hSq
  have hPq := hq N₀ le_rfl P
  have hQq := hq N₀ le_rfl Q
  have lo := fold_height_lower _ _ (x 1 star) (7 ^ N₀) 7 1 (s P) (s Q) hR (hs _) (hs _) hPq hQq
    hSq (hx 1 star).1 (hends N₀ le_rfl _).1 (hends N₀ le_rfl _).2
  have up := fold_height_upper _ _ (x 1 star) (7 ^ N₀) 7 1 (s P) (s Q) hR (hs _) (hs _) hPq hQq
    hSq (hends N₀ le_rfl _).2 (hends N₀ le_rfl _).1
  have hPQ := mul_pos (hs P) (hs Q)
  have hx5 := (hx 1 star).2
  have h2 : 2 ≤ s P * s Q := by nlinarith
  have h22 : s P * s Q ≤ 22 := by nlinarith
  -- the cofactors of the halves are coprime (the gcd divides the pure cofactor one)
  have hcop : IsCoprime (s P) (s Q) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hdP : ((Int.gcd (s P) (s Q) : ℕ) : ℤ) ∣ s P := Int.gcd_dvd_left ..
    have hdQ : ((Int.gcd (s P) (s Q) : ℕ) : ℤ) ∣ s Q := Int.gcd_dvd_right ..
    have hd1 := fold_cofactor_dvd_parent _ _ (x 1 star) (7 ^ N₀) 7 1 (s P) (s Q) _ hR.ne' hPq hQq
      hSq (((h7 P).of_isCoprime_of_dvd_left hdP).mul_right ((h7 P).of_isCoprime_of_dvd_left
        hdP).pow_right) hdP hdQ
    have := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) hd1
    exact_mod_cast this
  -- the demand link and its numerators
  have hl : (Y 0 P, Y 0 Q, 7 + s P * s Q * (-x 1 star), s P * s Q) ∈ Λ := by
    have := hprod 1 (by norm_num) 0 (by norm_num) star
    have e : (7 : ℤ) ^ 1 * s star - x 1 star * s (X 1 star) * s (Y 1 star) =
        7 + s P * s Q * (-x 1 star) := by rw [hP, hQ, h1]; ring
    rw [e] at this
    exact this
  have hL := hlink N₀ le_rfl _ _ _ _ hl
  have hmn : IsCoprime (s P * s Q) ((7 + s P * s Q * (-x 1 star)) * 7 ^ N₀) := by
    have h7PQ : IsCoprime (s P * s Q) 7 := (h7 P).mul_left (h7 Q)
    exact (h7PQ.add_mul_left_right _).mul_right h7PQ.pow_right
  have hden := link_den_dvd _ _ _ _ _ _ _ hL hmn
  have hcA := isCoprime_a_cofactor (W N₀ (Y 0 P)) (s (Y 0 P)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  have hcB := isCoprime_a_cofactor (W N₀ (Y 0 Q)) (s (Y 0 Q)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  obtain ⟨hlA, hlB⟩ := link_cofactor_law _ _ _ _ _ _ _ hL hcA hcB
  -- the lambda of the odd production
  have hk := hlam 1 (by norm_num) 0 (by norm_num) star
  have hkap : s Q * s (X 0 P) * s (Y 0 Q) = s P * s (X 0 Q) * s (Y 0 P) := by
    refine eq_of_signed _ _ (ε (Y 0 P)) (ε (Y 0 Q)) ?_ ?_ (hε _) (hε _) ?_
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · linear_combination hk
  obtain ⟨loP, upP, gP⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends P
  obtain ⟨loQ, upQ, gQ⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends Q
  exact ⟨h2, h22, hcop,
    ⟨⟨hPQ, hs _, hs _, hs _, hs _, hs _, hs _⟩, hkap, hden, hlA, hlB, loP, loQ, upP, upQ, gP, gQ⟩⟩

/-- Every link `(A, B, n, m)` of a lettered system with `m > 0` prime to `7 n` gives a `Row` on the
even productions of `A` and `B`: the X-parent link `(X 0 A, X 0 B, n, m)` and the `κ` of the
link. -/
theorem link_parent_row {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (A B : ι) (n m : ℤ) (hl : (A, B, n, m) ∈ Λ) (hm : 0 < m) (hm7 : IsCoprime m 7)
    (hmn : IsCoprime m n) :
    Row m (s A) (s B) (s (Y 0 A)) (s (X 0 A)) (s (Y 0 B)) (s (X 0 B)) := by
  have hk := hkap 0 (by norm_num) _ _ _ _ hl
  have hk2 : s B * s (X 0 B) * ε (X 0 A) * s (Y 0 A) =
      s A * s (X 0 A) * ε (X 0 B) * s (Y 0 B) := by
    rcases mul_eq_zero.1 hk with h0 | h0
    · exact absurd h0 hm.ne'
    · linear_combination h0
  have hkap' : s B * s (Y 0 A) * s (X 0 B) = s A * s (Y 0 B) * s (X 0 A) := by
    refine eq_of_signed _ _ (ε (X 0 A)) (ε (X 0 B)) ?_ ?_ (hε _) (hε _) ?_
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · linear_combination hk2
  have hl' := hclosed 0 (by norm_num) _ _ _ _ hl
  have hL := hlink N₀ le_rfl _ _ _ _ hl'
  have hden := link_den_dvd _ _ _ _ _ _ _ hL (hmn.mul_right hm7.pow_right)
  have hcA := isCoprime_a_cofactor (W N₀ (X 0 A)) (s (X 0 A)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  have hcB := isCoprime_a_cofactor (W N₀ (X 0 B)) (s (X 0 B)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  obtain ⟨hlA, hlB⟩ := link_cofactor_law _ _ _ _ _ _ _ hL hcA hcB
  obtain ⟨loA, upA, gA⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends A
  obtain ⟨loB, upB, gB⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends B
  refine ⟨⟨hm, hs _, hs _, hs _, hs _, hs _, hs _⟩, hkap', hden, hlA, hlB, ?_, ?_, ?_, ?_,
    gA.swap, gB.swap⟩
  · linarith [mul_comm (s (X 0 A)) (s (Y 0 A))]
  · linarith [mul_comm (s (X 0 B)) (s (Y 0 B))]
  · linarith [mul_comm (s (X 0 A)) (s (Y 0 A))]
  · linarith [mul_comm (s (X 0 B)) (s (Y 0 B))]

/-- The product law of a `Row` with `m = p q`: if `L₁ L₂ = t m`, then `f₁ f₂ t ≤ 10`
(the product of the two lower heights against the link). -/
theorem row_product_bound {p q f₁ L₁ f₂ L₂ : ℤ} (h : Row (p * q) p q f₁ L₁ f₂ L₂) :
    ∃ t, L₁ * L₂ = t * (p * q) ∧ 1 ≤ t ∧ f₁ * f₂ * t ≤ 10 := by
  obtain ⟨⟨hm, hp, hq, hf₁, hL₁, hf₂, hL₂⟩, -, ⟨t, ht⟩, -, -, h1, h2, -, -, -, -⟩ := h
  have hLL : 0 < L₁ * L₂ := mul_pos hL₁ hL₂
  have htpos : 0 < t := by
    by_contra hneg
    have : p * q * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (not_lt.mp hneg)
    linarith
  have hprod : 13 * (f₁ * L₁) * (13 * (f₂ * L₂)) ≤ 42 * p * (42 * q) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have e : 13 * (f₁ * L₁) * (13 * (f₂ * L₂)) = 169 * (f₁ * f₂ * t) * (p * q) := by
    rw [show 13 * (f₁ * L₁) * (13 * (f₂ * L₂)) = 169 * (f₁ * f₂) * (L₁ * L₂) by ring, ht]
    ring
  rw [e] at hprod
  have h3 : 169 * (f₁ * f₂ * t) ≤ 1764 := by
    by_contra hneg
    have := mul_lt_mul_of_pos_right (not_le.mp hneg) hm
    linarith
  exact ⟨t, by rw [ht]; ring, htpos, by omega⟩

/-- The closed form of a `Row` with `m = p q` and `L₁ L₂ = t m`: `L₁ ^ 2 f₂ = t f₁ q ^ 2` and
`L₂ ^ 2 f₁ = t f₂ p ^ 2`; the linked halves are determined by `(p, q, f₁, f₂, t)`. -/
theorem row_closed_form {p q f₁ L₁ f₂ L₂ t : ℤ} (h : Row (p * q) p q f₁ L₁ f₂ L₂)
    (ht : L₁ * L₂ = t * (p * q)) :
    L₁ ^ 2 * f₂ = t * f₁ * q ^ 2 ∧ L₂ ^ 2 * f₁ = t * f₂ * p ^ 2 := by
  obtain ⟨⟨-, hp, hq, -, hL₁, -, hL₂⟩, hk, -⟩ := h
  constructor
  · have e : (p * L₂) * (L₁ ^ 2 * f₂ - t * f₁ * q ^ 2) = 0 := by
      linear_combination (-(L₁ * L₂)) * hk + q * f₁ * L₂ * ht
    rcases mul_eq_zero.1 e with h0 | h0
    · exact absurd h0 (mul_pos hp hL₂).ne'
    · linear_combination h0
  · have e : (q * L₁) * (L₂ ^ 2 * f₁ - t * f₂ * p ^ 2) = 0 := by
      linear_combination (L₁ * L₂) * hk + p * f₂ * L₁ * ht
    rcases mul_eq_zero.1 e with h0 | h0
    · exact absurd h0 (mul_pos hq hL₁).ne'
    · linear_combination h0

/-- The mirror of `pure_prefix_exclusion`: no lettered binary carried system has a pure name whose
odd production keeps the name itself as its right half (`Y 1 * = *`). The demand link
`(Y 0 (X 1 *), *)` carries the `κ` of the doubling, so the even production of `Y 0 (X 1 *)` has a
pure left half (`pure_link_height`); the X-parent link then has two pure sides and forces
`s (X 1 *) = 1`, and the odd production of `*` would need the height seven. -/
theorem pure_suffix_exclusion {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (star : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h1 : s star = 1) (hε1 : ε star = 1) (hX0 : X 0 star = star) (hY0 : Y 0 star = star)
    (hY1 : Y 1 star = star) : False := by
  set P := X 1 star with hP
  set A := Y 0 P with hA
  have hl : (A, star, 7 - x 1 star * s P, s P) ∈ Λ := by
    have := hprod 1 (by norm_num) 0 (by norm_num) star
    rw [hY1, hY0, h1] at this
    simpa only [one_mul, mul_one, pow_one] using this
  -- the kappa of the doubling on the link (A, star)
  have hk := hkap 0 (by norm_num) _ _ _ _ hl
  rw [hX0, hY0, h1, hε1] at hk
  have hk2 : ε (X 0 A) * s (Y 0 A) = s A * s (X 0 A) := by
    rcases mul_eq_zero.1 hk with h0 | h0
    · exact absurd h0 (hs P).ne'
    · linear_combination h0
  have hεA : ε (X 0 A) = 1 := by
    rcases hε (X 0 A) with h0 | h0
    · exact h0
    · exfalso
      rw [h0] at hk2
      have := mul_pos (hs A) (hs (X 0 A))
      linarith [hs (Y 0 A)]
  rw [hεA] at hk2
  -- the even production of A has a pure left half
  have hAq := hq (2 * N₀ + 0) (by omega) A
  rw [hW N₀ le_rfl 0 (by norm_num) A, pow_seven_bits, pow_zero] at hAq
  have hXA : s (X 0 A) ≤ 1 :=
    pure_link_height _ _ (x 0 A) (7 ^ N₀) (s A) (s (X 0 A)) (s (Y 0 A)) (by positivity) (hs _)
      (hs _) (hs _) (hq _ le_rfl _) (hq _ le_rfl _) hAq (hx 0 A).1 (hends N₀ le_rfl _).1
      (hends N₀ le_rfl _).2 (by linear_combination -hk2)
  have hXA1 : s (X 0 A) = 1 := le_antisymm hXA (hs _)
  -- the X-parent link has two pure sides
  have hl' := hclosed 0 (by norm_num) _ _ _ _ hl
  rw [hX0] at hl'
  have hL := hlink N₀ le_rfl _ _ _ _ hl'
  have hcop : IsCoprime (s P) ((7 - x 1 star * s P) * 7 ^ N₀) := by
    have e : (7 : ℤ) - x 1 star * s P = 7 + s P * (-x 1 star) := by ring
    rw [e]
    exact ((h7 P).add_mul_left_right _).mul_right ((h7 P).pow_right)
  have hdvd := link_den_dvd _ _ _ _ _ _ _ hL hcop
  rw [h1, hXA1, mul_one] at hdvd
  have hP1 : s P = 1 := le_antisymm (Int.le_of_dvd one_pos hdvd) (hs P)
  -- the odd production of star would need the height seven
  have hSq := hq (2 * N₀ + 1) (by omega) star
  rw [hW N₀ le_rfl 1 (by norm_num) star, pow_seven_bits, pow_one, h1, hY1] at hSq
  have hS0 : (W N₀ star).q = 1 * 7 ^ N₀ := by rw [hq _ le_rfl, h1]
  have hup := fold_height_upper _ _ (x 1 star) (7 ^ N₀) 7 1 (s P) 1 (by positivity) (hs P)
    one_pos (hq _ le_rfl P) hS0 (by rw [hSq]) (hends N₀ le_rfl P).2 (hends N₀ le_rfl star).1
  rw [hP1] at hup
  linarith [(hx 1 star).2]

end ZarembaSeven
