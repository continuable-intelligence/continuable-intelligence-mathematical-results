import ZarembaSeven.OddSideGapLaw

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The gap rows of SideK as one class equation, and the even law of the gap class.

* `gap_class_row`: in an odd row of coprime cofactors with the square law `L₁ f₂ = k q`, a
  divisor `r` of `p` divides `L₁` iff `r f₂ ∣ k q`; then `r` divides `f₁` and `k` (mirror).
* `gap_class_at` (the gap set as a law): at a side name `U` there are `k` (`2 ≤ k ≤ 22`, odd
  square law) and `k'` (`1 ≤ k' ≤ 3`, even square law, `s P, s Q ∣ 48 k'`) such that SideK fails
  at `U` iff for some `r ∈ {2, 3}`: `r ∣ s P ∧ r s (X 1 Q) ∣ k s Q` or
  `r ∣ s Q ∧ r s (X 1 P) ∣ k s P`.
* `period_residue_left`, `period_residue_right`: the exact residue identity of the period law at
  one level `j` (before the difference of two levels taken in `cofactor_period_law`).
* `even_gap_law` (class variables): at a side name every divisor `d` of `s P` divides
  `s (X 0 P)` iff it divides `s (Y 0 P)`; mirror at `Q`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (Gap class, one row) In an odd row of coprime cofactors with the square-law data
`L₁ f₂ = k q`, `L₂ f₁ = k p`, a common divisor `r` of `p` and `L₁` is exactly a divisor of `p`
with `r f₂ ∣ k q`; it also divides `f₁`, and a prime one divides `k`. Mirror at `q`. -/
theorem gap_class_row {p q f₁ L₁ f₂ L₂ k : ℤ} (h : OddRow (p * q) p q f₁ L₁ f₂ L₂)
    (h1 : L₁ * f₂ = k * q) (h2 : L₂ * f₁ = k * p) (r : ℤ) :
    ((r ∣ p ∧ r ∣ L₁) ↔ (r ∣ p ∧ r * f₂ ∣ k * q)) ∧
      ((r ∣ q ∧ r ∣ L₂) ↔ (r ∣ q ∧ r * f₁ ∣ k * p)) ∧
      (r ∣ p → r ∣ L₁ → r ∣ f₁) ∧ (r ∣ q → r ∣ L₂ → r ∣ f₂) := by
  obtain ⟨-, -, -, hf₁, -, hf₂, -⟩ := h.pos
  refine ⟨⟨fun ⟨a, b⟩ => ⟨a, ?_⟩, fun ⟨a, b⟩ => ⟨a, ?_⟩⟩,
    ⟨fun ⟨a, b⟩ => ⟨a, ?_⟩, fun ⟨a, b⟩ => ⟨a, ?_⟩⟩,
    fun a b => (h.gcd_left r).2.1 a b, fun a b => (h.gcd_right r).2.1 a b⟩
  · rw [← h1]
    exact mul_dvd_mul_right b f₂
  · rw [← h1] at b
    exact (mul_dvd_mul_iff_right hf₂.ne').1 b
  · rw [← h2]
    exact mul_dvd_mul_right b f₁
  · rw [← h2] at b
    exact (mul_dvd_mul_iff_right hf₁.ne').1 b

/-- In a gap of a row with coprime cofactors, the prime `r` divides the `k` of the square law. -/
theorem gap_prime_dvd_k {p q f₂ k r : ℤ} (hpq : IsCoprime p q) (hr : Prime r) (hp : r ∣ p)
    (h : r * f₂ ∣ k * q) : r ∣ k := by
  rcases hr.dvd_or_dvd (dvd_trans (dvd_mul_right r f₂) h) with hk | hq
  · exact hk
  · exact absurd (hpq.isUnit_of_dvd' hp hq) hr.not_isUnit

/-- (The gap set as a law) At a side name `U` of a lettered binary carried system
there are the `k` of the odd square law (`2 ≤ k ≤ 22`) and the `k'` of the even square law
(`1 ≤ k' ≤ 3`, `s P ∣ 48 k'`, `s Q ∣ 48 k'`) such that SideK fails at `U` exactly on the
solutions of the class equation `r ∣ s P ∧ r s (X 1 Q) ∣ k s Q` or `r ∣ s Q ∧ r s (X 1 P) ∣ k s P`,
`r ∈ {2, 3}`; in either case `r ∣ k`. -/
theorem gap_class_at {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (hU : IsCoprime (s (X 1 U) * s (Y 1 U)) (s U))
    (hPQ : IsCoprime (s (X 1 U)) (s (Y 1 U))) :
    ∃ k k' : ℤ, 2 ≤ k ∧ k ≤ 22 ∧ 1 ≤ k' ∧ k' ≤ 3 ∧ s (X 1 U) ∣ 48 * k' ∧ s (Y 1 U) ∣ 48 * k' ∧
      (¬ SideK s X Y U ↔ ∃ r : ℕ, (r = 2 ∨ r = 3) ∧
        (((r : ℤ) ∣ s (X 1 U) ∧ (r : ℤ) * s (X 1 (Y 1 U)) ∣ k * s (Y 1 U)) ∨
          ((r : ℤ) ∣ s (Y 1 U) ∧ (r : ℤ) * s (X 1 (X 1 U)) ∣ k * s (X 1 U)))) ∧
      (∀ r : ℕ, (r = 2 ∨ r = 3) →
        (((r : ℤ) ∣ s (X 1 U) ∧ (r : ℤ) * s (X 1 (Y 1 U)) ∣ k * s (Y 1 U)) ∨
          ((r : ℤ) ∣ s (Y 1 U) ∧ (r : ℤ) * s (X 1 (X 1 U)) ∣ k * s (X 1 U))) → (r : ℤ) ∣ k) := by
  have hrow := odd_demand_at N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink hU
  obtain ⟨k, t, -, -, -, h1, h2, hk2, hk22⟩ := odd_row_square_law hrow
  obtain ⟨k', hk'1, hk'3, hP48, hQ48⟩ :=
    side_child_dvd N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink hU hPQ
  refine ⟨k, k', hk2, hk22, hk'1, hk'3, hP48, hQ48, ?_, ?_⟩
  · have G := fun r : ℤ => gap_class_row hrow h1 h2 r
    constructor
    · intro hn
      by_contra hne
      refine hn fun r hr => ⟨fun hl => hne ⟨r, hr, Or.inl ((G r).1.1 hl)⟩,
        fun hl => hne ⟨r, hr, Or.inr ((G r).2.1.1 hl)⟩⟩
    · rintro ⟨r, hr, hb⟩ hK
      rcases hb with hb | hb
      · exact (hK r hr).1 ((G r).1.2 hb)
      · exact (hK r hr).2 ((G r).2.1.2 hb)
  · intro r hr hb
    have hpr : Prime (r : ℤ) := by
      rcases hr with rfl | rfl
      · exact Int.prime_two
      · exact Int.prime_three
    rcases hb with ⟨a, b⟩ | ⟨a, b⟩
    · exact gap_prime_dvd_k hPQ hpr a b
    · exact gap_prime_dvd_k hPQ.symm hpr a b

/-- (PR, left) The exact residue identity of the period law at one level `j ≥ N₀`:
`s (X β U) ∣ (7 ^ β s U ε (X π (X β U)) s (Y π (X β U))) 7 ^ (2 j + π) +
ε (X β U) s (Y β U) s (X π (X β U))`. -/
theorem period_residue_left {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (U : ι) (β π : ℕ) (hβ : β < 2) (hπ : π < 2) (j : ℕ) (hj : N₀ ≤ j) :
    s (X β U) ∣ (7 ^ β * s U * ε (X π (X β U)) * s (Y π (X β U))) * 7 ^ (2 * j + π) +
      ε (X β U) * s (Y β U) * s (X π (X β U)) := by
  have hk : N₀ ≤ 2 * j + π := by omega
  have hF := hq (2 * (2 * j + π) + β) (by omega) U
  rw [hW _ hk β hβ U, pow_seven_bits] at hF
  have hU := fold_a_gen _ _ (x β U) (7 ^ (2 * j + π)) (7 ^ β) (s U) (s (X β U)) (s (Y β U))
    (pow_ne_zero _ (by norm_num)) (hq _ hk _) (hq _ hk _) (by rw [hF])
  have hXq := hq (2 * j + π) hk (X β U)
  rw [hW j hj π hπ (X β U), pow_seven_bits] at hXq
  have hXX := fold_a_gen _ _ (x π (X β U)) (7 ^ j) (7 ^ π) (s (X β U)) (s (X π (X β U)))
    (s (Y π (X β U))) (pow_ne_zero _ (by norm_num)) (hq _ hj _) (hq _ hj _) (by rw [hXq])
  rw [← hW j hj π hπ (X β U), hdet _ hj] at hXX
  rw [hdet _ hk] at hU
  have r := fold_left_residue _ _ _ (s U) (s (X β U)) (s (Y β U)) (s (X π (X β U)))
    (s (Y π (X β U))) (ε (X β U)) (ε (X π (X β U))) (7 ^ β) (7 ^ (2 * j + π)) (7 ^ π) (7 ^ j)
    hU hXX
  have e : 7 ^ β * s U * 7 ^ (2 * j + π) * ε (X π (X β U)) * s (Y π (X β U)) +
      ε (X β U) * s (Y β U) * s (X π (X β U)) =
      (7 ^ β * s U * ε (X π (X β U)) * s (Y π (X β U))) * 7 ^ (2 * j + π) +
      ε (X β U) * s (Y β U) * s (X π (X β U)) := by ring
  rwa [e] at r

/-- (PR, right) The exact residue identity of the right period law at one level `j ≥ N₀`:
`s (Y β U) ∣ (7 ^ β s U ε (X π (Y β U)) s (Y π (Y β U))) 7 ^ (2 j + π) -
ε (Y β U) s (X β U) s (X π (Y β U))`. -/
theorem period_residue_right {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (U : ι) (β π : ℕ) (hβ : β < 2) (hπ : π < 2) (j : ℕ) (hj : N₀ ≤ j) :
    s (Y β U) ∣ (7 ^ β * s U * ε (X π (Y β U)) * s (Y π (Y β U))) * 7 ^ (2 * j + π) -
      ε (Y β U) * s (X β U) * s (X π (Y β U)) := by
  have hk : N₀ ≤ 2 * j + π := by omega
  have hF := hq (2 * (2 * j + π) + β) (by omega) U
  rw [hW _ hk β hβ U, pow_seven_bits] at hF
  have hU := fold_b_gen _ _ (x β U) (7 ^ (2 * j + π)) (7 ^ β) (s U) (s (X β U)) (s (Y β U))
    (pow_ne_zero _ (by norm_num)) (hq _ hk _) (hq _ hk _) (by rw [hF])
  have hYq := hq (2 * j + π) hk (Y β U)
  rw [hW j hj π hπ (Y β U), pow_seven_bits] at hYq
  have hYY := fold_a_gen _ _ (x π (Y β U)) (7 ^ j) (7 ^ π) (s (Y β U)) (s (X π (Y β U)))
    (s (Y π (Y β U))) (pow_ne_zero _ (by norm_num)) (hq _ hj _) (hq _ hj _) (by rw [hYq])
  rw [← hW j hj π hπ (Y β U), hdet _ hj] at hYY
  rw [hdet _ hk] at hU
  have r := fold_right_residue _ _ _ (s U) (s (X β U)) (s (Y β U)) (s (X π (Y β U)))
    (s (Y π (Y β U))) (ε (Y β U)) (ε (X π (Y β U))) (7 ^ β) (7 ^ (2 * j + π)) (7 ^ π) (7 ^ j)
    hU hYY
  have e : 7 ^ β * s U * 7 ^ (2 * j + π) * ε (X π (Y β U)) * s (Y π (Y β U)) -
      ε (Y β U) * s (X β U) * s (X π (Y β U)) =
      (7 ^ β * s U * ε (X π (Y β U)) * s (Y π (Y β U))) * 7 ^ (2 * j + π) -
      ε (Y β U) * s (X β U) * s (X π (Y β U)) := by ring
  rwa [e] at r

/-- A unit sign: `IsCoprime d e` for `e = ± 1`. -/
theorem isCoprime_sign (d e : ℤ) (he : e = 1 ∨ e = -1) : IsCoprime d e := by
  rcases he with rfl | rfl
  · exact isCoprime_one_right
  · exact isCoprime_one_right.neg_right

/-- (EL, the even law of the gap class, class variables) At a side name `U` every divisor `d` of
`s P` (`P = X 1 U`) divides `s (X 0 P)` iff it divides `s (Y 0 P)`; every divisor `d` of `s Q`
(`Q = Y 1 U`) divides `s (X 0 Q)` iff it divides `s (Y 0 Q)`. From the exact residues at the level
`N₀` with `β = 1`, `π = 0`. -/
theorem even_gap_law {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7) (U : ι)
    (hU : IsCoprime (s (X 1 U) * s (Y 1 U)) (s U))
    (hPQ : IsCoprime (s (X 1 U)) (s (Y 1 U))) :
    (∀ d : ℤ, d ∣ s (X 1 U) → (d ∣ s (X 0 (X 1 U)) ↔ d ∣ s (Y 0 (X 1 U)))) ∧
      (∀ d : ℤ, d ∣ s (Y 1 U) → (d ∣ s (X 0 (Y 1 U)) ↔ d ∣ s (Y 0 (Y 1 U)))) := by
  have hPU : IsCoprime (s (X 1 U)) (s U) := hU.of_mul_left_left
  have hQU : IsCoprime (s (Y 1 U)) (s U) := hU.of_mul_left_right
  constructor
  · intro d hd
    have hres := dvd_trans hd (period_residue_left N₀ s ε x X Y W hW hq hdet U 1 0 (by norm_num)
      (by norm_num) N₀ le_rfl)
    have cU := hPU.of_isCoprime_of_dvd_left hd
    have c7 := (h7 (X 1 U)).of_isCoprime_of_dvd_left hd
    have cQ := hPQ.of_isCoprime_of_dvd_left hd
    have cA : IsCoprime d (7 ^ 1 * s U * ε (X 0 (X 1 U))) :=
      (c7.pow_right.mul_right cU).mul_right (isCoprime_sign d _ (hε _))
    have cB : IsCoprime d (ε (X 1 U) * s (Y 1 U)) :=
      (isCoprime_sign d _ (hε _)).mul_right cQ
    constructor
    · intro hX
      have h2 : d ∣ (7 ^ 1 * s U * ε (X 0 (X 1 U)) * s (Y 0 (X 1 U))) * 7 ^ (2 * N₀ + 0) :=
        (dvd_add_left (dvd_mul_of_dvd_right hX _)).1 hres
      have h3 := (c7.pow_right (n := 2 * N₀ + 0)).dvd_of_dvd_mul_right h2
      exact cA.dvd_of_dvd_mul_left h3
    · intro hY
      have h2 : d ∣ ε (X 1 U) * s (Y 1 U) * s (X 0 (X 1 U)) :=
        (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hY _) _)).1 hres
      exact cB.dvd_of_dvd_mul_left h2
  · intro d hd
    have hres := dvd_trans hd (period_residue_right N₀ s ε x X Y W hW hq hdet U 1 0 (by norm_num)
      (by norm_num) N₀ le_rfl)
    have cU := hQU.of_isCoprime_of_dvd_left hd
    have c7 := (h7 (Y 1 U)).of_isCoprime_of_dvd_left hd
    have cP := hPQ.symm.of_isCoprime_of_dvd_left hd
    have cA : IsCoprime d (7 ^ 1 * s U * ε (X 0 (Y 1 U))) :=
      (c7.pow_right.mul_right cU).mul_right (isCoprime_sign d _ (hε _))
    have cB : IsCoprime d (ε (Y 1 U) * s (X 1 U)) :=
      (isCoprime_sign d _ (hε _)).mul_right cP
    constructor
    · intro hX
      have h2 : d ∣ (7 ^ 1 * s U * ε (X 0 (Y 1 U)) * s (Y 0 (Y 1 U))) * 7 ^ (2 * N₀ + 0) :=
        (dvd_sub_left (dvd_mul_of_dvd_right hX _)).1 hres
      have h3 := (c7.pow_right (n := 2 * N₀ + 0)).dvd_of_dvd_mul_right h2
      exact cA.dvd_of_dvd_mul_left h3
    · intro hY
      have h2 : d ∣ ε (Y 1 U) * s (X 1 U) * s (X 0 (Y 1 U)) :=
        (dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hY _) _)).1 hres
      exact cB.dvd_of_dvd_mul_left h2

end ZarembaSeven
