import ZarembaSeven.PureNameEmpty

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The minimal hypotheses of the empty pure name.

* three_half_dead: a name V with three prime to s V, a pure X-child and a Y-child of cofactor
  three does not exist (its even production link has denominator three; hlam at (V, 0, 0) and the
  shaped windows at X 0 V and Y 0 V close it), without hkap and hclosed;
* pure_odd_one_two_core, pure_two_dead_core, pure_name_empty_core: the empty pure name of
  PureNameEmpty.lean without hkap and hclosed;
* prod_lam_link: in a system of binary productions whose words have the denominators s U 7^n and
  the determinants ε U at every level n ≥ N₀, hlam holds at every production and the production
  link holds at every level (the fold equation at the level 2 (2 k + γ) + β, read through the
  q- and b-entries of the folds at the level 2 k + γ, leaves the fixed defect of hlam divisible
  by 7^(k + γ) for every k ≥ N₀);
* pure_name_empty_prod: hence no name of cofactor 1 in any system of binary productions with
  denominators s U 7^n, determinants ± 1, cofactors prime to seven, connectors in 1..5 and the end
  conditions at every level n ≥ N₀ and shaped words at the level N₀: no link set, no hlam, no
  hkap, no hclosed.

Decide sites: none. -/

/-- A name V with three prime to s V, a pure X-child and a Y-child of cofactor three does not
exist. -/
theorem three_half_dead {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (V : ι) (h3 : ¬ (3 : ℤ) ∣ s V)
    (hX : s (X 0 V) = 1) (hY : s (Y 0 V) = 3) : False := by
  have hwin := prod_window N₀ s x X Y Λ W hs hq hprod hlink h0
  have wl : ∀ U, 2 * (s (X 0 U) * s (Y 0 U)) < 5 * s U := by
    intro U
    have h := window_prod_lt _ _ _ _ (hx 0 U).1 (hs _) (hs _) (hwin 0 (by norm_num) U)
    rw [pow_zero, one_mul] at h
    exact h
  have wX := wl (X 0 V)
  have wY := wl (Y 0 V)
  rw [hX] at wX
  rw [hY] at wY
  have pa := hs (X 0 (X 0 V))
  have pb := hs (Y 0 (X 0 V))
  have pu := hs (X 0 (Y 0 V))
  have pv := hs (Y 0 (Y 0 V))
  have small : s (Y 0 (X 0 V)) ≤ 2 := by nlinarith
  have hl := hlink _ _ _ _ (hprod 0 (by norm_num) 0 (by norm_num) V)
  rw [hX, hY] at hl
  have hd : (3 : ℤ) ∣ (7 ^ 0 * s V - x 0 V * 1 * 3) * s (Y 0 (X 0 V)) * s (Y 0 (Y 0 V)) *
      7 ^ N₀ :=
    ⟨1 * (s (Y 0 (Y 0 V)) * (W N₀ (Y 0 (X 0 V))).a - s (Y 0 (X 0 V)) * (W N₀ (Y 0 (Y 0 V))).a),
      by linear_combination (-1 : ℤ) * hl⟩
  have hv : (3 : ℤ) ∣ s (Y 0 (Y 0 V)) := by
    rcases Int.prime_three.dvd_or_dvd hd with h | h
    · rcases Int.prime_three.dvd_or_dvd h with h | h
      · rcases Int.prime_three.dvd_or_dvd h with h | h
        · exfalso
          apply h3
          have := dvd_add h (Dvd.intro (x 0 V) (by ring) : (3 : ℤ) ∣ x 0 V * 1 * 3)
          simpa using this
        · have := Int.le_of_dvd pb h
          omega
      · exact h
    · exact (three_not_dvd_pow_seven N₀ h).elim
  have hv3 := Int.le_of_dvd pv hv
  have hlm := hlam 0 (by norm_num) 0 (by norm_num) V
  rw [hX, hY] at hlm
  have hsig := eq_of_signed (3 * s (X 0 (X 0 V)) * s (Y 0 (Y 0 V)))
    (s (X 0 (Y 0 V)) * s (Y 0 (X 0 V))) (ε (Y 0 (X 0 V))) (ε (Y 0 (Y 0 V)))
    (by positivity) (by positivity) (hε _) (hε _) (by linear_combination hlm)
  nlinarith

/-- (Halves of a pure name, without hkap and hclosed) The odd halves of a pure name have
cofactors {1, 2}. -/
theorem pure_odd_one_two_core {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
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
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1) :
    (s (X 1 star) = 1 ∧ s (Y 1 star) = 2) ∨ (s (X 1 star) = 2 ∧ s (Y 1 star) = 1) := by
  obtain ⟨e1, e2, e3, e4⟩ := pure_odd_exchange N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends
    hlam hprod hlink h0 h1
  have dead := fun V => three_half_dead N₀ s ε x X Y Λ W hs hε hx (hq N₀ le_rfl) hlam hprod
    (hlink N₀ le_rfl) h0 V
  rcases pure_odd_shapes N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam hprod hlink h0
    h1 with h | h | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact (dead (X 1 star) (by rw [hX]; norm_num) e1 (by rw [e2, hY])).elim
  · exact (dead (Y 1 star) (by rw [hY]; norm_num) e3 (by rw [e4, hX])).elim
  · exact (dead (Y 1 star) (by rw [hY]; norm_num) e3 (by rw [e4, hX])).elim
  · exact (dead (X 1 star) (by rw [hX]; norm_num) e1 (by rw [e2, hY])).elim

/-- The pure and the 2-half of the odd production of a pure name cannot coexist (without hkap
and hclosed). -/
theorem pure_two_dead_core {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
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
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1) (P Q : ι)
    (hPQ : (P = X 1 star ∧ Q = Y 1 star) ∨ (P = Y 1 star ∧ Q = X 1 star)) (hP : s P = 1)
    (hQ : s Q = 2) : False := by
  have hq0 := hq N₀ le_rfl
  have hl0 := hlink N₀ le_rfl
  have hd0 := hdet N₀ le_rfl
  have hwin := prod_window N₀ s x X Y Λ W hs hq0 hprod hl0 h0
  have cop : ∀ V, IsCoprime (W N₀ V).a (s V) := fun V =>
    isCoprime_a_cofactor (W N₀ V) (s V) N₀ (by rw [hd0]; exact hε V) (hq0 V)
  have hR : Odd ((7 : ℤ) ^ N₀) := Odd.pow ⟨3, by norm_num⟩
  have hPP := pure_odd_one_two_core N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod
    hlink h0 P hP
  have hc : Odd (7 ^ 1 * 1 - x 1 star * 1 * 2) := ⟨3 - x 1 star, by ring⟩
  have hl := hl0 _ _ _ _ (hprod 1 (by norm_num) 1 (by norm_num) star)
  have hlm := hlam 1 (by norm_num) 1 (by norm_num) star
  have wQ := hwin 1 (by norm_num) Q
  rw [hQ, pow_one] at wQ
  have dead := eight_two_dead N₀ s ε x X Y Λ W hs hε hx hq0 hlam hprod hl0 h0 Q hQ
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hP, hQ, h1] at hl
    rw [hP, hQ] at hlm
    have hsig := eq_of_signed (2 * s (X 1 (X 1 star)) * s (Y 1 (Y 1 star)))
      (s (X 1 (Y 1 star)) * s (Y 1 (X 1 star))) (ε (Y 1 (X 1 star))) (ε (Y 1 (Y 1 star)))
      (mul_pos (mul_pos two_pos (hs _)) (hs _)) (mul_pos (hs _) (hs _)) (hε _) (hε _)
      (by linear_combination hlm)
    obtain ⟨f1, f2, f3⟩ := two_odd_core (s (X 1 (X 1 star))) (s (Y 1 (X 1 star)))
      (s (X 1 (Y 1 star))) (s (Y 1 (Y 1 star))) (W N₀ (Y 1 (X 1 star))).a
      (W N₀ (Y 1 (Y 1 star))).a (7 ^ 1 * 1 - x 1 star * 1 * 2) (7 ^ N₀) (x 1 (Y 1 star))
      (hs _) (hs _) hPP (by linarith) hc hR (cop _) (cop _) (by linear_combination hl)
      (hx 1 _) wQ
    exact dead f1 f2 f3
  · rw [hP, hQ, h1] at hl
    rw [hP, hQ] at hlm
    have hsig := eq_of_signed (2 * s (X 1 (Y 1 star)) * s (Y 1 (X 1 star)))
      (s (X 1 (X 1 star)) * s (Y 1 (Y 1 star))) (ε (Y 1 (Y 1 star))) (ε (Y 1 (X 1 star)))
      (mul_pos (mul_pos two_pos (hs _)) (hs _)) (mul_pos (hs _) (hs _)) (hε _) (hε _)
      (by linear_combination (-1 : ℤ) * hlm)
    obtain ⟨f1, f2, f3⟩ := two_odd_core (s (X 1 (Y 1 star))) (s (Y 1 (Y 1 star)))
      (s (X 1 (X 1 star))) (s (Y 1 (X 1 star))) (W N₀ (Y 1 (Y 1 star))).a
      (W N₀ (Y 1 (X 1 star))).a (-(7 ^ 1 * 1 - x 1 star * 2 * 1)) (7 ^ N₀) (x 1 (X 1 star))
      (hs _) (hs _) hPP (by linarith) (by simpa using hc.neg) hR (cop _) (cop _)
      (by linear_combination (-1 : ℤ) * hl) (hx 1 _) wQ
    exact dead f1 f2 f3

/-- (No pure name, without hkap and hclosed) In every system with the hypotheses of odd_core_set
at every level n ≥ N₀ and shaped words at the level N₀, no name has cofactor 1. -/
theorem pure_name_empty_core {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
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
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1) : False := by
  rcases pure_odd_one_two_core N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod hlink h0
    star h1 with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact pure_two_dead_core N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod hlink h0
      star h1 (X 1 star) (Y 1 star) (Or.inl ⟨rfl, rfl⟩) hX hY
  · exact pure_two_dead_core N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod hlink h0
      star h1 (Y 1 star) (X 1 star) (Or.inr ⟨rfl, rfl⟩) hY hX

/-- (Fold identity of one production at one level) The defect of hlam at (U, β, γ) equals
7^(k + γ) times the defect of the production link at the level k. -/
theorem prod_fold_identity {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (β : ℕ) (hβ : β < 2) (γ : ℕ) (hγ : γ < 2) (U : ι) (k : ℕ) (hk : N₀ ≤ k) :
    s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) -
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)) =
      7 ^ k * 7 ^ γ * (s (X β U) * s (Y β U) * (s (Y γ (Y β U)) * (W k (Y γ (X β U))).a -
          s (Y γ (X β U)) * (W k (Y γ (Y β U))).a) -
        7 ^ k * (7 ^ β * s U - x β U * s (X β U) * s (Y β U)) * s (Y γ (X β U)) *
          s (Y γ (Y β U))) := by
  have hn : N₀ ≤ 2 * k + γ := by omega
  have e0 := hq (2 * (2 * k + γ) + β) (by omega) U
  rw [hW (2 * k + γ) hn β hβ U, junctionMat_q, hq _ hn (X β U), hq _ hn (Y β U)] at e0
  have qP := hq _ hn (X β U)
  have qQ := hq _ hn (Y β U)
  have qP' : (W (2 * k + γ) (X β U)).q = x γ (X β U) * (W k (X γ (X β U))).q *
      (W k (Y γ (X β U))).q + (W k (X γ (X β U))).b * (W k (Y γ (X β U))).q +
      (-1) * (W k (X γ (X β U))).q * (W k (Y γ (X β U))).b := by
    rw [hW k hk γ hγ (X β U), junctionMat_q]
  have bP' : (W (2 * k + γ) (X β U)).b = (x γ (X β U) * (W k (X γ (X β U))).q +
      (W k (X γ (X β U))).b) * (W k (Y γ (X β U))).a +
      (-1) * (W k (X γ (X β U))).q * (W k (Y γ (X β U))).s := by
    rw [hW k hk γ hγ (X β U), junctionMat_b]
  have qQ' : (W (2 * k + γ) (Y β U)).q = x γ (Y β U) * (W k (X γ (Y β U))).q *
      (W k (Y γ (Y β U))).q + (W k (X γ (Y β U))).b * (W k (Y γ (Y β U))).q +
      (-1) * (W k (X γ (Y β U))).q * (W k (Y γ (Y β U))).b := by
    rw [hW k hk γ hγ (Y β U), junctionMat_q]
  have bQ' : (W (2 * k + γ) (Y β U)).b = (x γ (Y β U) * (W k (X γ (Y β U))).q +
      (W k (X γ (Y β U))).b) * (W k (Y γ (Y β U))).a +
      (-1) * (W k (X γ (Y β U))).q * (W k (Y γ (Y β U))).s := by
    rw [hW k hk γ hγ (Y β U), junctionMat_b]
  have dB1 := hdet k hk (Y γ (X β U))
  have dB2 := hdet k hk (Y γ (Y β U))
  simp only [Mat.det] at dB1 dB2
  have I1 : (W k (Y γ (X β U))).q * (W (2 * k + γ) (X β U)).b =
      (W k (Y γ (X β U))).a * (W (2 * k + γ) (X β U)).q -
        (W k (X γ (X β U))).q * ε (Y γ (X β U)) := by
    rw [bP', qP']
    linear_combination (-(W k (X γ (X β U))).q) * dB1
  have I2 : (W k (Y γ (Y β U))).q * (W (2 * k + γ) (Y β U)).b =
      (W k (Y γ (Y β U))).a * (W (2 * k + γ) (Y β U)).q -
        (W k (X γ (Y β U))).q * ε (Y γ (Y β U)) := by
    rw [bQ', qQ']
    linear_combination (-(W k (X γ (Y β U))).q) * dB2
  rw [qP, hq k hk (Y γ (X β U)), hq k hk (X γ (X β U))] at I1
  rw [qQ, hq k hk (Y γ (Y β U)), hq k hk (X γ (Y β U))] at I2
  have p1 : (7 : ℤ) ^ (2 * k + γ) = 7 ^ k * 7 ^ k * 7 ^ γ := by ring
  have p2 : (7 : ℤ) ^ (2 * (2 * k + γ) + β) =
      (7 ^ k * 7 ^ k * 7 ^ γ) * (7 ^ k * 7 ^ k * 7 ^ γ) * 7 ^ β := by ring
  rw [p1, p2] at e0
  rw [p1] at I1 I2
  have ht : (7 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hg : (7 : ℤ) ^ γ ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (7 : ℤ) ^ k * 7 ^ k * 7 ^ k * 7 ^ γ ≠ 0 := by positivity
  apply mul_left_cancel₀ h3
  generalize (7 : ℤ) ^ k = t at e0 I1 I2 ⊢
  generalize (7 : ℤ) ^ γ = g at e0 I1 I2 ⊢
  generalize (7 : ℤ) ^ β = b7 at e0 I1 I2 ⊢
  linear_combination (-(t * s (Y γ (X β U)) * s (Y γ (Y β U)))) * e0 +
    (t * t * g * s (Y β U) * s (Y γ (Y β U))) * I1 -
    (t * t * g * s (X β U) * s (Y γ (X β U))) * I2

/-- (Fold law of a production) In a system of binary productions whose words have the
denominators s U 7^n and the determinants ε U at every level n ≥ N₀, hlam holds at every
production and the production link holds at every level n ≥ N₀. -/
theorem prod_lam_link {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (β : ℕ) (hβ : β < 2) (γ : ℕ) (hγ : γ < 2) (U : ι) :
    (s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U))) ∧
      ∀ k, N₀ ≤ k →
        s (X β U) * s (Y β U) * (s (Y γ (Y β U)) * (W k (Y γ (X β U))).a -
            s (Y γ (X β U)) * (W k (Y γ (Y β U))).a) =
          (7 ^ β * s U - x β U * s (X β U) * s (Y β U)) * s (Y γ (X β U)) *
            s (Y γ (Y β U)) * 7 ^ k := by
  have key := prod_fold_identity N₀ s ε x X Y W hW hq hdet β hβ γ hγ U
  set H := s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) -
    s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)) with hH
  have H0 : H = 0 := by
    obtain ⟨k, hkdef⟩ : ∃ k, k = N₀ + H.natAbs := ⟨_, rfl⟩
    have hk : N₀ ≤ k := by omega
    have e := key k hk
    have hdv : (7 : ℤ) ^ k ∣ H := by
      rw [e]
      exact (dvd_mul_right _ _).mul_right _
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdv
    rw [Int.natAbs_pow]
    have h1 : H.natAbs < 7 ^ H.natAbs := Nat.lt_pow_self (by norm_num)
    have h2 : 7 ^ H.natAbs ≤ 7 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using lt_of_lt_of_le h1 h2
  refine ⟨by linarith, fun k hk => ?_⟩
  have e := key k hk
  rw [H0] at e
  have ht : (7 : ℤ) ^ k * 7 ^ γ ≠ 0 := by positivity
  have e' := (mul_eq_zero.mp e.symm).resolve_left ht
  linear_combination e'

/-- (No pure name from the productions alone) No system of binary productions whose words have
the denominators s U 7^n, determinants ± 1, cofactors prime to seven, connectors in 1..5 and the
end conditions at every level n ≥ N₀ and are shaped lists at the level N₀ has a name of cofactor
1: no link set, no hlam, no hkap and no hclosed is assumed. -/
theorem pure_name_empty_prod {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1) : False := by
  let Λ : Set (ι × ι × ℤ × ℤ) := {t | ∃ β, β < 2 ∧ ∃ γ, γ < 2 ∧ ∃ U,
    t = (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
      s (X β U) * s (Y β U))}
  have hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ := fun β hβ γ hγ U => ⟨β, hβ, γ, hγ, U, rfl⟩
  have hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)) :=
    fun β hβ γ hγ U => (prod_lam_link N₀ s ε x X Y W hW hq hdet β hβ γ hγ U).1
  have hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n := by
    rintro n hn A B c₁ c₂ ⟨β, hβ, γ, hγ, U, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact (prod_lam_link N₀ s ε x X Y W hW hq hdet β hβ γ hγ U).2 n hn
  exact pure_name_empty_core N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod hlink h0
    star h1

end ZarembaSeven
