import ZarembaSeven.OddSideSizeLawNo

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Depth three of the 3-block of the tuple C_C below a gap half.

* `a_coprime_seven`: at every level `n ≥ 1` the lower left entry of every word is prime to `7`.
* `fold_a_digit`, `fold_b_digit` (DigitA, DigitB): the two ends of a production as 7-adic digit
  laws: `s X a V (2 n + β) = s V 7 ^ (n + β) a X (n) + ε X s Y` and
  `s Y b V (2 n + β) = s V 7 ^ (n + β) a Y (n) - ε Y s X`; with `a_coprime_seven` the lower
  `n + β` digits of `a V`, `b V` are those of `ε X s Y / s X`, `- ε Y s X / s Y` and the
  digit at the place `n + β` is a unit (the tie of one name across the levels `n`, `2 n + β`).
* `x_half_a_window` (the risk of `N1Block`): at a production with equal cofactors the window of the
  forward end of the name at the level `2 n + β` gives the same window of the forward end of the
  X-half at the level `n` (the Y-halves are `y_half_a_window`).

* `HalfData`, `halfOf`, `DigitA`, `DigitB`, `N1Block`: the block `N1Block` = `N0Block` + the digit laws
  of the productions of `X0A`, `Y0A`, `Y1A`, `A`, `A'` + the determinants of `A`, `A'` + the
  window of the forward end of `A`; `digitA_of_sys`, `digitB_of_sys`, `n1Block_of_sys`: `N1Block`
  is necessary in every system carrying the 3-block of C_C.
* `not_digitA_blkA`, `not_n1Block_blkA`: the solution `n0Block_sat` of `N0Block` meets no digit law,
  so `N1Block` is strictly stronger than `N0Block`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (Digit law, unit) At every level `n ≥ 1` the lower left entry of every word is prime to
`7`: `q = s 7 ^ n` and `q d - a b = ε` give `a (-b ε) ≡ 1` modulo `7`. -/
theorem a_coprime_seven {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (W : ℕ → ι → Mat)
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (U : ι) (n : ℕ) (hn : N₀ ≤ n) (h1 : 1 ≤ n) : IsCoprime (W n U).a 7 := by
  have hd := hdet n hn U
  simp only [det] at hd
  rw [hq n hn U] at hd
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have he2 : ε U * ε U = 1 := by rcases hε U with h | h <;> rw [h] <;> norm_num
  refine ⟨-(W (k + 1) U).b * ε U, ε U * s U * 7 ^ k * (W (k + 1) U).s, ?_⟩
  rw [pow_succ] at hd
  linear_combination ε U * hd + he2

/-- (DigitA) The forward end of a production as a 7-adic digit law:
`s (X β V) a V (2 n + β) = s V 7 ^ (n + β) a (X β V) (n) + ε (X β V) s (Y β V)`. -/
theorem fold_a_digit {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (V : ι) (β : ℕ) (hβ : β < 2) (n : ℕ) (hn : N₀ ≤ n) :
    s (X β V) * (W (2 * n + β) V).a =
      s V * 7 ^ (n + β) * (W n (X β V)).a + ε (X β V) * s (Y β V) := by
  have hF := hW n hn β hβ V
  have hqF : (junctionMat (W n (X β V)) (x β V) (-1) (W n (Y β V))).q =
      s V * (7 ^ β * (7 ^ n) ^ 2) := by
    rw [← hF, hq (2 * n + β) (by omega) V]
    ring
  have ha := fold_a_gen (W n (X β V)) (W n (Y β V)) (x β V) (7 ^ n) (7 ^ β) (s V)
    (s (X β V)) (s (Y β V)) (pow_ne_zero _ (by norm_num)) (hq n hn _) (hq n hn _) hqF
  rw [hdet n hn, ← hF] at ha
  linear_combination ha

/-- (DigitB) The reversed end of a production as a 7-adic digit law:
`s (Y β V) b V (2 n + β) = s V 7 ^ (n + β) a (Y β V) (n) - ε (Y β V) s (X β V)`. -/
theorem fold_b_digit {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (V : ι) (β : ℕ) (hβ : β < 2) (n : ℕ) (hn : N₀ ≤ n) :
    s (Y β V) * (W (2 * n + β) V).b =
      s V * 7 ^ (n + β) * (W n (Y β V)).a - ε (Y β V) * s (X β V) := by
  have hF := hW n hn β hβ V
  have hqF : (junctionMat (W n (X β V)) (x β V) (-1) (W n (Y β V))).q =
      s V * (7 ^ β * (7 ^ n) ^ 2) := by
    rw [← hF, hq (2 * n + β) (by omega) V]
    ring
  have hb := fold_b_gen (W n (X β V)) (W n (Y β V)) (x β V) (7 ^ n) (7 ^ β) (s V)
    (s (X β V)) (s (Y β V)) (pow_ne_zero _ (by norm_num)) (hq n hn _) (hq n hn _) hqF
  rw [hdet n hn, ← hF] at hb
  linear_combination hb

/-- (Risk of `N1Block`: window transfer to the X-halves) At a production with equal cofactors of the
name and its halves, the window of the forward end of the name at the level `2 n + β` gives the
same window of the forward end of the X-half at the level `n`, for every `n ≥ 1`: the
recursion `a V (2 n + β) = 7 ^ (n + β) a (X β V) (n) + ε (X β V)` is level-free. -/
theorem x_half_a_window {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (V : ι) (β : ℕ) (hβ : β < 2) (n : ℕ) (hn : N₀ ≤ n) (h1 : 1 ≤ n) (hs : 0 < s V)
    (hX : s (X β V) = s V) (hY : s (Y β V) = s V)
    (hV : s V * 7 ^ (2 * n + β) ≤ 6 * (W (2 * n + β) V).a ∧
      7 * (W (2 * n + β) V).a ≤ 6 * (s V * 7 ^ (2 * n + β))) :
    s V * 7 ^ n ≤ 6 * (W n (X β V)).a ∧ 7 * (W n (X β V)).a ≤ 6 * (s V * 7 ^ n) := by
  have ha := fold_a_digit N₀ s ε x X Y W hW hq hdet V β hβ n hn
  rw [hX, hY] at ha
  set a := (W n (X β V)).a
  set K : ℤ := 7 ^ β * 7 ^ n with hKdef
  have haV : (W (2 * n + β) V).a = K * a + ε (X β V) := by
    have : ((W (2 * n + β) V).a - (K * a + ε (X β V))) * s V = 0 := by
      rw [hKdef]; linear_combination ha
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  obtain ⟨e1, e2⟩ := hV
  rw [haV] at e1 e2
  have hpow : (7 : ℤ) ^ (2 * n + β) = K * 7 ^ n := by rw [hKdef]; ring
  rw [hpow] at e1 e2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hK : 7 ≤ K := by
    rw [hKdef]
    have h7 : (1 : ℤ) ≤ 7 ^ β := one_le_pow₀ (by norm_num)
    have h7' : (1 : ℤ) ≤ 7 ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ]; nlinarith
  have hne : -ε (X β V) = 1 ∨ -ε (X β V) = -1 := by
    rcases hε (X β V) with h | h <;> rw [h] <;> norm_num
  have hsucc : (7 : ℤ) ^ (m + 1) = 7 ^ m * 7 := pow_succ _ _
  constructor
  · have := size_lo K (6 * a - s V * 7 ^ (m + 1)) (-ε (X β V)) hK hne (by nlinarith)
    linarith
  · have := size_hi K (a - 6 * s V * 7 ^ m) (-ε (X β V)) hK hne
      (by rw [hsucc] at e2; nlinarith)
    rw [hsucc]; linarith

/-- The cofactors and signs of the two halves of one name, by production. -/
structure HalfData where
  /-- cofactor of the X-half of the production `β` -/
  sX : ℕ → ℤ
  /-- cofactor of the Y-half of the production `β` -/
  sY : ℕ → ℤ
  /-- sign of the X-half of the production `β` -/
  eX : ℕ → ℤ
  /-- sign of the Y-half of the production `β` -/
  eY : ℕ → ℤ

/-- The half data of a name of a system. -/
def halfOf {ι : Type*} (s ε : ι → ℤ) (X Y : ℕ → ι → ι) (V : ι) : HalfData :=
  ⟨fun β => s (X β V), fun β => s (Y β V), fun β => ε (X β V), fun β => ε (Y β V)⟩

/-- (DigitA) The forward end `v` of a name of cofactor `sV` against the forward ends `f β`
of its X-halves, with the unit digit, at every level `n ≥ N`. -/
def DigitA (N : ℕ) (sV : ℤ) (d : HalfData) (v : ℕ → ℤ) (f : ℕ → ℕ → ℤ) : Prop :=
  ∀ n, N ≤ n → ∀ β, β < 2 →
    d.sX β * v (2 * n + β) = sV * 7 ^ (n + β) * f β n + d.eX β * d.sY β ∧ IsCoprime (f β n) 7

/-- (DigitB) The reversed end `v` of a name of cofactor `sV` against the forward ends `f β`
of its Y-halves, with the unit digit, at every level `n ≥ N`. -/
def DigitB (N : ℕ) (sV : ℤ) (d : HalfData) (v : ℕ → ℤ) (f : ℕ → ℕ → ℤ) : Prop :=
  ∀ n, N ≤ n → ∀ β, β < 2 →
    d.sY β * v (2 * n + β) = sV * 7 ^ (n + β) * f β n - d.eY β * d.sX β ∧ IsCoprime (f β n) 7

/-- DigitA holds at every name of a system. -/
theorem digitA_of_sys {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (V : ι) :
    DigitA (N₀ + 1) (s V) (halfOf s ε X Y V) (fun n => (W n V).a)
      (fun β n => (W n (X β V)).a) := fun n hn β hβ =>
  ⟨fold_a_digit N₀ s ε x X Y W hW hq hdet V β hβ n (by omega),
    a_coprime_seven N₀ s ε W hq hdet hε _ n (by omega) (by omega)⟩

/-- DigitB holds at every name of a system. -/
theorem digitB_of_sys {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (V : ι) :
    DigitB (N₀ + 1) (s V) (halfOf s ε X Y V) (fun n => (W n V).b)
      (fun β n => (W n (Y β V)).a) := fun n hn β hβ =>
  ⟨fold_b_digit N₀ s ε x X Y W hW hq hdet V β hβ n (by omega),
    a_coprime_seven N₀ s ε W hq hdet hε _ n (by omega) (by omega)⟩

/-- The block `N0Block` of the 3-block of C_C below a gap half `P` together with the digit laws
of the productions of `X0A`, `Y0A`, `Y1A`, `A`, `A'` (`A' = X 1 P`, `A = Y 1 P`), the
determinants of `A` and `A'` and the window of the forward end of `A`, at every level. -/
def N1Block (N : ℕ) (x x0 e0 e1 e0' eA eA' : ℤ) (a0 a1 c0 bA' bA bX bY aA aA' : ℕ → ℤ)
    (dY0 dX0 dY1 dA dA' : HalfData) (fXY0 fYY0 fYX0 fXY1 fXA fXA' : ℕ → ℕ → ℤ) : Prop :=
  N0Block N x x0 e0 e1 e0' a0 a1 c0 bA' bA bX bY ∧
    DigitA N 3 dY0 a0 fXY0 ∧ DigitB N 3 dY0 bY fYY0 ∧ DigitB N 3 dX0 bX fYX0 ∧
    DigitA N 3 dY1 a1 fXY1 ∧ DigitA N 3 dA aA fXA ∧ DigitA N 3 dA' aA' fXA' ∧
    (eA = 1 ∨ eA = -1) ∧ (eA' = 1 ∨ eA' = -1) ∧
    ∀ m, 2 * N ≤ m →
      (3 * 7 ^ m : ℤ) ∣ aA m * bA m + eA ∧ (3 * 7 ^ m : ℤ) ∣ aA' m * bA' m + eA' ∧
        Win 3 m (aA m)

/-- is necessary: in every lettered binary carried system, at a name `P` carrying the
3-block of the tuple C_C below it, the entries of the words and of their halves satisfy
`N1Block` at every level `n ≥ N₀ + 1`. -/
theorem n1Block_of_sys {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (P : ι) (hP : s P = 3) (hA' : s (X 1 P) = 3) (hA : s (Y 1 P) = 3)
    (hX0 : s (X 0 (Y 1 P)) = 3) (hY0 : s (Y 0 (Y 1 P)) = 3)
    (hX1 : s (X 1 (Y 1 P)) = 3) (hY1 : s (Y 1 (Y 1 P)) = 3)
    (hX0' : s (X 0 (X 1 P)) = 1) (hY0' : s (Y 0 (X 1 P)) = 1) :
    N1Block (N₀ + 1) (x 1 P) (x 0 (Y 1 P)) (ε (Y 0 (Y 1 P))) (ε (Y 1 (Y 1 P)))
      (ε (Y 0 (X 1 P))) (ε (Y 1 P)) (ε (X 1 P))
      (fun n => (W n (Y 0 (Y 1 P))).a) (fun n => (W n (Y 1 (Y 1 P))).a)
      (fun n => (W n (Y 0 (X 1 P))).a) (fun n => (W n (X 1 P)).b) (fun n => (W n (Y 1 P)).b)
      (fun n => (W n (X 0 (Y 1 P))).b) (fun n => (W n (Y 0 (Y 1 P))).b)
      (fun n => (W n (Y 1 P)).a) (fun n => (W n (X 1 P)).a)
      (halfOf s ε X Y (Y 0 (Y 1 P))) (halfOf s ε X Y (X 0 (Y 1 P)))
      (halfOf s ε X Y (Y 1 (Y 1 P))) (halfOf s ε X Y (Y 1 P)) (halfOf s ε X Y (X 1 P))
      (fun β n => (W n (X β (Y 0 (Y 1 P)))).a) (fun β n => (W n (Y β (Y 0 (Y 1 P)))).a)
      (fun β n => (W n (Y β (X 0 (Y 1 P)))).a) (fun β n => (W n (X β (Y 1 (Y 1 P)))).a)
      (fun β n => (W n (X β (Y 1 P))).a) (fun β n => (W n (X β (X 1 P))).a) := by
  have dA := fun V => digitA_of_sys N₀ s ε x X Y W hW hq hdet hε V
  have dB := fun V => digitB_of_sys N₀ s ε x X Y W hW hq hdet hε V
  have h1 := dA (Y 0 (Y 1 P)); rw [hY0] at h1
  have h2 := dB (Y 0 (Y 1 P)); rw [hY0] at h2
  have h3 := dB (X 0 (Y 1 P)); rw [hX0] at h3
  have h4 := dA (Y 1 (Y 1 P)); rw [hY1] at h4
  have h5 := dA (Y 1 P); rw [hA] at h5
  have h6 := dA (X 1 P); rw [hA'] at h6
  refine ⟨n0Block_of_sys N₀ s ε x X Y W hW hq hdet hε hx hends P hP hA' hA hX0 hY0 hX1 hY1
    hX0' hY0', h1, h2, h3, h4, h5, h6, hε _, hε _, fun m hm => ⟨?_, ?_, ?_⟩⟩
  · have hd := hdet m (by omega) (Y 1 P)
    simp only [det] at hd
    rw [hq m (by omega), hA] at hd
    exact ⟨(W m (Y 1 P)).s, by linear_combination -hd⟩
  · have hd := hdet m (by omega) (X 1 P)
    simp only [det] at hd
    rw [hq m (by omega), hA'] at hd
    exact ⟨(W m (X 1 P)).s, by linear_combination -hd⟩
  · have hw := y_half_a_window N₀ s ε x X Y W hW hq hdet hε hends P 1 (by norm_num) m
      (by omega) (by omega) (by rw [hP]; norm_num) (by rw [hA', hP]) (by rw [hA, hP])
    rw [hP] at hw
    exact hw

/-- (Construction side: `N1Block` is strictly stronger than `N0Block`) The uniform solution `blkA` of
`N0Block` (`n0Block_sat`) meets no digit law DigitA, for any half cofactors and signs: its
digit at the place `n` of the level `2 n` is `0`. -/
theorem not_digitA_blkA (N : ℕ) (d : HalfData) (f : ℕ → ℕ → ℤ) : ¬ DigitA N 3 d blkA f := by
  intro h
  set D : ℤ := d.sX 0 - d.eX 0 * d.sY 0 with hD
  set n : ℕ := max N (D.natAbs + 3) with hn
  obtain ⟨he, hc⟩ := h n (le_max_left _ _) 0 (by norm_num)
  have hn3 : 3 ≤ n := by omega
  obtain ⟨k, hk⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hb : blkA (2 * n + 0) = 76 * (7 ^ n * 7 ^ (k + 1)) + 1 := by
    simp only [blkA]
    rw [show 2 * n + 0 - 2 = n + (k + 1) by omega, pow_add]
  rw [hb] at he
  have hdvd : (7 ^ n : ℤ) ∣ D := ⟨3 * f 0 n - 76 * d.sX 0 * 7 ^ (k + 1), by
    rw [hD]; simp only [add_zero] at he; linear_combination he⟩
  have hlt : D.natAbs < (7 ^ n : ℤ).natAbs := by
    rw [Int.natAbs_pow]
    have : n < 7 ^ n := Nat.lt_pow_self (by norm_num)
    simp only [Int.reduceAbs] at *
    omega
  have hD0 : D = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt
  have h7 : (7 : ℤ) ∣ 3 * f 0 n := ⟨76 * d.sX 0 * 7 ^ k, by
    have hpos : (7 : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have : (7 : ℤ) ^ n * (3 * f 0 n - 76 * d.sX 0 * 7 ^ (k + 1)) = 0 := by
      rw [hD] at hD0; simp only [add_zero] at he; linear_combination hD0 - he
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hpos
    · rw [pow_succ] at h0; linear_combination h0⟩
  have h73 : (7 : ℤ) ∣ 3 := hc.symm.dvd_of_dvd_mul_right h7
  norm_num at h73

/-- The solution of `N0Block` does not extend to `N1Block`: no `N1Block` has `a0 = blkA`. -/
theorem not_n1Block_blkA (N : ℕ) (x x0 e0 e1 e0' eA eA' : ℤ) (a1 c0 bA' bA bX bY aA aA' : ℕ → ℤ)
    (dY0 dX0 dY1 dA dA' : HalfData) (fXY0 fYY0 fYX0 fXY1 fXA fXA' : ℕ → ℕ → ℤ) :
    ¬ N1Block N x x0 e0 e1 e0' eA eA' blkA a1 c0 bA' bA bX bY aA aA' dY0 dX0 dY1 dA dA'
      fXY0 fYY0 fYX0 fXY1 fXA fXA' := fun h => not_digitA_blkA N dY0 fXY0 h.2.1

end ZarembaSeven
