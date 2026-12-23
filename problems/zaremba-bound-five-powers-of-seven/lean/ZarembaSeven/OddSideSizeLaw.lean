import ZarembaSeven.OddSideThreeAdicClass

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The size law of the 3-block below a gap half.

* `size_lo`, `size_hi`: the two integer cores of a size law (`K ≥ 7`, `ε = ± 1`).
* `fold_b_equal`: the reversed end of a production whose halves have equal cofactors.
* `y_half_a_window` (the risk of `N0Block`): at a production with equal cofactors of the name and its
  halves, the end window of the name at the level `2 n + β` gives the same window of the lower left
  entry of the Y-half at the level `n`, for every `n ≥ 1`: the recursion
  `b V (2 n + β) = 7 ^ (β + n) a (Y β V) (n) - ε` is level-free (the growth `7 ^ n` cancels).
* `y_half_a_window_one`: the same below a name of cofactor `3` with halves of cofactor `1`.
* `Win`, `N0Block`: the block `N0Block` of exact level equations of the 3-block of the tuple C_C below a
  gap half `P` (q-laws, reversed ends, a determinant, end windows of every entry named), at every
  level `n ≥ N`.
* `n0Block_of_sys`: `N0Block` is necessary: every system with that 3-block satisfies `N0Block (N₀ + 1)`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (Size law, lower core) A multiple `K u` with `K ≥ 7` bounded below by `6 ε`, `ε = ± 1`,
has `u ≥ 0`. -/
theorem size_lo (K u e : ℤ) (hK : 7 ≤ K) (he : e = 1 ∨ e = -1) (h : 6 * e ≤ K * u) :
    0 ≤ u := by
  rcases le_or_gt 0 u with h0 | hu
  · exact h0
  exfalso
  have : K * u ≤ -K := by nlinarith
  rcases he with rfl | rfl <;> linarith

/-- (Size law, upper core) A multiple `K (7 u)` with `K ≥ 7` bounded above by `7 ε`,
`ε = ± 1`, has `u ≤ 0`. -/
theorem size_hi (K u e : ℤ) (hK : 7 ≤ K) (he : e = 1 ∨ e = -1) (h : K * (7 * u) ≤ 7 * e) :
    u ≤ 0 := by
  rcases le_or_gt u 0 with h0 | hu
  · exact h0
  exfalso
  have : K ≤ K * u := by nlinarith
  rcases he with rfl | rfl <;> nlinarith

/-- The reversed end of a production with equal half cofactors `c`:
`b V (2 n + β) c = 7 ^ β s V 7 ^ n a (Y β V) (n) - ε (Y β V) c`. -/
theorem fold_b_equal {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (V : ι) (β : ℕ) (hβ : β < 2) (n : ℕ) (hn : N₀ ≤ n) (c : ℤ)
    (hX : s (X β V) = c) (hY : s (Y β V) = c) :
    (W (2 * n + β) V).b * c = 7 ^ β * s V * 7 ^ n * (W n (Y β V)).a - ε (Y β V) * c := by
  have hF := hW n hn β hβ V
  have hqF : (junctionMat (W n (X β V)) (x β V) (-1) (W n (Y β V))).q =
      s V * (7 ^ β * (7 ^ n) ^ 2) := by
    rw [← hF, hq (2 * n + β) (by omega) V]
    ring
  have hb := fold_b_gen (W n (X β V)) (W n (Y β V)) (x β V) (7 ^ n) (7 ^ β) (s V)
    (s (X β V)) (s (Y β V)) (pow_ne_zero _ (by norm_num)) (hq n hn _) (hq n hn _) hqF
  rw [hdet n hn, hX, hY, ← hF] at hb
  linear_combination hb

/-- (Risk of `N0Block`, equal cofactors) The recursion `b V (2 n + β) = 7 ^ (β + n) a (Y β V) (n) - ε`
carries the end window of `V` at the level `2 n + β` to the same window of the lower left entry
of the Y-half at the level `n`: the growth `7 ^ n` cancels (level-free). -/
theorem y_half_a_window {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (V : ι) (β : ℕ) (hβ : β < 2) (n : ℕ) (hn : N₀ ≤ n) (h1 : 1 ≤ n) (hs : 0 < s V)
    (hX : s (X β V) = s V) (hY : s (Y β V) = s V) :
    s V * 7 ^ n ≤ 6 * (W n (Y β V)).a ∧ 7 * (W n (Y β V)).a ≤ 6 * (s V * 7 ^ n) := by
  have hb := fold_b_equal N₀ s ε x X Y W hW hq hdet V β hβ n hn (s V) hX hY
  set a := (W n (Y β V)).a
  set K : ℤ := 7 ^ β * 7 ^ n with hKdef
  have hbV : (W (2 * n + β) V).b = K * a - ε (Y β V) := by
    have : ((W (2 * n + β) V).b - (K * a - ε (Y β V))) * s V = 0 := by
      rw [hKdef]; linear_combination hb
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  obtain ⟨e1, e2⟩ := hends (2 * n + β) (by omega) V
  rw [hq (2 * n + β) (by omega) V, hbV] at e1 e2
  have hpow : (7 : ℤ) ^ (2 * n + β) = K * 7 ^ n := by rw [hKdef]; ring
  rw [hpow] at e1 e2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hK : 7 ≤ K := by
    rw [hKdef]
    have h7 : (1 : ℤ) ≤ 7 ^ β := one_le_pow₀ (by norm_num)
    have h7' : (1 : ℤ) ≤ 7 ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ]; nlinarith
  have hsucc : (7 : ℤ) ^ (m + 1) = 7 ^ m * 7 := pow_succ _ _
  constructor
  · have := size_lo K (6 * a - s V * 7 ^ (m + 1)) (ε (Y β V)) hK (hε _) (by nlinarith)
    linarith
  · have := size_hi K (a - 6 * s V * 7 ^ m) (ε (Y β V)) hK (hε _) (by rw [hsucc] at e2; nlinarith)
    rw [hsucc]; linarith

/-- (Risk of `N0Block`, halves of cofactor one below a parent of cofactor three) The same transfer at a
production `β` of a name `V` with `s V = 3` and halves of cofactor `1`: the lower left entry of
the Y-half lies in the end window of cofactor `1` at every level `n ≥ 1`. -/
theorem y_half_a_window_one {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (V : ι) (β : ℕ) (hβ : β < 2) (n : ℕ) (hn : N₀ ≤ n) (h1 : 1 ≤ n) (hV : s V = 3)
    (hX : s (X β V) = 1) (hY : s (Y β V) = 1) :
    7 ^ n ≤ 6 * (W n (Y β V)).a ∧ 7 * (W n (Y β V)).a ≤ 6 * 7 ^ n := by
  have hb := fold_b_equal N₀ s ε x X Y W hW hq hdet V β hβ n hn 1 hX hY
  set a := (W n (Y β V)).a
  set K : ℤ := 7 ^ β * 7 ^ n with hKdef
  have hbV : (W (2 * n + β) V).b = 3 * K * a - ε (Y β V) := by
    rw [hKdef]; rw [hV] at hb; linear_combination hb
  obtain ⟨e1, e2⟩ := hends (2 * n + β) (by omega) V
  rw [hq (2 * n + β) (by omega) V, hbV, hV] at e1 e2
  have hpow : (7 : ℤ) ^ (2 * n + β) = K * 7 ^ n := by rw [hKdef]; ring
  rw [hpow] at e1 e2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hK : 7 ≤ K := by
    rw [hKdef]
    have h7 : (1 : ℤ) ≤ 7 ^ β := one_le_pow₀ (by norm_num)
    have h7' : (1 : ℤ) ≤ 7 ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ]; nlinarith
  have hsucc : (7 : ℤ) ^ (m + 1) = 7 ^ m * 7 := pow_succ _ _
  constructor
  · have := size_lo K (18 * a - 3 * 7 ^ (m + 1)) (ε (Y β V)) hK (hε _) (by nlinarith)
    linarith
  · have := size_hi K (3 * a - 18 * 7 ^ m) (ε (Y β V)) hK (hε _) (by rw [hsucc] at e2; nlinarith)
    rw [hsucc]; linarith

/-- The end window of cofactor `c` at the level `n`. -/
def Win (c : ℤ) (n : ℕ) (v : ℤ) : Prop := c * 7 ^ n ≤ 6 * v ∧ 7 * v ≤ 6 * (c * 7 ^ n)

/-- The block of exact level equations of the 3-block below a gap half `P` (`s P = s A' =
s A = 3`, even halves `(1, 1)` at `A' = X 1 P`, even and odd halves `(3, 3)` at `A = Y 1 P`) at
every level `n ≥ N`: the q-law of `P` (connector `x`), the reversed ends of `A` at `2 n`, `2 n + 1`
and of `A'` at `2 n`, the q-law of the even production of `A` (connector `x0`), the determinant of
`Y 0 A`, and the end windows of every entry named (the `b` of `A'`, `A`, `X 0 A`, `Y 0 A`, the `a`
of `Y 0 A`, `Y 1 A`, `Y 0 A'`). -/
def N0Block (N : ℕ) (x x0 e0 e1 e0' : ℤ) (a0 a1 c0 bA' bA bX bY : ℕ → ℤ) : Prop :=
  1 ≤ x ∧ x ≤ 5 ∧ 1 ≤ x0 ∧ x0 ≤ 5 ∧ (e0 = 1 ∨ e0 = -1) ∧ (e1 = 1 ∨ e1 = -1) ∧
    (e0' = 1 ∨ e0' = -1) ∧
    ∀ n, N ≤ n →
      bA' n - bA n = (7 - 3 * x) * 7 ^ n ∧
      bA (2 * n) = 7 ^ n * a0 n - e0 ∧
      bA (2 * n + 1) = 7 ^ (n + 1) * a1 n - e1 ∧
      bA' (2 * n) = 3 * 7 ^ n * c0 n - e0' ∧
      bX n - bY n = (1 - 3 * x0) * 7 ^ n ∧
      (3 * 7 ^ n : ℤ) ∣ a0 n * bY n + e0 ∧
      Win 3 n (bA' n) ∧ Win 3 n (bA n) ∧ Win 3 n (bX n) ∧ Win 3 n (bY n) ∧
      Win 3 n (a0 n) ∧ Win 3 n (a1 n) ∧ Win 1 n (c0 n)

/-- is necessary: in every lettered binary carried system, at a name `P` carrying the
3-block of the tuple C_C below it, the entries of the words satisfy `N0Block` at every level
`n ≥ N₀ + 1`. -/
theorem n0Block_of_sys {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    N0Block (N₀ + 1) (x 1 P) (x 0 (Y 1 P)) (ε (Y 0 (Y 1 P))) (ε (Y 1 (Y 1 P)))
      (ε (Y 0 (X 1 P))) (fun n => (W n (Y 0 (Y 1 P))).a) (fun n => (W n (Y 1 (Y 1 P))).a)
      (fun n => (W n (Y 0 (X 1 P))).a) (fun n => (W n (X 1 P)).b) (fun n => (W n (Y 1 P)).b)
      (fun n => (W n (X 0 (Y 1 P))).b) (fun n => (W n (Y 0 (Y 1 P))).b) := by
  refine ⟨(hx 1 P).1, (hx 1 P).2, (hx 0 _).1, (hx 0 _).2, hε _, hε _, hε _, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have h7 : (7 : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h37 : (3 : ℤ) * 7 ^ n ≠ 0 := mul_ne_zero (by norm_num) h7
  have win : ∀ V, s V = 3 → Win 3 n (W n V).b := fun V hV => by
    have := hends n hn0 V
    rw [hq n hn0 V, hV] at this
    exact ⟨this.1, this.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, win _ hA', win _ hA, win _ hX0, win _ hY0, ?_, ?_, ?_⟩
  · -- the q-law of P at the level 2 n + 1
    have h := junctionMat_q (W n (X 1 P)) (W n (Y 1 P)) (x 1 P) (-1)
    rw [← hW n hn0 1 (by norm_num) P, hq _ (by omega), hq n hn0, hq n hn0, hP, hA', hA] at h
    have : (3 * 7 ^ n) * ((W n (X 1 P)).b - (W n (Y 1 P)).b - (7 - 3 * x 1 P) * 7 ^ n) = 0 := by
      linear_combination -h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 h37
    · linear_combination h0
  · have hb := fold_b_equal N₀ s ε x X Y W hW hq hdet (Y 1 P) 0 (by norm_num) n hn0 3 hX0 hY0
    rw [hA] at hb
    have : 3 * ((W (2 * n + 0) (Y 1 P)).b - (7 ^ n * (W n (Y 0 (Y 1 P))).a -
        ε (Y 0 (Y 1 P)))) = 0 := by linear_combination hb
    rcases mul_eq_zero.1 this with h0 | h0
    · norm_num at h0
    · simpa using sub_eq_zero.1 h0
  · have hb := fold_b_equal N₀ s ε x X Y W hW hq hdet (Y 1 P) 1 (by norm_num) n hn0 3 hX1 hY1
    rw [hA] at hb
    have : 3 * ((W (2 * n + 1) (Y 1 P)).b - (7 ^ (n + 1) * (W n (Y 1 (Y 1 P))).a -
        ε (Y 1 (Y 1 P)))) = 0 := by linear_combination hb
    rcases mul_eq_zero.1 this with h0 | h0
    · norm_num at h0
    · exact sub_eq_zero.1 h0
  · have hb := fold_b_equal N₀ s ε x X Y W hW hq hdet (X 1 P) 0 (by norm_num) n hn0 1 hX0' hY0'
    rw [hA'] at hb
    simpa using (by linear_combination hb :
      (W (2 * n + 0) (X 1 P)).b = 3 * 7 ^ n * (W n (Y 0 (X 1 P))).a - ε (Y 0 (X 1 P)))
  · -- the q-law of the even production of A at the level 2 n
    have h := junctionMat_q (W n (X 0 (Y 1 P))) (W n (Y 0 (Y 1 P))) (x 0 (Y 1 P)) (-1)
    rw [← hW n hn0 0 (by norm_num) (Y 1 P), hq _ (by omega), hq n hn0, hq n hn0, hA, hX0,
      hY0] at h
    have : (3 * 7 ^ n) * ((W n (X 0 (Y 1 P))).b - (W n (Y 0 (Y 1 P))).b -
        (1 - 3 * x 0 (Y 1 P)) * 7 ^ n) = 0 := by
      linear_combination -h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 h37
    · linear_combination h0
  · -- the determinant of Y 0 A
    have hd := hdet n hn0 (Y 0 (Y 1 P))
    have hqY := hq n hn0 (Y 0 (Y 1 P))
    rw [hY0] at hqY
    simp only [det] at hd
    exact ⟨(W n (Y 0 (Y 1 P))).s, by rw [← hd, hqY]; ring⟩
  · have := y_half_a_window N₀ s ε x X Y W hW hq hdet hε hends (Y 1 P) 0 (by norm_num) n hn0 hn1
      (by rw [hA]; norm_num) (by rw [hX0, hA]) (by rw [hY0, hA])
    rw [hA] at this
    exact this
  · have := y_half_a_window N₀ s ε x X Y W hW hq hdet hε hends (Y 1 P) 1 (by norm_num) n hn0 hn1
      (by rw [hA]; norm_num) (by rw [hX1, hA]) (by rw [hY1, hA])
    rw [hA] at this
    exact this
  · have := y_half_a_window_one N₀ s ε x X Y W hW hq hdet hε hends (X 1 P) 0 (by norm_num) n hn0
      hn1 hA' hX0' hY0'
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

end ZarembaSeven
