import ZarembaSeven.ReverseState

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! One-letter linkage of a word of `2 ^ b * 7 ^ c` to a word of `7 ^ c`.

* `linkage_den`: `den (w ++ [x] ++ v) = 7 ^ (2 c + j)` with `den w = 7 ^ c`,
  `den v = 2 ^ b 7 ^ c` is the equation `num v + 2 ^ b (x 7 ^ c + r) = 7 ^ (c + j)`.
* `two_adic_seven`: `2 ^ h ∣ 7 ^ e ∓ 1`, `e ≥ 1`, forces `h ≤ v₂(e) + 3` (lifting the exponent).
* `linkage_two_adic`: if `num v ≡ ±1 (mod 2 ^ h)`, `h ≤ b`, the linkage forces
  `h ≤ v₂(c + j) + 3` and `2 ^ b < 7 ^ j < 7 · 2 ^ b`.
* `fold_congr`: a classical fold `X · conn x₀ · Yᵀ` of two unimodular matrices with the same
  denominator `q₀` and `2 Y.b = 2 X.b + k q₀` has `2 · den = q₀² (2 x₀ - k)` and forward and
  reversed numerators `≡ 1` and `≡ -1` modulo `q₀ / 2` (the shape of the folds
  with `k = 0, x₀ = 1` and `2 x₀ - k = 7`).
* `linkage_fold_blocked`: no one-letter linkage through such a fold word (read forward or
  backward) when `q₀ = 2 ^ m · o`, `o` odd, `2 x₀ - k ∈ {2, 7}`, `4 c < b`, `m ≥ 8`. -/

/-- The one-letter linkage equation. -/
theorem linkage_den (w v : List ℕ) (x c b j : ℕ) (hq : den w = 7 ^ c)
    (hv : den v = 2 ^ b * 7 ^ c) (hW : den (w ++ [x] ++ v) = 7 ^ (2 * c + j)) :
    (num v : ℤ) + 2 ^ b * (x * 7 ^ c + (mat w).b) = 7 ^ (c + j) := by
  have h := (mat_glue_one w v x).1
  have e1 := (mat_den (w ++ [x] ++ v)).1
  have e2 := (mat_den w).1
  have e3 := (mat_den v).1
  have e4 := (mat_den v).2
  rw [hW] at e1
  rw [hq] at e2
  rw [hv] at e3
  rw [e1, e2, e3, e4] at h
  push_cast at h
  have h7 : (0 : ℤ) < 7 ^ c := by positivity
  refine mul_left_cancel₀ h7.ne' ?_
  have : (7 : ℤ) ^ (2 * c + j) = 7 ^ c * 7 ^ (c + j) := by ring
  rw [← this, h]
  ring

/-- Lifting the exponent at the prime two for the base seven: `2 ^ h ∣ 7 ^ e - ε`, `ε = ± 1`,
`e ≥ 1`, forces `h ≤ v₂(e) + 3`. -/
theorem two_adic_seven (e h : ℕ) (he : 1 ≤ e) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hd : (2 : ℤ) ^ h ∣ 7 ^ e - ε) : h ≤ padicValNat 2 e + 3 := by
  have h16 : (7 : ℤ) ^ 2 ≡ 1 [ZMOD 16] := by norm_num [Int.ModEq]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' e
  · -- even exponent
    obtain ⟨a, ha⟩ : (16 : ℤ) ∣ 7 ^ (2 * k) - 1 := by
      have := (h16.pow k).symm
      rw [← pow_mul, one_pow] at this
      exact (Int.modEq_iff_dvd.mp this)
    rcases hε with rfl | rfl
    · -- `7 ^ e - 1`: lifting the exponent
      have hk : k ≠ 0 := by omega
      have hpos : 1 ≤ 7 ^ (2 * k) := Nat.one_le_pow _ _ (by norm_num)
      have hd' : 2 ^ h ∣ 7 ^ (2 * k) - 1 := by
        have : ((7 ^ (2 * k) - 1 : ℕ) : ℤ) = 7 ^ (2 * k) - 1 := by push_cast [hpos]; ring
        rw [← Int.natCast_dvd_natCast, this]
        exact_mod_cast hd
      have hne : 7 ^ (2 * k) - 1 ≠ 0 := by
        have : 7 ≤ 7 ^ (2 * k) := Nat.le_self_pow (by omega) 7
        omega
      have hle := (padicValNat_dvd_iff_le hne).mp hd'
      have lte := padicValNat.pow_two_sub_one (x := 7) (n := 2 * k) (by norm_num) (by norm_num)
        (by omega) (even_two_mul k)
      have v8 : padicValNat 2 (7 + 1) = 3 := by
        rw [show 7 + 1 = 2 ^ 3 by norm_num, padicValNat.prime_pow]
      have v6 : padicValNat 2 (7 - 1) = 1 := by
        rw [show 7 - 1 = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]
      omega
    · -- `7 ^ e + 1 = 2 + 16 a`
      by_contra hh
      have h4 : (4 : ℤ) ∣ 2 ^ h := ⟨2 ^ (h - 2), by
        rw [show h = 2 + (h - 2) by omega, pow_add]; norm_num⟩
      obtain ⟨b, hb⟩ := h4.trans hd
      omega
  · -- odd exponent: `7 ^ e = 7 + 16 · 7 a`
    obtain ⟨a, ha⟩ : (16 : ℤ) ∣ 7 ^ (2 * k) - 1 := by
      have := (h16.pow k).symm
      rw [← pow_mul, one_pow] at this
      exact (Int.modEq_iff_dvd.mp this)
    have e7 : (7 : ℤ) ^ (2 * k + 1) = 7 + 16 * (7 * a) := by
      rw [pow_succ]
      linear_combination 7 * ha
    by_contra hh
    have h16' : (16 : ℤ) ∣ 2 ^ h := ⟨2 ^ (h - 4), by
      rw [show h = 4 + (h - 4) by omega, pow_add]; norm_num⟩
    obtain ⟨b, hb⟩ := h16'.trans hd
    rw [e7] at hb
    rcases hε with rfl | rfl <;> omega

/-- The 2-adic linkage obstruction: a word `w` of `7 ^ c`, a letter `1 ≤ x ≤ 5` and a
word `v` of `2 ^ b 7 ^ c` whose forward numerator is `≡ ε = ± 1` modulo `2 ^ h`, `h ≤ b`, glue to a
word of `7 ^ (2 c + j)` only if `h ≤ v₂(c + j) + 3` and `2 ^ b < 7 ^ j < 7 · 2 ^ b`. -/
theorem linkage_two_adic (w v : List ℕ) (x c b j h : ℕ) (hc : 1 ≤ c) (hw : Pos w) (hv : Pos v)
    (hx1 : 1 ≤ x) (hx5 : x ≤ 5) (hq : den w = 7 ^ c) (hvq : den v = 2 ^ b * 7 ^ c)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hhb : h ≤ b) (hN : (2 : ℤ) ^ h ∣ (num v : ℤ) - ε)
    (hW : den (w ++ [x] ++ v) = 7 ^ (2 * c + j)) :
    h ≤ padicValNat 2 (c + j) + 3 ∧ 2 ^ b < 7 ^ j ∧ 7 ^ j < 7 * 2 ^ b := by
  have key := linkage_den w v x c b j hq hvq hW
  have h7c : (7 : ℤ) ≤ 7 ^ c := by
    calc (7 : ℤ) = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ c := pow_le_pow_right₀ (by norm_num) hc
  have hw0 : w ≠ [] := by
    rintro rfl
    simp only [den] at hq
    have : 7 ≤ 7 ^ c := by exact_mod_cast h7c
    omega
  have hv0 : v ≠ [] := by
    rintro rfl
    simp only [den] at hvq
    have : 7 ≤ 7 ^ c := by exact_mod_cast h7c
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    nlinarith
  obtain ⟨r1, -, -, -, -⟩ := mat_bounds w hw0 hw
  have hqw : (mat w).q = 7 ^ c := by rw [(mat_den w).1, hq]; push_cast; ring
  have hr : (mat w).b < 7 ^ c := by
    have := mat_b_lt w hw0 hw (by rw [hqw]; linarith)
    rwa [hqw] at this
  obtain ⟨-, -, -, a2, a3⟩ := mat_bounds v hv0 hv
  have hNv : (num v : ℤ) ≤ 2 ^ b * 7 ^ c := by
    rw [← (mat_den v).2]
    have := (mat_den v).1
    rw [hvq] at this
    push_cast at this
    rw [← this]
    linarith
  have hN0 : (0 : ℤ) ≤ num v := by positivity
  have hx1' : (1 : ℤ) ≤ x := by exact_mod_cast hx1
  have hx5' : (x : ℤ) ≤ 5 := by exact_mod_cast hx5
  have h2b : (0 : ℤ) < 2 ^ b := by positivity
  have h7j : (7 : ℤ) ^ (c + j) = 7 ^ c * 7 ^ j := by ring
  refine ⟨?_, ?_, ?_⟩
  · apply two_adic_seven (c + j) h (by omega) ε hε
    have hb : (2 : ℤ) ^ h ∣ 2 ^ b := pow_dvd_pow 2 hhb
    have : (7 : ℤ) ^ (c + j) - ε = ((num v : ℤ) - ε) + 2 ^ b * (x * 7 ^ c + (mat w).b) := by
      rw [← key]; ring
    rw [this]
    exact dvd_add hN (dvd_mul_of_dvd_left hb _)
  · have : (2 : ℤ) ^ b * 7 ^ c < 7 ^ c * 7 ^ j := by
      rw [← h7j, ← key]
      nlinarith
    have h' : (2 : ℤ) ^ b < 7 ^ j := by nlinarith
    exact_mod_cast h'
  · have : (7 : ℤ) ^ c * 7 ^ j < 7 ^ c * (7 * 2 ^ b) := by
      rw [← h7j, ← key]
      nlinarith
    have h' : (7 : ℤ) ^ j < 7 * 2 ^ b := lt_of_mul_lt_mul_left this (by positivity)
    exact_mod_cast h'

/-- The classical fold of two unimodular matrices with one denominator `q₀`
(`X · conn x₀ · Yᵀ`, `2 Y.b = 2 X.b + k q₀`): its denominator is `q₀² (2 x₀ - k) / 2`, its
forward numerator is `1` and its upper right entry is `-1` modulo `q₀ / 2`. -/
theorem fold_congr (X Y : Mat) (x₀ k q₀ : ℤ) (hX : det X = 1) (hY : det Y = 1) (hXq : X.q = q₀)
    (hYq : Y.q = q₀) (hb : 2 * Y.b = 2 * X.b + k * q₀) :
    2 * (mul (mul X (conn x₀)) (tr Y)).q = q₀ ^ 2 * (2 * x₀ - k) ∧
      q₀ ∣ 2 * ((mul (mul X (conn x₀)) (tr Y)).a - 1) ∧
      q₀ ∣ 2 * ((mul (mul X (conn x₀)) (tr Y)).b + 1) := by
  simp only [det] at hX hY
  simp only [mul, conn, tr]
  rw [hXq] at hX ⊢
  rw [hYq] at hY ⊢
  refine ⟨by linear_combination (-q₀) * hb, ⟨X.a * (2 * x₀ - k), ?_⟩, ⟨Y.a * (2 * x₀ - k), ?_⟩⟩
  · linear_combination 2 * hX - X.a * hb
  · linear_combination (-2) * hY - Y.a * hb

/-- `12 m + 4 < 2 ^ (m - 1)` for `m ≥ 8`. -/
theorem twelve_lt_two_pow (m : ℕ) (hm : 8 ≤ m) : 12 * m + 4 < 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
    omega

/-- The 2-adic part of the denominator of the fold: with `q₀ = 2 ^ m o`, `o` odd,
`2 x₀ - k ∈ {2, 7}` and `2 · 2 ^ b 7 ^ c = q₀² (2 x₀ - k)`, the exponent `b` is `2 m - 1` or
`2 m`: `2 m ≤ b + 1` and `b ≤ 2 m`. -/
theorem fold_two_exponent (b c m : ℕ) (o z : ℤ) (ho : Odd o) (hz : z = 2 ∨ z = 7)
    (h : 2 * (2 ^ b * 7 ^ c) = (2 ^ m * o) ^ 2 * z) : 2 * m ≤ b + 1 ∧ b ≤ 2 * m := by
  constructor
  · have hd : (2 : ℤ) ^ (2 * m) ∣ 2 ^ (b + 1) * 7 ^ c :=
      ⟨o ^ 2 * z, by rw [pow_succ]; linear_combination h⟩
    have hco : IsCoprime ((2 : ℤ) ^ (2 * m)) (7 ^ c) :=
      IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
    have h2 : (2 : ℤ) ^ (2 * m) ∣ 2 ^ (b + 1) := hco.dvd_of_dvd_mul_right hd
    have h3 : 2 ^ (2 * m) ∣ 2 ^ (b + 1) := by exact_mod_cast h2
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h3
  · by_contra hh
    obtain ⟨d, rfl⟩ : ∃ d, b = 2 * m + 1 + d := ⟨b - 2 * m - 1, by omega⟩
    have h1 : (2 : ℤ) ^ (2 * m) * 4 ∣ 2 ^ (2 * m) * (o ^ 2 * z) :=
      ⟨2 ^ d * 7 ^ c, by linear_combination -h⟩
    have h2 : (4 : ℤ) ∣ o ^ 2 * z := (mul_dvd_mul_iff_left (by positivity)).mp h1
    obtain ⟨n, rfl⟩ := ho
    obtain ⟨d', hd'⟩ := h2
    rcases hz with rfl | rfl
    · have : (2 * n + 1) ^ 2 * 2 = 4 * (2 * n ^ 2 + 2 * n) + 2 := by ring
      omega
    · have : (2 * n + 1) ^ 2 * 7 = 4 * (7 * n ^ 2 + 7 * n + 1) + 3 := by ring
      omega

/-- The linkage obstruction for fold words: no word of `7 ^ (2 c + j)` is a word of `7 ^ c`, one letter
`1 ≤ x ≤ 5` and a classical fold word `v` of `2 ^ b 7 ^ c` (read forward, or backward when
`backward` holds) whose fold has the denominator `q₀ = 2 ^ m o`, `o` odd, and
`2 x₀ - k ∈ {2, 7}` (two fold shapes), once `4 c < b` and `m ≥ 8`. -/
theorem linkage_fold_blocked (w v : List ℕ) (x c b j m : ℕ) (hc : 1 ≤ c) (hw : Pos w)
    (hv : Pos v) (hx1 : 1 ≤ x) (hx5 : x ≤ 5) (hq : den w = 7 ^ c)
    (X Y : Mat) (x₀ k o : ℤ) (hX : det X = 1) (hY : det Y = 1) (hXq : X.q = 2 ^ m * o)
    (hYq : Y.q = 2 ^ m * o) (hb : 2 * Y.b = 2 * X.b + k * (2 ^ m * o)) (ho : Odd o)
    (hz : 2 * x₀ - k = 2 ∨ 2 * x₀ - k = 7) (hmat : mat v = mul (mul X (conn x₀)) (tr Y))
    (hvq : den v = 2 ^ b * 7 ^ c) (hcb : 4 * c < b) (hm : 8 ≤ m) (backward : Bool) :
    den (w ++ [x] ++ (if backward then v.reverse else v)) ≠ 7 ^ (2 * c + j) := by
  intro hW
  obtain ⟨f1, f2, f3⟩ := fold_congr X Y x₀ k (2 ^ m * o) hX hY hXq hYq hb
  rw [← hmat] at f1 f2 f3
  have hden : (mat v).q = 2 ^ b * 7 ^ c := by rw [(mat_den v).1, hvq]; push_cast; ring
  obtain ⟨hmb, hbm⟩ : 2 * m ≤ b + 1 ∧ b ≤ 2 * m := by
    rw [hden] at f1
    exact fold_two_exponent b c m o (2 * x₀ - k) ho hz f1
  -- the forward numerator of the word glued in is `≡ ε` modulo `2 ^ (m - 1)`
  set u := if backward then v.reverse else v with hu
  have hup : Pos u := by
    rw [hu]; split
    · intro y hy; exact hv y (List.mem_reverse.mp hy)
    · exact hv
  have huq : den u = 2 ^ b * 7 ^ c := by
    rw [hu]; split
    · have := (mat_den v.reverse).1
      rw [mat_reverse] at this
      simp only [tr] at this
      have h2 : ((den v.reverse : ℕ) : ℤ) = ((2 ^ b * 7 ^ c : ℕ) : ℤ) := by
        rw [← this, hden]; push_cast; ring
      exact_mod_cast h2
    · exact hvq
  have hm1 : (2 : ℤ) ^ m ∣ 2 * 2 ^ (m - 1) := ⟨1, by
    rw [show m = (m - 1) + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring⟩
  obtain ⟨ε, hε, hN⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (2 : ℤ) ^ (m - 1) ∣ (num u : ℤ) - ε := by
    have h2m : ∀ y : ℤ, (2 ^ m * o) ∣ 2 * y → (2 : ℤ) ^ (m - 1) ∣ y := by
      intro y ⟨d, hd⟩
      refine ⟨o * d, ?_⟩
      have : (2 : ℤ) * y = 2 * (2 ^ (m - 1) * (o * d)) := by
        rw [hd, show m = (m - 1) + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
      linarith
    rw [hu]; split
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have := h2m _ f3
      have e : (num v.reverse : ℤ) = (mat v).b := by
        rw [← (mat_den v.reverse).2, mat_reverse]; rfl
      rw [e]
      simpa using this
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [← (mat_den v).2]
      exact h2m _ f2
  obtain ⟨l1, l2, l3⟩ := linkage_two_adic w u x c b j (m - 1) hc hw hup hx1 hx5 hq huq ε hε
    (by omega) hN hW
  -- size: `2 ^ (m - 1) ≤ 8 (c + j) ≤ 12 m + 4 < 2 ^ (m - 1)`
  have hv2 : 2 ^ padicValNat 2 (c + j) ≤ c + j :=
    Nat.le_of_dvd (by omega) ((padicValNat_dvd_iff_le (by omega)).mpr le_rfl)
  have hj : j ≤ m := by
    by_contra hh
    have e1 : 4 ^ m ≤ 7 ^ m := Nat.pow_le_pow_left (by norm_num) m
    have e2 : 7 ^ (m + 1) ≤ 7 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ b ≤ 4 ^ m := by
      calc 2 ^ b ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) hbm
        _ = 4 ^ m := by rw [pow_mul]; norm_num
    rw [pow_succ] at e2
    omega
  have p1 : 2 ^ (m - 1) ≤ 2 ^ (padicValNat 2 (c + j) + 3) := Nat.pow_le_pow_right (by norm_num) l1
  have p2 := twelve_lt_two_pow m hm
  rw [pow_add] at p1
  omega

end ZarembaSeven
