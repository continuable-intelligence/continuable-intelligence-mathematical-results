import ZarembaSeven.CuspCount

set_option autoImplicit false

namespace ZarembaSeven

open Finset Filter

/-! The window law of `CuspCount` on one band of bounds per level.

`LevelOneBandBound S col β σ C T₁` asks the twisted bound of `LevelOneBound` only for the bounds
`T` with `7 ^ k ≤ T ≤ 7 ^ (k + 1)` at the level `k`, and it follows from `LevelOneBound`
(`levelOneBound_band`). The windows between `j 7 ^ k` and `(j + 1) 7 ^ k - 1`, `1 ≤ j ≤ 6`, lie in
that band, so the same count of the windows and of the denominators `j 7 ^ k` gives
`σ ≤ 1 / 2` or `β ≤ 1` against the count at the exponent `β` (`level_band_sigma_le`). The point form
at `T = 7 ^ k` alone is the count at the denominator `7 ^ k` itself.

No decide site. -/

/-- The twisted count bound at the level `k` for the bounds between `7 ^ k` and `7 ^ (k + 1)`. -/
def LevelOneBandBound {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) (β σ C : ℝ) (T₁ : ℕ) :
    Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ T : ℕ, 7 ^ k ≤ T → T ≤ 7 ^ (k + 1) → T₁ ≤ T →
    ∀ f : ZMod (7 ^ k) × ZMod (7 ^ k) → ℝ, UnitInvariant k f → ∑ v ∈ primVec k, f v = 0 →
      |∑ x ∈ S T, f (((col x).1 : ZMod (7 ^ k)), ((col x).2 : ZMod (7 ^ k)))| ≤
        C * (T : ℝ) ^ (β - σ) * Real.sqrt ((∑ v ∈ primVec k, f v ^ 2) / (primVec k).card)

/-- The bound for every `T ≥ 7 ^ k` gives the bound on the band. -/
theorem levelOneBound_band {α : Type*} {S : ℕ → Finset α} {col : α → ℕ × ℕ} {β σ C : ℝ}
    {T₁ : ℕ} (h : LevelOneBound S col β σ C T₁) : LevelOneBandBound S col β σ C T₁ :=
  fun k hk T h1 _ h3 => h k hk T h1 h3

/-- The count of one window between `j 7 ^ k` and `(j + 1) 7 ^ k - 1`, `1 ≤ j ≤ 6`, under the
twisted bound on the band of bounds `[7 ^ k, 7 ^ (k + 1)]` at level `k`. -/
theorem window_count_le_band {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) {M : ℕ}
    (hF : ColumnFamily S col M) {β σ C : ℝ} {T₁ : ℕ} (hgap : LevelOneBandBound S col β σ C T₁)
    (k j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj6 : j ≤ 6) (hT : T₁ ≤ 7 ^ k) :
    ((S ((j + 1) * 7 ^ k - 1)).card : ℝ) ≤ (S (j * 7 ^ k)).card +
      2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ max (β - σ) 0 * Real.sqrt ((7 : ℝ) ^ (k + 1)) := by
  have hP : 1 ≤ 7 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have e1 : (j + 1) * 7 ^ k = j * 7 ^ k + 7 ^ k := by ring
  have e7 : 7 ^ (k + 1) = 7 * 7 ^ k := by ring
  have hj7 : j * 7 ^ k ≤ 6 * 7 ^ k := Nat.mul_le_mul_right _ hj6
  have hA : 7 ^ k ≤ j * 7 ^ k := by
    calc 7 ^ k = 1 * 7 ^ k := (one_mul _).symm
      _ ≤ j * 7 ^ k := Nat.mul_le_mul_right _ hj1
  have hAB : j * 7 ^ k ≤ (j + 1) * 7 ^ k - 1 := by rw [e1]; omega
  have hB7 : (j + 1) * 7 ^ k - 1 ≤ 7 ^ (k + 1) := by rw [e1, e7]; omega
  have hA7 : j * 7 ^ k ≤ 7 ^ (k + 1) := by rw [e7]; omega
  have hw : ∀ x ∈ S ((j + 1) * 7 ^ k - 1), j * 7 ^ k < (col x).1 →
      ((col x).1 : ZMod (7 ^ k)) ≠ 0 := by
    intro x hx h
    have hx1 := (hF.col_le _ x hx).2
    exact window_ne_zero h (by rw [e1] at hx1 ⊢; omega)
  have hsum := sum_window S col hF hAB hw
  have hb1 := hgap k hk (j * 7 ^ k) hA hA7 (le_trans hT hA) (cuspFun k) (cuspFun_unitInvariant k)
    (cuspFun_sum k)
  have hb2 := hgap k hk ((j + 1) * 7 ^ k - 1) (hA.trans hAB) hB7 (le_trans hT (hA.trans hAB))
    (cuspFun k) (cuspFun_unitInvariant k) (cuspFun_sum k)
  have hmono : (S (j * 7 ^ k)).card ≤ (S ((j + 1) * 7 ^ k - 1)).card := by
    rw [hF.trunc _ _ hAB]
    exact card_filter_le _ _
  have hm0 := cuspShare_nonneg k
  have hm : 6 / (7 : ℝ) ^ (k + 1) ≤ cuspShare k := cuspShare_ge k hk
  have hmpos : 0 < cuspShare k := lt_of_lt_of_le (by positivity) hm
  have hmonoR : ((S (j * 7 ^ k)).card : ℝ) ≤ (S ((j + 1) * 7 ^ k - 1)).card := by
    exact_mod_cast hmono
  set N₁ : ℝ := ((S (j * 7 ^ k)).card : ℝ)
  set N₂ : ℝ := ((S ((j + 1) * 7 ^ k - 1)).card : ℝ)
  set m : ℝ := cuspShare k
  set s₁ : ℝ :=
    ∑ x ∈ S (j * 7 ^ k), cuspFun k (((col x).1 : ZMod (7 ^ k)), ((col x).2 : ZMod (7 ^ k)))
  set s₂ : ℝ := ∑ x ∈ S ((j + 1) * 7 ^ k - 1),
    cuspFun k (((col x).1 : ZMod (7 ^ k)), ((col x).2 : ZMod (7 ^ k)))
  set q : ℝ := (∑ v ∈ primVec k, cuspFun k v ^ 2) / (primVec k).card
  set B : ℝ := (7 : ℝ) ^ (k + 1) with hBdef
  set γ : ℝ := max (β - σ) 0
  have hD : 0 ≤ N₂ - N₁ := sub_nonneg.2 hmonoR
  have hq0 : 0 ≤ q := by positivity
  have hqm : q ≤ m := cuspFun_norm_le k
  have hsq0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hB0 : 0 < B := by positivity
  have hXB : ∀ T : ℕ, 1 ≤ T → T ≤ 7 ^ (k + 1) → (T : ℝ) ^ (β - σ) ≤ B ^ γ := by
    intro T h1 h2
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast h1
    have hT2 : (T : ℝ) ≤ B := by rw [hBdef]; exact_mod_cast h2
    calc (T : ℝ) ^ (β - σ) ≤ (T : ℝ) ^ γ := Real.rpow_le_rpow_of_exponent_le hT1 (le_max_left _ _)
      _ ≤ B ^ γ := Real.rpow_le_rpow (by linarith) hT2 (le_max_right _ _)
  have hCX : ∀ T : ℕ, 1 ≤ T → T ≤ 7 ^ (k + 1) →
      C * (T : ℝ) ^ (β - σ) * Real.sqrt q ≤ |C| * B ^ γ * Real.sqrt q := by
    intro T h1 h2
    have hX0 : 0 ≤ (T : ℝ) ^ (β - σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    apply mul_le_mul_of_nonneg_right _ hsq0
    calc C * (T : ℝ) ^ (β - σ) ≤ |C| * (T : ℝ) ^ (β - σ) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hX0
      _ ≤ |C| * B ^ γ := mul_le_mul_of_nonneg_left (hXB T h1 h2) (abs_nonneg C)
  have hc1 := hCX (j * 7 ^ k) (hP.trans hA) hA7
  have hc2 := hCX ((j + 1) * 7 ^ k - 1) (hP.trans (hA.trans hAB)) hB7
  have hmD : m * (N₂ - N₁) ≤ 2 * |C| * B ^ γ * Real.sqrt q := by
    have e : m * (N₂ - N₁) = s₁ - s₂ := by rw [hsum]; ring
    rw [e]
    have t1 := le_abs_self s₁
    have t2 := neg_abs_le s₂
    linarith
  have hmD0 : 0 ≤ m * (N₂ - N₁) := mul_nonneg hm0 hD
  have h1 := mul_self_le_mul_self hmD0 hmD
  have e2 : 2 * |C| * B ^ γ * Real.sqrt q * (2 * |C| * B ^ γ * Real.sqrt q) =
      (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) * (Real.sqrt q * Real.sqrt q) := by ring
  rw [e2, Real.mul_self_sqrt hq0] at h1
  have h2 : m * (m * ((N₂ - N₁) * (N₂ - N₁))) ≤ m * ((2 * |C| * B ^ γ) * (2 * |C| * B ^ γ)) := by
    calc m * (m * ((N₂ - N₁) * (N₂ - N₁))) = m * (N₂ - N₁) * (m * (N₂ - N₁)) := by ring
      _ ≤ (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) * q := h1
      _ ≤ (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) * m :=
          mul_le_mul_of_nonneg_left hqm (mul_self_nonneg _)
      _ = m * ((2 * |C| * B ^ γ) * (2 * |C| * B ^ γ)) := by ring
  have h3 : m * ((N₂ - N₁) * (N₂ - N₁)) ≤ (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) :=
    le_of_mul_le_mul_left h2 hmpos
  have h4 : (N₂ - N₁) * (N₂ - N₁) ≤
      (2 * |C| * B ^ γ * Real.sqrt B) * (2 * |C| * B ^ γ * Real.sqrt B) := by
    have e3 : (2 * |C| * B ^ γ * Real.sqrt B) * (2 * |C| * B ^ γ * Real.sqrt B) =
        (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) * B := by
      rw [show (2 * |C| * B ^ γ * Real.sqrt B) * (2 * |C| * B ^ γ * Real.sqrt B) =
        (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) * (Real.sqrt B * Real.sqrt B) by ring,
        Real.mul_self_sqrt hB0.le]
    rw [e3]
    have h6 : 6 / B * ((N₂ - N₁) * (N₂ - N₁)) ≤ (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) :=
      (mul_le_mul_of_nonneg_right hm (mul_self_nonneg _)).trans h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hB0] at h6
    nlinarith [mul_self_nonneg (N₂ - N₁), mul_self_nonneg (2 * |C| * B ^ γ)]
  have hR0 : 0 ≤ 2 * |C| * B ^ γ * Real.sqrt B := by positivity
  have h5 := (mul_self_le_mul_self_iff hD hR0).2 h4
  linarith

/-- The step from `7 ^ k - 1` to `7 ^ (k + 1) - 1` under the twisted bound on the bands of
bounds. -/
theorem level_step_band {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) {M : ℕ}
    (hF : ColumnFamily S col M) {β σ C : ℝ} {T₁ : ℕ} (hgap : LevelOneBandBound S col β σ C T₁)
    (k : ℕ) (hk : 1 ≤ k) (hT : T₁ ≤ 7 ^ k) :
    ((S (7 ^ (k + 1) - 1)).card : ℝ) ≤ (S (7 ^ k - 1)).card +
      6 * (M * (7 : ℝ) ^ (k + 1) +
        2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ max (β - σ) 0 * Real.sqrt ((7 : ℝ) ^ (k + 1))) := by
  have hP : 1 ≤ 7 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have e7 : 7 ^ (k + 1) = 7 * 7 ^ k := by ring
  have step : ∀ a b : ℕ, b = a + 1 → 1 ≤ a → a ≤ 6 →
      ((S (b * 7 ^ k - 1)).card : ℝ) ≤ (S (a * 7 ^ k - 1)).card +
        (M * (7 : ℝ) ^ (k + 1) +
          2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ max (β - σ) 0 * Real.sqrt ((7 : ℝ) ^ (k + 1))) := by
    intro a b hb ha1 ha6
    subst hb
    have hA : 7 ^ k ≤ a * 7 ^ k := by
      calc 7 ^ k = 1 * 7 ^ k := (one_mul _).symm
        _ ≤ a * 7 ^ k := Nat.mul_le_mul_right _ ha1
    have ha7 : a * 7 ^ k ≤ 6 * 7 ^ k := Nat.mul_le_mul_right _ ha6
    have hj := jump_le S col hF (a * 7 ^ k - 1)
    have e : a * 7 ^ k - 1 + 1 = a * 7 ^ k := by omega
    rw [e] at hj
    have hw := window_count_le_band S col hF hgap k a hk ha1 ha6 hT
    have hc : (((a * 7 ^ k - 1 : ℕ) : ℝ) + 2) ≤ (7 : ℝ) ^ (k + 1) := by
      have h : a * 7 ^ k - 1 + 2 ≤ 7 ^ (k + 1) := by rw [e7]; omega
      exact_mod_cast h
    have hMc := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    linarith
  have s1 := step 1 2 rfl le_rfl (by norm_num)
  have s2 := step 2 3 rfl (by norm_num) (by norm_num)
  have s3 := step 3 4 rfl (by norm_num) (by norm_num)
  have s4 := step 4 5 rfl (by norm_num) (by norm_num)
  have s5 := step 5 6 rfl (by norm_num) (by norm_num)
  have s6 := step 6 7 rfl (by norm_num) le_rfl
  rw [one_mul] at s1
  rw [← e7] at s6
  linarith

/-- The twisted count bound on the band of bounds `[7 ^ k, 7 ^ (k + 1)]` of every level `k`, with
the count at the same exponent, forces `σ ≤ 1 / 2` or `β ≤ 1`: a saving `σ > 1 / 2` uniform in the
level already fails on the bounds between the modulus and seven times the modulus. -/
theorem level_band_sigma_le {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) {M : ℕ}
    (hF : ColumnFamily S col M) {β σ C c₀ : ℝ} {T₀ T₁ : ℕ}
    (hgap : LevelOneBandBound S col β σ C T₁) (hcount : CountLowerBound S c₀ β T₀) (hc₀ : 0 < c₀) :
    σ ≤ 1 / 2 ∨ β ≤ 1 := by
  by_contra hcon
  rw [not_or] at hcon
  have hσ : 1 / 2 < σ := not_le.mp hcon.1
  have hβ : 1 < β := not_le.mp hcon.2
  set γ : ℝ := max (β - σ) 0 with hγ
  set ρ : ℝ := max (β - σ + 1 / 2) 1 with hρ
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hγρ : γ + 1 / 2 ≤ ρ := by
    have : γ ≤ ρ - 1 / 2 :=
      max_le (by linarith [le_max_left (β - σ + 1 / 2) 1]) (by linarith)
    linarith
  have hρβ : ρ < β := max_lt (by linarith) hβ
  set r : ℝ := (7 : ℝ) ^ ρ with hr
  set s : ℝ := (7 : ℝ) ^ β with hs
  have hr7 : 7 ≤ r := by
    calc (7 : ℝ) = 7 ^ (1 : ℝ) := (Real.rpow_one 7).symm
      _ ≤ 7 ^ ρ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ1
  have hrs : r < s := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hρβ
  have hr0 : 0 < r := by linarith
  have hE : ∀ k : ℕ, M * (7 : ℝ) ^ (k + 1) +
      2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ γ * Real.sqrt ((7 : ℝ) ^ (k + 1)) ≤
        (M + 2 * |C|) * r ^ (k + 1) := by
    intro k
    have hB1 : (1 : ℝ) ≤ (7 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have hB0 : (0 : ℝ) < (7 : ℝ) ^ (k + 1) := by positivity
    have hBr : ((7 : ℝ) ^ (k + 1)) ^ ρ = r ^ (k + 1) := pow_rpow_seven (k + 1) ρ
    have h1 : (7 : ℝ) ^ (k + 1) ≤ ((7 : ℝ) ^ (k + 1)) ^ ρ := by
      calc (7 : ℝ) ^ (k + 1) = ((7 : ℝ) ^ (k + 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((7 : ℝ) ^ (k + 1)) ^ ρ := Real.rpow_le_rpow_of_exponent_le hB1 hρ1
    have h2 : ((7 : ℝ) ^ (k + 1)) ^ γ * Real.sqrt ((7 : ℝ) ^ (k + 1)) ≤
        ((7 : ℝ) ^ (k + 1)) ^ ρ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB0]
      exact Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
    have hC0 : 0 ≤ 2 * |C| := by positivity
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc M * (7 : ℝ) ^ (k + 1) +
          2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ γ * Real.sqrt ((7 : ℝ) ^ (k + 1))
        = M * (7 : ℝ) ^ (k + 1) +
            2 * |C| * (((7 : ℝ) ^ (k + 1)) ^ γ * Real.sqrt ((7 : ℝ) ^ (k + 1))) := by ring
      _ ≤ M * ((7 : ℝ) ^ (k + 1)) ^ ρ + 2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ ρ := by
          have := mul_le_mul_of_nonneg_left h2 hC0
          have := mul_le_mul_of_nonneg_left h1 hM0
          linarith
      _ = (M + 2 * |C|) * r ^ (k + 1) := by rw [hBr]; ring
  have hgrow : ∀ k : ℕ, k + 1 ≤ 7 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  set k₀ : ℕ := T₁ + 1 with hk₀
  set K : ℝ := 6 * (M + 2 * |C|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hstep : ∀ k : ℕ, k₀ ≤ k →
      ((S (7 ^ (k + 1) - 1)).card : ℝ) ≤ (S (7 ^ k - 1)).card + K * r ^ (k + 1) := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hT : T₁ ≤ 7 ^ k := by have := hgrow k; omega
    have h := level_step_band S col hF hgap k hk1 hT
    have := hE k
    have h6 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 6)
    calc ((S (7 ^ (k + 1) - 1)).card : ℝ) ≤ (S (7 ^ k - 1)).card +
          6 * (M * (7 : ℝ) ^ (k + 1) +
            2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ γ * Real.sqrt ((7 : ℝ) ^ (k + 1))) := h
      _ ≤ (S (7 ^ k - 1)).card + K * r ^ (k + 1) := by rw [hK]; linarith
  set N₀ : ℝ := ((S (7 ^ k₀ - 1)).card : ℝ) with hN₀
  have hN0 : 0 ≤ N₀ := Nat.cast_nonneg _
  have htel : ∀ n : ℕ, ((S (7 ^ (k₀ + n) - 1)).card : ℝ) ≤ N₀ + 2 * K * r ^ (k₀ + n) := by
    intro n
    induction n with
    | zero =>
      have : 0 ≤ 2 * K * r ^ (k₀ + 0) := by positivity
      simp only [add_zero] at this ⊢
      linarith
    | succ n ih =>
      have h := hstep (k₀ + n) (by omega)
      have hrr : 2 * r ^ (k₀ + n) ≤ r ^ (k₀ + n + 1) := by
        rw [pow_succ]
        have : 0 ≤ r ^ (k₀ + n) := by positivity
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left hrr hK0
      rw [← add_assoc]
      nlinarith
  have hsr : 1 < s / r := by rw [one_lt_div hr0]; exact hrs
  set M : ℝ := 2 ^ β * (N₀ + 2 * K) / c₀ with hM
  obtain ⟨L, hL1, hL2⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hsr).eventually_gt_atTop M).and
    (eventually_ge_atTop (k₀ + T₀)) |>.exists
  have hL : k₀ + (L - k₀) = L := by omega
  have hNL := htel (L - k₀)
  rw [hL] at hNL
  have hgL := hgrow L
  have hc := hcount (7 ^ L - 1) (by omega)
  have h2L : (2 : ℝ) ≤ (7 : ℝ) ^ L := by
    have : 2 ≤ 7 ^ L := by omega
    exact_mod_cast this
  have hcast : ((7 ^ L - 1 : ℕ) : ℝ) = (7 : ℝ) ^ L - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hlow : s ^ L / 2 ^ β ≤ ((7 ^ L - 1 : ℕ) : ℝ) ^ β := by
    rw [hcast]
    calc s ^ L / 2 ^ β = ((7 : ℝ) ^ L) ^ β / 2 ^ β := by rw [pow_rpow_seven]
      _ = ((7 : ℝ) ^ L / 2) ^ β := (Real.div_rpow (by positivity) (by norm_num) _).symm
      _ ≤ ((7 : ℝ) ^ L - 1) ^ β :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hrL : 1 ≤ r ^ L := one_le_pow₀ (by linarith)
  have hrL0 : 0 < r ^ L := by positivity
  have h2β : 0 < (2 : ℝ) ^ β := by positivity
  have hA : c₀ * (s ^ L / 2 ^ β) ≤ N₀ + 2 * K * r ^ L :=
    ((mul_le_mul_of_nonneg_left hlow hc₀.le).trans hc).trans hNL
  have hB : M * r ^ L < s ^ L := by
    have := hL1
    rw [div_pow, lt_div_iff₀ hrL0] at this
    exact this
  have hC : 2 ^ β * (N₀ + 2 * K * r ^ L) ≤ c₀ * (M * r ^ L) := by
    rw [hM]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hrL hN0]
  have hD : c₀ * (M * r ^ L) < c₀ * s ^ L := mul_lt_mul_of_pos_left hB hc₀
  have hE' : c₀ * s ^ L = 2 ^ β * (c₀ * (s ^ L / 2 ^ β)) := by
    field_simp
  nlinarith

end ZarembaSeven
