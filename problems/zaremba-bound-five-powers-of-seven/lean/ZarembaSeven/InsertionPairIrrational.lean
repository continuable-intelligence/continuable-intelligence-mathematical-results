import ZarembaSeven.InsertionPairLetterFifteen
import ZarembaSeven.InsertionPairRootFifteen
import ZarembaSeven.InsertionPairRootForm

set_option autoImplicit false

namespace ZarembaSeven

/-! The two rotation angles of the pair insertions are irrational.

`θ = log ((3 + √2) / (3 - √2)) / log (3 + 2 √2)` (`sevenAngle`) and
`θ' = log ((8 + √15) / 7) / (2 log (4 + √15))` (`fifteenAngle`). If `θ' = p / q` with `q ≥ 1`,
then `((8 + √15) / 7) ^ q = (4 + √15) ^ (2 p)`, and `((8 + √15) / 7) ^ 2 (8 - √15) = 8 + √15` gives
`(8 + √15) ^ q = (4 + √15) ^ (4 p) (8 - √15) ^ q` in `ℝ`, hence in `ℤ√15` by the injective real
embedding (fifteen is not a square), against `eight_add_pow_not_associated`
(`fifteenAngle_irrational`). If `θ = p / q`, then `(3 + √2) ^ q = (3 + 2 √2) ^ p (3 - √2) ^ q`,
in `ℤ√2` a unit times `(3 - √2) ^ q`, against `three_add_pow_not_associated`
(`sevenAngle_irrational`). -/

/-- Fifteen is not the square of an integer. -/
theorem fifteen_ne_mul_self (n : ℤ) : (15 : ℤ) ≠ n * n := by
  intro h
  have h3 : (3 : ℤ) ∣ n * n := ⟨5, by rw [← h]; norm_num⟩
  obtain ⟨k, rfl⟩ := (Int.prime_three.dvd_mul.mp h3).elim id id
  have h9 : (9 : ℤ) ∣ 15 := ⟨k * k, by rw [h]; ring⟩
  omega

/-- Two is not the square of an integer. -/
theorem two_ne_mul_self (n : ℤ) : (2 : ℤ) ≠ n * n := by
  intro h
  have h2 : (2 : ℤ) ∣ n * n := ⟨1, by rw [← h]; norm_num⟩
  obtain ⟨k, rfl⟩ := (Int.prime_two.dvd_mul.mp h2).elim id id
  have h4 : (4 : ℤ) ∣ 2 := ⟨k * k, by rw [h]; ring⟩
  omega

/-- A positive rational is `p / q` with natural `p` and `q ≥ 1`. -/
theorem exists_nat_div_of_pos (r : ℚ) (hr : 0 < r) :
    ∃ p q : ℕ, 1 ≤ q ∧ (r : ℝ) = (p : ℝ) / q := by
  refine ⟨r.num.toNat, r.den, r.den_pos, ?_⟩
  have hn : (0 : ℤ) ≤ r.num := (Rat.num_pos.mpr hr).le
  have h1 : ((r.num.toNat : ℕ) : ℝ) = ((r.num : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  rw [h1, Rat.cast_def]

/-- The angle `θ' = log ((8 + √15) / 7) / (2 log (4 + √15))` is irrational. -/
theorem fifteenAngle_irrational : Irrational fifteenAngle := by
  rintro ⟨r, hr⟩
  have hpos : (0 : ℝ) < r := by rw [hr]; exact fifteenAngle_pos
  obtain ⟨p, q, hq, hpq⟩ := exists_nat_div_of_pos r (by exact_mod_cast hpos)
  have h := hr.symm.trans hpq
  unfold fifteenAngle at h
  set s := Real.sqrt 15 with hsdef
  have hs : s * s = 15 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hρ : 0 < (8 + s) / 7 := by positivity
  have hLε : 0 < Real.log (4 + s) := Real.log_pos (by linarith)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : Real.log ((8 + s) / 7) = (p / q) * (2 * Real.log (4 + s)) :=
    (div_eq_iff (by positivity)).mp h
  have hlog : Real.log (((8 + s) / 7) ^ q) = Real.log ((4 + s) ^ (2 * p)) := by
    rw [Real.log_pow, Real.log_pow, e1]
    push_cast
    field_simp
  have hpow : ((8 + s) / 7) ^ q = (4 + s) ^ (2 * p) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hρ q))
      (Set.mem_Ioi.mpr (pow_pos (by linarith) _)) hlog
  have hsq : ((8 + s) / 7) ^ 2 * (8 - s) = 8 + s := by
    linear_combination (-(8 + s) / 49) * hs
  have e2 : ((8 + s) / 7) ^ (2 * q) = (4 + s) ^ (4 * p) := by
    rw [mul_comm 2 q, pow_mul, hpow, ← pow_mul, show 2 * p * 2 = 4 * p by ring]
  have hreal : (8 + s) ^ q = (4 + s) ^ (4 * p) * (8 - s) ^ q := by
    calc (8 + s) ^ q = (((8 + s) / 7) ^ 2 * (8 - s)) ^ q := by rw [hsq]
      _ = ((8 + s) / 7) ^ (2 * q) * (8 - s) ^ q := by rw [mul_pow, ← pow_mul]
      _ = (4 + s) ^ (4 * p) * (8 - s) ^ q := by rw [e2]
  let φ : ℤ√15 →+* ℝ := Zsqrtd.lift ⟨s, by rw [hs]; norm_num⟩
  have h8p : φ ⟨8, 1⟩ = 8 + s := by
    simp only [φ, Zsqrtd.lift_apply_apply]
    push_cast
    ring
  have h8m : φ ⟨8, -1⟩ = 8 - s := by
    simp only [φ, Zsqrtd.lift_apply_apply]
    push_cast
    ring
  have h4 : φ ⟨4, 1⟩ = 4 + s := by
    simp only [φ, Zsqrtd.lift_apply_apply]
    push_cast
    ring
  have hinj : Function.Injective φ := Zsqrtd.lift_injective _ fifteen_ne_mul_self
  apply eight_add_pow_not_associated q hq ((⟨4, 1⟩ : ℤ√15) ^ (4 * p))
  apply hinj
  simp only [map_pow, map_mul]
  rw [h8p, h8m, h4]
  exact hreal

/-- The angle `θ = log ((3 + √2) / (3 - √2)) / log (3 + 2 √2)` is irrational. -/
theorem sevenAngle_irrational : Irrational sevenAngle := by
  rintro ⟨r, hr⟩
  have hpos : (0 : ℝ) < r := by rw [hr]; linarith [half_lt_sevenAngle]
  obtain ⟨p, q, hq, hpq⟩ := exists_nat_div_of_pos r (by exact_mod_cast hpos)
  have h := hr.symm.trans hpq
  unfold sevenAngle at h
  set s := Real.sqrt 2 with hsdef
  have hs : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hm : 0 < 3 - s := by nlinarith
  have hρ : 0 < (3 + s) / (3 - s) := div_pos (by linarith) hm
  have hLε : 0 < Real.log (3 + 2 * s) := Real.log_pos (by linarith)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : Real.log ((3 + s) / (3 - s)) = (p / q) * Real.log (3 + 2 * s) :=
    (div_eq_iff hLε.ne').mp h
  have hlog : Real.log (((3 + s) / (3 - s)) ^ q) = Real.log ((3 + 2 * s) ^ p) := by
    rw [Real.log_pow, Real.log_pow, e1]
    field_simp
  have hpow : ((3 + s) / (3 - s)) ^ q = (3 + 2 * s) ^ p :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hρ q))
      (Set.mem_Ioi.mpr (pow_pos (by linarith) _)) hlog
  have hreal : (3 + s) ^ q = (3 + 2 * s) ^ p * (3 - s) ^ q := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hm.ne')] at hpow
    exact hpow
  let φ : ℤ√2 →+* ℝ := Zsqrtd.lift ⟨s, by rw [hs]; norm_num⟩
  have h3p : φ ⟨3, 1⟩ = 3 + s := by
    simp only [φ, Zsqrtd.lift_apply_apply]
    push_cast
    ring
  have h3m : φ ⟨3, -1⟩ = 3 - s := by
    simp only [φ, Zsqrtd.lift_apply_apply]
    push_cast
    ring
  have h32 : φ ⟨3, 2⟩ = 3 + 2 * s := by
    simp only [φ, Zsqrtd.lift_apply_apply]
    push_cast
    ring
  have hinj : Function.Injective φ := Zsqrtd.lift_injective _ two_ne_mul_self
  have hunit : IsUnit ((⟨3, 2⟩ : ℤ√2) ^ p) := by
    have h1 : (⟨3, 2⟩ : ℤ√2) * ⟨3, -2⟩ = 1 := by
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
    exact (IsUnit.of_mul_eq_one _ h1).pow p
  apply three_add_pow_not_associated q hq _ hunit
  apply hinj
  simp only [map_pow, map_mul]
  rw [h3p, h3m, h32]
  exact hreal

end ZarembaSeven
