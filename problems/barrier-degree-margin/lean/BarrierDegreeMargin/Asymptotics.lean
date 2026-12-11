import BarrierDegreeMargin.Lower
import BarrierDegreeMargin.Diophantine

set_option autoImplicit false

/-!
# The lower bound in terms of the margin
-/

namespace BarrierDegreeMargin

open Real MvPolynomial

theorem Separates.arc {lam a δ : ℝ} {B : MvPolynomial (Fin 2) ℝ} (ha : 0 < a)
    (h : Separates lam a δ (polyFun B)) :
    (∀ x, a ≤ x → x ≤ 1 → polyFun B (x, x ^ lam) ≤ 0) ∧
      ∀ x, a ≤ x → x ≤ 1 → 0 < polyFun B (x, (1 + δ) * x ^ lam) :=
  ⟨fun _ hx hx1 => h.1 _ (mem_trajectory (ha.trans_le hx) hx1),
    fun _ hx hx1 => h.2 _ ⟨hx, hx1, rfl⟩⟩

theorem expo_sub {lam : ℝ} (m m' : Fin 2 →₀ ℕ) (h : m' 1 ≤ m 1) :
    |expo lam m - expo lam m'| =
      |(((m' 0 : ℤ) - m 0 : ℤ) : ℝ) - lam * ((m 1 - m' 1 : ℕ) : ℝ)| := by
  rw [abs_sub_comm, expo, expo, Nat.cast_sub h]
  congr 1
  push_cast
  ring

/-- The exponents of the monomials of degree at most `d` are separated. -/
theorem expo_gap {lam κ : ℝ} {ν : ℕ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hdio : ∀ i : ℤ, ∀ j : ℕ, 1 ≤ j → κ / (j : ℝ) ^ ν ≤ |i - lam * j|)
    {B : MvPolynomial (Fin 2) ℝ} (m : Fin 2 →₀ ℕ) (hm : m ∈ B.support) (m' : Fin 2 →₀ ℕ)
    (hm' : m' ∈ B.support) (hne : m ≠ m') :
    κ / (B.totalDegree + 1 : ℝ) ^ ν ≤ |expo lam m - expo lam m'| := by
  wlog h : m' 1 ≤ m 1 generalizing m m'
  · rw [abs_sub_comm]
    exact this m' hm' m hm hne.symm (le_of_not_ge h)
  have hd := add_le_totalDegree hm
  have hN : (1 : ℝ) ≤ B.totalDegree + 1 := by
    have : (0 : ℝ) ≤ B.totalDegree := Nat.cast_nonneg _
    linarith
  rw [expo_sub m m' h]
  rcases Nat.eq_zero_or_pos (m 1 - m' 1) with h0 | h0
  · rw [h0, Nat.cast_zero, mul_zero, sub_zero]
    have hi : (m' 0 : ℤ) - m 0 ≠ 0 := by
      intro hz
      apply hne
      ext i
      fin_cases i
      · change m 0 = m' 0
        omega
      · change m 1 = m' 1
        omega
    have : (1 : ℝ) ≤ |(((m' 0 : ℤ) - m 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    refine le_trans ?_ this
    exact (div_le_one₀ (by positivity)).2 (hκ1.trans (one_le_pow₀ hN))
  · refine le_trans ?_ (hdio _ _ h0)
    have hj0 : (0 : ℝ) < ((m 1 - m' 1 : ℕ) : ℝ) := by exact_mod_cast h0
    have hj : ((m 1 - m' 1 : ℕ) : ℝ) ≤ B.totalDegree + 1 := by
      exact_mod_cast (by omega : m 1 - m' 1 ≤ B.totalDegree + 1)
    gcongr

/-- A separating polynomial of degree `d` exists only at margins with
`log (1/δ) ≤ C (d + 1)² log (d + 2)`. -/
theorem log_margin_le {lam a κ : ℝ} {ν : ℕ} (hl : 0 < lam) (ha : 0 < a)
    (ha1 : a < 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hdio : ∀ i : ℤ, ∀ j : ℕ, 1 ≤ j → κ / (j : ℝ) ^ ν ≤ |i - lam * j|) :
    ∃ Cl : ℝ, 0 < Cl ∧ ∀ δ : ℝ, 0 < δ → ∀ B : MvPolynomial (Fin 2) ℝ,
      Separates lam a δ (polyFun B) →
        1 ≤ B.totalDegree ∧
        log (1 / δ) ≤ Cl * (B.totalDegree + 1 : ℝ) ^ 2 * log (B.totalDegree + 2) := by
  set A := log (1 / a) with hA
  have hApos : 0 < A := log_pos (by rw [lt_div_iff₀ ha]; linarith)
  set α := exp (-((1 + lam) * A)) with hα
  have hα0 : 0 < α := exp_pos _
  set E := max 1 (2 / (A * α * κ)) with hE
  have hE1 : 1 ≤ E := le_max_left _ _
  have hlogE : 0 ≤ log E := log_nonneg hE1
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨6 + ν + log E / log 2, by positivity, fun δ hδ B hB => ?_⟩
  set d := B.totalDegree with hd
  set N : ℝ := d + 1 with hN
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  obtain ⟨h1, h2⟩ := hB.arc ha
  have hT : ∀ m ∈ B.support, expo lam m ≤ (1 + lam) * d := by
    intro m hm
    have h := add_le_totalDegree hm
    have e0 : (m 0 : ℝ) ≤ d := by exact_mod_cast (by omega : m 0 ≤ d)
    have e1 : (m 1 : ℝ) ≤ d := by exact_mod_cast (by omega : m 1 ≤ d)
    unfold expo
    nlinarith
  have key := one_le_of_separation hl.le ha ha1 hδ B h1 h2 (D := (d + 1) ^ 2) (by positivity)
    (card_support_le B) hT (η := κ / N ^ ν) (by positivity)
    (fun m hm m' hm' hne => expo_gap hκ hκ1 hdio m hm m' hm' hne)
  rw [← hd, ← hA] at key
  have hDN : (((d + 1) ^ 2 : ℕ) : ℝ) = N ^ 2 := by push_cast; rw [hN]
  rw [hDN] at key
  set G := max 1 (2 / (A / N ^ 2 * exp (-(A / N ^ 2 * ((1 + lam) * d))) * (κ / N ^ ν))) with hG
  have hG1 : 1 ≤ G := le_max_left _ _
  have hGle : G ≤ E * N ^ (ν + 2) := by
    have hexp : α ≤ exp (-(A / N ^ 2 * ((1 + lam) * d))) := by
      apply exp_le_exp.2
      have : A / N ^ 2 * d ≤ A := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ hApos.le
        rw [hN]; nlinarith
      have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 + lam)
      linarith
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le hE1 (one_le_pow₀ hN1)
    · calc 2 / (A / N ^ 2 * exp (-(A / N ^ 2 * ((1 + lam) * d))) * (κ / N ^ ν))
          ≤ 2 / (A / N ^ 2 * α * (κ / N ^ ν)) := by gcongr
        _ = 2 / (A * α * κ) * N ^ (ν + 2) := by rw [pow_add]; field_simp
        _ ≤ E * N ^ (ν + 2) := by
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  set K := N ^ 2 * G ^ ((d + 1) ^ 2) with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) (one_le_pow₀ hG1)
  have hd1 : 1 ≤ d := by
    by_contra hc
    have : d = 0 := by omega
    rw [this] at key
    norm_num at key
  refine ⟨hd1, ?_⟩
  have h3 := one_le_degree_mul (zero_le_one.trans hK1) key hδ
  have hd1r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have h4 : 1 / δ ≤ 2 * N * K := by
    rw [div_le_iff₀ hδ]
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hδ.le)
    nlinarith
  set l := log (d + 2) with hl'
  have hl2l : log 2 ≤ l := log_le_log (by norm_num) (by linarith)
  have hlpos : 0 < l := hl2.trans_le hl2l
  have hNl : log N ≤ l := log_le_log hN0 (by rw [hN]; linarith)
  have hNn : 0 ≤ log N := log_nonneg hN1
  have hGl : log G ≤ log E + (ν + 2) * log N := by
    refine (log_le_log (by linarith) hGle).trans (le_of_eq ?_)
    rw [log_mul (by positivity) (by positivity), log_pow]
    push_cast; ring
  have hEl : log E ≤ log E / log 2 * l := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hl2l hlogE
  have hlogK : log K = 2 * log N + N ^ 2 * log G := by
    rw [hK, log_mul (by positivity) (by positivity), log_pow, log_pow, hDN]
    norm_num
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
  calc log (1 / δ) ≤ log (2 * N * K) := log_le_log (by positivity) h4
    _ = log 2 + log N + log K := by
        rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hN0.ne']
    _ ≤ 4 * l + N ^ 2 * (log E + (ν + 2) * log N) := by
        rw [hlogK]
        have := mul_le_mul_of_nonneg_left hGl (zero_le_one.trans hN2)
        linarith
    _ ≤ 4 * l * N ^ 2 + N ^ 2 * (log E / log 2 * l + (ν + 2) * l) := by
        have q1 : 4 * l ≤ 4 * l * N ^ 2 := le_mul_of_one_le_right (by linarith) hN2
        have q2 : (ν + 2 : ℝ) * log N ≤ (ν + 2) * l :=
          mul_le_mul_of_nonneg_left hNl (by positivity)
        have q3 := mul_le_mul_of_nonneg_left (add_le_add hEl q2) (zero_le_one.trans hN2)
        linarith
    _ = (6 + ν + log E / log 2) * N ^ 2 * l := by ring

/-- Form with the degree on one side. -/
theorem sqrt_le_of_log_le {Cl L : ℝ} {d : ℕ} (hC : 0 < Cl) (hL : log 3 ≤ L) (hd : 1 ≤ d)
    (h : L ≤ Cl * (d + 1 : ℝ) ^ 2 * log (d + 2)) :
    min (1 / √(4 * Cl)) (1 / √(3 / log (log 3))) * √(L / log L) ≤ d := by
  have h3 : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]; linarith [exp_one_lt_d9]
  have hLL : 0 < log (log 3) := log_pos h3
  have hL1 : 1 < L := h3.trans_le hL
  have hlogL : log (log 3) ≤ log L := log_le_log (by linarith) hL
  have hlogL0 : 0 < log L := hLL.trans_le hlogL
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 ≤ √(L / log L) := sqrt_nonneg _
  rcases le_or_gt ((d : ℝ) + 2) L with hdL | hdL
  · have h1 : √(L / log L) ≤ √(4 * Cl) * d := by
      rw [← sqrt_sq (by linarith : (0 : ℝ) ≤ d), ← sqrt_mul (by positivity)]
      apply sqrt_le_sqrt
      rw [div_le_iff₀ hlogL0]
      have h2 : log (d + 2) ≤ log L := log_le_log (by linarith) hdL
      have h4 : ((d : ℝ) + 1) ^ 2 ≤ 4 * (d : ℝ) ^ 2 := by nlinarith
      calc L ≤ Cl * (d + 1 : ℝ) ^ 2 * log (d + 2) := h
        _ ≤ Cl * (d + 1 : ℝ) ^ 2 * log L := by gcongr
        _ ≤ Cl * (4 * (d : ℝ) ^ 2) * log L := by gcongr
        _ = _ := by ring
    have hp : 0 < √(4 * Cl) := sqrt_pos.2 (by positivity)
    calc _ ≤ 1 / √(4 * Cl) * √(L / log L) := mul_le_mul_of_nonneg_right (min_le_left _ _) hs
      _ ≤ 1 / √(4 * Cl) * (√(4 * Cl) * d) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = d := by field_simp
  · have h1 : √(L / log L) ≤ √(3 / log (log 3)) * d := by
      rw [← sqrt_sq (by linarith : (0 : ℝ) ≤ d), ← sqrt_mul (by positivity)]
      apply sqrt_le_sqrt
      rw [div_mul_eq_mul_div]
      have h4 : L ≤ 3 * (d : ℝ) ^ 2 := by nlinarith
      exact div_le_div₀ (by positivity) h4 hLL hlogL
    have hp : 0 < √(3 / log (log 3)) := sqrt_pos.2 (by positivity)
    calc _ ≤ 1 / √(3 / log (log 3)) * √(L / log L) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hs
      _ ≤ 1 / √(3 / log (log 3)) * (√(3 / log (log 3)) * d) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = d := by field_simp

end BarrierDegreeMargin
