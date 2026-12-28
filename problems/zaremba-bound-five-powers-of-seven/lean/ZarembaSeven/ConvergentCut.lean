import ZarembaSeven.MixedLeftRow

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Legendre's criterion in the prefix form for continuant matrices and the convergent cuts of a
translate pair whose upper member is a square.

* `prefix_rows`: for `W = W₁ ++ W₂`, `a_W q_{W₁} - a_{W₁} q_W = det W₁ · a_{W₂}` and
  `q_W = q_{W₁} q_{W₂} + b_{W₁} a_{W₂}`.
* `legendre_prefix`: a fraction `p / q` in lowest terms with `2 q |a_W q - p q_W| < q_W` is the
  value of a prefix of `W` (the lattice proof: at the cut `q_{W₁} ≤ q < q_{W₁ ++ [k]}` the
  pair `(q, p)` is the column of `W₁`, `legendre_core`).
* `conv_cut`: an identity `S a_W - n 7 ^ (c - a) = ± K` for a word of `7 ^ c` with
  `2 S |K| 7 ^ (2 a) < g ^ 2 7 ^ c` cuts `W` at the denominator `S 7 ^ a / g`; the tail has the
  numerator `|K| 7 ^ a / g` and the descent row `g 7 ^ (c - a) = S q_{W₂} + |K| b_{W₁}`.
* `left_convergent_cut` (`S = σ_u`, from `mixed_left_row`) and `right_convergent_cut`
  (`S = s σ_v`, from the cut value `K`): the two readings for a translate pair at the level
  `2 c` whose upper member is the square of `W` and whose lower member is a junction of two
  words of the level `a`.
* At the level `18` (`left_convergent_cut_eighteen`, `right_convergent_cut_eighteen`): when
  `2 S |K| 7 ^ (2 a) < 7 ^ 9` the word `W` of `7 ^ 9` is `W₁ ++ k :: W₃` with
  `g q_{W₁} = S 7 ^ a` and `g q_{W₃} = |K| 7 ^ a`; at `a = 4` this holds for `S |K| ≤ 3`.

Decide sites: none. -/

/-- The upper left entry of the matrix of a word with positive letters is at least one. -/
theorem one_le_mat_q (w : List ℕ) (hw : Pos w) : 1 ≤ (mat w).q := by
  rcases w with _ | ⟨y, l⟩
  · simp [mat]
  · obtain ⟨h1, h2, -, -, -⟩ := mat_bounds (y :: l) (List.cons_ne_nil _ _) hw
    linarith

/-- The absolute value of the determinant of the matrix of a word is one. -/
theorem abs_det_mat (w : List ℕ) : |det (mat w)| = 1 := by
  rcases det_mat_unit w with h | h <;> rw [h] <;> norm_num

/-- The prefix rows: for `W = W₁ ++ W₂`, `a_W q_{W₁} - a_{W₁} q_W = det W₁ · a_{W₂}` and
`q_W = q_{W₁} q_{W₂} + b_{W₁} a_{W₂}`. -/
theorem prefix_rows (u v : List ℕ) :
    (mat (u ++ v)).a * (mat u).q - (mat u).a * (mat (u ++ v)).q = det (mat u) * (mat v).a ∧
      (mat (u ++ v)).q = (mat u).q * (mat v).q + (mat u).b * (mat v).a := by
  constructor
  · rw [mat_append]
    simp only [mul, det]
    ring
  · rw [mat_append]
    rfl

/-- The right column of `W₁ ++ [k]` is the left column of `W₁`. -/
theorem mat_snoc_right (u : List ℕ) (k : ℕ) :
    (mat (u ++ [k])).b = (mat u).q ∧ (mat (u ++ [k])).s = (mat u).a := by
  rw [mat_append]
  simp [mat, mul]

/-- A cut of a word at a denominator: for a word with positive letters and `1 ≤ q < q_W`,
`W = W₁ ++ k :: W₂` with `q_{W₁} ≤ q < q_{W₁ ++ [k]}`. -/
theorem prefix_cut_of_lt (w : List ℕ) (hw : Pos w) (q : ℤ) (hq : 1 ≤ q)
    (hqw : q < (mat w).q) :
    ∃ (w₁ : List ℕ) (k : ℕ) (w₂ : List ℕ), w = w₁ ++ k :: w₂ ∧ (mat w₁).q ≤ q ∧
      q < (mat (w₁ ++ [k])).q := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [mat] at hqw
    omega
  | append_singleton l k ih =>
    have hl : Pos l := fun y hy => hw y (List.mem_append_left _ hy)
    by_cases h : q < (mat l).q
    · obtain ⟨w₁, k', w₂, rfl, h1, h2⟩ := ih hl h
      exact ⟨w₁, k', w₂ ++ [k], by simp, h1, h2⟩
    · exact ⟨l, k, [], rfl, by omega, hqw⟩

/-- The signs of a decomposition below a cut: if `q = α q_j + β b_j` with `1 ≤ q < q_j` and
`b_j ≥ 0`, then `β ≠ 0` and `α β ≤ 0`. -/
theorem cut_coefficients_sign (q qj bj α β : ℤ) (hq1 : 1 ≤ q) (hqj : q < qj) (hb0 : 0 ≤ bj)
    (hqe : q = α * qj + β * bj) : β ≠ 0 ∧ α * β ≤ 0 := by
  have hqj0 : 0 < qj := by linarith
  constructor
  · intro hb
    rw [hb, zero_mul, add_zero] at hqe
    rcases le_or_gt α 0 with ha | ha
    · have h1 : α * qj ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hqj0.le
      linarith
    · have h1 : qj ≤ α * qj := le_mul_of_one_le_left hqj0.le (by omega)
      linarith
  · by_contra hc
    have hc' : 0 < α * β := not_le.mp hc
    rcases lt_or_gt_of_ne (show α ≠ 0 by rintro rfl; simp at hc') with ha | ha
    · have hb : β < 0 := by
        rcases lt_or_ge β 0 with hb | hb
        · exact hb
        · have : α * β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le hb
          linarith
      have h1 : α * qj ≤ -qj := by nlinarith
      have h2 : β * bj ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb.le hb0
      linarith
    · have hb : 0 < β := by
        rcases lt_or_ge 0 β with hb | hb
        · exact hb
        · have : α * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hb
          linarith
      have h1 : qj ≤ α * qj := le_mul_of_one_le_left hqj0.le (by omega)
      have h2 : 0 ≤ β * bj := mul_nonneg hb.le hb0
      linarith

/-- The tail bound: for `A₂ ≥ 0`, `Q₂ ≥ 1`, `β ≠ 0` and `α β ≤ 0`, `Q₂ ≤ |α A₂ - β Q₂|`. -/
theorem tail_bound (α β A₂ Q₂ : ℤ) (hA : 0 ≤ A₂) (hQ : 1 ≤ Q₂) (hβ0 : β ≠ 0)
    (hαβ : α * β ≤ 0) : Q₂ ≤ |α * A₂ - β * Q₂| := by
  have hβ2 : 1 ≤ β ^ 2 := by
    rcases lt_or_gt_of_ne hβ0 with hb | hb <;> nlinarith
  have hsq : Q₂ ^ 2 ≤ (α * A₂ - β * Q₂) ^ 2 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr hαβ) (mul_nonneg hA (by linarith : (0 : ℤ) ≤ Q₂)),
      sq_nonneg (α * A₂), mul_le_mul_of_nonneg_right hβ2 (sq_nonneg Q₂)]
  calc Q₂ = |Q₂| := (abs_of_pos (by linarith)).symm
    _ ≤ |α * A₂ - β * Q₂| := sq_le_sq.mp hsq

/-- The integer law of Legendre's criterion at one cut: `P = [[q_j, b_j], [a_j, s_j]]` with
determinant `± 1`, a column `(Q₂, A₂)` with `Q₂ ≥ 1`, `A₂ ≥ 0`, `(Q, A) = P (Q₂, A₂)`, and a
fraction `p / q` in lowest terms with `b_j ≤ q < q_j` and `2 q |A q - p Q| < Q`: then
`(q, p) = (b_j, s_j)`. -/
theorem legendre_core (qj bj aj sj Q₂ A₂ q p : ℤ)
    (hd : qj * sj - aj * bj = 1 ∨ qj * sj - aj * bj = -1) (hb0 : 0 ≤ bj) (hbq : bj ≤ q)
    (hq1 : 1 ≤ q) (hqj : q < qj) (hA : 0 ≤ A₂) (hQ : 1 ≤ Q₂) (hcop : IsCoprime q p)
    (h : 2 * q * |(aj * Q₂ + sj * A₂) * q - p * (qj * Q₂ + bj * A₂)| < qj * Q₂ + bj * A₂) :
    q = bj ∧ p = sj := by
  obtain ⟨d, hdef⟩ : ∃ d : ℤ, qj * sj - aj * bj = d := ⟨_, rfl⟩
  have hd' : d = 1 ∨ d = -1 := by rw [← hdef]; exact hd
  have hdd : d * d = 1 := by rcases hd' with rfl | rfl <;> norm_num
  have hqj0 : 0 < qj := by linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℤ, (aj * Q₂ + sj * A₂) * q - p * (qj * Q₂ + bj * A₂) = E :=
    ⟨_, rfl⟩
  rw [hEdef] at h
  obtain ⟨α, hα⟩ : ∃ α : ℤ, α = d * (sj * q - bj * p) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℤ, β = d * (qj * p - aj * q) := ⟨_, rfl⟩
  have hqe : q = α * qj + β * bj := by
    rw [hα, hβ]
    linear_combination (-q) * hdd + (-(d * q)) * hdef
  have hE : E = d * (α * A₂ - β * Q₂) := by
    rw [hα, hβ, ← hEdef]
    linear_combination (-((aj * Q₂ + sj * A₂) * q - p * (qj * Q₂ + bj * A₂))) * hdd
  obtain ⟨hβ0, hαβ⟩ := cut_coefficients_sign q qj bj α β hq1 hqj hb0 hqe
  have hdabs : |d| = 1 := by rcases hd' with rfl | rfl <;> norm_num
  have hEQ : Q₂ ≤ |E| := by
    rw [hE, abs_mul, hdabs, one_mul]
    exact tail_bound α β A₂ Q₂ hA hQ hβ0 hαβ
  have hF : (aj * Q₂ + sj * A₂) * bj - sj * (qj * Q₂ + bj * A₂) = -d * Q₂ := by
    linear_combination (-Q₂) * hdef
  have hX : (qj * Q₂ + bj * A₂) * (p * bj - sj * q) = -bj * E + q * (-d * Q₂) := by
    linear_combination q * hF + (-bj) * hEdef
  have hQpos : 0 < qj * Q₂ + bj * A₂ := by
    have h1 : 0 < qj * Q₂ := mul_pos hqj0 (by linarith)
    have h2 : 0 ≤ bj * A₂ := mul_nonneg hb0 hA
    linarith
  have hb1 : bj * -E ≤ bj * |E| := mul_le_mul_of_nonneg_left (neg_le_abs E) hb0
  have hb1' : bj * E ≤ bj * |E| := mul_le_mul_of_nonneg_left (le_abs_self E) hb0
  have hb2 : bj * |E| ≤ q * |E| := mul_le_mul_of_nonneg_right hbq (abs_nonneg E)
  have hq2 : q * Q₂ ≤ q * |E| := mul_le_mul_of_nonneg_left hEQ (by linarith)
  have hqQ0 : 0 ≤ q * Q₂ := mul_nonneg (by linarith) (by linarith)
  have hdq : q * (-d * Q₂) ≤ q * Q₂ ∧ -(q * Q₂) ≤ q * (-d * Q₂) := by
    rcases hd' with h | h <;> rw [h] <;> constructor <;> linarith
  have hup : (qj * Q₂ + bj * A₂) * (p * bj - sj * q) < (qj * Q₂ + bj * A₂) * 1 := by
    rw [hX]
    linarith [hdq.1]
  have hlo : (qj * Q₂ + bj * A₂) * (-1) < (qj * Q₂ + bj * A₂) * (p * bj - sj * q) := by
    rw [hX]
    linarith [hdq.2]
  have h1 := lt_of_mul_lt_mul_left hup hQpos.le
  have h2 := lt_of_mul_lt_mul_left hlo hQpos.le
  have hX0 : p * bj - sj * q = 0 := by omega
  obtain ⟨u, v, huv⟩ := hcop
  have hdv1 : q ∣ bj := ⟨u * bj + v * sj, by linear_combination (-bj) * huv + v * hX0⟩
  have hdv2 : bj ∣ q := ⟨-d * aj * q + d * qj * p, by
    linear_combination (-q) * hdd + (-(d * q)) * hdef + (-(d * qj)) * hX0⟩
  have hqb : q = bj := Int.dvd_antisymm (by linarith) hb0 hdv1 hdv2
  refine ⟨hqb, ?_⟩
  have h3 : (p - sj) * q = 0 := by linear_combination hX0 + p * hqb
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith

/-- Legendre's criterion in the prefix form: for a word `W` with positive letters and a fraction
`p / q` in lowest terms, `q ≥ 1`, with `2 q |a_W q - p q_W| < q_W`, there is a prefix `W₁` of `W`
with `(q_{W₁}, a_{W₁}) = (q, p)`. -/
theorem legendre_prefix (w : List ℕ) (hw : Pos w) (q p : ℤ) (hq : 1 ≤ q) (hcop : IsCoprime q p)
    (h : 2 * q * |(mat w).a * q - p * (mat w).q| < (mat w).q) :
    ∃ w₁ w₂ : List ℕ, w = w₁ ++ w₂ ∧ (mat w₁).q = q ∧ (mat w₁).a = p := by
  rcases lt_or_ge q (mat w).q with hlt | hge
  · obtain ⟨w₁, k, w₂, rfl, h1, h2⟩ := prefix_cut_of_lt w hw q hq hlt
    have hw₂ : Pos w₂ := fun y hy => hw y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
    have he : w₁ ++ k :: w₂ = (w₁ ++ [k]) ++ w₂ := by simp
    rw [he, mat_append] at h
    simp only [mul] at h
    obtain ⟨hb, hs⟩ := mat_snoc_right w₁ k
    have hb0 : 0 ≤ (mat (w₁ ++ [k])).b := by
      rw [hb, (mat_den w₁).1]
      positivity
    have hA : 0 ≤ (mat w₂).a := by
      rw [(mat_den w₂).2]
      positivity
    obtain ⟨hq', hp'⟩ := legendre_core (mat (w₁ ++ [k])).q (mat (w₁ ++ [k])).b
      (mat (w₁ ++ [k])).a (mat (w₁ ++ [k])).s (mat w₂).q (mat w₂).a q p
      (det_mat_unit (w₁ ++ [k])) hb0 (by rw [hb]; exact h1) hq h2 hA (one_le_mat_q w₂ hw₂)
      hcop h
    exact ⟨w₁, k :: w₂, rfl, by rw [hq', hb], by rw [hp', hs]⟩
  · have hQ1 := one_le_mat_q w hw
    have hE0 : (mat w).a * q - p * (mat w).q = 0 := by
      have h0 : |(mat w).a * q - p * (mat w).q| < 1 := by
        by_contra hc
        have h1 : (1 : ℤ) ≤ |(mat w).a * q - p * (mat w).q| := not_lt.mp hc
        have h2 : q * 1 ≤ q * |(mat w).a * q - p * (mat w).q| :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        linarith
      have h3 := abs_lt.mp h0
      omega
    obtain ⟨u, v, huv⟩ := a_coprime_q w
    obtain ⟨u', v', huv'⟩ := hcop
    have hd1 : (mat w).q ∣ q := ⟨u * p + v * q, by linear_combination (-q) * huv + u * hE0⟩
    have hd2 : q ∣ (mat w).q := ⟨u' * (mat w).q + v' * (mat w).a, by
      linear_combination (-(mat w).q) * huv' + (-v') * hE0⟩
    have hqQ : (mat w).q = q := Int.dvd_antisymm (by linarith) (by linarith) hd1 hd2
    refine ⟨w, [], by simp, hqQ, ?_⟩
    have h3 : ((mat w).a - p) * q = 0 := by linear_combination hE0 + p * hqQ
    rcases mul_eq_zero.mp h3 with h4 | h4
    · linarith
    · linarith

/-- The convergent cut: let `W` have positive letters and `q_W = 7 ^ c`, `a ≤ c`, and let
`S a_W - n 7 ^ (c - a) = t K` with `t = ± 1` and `S ≥ 1`. For `g ≥ 1`, `g q' = S 7 ^ a`,
`g p' = n` with `q'`, `p'` coprime and `2 S |K| 7 ^ (2 a) < g ^ 2 7 ^ c`: `W = W₁ ++ W₂` with
`(q_{W₁}, a_{W₁}) = (q', p')`, `g a_{W₂} = |K| 7 ^ a` and
`g 7 ^ (c - a) = S q_{W₂} + |K| b_{W₁}`. -/
theorem conv_cut (c a : ℕ) (hac : a ≤ c) (w : List ℕ) (hw : Pos w) (hqw : (mat w).q = 7 ^ c)
    (S n K t g q' p' : ℤ) (hS : 1 ≤ S) (ht : t = 1 ∨ t = -1)
    (hid : S * (mat w).a - n * 7 ^ (c - a) = t * K) (hg : 1 ≤ g) (hgq : g * q' = S * 7 ^ a)
    (hgp : g * p' = n) (hcop : IsCoprime q' p')
    (hlt : 2 * S * |K| * 7 ^ (2 * a) < g ^ 2 * 7 ^ c) :
    ∃ w₁ w₂ : List ℕ, w = w₁ ++ w₂ ∧ (mat w₁).q = q' ∧ (mat w₁).a = p' ∧
      g * (mat w₂).a = |K| * 7 ^ a ∧ g * 7 ^ (c - a) = S * (mat w₂).q + |K| * (mat w₁).b := by
  have hT : (0 : ℤ) < 7 ^ a := by positivity
  have hQ : (7 : ℤ) ^ c = 7 ^ a * 7 ^ (c - a) := by rw [← pow_add, Nat.add_sub_cancel' hac]
  have h2a : (7 : ℤ) ^ (2 * a) = 7 ^ a * 7 ^ a := by rw [two_mul, pow_add]
  have hg0 : (0 : ℤ) < g := by linarith
  have hST : 0 < S * 7 ^ a := mul_pos (by linarith) hT
  have hq1 : 1 ≤ q' := by
    by_contra hc
    have h1 : q' ≤ 0 := by omega
    have h2 : g * q' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg0.le h1
    linarith
  obtain ⟨E, hEd⟩ : ∃ E : ℤ, (mat w).a * q' - p' * (mat w).q = E := ⟨_, rfl⟩
  have hgE : g * E = 7 ^ a * (t * K) := by
    rw [← hEd, hqw]
    linear_combination (mat w).a * hgq - 7 ^ c * hgp + 7 ^ a * hid - n * hQ
  have htabs : |t| = 1 := by rcases ht with rfl | rfl <;> norm_num
  have habsE : g * |E| = 7 ^ a * |K| := by
    have h1 := congrArg (fun y : ℤ => |y|) hgE
    simp only [abs_mul, abs_of_pos hT, abs_of_pos hg0, htabs, one_mul] at h1
    exact h1
  have hL : 2 * q' * |(mat w).a * q' - p' * (mat w).q| < (mat w).q := by
    rw [hEd, hqw]
    have h1 : g ^ 2 * (2 * q' * |E|) = 2 * S * |K| * 7 ^ (2 * a) := by
      rw [h2a]
      linear_combination (2 * g * |E|) * hgq + (2 * S * 7 ^ a) * habsE
    have h2 : g ^ 2 * (2 * q' * |E|) < g ^ 2 * 7 ^ c := by rw [h1]; exact hlt
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  obtain ⟨w₁, w₂, rfl, h1, h2⟩ := legendre_prefix w hw q' p' hq1 hcop hL
  obtain ⟨hr1, hr2⟩ := prefix_rows w₁ w₂
  have hA₂ : 0 ≤ (mat w₂).a := by
    rw [(mat_den w₂).2]
    positivity
  have hEA : E = det (mat w₁) * (mat w₂).a := by
    rw [← hEd, ← hr1, h1, h2]
  have habs2 : |E| = (mat w₂).a := by
    rw [hEA, abs_mul, abs_det_mat, one_mul, abs_of_nonneg hA₂]
  have hgA : g * (mat w₂).a = |K| * 7 ^ a := by
    rw [← habs2]
    linear_combination habsE
  have hrow7 : (7 : ℤ) ^ c = q' * (mat w₂).q + (mat w₁).b * (mat w₂).a := by
    rw [← hqw, hr2, h1]
  refine ⟨w₁, w₂, rfl, h1, h2, hgA, ?_⟩
  have hrow : 7 ^ a * (g * 7 ^ (c - a)) = 7 ^ a * (S * (mat w₂).q + |K| * (mat w₁).b) := by
    linear_combination (-g) * hQ + g * hrow7 + (mat w₂).q * hgq + (mat w₁).b * hgA
  exact mul_left_cancel₀ hT.ne' hrow

/-- The convergent cut with `g = gcd(n, S 7 ^ a)`: under
`2 S |K| 7 ^ (2 a) < g ^ 2 7 ^ c` the word is cut at the reduced fraction `n / (S 7 ^ a)`. -/
theorem conv_cut_gcd (c a : ℕ) (hac : a ≤ c) (w : List ℕ) (hw : Pos w)
    (hqw : (mat w).q = 7 ^ c) (S n K t : ℤ) (hS : 1 ≤ S) (ht : t = 1 ∨ t = -1)
    (hid : S * (mat w).a - n * 7 ^ (c - a) = t * K)
    (hlt : 2 * S * |K| * 7 ^ (2 * a) < (Int.gcd n (S * 7 ^ a) : ℤ) ^ 2 * 7 ^ c) :
    ∃ w₁ w₂ : List ℕ, w = w₁ ++ w₂ ∧
      (Int.gcd n (S * 7 ^ a) : ℤ) * (mat w₁).q = S * 7 ^ a ∧
      (Int.gcd n (S * 7 ^ a) : ℤ) * (mat w₁).a = n ∧
      (Int.gcd n (S * 7 ^ a) : ℤ) * (mat w₂).a = |K| * 7 ^ a ∧
      (Int.gcd n (S * 7 ^ a) : ℤ) * 7 ^ (c - a) = S * (mat w₂).q + |K| * (mat w₁).b := by
  have hT : (0 : ℤ) < 7 ^ a := by positivity
  have hne : S * 7 ^ a ≠ 0 := (mul_pos (by linarith) hT).ne'
  have hg : 0 < Int.gcd n (S * 7 ^ a) := Int.gcd_pos_of_ne_zero_right n hne
  have hdn : (Int.gcd n (S * 7 ^ a) : ℤ) ∣ n := Int.gcd_dvd_left n (S * 7 ^ a)
  have hdS : (Int.gcd n (S * 7 ^ a) : ℤ) ∣ S * 7 ^ a := Int.gcd_dvd_right n (S * 7 ^ a)
  have hg1 : (1 : ℤ) ≤ (Int.gcd n (S * 7 ^ a) : ℤ) := by exact_mod_cast hg
  obtain ⟨w₁, w₂, hsplit, h1, h2, h3, h4⟩ := conv_cut c a hac w hw hqw S n K t
    (Int.gcd n (S * 7 ^ a)) (S * 7 ^ a / Int.gcd n (S * 7 ^ a)) (n / Int.gcd n (S * 7 ^ a))
    hS ht hid hg1 (Int.mul_ediv_cancel' hdS) (Int.mul_ediv_cancel' hdn)
    (Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_ediv_gcd_ediv_gcd hg)).symm hlt
  refine ⟨w₁, w₂, hsplit, ?_, ?_, h3, h4⟩
  · rw [h1]
    exact Int.mul_ediv_cancel' hdS
  · rw [h2]
    exact Int.mul_ediv_cancel' hdn

/-- The left convergent cut at the level `2 c`: for a translate pair whose upper member is the
square of a word `W` of `7 ^ c` with letters from one to five and whose lower member is the
junction of two words of the level `a`, `1 ≤ a ≤ c`, with the cut value
`K = s a_W σ_v + ε 7 ^ c σ_v - s a_V 7 ^ (c - a)` there is an integer `n` with
`σ_u a_W - n 7 ^ (c - a) = det r det U det W K`, and every reduced form `g q' = σ_u 7 ^ a`,
`g p' = n` with `2 σ_u |K| 7 ^ (2 a) < g ^ 2 7 ^ c` is a prefix of `W` with the descent row. -/
theorem left_convergent_cut (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε K : ℤ) (hwL : Letters w) (hu : Letters u)
    (hqp : den p = 7 ^ (2 * c)) (hqr : den r = s * 7 ^ (2 * c))
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c)) (hw : den w = 7 ^ c)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hqu : den u = su * 7 ^ a)
    (hqv : den v = sv * 7 ^ a) (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a)) :
    ∃ n : ℤ,
      su * (mat w).a - n * 7 ^ (c - a) = det (mat r) * det (mat u) * det (mat w) * K ∧
      ∀ g q' p' : ℤ, 1 ≤ g → g * q' = su * 7 ^ a → g * p' = n → IsCoprime q' p' →
        2 * su * |K| * 7 ^ (2 * a) < g ^ 2 * 7 ^ c →
        ∃ w₁ w₂ : List ℕ, w = w₁ ++ w₂ ∧ (mat w₁).q = q' ∧ (mat w₁).a = p' ∧
          g * (mat w₂).a = |K| * 7 ^ a ∧
          g * 7 ^ (c - a) = su * (mat w₂).q + |K| * (mat w₁).b := by
  obtain ⟨-, κ, hκ⟩ := mixed_left_row c a hac p r w u v s su sv z x e ε hqp hqr hb hw hp hqu
    hqv hr
  have hQ : (7 : ℤ) ^ c = 7 ^ a * 7 ^ (c - a) := by rw [← pow_add, Nat.add_sub_cancel' hac]
  have hrr : det (mat r) * det (mat r) = 1 := by
    rcases det_mat_unit r with h | h <;> rw [h] <;> norm_num
  have hid : (su : ℤ) * (mat w).a -
      det (mat r) * (s ^ 2 * (mat u).a - 7 ^ a * κ * su) * 7 ^ (c - a) =
      det (mat r) * det (mat u) * det (mat w) * K := by
    linear_combination (det (mat r)) * hκ + (-((su : ℤ) * (mat w).a)) * hrr +
      (-(det (mat r) * κ * su)) * hQ + (-(det (mat r) * det (mat u) * det (mat w))) * hK
  refine ⟨det (mat r) * (s ^ 2 * (mat u).a - 7 ^ a * κ * su), hid, ?_⟩
  intro g q' p' hg hgq hgp hcop hlt
  obtain ⟨-, hsu1, -, -, -⟩ := level_word_facts a ha u su hu hqu
  have hqw : (mat w).q = 7 ^ c := by rw [(mat_den w).1, hw]; push_cast; rfl
  have ht : det (mat r) * det (mat u) * det (mat w) = 1 ∨
      det (mat r) * det (mat u) * det (mat w) = -1 := by
    rcases det_mat_unit r with h1 | h1 <;> rcases det_mat_unit u with h2 | h2 <;>
      rcases det_mat_unit w with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
  exact conv_cut c a hac w (fun y hy => (hwL y hy).1) hqw su
    (det (mat r) * (s ^ 2 * (mat u).a - 7 ^ a * κ * su)) K
    (det (mat r) * det (mat u) * det (mat w)) g q' p' hsu1 ht hid hg hgq hgp hcop hlt

/-- The right convergent cut at the level `2 c`: the cut value
`K = s a_W σ_v + ε 7 ^ c σ_v - s a_V 7 ^ (c - a)` reads
`s σ_v a_W - (s a_V - ε σ_v 7 ^ a) 7 ^ (c - a) = K`, and every reduced form
`g q' = s σ_v 7 ^ a`, `g p' = s a_V - ε σ_v 7 ^ a` with `2 s σ_v |K| 7 ^ (2 a) < g ^ 2 7 ^ c` is a
prefix of `W` with the descent row. -/
theorem right_convergent_cut (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (w v : List ℕ) (s sv : ℕ)
    (ε K : ℤ) (hwL : Letters w) (hv : Letters v) (hs : 1 ≤ s) (hw : den w = 7 ^ c)
    (hqv : den v = sv * 7 ^ a)
    (hK : K = s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a)) :
    s * sv * (mat w).a - (s * (mat v).a - ε * sv * 7 ^ a) * 7 ^ (c - a) = K ∧
      ∀ g q' p' : ℤ, 1 ≤ g → g * q' = s * sv * 7 ^ a →
        g * p' = s * (mat v).a - ε * sv * 7 ^ a → IsCoprime q' p' →
        2 * (s * sv) * |K| * 7 ^ (2 * a) < g ^ 2 * 7 ^ c →
        ∃ w₁ w₂ : List ℕ, w = w₁ ++ w₂ ∧ (mat w₁).q = q' ∧ (mat w₁).a = p' ∧
          g * (mat w₂).a = |K| * 7 ^ a ∧
          g * 7 ^ (c - a) = s * sv * (mat w₂).q + |K| * (mat w₁).b := by
  have hQ : (7 : ℤ) ^ c = 7 ^ a * 7 ^ (c - a) := by rw [← pow_add, Nat.add_sub_cancel' hac]
  have hid : (s : ℤ) * sv * (mat w).a - (s * (mat v).a - ε * sv * 7 ^ a) * 7 ^ (c - a) = K := by
    linear_combination (-(ε * sv)) * hQ - hK
  refine ⟨hid, ?_⟩
  intro g q' p' hg hgq hgp hcop hlt
  obtain ⟨-, hsv1, -, -, -⟩ := level_word_facts a ha v sv hv hqv
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hS : (1 : ℤ) ≤ s * sv := by nlinarith
  have hqw : (mat w).q = 7 ^ c := by rw [(mat_den w).1, hw]; push_cast; rfl
  exact conv_cut c a hac w (fun y hy => (hwL y hy).1) hqw (s * sv)
    (s * (mat v).a - ε * sv * 7 ^ a) K 1 g q' p' hS (Or.inl rfl) (by linear_combination hid)
    hg hgq hgp hcop hlt

/-- At the level `18` the cut value of a translate pair whose upper member is the square of a
word of `7 ^ 9` and whose lower member is a junction of two words of the level `a` is not zero. -/
theorem cut_value_ne_zero_eighteen (a : ℕ) (ha : 1 ≤ a) (h9 : a ≤ 9) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε K : ℤ) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18) (hw : den w = 7 ^ 9)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - a)) : K ≠ 0 := by
  have hqp' : den p = 7 ^ (2 * 9) := by simpa using hqp
  have hqr' : den r = s * 7 ^ (2 * 9) := by simpa using hqr
  have hb' : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * 9) := by simpa using hb
  obtain ⟨hcut, -⟩ := mixed_left_row 9 a h9 p r w u v s su sv z x e ε hqp' hqr' hb' hw hp hqu
    hqv hr
  obtain ⟨-, -, hne, -⟩ := mixed_square_cut_eighteen a ha h9 p r w u v s su sv z x e ε hqp hqr
    hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr
  intro h0
  apply hne
  linear_combination hcut + (7 ^ 9 : ℤ) * (hK.symm.trans h0)

/-- At the level `18`, the left cut: when `2 σ_u |K| 7 ^ (2 a) < 7 ^ 9`, `1 ≤ a ≤ 9`, the word
`W` of `7 ^ 9` is `W₁ ++ k :: W₃` with `g q_{W₁} = σ_u 7 ^ a`, `g q_{W₃} = |K| 7 ^ a` and the
descent row `g 7 ^ (9 - a) = σ_u q_{k :: W₃} + |K| b_{W₁}` for some `g ≥ 1`; `K ≠ 0`. -/
theorem left_convergent_cut_eighteen (a : ℕ) (ha : 1 ≤ a) (h9 : a ≤ 9) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε K : ℤ) (hwL : Letters w) (hqp : den p = 7 ^ 18)
    (hqr : den r = s * 7 ^ 18) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18) (hw : den w = 7 ^ 9)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - a))
    (hcond : 2 * su * |K| * 7 ^ (2 * a) < 7 ^ 9) :
    K ≠ 0 ∧ ∃ (g : ℤ) (w₁ : List ℕ) (k : ℕ) (w₃ : List ℕ), 1 ≤ g ∧ w = w₁ ++ k :: w₃ ∧
      g * (mat w₁).q = su * 7 ^ a ∧ g * (mat w₃).q = |K| * 7 ^ a ∧
      g * 7 ^ (9 - a) = su * (mat (k :: w₃)).q + |K| * (mat w₁).b := by
  have hK0 := cut_value_ne_zero_eighteen a ha h9 p r w u v s su sv z x e ε K hqp hqr hs2 hs4 hε
    hb hw hp hu hv hqu hqv hx he hr hK
  have hqp' : den p = 7 ^ (2 * 9) := by simpa using hqp
  have hqr' : den r = s * 7 ^ (2 * 9) := by simpa using hqr
  have hb' : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * 9) := by simpa using hb
  obtain ⟨n, hid, -⟩ := left_convergent_cut 9 a ha h9 p r w u v s su sv z x e ε K hwL hu hqp'
    hqr' hb' hw hp hqu hqv hr hK
  obtain ⟨-, hsu1, -, -, -⟩ := level_word_facts a ha u su hu hqu
  have hqw : (mat w).q = 7 ^ 9 := by
    have h := (mat_den w).1
    rw [hw] at h
    exact_mod_cast h
  have ht : det (mat r) * det (mat u) * det (mat w) = 1 ∨
      det (mat r) * det (mat u) * det (mat w) = -1 := by
    rcases det_mat_unit r with h1 | h1 <;> rcases det_mat_unit u with h2 | h2 <;>
      rcases det_mat_unit w with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
  have hne : (su : ℤ) * 7 ^ a ≠ 0 := (mul_pos (by linarith) (by positivity)).ne'
  have hg1 : (1 : ℤ) ≤ (Int.gcd n (su * 7 ^ a) : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_right n hne
  have hlt : 2 * su * |K| * 7 ^ (2 * a) < (Int.gcd n (su * 7 ^ a) : ℤ) ^ 2 * 7 ^ 9 := by
    have h1 : (1 : ℤ) * 7 ^ 9 ≤ (Int.gcd n (su * 7 ^ a) : ℤ) ^ 2 * 7 ^ 9 :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ hg1) (by positivity)
    linarith
  obtain ⟨w₁, w₂, rfl, h1, -, h3, h4⟩ := conv_cut_gcd 9 a h9 w (fun y hy => (hwL y hy).1) hqw
    su n K _ hsu1 ht hid hlt
  refine ⟨hK0, (Int.gcd n (su * 7 ^ a) : ℤ), w₁, ?_⟩
  rcases w₂ with _ | ⟨k, w₃⟩
  · exfalso
    have h5 : (mat ([] : List ℕ)).a = 0 := rfl
    rw [h5, mul_zero] at h3
    have h6 : |K| * 7 ^ a ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hK0) (by positivity)
    exact h6 h3.symm
  · exact ⟨k, w₃, hg1, rfl, h1, h3, h4⟩

/-- At the level `18`, the right cut: when `2 s σ_v |K| 7 ^ (2 a) < 7 ^ 9`, `1 ≤ a ≤ 9`, the
word `W` of `7 ^ 9` is `W₁ ++ k :: W₃` with `g q_{W₁} = s σ_v 7 ^ a`, `g q_{W₃} = |K| 7 ^ a` and the
descent row `g 7 ^ (9 - a) = s σ_v q_{k :: W₃} + |K| b_{W₁}` for some `g ≥ 1`; `K ≠ 0`. -/
theorem right_convergent_cut_eighteen (a : ℕ) (ha : 1 ≤ a) (h9 : a ≤ 9) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε K : ℤ) (hwL : Letters w) (hqp : den p = 7 ^ 18)
    (hqr : den r = s * 7 ^ 18) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18) (hw : den w = 7 ^ 9)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - a))
    (hcond : 2 * (s * sv) * |K| * 7 ^ (2 * a) < 7 ^ 9) :
    K ≠ 0 ∧ ∃ (g : ℤ) (w₁ : List ℕ) (k : ℕ) (w₃ : List ℕ), 1 ≤ g ∧ w = w₁ ++ k :: w₃ ∧
      g * (mat w₁).q = s * sv * 7 ^ a ∧ g * (mat w₃).q = |K| * 7 ^ a ∧
      g * 7 ^ (9 - a) = s * sv * (mat (k :: w₃)).q + |K| * (mat w₁).b := by
  have hK0 := cut_value_ne_zero_eighteen a ha h9 p r w u v s su sv z x e ε K hqp hqr hs2 hs4 hε
    hb hw hp hu hv hqu hqv hx he hr hK
  obtain ⟨hid, -⟩ := right_convergent_cut 9 a ha h9 w v s sv ε K hwL hv (by omega) hw hqv hK
  obtain ⟨-, hsv1, -, -, -⟩ := level_word_facts a ha v sv hv hqv
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hS : (1 : ℤ) ≤ s * sv := by nlinarith
  have hqw : (mat w).q = 7 ^ 9 := by
    have h := (mat_den w).1
    rw [hw] at h
    exact_mod_cast h
  have hne : (s : ℤ) * sv * 7 ^ a ≠ 0 := (mul_pos (by linarith) (by positivity)).ne'
  have hg1 : (1 : ℤ) ≤ (Int.gcd (s * (mat v).a - ε * sv * 7 ^ a) (s * sv * 7 ^ a) : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hne
  have hlt : 2 * (s * sv) * |K| * 7 ^ (2 * a) <
      (Int.gcd (s * (mat v).a - ε * sv * 7 ^ a) (s * sv * 7 ^ a) : ℤ) ^ 2 * 7 ^ 9 := by
    have h1 : (1 : ℤ) * 7 ^ 9 ≤
        (Int.gcd (s * (mat v).a - ε * sv * 7 ^ a) (s * sv * 7 ^ a) : ℤ) ^ 2 * 7 ^ 9 :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ hg1) (by positivity)
    linarith
  obtain ⟨w₁, w₂, rfl, h1, -, h3, h4⟩ := conv_cut_gcd 9 a h9 w (fun y hy => (hwL y hy).1) hqw
    (s * sv) (s * (mat v).a - ε * sv * 7 ^ a) K 1 hS (Or.inl rfl) (by linear_combination hid)
    hlt
  refine ⟨hK0, (Int.gcd (s * (mat v).a - ε * sv * 7 ^ a) (s * sv * 7 ^ a) : ℤ), w₁, ?_⟩
  rcases w₂ with _ | ⟨k, w₃⟩
  · exfalso
    have h5 : (mat ([] : List ℕ)).a = 0 := rfl
    rw [h5, mul_zero] at h3
    have h6 : |K| * 7 ^ a ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hK0) (by positivity)
    exact h6 h3.symm
  · exact ⟨k, w₃, hg1, rfl, h1, h3, h4⟩

/-- At the level `18` and `a = 4` the left cut holds whenever `σ_u |K| ≤ 3`. -/
theorem left_convergent_cut_eighteen_four (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε K : ℤ)
    (hwL : Letters w) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18) (hs2 : 2 ≤ s)
    (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1) (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18)
    (hw : den w = 7 ^ 9) (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u)
    (hv : Letters v) (hqu : den u = su * 7 ^ 4) (hqv : den v = sv * 7 ^ 4) (hx : 1 ≤ x)
    (he : e = 1 ∨ e = -1) (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - 4))
    (hsmall : su * |K| ≤ 3) :
    K ≠ 0 ∧ ∃ (g : ℤ) (w₁ : List ℕ) (k : ℕ) (w₃ : List ℕ), 1 ≤ g ∧ w = w₁ ++ k :: w₃ ∧
      g * (mat w₁).q = su * 7 ^ 4 ∧ g * (mat w₃).q = |K| * 7 ^ 4 ∧
      g * 7 ^ (9 - 4) = su * (mat (k :: w₃)).q + |K| * (mat w₁).b := by
  have hcond : 2 * (su : ℤ) * |K| * 7 ^ (2 * 4) < 7 ^ 9 := by
    have h1 : 2 * (su : ℤ) * |K| * 7 ^ (2 * 4) = 2 * 7 ^ 8 * (su * |K|) := by ring
    rw [h1]
    norm_num
    linarith
  exact left_convergent_cut_eighteen 4 (by norm_num) (by norm_num) p r w u v s su sv z x e ε K
    hwL hqp hqr hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr hK hcond

/-- At the level `18` and `a = 4` the right cut holds whenever `s σ_v |K| ≤ 3`. -/
theorem right_convergent_cut_eighteen_four (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε K : ℤ)
    (hwL : Letters w) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18) (hs2 : 2 ≤ s)
    (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1) (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18)
    (hw : den w = 7 ^ 9) (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u)
    (hv : Letters v) (hqu : den u = su * 7 ^ 4) (hqv : den v = sv * 7 ^ 4) (hx : 1 ≤ x)
    (he : e = 1 ∨ e = -1) (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - 4))
    (hsmall : s * sv * |K| ≤ 3) :
    K ≠ 0 ∧ ∃ (g : ℤ) (w₁ : List ℕ) (k : ℕ) (w₃ : List ℕ), 1 ≤ g ∧ w = w₁ ++ k :: w₃ ∧
      g * (mat w₁).q = s * sv * 7 ^ 4 ∧ g * (mat w₃).q = |K| * 7 ^ 4 ∧
      g * 7 ^ (9 - 4) = s * sv * (mat (k :: w₃)).q + |K| * (mat w₁).b := by
  have hcond : 2 * ((s : ℤ) * sv) * |K| * 7 ^ (2 * 4) < 7 ^ 9 := by
    have h1 : 2 * ((s : ℤ) * sv) * |K| * 7 ^ (2 * 4) = 2 * 7 ^ 8 * (s * sv * |K|) := by ring
    rw [h1]
    norm_num
    linarith
  exact right_convergent_cut_eighteen 4 (by norm_num) (by norm_num) p r w u v s su sv z x e ε K
    hwL hqp hqr hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr hK hcond

end ZarembaSeven
