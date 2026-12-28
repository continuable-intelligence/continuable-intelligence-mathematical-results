import ZarembaSeven.DescentWindow

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The near cut: Legendre's criterion in the prefix form without the factor two.

* `near_core`: for `P = [[q_j, b_j], [a_j, s_j]]` with determinant `± 1`, a column `(Q₂, A₂)`
  with `Q₂, A₂ ≥ 0`, `(Q, A) = P (Q₂, A₂)` and `b_j ≤ q < q_j`, every pair `(q, p)` is
  `α (q_j, a_j) + β (b_j, s_j)` with `β ≠ 0`, `α β ≤ 0`, `|α| ≤ |β|` and
  `|A q - p Q| = |β| Q₂ + |α| A₂`; at `2 q |A q - p Q| < Q` this gives `legendre_core`.
* `near_prefix`: for a word `W` with letters from one to five and `1 ≤ q < q_W` the cut
  `W = W₁ ++ k :: W₂` at `q` carries `(q, p) = α col (W₁ ++ [k]) + β col W₁` with
  `|β| q_W ≤ 7 q |a_W q - p q_W|`.
* `near_cut`: an identity `S a_W - n 7 ^ (c - a) = ± K` for a word of `7 ^ c` with `g q' = S 7 ^ a`,
  `g p' = n` and `q' < 7 ^ c` gives `g (|β| q_{W₂} + |α| a_{W₂}) = |K| 7 ^ a` and
  `|β| g ^ 2 7 ^ c ≤ 7 S |K| 7 ^ (2 a)`; at `c = 9`, `a = 4`: `|β| g ^ 2 ≤ S |K|`
  (`near_cut_nine_four`).
* `left_near_cut` (`S = σ_u`) and `right_near_cut` (`S = s σ_v`): the two readings for a translate
  pair at the level `2 c` whose upper member is the square of `W` and whose lower member is a
  junction of two words of the level `a`.

Decide sites: none. -/

/-- The coefficients of a pair below a cut: if `q = α q_j + β b_j` with `1 ≤ q < q_j` and
`0 ≤ b_j ≤ q`, then `β ≠ 0`, `α β ≤ 0` and `|α| ≤ |β|`. -/
theorem near_coefficients (q qj bj α β : ℤ) (hq1 : 1 ≤ q) (hqj : q < qj) (hb0 : 0 ≤ bj)
    (hbq : bj ≤ q) (hqe : q = α * qj + β * bj) : β ≠ 0 ∧ α * β ≤ 0 ∧ |α| ≤ |β| := by
  obtain ⟨hβ0, hαβ⟩ := cut_coefficients_sign q qj bj α β hq1 hqj hb0 hqe
  refine ⟨hβ0, hαβ, ?_⟩
  rcases lt_or_gt_of_ne hβ0 with hb | hb
  · have ha : 0 ≤ α := by
      by_contra hc
      have h0 : 0 < α * β := mul_pos_of_neg_of_neg (not_le.mp hc) hb
      linarith
    rw [abs_of_nonneg ha, abs_of_neg hb]
    by_contra hc
    have h1 : -β + 1 ≤ α := by linarith [not_le.mp hc]
    have h2 : (-β + 1) * qj ≤ α * qj := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : -β * bj ≤ -β * qj := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · have ha : α ≤ 0 := by
      by_contra hc
      have h0 : 0 < α * β := mul_pos (not_le.mp hc) hb
      linarith
    rw [abs_of_nonpos ha, abs_of_pos hb]
    by_contra hc
    have h1 : β + 1 ≤ -α := by linarith [not_le.mp hc]
    have h2 : (β + 1) * qj ≤ -α * qj := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : β * bj ≤ β * qj := mul_le_mul_of_nonneg_left (by linarith) hb.le
    linarith

/-- The integer law of the near cut: `P = [[q_j, b_j], [a_j, s_j]]` with determinant `± 1`, a
column `(Q₂, A₂)` with `Q₂, A₂ ≥ 0` and `b_j ≤ q < q_j`, `q ≥ 1`: `(q, p) = α (q_j, a_j) +
β (b_j, s_j)` with `β ≠ 0`, `α β ≤ 0`, `|α| ≤ |β|` and
`|(a_j Q₂ + s_j A₂) q - p (q_j Q₂ + b_j A₂)| = |β| Q₂ + |α| A₂`. -/
theorem near_core (qj bj aj sj Q₂ A₂ q p : ℤ)
    (hd : qj * sj - aj * bj = 1 ∨ qj * sj - aj * bj = -1) (hb0 : 0 ≤ bj) (hbq : bj ≤ q)
    (hq1 : 1 ≤ q) (hqj : q < qj) (hA : 0 ≤ A₂) (hQ : 0 ≤ Q₂) :
    ∃ α β : ℤ, q = α * qj + β * bj ∧ p = α * aj + β * sj ∧ β ≠ 0 ∧ α * β ≤ 0 ∧ |α| ≤ |β| ∧
      |(aj * Q₂ + sj * A₂) * q - p * (qj * Q₂ + bj * A₂)| = |β| * Q₂ + |α| * A₂ := by
  obtain ⟨d, hdef⟩ : ∃ d : ℤ, qj * sj - aj * bj = d := ⟨_, rfl⟩
  have hd' : d = 1 ∨ d = -1 := by rw [← hdef]; exact hd
  have hdd : d * d = 1 := by rcases hd' with rfl | rfl <;> norm_num
  obtain ⟨α, hα⟩ : ∃ α : ℤ, α = d * (sj * q - bj * p) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℤ, β = d * (qj * p - aj * q) := ⟨_, rfl⟩
  have hqe : q = α * qj + β * bj := by
    rw [hα, hβ]
    linear_combination (-q) * hdd + (-(d * q)) * hdef
  have hpe : p = α * aj + β * sj := by
    rw [hα, hβ]
    linear_combination (-p) * hdd + (-(d * p)) * hdef
  have hE : (aj * Q₂ + sj * A₂) * q - p * (qj * Q₂ + bj * A₂) = d * (α * A₂ - β * Q₂) := by
    rw [hα, hβ]
    linear_combination (-((aj * Q₂ + sj * A₂) * q - p * (qj * Q₂ + bj * A₂))) * hdd
  obtain ⟨hβ0, hαβ, hab⟩ := near_coefficients q qj bj α β hq1 hqj hb0 hbq hqe
  have hdabs : |d| = 1 := by rcases hd' with rfl | rfl <;> norm_num
  have habs : |α * A₂ - β * Q₂| = |β| * Q₂ + |α| * A₂ := by
    rcases lt_or_gt_of_ne hβ0 with hb | hb
    · have ha : 0 ≤ α := by
        by_contra hc
        have h0 : 0 < α * β := mul_pos_of_neg_of_neg (not_le.mp hc) hb
        linarith
      have h1 : 0 ≤ α * A₂ := mul_nonneg ha hA
      have h2 : β * Q₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb.le hQ
      rw [abs_of_nonneg (by linarith), abs_of_nonneg ha, abs_of_neg hb]
      ring
    · have ha : α ≤ 0 := by
        by_contra hc
        have h0 : 0 < α * β := mul_pos (not_le.mp hc) hb
        linarith
      have h1 : α * A₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hA
      have h2 : 0 ≤ β * Q₂ := mul_nonneg hb.le hQ
      rw [abs_of_nonpos (by linarith), abs_of_nonpos ha, abs_of_pos hb]
      ring
  refine ⟨α, β, hqe, hpe, hβ0, hαβ, hab, ?_⟩
  rw [hE, abs_mul, hdabs, one_mul, habs]

/-- The near cut in the prefix form: for a word `W` with letters from one to five and
`1 ≤ q < q_W`, `W = W₁ ++ k :: W₂` with `(q, p) = α col (W₁ ++ [k]) + β col W₁`, `β ≠ 0`,
`α β ≤ 0`, `|α| ≤ |β|`, `|a_W q - p q_W| = |β| q_{W₂} + |α| a_{W₂}` and
`|β| q_W ≤ 7 q |a_W q - p q_W|`. -/
theorem near_prefix (w : List ℕ) (hw : Letters w) (q p : ℤ) (hq : 1 ≤ q)
    (hqw : q < (mat w).q) :
    ∃ (w₁ : List ℕ) (k : ℕ) (w₂ : List ℕ) (α β : ℤ), w = w₁ ++ k :: w₂ ∧
      q = α * (mat (w₁ ++ [k])).q + β * (mat w₁).q ∧
      p = α * (mat (w₁ ++ [k])).a + β * (mat w₁).a ∧ β ≠ 0 ∧ α * β ≤ 0 ∧ |α| ≤ |β| ∧
      |(mat w).a * q - p * (mat w).q| = |β| * (mat w₂).q + |α| * (mat w₂).a ∧
      |β| * (mat w).q ≤ 7 * q * |(mat w).a * q - p * (mat w).q| := by
  have hwp : Pos w := fun y hy => (hw y hy).1
  obtain ⟨w₁, k, w₂, rfl, h1, h2⟩ := prefix_cut_of_lt w hwp q hq hqw
  have hw₁ : Pos w₁ := fun y hy => hwp y (List.mem_append_left _ hy)
  have hw₂ : Pos w₂ := fun y hy => hwp y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  have hk5 : (k : ℤ) ≤ 5 := by exact_mod_cast (hw k (by simp)).2
  have he : w₁ ++ k :: w₂ = (w₁ ++ [k]) ++ w₂ := by simp
  have hq' : (mat (w₁ ++ k :: w₂)).q =
      (mat (w₁ ++ [k])).q * (mat w₂).q + (mat (w₁ ++ [k])).b * (mat w₂).a := by
    rw [he, mat_append]
    rfl
  have ha' : (mat (w₁ ++ k :: w₂)).a =
      (mat (w₁ ++ [k])).a * (mat w₂).q + (mat (w₁ ++ [k])).s * (mat w₂).a := by
    rw [he, mat_append]
    rfl
  obtain ⟨hb, hs⟩ := mat_snoc_right w₁ k
  have hqj : (mat (w₁ ++ [k])).q = k * (mat w₁).q + (mat w₁).b := by simp only [mat_snoc]
  obtain ⟨-, b10, b1q, -, -⟩ := pos_word_facts w₁ hw₁
  obtain ⟨Q1, -, -, A0, AQ⟩ := pos_word_facts w₂ hw₂
  have hB0 : 0 ≤ (mat w₁).q := by linarith
  obtain ⟨α, β, hqe, hpe, hβ0, hαβ, hab, hE⟩ := near_core (mat (w₁ ++ [k])).q
    (mat (w₁ ++ [k])).b (mat (w₁ ++ [k])).a (mat (w₁ ++ [k])).s (mat w₂).q (mat w₂).a q p
    (det_mat_unit (w₁ ++ [k])) (by rw [hb]; exact hB0) (by rw [hb]; exact h1) hq h2 A0
    (by linarith)
  rw [hb] at hqe
  rw [hs] at hpe
  have hEq : |(mat (w₁ ++ k :: w₂)).a * q - p * (mat (w₁ ++ k :: w₂)).q| =
      |β| * (mat w₂).q + |α| * (mat w₂).a := by
    rw [hq', ha']
    exact hE
  refine ⟨w₁, k, w₂, α, β, rfl, hqe, hpe, hβ0, hαβ, hab, hEq, ?_⟩
  rw [hEq, hq', hb, hqj]
  have h3 : (k : ℤ) * (mat w₁).q ≤ 5 * (mat w₁).q := mul_le_mul_of_nonneg_right hk5 hB0
  have h4 : ((k : ℤ) * (mat w₁).q + (mat w₁).b) * (mat w₂).q ≤ (6 * (mat w₁).q) * (mat w₂).q :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h5 : (mat w₁).q * (mat w₂).a ≤ (mat w₁).q * (mat w₂).q :=
    mul_le_mul_of_nonneg_left AQ hB0
  have h6 : (mat w₁).q * (mat w₂).q ≤ q * (mat w₂).q :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have hX : ((k : ℤ) * (mat w₁).q + (mat w₁).b) * (mat w₂).q + (mat w₁).q * (mat w₂).a ≤
      7 * q * (mat w₂).q := by linarith
  have h7 : |β| * (((k : ℤ) * (mat w₁).q + (mat w₁).b) * (mat w₂).q +
      (mat w₁).q * (mat w₂).a) ≤ |β| * (7 * q * (mat w₂).q) :=
    mul_le_mul_of_nonneg_left hX (abs_nonneg β)
  have h8 : 0 ≤ 7 * q * (|α| * (mat w₂).a) :=
    mul_nonneg (by linarith) (mul_nonneg (abs_nonneg α) A0)
  linarith

/-- The near cut at a level: let `W` have letters from one to five and `q_W = 7 ^ c`, `a ≤ c`,
and let `S a_W - n 7 ^ (c - a) = t K` with `t = ± 1` and `S ≥ 1`. For `g ≥ 1`, `g q' = S 7 ^ a`,
`g p' = n` and `q' < 7 ^ c`: `W = W₁ ++ k :: W₂` with
`(q', p') = α col (W₁ ++ [k]) + β col W₁`, `β ≠ 0`, `α β ≤ 0`, `|α| ≤ |β|`,
`g (|β| q_{W₂} + |α| a_{W₂}) = |K| 7 ^ a` and `|β| g ^ 2 7 ^ c ≤ 7 S |K| 7 ^ (2 a)`. -/
theorem near_cut (c a : ℕ) (hac : a ≤ c) (w : List ℕ) (hw : Letters w)
    (hqw : (mat w).q = 7 ^ c) (S n K t g q' p' : ℤ) (hS : 1 ≤ S) (ht : t = 1 ∨ t = -1)
    (hid : S * (mat w).a - n * 7 ^ (c - a) = t * K) (hg : 1 ≤ g) (hgq : g * q' = S * 7 ^ a)
    (hgp : g * p' = n) (hqc : q' < 7 ^ c) :
    ∃ (w₁ : List ℕ) (k : ℕ) (w₂ : List ℕ) (α β : ℤ), w = w₁ ++ k :: w₂ ∧
      q' = α * (mat (w₁ ++ [k])).q + β * (mat w₁).q ∧
      p' = α * (mat (w₁ ++ [k])).a + β * (mat w₁).a ∧ β ≠ 0 ∧ α * β ≤ 0 ∧ |α| ≤ |β| ∧
      g * (|β| * (mat w₂).q + |α| * (mat w₂).a) = |K| * 7 ^ a ∧
      |β| * g ^ 2 * 7 ^ c ≤ 7 * S * |K| * 7 ^ (2 * a) := by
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
  obtain ⟨w₁, k, w₂, α, β, hsplit, hqe, hpe, hβ0, hαβ, hab, hE, hbound⟩ :=
    near_prefix w hw q' p' hq1 (by rw [hqw]; exact hqc)
  rw [hEd] at hE hbound
  rw [hqw] at hbound
  refine ⟨w₁, k, w₂, α, β, hsplit, hqe, hpe, hβ0, hαβ, hab, ?_, ?_⟩
  · rw [← hE]
    linear_combination habsE
  · have h1 : g ^ 2 * (|β| * 7 ^ c) ≤ g ^ 2 * (7 * q' * |E|) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    have h2 : g ^ 2 * (7 * q' * |E|) = 7 * S * |K| * 7 ^ (2 * a) := by
      rw [h2a]
      linear_combination (7 * g * |E|) * hgq + (7 * S * 7 ^ a) * habsE
    linarith

/-- The near cut at `c = 9`, `a = 4`: `|β| g ^ 2 ≤ S |K|`. -/
theorem near_cut_nine_four (w : List ℕ) (hw : Letters w) (hqw : (mat w).q = 7 ^ 9)
    (S n K t g q' p' : ℤ) (hS : 1 ≤ S) (ht : t = 1 ∨ t = -1)
    (hid : S * (mat w).a - n * 7 ^ (9 - 4) = t * K) (hg : 1 ≤ g) (hgq : g * q' = S * 7 ^ 4)
    (hgp : g * p' = n) (hqc : q' < 7 ^ 9) :
    ∃ (w₁ : List ℕ) (k : ℕ) (w₂ : List ℕ) (α β : ℤ), w = w₁ ++ k :: w₂ ∧
      q' = α * (mat (w₁ ++ [k])).q + β * (mat w₁).q ∧
      p' = α * (mat (w₁ ++ [k])).a + β * (mat w₁).a ∧ β ≠ 0 ∧ α * β ≤ 0 ∧ |α| ≤ |β| ∧
      g * (|β| * (mat w₂).q + |α| * (mat w₂).a) = |K| * 7 ^ 4 ∧ |β| * g ^ 2 ≤ S * |K| := by
  obtain ⟨w₁, k, w₂, α, β, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    near_cut 9 4 (by norm_num) w hw hqw S n K t g q' p' hS ht hid hg hgq hgp hqc
  refine ⟨w₁, k, w₂, α, β, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  have e1 : |β| * g ^ 2 * 7 ^ 9 = 7 ^ 9 * (|β| * g ^ 2) := by ring
  have e2 : 7 * S * |K| * 7 ^ (2 * 4) = 7 ^ 9 * (S * |K|) := by ring
  rw [e1, e2] at h8
  exact le_of_mul_le_mul_left h8 (by positivity)

/-- The left near cut at the level `2 c`: for a translate pair whose upper member is the square of
a word `W` of `7 ^ c` with letters from one to five and whose lower member is the junction of two
words of the level `a`, `1 ≤ a ≤ c`, there is `n` with
`σ_u a_W - n 7 ^ (c - a) = det r det U det W K`, and every form `g q' = σ_u 7 ^ a`, `g p' = n`,
`q' < 7 ^ c` is `α col (W₁ ++ [k]) + β col W₁` at a cut of `W` with
`|β| g ^ 2 7 ^ c ≤ 7 σ_u |K| 7 ^ (2 a)`. -/
theorem left_near_cut (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε K : ℤ) (hwL : Letters w) (hu : Letters u)
    (hqp : den p = 7 ^ (2 * c)) (hqr : den r = s * 7 ^ (2 * c))
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c)) (hw : den w = 7 ^ c)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hqu : den u = su * 7 ^ a)
    (hqv : den v = sv * 7 ^ a) (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a)) :
    ∃ n : ℤ,
      su * (mat w).a - n * 7 ^ (c - a) = det (mat r) * det (mat u) * det (mat w) * K ∧
      ∀ g q' p' : ℤ, 1 ≤ g → g * q' = su * 7 ^ a → g * p' = n → q' < 7 ^ c →
        ∃ (w₁ : List ℕ) (k : ℕ) (w₂ : List ℕ) (α β : ℤ), w = w₁ ++ k :: w₂ ∧
          q' = α * (mat (w₁ ++ [k])).q + β * (mat w₁).q ∧
          p' = α * (mat (w₁ ++ [k])).a + β * (mat w₁).a ∧ β ≠ 0 ∧ α * β ≤ 0 ∧ |α| ≤ |β| ∧
          g * (|β| * (mat w₂).q + |α| * (mat w₂).a) = |K| * 7 ^ a ∧
          |β| * g ^ 2 * 7 ^ c ≤ 7 * su * |K| * 7 ^ (2 * a) := by
  obtain ⟨n, hid, -⟩ := left_convergent_cut c a ha hac p r w u v s su sv z x e ε K hwL hu hqp
    hqr hb hw hp hqu hqv hr hK
  refine ⟨n, hid, ?_⟩
  intro g q' p' hg hgq hgp hqc
  obtain ⟨-, hsu1, -, -, -⟩ := level_word_facts a ha u su hu hqu
  have hqw : (mat w).q = 7 ^ c := by rw [(mat_den w).1, hw]; push_cast; rfl
  have ht : det (mat r) * det (mat u) * det (mat w) = 1 ∨
      det (mat r) * det (mat u) * det (mat w) = -1 := by
    rcases det_mat_unit r with h1 | h1 <;> rcases det_mat_unit u with h2 | h2 <;>
      rcases det_mat_unit w with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
  exact near_cut c a hac w hwL hqw su n K (det (mat r) * det (mat u) * det (mat w)) g q' p'
    hsu1 ht hid hg hgq hgp hqc

/-- The right near cut at the level `2 c`: every form `g q' = s σ_v 7 ^ a`,
`g p' = s a_V - ε σ_v 7 ^ a`, `q' < 7 ^ c` is `α col (W₁ ++ [k]) + β col W₁` at a cut of `W` with
`|β| g ^ 2 7 ^ c ≤ 7 s σ_v |K| 7 ^ (2 a)`. -/
theorem right_near_cut (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (w v : List ℕ) (s sv : ℕ)
    (ε K : ℤ) (hwL : Letters w) (hv : Letters v) (hs : 1 ≤ s) (hw : den w = 7 ^ c)
    (hqv : den v = sv * 7 ^ a)
    (hK : K = s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a)) :
    ∀ g q' p' : ℤ, 1 ≤ g → g * q' = s * sv * 7 ^ a →
      g * p' = s * (mat v).a - ε * sv * 7 ^ a → q' < 7 ^ c →
      ∃ (w₁ : List ℕ) (k : ℕ) (w₂ : List ℕ) (α β : ℤ), w = w₁ ++ k :: w₂ ∧
        q' = α * (mat (w₁ ++ [k])).q + β * (mat w₁).q ∧
        p' = α * (mat (w₁ ++ [k])).a + β * (mat w₁).a ∧ β ≠ 0 ∧ α * β ≤ 0 ∧ |α| ≤ |β| ∧
        g * (|β| * (mat w₂).q + |α| * (mat w₂).a) = |K| * 7 ^ a ∧
        |β| * g ^ 2 * 7 ^ c ≤ 7 * (s * sv) * |K| * 7 ^ (2 * a) := by
  intro g q' p' hg hgq hgp hqc
  obtain ⟨hid, -⟩ := right_convergent_cut c a ha hac w v s sv ε K hwL hv hs hw hqv hK
  obtain ⟨-, hsv1, -, -, -⟩ := level_word_facts a ha v sv hv hqv
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hS : (1 : ℤ) ≤ s * sv := by nlinarith
  have hqw : (mat w).q = 7 ^ c := by rw [(mat_den w).1, hw]; push_cast; rfl
  exact near_cut c a hac w hwL hqw (s * sv) (s * (mat v).a - ε * sv * 7 ^ a) K 1 g q' p' hS
    (Or.inl rfl) (by linear_combination hid) hg hgq hgp hqc

end ZarembaSeven
