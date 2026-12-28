import ZarembaSeven.BandFourNear
import ZarembaSeven.PrefixValuation

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The classes of the convergent descent of the smaller side of a letter pair at the level `18`
and `a = 4`.

A reduced form `g q' = S 7 ^ 4`, `g p' = n` of the cut identity of the smaller side `S` with
`2 S |K| 7 ^ 8 < g ^ 2 7 ^ 9` cuts the word `W` of `7 ^ 9` as `W₁ ++ k :: W₃`.

* `descent_row_classes`: the row `7 ^ 5 = S' (k K' 7 ^ 4 + a_{W₃}) + K' b_{W₁}` with the letter
  windows gives `S' K' = 2`, `k ∈ {2, 3}` or `S' K' = 3`, `k = 1`.
* `hecke_pairs`: `g ∣ s ^ 2`, `g ≥ 2`, `m ∈ {2, 3}` and `s ^ 2 ≤ g ^ 2 m ≤ 12 s ^ 2` leave five
  pairs `(s, g)`.
* `hecke_junction_classes`: the junction identity of `r` modulo `2`, `3`, `4` leaves one value of
  `m` in each pair on the left side.
* `right_descent_classes`: the reduced numerator `s a_V - ε σ_v 7 ^ 4` leaves three pairs on the
  right side.
* `left_hecke_classes`, `right_hecke_classes`: the classes of a letter pair.

Decide sites: none. -/

/-- Two coprime integers are not both divisible by an integer `d ≥ 2`. -/
theorem coprime_not_both {a b : ℤ} (h : IsCoprime a b) (d : ℤ) (hd : 2 ≤ d) :
    ¬ d ∣ a ∨ ¬ d ∣ b := by
  by_cases ha : d ∣ a
  · refine Or.inr fun hb => ?_
    rcases Int.isUnit_iff.mp (h.isUnit_of_dvd' ha hb) with h1 | h1 <;> omega
  · exact Or.inl ha

/-- The row of a convergent descent: `7 ^ 5 = S' (k K' 7 ^ 4 + A) + K' B` with the windows
`K' 7 ^ 4 ≤ 6 A`, `7 A ≤ 6 K' 7 ^ 4`, `S' 7 ^ 4 ≤ 6 B`, `7 B ≤ 6 S' 7 ^ 4`, a letter `k` from one
to five and `2 S' K' < 7` gives `S' K' = 2` with `k ∈ {2, 3}` or `S' K' = 3` with `k = 1`. -/
theorem descent_row_classes (S' K' k A B : ℤ) (hS : 1 ≤ S') (hK : 1 ≤ K') (hk1 : 1 ≤ k)
    (hk5 : k ≤ 5) (hA1 : K' * 7 ^ 4 ≤ 6 * A) (hA2 : 7 * A ≤ 6 * (K' * 7 ^ 4))
    (hB1 : S' * 7 ^ 4 ≤ 6 * B) (hB2 : 7 * B ≤ 6 * (S' * 7 ^ 4))
    (hrow : (7 : ℤ) ^ 5 = S' * (k * (K' * 7 ^ 4) + A) + K' * B) (hm : 2 * (S' * K') < 7) :
    (((S' = 1 ∧ K' = 2) ∨ (S' = 2 ∧ K' = 1)) ∧ (k = 2 ∨ k = 3)) ∨
      (((S' = 1 ∧ K' = 3) ∨ (S' = 3 ∧ K' = 1)) ∧ k = 1) := by
  have hSK : S' ≤ S' * K' := by nlinarith
  have hKS : K' ≤ S' * K' := by nlinarith
  have hS3 : S' ≤ 3 := by linarith
  have hK3 : K' ≤ 3 := by linarith
  norm_num at hA1 hA2 hB1 hB2 hrow
  interval_cases S' <;> interval_cases K' <;> interval_cases k <;> omega

/-- The pairs of a convergent descent: `g ∣ s ^ 2`, `g ≥ 2`, `2 ≤ s ≤ 4`, `m ∈ {2, 3}` and
`s ^ 2 ≤ g ^ 2 m ≤ 12 s ^ 2` give `(s, g) ∈ {(2, 2), (2, 4), (3, 3), (4, 4), (4, 8)}`. -/
theorem hecke_pairs (s g m : ℤ) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hg : 2 ≤ g) (hgs : g ∣ s * s)
    (hm : m = 2 ∨ m = 3) (hlo : s * s ≤ g * g * m) (hhi : g * g * m ≤ 12 * (s * s)) :
    (s = 2 ∧ g = 2) ∨ (s = 2 ∧ g = 4) ∨ (s = 3 ∧ g = 3) ∨ (s = 4 ∧ g = 4) ∨
      (s = 4 ∧ g = 8) := by
  have hgle : g ≤ s * s := Int.le_of_dvd (by nlinarith) hgs
  have hs : s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases hs with rfl | rfl | rfl <;> norm_num at hgle <;> interval_cases g <;>
    rcases hm with rfl | rfl <;> omega

/-- The junction law of the left side: with `σ_u = g S'`, `s σ_v = g N`, `N = 7 ^ 9 K' + η S'`,
`s ^ 2 = g t`, the junction identity divided by `g 7 ^ 4`, `g P + b_U N + s Q = t 7 ^ 14`, read
modulo `12` through `7 ^ 9 ≡ 7` and `7 ^ 14 ≡ 1`, `b_U` prime to `2` or `3` when `g` is divisible by
it, and `S'` prime to `2` or `3` when `t` is divisible by it (the reduction of the left cut), each
pair `(s, g)` keeps one value of `m = S' K'` (and three of them fix `η`). -/
theorem hecke_junction_classes (s g t S' K' η P Q M T bU : ℤ)
    (hcls : (s = 2 ∧ g = 2) ∨ (s = 2 ∧ g = 4) ∨ (s = 3 ∧ g = 3) ∨ (s = 4 ∧ g = 4) ∨
      (s = 4 ∧ g = 8))
    (ht : s * s = g * t)
    (hm : (S' = 1 ∧ K' = 2) ∨ (S' = 2 ∧ K' = 1) ∨ (S' = 1 ∧ K' = 3) ∨ (S' = 3 ∧ K' = 1))
    (hη : η = 1 ∨ η = -1)
    (hc2 : ¬ (2 : ℤ) ∣ S' ∨ ¬ (2 : ℤ) ∣ t) (hc3 : ¬ (3 : ℤ) ∣ S' ∨ ¬ (3 : ℤ) ∣ t)
    (hb2 : ¬ (2 : ℤ) ∣ g ∨ ¬ (2 : ℤ) ∣ bU) (hb3 : ¬ (3 : ℤ) ∣ g ∨ ¬ (3 : ℤ) ∣ bU)
    (hJ : g * P + 12 * M + bU * (7 * K' + η * S') + s * Q = 12 * T + t) :
    (s = 2 ∧ g = 2 ∧ S' * K' = 3) ∨ (s = 2 ∧ g = 4 ∧ S' * K' = 2) ∨
      (s = 3 ∧ g = 3 ∧ S' * K' = 2 ∧ η = 1) ∨ (s = 4 ∧ g = 4 ∧ S' * K' = 3 ∧ η = -1) ∨
      (s = 4 ∧ g = 8 ∧ S' * K' = 3 ∧ η = 1) := by
  rcases hcls with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hu2 : ¬ (2 : ℤ) ∣ bU := hb2.resolve_left (by norm_num)
    obtain rfl : t = 2 := by omega
    clear hb2 hb3 hc2 hc3
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hη with rfl | rfl <;> omega
  · have hu2 : ¬ (2 : ℤ) ∣ bU := hb2.resolve_left (by norm_num)
    obtain rfl : t = 1 := by omega
    clear hb2 hb3 hc2 hc3
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hη with rfl | rfl <;> omega
  · have hu3 : ¬ (3 : ℤ) ∣ bU := hb3.resolve_left (by norm_num)
    obtain rfl : t = 3 := by omega
    have hS3 : ¬ (3 : ℤ) ∣ S' := hc3.resolve_right (by norm_num)
    clear hb2 hb3 hc2 hc3
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hη with rfl | rfl <;> omega
  · have hu2 : ¬ (2 : ℤ) ∣ bU := hb2.resolve_left (by norm_num)
    obtain rfl : t = 4 := by omega
    have hS2 : ¬ (2 : ℤ) ∣ S' := hc2.resolve_right (by norm_num)
    clear hb2 hb3 hc2 hc3
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hη with rfl | rfl <;> omega
  · have hu2 : ¬ (2 : ℤ) ∣ bU := hb2.resolve_left (by norm_num)
    obtain rfl : t = 2 := by omega
    have hS2 : ¬ (2 : ℤ) ∣ S' := hc2.resolve_right (by norm_num)
    clear hb2 hb3 hc2 hc3
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hη with rfl | rfl <;> omega

/-- The reduced numerator of the right side: with `s σ_v = g S'`, `g p' = s a_V - ε σ_v 7 ^ 4`,
`a_V` odd when `σ_v` is even and `p'` odd when `S'` is even, the pairs `(2, 2)` and `(4, 4)` are
empty and the others keep the listed cofactors. -/
theorem right_descent_classes (s g S' K' sv ε p' aV : ℤ)
    (hcls : (s = 2 ∧ g = 2) ∨ (s = 2 ∧ g = 4) ∨ (s = 3 ∧ g = 3) ∨ (s = 4 ∧ g = 4) ∨
      (s = 4 ∧ g = 8))
    (hm : (S' = 1 ∧ K' = 2) ∨ (S' = 2 ∧ K' = 1) ∨ (S' = 1 ∧ K' = 3) ∨ (S' = 3 ∧ K' = 1))
    (hε : ε = 1 ∨ ε = -1) (hsv : s * sv = g * S') (hgp : g * p' = s * aV - ε * sv * 7 ^ 4)
    (ha2 : ¬ (2 : ℤ) ∣ sv ∨ ¬ (2 : ℤ) ∣ aV) (hp2 : ¬ (2 : ℤ) ∣ S' ∨ ¬ (2 : ℤ) ∣ p') :
    (s = 2 ∧ g = 4 ∧ ((S' = 1 ∧ K' = 2) ∨ (S' = 1 ∧ K' = 3) ∨ (S' = 3 ∧ K' = 1))) ∨
      (s = 3 ∧ g = 3 ∧ S' = 3 ∧ K' = 1) ∨ (s = 4 ∧ g = 8 ∧ S' = 2 ∧ K' = 1) := by
  rcases hcls with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hε with rfl | rfl <;> norm_num at hgp ⊢ <;> omega

/-- The convergent descent of the left side at the level `18` and `a = 4`: for a letter pair
whose smaller side is `σ_u` and a reduced form `g q' = σ_u 7 ^ 4`, `g p' = n` of its left cut
identity with `2 σ_u |K| 7 ^ 8 < g ^ 2 7 ^ 9`, the word `W` is `W₁ ++ k :: W₃` with `σ_u = g S'`,
`|K| = g K'`,
`q_{W₁} = S' 7 ^ 4`, `q_{W₃} = K' 7 ^ 4`, the Hecke link `g a_{W₁} = det r (s ^ 2 a_U - κ q_U)`,
the other side `s σ_v = g (7 ^ 9 K' + η S')`, and `(s, g, S' K', k, η)` lies in five classes. -/
theorem left_hecke_classes (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε K : ℤ)
    (hrL : Letters r) (hwL : Letters w) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18) (hw : den w = 7 ^ 9)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ 4) (hqv : den v = sv * 7 ^ 4) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - 4))
    (hsm : (su : ℤ) ≤ s * sv) (n g q' p' : ℤ)
    (hn : su * (mat w).a - n * 7 ^ (9 - 4) = det (mat r) * det (mat u) * det (mat w) * K)
    (hg : 1 ≤ g) (hgq : g * q' = su * 7 ^ 4) (hgp : g * p' = n) (hcop : IsCoprime q' p')
    (hlt : 2 * su * |K| * 7 ^ (2 * 4) < g ^ 2 * 7 ^ 9) :
    ∃ (S' K' η κ : ℤ) (w₁ : List ℕ) (k : ℕ) (w₃ : List ℕ),
      w = w₁ ++ k :: w₃ ∧ (su : ℤ) = g * S' ∧ |K| = g * K' ∧ (mat w₁).q = S' * 7 ^ 4 ∧
      (mat w₃).q = K' * 7 ^ 4 ∧
      g * (mat w₁).a = det (mat r) * (s ^ 2 * (mat u).a - κ * (mat u).q) ∧
      (η = 1 ∨ η = -1) ∧ (s : ℤ) * sv = g * (7 ^ 9 * K' + η * S') ∧
      (((s : ℤ) = 2 ∧ g = 2 ∧ S' * K' = 3 ∧ k = 1) ∨
        ((s : ℤ) = 2 ∧ g = 4 ∧ S' * K' = 2 ∧ (k = 2 ∨ k = 3)) ∨
        ((s : ℤ) = 3 ∧ g = 3 ∧ S' * K' = 2 ∧ (k = 2 ∨ k = 3) ∧ η = 1) ∨
        ((s : ℤ) = 4 ∧ g = 4 ∧ S' * K' = 3 ∧ k = 1 ∧ η = -1) ∨
        ((s : ℤ) = 4 ∧ g = 8 ∧ S' * K' = 3 ∧ k = 1 ∧ η = 1)) := by
  have hqp' : den p = 7 ^ (2 * 9) := by simpa using hqp
  have hqr' : den r = s * 7 ^ (2 * 9) := by simpa using hqr
  have hb' : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * 9) := by simpa using hb
  obtain ⟨⟨κ, hκ⟩, hg2, hgs, -, -⟩ := left_descent_factor 9 4 (by norm_num) (by norm_num) p r w
    u v s su sv z x e ε K hrL hqp' hqr' hs2 hs4 hε hb' hw hp hu hv hqu hqv hx he hr hK n g q' p'
    hn hg hgq hgp hlt
  obtain ⟨n0, hid0, hcut⟩ := left_convergent_cut 9 4 (by norm_num) (by norm_num) p r w u v s su
    sv z x e ε K hwL hu hqp' hqr' hb' hw hp hqu hqv hr hK
  have hnn : n0 = n := by
    have h7 : (0 : ℤ) < 7 ^ (9 - 4) := by positivity
    have h2 : (n0 - n) * 7 ^ (9 - 4) = 0 := by linear_combination hn - hid0
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact absurd h h7.ne'
  obtain ⟨w₁, w₂, hsplit, hq1, ha1, hg2a, hrow⟩ :=
    hcut g q' p' hg hgq (hgp.trans hnn.symm) hcop hlt
  have hK0 : K ≠ 0 := cut_value_ne_zero_eighteen 4 (by norm_num) (by norm_num) p r w u v s su sv
    z x e ε K hqp hqr hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr hK
  have hK1 : 1 ≤ |K| := Int.one_le_abs hK0
  have hg0 : g ≠ 0 := by omega
  have hs7 : IsCoprime ((s : ℤ) ^ 2) (7 ^ 4) := by
    apply IsCoprime.pow
    have hs : s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hs with rfl | rfl | rfl <;> exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  have hg7 : IsCoprime g (7 ^ 4) := hs7.of_isCoprime_of_dvd_left hgs
  obtain ⟨S', hS'⟩ : g ∣ (su : ℤ) := hg7.dvd_of_dvd_mul_right ⟨q', hgq.symm⟩
  obtain ⟨K', hK'⟩ : g ∣ |K| := hg7.dvd_of_dvd_mul_right ⟨(mat w₂).a, hg2a.symm⟩
  have hsu1 : (1 : ℤ) ≤ su := (level_word_facts 4 (by norm_num) u su hu hqu).2.1
  have hS1 : 1 ≤ S' := by
    have h0 : (0 : ℤ) < g * S' := by rw [← hS']; exact lt_of_lt_of_le one_pos hsu1
    have := pos_of_mul_pos_right h0 (by omega)
    omega
  have hK'1 : 1 ≤ K' := by
    have h0 : (0 : ℤ) < g * K' := by rw [← hK']; exact lt_of_lt_of_le one_pos hK1
    have := pos_of_mul_pos_right h0 (by omega)
    omega
  have hq' : q' = S' * 7 ^ 4 := by
    apply mul_left_cancel₀ hg0
    rw [hgq, hS']
    ring
  have hq1' : (mat w₁).q = S' * 7 ^ 4 := hq1.trans hq'
  obtain ⟨k, w₃, rfl⟩ : ∃ (k : ℕ) (w₃ : List ℕ), w₂ = k :: w₃ := by
    rcases w₂ with _ | ⟨k, w₃⟩
    · exfalso
      have h5 : (mat ([] : List ℕ)).a = 0 := rfl
      rw [h5, mul_zero] at hg2a
      have h6 : |K| * 7 ^ 4 ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hK0) (by positivity)
      exact h6 hg2a.symm
    · exact ⟨k, w₃, rfl⟩
  have hq3 : (mat w₃).q = K' * 7 ^ 4 := by
    apply mul_left_cancel₀ hg0
    have h : g * (mat w₃).q = |K| * 7 ^ 4 := hg2a
    rw [h, hK']
    ring
  have hw1L : Letters w₁ := fun y hy => hwL y (by rw [hsplit]; exact List.mem_append_left _ hy)
  have hw3L : Letters w₃ := fun y hy =>
    hwL y (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  have hkL : 1 ≤ k ∧ k ≤ 5 :=
    hwL k (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self)
  have hw1ne : w₁ ≠ [] := by
    rintro rfl
    have h1 : (1 : ℤ) = S' * 7 ^ 4 := hq1'
    norm_num at h1
    omega
  have hw3ne : w₃ ≠ [] := by
    rintro rfl
    have h1 : (1 : ℤ) = K' * 7 ^ 4 := hq3
    norm_num at h1
    omega
  have hB1 := den_le_six w₁ hw1ne hw1L
  have hB2 := seven_b_le w₁ hw1L (by rw [hq1']; norm_num; omega)
  rw [hq1'] at hB1 hB2
  have hw3r : Letters w₃.reverse := fun y hy => hw3L y (List.mem_reverse.mp hy)
  have hw3rne : w₃.reverse ≠ [] := by simpa using hw3ne
  have hA1 := den_le_six w₃.reverse hw3rne hw3r
  have hA2 := seven_b_le w₃.reverse hw3r
    (by rw [mat_reverse]; simp only [tr]; rw [hq3]; norm_num; omega)
  rw [mat_reverse] at hA1 hA2
  simp only [tr] at hA1 hA2
  rw [hq3] at hA1 hA2
  have hrow' : (7 : ℤ) ^ 5 = S' * (k * (K' * 7 ^ 4) + (mat w₃).a) + K' * (mat w₁).b := by
    have hqk : (mat (k :: w₃)).q = (k : ℤ) * (mat w₃).q + (mat w₃).a := rfl
    rw [hqk, hq3, hS', hK', show (9 : ℕ) - 4 = 5 from rfl] at hrow
    apply mul_left_cancel₀ hg0
    linear_combination hrow
  have hm7 : 2 * (S' * K') < 7 := by
    have hgpos : 0 < g := by omega
    have hpos : (0 : ℤ) < g ^ 2 * 7 ^ 8 := by positivity
    have e1 : 2 * (su : ℤ) * |K| * 7 ^ (2 * 4) = g ^ 2 * 7 ^ 8 * (2 * (S' * K')) := by
      rw [hS', hK']
      ring
    have e2 : g ^ 2 * (7 : ℤ) ^ 9 = g ^ 2 * 7 ^ 8 * 7 := by ring
    rw [e1, e2] at hlt
    exact lt_of_mul_lt_mul_left hlt hpos.le
  have hrc := descent_row_classes S' K' k (mat w₃).a (mat w₁).b hS1 hK'1
    (by exact_mod_cast hkL.1) (by exact_mod_cast hkL.2) hA1 hA2 hB1 hB2 hrow' hm7
  obtain ⟨hlo, hhi⟩ := band_four_window p r w u v s su sv z x e ε K su hrL hqp hqr hs2 hs4 hε
    hb hw hp hu hv hqu hqv hx he hr hK (Or.inl rfl) le_rfl hsm
  have hmm : S' * K' = 2 ∨ S' * K' = 3 := by
    rcases hrc with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      norm_num
  have hSK : (su : ℤ) * |K| = g * g * (S' * K') := by
    rw [hS', hK']
    ring
  have hpairs := hecke_pairs s g (S' * K') (by exact_mod_cast hs2) (by exact_mod_cast hs4) hg2
    (by rw [← sq]; exact hgs) hmm (by rw [← hSK, ← sq]; exact hlo)
    (by rw [← hSK, ← sq]; exact hhi)
  obtain ⟨hcut0, -⟩ := mixed_left_row 9 4 (by norm_num) p r w u v s su sv z x e ε hqp' hqr' hb'
    hw hp hqu hqv hr
  have hdW2 : det (mat w) * det (mat w) = 1 := by
    rcases det_mat_unit w with h | h <;> rw [h] <;> norm_num
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = e * det (mat v) * det (mat w) := ⟨_, rfl⟩
  have hδ1 : δ = 1 ∨ δ = -1 := by
    rw [hδ]
    rcases he with rfl | rfl <;> rcases det_mat_unit v with h1 | h1 <;>
      rcases det_mat_unit w with h2 | h2 <;> rw [h1, h2] <;> norm_num
  obtain ⟨T, hTdef⟩ : ∃ T : ℤ, T = det (mat w) * K := ⟨_, rfl⟩
  have h1 : (s : ℤ) * sv = 7 ^ 9 * T - δ * su := by
    linear_combination det (mat w) * hcut0 - ((s : ℤ) * sv) * hdW2 + (su : ℤ) * hδ -
      7 ^ 9 * hTdef - 7 ^ 9 * det (mat w) * hK
  have habs : |T| = |K| := by
    rw [hTdef, abs_mul]
    rcases det_mat_unit w with h | h <;> rw [h] <;> simp
  have hsu192 : (su : ℤ) ≤ 192 := by
    have h2 : (su : ℤ) ≤ su * |K| := le_mul_of_one_le_right (by positivity) hK1
    have hs4' : (s : ℤ) ≤ 4 := by exact_mod_cast hs4
    have hs0 : (0 : ℤ) ≤ s := by positivity
    have hss : (s : ℤ) ^ 2 ≤ 16 := by
      calc (s : ℤ) ^ 2 = s * s := sq _
        _ ≤ 4 * 4 := mul_le_mul hs4' hs4' hs0 (by norm_num)
        _ = 16 := by norm_num
    linarith
  have hTpos : 0 < T := by
    rcases lt_or_ge 0 T with hc | hc
    · exact hc
    · exfalso
      have hT1 : T ≤ -1 := by
        rcases lt_or_eq_of_le hc with h | h
        · omega
        · rw [h, abs_zero] at habs
          linarith
      have hsv0 : (0 : ℤ) ≤ s * sv := by positivity
      rcases hδ1 with hd | hd <;> subst hd <;> norm_num at h1 <;> linarith
  have hT : T = g * K' := by rw [← hK', ← habs, abs_of_pos hTpos]
  have hsvN : (s : ℤ) * sv = g * (7 ^ 9 * K' + (-δ) * S') := by
    rw [h1, hT, hS']
    ring
  have hqU : (mat u).q = (su : ℤ) * 7 ^ 4 := mat_q_of_den hqu
  have hqV : (mat v).q = (sv : ℤ) * 7 ^ 4 := mat_q_of_den hqv
  have hqR : (mat r).q = (s : ℤ) * 7 ^ 18 := mat_q_of_den hqr
  have hJr := junctionMat_q (mat u) (mat v) x e
  rw [← hr, hqR, hqU, hqV] at hJr
  obtain ⟨t, ht⟩ : g ∣ (s : ℤ) * s := by rw [← sq]; exact hgs
  obtain ⟨N, hNdef⟩ : ∃ N : ℤ, N = 7 ^ 9 * K' + (-δ) * S' := ⟨_, rfl⟩
  have hsvN' : (s : ℤ) * sv = g * N := by rw [hsvN, hNdef]
  have hJ : g * (x * S' * N * 7 ^ 4) + (mat u).b * N + s * (e * S' * (mat v).b) =
      t * 7 ^ 14 := by
    have hc : g * 7 ^ 4 ≠ 0 := mul_ne_zero hg0 (by positivity)
    apply mul_left_cancel₀ hc
    linear_combination (-(s : ℤ)) * hJr + 7 ^ 18 * ht -
      (x * su * 7 ^ 8 + (mat u).b * 7 ^ 4) * hsvN' -
      (g * x * N * 7 ^ 8 + s * e * (mat v).b * 7 ^ 4) * hS'
  have hbq := isCoprime_mat_b_q u
  rw [hqU, hS'] at hbq
  have hb2 : ¬ (2 : ℤ) ∣ g ∨ ¬ (2 : ℤ) ∣ (mat u).b := by
    rcases coprime_not_both hbq 2 (by norm_num) with h | h
    · exact Or.inr h
    · exact Or.inl fun h2 => h (Dvd.dvd.mul_right (Dvd.dvd.mul_right h2 _) _)
  have hb3 : ¬ (3 : ℤ) ∣ g ∨ ¬ (3 : ℤ) ∣ (mat u).b := by
    rcases coprime_not_both hbq 3 (by norm_num) with h | h
    · exact Or.inr h
    · exact Or.inl fun h3 => h (Dvd.dvd.mul_right (Dvd.dvd.mul_right h3 _) _)
  have hH : ∀ d : ℤ, d ∣ S' → g * d ∣ (s : ℤ) * s → d = 1 ∨ d = -1 := by
    intro d hdS hgd
    have h3 : g * d ∣ g * p' := by
      rw [hgp, hκ, hqU, hS']
      apply Dvd.dvd.mul_left
      apply dvd_sub
      · rw [sq]
        exact Dvd.dvd.mul_right hgd _
      · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (mul_dvd_mul_left g hdS) _) _
    have h4 : d ∣ p' := (mul_dvd_mul_iff_left hg0).mp h3
    have h5 : d ∣ q' := by
      rw [hq']
      exact Dvd.dvd.mul_right hdS _
    exact Int.isUnit_iff.mp (hcop.isUnit_of_dvd' h5 h4)
  have hm4 : (S' = 1 ∧ K' = 2) ∨ (S' = 2 ∧ K' = 1) ∨ (S' = 1 ∧ K' = 3) ∨ (S' = 3 ∧ K' = 1) := by
    rcases hrc with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hη : -δ = 1 ∨ -δ = -1 := by omega
  have hc2 : ¬ (2 : ℤ) ∣ S' ∨ ¬ (2 : ℤ) ∣ t := by
    by_cases h1 : (2 : ℤ) ∣ S'
    · refine Or.inr fun h2 => ?_
      have h3 := hH 2 h1 (by rw [ht]; exact mul_dvd_mul_left g h2)
      omega
    · exact Or.inl h1
  have hc3 : ¬ (3 : ℤ) ∣ S' ∨ ¬ (3 : ℤ) ∣ t := by
    by_cases h1 : (3 : ℤ) ∣ S'
    · refine Or.inr fun h2 => ?_
      have h3 := hH 3 h1 (by rw [ht]; exact mul_dvd_mul_left g h2)
      omega
    · exact Or.inl h1
  have hJ12 : g * (x * S' * N * 7 ^ 4) + 12 * ((mat u).b * (3362800 * K')) +
      (mat u).b * (7 * K' + (-δ) * S') + s * (e * S' * (mat v).b) =
      12 * (t * 56518589404) + t := by
    linear_combination hJ - (mat u).b * hNdef
  have hjc := hecke_junction_classes s g t S' K' (-δ) (x * S' * N * 7 ^ 4)
    (e * S' * (mat v).b) ((mat u).b * (3362800 * K')) (t * 56518589404) (mat u).b hpairs ht hm4
    hη hc2 hc3 hb2 hb3 hJ12
  refine ⟨S', K', -δ, κ, w₁, k, w₃, hsplit, hS', hK', hq1', hq3, ?_, hη, hsvN, ?_⟩
  · rw [ha1, hgp, hκ]
  · clear * - hrc hjc
    rcases hrc with ⟨hSK2, hk⟩ | ⟨hSK2, hk⟩ <;> rcases hSK2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hjc with h | h | h | h | h <;> omega

/-- The convergent descent of the right side at the level `18` and `a = 4`: for a letter pair
whose smaller side is `s σ_v` and a reduced form `g q' = s σ_v 7 ^ 4`,
`g p' = s a_V - ε σ_v 7 ^ 4` with `2 s σ_v |K| 7 ^ 8 < g ^ 2 7 ^ 9`, the word `W` is
`W₁ ++ k :: W₃` with `s σ_v = g S'`, `|K| = g K'`, `q_{W₁} = S' 7 ^ 4`, `q_{W₃} = K' 7 ^ 4`,
`g a_{W₁} = s a_V - ε σ_v 7 ^ 4`, and `(s, g, S', K', k)` lies in three classes. -/
theorem right_hecke_classes (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε K : ℤ)
    (hrL : Letters r) (hwL : Letters w) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18) (hw : den w = 7 ^ 9)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ 4) (hqv : den v = sv * 7 ^ 4) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - 4))
    (hsm : (s : ℤ) * sv ≤ su) (g q' p' : ℤ) (hg : 1 ≤ g) (hgq : g * q' = s * sv * 7 ^ 4)
    (hgp : g * p' = s * (mat v).a - ε * sv * 7 ^ 4) (hcop : IsCoprime q' p')
    (hlt : 2 * (s * sv) * |K| * 7 ^ (2 * 4) < g ^ 2 * 7 ^ 9) :
    ∃ (S' K' : ℤ) (w₁ : List ℕ) (k : ℕ) (w₃ : List ℕ),
      w = w₁ ++ k :: w₃ ∧ (s : ℤ) * sv = g * S' ∧ |K| = g * K' ∧ (mat w₁).q = S' * 7 ^ 4 ∧
      (mat w₃).q = K' * 7 ^ 4 ∧ g * (mat w₁).a = s * (mat v).a - ε * sv * 7 ^ 4 ∧
      (((s : ℤ) = 2 ∧ g = 4 ∧ ((S' = 1 ∧ K' = 2 ∧ (k = 2 ∨ k = 3)) ∨
          (((S' = 1 ∧ K' = 3) ∨ (S' = 3 ∧ K' = 1)) ∧ k = 1))) ∨
        ((s : ℤ) = 3 ∧ g = 3 ∧ S' = 3 ∧ K' = 1 ∧ k = 1) ∨
        ((s : ℤ) = 4 ∧ g = 8 ∧ S' = 2 ∧ K' = 1 ∧ (k = 2 ∨ k = 3))) := by
  have hqp' : den p = 7 ^ (2 * 9) := by simpa using hqp
  have hqr' : den r = s * 7 ^ (2 * 9) := by simpa using hqr
  have hb' : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * 9) := by simpa using hb
  obtain ⟨hg2, -, -⟩ := right_descent_factor 9 4 (by norm_num) (by norm_num) p r w u v s su sv
    z x e ε K hrL hqp' hqr' hs2 hs4 hε hb' hw hp hu hv hqu hqv hx he hr hK g q' p' hg hgq hgp hlt
  obtain ⟨-, hcut⟩ := right_convergent_cut 9 4 (by norm_num) (by norm_num) w v s sv ε K hwL hv
    (by omega) hw hqv hK
  obtain ⟨w₁, w₂, hsplit, hq1, ha1, hg2a, hrow⟩ := hcut g q' p' hg hgq hgp hcop hlt
  have hK0 : K ≠ 0 := cut_value_ne_zero_eighteen 4 (by norm_num) (by norm_num) p r w u v s su sv
    z x e ε K hqp hqr hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr hK
  have hK1 : 1 ≤ |K| := Int.one_le_abs hK0
  have hg0 : g ≠ 0 := by omega
  have hqV : (mat v).q = (sv : ℤ) * 7 ^ 4 := mat_q_of_den hqv
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have haV := a_coprime_q v
  rw [hqV] at haV
  have hcV : IsCoprime (mat v).a (s * (mat v).a - ε * sv * 7 ^ 4) := by
    obtain ⟨a1, b1, hab⟩ := haV
    refine ⟨a1 + ε * b1 * s, -(ε * b1), ?_⟩
    linear_combination hab + b1 * sv * 7 ^ 4 * hεε
  have hgaV : IsCoprime (mat v).a g := hcV.of_isCoprime_of_dvd_right ⟨p', hgp.symm⟩
  have hgs : g ∣ (s : ℤ) * s := hgaV.symm.dvd_of_dvd_mul_right
    ⟨s * p' + ε * q', by linear_combination (-(s : ℤ)) * hgp + (-ε) * hgq⟩
  have hs7 : IsCoprime ((s : ℤ) * s) (7 ^ 4) := by
    rw [← sq]
    apply IsCoprime.pow
    have hs : s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hs with rfl | rfl | rfl <;> exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  have hg7 : IsCoprime g (7 ^ 4) := hs7.of_isCoprime_of_dvd_left hgs
  obtain ⟨S', hS'⟩ : g ∣ (s : ℤ) * sv := hg7.dvd_of_dvd_mul_right ⟨q', hgq.symm⟩
  obtain ⟨K', hK'⟩ : g ∣ |K| := hg7.dvd_of_dvd_mul_right ⟨(mat w₂).a, hg2a.symm⟩
  have hsv1 : (1 : ℤ) ≤ sv := (level_word_facts 4 (by norm_num) v sv hv hqv).2.1
  have hs2' : (2 : ℤ) ≤ s := by exact_mod_cast hs2
  have hssv : (2 : ℤ) ≤ s * sv := by
    calc (2 : ℤ) = 2 * 1 := by norm_num
      _ ≤ s * sv := mul_le_mul hs2' hsv1 (by norm_num) (by positivity)
  have hS1 : 1 ≤ S' := by
    have h0 : (0 : ℤ) < g * S' := by rw [← hS']; exact lt_of_lt_of_le (by norm_num) hssv
    have := pos_of_mul_pos_right h0 (by omega)
    omega
  have hK'1 : 1 ≤ K' := by
    have h0 : (0 : ℤ) < g * K' := by rw [← hK']; exact lt_of_lt_of_le one_pos hK1
    have := pos_of_mul_pos_right h0 (by omega)
    omega
  have hq' : q' = S' * 7 ^ 4 := by
    apply mul_left_cancel₀ hg0
    rw [hgq, hS']
    ring
  have hq1' : (mat w₁).q = S' * 7 ^ 4 := hq1.trans hq'
  obtain ⟨k, w₃, rfl⟩ : ∃ (k : ℕ) (w₃ : List ℕ), w₂ = k :: w₃ := by
    rcases w₂ with _ | ⟨k, w₃⟩
    · exfalso
      have h5 : (mat ([] : List ℕ)).a = 0 := rfl
      rw [h5, mul_zero] at hg2a
      have h6 : |K| * 7 ^ 4 ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hK0) (by positivity)
      exact h6 hg2a.symm
    · exact ⟨k, w₃, rfl⟩
  have hq3 : (mat w₃).q = K' * 7 ^ 4 := by
    apply mul_left_cancel₀ hg0
    have h : g * (mat w₃).q = |K| * 7 ^ 4 := hg2a
    rw [h, hK']
    ring
  have hw1L : Letters w₁ := fun y hy => hwL y (by rw [hsplit]; exact List.mem_append_left _ hy)
  have hw3L : Letters w₃ := fun y hy =>
    hwL y (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  have hkL : 1 ≤ k ∧ k ≤ 5 :=
    hwL k (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self)
  have hw1ne : w₁ ≠ [] := by
    rintro rfl
    have h1 : (1 : ℤ) = S' * 7 ^ 4 := hq1'
    norm_num at h1
    omega
  have hw3ne : w₃ ≠ [] := by
    rintro rfl
    have h1 : (1 : ℤ) = K' * 7 ^ 4 := hq3
    norm_num at h1
    omega
  have hB1 := den_le_six w₁ hw1ne hw1L
  have hB2 := seven_b_le w₁ hw1L (by rw [hq1']; norm_num; omega)
  rw [hq1'] at hB1 hB2
  have hw3r : Letters w₃.reverse := fun y hy => hw3L y (List.mem_reverse.mp hy)
  have hw3rne : w₃.reverse ≠ [] := by simpa using hw3ne
  have hA1 := den_le_six w₃.reverse hw3rne hw3r
  have hA2 := seven_b_le w₃.reverse hw3r
    (by rw [mat_reverse]; simp only [tr]; rw [hq3]; norm_num; omega)
  rw [mat_reverse] at hA1 hA2
  simp only [tr] at hA1 hA2
  rw [hq3] at hA1 hA2
  have hrow' : (7 : ℤ) ^ 5 = S' * (k * (K' * 7 ^ 4) + (mat w₃).a) + K' * (mat w₁).b := by
    have hqk : (mat (k :: w₃)).q = (k : ℤ) * (mat w₃).q + (mat w₃).a := rfl
    rw [hqk, hq3, hS', hK', show (9 : ℕ) - 4 = 5 from rfl] at hrow
    apply mul_left_cancel₀ hg0
    linear_combination hrow
  have hm7 : 2 * (S' * K') < 7 := by
    have hgpos : 0 < g := by omega
    have hpos : (0 : ℤ) < g ^ 2 * 7 ^ 8 := by positivity
    have e1 : 2 * ((s : ℤ) * sv) * |K| * 7 ^ (2 * 4) = g ^ 2 * 7 ^ 8 * (2 * (S' * K')) := by
      rw [hS', hK']
      ring
    have e2 : g ^ 2 * (7 : ℤ) ^ 9 = g ^ 2 * 7 ^ 8 * 7 := by ring
    rw [e1, e2] at hlt
    exact lt_of_mul_lt_mul_left hlt hpos.le
  have hrc := descent_row_classes S' K' k (mat w₃).a (mat w₁).b hS1 hK'1
    (by exact_mod_cast hkL.1) (by exact_mod_cast hkL.2) hA1 hA2 hB1 hB2 hrow' hm7
  obtain ⟨hlo, hhi⟩ := band_four_window p r w u v s su sv z x e ε K (s * sv) hrL hqp hqr hs2 hs4
    hε hb hw hp hu hv hqu hqv hx he hr hK (Or.inr rfl) hsm le_rfl
  have hmm : S' * K' = 2 ∨ S' * K' = 3 := by
    rcases hrc with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      norm_num
  have hSK : (s : ℤ) * sv * |K| = g * g * (S' * K') := by
    rw [hS', hK']
    ring
  have hpairs := hecke_pairs s g (S' * K') hs2' (by exact_mod_cast hs4) hg2 hgs hmm
    (by rw [← hSK, ← sq]; exact hlo) (by rw [← hSK, ← sq]; exact hhi)
  have ha2 : ¬ (2 : ℤ) ∣ sv ∨ ¬ (2 : ℤ) ∣ (mat v).a := by
    rcases coprime_not_both haV 2 (by norm_num) with h | h
    · exact Or.inr h
    · exact Or.inl fun h2 => h (Dvd.dvd.mul_right h2 _)
  have hp2 : ¬ (2 : ℤ) ∣ S' ∨ ¬ (2 : ℤ) ∣ p' := by
    rcases coprime_not_both hcop 2 (by norm_num) with h | h
    · exact Or.inl fun h2 => h (by rw [hq']; exact Dvd.dvd.mul_right h2 _)
    · exact Or.inr h
  have hm4 : (S' = 1 ∧ K' = 2) ∨ (S' = 2 ∧ K' = 1) ∨ (S' = 1 ∧ K' = 3) ∨ (S' = 3 ∧ K' = 1) := by
    rcases hrc with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hjc := right_descent_classes s g S' K' sv ε p' (mat v).a hpairs hm4 hε hS' hgp ha2 hp2
  refine ⟨S', K', w₁, k, w₃, hsplit, hS', hK', hq1', hq3, by rw [ha1]; exact hgp, ?_⟩
  clear * - hrc hjc
  rcases hrc with ⟨hSK2, hk⟩ | ⟨hSK2, hk⟩ <;> rcases hSK2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hjc with h | h | h <;> omega

end ZarembaSeven
