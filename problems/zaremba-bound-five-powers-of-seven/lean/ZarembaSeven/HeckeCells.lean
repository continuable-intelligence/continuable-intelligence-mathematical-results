import ZarembaSeven.HeckeClasses

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The cells of the left convergent descent under the coprimality of `b_V` with `q_V`.

The junction identity of the left side is read modulo `24` through `7 ^ 9 ≡ 7` and `7 ^ 14 ≡ 1`.
When `σ_v` is even, `b_V` is odd; then the pair `(2, 2)` keeps only `η = -1` and the pair
`(4, 4)` is empty (it needs `8 ∣ N` while `N = 7 ^ 9 K' - S' ≡ 4 (mod 8)`).

* `hecke_junction_cells`: the integer law.
* `left_junction_reduced`: the junction identity of the left side divided by `7 ^ 4 / s`.
* `left_hecke_cells`: the four cells of a letter pair.

Decide sites: none. -/

/-- The junction law of the left side with the parity of `b_V`: with `N = 24 n₀ + 7 K' + η S'`,
`s σ_v = g N`, `x N = 24 Y + x (7 K' + η S')`, `b_U N = 24 M + b_U (7 K' + η S')`,
`7 ^ 14 = 24 b₀ + 1`, the identity `g ^ 2 S' 7 ^ 4 x N + g b_U N + e s g S' b_V = s ^ 2 7 ^ 14`,
`b_U` odd when `g` is even and `b_V` odd when `σ_v` is even, the five cells of
`hecke_junction_classes` shrink to four: `(2, 2)` with `η = -1`, `(2, 4)`, `(3, 3)` with `η = 1`,
`(4, 8)` with `η = 1`. -/
theorem hecke_junction_cells (s g S' K' η e x Y M n₀ b₀ sv bU bV : ℤ)
    (hcls : (s = 2 ∧ g = 2 ∧ S' * K' = 3) ∨ (s = 2 ∧ g = 4 ∧ S' * K' = 2) ∨
      (s = 3 ∧ g = 3 ∧ S' * K' = 2 ∧ η = 1) ∨ (s = 4 ∧ g = 4 ∧ S' * K' = 3 ∧ η = -1) ∨
      (s = 4 ∧ g = 8 ∧ S' * K' = 3 ∧ η = 1))
    (hS : 1 ≤ S') (hη : η = 1 ∨ η = -1) (he : e = 1 ∨ e = -1)
    (hsv : s * sv = g * (24 * n₀ + 7 * K' + η * S'))
    (hb2 : ¬ (2 : ℤ) ∣ g ∨ ¬ (2 : ℤ) ∣ bU) (hV2 : ¬ (2 : ℤ) ∣ sv ∨ ¬ (2 : ℤ) ∣ bV)
    (hJ : g * g * S' * 2401 * (24 * Y + x * (7 * K' + η * S')) +
        g * (24 * M + bU * (7 * K' + η * S')) + e * s * g * S' * bV = s * s * (24 * b₀ + 1)) :
    (s = 2 ∧ g = 2 ∧ S' * K' = 3 ∧ η = -1) ∨ (s = 2 ∧ g = 4 ∧ S' * K' = 2) ∨
      (s = 3 ∧ g = 3 ∧ S' * K' = 2 ∧ η = 1) ∨ (s = 4 ∧ g = 8 ∧ S' * K' = 3 ∧ η = 1) := by
  rcases hcls with ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm, hη1⟩ | ⟨rfl, rfl, hm, hη1⟩ |
    ⟨rfl, rfl, hm, hη1⟩
  · have hu : ¬ (2 : ℤ) ∣ bU := hb2.resolve_left (by norm_num)
    have h0 : (0 : ℤ) < S' * K' := by rw [hm]; norm_num
    have hK1 : 0 < K' := pos_of_mul_pos_right h0 (by omega)
    have hS3 : S' ≤ 3 :=
      calc S' ≤ S' * K' := le_mul_of_one_le_right (by omega) (by omega)
        _ = 3 := hm
    refine Or.inl ⟨rfl, rfl, hm, ?_⟩
    clear hb2 h0
    interval_cases S' <;>
      (obtain rfl | rfl : K' = 3 ∨ K' = 1 := by omega) <;>
      rcases hη with rfl | rfl <;> rcases he with rfl | rfl <;> omega
  · exact Or.inr (Or.inl ⟨rfl, rfl, hm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hm, hη1⟩))
  · exfalso
    have hu : ¬ (2 : ℤ) ∣ bU := hb2.resolve_left (by norm_num)
    have h0 : (0 : ℤ) < S' * K' := by rw [hm]; norm_num
    have hK1 : 0 < K' := pos_of_mul_pos_right h0 (by omega)
    have hS3 : S' ≤ 3 :=
      calc S' ≤ S' * K' := le_mul_of_one_le_right (by omega) (by omega)
        _ = 3 := hm
    clear hb2 h0 hη
    subst hη1
    interval_cases S' <;>
      (obtain rfl | rfl : K' = 3 ∨ K' = 1 := by omega) <;>
      rcases he with rfl | rfl <;> omega
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hm, hη1⟩))

/-- The junction identity of a letter pair divided by `7 ^ 4 / s`: with `σ_u = g S'` and
`s σ_v = g N`, `g ^ 2 S' 7 ^ 4 x N + g b_U N + e s g S' b_V = s ^ 2 7 ^ 14`. -/
theorem left_junction_reduced (r u v : List ℕ) (s su sv : ℕ) (x e g S' N : ℤ)
    (hqr : den r = s * 7 ^ 18) (hqu : den u = su * 7 ^ 4) (hqv : den v = sv * 7 ^ 4)
    (hr : mat r = junctionMat (mat u) x e (mat v)) (hS' : (su : ℤ) = g * S')
    (hsvN : (s : ℤ) * sv = g * N) :
    g * g * S' * 7 ^ 4 * x * N + g * (mat u).b * N + e * s * g * S' * (mat v).b =
      s * s * 7 ^ 14 := by
  have hqU : (mat u).q = (su : ℤ) * 7 ^ 4 := mat_q_of_den hqu
  have hqV : (mat v).q = (sv : ℤ) * 7 ^ 4 := mat_q_of_den hqv
  have hqR : (mat r).q = (s : ℤ) * 7 ^ 18 := mat_q_of_den hqr
  have hJr := junctionMat_q (mat u) (mat v) x e
  rw [← hr, hqR, hqU, hqV] at hJr
  have h74 : (7 : ℤ) ^ 4 ≠ 0 := by positivity
  apply mul_left_cancel₀ h74
  linear_combination (-(s : ℤ)) * hJr - (x * 7 ^ 8 * g * N + e * s * (mat v).b * 7 ^ 4) * hS' -
    (x * 7 ^ 8 * su + (mat u).b * 7 ^ 4) * hsvN

/-- The cells of the left convergent descent of a letter pair at the level `18` and `a = 4`: the
conclusion of `left_hecke_classes` with the pair `(4, 4)` removed and `η = -1` in the pair
`(2, 2)`, by the coprimality of `b_V` with `q_V`. -/
theorem left_hecke_cells (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε K : ℤ)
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
      (((s : ℤ) = 2 ∧ g = 2 ∧ S' * K' = 3 ∧ k = 1 ∧ η = -1) ∨
        ((s : ℤ) = 2 ∧ g = 4 ∧ S' * K' = 2 ∧ (k = 2 ∨ k = 3)) ∨
        ((s : ℤ) = 3 ∧ g = 3 ∧ S' * K' = 2 ∧ (k = 2 ∨ k = 3) ∧ η = 1) ∨
        ((s : ℤ) = 4 ∧ g = 8 ∧ S' * K' = 3 ∧ k = 1 ∧ η = 1)) := by
  obtain ⟨S', K', η, κ, w₁, k, w₃, hsplit, hS', hK', hq1, hq3, hlink, hη, hsvN, hcls⟩ :=
    left_hecke_classes p r w u v s su sv z x e ε K hrL hwL hqp hqr hs2 hs4 hε hb hw hp hu hv hqu
      hqv hx he hr hK hsm n g q' p' hn hg hgq hgp hcop hlt
  refine ⟨S', K', η, κ, w₁, k, w₃, hsplit, hS', hK', hq1, hq3, hlink, hη, hsvN, ?_⟩
  have hsu1 : (1 : ℤ) ≤ su := (level_word_facts 4 (by norm_num) u su hu hqu).2.1
  have hS1 : 1 ≤ S' := by
    have h0 : (0 : ℤ) < g * S' := by rw [← hS']; exact lt_of_lt_of_le one_pos hsu1
    have := pos_of_mul_pos_right h0 (by omega)
    omega
  have hqU : (mat u).q = (su : ℤ) * 7 ^ 4 := mat_q_of_den hqu
  have hqV : (mat v).q = (sv : ℤ) * 7 ^ 4 := mat_q_of_den hqv
  have hJo := left_junction_reduced r u v s su sv x e g S' (7 ^ 9 * K' + η * S') hqr hqu hqv hr
    hS' hsvN
  have hbq := isCoprime_mat_b_q u
  rw [hqU, hS'] at hbq
  have hb2 : ¬ (2 : ℤ) ∣ g ∨ ¬ (2 : ℤ) ∣ (mat u).b := by
    rcases coprime_not_both hbq 2 (by norm_num) with h | h
    · exact Or.inr h
    · exact Or.inl fun h2 => h (Dvd.dvd.mul_right (Dvd.dvd.mul_right h2 _) _)
  have hvq := isCoprime_mat_b_q v
  rw [hqV] at hvq
  have hV2 : ¬ (2 : ℤ) ∣ sv ∨ ¬ (2 : ℤ) ∣ (mat v).b := by
    rcases coprime_not_both hvq 2 (by norm_num) with h | h
    · exact Or.inr h
    · exact Or.inl fun h2 => h (Dvd.dvd.mul_right h2 _)
  have hcls' : ((s : ℤ) = 2 ∧ g = 2 ∧ S' * K' = 3) ∨ ((s : ℤ) = 2 ∧ g = 4 ∧ S' * K' = 2) ∨
      ((s : ℤ) = 3 ∧ g = 3 ∧ S' * K' = 2 ∧ η = 1) ∨
      ((s : ℤ) = 4 ∧ g = 4 ∧ S' * K' = 3 ∧ η = -1) ∨
      ((s : ℤ) = 4 ∧ g = 8 ∧ S' * K' = 3 ∧ η = 1) := by
    rcases hcls with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -, h5⟩ | ⟨h1, h2, h3, -, h5⟩ |
      ⟨h1, h2, h3, -, h5⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h5⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h5⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h5⟩)))
  have hc := hecke_junction_cells s g S' K' η e x (x * (1681400 * K'))
    ((mat u).b * (1681400 * K')) (1681400 * K') 28259294702 sv (mat u).b (mat v).b hcls' hS1 hη he
    (by linear_combination hsvN) hb2 hV2 (by linear_combination hJo)
  clear * - hcls hc
  generalize S' * K' = m at hcls hc ⊢
  omega

end ZarembaSeven
