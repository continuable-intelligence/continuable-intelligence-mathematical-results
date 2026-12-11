import RootLines.Combinatorics

/-! # Summation over vertices, pairs and triples -/

set_option autoImplicit false

namespace RootLines

variable {k : ℕ}

/-- The Kronecker symbol. -/
def dl (i j : Fin k) : ℤ := if i = j then 1 else 0

theorem cyc (f : Fin k → Fin k → Fin k → ℤ) :
    ∑ i, ∑ j, ∑ l, f j l i = ∑ i, ∑ j, ∑ l, f i j l := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem sum_dl (i : Fin k) (f : Fin k → ℤ) : ∑ j, dl i j * f j = f i := by
  simp [dl]

/-- The indicator of distinct triples. -/
def sep (i j l : Fin k) : ℤ := (1 - dl i j) * (1 - dl i l) * (1 - dl j l)

theorem sum_sep : ∑ i : Fin k, ∑ j, ∑ l, sep i j l = k * (k - 1) * (k - 2) := by
  have h1 : ∀ i j : Fin k, ∑ l, sep i j l = (1 - dl i j) * (k - 2) := by
    intro i j
    have h2 : ∀ l, sep i j l = (1 - dl i j) * (1 - dl i l * 1 - dl j l * 1) := by
      intro l
      by_cases hij : i = j
      · simp [sep, dl, hij]
      · have : dl i l * dl j l = 0 := by
          unfold dl
          by_cases hil : i = l
          · have : j ≠ l := fun h => hij (hil.trans h.symm)
            simp [this]
          · simp [hil]
        unfold sep
        linear_combination (1 - dl i j) * this
    simp only [h2, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_dl]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul, mul_one]
    ring
  have h3 : ∀ i : Fin k, ∑ j, (1 - dl i j) * ((k : ℤ) - 2) = (k - 1) * (k - 2) := by
    intro i
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    have := sum_dl i fun _ => 1
    simp only [mul_one] at this
    rw [this]
    simp
  simp only [h1, h3]
  simp
  ring

section

variable (x y : Fin k → Fin k → ℤ)

/-- The number of draws at `i`. -/
def G (i : Fin k) : ℤ := ∑ j, dr x y i j

/-- The number of nulls at `i`. -/
def N (i : Fin k) : ℤ := ∑ j, (nl x y i j + nl x y j i)

/-- The number of nulls owned by `i`. -/
def p (i : Fin k) : ℤ := ∑ j, nl x y i j

/-- The sum of the points of `i`. -/
def V (i : Fin k) : ℤ := ∑ j, (x i j - y i j)

/-- The points of `i` common to `x` and `y`, twice. -/
def T (i : Fin k) : ℤ := ∑ j, tt x y i j

/-- The slack at a vertex. -/
def slack (i : Fin k) : ℤ :=
  G x y i * (G x y i - 2) + 8 * (G x y i * N x y i) + 4 * (N x y i * (N x y i - 1)) -
    4 * p x y i + 3 * (V x y i * V x y i)

/-- The term of a triple. -/
def term (i j l : Fin k) : ℤ := 3 * (tt x y i j * tt x y i l) + phi x y i j l

/-- The slack of a triple. -/
def slack₃ (i j l : Fin k) : ℤ :=
  12 * sep i j l - (sep i j l * term x y i j l + sep j l i * term x y j l i +
    sep l i j * term x y l i j)

end

variable {x y : Fin k → Fin k → ℤ}

theorem sum_term (hx : IsTour x) (hy : IsTour y) (i : Fin k) :
    ∑ j, ∑ l, sep i j l * term x y i j l =
      3 * (T x y i * T x y i - ∑ j, tt x y i j * tt x y i j) +
        (G x y i * (G x y i - 1) + 8 * (G x y i * N x y i) + 4 * (N x y i * (N x y i - 1))) := by
  have h0 : ∀ j l, sep i j l * term x y i j l =
      (1 - dl j l) * term x y i j l := by
    intro j l
    by_cases hij : i = j
    · subst hij
      have : term x y i i l = 0 := by
        simp [term, phi, tt_diag hx hy, dr_diag hx, nl_diag hx]
      rw [this]
      ring
    · by_cases hil : i = l
      · subst hil
        have : term x y i j i = 0 := by
          simp [term, phi, tt_diag hx hy, dr_diag hx, nl_diag hx]
        rw [this]
        ring
      · simp [sep, dl, hij, hil]
  have h1 : ∀ j, ∑ l, (1 - dl j l) * term x y i j l =
      ∑ l, term x y i j l - term x y i j j := by
    intro j
    rw [← sum_dl j (term x y i j), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h2 : ∀ j, term x y i j j = 3 * (tt x y i j * tt x y i j) +
      (dr x y i j + 4 * (nl x y i j + nl x y j i)) := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp [term, phi, dr_diag hx, nl_diag hx]
    · obtain ⟨-, e1, -, e2, e3, -⟩ := pair_facts hx hy hij
      unfold term phi
      linear_combination e1 + 8 * e2 + 4 * e3
  have h3 : ∀ j, ∑ l, term x y i j l = 3 * (tt x y i j * T x y i) +
      (dr x y i j * G x y i + 4 * (dr x y i j * N x y i) +
        4 * ((nl x y i j + nl x y j i) * G x y i) +
        4 * ((nl x y i j + nl x y j i) * N x y i)) := by
    intro j
    simp only [term, phi, T, G, N, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [h0, h1, h2, h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  have e1 : ∑ j, nl x y i j + ∑ j, nl x y j i = N x y i := by
    rw [N, Finset.sum_add_distrib]
  have e2 : ∑ j, tt x y i j = T x y i := rfl
  have e3 : ∑ j, dr x y i j = G x y i := rfl
  rw [e1, e2, e3]
  ring

theorem sum_slack₃ (hx : IsTour x) (hy : IsTour y) :
    ∑ i, ∑ j, ∑ l, slack₃ x y i j l = 12 * ((k : ℤ) * (k - 1) * (k - 2)) -
      3 * ∑ i, (3 * (T x y i * T x y i - ∑ j, tt x y i j * tt x y i j) +
        (G x y i * (G x y i - 1) + 8 * (G x y i * N x y i) +
          4 * (N x y i * (N x y i - 1)))) := by
  let f : Fin k → Fin k → Fin k → ℤ := fun i j l => sep i j l * term x y i j l
  have h1 : ∑ i, ∑ j, ∑ l, f i j l = ∑ i, (3 * (T x y i * T x y i -
      ∑ j, tt x y i j * tt x y i j) + (G x y i * (G x y i - 1) + 8 * (G x y i * N x y i) +
        4 * (N x y i * (N x y i - 1)))) :=
    Finset.sum_congr rfl fun i _ => sum_term hx hy i
  have h2 : ∑ i, ∑ j, ∑ l, f j l i = ∑ i, ∑ j, ∑ l, f i j l := cyc f
  have h3 : ∑ i, ∑ j, ∑ l, f l i j = ∑ i, ∑ j, ∑ l, f i j l :=
    (cyc fun i j l => f j l i).trans h2
  have h4 : ∀ i j l, slack₃ x y i j l = 12 * sep i j l - (f i j l + f j l i + f l i j) :=
    fun _ _ _ => rfl
  have h5 : ∑ i, ∑ j, ∑ l, slack₃ x y i j l = 12 * ∑ i : Fin k, ∑ j, ∑ l, sep i j l -
      (∑ i, ∑ j, ∑ l, f i j l + ∑ i, ∑ j, ∑ l, f j l i + ∑ i, ∑ j, ∑ l, f l i j) := by
    simp only [h4, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h5, h2, h3, h1, sum_sep]
  ring

theorem slack₃_nonneg (hx : IsTour x) (hy : IsTour y) (i j l : Fin k) :
    0 ≤ slack₃ x y i j l := by
  by_cases hij : i = j
  · simp [slack₃, sep, dl, hij]
  by_cases hil : i = l
  · simp [slack₃, sep, dl, hil]
  by_cases hjl : j = l
  · simp [slack₃, sep, dl, hjl]
  have h1 := triple hx hy hij hil hjl
  simp only [slack₃, sep, dl, term, if_neg hij, if_neg hil, if_neg hjl, if_neg (Ne.symm hij),
    if_neg (Ne.symm hil), if_neg (Ne.symm hjl)]
  linarith

theorem G_nonneg (hx : IsTour x) (hy : IsTour y) (i : Fin k) : 0 ≤ G x y i := by
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [dr_diag hx]
  · exact (pair_facts hx hy hij).1

theorem nl_nonneg (i j : Fin k) : 0 ≤ nl x y i j := by
  unfold nl
  split <;> norm_num

theorem p_nonneg (i : Fin k) : 0 ≤ p x y i := Finset.sum_nonneg fun j _ => nl_nonneg i j

theorem p_le (i : Fin k) : p x y i ≤ N x y i :=
  Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (nl_nonneg j i)

theorem V_parity (hx : IsTour x) (hy : IsTour y) (i : Fin k) : 2 ∣ V x y i - G x y i := by
  rw [V, G, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp [dr_diag hx, hx.diag, hy.diag]
  · exact (pair_facts hx hy hij).2.2.2.2.2.2.2.1

theorem V_four (hx : IsTour x) (hy : IsTour y) (i : Fin k) (h0 : G x y i = 0) :
    4 ∣ V x y i - 2 * p x y i := by
  have h1 : ∀ j, dr x y i j = 0 := by
    intro j
    have h2 : ∀ j ∈ Finset.univ, 0 ≤ dr x y i j := by
      intro j _
      by_cases hij : i = j
      · subst hij
        rw [dr_diag hx]
      · exact (pair_facts hx hy hij).1
    exact (Finset.sum_eq_zero_iff_of_nonneg h2).1 h0 j (Finset.mem_univ j)
  rw [V, p, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp [nl_diag hx, hx.diag, hy.diag]
  · exact (pair_facts hx hy hij).2.2.2.2.2.2.2.2 (h1 j)

theorem slack_nonneg (hx : IsTour x) (hy : IsTour y) (i : Fin k) : 0 ≤ slack x y i :=
  vertex (G_nonneg hx hy i) (p_nonneg i) (p_le i) (V_parity hx hy i) (V_four hx hy i)

theorem sum_N : ∑ i, N x y i = 2 * ∑ i, p x y i := by
  simp only [N, p, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => nl x y j i)]
  ring

theorem sum_tt (hx : IsTour x) (hy : IsTour y) :
    2 * ∑ i, ∑ j, tt x y i j * tt x y i j =
      4 * ((k : ℤ) * (k - 1)) - 2 * ∑ i, G x y i - 4 * ∑ i, N x y i := by
  have h1 : ∀ i j : Fin k, tt x y i j * tt x y i j + tt x y j i * tt x y j i =
      4 * (1 - dl i j) - 2 * dr x y i j - 4 * (nl x y i j + nl x y j i) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [tt_diag hx hy, dr_diag hx, nl_diag hx, dl]
    · rw [(pair_facts hx hy hij).2.2.2.2.2.1]
      simp [dl, hij]
  have h2 : ∑ i, ∑ j, (tt x y i j * tt x y i j + tt x y j i * tt x y j i) =
      2 * ∑ i, ∑ j, tt x y i j * tt x y i j := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => tt x y j i * tt x y j i)]
    ring
  have h3 : ∀ i : Fin k, ∑ j, dl i j = 1 := by
    intro i
    simpa using sum_dl i fun _ => 1
  rw [← h2]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, h3]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, G, N]
  ring

theorem sum_xy (hx : IsTour x) (hy : IsTour y) :
    2 * ∑ i, ∑ j, x i j * y i j =
      (k : ℤ) * (k - 1) - ∑ i, G x y i - 2 * ∑ i, N x y i := by
  have h1 : ∀ i j : Fin k, x i j * y i j + x j i * y j i =
      (1 - dl i j) - dr x y i j - 2 * (nl x y i j + nl x y j i) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [dr_diag hx, nl_diag hx, dl, hx.diag]
    · rw [(pair_facts hx hy hij).2.2.2.2.2.2.1]
      simp [dl, hij]
  have h2 : ∑ i, ∑ j, (x i j * y i j + x j i * y j i) = 2 * ∑ i, ∑ j, x i j * y i j := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => x j i * y j i)]
    ring
  have h3 : ∀ i : Fin k, ∑ j, dl i j = 1 := by
    intro i
    simpa using sum_dl i fun _ => 1
  rw [← h2]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, h3]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, G, N]
  ring

/-- The sum of the points of `i`. -/
def X (x : Fin k → Fin k → ℤ) (i : Fin k) : ℤ := ∑ j, x i j

theorem four_mul_le (i : Fin k) :
    4 * (X x i * X y i) ≤ T x y i * T x y i - V x y i * V x y i := by
  have h1 : |X x i + X y i| ≤ T x y i := by
    rw [X, X, ← Finset.sum_add_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : V x y i = X x i - X y i := by
    rw [V, X, X, Finset.sum_sub_distrib]
  have h3 : (X x i + X y i) * (X x i + X y i) ≤ T x y i * T x y i := by
    rw [← abs_mul_abs_self (X x i + X y i)]
    exact mul_self_le_mul_self (abs_nonneg _) h1
  rw [h2]
  linarith

/-- The total of the slacks is at most the gap. -/
theorem gap (hx : IsTour x) (hy : IsTour y) :
    6 * ∑ i, slack x y i + 2 * ∑ i, ∑ j, ∑ l, slack₃ x y i j l ≤
      3 * (4 * ((k : ℤ) * (k - 1) * (2 * k - 3)) -
        (24 * ∑ i, X x i * X y i - 16 * ∑ i, ∑ j, x i j * y i j)) := by
  set Q : Fin k → ℤ := fun i => G x y i * (G x y i - 1) + 8 * (G x y i * N x y i) +
    4 * (N x y i * (N x y i - 1)) with hQ
  have hs : ∑ i, slack x y i = ∑ i, Q i - ∑ i, G x y i - 4 * ∑ i, p x y i +
      3 * ∑ i, V x y i * V x y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [slack, hQ]
    ring
  have ht : ∑ i, ∑ j, ∑ l, slack₃ x y i j l = 12 * ((k : ℤ) * (k - 1) * (k - 2)) -
      3 * (3 * (∑ i, T x y i * T x y i - ∑ i, ∑ j, tt x y i j * tt x y i j) + ∑ i, Q i) := by
    have ht2 : ∑ i, (3 * (T x y i * T x y i - ∑ j, tt x y i j * tt x y i j) + Q i) =
        3 * (∑ i, T x y i * T x y i - ∑ i, ∑ j, tt x y i j * tt x y i j) + ∑ i, Q i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← ht2, sum_slack₃ hx hy]
  have hA : 4 * ∑ i, X x i * X y i ≤ ∑ i, T x y i * T x y i - ∑ i, V x y i * V x y i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => four_mul_le i
  have h1 := sum_tt hx hy
  have h2 := sum_xy hx hy
  have h3 := sum_N (x := x) (y := y)
  rw [hs, ht]
  linarith

/-- **The combinatorial inequality.** -/
theorem bound (hx : IsTour x) (hy : IsTour y) :
    24 * ∑ i, X x i * X y i - 16 * ∑ i, ∑ j, x i j * y i j ≤
      4 * ((k : ℤ) * (k - 1) * (2 * k - 3)) := by
  have h1 := gap hx hy
  have h2 : 0 ≤ ∑ i, slack x y i := Finset.sum_nonneg fun i _ => slack_nonneg hx hy i
  have h3 : 0 ≤ ∑ i, ∑ j, ∑ l, slack₃ x y i j l := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => slack₃_nonneg hx hy i j l
  linarith

theorem le_N_of_nl {i j : Fin k} : nl x y i j + p x y j ≤ N x y j := by
  rw [N, p, Finset.sum_add_distrib, add_comm]
  exact add_le_add le_rfl (Finset.single_le_sum (f := fun l => nl x y l j)
    (fun l _ => nl_nonneg l j) (Finset.mem_univ i))

/-- **Equality.** In the case of equality there are no nulls and at most `k` draws. -/
theorem tight (hx : IsTour x) (hy : IsTour y)
    (he : 24 * ∑ i, X x i * X y i - 16 * ∑ i, ∑ j, x i j * y i j =
      4 * ((k : ℤ) * (k - 1) * (2 * k - 3))) :
    (k : ℤ) * (k - 1) - 2 * k ≤ 2 * ∑ i, ∑ j, x i j * y i j := by
  have h1 := gap hx hy
  rw [he, sub_self, mul_zero] at h1
  have h2 : ∀ i ∈ Finset.univ, 0 ≤ slack x y i := fun i _ => slack_nonneg hx hy i
  have h3 : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, ∑ l, slack₃ x y i j l := fun i _ =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => slack₃_nonneg hx hy i j l
  have h4 := Finset.sum_nonneg h2
  have h5 := Finset.sum_nonneg h3
  have h6 : ∀ i, slack x y i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg h2).1 (by linarith) i (Finset.mem_univ i)
  have h7 : ∀ i j l, slack₃ x y i j l = 0 := by
    intro i j l
    have e1 := (Finset.sum_eq_zero_iff_of_nonneg h3).1 (by linarith) i (Finset.mem_univ i)
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      slack₃_nonneg hx hy i j l).1 e1 j (Finset.mem_univ j)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ => slack₃_nonneg hx hy i j l).1 e2 l
      (Finset.mem_univ l)
  have h8 := fun i => vertex_eq (G_nonneg hx hy i) (p_nonneg (x := x) (y := y) i) (p_le i)
    (V_parity hx hy i) (V_four hx hy i) (h6 i)
  have hp : ∀ i, p x y i = 0 := by
    intro i
    rcases (h8 i).2.1 with h | ⟨hp2, -, -⟩
    · exact h
    exfalso
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ j, nl x y i j ≠ 0 by rw [show ∑ j, nl x y i j = 2 from hp2]; norm_num)
    have hnl : ∀ j, nl x y i j = 0 ∨ nl x y i j = 1 := by
      intro j
      unfold nl
      split <;> simp
    have hj1 : nl x y i j = 1 := (hnl j).resolve_left hj
    have herase : ∑ l ∈ Finset.univ.erase j, nl x y i l = 1 := by
      have e1 := Finset.add_sum_erase Finset.univ (fun l => nl x y i l) (Finset.mem_univ j)
      have e2 : ∑ l, nl x y i l = 2 := hp2
      beta_reduce at e1
      rw [e2, hj1] at e1
      linarith
    obtain ⟨l, hl, hl0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ l ∈ Finset.univ.erase j, nl x y i l ≠ 0 by rw [herase]; norm_num)
    have hl1 : nl x y i l = 1 := (hnl l).resolve_left hl0
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    have hij : i ≠ j := by
      rintro rfl
      rw [nl_diag hx] at hj1
      norm_num at hj1
    have hil : i ≠ l := by
      rintro rfl
      rw [nl_diag hx] at hl1
      norm_num at hl1
    have hN := le_N_of_nl (x := x) (y := y) (i := i) (j := j)
    have hpj : p x y j = 0 := by
      rcases (h8 j).2.1 with h | ⟨e1, e2, -⟩
      · exact h
      · rw [hj1, e1, e2] at hN
        norm_num at hN
    have hNj : N x y j = 1 := by
      have := (h8 j).2.2.2 hpj
      rw [hj1, hpj] at hN
      linarith
    have hGj : G x y j = 0 := by
      rcases (h8 j).2.2.1 with h | h
      · rw [h] at hNj
        norm_num at hNj
      · exact h
    have hd : ∀ m, 0 ≤ dr x y j m := by
      intro m
      by_cases hm : j = m
      · subst hm
        rw [dr_diag hx]
      · exact (pair_facts hx hy hm).1
    have hdjl : dr x y j l = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hd m).1 hGj l
      (Finset.mem_univ l)
    have hnjl : nl x y j l = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ => nl_nonneg j m).1 hpj l (Finset.mem_univ l)
    have hnlj : nl x y l j = 0 := by
      have e1 : N x y j = p x y j + ∑ m, nl x y m j := by
        rw [N, p, Finset.sum_add_distrib]
      have e2 := Finset.add_sum_erase Finset.univ (fun m => nl x y m j) (Finset.mem_univ i)
      have e3 : nl x y l j ≤ ∑ m ∈ Finset.univ.erase i, nl x y m j :=
        Finset.single_le_sum (f := fun m => nl x y m j) (fun m _ => nl_nonneg m j)
          (Finset.mem_erase.2 ⟨Ne.symm hil, Finset.mem_univ l⟩)
      beta_reduce at e2
      have e4 := nl_nonneg (x := x) (y := y) l j
      rw [hj1] at e2
      linarith
    have hlt := triple_null hx hy hij hil hj1 hl1 hdjl hnjl hnlj
    have h9 := h7 i j l
    simp only [slack₃, sep, dl, term, if_neg hij, if_neg hil, if_neg (Ne.symm hlj),
      if_neg (Ne.symm hij), if_neg (Ne.symm hil), if_neg hlj] at h9
    linarith
  have hN : ∑ i, N x y i = 0 := by
    rw [sum_N, Finset.sum_eq_zero fun i _ => hp i, mul_zero]
  have hG : ∑ i, G x y i ≤ 2 * (k : ℤ) := by
    have : ∀ i ∈ Finset.univ, G x y i ≤ 2 := by
      intro i _
      rcases (h8 i).1 with h | h <;> omega
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => G x y i) 2 this
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have h10 := sum_xy hx hy
  linarith

end RootLines
