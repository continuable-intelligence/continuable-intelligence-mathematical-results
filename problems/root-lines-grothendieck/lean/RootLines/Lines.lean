import RootLines.Count

/-! # From signs of the lines to signed tournaments -/

set_option autoImplicit false

namespace RootLines

variable {k : ℕ}

/-- Sums over the lines. -/
theorem sum_lines {M : Type*} [AddCommMonoid M] (g : Line k → M) :
    ∑ l, g l = ∑ i : Fin k, ∑ j : Fin k,
      if h : i < j then g (⟨(i, j), h⟩, true) + g (⟨(i, j), h⟩, false) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  let g' : Fin k × Fin k → M := fun q =>
    if h : q.1 < q.2 then g (⟨q, h⟩, true) + g (⟨q, h⟩, false) else 0
  have h1 : ∀ q : {q : Fin k × Fin k // q.1 < q.2}, g (q, true) + g (q, false) = g' q.1 := by
    intro q
    change _ = if h : q.1.1 < q.1.2 then g (⟨q.1, h⟩, true) + g (⟨q.1, h⟩, false) else 0
    rw [dif_pos q.2]
  simp only [h1]
  rw [← Finset.sum_subtype (Finset.univ.filter fun q : Fin k × Fin k => q.1 < q.2) (by simp) g',
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [if_pos h, dif_pos h]
  · rw [if_neg h, dif_neg h]

/-- The signed tournament of a choice of signs. -/
def tour (α : Line k → ℤ) (i j : Fin k) : ℤ :=
  if h : i < j then (α (⟨(i, j), h⟩, true) + α (⟨(i, j), h⟩, false)) / 2
  else if h : j < i then (α (⟨(j, i), h⟩, true) - α (⟨(j, i), h⟩, false)) / 2
  else 0

/-- Signs. -/
def IsSign (α : Line k → ℤ) : Prop := ∀ l, α l = 1 ∨ α l = -1

theorem tour_lt {α : Line k → ℤ} {i j : Fin k} (h : i < j) :
    tour α i j = (α (⟨(i, j), h⟩, true) + α (⟨(i, j), h⟩, false)) / 2 := dif_pos h

theorem tour_gt {α : Line k → ℤ} {i j : Fin k} (h : i < j) :
    tour α j i = (α (⟨(i, j), h⟩, true) - α (⟨(i, j), h⟩, false)) / 2 := by
  rw [tour, dif_neg (not_lt.2 h.le), dif_pos h]

theorem tour_add {α : Line k → ℤ} (hα : IsSign α) {i j : Fin k} (h : i < j) :
    α (⟨(i, j), h⟩, true) = tour α i j + tour α j i ∧
      α (⟨(i, j), h⟩, false) = tour α i j - tour α j i := by
  rw [tour_lt h, tour_gt h]
  rcases hα (⟨(i, j), h⟩, true) with h1 | h1 <;> rcases hα (⟨(i, j), h⟩, false) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

theorem isTour {α : Line k → ℤ} (hα : IsSign α) : IsTour (tour α) := by
  have key : ∀ i j : Fin k, i < j → (tour α i j = 1 ∧ tour α j i = 0) ∨
      (tour α i j = -1 ∧ tour α j i = 0) ∨ (tour α i j = 0 ∧ tour α j i = 1) ∨
      (tour α i j = 0 ∧ tour α j i = -1) := by
    intro i j h
    rw [tour_lt h, tour_gt h]
    rcases hα (⟨(i, j), h⟩, true) with h1 | h1 <;>
      rcases hα (⟨(i, j), h⟩, false) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  refine ⟨fun i => by simp [tour], fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · have := key j i h
    tauto

theorem line_apply (l : Line k) (c : Fin k) : line l c = (Real.sqrt 2)⁻¹ *
    ((if c = l.1.1.1 then 1 else 0) + (if l.2 then (1 : ℝ) else -1) *
      (if c = l.1.1.2 then 1 else 0)) := by
  have hs : ∀ i : Fin k, (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin k)) c =
      if c = i then 1 else 0 := fun i => by simp
  rw [← hs, ← hs]
  rfl

theorem line_true (q : {q : Fin k × Fin k // q.1 < q.2}) (c : Fin k) : line (q, true) c =
    (Real.sqrt 2)⁻¹ * ((if c = q.1.1 then 1 else 0) + if c = q.1.2 then 1 else 0) := by
  rw [line_apply, if_pos rfl, one_mul]

theorem line_false (q : {q : Fin k × Fin k // q.1 < q.2}) (c : Fin k) : line (q, false) c =
    (Real.sqrt 2)⁻¹ * ((if c = q.1.1 then 1 else 0) - if c = q.1.2 then 1 else 0) := by
  rw [line_apply, if_neg (show ¬((q, false) : Line k).2 = true by simp), neg_one_mul,
    ← sub_eq_add_neg]

theorem sq_inv_sqrt_two : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem inner_eq (u v : EuclideanSpace ℝ (Fin k)) : inner ℝ u v = ∑ c, u c * v c := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The combination of the lines with given coefficients. -/
noncomputable def comb (a : Line k → ℝ) : EuclideanSpace ℝ (Fin k) := ∑ l, a l • line l

theorem comb_apply (a : Line k → ℝ) (c : Fin k) : comb a c = ∑ l, a l * line l c := by
  simp [comb]

theorem bilin (t : ℝ) (a b : Line k → ℝ) :
    ∑ l, ∑ m, F k t l m * a l * b m = inner ℝ (comb a) (comb b) - t * ∑ l, a l * b l := by
  have h1 : inner ℝ (comb a) (comb b) = ∑ l, ∑ m, inner ℝ (line l) (line m) * a l * b m := by
    rw [comb, comb, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 : t * (a l * b l) = ∑ m, (if l = m then t else 0) * a l * b m := by
    rw [Finset.sum_eq_single l]
    · rw [if_pos rfl]
      ring
    · intro m _ hm
      rw [if_neg (Ne.symm hm)]
      ring
    · simp
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [F, Matrix.of_apply]
  ring

theorem comb_tour {α : Line k → ℤ} (hα : IsSign α) (c : Fin k) :
    comb (fun l => (α l : ℝ)) c = (Real.sqrt 2)⁻¹ * (2 * (X (tour α) c : ℝ)) := by
  have hx := isTour hα
  have h1 : comb (fun l => (α l : ℝ)) c = (Real.sqrt 2)⁻¹ * ∑ i, ∑ j,
      ((if c = i then (if i < j then 2 * (tour α i j : ℝ) else 0) else 0) +
        (if c = j then (if i < j then 2 * (tour α j i : ℝ) else 0) else 0)) := by
    rw [comb_apply, sum_lines, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · obtain ⟨e1, e2⟩ := tour_add hα h
      rw [dif_pos h, if_pos h, if_pos h, line_true, line_false, e1, e2]
      push_cast
      split_ifs <;> ring
    · simp [h]
  have h2 : ∑ i, ∑ j, (if c = i then (if i < j then 2 * (tour α i j : ℝ) else 0) else 0) =
      ∑ j, if c < j then 2 * (tour α c j : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have h3 : ∑ i, ∑ j, (if c = j then (if i < j then 2 * (tour α j i : ℝ) else 0) else 0) =
      ∑ i, if i < c then 2 * (tour α c i : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [h1]
  congr 1
  simp only [Finset.sum_add_distrib]
  rw [h2, h3, ← Finset.sum_add_distrib, X]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy c j with h | h | h
  · simp [h, not_lt.2 h.le]
  · subst h
    simp [hx.diag]
  · simp [h, not_lt.2 h.le]

theorem dot_tour {α β : Line k → ℤ} (hα : IsSign α) (hβ : IsSign β) :
    ∑ l, α l * β l = 2 * ∑ i, ∑ j, tour α i j * tour β i j := by
  have hx := isTour hα
  have h1 : ∑ l, α l * β l = ∑ i, ∑ j, ((if i < j then 2 * (tour α i j * tour β i j) else 0) +
      (if i < j then 2 * (tour α j i * tour β j i) else 0)) := by
    rw [sum_lines]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · obtain ⟨e1, e2⟩ := tour_add hα h
      obtain ⟨e3, e4⟩ := tour_add hβ h
      rw [dif_pos h, if_pos h, if_pos h, e1, e2, e3, e4]
      ring
    · simp [h]
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then 2 * (tour α j i * tour β j i) else 0)]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.2 h.le]
  · subst h
    simp [hx.diag]
  · simp [h, not_lt.2 h.le]

/-- The value of signs in terms of the tournaments. -/
theorem value_tour (t : ℝ) {α β : Line k → ℤ} (hα : IsSign α) (hβ : IsSign β) :
    ∑ l, ∑ m, F k t l m * (α l : ℝ) * (β m : ℝ) =
      2 * ((∑ i, X (tour α) i * X (tour β) i : ℤ) : ℝ) -
        t * (2 * ((∑ i, ∑ j, tour α i j * tour β i j : ℤ) : ℝ)) := by
  have h1 := bilin t (fun l => (α l : ℝ)) fun l => (β l : ℝ)
  beta_reduce at h1
  rw [h1]
  congr 1
  · rw [inner_eq, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [comb_tour hα, comb_tour hβ, Int.cast_mul]
    linear_combination 4 * (X (tour α) c : ℝ) * (X (tour β) c : ℝ) * sq_inv_sqrt_two
  · congr 1
    have := dot_tour hα hβ
    exact_mod_cast this

/-- Real signs are integers. -/
theorem exists_int {a : Line k → ℝ} (ha : ∀ l, a l = 1 ∨ a l = -1) :
    ∃ α : Line k → ℤ, IsSign α ∧ a = fun l => (α l : ℝ) := by
  classical
  refine ⟨fun l => if a l = 1 then 1 else -1, fun l => ?_, ?_⟩
  · by_cases h : a l = 1
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h)
  · funext l
    rcases ha l with h | h
    · simp [h]
    · have hne : a l ≠ 1 := by
        rw [h]
        norm_num
      simp only [if_neg hne]
      rw [h]
      norm_num

/-- **The upper bound for the classical value.** -/
theorem classical_le {a b : Line k → ℝ} (ha : ∀ l, a l = 1 ∨ a l = -1)
    (hb : ∀ l, b l = 1 ∨ b l = -1) :
    ∑ l, ∑ m, F k (2 / 3) l m * a l * b m ≤ k * (k - 1) * (2 * k - 3) / 3 := by
  obtain ⟨α, hα, rfl⟩ := exists_int ha
  obtain ⟨β, hβ, rfl⟩ := exists_int hb
  rw [value_tour _ hα hβ]
  have h1 := bound (isTour hα) (isTour hβ)
  have h2 : (24 * ((∑ i, X (tour α) i * X (tour β) i : ℤ) : ℝ) -
      16 * ((∑ i, ∑ j, tour α i j * tour β i j : ℤ) : ℝ)) ≤
      4 * ((k : ℝ) * (k - 1) * (2 * k - 3)) := by
    exact_mod_cast h1
  linarith

/-- The upper bound for a slightly larger factor. -/
theorem classical_le' {a b : Line k → ℝ} (ha : ∀ l, a l = 1 ∨ a l = -1)
    (hb : ∀ l, b l = 1 ∨ b l = -1) {ε : ℝ} (hε : 0 ≤ ε) (hε' : 24 * (ε * (k * (k - 1))) ≤ 1) :
    ∑ l, ∑ m, F k (2 / 3 + ε) l m * a l * b m ≤
      k * (k - 1) * (2 * k - 3) / 3 - ε * (k * (k - 1) - 2 * k) := by
  obtain ⟨α, hα, rfl⟩ := exists_int ha
  obtain ⟨β, hβ, rfl⟩ := exists_int hb
  rw [value_tour _ hα hβ]
  have h1 := bound (isTour hα) (isTour hβ)
  set A : ℤ := ∑ i, X (tour α) i * X (tour β) i
  set B : ℤ := ∑ i, ∑ j, tour α i j * tour β i j
  rcases eq_or_lt_of_le h1 with h2 | h2
  · have h3 := tight (isTour hα) (isTour hβ) h2
    have h2' : 24 * (A : ℝ) - 16 * (B : ℝ) = 4 * ((k : ℝ) * (k - 1) * (2 * k - 3)) := by
      exact_mod_cast h2
    have h3' : (k : ℝ) * (k - 1) - 2 * k ≤ 2 * (B : ℝ) := by exact_mod_cast h3
    have h4 := mul_le_mul_of_nonneg_left h3' hε
    linarith
  · have h3 : 24 * A - 16 * B + 1 ≤ 4 * ((k : ℤ) * (k - 1) * (2 * k - 3)) := h2
    have h3' : 24 * (A : ℝ) - 16 * (B : ℝ) + 1 ≤ 4 * ((k : ℝ) * (k - 1) * (2 * k - 3)) := by
      exact_mod_cast h3
    have h5 := sum_xy (isTour hα) (isTour hβ)
    have h6 : 2 * ∑ i, G (tour α) (tour β) i + 4 * ∑ i, N (tour α) (tour β) i ≤
        4 * ((k : ℤ) * (k - 1)) := by
      have := sum_tt (isTour hα) (isTour hβ)
      have h7 : 0 ≤ ∑ i, ∑ j, tt (tour α) (tour β) i j * tt (tour α) (tour β) i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
      linarith
    have h8 : -((k : ℤ) * (k - 1)) ≤ 2 * B := by linarith
    have h8' : -((k : ℝ) * (k - 1)) ≤ 2 * (B : ℝ) := by exact_mod_cast h8
    have h9 := mul_le_mul_of_nonneg_left h8' hε
    have h10 : 0 ≤ ε * (2 * (k : ℝ)) := by positivity
    linarith

end RootLines
