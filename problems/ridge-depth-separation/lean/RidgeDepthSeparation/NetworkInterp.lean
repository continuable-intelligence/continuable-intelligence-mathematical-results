import Mathlib

set_option autoImplicit false

/-!
# Piecewise linear interpolation by ReLU neurons

`pl n y` is the function of one real variable that is linear between the nodes `0, 1, …, n`, has
the value `y k` at the node `k`, and is constant on both sides of `[0, n]`.
-/

namespace RidgeDepthSeparation

open Finset

/-- The ramp `min (max 0 t) 1`, a difference of two ReLU neurons. -/
noncomputable def ramp (t : ℝ) : ℝ := max 0 t - max 0 (t - 1)

theorem ramp_of_nonpos {t : ℝ} (h : t ≤ 0) : ramp t = 0 := by
  rw [ramp, max_eq_left h, max_eq_left (by linarith), sub_zero]

theorem ramp_of_one_le {t : ℝ} (h : 1 ≤ t) : ramp t = 1 := by
  rw [ramp, max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem ramp_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ramp t = t := by
  rw [ramp, max_eq_right h0, max_eq_left (by linarith), sub_zero]

theorem ramp_mono : Monotone ramp := by
  intro s t h
  rcases le_total t 0 with ht | ht
  · rw [ramp_of_nonpos ht, ramp_of_nonpos (h.trans ht)]
  rcases le_total s 0 with hs | hs
  · rw [ramp_of_nonpos hs]
    rcases le_total t 1 with ht1 | ht1
    · rwa [ramp_of_mem ht ht1]
    · rw [ramp_of_one_le ht1]; norm_num
  rcases le_total 1 s with hs1 | hs1
  · rw [ramp_of_one_le hs1, ramp_of_one_le (hs1.trans h)]
  rw [ramp_of_mem hs hs1]
  rcases le_total t 1 with ht1 | ht1
  · rwa [ramp_of_mem ht ht1]
  · rwa [ramp_of_one_le ht1]

/-- Piecewise linear interpolation of the values `y 0, …, y n` at the nodes `0, …, n`. -/
noncomputable def pl (n : ℕ) (y : ℕ → ℝ) (t : ℝ) : ℝ :=
  y 0 + ∑ k ∈ range n, (y (k + 1) - y k) * ramp (t - k)

theorem pl_succ (n : ℕ) (y : ℕ → ℝ) (t : ℝ) :
    pl (n + 1) y t = pl n y t + (y (n + 1) - y n) * ramp (t - n) := by
  simp only [pl, sum_range_succ, add_assoc]

theorem pl_of_nonpos (n : ℕ) (y : ℕ → ℝ) {t : ℝ} (h : t ≤ 0) : pl n y t = y 0 := by
  induction n with
  | zero => simp [pl]
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [pl_succ, ih, ramp_of_nonpos (by linarith), mul_zero, add_zero]

theorem pl_of_ge (n : ℕ) (y : ℕ → ℝ) {t : ℝ} (h : (n : ℝ) ≤ t) : pl n y t = y n := by
  induction n with
  | zero => simp [pl]
  | succ n ih =>
    push_cast at h
    rw [pl_succ, ih (by linarith), ramp_of_one_le (by linarith)]
    ring

theorem pl_stable {m n : ℕ} (hmn : m ≤ n) (y : ℕ → ℝ) {t : ℝ} (h : t ≤ m) :
    pl n y t = pl m y t := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    rw [pl_succ, ih, ramp_of_nonpos (by linarith), mul_zero, add_zero]

/-- On a cell the interpolant is the chord. -/
theorem pl_cell {j n : ℕ} (hj : j < n) (y : ℕ → ℝ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    pl n y (j + s) = (1 - s) * y j + s * y (j + 1) := by
  rw [pl_stable (Nat.succ_le_of_lt hj) y (by push_cast; linarith), pl_succ,
    pl_of_ge j y (by linarith), ramp_of_mem (by linarith) (by linarith)]
  ring

/-- Every point of the line lies to the left of the nodes, to the right of them, or in a cell. -/
theorem pl_cases (n : ℕ) (t : ℝ) : t ≤ 0 ∨ (n : ℝ) ≤ t ∨
    ∃ j < n, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ t = j + s := by
  by_cases h0 : t ≤ 0
  · exact Or.inl h0
  by_cases hn : (n : ℝ) ≤ t
  · exact Or.inr (Or.inl hn)
  push Not at h0 hn
  refine Or.inr (Or.inr ⟨⌊t⌋₊, (Nat.floor_lt h0.le).2 hn, t - ⌊t⌋₊, ?_, ?_, by ring⟩)
  · exact sub_nonneg.2 (Nat.floor_le h0.le)
  · linarith [Nat.lt_floor_add_one t]

theorem pl_mem_Icc {n : ℕ} {y : ℕ → ℝ} {a b : ℝ} (h : ∀ k ≤ n, y k ∈ Set.Icc a b) (t : ℝ) :
    pl n y t ∈ Set.Icc a b := by
  rcases pl_cases n t with ht | ht | ⟨j, hj, s, h0, h1, rfl⟩
  · rw [pl_of_nonpos n y ht]; exact h 0 (Nat.zero_le _)
  · rw [pl_of_ge n y ht]; exact h n le_rfl
  · rw [pl_cell hj y h0 h1]
    exact convex_Icc a b (h j hj.le) (h (j + 1) hj) (by linarith) h0 (by ring)

/-- The interpolant is Lipschitz on the whole line with the largest increment as constant. -/
theorem pl_lipschitz {n : ℕ} {y : ℕ → ℝ} {l : ℝ} (h : ∀ k < n, |y (k + 1) - y k| ≤ l)
    (hl : 0 ≤ l) (s t : ℝ) : |pl n y s - pl n y t| ≤ l * |s - t| := by
  wlog hst : t ≤ s generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]
    exact this t s (le_of_not_ge hst)
  have key : ∀ m : ℕ, ∑ k ∈ range m, (ramp (s - k) - ramp (t - k)) ≤ s - t := by
    intro m
    have tel : ∀ u : ℝ, ∑ k ∈ range m, ramp (u - k) = max 0 u - max 0 (u - m) := by
      intro u
      have h1 : ∀ k : ℕ, ramp (u - k) =
          (fun i : ℕ => max 0 (u - i)) k - (fun i : ℕ => max 0 (u - i)) (k + 1) := by
        intro k
        simp only [ramp]
        push_cast
        rw [sub_sub]
      rw [sum_congr rfl fun k _ => h1 k, sum_range_sub']
      simp
    rw [sum_sub_distrib, tel, tel]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rcases max_cases 0 s with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases max_cases 0 t with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rcases max_cases 0 (s - m) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
    rcases max_cases 0 (t - m) with ⟨e4, _⟩ | ⟨e4, _⟩ <;> rw [e1, e2, e3, e4] <;> linarith
  have hexp : pl n y s - pl n y t =
      ∑ k ∈ range n, (y (k + 1) - y k) * (ramp (s - k) - ramp (t - k)) := by
    simp only [pl, mul_sub, sum_sub_distrib]
    ring
  rw [hexp, abs_of_nonneg (sub_nonneg.2 hst)]
  calc |∑ k ∈ range n, (y (k + 1) - y k) * (ramp (s - k) - ramp (t - k))|
      ≤ ∑ k ∈ range n, |(y (k + 1) - y k) * (ramp (s - k) - ramp (t - k))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range n, l * (ramp (s - k) - ramp (t - k)) := by
        refine sum_le_sum fun k hk => ?_
        have hmono : 0 ≤ ramp (s - k) - ramp (t - k) :=
          sub_nonneg.2 (ramp_mono (by linarith))
        rw [abs_mul, abs_of_nonneg hmono]
        exact mul_le_mul_of_nonneg_right (h k (mem_range.1 hk)) hmono
    _ = l * ∑ k ∈ range n, (ramp (s - k) - ramp (t - k)) := (mul_sum _ _ _).symm
    _ ≤ l * (s - t) := mul_le_mul_of_nonneg_left (key n) hl

/-- Interpolation of a Lipschitz function at the nodes `k / n`: the error is at most `l / n` on the
half line `t ≥ 0`, if the function is constant on `t ≥ 1`. -/
theorem pl_error {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hf : ∀ s t : ℝ, |f s - f t| ≤ l * |s - t|) (hc : ∀ t, 1 ≤ t → f t = f 1) {t : ℝ}
    (ht : 0 ≤ t) : |pl n (fun k => f (k / n)) (n * t) - f t| ≤ l / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ l / n := by positivity
  rcases pl_cases n (n * t) with h | h | ⟨j, hj, s, h0, h1, h⟩
  · have ht0 : t = 0 := le_antisymm (by by_contra h'; push Not at h'; nlinarith) ht
    rw [pl_of_nonpos _ _ h, ht0]
    simpa using hb
  · have ht1 : 1 ≤ t := by by_contra h'; push Not at h'; nlinarith
    rw [pl_of_ge _ _ h, hc t ht1, div_self hn0.ne']
    simpa using hb
  · have htj : t = (j + s) / n := by rw [eq_div_iff hn0.ne']; linarith
    rw [h, pl_cell hj _ h0 h1]
    have e1 : |f (j / n) - f t| ≤ l / n := by
      refine (hf _ _).trans ?_
      rw [htj, ← sub_div, abs_div, abs_of_pos hn0, ← mul_div_assoc]
      have : |(j : ℝ) - (j + s)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      gcongr
      nlinarith
    have e2 : |f ((j + 1 : ℕ) / n) - f t| ≤ l / n := by
      refine (hf _ _).trans ?_
      rw [htj, ← sub_div, abs_div, abs_of_pos hn0, ← mul_div_assoc]
      have : |((j + 1 : ℕ) : ℝ) - (j + s)| ≤ 1 := by
        push_cast
        rw [abs_le]; constructor <;> linarith
      gcongr
      nlinarith
    have : (1 - s) * f (j / n) + s * f ((j + 1 : ℕ) / n) - f t =
        (1 - s) * (f (j / n) - f t) + s * (f ((j + 1 : ℕ) / n) - f t) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
    nlinarith

/-! ## The square on `[-1, 1]` -/

/-- Interpolation of `u ↦ u²` on `[-1, 1]` with `n` cells, constant outside. -/
noncomputable def sqNet (n : ℕ) (u : ℝ) : ℝ :=
  pl n (fun k => (2 * k / n - 1) ^ 2) (n * (u + 1) / 2)

theorem sqNet_nonneg {n : ℕ} (u : ℝ) : 0 ≤ sqNet n u := by
  have hmem : sqNet n u ∈ Set.Icc (0 : ℝ) (∑ k ∈ range (n + 1), (2 * (k : ℝ) / n - 1) ^ 2) :=
    pl_mem_Icc (fun k hk => ⟨sq_nonneg _, single_le_sum
      (f := fun k : ℕ => (2 * (k : ℝ) / n - 1) ^ 2) (fun i _ => sq_nonneg _)
      (mem_range.2 (Nat.lt_succ_of_le hk))⟩) _
  exact hmem.1

theorem sqNet_lipschitz {n : ℕ} (hn : 1 ≤ n) (u v : ℝ) :
    |sqNet n u - sqNet n v| ≤ 2 * |u - v| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (pl_lipschitz (l := 4 / n) (fun k hk => ?_) (by positivity) _ _).trans ?_
  · have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have e : (2 * ((k + 1 : ℕ) : ℝ) / n - 1) ^ 2 - (2 * (k : ℝ) / n - 1) ^ 2 =
        4 / n * ((2 * k + 1) / n - 1) := by
      push_cast
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have h1 : (2 * (k : ℝ) + 1) / n ≤ 2 := by rw [div_le_iff₀ hn0]; linarith
    have h2 : 0 ≤ (2 * (k : ℝ) + 1) / n := by positivity
    have : |(2 * (k : ℝ) + 1) / n - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    exact mul_le_of_le_one_right (by positivity) this
  · have e : (n : ℝ) * (u + 1) / 2 - n * (v + 1) / 2 = n / 2 * (u - v) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    apply le_of_eq
    field_simp
    ring

theorem sqNet_error {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : |u| ≤ 1) :
    |sqNet n u - u ^ 2| ≤ 1 / n ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have hb : (0 : ℝ) ≤ 1 / n ^ 2 := by positivity
  rcases pl_cases n (n * (u + 1) / 2) with h | h | ⟨j, hj, s, h0, h1, h⟩
  · have hu0 : u = -1 := le_antisymm (by by_contra h'; push Not at h'; nlinarith) hu1
    rw [sqNet, pl_of_nonpos _ _ h, hu0]
    simp
  · have hu0 : u = 1 := le_antisymm hu2 (by by_contra h'; push Not at h'; nlinarith)
    rw [sqNet, pl_of_ge _ _ h, hu0, mul_div_assoc, div_self hn0.ne']
    norm_num
  · have huj : u = 2 * (j + s) / n - 1 := by
      field_simp
      linarith
    rw [sqNet, h, pl_cell hj _ h0 h1, huj]
    have e : (1 - s) * (2 * (j : ℝ) / n - 1) ^ 2 + s * (2 * ((j + 1 : ℕ) : ℝ) / n - 1) ^ 2 -
        (2 * (j + s) / n - 1) ^ 2 = 4 * (s * (1 - s)) / n ^ 2 := by
      push_cast
      field_simp
      ring
    rw [e, abs_of_nonneg (by have := sub_nonneg.2 h1; positivity)]
    gcongr
    nlinarith [sq_nonneg (2 * s - 1)]

end RidgeDepthSeparation
