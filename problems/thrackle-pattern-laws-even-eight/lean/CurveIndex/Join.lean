import CurveIndex.Index

/-!
# Closing paths into closed curves

This file supplies the two operations and what `ind_jump` and `ind_sub_eq_sum` need from them.

* `subarc α a b u = α (a + u (b - a))`: the piece of `α` from parameter `a` to parameter `b` (either
  order), reparametrised by `[0, 1]`; continuity, derivative `(b - a) α'`, and the transfer of a
  unique meeting parameter (`subarc_honce`).
* `join f g t`: `f (2t)` on `[0, 1/2]`, `g (2t - 1)` on `[1/2, 1]`; continuity when `f 1 = g 0`
  (`continuousOn_join`), derivative `2 f'` and `2 g'` inside the halves, the closing condition
  (`join_zero`, `join_one`), and the transfer of the meeting structure: a path `σ` that meets `f` at
  the parameters `Sf` and `g` at `Sg` meets `join f g` at `Sf ∪ Sg` (`join_meet`), and a unique
  meeting pair stays unique (`join_honce_left`, `join_honce_right`).

A closed curve from three pieces is `join (join α₁ α₂) ρ` with `α₁ 1 = α₂ 0`, `α₂ 1 = ρ 0` and `ρ 1
= α₁ 0` (`join_closed`).
-/

namespace CurveIndex

open Set Complex Filter Topology

noncomputable section

/-! ### Pieces of an arc -/

/-- The piece of `α` from the parameter `a` to the parameter `b`, parametrised by `[0, 1]`. -/
def subarc (α : ℝ → ℂ) (a b : ℝ) (u : ℝ) : ℂ := α (a + u * (b - a))

theorem subarc_zero (α : ℝ → ℂ) (a b : ℝ) : subarc α a b 0 = α a := by simp [subarc]

theorem subarc_one (α : ℝ → ℂ) (a b : ℝ) : subarc α a b 1 = α b := by simp [subarc]

/-- The parameters of a piece of an arc stay in `[0, 1]`. -/
theorem subarc_param_mem {a b u : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : a + u * (b - a) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hu0, hu1⟩ := hu
  constructor <;> nlinarith [mul_nonneg hu0 (sub_nonneg.2 hu1)]

theorem continuousOn_subarc {α : ℝ → ℂ} (hα : ContinuousOn α (Icc 0 1)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : ContinuousOn (subarc α a b) (Icc 0 1) :=
  hα.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    fun _ hu => subarc_param_mem ha hb hu

theorem hasDerivAt_subarc {α : ℝ → ℂ} {a b u : ℝ} {v : ℂ}
    (hα : HasDerivAt α v (a + u * (b - a))) :
    HasDerivAt (subarc α a b) (((b - a : ℝ) : ℂ) * v) u := by
  have hin : HasDerivAt (fun u : ℝ => a + u * (b - a)) (b - a) u := by
    simpa using ((hasDerivAt_id u).mul_const (b - a)).const_add a
  have := hα.scomp u hin
  rwa [real_smul] at this

/-- A unique meeting pair with the arc gives a unique meeting pair with its piece. -/
theorem subarc_honce {α σ : ℝ → ℂ} {a b c d s₀ u₀ : ℝ} (hab : a ≠ b)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (honce : ∀ s ∈ Icc c d, ∀ p ∈ Icc (0 : ℝ) 1, σ s = α p → s = s₀ ∧ p = a + u₀ * (b - a)) :
    ∀ s ∈ Icc c d, ∀ u ∈ Icc (0 : ℝ) 1, σ s = subarc α a b u → s = s₀ ∧ u = u₀ := by
  intro s hs u hu h
  obtain ⟨h1, h2⟩ := honce s hs _ (subarc_param_mem ha hb hu) h
  refine ⟨h1, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have : (u - u₀) * (b - a) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hba

/-! ### Concatenation -/

/-- `f` on the first half of `[0, 1]`, `g` on the second. -/
def join (f g : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)

variable {f g : ℝ → ℂ}

theorem join_of_le {t : ℝ} (ht : t ≤ 1 / 2) : join f g t = f (2 * t) := if_pos ht

theorem join_of_gt {t : ℝ} (ht : 1 / 2 < t) : join f g t = g (2 * t - 1) := if_neg (not_le.2 ht)

theorem join_of_ge (hfg : f 1 = g 0) {t : ℝ} (ht : 1 / 2 ≤ t) : join f g t = g (2 * t - 1) := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [join_of_le h.symm.le, ← h]; norm_num [hfg]
  · exact join_of_gt h

theorem join_zero : join f g 0 = f 0 := by rw [join_of_le (by norm_num)]; simp

theorem join_one : join f g 1 = g 1 := by rw [join_of_gt (by norm_num)]; norm_num

/-- The concatenation is closed exactly when the start of `f` is the end of `g`. -/
theorem join_closed : join f g 0 = join f g 1 ↔ f 0 = g 1 := by rw [join_zero, join_one]

theorem continuousOn_join (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : f 1 = g 0) : ContinuousOn (join f g) (Icc 0 1) := by
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine (hf.comp (show ContinuousOn (fun t : ℝ => 2 * t) (Icc 0 (1 / 2)) by fun_prop)
      ?_).congr ?_
    · intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro t ht; exact join_of_le ht.2
  · refine (hg.comp (show ContinuousOn (fun t : ℝ => 2 * t - 1) (Icc (1 / 2) 1) by fun_prop)
      ?_).congr ?_
    · intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro t ht; exact join_of_ge hfg ht.1

theorem hasDerivAt_join_left {t : ℝ} (ht : t < 1 / 2) {v : ℂ} (hf : HasDerivAt f v (2 * t)) :
    HasDerivAt (join f g) (2 * v) t := by
  have hin : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h1 := hf.scomp t hin
  rw [real_smul] at h1
  push_cast at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with x hx
  exact join_of_le (le_of_lt hx)

theorem hasDerivAt_join_right {t : ℝ} (ht : 1 / 2 < t) {v : ℂ}
    (hg : HasDerivAt g v (2 * t - 1)) : HasDerivAt (join f g) (2 * v) t := by
  have hin : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
  have h1 := hg.scomp t hin
  rw [real_smul] at h1
  push_cast at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact join_of_gt hx

/-- Every point of the concatenation is a point of `f` or of `g`, with its parameter. -/
theorem join_cases {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t ≤ 1 / 2 ∧ 2 * t ∈ Icc (0 : ℝ) 1 ∧ join f g t = f (2 * t)) ∨
      (1 / 2 < t ∧ 2 * t - 1 ∈ Icc (0 : ℝ) 1 ∧ join f g t = g (2 * t - 1)) := by
  rcases le_or_gt t (1 / 2) with h | h
  · exact Or.inl ⟨h, ⟨by linarith [ht.1], by linarith⟩, join_of_le h⟩
  · exact Or.inr ⟨h, ⟨by linarith, by linarith [ht.2]⟩, join_of_gt h⟩

/-- A path that misses both pieces misses the concatenation. -/
theorem join_miss {σ : ℝ → ℂ} {X : Set ℝ}
    (hf : ∀ s ∈ X, ∀ u ∈ Icc (0 : ℝ) 1, σ s ≠ f u) (hg : ∀ s ∈ X, ∀ u ∈ Icc (0 : ℝ) 1, σ s ≠ g u) :
    ∀ s ∈ X, ∀ t ∈ Icc (0 : ℝ) 1, σ s ≠ join f g t := by
  intro s hs t ht h
  rcases join_cases (f := f) (g := g) ht with ⟨-, hm, he⟩ | ⟨-, hm, he⟩
  · exact hf s hs _ hm (h.trans he)
  · exact hg s hs _ hm (h.trans he)

/-- A unique meeting pair with `f`, and no meeting with `g`, is a unique meeting pair with the
concatenation. -/
theorem join_honce_left {σ : ℝ → ℂ} {X : Set ℝ} {s₀ u₀ : ℝ}
    (hf : ∀ s ∈ X, ∀ u ∈ Icc (0 : ℝ) 1, σ s = f u → s = s₀ ∧ u = u₀)
    (hg : ∀ s ∈ X, ∀ u ∈ Icc (0 : ℝ) 1, σ s ≠ g u) :
    ∀ s ∈ X, ∀ t ∈ Icc (0 : ℝ) 1, σ s = join f g t → s = s₀ ∧ t = u₀ / 2 := by
  intro s hs t ht h
  rcases join_cases (f := f) (g := g) ht with ⟨-, hm, he⟩ | ⟨-, hm, he⟩
  · obtain ⟨h1, h2⟩ := hf s hs _ hm (h.trans he)
    exact ⟨h1, by linarith⟩
  · exact absurd (h.trans he) (hg s hs _ hm)

/-- A unique meeting pair with `g`, and no meeting with `f`, is a unique meeting pair with the
concatenation. -/
theorem join_honce_right {σ : ℝ → ℂ} {X : Set ℝ} {s₀ u₀ : ℝ}
    (hf : ∀ s ∈ X, ∀ u ∈ Icc (0 : ℝ) 1, σ s ≠ f u)
    (hg : ∀ s ∈ X, ∀ u ∈ Icc (0 : ℝ) 1, σ s = g u → s = s₀ ∧ u = u₀) :
    ∀ s ∈ X, ∀ t ∈ Icc (0 : ℝ) 1, σ s = join f g t → s = s₀ ∧ t = (u₀ + 1) / 2 := by
  intro s hs t ht h
  rcases join_cases (f := f) (g := g) ht with ⟨-, hm, he⟩ | ⟨-, hm, he⟩
  · exact absurd (h.trans he) (hf s hs _ hm)
  · obtain ⟨h1, h2⟩ := hg s hs _ hm (h.trans he)
    exact ⟨h1, by linarith⟩

/-- **The meeting structure of a concatenation.** If `σ` meets `f` exactly at the parameters
`s ∈ Sf` (at `f`-parameter `τf s`) and `g` exactly at `s ∈ Sg` (at `τg s`), with `Sf`, `Sg`
disjoint, then `σ` meets `join f g` exactly at `s ∈ Sf ∪ Sg`, at the parameter `τf s / 2` or
`(τg s + 1) / 2`. This is the hypothesis `hmeet` of `ind_sub_eq_sum`. -/
theorem join_meet {σ : ℝ → ℂ} {X : Set ℝ} {Sf Sg : Finset ℝ} {τf τg : ℝ → ℝ}
    (hdisj : Disjoint Sf Sg)
    (hf : ∀ s ∈ X, ∀ u ∈ Icc (0 : ℝ) 1, σ s = f u → s ∈ Sf ∧ u = τf s)
    (hg : ∀ s ∈ X, ∀ u ∈ Icc (0 : ℝ) 1, σ s = g u → s ∈ Sg ∧ u = τg s) :
    ∀ s ∈ X, ∀ t ∈ Icc (0 : ℝ) 1, σ s = join f g t →
      s ∈ Sf ∪ Sg ∧ t = if s ∈ Sf then τf s / 2 else (τg s + 1) / 2 := by
  intro s hs t ht h
  rcases join_cases (f := f) (g := g) ht with ⟨-, hm, he⟩ | ⟨-, hm, he⟩
  · obtain ⟨h1, h2⟩ := hf s hs _ hm (h.trans he)
    refine ⟨Finset.mem_union_left _ h1, ?_⟩
    rw [if_pos h1]; linarith
  · obtain ⟨h1, h2⟩ := hg s hs _ hm (h.trans he)
    refine ⟨Finset.mem_union_right _ h1, ?_⟩
    rw [if_neg (Finset.disjoint_right.1 hdisj h1)]; linarith

end

end CurveIndex
