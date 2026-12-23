import Mathlib
import HadwigerNelsonSeven.ConullExtension

set_option autoImplicit false

/-!
# Enlarging density intervals with bounded distortion

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.3, proof of
Lemma 5.5, paragraph "Enlarging density intervals with bounded distortion":

> Take an interval `I0` of positive length `ℓ0 < L`. Given `Ir` with length `ℓr < L`, choose
> `Fjr` whose derivative at the midpoint of `Ir` is at least `1 + c0 d`, and
> put `Ir+1 = Fjr(Ir)`. [...] The resulting intervals `Jn` have lengths in
> `[L, (1 + C0 d) L]`, and `|Jn \ A| → 0`.

The maps `F j` and the set `A` are data. The relations used, in derivative-free form:
- every `F j` is monotone and `K`-Lipschitz (`K = 1 + C0 d` in the source).
- slope distortion: for `u ≤ x ≤ y ≤ v`, the slope of `F j` on `[x, y]` is at most `exp (θ (v − u))`
  times its slope on `[u, v]` (from `|(log Fj′)′| = |Fj″ / Fj′| ≤ 2 C0 d` in the source,
  `θ = 2 C0 d`).
- expansion: every interval `[u, v]` with `0 < v − u < L` has a map `F j` with
  `F j v − F j u ≥ λ (v − u)` (`λ = 1 + c0 d / 2` in the source).
- invariance of `A` under every single `F j` modulo null sets.

The defect ratio `|I \ A| / |I|` is transported one map at a time (`defect_step`: the image of a
null set under a map Lipschitz on an interval is null), so neither the invariance under the
countable group of words nor the change of variables for the composed map is needed, and the
distortion of the composition telescopes to `exp (θ (ℓ_N − ℓ_0) / (λ − 1))` (`defect_chain`). With a
Lebesgue density point (`Besicovitch.ae_tendsto_measure_inter_div`) this gives, for every `ε > 0`,
an interval of length in `[L, K L]` with defect `< ε`. Together with `defect_lower_bound` the data
are contradictory (`binary_dynamics_false`): the analytic core of Lemma 5.5 with the six maps as
data.

- `binary_dynamics_data_satisfiable_but_antiperiodicity`: all data except (5.8) have a model
  (the whole line, the maps `t ↦ t + 1/2 + sin (t − s) / 4`, `s ∈ ℝ`).
- `binary_dynamics_data_satisfiable_but_expansion`: all data except the expansion have a model
  (alternating unit intervals, the shift by two).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- Slope distortion of a monotone map on `[u, v]` gives a Lipschitz bound on `[u, v]` by
`exp (θ (v − u))` times the slope on `[u, v]`. -/
theorem lipschitzOnWith_of_distortion {f : ℝ → ℝ} {θ : ℝ} (hmono : Monotone f)
    (hdist : ∀ u x y v, u ≤ x → x ≤ y → y ≤ v →
      (f y - f x) * (v - u) ≤ Real.exp (θ * (v - u)) * (f v - f u) * (y - x))
    {u v : ℝ} (huv : u < v) :
    LipschitzOnWith (Real.toNNReal (Real.exp (θ * (v - u)) * (f v - f u) / (v - u))) f
      (Icc u v) := by
  have hpos : 0 < v - u := sub_pos.mpr huv
  have hfuv : 0 ≤ f v - f u := sub_nonneg.mpr (hmono huv.le)
  have hK : 0 ≤ Real.exp (θ * (v - u)) * (f v - f u) / (v - u) :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le hfuv) hpos.le
  have key : ∀ x y, x ∈ Icc u v → y ∈ Icc u v → x ≤ y →
      |f x - f y| ≤ Real.exp (θ * (v - u)) * (f v - f u) / (v - u) * |x - y| := by
    intro x y hx hy hxy
    have h1 := hdist u x y v hx.1 hxy hy.2
    have hfxy : 0 ≤ f y - f x := sub_nonneg.mpr (hmono hxy)
    rw [abs_sub_comm, abs_of_nonneg hfxy, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy),
      div_mul_eq_mul_div, le_div_iff₀ hpos]
    exact h1
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · exact key x y hx hy hxy
  · rw [abs_sub_comm, abs_sub_comm x]
    exact key y x hy hx hxy

/-- One step of the enlargement: the defect of the image interval `[f u, f v]` is at most
`exp (θ (v − u))` times the slope of `f` on `[u, v]` times the defect of `[u, v]`. -/
theorem defect_step {A : Set ℝ} {f : ℝ → ℝ} {θ : ℝ} (hmono : Monotone f)
    (hdist : ∀ u x y v, u ≤ x → x ≤ y → y ≤ v →
      (f y - f x) * (v - u) ≤ Real.exp (θ * (v - u)) * (f v - f u) * (y - x))
    (hinv : ∀ᵐ t, (f t ∈ A ↔ t ∈ A)) {u v : ℝ} (huv : u < v) :
    volume (Icc (f u) (f v) \ A) ≤
      ENNReal.ofReal (Real.exp (θ * (v - u)) * (f v - f u) / (v - u)) *
        volume (Icc u v \ A) := by
  set N : Set ℝ := {t | ¬ (f t ∈ A ↔ t ∈ A)} with hNdef
  have hN0 : volume N = 0 := ae_iff.mp hinv
  have hlip := lipschitzOnWith_of_distortion hmono hdist huv
  set Kl : ℝ≥0 := Real.toNNReal (Real.exp (θ * (v - u)) * (f v - f u) / (v - u)) with hKl
  have himg : ∀ S ⊆ Icc u v, volume (f '' S) ≤ (Kl : ℝ≥0∞) * volume S := by
    intro S hS
    have h := (hlip.mono hS).hausdorffMeasure_image_le zero_le_one
    rwa [hausdorffMeasure_real, ENNReal.rpow_one] at h
  have hNimg : volume (f '' (Icc u v ∩ N)) = 0 := by
    have h := himg (Icc u v ∩ N) inter_subset_left
    rw [measure_mono_null inter_subset_right hN0, mul_zero] at h
    exact nonpos_iff_eq_zero.mp h
  calc volume (Icc (f u) (f v) \ A)
      ≤ volume (f '' (Icc u v \ A) ∪ f '' (Icc u v ∩ N)) := by
        refine measure_mono ?_
        rintro w ⟨hw1, hw2⟩
        obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc huv.le hlip.continuousOn hw1
        by_cases htA : t ∈ A
        · exact Or.inr ⟨t, ⟨ht, by simp [hNdef, htA, hw2]⟩, rfl⟩
        · exact Or.inl ⟨t, ⟨ht, htA⟩, rfl⟩
    _ ≤ volume (f '' (Icc u v \ A)) + volume (f '' (Icc u v ∩ N)) := measure_union_le _ _
    _ ≤ (Kl : ℝ≥0∞) * volume (Icc u v \ A) := by
        rw [hNimg, add_zero]
        exact himg _ sdiff_subset
    _ = ENNReal.ofReal (Real.exp (θ * (v - u)) * (f v - f u) / (v - u)) *
          volume (Icc u v \ A) := rfl

/-- The telescoping of the distortion along a growth chain: one more step with `λ ℓ0 ≤ ℓ1`
keeps the factor `exp (θ (ℓN − ℓ0) / (λ − 1)) · ℓN / ℓ0`. -/
theorem chain_factor_le {θ lam l0 l1 lN : ℝ} (hθ : 0 ≤ θ) (hlam : 1 < lam) (h0 : 0 < l0)
    (h01 : lam * l0 ≤ l1) (hN : 0 ≤ lN) :
    Real.exp (θ * (lN - l1) / (lam - 1)) * (lN / l1) * (Real.exp (θ * l0) * l1 / l0) ≤
      Real.exp (θ * (lN - l0) / (lam - 1)) * (lN / l0) := by
  have hl1 : 0 < l1 := by nlinarith
  have hlam0 : 0 < lam - 1 := by linarith
  have hexp : θ * (lN - l1) / (lam - 1) + θ * l0 ≤ θ * (lN - l0) / (lam - 1) := by
    rw [div_add' _ _ _ hlam0.ne', div_le_div_iff_of_pos_right hlam0]
    nlinarith [mul_nonneg hθ (sub_nonneg.mpr h01)]
  have heq : Real.exp (θ * (lN - l1) / (lam - 1)) * (lN / l1) * (Real.exp (θ * l0) * l1 / l0) =
      Real.exp (θ * (lN - l1) / (lam - 1) + θ * l0) * (lN / l0) := by
    rw [Real.exp_add]
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (div_nonneg hN h0.le)

/-- The growth chain: an interval `[u, v]` with `L ≤ λ ^ n (v − u)` and `v − u ≤ K L` is carried
by at most `n` maps onto an interval `[a, b]` of length in `[L, K L]` whose defect is at most
`exp (θ ((b − a) − (v − u)) / (λ − 1)) · (b − a) / (v − u)` times that of `[u, v]`. -/
theorem defect_chain {A : Set ℝ} {ι : Type*} (F : ι → ℝ → ℝ) {K : ℝ≥0} {θ lam L : ℝ}
    (hθ : 0 ≤ θ) (hlam : 1 < lam) (hmono : ∀ j, Monotone (F j))
    (hlip : ∀ j, LipschitzWith K (F j))
    (hdist : ∀ j u x y v, u ≤ x → x ≤ y → y ≤ v →
      (F j y - F j x) * (v - u) ≤ Real.exp (θ * (v - u)) * (F j v - F j u) * (y - x))
    (hexp : ∀ u v, u < v → v - u < L → ∃ j, lam * (v - u) ≤ F j v - F j u)
    (hinv : ∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A)) (n : ℕ) :
    ∀ u v, u < v → v - u ≤ K * L → L ≤ lam ^ n * (v - u) →
      ∃ a b, L ≤ b - a ∧ b - a ≤ K * L ∧
        volume (Icc a b \ A) ≤
          ENNReal.ofReal (Real.exp (θ * ((b - a) - (v - u)) / (lam - 1)) * ((b - a) / (v - u))) *
            volume (Icc u v \ A) := by
  induction n with
  | zero =>
    intro u v huv hK hL
    rw [pow_zero, one_mul] at hL
    exact ⟨u, v, hL, hK, by simp [div_self (sub_pos.mpr huv).ne']⟩
  | succ n ih =>
    intro u v huv hK hL
    by_cases hLuv : L ≤ v - u
    · exact ⟨u, v, hLuv, hK, by simp [div_self (sub_pos.mpr huv).ne']⟩
    rw [not_le] at hLuv
    obtain ⟨j, hj⟩ := hexp u v huv hLuv
    have hpos : 0 < v - u := sub_pos.mpr huv
    have hl1 : 0 < F j v - F j u := by nlinarith
    have hFuv : F j u < F j v := by linarith
    have hKle : F j v - F j u ≤ K * (v - u) := by
      have h := (hlip j).dist_le_mul v u
      rwa [Real.dist_eq, Real.dist_eq, abs_of_pos hl1, abs_of_pos hpos] at h
    have hK0 : (0 : ℝ) ≤ K := K.2
    have hK1 : F j v - F j u ≤ K * L := hKle.trans (mul_le_mul_of_nonneg_left hLuv.le hK0)
    have hL1 : L ≤ lam ^ n * (F j v - F j u) := by
      calc L ≤ lam ^ (n + 1) * (v - u) := hL
        _ = lam ^ n * (lam * (v - u)) := by ring
        _ ≤ lam ^ n * (F j v - F j u) :=
          mul_le_mul_of_nonneg_left hj (pow_nonneg (by linarith) n)
    obtain ⟨a, b, hab1, hab2, hdef⟩ := ih (F j u) (F j v) hFuv hK1 hL1
    refine ⟨a, b, hab1, hab2, ?_⟩
    have hstep := defect_step (hmono j) (hdist j) (hinv j) huv
    have hb : 0 ≤ b - a := by linarith
    have hf1 : 0 ≤ Real.exp (θ * ((b - a) - (F j v - F j u)) / (lam - 1)) *
        ((b - a) / (F j v - F j u)) :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg hb hl1.le)
    calc volume (Icc a b \ A)
        ≤ ENNReal.ofReal (Real.exp (θ * ((b - a) - (F j v - F j u)) / (lam - 1)) *
            ((b - a) / (F j v - F j u))) * volume (Icc (F j u) (F j v) \ A) := hdef
      _ ≤ ENNReal.ofReal (Real.exp (θ * ((b - a) - (F j v - F j u)) / (lam - 1)) *
            ((b - a) / (F j v - F j u))) *
            (ENNReal.ofReal (Real.exp (θ * (v - u)) * (F j v - F j u) / (v - u)) *
              volume (Icc u v \ A)) := by gcongr
      _ = ENNReal.ofReal (Real.exp (θ * ((b - a) - (F j v - F j u)) / (lam - 1)) *
            ((b - a) / (F j v - F j u)) *
            (Real.exp (θ * (v - u)) * (F j v - F j u) / (v - u))) * volume (Icc u v \ A) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hf1]
      _ ≤ ENNReal.ofReal (Real.exp (θ * ((b - a) - (v - u)) / (lam - 1)) *
            ((b - a) / (v - u))) * volume (Icc u v \ A) := by
          exact mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (chain_factor_le hθ hlam hpos hj hb)) zero_le

/-- Lebesgue density, interval form: a measurable set of positive measure has arbitrarily short
intervals `[u, v]` with defect at most `η (v − u)`. -/
theorem exists_Icc_short_small_defect {A : Set ℝ} (hA : MeasurableSet A) (hpos : volume A ≠ 0)
    {η L : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hL : 0 < L) :
    ∃ u v, u < v ∧ v - u < L ∧ volume (Icc u v \ A) ≤ ENNReal.ofReal (η * (v - u)) := by
  have hae := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) A
  have : (ae (volume.restrict A)).NeBot := ae_neBot.mpr (by rwa [Ne, Measure.restrict_eq_zero])
  obtain ⟨x, hx⟩ := hae.exists
  have hlt : ENNReal.ofReal (1 - η) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    linarith
  have hev := (hx.eventually (lt_mem_nhds hlt)).and
    (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < L / 2))
  obtain ⟨r, hr1, hr2⟩ := hev.exists
  refine ⟨x - r, x + r, by linarith [hr2.1], by linarith [hr2.2], ?_⟩
  have hB : Metric.closedBall x r = Icc (x - r) (x + r) := Real.closedBall_eq_Icc
  have hvol : volume (Icc (x - r) (x + r)) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hB, hvol] at hr1
  have hb0 : ENNReal.ofReal (2 * r) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith [hr2.1]
  have hm : ENNReal.ofReal (1 - η) * ENNReal.ofReal (2 * r) < volume (A ∩ Icc (x - r) (x + r)) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hb0) (Or.inl ENNReal.ofReal_ne_top)).mp hr1
  have hsplit := measure_inter_add_sdiff (Icc (x - r) (x + r)) hA (μ := volume)
  rw [inter_comm, hvol] at hsplit
  have hsum : ENNReal.ofReal (η * (2 * r)) + ENNReal.ofReal (1 - η) * ENNReal.ofReal (2 * r) =
      ENNReal.ofReal (2 * r) := by
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by nlinarith [hr2.1])
      (mul_nonneg (by linarith) (by linarith [hr2.1]))]
    congr 1
    ring
  have hfin : ENNReal.ofReal (1 - η) * ENNReal.ofReal (2 * r) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h2r : x + r - (x - r) = 2 * r := by ring
  rw [h2r]
  refine ENNReal.le_of_add_le_add_right hfin ?_
  calc volume (Icc (x - r) (x + r) \ A) + ENNReal.ofReal (1 - η) * ENNReal.ofReal (2 * r)
      ≤ volume (Icc (x - r) (x + r) \ A) + volume (A ∩ Icc (x - r) (x + r)) :=
        add_le_add le_rfl hm.le
    _ = ENNReal.ofReal (2 * r) := by rw [add_comm]; exact hsplit
    _ = ENNReal.ofReal (η * (2 * r)) + ENNReal.ofReal (1 - η) * ENNReal.ofReal (2 * r) :=
        hsum.symm

/-- Under the expansion, distortion and invariance data, a measurable set of positive measure has,
for every `ε > 0`, an interval of length in `[L, K L]` with defect `< ε`. -/
theorem exists_Icc_long_small_defect {A : Set ℝ} {ι : Type*} (F : ι → ℝ → ℝ) {K : ℝ≥0}
    {θ lam L : ℝ} (hθ : 0 ≤ θ) (hlam : 1 < lam) (hL : 0 < L) (hmono : ∀ j, Monotone (F j))
    (hlip : ∀ j, LipschitzWith K (F j))
    (hdist : ∀ j u x y v, u ≤ x → x ≤ y → y ≤ v →
      (F j y - F j x) * (v - u) ≤ Real.exp (θ * (v - u)) * (F j v - F j u) * (y - x))
    (hexp : ∀ u v, u < v → v - u < L → ∃ j, lam * (v - u) ≤ F j v - F j u)
    (hinv : ∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A)) (hA : MeasurableSet A) (hpos : volume A ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b, L ≤ b - a ∧ b - a ≤ K * L ∧ volume (Icc a b \ A) < ENNReal.ofReal ε := by
  have hlam0 : 0 < lam - 1 := by linarith
  have hK1 : (1 : ℝ) ≤ K := by
    obtain ⟨j, hj⟩ := hexp 0 (L / 2) (by linarith) (by linarith)
    have h := (hlip j).dist_le_mul (L / 2) 0
    have hl : 0 < F j (L / 2) - F j 0 := by nlinarith
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos hl, sub_zero, abs_of_pos (by linarith)] at h
    nlinarith
  set Q : ℝ := Real.exp (θ * (K * L) / (lam - 1)) * (K * L) with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (Real.exp_pos _).le (by nlinarith)
  set η : ℝ := ε / (Q + ε) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  have hη1 : η ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hQη : Q * η < ε := by
    rw [hη, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨u, v, huv, hvL, hdef0⟩ := exists_Icc_short_small_defect hA hpos hη0 hη1 hL
  have hpos0 : 0 < v - u := sub_pos.mpr huv
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L / (v - u)) hlam
  have hLn : L ≤ lam ^ n * (v - u) := ((div_lt_iff₀ hpos0).mp hn).le
  have hvK : v - u ≤ K * L := by nlinarith
  obtain ⟨a, b, hab1, hab2, hdef⟩ :=
    defect_chain F hθ hlam hmono hlip hdist hexp hinv n u v huv hvK hLn
  refine ⟨a, b, hab1, hab2, ?_⟩
  have hb : 0 ≤ b - a := by linarith
  have hfac0 : 0 ≤ Real.exp (θ * ((b - a) - (v - u)) / (lam - 1)) * ((b - a) / (v - u)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg hb hpos0.le)
  have hreal : Real.exp (θ * ((b - a) - (v - u)) / (lam - 1)) * ((b - a) / (v - u)) *
      (η * (v - u)) ≤ Q * η := by
    have h1 : Real.exp (θ * ((b - a) - (v - u)) / (lam - 1)) ≤
        Real.exp (θ * (K * L) / (lam - 1)) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hlam0.le)
      exact mul_le_mul_of_nonneg_left (by linarith) hθ
    have h2 : Real.exp (θ * ((b - a) - (v - u)) / (lam - 1)) * ((b - a) / (v - u)) *
        (η * (v - u)) = Real.exp (θ * ((b - a) - (v - u)) / (lam - 1)) * (b - a) * η := by
      field_simp
    rw [h2, hQ]
    have h3 : Real.exp (θ * ((b - a) - (v - u)) / (lam - 1)) * (b - a) ≤
        Real.exp (θ * (K * L) / (lam - 1)) * (K * L) :=
      mul_le_mul h1 hab2 hb (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right h3 hη0.le
  calc volume (Icc a b \ A)
      ≤ ENNReal.ofReal (Real.exp (θ * ((b - a) - (v - u)) / (lam - 1)) * ((b - a) / (v - u))) *
          volume (Icc u v \ A) := hdef
    _ ≤ ENNReal.ofReal (Real.exp (θ * ((b - a) - (v - u)) / (lam - 1)) * ((b - a) / (v - u))) *
          ENNReal.ofReal (η * (v - u)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (θ * ((b - a) - (v - u)) / (lam - 1)) * ((b - a) / (v - u)) *
          (η * (v - u))) := (ENNReal.ofReal_mul hfac0).symm
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (lt_of_le_of_lt hreal hQη)

/-- Under (5.8) the set `A` has positive measure. -/
theorem volume_ne_zero_of_antiperiodic {A : Set ℝ} {κ : ℝ}
    (hanti : ∀ᵐ t, (t + κ ∈ A ↔ t ∉ A)) : volume A ≠ 0 := by
  intro h0
  have hpre : volume ((fun t => t + κ) ⁻¹' A) = 0 := by
    rw [measure_preimage_add_right]
    exact h0
  have huniv : volume (univ : Set ℝ) = 0 := by
    refine measure_mono_null (fun t _ => ?_)
      (measure_union_null (measure_union_null h0 hpre) (ae_iff.mp hanti))
    by_cases htA : t ∈ A
    · exact Or.inl (Or.inl htA)
    · by_cases h : t + κ ∈ A
      · exact Or.inl (Or.inr h)
      · exact Or.inr (by simp [htA, h])
  rw [Real.volume_univ] at huniv
  exact ENNReal.top_ne_zero huniv

/-- The analytic core of Lemma 5.5: no measurable `A` satisfies (5.8) and is invariant under maps
with the displacement bounds (5.10) (`C < L`), slope distortion and expansion on intervals shorter
than `L`. Invariance is used for each single map, so no invariance under the group of words is
needed. -/
theorem binary_dynamics_false {A : Set ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hanti : ∀ᵐ t, (t + κ ∈ A ↔ t ∉ A)) (hA : MeasurableSet A) {ι : Type*} (F : ι → ℝ → ℝ)
    {K : ℝ≥0} {c C L θ lam : ℝ} (hc : 0 < c) (hCL : C < L) (hθ : 0 ≤ θ) (hlam : 1 < lam)
    (hmono : ∀ j, Monotone (F j)) (hlip : ∀ j, LipschitzWith K (F j))
    (hdist : ∀ j u x y v, u ≤ x → x ≤ y → y ≤ v →
      (F j y - F j x) * (v - u) ≤ Real.exp (θ * (v - u)) * (F j v - F j u) * (y - x))
    (hexp : ∀ u v, u < v → v - u < L → ∃ j, lam * (v - u) ≤ F j v - F j u)
    (hinv : ∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A))
    (hhi : ∀ t, ∃ j, t + c ≤ F j t) (hlo : ∀ j t, F j t ≤ t + C) : False := by
  have hL : 0 < L := by
    obtain ⟨j, hj⟩ := hhi 0
    linarith [hlo j 0]
  set n : ℕ := ⌈2 * κ / c⌉₊
  set P : ℝ := (1 + (K : ℝ)) ^ n with hP
  have hP0 : 0 < P := pow_pos (by linarith [K.2]) n
  set ε : ℝ := κ / (2 * P) with hε
  have hε0 : 0 < ε := div_pos hκ (by linarith)
  obtain ⟨a, b, hab, -, hsmall⟩ := exists_Icc_long_small_defect F hθ hlam hL hmono hlip hdist
    hexp hinv hA (volume_ne_zero_of_antiperiodic hanti) hε0
  have hlow := defect_lower_bound hκ hanti F hc hCL hlip hinv hhi hlo hab
  have h1K : (1 + (K : ℝ≥0∞)) = ENNReal.ofReal (1 + (K : ℝ)) := by
    rw [ENNReal.ofReal_add zero_le_one K.coe_nonneg]
    simp
  have hcoef : 2 * (1 + (K : ℝ≥0∞)) ^ n = ENNReal.ofReal (2 * P) := by
    rw [hP, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by linarith [K.2]), h1K]
    norm_num
  rw [hcoef] at hlow
  have hne : ENNReal.ofReal (2 * P) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hlt := ENNReal.mul_lt_mul_left hne ENNReal.ofReal_ne_top hsmall
  rw [← ENNReal.ofReal_mul (by linarith)] at hlt
  have hκeq : ε * (2 * P) = κ := by
    rw [hε]
    field_simp
  rw [hκeq] at hlt
  rw [mul_comm] at hlow
  exact lt_irrefl _ (lt_of_le_of_lt hlow hlt)

/-- The sine maps of the witness: `t ↦ t + 1/2 + sin (t − s) / 4`. -/
noncomputable def sineMap (s t : ℝ) : ℝ := t + 1 / 2 + Real.sin (t - s) / 4

theorem sineMap_sub (s x y : ℝ) :
    sineMap s y - sineMap s x = (y - x) + (Real.sin (y - s) - Real.sin (x - s)) / 4 := by
  unfold sineMap
  ring

theorem abs_sin_sub_sin_shift (s x y : ℝ) :
    |Real.sin (y - s) - Real.sin (x - s)| ≤ |y - x| := by
  have h := Real.abs_sin_sub_sin_le (y - s) (x - s)
  rwa [show y - s - (x - s) = y - x by ring] at h

theorem sineMap_monotone (s : ℝ) : Monotone (sineMap s) := by
  intro x y hxy
  have h := abs_sin_sub_sin_shift s x y
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  have h2 := neg_abs_le (Real.sin (y - s) - Real.sin (x - s))
  have h3 := sineMap_sub s x y
  linarith

theorem sineMap_lipschitz (s : ℝ) : LipschitzWith (5 / 4) (sineMap s) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, sineMap_sub s y x]
  have h := abs_sin_sub_sin_shift s y x
  calc |(x - y) + (Real.sin (x - s) - Real.sin (y - s)) / 4|
      ≤ |x - y| + |Real.sin (x - s) - Real.sin (y - s)| / 4 := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ ((5 / 4 : ℝ≥0) : ℝ) * |x - y| := by
        push_cast
        linarith

theorem sineMap_hasDerivAt (s t : ℝ) :
    HasDerivAt (sineMap s) (1 + Real.cos (t - s) / 4) t := by
  have h := ((hasDerivAt_id' t).add_const (1 / 2 : ℝ)).add
    (((hasDerivAt_id' t).sub_const s).sin.div_const 4)
  exact h.congr_deriv (by ring)

/-- Mean value form: the slope of `sineMap s` on `[x, y]` is `1 + cos (ξ − s) / 4` at some
`ξ ∈ (x, y)`. -/
theorem sineMap_slope (s : ℝ) {x y : ℝ} (hxy : x < y) :
    ∃ ξ ∈ Ioo x y, sineMap s y - sineMap s x = (1 + Real.cos (ξ - s) / 4) * (y - x) := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (sineMap s) (fun t => 1 + Real.cos (t - s) / 4)
    hxy (fun t _ => (sineMap_hasDerivAt s t).continuousAt.continuousWithinAt)
    (fun t _ => sineMap_hasDerivAt s t)
  refine ⟨ξ, hξ, ?_⟩
  rw [h]
  field_simp [(sub_pos.mpr hxy).ne']

theorem sineMap_distortion (s u x y v : ℝ) (hux : u ≤ x) (hxy : x ≤ y) (hyv : y ≤ v) :
    (sineMap s y - sineMap s x) * (v - u) ≤
      Real.exp (1 / 3 * (v - u)) * (sineMap s v - sineMap s u) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have huv : u < v := by linarith
  obtain ⟨ξ, hξ, hξe⟩ := sineMap_slope s hlt
  obtain ⟨ζ, hζ, hζe⟩ := sineMap_slope s huv
  rw [hξe, hζe]
  have hcos := Real.abs_cos_sub_cos_le (ξ - s) (ζ - s)
  rw [show ξ - s - (ζ - s) = ξ - ζ by ring] at hcos
  have hξζ : |ξ - ζ| ≤ v - u := by
    rw [abs_le]
    constructor <;> linarith [hξ.1, hξ.2, hζ.1, hζ.2]
  have hc1 := (abs_le.mp (hcos.trans hξζ)).2
  have hcz := Real.neg_one_le_cos (ζ - s)
  have hexp := Real.add_one_le_exp (1 / 3 * (v - u))
  have hvu : 0 ≤ v - u := by linarith
  have hyx : 0 ≤ y - x := by linarith
  have hkey : 1 + Real.cos (ξ - s) / 4 ≤
      Real.exp (1 / 3 * (v - u)) * (1 + Real.cos (ζ - s) / 4) := by
    have hb : 0 ≤ 1 + Real.cos (ζ - s) / 4 := by linarith
    calc 1 + Real.cos (ξ - s) / 4
        ≤ (1 / 3 * (v - u) + 1) * (1 + Real.cos (ζ - s) / 4) := by nlinarith
      _ ≤ Real.exp (1 / 3 * (v - u)) * (1 + Real.cos (ζ - s) / 4) :=
        mul_le_mul_of_nonneg_right hexp hb
  calc (1 + Real.cos (ξ - s) / 4) * (y - x) * (v - u)
      = ((y - x) * (v - u)) * (1 + Real.cos (ξ - s) / 4) := by ring
    _ ≤ ((y - x) * (v - u)) * (Real.exp (1 / 3 * (v - u)) * (1 + Real.cos (ζ - s) / 4)) :=
        mul_le_mul_of_nonneg_left hkey (mul_nonneg hyx hvu)
    _ = Real.exp (1 / 3 * (v - u)) * ((1 + Real.cos (ζ - s) / 4) * (v - u)) * (y - x) := by ring

theorem sineMap_expansion (u v : ℝ) (huv : u < v) (hv1 : v - u < 1) :
    9 / 8 * (v - u) ≤ sineMap ((u + v) / 2) v - sineMap ((u + v) / 2) u := by
  rw [sineMap_sub, show v - (u + v) / 2 = (v - u) / 2 by ring,
    show u - (u + v) / 2 = -((v - u) / 2) by ring, Real.sin_neg]
  set h := (v - u) / 2 with hdef
  have hh : 0 < h := by linarith
  have hh1 : h < 1 / 2 := by linarith
  have hs := Real.sin_gt_sub_cube hh
  have hc : h ^ 3 ≤ h := by nlinarith [mul_pos hh hh]
  linarith

/-- All data of `binary_dynamics_false` except the antiperiodicity (5.8) have a model: the whole
line with the maps `sineMap s`, `s ∈ ℝ` (`K = 5/4`, `θ = 1/3`, `λ = 9/8`, `L = 1`,
`c = 1/4`, `C = 3/4`). The same model satisfies all data of `exists_Icc_long_small_defect`. -/
theorem binary_dynamics_data_satisfiable_but_antiperiodicity :
    ∃ (A : Set ℝ) (F : ℝ → ℝ → ℝ), MeasurableSet A ∧ volume A ≠ 0 ∧
      (∀ j, Monotone (F j)) ∧ (∀ j, LipschitzWith (5 / 4) (F j)) ∧
      (∀ j u x y v, u ≤ x → x ≤ y → y ≤ v →
        (F j y - F j x) * (v - u) ≤ Real.exp (1 / 3 * (v - u)) * (F j v - F j u) * (y - x)) ∧
      (∀ u v, u < v → v - u < 1 → ∃ j, 9 / 8 * (v - u) ≤ F j v - F j u) ∧
      (∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A)) ∧
      (∀ t, ∃ j, t + 1 / 4 ≤ F j t) ∧ (∀ j t, F j t ≤ t + 3 / 4) := by
  refine ⟨univ, sineMap, MeasurableSet.univ, by simp, sineMap_monotone,
    sineMap_lipschitz, sineMap_distortion, fun u v huv hv1 => ⟨(u + v) / 2,
      sineMap_expansion u v huv hv1⟩, fun _ => Filter.Eventually.of_forall fun _ => by simp,
    fun t => ⟨0, ?_⟩, fun s t => ?_⟩
  · have := Real.neg_one_le_sin (t - 0)
    unfold sineMap
    linarith
  · have := Real.sin_le_one (t - s)
    unfold sineMap
    linarith

/-- All data of `binary_dynamics_false` except the expansion have a model: alternating unit
intervals `{t | ⌊t⌋ even}` with `κ = 1` and the shift by two (`K = 1`, `θ = 0`, `c = C = 2`,
`L = 3`). -/
theorem binary_dynamics_data_satisfiable_but_expansion :
    ∃ (A : Set ℝ) (F : Unit → ℝ → ℝ), (∀ᵐ t, (t + 1 ∈ A ↔ t ∉ A)) ∧ MeasurableSet A ∧
      (∀ j, Monotone (F j)) ∧ (∀ j, LipschitzWith 1 (F j)) ∧
      (∀ j u x y v, u ≤ x → x ≤ y → y ≤ v →
        (F j y - F j x) * (v - u) ≤ Real.exp (0 * (v - u)) * (F j v - F j u) * (y - x)) ∧
      (∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A)) ∧
      (∀ t, ∃ j, t + 2 ≤ F j t) ∧ (∀ j t, F j t ≤ t + 2) := by
  refine ⟨{t | Even ⌊t⌋}, fun _ t => t + 2, ?_, ?_, fun _ x y hxy => by simpa using hxy,
    fun _ => ?_, fun _ u x y v _ _ _ => le_of_eq (by simp; ring), fun _ => ?_,
    fun t => ⟨(), le_rfl⟩, fun _ t => le_rfl⟩
  · refine Filter.Eventually.of_forall fun t => ?_
    simp [Int.floor_add_one]
  · exact Int.measurable_floor (MeasurableSet.of_discrete (s := {n : ℤ | Even n}))
  · exact LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]
  · refine Filter.Eventually.of_forall fun t => ?_
    have h2 : t + 2 = t + ((2 : ℤ) : ℝ) := by norm_num
    simp only [Set.mem_ofPred_eq, h2, Int.floor_add_intCast]
    simp

end HadwigerNelsonSeven
