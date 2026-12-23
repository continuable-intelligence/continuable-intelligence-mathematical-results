import Mathlib

set_option autoImplicit false

/-!
# The last step of Lemma 5.5: extending a conull interval

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.3, proof of
Lemma 5.5, paragraph "Extending a conull interval":

> Suppose `A` is conull on `[a, b]`, with `b − a ≥ L`. By the first inequality in (5.10), choose
> `j` so that `Fj(b) ≥ b + c0 d`. The image `Fj([a, b])` is also conull in `A`. Moreover,
> `Fj(a) ≤ a + C0 d < a + L ≤ b`. Thus this image overlaps `[a, b]`, and their union contains
> `[a, Fj(b)]`, on which `A` is conull. Its right endpoint has advanced by at least `c0 d`.

Here the maps `F j` and the set `A` are data. The relations used are those the source proves for
the six maps `Fj` and the set `A = {s_x = 1}` of a binary centre: `A` is invariant under every
`F j` modulo null sets (`s_x ∘ Fj = s_x` a.e.); every `F j` is continuous and maps null sets to
null sets (in the quantitative form: is `K`-Lipschitz, `K = 3/2` in the source); the displacement
bounds of (5.10), `max_j (F j t − t) ≥ c` and `F j t − t ≤ C`, with `C < L`; and the
antiperiodicity (5.8), `s_x(t + κ) = −s_x(t)` a.e., read as `t + κ ∈ A ↔ t ∉ A` a.e.

The source ends with periodicity and the measure `π` of `A` in a period; here the contradiction is
taken from (5.8) directly: `A` cannot be conull on an interval of length `2κ`
(`not_conull_Icc_of_antiperiodic`).

- `conull_Icc_extend`, `no_conull_interval`: the step of the source, iterated
  `⌈2κ / c⌉` times (a closed-form count), and the contradiction.
- `defect_lower_bound` (quantitative form, no compactness): for `K`-Lipschitz maps, every interval
  of length at least `L` has defect `|[a, b] \ A| ≥ κ / (2 (1 + K) ^ ⌈2κ / c⌉)`. With it the
  limit-interval step of the source (a subsequence of intervals `J_n` converging to `J`) is not
  needed: one interval of length at least `L` with a smaller defect is a contradiction.
- `no_conull_interval_data_satisfiable`, `conull_interval_data_satisfiable`,
  `defect_lower_bound_data_satisfiable`: the data are not vacuous (the alternating set
  `{t | ⌊t⌋ even}` with the shift by two satisfies all relations except the conull interval;
  the whole line with the same shift satisfies all except the antiperiodicity).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Set

/-- The image interval is conull: if `A` is conull on `[a, b]` and invariant under a continuous
map `f` that maps null sets to null sets, then `A` is conull on `[f a, f b]`. -/
theorem conull_Icc_image {A : Set ℝ} {f : ℝ → ℝ} (hcont : Continuous f)
    (hnull : ∀ N : Set ℝ, volume N = 0 → volume (f '' N) = 0)
    (hinv : ∀ᵐ t, (f t ∈ A ↔ t ∈ A)) {a b : ℝ} (hle : a ≤ b)
    (hA : ∀ᵐ t, t ∈ Icc a b → t ∈ A) :
    ∀ᵐ u, u ∈ Icc (f a) (f b) → u ∈ A := by
  have h1 : volume {t | ¬ (t ∈ Icc a b → t ∈ A)} = 0 := ae_iff.mp hA
  have h2 : volume {t | ¬ (f t ∈ A ↔ t ∈ A)} = 0 := ae_iff.mp hinv
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_union_null (hnull _ h1) (hnull _ h2))
  intro u hu
  simp only [Set.mem_ofPred_eq, Classical.not_imp] at hu
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hle hcont.continuousOn hu1
  by_cases htA : t ∈ A
  · exact Or.inr ⟨t, by simp [htA, hu2], rfl⟩
  · exact Or.inl ⟨t, by simpa [htA] using ht, rfl⟩

/-- The step of the source iterated `n` times: the conull interval `[a, b]` extends to `[a, b']`
with `b' ≥ b + n c`. -/
theorem conull_Icc_extend {A : Set ℝ} {ι : Type*} (F : ι → ℝ → ℝ) {c C L : ℝ} (hc : 0 < c)
    (hCL : C < L) (hcont : ∀ j, Continuous (F j))
    (hnull : ∀ j (N : Set ℝ), volume N = 0 → volume (F j '' N) = 0)
    (hinv : ∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A))
    (hhi : ∀ t, ∃ j, t + c ≤ F j t) (hlo : ∀ j t, F j t ≤ t + C)
    {a b : ℝ} (hab : L ≤ b - a) (hA : ∀ᵐ t, t ∈ Icc a b → t ∈ A) (n : ℕ) :
    ∃ b', b + n * c ≤ b' ∧ ∀ᵐ t, t ∈ Icc a b' → t ∈ A := by
  induction n with
  | zero => exact ⟨b, by simp, hA⟩
  | succ n ih =>
    obtain ⟨b', hb', hA'⟩ := ih
    obtain ⟨j, hj⟩ := hhi b'
    have hcC : c ≤ C := by linarith [hlo j b']
    have hnc : (0 : ℝ) ≤ n * c := mul_nonneg (Nat.cast_nonneg n) hc.le
    have hab' : a ≤ b' := by linarith
    have hFa : F j a ≤ b' := by linarith [hlo j a]
    have himg := conull_Icc_image (hcont j) (hnull j) (hinv j) hab' hA'
    refine ⟨F j b', by push_cast; linarith, ?_⟩
    filter_upwards [hA', himg] with t h1 h2 ht
    by_cases htb : t ≤ b'
    · exact h1 ⟨ht.1, htb⟩
    · exact h2 ⟨by linarith, ht.2⟩

/-- Under (5.8), `A` is not conull on an interval of length `2κ`. -/
theorem not_conull_Icc_of_antiperiodic {A : Set ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hanti : ∀ᵐ t, (t + κ ∈ A ↔ t ∉ A)) (a : ℝ)
    (hA : ∀ᵐ t, t ∈ Icc a (a + 2 * κ) → t ∈ A) : False := by
  have hshift : ∀ᵐ t, t + κ ∈ Icc a (a + 2 * κ) → t + κ ∈ A :=
    (measurePreserving_add_right volume κ).quasiMeasurePreserving.ae hA
  have hJ : ∀ᵐ t, t ∉ Icc a (a + κ) := by
    filter_upwards [hA, hshift, hanti] with t h1 h2 h3 ht
    have hta : t ∈ A := h1 ⟨ht.1, by linarith [ht.2]⟩
    have htk : t + κ ∈ A := h2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (h3.mp htk) hta
  have h0 : volume (Icc a (a + κ)) = 0 :=
    measure_mono_null (fun t ht => not_not.mpr ht) (ae_iff.mp hJ)
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- Last step of Lemma 5.5: under (5.8), invariance and the displacement bounds (5.10), `A` is
conull on no interval of length at least `L`. -/
theorem no_conull_interval {A : Set ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hanti : ∀ᵐ t, (t + κ ∈ A ↔ t ∉ A)) {ι : Type*} (F : ι → ℝ → ℝ) {c C L : ℝ}
    (hc : 0 < c) (hCL : C < L) (hcont : ∀ j, Continuous (F j))
    (hnull : ∀ j (N : Set ℝ), volume N = 0 → volume (F j '' N) = 0)
    (hinv : ∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A))
    (hhi : ∀ t, ∃ j, t + c ≤ F j t) (hlo : ∀ j t, F j t ≤ t + C)
    {a b : ℝ} (hab : L ≤ b - a) (hA : ∀ᵐ t, t ∈ Icc a b → t ∈ A) : False := by
  obtain ⟨b', hb', hA'⟩ :=
    conull_Icc_extend F hc hCL hcont hnull hinv hhi hlo hab hA ⌈2 * κ / c⌉₊
  have hn : 2 * κ ≤ ⌈2 * κ / c⌉₊ * c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  obtain ⟨j, hj⟩ := hhi 0
  have hL : 0 < L := by linarith [hlo j 0]
  refine not_conull_Icc_of_antiperiodic hκ hanti a ?_
  filter_upwards [hA'] with t h ht
  exact h ⟨ht.1, by linarith [ht.2]⟩

/-- The data of `no_conull_interval` other than the conull interval have a model: the alternating
set `{t | ⌊t⌋ even}` with `κ = 1` and the shift by two. -/
theorem no_conull_interval_data_satisfiable :
    ∃ (A : Set ℝ) (F : Unit → ℝ → ℝ),
      (∀ᵐ t, (t + 1 ∈ A ↔ t ∉ A)) ∧ (∀ j, Continuous (F j)) ∧
      (∀ j (N : Set ℝ), volume N = 0 → volume (F j '' N) = 0) ∧
      (∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A)) ∧ (∀ t, ∃ j, t + 2 ≤ F j t) ∧
      (∀ j t, F j t ≤ t + 2) := by
  refine ⟨{t | Even ⌊t⌋}, fun _ t => t + 2, ?_, fun _ => by fun_prop, ?_, ?_,
    fun t => ⟨(), le_rfl⟩, fun _ t => le_rfl⟩
  · refine Filter.Eventually.of_forall fun t => ?_
    simp [Int.floor_add_one]
  · intro _ N hN
    rw [image_add_right, measure_preimage_add_right]
    exact hN
  · intro _
    refine Filter.Eventually.of_forall fun t => ?_
    have h2 : t + 2 = t + ((2 : ℤ) : ℝ) := by norm_num
    simp only [Set.mem_ofPred_eq, h2, Int.floor_add_intCast]
    simp

/-- The data of `no_conull_interval` other than the antiperiodicity, with a conull interval. -/
theorem conull_interval_data_satisfiable :
    ∃ (A : Set ℝ) (F : Unit → ℝ → ℝ),
      (∀ j, Continuous (F j)) ∧
      (∀ j (N : Set ℝ), volume N = 0 → volume (F j '' N) = 0) ∧
      (∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A)) ∧ (∀ t, ∃ j, t + 2 ≤ F j t) ∧
      (∀ j t, F j t ≤ t + 2) ∧ (∀ᵐ t, t ∈ Icc (0 : ℝ) 3 → t ∈ A) := by
  refine ⟨univ, fun _ t => t + 2, fun _ => by fun_prop, ?_, fun _ => by simp,
    fun t => ⟨(), le_rfl⟩, fun _ t => le_rfl, by simp⟩
  intro _ N hN
  rw [image_add_right, measure_preimage_add_right]
  exact hN

open scoped NNReal ENNReal

/-- A `K`-Lipschitz map of the line multiplies outer Lebesgue measure by at most `K`. -/
theorem volume_image_le_of_lipschitz {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f)
    (S : Set ℝ) : volume (f '' S) ≤ K * volume S := by
  have h := hf.hausdorffMeasure_image_le zero_le_one S
  rwa [hausdorffMeasure_real, ENNReal.rpow_one] at h

/-- Quantitative image step: the defect of `[f a, f b]` is at most `K` times that of `[a, b]`. -/
theorem defect_Icc_image {A : Set ℝ} {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f)
    (hinv : ∀ᵐ t, (f t ∈ A ↔ t ∈ A)) {a b : ℝ} (hle : a ≤ b) :
    volume (Icc (f a) (f b) \ A) ≤ K * volume (Icc a b \ A) := by
  set N : Set ℝ := {t | ¬ (f t ∈ A ↔ t ∈ A)} with hNdef
  have hN : volume (f '' N) = 0 := by
    have h := volume_image_le_of_lipschitz hf N
    rw [ae_iff.mp hinv, mul_zero] at h
    exact nonpos_iff_eq_zero.mp h
  calc volume (Icc (f a) (f b) \ A)
      ≤ volume (f '' (Icc a b \ A) ∪ f '' N) := by
        refine measure_mono ?_
        rintro u ⟨hu1, hu2⟩
        obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hle hf.continuous.continuousOn hu1
        by_cases htA : t ∈ A
        · exact Or.inr ⟨t, by simp [hNdef, htA, hu2], rfl⟩
        · exact Or.inl ⟨t, ⟨ht, htA⟩, rfl⟩
    _ ≤ volume (f '' (Icc a b \ A)) + volume (f '' N) := measure_union_le _ _
    _ ≤ K * volume (Icc a b \ A) := by
        rw [hN, add_zero]
        exact volume_image_le_of_lipschitz hf _

/-- Quantitative extension: after `n` steps the defect grows at most by `(1 + K) ^ n`. -/
theorem defect_Icc_extend {A : Set ℝ} {ι : Type*} (F : ι → ℝ → ℝ) {K : ℝ≥0} {c C L : ℝ}
    (hc : 0 < c) (hCL : C < L) (hlip : ∀ j, LipschitzWith K (F j))
    (hinv : ∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A))
    (hhi : ∀ t, ∃ j, t + c ≤ F j t) (hlo : ∀ j t, F j t ≤ t + C)
    {a b : ℝ} (hab : L ≤ b - a) (n : ℕ) :
    ∃ b', b + n * c ≤ b' ∧
      volume (Icc a b' \ A) ≤ (1 + (K : ℝ≥0∞)) ^ n * volume (Icc a b \ A) := by
  induction n with
  | zero => exact ⟨b, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨b', hb', hA'⟩ := ih
    obtain ⟨j, hj⟩ := hhi b'
    have hcC : c ≤ C := by linarith [hlo j b']
    have hnc : (0 : ℝ) ≤ n * c := mul_nonneg (Nat.cast_nonneg n) hc.le
    have hab' : a ≤ b' := by linarith
    have hFa : F j a ≤ b' := by linarith [hlo j a]
    have himg := defect_Icc_image (hlip j) (hinv j) hab'
    refine ⟨F j b', by push_cast; linarith, ?_⟩
    calc volume (Icc a (F j b') \ A)
        ≤ volume ((Icc a b' \ A) ∪ (Icc (F j a) (F j b') \ A)) := by
          refine measure_mono ?_
          rintro t ⟨ht, htA⟩
          by_cases htb : t ≤ b'
          · exact Or.inl ⟨⟨ht.1, htb⟩, htA⟩
          · exact Or.inr ⟨⟨by linarith, ht.2⟩, htA⟩
      _ ≤ volume (Icc a b' \ A) + K * volume (Icc a b' \ A) :=
          (measure_union_le _ _).trans (add_le_add le_rfl himg)
      _ = (1 + (K : ℝ≥0∞)) * volume (Icc a b' \ A) := by ring
      _ ≤ (1 + (K : ℝ≥0∞)) * ((1 + (K : ℝ≥0∞)) ^ n * volume (Icc a b \ A)) := by gcongr
      _ = (1 + (K : ℝ≥0∞)) ^ (n + 1) * volume (Icc a b \ A) := by ring

/-- Under (5.8), every interval of length `2κ` has defect at least `κ / 2`. -/
theorem antiperiodic_defect {A : Set ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hanti : ∀ᵐ t, (t + κ ∈ A ↔ t ∉ A)) (a : ℝ) :
    ENNReal.ofReal κ ≤ 2 * volume (Icc a (a + 2 * κ) \ A) := by
  set D : Set ℝ := Icc a (a + 2 * κ) \ A
  set N : Set ℝ := {t | ¬ (t + κ ∈ A ↔ t ∉ A)} with hNdef
  have hN : volume N = 0 := ae_iff.mp hanti
  have hpre : volume ((fun t => t + κ) ⁻¹' D) = volume D := measure_preimage_add_right _ _ _
  calc ENNReal.ofReal κ = volume (Icc a (a + κ)) := by rw [Real.volume_Icc]; congr 1; ring
    _ ≤ volume (D ∪ (fun t => t + κ) ⁻¹' D ∪ N) := by
        refine measure_mono ?_
        intro t ht
        by_cases htA : t ∈ A
        · by_cases hiff : (t + κ ∈ A ↔ t ∉ A)
          · exact Or.inl (Or.inr ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
              fun h => (hiff.mp h) htA⟩)
          · exact Or.inr hiff
        · exact Or.inl (Or.inl ⟨⟨ht.1, by linarith [ht.2]⟩, htA⟩)
    _ ≤ volume D + volume D + volume N :=
        (measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl hpre.le)) le_rfl)
    _ = 2 * volume D := by rw [hN, add_zero, two_mul]

/-- In quantitative form: under (5.8), invariance, `K`-Lipschitz maps and (5.10), every interval of
length at least `L` has defect at least `κ / (2 (1 + K) ^ ⌈2κ / c⌉)`. -/
theorem defect_lower_bound {A : Set ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hanti : ∀ᵐ t, (t + κ ∈ A ↔ t ∉ A)) {ι : Type*} (F : ι → ℝ → ℝ) {K : ℝ≥0} {c C L : ℝ}
    (hc : 0 < c) (hCL : C < L) (hlip : ∀ j, LipschitzWith K (F j))
    (hinv : ∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A))
    (hhi : ∀ t, ∃ j, t + c ≤ F j t) (hlo : ∀ j t, F j t ≤ t + C)
    {a b : ℝ} (hab : L ≤ b - a) :
    ENNReal.ofReal κ ≤ 2 * (1 + (K : ℝ≥0∞)) ^ ⌈2 * κ / c⌉₊ * volume (Icc a b \ A) := by
  obtain ⟨b', hb', hA'⟩ := defect_Icc_extend F hc hCL hlip hinv hhi hlo hab ⌈2 * κ / c⌉₊
  have hn : 2 * κ ≤ ⌈2 * κ / c⌉₊ * c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  obtain ⟨j, hj⟩ := hhi 0
  have hL : 0 < L := by linarith [hlo j 0]
  have hsub : Icc a (a + 2 * κ) \ A ⊆ Icc a b' \ A :=
    sdiff_subset_sdiff_left (Icc_subset_Icc le_rfl (by linarith))
  calc ENNReal.ofReal κ ≤ 2 * volume (Icc a (a + 2 * κ) \ A) := antiperiodic_defect hκ hanti a
    _ ≤ 2 * volume (Icc a b' \ A) := by gcongr
    _ ≤ 2 * ((1 + (K : ℝ≥0∞)) ^ ⌈2 * κ / c⌉₊ * volume (Icc a b \ A)) := by gcongr
    _ = 2 * (1 + (K : ℝ≥0∞)) ^ ⌈2 * κ / c⌉₊ * volume (Icc a b \ A) := by ring

/-- The data of `defect_lower_bound` have a model (alternating unit intervals, shift by two). -/
theorem defect_lower_bound_data_satisfiable :
    ∃ (A : Set ℝ) (F : Unit → ℝ → ℝ),
      (∀ᵐ t, (t + 1 ∈ A ↔ t ∉ A)) ∧ (∀ j, LipschitzWith 1 (F j)) ∧
      (∀ j, ∀ᵐ t, (F j t ∈ A ↔ t ∈ A)) ∧ (∀ t, ∃ j, t + 2 ≤ F j t) ∧
      (∀ j t, F j t ≤ t + 2) := by
  refine ⟨{t | Even ⌊t⌋}, fun _ t => t + 2, ?_, fun _ => ?_, fun _ => ?_,
    fun t => ⟨(), le_rfl⟩, fun _ t => le_rfl⟩
  · refine Filter.Eventually.of_forall fun t => ?_
    simp [Int.floor_add_one]
  · exact LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]
  · refine Filter.Eventually.of_forall fun t => ?_
    have h2 : t + 2 = t + ((2 : ℤ) : ℝ) := by norm_num
    simp only [Set.mem_ofPred_eq, h2, Int.floor_add_intCast]
    simp

end HadwigerNelsonSeven
