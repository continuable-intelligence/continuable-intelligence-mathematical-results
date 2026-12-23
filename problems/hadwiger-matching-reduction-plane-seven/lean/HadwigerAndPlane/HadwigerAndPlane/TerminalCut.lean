import Mathlib

set_option autoImplicit false

/-!
# Terminal cut

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026, Lemma
lem:terminal-cut, Section 3, caps eq:raw-law-caps) is read as literature and credited. The paper
proves the lemma by the residual-cut argument of max-flow/min-cut (Ford and Fulkerson); here the
same statement is proved by LP duality and level rounding. The claim's Lean is not read. All
parameters are arguments: a finite type `Ω`, weights `μ ≥ 0`, a finset `R` of pairs and caps
`A, B ≥ 0` (the paper's `A = M`, `B = 2 ^ (D N)`).

* `IsCappedLaw μ R A B σ`: `σ` is a probability law on `Ω × Ω` supported on `R` with
  `σ₁ ≤ A μ`, `σ₂ ≤ A μ`, `σ ≤ B μ ⊗ μ` pointwise.
* Dual certificate (Farkas): `exists_dual_certificate`, from
  `ProperCone.hyperplane_separation` (a compact convex set disjoint from the closed positive cone
  is strictly separated), applied to the image of the compact set of laws on `R` under the
  affine slack map `capSlack`; no closedness of an image cone is needed.
* Level rounding: `exists_level_cut` (averaging over the level `θ ∈ (0, 1)` by the integral of a
  finite sum of interval indicators; the integral of the cut weight is at most the certificate
  weight, so some level has weight below `1`).
* `terminal_cut`: `A μ(L₀) + A μ(R₀) + B μ²(E₀) < 1` and every pair of `R` has its first end in
  `L₀`, its second end in `R₀`, or lies in `E₀ ⊆ R`; `terminal_cut_paper`: the paper's form
  `μ(S) < 1 / A`, `μ²(E₀) < 1 / B` with `S = L₀ ∪ R₀`.
* `not_exists_cappedLaw_witness`: the hypothesis is satisfiable with `R` nonempty (fixed
  instance, a regression guard).
-/

namespace HadwigerAndPlane

open MeasureTheory Set

/-- On `(0, 1)` with Lebesgue measure, `{θ < a}` has measure at most `a` for `a ≥ 0`. -/
theorem real_Iio_le {a : ℝ} (ha : 0 ≤ a) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Iio a) ≤ a := by
  rw [measureReal_restrict_apply measurableSet_Iio]
  calc volume.real (Iio a ∩ Ioo 0 1) ≤ volume.real (Ioo 0 a) :=
        measureReal_mono (fun t ht => ⟨ht.2.1, ht.1⟩) measure_Ioo_lt_top.ne
    _ = a := by rw [Real.volume_real_Ioo_of_le ha]; ring

/-- On `(0, 1)` with Lebesgue measure, `{1 - b < θ}` has measure at most `b` for `b ≥ 0`. -/
theorem real_Ioi_le {b : ℝ} (hb : 0 ≤ b) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Ioi (1 - b)) ≤ b := by
  rw [measureReal_restrict_apply measurableSet_Ioi]
  calc volume.real (Ioi (1 - b) ∩ Ioo 0 1) ≤ volume.real (Ioo (1 - b) 1) :=
        measureReal_mono (fun t ht => ⟨ht.1, ht.2.2⟩) measure_Ioo_lt_top.ne
    _ = b := by rw [Real.volume_real_Ioo_of_le (by linarith)]; ring

/-- On `(0, 1)` with Lebesgue measure, `[a, 1 - b]` has measure at most `c` when `c ≥ 0` and
`a + b + c ≥ 1`. -/
theorem real_Icc_le {a b c : ℝ} (hc : 0 ≤ c) (h : 1 ≤ a + b + c) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Icc a (1 - b)) ≤ c := by
  rw [measureReal_restrict_apply measurableSet_Icc]
  by_cases hab : a ≤ 1 - b
  · calc volume.real (Icc a (1 - b) ∩ Ioo 0 1) ≤ volume.real (Icc a (1 - b)) :=
          measureReal_mono inter_subset_left measure_Icc_lt_top.ne
      _ = 1 - b - a := Real.volume_real_Icc_of_le hab
      _ ≤ c := by linarith
  · rw [Icc_eq_empty hab, empty_inter, measureReal_empty]
    exact hc

/-- Level rounding of a fractional cut: nonnegative potentials `α, β, γ` with
`α x + β y + γ (x, y) ≥ 1` on `R` and weight below `1` give a level `θ` whose integral cut
`{θ < α}`, `{1 - β < θ}`, `{p ∈ R | α p.1 ≤ θ ≤ 1 - β p.2}` has weight below `1`. -/
theorem exists_level_cut {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (R : Finset (Ω × Ω)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (α β : Ω → ℝ) (γ : Ω × Ω → ℝ) (hα : ∀ x, 0 ≤ α x) (hβ : ∀ y, 0 ≤ β y)
    (hγ : ∀ p, 0 ≤ γ p) (hcov : ∀ p ∈ R, 1 ≤ α p.1 + β p.2 + γ p)
    (hW : A * ∑ x, μ x * α x + A * ∑ y, μ y * β y + B * ∑ p ∈ R, μ p.1 * μ p.2 * γ p < 1) :
    ∃ θ : ℝ, A * ∑ x with θ < α x, μ x + A * ∑ y with 1 - β y < θ, μ y +
      B * ∑ p ∈ R with α p.1 ≤ θ ∧ θ ≤ 1 - β p.2, μ p.1 * μ p.2 < 1 := by
  classical
  by_contra! h
  set ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1) with hν
  let g : ℝ → ℝ := fun θ => ∑ x, (A * μ x) * (Iio (α x)).indicator 1 θ +
      ∑ y, (A * μ y) * (Ioi (1 - β y)).indicator 1 θ +
      ∑ p ∈ R, (B * (μ p.1 * μ p.2)) * (Icc (α p.1) (1 - β p.2)).indicator 1 θ
  have hg : ∀ θ, 1 ≤ g θ := by
    intro θ
    have := h θ
    simp only [g, Finset.sum_filter, Finset.mul_sum, Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi,
      Set.mem_Icc, Pi.one_apply, mul_ite, mul_one, mul_zero] at this ⊢
    exact this
  have hint : ∀ (c : ℝ) (S : Set ℝ), MeasurableSet S →
      Integrable (fun θ => c * S.indicator (1 : ℝ → ℝ) θ) ν := fun c S hS =>
    ((integrable_const (1 : ℝ)).indicator hS).const_mul c
  have h1 : Integrable (fun θ => ∑ x, (A * μ x) * (Iio (α x)).indicator (1 : ℝ → ℝ) θ) ν :=
    integrable_finsetSum _ fun x _ => hint _ _ measurableSet_Iio
  have h2 : Integrable (fun θ => ∑ y, (A * μ y) * (Ioi (1 - β y)).indicator (1 : ℝ → ℝ) θ) ν :=
    integrable_finsetSum _ fun y _ => hint _ _ measurableSet_Ioi
  have h3 : Integrable (fun θ => ∑ p ∈ R, (B * (μ p.1 * μ p.2)) *
      (Icc (α p.1) (1 - β p.2)).indicator (1 : ℝ → ℝ) θ) ν :=
    integrable_finsetSum _ fun p _ => hint _ _ measurableSet_Icc
  have h12 : Integrable (fun θ => ∑ x, (A * μ x) * (Iio (α x)).indicator (1 : ℝ → ℝ) θ +
      ∑ y, (A * μ y) * (Ioi (1 - β y)).indicator (1 : ℝ → ℝ) θ) ν := h1.add h2
  have hgi : Integrable g ν := h12.add h3
  have hup : ∫ θ, g θ ∂ν ≤ A * ∑ x, μ x * α x + A * ∑ y, μ y * β y +
      B * ∑ p ∈ R, μ p.1 * μ p.2 * γ p := by
    simp only [g]
    rw [integral_add h12 h3, integral_add h1 h2,
      integral_finsetSum _ fun x _ => hint _ _ measurableSet_Iio,
      integral_finsetSum _ fun y _ => hint _ _ measurableSet_Ioi,
      integral_finsetSum _ fun p _ => hint _ _ measurableSet_Icc]
    simp only [integral_const_mul, integral_indicator_one measurableSet_Iio,
      integral_indicator_one measurableSet_Ioi, integral_indicator_one measurableSet_Icc,
      Finset.mul_sum]
    refine add_le_add (add_le_add (Finset.sum_le_sum fun x _ => ?_)
      (Finset.sum_le_sum fun y _ => ?_)) (Finset.sum_le_sum fun p hp => ?_)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (real_Iio_le (hα x)) (hμ x)) hA
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (real_Ioi_le (hβ y)) (hμ y)) hA
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (real_Icc_le (hγ p) (hcov p hp)) (mul_nonneg (hμ _) (hμ _))) hB
  have hlow : 1 ≤ ∫ θ, g θ ∂ν := by
    have h1 : ∫ _θ, (1 : ℝ) ∂ν = 1 := by
      rw [integral_const, hν, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
        Real.volume_real_Ioo_of_le zero_le_one]
      simp
    rw [← h1]
    exact integral_mono (integrable_const 1) hgi hg
  linarith

/-- The caps of a law on pairs (preprint, display eq:raw-law-caps, Section 3, with `A = M`,
`B = 2 ^ (D N)`): `σ` is a probability law on `Ω × Ω` supported on `R`, with both marginals at most
`A μ` and `σ ≤ B μ ⊗ μ` pointwise. -/
def IsCappedLaw {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (R : Finset (Ω × Ω)) (A B : ℝ)
    (σ : Ω × Ω → ℝ) : Prop :=
  (∀ p, 0 ≤ σ p) ∧ (∀ p ∉ R, σ p = 0) ∧ ∑ p, σ p = 1 ∧
    (∀ x, ∑ y, σ (x, y) ≤ A * μ x) ∧ (∀ y, ∑ x, σ (x, y) ≤ A * μ y) ∧
    ∀ p, σ p ≤ B * (μ p.1 * μ p.2)

/-- The slacks of the three caps at `σ`, one coordinate per cap. -/
def capSlack {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (A B : ℝ) (σ : Ω × Ω → ℝ) :
    Ω ⊕ Ω ⊕ (Ω × Ω) → ℝ
  | .inl x => A * μ x - ∑ y, σ (x, y)
  | .inr (.inl y) => A * μ y - ∑ x, σ (x, y)
  | .inr (.inr p) => B * (μ p.1 * μ p.2) - σ p

/-- A constant divisor leaves a weighted sum. -/
theorem sum_mul_div_const {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (c : ℝ) :
    ∑ i ∈ s, u i * (v i / c) = (∑ i ∈ s, u i * v i) / c := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm

/-- Dual certificate (Farkas, through `ProperCone.hyperplane_separation` of mathlib: a compact
convex set disjoint from a closed cone is strictly separated). If no capped law is supported on a
nonempty `R`, there are nonnegative potentials `α, β` on the two copies of `Ω` and `γ` on pairs
with `α x + β y + γ (x, y) ≥ 1` on `R` and weight
`A ∑ μ α + A ∑ μ β + B ∑_R μ⊗μ γ < 1`. -/
theorem exists_dual_certificate {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (R : Finset (Ω × Ω)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : R.Nonempty)
    (h : ¬ ∃ σ, IsCappedLaw μ R A B σ) :
    ∃ (α β : Ω → ℝ) (γ : Ω × Ω → ℝ), (∀ x, 0 ≤ α x) ∧ (∀ y, 0 ≤ β y) ∧ (∀ p, 0 ≤ γ p) ∧
      (∀ p ∈ R, 1 ≤ α p.1 + β p.2 + γ p) ∧
      A * ∑ x, μ x * α x + A * ∑ y, μ y * β y + B * ∑ p ∈ R, μ p.1 * μ p.2 * γ p < 1 := by
  classical
  set P : Set (Ω × Ω → ℝ) := stdSimplex ℝ (Ω × Ω) ∩ {σ | ∀ p ∉ R, σ p = 0} with hP
  have hPc : IsCompact P := (isCompact_stdSimplex ℝ (Ω × Ω)).inter_right (by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply p) continuous_const)
  have hcont : Continuous (capSlack μ A B) := by
    refine continuous_pi fun i => ?_
    rcases i with x | y | p <;> simp only [capSlack] <;> fun_prop
  have hPconv : Convex ℝ P := (convex_stdSimplex ℝ _).inter (by
    intro σ hσ τ hτ a b _ _ _ p hp
    simp [hσ p hp, hτ p hp])
  have hKconv : Convex ℝ (capSlack μ A B '' P) := by
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ a b ha hb hab
    refine ⟨a • σ + b • τ, hPconv hσ hτ ha hb hab, ?_⟩
    funext i
    rcases i with x | y | p
    · simp only [capSlack, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      linear_combination (-(A * μ x)) * hab
    · simp only [capSlack, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      linear_combination (-(A * μ y)) * hab
    · simp only [capSlack, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(B * (μ p.1 * μ p.2))) * hab
  have hdisj : Disjoint (capSlack μ A B '' P)
      (ProperCone.positive ℝ (Ω ⊕ Ω ⊕ (Ω × Ω) → ℝ) : Set (Ω ⊕ Ω ⊕ (Ω × Ω) → ℝ)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨σ, ⟨⟨hσ0, hσ1⟩, hσR⟩, rfl⟩ hz
    have hz' : ∀ i, 0 ≤ capSlack μ A B σ i := fun i => hz i
    refine h ⟨σ, hσ0, hσR, hσ1, fun x => ?_, fun y => ?_, fun p => ?_⟩
    · have := hz' (.inl x); simp only [capSlack] at this; linarith
    · have := hz' (.inr (.inl y)); simp only [capSlack] at this; linarith
    · have := hz' (.inr (.inr p)); simp only [capSlack] at this; linarith
  obtain ⟨f, hfC, hfK⟩ := (ProperCone.positive ℝ (Ω ⊕ Ω ⊕ (Ω × Ω) → ℝ)).hyperplane_separation
    hKconv (hPc.image hcont) hdisj
  set c : Ω ⊕ Ω ⊕ (Ω × Ω) → ℝ := fun i => f (Pi.single i 1) with hc_def
  have hc : ∀ i, 0 ≤ c i := fun i =>
    hfC _ (ProperCone.mem_positive.2 (Pi.single_nonneg.2 zero_le_one))
  have hf : ∀ z : Ω ⊕ Ω ⊕ (Ω × Ω) → ℝ, f z = ∑ i, z i * c i := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : Pi.single i (z i) = z i • (Pi.single i (1 : ℝ) : Ω ⊕ Ω ⊕ (Ω × Ω) → ℝ) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [hs, map_smul, smul_eq_mul]
  set α : Ω → ℝ := fun x => c (.inl x)
  set β : Ω → ℝ := fun y => c (.inr (.inl y))
  set γ : Ω × Ω → ℝ := fun p => c (.inr (.inr p))
  set W0 : ℝ := ∑ x, (A * μ x) * α x + ∑ y, (A * μ y) * β y + ∑ q, (B * (μ q.1 * μ q.2)) * γ q
  have hW0 : 0 ≤ W0 := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> refine Finset.sum_nonneg fun i _ => ?_
    · exact mul_nonneg (mul_nonneg hA (hμ i)) (hc _)
    · exact mul_nonneg (mul_nonneg hA (hμ i)) (hc _)
    · exact mul_nonneg (mul_nonneg hB (mul_nonneg (hμ _) (hμ _))) (hc _)
  have key : ∀ p ∈ R, W0 < α p.1 + β p.2 + γ p := by
    intro p hp
    have hδ : (Pi.single p (1 : ℝ) : Ω × Ω → ℝ) ∈ P := by
      refine ⟨single_mem_stdSimplex ℝ p, fun q hq => ?_⟩
      have : q ≠ p := fun e => hq (e ▸ hp)
      simp [this]
    have hneg := hfK _ ⟨_, hδ, rfl⟩
    rw [hf, Fintype.sum_sum_type, Fintype.sum_sum_type] at hneg
    simp only [capSlack, sub_mul, Finset.sum_sub_distrib] at hneg
    have e1 : ∑ x, (∑ y, (Pi.single p (1 : ℝ) : Ω × Ω → ℝ) (x, y)) * c (.inl x) = α p.1 := by
      simp [Pi.single_apply, Prod.ext_iff, ite_and, α]
    have e2 : ∑ y, (∑ x, (Pi.single p (1 : ℝ) : Ω × Ω → ℝ) (x, y)) * c (.inr (.inl y)) =
        β p.2 := by
      simp [Pi.single_apply, Prod.ext_iff, ite_and, β]
    have e3 : ∑ q, (Pi.single p (1 : ℝ) : Ω × Ω → ℝ) q * c (.inr (.inr q)) = γ p := by
      simp [Pi.single_apply, γ]
    rw [e1, e2, e3] at hneg
    simp only [W0, α, β, γ]
    linarith
  set lam : ℝ := R.inf' hR (fun p => α p.1 + β p.2 + γ p) with hlam
  have hWlam : W0 < lam := (Finset.lt_inf'_iff hR).2 key
  have hlam0 : 0 < lam := lt_of_le_of_lt hW0 hWlam
  refine ⟨fun x => α x / lam, fun y => β y / lam, fun p => γ p / lam,
    fun x => div_nonneg (hc _) hlam0.le, fun y => div_nonneg (hc _) hlam0.le,
    fun p => div_nonneg (hc _) hlam0.le, fun p hp => ?_, ?_⟩
  · rw [← add_div, ← add_div, le_div_iff₀ hlam0, one_mul]
    exact Finset.inf'_le _ hp
  · rw [sum_mul_div_const, sum_mul_div_const, sum_mul_div_const]
    have hsub : ∑ p ∈ R, μ p.1 * μ p.2 * γ p ≤ ∑ q, μ q.1 * μ q.2 * γ q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun q _ _ =>
        mul_nonneg (mul_nonneg (hμ _) (hμ _)) (hc _)
    have hW0' : W0 = A * ∑ x, μ x * α x + A * ∑ y, μ y * β y + B * ∑ q, μ q.1 * μ q.2 * γ q := by
      simp only [W0, Finset.mul_sum]
      congr 1
      · congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have : A * ((∑ x, μ x * α x) / lam) + A * ((∑ y, μ y * β y) / lam) +
        B * ((∑ p ∈ R, μ p.1 * μ p.2 * γ p) / lam) =
        (A * ∑ x, μ x * α x + A * ∑ y, μ y * β y + B * ∑ p ∈ R, μ p.1 * μ p.2 * γ p) / lam := by
      ring
    rw [this, div_lt_one hlam0]
    nlinarith [mul_le_mul_of_nonneg_left hsub hB]

/-- **Terminal cut** (preprint, Lemma lem:terminal-cut, Section 3, in general form: `Ω`, `μ ≥ 0`,
`R`, `A, B ≥ 0` are arguments). If no capped law is supported on `R`, there are `L₀, R₀ ⊆ Ω` and
`E₀ ⊆ R` with `A μ(L₀) + A μ(R₀) + B μ²(E₀) < 1` such that every pair of `R` has its first end in
`L₀`, its second end in `R₀`, or lies in `E₀`. Proof: dual certificate by Farkas
(`exists_dual_certificate`), then level rounding (`exists_level_cut`), in place of the paper's
residual-cut argument. -/
theorem terminal_cut {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (R : Finset (Ω × Ω)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ¬ ∃ σ, IsCappedLaw μ R A B σ) :
    ∃ L₀ R₀ : Finset Ω, ∃ E₀ ⊆ R,
      A * ∑ x ∈ L₀, μ x + A * ∑ y ∈ R₀, μ y + B * ∑ p ∈ E₀, μ p.1 * μ p.2 < 1 ∧
      ∀ p ∈ R, p.1 ∈ L₀ ∨ p.2 ∈ R₀ ∨ p ∈ E₀ := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | hR
  · exact ⟨∅, ∅, ∅, subset_rfl, by simp, by simp⟩
  obtain ⟨α, β, γ, hα, hβ, hγ, hcov, hW⟩ := exists_dual_certificate μ hμ R hA hB hR h
  obtain ⟨θ, hθ⟩ := exists_level_cut μ hμ R hA hB α β γ hα hβ hγ hcov hW
  refine ⟨Finset.univ.filter (fun x => θ < α x), Finset.univ.filter (fun y => 1 - β y < θ),
    R.filter (fun p => α p.1 ≤ θ ∧ θ ≤ 1 - β p.2), Finset.filter_subset _ _, hθ, fun p hp => ?_⟩
  by_cases h1 : θ < α p.1
  · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
  by_cases h2 : 1 - β p.2 < θ
  · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩))
  exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨hp, not_lt.1 h1, not_lt.1 h2⟩))

/-- The form of lem:terminal-cut as the paper states it (Section 3, with `A = M`, `B = 2 ^ (D N)`):
for `A, B > 0` there are `S ⊆ Ω` and `E₀ ⊆ R` with `μ(S) < 1 / A`, `μ²(E₀) < 1 / B`, and every pair
of `R` has an end in `S` or lies in `E₀`. -/
theorem terminal_cut_paper {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (R : Finset (Ω × Ω)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ¬ ∃ σ, IsCappedLaw μ R A B σ) :
    ∃ S : Finset Ω, ∃ E₀ ⊆ R, ∑ x ∈ S, μ x < 1 / A ∧ ∑ p ∈ E₀, μ p.1 * μ p.2 < 1 / B ∧
      ∀ p ∈ R, p.1 ∈ S ∨ p.2 ∈ S ∨ p ∈ E₀ := by
  classical
  obtain ⟨L₀, R₀, E₀, hE, hlt, hcov⟩ := terminal_cut μ hμ R hA.le hB.le h
  have hS : ∑ x ∈ L₀ ∪ R₀, μ x ≤ ∑ x ∈ L₀, μ x + ∑ y ∈ R₀, μ y := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hμ x)
  have h0S : 0 ≤ ∑ x ∈ L₀ ∪ R₀, μ x := Finset.sum_nonneg fun x _ => hμ x
  have h0L : 0 ≤ ∑ x ∈ L₀, μ x := Finset.sum_nonneg fun x _ => hμ x
  have h0R : 0 ≤ ∑ x ∈ R₀, μ x := Finset.sum_nonneg fun x _ => hμ x
  have h0E : 0 ≤ ∑ p ∈ E₀, μ p.1 * μ p.2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hμ _) (hμ _)
  refine ⟨L₀ ∪ R₀, E₀, hE, ?_, ?_, fun p hp => ?_⟩
  · rw [lt_div_iff₀ hA]
    nlinarith [mul_le_mul_of_nonneg_left hS hA.le, mul_nonneg hB.le h0E]
  · rw [lt_div_iff₀ hB]
    nlinarith [mul_nonneg hA.le h0L, mul_nonneg hA.le h0R]
  · rcases hcov p hp with h1 | h2 | h3
    · exact Or.inl (Finset.mem_union_left _ h1)
    · exact Or.inr (Or.inl (Finset.mem_union_right _ h2))
    · exact Or.inr (Or.inr h3)

/-- Satisfiability of the hypothesis of `terminal_cut` with `R` nonempty (fixed instance, a
regression guard): on one point with `μ = 1`, `A = 1 / 2`, `B = 1`, `R` the only pair, the row
cap `1 / 2` forbids total mass `1`. -/
theorem not_exists_cappedLaw_witness :
    ¬ ∃ σ, IsCappedLaw (fun _ : Fin 1 => (1 : ℝ)) Finset.univ (1 / 2) 1 σ := by
  rintro ⟨σ, -, -, h1, hrow, -, -⟩
  have hr := hrow 0
  rw [Fintype.sum_prod_type] at h1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1 hr
  linarith

end HadwigerAndPlane
