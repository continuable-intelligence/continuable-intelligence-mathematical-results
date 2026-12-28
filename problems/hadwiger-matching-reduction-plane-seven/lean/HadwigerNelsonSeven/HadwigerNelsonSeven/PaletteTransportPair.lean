import HadwigerNelsonSeven.PaletteSixty
import HadwigerNelsonSeven.TransportRepresentation

set_option autoImplicit false

/-!
# The two transport relations of Lemma 5.5 from (5.3)

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Lemma 5.2 (3):

> Let z be any fixed center, possibly z = x. Suppose on an open angular arc, or locally on a
> union of such arcs, there is a smooth representation z + f = x + s(f) + t(f), s(f), t(f) ∈ S,
> with s(f), t(f) nonparallel and s a local diffeomorphism in the angular coordinate. Then almost
> everywhere on that domain, Pz(f) ∩ Px(s(f)) = ∅. (5.3)

With `w = (cos f + d, sin f)`, `unitVec (α f) = w / 2 - k J w` and
`unitVec (H (α f)) = w / 2 + k J w` (`k > 1/2`), so the three sines needed by (5.3) in both orders
of the endpoint maps are exact closed forms with a sign: `sin (H α - α) = k |w|²`,
`sin (H α - f) = k (1 + d cos f) - d sin f / 2`, `sin (α - f) = -k (1 + d cos f) - d sin f / 2`.
(5.3) with the maps `(α, H ∘ α)` and `(H ∘ α, α)` on the arcs `Icc n (n + 1)`, composed with the
right inverse `transportTau d` of `α` (null preimages), gives the hypotheses `htr1`, `htr2` of
`palette_transport_tau_false`.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real Metric Set

theorem continuous_alphaMinus {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    Continuous (alphaMinus d) :=
  (alphaMinus_lipschitz hd0 hd).continuous

theorem continuous_transportH {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    Continuous (transportH d) :=
  (transportF_lipschitz d hd0 hd).continuous.add continuous_const

theorem alphaMinus_rep_plane {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (x : Plane) (f : ℝ) :
    x + !₂[d, 0] + unitVec f =
      x + unitVec (alphaMinus d f) + unitVec (transportH d (alphaMinus d f)) := by
  obtain ⟨h0, h1⟩ := alphaMinus_representation hd0 hd f
  ext i
  fin_cases i
  · simp [unitVec]
    linarith
  · simp [unitVec]
    linarith

/-- The cosine and sine of `H (α f)` and `α f` in closed form (the explicit representation). -/
theorem transportH_alphaMinus_cos_sin {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (f : ℝ) :
    ∃ k : ℝ, 1 / 2 < k ∧
      cos (alphaMinus d f) = (cos f + d) / 2 + k * sin f ∧
      sin (alphaMinus d f) = sin f / 2 - k * (cos f + d) ∧
      cos (transportH d (alphaMinus d f)) = (cos f + d) / 2 - k * sin f ∧
      sin (transportH d (alphaMinus d f)) = sin f / 2 + k * (cos f + d) := by
  obtain ⟨k, hk, -, hc, hs⟩ := alphaMinus_cos_sin hd0 hd f
  obtain ⟨h0, h1⟩ := alphaMinus_representation hd0 hd f
  exact ⟨k, hk, hc, hs, by linarith, by linarith⟩

/-- `sin (H α - α) = k |w|² > 0`: the two directions at `x` are nonparallel. -/
theorem sin_transportH_alphaMinus_sub_pos {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (f : ℝ) :
    0 < sin (transportH d (alphaMinus d f) - alphaMinus d f) := by
  obtain ⟨k, hk, hc, hs, hcH, hsH⟩ := transportH_alphaMinus_cos_sin hd0 hd f
  have hw : 0 < (cos f + d) ^ 2 + sin f ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos f) hd0, sin_sq_add_cos_sq f]
  have e : sin (transportH d (alphaMinus d f) - alphaMinus d f) =
      k * ((cos f + d) ^ 2 + sin f ^ 2) := by
    rw [sin_sub, hc, hs, hcH, hsH]
    ring
  rw [e]
  exact mul_pos (by linarith) hw

/-- `sin (H α - f) = k (1 + d cos f) - d sin f / 2 > 0`. -/
theorem sin_transportH_alphaMinus_sub_self_pos {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (f : ℝ) :
    0 < sin (transportH d (alphaMinus d f) - f) := by
  obtain ⟨k, hk, -, -, hcH, hsH⟩ := transportH_alphaMinus_cos_sin hd0 hd f
  have e : sin (transportH d (alphaMinus d f) - f) = k * (1 + d * cos f) - d * sin f / 2 := by
    rw [sin_sub, hcH, hsH]
    linear_combination k * sin_sq_add_cos_sq f
  have h1 : 39 / 40 ≤ 1 + d * cos f := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos f) hd0]
  have h2 : (1 / 2) * (1 + d * cos f) < k * (1 + d * cos f) :=
    mul_lt_mul_of_pos_right hk (by linarith)
  have h3 : d * sin f ≤ d := by nlinarith [mul_le_mul_of_nonneg_left (sin_le_one f) hd0]
  rw [e]
  linarith

/-- `sin (α - f) = -k (1 + d cos f) - d sin f / 2 < 0`. -/
theorem sin_alphaMinus_sub_self_neg {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (f : ℝ) :
    sin (alphaMinus d f - f) < 0 := by
  obtain ⟨k, hk, hc, hs, -, -⟩ := transportH_alphaMinus_cos_sin hd0 hd f
  have e : sin (alphaMinus d f - f) = -(k * (1 + d * cos f)) - d * sin f / 2 := by
    rw [sin_sub, hc, hs]
    linear_combination (-k) * sin_sq_add_cos_sq f
  have h1 : 39 / 40 ≤ 1 + d * cos f := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos f) hd0]
  have h2 : (1 / 2) * (1 + d * cos f) < k * (1 + d * cos f) :=
    mul_lt_mul_of_pos_right hk (by linarith)
  have h3 : -d ≤ d * sin f := by nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_sin f) hd0]
  rw [e]
  linarith

/-- **(the transport relations of Lemma 5.5 from (5.3)).** Let `Px` be a palette at `x` with the
density-zero property of assertion 2 for every label, `Py` a palette at `y = x + !₂[d, 0]` generated
by countable families of trace supports (Definition 5.1), `0 < d ≤ 1/40`. Then
`htr1 : ∀ᵐ s, Disjoint (Px s) (Py (τ s))` and `htr2 : ∀ᵐ s, Disjoint (Px (H s)) (Py (τ s))` with
`τ = transportTau d`, `H = transportH d`. -/
theorem ae_transport_pair_disjoint {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) {x : Plane}
    {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 40) {Px Py : ℝ → Finset (Fin k)}
    (hPm : ∀ i, MeasurableSet {s | i ∈ Px s})
    (hPd : ∀ i e v, Tendsto (fun h => volume ({s | i ∈ Px s} ∩ closedBall e h) /
          volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
        Tendsto (fun h => volume (c ⁻¹' {i} ∩ closedBall (x + unitVec e + unitVec v) h) /
          volume (closedBall (x + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0))
    (hgen : ∀ i, ∃ G : Set (Set ℝ), G.Countable ∧
        (∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc (x + !₂[d, 0]), S = {s | 0 < bl s i}) ∧
        ∀ s, i ∈ Py s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S) :
    (∀ᵐ s, Disjoint (Px s) (Py (transportTau d s))) ∧
      ∀ᵐ s, Disjoint (Px (transportH d s)) (Py (transportTau d s)) := by
  have hA := continuous_alphaMinus hd0.le hd
  have hHA := (continuous_transportH hd0.le hd).comp hA
  have hfl : ∀ f : ℝ, f ∈ Icc ((⌊f⌋ : ℤ) : ℝ) (⌊f⌋ + 1) :=
    fun f => ⟨Int.floor_le f, (Int.lt_floor_add_one f).le⟩
  have h1 : ∀ n : ℤ, ∀ᵐ f, f ∈ Icc (n : ℝ) (n + 1) →
      ∀ i, i ∈ Py f → i ∉ Px (alphaMinus d f) := fun n =>
    ae_palette_transfer_arc (s := alphaMinus d) (t := fun f => transportH d (alphaMinus d f)) hc
      hPm hPd hgen hA.continuousOn hHA.continuousOn
      (fun f _ => alphaMinus_rep_plane hd0.le hd x f)
      (fun f _ => (sin_transportH_alphaMinus_sub_pos hd0.le hd f).ne')
      (fun f _ => (sin_transportH_alphaMinus_sub_self_pos hd0.le hd f).ne')
  have h2 : ∀ n : ℤ, ∀ᵐ f, f ∈ Icc (n : ℝ) (n + 1) →
      ∀ i, i ∈ Py f → i ∉ Px (transportH d (alphaMinus d f)) := fun n =>
    ae_palette_transfer_arc (s := fun f => transportH d (alphaMinus d f)) (t := alphaMinus d) hc
      hPm hPd hgen hHA.continuousOn hA.continuousOn
      (fun f _ => by rw [alphaMinus_rep_plane hd0.le hd x f, add_right_comm])
      (fun f _ => by
        rw [← neg_sub, sin_neg]
        exact neg_ne_zero.2 (sin_transportH_alphaMinus_sub_pos hd0.le hd f).ne')
      (fun f _ => (sin_alphaMinus_sub_self_neg hd0.le hd f).ne)
  have g1 : ∀ᵐ f, Disjoint (Px (alphaMinus d f)) (Py f) := by
    filter_upwards [ae_all_iff.2 h1] with f hf
    exact Finset.disjoint_left.2 fun i hx hy => hf ⌊f⌋ (hfl f) i hy hx
  have g2 : ∀ᵐ f, Disjoint (Px (transportH d (alphaMinus d f))) (Py f) := by
    filter_upwards [ae_all_iff.2 h2] with f hf
    exact Finset.disjoint_left.2 fun i hx hy => hf ⌊f⌋ (hfl f) i hy hx
  have hτ := nullPreimage_transportTau hd0.le hd
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_comp_of_nullPreimage
      (p := fun f => Disjoint (Px (alphaMinus d f)) (Py f)) hτ g1] with s hs
    have hs' : Disjoint (Px (alphaMinus d (transportTau d s))) (Py (transportTau d s)) := hs
    rwa [alphaMinus_transportTau hd0.le hd] at hs'
  · filter_upwards [ae_comp_of_nullPreimage
      (p := fun f => Disjoint (Px (transportH d (alphaMinus d f))) (Py f)) hτ g2] with s hs
    have hs' : Disjoint (Px (transportH d (alphaMinus d (transportTau d s))))
        (Py (transportTau d s)) := hs
    rwa [alphaMinus_transportTau hd0.le hd] at hs'

/-- Satisfiability witness (regression guard, one fixed instance): `d = 1/40` satisfies the data
conditions `0 < d ≤ 1/40` of `ae_transport_pair_disjoint`. -/
theorem transport_pair_hyps_witness : (0 : ℝ) < 1 / 40 ∧ (1 / 40 : ℝ) ≤ 1 / 40 :=
  ⟨by norm_num, le_rfl⟩

/-- **For the palette family of the palette transfer.** One palette family with measurability,
nonemptiness, Definition 5.1's generating families, `h57` at every centre, and `htr1`, `htr2` for
every centre `x` and every `y = x + !₂[d, 0]`, `0 < d ≤ 1/40`. -/
theorem IsWeakMeasurableColouring.exists_palette_transport_pair {k : ℕ} {c : Plane → Fin k}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) :
    ∃ P : Plane → ℝ → Finset (Fin k), (∀ x i, MeasurableSet {s | i ∈ P x s}) ∧
      (∀ x, ∀ᵐ s, (P x s).Nonempty) ∧
      (∀ x i, ∃ G : Set (Set ℝ), G.Countable ∧
        (∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc x, S = {s | 0 < bl s i}) ∧
        ∀ s, i ∈ P x s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S) ∧
      (∀ x, ∀ᵐ f, Disjoint (P x f) (P x (f + π / 3))) ∧
      ∀ (x : Plane) (d : ℝ), 0 < d → d ≤ 1 / 40 →
        (∀ᵐ s, Disjoint (P x s) (P (x + !₂[d, 0]) (transportTau d s))) ∧
        ∀ᵐ s, Disjoint (P x (transportH d s)) (P (x + !₂[d, 0]) (transportTau d s)) := by
  obtain ⟨P, hm, -, -, hne, hgen, -, hdz, -⟩ := hw.exists_palette_transfer hc
  exact ⟨P, hm, hne, hgen, fun x => ae_disjoint_palette_sixty hc (hm x) (hdz x) (hgen x),
    fun x d hd0 hd => ae_transport_pair_disjoint hc hd0 hd (hm x) (hdz x) (hgen _)⟩

end HadwigerNelsonSeven
