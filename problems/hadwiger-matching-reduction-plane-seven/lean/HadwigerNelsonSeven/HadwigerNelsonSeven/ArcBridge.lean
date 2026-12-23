import HadwigerNelsonSeven.PaletteTransfer

set_option autoImplicit false

/-!
# The source's local diffeomorphism condition and (5.3) on an open arc

Lemma 5.2 (3) of the source assumes "s a local diffeomorphism in the angular coordinate" on an open
angular arc. Assertion 3 of Lemma 5.2 uses the condition `sin (t f - f) ≠ 0`. Under the
representation `z + unitVec g = x + unitVec (s g) + unitVec (t g)` near `f`, the squared norm of
`z - x + unitVec g - unitVec (s g) = unitVec (t g)` is constant, and differentiating it gives
`sin (t f - f) = s' f * sin (t f - s f)`; so `s' f ≠ 0` and nonparallelism give assertion 3's
condition.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real Metric Set

/-- Coordinates of the representation `z + unitVec f = x + unitVec s + unitVec t`. -/
theorem rep_coords {x z : Plane} {f s t : ℝ} (h : z + unitVec f = x + unitVec s + unitVec t) :
    cos t = z 0 - x 0 + cos f - cos s ∧ sin t = z 1 - x 1 + sin f - sin s := by
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp [unitVec] at h0 h1
  constructor <;> linarith

/-- **The identity.** If the representation holds near `f` and `s` has derivative `s'` at `f`, then
`sin (t f - f) = s' * sin (t f - s f)`. -/
theorem sin_sub_eq_deriv_mul_sin_sub {x z : Plane} {s t : ℝ → ℝ} {f s' : ℝ}
    (hrep : ∀ᶠ g in 𝓝 f, z + unitVec g = x + unitVec (s g) + unitVec (t g))
    (hs : HasDerivAt s s' f) :
    sin (t f - f) = s' * sin (t f - s f) := by
  have hA : HasDerivAt (fun g => z 0 - x 0 + cos g - cos (s g))
      (0 + -sin f - -sin (s f) * s') f :=
    ((hasDerivAt_const f (z 0 - x 0)).add (hasDerivAt_cos f)).sub hs.cos
  have hB : HasDerivAt (fun g => z 1 - x 1 + sin g - sin (s g))
      (0 + cos f - cos (s f) * s') f :=
    ((hasDerivAt_const f (z 1 - x 1)).add (hasDerivAt_sin f)).sub hs.sin
  have hF := (hA.mul hA).add (hB.mul hB)
  have hF1 : (fun g => (z 0 - x 0 + cos g - cos (s g)) * (z 0 - x 0 + cos g - cos (s g)) +
      (z 1 - x 1 + sin g - sin (s g)) * (z 1 - x 1 + sin g - sin (s g))) =ᶠ[𝓝 f]
      fun _ => (1 : ℝ) := by
    filter_upwards [hrep] with g hg
    obtain ⟨hc, hsn⟩ := rep_coords hg
    rw [← hc, ← hsn]
    nlinarith [sin_sq_add_cos_sq (t g)]
  have h0 := hF.unique ((hasDerivAt_const f (1 : ℝ)).congr_of_eventuallyEq hF1)
  obtain ⟨hc, hsn⟩ := rep_coords hrep.self_of_nhds
  rw [sin_sub, sin_sub]
  linear_combination (-sin f + sin (s f) * s') * hc + (cos f - cos (s f) * s') * hsn +
    (1 / 2 : ℝ) * h0

/-- **The bridge.** On an open arc, a representation with `s` differentiable, `s' ≠ 0` (the source's
local diffeomorphism) and `s f`, `t f` nonparallel gives assertion 3's `sin (t f - f) ≠ 0`. -/
theorem sin_sub_ne_zero_of_deriv {x z : Plane} {a b : ℝ} {s t s' : ℝ → ℝ}
    (hrep : ∀ f ∈ Ioo a b, z + unitVec f = x + unitVec (s f) + unitVec (t f))
    (hs : ∀ f ∈ Ioo a b, HasDerivAt s (s' f) f) (hs' : ∀ f ∈ Ioo a b, s' f ≠ 0)
    (hst : ∀ f ∈ Ioo a b, sin (t f - s f) ≠ 0) :
    ∀ f ∈ Ioo a b, sin (t f - f) ≠ 0 := by
  intro f hf
  rw [sin_sub_eq_deriv_mul_sin_sub (eventually_of_mem (Ioo_mem_nhds hf.1 hf.2) hrep) (hs f hf)]
  exact mul_ne_zero (hs' f hf) (hst f hf)

/-- **(5.3) in the source's form.** On an open arc with a representation whose first endpoint map
is differentiable with nonzero derivative and whose endpoints are nonparallel, `Pz f ∩ Px (s f) = ∅`
for almost every `f` of the arc. -/
theorem ae_palette_transfer_open_arc {k : ℕ} {c : Plane → Fin k} (hc : Measurable c)
    {x z : Plane} {Px Pz : ℝ → Finset (Fin k)} (hPm : ∀ i, MeasurableSet {s | i ∈ Px s})
    (hPd : ∀ i e v, Tendsto (fun h => volume ({s | i ∈ Px s} ∩ closedBall e h) /
          volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
        Tendsto (fun h => volume (c ⁻¹' {i} ∩ closedBall (x + unitVec e + unitVec v) h) /
          volume (closedBall (x + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0))
    (hgen : ∀ i, ∃ G : Set (Set ℝ), G.Countable ∧
        (∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc z, S = {s | 0 < bl s i}) ∧
        ∀ s, i ∈ Pz s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S)
    {a b : ℝ} {s t s' : ℝ → ℝ} (hs : ∀ f ∈ Ioo a b, HasDerivAt s (s' f) f)
    (hs' : ∀ f ∈ Ioo a b, s' f ≠ 0) (ht : ContinuousOn t (Ioo a b))
    (hrep : ∀ f ∈ Ioo a b, z + unitVec f = x + unitVec (s f) + unitVec (t f))
    (hst : ∀ f ∈ Ioo a b, sin (t f - s f) ≠ 0) :
    ∀ᵐ f, f ∈ Ioo a b → ∀ i, i ∈ Pz f → i ∉ Px (s f) := by
  have htf := sin_sub_ne_zero_of_deriv hrep hs hs' hst
  have hsub : ∀ n : ℕ, Icc (a + 1 / (n + 1)) (b - 1 / (n + 1)) ⊆ Ioo a b := by
    intro n f hf
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    exact ⟨by linarith [hf.1], by linarith [hf.2]⟩
  have hn : ∀ n : ℕ, ∀ᵐ f, f ∈ Icc (a + 1 / (n + 1)) (b - 1 / (n + 1)) →
      ∀ i, i ∈ Pz f → i ∉ Px (s f) := fun n =>
    ae_palette_transfer_arc hc hPm hPd hgen
      (fun f hf => (hs f (hsub n hf)).continuousAt.continuousWithinAt) (ht.mono (hsub n))
      (fun f hf => hrep f (hsub n hf)) (fun f hf => hst f (hsub n hf))
      (fun f hf => htf f (hsub n hf))
  filter_upwards [ae_all_iff.2 hn] with f hf hfab
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hfab.1) (sub_pos.2 hfab.2))
  exact hf n ⟨by linarith [min_le_left (f - a) (b - f)], by linarith [min_le_right (f - a) (b - f)]⟩

/-- Satisfiability witness (regression guard, one fixed instance): Corollary 5.4's representation
`s f = f + π / 3`, `t f = f - π / 3`, `z = x`, with `s' = 1`, satisfies the hypotheses of
`ae_palette_transfer_open_arc` on every open arc. -/
theorem open_arc_hyps_witness (x : Plane) (a b : ℝ) :
    (∀ f ∈ Ioo a b, HasDerivAt (fun f : ℝ => f + π / 3) ((fun _ : ℝ => (1 : ℝ)) f) f) ∧
      (∀ f ∈ Ioo a b, (fun _ : ℝ => (1 : ℝ)) f ≠ 0) ∧
      ContinuousOn (fun f : ℝ => f - π / 3) (Ioo a b) ∧
      (∀ f ∈ Ioo a b, x + unitVec f = x + unitVec (f + π / 3) + unitVec (f - π / 3)) ∧
      (∀ f ∈ Ioo a b, sin ((f - π / 3) - (f + π / 3)) ≠ 0) := by
  refine ⟨fun f _ => (hasDerivAt_id' f).add_const (π / 3), fun _ _ => one_ne_zero,
    by fun_prop, fun f hf => ?_, fun f hf => ?_⟩
  · rw [add_assoc, ← unitVec_eq_add_sixty]
  · have h23 : 0 < sin (2 * π / 3) :=
      sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
    have e : (f - π / 3) - (f + π / 3) = -(2 * π / 3) := by ring
    rw [e, sin_neg]
    exact neg_ne_zero.2 h23.ne'

end HadwigerNelsonSeven
