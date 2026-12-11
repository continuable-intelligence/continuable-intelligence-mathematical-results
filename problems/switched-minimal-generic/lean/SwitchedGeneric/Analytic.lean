import Mathlib

/-!
# Zero sets of real analytic functions, and generic properties

A property of points of a space is generic if it holds where some analytic function that is not
identically zero does not vanish. Finitely many generic properties hold together generically, and a
generic property of vectors holds for Lebesgue almost all of them.
-/

set_option autoImplicit false

namespace SwitchedGeneric

open MeasureTheory

/-- The zero set of a nonzero real analytic function of `n` variables is a null set. -/
theorem volume_zeros_eq_zero : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), (∀ x, AnalyticAt ℝ f x) →
    (∃ x, f x ≠ 0) → volume {x | f x = 0} = 0
  | 0, f, _, ⟨x, hx⟩ => by
    have : {x | f x = 0} = ∅ := by
      ext y
      simpa [Subsingleton.elim y x] using hx
    simp [this]
  | n + 1, f, hf, ⟨x, hx⟩ => by
    have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have hes : ∀ z, e.symm z = Fin.cons z.1 z.2 := fun z => by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
    have hcons : ∀ z : ℝ × (Fin n → ℝ), AnalyticAt ℝ (fun z : ℝ × (Fin n → ℝ) =>
        (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ)) z := fun z => by
      refine analyticAt_pi_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using analyticAt_fst
      · have h : AnalyticAt ℝ (fun z : ℝ × (Fin n → ℝ) => z.2 i) z :=
          AnalyticAt.comp (g := fun y : Fin n → ℝ => y i) ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n => ℝ) i).analyticAt _) analyticAt_snd
        simpa using h
    have hg : ∀ z : ℝ × (Fin n → ℝ), AnalyticAt ℝ (fun z : ℝ × (Fin n → ℝ) =>
        f (Fin.cons z.1 z.2)) z := fun z => AnalyticAt.comp (g := f) (hf _) (hcons z)
    have hm : MeasurableSet {z : ℝ × (Fin n → ℝ) | f (Fin.cons z.1 z.2) = 0} := by
      have hc : Continuous fun z : ℝ × (Fin n → ℝ) => f (Fin.cons z.1 z.2) :=
        continuous_iff_continuousAt.2 fun z => (hg z).continuousAt
      exact (isClosed_eq hc continuous_const).measurableSet
    have h1 : volume {x | f x = 0} =
        (volume.prod volume) {z : ℝ × (Fin n → ℝ) | f (Fin.cons z.1 z.2) = 0} := by
      rw [← he.measure_preimage hm.nullMeasurableSet]
      congr 1
      ext y
      have hy : (Fin.cons (e y).1 (e y).2 : Fin (n + 1) → ℝ) = y := by
        rw [← hes, MeasurableEquiv.symm_apply_apply]
      simp [hy]
    have h2 : volume {y : Fin n → ℝ | f (Fin.cons (x 0) y) = 0} = 0 := by
      refine volume_zeros_eq_zero n (fun y => f (Fin.cons (x 0) y)) (fun y => ?_)
        ⟨Fin.tail x, by simpa using hx⟩
      exact AnalyticAt.comp (g := fun z : ℝ × (Fin n → ℝ) => f (Fin.cons z.1 z.2))
        (f := fun y => (x 0, y)) (hg _) (analyticAt_const.prod analyticAt_id)
    have h3 : ∀ᵐ y : Fin n → ℝ, ∀ᵐ t : ℝ, f (Fin.cons t y) ≠ 0 := by
      have h2' : ∀ᵐ y : Fin n → ℝ, f (Fin.cons (x 0) y) ≠ 0 := by
        rw [ae_iff]
        simpa using h2
      filter_upwards [h2'] with y hy
      have hfy : AnalyticOnNhd ℝ (fun t : ℝ => f (Fin.cons t y)) Set.univ := fun t _ =>
        AnalyticAt.comp (g := fun z : ℝ × (Fin n → ℝ) => f (Fin.cons z.1 z.2))
          (f := fun t => (t, y)) (hg _) (analyticAt_id.prod analyticAt_const)
      have hcd := hfy.preimage_zero_mem_codiscrete (x := x 0) hy
      have hle := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ hcd
      rw [Measure.restrict_univ] at hle
      exact hle
    rw [h1, Measure.measure_prod_null hm]
    have h4 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin n → ℝ))) (p := fun t y => f (Fin.cons t y) ≠ 0)
      hm.compl).2 h3
    filter_upwards [h4] with t ht
    rw [ae_iff] at ht
    simpa using ht

section Generic

variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]

/-- The property holds at the points where some analytic function, not identically zero, does not
vanish. -/
def Generic (P : Ω → Prop) : Prop :=
  ∃ f : Ω → ℝ, (∀ x, AnalyticAt ℝ f x) ∧ (∃ x, f x ≠ 0) ∧ ∀ x, f x ≠ 0 → P x

theorem Generic.of_forall {P : Ω → Prop} (h : ∀ x, P x) : Generic P :=
  ⟨fun _ => 1, fun _ => analyticAt_const, ⟨0, one_ne_zero⟩, fun x _ => h x⟩

theorem Generic.mono {P Q : Ω → Prop} (h : Generic P) (hPQ : ∀ x, P x → Q x) : Generic Q := by
  obtain ⟨f, hf, h0, hP⟩ := h
  exact ⟨f, hf, h0, fun x hx => hPQ x (hP x hx)⟩

/-- The product of two nonzero analytic functions is nonzero. -/
theorem Generic.and {P Q : Ω → Prop} (hP : Generic P) (hQ : Generic Q) :
    Generic fun x => P x ∧ Q x := by
  obtain ⟨f, hf, ⟨x₀, h0⟩, hP⟩ := hP
  obtain ⟨g, hg, ⟨x₁, h1⟩, hQ⟩ := hQ
  refine ⟨fun x => f x * g x, fun x => (hf x).mul (hg x), ?_, fun x hx =>
    ⟨hP x (left_ne_zero_of_mul hx), hQ x (right_ne_zero_of_mul hx)⟩⟩
  by_contra hcon
  push Not at hcon
  have hev : g =ᶠ[nhds x₀] fun _ => 0 := by
    filter_upwards [(hf x₀).continuousAt.eventually_ne h0] with x hx
    exact (mul_eq_zero.1 (hcon x)).resolve_left hx
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun x _ => hg x) (fun _ _ => analyticAt_const) hev
  exact h1 (congrFun this x₁)

theorem Generic.forall_finset {ι : Type*} {P : ι → Ω → Prop} (s : Finset ι)
    (h : ∀ i ∈ s, Generic (P i)) : Generic fun x => ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Generic.of_forall (by simp)
  | insert i s hi ih =>
    refine ((h i (Finset.mem_insert_self i s)).and
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono fun x hx => ?_
    simpa using hx

theorem Generic.ae {n : ℕ} {P : (Fin n → ℝ) → Prop} (h : Generic P) : ∀ᵐ x, P x := by
  obtain ⟨f, hf, h0, hP⟩ := h
  have : ∀ᵐ x, f x ≠ 0 := by
    rw [ae_iff]
    simpa using volume_zeros_eq_zero n f hf h0
  filter_upwards [this] with x hx using hP x hx

end Generic

end SwitchedGeneric
