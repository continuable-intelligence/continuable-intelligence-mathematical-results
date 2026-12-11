import BarycenterSupport.Upper

set_option autoImplicit false

/-!
# Gluing three couplings with an arbitrary measure into a plan

A coupling `π` of the uniform measure on `p` with `ν'` splits `ν'` into three parts
`part p π a`, each of mass `1 / 3`, by sharing the mass sitting at a point equally among the
indices placed there. With `X a`, `Y b`, `Z c` the densities of the parts of the three couplings
with respect to `ν'`, `G (a, b, c) = ∫⁻ X a * Y b * Z c ∂ν'` is a plan, and the pointwise inequality
`cost ≤ ‖x a - u‖² + ‖y b - u‖² + ‖z c - u‖²` bounds the three transport costs below by its value.
Hence the measure of an optimal plan on the means is a barycenter.
-/

namespace BarycenterSupport

open MeasureTheory ENNReal Finset RealInnerProductSpace

variable {d : ℕ}

/-! ### Splitting one coupling -/

/-- The number of indices sitting at the point of index `a`. -/
noncomputable def mult (p : Fin 3 → E d) (a : Fin 3) : ℝ≥0∞ :=
  ((univ.filter fun a' => p a' = p a).card : ℝ≥0∞)

/-- The share of index `a` of the mass sitting at `u`. -/
noncomputable def share (p : Fin 3 → E d) (a : Fin 3) (u : E d) : ℝ≥0∞ :=
  if u = p a then (mult p a)⁻¹ else 0

theorem measurable_share (p : Fin 3 → E d) (a : Fin 3) : Measurable (share p a) :=
  Measurable.ite (measurableSet_singleton (p a)) measurable_const measurable_const

theorem mult_ne_zero (p : Fin 3 → E d) (a : Fin 3) : mult p a ≠ 0 := by
  unfold mult
  rw [Nat.cast_ne_zero, ← pos_iff_ne_zero, card_pos]
  exact ⟨a, mem_filter.2 ⟨mem_univ a, rfl⟩⟩

theorem sum_share_self (p : Fin 3 → E d) (a : Fin 3) : ∑ a', share p a (p a') = 1 := by
  simp only [share]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (mult_ne_zero p a) (ENNReal.natCast_ne_top _)

theorem share_swap (p : Fin 3 → E d) (a a0 : Fin 3) : share p a (p a0) = share p a0 (p a) := by
  unfold share
  by_cases h : p a0 = p a
  · rw [if_pos h, if_pos h.symm]
    unfold mult
    rw [h]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- The part of `ν'` coupled with the index `a`. -/
noncomputable def part (p : Fin 3 → E d) (π : Measure (E d × E d)) (a : Fin 3) :
    Measure (E d) :=
  (π.withDensity fun z => share p a z.1).map Prod.snd

theorem lintegral_part (p : Fin 3 → E d) (π : Measure (E d × E d)) (a : Fin 3)
    {f : E d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂(part p π a) = ∫⁻ z, share p a z.1 * f z.2 ∂π := by
  rw [part, lintegral_map hf measurable_snd,
    lintegral_withDensity_eq_lintegral_mul (f := fun z : E d × E d => share p a z.1)
      (g := fun z : E d × E d => f z.2) _ ((measurable_share p a).comp measurable_fst)
      (hf.comp measurable_snd)]
  rfl

variable {p : Fin 3 → E d} {ν' : Measure (E d)} {π : Measure (E d × E d)}

theorem lintegral_uniform (f : E d → ℝ≥0∞) :
    ∫⁻ u, f u ∂(uniform p) = 3⁻¹ * ∑ a, f (p a) := by
  simp only [uniform, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, Nat.cast_ofNat, mul_sum]

theorem part_univ (hπ : IsCoupling (uniform p) ν' π) (a : Fin 3) :
    part p π a Set.univ = 3⁻¹ := by
  have h1 := lintegral_part p π a (f := fun _ => 1) measurable_const
  rw [lintegral_one] at h1
  rw [h1]
  simp only [mul_one]
  rw [← lintegral_map (f := share p a) (measurable_share p a) measurable_fst, hπ.1,
    lintegral_uniform, sum_share_self, mul_one]

theorem ae_sum_share (hπ : IsCoupling (uniform p) ν' π) :
    ∀ᵐ z ∂π, ∑ a, share p a z.1 = 1 := by
  have h : ∀ᵐ u ∂(uniform p), u ∈ Set.range p := by
    rw [ae_iff]
    have hS : MeasurableSet {u : E d | u ∉ Set.range p} :=
      (Set.finite_range p).measurableSet.compl
    simp only [uniform, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul]
    refine sum_eq_zero fun a _ => ?_
    rw [Measure.dirac_apply' _ hS, Set.indicator_of_notMem (by simp), mul_zero]
  rw [← hπ.1] at h
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with z hz
  obtain ⟨a0, ha0⟩ := hz
  rw [← ha0]
  simp only [share_swap p _ a0]
  exact sum_share_self p a0

theorem sum_part (hπ : IsCoupling (uniform p) ν' π) : ∑ a, part p π a = ν' := by
  ext s hs
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  have hi : Measurable (s.indicator (1 : E d → ℝ≥0∞)) := measurable_one.indicator hs
  have h1 : ∀ a, part p π a s = ∫⁻ z, share p a z.1 * s.indicator 1 z.2 ∂π := fun a => by
    rw [← lintegral_indicator_one hs, lintegral_part p π a hi]
  simp only [h1]
  rw [← lintegral_finsetSum (f := fun a (z : E d × E d) => share p a z.1 * s.indicator 1 z.2) _
      fun a _ => ((measurable_share p a).comp measurable_fst).mul (hi.comp measurable_snd),
    ← hπ.2, Measure.map_apply measurable_snd hs, ← lintegral_indicator_one (measurable_snd hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_sum_share hπ] with z hz
  rw [← sum_mul, hz, one_mul]
  rfl

theorem sum_part_cost (hπ : IsCoupling (uniform p) ν' π) :
    ∑ a, ∫⁻ v, edist (p a) v ^ 2 ∂(part p π a) ≤ ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
  have hm : ∀ a, Measurable fun v : E d => edist (p a) v ^ 2 := fun a => by fun_prop
  simp only [lintegral_part p π _ (hm _)]
  rw [← lintegral_finsetSum (f := fun a (z : E d × E d) => share p a z.1 * edist (p a) z.2 ^ 2) _
    fun a _ => ((measurable_share p a).comp measurable_fst).mul ((hm a).comp measurable_snd)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_sum_share hπ] with z hz
  refine le_of_eq ?_
  calc ∑ a, share p a z.1 * edist (p a) z.2 ^ 2 = ∑ a, share p a z.1 * edist z.1 z.2 ^ 2 :=
        sum_congr rfl fun a _ => by
          unfold share
          split_ifs with h
          · rw [h]
          · rw [zero_mul, zero_mul]
    _ = edist z.1 z.2 ^ 2 := by rw [← sum_mul, hz, one_mul]

/-- A coupling of the uniform measure on `p` with `ν'` splits `ν'` into three parts of mass
`1 / 3` whose transport costs to the points `p a` add up to at most the cost of the coupling. -/
theorem decompose (hπ : IsCoupling (uniform p) ν' π) :
    ∃ ν : Fin 3 → Measure (E d), (∀ a, ν a Set.univ = 3⁻¹) ∧ ∑ a, ν a = ν' ∧
      ∑ a, ∫⁻ v, edist (p a) v ^ 2 ∂(ν a) ≤ ∫⁻ z, edist z.1 z.2 ^ 2 ∂π :=
  ⟨part p π, part_univ hπ, sum_part hπ, sum_part_cost hπ⟩

end BarycenterSupport
