import BarycenterSupport.Plan

set_option autoImplicit false

/-!
# The measure of a plan on the means, and its couplings

For a plan `g`, the measure `meanMeasure x y z g` puts the weight `g e` on the mean of the three
points of the cell `e`. The couplings `∑ e, g e • δ (x a, mean e)` (and their analogues for `y`,
`z`) bound the sum of the three squared Wasserstein distances by `V (cost x y z) g`.
-/

namespace BarycenterSupport

open MeasureTheory ENNReal Finset

variable {d : ℕ}

/-- The mean of the three points of a cell. -/
noncomputable def mean (x y z : Fin 3 → E d) (e : Cell) : E d :=
  (1 / 3 : ℝ) • (x e.1 + y e.2.1 + z e.2.2)

/-- The cost of a cell: the sum of the squared distances of its three points to their mean. -/
noncomputable def cost (x y z : Fin 3 → E d) (e : Cell) : ℝ :=
  ‖x e.1 - mean x y z e‖ ^ 2 + ‖y e.2.1 - mean x y z e‖ ^ 2 + ‖z e.2.2 - mean x y z e‖ ^ 2

theorem cost_nonneg (x y z : Fin 3 → E d) (e : Cell) : 0 ≤ cost x y z e := by
  unfold cost
  positivity

/-- The measure of a weight placed on the means. -/
noncomputable def meanMeasure (x y z : Fin 3 → E d) (g : Cell → ℝ) : Measure (E d) :=
  ∑ e, ENNReal.ofReal (g e) • Measure.dirac (mean x y z e)

/-- The coupling of a weight between a point of each cell and the mean of the cell. -/
noncomputable def coupling (q m : Cell → E d) (g : Cell → ℝ) : Measure (E d × E d) :=
  ∑ e, ENNReal.ofReal (g e) • Measure.dirac (q e, m e)

theorem ofReal_third : ENNReal.ofReal (1 / 3) = 3⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

theorem edist_sq (u v : E d) : edist u v ^ 2 = ENNReal.ofReal (‖u - v‖ ^ 2) := by
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem map_coupling_snd (q m : Cell → E d) (g : Cell → ℝ) :
    (coupling q m g).map Prod.snd = ∑ e, ENNReal.ofReal (g e) • Measure.dirac (m e) := by
  rw [coupling, Measure.map_finset_sum' measurable_snd.aemeasurable]
  simp only [Measure.map_smul, Measure.map_dirac' measurable_snd]

theorem map_coupling_fst (q m : Cell → E d) (g : Cell → ℝ) :
    (coupling q m g).map Prod.fst = ∑ e, ENNReal.ofReal (g e) • Measure.dirac (q e) := by
  rw [coupling, Measure.map_finset_sum' measurable_fst.aemeasurable]
  simp only [Measure.map_smul, Measure.map_dirac' measurable_fst]

theorem lintegral_coupling (q m : Cell → E d) (g : Cell → ℝ) :
    ∫⁻ p, edist p.1 p.2 ^ 2 ∂(coupling q m g) =
      ∑ e, ENNReal.ofReal (g e) * ENNReal.ofReal (‖q e - m e‖ ^ 2) := by
  simp only [coupling, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, edist_sq]

theorem sum_cell' {M : Type*} [AddCommMonoid M] (f : Cell → M) :
    ∑ e, f e = ∑ a, ∑ b, ∑ c, f (a, b, c) := by
  simp only [Fintype.sum_prod_type]

theorem sum_comm3 {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → Fin 3 → M) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  calc _ = ∑ a, ∑ c, ∑ b, F a b c := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem smul_regroup (G : Fin 3 → Fin 3 → ℝ) (hG : ∀ i j, 0 ≤ G i j) (μ : Measure (E d)) :
    ∑ i, ∑ j, ENNReal.ofReal (G i j) • μ = ENNReal.ofReal (∑ i, ∑ j, G i j) • μ := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sum_nonneg fun j _ => hG i j, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hG i j, sum_smul]

theorem uniform_three (x : Fin 3 → E d) :
    uniform x = ∑ a, ENNReal.ofReal (1 / 3) • Measure.dirac (x a) := by
  rw [uniform, ofReal_third, Nat.cast_ofNat]

variable {x y z : Fin 3 → E d} {g : Cell → ℝ}

theorem map_fst_x (m : Cell → E d) (hg : IsPlan g) :
    (coupling (fun e => x e.1) m g).map Prod.fst = uniform x := by
  simp only [map_coupling_fst, sum_cell']
  rw [uniform_three]
  refine sum_congr rfl fun a _ => ?_
  rw [smul_regroup (fun b c => g (a, b, c)) (fun _ _ => hg.1 _), hg.2.1 a]

theorem map_fst_y (m : Cell → E d) (hg : IsPlan g) :
    (coupling (fun e => y e.2.1) m g).map Prod.fst = uniform y := by
  simp only [map_coupling_fst, sum_cell']
  rw [sum_comm, uniform_three]
  refine sum_congr rfl fun b _ => ?_
  rw [smul_regroup (fun a c => g (a, b, c)) (fun _ _ => hg.1 _), hg.2.2.1 b]

theorem map_fst_z (m : Cell → E d) (hg : IsPlan g) :
    (coupling (fun e => z e.2.2) m g).map Prod.fst = uniform z := by
  simp only [map_coupling_fst, sum_cell']
  rw [sum_comm3, uniform_three]
  refine sum_congr rfl fun c _ => ?_
  rw [smul_regroup (fun a b => g (a, b, c)) (fun _ _ => hg.1 _), hg.2.2.2 c]

theorem isProbabilityMeasure_meanMeasure (hg : IsPlan g) :
    IsProbabilityMeasure (meanMeasure x y z g) := by
  constructor
  simp only [meanMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => hg.1 e, hg.total, ENNReal.ofReal_one]

theorem carriedBy_meanMeasure (x y z : Fin 3 → E d) (g : Cell → ℝ) :
    CarriedBy (meanMeasure x y z g) (supp g).card := by
  refine ⟨(supp g).image (mean x y z), card_image_le, ?_⟩
  simp only [meanMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul]
  refine sum_eq_zero fun e _ => ?_
  by_cases he : g e = 0
  · rw [he, ENNReal.ofReal_zero, zero_mul]
  · have hm : mean x y z e ∉ (↑((supp g).image (mean x y z)) : Set (E d))ᶜ := by
      rw [Set.mem_compl_iff, not_not, coe_image]
      exact Set.mem_image_of_mem _ (by simp [supp, he])
    rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl, Set.indicator_of_notMem hm,
      mul_zero]

/-- The sum of the three squared distances to the measure of a plan on the means is at most the
value of the plan. -/
theorem upper (x y z : Fin 3 → E d) (hg : IsPlan g) :
    ∑ i, w2sq (![uniform x, uniform y, uniform z] i) (meanMeasure x y z g) ≤
      ENNReal.ofReal (V (cost x y z) g) := by
  rw [Fin.sum_univ_three]
  change w2sq (uniform x) _ + w2sq (uniform y) _ + w2sq (uniform z) _ ≤ _
  have h1 : w2sq (uniform x) (meanMeasure x y z g) ≤
      ∫⁻ p, edist p.1 p.2 ^ 2 ∂(coupling (fun e => x e.1) (mean x y z) g) :=
    iInf₂_le _ ⟨map_fst_x _ hg, map_coupling_snd _ _ _⟩
  have h2 : w2sq (uniform y) (meanMeasure x y z g) ≤
      ∫⁻ p, edist p.1 p.2 ^ 2 ∂(coupling (fun e => y e.2.1) (mean x y z) g) :=
    iInf₂_le _ ⟨map_fst_y _ hg, map_coupling_snd _ _ _⟩
  have h3 : w2sq (uniform z) (meanMeasure x y z g) ≤
      ∫⁻ p, edist p.1 p.2 ^ 2 ∂(coupling (fun e => z e.2.2) (mean x y z) g) :=
    iInf₂_le _ ⟨map_fst_z _ hg, map_coupling_snd _ _ _⟩
  refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
  rw [lintegral_coupling, lintegral_coupling, lintegral_coupling, ← sum_add_distrib,
    ← sum_add_distrib, V, ENNReal.ofReal_sum_of_nonneg fun e _ =>
      mul_nonneg (hg.1 e) (cost_nonneg x y z e)]
  refine sum_congr rfl fun e _ => ?_
  rw [ENNReal.ofReal_mul (hg.1 e), cost, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  ring

end BarycenterSupport
