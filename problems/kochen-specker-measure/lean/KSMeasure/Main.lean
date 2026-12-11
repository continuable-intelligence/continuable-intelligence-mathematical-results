import KSMeasure.Average
import KSMeasure.Colour

/-! # The bound `24/25` -/

set_option autoImplicit false

namespace KSMeasure

open MeasureTheory Metric Set

/-- The real vector of an integer vector. -/
noncomputable def toE (x : Z3) : E3 := !₂[(x.1 : ℝ), (x.2.1 : ℝ), (x.2.2 : ℝ)]

theorem inner_toE (x y : Z3) : inner ℝ (toE x) (toE y) = (dot x y : ℝ) := by
  rw [inner_eq_sum, Fin.sum_univ_three]
  simp [toE, dot]

theorem toE_ne_zero {x : Z3} (hx : x ≠ 0) : toE x ≠ 0 := by
  intro h
  apply hx
  have h0 : (x.1 : ℝ) = 0 := by simpa [toE] using congrArg (fun v : E3 => v 0) h
  have h1 : (x.2.1 : ℝ) = 0 := by simpa [toE] using congrArg (fun v : E3 => v 1) h
  have h2 : (x.2.2 : ℝ) = 0 := by simpa [toE] using congrArg (fun v : E3 => v 2) h
  exact Prod.ext (Int.cast_eq_zero.1 h0) (Prod.ext (Int.cast_eq_zero.1 h1) (Int.cast_eq_zero.1 h2))

/-- A point of the sphere. -/
noncomputable def pole : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The direction of an integer vector. -/
noncomputable def nrm (x : Z3) : S2 :=
  if hx : x = 0 then pole else ⟨‖toE x‖⁻¹ • toE x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (toE_ne_zero hx))]⟩

theorem inner_nrm {x y : Z3} (hx : x ≠ 0) (hy : y ≠ 0) (h : dot x y = 0) :
    inner ℝ (nrm x : E3) (nrm y : E3) = 0 := by
  simp only [nrm, dif_neg hx, dif_neg hy]
  rw [real_inner_smul_left, real_inner_smul_right, inner_toE, h]
  simp

theorem canon_cases (x : Z3) : canon x = x ∨ canon x = (-x.1, -x.2.1, -x.2.2) := by
  unfold canon
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem canon_ne_zero {x : Z3} (hx : x ≠ 0) : canon x ≠ 0 := by
  rcases canon_cases x with h | h
  · rwa [h]
  · rw [h]
    intro h0
    apply hx
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun v : Z3 => v.2.1) h0
    have h3 := congrArg (fun v : Z3 => v.2.2) h0
    exact Prod.ext (neg_eq_zero.1 h1) (Prod.ext (neg_eq_zero.1 h2) (neg_eq_zero.1 h3))

theorem dot_canon {x y : Z3} (h : dot x y = 0) : dot (canon x) (canon y) = 0 := by
  unfold dot at *
  rcases canon_cases x with hx | hx <;> rcases canon_cases y with hy | hy <;> rw [hx, hy]
  · exact h
  · change x.1 * -y.1 + x.2.1 * -y.2.1 + x.2.2 * -y.2.2 = 0
    linarith
  · change -x.1 * y.1 + -x.2.1 * y.2.1 + -x.2.2 * y.2.2 = 0
    linarith
  · change -x.1 * -y.1 + -x.2.1 * -y.2.1 + -x.2.2 * -y.2.2 = 0
    linarith

/-- The point into which a rotation moves the direction of an integer vector. -/
noncomputable def pt (g : G) (x : Z3) : S2 := act g⁻¹ (nrm x)

theorem inner_pt (g : G) {x y : Z3} (hx : x ≠ 0) (hy : y ≠ 0) (h : dot x y = 0) :
    inner ℝ (pt g x : E3) (pt g y : E3) = 0 := by
  change inner ℝ (mv g⁻¹ (nrm x : E3)) (mv g⁻¹ (nrm y : E3)) = 0
  rw [inner_mv, inner_nrm hx hy h]

theorem pt_ne (g : G) {x y : Z3} (hx : x ≠ 0) (hy : y ≠ 0) (h : dot x y = 0) :
    pt g x ≠ pt g y := by
  intro he
  have h1 := inner_pt g hx hy h
  rw [he, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (pt g y).2] at h1
  norm_num at h1

theorem colouring {A : Set S2} {v : S2 → ℕ}
    (hp : ∀ s : Finset S2, (∀ n ∈ s, n ∈ A) →
      (∀ m ∈ s, ∀ n ∈ s, m ≠ n → inner ℝ (m : E3) (n : E3) = 0) → ∑ n ∈ s, v n ≤ 1)
    (ht : ∀ s : Finset S2, (∀ n ∈ s, n ∈ A) →
      (∀ m ∈ s, ∀ n ∈ s, m ≠ n → inner ℝ (m : E3) (n : E3) = 0) → s.card = 3 →
        ∑ n ∈ s, v n = 1) (g : G) :
    Colouring (fun x => pt g (canon x) ∈ A) fun x => v (pt g (canon x)) := by
  classical
  refine ⟨fun x y hx hy hxy hPx hPy => ?_, fun x y z hx hy hz hxy hxz hyz hPx hPy hPz => ?_⟩
  · have cx := canon_ne_zero hx
    have cy := canon_ne_zero hy
    have hne := pt_ne g cx cy (dot_canon hxy)
    have ho := inner_pt g cx cy (dot_canon hxy)
    have := hp {pt g (canon x), pt g (canon y)} (by
        intro n hn
        rcases Finset.mem_insert.1 hn with rfl | hn
        · exact hPx
        · rw [Finset.mem_singleton.1 hn]; exact hPy) (by
        intro m hm n hn hmn
        rcases Finset.mem_insert.1 hm with rfl | hm <;> rcases Finset.mem_insert.1 hn with rfl | hn
        · exact absurd rfl hmn
        · rw [Finset.mem_singleton.1 hn]; exact ho
        · rw [Finset.mem_singleton.1 hm, real_inner_comm]; exact ho
        · exact absurd ((Finset.mem_singleton.1 hm).trans (Finset.mem_singleton.1 hn).symm) hmn)
    rwa [Finset.sum_pair hne] at this
  · have cx := canon_ne_zero hx
    have cy := canon_ne_zero hy
    have cz := canon_ne_zero hz
    have nxy := pt_ne g cx cy (dot_canon hxy)
    have nxz := pt_ne g cx cz (dot_canon hxz)
    have nyz := pt_ne g cy cz (dot_canon hyz)
    have oxy := inner_pt g cx cy (dot_canon hxy)
    have oxz := inner_pt g cx cz (dot_canon hxz)
    have oyz := inner_pt g cy cz (dot_canon hyz)
    have hcard : ({pt g (canon x), pt g (canon y), pt g (canon z)} : Finset S2).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair nyz]
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact nxy h
      · exact nxz (Finset.mem_singleton.1 h)
    have := ht {pt g (canon x), pt g (canon y), pt g (canon z)} (by
        intro n hn
        rcases Finset.mem_insert.1 hn with rfl | hn
        · exact hPx
        rcases Finset.mem_insert.1 hn with rfl | hn
        · exact hPy
        · rw [Finset.mem_singleton.1 hn]; exact hPz) (by
        intro m hm n hn hmn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm hn
        rcases hm with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl
        · exact absurd rfl hmn
        · exact oxy
        · exact oxz
        · rw [real_inner_comm]; exact oxy
        · exact absurd rfl hmn
        · exact oyz
        · rw [real_inner_comm]; exact oxz
        · rw [real_inner_comm]; exact oyz
        · exact absurd rfl hmn) hcard
    rw [Finset.sum_insert, Finset.sum_pair nyz, ← add_assoc] at this
    · exact this
    · intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact nxy h
      · exact nxz (Finset.mem_singleton.1 h)

theorem canon_heavy : ∀ x ∈ heavy, canon x = x := by decide

theorem canon_light : ∀ x ∈ light, canon x = x := by decide

/-- For every rotation the missing rays have total weight at least one: heavy rays count twice. -/
theorem missing_weight {A : Set S2} (hA : IsNonKS A) (g : G) :
    (2 : ENNReal) ≤ ∑ x ∈ heavy.toFinset, 2 * {g : G | pt g x ∉ A}.indicator 1 g +
      ∑ x ∈ light.toFinset, {g : G | pt g x ∉ A}.indicator 1 g := by
  classical
  obtain ⟨-, v, -, -, hp, ht⟩ := hA
  by_cases hh : ∀ x ∈ heavy, pt g x ∈ A
  · obtain ⟨x, hx, y, hy, hxy, hPx, hPy⟩ := two_missing (P := fun x => pt g x ∈ A)
      (v := fun x => v (pt g x)) (colouring hp ht g) hh
    refine le_trans ?_ le_add_self
    have hsub : ({x, y} : Finset Z3) ⊆ light.toFinset := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact List.mem_toFinset.2 hx
      · rw [Finset.mem_singleton.1 hz]
        exact List.mem_toFinset.2 hy
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_pair hxy, Set.indicator_of_mem (show g ∈ {g : G | pt g x ∉ A} from hPx),
      Set.indicator_of_mem (show g ∈ {g : G | pt g y ∉ A} from hPy)]
    simp only [Pi.one_apply]
    norm_num
  · push Not at hh
    obtain ⟨x, hx, hPx⟩ := hh
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun x =>
      2 * {g : G | pt g x ∉ A}.indicator (1 : G → ENNReal) g) (fun _ _ => zero_le)
      (List.mem_toFinset.2 hx))
    rw [Set.indicator_of_mem (show g ∈ {g : G | pt g x ∉ A} from hPx)]
    simp

theorem main : Statement := by
  classical
  intro A hA
  have hAm := hA.1
  have hfin : IsFiniteMeasure surface := by
    unfold surface
    infer_instance
  let c : ENNReal := haarG univ - share A pole
  have hmeas : ∀ x : Z3, MeasurableSet {g : G | pt g x ∈ A} := by
    intro x
    have hc : Continuous fun g : G => pt g x :=
      continuous_act.comp ((continuous_inv).prodMk continuous_const)
    exact hc.measurable hAm
  have hm : ∀ x : Z3, haarG {g : G | pt g x ∉ A} = c := by
    intro x
    have h1 : {g : G | pt g x ∉ A} = {g : G | pt g x ∈ A}ᶜ := rfl
    rw [h1, measure_compl (hmeas x) (measure_ne_top _ _)]
    congr 1
    exact share_const A (nrm x) pole
  have hint : 2 * haarG univ ≤ ∑ x ∈ heavy.toFinset, 2 * c + ∑ x ∈ light.toFinset, c := by
    have h1 : ∫⁻ _g : G, (2 : ENNReal) ∂haarG ≤ ∫⁻ g : G,
        (∑ x ∈ heavy.toFinset, 2 * {g : G | pt g x ∉ A}.indicator 1 g +
          ∑ x ∈ light.toFinset, {g : G | pt g x ∉ A}.indicator 1 g) ∂haarG :=
      lintegral_mono fun g => missing_weight hA g
    have hmi : ∀ x : Z3, Measurable ({g : G | pt g x ∉ A}.indicator (1 : G → ENNReal)) :=
      fun x => measurable_one.indicator (hmeas x).compl
    have hone : ∀ x : Z3, ∫⁻ g : G, {g : G | pt g x ∉ A}.indicator (1 : G → ENNReal) g ∂haarG =
        c := by
      intro x
      rw [← hm x]
      exact lintegral_indicator_one (hmeas x).compl
    rw [lintegral_const, lintegral_add_left (Finset.measurable_sum _ fun x _ =>
      (hmi x).const_mul 2), lintegral_finsetSum _ (fun x _ => (hmi x).const_mul 2),
      lintegral_finsetSum _ (fun x _ => hmi x)] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [lintegral_const_mul _ (hmi x), hone]
    · exact Finset.sum_congr rfl fun x _ => hone x
  rw [Finset.sum_const, Finset.sum_const, show heavy.toFinset.card = 13 by decide,
    show light.toFinset.card = 24 by decide] at hint
  have hle : share A pole ≤ haarG univ := measure_mono (subset_univ _)
  have hN : haarG univ ≠ ⊤ := measure_ne_top _ _
  have hF : share A pole ≠ ⊤ := ne_top_of_le_ne_top hN hle
  have havg := share_mul A hAm pole
  have hS : surface univ ≠ ⊤ := measure_ne_top _ _
  have hSA : surface A ≠ ⊤ := measure_ne_top _ _
  -- passage to real numbers
  have hNpos : 0 < (haarG univ).toReal := ENNReal.toReal_pos haarG_univ_ne_zero hN
  have hc : c.toReal = (haarG univ).toReal - (share A pole).toReal :=
    ENNReal.toReal_sub_of_le hle hN
  have hcT : c ≠ ⊤ := ne_top_of_le_ne_top hN tsub_le_self
  have hint' : 2 * (haarG univ).toReal ≤ 50 * c.toReal := by
    have h1 := ENNReal.toReal_mono (by
      simp only [nsmul_eq_mul]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num)
        (ENNReal.mul_ne_top (by norm_num) hcT), ENNReal.mul_ne_top (by norm_num) hcT⟩) hint
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by
      simp only [nsmul_eq_mul]
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) hcT)) (by
      simp only [nsmul_eq_mul]
      exact ENNReal.mul_ne_top (by norm_num) hcT)] at h1
    simp only [nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, Nat.cast_ofNat] at h1
    linarith
  have havg' : (share A pole).toReal * (surface univ).toReal =
      (haarG univ).toReal * (surface A).toReal := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, havg]
  have hfinal : (surface A).toReal ≤ 24 / 25 * (surface univ).toReal := by
    have hs0 : 0 ≤ (surface univ).toReal := ENNReal.toReal_nonneg
    have h1 : (share A pole).toReal ≤ 24 / 25 * (haarG univ).toReal := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hs0
    rw [havg'] at h2
    have h3 : (haarG univ).toReal * (surface A).toReal ≤
        (haarG univ).toReal * (24 / 25 * (surface univ).toReal) := by linarith
    exact le_of_mul_le_mul_left h3 hNpos
  rw [← ENNReal.ofReal_toReal hSA, ← ENNReal.ofReal_toReal hS,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hfinal

end KSMeasure
