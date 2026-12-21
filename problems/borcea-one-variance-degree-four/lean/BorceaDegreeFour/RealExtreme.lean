import BorceaDegreeFour.Nearest

set_option autoImplicit false

/-!
# The additional statement: an extreme zero of a polynomial with real zeros

`main_real_extreme : StatementRealExtreme`. Let `a` be the smallest zero of `F` (all zeros real,
`deg F = n ≥ 2`). If `a` is multiple it is itself critical (`exists_critical_of_multiple`).
Otherwise let `a + g` (`g > 0`) be the smallest real part of the other zeros and
`φ(x) = ∑_k 1/(x - z_k)` on the real line, so `F'(x) = F(x) φ(x)` off the zeros
(`Splits.eval_derivative_eq_eval_mul_sum`). At `m = a + g/2` the term of `a` equals `2/g` and the
term of the nearest other zero equals `-2/g`, all other terms are negative: `φ(m) ≤ 0`. At
`x₀ = a + g/(n + 1)`: `φ(x₀) ≥ (n + 1)/g - (n - 1)/(g - g/(n + 1)) = (n + 1)/(g n) > 0`. The
intermediate value theorem gives a critical point `x ∈ [x₀, m]`; since `x ≤ m`, the zero `a` is a
nearest zero of `x`, and `exists_critical_of_nearest` closes (`exists_critical_of_smallest`).
The largest zero follows by the reflection `z ↦ -z` (`exists_critical_of_largest`), which keeps
`σ_1` (`pVariance_comp_neg`).

The proof uses a critical point in `(a, m]` and the nearest-zero bound (Lemma 3(c) of the note);
no lower bound of `σ_1` by the diameter is needed. Lemma 19 and Theorem 2 of the note.
-/

namespace BorceaDegreeFour

open Polynomial

/-- On the real line the logarithmic derivative of a real-rooted polynomial is real. -/
lemma sum_inv_real (s : Multiset ℂ) (x : ℝ) (hs : ∀ z ∈ s, z.im = 0) :
    (s.map fun z => 1 / ((x : ℂ) - z)).sum = (((s.map fun z => 1 / (x - z.re)).sum : ℝ) : ℂ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_add]
    rw [ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw))]
    have hz : z = (z.re : ℂ) :=
      Complex.ext (by simp) (by simp [hs z (Multiset.mem_cons_self z s)])
    conv_lhs => rw [hz]
    push_cast
    ring

/-- Distance on the real line. -/
lemma norm_sub_real (z : ℂ) (x : ℝ) (hz : z.im = 0) : ‖z - (x : ℂ)‖ = |z.re - x| := by
  have : z - (x : ℂ) = ((z.re - x : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz])
  rw [this, Complex.norm_real, Real.norm_eq_abs]

/-- `StatementRealExtreme` at the smallest zero. -/
theorem exists_critical_of_smallest (F : ℂ[X]) (hF : 2 ≤ F.natDegree)
    (hreal : ∀ z ∈ F.roots, z.im = 0) (a : ℂ) (ha : a ∈ F.roots)
    (hmin : ∀ z ∈ F.roots, a.re ≤ z.re) :
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  by_cases hm : 1 < F.rootMultiplicity a
  · exact exists_critical_of_multiple F (by omega) a hm
  have hpos := (rootMultiplicity_pos hF0).mpr ((mem_roots hF0).mp ha)
  have hcount : F.roots.count a = 1 := by rw [count_roots]; omega
  set R := F.roots.erase a with hR
  have hroots : F.roots = a ::ₘ R := (Multiset.cons_erase ha).symm
  have hcard : Multiset.card F.roots = F.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hRcard : Multiset.card R = F.natDegree - 1 := by
    rw [hR, Multiset.card_erase_of_mem ha, hcard, Nat.pred_eq_sub_one]
  have haR : a ∉ R := by
    intro h
    have h1 := Multiset.count_pos.mpr h
    rw [hR, Multiset.count_erase_self, hcount] at h1
    omega
  have hRne : R ≠ 0 := by
    intro h
    rw [h, Multiset.card_zero] at hRcard
    omega
  have ha_im : a.im = 0 := hreal a ha
  have hRmem : ∀ z ∈ R, z ∈ F.roots := fun z hz => Multiset.mem_of_mem_erase hz
  have hRgt : ∀ z ∈ R, a.re < z.re := by
    intro z hz
    rcases (hmin z (hRmem z hz)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hza : z = a := Complex.ext h.symm (by rw [hreal z (hRmem z hz), ha_im])
      exact haR (hza ▸ hz)
  obtain ⟨z₀, hz₀, hz₀min⟩ := Multiset.exists_min_image Complex.re hRne
  set g := z₀.re - a.re with hg
  have hg0 : 0 < g := by linarith [hRgt z₀ hz₀]
  have hRge : ∀ z ∈ R, a.re + g ≤ z.re := fun z hz => by linarith [hz₀min z hz]
  set n : ℝ := (F.natDegree : ℝ) with hn_def
  have hn : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hF
  set δ := g / (n + 1) with hδ
  have hδ0 : 0 < δ := div_pos hg0 (by linarith)
  have hδg : δ ≤ g / 2 := div_le_div_of_nonneg_left hg0.le (by norm_num) (by linarith)
  set x₀ := a.re + δ with hx₀
  set m := a.re + g / 2 with hm_def
  set φ : ℝ → ℝ := fun x => (F.roots.map fun z => 1 / (x - z.re)).sum with hφ
  have hsplit : ∀ x, φ x = 1 / (x - a.re) + (R.map fun z => 1 / (x - z.re)).sum := by
    intro x
    simp only [hφ, hroots, Multiset.map_cons, Multiset.sum_cons]
  -- the sign at `m`
  have hφm : φ m ≤ 0 := by
    have hR0 : R = z₀ ::ₘ R.erase z₀ := (Multiset.cons_erase hz₀).symm
    have hrest : ((R.erase z₀).map fun z => 1 / (m - z.re)).sum ≤ 0 := by
      have h := Multiset.sum_map_le_sum_map (fun z => 1 / (m - z.re)) (fun _ => (0 : ℝ))
        (s := R.erase z₀) (fun z hz => by
          have := hRge z (Multiset.mem_of_mem_erase hz)
          exact one_div_nonpos.mpr (by linarith))
      simpa [Multiset.map_const', Multiset.sum_replicate] using h
    rw [hsplit, hR0, Multiset.map_cons, Multiset.sum_cons]
    have e1 : 1 / (m - a.re) = 2 / g := by
      rw [hm_def, show a.re + g / 2 - a.re = g / 2 by ring, one_div_div]
    have e2 : 1 / (m - z₀.re) = -(2 / g) := by
      rw [hm_def, show a.re + g / 2 - z₀.re = -(g / 2) by rw [hg]; ring,
        one_div_neg_eq_neg_one_div, one_div_div]
    rw [e1, e2]
    linarith
  -- the sign at `x₀`
  have hφx₀ : 0 < φ x₀ := by
    have hgd : 0 < g - δ := by linarith
    have hterm : ∀ z ∈ R, -(1 / (g - δ)) ≤ 1 / (x₀ - z.re) := by
      intro z hz
      have hz' := hRge z hz
      have h := one_div_le_one_div_of_neg_of_le (show -(g - δ) < 0 by linarith)
        (show x₀ - z.re ≤ -(g - δ) by rw [hx₀]; linarith)
      rw [one_div_neg_eq_neg_one_div] at h
      exact h
    have hsum : (Multiset.card R : ℝ) * -(1 / (g - δ)) ≤ (R.map fun z => 1 / (x₀ - z.re)).sum := by
      have h := Multiset.sum_map_le_sum_map (fun _ => -(1 / (g - δ))) (fun z => 1 / (x₀ - z.re))
        (s := R) hterm
      simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using h
    have hcR : (Multiset.card R : ℝ) = n - 1 := by
      rw [hRcard, Nat.cast_sub (by omega : 1 ≤ F.natDegree), Nat.cast_one]
    rw [hcR] at hsum
    have e : 1 / (x₀ - a.re) + (n - 1) * -(1 / (g - δ)) = (n + 1) / (g * n) := by
      rw [hx₀, hδ]
      have hn1 : n + 1 ≠ 0 := by linarith
      have hgn : g - g / (n + 1) = g * n / (n + 1) := by field_simp; ring
      rw [show a.re + g / (n + 1) - a.re = g / (n + 1) by ring, hgn]
      field_simp
      ring
    have hpos' : 0 < (n + 1) / (g * n) := div_pos (by linarith) (mul_pos hg0 (by linarith))
    rw [hsplit]
    linarith
  -- continuity and the intermediate value theorem
  have hcont : ContinuousOn φ (Set.Icc x₀ m) := by
    apply continuousOn_multiset_sum
    intro z hz
    apply ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
    intro x hx
    rcases Multiset.mem_cons.mp (hroots ▸ hz) with h | h
    · rw [h]; have := hx.1; rw [hx₀] at this
      exact ne_of_gt (show (0 : ℝ) < x - a.re by linarith)
    · have := hRge z h; have := hx.2; rw [hm_def] at this
      exact ne_of_lt (show x - z.re < 0 by linarith)
  obtain ⟨x, hx, hφx⟩ := intermediate_value_Icc' (by rw [hx₀, hm_def]; linarith) hcont
    ⟨hφm, hφx₀.le⟩
  -- `x` is a critical point and `a` is a nearest zero of it
  have hxa : a.re + δ ≤ x := hx.1
  have hxm : x ≤ a.re + g / 2 := hx.2
  have hne : ∀ z ∈ F.roots, (x : ℂ) ≠ z := by
    intro z hz h
    have hre : x = z.re := by rw [← h, Complex.ofReal_re]
    rcases Multiset.mem_cons.mp (hroots ▸ hz) with h' | h'
    · rw [h'] at hre; linarith
    · have := hRge z h'; linarith
  have hFx : F.eval (x : ℂ) ≠ 0 := fun h => hne _ ((mem_roots hF0).mpr h) rfl
  have hdF : (derivative F).eval (x : ℂ) = 0 := by
    rw [(IsAlgClosed.splits F).eval_derivative_eq_eval_mul_sum hFx, sum_inv_real _ x hreal]
    have : (F.roots.map fun z => 1 / (x - z.re)).sum = 0 := hφx
    rw [this, Complex.ofReal_zero, mul_zero]
  have hd : derivative F ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hw : (x : ℂ) ∈ (derivative F).roots := (mem_roots hd).mpr hdF
  refine exists_critical_of_nearest F (by omega) a x hw fun z hz => ?_
  rw [norm_sub_real a x ha_im, norm_sub_real z x (hreal z hz)]
  rcases Multiset.mem_cons.mp (hroots ▸ hz) with h' | h'
  · rw [h']
  · have := hRge z h'
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- The reflection `z ↦ -z` keeps `σ_1`. -/
lemma pVariance_comp_neg (F : ℂ[X]) : pVariance 1 (F.comp (-X)) = pVariance 1 F := by
  rw [pVariance_one_eq, pVariance_one_eq]
  have h : ∀ c, meanDist (F.comp (-X)) c = meanDist F (-c) := by
    intro c
    unfold meanDist
    rw [roots_comp_neg_X, natDegree_comp, natDegree_neg, natDegree_X, mul_one, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp_apply]
    rw [← norm_neg]
    congr 1
    ring
  simp_rw [h]
  exact neg_surjective.iInf_comp (meanDist F)

/-- `StatementRealExtreme` at the largest zero, by the reflection `z ↦ -z`. -/
theorem exists_critical_of_largest (F : ℂ[X]) (hF : 2 ≤ F.natDegree)
    (hreal : ∀ z ∈ F.roots, z.im = 0) (a : ℂ) (ha : a ∈ F.roots)
    (hmax : ∀ z ∈ F.roots, z.re ≤ a.re) :
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F := by
  have hGdeg : (F.comp (-X)).natDegree = F.natDegree := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have hGroots := roots_comp_neg_X F
  obtain ⟨ζ, hζ, hle⟩ := exists_critical_of_smallest (F.comp (-X)) (hGdeg ▸ hF)
    (by
      intro z hz
      rw [hGroots] at hz
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
      simp [hreal w hw])
    (-a) (by rw [hGroots]; exact Multiset.mem_map_of_mem _ ha)
    (by
      intro z hz
      rw [hGroots] at hz
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
      simp only [Complex.neg_re, neg_le_neg_iff]
      exact hmax w hw)
  have hdG : derivative (F.comp (-X)) = -(derivative F).comp (-X) := by
    rw [derivative_comp, derivative_neg, derivative_X]
    ring
  rw [hdG, roots_neg, roots_comp_neg_X] at hζ
  obtain ⟨w, hw, hwζ⟩ := Multiset.mem_map.mp hζ
  refine ⟨w, hw, ?_⟩
  rw [pVariance_comp_neg] at hle
  calc ‖a - w‖ = ‖-a - ζ‖ := by rw [← hwζ, ← norm_neg]; congr 1; ring
    _ ≤ pVariance 1 F := hle

/-- The additional statement: Borcea's conjecture at `p = 1` for an extreme zero of a polynomial
with real zeros. -/
theorem main_real_extreme : StatementRealExtreme := by
  intro F hF hreal a ha h
  rcases h with h | h
  · exact exists_critical_of_smallest F hF hreal a ha h
  · exact exists_critical_of_largest F hF hreal a ha h

/-- The hypotheses of `main_real_extreme` are satisfiable, in the telescope form of the gate
(`z (z - 1)` with its smallest zero `0`). -/
theorem main_real_extreme_telescope :
    ∃ F : ℂ[X], ∃ (_ : 2 ≤ F.natDegree), ∃ (_ : ∀ z ∈ F.roots, z.im = 0), ∃ a : ℂ,
      ∃ (_ : a ∈ F.roots),
        ∃ (_ : (∀ z ∈ F.roots, a.re ≤ z.re) ∨ (∀ z ∈ F.roots, z.re ≤ a.re)), True := by
  obtain ⟨h1, h2, a, ha, h3⟩ := witness
  exact ⟨witnessPoly, h1, h2, a, ha, Or.inl h3, trivial⟩

end BorceaDegreeFour
