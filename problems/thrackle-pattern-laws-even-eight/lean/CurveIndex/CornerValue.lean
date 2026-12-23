import CurveIndex.Assembly
import CurveIndex.Corner

/-!
# Corner values: the index of a closed curve on a small circle about a corner of the arc

At the corner `y = ρ 1` of the arc, a closed curve that near `y` consists of points of the arc and
of one leg `α` arriving at `y` meets every small circle about `y` in exactly two points: the point
of the arc and the point of the leg (`exists_circle_once` for both). The circle is run from the
point of the arc as the angle decreases (clockwise). On the open arc of the circle from the arc's
point clockwise to the leg's point, the index equals the index on the left of the arc
(`exists_end_side` at the arc's point, direction `-1`); on the remaining open arc it equals the
index on the right (direction `+1`, one full turn earlier). This is the position of a corner leg end
in the cyclic order of Filkovic, Definition 2.4 (clockwise around `y`, starting after `r`).
-/

namespace CurveIndex

open Set Complex Filter Topology
open scoped Real

noncomputable section

/-- The circle about `y` through `q`, by the angle `φ` measured from `q` (counterclockwise for
increasing `φ`, so clockwise as `φ` decreases). -/
def circ (y q : ℂ) (φ : ℝ) : ℂ := y + (q - y) * exp (φ * I)

theorem circ_zero (y q : ℂ) : circ y q 0 = q := by
  simp [circ]

theorem continuous_circ (y q : ℂ) : Continuous (circ y q) := by
  unfold circ
  fun_prop

theorem norm_circ_sub (y q : ℂ) (φ : ℝ) : ‖circ y q φ - y‖ = ‖q - y‖ := by
  simp [circ, norm_exp_ofReal_mul_I]

theorem circ_sub_two_pi (y q : ℂ) (φ : ℝ) : circ y q (φ - 2 * π) = circ y q φ := by
  unfold circ
  have e : ((φ - 2 * π : ℝ) : ℂ) * I = (φ : ℂ) * I - 2 * π * I := by push_cast; ring
  rw [e, exp_sub, exp_two_pi_mul_I, div_one]

theorem hasDerivAt_circ_zero (y q : ℂ) : HasDerivAt (circ y q) (I * (q - y)) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * I) I 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I
  have h2 := (h1.cexp.const_mul (q - y)).const_add y
  unfold circ
  refine h2.congr_deriv ?_
  simp only [ofReal_zero, zero_mul, exp_zero, one_mul]
  ring

/-- Two angles less than one full turn apart that give the same point of the circle are equal. -/
theorem circ_inj {y q : ℂ} (hq : q - y ≠ 0) {φ φ' : ℝ} (h1 : φ' - 2 * π < φ)
    (h2 : φ < φ' + 2 * π) (he : circ y q φ = circ y q φ') : φ = φ' := by
  unfold circ at he
  have e : exp ((φ : ℂ) * I) = exp ((φ' : ℂ) * I) :=
    mul_left_cancel₀ hq (add_left_cancel he)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e
  have him := congrArg Complex.im hn
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, add_im, intCast_re, intCast_im,
    mul_re, re_ofNat, im_ofNat] at him
  have hφ : φ - φ' = n * (2 * π) := by linarith
  have hpi := Real.pi_pos
  have hn1 : (n : ℝ) < 1 := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  have hn2 : (-1 : ℝ) < n := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  have hn0 : n = 0 := by
    have a : n < 1 := by exact_mod_cast hn1
    have b : -1 < n := by exact_mod_cast hn2
    omega
  rw [hn0, Int.cast_zero, zero_mul] at hφ
  linarith

/-- Let the closed curve `γ` have near `y` (radius `R`) only points of `ρ` and of `α`. Then for every
 small `r` the circle of radius `r` about `y` meets the arc once, at `ρ s_r`, and the leg once, at
 `α t_r = circ y (ρ s_r) ψ` with `ψ ∈ (-2π, 0)`, and for all small `h`: on the angles `φ ∈ (ψ, 0)`
 (clockwise from the arc to the leg) the index of `γ` equals the index on the left of the arc, `ind
 γ (ρ s_r + h i ρ'(s_r))`; on `φ ∈ (-2π, ψ)` it equals the index on the right. -/
theorem corner_circle_values {γ ρ α : ℝ → ℂ} {y : ℂ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hρy : ρ 1 = y)
    (hα : ContDiff ℝ 1 α) (hαy : α 1 = y) (hαmiss : ∀ t ∈ Ico (0 : ℝ) 1, α t ≠ y)
    (hαreg : deriv α 1 ≠ 0)
    (hαρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, α t = ρ s → t = 1)
    {R : ℝ} (hR : 0 < R)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - y‖ < R →
      (∃ s ∈ Icc (0 : ℝ) 1, γ t = ρ s) ∨ (∃ u ∈ Icc (0 : ℝ) 1, γ t = α u)) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - y‖ = r ∧
      ∃ tr ∈ Ioo (0 : ℝ) 1, ‖α tr - y‖ = r ∧ ∃ ψ ∈ Ioo (-(2 * π)) 0,
        α tr = circ y (ρ sr) ψ ∧ ∃ h₀ > 0, ∀ h ∈ Ioc (0 : ℝ) h₀,
          (∀ φ ∈ Ioo ψ 0,
            ind γ (circ y (ρ sr) φ) = ind γ (ρ sr + (h : ℂ) * I * deriv ρ sr)) ∧
          (∀ φ ∈ Ioo (-(2 * π)) ψ,
            ind γ (circ y (ρ sr) φ) = ind γ (ρ sr + ((-h : ℝ) : ℂ) * I * deriv ρ sr)) := by
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hρmiss : ∀ t ∈ Ico (0 : ℝ) 1, ρ t ≠ y := fun t ht h =>
    absurd (hinj ⟨ht.1, ht.2.le⟩ h1I (h.trans hρy.symm)) (ne_of_lt ht.2)
  obtain ⟨r₁, hr₁, Hρ⟩ := exists_circle_once hρ hρy hρmiss (hreg 1 h1I)
  obtain ⟨r₂, hr₂, Hα⟩ := exists_circle_once hα hαy hαmiss hαreg
  refine ⟨min (min r₁ r₂) (R / 2), lt_min (lt_min hr₁ hr₂) (by linarith), fun r hr => ?_⟩
  have hr1 : r < r₁ := hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r < r₂ := hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrR : r < R / 2 := hr.2.trans_le (min_le_right _ _)
  obtain ⟨sr, hsr, hρr, hρu, hρx⟩ := Hρ r ⟨hr.1, hr1⟩
  obtain ⟨tr, htr, hαr, hαu, -⟩ := Hα r ⟨hr.1, hr2⟩
  have hsrI : sr ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hsr
  have htrI : tr ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self htr
  set q := ρ sr with hqdef
  have hqy : q - y ≠ 0 := by
    intro h
    rw [h, norm_zero] at hρr
    linarith [hr.1]
  -- the angle of the leg's point, measured from the arc's point
  set z := (α tr - y) / (q - y) with hz
  have hzn : ‖z‖ = 1 := by rw [hz, norm_div, hαr, hρr, div_self hr.1.ne']
  have hαq : α tr ≠ q := fun h =>
    absurd (hαρ tr htrI sr hsrI h) (ne_of_lt htr.2)
  have hz1 : z ≠ 1 := by
    intro h
    rw [hz, div_eq_one_iff_eq hqy] at h
    exact hαq (by linear_combination h)
  have hzexp : exp ((arg z : ℂ) * I) = z := by
    have := norm_mul_exp_arg_mul_I z
    rwa [hzn, ofReal_one, one_mul] at this
  have harg0 : arg z ≠ 0 := by
    intro h
    apply hz1
    rw [← hzexp, h, ofReal_zero, zero_mul, exp_zero]
  have hpi := Real.pi_pos
  set ψ : ℝ := if 0 < arg z then arg z - 2 * π else arg z with hψ
  have hψmem : ψ ∈ Ioo (-(2 * π)) 0 := by
    have h1 := neg_pi_lt_arg z
    have h2 := arg_le_pi z
    rw [hψ]
    split_ifs with h
    · constructor <;> linarith
    · exact ⟨by linarith, lt_of_le_of_ne (not_lt.1 h) harg0⟩
  have hαψ : α tr = circ y q ψ := by
    have hc : circ y q ψ = circ y q (arg z) := by
      rw [hψ]
      split_ifs
      · exact circ_sub_two_pi y q (arg z)
      · rfl
    rw [hc, circ, hzexp, hz, mul_div_cancel₀ _ hqy]
    ring
  -- the circle meets the curve only at the angles 0 and ψ (within one turn)
  have hmeet : ∀ φ ∈ Ioo (-(2 * π)) 0, φ ≠ ψ → ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ circ y q φ := by
    intro φ hφ hφψ t ht he
    have hn : ‖γ t - y‖ = r := by rw [he, norm_circ_sub, hρr]
    rcases hloc t ht (by rw [hn]; linarith) with ⟨s, hs, hγs⟩ | ⟨u, hu, hγu⟩
    · have hs' : s = sr := hρu s hs (by rw [← hγs, hn])
      have e : circ y q φ = circ y q 0 := by rw [circ_zero, ← he, hγs, hs']
      have := circ_inj hqy (by linarith [hφ.1]) (by linarith [hφ.2]) e
      linarith [hφ.2]
    · have hu' : u = tr := hαu u hu (by rw [← hγu, hn])
      have e : circ y q φ = circ y q ψ := by rw [← hαψ, ← he, hγu, hu']
      exact hφψ (circ_inj hqy (by linarith [hφ.1, hψmem.2]) (by linarith [hφ.2, hψmem.1]) e)
  -- near the arc's point the curve has only points of the arc
  obtain ⟨m, hm, hfar⟩ := exists_sep_arcs hα.continuous.continuousOn
    (continuousOn_const : ContinuousOn (fun _ : ℝ => q) (Icc 0 0))
    (fun t ht _ _ h => hqy (by rw [← h, hαρ t ht sr hsrI h, hαy, sub_self]))
  have hlocQ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - q‖ < min m (R / 2) →
      ∃ s' ∈ Icc (0 : ℝ) 1, γ t = ρ s' := by
    intro t ht hlt
    have hy : ‖γ t - y‖ < R := by
      calc ‖γ t - y‖ = ‖(γ t - q) + (q - y)‖ := by ring_nf
        _ ≤ ‖γ t - q‖ + ‖q - y‖ := norm_add_le _ _
        _ < R := by rw [hρr]; linarith [min_le_right m (R / 2)]
    rcases hloc t ht hy with hp | ⟨u, hu, hγu⟩
    · exact hp
    · exfalso
      have := hfar u hu 0 ⟨le_rfl, le_rfl⟩
      rw [← hγu] at this
      linarith [min_le_left m (R / 2)]
  have hd : HasDerivAt ρ (deriv ρ sr) sr := (hρ.differentiable one_ne_zero sr).hasDerivAt
  have htrv : cross (deriv ρ sr) (I * (q - y)) ≠ 0 := hρx.ne
  have hR2 : (0 : ℝ) < R / 2 := by linarith
  obtain ⟨η₁, hη₁, E₁⟩ := exists_end_side hγ hcl hρ.continuous.continuousOn hinj hsrI hd
    (hreg sr hsrI) (lt_min hm hR2) hlocQ (circ_zero y q) (hasDerivAt_circ_zero y q)
    htrv (ε := 1) (τ := -1) abs_one (by norm_num) (by linarith [hρx])
  obtain ⟨η₂, hη₂, E₂⟩ := exists_end_side hγ hcl hρ.continuous.continuousOn hinj hsrI hd
    (hreg sr hsrI) (lt_min hm hR2) hlocQ (circ_zero y q) (hasDerivAt_circ_zero y q)
    htrv (ε := -1) (τ := 1) (by norm_num) abs_one (by linarith [hρx])
  have hψ1 : (0 : ℝ) < -ψ := by linarith [hψmem.2]
  have hψ2 : (0 : ℝ) < ψ + 2 * π := by linarith [hψmem.1]
  set M := min (min η₁ η₂) (min (-ψ) (ψ + 2 * π)) with hMdef
  have hM0 : 0 < M := lt_min (lt_min hη₁ hη₂) (lt_min hψ1 hψ2)
  have hM1 : M ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hM2 : M ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hM3 : M ≤ -ψ := (min_le_right _ _).trans (min_le_left _ _)
  have hM4 : M ≤ ψ + 2 * π := (min_le_right _ _).trans (min_le_right _ _)
  set η := M / 2 with hηdef
  have hη0 : 0 < η := by linarith
  have hη1 : η < η₁ := by linarith
  have hη2 : η < η₂ := by linarith
  have hη3 : η < -ψ := by linarith
  have hη4 : η < ψ + 2 * π := by linarith
  obtain ⟨k₁, hk₁, F₁⟩ := E₁ η ⟨hη0, hη1⟩
  obtain ⟨k₂, hk₂, F₂⟩ := E₂ η ⟨hη0, hη2⟩
  refine ⟨sr, hsr, hρr, tr, htr, hαr, ψ, hψmem, hαψ, min k₁ k₂, lt_min hk₁ hk₂,
    fun h hh => ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩⟩
  · have F := F₁ h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
    rw [zero_add, neg_one_mul, one_mul] at F
    rw [← F]
    refine ind_eq_of_isPreconnected hγ hcl
      (isPreconnected_Ioo.image _ (continuous_circ y q).continuousOn) ?_ ⟨φ, hφ, rfl⟩
      ⟨-η, ⟨by linarith, by linarith⟩, rfl⟩
    rintro w ⟨φ', hφ', rfl⟩ t ht
    exact hmeet φ' ⟨by linarith [hφ'.1, hψmem.1], hφ'.2⟩ (ne_of_gt hφ'.1) t ht
  · have F := F₂ h ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
    rw [zero_add, one_mul, neg_one_mul, ← circ_sub_two_pi] at F
    rw [← F]
    refine ind_eq_of_isPreconnected hγ hcl
      (isPreconnected_Ioo.image _ (continuous_circ y q).continuousOn) ?_ ⟨φ, hφ, rfl⟩
      ⟨η - 2 * π, ⟨by linarith, by linarith⟩, rfl⟩
    rintro w ⟨φ', hφ', rfl⟩ t ht
    exact hmeet φ' ⟨hφ'.1, by linarith [hφ'.2, hψmem.2]⟩ (ne_of_lt hφ'.2) t ht

/-- **Side values with one junction (the other end of the piece at the corner `ρ 1`).** As
`exists_side_values`, for a closed curve with one leg end `ρ a` inside the arc and the piece of the
arc on `(a, 1)`: near every stretch `ρ[c, d]` with `d < 1` free of `a` only arc points; near `ρ a`
only arc points with `s ≥ a` and the closed cone on the side `εa`; the index jumps by `J` from right
to left across every point of `ρ(a, 1)` whose short normal segment meets `γ` only at its centre.
Then the effective side is `-εa` before `a` and `ε` after it. -/
theorem exists_side_values_one {γ ρ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hstretch : ∀ c d : ℝ, 0 ≤ c → d < 1 → a ∉ Icc c d → ∃ R > 0,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc c d, ‖γ t - ρ s‖ < R → ∃ s' ∈ Icc (0 : ℝ) 1, γ t = ρ s')
    {εa θa Ra : ℝ} (hεa : |εa| = 1) (hθa : 0 < θa) (hRa : 0 < Ra)
    (hloca : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - ρ a‖ < Ra →
      (∃ s ∈ Icc (0 : ℝ) 1, 0 ≤ 1 * (s - a) ∧ γ t = ρ s) ∨
        θa * ‖γ t - ρ a‖ ≤ εa * cross (deriv ρ a) (γ t - ρ a))
    {J : ℤ} (hjump : ∀ x ∈ Ioo a 1, ∀ h : ℝ, 0 < h → (∀ u ∈ Icc (-h) h, ∀ t ∈ Icc (0 : ℝ) 1,
        γ t = ρ x + (u : ℂ) * I * deriv ρ x → u = 0) →
      ind γ (ρ x + (h : ℂ) * I * deriv ρ x) - ind γ (ρ x + ((-h : ℝ) : ℂ) * I * deriv ρ x) = J) :
    ∃ W : ℝ → ℤ, ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ a → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0,
      ∀ h ∈ Ioc 0 h₀, ind γ (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
        W h + if 0 < (if s < a then -εa else ε) then J else 0 := by
  obtain ⟨δa, hδa, hja⟩ :=
    exists_junction hγ hcl hρ hinj hreg ⟨ha, ha1⟩ hεa abs_one hθa hRa hloca
  set δ := min (δa / 2) (min (a / 2) ((1 - a) / 3)) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ δa / 2 := min_le_left _ _
  have hδ3 : δ ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ5 : δ ≤ (1 - a) / 3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hA₀, hhA₀, hA⟩ := hja δ ⟨hδ, by linarith⟩
  have hlink : ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 → a ∉ Icc (min x y) (max x y) →
      ∃ h₀ > 0, ∀ u : ℝ, 0 < |u| → |u| ≤ h₀ → sideIdx γ ρ x u = sideIdx γ ρ y u := by
    intro x y hx0 hx1 hy0 hy1 hax
    have h0 : 0 ≤ min x y := le_min hx0.le hy0.le
    have h1 : max x y ≤ 1 := max_le hx1.le hy1.le
    obtain ⟨R, hR, hloc⟩ := hstretch _ _ h0 (max_lt hx1 hy1) hax
    exact exists_side_link hγ hcl hρ hinj hreg h0 h1 hR hloc
  have hJ : ∀ h ∈ Ioc 0 hA₀, sideIdx γ ρ (a + δ) h - sideIdx γ ρ (a + δ) (-h) = J := by
    intro h hh
    have h3 := (hA h hh).2.2
    rw [one_mul] at h3
    exact hjump (a + δ) ⟨by linarith, by linarith⟩ h hh.1 h3
  have hval : ∀ h ∈ Ioc 0 hA₀, ∀ e : ℝ, |e| = 1 → sideIdx γ ρ (a + δ) (e * h) =
      sideIdx γ ρ (a + δ) (-h) + if 0 < e then J else 0 := by
    intro h hh e he
    rcases (abs_eq zero_le_one).1 he with rfl | rfl
    · rw [one_mul, if_pos one_pos]; linarith [hJ h hh]
    · rw [neg_one_mul, if_neg (by norm_num)]; ring
  have hεa' : |-εa| = 1 := by rw [abs_neg, hεa]
  have habs : ∀ e h : ℝ, |e| = 1 → 0 < h → |e * h| = h := fun e h he hh => by
    rw [abs_mul, he, one_mul, abs_of_pos hh]
  refine ⟨fun h => sideIdx γ ρ (a + δ) (-h), fun s hs hsa ε hε => ?_⟩
  rcases lt_or_gt_of_ne hsa with hsa' | hsa'
  · -- before a
    obtain ⟨h₁, hh₁, hL⟩ := hlink s (a - δ) hs.1 hs.2 (by linarith) (by linarith)
      (fun h => absurd h.2 (not_le.2 (max_lt hsa' (by linarith))))
    refine ⟨min h₁ hA₀, lt_min hh₁ hhA₀, fun h hh => ?_⟩
    have hhA : h ∈ Ioc 0 hA₀ := ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
    obtain ⟨h1A, h2A, -⟩ := hA h hhA
    rw [one_mul] at h1A
    change sideIdx γ ρ s (ε * h) = _
    rw [if_pos hsa']
    calc sideIdx γ ρ s (ε * h) = sideIdx γ ρ (a - δ) (ε * h) :=
          hL _ (by rw [habs ε h hε hh.1]; exact hh.1)
            (by rw [habs ε h hε hh.1]; exact hh.2.trans (min_le_left _ _))
      _ = sideIdx γ ρ (a - δ) (-εa * h) := sideIdx_sign (x := a - δ) (h := h) hε hεa' h1A
      _ = sideIdx γ ρ (a + δ) (-εa * h) := h2A
      _ = _ := hval h hhA (-εa) hεa'
  · -- after a
    obtain ⟨h₁, hh₁, hL⟩ := hlink s (a + δ) hs.1 hs.2 (by linarith) (by linarith)
      (fun h => absurd h.1 (not_le.2 (lt_min hsa' (by linarith))))
    refine ⟨min h₁ hA₀, lt_min hh₁ hhA₀, fun h hh => ?_⟩
    have hhA : h ∈ Ioc 0 hA₀ := ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
    change sideIdx γ ρ s (ε * h) = _
    rw [if_neg (not_lt.2 hsa'.le)]
    calc sideIdx γ ρ s (ε * h) = sideIdx γ ρ (a + δ) (ε * h) :=
          hL _ (by rw [habs ε h hε hh.1]; exact hh.1)
            (by rw [habs ε h hε hh.1]; exact hh.2.trans (min_le_left _ _))
      _ = _ := hval h hhA ε hε

/-- The effective side of `exists_side_values_one` read in the cyclic order of Definition 2.4, with
the first leg end at the corner `y` (any position `p₁ ∈ (1, 2)`, the gap of `y`). A fixed
finite case analysis over the order of `s, s₂` and the two signs. -/
theorem cycInd_corner_y {s₂ s ε ε₂ p₁ : ℝ} (hs₂ : s₂ ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hsb : s ≠ s₂) (hε : |ε| = 1) (hε₂ : |ε₂| = 1) (hp₁ : p₁ ∈ Ioo (1 : ℝ) 2) :
    (if 0 < (if s < s₂ then -ε₂ else ε) then (1 : ℤ) else 0) =
      1 - cycInd p₁ (kpos s₂ ε₂) (kpos s ε) := by
  obtain ⟨h20, h21⟩ := hs₂
  obtain ⟨h0, h1⟩ := hs
  obtain ⟨hp0, hp1⟩ := hp₁
  have hn : ¬ (0 : ℝ) < -1 := by norm_num
  rcases (abs_eq zero_le_one).1 hε₂ with rfl | rfl <;> simp only [kpos_one, kpos_neg_one]
  · simp only [cycInd_of_gt (show s₂ < p₁ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsb with hb | hb <;>
      simp only [hb, not_lt.2 hb.le, if_true, if_false] <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      split_ifs <;>
      first | (norm_num; done) | (exfalso; linarith)
  · simp only [cycInd_of_lt (show p₁ < 3 - s₂ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsb with hb | hb <;>
      simp only [hb, not_lt.2 hb.le, if_true, if_false] <;>
      (try simp only [neg_neg]) <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      split_ifs <;>
      first | (norm_num; done) | (exfalso; linarith)

/-- Then for every position `p₁` in the gap `(1, 2)` of `y` there is one value `W h` for each normal
 distance with `ind Â (ρ s + ε h i ρ'(s)) = W h - [kpos s ε ∈ (p₁, kpos s₂ ε₂)]` at every interior
 `s ≠ s₂`: the same law as `hat_ind_sides` (`j = -1`), with the corner end anywhere in the gap of
 `y`. -/
theorem hat_ind_sides_corner {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs₂ : s₂ ∈ Ioo (0 : ℝ) 1)
    (h1 : ℓ₁ 0 = ρ 1) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    {w₂ : ℂ} (hd₂ : HasDerivAt ℓ₂ w₂ 1) {ε₂ : ℝ} (hε₂ : |ε₂| = 1)
    (hside₂ : ε₂ * cross (deriv ρ s₂) w₂ < 0) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (1 : ℝ) 2) :
    ∃ W : ℝ → ℤ, ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ s₂ → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0,
      ∀ h ∈ Ioc 0 h₀, ind (hatCurve ℓ₁ ℓ₂ ρ 1 s₂) (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
        W h - cycInd p₁ (kpos s₂ ε₂) (kpos s ε) := by
  have hs₁I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs₂I : s₂ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs₂
  have hs : (1 : ℝ) ≠ s₂ := (ne_of_lt hs₂.2).symm
  have hγ := continuousOn_hatCurve hℓ₁ hℓ₂ hρ.continuous.continuousOn hs₁I hs₂I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := s₂) h1
  have htr₂ : cross (deriv ρ s₂) w₂ ≠ 0 := fun h => by
    rw [h, mul_zero] at hside₂; exact lt_irrefl 0 hside₂
  have hsd₂ : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 1 → 0 < ε₂ * (u - 1) * cross (deriv ρ s₂) w₂ := by
    intro u hu hne
    have hu1 : u - 1 < 0 := by linarith [lt_of_le_of_ne hu.2 hne]
    rw [mul_comm ε₂ (u - 1), mul_assoc]
    exact mul_pos_of_neg_of_neg hu1 hside₂
  have hℓ₂once : ∀ u ∈ Icc (0 : ℝ) 1, ℓ₂ u = ρ s₂ → u = 1 := fun u hu h => hm₂ u hu s₂ hs₂I h
  have hℓ₁miss : ∀ u ∈ Icc (0 : ℝ) 1, ℓ₁ u ≠ ρ s₂ := fun u hu h => by
    have e := hm₁ u hu s₂ hs₂I h
    rw [e, h1] at h
    exact hs (hinj hs₁I hs₂I h)
  obtain ⟨θa, hθa, Ra, hRa, hloca⟩ := exists_hloc_junction
    (γ := hatCurve ℓ₁ ℓ₂ ρ 1 s₂) (σ := 1) hℓ₂ hℓ₁ h2 hℓ₂once hℓ₁miss hd₂ htr₂ hsd₂ hε₂
    (fun t ht => by
      obtain ⟨u, hu, he | he | he⟩ :=
        hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := 1) (s₂ := s₂) ht
      · exact Or.inr (Or.inr ⟨u, hu, he⟩)
      · exact Or.inr (Or.inl ⟨u, hu, he⟩)
      · refine Or.inl ⟨_, subarc_param_mem hs₂I hs₁I hu, ?_, he⟩
        have e : 1 * (s₂ + u * (1 - s₂) - s₂) = u * (1 - s₂) := by ring
        rw [e]
        exact mul_nonneg (by linarith [hu.1]) (by linarith [hs₂.2]))
  have hu₀x : ∀ x : ℝ, x = s₂ + (x - s₂) / (1 - s₂) * (1 - s₂) := fun x => by
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hs)]; ring
  obtain ⟨W, hW⟩ := exists_side_values_one hγ hcl hρ hinj hreg hs₂.1 hs₂.2
    (fun c d hc hd ha => exists_hat_stretch hℓ₁ hℓ₂ hρ.continuous.continuousOn hinj hs₁I hs₂I
      h1 h2 hm₁ hm₂ hc hd.le (fun h => absurd h.2 (not_le.2 hd)) ha)
    hε₂ hθa hRa hloca
    (fun x hx h hh hn => hat_piece_jump hℓ₁ hℓ₂ hρ hinj hreg hs₁I hs₂I hs h1 hz h2 hm₁ hm₂
      ⟨div_pos (by linarith [hx.1]) (by linarith [hs₂.2]),
        (div_lt_one (by linarith [hs₂.2])).2 (by linarith [hx.2])⟩ (hu₀x x) hh hn)
  refine ⟨fun h => W h + 1, fun s hs' hsb ε hε => ?_⟩
  obtain ⟨h₀, hh₀, H⟩ := hW s hs' hsb ε hε
  refine ⟨h₀, hh₀, fun h hh => ?_⟩
  rw [H h hh, if_pos hs₂.2]
  have := cycInd_corner_y hs₂ hs' hsb hε hε₂ hp₁
  linarith

end

end CurveIndex
