import ConwayThrackle.GeoYRot
import ConwayThrackle.DrawLeg
import CurveIndex.CornerAll

set_option autoImplicit false

/-!
# The A side: the legs of the hat curve at a tie at `y`

* `geoY_ca`: the arc of an edge in `ℂ`, `C¹`, injective and regular on `[0, 1]`;
* `geoY_leg`, `geoY_leg_zero`, `geoY_leg_meet`, `geoY_leg_endPos`: the leg of `e` cut by `r`, which
  meets the arc of `r` only at its start and leaves it transversally from the side `geoY_side`
  (Filković, arXiv:2612.01414v1, Definition 2.4, read in the index language);
* `geoY_side_zero`, `geoY_side_one`, `geoY_side_vpar`: the side is `sgnOf T e r` for the leg
  attached to `arc e 0` and `-sgnOf T e r` for the leg attached to `arc e 1`;
* `geoY_endArc_zero`, `geoY_endArc_meet_arc`: the end arc of `e₁` at `y` starts at `z` and meets the
  arc of `r` only at `y`;
* `geoY_dataA`: all hypotheses of `k2_corner_arrive_y` on the side of `Â`;
* `geoY_indep_of_Y0`, `geoY_dataA_orient`: the same for the oriented drawing `o5g_orient T` at `y =
  ehd r` in class Y0 (the edge `e₂` avoids `x = etl r`).
-/

namespace ConwayThrackle.Draw.GeoY

open Set CurveIndex
open ConwayThrackle.Draw.O5Gen

variable {V : Type} {G : SimpleGraph V} (T : Thrackle G)

/-- The arc of `e` read in `ℂ`. -/
noncomputable def geoY_ca (e : G.edgeSet) (t : ℝ) : ℂ := toC (T.arc e t)

theorem geoY_ca_hasDerivAt (e : G.edgeSet) (t : ℝ) :
    HasDerivAt (geoY_ca T e) (toC (deriv (T.arc e) t)) t :=
  hasDerivAt_toC ((((T.arc_smooth e).differentiable (by simp)) t).hasDerivAt)

theorem geoY_ca_contDiff (e : G.edgeSet) : ContDiff ℝ 1 (geoY_ca T e) := by
  have hC : ContDiff ℝ 1 (fun p => CurveIndex.toC p) := CurveIndex.toC.contDiff
  exact hC.comp ((T.arc_smooth e).of_le (by simp))

theorem geoY_ca_injOn (e : G.edgeSet) : InjOn (geoY_ca T e) (Icc 0 1) :=
  fun _ hs _ ht h => T.arc_injOn e hs ht (toC.injective h)

theorem geoY_ca_deriv_ne (e : G.edgeSet) : ∀ s ∈ Icc (0 : ℝ) 1, deriv (geoY_ca T e) s ≠ 0 := by
  intro s hs h
  rw [(geoY_ca_hasDerivAt T e s).deriv] at h
  exact T.arc_regular e s hs (CurveIndex.toC.map_eq_zero_iff.1 h)

open scoped Classical in
/-- The parameter of the vertex `z` on the arc of `e`: `0` if `z` is drawn at `arc e 0`. -/
noncomputable def geoY_vpar (e : G.edgeSet) (z : V) : ℝ := if T.pos z = T.arc e 0 then 0 else 1

theorem geoY_vpar_mem (e : G.edgeSet) (z : V) : geoY_vpar T e z ∈ Icc (0 : ℝ) 1 := by
  unfold geoY_vpar
  split_ifs <;> simp

theorem geoY_arc_vpar {e : G.edgeSet} {z : V} (hz : z ∈ (e : Sym2 V)) :
    T.arc e (geoY_vpar T e z) = T.pos z := by
  unfold geoY_vpar
  split_ifs with h
  · exact h.symm
  · exact (((T.arc_ends e z).1 hz).resolve_left h).symm

theorem geoY_vpar_ne {e r : G.edgeSet} (h : (dgraphOf G).Indep e r) (z : V) :
    geoY_vpar T e z ≠ crossParam T e r := by
  have ho := (crossParam_spec T h).1
  unfold geoY_vpar
  split_ifs
  · exact ho.1.ne
  · exact ho.2.ne'

/-- The leg of `e` cut by `r`: the piece of the arc of `e` from its crossing with `r` to the
parameter `b`. -/
noncomputable def geoY_leg (r e : G.edgeSet) (b : ℝ) : ℝ → ℂ :=
  subarc (geoY_ca T e) (crossParam T e r) b

theorem geoY_leg_zero {r e : G.edgeSet} (h : (dgraphOf G).Indep e r) (b : ℝ) :
    geoY_leg T r e b 0 = geoY_ca T r (crossParam T r e) := by
  rw [geoY_leg, subarc_zero]
  unfold geoY_ca
  rw [(crossParam_pair T h).1]

theorem geoY_leg_one (r e : G.edgeSet) (b : ℝ) : geoY_leg T r e b 1 = geoY_ca T e b :=
  subarc_one _ _ _

theorem geoY_leg_continuousOn (r e : G.edgeSet) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (h : (dgraphOf G).Indep e r) : ContinuousOn (geoY_leg T r e b) (Icc 0 1) :=
  continuousOn_subarc (geoY_ca_contDiff T e).continuous.continuousOn
    (Ioo_subset_Icc_self (crossParam_spec T h).1) hb

/-- **A leg meets the arc of the cut edge only at its start.** -/
theorem geoY_leg_meet {r e : G.edgeSet} (h : (dgraphOf G).Indep e r) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) (hbo : b ≠ crossParam T e r) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, geoY_leg T r e b t = geoY_ca T r s → t = 0 := by
  intro t ht s hs he
  unfold geoY_leg subarc geoY_ca at he
  have he' := toC.injective he
  have hm : T.arc e (crossParam T e r + t * (b - crossParam T e r)) ∈ T.arc r '' Icc 0 1 :=
    ⟨s, hs, he'.symm⟩
  have hp := (crossAt_iff T h
    (subarc_param_mem (Ioo_subset_Icc_self (crossParam_spec T h).1) hb ht)).1 hm
  have h0 : t * (b - crossParam T e r) = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact h0
  · exact absurd (sub_eq_zero.1 h0) hbo

/-- The cross product of the arc velocities of `e` and `r` at their crossing. -/
noncomputable def geoY_pc (e r : G.edgeSet) : ℝ :=
  pcross (deriv (T.arc e) (crossParam T e r)) (deriv (T.arc r) (crossParam T r e))

theorem geoY_pc_ne {e r : G.edgeSet} (h : (dgraphOf G).Indep e r) : geoY_pc T e r ≠ 0 :=
  pcross_ne_zero (crossParam_pair T h).2

/-- The side of the end of the leg: `+1` when the leg leaves the arc of `r` to its left. -/
noncomputable def geoY_side (r e : G.edgeSet) (b : ℝ) : ℝ :=
  if 0 < (crossParam T e r - b) * geoY_pc T e r then 1 else -1

/-- **The leg leaves the arc transversally**: `EndPos` with the position
`kpos (crossParam r e) (geoY_side r e b)`. -/
theorem geoY_leg_endPos {r e : G.edgeSet} (h : (dgraphOf G).Indep e r) {b : ℝ}
    (hbo : b ≠ crossParam T e r) :
    EndPos (geoY_ca T r) (geoY_leg T r e b) 0 1 (crossParam T r e)
      (kpos (crossParam T r e) (geoY_side T r e b)) := by
  set o := crossParam T e r
  have hd0 := hasDerivAt_subarc (a := o) (b := b) (u := 0)
    (geoY_ca_hasDerivAt T e (o + 0 * (b - o)))
  rw [zero_mul, add_zero] at hd0
  have hρ : deriv (geoY_ca T r) (crossParam T r e) = toC (deriv (T.arc r) (crossParam T r e)) :=
    (geoY_ca_hasDerivAt T r _).deriv
  have hc : cross (deriv (geoY_ca T r) (crossParam T r e))
      (((b - o : ℝ) : ℂ) * toC (deriv (T.arc e) o)) = (o - b) * geoY_pc T e r := by
    rw [hρ, cross_real_mul_right, cross_toC, pcross_anti]
    unfold geoY_pc
    ring
  have hne : (o - b) * geoY_pc T e r ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm hbo)) (geoY_pc_ne T h)
  refine Or.inl ⟨(crossParam_spec T (indep_symm h)).1, _, geoY_side T r e b, hd0, ?_, ?_, rfl⟩
  · unfold geoY_side
    split_ifs <;> simp
  · rw [one_mul, hc]
    unfold geoY_side
    split_ifs with hs
    · simpa using hs
    · have := lt_of_le_of_ne (not_lt.1 hs) hne
      linarith

theorem geoY_sgnOf (e r : G.edgeSet) :
    ((sgnOf T e r : ℤ) : ℝ) = if 0 < geoY_pc T e r then 1 else -1 := by
  unfold sgnOf geoY_pc
  split_ifs <;> simp

/-- **The leg attached to `arc e 0` ends on the side `sgnOf T e r`.** -/
theorem geoY_side_zero {r e : G.edgeSet} (h : (dgraphOf G).Indep e r) :
    geoY_side T r e 0 = ((sgnOf T e r : ℤ) : ℝ) := by
  have ho := (crossParam_spec T h).1
  rw [geoY_sgnOf]
  unfold geoY_side
  rw [sub_zero]
  rcases lt_or_gt_of_ne (geoY_pc_ne T h) with hp | hp
  · rw [if_neg (not_lt.2 (mul_neg_of_pos_of_neg ho.1 hp).le), if_neg (not_lt.2 hp.le)]
  · rw [if_pos (mul_pos ho.1 hp), if_pos hp]

/-- **The leg attached to `arc e 1` ends on the side `-sgnOf T e r`.** -/
theorem geoY_side_one {r e : G.edgeSet} (h : (dgraphOf G).Indep e r) :
    geoY_side T r e 1 = -((sgnOf T e r : ℤ) : ℝ) := by
  have ho := (crossParam_spec T h).1
  have hn : crossParam T e r - 1 < 0 := by linarith [ho.2]
  rw [geoY_sgnOf]
  unfold geoY_side
  rcases lt_or_gt_of_ne (geoY_pc_ne T h) with hp | hp
  · rw [if_pos (mul_pos_of_neg_of_neg hn hp), if_neg (not_lt.2 hp.le)]
    norm_num
  · rw [if_neg (not_lt.2 (mul_neg_of_neg_of_pos hn hp).le), if_pos hp]

/-- The side of the leg of `e` attached to the vertex `z`. -/
theorem geoY_side_vpar {r e : G.edgeSet} (h : (dgraphOf G).Indep e r) (z : V) :
    geoY_side T r e (geoY_vpar T e z) =
      if T.pos z = T.arc e 0 then ((sgnOf T e r : ℤ) : ℝ) else -((sgnOf T e r : ℤ) : ℝ) := by
  unfold geoY_vpar
  split_ifs
  · exact geoY_side_zero T h
  · exact geoY_side_one T h

/-- The end arc of `e = zy` at `y` starts at `z`. -/
theorem geoY_endArc_zero {y z : V} {e : G.edgeSet} (hy : y ∈ (e : Sym2 V))
    (hz : z ∈ (e : Sym2 V)) (hzy : z ≠ y) : o5g_endArc T y e 0 = o5g_pt T z := by
  unfold o5g_endArc o5g_pt o5g_par
  split_ifs with h
  · congr 1
    rcases (T.arc_ends e z).1 hz with h0 | h0
    · exact h0.symm
    · exact absurd (T.pos_injective (h0.trans h.symm)) hzy
  · rw [sub_zero]
    congr 1
    rcases (T.arc_ends e z).1 hz with h0 | h0
    · exact absurd (T.pos_injective (h0.trans (o5g_pos_eq_zero T hy h).symm)) hzy
    · exact h0.symm

theorem geoY_ca_eq_endArc {y : V} {r : G.edgeSet} (hy1 : T.pos y = T.arc r 1) (s : ℝ) :
    geoY_ca T r s = o5g_endArc T y r s := by
  unfold geoY_ca o5g_endArc o5g_par
  rw [if_pos hy1]

/-- **The end arc of `e` at `y` meets the arc of `r` only at `y`.** -/
theorem geoY_endArc_meet_arc {y : V} {e r : G.edgeSet} (her : e ≠ r) (he : y ∈ (e : Sym2 V))
    (hr : y ∈ (r : Sym2 V)) (hy1 : T.pos y = T.arc r 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, o5g_endArc T y e t = geoY_ca T r s → t = 1 :=
  fun t ht s hs h =>
    (o5g_endArc_meet T her he hr t ht s hs (h.trans (geoY_ca_eq_endArc T hy1 s))).1

/-- **The hat-curve data, the A side.** For the cut edge `r` drawn with `arc r 1` at `y`, an edge `e₁ ≠
 r` from `z ≠ y` to `y` and an edge `e₂` at `z` independent of `r`, the curves `ℓ₁ = geoY_leg r e₂
 (geoY_vpar e₂ z)`, `ℓ₂ = o5g_endArc y e₁`, `ρ = geoY_ca r` and `s₁ = crossParam r e₂`, `p₁ = kpos
 s₁ (geoY_side r e₂ (geoY_vpar e₂ z))` satisfy every hypothesis of `k2_corner_arrive_y` that does
 not involve `σ`. -/
theorem geoY_dataA {r e₁ e₂ : G.edgeSet} {y z : V} (hyr : y ∈ (r : Sym2 V))
    (hy1 : T.pos y = T.arc r 1) (hzy : z ≠ y) (he₁z : z ∈ (e₁ : Sym2 V))
    (he₁y : y ∈ (e₁ : Sym2 V)) (he₁r : e₁ ≠ r) (he₂z : z ∈ (e₂ : Sym2 V))
    (h₂ : (dgraphOf G).Indep e₂ r) :
    ContinuousOn (geoY_leg T r e₂ (geoY_vpar T e₂ z)) (Icc 0 1) ∧
      ContDiff ℝ 1 (o5g_endArc T y e₁) ∧ ContDiff ℝ 1 (geoY_ca T r) ∧
      InjOn (geoY_ca T r) (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, deriv (geoY_ca T r) s ≠ 0) ∧
      crossParam T r e₂ ≠ 1 ∧
      geoY_leg T r e₂ (geoY_vpar T e₂ z) 0 = geoY_ca T r (crossParam T r e₂) ∧
      geoY_leg T r e₂ (geoY_vpar T e₂ z) 1 = o5g_endArc T y e₁ 0 ∧
      o5g_endArc T y e₁ 1 = geoY_ca T r 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        geoY_leg T r e₂ (geoY_vpar T e₂ z) t = geoY_ca T r s → t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        o5g_endArc T y e₁ t = geoY_ca T r s → t = 1) ∧
      deriv (o5g_endArc T y e₁) 1 ≠ 0 ∧
      EndPos (geoY_ca T r) (geoY_leg T r e₂ (geoY_vpar T e₂ z)) 0 1 (crossParam T r e₂)
        (kpos (crossParam T r e₂) (geoY_side T r e₂ (geoY_vpar T e₂ z))) := by
  have hs₁ := (crossParam_spec T (indep_symm h₂)).1
  refine ⟨geoY_leg_continuousOn T r e₂ (geoY_vpar_mem T e₂ z) h₂, o5g_endArc_contDiff T y e₁,
    geoY_ca_contDiff T r, geoY_ca_injOn T r, geoY_ca_deriv_ne T r, hs₁.2.ne,
    geoY_leg_zero T h₂ _, ?_, ?_,
    geoY_leg_meet T h₂ (geoY_vpar_mem T e₂ z) (geoY_vpar_ne T h₂ z),
    geoY_endArc_meet_arc T he₁r he₁y hyr hy1, o5g_endArc_deriv T y e₁,
    geoY_leg_endPos T h₂ (geoY_vpar_ne T h₂ z)⟩
  · rw [geoY_leg_one, geoY_endArc_zero T he₁y he₁z hzy]
    unfold geoY_ca o5g_pt
    rw [geoY_arc_vpar T he₂z]
  · rw [o5g_endArc_one T he₁y]
    unfold geoY_ca o5g_pt
    rw [hy1]

/-- In class Y0 (the edge `e₂` avoids `x = etl r`) an edge `e₂ ≠ e₁` at `z`, with `e₁` from
`z ≠ ehd r` to `ehd r`, is independent of `r`. -/
theorem geoY_indep_of_Y0 {r e₁ e₂ : G.edgeSet} {z : V} (hzy : z ≠ ehd r)
    (he₁z : z ∈ (e₁ : Sym2 V)) (he₁y : ehd r ∈ (e₁ : Sym2 V)) (he₂z : z ∈ (e₂ : Sym2 V))
    (he : e₁ ≠ e₂) (hx : etl r ∉ (e₂ : Sym2 V)) : (dgraphOf G).Indep e₂ r := by
  rw [indep_iff]
  refine ⟨fun h => hx (by rw [h]; exact (incident_iff r _).1 (Or.inl rfl)), fun v hv hvr => ?_⟩
  rw [← incident_iff] at hvr
  rcases hvr with h | h
  · exact hx (by rw [← show v = etl r from h]; exact hv)
  · have h2 : (e₂ : Sym2 V) = s(z, ehd r) :=
      (Sym2.mem_and_mem_iff hzy).1 ⟨he₂z, (show v = ehd r from h) ▸ hv⟩
    have h1 : (e₁ : Sym2 V) = s(z, ehd r) := (Sym2.mem_and_mem_iff hzy).1 ⟨he₁z, he₁y⟩
    exact he (Subtype.ext (h1.trans h2.symm))

/-- **The hat-curve data, the A side, on the oriented drawing in class Y0.** At `y = ehd r`, for the
 oriented drawing `T' = o5g_orient T`, an edge `e₁` from `z` (off `r`) to `y` and an edge `e₂ ≠ e₁`
 at `z` that avoids `x = etl r`: the hypotheses of `k2_corner_arrive_y` on the side of `Â` hold for
 `ℓ₁ = geoY_leg T' r e₂ (geoY_vpar T' e₂ z)`, `ℓ₂ = o5g_endArc T' y e₁`, `ρ = geoY_ca T' r`. -/
theorem geoY_dataA_orient {r e₁ e₂ : G.edgeSet} {z : V} (hzx : z ≠ etl r) (hzy : z ≠ ehd r)
    (he₁z : z ∈ (e₁ : Sym2 V)) (he₁y : ehd r ∈ (e₁ : Sym2 V)) (he₂z : z ∈ (e₂ : Sym2 V))
    (he : e₁ ≠ e₂) (hx : etl r ∉ (e₂ : Sym2 V)) :
    let T' := o5g_orient T
    ContinuousOn (geoY_leg T' r e₂ (geoY_vpar T' e₂ z)) (Icc 0 1) ∧
      ContDiff ℝ 1 (o5g_endArc T' (ehd r) e₁) ∧ ContDiff ℝ 1 (geoY_ca T' r) ∧
      InjOn (geoY_ca T' r) (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, deriv (geoY_ca T' r) s ≠ 0) ∧
      crossParam T' r e₂ ≠ 1 ∧
      geoY_leg T' r e₂ (geoY_vpar T' e₂ z) 0 = geoY_ca T' r (crossParam T' r e₂) ∧
      geoY_leg T' r e₂ (geoY_vpar T' e₂ z) 1 = o5g_endArc T' (ehd r) e₁ 0 ∧
      o5g_endArc T' (ehd r) e₁ 1 = geoY_ca T' r 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        geoY_leg T' r e₂ (geoY_vpar T' e₂ z) t = geoY_ca T' r s → t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        o5g_endArc T' (ehd r) e₁ t = geoY_ca T' r s → t = 1) ∧
      deriv (o5g_endArc T' (ehd r) e₁) 1 ≠ 0 ∧
      EndPos (geoY_ca T' r) (geoY_leg T' r e₂ (geoY_vpar T' e₂ z)) 0 1 (crossParam T' r e₂)
        (kpos (crossParam T' r e₂) (geoY_side T' r e₂ (geoY_vpar T' e₂ z))) := by
  intro T'
  have hyr : ehd r ∈ (r : Sym2 V) := (incident_iff r _).1 (Or.inr rfl)
  have he₁r : e₁ ≠ r := by
    intro h
    have hz : z ∈ (r : Sym2 V) := h ▸ he₁z
    rw [← incident_iff] at hz
    rcases hz with h' | h'
    · exact hzx h'
    · exact hzy h'
  exact geoY_dataA T' hyr (o5g_orient_hd T r).symm hzy he₁z he₁y he₁r he₂z
    (geoY_indep_of_Y0 hzy he₁z he₁y he₂z he hx)

end ConwayThrackle.Draw.GeoY
