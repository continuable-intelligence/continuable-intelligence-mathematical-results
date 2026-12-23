import ConwayThrackle.DrawCornerLeg

/-!
# Crossings of two side legs of a thrackled cycle

Cut `Cₙ` along `r`; let `e, f` be independent of `r` and of each other, `z` an end of `e` and `w` an
end of `f`. The leg of `e` attached to `z` is `leg r e b_z`. Then:

* `legs_meet_param`: the legs meet only at the crossing of `e` and `f`: every meeting pair of leg
  parameters names the walk parameters `oparam e f` and `oparam f e` (once in parameters);
* `meetsLeg_iff_side`, `onLeg_iff`: the crossing of `e` with `f` lies on the leg of `e` attached to
  `z` iff `MeetsLeg P r e z f` in `P = cyclePattern T hn hT` (Filković, arXiv:2612.01414v1,
  Definition 2.4 and the left-hand side of (1));
* `legs_meet_iff`: the two legs meet iff `MeetsLeg P r e z f ∧ MeetsLeg P r f w e`, the condition of
  `term`;
* `hasDerivAt_leg`, `leg_cross_sign`: at the meeting the sign of the cross product of the leg
  velocities (both legs read from the cut edge towards `z`, `w`) is `ε_in(e, z) ε_in(f, w) sgn(e,
  f)`, the sign of `term` (`epsIn`: `+1` iff the edge is directed towards the vertex).
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

variable {n : ℕ} (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

/-- The end parameter of the leg of `k` attached to `z`: `0` at the tail, `1` at the head. -/
noncomputable def bz (k z : Fin n) : ℝ := if z = RankParity.tl k then 0 else 1

theorem bz_mem (k z : Fin n) : bz k z ∈ Icc (0 : ℝ) 1 := by
  unfold bz; split_ifs <;> norm_num

/-- The sign of a real number as `±1` (`-1` at `0`). -/
noncomputable def sgnR (x : ℝ) : ℤ := if 0 < x then 1 else -1

theorem sgnR_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sgnR (x * y) = sgnR x * sgnR y := by
  unfold sgnR
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · rw [if_pos (mul_pos_of_neg_of_neg hx hy), if_neg (not_lt.2 hx.le), if_neg (not_lt.2 hy.le)]
    norm_num
  · rw [if_neg (not_lt.2 (mul_neg_of_neg_of_pos hx hy).le), if_neg (not_lt.2 hx.le), if_pos hy]
    norm_num
  · rw [if_neg (not_lt.2 (mul_neg_of_pos_of_neg hx hy).le), if_pos hx, if_neg (not_lt.2 hy.le)]
    norm_num
  · rw [if_pos (mul_pos hx hy), if_pos hx, if_pos hy]
    norm_num

include hn in
theorem tl_ne_hd (k : Fin n) : RankParity.tl k ≠ RankParity.hd k := fun h => nxt_ne hn k h.symm

include hn in
/-- The direction of the leg against the walk: `b_z - oparam k r` has the sign `ε_in(k, z)`. -/
theorem sgnR_bz {k r z : Fin n} (h : RankParity.Indep k r) (hz : RankParity.Incident k z) :
    sgnR (bz k z - oparam T hn k r) = RankParity.epsIn k z := by
  have ho := (oparam_spec T hn h).1
  unfold sgnR bz RankParity.epsIn
  by_cases hzt : z = RankParity.tl k
  · have hhz : RankParity.hd k ≠ z := fun e => tl_ne_hd hn k (hzt ▸ e.symm)
    rw [if_pos hzt, if_neg (by linarith [ho.1]), if_neg hhz]
  · have hhz : RankParity.hd k = z := by
      rcases hz with e | e
      · exact absurd e hzt
      · exact e.symm
    rw [if_neg hzt, if_pos (by linarith [ho.2]), if_pos hhz]

theorem bz_sub_ne {k r z : Fin n} (h : RankParity.Indep k r) :
    bz k z - oparam T hn k r ≠ 0 := by
  have ho := (oparam_spec T hn h).1
  unfold bz
  split_ifs <;> intro e <;> linarith [ho.1, ho.2]

/-- **Two side legs meet only at the crossing of their edges** (once in parameters). -/
theorem legs_meet_param {r e f : Fin n} (hef : RankParity.Indep e f) {b b' u u' : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (hor : oparam T hn e r ∈ Icc (0 : ℝ) 1)
    (hor' : oparam T hn f r ∈ Icc (0 : ℝ) 1) (hm : leg T hn r e b u = leg T hn r f b' u') :
    oparam T hn e r + u * (b - oparam T hn e r) = oparam T hn e f ∧
      oparam T hn f r + u' * (b' - oparam T hn f r) = oparam T hn f e := by
  have hp := subarc_param_mem hor hb hu
  have hp' := subarc_param_mem hor' hb' hu'
  have hw : walk T hn e (oparam T hn e r + u * (b - oparam T hn e r)) =
      walk T hn f (oparam T hn f r + u' * (b' - oparam T hn f r)) := toC.injective hm
  refine ⟨(oparam_unique T hn hef hp ?_), (oparam_unique T hn (indep_swap hef) hp' ?_)⟩
  · rw [hw]; exact walk_mem T hn f hp'
  · rw [← hw]; exact walk_mem T hn e hp

/-- `MeetsLeg` for a side leg in `cyclePattern`: the crossing with `f` comes before the crossing
with `r` on the walk of `e` (tail leg) or after it (head leg). -/
theorem meetsLeg_iff_side (hT : NoTriple T) {r e f z : Fin n} (her : RankParity.Indep e r)
    (hef : RankParity.Indep e f) (hz : RankParity.Incident e z) :
    RankParity.MeetsLeg (cyclePattern T hn hT) r e z f ↔
      (z = RankParity.tl e ∧ oparam T hn e f < oparam T hn e r) ∨
        (z ≠ RankParity.tl e ∧ oparam T hn e r < oparam T hn e f) := by
  have hlt1 : (cyclePattern T hn hT).lt e f r = true ↔ oparam T hn e f < oparam T hn e r := by
    simp [cyclePattern, hef, her]
  have hlt2 : (cyclePattern T hn hT).lt e r f = true ↔ oparam T hn e r < oparam T hn e f := by
    simp [cyclePattern, hef, her]
  unfold RankParity.MeetsLeg
  rw [hlt1, hlt2]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd her h
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨fun h => tl_ne_hd hn e (h.symm.trans h1), h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · have hzh : z = RankParity.hd e := by
        rcases hz with h | h
        · exact absurd h h1
        · exact h
      exact Or.inr (Or.inr ⟨hzh, h2⟩)

/-- **The crossing of `e` with `f` lies on the leg of `e` attached to `z` iff `MeetsLeg`.** -/
theorem onLeg_iff (hT : NoTriple T) {r e f z : Fin n} (her : RankParity.Indep e r)
    (hef : RankParity.Indep e f) (hfr : RankParity.Indep f r) (hz : RankParity.Incident e z) :
    (∃ u ∈ Icc (0 : ℝ) 1, oparam T hn e r + u * (bz e z - oparam T hn e r) = oparam T hn e f) ↔
      RankParity.MeetsLeg (cyclePattern T hn hT) r e z f := by
  have ho := (oparam_spec T hn her).1
  have hof := (oparam_spec T hn hef).1
  have hne : oparam T hn e f ≠ oparam T hn e r := oparam_ne T hn hT hef her hfr.1
  rw [meetsLeg_iff_side T hn hT her hef hz]
  unfold bz
  by_cases hzt : z = RankParity.tl e
  · rw [if_pos hzt]
    constructor
    · rintro ⟨u, hu, hp⟩
      refine Or.inl ⟨hzt, lt_of_le_of_ne ?_ hne⟩
      nlinarith [mul_nonneg hu.1 ho.1.le]
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · refine ⟨(oparam T hn e r - oparam T hn e f) / oparam T hn e r,
          ⟨div_nonneg (by linarith) ho.1.le, ?_⟩, ?_⟩
        · rw [div_le_one ho.1]
          linarith [hof.1]
        · have h0 : oparam T hn e r ≠ 0 := ho.1.ne'
          field_simp
          ring
      · exact absurd hzt h
  · rw [if_neg hzt]
    constructor
    · rintro ⟨u, hu, hp⟩
      refine Or.inr ⟨hzt, lt_of_le_of_ne ?_ (Ne.symm hne)⟩
      nlinarith [mul_nonneg hu.1 (sub_nonneg.2 ho.2.le)]
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h hzt
      · have h0 : (1 : ℝ) - oparam T hn e r ≠ 0 := by linarith [ho.2]
        refine ⟨(oparam T hn e f - oparam T hn e r) / (1 - oparam T hn e r),
          ⟨div_nonneg (by linarith) (by linarith [ho.2]), ?_⟩, ?_⟩
        · rw [div_le_one (by linarith [ho.2])]
          linarith [hof.2]
        · field_simp
          ring

theorem legs_meet_iff (hT : NoTriple T) {r e f z w : Fin n} (her : RankParity.Indep e r)
    (hfr : RankParity.Indep f r) (hef : RankParity.Indep e f) (hz : RankParity.Incident e z)
    (hw : RankParity.Incident f w) :
    (∃ u ∈ Icc (0 : ℝ) 1, ∃ u' ∈ Icc (0 : ℝ) 1,
        leg T hn r e (bz e z) u = leg T hn r f (bz f w) u') ↔
      RankParity.MeetsLeg (cyclePattern T hn hT) r e z f ∧
        RankParity.MeetsLeg (cyclePattern T hn hT) r f w e := by
  have ho := Ioo_subset_Icc_self (oparam_spec T hn her).1
  have ho' := Ioo_subset_Icc_self (oparam_spec T hn hfr).1
  rw [← onLeg_iff T hn hT her hef hfr hz, ← onLeg_iff T hn hT hfr (indep_swap hef) her hw]
  constructor
  · rintro ⟨u, hu, u', hu', hm⟩
    obtain ⟨h1, h2⟩ := legs_meet_param T hn hef (bz_mem e z) (bz_mem f w) hu hu' ho ho' hm
    exact ⟨⟨u, hu, h1⟩, ⟨u', hu', h2⟩⟩
  · rintro ⟨⟨u, hu, h1⟩, ⟨u', hu', h2⟩⟩
    refine ⟨u, hu, u', hu', ?_⟩
    unfold leg subarc
    rw [h1, h2]
    unfold cwalk
    rw [walk_oparam_eq T hn hef]

/-- The velocity of a leg at the parameter `u` that names the walk parameter `p`. -/
theorem hasDerivAt_leg {r k : Fin n} {b u p : ℝ}
    (hp : oparam T hn k r + u * (b - oparam T hn k r) = p) :
    HasDerivAt (leg T hn r k b) (((b - oparam T hn k r : ℝ) : ℂ) * toC (wvel T hn k p)) u := by
  have hd := hasDerivAt_cwalk T hn k p
  rw [← hp] at hd
  rw [← hp]
  exact hasDerivAt_subarc hd

theorem leg_cross_sign (hT : NoTriple T) {r e f z w : Fin n} (her : RankParity.Indep e r)
    (hfr : RankParity.Indep f r) (hef : RankParity.Indep e f) (hz : RankParity.Incident e z)
    (hw : RankParity.Incident f w) :
    sgnR (cross (((bz e z - oparam T hn e r : ℝ) : ℂ) * toC (wvel T hn e (oparam T hn e f)))
        (((bz f w - oparam T hn f r : ℝ) : ℂ) * toC (wvel T hn f (oparam T hn f e)))) =
      RankParity.epsIn e z * RankParity.epsIn f w * (cyclePattern T hn hT).sgn e f := by
  have hA := pcross_arc_ne T hn hef
  have hE : ((eps T hn e : ℝ) * (eps T hn f : ℝ)) ≠ 0 := by
    rcases eps_mul_unit T hn e f with u | u <;> rw [u] <;> norm_num
  rw [cross_real_mul_left, cross_real_mul_right, cross_toC, cross_wvel,
    sgnR_mul (bz_sub_ne T hn her) (mul_ne_zero (bz_sub_ne T hn hfr) (mul_ne_zero hE hA)),
    sgnR_mul (bz_sub_ne T hn hfr) (mul_ne_zero hE hA), sgnR_mul hE hA,
    sgnR_bz T hn her hz, sgnR_bz T hn hfr hw]
  have hs : sgnR ((eps T hn e : ℝ) * (eps T hn f : ℝ)) = eps T hn e * eps T hn f := by
    rcases eps_unit T hn e with u | u <;> rcases eps_unit T hn f with v | v <;>
      simp [sgnR, u, v]
  rw [hs]
  change _ = _ * (eps T hn e * eps T hn f * sgnOf T (cedge hn e) (cedge hn f))
  unfold sgnR sgnOf
  ring

end ConwayThrackle.Draw
