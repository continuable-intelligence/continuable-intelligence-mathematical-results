import ConwayThrackle.DrawPack

/-!
Filković (arXiv:2612.01414v1), Definition 2.4 and condition (K2), for the drawing of a thrackled
cycle `Cₙ` without triple points, cut along the edge `r`. An edge `k` adjacent to `r` has one leg:
the whole walk of `k` from the common end `corner r k` of `k` and `r` (a corner of the cut) to its
other end. An edge independent of `r` has the side legs of `DrawLeg`. Both are `gleg r k (bz k z)`,
the piece of the walk of `k` from the foot `foot r k` (the crossing with `r`, or the corner) to the
end `z`.

* `corner`, `foot`, `gleg`, `Adm` (the leg attached to `z`, `z` not an end of `r`); `gleg_of_indep`:
  on an edge independent of `r` the leg is `leg`;
* `gonLeg_iff`: the crossing of `e` with an independent `f ≠ r` lies on the leg of `e` at `z` iff
  `MeetsLeg P r e z f` (for a corner leg both sides hold: the leg is the whole walk);
* `glegs_pair`: the leg of `e` at `z` (any class) and the side leg of `f` at `w` meet only when the
  pair is counted by `term`, and then at `glpar`, `lpar`;
* `glpar_mem`, `glpar_ne`, `hasDerivAt_gleg`, `gleg_cross_ne`, `gleg_cross_sign`: the counted
  crossing lies strictly inside the leg, two crossings on one leg differ, and the crossing is
  transversal with the sign `ε_in(e, z) ε_in(f, w) sgn(e, f)`.
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

variable {n : ℕ} (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

/-- The corner of the cut along `r` at which an edge `k` adjacent to `r` ends: the head of `r`
if `k` is incident to it, otherwise the tail of `r`. -/
def corner (r k : Fin n) : Fin n :=
  if RankParity.Incident k (RankParity.hd r) then RankParity.hd r else RankParity.tl r

/-- The foot of the leg of `k` on its walk: the crossing with `r` for an edge independent of `r`,
the corner for an edge adjacent to `r`. -/
noncomputable def foot (r k : Fin n) : ℝ :=
  if RankParity.Indep k r then oparam T hn k r else bz k (corner r k)

/-- The leg of `k` cut along `r`, from its foot to the walk parameter `b`. -/
noncomputable def gleg (r k : Fin n) (b : ℝ) : ℝ → ℂ := subarc (cwalk T hn k) (foot T hn r k) b

/-- The parameter on `r` of the foot of the leg of `k`. -/
noncomputable def sfoot (r k : Fin n) : ℝ :=
  if RankParity.Indep k r then oparam T hn r k else bz r (corner r k)

/-- The leg of `k` attached to `z`, cut along `r`: `k` is incident to `z` and `z` is not an end
of `r`. -/
structure Adm (r k z : Fin n) : Prop where
  hz : RankParity.Incident k z
  ht : z ≠ RankParity.tl r
  hh : z ≠ RankParity.hd r

theorem Adm.ne {r k z : Fin n} (h : Adm r k z) : k ≠ r := by
  rintro rfl
  rcases h.hz with e | e
  · exact h.ht e
  · exact h.hh e

theorem adm_of_indep {r f w : Fin n} (h : RankParity.Indep f r) (hw : RankParity.Incident f w) :
    Adm r f w := by
  refine ⟨hw, ?_, ?_⟩ <;> rintro rfl <;> rcases hw with hw | hw
  · exact h.2.1 hw.symm
  · exact h.2.2.2.1 hw.symm
  · exact h.2.2.1 hw.symm
  · exact h.2.2.2.2 hw.symm

theorem corner_mem (r k : Fin n) : RankParity.Incident r (corner r k) := by
  by_cases h : RankParity.Incident k (RankParity.hd r)
  · rw [corner, if_pos h]
    exact Or.inr rfl
  · rw [corner, if_neg h]
    exact Or.inl rfl

theorem corner_incident {r k : Fin n} (hkr : k ≠ r) (h : ¬ RankParity.Indep k r) :
    RankParity.Incident k (corner r k) := by
  unfold corner
  split_ifs with hy
  · exact hy
  · by_contra hc
    unfold RankParity.Incident at hy hc
    have hy' := not_or.1 hy
    have hc' := not_or.1 hc
    exact h ⟨hkr, fun e => hc'.1 e.symm, fun e => hy'.1 e.symm, fun e => hc'.2 e.symm,
      fun e => hy'.2 e.symm⟩

theorem corner_ne {r k z : Fin n} (H : Adm r k z) : corner r k ≠ z := by
  intro h
  rcases corner_mem r k with e | e
  · exact H.ht (h.symm.trans e)
  · exact H.hh (h.symm.trans e)

theorem foot_of_indep {r k : Fin n} (h : RankParity.Indep k r) :
    foot T hn r k = oparam T hn k r := if_pos h

theorem foot_of_not {r k : Fin n} (h : ¬ RankParity.Indep k r) :
    foot T hn r k = bz k (corner r k) := if_neg h

theorem gleg_of_indep {r k : Fin n} (h : RankParity.Indep k r) (b : ℝ) :
    gleg T hn r k b = leg T hn r k b := by
  unfold gleg leg
  rw [foot_of_indep T hn h]

theorem foot_mem (r k : Fin n) : foot T hn r k ∈ Icc (0 : ℝ) 1 := by
  unfold foot
  split_ifs with h
  · exact Ioo_subset_Icc_self (oparam_spec T hn h).1
  · exact bz_mem _ _

include hn in
/-- Two different ends `c`, `z` of `k`: one is the tail, the other the head. -/
theorem corner_cases {k c z : Fin n} (hc : RankParity.Incident k c)
    (hz : RankParity.Incident k z) (hcz : c ≠ z) :
    (bz k c = 0 ∧ bz k z = 1 ∧ RankParity.epsIn k z = 1) ∨
      (bz k c = 1 ∧ bz k z = 0 ∧ RankParity.epsIn k z = -1) := by
  have h := tl_ne_hd hn k
  rcases hz with hz | hz <;> rcases hc with hc | hc
  · exact absurd (hc.trans hz.symm) hcz
  · exact Or.inr ⟨by rw [bz, if_neg (fun e => h (e.symm.trans hc))], by rw [bz, if_pos hz],
      by rw [RankParity.epsIn, if_neg (fun e => h (hz.symm.trans e.symm))]⟩
  · exact Or.inl ⟨by rw [bz, if_pos hc], by rw [bz, if_neg (fun e => h (e.symm.trans hz))],
      by rw [RankParity.epsIn, if_pos hz.symm]⟩
  · exact absurd (hc.trans hz.symm) hcz

include hn in
/-- Two different ends of `k`: the walk runs from one to the other in the direction `ε_in(k, z)`. -/
theorem bz_sub_corner {k c z : Fin n} (hc : RankParity.Incident k c)
    (hz : RankParity.Incident k z) (hcz : c ≠ z) :
    bz k z - bz k c = ((RankParity.epsIn k z : ℤ) : ℝ) := by
  rcases corner_cases hn hc hz hcz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> norm_num

include hn in
/-- On a corner leg every parameter of the walk is reached. -/
theorem corner_param {k c z : Fin n} (hc : RankParity.Incident k c)
    (hz : RankParity.Incident k z) (hcz : c ≠ z) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, bz k c + u * (bz k z - bz k c) = p := by
  rcases corner_cases hn hc hz hcz with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h1, h2]
  · exact ⟨p, hp, by ring⟩
  · exact ⟨1 - p, ⟨by linarith [hp.2], by linarith [hp.1]⟩, by ring⟩

theorem sgnR_intCast_epsIn (k z : Fin n) :
    sgnR ((RankParity.epsIn k z : ℤ) : ℝ) = RankParity.epsIn k z := by
  unfold sgnR RankParity.epsIn
  split_ifs <;> norm_num at *

theorem gbz_ne {r k z : Fin n} (H : Adm r k z) : bz k z - foot T hn r k ≠ 0 := by
  by_cases h : RankParity.Indep k r
  · rw [foot_of_indep T hn h]
    exact bz_sub_ne T hn h
  · rw [foot_of_not T hn h, bz_sub_corner hn (corner_incident H.ne h) H.hz (corner_ne H)]
    unfold RankParity.epsIn
    split_ifs <;> norm_num

theorem sgnR_gbz {r k z : Fin n} (H : Adm r k z) :
    sgnR (bz k z - foot T hn r k) = RankParity.epsIn k z := by
  by_cases h : RankParity.Indep k r
  · rw [foot_of_indep T hn h]
    exact sgnR_bz T hn h H.hz
  · rw [foot_of_not T hn h, bz_sub_corner hn (corner_incident H.ne h) H.hz (corner_ne H)]
    exact sgnR_intCast_epsIn k z

/-- The leg starts at its foot on the cut arc. -/
theorem gleg_zero {r k z : Fin n} (H : Adm r k z) (b : ℝ) :
    gleg T hn r k b 0 = cwalk T hn r (sfoot T hn r k) := by
  by_cases h : RankParity.Indep k r
  · rw [gleg_of_indep T hn h, leg_zero T hn h]
    unfold sfoot
    rw [if_pos h]
  · unfold gleg sfoot
    rw [subarc_zero, foot_of_not T hn h, if_neg h, cwalk_bz T hn (corner_incident H.ne h),
      cwalk_bz T hn (corner_mem r k)]

/-! ### J4c: the crossing on a leg of any class -/

/-- **The crossing of `e` with `f` lies on the leg of `e` attached to `z` iff `MeetsLeg`**, for a
leg of any class (side or corner) and any `f ≠ r` independent of `e`. -/
theorem gonLeg_iff (hT : NoTriple T) {r e f z : Fin n} (H : Adm r e z)
    (hef : RankParity.Indep e f) (hfr : f ≠ r) :
    (∃ u ∈ Icc (0 : ℝ) 1, foot T hn r e + u * (bz e z - foot T hn r e) = oparam T hn e f) ↔
      RankParity.MeetsLeg (cyclePattern T hn hT) r e z f := by
  have hof := (oparam_spec T hn hef).1
  by_cases her : RankParity.Indep e r
  · rw [foot_of_indep T hn her]
    have ho := (oparam_spec T hn her).1
    have hne : oparam T hn e f ≠ oparam T hn e r := oparam_ne T hn hT hef her hfr
    rw [meetsLeg_iff_side T hn hT her hef H.hz]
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
  · rw [foot_of_not T hn her]
    exact ⟨fun _ => Or.inl her, fun _ => corner_param hn (corner_incident H.ne her) H.hz
      (corner_ne H) (Ioo_subset_Icc_self hof)⟩

/-- The parameter on the leg of `e` at `z` of the crossing with `f`. -/
noncomputable def glpar (r e z f : Fin n) : ℝ :=
  (oparam T hn e f - foot T hn r e) / (bz e z - foot T hn r e)

theorem glpar_spec {r e z : Fin n} (H : Adm r e z) (f : Fin n) :
    foot T hn r e + glpar T hn r e z f * (bz e z - foot T hn r e) = oparam T hn e f := by
  unfold glpar
  rw [div_mul_cancel₀ _ (gbz_ne T hn H)]
  ring

theorem gleg_glpar {r e z : Fin n} (H : Adm r e z) (f : Fin n) :
    gleg T hn r e (bz e z) (glpar T hn r e z f) = cwalk T hn e (oparam T hn e f) := by
  unfold gleg
  rw [subarc, glpar_spec T hn H]

/-- **J4c.** The leg of `e` at `z` (side or corner) and the side leg of `f` at `w` (`e` not at `w`, `f`
 not at `z`) meet only when the pair is counted by `term`, and then at the parameters `glpar` and
 `lpar`. -/
theorem glegs_pair (hT : NoTriple T) {r e f z w : Fin n} (H : Adm r e z)
    (hfr : RankParity.Indep f r) (hw : RankParity.Incident f w)
    (hfz : ¬ RankParity.Incident f z) (hew : ¬ RankParity.Incident e w) {u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (hm : gleg T hn r e (bz e z) u = leg T hn r f (bz f w) u') :
    Cnd (cyclePattern T hn hT) r z w e f ∧ u = glpar T hn r e z f ∧ u' = lpar T hn r f w e := by
  have hof := (oparam_spec T hn hfr).1
  have hp := subarc_param_mem (foot_mem T hn r e) (bz_mem e z) hu
  have hp' := subarc_param_mem (Ioo_subset_Icc_self hof) (bz_mem f w) hu'
  have hwk : walk T hn e (foot T hn r e + u * (bz e z - foot T hn r e)) =
      walk T hn f (oparam T hn f r + u' * (bz f w - oparam T hn f r)) := toC.injective hm
  by_cases hef : RankParity.Indep e f
  · have h1 := oparam_unique T hn hef hp (by rw [hwk]; exact walk_mem T hn f hp')
    have h2 := oparam_unique T hn (indep_swap hef) hp' (by rw [← hwk]; exact walk_mem T hn e hp)
    have m1 := (gonLeg_iff T hn hT H hef hfr.1).1 ⟨u, hu, h1⟩
    have m2 := (gonLeg_iff T hn hT (adm_of_indep hfr hw) (indep_swap hef) H.ne).1
      ⟨u', hu', by rw [foot_of_indep T hn hfr]; exact h2⟩
    refine ⟨⟨hef, m1, m2⟩, ?_, ?_⟩
    · unfold glpar
      rw [eq_div_iff (gbz_ne T hn H)]
      linarith
    · unfold lpar
      rw [eq_div_iff (bz_sub_ne T hn hfr)]
      linarith
  · exfalso
    have hne : e ≠ f := fun h => hfz (h ▸ H.hz)
    obtain ⟨v, hve, hvf⟩ : ∃ v, RankParity.Incident e v ∧ RankParity.Incident f v := by
      by_contra hc
      apply hef
      refine ⟨hne, ?_, ?_, ?_, ?_⟩ <;> intro h
      · exact hc ⟨_, Or.inl rfl, Or.inl h⟩
      · exact hc ⟨_, Or.inl rfl, Or.inr h⟩
      · exact hc ⟨_, Or.inr rfl, Or.inl h⟩
      · exact hc ⟨_, Or.inr rfl, Or.inr h⟩
    have hvw : v ≠ w := fun h => hew (h ▸ hve)
    have hpt := walk_meet_adj T hn hne.symm ((mem_cedge hn).2 hvf) ((mem_cedge hn).2 hve) hp' hp
      hwk.symm
    rw [← walk_bz T hn hvf] at hpt
    have he := walk_injOn T hn f hp' (bz_mem f v) hpt
    unfold bz at he
    split_ifs at he with h1 h2 h2
    · exact hvw (h2.trans h1.symm)
    · nlinarith [mul_nonneg hu'.1 hof.1.le, hof.2]
    · nlinarith [mul_nonneg hu'.1 (sub_nonneg.2 hof.2.le), hof.1]
    · exact hvw ((hvf.resolve_left h2).trans (hw.resolve_left h1).symm)

/-- A counted crossing lies strictly inside the leg. -/
theorem glpar_mem (hT : NoTriple T) {r e f z : Fin n} (H : Adm r e z)
    (hef : RankParity.Indep e f) (hfr : RankParity.Indep f r)
    (hm : RankParity.MeetsLeg (cyclePattern T hn hT) r e z f) :
    glpar T hn r e z f ∈ Ioo (0 : ℝ) 1 := by
  by_cases her : RankParity.Indep e r
  · have e1 : glpar T hn r e z f = lpar T hn r e z f := by
      unfold glpar lpar
      rw [foot_of_indep T hn her]
    rw [e1]
    exact lpar_mem T hn hT her hef hfr H.hz hm
  · have ho := (oparam_spec T hn hef).1
    unfold glpar
    rw [foot_of_not T hn her]
    rcases corner_cases hn (corner_incident H.ne her) H.hz (corner_ne H) with
      ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h1, h2]
    · constructor <;> norm_num <;> linarith [ho.1, ho.2]
    · constructor <;> norm_num <;> linarith [ho.1, ho.2]

/-- Two crossings on one leg have different parameters. -/
theorem glpar_ne (hT : NoTriple T) {r e f f' z : Fin n} (H : Adm r e z)
    (hf : RankParity.Indep e f) (hf' : RankParity.Indep e f') (hff : f ≠ f') :
    glpar T hn r e z f ≠ glpar T hn r e z f' := by
  intro h
  unfold glpar at h
  rw [div_left_inj' (gbz_ne T hn H), sub_left_inj] at h
  exact oparam_ne T hn hT hf hf' hff h

/-- The velocity of a leg at the parameter `u` that names the walk parameter `p`. -/
theorem hasDerivAt_gleg {r k : Fin n} {b u p : ℝ}
    (hp : foot T hn r k + u * (b - foot T hn r k) = p) :
    HasDerivAt (gleg T hn r k b) (((b - foot T hn r k : ℝ) : ℂ) * toC (wvel T hn k p)) u := by
  have hd := hasDerivAt_cwalk T hn k p
  rw [← hp] at hd
  rw [← hp]
  exact hasDerivAt_subarc hd

/-- The two leg velocities at a counted crossing are transversal. -/
theorem gleg_cross_ne {r e f z w : Fin n} (H : Adm r e z) (hfr : RankParity.Indep f r)
    (hef : RankParity.Indep e f) :
    cross (((bz e z - foot T hn r e : ℝ) : ℂ) * toC (wvel T hn e (oparam T hn e f)))
        (((bz f w - oparam T hn f r : ℝ) : ℂ) * toC (wvel T hn f (oparam T hn f e))) ≠ 0 := by
  rw [cross_real_mul_left, cross_real_mul_right, cross_toC, cross_wvel]
  have hE : ((eps T hn e : ℝ) * (eps T hn f : ℝ)) ≠ 0 := by
    rcases eps_mul_unit T hn e f with u | u <;> rw [u] <;> norm_num
  exact mul_ne_zero (gbz_ne T hn H) (mul_ne_zero (bz_sub_ne T hn hfr)
    (mul_ne_zero hE (pcross_arc_ne T hn hef)))

/-- **J4c (sign): the crossing of a leg of any class with a side leg counts
`ε_in(e, z) ε_in(f, w) sgn(e, f)`.** -/
theorem gleg_cross_sign (hT : NoTriple T) {r e f z w : Fin n} (H : Adm r e z)
    (hfr : RankParity.Indep f r) (hef : RankParity.Indep e f) (hw : RankParity.Incident f w) :
    sgnR (cross (((bz e z - foot T hn r e : ℝ) : ℂ) * toC (wvel T hn e (oparam T hn e f)))
        (((bz f w - oparam T hn f r : ℝ) : ℂ) * toC (wvel T hn f (oparam T hn f e)))) =
      RankParity.epsIn e z * RankParity.epsIn f w * (cyclePattern T hn hT).sgn e f := by
  have hA := pcross_arc_ne T hn hef
  have hE : ((eps T hn e : ℝ) * (eps T hn f : ℝ)) ≠ 0 := by
    rcases eps_mul_unit T hn e f with u | u <;> rw [u] <;> norm_num
  rw [cross_real_mul_left, cross_real_mul_right, cross_toC, cross_wvel,
    sgnR_mul (gbz_ne T hn H) (mul_ne_zero (bz_sub_ne T hn hfr) (mul_ne_zero hE hA)),
    sgnR_mul (bz_sub_ne T hn hfr) (mul_ne_zero hE hA), sgnR_mul hE hA,
    sgnR_gbz T hn H, sgnR_bz T hn hfr hw]
  have hs : sgnR ((eps T hn e : ℝ) * (eps T hn f : ℝ)) = eps T hn e * eps T hn f := by
    rcases eps_unit T hn e with u | u <;> rcases eps_unit T hn f with v | v <;>
      simp [sgnR, u, v]
  rw [hs]
  change _ = _ * (eps T hn e * eps T hn f * sgnOf T (cedge hn e) (cedge hn f))
  unfold sgnR sgnOf
  ring

end ConwayThrackle.Draw
