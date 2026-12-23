import ConwayThrackle.DrawSmooth
import CurveIndex.KTwoCornerRefl

/-!
Filković (arXiv:2612.01414v1), condition (K), (K2), equation (1), for the pattern `cyclePattern T`
of a thrackled cycle `Cₙ` without triple points, at the instances of `GGCase` where the first leg of
`B` is a side leg, the second leg of `B` ends at the corner `x = tl r`, and no leg of `A` ends at
`x` (`k2_cornerB_x`). The path of `B` is `gpth r f₁ f₂ w` after the time change `sth` (DrawSmooth),
which makes it `C¹` (`contDiff_bpath`); the count is `k2_corner_free_x`
(`CurveIndex.KTwoCornerRefl`), whose end of `B` at `x` sits at `3 - φ/(2π) ∈ (3, 4)`, read at `7/2`
because no end of `A` lies in `[3, 4]` (`cycInd_gap`).
-/

namespace ConwayThrackle.Draw

open Set CurveIndex
open scoped Real

variable {n : ℕ} (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

theorem contDiff_gleg (r k : Fin n) (b : ℝ) : ContDiff ℝ 1 (gleg T hn r k b) := by
  have h : ContDiff ℝ 1 fun u : ℝ => foot T hn r k + u * (b - foot T hn r k) := by fun_prop
  exact (contDiff_cwalk T hn k).comp h

/-- The cyclic indicator does not see where `x` lies in a gap above both ends. -/
theorem cycInd_gap {p q x x' : ℝ} (hp : p < 3) (hq : q < 3) (hx : 3 < x) (hx' : 3 < x') :
    cycInd p q x = cycInd p q x' := by
  unfold cycInd
  split_ifs <;> first | rfl | (exfalso; linarith)

theorem endPos_lt_three (hT : NoTriple T) {r e z : Fin n}
    (hA : RankParity.Indep e r ∨ RankParity.Incident e (RankParity.hd r)) :
    endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e z) < 3 := by
  unfold RankParity.legEnd
  by_cases h : RankParity.Indep e r
  · have ho := (oparam_spec T hn (indep_swap h)).1
    rw [if_pos h]
    split_ifs <;> simp only [endPos, kpos] <;> norm_num <;> linarith [ho.1, ho.2]
  · rw [if_neg h, if_pos (hA.resolve_left h)]
    simp only [endPos]
    norm_num

theorem sfoot_ne_zero {r e : Fin n}
    (hA : RankParity.Indep e r ∨ RankParity.Incident e (RankParity.hd r)) :
    sfoot T hn r e ≠ 0 := by
  unfold sfoot
  by_cases h : RankParity.Indep e r
  · rw [if_pos h]
    exact (oparam_spec T hn (indep_swap h)).1.1.ne'
  · rw [if_neg h, corner, if_pos (hA.resolve_left h), bz, if_neg (tl_ne_hd hn r).symm]
    norm_num

theorem sfoot_x {r f : Fin n} (h : ¬ RankParity.Indep f r)
    (hx : ¬ RankParity.Incident f (RankParity.hd r)) : sfoot T hn r f = 0 := by
  unfold sfoot
  rw [if_neg h, corner, if_neg hx, bz, if_pos rfl]

theorem legEnd_x (hT : NoTriple T) {r f w : Fin n} (h : ¬ RankParity.Indep f r)
    (hx : ¬ RankParity.Incident f (RankParity.hd r)) :
    endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f w) = 7 / 2 := by
  unfold RankParity.legEnd
  rw [if_neg h, if_neg hx]
  rfl

/-- The path of `B` after the time change, as two `C¹` pieces glued at `w`. -/
theorem bpath_eq (r f₁ f₂ w : Fin n) :
    gpth T hn r f₁ f₂ w ∘ sth =
      pglue (fun t => gleg T hn r f₁ (bz f₁ w) (1 - 4 * ((1 / 2 - t) * (1 / 2 - t))))
        (fun t => gleg T hn r f₂ (bz f₂ w) (1 - 4 * ((t - 1 / 2) * (t - 1 / 2)))) (1 / 2) := by
  funext t
  simp only [Function.comp_apply, pglue, gpth]
  by_cases h : t ≤ 1 / 2
  · rw [if_pos h, join_of_le ((sth_le_iff t).2 h), sth, if_pos h]
    congr 1
    ring
  · rw [if_neg h, join_of_gt (not_le.1 fun h' => h ((sth_le_iff t).1 h')), sth, if_neg h, subarc]
    congr 1
    ring

theorem hasDerivAt_quad₁ (t : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - 4 * ((1 / 2 - t) * (1 / 2 - t))) (8 * (1 / 2 - t)) t := by
  have h0 := (hasDerivAt_id' t).const_sub (1 / 2)
  exact (((h0.mul h0).const_mul 4).const_sub 1).congr_deriv (by ring)

theorem hasDerivAt_quad₂ (t : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - 4 * ((t - 1 / 2) * (t - 1 / 2))) (-(8 * (t - 1 / 2))) t := by
  have h0 := (hasDerivAt_id' t).sub_const (1 / 2)
  exact (((h0.mul h0).const_mul 4).const_sub 1).congr_deriv (by ring)

/-- **The path of `B` after the time change is `C¹`.** -/
theorem contDiff_bpath {r f₁ f₂ w : Fin n} (h₁ : RankParity.Incident f₁ w)
    (h₂ : RankParity.Incident f₂ w) : ContDiff ℝ 1 (gpth T hn r f₁ f₂ w ∘ sth) := by
  rw [bpath_eq]
  have c₁ := contDiff_gleg T hn r f₁ (bz f₁ w)
  have c₂ := contDiff_gleg T hn r f₂ (bz f₂ w)
  have d₁ : HasDerivAt (fun t => gleg T hn r f₁ (bz f₁ w) (1 - 4 * ((1 / 2 - t) * (1 / 2 - t))))
      ((8 * (1 / 2 - 1 / 2) : ℝ) • deriv (gleg T hn r f₁ (bz f₁ w))
        (1 - 4 * ((1 / 2 - 1 / 2) * (1 / 2 - 1 / 2)))) (1 / 2) :=
    ((c₁.differentiable one_ne_zero) _).hasDerivAt.scomp (1 / 2) (hasDerivAt_quad₁ (1 / 2))
  have d₂ : HasDerivAt (fun t => gleg T hn r f₂ (bz f₂ w) (1 - 4 * ((t - 1 / 2) * (t - 1 / 2))))
      ((-(8 * (1 / 2 - 1 / 2)) : ℝ) • deriv (gleg T hn r f₂ (bz f₂ w))
        (1 - 4 * ((1 / 2 - 1 / 2) * (1 / 2 - 1 / 2)))) (1 / 2) :=
    ((c₂.differentiable one_ne_zero) _).hasDerivAt.scomp (1 / 2) (hasDerivAt_quad₂ (1 / 2))
  refine contDiff_pglue (c₁.comp (by fun_prop)) (c₂.comp (by fun_prop)) ?_ ?_
  swap
  · rw [d₁.deriv, d₂.deriv]
    simp
  have e := gleg_one_eq T hn (r := r) h₁ h₂
  rw [subarc_zero] at e
  norm_num
  exact e

theorem bpath_zero {r f₁ f₂ w : Fin n} (H : Adm r f₁ w) :
    (gpth T hn r f₁ f₂ w ∘ sth) 0 = cwalk T hn r (sfoot T hn r f₁) := by
  rw [Function.comp_apply, sth_zero, gpth, join_of_le (by norm_num), mul_zero]
  exact gleg_zero T hn H _

theorem bpath_one {r f₁ f₂ w : Fin n} (H : Adm r f₂ w) :
    (gpth T hn r f₁ f₂ w ∘ sth) 1 = cwalk T hn r (sfoot T hn r f₂) := by
  rw [Function.comp_apply, sth_one, gpth, join_of_gt (by norm_num), subarc]
  norm_num
  exact gleg_zero T hn H _

theorem bpath_off {r f₁ f₂ w : Fin n} (H₁ : Adm r f₁ w) (H₂ : Adm r f₂ w) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (gpth T hn r f₁ f₂ w ∘ sth) t ≠ cwalk T hn r s := by
  intro t ht s hs h
  have hm := sth_mem_Ioo ht
  rw [Function.comp_apply] at h
  rcases gpth_cases T hn r f₁ f₂ w (Ioo_subset_Icc_self hm) with ⟨-, h2, hv⟩ | ⟨-, h2, hv⟩ <;>
    rw [hv] at h
  · have := gleg_meet T hn H₁ _ h2 s hs h
    linarith [hm.1]
  · have := gleg_meet T hn H₂ _ h2 s hs h
    linarith [hm.2]

theorem bpath_reg {r f₁ f₂ w : Fin n} (H₂ : Adm r f₂ w) :
    deriv (gpth T hn r f₁ f₂ w ∘ sth) 1 ≠ 0 := by
  have hc := hasDerivAt_gleg T hn (r := r) (k := f₂) (b := bz f₂ w) (u := 0)
    (p := foot T hn r f₂) (by ring)
  have hq := hasDerivAt_quad₂ 1
  have e0 : (1 : ℝ) - 4 * ((1 - 1 / 2) * (1 - 1 / 2)) = 0 := by norm_num
  rw [← e0] at hc
  have hd := hc.scomp 1 hq
  have hev : (gpth T hn r f₁ f₂ w ∘ sth) =ᶠ[nhds 1]
      ((gleg T hn r f₂ (bz f₂ w)) ∘ fun t : ℝ => 1 - 4 * ((t - 1 / 2) * (t - 1 / 2))) := by
    rw [bpath_eq]
    exact (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)).mono fun x hx =>
      if_neg (not_le.2 hx)
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  have hw : toC (wvel T hn f₂ (foot T hn r f₂)) ≠ 0 := by
    rw [← (hasDerivAt_cwalk T hn f₂ _).deriv]
    exact deriv_cwalk_ne T hn f₂ (foot_mem T hn r f₂)
  refine smul_ne_zero (by norm_num) (mul_ne_zero ?_ hw)
  exact_mod_cast gbz_ne T hn H₂

/-- The start of the path of `B` after the time change: the side end of its first leg. -/
theorem bpath_endPos (hT : NoTriple T) {r f₁ f₂ w : Fin n} (h₁ : RankParity.Indep f₁ r) :
    EndPos (cwalk T hn r) (gpth T hn r f₁ f₂ w ∘ sth) 0 1 (sfoot T hn r f₁)
      (endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₁ w)) := by
  have ho := (oparam_spec T hn (indep_swap h₁)).1
  have hs : sfoot T hn r f₁ = oparam T hn r f₁ := by unfold sfoot; rw [if_pos h₁]
  rw [hs]
  rcases leg_endPos T hn h₁ (sub_ne_zero.1 (bz_sub_ne T hn h₁ (z := w))) with
    ⟨hs', v, ε, hv, hε, hpos, hp⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · have hq := hasDerivAt_quad₁ 0
    have e0 : (1 : ℝ) - 4 * ((1 / 2 - 0) * (1 / 2 - 0)) = 0 := by norm_num
    rw [← e0, ← gleg_of_indep T hn h₁] at hv
    have hd := hv.scomp 0 hq
    have hev : (gpth T hn r f₁ f₂ w ∘ sth) =ᶠ[nhds 0]
        ((gleg T hn r f₁ (bz f₁ w)) ∘ fun t : ℝ => 1 - 4 * ((1 / 2 - t) * (1 / 2 - t))) := by
      rw [bpath_eq]
      exact (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).mono fun x hx => if_pos hx.le
    refine Or.inl ⟨hs', _, ε, hd.congr_of_eventuallyEq hev, hε, ?_,
      (endPos_legEnd T hn hT h₁ _ _).trans hp⟩
    rw [Complex.real_smul, cross_real_mul_right]
    have e8 : (8 : ℝ) * (1 / 2 - 0) = 4 := by norm_num
    rw [e8]
    nlinarith
  · linarith [ho.2]
  · linarith [ho.1]

variable (hT : NoTriple T)

/-- No crossing of the two paths sits at the vertex `w` (`t = 1/2`). -/
theorem ggcrossSet_ne_half {r z w e₁ e₂ f₁ f₂ : Fin n} (H : GGCase r z w e₁ e₂ f₁ f₂) :
    ∀ s ∈ ggcrossSet T hn hT r z w e₁ e₂ f₁ f₂, s ≠ 1 / 2 := by
  intro s hs
  simp only [ggcrossSet, ggsetL, ggsetR, Finset.mem_union, mem_ite_singleton] at hs
  rcases hs with (⟨c, rfl⟩ | ⟨c, rfl⟩) | (⟨c, rfl⟩ | ⟨c, rfl⟩)
  · unfold gpL; linarith [(ggcnd_mem T hn hT H.ha₁ H.hb₁ c).2.2]
  · unfold gpL; linarith [(ggcnd_mem T hn hT H.ha₂ H.hb₁ c).2.2]
  · unfold gpR; linarith [(ggcnd_mem T hn hT H.ha₁ H.hb₂ c).2.2]
  · unfold gpR; linarith [(ggcnd_mem T hn hT H.ha₂ H.hb₂ c).2.2]

/-- **(K2) for the drawing, `B` ending at the corner `x`**: the first leg of `B` on a side, the second
 at the corner `x = tl r`, no leg of `A` at `x`. -/
theorem k2_cornerB_x {r z w e₁ e₂ f₁ f₂ : Fin n} (H : GGCase r z w e₁ e₂ f₁ f₂)
    (hA₁ : RankParity.Indep e₁ r ∨ RankParity.Incident e₁ (RankParity.hd r))
    (hA₂ : RankParity.Indep e₂ r ∨ RankParity.Incident e₂ (RankParity.hd r))
    (hf₁ : RankParity.Indep f₁ r) (hf₂ : ¬ RankParity.Indep f₂ r)
    (hx : ¬ RankParity.Incident f₂ (RankParity.hd r)) :
    K2Eq (cyclePattern T hn hT) r z w e₁ e₂ f₁ f₂ := by
  obtain ⟨S, τ, v, w', hS, hmeet, hcross, hsum⟩ := pack_sth (σ₀ := gpth T hn r f₁ f₂ w)
    (fun s hs => (ggcrossSet_data T hn hT H s hs).1) (ggcrossSet_ne_half T hn hT H)
    (ggpack_meet T hn hT H) (fun s hs => (ggcrossSet_data T hn hT H s hs).2)
  have hfe : ∀ {f e : Fin n}, RankParity.Incident f w → RankParity.Incident e z → f ≠ e :=
    fun hf he h => H.hzw _ (h ▸ he) hf
  have hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      subarc (gleg T hn r e₂ (bz e₂ z)) 1 0 t = cwalk T hn r s → t = 1 := by
    intro t ht s hs h
    have := gleg_meet T hn H.ha₂ _
      (subarc_param_mem ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ ht) s hs h
    linarith
  have hu₁ : sfoot T hn r f₁ ∈ Ioo (0 : ℝ) 1 := by
    unfold sfoot
    rw [if_pos hf₁]
    exact (oparam_spec T hn (indep_swap hf₁)).1
  have hs1 : sfoot T hn r f₁ = oparam T hn r f₁ := by unfold sfoot; rw [if_pos hf₁]
  have hσ1 : (gpth T hn r f₁ f₂ w ∘ sth) 1 = cwalk T hn r 0 := by
    rw [bpath_one T hn H.hb₂, sfoot_x T hn hf₂ hx]
  obtain ⟨r₀, hr₀, K⟩ := k2_corner_free_x (σ := gpth T hn r f₁ f₂ w ∘ sth)
    (continuousOn_gleg T hn r e₁ _)
    (continuousOn_subarc (continuousOn_gleg T hn r e₂ _) ⟨zero_le_one, le_rfl⟩
      ⟨le_rfl, zero_le_one⟩)
    (contDiff_cwalk T hn r) (cwalk_injOn T hn r) (fun s hs => deriv_cwalk_ne T hn r hs)
    (sfoot_ne T hn hT H.ha₁ H.ha₂ H.he) (sfoot_ne_zero T hn hA₁) (sfoot_ne_zero T hn hA₂)
    (gleg_zero T hn H.ha₁ _) (gleg_one_eq T hn H.ha₁.hz H.ha₂.hz)
    (by rw [subarc_one]; exact gleg_zero T hn H.ha₂ _)
    (gleg_meet T hn H.ha₁) hm₂
    (gleg_endPos T hn hT r e₁ z) (endPos_rev (gleg_endPos T hn hT r e₂ z))
    (contDiff_bpath T hn H.hb₁.hz H.hb₂.hz) hu₁
    ⟨by rw [hs1]; exact oparam_ne_sfoot T hn hT hf₁ (hfe H.hb₁.hz H.ha₁.hz),
      by rw [hs1]; exact oparam_ne_sfoot T hn hT hf₁ (hfe H.hb₁.hz H.ha₂.hz)⟩
    (bpath_zero T hn H.hb₁) hσ1 (bpath_reg T hn H.hb₂) (bpath_off T hn H.hb₁ H.hb₂)
    (bpath_endPos T hn hT hf₁) S hS hmeet hcross
  obtain ⟨sr, -, -, φ, hφ, -, hK⟩ := K (r₀ / 2) ⟨by linarith, by linarith⟩
  unfold K2Eq
  rw [← ggcrossSet_sum T hn hT H, ← hsum, hK]
  have hq : 3 < 3 - φ / (2 * π) := by
    have : φ / (2 * π) < 0 := div_neg_of_neg_of_pos hφ.2 (by positivity)
    linarith
  rw [cycInd_gap (endPos_lt_three T hn hT hA₁) (endPos_lt_three T hn hT hA₂) hq
    (x' := endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₂ w))
    (by rw [legEnd_x T hn hT hf₂ hx]; norm_num)]
  have hpy : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hpx : (7 / 2 : ℝ) ∈ Ioo (3 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have J := fun (X : RankParity.LegEnd n) (hX : SideOK r X) =>
    between_cyclePattern T hn hT hpy hpx hX (sideOK_legEnd (cyclePattern T hn hT) r e₁ z)
      (sideOK_legEnd (cyclePattern T hn hT) r e₂ z)
  rw [ite_eq_cycInd (cycInd_zero_or_one _ _ _) (J _ (sideOK_legEnd (cyclePattern T hn hT) r f₁ w)),
    ite_eq_cycInd (cycInd_zero_or_one _ _ _) (J _ (sideOK_legEnd (cyclePattern T hn hT) r f₂ w))]

end ConwayThrackle.Draw
