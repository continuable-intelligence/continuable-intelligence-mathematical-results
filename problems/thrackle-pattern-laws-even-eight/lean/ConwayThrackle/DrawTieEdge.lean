import ConwayThrackle.DrawTieOpp
import ConwayThrackle.DrawKTwoNonAdj

/-!
Filković (arXiv:2612.01414v1), condition (K), (K2), equation (1), Definition 2.4, for the pattern
`cyclePattern T` of a thrackled cycle `Cₙ` without triple points, at the instances in which an edge
`g` joins `z` and `w` (`TCase`): `A` is the path `g, e` through `z`, `B` the path `g, f` through
`w`. The two legs of `g` leave the cut arc at the same point, on opposite sides; the crossings of
`B` with `Â` are the crossings of the legs of `e` and `f` only (`tpth_meet`: a leg of `g` meets the
other leg of `g` only at the foot, and an adjacent edge only at the common vertex, which is not on
the leg). The curve theorem is `k2_hat_tie`.

* `bz_pair`, `not_indep_of_common`, `leg_same_miss`, `leg_adj_miss`: the meeting laws at `g`;
* `tpth_meet`, `tpack_meet`, `tpair`, `tpack`: the packaging (one crossing set, the pair `(e, f)`);
* `endPos_g_ne`, `k2_tie`: equation (1) at `(r; z, w; g, e; g, f)`.
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

variable {n : ℕ}

/-- The shared-edge configuration: `g` joins `z` and `w` (neither an end of the cut edge `r`),
`e ≠ g` is the other edge at `z` (any class), `f ≠ g` the other edge at `w` (independent of `r`). -/
structure TCase (r z w g e f : Fin n) : Prop where
  hg : RankParity.Indep g r
  hgz : RankParity.Incident g z
  hgw : RankParity.Incident g w
  hzw : z ≠ w
  ha : Adm r e z
  heg : e ≠ g
  hf : RankParity.Indep f r
  hfw : RankParity.Incident f w
  hfg : f ≠ g

/-- The two ends of an edge have the two different end parameters `0`, `1`. -/
theorem bz_pair {g z w : Fin n} (hzw : z ≠ w) (hz : RankParity.Incident g z)
    (hw : RankParity.Incident g w) :
    (bz g z = 0 ∧ bz g w = 1) ∨ (bz g z = 1 ∧ bz g w = 0) := by
  unfold bz
  by_cases h1 : z = RankParity.tl g
  · have h2 : w ≠ RankParity.tl g := fun h => hzw (h1.trans h.symm)
    exact Or.inl ⟨if_pos h1, if_neg h2⟩
  · have h2 : w = RankParity.tl g := by
      rcases hw with hw | hw
      · exact hw
      · rcases hz with hz | hz
        · exact absurd hz h1
        · exact absurd (hz.trans hw.symm) hzw
    exact Or.inr ⟨if_neg h1, if_pos h2⟩

/-- Two edges with a common vertex are not independent. -/
theorem not_indep_of_common {a b c : Fin n} (ha : RankParity.Incident a c)
    (hb : RankParity.Incident b c) : ¬ RankParity.Indep a b := by
  rintro ⟨-, h1, h2, h3, h4⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact h1 (ha.symm.trans hb)
  · exact h2 (ha.symm.trans hb)
  · exact h3 (ha.symm.trans hb)
  · exact h4 (ha.symm.trans hb)

variable (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

/-- **The two legs of one edge meet only at the foot.** -/
theorem leg_same_miss {r g z w : Fin n} (hg : RankParity.Indep g r) (hzw : z ≠ w)
    (hz : RankParity.Incident g z) (hw : RankParity.Incident g w) {u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (h : leg T hn r g (bz g w) u = leg T hn r g (bz g z) u') : u = 0 := by
  have ho := (oparam_spec T hn hg).1
  unfold leg subarc cwalk at h
  have hp := subarc_param_mem (Ioo_subset_Icc_self ho) (bz_mem g w) hu
  have hp' := subarc_param_mem (Ioo_subset_Icc_self ho) (bz_mem g z) hu'
  have he := walk_injOn T hn g hp hp' (toC.injective h)
  rcases bz_pair hzw hz hw with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · rw [h0, h1] at he
    nlinarith [hu.1, hu'.1, ho.1, ho.2, mul_nonneg hu'.1 ho.1.le]
  · rw [h0, h1] at he
    nlinarith [hu.1, hu'.1, ho.1, ho.2, mul_nonneg hu'.1 (sub_nonneg.2 ho.2.le)]

/-- **A side leg misses an adjacent edge**: the leg of `a` at `x` and the walk of an edge `b ≠ a`
at the other end `c` of `a` meet only at `c`, which is not on the leg. -/
theorem leg_adj_miss {r a b x c : Fin n} (ha : RankParity.Indep a r) (hx : RankParity.Incident a x)
    (hc : RankParity.Incident a c) (hxc : x ≠ c) (hab : a ≠ b) (hbc : RankParity.Incident b c)
    {u q : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    leg T hn r a (bz a x) u ≠ cwalk T hn b q := by
  intro h
  have ho := (oparam_spec T hn ha).1
  unfold leg subarc cwalk at h
  have hp := subarc_param_mem (Ioo_subset_Icc_self ho) (bz_mem a x) hu
  have hw := walk_meet_adj T hn hab ((mem_cedge hn).2 hc) ((mem_cedge hn).2 hbc) hp hq
    (toC.injective h)
  rw [← walk_bz T hn hc] at hw
  have he := walk_injOn T hn a hp (bz_mem a c) hw
  rcases bz_pair hxc hx hc with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · rw [h0, h1] at he
    nlinarith [hu.1, hu.2, ho.1, ho.2]
  · rw [h0, h1] at he
    nlinarith [hu.1, hu.2, ho.1, ho.2]

include hn in
theorem TCase.hew {r z w g e f : Fin n} (H : TCase r z w g e f) : ¬ RankParity.Incident e w :=
  fun h => H.heg (edge_eq_of_ends hn H.hzw H.ha.hz h H.hgz H.hgw)

include hn in
theorem TCase.hfz {r z w g e f : Fin n} (H : TCase r z w g e f) : ¬ RankParity.Incident f z :=
  fun h => H.hfg (edge_eq_of_ends hn H.hzw h H.hfw H.hgz H.hgw)

theorem TCase.hag {r z w g e f : Fin n} (H : TCase r z w g e f) : Adm r g z :=
  ⟨H.hgz, H.ha.ht, H.ha.hh⟩

variable (hT : NoTriple T) {r z w g e f : Fin n}

/-- **The crossings of `B` with the path `A` at the shared edge** are the crossings of the legs of
`e` and `f`. -/
theorem tpth_meet (H : TCase r z w g e f) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : pth T hn r g f w s = gpth T hn r g e z t) :
    Cnd (cyclePattern T hn hT) r z w e f ∧ s = pR T hn r f w e ∧ t = gpR T hn r e z f := by
  rcases pth_cases T hn r g f w (Ioo_subset_Icc_self hs) with ⟨-, hs2, hsv⟩ | ⟨-, hs2, hsv⟩ <;>
    rcases gpth_cases T hn r g e z ht with ⟨-, ht2, htv⟩ | ⟨-, ht2, htv⟩ <;>
    rw [hsv, htv] at h
  · rw [gleg_of_indep T hn H.hg] at h
    have := leg_same_miss T hn H.hg H.hzw H.hgz H.hgw hs2 ht2 h
    linarith [hs.1]
  · exact absurd h (leg_adj_miss T hn H.hg H.hgw H.hgz (Ne.symm H.hzw) (Ne.symm H.heg) H.ha.hz hs2
      (subarc_param_mem (foot_mem T hn r e) (bz_mem e z) ht2))
  · rw [gleg_of_indep T hn H.hg] at h
    exact absurd h.symm (leg_adj_miss T hn H.hg H.hgz H.hgw H.hzw (Ne.symm H.hfg) H.hfw ht2
      (subarc_param_mem (Ioo_subset_Icc_self (oparam_spec T hn H.hf).1) (bz_mem f w) hs2))
  · obtain ⟨c, hu, hu'⟩ :=
      glegs_pair T hn hT H.ha H.hf H.hfw (H.hfz hn) (H.hew hn) ht2 hs2 h.symm
    exact ⟨c, by unfold pR; linarith, by unfold gpR; linarith⟩

/-- `hmeet` of `k2_hat_tie` at the shared edge. -/
theorem tpack_meet (H : TCase r z w g e f) :
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      pth T hn r g f w s = hatG T hn r z g e t →
        s ∈ setR T hn hT r z w e f ∧ t = gpR T hn r e z f / 2 := by
  intro s hs t ht h
  rcases join_cases (f := gpth T hn r g e z)
      (g := subarc (cwalk T hn r) (sfoot T hn r e) (sfoot T hn r g)) ht with
    ⟨-, ht2, htv⟩ | ⟨-, ht2, htv⟩
  · have h' : pth T hn r g f w s = gpth T hn r g e z (2 * t) := h.trans htv
    obtain ⟨c, h1, h2⟩ := tpth_meet T hn hT H hs ht2 h'
    refine ⟨?_, by linarith⟩
    simp only [setR, mem_ite_singleton]
    exact ⟨c, h1⟩
  · exfalso
    have hx := subarc_param_mem (sfoot_mem T hn r e) (sfoot_mem T hn r g) ht2
    have h' : pth T hn r g f w s = subarc (cwalk T hn r) (sfoot T hn r e) (sfoot T hn r g)
        (2 * t - 1) := h.trans htv
    unfold subarc at h'
    rcases pth_cases T hn r g f w (Ioo_subset_Icc_self hs) with ⟨-, hs2, hsv⟩ | ⟨-, hs2, hsv⟩ <;>
      rw [hsv] at h'
    · have := leg_meet T hn H.hg (bz_mem g w) (sub_ne_zero.1 (bz_sub_ne T hn H.hg (z := w)))
        _ hs2 _ hx h'
      linarith [hs.1]
    · have := leg_meet T hn H.hf (bz_mem f w) (sub_ne_zero.1 (bz_sub_ne T hn H.hf (z := w)))
        _ hs2 _ hx h'
      linarith [hs.2]

/-- **The one counted crossing at the shared edge** (the pair `(e, f)`). -/
theorem tpair (H : TCase r z w g e f) (c : Cnd (cyclePattern T hn hT) r z w e f) :
    gpR T hn r e z f / 2 ∈ Ioo (0 : ℝ) 1 ∧ pR T hn r f w e ∈ Ioo (0 : ℝ) 1 ∧
      pth T hn r g f w (pR T hn r f w e) = hatG T hn r z g e (gpR T hn r e z f / 2) ∧
      HasDerivAt (hatG T hn r z g e) (deriv (hatG T hn r z g e) (gpR T hn r e z f / 2))
        (gpR T hn r e z f / 2) ∧
      HasDerivAt (pth T hn r g f w) (deriv (pth T hn r g f w) (pR T hn r f w e))
        (pR T hn r f w e) ∧
      cross (deriv (hatG T hn r z g e) (gpR T hn r e z f / 2))
        (deriv (pth T hn r g f w) (pR T hn r f w e)) ≠ 0 ∧
      sgnR (cross (deriv (hatG T hn r z g e) (gpR T hn r e z f / 2))
        (deriv (pth T hn r g f w) (pR T hn r f w e))) =
        RankParity.epsOut e z * RankParity.epsOut f w * (cyclePattern T hn hT).sgn e f := by
  have hm := gcnd_mem T hn hT H.ha H.hf H.hfw c
  obtain ⟨hAI, hAv, hAd⟩ := gpth_at_R T hn (a₁ := g) H.ha hm.1
  obtain ⟨hBI, hBv, hBd⟩ := pth_at_R T hn (a₁ := g) H.hf hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := gleg T hn r g (bz g z))
    (ℓ₂ := subarc (gleg T hn r e (bz e z)) 1 0) (ρ := cwalk T hn r) (s₁ := sfoot T hn r g)
    (s₂ := sfoot T hn r e) ⟨by linarith [hAI.1], hAI.2⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := gpair_gen T hn hT H.ha H.hf c.1 H.hfw
    (by norm_num : (2 * -2 : ℝ) ≠ 0) (by norm_num : (-2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * -2 : ℝ) * -2) = 1 := by norm_num [sgnR]
  refine ⟨hI, ⟨by linarith [hBI.1], hBI.2⟩, h1, h2, h3, h4, ?_⟩
  unfold hatG
  rw [h5, hs, epsOut_eq_neg hn H.ha.hz, epsOut_eq_neg hn H.hfw]
  ring

/-- The start of `B` and the foot of `A` lie at one point on opposite sides:
`E(g, w) ≠ E(g, z)` as positions. -/
theorem endPos_g_ne (H : TCase r z w g e f) :
    endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r g w) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r g z) := by
  rw [endPos_legEnd T hn hT H.hg, endPos_legEnd T hn hT H.hg]
  change kpos _ (legSide T hn r g (bz g w)) ≠ kpos _ (legSide T hn r g (bz g z))
  have ho := (oparam_spec T hn (indep_swap H.hg)).1
  have key : ∀ a b : ℝ, (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) →
      kpos (oparam T hn r g) a ≠ kpos (oparam T hn r g) b := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rw [kpos_one, kpos_neg_one] <;> intro h <;>
      linarith [ho.2]
  apply key
  rcases (cyclePattern T hn hT).sgn_unit g r H.hg with hs | hs <;>
    rcases bz_pair H.hzw H.hgz H.hgw with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;>
    simp only [h0, h1, legSide_tail T hn hT H.hg, legSide_head T hn hT H.hg, hs] <;> norm_num

/-- **(K2) for the drawing at the shared edge**: `g` joins `z` and `w`, `e` is the other edge at `z`
 (any class), `f` the other edge at `w`, independent of `r`. -/
theorem k2_tie (H : TCase r z w g e f) : K2Eq (cyclePattern T hn hT) r z w g e g f := by
  have hsf : sfoot T hn r g = oparam T hn r g := if_pos H.hg
  have hbo : ∀ {k x : Fin n}, RankParity.Indep k r → bz k x ≠ oparam T hn k r :=
    fun h => sub_ne_zero.1 (bz_sub_ne T hn h)
  have hfe : f ≠ e := fun h => H.hew hn (h ▸ H.hfw)
  have hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      subarc (gleg T hn r e (bz e z)) 1 0 t = cwalk T hn r s → t = 1 := by
    intro t ht s hs h
    have := gleg_meet T hn H.ha _
      (subarc_param_mem ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ ht) s hs h
    linarith
  have hs₁ : sfoot T hn r g ∈ Ioo (0 : ℝ) 1 := by
    rw [hsf]; exact (oparam_spec T hn (indep_swap H.hg)).1
  have hQ₁ : EndPos (cwalk T hn r) (pth T hn r g f w) 0 1 (sfoot T hn r g)
      (endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r g w)) := by
    have h := gleg_endPos T hn hT r g w
    rw [gleg_of_indep T hn H.hg] at h
    exact endPos_join_left h
  have hS : ∀ s ∈ setR T hn hT r z w e f, s ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    simp only [setR, mem_ite_singleton] at hs
    obtain ⟨c, rfl⟩ := hs
    exact (tpair T hn hT H c).2.1
  have hcross : ∀ s ∈ setR T hn hT r z w e f,
      gpR T hn r e z f / 2 ∈ Ioo (0 : ℝ) 1 ∧
        pth T hn r g f w s = hatG T hn r z g e (gpR T hn r e z f / 2) ∧
        HasDerivAt (hatG T hn r z g e) (deriv (hatG T hn r z g e) (gpR T hn r e z f / 2))
          (gpR T hn r e z f / 2) ∧
        HasDerivAt (pth T hn r g f w) (deriv (pth T hn r g f w) s) s ∧
        cross (deriv (hatG T hn r z g e) (gpR T hn r e z f / 2))
          (deriv (pth T hn r g f w) s) ≠ 0 := by
    intro s hs
    simp only [setR, mem_ite_singleton] at hs
    obtain ⟨c, rfl⟩ := hs
    obtain ⟨h1, -, h3, h4, h5, h6, -⟩ := tpair T hn hT H c
    exact ⟨h1, h3, h4, h5, h6⟩
  have K := k2_hat_tie (σ := pth T hn r g f w) (continuousOn_gleg T hn r g _)
    (continuousOn_subarc (continuousOn_gleg T hn r e _) ⟨zero_le_one, le_rfl⟩
      ⟨le_rfl, zero_le_one⟩)
    (contDiff_cwalk T hn r) (cwalk_injOn T hn r) (fun s hs => deriv_cwalk_ne T hn r hs)
    (sfoot_ne T hn hT H.hag H.ha (Ne.symm H.heg)) hs₁
    (gleg_zero T hn H.hag _) (gleg_one_eq T hn H.hgz H.ha.hz)
    (by rw [subarc_one]; exact gleg_zero T hn H.ha _)
    (gleg_meet T hn H.hag) hm₂
    (gleg_endPos T hn hT r g z) (endPos_rev (gleg_endPos T hn hT r e z))
    (continuousOn_pth T hn H.hgw H.hfw)
    (oparam_spec T hn (indep_swap H.hf)).1
    ⟨oparam_ne_sfoot T hn hT H.hf H.hfg, oparam_ne_sfoot T hn hT H.hf hfe⟩
    (by rw [hsf]; exact pth_zero T hn H.hg f w) (pth_one T hn H.hf g w)
    hQ₁ (endPos_g_ne T hn hT H)
    (endPos_join_right (endPos_rev (leg_endPos T hn H.hf (hbo H.hf))))
    (τ := fun _ => gpR T hn r e z f / 2)
    (v := fun _ => deriv (hatG T hn r z g e) (gpR T hn r e z f / 2))
    (w := fun s => deriv (pth T hn r g f w) s)
    (setR T hn hT r z w e f) hS (tpack_meet T hn hT H) hcross
  have hsum : (∑ s ∈ setR T hn hT r z w e f,
      if 0 < cross (deriv (hatG T hn r z g e) (gpR T hn r e z f / 2))
        (deriv (pth T hn r g f w) s) then (1 : ℤ) else -1) =
      RankParity.term (cyclePattern T hn hT) r z w e f (RankParity.epsOut e z)
        (RankParity.epsOut f w) := by
    simp only [setR, sum_ite_singleton]
    by_cases c : Cnd (cyclePattern T hn hT) r z w e f
    · have c' := c
      unfold Cnd at c'
      rw [RankParity.term, if_pos c, if_pos c']
      exact (tpair T hn hT H c).2.2.2.2.2.2
    · have c' := c
      unfold Cnd at c'
      rw [RankParity.term, if_neg c, if_neg c']
  have t0 : ∀ {a b c : Fin n} (x y : ℤ), RankParity.Incident a c → RankParity.Incident b c →
      RankParity.term (cyclePattern T hn hT) r z w a b x y = 0 := by
    intro a b c x y ha hb
    rw [RankParity.term, if_neg]
    exact fun h => not_indep_of_common ha hb h.1
  unfold K2Eq
  rw [t0 _ _ H.hgz H.hgz, t0 _ _ H.hgw H.hfw, t0 _ _ H.ha.hz H.hgz, ← hsum, K]
  have hpy : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hpx : (7 / 2 : ℝ) ∈ Ioo (3 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have J := fun (X : RankParity.LegEnd n) (hX : SideOK r X) =>
    between_cyclePattern T hn hT hpy hpx hX (sideOK_legEnd (cyclePattern T hn hT) r g z)
      (sideOK_legEnd (cyclePattern T hn hT) r e z)
  have J1 := J _ (sideOK_legEnd (cyclePattern T hn hT) r g w)
  have J2 := J _ (sideOK_legEnd (cyclePattern T hn hT) r f w)
  rw [endPos_legEnd T hn hT H.hf] at J2
  rw [ite_eq_cycInd (cycInd_zero_or_one _ _ _) J1, ite_eq_cycInd (cycInd_zero_or_one _ _ _) J2]
  simp
  rfl

end ConwayThrackle.Draw
