import ConwayThrackle.DrawLegCross

/-!
Filković (arXiv:2612.01414v1), condition (K2), equation (1), its left-hand side, for the drawing of
a thrackled cycle `Cₙ` without triple points, cut along the edge `r`. The path `A` runs through `z`
along the leg of `e₁` (towards `z`) and the leg of `e₂` (away from `z`); the path `B` runs through
`w` along the legs of `f₁` and `f₂`; both are `pth`. The closed curve `Â = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂`
(`ℓ₁`, `ℓ₂` the two halves of `pth r e₁ e₂ z`, `ρ = cwalk r`) is the curve of `k2_hat_sides`. In the
side class (every edge of `A` and `B` independent of `r`, no edge joins `z` and `w`, `SideCase`):

* `contDiff_cwalk`, `deriv_cwalk_ne`, `cwalk_injOn`: the cut arc is a regular injective `C¹` curve
  (the contract of `k2_hat_sides` on `ρ`);
* `legs_pair`: two legs meet only when the pair is counted by `term`, and then exactly at the
  parameters `lpar`; an adjacent pair never meets;
* `pack_sides` (J4d): `σ = pth r f₁ f₂ w` meets `Â` at interior parameters only in the finite set
  `crossSet`, once in parameters (`crossPar`), transversally, and `Σ_{s ∈ S} sgn cross = term₁₁ +
  term₁₂ + term₂₁ + term₂₂`, the left-hand side of (1).
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

/-- The side class of an instance `(r; z, w; e₁, e₂; f₁, f₂)` of (K2): every edge of the two paths
is independent of `r`, and no edge has both `z` and `w` as ends. -/
structure SideCase {n : ℕ} (r z w e₁ e₂ f₁ f₂ : Fin n) : Prop where
  he₁ : RankParity.Indep e₁ r
  he₂ : RankParity.Indep e₂ r
  hf₁ : RankParity.Indep f₁ r
  hf₂ : RankParity.Indep f₂ r
  hz₁ : RankParity.Incident e₁ z
  hz₂ : RankParity.Incident e₂ z
  hw₁ : RankParity.Incident f₁ w
  hw₂ : RankParity.Incident f₂ w
  he : e₁ ≠ e₂
  hf : f₁ ≠ f₂
  hzw : ∀ k : Fin n, RankParity.Incident k z → ¬ RankParity.Incident k w

/-- The condition of `term` for the pair `(e, f)`. -/
def Cnd {n : ℕ} (P : RankParity.Pattern n) (r z w e f : Fin n) : Prop :=
  RankParity.Indep e f ∧ RankParity.MeetsLeg P r e z f ∧ RankParity.MeetsLeg P r f w e

instance {n : ℕ} (P : RankParity.Pattern n) (r z w e f : Fin n) : Decidable (Cnd P r z w e f) := by
  unfold Cnd; infer_instance

theorem cross_two_left (a b : ℂ) : cross (2 * a) b = 2 * cross a b := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; ring

theorem cross_two_right (a b : ℂ) : cross a (2 * b) = 2 * cross a b := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; ring

theorem epsOut_eq_neg {n : ℕ} (hn : 3 ≤ n) {e z : Fin n} (hz : RankParity.Incident e z) :
    RankParity.epsOut e z = -RankParity.epsIn e z := by
  have h := tl_ne_hd hn e
  unfold RankParity.epsOut RankParity.epsIn
  rcases hz with hz | hz
  · have h1 : RankParity.tl e = z := hz.symm
    have h2 : RankParity.hd e ≠ z := fun h' => h (h1.trans h'.symm)
    rw [if_pos h1, if_neg h2]
    norm_num
  · have h1 : RankParity.hd e = z := hz.symm
    have h2 : RankParity.tl e ≠ z := fun h' => h (h'.trans h1.symm)
    rw [if_pos h1, if_neg h2]

variable {n : ℕ} (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

/-!
 ### The cut arc as a curve of the winding-index library
-/

theorem contDiff_cwalk (k : Fin n) : ContDiff ℝ 1 (cwalk T hn k) := by
  have ha : ContDiff ℝ 1 (T.arc (cedge hn k)) := (T.arc_smooth _).of_le (by simp)
  by_cases h : Fwd T hn k
  · have e : cwalk T hn k = fun t => toC (T.arc (cedge hn k) t) :=
      funext fun t => by simp [cwalk, walk, h]
    rw [e]
    exact toC.contDiff.comp ha
  · have e : cwalk T hn k = fun t => toC (T.arc (cedge hn k) (1 - t)) :=
      funext fun t => by simp [cwalk, walk, h]
    rw [e]
    exact toC.contDiff.comp (ha.comp (contDiff_const.sub contDiff_id))

theorem deriv_cwalk_ne (k : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (cwalk T hn k) t ≠ 0 := by
  rw [(hasDerivAt_cwalk T hn k t).deriv]
  intro h0
  have hw : wvel T hn k t = 0 := toC.injective (h0.trans (map_zero toC).symm)
  unfold wvel at hw
  split_ifs at hw
  · exact T.arc_regular _ t ht hw
  · exact T.arc_regular _ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (neg_eq_zero.1 hw)

theorem cwalk_injOn (k : Fin n) : InjOn (cwalk T hn k) (Icc 0 1) :=
  fun _ hs _ ht h => walk_injOn T hn k hs ht (toC.injective h)

theorem continuousOn_leg (r k : Fin n) (b : ℝ) : ContinuousOn (leg T hn r k b) (Icc 0 1) := by
  have hc := (contDiff_cwalk T hn k).continuous
  have hl : Continuous fun u : ℝ => oparam T hn k r + u * (b - oparam T hn k r) := by fun_prop
  exact (hc.comp hl).continuousOn

theorem walk_bz {k z : Fin n} (hz : RankParity.Incident k z) : walk T hn k (bz k z) = T.pos z := by
  unfold bz
  split_ifs with h
  · rw [walk_zero, h]
    rfl
  · rw [walk_one, hz.resolve_left h]
    rfl

theorem cwalk_bz {k z : Fin n} (hz : RankParity.Incident k z) :
    cwalk T hn k (bz k z) = toC (T.pos z) := by
  unfold cwalk
  rw [walk_bz T hn hz]

/-!
 ### Two legs meet only at the crossing counted by term
-/

/-- The parameter on the leg of `e` at `z` (cut along `r`) of the crossing with `f`. -/
noncomputable def lpar (r e z f : Fin n) : ℝ :=
  (oparam T hn e f - oparam T hn e r) / (bz e z - oparam T hn e r)

theorem lpar_spec {r e : Fin n} (her : RankParity.Indep e r) (z f : Fin n) :
    oparam T hn e r + lpar T hn r e z f * (bz e z - oparam T hn e r) = oparam T hn e f := by
  unfold lpar
  rw [div_mul_cancel₀ _ (bz_sub_ne T hn her (z := z))]
  ring

theorem leg_lpar {r e : Fin n} (her : RankParity.Indep e r) (z f : Fin n) :
    leg T hn r e (bz e z) (lpar T hn r e z f) = cwalk T hn e (oparam T hn e f) := by
  unfold leg
  rw [subarc, lpar_spec T hn her]

/-- An adjacent pair meets at its common vertex, which lies on neither leg. -/
theorem legs_pair (hT : NoTriple T) {r e f z w : Fin n} (her : RankParity.Indep e r)
    (hfr : RankParity.Indep f r) (hz : RankParity.Incident e z) (hw : RankParity.Incident f w)
    (hfz : ¬ RankParity.Incident f z) {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (hm : leg T hn r e (bz e z) u = leg T hn r f (bz f w) u') :
    Cnd (cyclePattern T hn hT) r z w e f ∧ u = lpar T hn r e z f ∧ u' = lpar T hn r f w e := by
  have hoe := (oparam_spec T hn her).1
  have hof := (oparam_spec T hn hfr).1
  by_cases hef : RankParity.Indep e f
  · obtain ⟨h1, h2⟩ := legs_meet_param T hn hef (bz_mem e z) (bz_mem f w) hu hu'
      (Ioo_subset_Icc_self hoe) (Ioo_subset_Icc_self hof) hm
    obtain ⟨m1, m2⟩ := (legs_meet_iff T hn hT her hfr hef hz hw).1 ⟨u, hu, u', hu', hm⟩
    refine ⟨⟨hef, m1, m2⟩, ?_, ?_⟩
    · unfold lpar
      rw [eq_div_iff (bz_sub_ne T hn her)]
      linarith
    · unfold lpar
      rw [eq_div_iff (bz_sub_ne T hn hfr)]
      linarith
  · exfalso
    have hne : e ≠ f := fun h => hfz (h ▸ hz)
    obtain ⟨v, hve, hvf⟩ : ∃ v, RankParity.Incident e v ∧ RankParity.Incident f v := by
      by_contra hc
      push Not at hc
      apply hef
      refine ⟨hne, ?_, ?_, ?_, ?_⟩ <;> intro h
      · exact hc _ (Or.inl rfl) (Or.inl h)
      · exact hc _ (Or.inl rfl) (Or.inr h)
      · exact hc _ (Or.inr rfl) (Or.inl h)
      · exact hc _ (Or.inr rfl) (Or.inr h)
    have hvz : v ≠ z := fun h => hfz (h ▸ hvf)
    have hpI := subarc_param_mem (Ioo_subset_Icc_self hoe) (bz_mem e z) hu
    have hpI' := subarc_param_mem (Ioo_subset_Icc_self hof) (bz_mem f w) hu'
    unfold leg subarc at hm
    have hp := walk_meet_adj T hn hne ((mem_cedge hn).2 hve) ((mem_cedge hn).2 hvf) hpI hpI'
      (cwalk_meet T hn hm)
    rw [← walk_bz T hn hve] at hp
    have he := walk_injOn T hn e hpI (bz_mem e v) hp
    unfold bz at he
    split_ifs at he with h1 h2 h2
    · exact hvz (h2.trans h1.symm)
    · nlinarith [mul_nonneg hu.1 hoe.1.le, hoe.2]
    · nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hoe.2.le), hoe.1]
    · exact hvz ((hve.resolve_left h2).trans (hz.resolve_left h1).symm)

/-- A crossing counted on the leg lies strictly inside it. -/
theorem lpar_mem (hT : NoTriple T) {r e f z : Fin n} (her : RankParity.Indep e r)
    (hef : RankParity.Indep e f) (hfr : RankParity.Indep f r) (hz : RankParity.Incident e z)
    (hm : RankParity.MeetsLeg (cyclePattern T hn hT) r e z f) :
    lpar T hn r e z f ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨u, hu, he⟩ := (onLeg_iff T hn hT her hef hfr hz).2 hm
  have hue : u = lpar T hn r e z f := by
    unfold lpar
    rw [eq_div_iff (bz_sub_ne T hn her)]
    linarith
  rw [← hue]
  have hne := oparam_ne T hn hT her hef (fun h => hfr.1 h.symm)
  have ho := (oparam_spec T hn hef).1
  refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
  · rintro rfl
    apply hne
    linarith
  · rintro rfl
    unfold bz at he
    split_ifs at he <;> linarith [ho.1, ho.2]

/-- Two crossings on one leg have different parameters. -/
theorem lpar_ne (hT : NoTriple T) {r e f f' z : Fin n} (her : RankParity.Indep e r)
    (hf : RankParity.Indep e f) (hf' : RankParity.Indep e f') (hff : f ≠ f') :
    lpar T hn r e z f ≠ lpar T hn r e z f' := by
  intro h
  unfold lpar at h
  rw [div_left_inj' (bz_sub_ne T hn her), sub_left_inj] at h
  exact oparam_ne T hn hT hf hf' hff h

/-- The two leg velocities at a counted crossing are transversal. -/
theorem leg_cross_ne {r e f z w : Fin n} (her : RankParity.Indep e r)
    (hfr : RankParity.Indep f r) (hef : RankParity.Indep e f) :
    cross (((bz e z - oparam T hn e r : ℝ) : ℂ) * toC (wvel T hn e (oparam T hn e f)))
        (((bz f w - oparam T hn f r : ℝ) : ℂ) * toC (wvel T hn f (oparam T hn f e))) ≠ 0 := by
  rw [cross_real_mul_left, cross_real_mul_right, cross_toC, cross_wvel]
  have hE : ((eps T hn e : ℝ) * (eps T hn f : ℝ)) ≠ 0 := by
    rcases eps_mul_unit T hn e f with u | u <;> rw [u] <;> norm_num
  exact mul_ne_zero (bz_sub_ne T hn her) (mul_ne_zero (bz_sub_ne T hn hfr)
    (mul_ne_zero hE (pcross_arc_ne T hn hef)))

/-! ### The path through a vertex -/

/-- The path through `x` along the leg of `a₁` (towards `x`), then the leg of `a₂` (away from
`x`), cut along `r`. -/
noncomputable def pth (r a₁ a₂ x : Fin n) : ℝ → ℂ :=
  join (leg T hn r a₁ (bz a₁ x)) (subarc (leg T hn r a₂ (bz a₂ x)) 1 0)

/-- The parameter on `pth` of the crossing with `g` on the first leg. -/
noncomputable def pL (r a x g : Fin n) : ℝ := lpar T hn r a x g / 2

/-- The parameter on `pth` of the crossing with `g` on the second leg. -/
noncomputable def pR (r a x g : Fin n) : ℝ := 1 - lpar T hn r a x g / 2

theorem pth_cases (r a₁ a₂ x : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t ≤ 1 / 2 ∧ 2 * t ∈ Icc (0 : ℝ) 1 ∧
        pth T hn r a₁ a₂ x t = leg T hn r a₁ (bz a₁ x) (2 * t)) ∨
      (1 / 2 < t ∧ 2 - 2 * t ∈ Icc (0 : ℝ) 1 ∧
        pth T hn r a₁ a₂ x t = leg T hn r a₂ (bz a₂ x) (2 - 2 * t)) := by
  rcases join_cases (f := leg T hn r a₁ (bz a₁ x)) (g := subarc (leg T hn r a₂ (bz a₂ x)) 1 0) ht
    with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · refine Or.inr ⟨h1, ⟨by linarith [h2.2], by linarith [h2.1]⟩, ?_⟩
    rw [pth, h3, subarc]
    congr 1
    ring

theorem pth_zero {r a₁ : Fin n} (h : RankParity.Indep a₁ r) (a₂ x : Fin n) :
    pth T hn r a₁ a₂ x 0 = cwalk T hn r (oparam T hn r a₁) := by
  rw [pth, join_zero, leg_zero T hn h]

theorem pth_one {r a₂ : Fin n} (h : RankParity.Indep a₂ r) (a₁ x : Fin n) :
    pth T hn r a₁ a₂ x 1 = cwalk T hn r (oparam T hn r a₂) := by
  rw [pth, join_one, subarc_one, leg_zero T hn h]

theorem leg_one_eq {r a₁ a₂ x : Fin n} (h₁ : RankParity.Incident a₁ x)
    (h₂ : RankParity.Incident a₂ x) :
    leg T hn r a₁ (bz a₁ x) 1 = subarc (leg T hn r a₂ (bz a₂ x)) 1 0 0 := by
  rw [subarc_zero, leg_one, leg_one, cwalk_bz T hn h₁, cwalk_bz T hn h₂]

theorem continuousOn_pth {r a₁ a₂ x : Fin n} (h₁ : RankParity.Incident a₁ x)
    (h₂ : RankParity.Incident a₂ x) : ContinuousOn (pth T hn r a₁ a₂ x) (Icc 0 1) :=
  continuousOn_join (continuousOn_leg T hn r a₁ _)
    (continuousOn_subarc (continuousOn_leg T hn r a₂ _) ⟨zero_le_one, le_rfl⟩
      ⟨le_rfl, zero_le_one⟩) (leg_one_eq T hn h₁ h₂)

theorem hasDerivAt_pth_left {r a₁ a₂ x : Fin n} {t p : ℝ} (ht : t < 1 / 2)
    (hp : oparam T hn a₁ r + 2 * t * (bz a₁ x - oparam T hn a₁ r) = p) :
    HasDerivAt (pth T hn r a₁ a₂ x)
      (2 * (((bz a₁ x - oparam T hn a₁ r : ℝ) : ℂ) * toC (wvel T hn a₁ p))) t :=
  hasDerivAt_join_left ht (hasDerivAt_leg T hn hp)

theorem hasDerivAt_pth_right {r a₁ a₂ x : Fin n} {t p : ℝ} (ht : 1 / 2 < t)
    (hp : oparam T hn a₂ r + (2 - 2 * t) * (bz a₂ x - oparam T hn a₂ r) = p) :
    HasDerivAt (pth T hn r a₁ a₂ x)
      (2 * ((((0 : ℝ) - 1 : ℝ) : ℂ) *
        (((bz a₂ x - oparam T hn a₂ r : ℝ) : ℂ) * toC (wvel T hn a₂ p)))) t := by
  have hp' : oparam T hn a₂ r + (1 + (2 * t - 1) * (0 - 1)) * (bz a₂ x - oparam T hn a₂ r) = p := by
    rw [← hp]
    ring
  exact hasDerivAt_join_right ht (hasDerivAt_subarc (hasDerivAt_leg T hn hp'))

/-! ### End positions of paths -/

theorem endPos_join_left {ρ ℓ g : ℝ → ℂ} {s p : ℝ} (h : EndPos ρ ℓ 0 1 s p) :
    EndPos ρ (join ℓ g) 0 1 s p := by
  rcases h with ⟨hs, w, ε, hd, hε, hpos, hp⟩ | h | h
  · refine Or.inl ⟨hs, 2 * w, ε, ?_, hε, ?_, hp⟩
    · have hd' : HasDerivAt ℓ w (2 * 0) := by rwa [mul_zero]
      exact hasDerivAt_join_left (by norm_num) hd'
    · rw [cross_two_right]
      nlinarith
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem endPos_join_right {ρ m g : ℝ → ℂ} {s p : ℝ} (h : EndPos ρ m 1 (-1) s p) :
    EndPos ρ (join g m) 1 (-1) s p := by
  rcases h with ⟨hs, w, ε, hd, hε, hpos, hp⟩ | h | h
  · refine Or.inl ⟨hs, 2 * w, ε, ?_, hε, ?_, hp⟩
    · have hd' : HasDerivAt m w (2 * 1 - 1) := by norm_num; exact hd
      exact hasDerivAt_join_right (by norm_num) hd'
    · rw [cross_two_right]
      nlinarith
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem endPos_rev {ρ ℓ : ℝ → ℂ} {s p : ℝ} (h : EndPos ρ ℓ 0 1 s p) :
    EndPos ρ (subarc ℓ 1 0) 1 (-1) s p := by
  rcases h with ⟨hs, w, ε, hd, hε, hpos, hp⟩ | h | h
  · refine Or.inl ⟨hs, (((0 : ℝ) - 1 : ℝ) : ℂ) * w, ε, ?_, hε, ?_, hp⟩
    · have e : (1 : ℝ) + 1 * (0 - 1) = 0 := by norm_num
      have hd' : HasDerivAt ℓ w (1 + 1 * (0 - 1)) := by rw [e]; exact hd
      exact hasDerivAt_subarc hd'
    · rw [cross_real_mul_right]
      nlinarith
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ### Points and velocities at a counted crossing -/

theorem pth_at_L {r a₁ a₂ x g : Fin n} (her : RankParity.Indep a₁ r)
    (hm : lpar T hn r a₁ x g ∈ Ioo (0 : ℝ) 1) :
    pL T hn r a₁ x g ∈ Ioo (0 : ℝ) (1 / 2) ∧
      pth T hn r a₁ a₂ x (pL T hn r a₁ x g) = cwalk T hn a₁ (oparam T hn a₁ g) ∧
      HasDerivAt (pth T hn r a₁ a₂ x)
        (((2 : ℝ) : ℂ) * (((bz a₁ x - oparam T hn a₁ r : ℝ) : ℂ) *
          toC (wvel T hn a₁ (oparam T hn a₁ g)))) (pL T hn r a₁ x g) := by
  have h2 : 2 * pL T hn r a₁ x g = lpar T hn r a₁ x g := by unfold pL; ring
  have hlt : pL T hn r a₁ x g < 1 / 2 := by unfold pL; linarith [hm.2]
  refine ⟨⟨by unfold pL; linarith [hm.1], hlt⟩, ?_, ?_⟩
  · rw [pth, join_of_le hlt.le, h2, leg_lpar T hn her]
  · have hp : oparam T hn a₁ r + 2 * pL T hn r a₁ x g * (bz a₁ x - oparam T hn a₁ r) =
        oparam T hn a₁ g := by
      rw [h2]
      exact lpar_spec T hn her x g
    have h := hasDerivAt_pth_left T hn (a₂ := a₂) hlt hp
    have e2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [e2]
    exact h

theorem pth_at_R {r a₁ a₂ x g : Fin n} (her : RankParity.Indep a₂ r)
    (hm : lpar T hn r a₂ x g ∈ Ioo (0 : ℝ) 1) :
    pR T hn r a₂ x g ∈ Ioo (1 / 2 : ℝ) 1 ∧
      pth T hn r a₁ a₂ x (pR T hn r a₂ x g) = cwalk T hn a₂ (oparam T hn a₂ g) ∧
      HasDerivAt (pth T hn r a₁ a₂ x)
        (((-2 : ℝ) : ℂ) * (((bz a₂ x - oparam T hn a₂ r : ℝ) : ℂ) *
          toC (wvel T hn a₂ (oparam T hn a₂ g)))) (pR T hn r a₂ x g) := by
  have h2 : 2 - 2 * pR T hn r a₂ x g = lpar T hn r a₂ x g := by unfold pR; ring
  have hgt : 1 / 2 < pR T hn r a₂ x g := by unfold pR; linarith [hm.2]
  refine ⟨⟨hgt, by unfold pR; linarith [hm.1]⟩, ?_, ?_⟩
  · rw [pth, join_of_gt hgt, subarc]
    have e : (1 : ℝ) + (2 * pR T hn r a₂ x g - 1) * (0 - 1) = lpar T hn r a₂ x g := by
      rw [← h2]
      ring
    rw [e, leg_lpar T hn her]
  · have hp : oparam T hn a₂ r + (2 - 2 * pR T hn r a₂ x g) * (bz a₂ x - oparam T hn a₂ r) =
        oparam T hn a₂ g := by
      rw [h2]
      exact lpar_spec T hn her x g
    have h := hasDerivAt_pth_right T hn (a₁ := a₁) hgt hp
    have e2 : ((-2 : ℝ) : ℂ) * (((bz a₂ x - oparam T hn a₂ r : ℝ) : ℂ) *
          toC (wvel T hn a₂ (oparam T hn a₂ g))) =
        2 * ((((0 : ℝ) - 1 : ℝ) : ℂ) * (((bz a₂ x - oparam T hn a₂ r : ℝ) : ℂ) *
          toC (wvel T hn a₂ (oparam T hn a₂ g)))) := by
      push_cast
      ring
    rw [e2]
    exact h

theorem hat_at {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ p a : ℝ} {X : ℂ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (join ℓ₁ ℓ₂) ((a : ℂ) * X) p) :
    p / 2 ∈ Ioo (0 : ℝ) 1 ∧ hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ (p / 2) = join ℓ₁ ℓ₂ p ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (((2 * a : ℝ) : ℂ) * X) (p / 2) := by
  have h2 : 2 * (p / 2) = p := by ring
  have hlt : p / 2 < 1 / 2 := by linarith [hp.2]
  refine ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, ?_, ?_⟩
  · rw [hatCurve, join_of_le hlt.le, h2]
  · rw [← h2] at hd
    have e : ((2 * a : ℝ) : ℂ) * X = 2 * ((a : ℂ) * X) := by push_cast; ring
    rw [e]
    exact hasDerivAt_join_left hlt hd

/-- **One counted crossing.** If `Â` passes at `t_A` and `σ` at `s_B` through the crossing of `e`
and `f`, with the leg velocities scaled by `a`, `b ≠ 0`, then `σ` meets `Â` there transversally
with the sign `sgn(a b) ε_in(e, z) ε_in(f, w) sgn(e, f)`. -/
theorem pair_gen (hT : NoTriple T) {r e f z w : Fin n} (her : RankParity.Indep e r)
    (hfr : RankParity.Indep f r) (hef : RankParity.Indep e f) (hz : RankParity.Incident e z)
    (hw : RankParity.Incident f w) {Â σ : ℝ → ℂ} {tA sB a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : Â tA = cwalk T hn e (oparam T hn e f))
    (hdA : HasDerivAt Â ((a : ℂ) * (((bz e z - oparam T hn e r : ℝ) : ℂ) *
      toC (wvel T hn e (oparam T hn e f)))) tA)
    (hB : σ sB = cwalk T hn f (oparam T hn f e))
    (hdB : HasDerivAt σ ((b : ℂ) * (((bz f w - oparam T hn f r : ℝ) : ℂ) *
      toC (wvel T hn f (oparam T hn f e)))) sB) :
    σ sB = Â tA ∧ HasDerivAt Â (deriv Â tA) tA ∧ HasDerivAt σ (deriv σ sB) sB ∧
      cross (deriv Â tA) (deriv σ sB) ≠ 0 ∧
      sgnR (cross (deriv Â tA) (deriv σ sB)) =
        sgnR (a * b) * (RankParity.epsIn e z * RankParity.epsIn f w *
          (cyclePattern T hn hT).sgn e f) := by
  have hX := leg_cross_ne T hn her hfr hef (z := z) (w := w)
  have key : ∀ X Y : ℂ, cross ((a : ℂ) * X) ((b : ℂ) * Y) = a * b * cross X Y := fun X Y => by
    rw [cross_real_mul_left, cross_real_mul_right]
    ring
  rw [hdA.deriv, hdB.deriv, key]
  refine ⟨hB.trans ((congrArg toC (walk_oparam_eq T hn hef)).symm.trans hA.symm), hdA, hdB,
    mul_ne_zero (mul_ne_zero ha hb) hX, ?_⟩
  rw [sgnR_mul (mul_ne_zero ha hb) hX, leg_cross_sign T hn hT her hfr hef hz hw]

/-! ### J4d: the finite set of crossings and the sum -/

theorem mem_ite_singleton {c : Prop} [Decidable c] {a x : ℝ} :
    a ∈ (if c then ({x} : Finset ℝ) else ∅) ↔ c ∧ a = x := by
  split_ifs with h <;> simp [h]

theorem sum_ite_singleton {c : Prop} [Decidable c] (x : ℝ) (g : ℝ → ℤ) :
    ∑ s ∈ (if c then ({x} : Finset ℝ) else ∅), g s = if c then g x else 0 := by
  split_ifs <;> simp

theorem disjoint_ite {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂] {x₁ x₂ : ℝ}
    (h : c₁ → c₂ → x₁ ≠ x₂) :
    Disjoint (if c₁ then ({x₁} : Finset ℝ) else ∅) (if c₂ then {x₂} else ∅) := by
  split_ifs with h1 h2
  · exact Finset.disjoint_singleton.2 (h h1 h2)
  all_goals simp

section Pack

variable (hT : NoTriple T)

theorem cnd_mem {r z w e f : Fin n} (her : RankParity.Indep e r) (hfr : RankParity.Indep f r)
    (hz : RankParity.Incident e z) (hw : RankParity.Incident f w)
    (c : Cnd (cyclePattern T hn hT) r z w e f) :
    lpar T hn r e z f ∈ Ioo (0 : ℝ) 1 ∧ lpar T hn r f w e ∈ Ioo (0 : ℝ) 1 :=
  ⟨lpar_mem T hn hT her c.1 hfr hz c.2.1, lpar_mem T hn hT hfr (indep_swap c.1) her hw c.2.2⟩

/-- **Meeting of the two paths**: every common point of `pth r f₁ f₂ w` and `pth r e₁ e₂ z` is one of
 the four crossings counted by `term`. -/
theorem pth_meet {r z w e₁ e₂ f₁ f₂ : Fin n} (H : SideCase r z w e₁ e₂ f₁ f₂) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : pth T hn r f₁ f₂ w s = pth T hn r e₁ e₂ z t) :
    (Cnd (cyclePattern T hn hT) r z w e₁ f₁ ∧ s = pL T hn r f₁ w e₁ ∧ t = pL T hn r e₁ z f₁) ∨
    (Cnd (cyclePattern T hn hT) r z w e₂ f₁ ∧ s = pL T hn r f₁ w e₂ ∧ t = pR T hn r e₂ z f₁) ∨
    (Cnd (cyclePattern T hn hT) r z w e₁ f₂ ∧ s = pR T hn r f₂ w e₁ ∧ t = pL T hn r e₁ z f₂) ∨
    (Cnd (cyclePattern T hn hT) r z w e₂ f₂ ∧ s = pR T hn r f₂ w e₂ ∧ t = pR T hn r e₂ z f₂) := by
  have nz : ∀ k, RankParity.Incident k w → ¬ RankParity.Incident k z :=
    fun k hw hz => H.hzw k hz hw
  rcases pth_cases T hn r f₁ f₂ w hs with ⟨-, hs2, hsv⟩ | ⟨-, hs2, hsv⟩ <;>
    rcases pth_cases T hn r e₁ e₂ z ht with ⟨-, ht2, htv⟩ | ⟨-, ht2, htv⟩ <;>
    rw [hsv, htv] at h
  · obtain ⟨c, hu, hu'⟩ :=
      legs_pair T hn hT H.he₁ H.hf₁ H.hz₁ H.hw₁ (nz f₁ H.hw₁) ht2 hs2 h.symm
    exact Or.inl ⟨c, by unfold pL; linarith, by unfold pL; linarith⟩
  · obtain ⟨c, hu, hu'⟩ :=
      legs_pair T hn hT H.he₂ H.hf₁ H.hz₂ H.hw₁ (nz f₁ H.hw₁) ht2 hs2 h.symm
    exact Or.inr (Or.inl ⟨c, by unfold pL; linarith, by unfold pR; linarith⟩)
  · obtain ⟨c, hu, hu'⟩ :=
      legs_pair T hn hT H.he₁ H.hf₂ H.hz₁ H.hw₂ (nz f₂ H.hw₂) ht2 hs2 h.symm
    exact Or.inr (Or.inr (Or.inl ⟨c, by unfold pR; linarith, by unfold pL; linarith⟩))
  · obtain ⟨c, hu, hu'⟩ :=
      legs_pair T hn hT H.he₂ H.hf₂ H.hz₂ H.hw₂ (nz f₂ H.hw₂) ht2 hs2 h.symm
    exact Or.inr (Or.inr (Or.inr ⟨c, by unfold pR; linarith, by unfold pR; linarith⟩))

/-- The crossing of `e` with `f` on the first leg of `B`, as a set of parameters of `σ`. -/
noncomputable def setL (r z w e f : Fin n) : Finset ℝ :=
  if Cnd (cyclePattern T hn hT) r z w e f then {pL T hn r f w e} else ∅

/-- The crossing of `e` with `f` on the second leg of `B`, as a set of parameters of `σ`. -/
noncomputable def setR (r z w e f : Fin n) : Finset ℝ :=
  if Cnd (cyclePattern T hn hT) r z w e f then {pR T hn r f w e} else ∅

/-- The finite set `S` of parameters of `σ = pth r f₁ f₂ w` at which it meets `Â`. -/
noncomputable def crossSet (r z w e₁ e₂ f₁ f₂ : Fin n) : Finset ℝ :=
  (setL T hn hT r z w e₁ f₁ ∪ setL T hn hT r z w e₂ f₁) ∪
    (setR T hn hT r z w e₁ f₂ ∪ setR T hn hT r z w e₂ f₂)

open scoped Classical in
/-- The parameter `τ s` of `Â` met by `σ` at `s`. -/
noncomputable def crossPar (r z w e₁ e₂ f₁ f₂ : Fin n) (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then
    (if Cnd (cyclePattern T hn hT) r z w e₁ f₁ ∧ s = pL T hn r f₁ w e₁
      then pL T hn r e₁ z f₁ / 2 else pR T hn r e₂ z f₁ / 2)
  else
    (if Cnd (cyclePattern T hn hT) r z w e₁ f₂ ∧ s = pR T hn r f₂ w e₁
      then pL T hn r e₁ z f₂ / 2 else pR T hn r e₂ z f₂ / 2)

variable {r z w e₁ e₂ f₁ f₂ : Fin n}

theorem crossPar_11 (H : SideCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₁ f₁) :
    crossPar T hn hT r z w e₁ e₂ f₁ f₂ (pL T hn r f₁ w e₁) = pL T hn r e₁ z f₁ / 2 := by
  have hm := cnd_mem T hn hT H.he₁ H.hf₁ H.hz₁ H.hw₁ c
  unfold crossPar
  rw [if_pos (by unfold pL; linarith [hm.2.2]), if_pos ⟨c, rfl⟩]

theorem crossPar_21 (H : SideCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₂ f₁) :
    crossPar T hn hT r z w e₁ e₂ f₁ f₂ (pL T hn r f₁ w e₂) = pR T hn r e₂ z f₁ / 2 := by
  have hm := cnd_mem T hn hT H.he₂ H.hf₁ H.hz₂ H.hw₁ c
  unfold crossPar
  rw [if_pos (by unfold pL; linarith [hm.2.2]), if_neg]
  rintro ⟨c', he⟩
  unfold pL at he
  exact lpar_ne T hn hT H.hf₁ (indep_swap c.1) (indep_swap c'.1) (Ne.symm H.he) (by linarith)

theorem crossPar_12 (H : SideCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₁ f₂) :
    crossPar T hn hT r z w e₁ e₂ f₁ f₂ (pR T hn r f₂ w e₁) = pL T hn r e₁ z f₂ / 2 := by
  have hm := cnd_mem T hn hT H.he₁ H.hf₂ H.hz₁ H.hw₂ c
  unfold crossPar
  rw [if_neg (not_le.2 (by unfold pR; linarith [hm.2.2])), if_pos ⟨c, rfl⟩]

theorem crossPar_22 (H : SideCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₂ f₂) :
    crossPar T hn hT r z w e₁ e₂ f₁ f₂ (pR T hn r f₂ w e₂) = pR T hn r e₂ z f₂ / 2 := by
  have hm := cnd_mem T hn hT H.he₂ H.hf₂ H.hz₂ H.hw₂ c
  unfold crossPar
  rw [if_neg (not_le.2 (by unfold pR; linarith [hm.2.2])), if_neg]
  rintro ⟨c', he⟩
  unfold pR at he
  exact lpar_ne T hn hT H.hf₂ (indep_swap c.1) (indep_swap c'.1) (Ne.symm H.he) (by linarith)

end Pack

section Pack2

variable (hT : NoTriple T)

/-- The closed curve `Â` of (K2): the path through `z` closed along the cut arc `ρ = cwalk r`. -/
noncomputable def hatA (r z e₁ e₂ : Fin n) : ℝ → ℂ :=
  hatCurve (leg T hn r e₁ (bz e₁ z)) (subarc (leg T hn r e₂ (bz e₂ z)) 1 0) (cwalk T hn r)
    (oparam T hn r e₁) (oparam T hn r e₂)

variable {r z w e₁ e₂ f₁ f₂ : Fin n}

theorem pair_11 (H : SideCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₁ f₁) :
    pL T hn r e₁ z f₁ / 2 ∈ Ioo (0 : ℝ) 1 ∧ pL T hn r f₁ w e₁ ∈ Ioo (0 : ℝ) 1 ∧
      pth T hn r f₁ f₂ w (pL T hn r f₁ w e₁) = hatA T hn r z e₁ e₂ (pL T hn r e₁ z f₁ / 2) ∧
      HasDerivAt (hatA T hn r z e₁ e₂) (deriv (hatA T hn r z e₁ e₂) (pL T hn r e₁ z f₁ / 2))
        (pL T hn r e₁ z f₁ / 2) ∧
      HasDerivAt (pth T hn r f₁ f₂ w) (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₁))
        (pL T hn r f₁ w e₁) ∧
      cross (deriv (hatA T hn r z e₁ e₂) (pL T hn r e₁ z f₁ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₁)) ≠ 0 ∧
      sgnR (cross (deriv (hatA T hn r z e₁ e₂) (pL T hn r e₁ z f₁ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₁))) =
        RankParity.epsIn e₁ z * RankParity.epsIn f₁ w * (cyclePattern T hn hT).sgn e₁ f₁ := by
  have hm := cnd_mem T hn hT H.he₁ H.hf₁ H.hz₁ H.hw₁ c
  obtain ⟨hAI, hAv, hAd⟩ := pth_at_L T hn (a₂ := e₂) H.he₁ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := pth_at_L T hn (a₂ := f₂) H.hf₁ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := leg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (leg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := oparam T hn r e₁)
    (s₂ := oparam T hn r e₂) ⟨hAI.1, by linarith [hAI.2]⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := pair_gen T hn hT H.he₁ H.hf₁ c.1 H.hz₁ H.hw₁
    (by norm_num : (2 * 2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * 2 : ℝ) * 2) = 1 := by norm_num [sgnR]
  refine ⟨hI, ⟨hBI.1, by linarith [hBI.2]⟩, h1, h2, h3, h4, ?_⟩
  unfold hatA
  rw [h5, hs, one_mul]

theorem pair_21 (H : SideCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₂ f₁) :
    pR T hn r e₂ z f₁ / 2 ∈ Ioo (0 : ℝ) 1 ∧ pL T hn r f₁ w e₂ ∈ Ioo (0 : ℝ) 1 ∧
      pth T hn r f₁ f₂ w (pL T hn r f₁ w e₂) = hatA T hn r z e₁ e₂ (pR T hn r e₂ z f₁ / 2) ∧
      HasDerivAt (hatA T hn r z e₁ e₂) (deriv (hatA T hn r z e₁ e₂) (pR T hn r e₂ z f₁ / 2))
        (pR T hn r e₂ z f₁ / 2) ∧
      HasDerivAt (pth T hn r f₁ f₂ w) (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₂))
        (pL T hn r f₁ w e₂) ∧
      cross (deriv (hatA T hn r z e₁ e₂) (pR T hn r e₂ z f₁ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₂)) ≠ 0 ∧
      sgnR (cross (deriv (hatA T hn r z e₁ e₂) (pR T hn r e₂ z f₁ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₂))) =
        RankParity.epsOut e₂ z * RankParity.epsIn f₁ w * (cyclePattern T hn hT).sgn e₂ f₁ := by
  have hm := cnd_mem T hn hT H.he₂ H.hf₁ H.hz₂ H.hw₁ c
  obtain ⟨hAI, hAv, hAd⟩ := pth_at_R T hn (a₁ := e₁) H.he₂ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := pth_at_L T hn (a₂ := f₂) H.hf₁ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := leg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (leg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := oparam T hn r e₁)
    (s₂ := oparam T hn r e₂) ⟨by linarith [hAI.1], hAI.2⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := pair_gen T hn hT H.he₂ H.hf₁ c.1 H.hz₂ H.hw₁
    (by norm_num : (2 * -2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * -2 : ℝ) * 2) = -1 := by norm_num [sgnR]
  refine ⟨hI, ⟨hBI.1, by linarith [hBI.2]⟩, h1, h2, h3, h4, ?_⟩
  unfold hatA
  rw [h5, hs, epsOut_eq_neg hn H.hz₂]
  ring

theorem pair_12 (H : SideCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₁ f₂) :
    pL T hn r e₁ z f₂ / 2 ∈ Ioo (0 : ℝ) 1 ∧ pR T hn r f₂ w e₁ ∈ Ioo (0 : ℝ) 1 ∧
      pth T hn r f₁ f₂ w (pR T hn r f₂ w e₁) = hatA T hn r z e₁ e₂ (pL T hn r e₁ z f₂ / 2) ∧
      HasDerivAt (hatA T hn r z e₁ e₂) (deriv (hatA T hn r z e₁ e₂) (pL T hn r e₁ z f₂ / 2))
        (pL T hn r e₁ z f₂ / 2) ∧
      HasDerivAt (pth T hn r f₁ f₂ w) (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₁))
        (pR T hn r f₂ w e₁) ∧
      cross (deriv (hatA T hn r z e₁ e₂) (pL T hn r e₁ z f₂ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₁)) ≠ 0 ∧
      sgnR (cross (deriv (hatA T hn r z e₁ e₂) (pL T hn r e₁ z f₂ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₁))) =
        RankParity.epsIn e₁ z * RankParity.epsOut f₂ w * (cyclePattern T hn hT).sgn e₁ f₂ := by
  have hm := cnd_mem T hn hT H.he₁ H.hf₂ H.hz₁ H.hw₂ c
  obtain ⟨hAI, hAv, hAd⟩ := pth_at_L T hn (a₂ := e₂) H.he₁ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := pth_at_R T hn (a₁ := f₁) H.hf₂ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := leg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (leg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := oparam T hn r e₁)
    (s₂ := oparam T hn r e₂) ⟨hAI.1, by linarith [hAI.2]⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := pair_gen T hn hT H.he₁ H.hf₂ c.1 H.hz₁ H.hw₂
    (by norm_num : (2 * 2 : ℝ) ≠ 0) (by norm_num : (-2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * 2 : ℝ) * -2) = -1 := by norm_num [sgnR]
  refine ⟨hI, ⟨by linarith [hBI.1], hBI.2⟩, h1, h2, h3, h4, ?_⟩
  unfold hatA
  rw [h5, hs, epsOut_eq_neg hn H.hw₂]
  ring

theorem pair_22 (H : SideCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₂ f₂) :
    pR T hn r e₂ z f₂ / 2 ∈ Ioo (0 : ℝ) 1 ∧ pR T hn r f₂ w e₂ ∈ Ioo (0 : ℝ) 1 ∧
      pth T hn r f₁ f₂ w (pR T hn r f₂ w e₂) = hatA T hn r z e₁ e₂ (pR T hn r e₂ z f₂ / 2) ∧
      HasDerivAt (hatA T hn r z e₁ e₂) (deriv (hatA T hn r z e₁ e₂) (pR T hn r e₂ z f₂ / 2))
        (pR T hn r e₂ z f₂ / 2) ∧
      HasDerivAt (pth T hn r f₁ f₂ w) (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₂))
        (pR T hn r f₂ w e₂) ∧
      cross (deriv (hatA T hn r z e₁ e₂) (pR T hn r e₂ z f₂ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₂)) ≠ 0 ∧
      sgnR (cross (deriv (hatA T hn r z e₁ e₂) (pR T hn r e₂ z f₂ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₂))) =
        RankParity.epsOut e₂ z * RankParity.epsOut f₂ w * (cyclePattern T hn hT).sgn e₂ f₂ := by
  have hm := cnd_mem T hn hT H.he₂ H.hf₂ H.hz₂ H.hw₂ c
  obtain ⟨hAI, hAv, hAd⟩ := pth_at_R T hn (a₁ := e₁) H.he₂ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := pth_at_R T hn (a₁ := f₁) H.hf₂ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := leg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (leg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := oparam T hn r e₁)
    (s₂ := oparam T hn r e₂) ⟨by linarith [hAI.1], hAI.2⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := pair_gen T hn hT H.he₂ H.hf₂ c.1 H.hz₂ H.hw₂
    (by norm_num : (2 * -2 : ℝ) ≠ 0) (by norm_num : (-2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * -2 : ℝ) * -2) = 1 := by norm_num [sgnR]
  refine ⟨hI, ⟨by linarith [hBI.1], hBI.2⟩, h1, h2, h3, h4, ?_⟩
  unfold hatA
  rw [h5, hs, epsOut_eq_neg hn H.hz₂, epsOut_eq_neg hn H.hw₂]
  ring

end Pack2

section Pack3

variable (hT : NoTriple T) {r z w e₁ e₂ f₁ f₂ : Fin n}

theorem crossSet_data (H : SideCase r z w e₁ e₂ f₁ f₂) :
    ∀ s ∈ crossSet T hn hT r z w e₁ e₂ f₁ f₂, s ∈ Ioo (0 : ℝ) 1 ∧
      crossPar T hn hT r z w e₁ e₂ f₁ f₂ s ∈ Ioo (0 : ℝ) 1 ∧
      pth T hn r f₁ f₂ w s = hatA T hn r z e₁ e₂ (crossPar T hn hT r z w e₁ e₂ f₁ f₂ s) ∧
      HasDerivAt (hatA T hn r z e₁ e₂)
        (deriv (hatA T hn r z e₁ e₂) (crossPar T hn hT r z w e₁ e₂ f₁ f₂ s))
        (crossPar T hn hT r z w e₁ e₂ f₁ f₂ s) ∧
      HasDerivAt (pth T hn r f₁ f₂ w) (deriv (pth T hn r f₁ f₂ w) s) s ∧
      cross (deriv (hatA T hn r z e₁ e₂) (crossPar T hn hT r z w e₁ e₂ f₁ f₂ s))
        (deriv (pth T hn r f₁ f₂ w) s) ≠ 0 := by
  intro s hs
  simp only [crossSet, setL, setR, Finset.mem_union, mem_ite_singleton] at hs
  rcases hs with (⟨c, rfl⟩ | ⟨c, rfl⟩) | (⟨c, rfl⟩ | ⟨c, rfl⟩)
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := pair_11 T hn hT H c
    rw [crossPar_11 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := pair_21 T hn hT H c
    rw [crossPar_21 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := pair_12 T hn hT H c
    rw [crossPar_12 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := pair_22 T hn hT H c
    rw [crossPar_22 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩

/-- **`σ` meets `Â` only in `crossSet`, at `crossPar`** (contract `hmeet` of `k2_hat_sides`). -/
theorem pack_meet (H : SideCase r z w e₁ e₂ f₁ f₂) :
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      pth T hn r f₁ f₂ w s = hatA T hn r z e₁ e₂ t →
        s ∈ crossSet T hn hT r z w e₁ e₂ f₁ f₂ ∧ t = crossPar T hn hT r z w e₁ e₂ f₁ f₂ s := by
  intro s hs t ht h
  rcases join_cases (f := pth T hn r e₁ e₂ z)
      (g := subarc (cwalk T hn r) (oparam T hn r e₂) (oparam T hn r e₁)) ht with
    ⟨-, ht2, htv⟩ | ⟨-, ht2, htv⟩
  · have h' : pth T hn r f₁ f₂ w s = pth T hn r e₁ e₂ z (2 * t) := h.trans htv
    simp only [crossSet, setL, setR, Finset.mem_union, mem_ite_singleton]
    rcases pth_meet T hn hT H (Ioo_subset_Icc_self hs) ht2 h' with
      ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · refine ⟨Or.inl (Or.inl ⟨c, h1⟩), ?_⟩
      rw [h1, crossPar_11 T hn hT H c]
      linarith
    · refine ⟨Or.inl (Or.inr ⟨c, h1⟩), ?_⟩
      rw [h1, crossPar_21 T hn hT H c]
      linarith
    · refine ⟨Or.inr (Or.inl ⟨c, h1⟩), ?_⟩
      rw [h1, crossPar_12 T hn hT H c]
      linarith
    · refine ⟨Or.inr (Or.inr ⟨c, h1⟩), ?_⟩
      rw [h1, crossPar_22 T hn hT H c]
      linarith
  · exfalso
    have hx := subarc_param_mem
      (Ioo_subset_Icc_self (oparam_spec T hn (indep_swap H.he₂)).1)
      (Ioo_subset_Icc_self (oparam_spec T hn (indep_swap H.he₁)).1) ht2
    have h' : pth T hn r f₁ f₂ w s = subarc (cwalk T hn r) (oparam T hn r e₂) (oparam T hn r e₁)
        (2 * t - 1) := h.trans htv
    unfold subarc at h'
    rcases pth_cases T hn r f₁ f₂ w (Ioo_subset_Icc_self hs) with ⟨-, hs2, hsv⟩ | ⟨-, hs2, hsv⟩ <;>
      rw [hsv] at h'
    · have := leg_meet T hn H.hf₁ (bz_mem f₁ w) (sub_ne_zero.1 (bz_sub_ne T hn H.hf₁ (z := w)))
        _ hs2 _ hx h'
      linarith [hs.1]
    · have := leg_meet T hn H.hf₂ (bz_mem f₂ w) (sub_ne_zero.1 (bz_sub_ne T hn H.hf₂ (z := w)))
        _ hs2 _ hx h'
      linarith [hs.2]

/-- **The signed count over `crossSet` is the left-hand side of (1).** -/
theorem crossSet_sum (H : SideCase r z w e₁ e₂ f₁ f₂) :
    (∑ s ∈ crossSet T hn hT r z w e₁ e₂ f₁ f₂,
      if 0 < cross (deriv (hatA T hn r z e₁ e₂) (crossPar T hn hT r z w e₁ e₂ f₁ f₂ s))
        (deriv (pth T hn r f₁ f₂ w) s) then (1 : ℤ) else -1) =
      RankParity.term (cyclePattern T hn hT) r z w e₁ f₁ (RankParity.epsIn e₁ z)
          (RankParity.epsIn f₁ w)
        + RankParity.term (cyclePattern T hn hT) r z w e₁ f₂ (RankParity.epsIn e₁ z)
          (RankParity.epsOut f₂ w)
        + RankParity.term (cyclePattern T hn hT) r z w e₂ f₁ (RankParity.epsOut e₂ z)
          (RankParity.epsIn f₁ w)
        + RankParity.term (cyclePattern T hn hT) r z w e₂ f₂ (RankParity.epsOut e₂ z)
          (RankParity.epsOut f₂ w) := by
  have d1 : Disjoint (setL T hn hT r z w e₁ f₁) (setL T hn hT r z w e₂ f₁) :=
    disjoint_ite fun c c' h => lpar_ne T hn hT H.hf₁ (z := w) (indep_swap c.1) (indep_swap c'.1)
      H.he (by unfold pL at h; linarith)
  have d2 : Disjoint (setR T hn hT r z w e₁ f₂) (setR T hn hT r z w e₂ f₂) :=
    disjoint_ite fun c c' h => lpar_ne T hn hT H.hf₂ (z := w) (indep_swap c.1) (indep_swap c'.1)
      H.he (by unfold pR at h; linarith)
  have d3 : Disjoint (setL T hn hT r z w e₁ f₁ ∪ setL T hn hT r z w e₂ f₁)
      (setR T hn hT r z w e₁ f₂ ∪ setR T hn hT r z w e₂ f₂) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [setL, setR, Finset.mem_union, mem_ite_singleton] at ha hb
    have hlt : a < 1 / 2 := by
      rcases ha with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · unfold pL; linarith [(cnd_mem T hn hT H.he₁ H.hf₁ H.hz₁ H.hw₁ c).2.2]
      · unfold pL; linarith [(cnd_mem T hn hT H.he₂ H.hf₁ H.hz₂ H.hw₁ c).2.2]
    have hgt : 1 / 2 < a := by
      rcases hb with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · unfold pR; linarith [(cnd_mem T hn hT H.he₁ H.hf₂ H.hz₁ H.hw₂ c).2.2]
      · unfold pR; linarith [(cnd_mem T hn hT H.he₂ H.hf₂ H.hz₂ H.hw₂ c).2.2]
    linarith
  rw [crossSet, Finset.sum_union d3, Finset.sum_union d1, Finset.sum_union d2]
  simp only [setL, setR, sum_ite_singleton]
  have key : ∀ a b c d A B C D : ℤ, a = A → b = C → c = B → d = D →
      a + b + (c + d) = A + B + C + D := by
    intros
    subst_vars
    ring
  refine key _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · by_cases h1 : Cnd (cyclePattern T hn hT) r z w e₁ f₁
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_pos h1, if_pos h1', crossPar_11 T hn hT H h1]
      exact (pair_11 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']
  · by_cases h1 : Cnd (cyclePattern T hn hT) r z w e₂ f₁
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_pos h1, if_pos h1', crossPar_21 T hn hT H h1]
      exact (pair_21 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']
  · by_cases h1 : Cnd (cyclePattern T hn hT) r z w e₁ f₂
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_pos h1, if_pos h1', crossPar_12 T hn hT H h1]
      exact (pair_12 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']
  · by_cases h1 : Cnd (cyclePattern T hn hT) r z w e₂ f₂
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_pos h1, if_pos h1', crossPar_22 T hn hT H h1]
      exact (pair_22 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']

/-- **J4d: the packaging for `k2_hat_sides`** (side class, `SideCase`). For the path
`σ = pth r f₁ f₂ w` and the closed curve `Â = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂` of the path through `z`
(`ℓ₁` the leg of `e₁` towards `z`, `ℓ₂` the leg of `e₂` away from `z`, `ρ = cwalk r`), there are a
finite set `S` of interior parameters, a map `τ` and velocities `v`, `w'` with the contracts
`hmeet` and `hcross` of `k2_hat_sides`, and the signed count over `S` is the left-hand side of
equation (1) of (K2) in `cyclePattern`. -/
theorem pack_sides (H : SideCase r z w e₁ e₂ f₁ f₂) :
    ∃ (S : Finset ℝ) (τ : ℝ → ℝ) (v w' : ℝ → ℂ), (∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        pth T hn r f₁ f₂ w s = hatCurve (leg T hn r e₁ (bz e₁ z))
          (subarc (leg T hn r e₂ (bz e₂ z)) 1 0) (cwalk T hn r) (oparam T hn r e₁)
          (oparam T hn r e₂) t → s ∈ S ∧ t = τ s) ∧
      (∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧
        pth T hn r f₁ f₂ w s = hatCurve (leg T hn r e₁ (bz e₁ z))
          (subarc (leg T hn r e₂ (bz e₂ z)) 1 0) (cwalk T hn r) (oparam T hn r e₁)
          (oparam T hn r e₂) (τ s) ∧
        HasDerivAt (hatCurve (leg T hn r e₁ (bz e₁ z)) (subarc (leg T hn r e₂ (bz e₂ z)) 1 0)
          (cwalk T hn r) (oparam T hn r e₁) (oparam T hn r e₂)) (v s) (τ s) ∧
        HasDerivAt (pth T hn r f₁ f₂ w) (w' s) s ∧ cross (v s) (w' s) ≠ 0) ∧
      (∑ s ∈ S, if 0 < cross (v s) (w' s) then (1 : ℤ) else -1) =
        RankParity.term (cyclePattern T hn hT) r z w e₁ f₁ (RankParity.epsIn e₁ z)
            (RankParity.epsIn f₁ w)
          + RankParity.term (cyclePattern T hn hT) r z w e₁ f₂ (RankParity.epsIn e₁ z)
            (RankParity.epsOut f₂ w)
          + RankParity.term (cyclePattern T hn hT) r z w e₂ f₁ (RankParity.epsOut e₂ z)
            (RankParity.epsIn f₁ w)
          + RankParity.term (cyclePattern T hn hT) r z w e₂ f₂ (RankParity.epsOut e₂ z)
            (RankParity.epsOut f₂ w) :=
  ⟨crossSet T hn hT r z w e₁ e₂ f₁ f₂, crossPar T hn hT r z w e₁ e₂ f₁ f₂,
    fun s => deriv (hatA T hn r z e₁ e₂) (crossPar T hn hT r z w e₁ e₂ f₁ f₂ s),
    fun s => deriv (pth T hn r f₁ f₂ w) s,
    fun s hs => (crossSet_data T hn hT H s hs).1, pack_meet T hn hT H,
    fun s hs => (crossSet_data T hn hT H s hs).2, crossSet_sum T hn hT H⟩

end Pack3

end ConwayThrackle.Draw
