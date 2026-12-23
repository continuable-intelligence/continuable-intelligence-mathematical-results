import ConwayThrackle.DrawKTwoSwap

/-!
Filković (arXiv:2612.01414v1), condition (K2), equation (1), its left-hand side, for the drawing of
a thrackled cycle `Cₙ` without triple points, cut along the edge `r`, when the legs of both paths
may end at a corner of the cut: `A` runs along `gpth r e₁ e₂ z`, `B` along `gpth r f₁ f₂ w`
(`GGCase`; no edge joins `z` and `w`, and an edge of `A` and an edge of `B` never end at the same
corner). The statements follow `DrawCornerPack` with `gleg` and `glpar` on both sides.

* `bz_inj`, `leg_vertex`: a leg of any class passes through a vertex other than its own end only at
  its corner;
* `glegs_pair2`, `gleg_cross_ne2`, `gleg_cross_sign2`: J4c for two legs of any class;
* `ggpth_meet`, `ggpack`: every common point of `σ = gpth r f₁ f₂ w` and `Â` is one of the four
  crossings counted by `term`, and `Σ_{s ∈ S} sgn cross` is the left-hand side of (1).
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

/-- An instance `(r; z, w; e₁, e₂; f₁, f₂)` of (K2) with the legs of both paths of any class, no
edge joining `z` and `w`, and no corner shared by an edge of `A` and an edge of `B`. -/
structure GGCase {n : ℕ} (r z w e₁ e₂ f₁ f₂ : Fin n) : Prop where
  ha₁ : Adm r e₁ z
  ha₂ : Adm r e₂ z
  hb₁ : Adm r f₁ w
  hb₂ : Adm r f₂ w
  he : e₁ ≠ e₂
  hf : f₁ ≠ f₂
  hzw : ∀ k : Fin n, RankParity.Incident k z → ¬ RankParity.Incident k w
  hcc : ∀ e f : Fin n, RankParity.Incident e z → RankParity.Incident f w →
    RankParity.Indep e r ∨ RankParity.Indep f r ∨ corner r e ≠ corner r f

variable {n : ℕ} (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

theorem bz_inj {k a b : Fin n} (ha : RankParity.Incident k a) (hb : RankParity.Incident k b)
    (h : bz k a = bz k b) : a = b := by
  unfold bz at h
  split_ifs at h with h1 h2 h2
  · exact h1.trans h2.symm
  · norm_num at h
  · norm_num at h
  · exact (ha.resolve_left h1).trans (hb.resolve_left h2).symm

/-- A leg of `k` towards `x` meets the walk parameter of another vertex `v` of `k` only when `k`
ends at a corner and `v` is that corner. -/
theorem leg_vertex {r k x v : Fin n} (H : Adm r k x) (hv : RankParity.Incident k v) (hvx : v ≠ x)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : foot T hn r k + u * (bz k x - foot T hn r k) = bz k v) :
    ¬ RankParity.Indep k r ∧ corner r k = v := by
  have hbv : bz k v = 1 - bz k x := by
    unfold bz
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hvx
    · norm_num
    · norm_num
    · exact absurd ((hv.resolve_left h1).trans (H.hz.resolve_left h2).symm) hvx
  by_cases hk : RankParity.Indep k r
  · exfalso
    rw [foot_of_indep T hn hk] at h
    have hof := (oparam_spec T hn hk).1
    rw [hbv] at h
    unfold bz at h
    split_ifs at h
    · nlinarith [mul_nonneg hu.1 hof.1.le, hof.2, hu.2]
    · nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hof.2.le), hof.1, hu.2]
  · refine ⟨hk, ?_⟩
    have hc := corner_incident H.ne hk
    rw [foot_of_not T hn hk] at h
    have hcx := corner_ne H
    have hb : bz k (corner r k) = 1 - bz k x := by
      unfold bz
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hcx
      · norm_num
      · norm_num
      · exact absurd ((hc.resolve_left h1).trans (H.hz.resolve_left h2).symm) hcx
    exact bz_inj hc hv (hb.trans hbv.symm)

/-- **J4c for two legs of any class.** -/
theorem glegs_pair2 (hT : NoTriple T) {r e f z w : Fin n} (H : Adm r e z) (H' : Adm r f w)
    (hfz : ¬ RankParity.Incident f z) (hew : ¬ RankParity.Incident e w)
    (hcc : RankParity.Indep e r ∨ RankParity.Indep f r ∨ corner r e ≠ corner r f) {u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (hm : gleg T hn r e (bz e z) u = gleg T hn r f (bz f w) u') :
    Cnd (cyclePattern T hn hT) r z w e f ∧ u = glpar T hn r e z f ∧ u' = glpar T hn r f w e := by
  have hp := subarc_param_mem (foot_mem T hn r e) (bz_mem e z) hu
  have hp' := subarc_param_mem (foot_mem T hn r f) (bz_mem f w) hu'
  have hwk : walk T hn e (foot T hn r e + u * (bz e z - foot T hn r e)) =
      walk T hn f (foot T hn r f + u' * (bz f w - foot T hn r f)) := toC.injective hm
  by_cases hef : RankParity.Indep e f
  · have h1 := oparam_unique T hn hef hp (by rw [hwk]; exact walk_mem T hn f hp')
    have h2 := oparam_unique T hn (indep_swap hef) hp' (by rw [← hwk]; exact walk_mem T hn e hp)
    have m1 := (gonLeg_iff T hn hT H hef H'.ne).1 ⟨u, hu, h1⟩
    have m2 := (gonLeg_iff T hn hT H' (indep_swap hef) H.ne).1 ⟨u', hu', h2⟩
    refine ⟨⟨hef, m1, m2⟩, ?_, ?_⟩
    · unfold glpar
      rw [eq_div_iff (gbz_ne T hn H)]
      linarith
    · unfold glpar
      rw [eq_div_iff (gbz_ne T hn H')]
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
    have hvz : v ≠ z := fun h => hfz (h ▸ hvf)
    have hpf := walk_meet_adj T hn hne.symm ((mem_cedge hn).2 hvf) ((mem_cedge hn).2 hve) hp' hp
      hwk.symm
    rw [← walk_bz T hn hvf] at hpf
    have hpe := walk_meet_adj T hn hne ((mem_cedge hn).2 hve) ((mem_cedge hn).2 hvf) hp hp' hwk
    rw [← walk_bz T hn hve] at hpe
    obtain ⟨hf1, hf2⟩ := leg_vertex T hn H' hvf hvw hu' (walk_injOn T hn f hp' (bz_mem f v) hpf)
    obtain ⟨he1, he2⟩ := leg_vertex T hn H hve hvz hu (walk_injOn T hn e hp (bz_mem e v) hpe)
    rcases hcc with h | h | h
    · exact he1 h
    · exact hf1 h
    · exact h (he2.trans hf2.symm)

/-- The two leg velocities at a counted crossing are transversal (legs of any class). -/
theorem gleg_cross_ne2 {r e f z w : Fin n} (H : Adm r e z) (H' : Adm r f w)
    (hef : RankParity.Indep e f) :
    cross (((bz e z - foot T hn r e : ℝ) : ℂ) * toC (wvel T hn e (oparam T hn e f)))
        (((bz f w - foot T hn r f : ℝ) : ℂ) * toC (wvel T hn f (oparam T hn f e))) ≠ 0 := by
  rw [cross_real_mul_left, cross_real_mul_right, cross_toC, cross_wvel]
  have hE : ((eps T hn e : ℝ) * (eps T hn f : ℝ)) ≠ 0 := by
    rcases eps_mul_unit T hn e f with u | u <;> rw [u] <;> norm_num
  exact mul_ne_zero (gbz_ne T hn H) (mul_ne_zero (gbz_ne T hn H')
    (mul_ne_zero hE (pcross_arc_ne T hn hef)))

/-- **J4c (sign) for two legs of any class**: the crossing counts
`ε_in(e, z) ε_in(f, w) sgn(e, f)`. -/
theorem gleg_cross_sign2 (hT : NoTriple T) {r e f z w : Fin n} (H : Adm r e z) (H' : Adm r f w)
    (hef : RankParity.Indep e f) :
    sgnR (cross (((bz e z - foot T hn r e : ℝ) : ℂ) * toC (wvel T hn e (oparam T hn e f)))
        (((bz f w - foot T hn r f : ℝ) : ℂ) * toC (wvel T hn f (oparam T hn f e)))) =
      RankParity.epsIn e z * RankParity.epsIn f w * (cyclePattern T hn hT).sgn e f := by
  have hA := pcross_arc_ne T hn hef
  have hE : ((eps T hn e : ℝ) * (eps T hn f : ℝ)) ≠ 0 := by
    rcases eps_mul_unit T hn e f with u | u <;> rw [u] <;> norm_num
  rw [cross_real_mul_left, cross_real_mul_right, cross_toC, cross_wvel,
    sgnR_mul (gbz_ne T hn H) (mul_ne_zero (gbz_ne T hn H') (mul_ne_zero hE hA)),
    sgnR_mul (gbz_ne T hn H') (mul_ne_zero hE hA), sgnR_mul hE hA,
    sgnR_gbz T hn H, sgnR_gbz T hn H']
  have hs : sgnR ((eps T hn e : ℝ) * (eps T hn f : ℝ)) = eps T hn e * eps T hn f := by
    rcases eps_unit T hn e with u | u <;> rcases eps_unit T hn f with v | v <;>
      simp [sgnR, u, v]
  rw [hs]
  change _ = _ * (eps T hn e * eps T hn f * sgnOf T (cedge hn e) (cedge hn f))
  unfold sgnR sgnOf
  ring

/-- **One counted crossing, both legs of any class.** -/
theorem ggpair_gen (hT : NoTriple T) {r e f z w : Fin n} (H : Adm r e z) (H' : Adm r f w)
    (hef : RankParity.Indep e f)
    {Â σ : ℝ → ℂ} {tA sB a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : Â tA = cwalk T hn e (oparam T hn e f))
    (hdA : HasDerivAt Â ((a : ℂ) * (((bz e z - foot T hn r e : ℝ) : ℂ) *
      toC (wvel T hn e (oparam T hn e f)))) tA)
    (hB : σ sB = cwalk T hn f (oparam T hn f e))
    (hdB : HasDerivAt σ ((b : ℂ) * (((bz f w - foot T hn r f : ℝ) : ℂ) *
      toC (wvel T hn f (oparam T hn f e)))) sB) :
    σ sB = Â tA ∧ HasDerivAt Â (deriv Â tA) tA ∧ HasDerivAt σ (deriv σ sB) sB ∧
      cross (deriv Â tA) (deriv σ sB) ≠ 0 ∧
      sgnR (cross (deriv Â tA) (deriv σ sB)) =
        sgnR (a * b) * (RankParity.epsIn e z * RankParity.epsIn f w *
          (cyclePattern T hn hT).sgn e f) := by
  have hX := gleg_cross_ne2 T hn H H' hef
  have key : ∀ X Y : ℂ, cross ((a : ℂ) * X) ((b : ℂ) * Y) = a * b * cross X Y := fun X Y => by
    rw [cross_real_mul_left, cross_real_mul_right]
    ring
  rw [hdA.deriv, hdB.deriv, key]
  refine ⟨hB.trans ((congrArg toC (walk_oparam_eq T hn hef)).symm.trans hA.symm), hdA, hdB,
    mul_ne_zero (mul_ne_zero ha hb) hX, ?_⟩
  rw [sgnR_mul (mul_ne_zero ha hb) hX, gleg_cross_sign2 T hn hT H H' hef]

section GGPack

variable (hT : NoTriple T)

theorem ggcnd_mem {r z w e f : Fin n} (H : Adm r e z) (H' : Adm r f w)
    (c : Cnd (cyclePattern T hn hT) r z w e f) :
    glpar T hn r e z f ∈ Ioo (0 : ℝ) 1 ∧ glpar T hn r f w e ∈ Ioo (0 : ℝ) 1 :=
  ⟨glpar_mem' T hn hT H c.1 H'.ne c.2.1, glpar_mem' T hn hT H' (indep_swap c.1) H.ne c.2.2⟩

/-- The crossing of `e` with `f` on the first leg of `B`, as a set of parameters of `σ`. -/
noncomputable def ggsetL (r z w e f : Fin n) : Finset ℝ :=
  if Cnd (cyclePattern T hn hT) r z w e f then {gpL T hn r f w e} else ∅

/-- The crossing of `e` with `f` on the second leg of `B`, as a set of parameters of `σ`. -/
noncomputable def ggsetR (r z w e f : Fin n) : Finset ℝ :=
  if Cnd (cyclePattern T hn hT) r z w e f then {gpR T hn r f w e} else ∅

/-- The finite set `S` of parameters of `σ = gpth r f₁ f₂ w` at which it meets `Â`. -/
noncomputable def ggcrossSet (r z w e₁ e₂ f₁ f₂ : Fin n) : Finset ℝ :=
  (ggsetL T hn hT r z w e₁ f₁ ∪ ggsetL T hn hT r z w e₂ f₁) ∪
    (ggsetR T hn hT r z w e₁ f₂ ∪ ggsetR T hn hT r z w e₂ f₂)

/-- **Meeting of the two paths**. -/
theorem ggpth_meet {r z w e₁ e₂ f₁ f₂ : Fin n} (H : GGCase r z w e₁ e₂ f₁ f₂) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : gpth T hn r f₁ f₂ w s = gpth T hn r e₁ e₂ z t) :
    (Cnd (cyclePattern T hn hT) r z w e₁ f₁ ∧ s = gpL T hn r f₁ w e₁ ∧ t = gpL T hn r e₁ z f₁) ∨
    (Cnd (cyclePattern T hn hT) r z w e₂ f₁ ∧ s = gpL T hn r f₁ w e₂ ∧ t = gpR T hn r e₂ z f₁) ∨
    (Cnd (cyclePattern T hn hT) r z w e₁ f₂ ∧ s = gpR T hn r f₂ w e₁ ∧ t = gpL T hn r e₁ z f₂) ∨
    (Cnd (cyclePattern T hn hT) r z w e₂ f₂ ∧ s = gpR T hn r f₂ w e₂ ∧ t = gpR T hn r e₂ z f₂) := by
  have nz : ∀ k, RankParity.Incident k w → ¬ RankParity.Incident k z :=
    fun k hw hz => H.hzw k hz hw
  have nw₁ := H.hzw e₁ H.ha₁.hz
  have nw₂ := H.hzw e₂ H.ha₂.hz
  rcases gpth_cases T hn r f₁ f₂ w hs with ⟨-, hs2, hsv⟩ | ⟨-, hs2, hsv⟩ <;>
    rcases gpth_cases T hn r e₁ e₂ z ht with ⟨-, ht2, htv⟩ | ⟨-, ht2, htv⟩ <;>
    rw [hsv, htv] at h
  · obtain ⟨c, hu, hu'⟩ :=
      glegs_pair2 T hn hT H.ha₁ H.hb₁ (nz f₁ H.hb₁.hz) nw₁
        (H.hcc _ _ H.ha₁.hz H.hb₁.hz) ht2 hs2 h.symm
    exact Or.inl ⟨c, by unfold gpL; linarith, by unfold gpL; linarith⟩
  · obtain ⟨c, hu, hu'⟩ :=
      glegs_pair2 T hn hT H.ha₂ H.hb₁ (nz f₁ H.hb₁.hz) nw₂
        (H.hcc _ _ H.ha₂.hz H.hb₁.hz) ht2 hs2 h.symm
    exact Or.inr (Or.inl ⟨c, by unfold gpL; linarith, by unfold gpR; linarith⟩)
  · obtain ⟨c, hu, hu'⟩ :=
      glegs_pair2 T hn hT H.ha₁ H.hb₂ (nz f₂ H.hb₂.hz) nw₁
        (H.hcc _ _ H.ha₁.hz H.hb₂.hz) ht2 hs2 h.symm
    exact Or.inr (Or.inr (Or.inl ⟨c, by unfold gpR; linarith, by unfold gpL; linarith⟩))
  · obtain ⟨c, hu, hu'⟩ :=
      glegs_pair2 T hn hT H.ha₂ H.hb₂ (nz f₂ H.hb₂.hz) nw₂
        (H.hcc _ _ H.ha₂.hz H.hb₂.hz) ht2 hs2 h.symm
    exact Or.inr (Or.inr (Or.inr ⟨c, by unfold gpR; linarith, by unfold gpR; linarith⟩))

open scoped Classical in
/-- The parameter `τ s` of `Â` met by `σ` at `s`, legs of `A` of any class. -/
noncomputable def ggcrossPar (r z w e₁ e₂ f₁ f₂ : Fin n) (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then
    (if Cnd (cyclePattern T hn hT) r z w e₁ f₁ ∧ s = gpL T hn r f₁ w e₁
      then gpL T hn r e₁ z f₁ / 2 else gpR T hn r e₂ z f₁ / 2)
  else
    (if Cnd (cyclePattern T hn hT) r z w e₁ f₂ ∧ s = gpR T hn r f₂ w e₁
      then gpL T hn r e₁ z f₂ / 2 else gpR T hn r e₂ z f₂ / 2)

variable {r z w e₁ e₂ f₁ f₂ : Fin n}

theorem ggcrossPar_11 (H : GGCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₁ f₁) :
    ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ (gpL T hn r f₁ w e₁) = gpL T hn r e₁ z f₁ / 2 := by
  have hm := ggcnd_mem T hn hT H.ha₁ H.hb₁ c
  unfold ggcrossPar
  rw [if_pos (by unfold gpL; linarith [hm.2.2]), if_pos ⟨c, rfl⟩]

theorem ggcrossPar_21 (H : GGCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₂ f₁) :
    ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ (gpL T hn r f₁ w e₂) = gpR T hn r e₂ z f₁ / 2 := by
  have hm := ggcnd_mem T hn hT H.ha₂ H.hb₁ c
  unfold ggcrossPar
  rw [if_pos (by unfold gpL; linarith [hm.2.2]), if_neg]
  rintro ⟨c', he⟩
  unfold gpL at he
  exact glpar_ne T hn hT H.hb₁ (indep_swap c.1) (indep_swap c'.1) (Ne.symm H.he) (by linarith)

theorem ggcrossPar_12 (H : GGCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₁ f₂) :
    ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ (gpR T hn r f₂ w e₁) = gpL T hn r e₁ z f₂ / 2 := by
  have hm := ggcnd_mem T hn hT H.ha₁ H.hb₂ c
  unfold ggcrossPar
  rw [if_neg (not_le.2 (by unfold gpR; linarith [hm.2.2])), if_pos ⟨c, rfl⟩]

theorem ggcrossPar_22 (H : GGCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₂ f₂) :
    ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ (gpR T hn r f₂ w e₂) = gpR T hn r e₂ z f₂ / 2 := by
  have hm := ggcnd_mem T hn hT H.ha₂ H.hb₂ c
  unfold ggcrossPar
  rw [if_neg (not_le.2 (by unfold gpR; linarith [hm.2.2])), if_neg]
  rintro ⟨c', he⟩
  unfold gpR at he
  exact glpar_ne T hn hT H.hb₂ (indep_swap c.1) (indep_swap c'.1) (Ne.symm H.he) (by linarith)

end GGPack

section GGPack2

variable (hT : NoTriple T)

variable {r z w e₁ e₂ f₁ f₂ : Fin n}

theorem ggpair_11 (H : GGCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₁ f₁) :
    gpL T hn r e₁ z f₁ / 2 ∈ Ioo (0 : ℝ) 1 ∧ gpL T hn r f₁ w e₁ ∈ Ioo (0 : ℝ) 1 ∧
      gpth T hn r f₁ f₂ w (gpL T hn r f₁ w e₁) = hatG T hn r z e₁ e₂ (gpL T hn r e₁ z f₁ / 2) ∧
      HasDerivAt (hatG T hn r z e₁ e₂) (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₁ / 2))
        (gpL T hn r e₁ z f₁ / 2) ∧
      HasDerivAt (gpth T hn r f₁ f₂ w) (deriv (gpth T hn r f₁ f₂ w) (gpL T hn r f₁ w e₁))
        (gpL T hn r f₁ w e₁) ∧
      cross (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₁ / 2))
        (deriv (gpth T hn r f₁ f₂ w) (gpL T hn r f₁ w e₁)) ≠ 0 ∧
      sgnR (cross (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₁ / 2))
        (deriv (gpth T hn r f₁ f₂ w) (gpL T hn r f₁ w e₁))) =
        RankParity.epsIn e₁ z * RankParity.epsIn f₁ w * (cyclePattern T hn hT).sgn e₁ f₁ := by
  have hm := ggcnd_mem T hn hT H.ha₁ H.hb₁ c
  obtain ⟨hAI, hAv, hAd⟩ := gpth_at_L T hn (a₂ := e₂) H.ha₁ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := gpth_at_L T hn (a₂ := f₂) H.hb₁ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := gleg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := sfoot T hn r e₁)
    (s₂ := sfoot T hn r e₂) ⟨hAI.1, by linarith [hAI.2]⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := ggpair_gen T hn hT H.ha₁ H.hb₁ c.1
    (by norm_num : (2 * 2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * 2 : ℝ) * 2) = 1 := by norm_num [sgnR]
  refine ⟨hI, ⟨hBI.1, by linarith [hBI.2]⟩, h1, h2, h3, h4, ?_⟩
  unfold hatG
  rw [h5, hs, one_mul]

theorem ggpair_21 (H : GGCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₂ f₁) :
    gpR T hn r e₂ z f₁ / 2 ∈ Ioo (0 : ℝ) 1 ∧ gpL T hn r f₁ w e₂ ∈ Ioo (0 : ℝ) 1 ∧
      gpth T hn r f₁ f₂ w (gpL T hn r f₁ w e₂) = hatG T hn r z e₁ e₂ (gpR T hn r e₂ z f₁ / 2) ∧
      HasDerivAt (hatG T hn r z e₁ e₂) (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₁ / 2))
        (gpR T hn r e₂ z f₁ / 2) ∧
      HasDerivAt (gpth T hn r f₁ f₂ w) (deriv (gpth T hn r f₁ f₂ w) (gpL T hn r f₁ w e₂))
        (gpL T hn r f₁ w e₂) ∧
      cross (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₁ / 2))
        (deriv (gpth T hn r f₁ f₂ w) (gpL T hn r f₁ w e₂)) ≠ 0 ∧
      sgnR (cross (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₁ / 2))
        (deriv (gpth T hn r f₁ f₂ w) (gpL T hn r f₁ w e₂))) =
        RankParity.epsOut e₂ z * RankParity.epsIn f₁ w * (cyclePattern T hn hT).sgn e₂ f₁ := by
  have hm := ggcnd_mem T hn hT H.ha₂ H.hb₁ c
  obtain ⟨hAI, hAv, hAd⟩ := gpth_at_R T hn (a₁ := e₁) H.ha₂ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := gpth_at_L T hn (a₂ := f₂) H.hb₁ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := gleg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := sfoot T hn r e₁)
    (s₂ := sfoot T hn r e₂) ⟨by linarith [hAI.1], hAI.2⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := ggpair_gen T hn hT H.ha₂ H.hb₁ c.1
    (by norm_num : (2 * -2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * -2 : ℝ) * 2) = -1 := by norm_num [sgnR]
  refine ⟨hI, ⟨hBI.1, by linarith [hBI.2]⟩, h1, h2, h3, h4, ?_⟩
  unfold hatG
  rw [h5, hs, epsOut_eq_neg hn H.ha₂.hz]
  ring

theorem ggpair_12 (H : GGCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₁ f₂) :
    gpL T hn r e₁ z f₂ / 2 ∈ Ioo (0 : ℝ) 1 ∧ gpR T hn r f₂ w e₁ ∈ Ioo (0 : ℝ) 1 ∧
      gpth T hn r f₁ f₂ w (gpR T hn r f₂ w e₁) = hatG T hn r z e₁ e₂ (gpL T hn r e₁ z f₂ / 2) ∧
      HasDerivAt (hatG T hn r z e₁ e₂) (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₂ / 2))
        (gpL T hn r e₁ z f₂ / 2) ∧
      HasDerivAt (gpth T hn r f₁ f₂ w) (deriv (gpth T hn r f₁ f₂ w) (gpR T hn r f₂ w e₁))
        (gpR T hn r f₂ w e₁) ∧
      cross (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₂ / 2))
        (deriv (gpth T hn r f₁ f₂ w) (gpR T hn r f₂ w e₁)) ≠ 0 ∧
      sgnR (cross (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₂ / 2))
        (deriv (gpth T hn r f₁ f₂ w) (gpR T hn r f₂ w e₁))) =
        RankParity.epsIn e₁ z * RankParity.epsOut f₂ w * (cyclePattern T hn hT).sgn e₁ f₂ := by
  have hm := ggcnd_mem T hn hT H.ha₁ H.hb₂ c
  obtain ⟨hAI, hAv, hAd⟩ := gpth_at_L T hn (a₂ := e₂) H.ha₁ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := gpth_at_R T hn (a₁ := f₁) H.hb₂ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := gleg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := sfoot T hn r e₁)
    (s₂ := sfoot T hn r e₂) ⟨hAI.1, by linarith [hAI.2]⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := ggpair_gen T hn hT H.ha₁ H.hb₂ c.1
    (by norm_num : (2 * 2 : ℝ) ≠ 0) (by norm_num : (-2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * 2 : ℝ) * -2) = -1 := by norm_num [sgnR]
  refine ⟨hI, ⟨by linarith [hBI.1], hBI.2⟩, h1, h2, h3, h4, ?_⟩
  unfold hatG
  rw [h5, hs, epsOut_eq_neg hn H.hb₂.hz]
  ring

theorem ggpair_22 (H : GGCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₂ f₂) :
    gpR T hn r e₂ z f₂ / 2 ∈ Ioo (0 : ℝ) 1 ∧ gpR T hn r f₂ w e₂ ∈ Ioo (0 : ℝ) 1 ∧
      gpth T hn r f₁ f₂ w (gpR T hn r f₂ w e₂) = hatG T hn r z e₁ e₂ (gpR T hn r e₂ z f₂ / 2) ∧
      HasDerivAt (hatG T hn r z e₁ e₂) (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₂ / 2))
        (gpR T hn r e₂ z f₂ / 2) ∧
      HasDerivAt (gpth T hn r f₁ f₂ w) (deriv (gpth T hn r f₁ f₂ w) (gpR T hn r f₂ w e₂))
        (gpR T hn r f₂ w e₂) ∧
      cross (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₂ / 2))
        (deriv (gpth T hn r f₁ f₂ w) (gpR T hn r f₂ w e₂)) ≠ 0 ∧
      sgnR (cross (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₂ / 2))
        (deriv (gpth T hn r f₁ f₂ w) (gpR T hn r f₂ w e₂))) =
        RankParity.epsOut e₂ z * RankParity.epsOut f₂ w * (cyclePattern T hn hT).sgn e₂ f₂ := by
  have hm := ggcnd_mem T hn hT H.ha₂ H.hb₂ c
  obtain ⟨hAI, hAv, hAd⟩ := gpth_at_R T hn (a₁ := e₁) H.ha₂ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := gpth_at_R T hn (a₁ := f₁) H.hb₂ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := gleg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := sfoot T hn r e₁)
    (s₂ := sfoot T hn r e₂) ⟨by linarith [hAI.1], hAI.2⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := ggpair_gen T hn hT H.ha₂ H.hb₂ c.1
    (by norm_num : (2 * -2 : ℝ) ≠ 0) (by norm_num : (-2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * -2 : ℝ) * -2) = 1 := by norm_num [sgnR]
  refine ⟨hI, ⟨by linarith [hBI.1], hBI.2⟩, h1, h2, h3, h4, ?_⟩
  unfold hatG
  rw [h5, hs, epsOut_eq_neg hn H.ha₂.hz, epsOut_eq_neg hn H.hb₂.hz]
  ring

end GGPack2

section GGPack3

variable (hT : NoTriple T) {r z w e₁ e₂ f₁ f₂ : Fin n}

theorem ggcrossSet_data (H : GGCase r z w e₁ e₂ f₁ f₂) :
    ∀ s ∈ ggcrossSet T hn hT r z w e₁ e₂ f₁ f₂, s ∈ Ioo (0 : ℝ) 1 ∧
      ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s ∈ Ioo (0 : ℝ) 1 ∧
      gpth T hn r f₁ f₂ w s = hatG T hn r z e₁ e₂ (ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s) ∧
      HasDerivAt (hatG T hn r z e₁ e₂)
        (deriv (hatG T hn r z e₁ e₂) (ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s))
        (ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s) ∧
      HasDerivAt (gpth T hn r f₁ f₂ w) (deriv (gpth T hn r f₁ f₂ w) s) s ∧
      cross (deriv (hatG T hn r z e₁ e₂) (ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s))
        (deriv (gpth T hn r f₁ f₂ w) s) ≠ 0 := by
  intro s hs
  simp only [ggcrossSet, ggsetL, ggsetR, Finset.mem_union, mem_ite_singleton] at hs
  rcases hs with (⟨c, rfl⟩ | ⟨c, rfl⟩) | (⟨c, rfl⟩ | ⟨c, rfl⟩)
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := ggpair_11 T hn hT H c
    rw [ggcrossPar_11 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := ggpair_21 T hn hT H c
    rw [ggcrossPar_21 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := ggpair_12 T hn hT H c
    rw [ggcrossPar_12 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := ggpair_22 T hn hT H c
    rw [ggcrossPar_22 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩

/-- **`σ` meets `Â` only in `ggcrossSet`, at `crossPar`** (contract `hmeet` of `k2_hat_sides`). -/
theorem ggpack_meet (H : GGCase r z w e₁ e₂ f₁ f₂) :
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      gpth T hn r f₁ f₂ w s = hatG T hn r z e₁ e₂ t →
        s ∈ ggcrossSet T hn hT r z w e₁ e₂ f₁ f₂ ∧ t = ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s := by
  intro s hs t ht h
  rcases join_cases (f := gpth T hn r e₁ e₂ z)
      (g := subarc (cwalk T hn r) (sfoot T hn r e₂) (sfoot T hn r e₁)) ht with
    ⟨-, ht2, htv⟩ | ⟨-, ht2, htv⟩
  · have h' : gpth T hn r f₁ f₂ w s = gpth T hn r e₁ e₂ z (2 * t) := h.trans htv
    simp only [ggcrossSet, ggsetL, ggsetR, Finset.mem_union, mem_ite_singleton]
    rcases ggpth_meet T hn hT H (Ioo_subset_Icc_self hs) ht2 h' with
      ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · refine ⟨Or.inl (Or.inl ⟨c, h1⟩), ?_⟩
      rw [h1, ggcrossPar_11 T hn hT H c]
      linarith
    · refine ⟨Or.inl (Or.inr ⟨c, h1⟩), ?_⟩
      rw [h1, ggcrossPar_21 T hn hT H c]
      linarith
    · refine ⟨Or.inr (Or.inl ⟨c, h1⟩), ?_⟩
      rw [h1, ggcrossPar_12 T hn hT H c]
      linarith
    · refine ⟨Or.inr (Or.inr ⟨c, h1⟩), ?_⟩
      rw [h1, ggcrossPar_22 T hn hT H c]
      linarith
  · exfalso
    have hx := subarc_param_mem (sfoot_mem T hn r e₂) (sfoot_mem T hn r e₁) ht2
    have h' : gpth T hn r f₁ f₂ w s = subarc (cwalk T hn r) (sfoot T hn r e₂) (sfoot T hn r e₁)
        (2 * t - 1) := h.trans htv
    unfold subarc at h'
    rcases gpth_cases T hn r f₁ f₂ w (Ioo_subset_Icc_self hs) with ⟨-, hs2, hsv⟩ | ⟨-, hs2, hsv⟩ <;>
      rw [hsv] at h'
    · have := gleg_meet T hn H.hb₁ _ hs2 _ hx h'
      linarith [hs.1]
    · have := gleg_meet T hn H.hb₂ _ hs2 _ hx h'
      linarith [hs.2]

/-- **The signed count over `ggcrossSet` is the left-hand side of (1).** -/
theorem ggcrossSet_sum (H : GGCase r z w e₁ e₂ f₁ f₂) :
    (∑ s ∈ ggcrossSet T hn hT r z w e₁ e₂ f₁ f₂,
      if 0 < cross (deriv (hatG T hn r z e₁ e₂) (ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s))
        (deriv (gpth T hn r f₁ f₂ w) s) then (1 : ℤ) else -1) =
      RankParity.term (cyclePattern T hn hT) r z w e₁ f₁ (RankParity.epsIn e₁ z)
          (RankParity.epsIn f₁ w)
        + RankParity.term (cyclePattern T hn hT) r z w e₁ f₂ (RankParity.epsIn e₁ z)
          (RankParity.epsOut f₂ w)
        + RankParity.term (cyclePattern T hn hT) r z w e₂ f₁ (RankParity.epsOut e₂ z)
          (RankParity.epsIn f₁ w)
        + RankParity.term (cyclePattern T hn hT) r z w e₂ f₂ (RankParity.epsOut e₂ z)
          (RankParity.epsOut f₂ w) := by
  have d1 : Disjoint (ggsetL T hn hT r z w e₁ f₁) (ggsetL T hn hT r z w e₂ f₁) :=
    disjoint_ite fun c c' h => glpar_ne T hn hT H.hb₁ (indep_swap c.1) (indep_swap c'.1)
      H.he (by unfold gpL at h; linarith)
  have d2 : Disjoint (ggsetR T hn hT r z w e₁ f₂) (ggsetR T hn hT r z w e₂ f₂) :=
    disjoint_ite fun c c' h => glpar_ne T hn hT H.hb₂ (indep_swap c.1) (indep_swap c'.1)
      H.he (by unfold gpR at h; linarith)
  have d3 : Disjoint (ggsetL T hn hT r z w e₁ f₁ ∪ ggsetL T hn hT r z w e₂ f₁)
      (ggsetR T hn hT r z w e₁ f₂ ∪ ggsetR T hn hT r z w e₂ f₂) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [ggsetL, ggsetR, Finset.mem_union, mem_ite_singleton] at ha hb
    have hlt : a < 1 / 2 := by
      rcases ha with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · unfold gpL; linarith [(ggcnd_mem T hn hT H.ha₁ H.hb₁ c).2.2]
      · unfold gpL; linarith [(ggcnd_mem T hn hT H.ha₂ H.hb₁ c).2.2]
    have hgt : 1 / 2 < a := by
      rcases hb with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · unfold gpR; linarith [(ggcnd_mem T hn hT H.ha₁ H.hb₂ c).2.2]
      · unfold gpR; linarith [(ggcnd_mem T hn hT H.ha₂ H.hb₂ c).2.2]
    linarith
  rw [ggcrossSet, Finset.sum_union d3, Finset.sum_union d1, Finset.sum_union d2]
  simp only [ggsetL, ggsetR, sum_ite_singleton]
  have key : ∀ a b c d A B C D : ℤ, a = A → b = C → c = B → d = D →
      a + b + (c + d) = A + B + C + D := by
    intros
    subst_vars
    ring
  refine key _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · by_cases h1 : Cnd (cyclePattern T hn hT) r z w e₁ f₁
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_pos h1, if_pos h1', ggcrossPar_11 T hn hT H h1]
      exact (ggpair_11 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']
  · by_cases h1 : Cnd (cyclePattern T hn hT) r z w e₂ f₁
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_pos h1, if_pos h1', ggcrossPar_21 T hn hT H h1]
      exact (ggpair_21 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']
  · by_cases h1 : Cnd (cyclePattern T hn hT) r z w e₁ f₂
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_pos h1, if_pos h1', ggcrossPar_12 T hn hT H h1]
      exact (ggpair_12 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']
  · by_cases h1 : Cnd (cyclePattern T hn hT) r z w e₂ f₂
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_pos h1, if_pos h1', ggcrossPar_22 T hn hT H h1]
      exact (ggpair_22 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']

/-- **J4d for `A` of any class: the packaging for `k2_hat_sides`** (`GGCase`). For the path
`σ = gpth r f₁ f₂ w` and the closed curve `Â = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂` of the path through `z`
(`ℓ₁` the leg of `e₁` towards `z`, `ℓ₂` the leg of `e₂` away from `z`, `ρ = cwalk r`), there are a
finite set `S` of interior parameters, a map `τ` and velocities `v`, `w'` with the contracts
`hmeet` and `hcross` of `k2_hat_sides`, and the signed count over `S` is the left-hand side of
equation (1) of (K2) in `cyclePattern`. -/
theorem ggpack (H : GGCase r z w e₁ e₂ f₁ f₂) :
    ∃ (S : Finset ℝ) (τ : ℝ → ℝ) (v w' : ℝ → ℂ), (∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        gpth T hn r f₁ f₂ w s = hatCurve (gleg T hn r e₁ (bz e₁ z))
          (subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (cwalk T hn r) (sfoot T hn r e₁)
          (sfoot T hn r e₂) t → s ∈ S ∧ t = τ s) ∧
      (∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧
        gpth T hn r f₁ f₂ w s = hatCurve (gleg T hn r e₁ (bz e₁ z))
          (subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (cwalk T hn r) (sfoot T hn r e₁)
          (sfoot T hn r e₂) (τ s) ∧
        HasDerivAt (hatCurve (gleg T hn r e₁ (bz e₁ z)) (subarc (gleg T hn r e₂ (bz e₂ z)) 1 0)
          (cwalk T hn r) (sfoot T hn r e₁) (sfoot T hn r e₂)) (v s) (τ s) ∧
        HasDerivAt (gpth T hn r f₁ f₂ w) (w' s) s ∧ cross (v s) (w' s) ≠ 0) ∧
      (∑ s ∈ S, if 0 < cross (v s) (w' s) then (1 : ℤ) else -1) =
        RankParity.term (cyclePattern T hn hT) r z w e₁ f₁ (RankParity.epsIn e₁ z)
            (RankParity.epsIn f₁ w)
          + RankParity.term (cyclePattern T hn hT) r z w e₁ f₂ (RankParity.epsIn e₁ z)
            (RankParity.epsOut f₂ w)
          + RankParity.term (cyclePattern T hn hT) r z w e₂ f₁ (RankParity.epsOut e₂ z)
            (RankParity.epsIn f₁ w)
          + RankParity.term (cyclePattern T hn hT) r z w e₂ f₂ (RankParity.epsOut e₂ z)
            (RankParity.epsOut f₂ w) :=
  ⟨ggcrossSet T hn hT r z w e₁ e₂ f₁ f₂, ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂,
    fun s => deriv (hatG T hn r z e₁ e₂) (ggcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s),
    fun s => deriv (gpth T hn r f₁ f₂ w) s,
    fun s hs => (ggcrossSet_data T hn hT H s hs).1, ggpack_meet T hn hT H,
    fun s hs => (ggcrossSet_data T hn hT H s hs).2, ggcrossSet_sum T hn hT H⟩

end GGPack3

end ConwayThrackle.Draw
