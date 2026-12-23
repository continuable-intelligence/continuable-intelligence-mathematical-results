import ConwayThrackle.DrawCornerCross

/-!
Filković (arXiv:2612.01414v1), condition (K2), equation (1), its left-hand side, for the drawing of
a thrackled cycle `Cₙ` without triple points, cut along the edge `r`, when the legs of the path `A`
through `z` may end at a corner of the cut (an edge of `A` adjacent to `r`): `A` runs along `gleg`
(DrawCornerCross), the path `B` through `w` along side legs (`pth`), and no edge joins `z` and `w`
(`GCase`). The statements and proofs follow `DrawPack` with `gleg`, `glpar` and `sfoot` in place of
`leg`, `lpar` and `oparam r ·` on the side of `A`.

* `gpth_meet`: every common point of `σ = pth r f₁ f₂ w` and `gpth r e₁ e₂ z` is one of the four
  crossings counted by `term`;
* `gpack`: `σ` meets `Â = hatCurve ℓ₁ ℓ₂ ρ (sfoot r e₁) (sfoot r e₂)` at interior parameters only in
  the finite set `crossSet`, once in parameters (`gcrossPar`), transversally, and `Σ_{s ∈ S} sgn
  cross = term₁₁ + term₁₂ + term₂₁ + term₂₂`, the left-hand side of (1).
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

/-- An instance `(r; z, w; e₁, e₂; f₁, f₂)` of (K2) whose path `B` has side legs: the legs of `A`
of any class (side or corner), the edges of `B` independent of `r`, no edge joins `z` and `w`. -/
structure GCase {n : ℕ} (r z w e₁ e₂ f₁ f₂ : Fin n) : Prop where
  ha₁ : Adm r e₁ z
  ha₂ : Adm r e₂ z
  hf₁ : RankParity.Indep f₁ r
  hf₂ : RankParity.Indep f₂ r
  hw₁ : RankParity.Incident f₁ w
  hw₂ : RankParity.Incident f₂ w
  he : e₁ ≠ e₂
  hf : f₁ ≠ f₂
  hzw : ∀ k : Fin n, RankParity.Incident k z → ¬ RankParity.Incident k w

theorem gcase_of_side {n : ℕ} {r z w e₁ e₂ f₁ f₂ : Fin n} (H : SideCase r z w e₁ e₂ f₁ f₂) :
    GCase r z w e₁ e₂ f₁ f₂ :=
  ⟨adm_of_indep H.he₁ H.hz₁, adm_of_indep H.he₂ H.hz₂, H.hf₁, H.hf₂, H.hw₁, H.hw₂, H.he, H.hf,
    H.hzw⟩

variable {n : ℕ} (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

/-- A crossing on a leg of any class, against `f ≠ r`, lies strictly inside the leg. -/
theorem glpar_mem' (hT : NoTriple T) {r e f z : Fin n} (H : Adm r e z)
    (hef : RankParity.Indep e f) (hfr : f ≠ r)
    (hm : RankParity.MeetsLeg (cyclePattern T hn hT) r e z f) :
    glpar T hn r e z f ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨u, hu, he⟩ := (gonLeg_iff T hn hT H hef hfr).2 hm
  have hue : u = glpar T hn r e z f := by
    unfold glpar
    rw [eq_div_iff (gbz_ne T hn H)]
    linarith
  rw [← hue]
  have ho := (oparam_spec T hn hef).1
  refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
  · rintro rfl
    rw [zero_mul, add_zero] at he
    by_cases her : RankParity.Indep e r
    · rw [foot_of_indep T hn her] at he
      exact oparam_ne T hn hT hef her hfr he.symm
    · rw [foot_of_not T hn her] at he
      unfold bz at he
      split_ifs at he <;> linarith [ho.1, ho.2]
  · rintro rfl
    rw [one_mul, add_sub_cancel] at he
    unfold bz at he
    split_ifs at he <;> linarith [ho.1, ho.2]

theorem lpar_eq_glpar {r f : Fin n} (hfr : RankParity.Indep f r) (w e : Fin n) :
    lpar T hn r f w e = glpar T hn r f w e := by
  unfold lpar glpar
  rw [foot_of_indep T hn hfr]

theorem sfoot_mem (r k : Fin n) : sfoot T hn r k ∈ Icc (0 : ℝ) 1 := by
  unfold sfoot
  split_ifs with h
  · exact Ioo_subset_Icc_self (oparam_spec T hn (indep_swap h)).1
  · exact bz_mem _ _

/-! ### The path through `z` with legs of any class -/

/-- The path through `x` along the leg of `a₁` (towards `x`), then the leg of `a₂` (away from
`x`), cut along `r`, legs of any class. -/
noncomputable def gpth (r a₁ a₂ x : Fin n) : ℝ → ℂ :=
  join (gleg T hn r a₁ (bz a₁ x)) (subarc (gleg T hn r a₂ (bz a₂ x)) 1 0)

/-- The parameter on `gpth` of the crossing with `g` on the first leg. -/
noncomputable def gpL (r a x g : Fin n) : ℝ := glpar T hn r a x g / 2

/-- The parameter on `gpth` of the crossing with `g` on the second leg. -/
noncomputable def gpR (r a x g : Fin n) : ℝ := 1 - glpar T hn r a x g / 2

theorem gpth_cases (r a₁ a₂ x : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t ≤ 1 / 2 ∧ 2 * t ∈ Icc (0 : ℝ) 1 ∧
        gpth T hn r a₁ a₂ x t = gleg T hn r a₁ (bz a₁ x) (2 * t)) ∨
      (1 / 2 < t ∧ 2 - 2 * t ∈ Icc (0 : ℝ) 1 ∧
        gpth T hn r a₁ a₂ x t = gleg T hn r a₂ (bz a₂ x) (2 - 2 * t)) := by
  rcases join_cases (f := gleg T hn r a₁ (bz a₁ x))
      (g := subarc (gleg T hn r a₂ (bz a₂ x)) 1 0) ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · refine Or.inr ⟨h1, ⟨by linarith [h2.2], by linarith [h2.1]⟩, ?_⟩
    rw [gpth, h3, subarc]
    congr 1
    ring

theorem hasDerivAt_gpth_left {r a₁ a₂ x : Fin n} {t p : ℝ} (ht : t < 1 / 2)
    (hp : foot T hn r a₁ + 2 * t * (bz a₁ x - foot T hn r a₁) = p) :
    HasDerivAt (gpth T hn r a₁ a₂ x)
      (2 * (((bz a₁ x - foot T hn r a₁ : ℝ) : ℂ) * toC (wvel T hn a₁ p))) t :=
  hasDerivAt_join_left ht (hasDerivAt_gleg T hn hp)

theorem hasDerivAt_gpth_right {r a₁ a₂ x : Fin n} {t p : ℝ} (ht : 1 / 2 < t)
    (hp : foot T hn r a₂ + (2 - 2 * t) * (bz a₂ x - foot T hn r a₂) = p) :
    HasDerivAt (gpth T hn r a₁ a₂ x)
      (2 * ((((0 : ℝ) - 1 : ℝ) : ℂ) *
        (((bz a₂ x - foot T hn r a₂ : ℝ) : ℂ) * toC (wvel T hn a₂ p)))) t := by
  have hp' : foot T hn r a₂ + (1 + (2 * t - 1) * (0 - 1)) * (bz a₂ x - foot T hn r a₂) = p := by
    rw [← hp]
    ring
  exact hasDerivAt_join_right ht (hasDerivAt_subarc (hasDerivAt_gleg T hn hp'))

theorem gpth_at_L {r a₁ a₂ x g : Fin n} (H : Adm r a₁ x)
    (hm : glpar T hn r a₁ x g ∈ Ioo (0 : ℝ) 1) :
    gpL T hn r a₁ x g ∈ Ioo (0 : ℝ) (1 / 2) ∧
      gpth T hn r a₁ a₂ x (gpL T hn r a₁ x g) = cwalk T hn a₁ (oparam T hn a₁ g) ∧
      HasDerivAt (gpth T hn r a₁ a₂ x)
        (((2 : ℝ) : ℂ) * (((bz a₁ x - foot T hn r a₁ : ℝ) : ℂ) *
          toC (wvel T hn a₁ (oparam T hn a₁ g)))) (gpL T hn r a₁ x g) := by
  have h2 : 2 * gpL T hn r a₁ x g = glpar T hn r a₁ x g := by unfold gpL; ring
  have hlt : gpL T hn r a₁ x g < 1 / 2 := by unfold gpL; linarith [hm.2]
  refine ⟨⟨by unfold gpL; linarith [hm.1], hlt⟩, ?_, ?_⟩
  · rw [gpth, join_of_le hlt.le, h2, gleg_glpar T hn H]
  · have hp : foot T hn r a₁ + 2 * gpL T hn r a₁ x g * (bz a₁ x - foot T hn r a₁) =
        oparam T hn a₁ g := by
      rw [h2]
      exact glpar_spec T hn H g
    have h := hasDerivAt_gpth_left T hn (a₂ := a₂) hlt hp
    have e2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [e2]
    exact h

theorem gpth_at_R {r a₁ a₂ x g : Fin n} (H : Adm r a₂ x)
    (hm : glpar T hn r a₂ x g ∈ Ioo (0 : ℝ) 1) :
    gpR T hn r a₂ x g ∈ Ioo (1 / 2 : ℝ) 1 ∧
      gpth T hn r a₁ a₂ x (gpR T hn r a₂ x g) = cwalk T hn a₂ (oparam T hn a₂ g) ∧
      HasDerivAt (gpth T hn r a₁ a₂ x)
        (((-2 : ℝ) : ℂ) * (((bz a₂ x - foot T hn r a₂ : ℝ) : ℂ) *
          toC (wvel T hn a₂ (oparam T hn a₂ g)))) (gpR T hn r a₂ x g) := by
  have h2 : 2 - 2 * gpR T hn r a₂ x g = glpar T hn r a₂ x g := by unfold gpR; ring
  have hgt : 1 / 2 < gpR T hn r a₂ x g := by unfold gpR; linarith [hm.2]
  refine ⟨⟨hgt, by unfold gpR; linarith [hm.1]⟩, ?_, ?_⟩
  · rw [gpth, join_of_gt hgt, subarc]
    have e : (1 : ℝ) + (2 * gpR T hn r a₂ x g - 1) * (0 - 1) = glpar T hn r a₂ x g := by
      rw [← h2]
      ring
    rw [e, gleg_glpar T hn H]
  · have hp : foot T hn r a₂ + (2 - 2 * gpR T hn r a₂ x g) * (bz a₂ x - foot T hn r a₂) =
        oparam T hn a₂ g := by
      rw [h2]
      exact glpar_spec T hn H g
    have h := hasDerivAt_gpth_right T hn (a₁ := a₁) hgt hp
    have e2 : ((-2 : ℝ) : ℂ) * (((bz a₂ x - foot T hn r a₂ : ℝ) : ℂ) *
          toC (wvel T hn a₂ (oparam T hn a₂ g))) =
        2 * ((((0 : ℝ) - 1 : ℝ) : ℂ) * (((bz a₂ x - foot T hn r a₂ : ℝ) : ℂ) *
          toC (wvel T hn a₂ (oparam T hn a₂ g)))) := by
      push_cast
      ring
    rw [e2]
    exact h

/-- **One counted crossing, `A` of any class.** -/
theorem gpair_gen (hT : NoTriple T) {r e f z w : Fin n} (H : Adm r e z)
    (hfr : RankParity.Indep f r) (hef : RankParity.Indep e f) (hw : RankParity.Incident f w)
    {Â σ : ℝ → ℂ} {tA sB a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : Â tA = cwalk T hn e (oparam T hn e f))
    (hdA : HasDerivAt Â ((a : ℂ) * (((bz e z - foot T hn r e : ℝ) : ℂ) *
      toC (wvel T hn e (oparam T hn e f)))) tA)
    (hB : σ sB = cwalk T hn f (oparam T hn f e))
    (hdB : HasDerivAt σ ((b : ℂ) * (((bz f w - oparam T hn f r : ℝ) : ℂ) *
      toC (wvel T hn f (oparam T hn f e)))) sB) :
    σ sB = Â tA ∧ HasDerivAt Â (deriv Â tA) tA ∧ HasDerivAt σ (deriv σ sB) sB ∧
      cross (deriv Â tA) (deriv σ sB) ≠ 0 ∧
      sgnR (cross (deriv Â tA) (deriv σ sB)) =
        sgnR (a * b) * (RankParity.epsIn e z * RankParity.epsIn f w *
          (cyclePattern T hn hT).sgn e f) := by
  have hX := gleg_cross_ne T hn H hfr hef (w := w)
  have key : ∀ X Y : ℂ, cross ((a : ℂ) * X) ((b : ℂ) * Y) = a * b * cross X Y := fun X Y => by
    rw [cross_real_mul_left, cross_real_mul_right]
    ring
  rw [hdA.deriv, hdB.deriv, key]
  refine ⟨hB.trans ((congrArg toC (walk_oparam_eq T hn hef)).symm.trans hA.symm), hdA, hdB,
    mul_ne_zero (mul_ne_zero ha hb) hX, ?_⟩
  rw [sgnR_mul (mul_ne_zero ha hb) hX, gleg_cross_sign T hn hT H hfr hef hw]

section GPack

variable (hT : NoTriple T)

theorem gcnd_mem {r z w e f : Fin n} (H : Adm r e z) (hfr : RankParity.Indep f r)
    (hw : RankParity.Incident f w) (c : Cnd (cyclePattern T hn hT) r z w e f) :
    glpar T hn r e z f ∈ Ioo (0 : ℝ) 1 ∧ lpar T hn r f w e ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨glpar_mem' T hn hT H c.1 hfr.1 c.2.1, ?_⟩
  rw [lpar_eq_glpar T hn hfr]
  exact glpar_mem' T hn hT (adm_of_indep hfr hw) (indep_swap c.1) H.ne c.2.2

/-- **Meeting of the two paths**. -/
theorem gpth_meet {r z w e₁ e₂ f₁ f₂ : Fin n} (H : GCase r z w e₁ e₂ f₁ f₂) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : pth T hn r f₁ f₂ w s = gpth T hn r e₁ e₂ z t) :
    (Cnd (cyclePattern T hn hT) r z w e₁ f₁ ∧ s = pL T hn r f₁ w e₁ ∧ t = gpL T hn r e₁ z f₁) ∨
    (Cnd (cyclePattern T hn hT) r z w e₂ f₁ ∧ s = pL T hn r f₁ w e₂ ∧ t = gpR T hn r e₂ z f₁) ∨
    (Cnd (cyclePattern T hn hT) r z w e₁ f₂ ∧ s = pR T hn r f₂ w e₁ ∧ t = gpL T hn r e₁ z f₂) ∨
    (Cnd (cyclePattern T hn hT) r z w e₂ f₂ ∧ s = pR T hn r f₂ w e₂ ∧ t = gpR T hn r e₂ z f₂) := by
  have nz : ∀ k, RankParity.Incident k w → ¬ RankParity.Incident k z :=
    fun k hw hz => H.hzw k hz hw
  have nw₁ := H.hzw e₁ H.ha₁.hz
  have nw₂ := H.hzw e₂ H.ha₂.hz
  rcases pth_cases T hn r f₁ f₂ w hs with ⟨-, hs2, hsv⟩ | ⟨-, hs2, hsv⟩ <;>
    rcases gpth_cases T hn r e₁ e₂ z ht with ⟨-, ht2, htv⟩ | ⟨-, ht2, htv⟩ <;>
    rw [hsv, htv] at h
  · obtain ⟨c, hu, hu'⟩ :=
      glegs_pair T hn hT H.ha₁ H.hf₁ H.hw₁ (nz f₁ H.hw₁) nw₁ ht2 hs2 h.symm
    exact Or.inl ⟨c, by unfold pL; linarith, by unfold gpL; linarith⟩
  · obtain ⟨c, hu, hu'⟩ :=
      glegs_pair T hn hT H.ha₂ H.hf₁ H.hw₁ (nz f₁ H.hw₁) nw₂ ht2 hs2 h.symm
    exact Or.inr (Or.inl ⟨c, by unfold pL; linarith, by unfold gpR; linarith⟩)
  · obtain ⟨c, hu, hu'⟩ :=
      glegs_pair T hn hT H.ha₁ H.hf₂ H.hw₂ (nz f₂ H.hw₂) nw₁ ht2 hs2 h.symm
    exact Or.inr (Or.inr (Or.inl ⟨c, by unfold pR; linarith, by unfold gpL; linarith⟩))
  · obtain ⟨c, hu, hu'⟩ :=
      glegs_pair T hn hT H.ha₂ H.hf₂ H.hw₂ (nz f₂ H.hw₂) nw₂ ht2 hs2 h.symm
    exact Or.inr (Or.inr (Or.inr ⟨c, by unfold pR; linarith, by unfold gpR; linarith⟩))

open scoped Classical in
/-- The parameter `τ s` of `Â` met by `σ` at `s`, legs of `A` of any class. -/
noncomputable def gcrossPar (r z w e₁ e₂ f₁ f₂ : Fin n) (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then
    (if Cnd (cyclePattern T hn hT) r z w e₁ f₁ ∧ s = pL T hn r f₁ w e₁
      then gpL T hn r e₁ z f₁ / 2 else gpR T hn r e₂ z f₁ / 2)
  else
    (if Cnd (cyclePattern T hn hT) r z w e₁ f₂ ∧ s = pR T hn r f₂ w e₁
      then gpL T hn r e₁ z f₂ / 2 else gpR T hn r e₂ z f₂ / 2)

variable {r z w e₁ e₂ f₁ f₂ : Fin n}

theorem gcrossPar_11 (H : GCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₁ f₁) :
    gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ (pL T hn r f₁ w e₁) = gpL T hn r e₁ z f₁ / 2 := by
  have hm := gcnd_mem T hn hT H.ha₁ H.hf₁ H.hw₁ c
  unfold gcrossPar
  rw [if_pos (by unfold pL; linarith [hm.2.2]), if_pos ⟨c, rfl⟩]

theorem gcrossPar_21 (H : GCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₂ f₁) :
    gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ (pL T hn r f₁ w e₂) = gpR T hn r e₂ z f₁ / 2 := by
  have hm := gcnd_mem T hn hT H.ha₂ H.hf₁ H.hw₁ c
  unfold gcrossPar
  rw [if_pos (by unfold pL; linarith [hm.2.2]), if_neg]
  rintro ⟨c', he⟩
  unfold pL at he
  exact lpar_ne T hn hT H.hf₁ (indep_swap c.1) (indep_swap c'.1) (Ne.symm H.he) (by linarith)

theorem gcrossPar_12 (H : GCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₁ f₂) :
    gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ (pR T hn r f₂ w e₁) = gpL T hn r e₁ z f₂ / 2 := by
  have hm := gcnd_mem T hn hT H.ha₁ H.hf₂ H.hw₂ c
  unfold gcrossPar
  rw [if_neg (not_le.2 (by unfold pR; linarith [hm.2.2])), if_pos ⟨c, rfl⟩]

theorem gcrossPar_22 (H : GCase r z w e₁ e₂ f₁ f₂)
    (c : Cnd (cyclePattern T hn hT) r z w e₂ f₂) :
    gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ (pR T hn r f₂ w e₂) = gpR T hn r e₂ z f₂ / 2 := by
  have hm := gcnd_mem T hn hT H.ha₂ H.hf₂ H.hw₂ c
  unfold gcrossPar
  rw [if_neg (not_le.2 (by unfold pR; linarith [hm.2.2])), if_neg]
  rintro ⟨c', he⟩
  unfold pR at he
  exact lpar_ne T hn hT H.hf₂ (indep_swap c.1) (indep_swap c'.1) (Ne.symm H.he) (by linarith)

end GPack

section GPack2

variable (hT : NoTriple T)

/-- The closed curve `Â` of (K2) for legs of `A` of any class. -/
noncomputable def hatG (r z e₁ e₂ : Fin n) : ℝ → ℂ :=
  hatCurve (gleg T hn r e₁ (bz e₁ z)) (subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (cwalk T hn r)
    (sfoot T hn r e₁) (sfoot T hn r e₂)

variable {r z w e₁ e₂ f₁ f₂ : Fin n}

theorem gpair_11 (H : GCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₁ f₁) :
    gpL T hn r e₁ z f₁ / 2 ∈ Ioo (0 : ℝ) 1 ∧ pL T hn r f₁ w e₁ ∈ Ioo (0 : ℝ) 1 ∧
      pth T hn r f₁ f₂ w (pL T hn r f₁ w e₁) = hatG T hn r z e₁ e₂ (gpL T hn r e₁ z f₁ / 2) ∧
      HasDerivAt (hatG T hn r z e₁ e₂) (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₁ / 2))
        (gpL T hn r e₁ z f₁ / 2) ∧
      HasDerivAt (pth T hn r f₁ f₂ w) (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₁))
        (pL T hn r f₁ w e₁) ∧
      cross (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₁ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₁)) ≠ 0 ∧
      sgnR (cross (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₁ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₁))) =
        RankParity.epsIn e₁ z * RankParity.epsIn f₁ w * (cyclePattern T hn hT).sgn e₁ f₁ := by
  have hm := gcnd_mem T hn hT H.ha₁ H.hf₁ H.hw₁ c
  obtain ⟨hAI, hAv, hAd⟩ := gpth_at_L T hn (a₂ := e₂) H.ha₁ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := pth_at_L T hn (a₂ := f₂) H.hf₁ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := gleg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := sfoot T hn r e₁)
    (s₂ := sfoot T hn r e₂) ⟨hAI.1, by linarith [hAI.2]⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := gpair_gen T hn hT H.ha₁ H.hf₁ c.1 H.hw₁
    (by norm_num : (2 * 2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * 2 : ℝ) * 2) = 1 := by norm_num [sgnR]
  refine ⟨hI, ⟨hBI.1, by linarith [hBI.2]⟩, h1, h2, h3, h4, ?_⟩
  unfold hatG
  rw [h5, hs, one_mul]

theorem gpair_21 (H : GCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₂ f₁) :
    gpR T hn r e₂ z f₁ / 2 ∈ Ioo (0 : ℝ) 1 ∧ pL T hn r f₁ w e₂ ∈ Ioo (0 : ℝ) 1 ∧
      pth T hn r f₁ f₂ w (pL T hn r f₁ w e₂) = hatG T hn r z e₁ e₂ (gpR T hn r e₂ z f₁ / 2) ∧
      HasDerivAt (hatG T hn r z e₁ e₂) (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₁ / 2))
        (gpR T hn r e₂ z f₁ / 2) ∧
      HasDerivAt (pth T hn r f₁ f₂ w) (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₂))
        (pL T hn r f₁ w e₂) ∧
      cross (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₁ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₂)) ≠ 0 ∧
      sgnR (cross (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₁ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pL T hn r f₁ w e₂))) =
        RankParity.epsOut e₂ z * RankParity.epsIn f₁ w * (cyclePattern T hn hT).sgn e₂ f₁ := by
  have hm := gcnd_mem T hn hT H.ha₂ H.hf₁ H.hw₁ c
  obtain ⟨hAI, hAv, hAd⟩ := gpth_at_R T hn (a₁ := e₁) H.ha₂ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := pth_at_L T hn (a₂ := f₂) H.hf₁ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := gleg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := sfoot T hn r e₁)
    (s₂ := sfoot T hn r e₂) ⟨by linarith [hAI.1], hAI.2⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := gpair_gen T hn hT H.ha₂ H.hf₁ c.1 H.hw₁
    (by norm_num : (2 * -2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * -2 : ℝ) * 2) = -1 := by norm_num [sgnR]
  refine ⟨hI, ⟨hBI.1, by linarith [hBI.2]⟩, h1, h2, h3, h4, ?_⟩
  unfold hatG
  rw [h5, hs, epsOut_eq_neg hn H.ha₂.hz]
  ring

theorem gpair_12 (H : GCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₁ f₂) :
    gpL T hn r e₁ z f₂ / 2 ∈ Ioo (0 : ℝ) 1 ∧ pR T hn r f₂ w e₁ ∈ Ioo (0 : ℝ) 1 ∧
      pth T hn r f₁ f₂ w (pR T hn r f₂ w e₁) = hatG T hn r z e₁ e₂ (gpL T hn r e₁ z f₂ / 2) ∧
      HasDerivAt (hatG T hn r z e₁ e₂) (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₂ / 2))
        (gpL T hn r e₁ z f₂ / 2) ∧
      HasDerivAt (pth T hn r f₁ f₂ w) (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₁))
        (pR T hn r f₂ w e₁) ∧
      cross (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₂ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₁)) ≠ 0 ∧
      sgnR (cross (deriv (hatG T hn r z e₁ e₂) (gpL T hn r e₁ z f₂ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₁))) =
        RankParity.epsIn e₁ z * RankParity.epsOut f₂ w * (cyclePattern T hn hT).sgn e₁ f₂ := by
  have hm := gcnd_mem T hn hT H.ha₁ H.hf₂ H.hw₂ c
  obtain ⟨hAI, hAv, hAd⟩ := gpth_at_L T hn (a₂ := e₂) H.ha₁ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := pth_at_R T hn (a₁ := f₁) H.hf₂ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := gleg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := sfoot T hn r e₁)
    (s₂ := sfoot T hn r e₂) ⟨hAI.1, by linarith [hAI.2]⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := gpair_gen T hn hT H.ha₁ H.hf₂ c.1 H.hw₂
    (by norm_num : (2 * 2 : ℝ) ≠ 0) (by norm_num : (-2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * 2 : ℝ) * -2) = -1 := by norm_num [sgnR]
  refine ⟨hI, ⟨by linarith [hBI.1], hBI.2⟩, h1, h2, h3, h4, ?_⟩
  unfold hatG
  rw [h5, hs, epsOut_eq_neg hn H.hw₂]
  ring

theorem gpair_22 (H : GCase r z w e₁ e₂ f₁ f₂) (c : Cnd (cyclePattern T hn hT) r z w e₂ f₂) :
    gpR T hn r e₂ z f₂ / 2 ∈ Ioo (0 : ℝ) 1 ∧ pR T hn r f₂ w e₂ ∈ Ioo (0 : ℝ) 1 ∧
      pth T hn r f₁ f₂ w (pR T hn r f₂ w e₂) = hatG T hn r z e₁ e₂ (gpR T hn r e₂ z f₂ / 2) ∧
      HasDerivAt (hatG T hn r z e₁ e₂) (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₂ / 2))
        (gpR T hn r e₂ z f₂ / 2) ∧
      HasDerivAt (pth T hn r f₁ f₂ w) (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₂))
        (pR T hn r f₂ w e₂) ∧
      cross (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₂ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₂)) ≠ 0 ∧
      sgnR (cross (deriv (hatG T hn r z e₁ e₂) (gpR T hn r e₂ z f₂ / 2))
        (deriv (pth T hn r f₁ f₂ w) (pR T hn r f₂ w e₂))) =
        RankParity.epsOut e₂ z * RankParity.epsOut f₂ w * (cyclePattern T hn hT).sgn e₂ f₂ := by
  have hm := gcnd_mem T hn hT H.ha₂ H.hf₂ H.hw₂ c
  obtain ⟨hAI, hAv, hAd⟩ := gpth_at_R T hn (a₁ := e₁) H.ha₂ hm.1
  obtain ⟨hBI, hBv, hBd⟩ := pth_at_R T hn (a₁ := f₁) H.hf₂ hm.2
  obtain ⟨hI, hv, hd⟩ := hat_at (ℓ₁ := gleg T hn r e₁ (bz e₁ z))
    (ℓ₂ := subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (ρ := cwalk T hn r) (s₁ := sfoot T hn r e₁)
    (s₂ := sfoot T hn r e₂) ⟨by linarith [hAI.1], hAI.2⟩ hAd
  obtain ⟨h1, h2, h3, h4, h5⟩ := gpair_gen T hn hT H.ha₂ H.hf₂ c.1 H.hw₂
    (by norm_num : (2 * -2 : ℝ) ≠ 0) (by norm_num : (-2 : ℝ) ≠ 0) (hv.trans hAv) hd hBv hBd
  have hs : sgnR ((2 * -2 : ℝ) * -2) = 1 := by norm_num [sgnR]
  refine ⟨hI, ⟨by linarith [hBI.1], hBI.2⟩, h1, h2, h3, h4, ?_⟩
  unfold hatG
  rw [h5, hs, epsOut_eq_neg hn H.ha₂.hz, epsOut_eq_neg hn H.hw₂]
  ring

end GPack2

section GPack3

variable (hT : NoTriple T) {r z w e₁ e₂ f₁ f₂ : Fin n}

theorem gcrossSet_data (H : GCase r z w e₁ e₂ f₁ f₂) :
    ∀ s ∈ crossSet T hn hT r z w e₁ e₂ f₁ f₂, s ∈ Ioo (0 : ℝ) 1 ∧
      gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s ∈ Ioo (0 : ℝ) 1 ∧
      pth T hn r f₁ f₂ w s = hatG T hn r z e₁ e₂ (gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s) ∧
      HasDerivAt (hatG T hn r z e₁ e₂)
        (deriv (hatG T hn r z e₁ e₂) (gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s))
        (gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s) ∧
      HasDerivAt (pth T hn r f₁ f₂ w) (deriv (pth T hn r f₁ f₂ w) s) s ∧
      cross (deriv (hatG T hn r z e₁ e₂) (gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s))
        (deriv (pth T hn r f₁ f₂ w) s) ≠ 0 := by
  intro s hs
  simp only [crossSet, setL, setR, Finset.mem_union, mem_ite_singleton] at hs
  rcases hs with (⟨c, rfl⟩ | ⟨c, rfl⟩) | (⟨c, rfl⟩ | ⟨c, rfl⟩)
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := gpair_11 T hn hT H c
    rw [gcrossPar_11 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := gpair_21 T hn hT H c
    rw [gcrossPar_21 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := gpair_12 T hn hT H c
    rw [gcrossPar_12 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := gpair_22 T hn hT H c
    rw [gcrossPar_22 T hn hT H c]
    exact ⟨h2, h1, h3, h4, h5, h6⟩

/-- **`σ` meets `Â` only in `crossSet`, at `crossPar`** (contract `hmeet` of `k2_hat_sides`). -/
theorem gpack_meet (H : GCase r z w e₁ e₂ f₁ f₂) :
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      pth T hn r f₁ f₂ w s = hatG T hn r z e₁ e₂ t →
        s ∈ crossSet T hn hT r z w e₁ e₂ f₁ f₂ ∧ t = gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s := by
  intro s hs t ht h
  rcases join_cases (f := gpth T hn r e₁ e₂ z)
      (g := subarc (cwalk T hn r) (sfoot T hn r e₂) (sfoot T hn r e₁)) ht with
    ⟨-, ht2, htv⟩ | ⟨-, ht2, htv⟩
  · have h' : pth T hn r f₁ f₂ w s = gpth T hn r e₁ e₂ z (2 * t) := h.trans htv
    simp only [crossSet, setL, setR, Finset.mem_union, mem_ite_singleton]
    rcases gpth_meet T hn hT H (Ioo_subset_Icc_self hs) ht2 h' with
      ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · refine ⟨Or.inl (Or.inl ⟨c, h1⟩), ?_⟩
      rw [h1, gcrossPar_11 T hn hT H c]
      linarith
    · refine ⟨Or.inl (Or.inr ⟨c, h1⟩), ?_⟩
      rw [h1, gcrossPar_21 T hn hT H c]
      linarith
    · refine ⟨Or.inr (Or.inl ⟨c, h1⟩), ?_⟩
      rw [h1, gcrossPar_12 T hn hT H c]
      linarith
    · refine ⟨Or.inr (Or.inr ⟨c, h1⟩), ?_⟩
      rw [h1, gcrossPar_22 T hn hT H c]
      linarith
  · exfalso
    have hx := subarc_param_mem (sfoot_mem T hn r e₂) (sfoot_mem T hn r e₁) ht2
    have h' : pth T hn r f₁ f₂ w s = subarc (cwalk T hn r) (sfoot T hn r e₂) (sfoot T hn r e₁)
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
theorem gcrossSet_sum (H : GCase r z w e₁ e₂ f₁ f₂) :
    (∑ s ∈ crossSet T hn hT r z w e₁ e₂ f₁ f₂,
      if 0 < cross (deriv (hatG T hn r z e₁ e₂) (gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s))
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
      · unfold pL; linarith [(gcnd_mem T hn hT H.ha₁ H.hf₁ H.hw₁ c).2.2]
      · unfold pL; linarith [(gcnd_mem T hn hT H.ha₂ H.hf₁ H.hw₁ c).2.2]
    have hgt : 1 / 2 < a := by
      rcases hb with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · unfold pR; linarith [(gcnd_mem T hn hT H.ha₁ H.hf₂ H.hw₂ c).2.2]
      · unfold pR; linarith [(gcnd_mem T hn hT H.ha₂ H.hf₂ H.hw₂ c).2.2]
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
      rw [RankParity.term, if_pos h1, if_pos h1', gcrossPar_11 T hn hT H h1]
      exact (gpair_11 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']
  · by_cases h1 : Cnd (cyclePattern T hn hT) r z w e₂ f₁
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_pos h1, if_pos h1', gcrossPar_21 T hn hT H h1]
      exact (gpair_21 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']
  · by_cases h1 : Cnd (cyclePattern T hn hT) r z w e₁ f₂
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_pos h1, if_pos h1', gcrossPar_12 T hn hT H h1]
      exact (gpair_12 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']
  · by_cases h1 : Cnd (cyclePattern T hn hT) r z w e₂ f₂
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_pos h1, if_pos h1', gcrossPar_22 T hn hT H h1]
      exact (gpair_22 T hn hT H h1).2.2.2.2.2.2
    · have h1' := h1
      unfold Cnd at h1'
      rw [RankParity.term, if_neg h1, if_neg h1']

/-- **J4d for `A` of any class: the packaging for `k2_hat_sides`** (`GCase`). For the path
`σ = pth r f₁ f₂ w` and the closed curve `Â = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂` of the path through `z`
(`ℓ₁` the leg of `e₁` towards `z`, `ℓ₂` the leg of `e₂` away from `z`, `ρ = cwalk r`), there are a
finite set `S` of interior parameters, a map `τ` and velocities `v`, `w'` with the contracts
`hmeet` and `hcross` of `k2_hat_sides`, and the signed count over `S` is the left-hand side of
equation (1) of (K2) in `cyclePattern`. -/
theorem gpack (H : GCase r z w e₁ e₂ f₁ f₂) :
    ∃ (S : Finset ℝ) (τ : ℝ → ℝ) (v w' : ℝ → ℂ), (∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        pth T hn r f₁ f₂ w s = hatCurve (gleg T hn r e₁ (bz e₁ z))
          (subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (cwalk T hn r) (sfoot T hn r e₁)
          (sfoot T hn r e₂) t → s ∈ S ∧ t = τ s) ∧
      (∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧
        pth T hn r f₁ f₂ w s = hatCurve (gleg T hn r e₁ (bz e₁ z))
          (subarc (gleg T hn r e₂ (bz e₂ z)) 1 0) (cwalk T hn r) (sfoot T hn r e₁)
          (sfoot T hn r e₂) (τ s) ∧
        HasDerivAt (hatCurve (gleg T hn r e₁ (bz e₁ z)) (subarc (gleg T hn r e₂ (bz e₂ z)) 1 0)
          (cwalk T hn r) (sfoot T hn r e₁) (sfoot T hn r e₂)) (v s) (τ s) ∧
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
  ⟨crossSet T hn hT r z w e₁ e₂ f₁ f₂, gcrossPar T hn hT r z w e₁ e₂ f₁ f₂,
    fun s => deriv (hatG T hn r z e₁ e₂) (gcrossPar T hn hT r z w e₁ e₂ f₁ f₂ s),
    fun s => deriv (pth T hn r f₁ f₂ w) s,
    fun s hs => (gcrossSet_data T hn hT H s hs).1, gpack_meet T hn hT H,
    fun s hs => (gcrossSet_data T hn hT H s hs).2, gcrossSet_sum T hn hT H⟩

end GPack3

end ConwayThrackle.Draw
