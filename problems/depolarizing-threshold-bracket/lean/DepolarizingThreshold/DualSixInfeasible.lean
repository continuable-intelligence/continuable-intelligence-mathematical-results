import DepolarizingThreshold.DualSixFarkas
import DepolarizingThreshold.DualSixLowFrame
import DepolarizingThreshold.DualSixSite
import DepolarizingThreshold.LiftedSOSLadder

/-! No second-level certificate for six uses of the depolarizing channel at the noise `23/100`.

A certificate has `P = Σ_f c_f S_f` in frame P and `Q = Σ_g d_g S^B_g` in frame B
(`levelTwoSOS_depolarizing_frame`). Read through the site points, the form of `S_f` at
`x ⊗ x ⊗ conj L` is the string form `Z_f`, and the form of `S^B_g` at `x ⊗ x ⊗ L` is
`ε_g` times the form of the frame-B string, which is `Σ_f Γ_{fg} Z_f / 8100^6`
(`stringForm_swapYW`, `frameFormB_gamma`). With the frame law at `23/100`
(`lowSecondLevel_frame`), the identity of the certificate becomes `Σ_f a_f Z_f = 0` for all
`x, L` (`lowDefect`). Polarization (`form_eq_zero_of_symmetric`) at the product vectors of the
states of an even-even string isolates `a_f = 0`; positivity of `P` and `Q` at the Gram vectors
(`stringForm_gramVec`) gives the cone conditions of the label program; the dual certificate
(`labelDual_six`) closes it.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix
open scoped ComplexOrder

section Reindex

variable {m : ℕ}

/-- The site points of frame P as an equivalence of index sets. -/
def frameEquiv (m : ℕ) : SecondIndex m ≃ (Fin m → Fin 2 × SitePoint) where
  toFun s := framePoint s
  invFun w := (fun k => (w k).1, fun k => (w k).2.1, fun k => (w k).2.2.1, fun k => (w k).2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The site points of frame B as an equivalence of index sets. -/
def frameEquivB (m : ℕ) : SecondIndex m ≃ (Fin m → Fin 2 × SitePoint) where
  toFun s := framePointB s
  invFun w := (fun k => (w k).1, fun k => (w k).2.1, fun k => (w k).2.2.2, fun k => (w k).2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exchange of the two matrix indices at every site. -/
def swapYWEquiv (m : ℕ) : Equiv.Perm (Fin m → Fin 2 × SitePoint) :=
  Function.Involutive.toPerm (fun s i => swapYW (s i)) fun _ => rfl

/-- The sign of a label string between frame P and frame B. -/
def stringSign (g : Fin m → Fin 14) : ℝ :=
  ∏ i, ((stateSign (rowState (g i)) : ℝ) * (stateSign (colState (g i)) : ℝ))

theorem form_sum_smul {X ι : Type*} [Fintype X] [Fintype ι] (c : ι → ℂ)
    (M : ι → Matrix X X ℂ) (u v : X → ℂ) :
    star u ⬝ᵥ ((∑ i, c i • M i) *ᵥ v) = ∑ i, c i * (star u ⬝ᵥ (M i *ᵥ v)) := by
  simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem form_labelString_equiv (e : SecondIndex m ≃ (Fin m → Fin 2 × SitePoint))
    (f : Fin m → Fin 14) (z : (Fin m → Fin 2 × SitePoint) → ℂ) :
    star (fun s => z (e s)) ⬝ᵥ (labelString (fun s => e s) f *ᵥ fun s => z (e s)) =
      stringForm f z := by
  simp only [dotProduct, mulVec, labelString, stringForm, sitePow, of_apply, Pi.star_apply]
  refine Fintype.sum_equiv e _ _ fun s => ?_
  congr 1
  exact Fintype.sum_equiv e _ _ fun t => rfl

theorem form_labelString_framePoint (f : Fin m → Fin 14) (z : (Fin m → Fin 2 × SitePoint) → ℂ) :
    star (fun s => z (framePoint s)) ⬝ᵥ (labelString framePoint f *ᵥ fun s => z (framePoint s)) =
      stringForm f z :=
  form_labelString_equiv (frameEquiv m) f z

theorem form_labelString_framePointB (f : Fin m → Fin 14)
    (z : (Fin m → Fin 2 × SitePoint) → ℂ) :
    star (fun s => z (framePointB s)) ⬝ᵥ
        (labelString framePointB f *ᵥ fun s => z (framePointB s)) = stringForm f z :=
  form_labelString_equiv (frameEquivB m) f z

/-- The string form at a vector with the matrix indices exchanged is the frame-B form, up to the
sign of the string. -/
theorem stringForm_swapYW (g : Fin m → Fin 14) (z : (Fin m → Fin 2 × SitePoint) → ℂ) :
    stringForm g (fun w => z (swapYWEquiv m w)) = (stringSign g : ℂ) * frameForm basisB g z := by
  have hent : ∀ w w' : Fin m → Fin 2 × SitePoint, ∏ i, (basisAt (g i) (w i) (w' i) : ℂ) =
      (stringSign g : ℂ) * ∏ i, (basisB (g i) (pointIndex (swapYWEquiv m w i))
        (pointIndex (swapYWEquiv m w' i)) : ℂ) := by
    intro w w'
    simp only [stringSign]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := basisAt_swapYW (g i) (swapYW (w i)) (swapYW (w' i))
    exact_mod_cast h
  simp only [stringForm, frameForm, dotProduct, mulVec, sitePow, of_apply, Pi.star_apply, hent,
    Finset.mul_sum]
  refine Fintype.sum_equiv (swapYWEquiv m) _ _ fun w => ?_
  refine Fintype.sum_equiv (swapYWEquiv m) _ _ fun w' => ?_
  ring

theorem secondVec_eq_framePoint (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    secondVec x L = fun s => secondLevelVec x L (framePoint s) := by
  funext s
  rfl

theorem secondVecB_eq_framePointB (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    secondVecB x L = fun s => secondLevelVecB x L (swapYWEquiv m (framePointB s)) := by
  funext s
  rfl

theorem stringForm_gramVec (f : Fin m → Fin 14) (v : (Fin m → Fin 6) → ℝ) :
    stringForm f (gramVec v) =
      (((388800 : ℝ) ^ m * (v (fun i => rowState (f i)) * v (fun i => colState (f i))) : ℝ) :
        ℂ) := by
  rw [stringForm, form_gramVec]
  push_cast
  ring

/-- A label is determined by its two states (fixed table). -/
theorem label_eq_of_states : ∀ l l' : Fin 14, rowState l = rowState l' →
    colState l = colState l' → l = l' := by
  decide

end Reindex

section Infeasible

/-- The defect of a certificate at a label string: the coefficient of `Z_f` in
`8100^6 (48 · 10125000)^6 (‖x‖² F - vᴴ P v - v_Bᴴ Q v_B)`. -/
noncomputable def lowDefect (cP cQ : (Fin 6 → Fin 14) → ℂ) (f : Fin 6 → Fin 14) : ℂ :=
  (((8100 : ℝ) ^ 6 * lowFrameWeight f : ℝ) : ℂ) -
    (((48 * 10125000 : ℝ) ^ 6 * 8100 ^ 6 : ℝ) : ℂ) * cP f -
    (((48 * 10125000 : ℝ) ^ 6 : ℝ) : ℂ) *
      ∑ g, cQ g * ((stringSign g * ∏ i, (gammaB (f i) (g i) : ℝ) : ℝ) : ℂ)

/-- No second-level certificate for six uses of `D_{23/100}`. -/
theorem not_levelTwoSOS_depolarizing_six :
    ¬ LevelTwoSOS (krausPow (depolarizing (23 / 100)) 6) := by
  intro h
  obtain ⟨P, Q, ⟨hP, hQ, hcert⟩, hPm, hQm⟩ :=
    levelTwoSOS_depolarizing_frame (by norm_num) (by norm_num) 6 h
  unfold frameP at hPm
  unfold frameB at hQm
  obtain ⟨cP, hcP⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hPm
  obtain ⟨cQ, hcQ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hQm
  have hzero : ∀ (x : (Fin 6 → Fin 2) → ℂ) (L : Matrix (Fin 6 → Fin 2) (Fin 6 → Fin 2) ℂ),
      ∑ f, lowDefect cP cQ f * stringForm f (secondLevelVec x L) = 0 := by
    intro x L
    have h1 := hcert x L
    rw [← hcP, ← hcQ, form_sum_smul, form_sum_smul] at h1
    have hP' : ∀ f, star (secondVec x L) ⬝ᵥ (labelString framePoint f *ᵥ secondVec x L) =
        stringForm f (secondLevelVec x L) := fun f => by
      rw [secondVec_eq_framePoint]
      exact form_labelString_framePoint f _
    have hB' : ∀ g, star (secondVecB x L) ⬝ᵥ (labelString framePointB g *ᵥ secondVecB x L) =
        (stringSign g : ℂ) * frameForm basisB g (secondLevelVecB x L) := fun g => by
      rw [secondVecB_eq_framePointB]
      exact (form_labelString_framePointB g fun w => secondLevelVecB x L (swapYWEquiv 6 w)).trans
        (stringForm_swapYW g _)
    simp only [hP', hB', schwarzValue] at h1
    have h2 := lowSecondLevel_frame x L
    have h3 : ∀ g : Fin 6 → Fin 14, (8100 : ℂ) ^ 6 * frameForm basisB g (secondLevelVecB x L) =
        ∑ f, (∏ i, (gammaB (f i) (g i) : ℂ)) * stringForm f (secondLevelVec x L) :=
      fun g => frameFormB_gamma g x L
    have hB3 : (8100 : ℂ) ^ 6 * ∑ g, cQ g * ((stringSign g : ℂ) *
        frameForm basisB g (secondLevelVecB x L)) =
        ∑ f, (∑ g, cQ g * ((stringSign g * ∏ i, (gammaB (f i) (g i) : ℝ) : ℝ) : ℂ)) *
          stringForm f (secondLevelVec x L) := by
      rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun g _ => show (8100 : ℂ) ^ 6 * (cQ g * ((stringSign g : ℂ) *
          frameForm basisB g (secondLevelVecB x L))) = cQ g * (stringSign g : ℂ) *
          ((8100 : ℂ) ^ 6 * frameForm basisB g (secondLevelVecB x L)) by ring]
      simp only [h3, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
      push_cast
      ring
    have hsum : ∑ f, lowDefect cP cQ f * stringForm f (secondLevelVec x L) =
        (8100 : ℂ) ^ 6 * ∑ f, (lowFrameWeight f : ℂ) * stringForm f (secondLevelVec x L) -
          (48 * 10125000 : ℂ) ^ 6 * 8100 ^ 6 * ∑ f, cP f * stringForm f (secondLevelVec x L) -
          (48 * 10125000 : ℂ) ^ 6 * ((8100 : ℂ) ^ 6 * ∑ g, cQ g * ((stringSign g : ℂ) *
            frameForm basisB g (secondLevelVecB x L))) := by
      rw [hB3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [lowDefect]
      push_cast
      ring
    rw [hsum, ← h2, h1]
    ring
  set A : Matrix (Fin 6 → Fin 2 × SitePoint) (Fin 6 → Fin 2 × SitePoint) ℂ :=
    ∑ f, lowDefect cP cQ f • sitePow (fun i σ τ => (basisAt (f i) σ τ : ℂ)) with hA
  have hAform : ∀ (x : (Fin 6 → Fin 2) → ℂ) (L : Matrix (Fin 6 → Fin 2) (Fin 6 → Fin 2) ℂ),
      star (secondLevelVec x L) ⬝ᵥ (A *ᵥ secondLevelVec x L) = 0 := by
    intro x L
    rw [hA, form_sum_smul]
    exact hzero x L
  have ha : ∀ f : Fin 6 → Fin 14, ∏ i, stateParity (rowState (f i)) = 1 →
      ∏ i, stateParity (colState (f i)) = 1 → lowDefect cP cQ f = 0 := by
    intro f hr hc
    have h := form_eq_zero_of_symmetric A hAform (prodVec fun i => rowState (f i))
      (prodVec fun i => colState (f i)) (prodVec_swap _ hr) (prodVec_swap _ hc)
    rw [hA, form_sum_smul] at h
    simp only [form_prodVec] at h
    rw [Finset.sum_eq_single f] at h
    · rw [if_pos ⟨rfl, rfl⟩] at h
      exact (mul_eq_zero.mp h).resolve_right (by norm_num)
    · intro g _ hg
      rw [if_neg, mul_zero]
      rintro ⟨e1, e2⟩
      exact hg (funext fun i => label_eq_of_states _ _ (congrFun e1 i) (congrFun e2 i))
    · intro hf
      exact absurd (Finset.mem_univ f) hf
  have hid' : ∀ f : Fin 6 → Fin 14, ∏ i, stateParity (rowState (f i)) = 1 →
      ∏ i, stateParity (colState (f i)) = 1 →
      (48 * 10125000 : ℝ) ^ 6 * (cP f).re + ∑ g, (48 * 10125000 : ℝ) ^ 6 * stringSign g *
        (cQ g).re / 8100 ^ 6 * ∏ i, (gammaB (f i) (g i) : ℝ) = lowFrameWeight f := by
    intro f hr hc
    have hre := congrArg Complex.re (ha f hr hc)
    simp only [lowDefect, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.re_sum, Complex.re_mul_ofReal, Complex.zero_re] at hre
    have hs : ∑ g, (48 * 10125000 : ℝ) ^ 6 * stringSign g * (cQ g).re / 8100 ^ 6 *
        ∏ i, (gammaB (f i) (g i) : ℝ) = (48 * 10125000 : ℝ) ^ 6 / 8100 ^ 6 *
          ∑ g, (cQ g).re * (stringSign g * ∏ i, (gammaB (f i) (g i) : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    rw [hs]
    linear_combination (-1 / 8100 ^ 6 : ℝ) * hre
  have hc' : ∀ (K : Type) [Fintype K] (ω : K → ℝ) (v : K → (Fin 6 → Fin 6) → ℝ),
      (∀ k, 0 ≤ ω k) → 0 ≤ ∑ f, (48 * 10125000 : ℝ) ^ 6 * (cP f).re * gramWeight ω v f := by
    intro K _ ω v hω
    have hk : ∀ k, 0 ≤ ∑ f, (cP f).re *
        (v k (fun i => rowState (f i)) * v k (fun i => colState (f i))) := by
      intro k
      have h0 := hP.dotProduct_mulVec_nonneg (fun s => gramVec (v k) (framePoint s))
      rw [← hcP, form_sum_smul] at h0
      have e : ∀ f, star (fun s => gramVec (v k) (framePoint s)) ⬝ᵥ
          (labelString framePoint f *ᵥ fun s => gramVec (v k) (framePoint s)) =
          stringForm f (gramVec (v k)) := fun f => form_labelString_framePoint f _
      simp only [e, stringForm_gramVec] at h0
      have h1 := (Complex.nonneg_iff.mp h0).1
      simp only [Complex.re_sum, Complex.re_mul_ofReal] at h1
      have h2 : ∑ f, (cP f).re * ((388800 : ℝ) ^ 6 *
          (v k (fun i => rowState (f i)) * v k (fun i => colState (f i)))) =
          (388800 : ℝ) ^ 6 * ∑ f, (cP f).re *
            (v k (fun i => rowState (f i)) * v k (fun i => colState (f i))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [h2] at h1
      exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h1
    have e : ∑ f, (48 * 10125000 : ℝ) ^ 6 * (cP f).re * gramWeight ω v f =
        ∑ k, ω k * ((48 * 10125000 : ℝ) ^ 6 * ∑ f, (cP f).re *
          (v k (fun i => rowState (f i)) * v k (fun i => colState (f i)))) := by
      simp only [gramWeight, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f _ => by ring
    rw [e]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hω k) (mul_nonneg (by positivity) (hk k))
  have hd' : ∀ (K : Type) [Fintype K] (ω : K → ℝ) (v : K → (Fin 6 → Fin 6) → ℝ),
      (∀ k, 0 ≤ ω k) → 0 ≤ ∑ g, (48 * 10125000 : ℝ) ^ 6 * stringSign g * (cQ g).re / 8100 ^ 6 *
        gramWeight ω v g := by
    intro K _ ω v hω
    set w : K → (Fin 6 → Fin 6) → ℝ := fun k ρ => v k ρ * ∏ i, (stateSign (ρ i) : ℝ) with hw
    have hk : ∀ k, 0 ≤ ∑ g, (cQ g).re *
        (w k (fun i => rowState (g i)) * w k (fun i => colState (g i))) := by
      intro k
      have h0 := hQ.dotProduct_mulVec_nonneg (fun s => gramVec (w k) (framePointB s))
      rw [← hcQ, form_sum_smul] at h0
      have e : ∀ g, star (fun s => gramVec (w k) (framePointB s)) ⬝ᵥ
          (labelString framePointB g *ᵥ fun s => gramVec (w k) (framePointB s)) =
          stringForm g (gramVec (w k)) := fun g => form_labelString_framePointB g _
      simp only [e, stringForm_gramVec] at h0
      have h1 := (Complex.nonneg_iff.mp h0).1
      simp only [Complex.re_sum, Complex.re_mul_ofReal] at h1
      have h2 : ∑ g, (cQ g).re * ((388800 : ℝ) ^ 6 *
          (w k (fun i => rowState (g i)) * w k (fun i => colState (g i)))) =
          (388800 : ℝ) ^ 6 * ∑ g, (cQ g).re *
            (w k (fun i => rowState (g i)) * w k (fun i => colState (g i))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      rw [h2] at h1
      exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h1
    have e : ∑ g, (48 * 10125000 : ℝ) ^ 6 * stringSign g * (cQ g).re / 8100 ^ 6 *
        gramWeight ω v g = ∑ k, ω k * ((48 * 10125000 : ℝ) ^ 6 / 8100 ^ 6 * ∑ g, (cQ g).re *
          (w k (fun i => rowState (g i)) * w k (fun i => colState (g i)))) := by
      simp only [gramWeight, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g _ => ?_
      simp only [hw, stringSign, Finset.prod_mul_distrib]
      ring
    rw [e]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hω k) (mul_nonneg (by positivity) (hk k))
  exact labelDual_six (fun f => (48 * 10125000 : ℝ) ^ 6 * (cP f).re)
    (fun g => (48 * 10125000 : ℝ) ^ 6 * stringSign g * (cQ g).re / 8100 ^ 6) hc' hd' hid'

/-- No second-level certificate for `m ≥ 6` uses of `D_p` with `0 ≤ p ≤ 23/100`: the second
level passes down in `m` and up in `p` (`levelTwoSOS_depolarizing_of_le_of_le`). -/
theorem not_levelTwoSOS_depolarizing_of_le {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 23 / 100) {m : ℕ}
    (hm : 6 ≤ m) : ¬ LevelTwoSOS (krausPow (depolarizing p) m) := fun h =>
  not_levelTwoSOS_depolarizing_six
    (levelTwoSOS_depolarizing_of_le_of_le h0 hp (by norm_num) hm h)

end Infeasible

end DepolarizingThreshold
