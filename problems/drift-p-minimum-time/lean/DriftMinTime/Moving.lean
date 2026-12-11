import DriftMinTime.Ray

set_option autoImplicit false

/-!
# A sub-Riemannian bound for the system without drift

Write a unit quaternion as `Y = z + w j` with `z = Y.re + Y.imI i` and put `θ(Y) = arccos ‖z‖` (the
angle from `Y` to the diagonal circle `K`) and `ψ(Y) = Im z / ‖z‖`. Along a trajectory of
`Y' = Y u`, `u ∈ p`, `‖u‖ ≤ 1`:

* `θ` moves by at most the elapsed time (the length bound and the triangle inequality for angles);
* `|ψ'| ≤ ‖w‖ / ‖z‖ = tan θ`, because `z' = -w conj ζ` for `u = ζ j`.

Integrating `tan` against the two bounds `θ(Y s) ≤ s` and `θ(Y s) ≤ θ_f + T - s` gives
`|ψ(Y T)| ≤ log cos θ_f - 2 log cos ((T + θ_f) / 2)` (`abs_psi_end_le`).
-/

namespace DriftMinTime

open Set Real InnerProductGeometry NormedSpace Filter Topology
open scoped Quaternion

/-- `‖z‖` for `Y = z + w j`. -/
noncomputable def zAbs (Y : ℍ) : ℝ := √(Y.re ^ 2 + Y.imI ^ 2)

/-- The angle from a unit quaternion to the diagonal circle. -/
noncomputable def theta (Y : ℍ) : ℝ := arccos (zAbs Y)

/-- `Im z / ‖z‖`, the sine of the argument of `z`. -/
noncomputable def psi (Y : ℍ) : ℝ := Y.imI / zAbs Y

theorem inner_eq_coords (p q : ℍ) :
    inner ℝ p q = p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
  rw [Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

theorem angle_eq_arccos_inner {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    angle p q = arccos (inner ℝ p q) := by
  rw [angle, hp, hq, mul_one, div_one]

theorem zAbs_sq (Y : ℍ) : zAbs Y ^ 2 = Y.re ^ 2 + Y.imI ^ 2 := Real.sq_sqrt (by positivity)

theorem zAbs_nonneg (Y : ℍ) : 0 ≤ zAbs Y := Real.sqrt_nonneg _

theorem le_sqrt_of_sq_le' {x y : ℝ} (h : x ^ 2 ≤ y) : x ≤ √y :=
  (le_abs_self x).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)

theorem w_sq_of_unit {Y : ℍ} (hY : ‖Y‖ = 1) : Y.imJ ^ 2 + Y.imK ^ 2 = 1 - zAbs Y ^ 2 := by
  have := norm_sq_eq Y; rw [hY, zAbs_sq] at *; linarith

theorem zAbs_le_one {Y : ℍ} (hY : ‖Y‖ = 1) : zAbs Y ≤ 1 := by
  have := w_sq_of_unit hY
  nlinarith [zAbs_nonneg Y, sq_nonneg Y.imJ, sq_nonneg Y.imK]

/-- `θ` is `1`-Lipschitz for the angle metric. -/
theorem theta_le_theta_add_angle {Y Y' : ℍ} (hY : ‖Y‖ = 1) (hY' : ‖Y'‖ = 1) :
    theta Y ≤ theta Y' + angle Y' Y := by
  rcases (zAbs_nonneg Y').eq_or_lt with h0 | hpos
  · have e : theta Y' = π / 2 := by rw [theta, ← h0, arccos_zero]
    have : theta Y ≤ π / 2 := arccos_le_pi_div_two.2 (zAbs_nonneg Y)
    rw [e]
    linarith [angle_nonneg Y' Y]
  · set r := zAbs Y' with hr
    have hr2 := zAbs_sq Y'
    rw [← hr] at hr2
    set c : ℍ := ⟨Y'.re / r, Y'.imI / r, 0, 0⟩ with hc_def
    have hc0 : c.re = Y'.re / r := rfl
    have hc1 : c.imI = Y'.imI / r := rfl
    have hc2 : c.imJ = 0 := rfl
    have hc3 : c.imK = 0 := rfl
    have hcsq : (Y'.re / r) ^ 2 + (Y'.imI / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hr2, div_self (by positivity)]
    have hc : ‖c‖ = 1 := by
      have h := norm_sq_eq c
      rw [hc0, hc1, hc2, hc3] at h
      have : ‖c‖ ^ 2 = 1 := by rw [h]; linarith
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [this, one_pow])
    have h1 : angle Y' c = theta Y' := by
      rw [angle_eq_arccos_inner hY' hc, inner_eq_coords, theta, hc0, hc1, hc2, hc3]
      congr 1
      field_simp
      linarith
    have h2 : theta Y ≤ angle Y c := by
      rw [angle_eq_arccos_inner hY hc, inner_eq_coords, theta, hc0, hc1, hc2, hc3]
      apply arccos_le_arccos
      rw [zAbs]
      apply le_sqrt_of_sq_le'
      nlinarith [sq_nonneg (Y.re * (Y'.imI / r) - Y.imI * (Y'.re / r))]
    have h3 := angle_le_angle_add_angle Y Y' c
    rw [angle_comm Y Y'] at h3
    linarith

theorem theta_one : theta 1 = 0 := by simp [theta, zAbs]

theorem psi_one : psi 1 = 0 := by simp [psi]

/-- Along a trajectory without drift, `θ (Y s) ≤ s` and `θ (Y s) ≤ θ (Y T) + (T - s)`. -/
theorem theta_traj_le {T : ℝ} {u Y : ℝ → ℍ} (h : IsTrajectory 0 T u Y) {s : ℝ}
    (hs : s ∈ Icc 0 T) : theta (Y s) ≤ s ∧ theta (Y s) ≤ theta (Y T) + (T - s) := by
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hsp : ∀ s ∈ Icc 0 T, ‖(0 : ℍ) + u s‖ ≤ 1 := fun s hs => by
    rw [zero_add]; exact h.control_norm s hs
  have hunit := h.norm_eq_one rfl
  constructor
  · have h1 := theta_le_theta_add_angle (hunit s hs) (hunit 0 ⟨le_rfl, hT⟩)
    have h2 := h.angle_le rfl hsp le_rfl hs.1 hs.2
    rw [h.start, theta_one] at h1
    rw [h.start] at h2
    linarith
  · have h1 := theta_le_theta_add_angle (hunit s hs) (hunit T ⟨hT, le_rfl⟩)
    have h2 := h.angle_le rfl hsp hs.1 hs.2 le_rfl
    rw [angle_comm] at h1
    linarith

/-- `cos m ≤ ‖z‖` when `θ ≤ m ≤ π`. -/
theorem cos_le_zAbs {Y : ℍ} (hY : ‖Y‖ = 1) {m : ℝ} (hm : theta Y ≤ m) (hmπ : m ≤ π) :
    Real.cos m ≤ zAbs Y := by
  have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hmπ hm
  rwa [cos_arccos (by linarith [zAbs_nonneg Y]) (zAbs_le_one hY)] at this

/-- `‖w‖ ‖u‖ / ‖z‖ ≤ tan m` when `θ ≤ m < π / 2`. -/
theorem w_div_le_tan {Y : ℍ} (hY : ‖Y‖ = 1) {m N : ℝ} (hm : theta Y ≤ m) (hm0 : 0 ≤ m)
    (hmπ : m < π / 2) (_hN0 : 0 ≤ N) (hN : N ≤ 1) :
    √(Y.imJ ^ 2 + Y.imK ^ 2) * N / zAbs Y ≤ Real.sin m / Real.cos m := by
  have hcos : 0 < Real.cos m := cos_pos_of_mem_Ioo ⟨by linarith, hmπ⟩
  have hsin : 0 ≤ Real.sin m := sin_nonneg_of_nonneg_of_le_pi hm0 (by linarith)
  have hr := cos_le_zAbs hY hm (by linarith)
  have hrpos : 0 < zAbs Y := hcos.trans_le hr
  have hW : √(Y.imJ ^ 2 + Y.imK ^ 2) ≤ Real.sin m := by
    rw [w_sq_of_unit hY]
    apply Real.sqrt_le_iff.2 ⟨hsin, _⟩
    nlinarith [sin_sq_add_cos_sq m]
  have hWN : √(Y.imJ ^ 2 + Y.imK ^ 2) * N ≤ Real.sin m :=
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) hN).trans hW
  calc √(Y.imJ ^ 2 + Y.imK ^ 2) * N / zAbs Y ≤ Real.sin m / zAbs Y :=
        div_le_div_of_nonneg_right hWN hrpos.le
    _ ≤ Real.sin m / Real.cos m := div_le_div_of_nonneg_left hsin hcos hr

/-- The derivative of `ψ` along `Y' = Y V`. -/
noncomputable def psiD (q V : ℍ) : ℝ :=
  q.re * (q.re * (q.imJ * V.imK - q.imK * V.imJ) - q.imI * (-(q.imJ * V.imJ) - q.imK * V.imK)) /
    zAbs q ^ 3

theorem hasDerivWithinAt_inner_const (v : ℍ) {f : ℝ → ℍ} {f' : ℍ} {S : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt f f' S x) :
    HasDerivWithinAt (fun t => inner ℝ v (f t)) (inner ℝ v f') S x := by
  simpa using (hasDerivWithinAt_const x S v).inner (𝕜 := ℝ) h

/-- The imaginary unit `i`. -/
def qi : ℍ := ⟨0, 1, 0, 0⟩

theorem inner_one_eq (q : ℍ) : inner ℝ (1 : ℍ) q = q.re := by
  rw [inner_eq_coords, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one]; ring

theorem inner_qi_eq (q : ℍ) : inner ℝ qi q = q.imI := by
  rw [inner_eq_coords, show qi.re = 0 from rfl, show qi.imI = 1 from rfl,
    show qi.imJ = 0 from rfl, show qi.imK = 0 from rfl]; ring

theorem psi_hasDerivWithinAt {Y : ℝ → ℍ} {V : ℍ} {S : Set ℝ} {s : ℝ}
    (hY : HasDerivWithinAt Y (Y s * V) S s) (hV : V ∈ pSpace) (hr : 0 < zAbs (Y s)) :
    HasDerivWithinAt (fun t => psi (Y t)) (psiD (Y s) V) S s := by
  have hre : HasDerivWithinAt (fun t => (Y t).re) (-((Y s).imJ * V.imJ) - (Y s).imK * V.imK)
      S s := by
    have := hasDerivWithinAt_inner_const 1 hY
    simp only [inner_one_eq] at this
    convert this using 1
    rw [Quaternion.re_mul, hV.1, hV.2]; ring
  have hiI : HasDerivWithinAt (fun t => (Y t).imI) ((Y s).imJ * V.imK - (Y s).imK * V.imJ)
      S s := by
    have := hasDerivWithinAt_inner_const qi hY
    simp only [inner_qi_eq] at this
    convert this using 1
    rw [Quaternion.imI_mul, hV.1, hV.2]; ring
  have hq : HasDerivWithinAt (fun t => (Y t).re ^ 2 + (Y t).imI ^ 2)
      (2 * (Y s).re * (-((Y s).imJ * V.imJ) - (Y s).imK * V.imK) +
        2 * (Y s).imI * ((Y s).imJ * V.imK - (Y s).imK * V.imJ)) S s :=
    ((hre.pow 2).add (hiI.pow 2)).congr_deriv (by simp)
  have hne : (Y s).re ^ 2 + (Y s).imI ^ 2 ≠ 0 := by
    have := zAbs_sq (Y s); nlinarith
  have hsq := hq.sqrt hne
  have hdiv := hiI.div hsq (by exact hr.ne')
  have hr2 : √((Y s).re ^ 2 + (Y s).imI ^ 2) ^ 2 = (Y s).re ^ 2 + (Y s).imI ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hrne : √((Y s).re ^ 2 + (Y s).imI ^ 2) ≠ 0 := hr.ne'
  refine hdiv.congr_deriv ?_
  simp only [psiD, zAbs]
  set r := √((Y s).re ^ 2 + (Y s).imI ^ 2)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  rw [hr2]
  ring

theorem abs_psiD_le {q V : ℍ} (hV : V ∈ pSpace) (hr : 0 < zAbs q) :
    |psiD q V| ≤ √(q.imJ ^ 2 + q.imK ^ 2) * ‖V‖ / zAbs q := by
  have hr2 := zAbs_sq q
  have hN := norm_sq_eq V
  rw [hV.1, hV.2] at hN
  set x := q.re; set y := q.imI; set J := q.imJ; set K := q.imK; set a := V.imJ; set b := V.imK
  set r := zAbs q
  set c := x * (J * b - K * a) - y * (-(J * a) - K * b)
  have hW2 : √(J ^ 2 + K ^ 2) ^ 2 = J ^ 2 + K ^ 2 := Real.sq_sqrt (by positivity)
  have hc : |c| ≤ r * (√(J ^ 2 + K ^ 2) * ‖V‖) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_iff.2 ⟨by positivity, _⟩
    have : c ^ 2 ≤ r ^ 2 * ((J ^ 2 + K ^ 2) * (a ^ 2 + b ^ 2)) := by
      rw [hr2]
      nlinarith [sq_nonneg (x * (-(J * a) - K * b) + y * (J * b - K * a))]
    calc c ^ 2 ≤ r ^ 2 * ((J ^ 2 + K ^ 2) * (a ^ 2 + b ^ 2)) := this
      _ = (r * (√(J ^ 2 + K ^ 2) * ‖V‖)) ^ 2 := by rw [mul_pow, mul_pow, hW2, hN]; ring
  have hx : |x| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  rw [psiD, abs_div, abs_mul, abs_of_pos (pow_pos hr 3), div_le_div_iff₀ (pow_pos hr 3) hr]
  calc |x| * |c| * r ≤ r * (r * (√(J ^ 2 + K ^ 2) * ‖V‖)) * r := by gcongr
    _ = √(J ^ 2 + K ^ 2) * ‖V‖ * r ^ 3 := by ring

/-- The fencing step: `|f b - f a| ≤ g b - g a` when `|f'| ≤ g'`. -/
theorem abs_sub_le_of_deriv {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ x ∈ Ico a b, HasDerivWithinAt g (g' x) (Ici x) x)
    (hb : ∀ x ∈ Ico a b, |f' x| ≤ g' x) : |f b - f a| ≤ g b - g a := by
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun x => f x - f a)
    (B := fun x => g x - g a) (hf.sub continuousOn_const) (fun x hx => (hf' x hx).sub_const _)
    (by simp) (hg.sub continuousOn_const) (fun x hx => (hg' x hx).sub_const _)
    (fun x hx => by simpa using hb x hx) (right_mem_Icc.2 hab)
  simpa using this

/-- The bound for `ψ` at the end of a trajectory without drift. -/
theorem abs_psi_end_le {T θf : ℝ} {u Y : ℝ → ℍ} (h : IsTrajectory 0 T u Y) (hθf0 : 0 ≤ θf)
    (hθfT : θf ≤ T) (hθ : theta (Y T) ≤ θf) (hM : (T + θf) / 2 < π / 2) :
    |psi (Y T)| ≤ Real.log (Real.cos θf) - 2 * Real.log (Real.cos ((T + θf) / 2)) := by
  set M := (T + θf) / 2 with hM_def
  have hT : 0 ≤ T := hθf0.trans hθfT
  have hM0 : 0 ≤ M := by rw [hM_def]; linarith
  have hMT : M ≤ T := by rw [hM_def]; linarith
  have hunit := h.norm_eq_one rfl
  have hθM : ∀ s ∈ Icc 0 T, theta (Y s) ≤ M := by
    intro s hs
    obtain ⟨h1, h2⟩ := theta_traj_le h hs
    rcases le_total s M with hsM | hsM
    · linarith
    · rw [hM_def] at hsM ⊢; linarith
  have hcosM : 0 < Real.cos M := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hM⟩
  have hrpos : ∀ s ∈ Icc 0 T, 0 < zAbs (Y s) := fun s hs =>
    hcosM.trans_le (cos_le_zAbs (hunit s hs) (hθM s hs) (by linarith [Real.pi_pos]))
  have hYc := h.continuousOn
  have hpsic : ContinuousOn (fun t => psi (Y t)) (Icc 0 T) := by
    apply ContinuousOn.div (Quaternion.continuous_imI.comp_continuousOn hYc)
    · exact ((((Quaternion.continuous_re.comp_continuousOn hYc).pow 2).add
        ((Quaternion.continuous_imI.comp_continuousOn hYc).pow 2))).sqrt
    · exact fun s hs => (hrpos s hs).ne'
  have hder : ∀ x ∈ Ico 0 T,
      HasDerivWithinAt (fun t => psi (Y t)) (psiD (Y x) (u x)) (Ici x) x := by
    intro x hx
    have hx' : x ∈ Icc 0 T := ⟨hx.1, hx.2.le⟩
    have := hasDerivWithinAt_Ici_of_Icc hx (h.ode x hx')
    rw [zero_add] at this
    exact psi_hasDerivWithinAt this (h.control_mem x hx') (hrpos x hx')
  have hbd : ∀ x ∈ Icc 0 T, ∀ m, theta (Y x) ≤ m → 0 ≤ m → m < π / 2 →
      |psiD (Y x) (u x)| ≤ Real.sin m / Real.cos m := fun x hx m hm hm0 hmπ =>
    (abs_psiD_le (h.control_mem x hx) (hrpos x hx)).trans
      (w_div_le_tan (hunit x hx) hm hm0 hmπ (norm_nonneg _) (h.control_norm x hx))
  -- first segment `[0, M]`
  have hseg1 : |psi (Y M) - psi (Y 0)| ≤ -Real.log (Real.cos M) - -Real.log (Real.cos 0) := by
    refine abs_sub_le_of_deriv (f' := fun x => psiD (Y x) (u x))
      (g := fun x => -Real.log (Real.cos x)) (g' := fun x => Real.sin x / Real.cos x) hM0
      (hpsic.mono (Icc_subset_Icc_right hMT)) (fun x hx => hder x ⟨hx.1, hx.2.trans_le hMT⟩)
      ?_ ?_ ?_
    · refine ContinuousOn.neg (ContinuousOn.log Real.continuous_cos.continuousOn ?_)
      intro x hx
      exact (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩).ne'
    · intro x hx
      have hc : Real.cos x ≠ 0 :=
        (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩).ne'
      have := ((Real.hasDerivAt_cos x).log hc).neg
      refine (this.congr_deriv ?_).hasDerivWithinAt
      ring
    · intro x hx
      exact hbd x ⟨hx.1, hx.2.le.trans hMT⟩ x (theta_traj_le h ⟨hx.1, hx.2.le.trans hMT⟩).1
        hx.1 (by linarith [hx.2])
  -- second segment `[M, T]`
  have hseg2 : |psi (Y T) - psi (Y M)| ≤
      Real.log (Real.cos (T - T + θf)) - Real.log (Real.cos (T - M + θf)) := by
    have hcpos : ∀ x ∈ Icc M T, 0 < Real.cos (T - x + θf) := fun x hx =>
      cos_pos_of_mem_Ioo ⟨by linarith [hx.2, Real.pi_pos], by rw [hM_def] at hx; linarith [hx.1]⟩
    refine abs_sub_le_of_deriv (f' := fun x => psiD (Y x) (u x))
      (g := fun x => Real.log (Real.cos (T - x + θf)))
      (g' := fun x => Real.sin (T - x + θf) / Real.cos (T - x + θf)) hMT
      (hpsic.mono (Icc_subset_Icc_left hM0)) (fun x hx => hder x ⟨hM0.trans hx.1, hx.2⟩)
      ?_ ?_ ?_
    · refine ContinuousOn.log (Real.continuous_cos.comp_continuousOn ?_) ?_
      · exact ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
      · exact fun x hx => (hcpos x hx).ne'
    · intro x hx
      have hc := (hcpos x ⟨hx.1, hx.2.le⟩).ne'
      have hlin : HasDerivAt (fun s => T - s + θf) (-1) x := by
        simpa using ((hasDerivAt_id x).const_sub T).add_const θf
      have := ((Real.hasDerivAt_cos (T - x + θf)).comp x hlin).log
        (show (Real.cos ∘ fun s => T - s + θf) x ≠ 0 from hc)
      refine (this.congr_deriv ?_).hasDerivWithinAt
      simp only [Function.comp_apply]
      ring
    · intro x hx
      have hx' : x ∈ Icc 0 T := ⟨hM0.trans hx.1, hx.2.le⟩
      refine hbd x hx' _ ?_ (by linarith [hx.2]) ?_
      · linarith [(theta_traj_le h hx').2]
      · linarith [hx.1, hM, hM_def]
  rw [h.start, psi_one, sub_zero, Real.cos_zero, Real.log_one, neg_zero, sub_zero] at hseg1
  rw [show T - T + θf = θf by ring, show T - M + θf = M by rw [hM_def]; ring] at hseg2
  calc |psi (Y T)| = |psi (Y M) + (psi (Y T) - psi (Y M))| := by ring_nf
    _ ≤ |psi (Y M)| + |psi (Y T) - psi (Y M)| := abs_add_le _ _
    _ ≤ _ := by linarith

end DriftMinTime
