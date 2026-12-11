import NuclearBiasDimension.FlowOde

set_option autoImplicit false

/-!
# Stability of the degenerate point of the counterexample

The block system `(a, b, d, w)` of the counterexample in dimension three near `(1, 0, 0, 0)`.
With `r = w - d`, `p = 1 - a - 3 b`, `q = d - b`, the function
`Λ = d + w + |r| + √(p² + q²) / 6` decreases and controls the length of the trajectory.
-/

namespace NuclearBiasDimension

open Filter Topology Set

/-- The block system of the counterexample on `[0, ∞)`, with `d, w ≥ 0`. -/
structure BlockFlow (a b d w : ℝ → ℝ) : Prop where
  da : ∀ t, 0 ≤ t → HasDerivWithinAt a (2 * ((1 - a t - 3 * b t) * a t +
    (3 * (1 - a t - 3 * b t) + (d t - b t)) / 2 * b t)) (Ici 0) t
  db : ∀ t, 0 ≤ t → HasDerivWithinAt b ((1 - a t - 3 * b t) * b t +
    (3 * (1 - a t - 3 * b t) + (d t - b t)) / 2 * (a t + d t) +
    ((w t - d t) - (d t - b t)) * b t) (Ici 0) t
  dd : ∀ t, 0 ≤ t → HasDerivWithinAt d (2 * ((3 * (1 - a t - 3 * b t) + (d t - b t)) / 2 * b t +
    ((w t - d t) - (d t - b t)) * d t)) (Ici 0) t
  dw : ∀ t, 0 ≤ t → HasDerivWithinAt w (-2 * (w t - d t) * w t) (Ici 0) t
  d_nonneg : ∀ t, 0 ≤ t → 0 ≤ d t
  w_nonneg : ∀ t, 0 ≤ t → 0 ≤ w t

/-! ## Pointwise estimates -/

theorem mul_bounds {x z X Z : ℝ} (hx : |x| ≤ X) (hz : |z| ≤ Z) :
    -(X * Z) ≤ x * z ∧ x * z ≤ X * Z := by
  rw [← abs_le, abs_mul]
  exact mul_le_mul hx hz (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Smallness at one time: `ρ = √(p² + q²)`. -/
structure Small (p q r b d S ρ σ : ℝ) : Prop where
  hρ : ρ ^ 2 = p ^ 2 + q ^ 2
  hρ0 : 0 ≤ ρ
  hb : b = d - q
  hd : 0 ≤ d
  hdS : d ≤ S
  hr : |r| ≤ S
  hS : S + ρ ≤ σ

section Pointwise

variable {p q r b d S ρ σ : ℝ}

theorem Small.p_le (h : Small p q r b d S ρ σ) : |p| ≤ ρ :=
  abs_le_of_sq_le_sq (by rw [h.hρ]; nlinarith [sq_nonneg q]) h.hρ0

theorem Small.q_le (h : Small p q r b d S ρ σ) : |q| ≤ ρ :=
  abs_le_of_sq_le_sq (by rw [h.hρ]; nlinarith [sq_nonneg p]) h.hρ0

theorem Small.m_le (h : Small p q r b d S ρ σ) : |(3 * p + q) / 2| ≤ 2 * ρ := by
  have h1 := abs_le.1 h.p_le
  have h2 := abs_le.1 h.q_le
  rw [abs_le]
  constructor <;> linarith

theorem Small.S_nonneg (h : Small p q r b d S ρ σ) : 0 ≤ S := h.hd.trans h.hdS

theorem Small.b_le (h : Small p q r b d S ρ σ) : |b| ≤ S + ρ := by
  have h2 := abs_le.1 h.q_le
  rw [h.hb, abs_le]
  constructor <;> linarith [h.hd, h.hdS, h.S_nonneg]

theorem Small.b_le' (h : Small p q r b d S ρ σ) : |b| ≤ σ := h.b_le.trans h.hS

theorem Small.d_le (h : Small p q r b d S ρ σ) : |d| ≤ σ := by
  rw [abs_of_nonneg h.hd]
  linarith [h.hdS, h.hS, h.hρ0]

theorem Small.r_le (h : Small p q r b d S ρ σ) : |r| ≤ σ := by
  linarith [h.hr, h.hS, h.hρ0]

theorem Small.p_le' (h : Small p q r b d S ρ σ) : |p| ≤ σ := by
  linarith [h.p_le, h.hS, h.S_nonneg]

theorem Small.rd_le (h : Small p q r b d S ρ σ) : -(|r| * S) ≤ r * d ∧ r * d ≤ |r| * S :=
  mul_bounds le_rfl (by rw [abs_of_nonneg h.hd]; exact h.hdS)

theorem Small.rq_le (h : Small p q r b d S ρ σ) : -(ρ * σ) ≤ r * q ∧ r * q ≤ ρ * σ := by
  have h1 := mul_bounds h.q_le h.r_le
  rwa [mul_comm q r] at h1

/-- The main inequality for `p² + q²`. -/
theorem Small.main (h : Small p q r b d S ρ σ) {a p' q' : ℝ} (ha : a = 1 - p - 3 * b)
    (hp' : p' = -(2 * (p * a + (3 * p + q) / 2 * b)) -
      3 * (p * b + (3 * p + q) / 2 * (a + d) + (r - q) * b))
    (hq' : q' = 2 * ((3 * p + q) / 2 * b + (r - q) * d) -
      (p * b + (3 * p + q) / 2 * (a + d) + (r - q) * b)) :
    p * p' + q * q' ≤ -ρ ^ 2 / 8 + ρ * (4 * (|r| * S) + 56 * (ρ * σ)) := by
  have hpb := mul_bounds h.p_le h.b_le'
  have hpp := mul_bounds h.p_le h.p_le'
  have hqb := mul_bounds h.q_le h.b_le'
  have hqd := mul_bounds h.q_le h.d_le
  have hmb := mul_bounds h.m_le h.b_le'
  have hmp := mul_bounds h.m_le h.p_le'
  have hmd := mul_bounds h.m_le h.d_le
  have hrd := h.rd_le
  have hrq := h.rq_le
  have hrb : r * b = r * d - r * q := by rw [h.hb]; ring
  set M := (3 * p + q) / 2 with hM
  set e₁ := p' + 13 / 2 * p + 3 / 2 * q with he₁
  set e₂ := q' + 3 / 2 * p + 1 / 2 * q with he₂
  have h1 : e₁ = 2 * (p * p) + 3 * (p * b) + 7 * (M * b) + 3 * (M * p) - 3 * (M * d) -
      3 * (r * b) + 3 * (q * b) := by
    rw [he₁, hp', ha, hM]
    ring
  have h2 : e₂ = 5 * (M * b) + 2 * (r * d) - 2 * (q * d) - p * b + M * p - M * d - r * b +
      q * b := by
    rw [he₂, hq', ha, hM]
    ring
  rw [hrb] at h1 h2
  have h3 : |e₁| ≤ 3 * (|r| * S) + 37 * (ρ * σ) := by
    rw [abs_le, h1]
    constructor <;> linarith
  have h4 : |e₂| ≤ |r| * S + 19 * (ρ * σ) := by
    rw [abs_le, h2]
    constructor <;> linarith
  have h5 := (mul_bounds h.p_le h3).2
  have h6 := (mul_bounds h.q_le h4).2
  have h7 : p * p' + q * q' = p * e₁ + q * e₂ - (13 / 2 * p ^ 2 + 3 * p * q + 1 / 2 * q ^ 2) := by
    rw [he₁, he₂]
    ring
  have h8 : ρ ^ 2 / 8 ≤ 13 / 2 * p ^ 2 + 3 * p * q + 1 / 2 * q ^ 2 := by
    rw [h.hρ]
    nlinarith [sq_nonneg (4 * p + q), sq_nonneg (p), sq_nonneg (17 * p + 4 * q)]
  rw [h7]
  linarith

end Pointwise

/-- The smoothed absolute value. -/
theorem smooth_bounds {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    0 < √(ρ ^ 2 + ε ^ 2) ∧ ρ ≤ √(ρ ^ 2 + ε ^ 2) ∧ ε ≤ √(ρ ^ 2 + ε ^ 2) ∧
      √(ρ ^ 2 + ε ^ 2) ≤ ρ + ε ∧ √(ρ ^ 2 + ε ^ 2) ^ 2 = ρ ^ 2 + ε ^ 2 := by
  have h0 : 0 < ρ ^ 2 + ε ^ 2 := by positivity
  refine ⟨Real.sqrt_pos.2 h0, Real.le_sqrt_of_sq_le (by nlinarith), Real.le_sqrt_of_sq_le
    (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg hρ hε.le]⟩,
    Real.sq_sqrt h0.le⟩

/-- The derivative of the smoothed absolute value. -/
theorem smooth_div {ρ ε c u v : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hv : v ≤ -c * ρ ^ 2 + ρ * u) : v / √(ρ ^ 2 + ε ^ 2) ≤ -c * ρ + c * ε + u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := smooth_bounds hρ hε
  set h := √(ρ ^ 2 + ε ^ 2)
  rw [div_le_iff₀ h1]
  have h6 : ρ * u ≤ u * h := by nlinarith
  have h7 : -c * ρ ^ 2 ≤ (-c * ρ + c * ε) * h := by
    have h8 : ρ * h - ε * h ≤ ρ ^ 2 := by nlinarith
    nlinarith
  linarith

theorem sq_smooth {f : ℝ → ℝ} {D c x : ℝ} {s : Set ℝ} (h : HasDerivWithinAt f D s x) :
    HasDerivWithinAt (fun x => |f x| ^ 2 + c) (D * f x + f x * D) s x := by
  have h1 : (fun x => |f x| ^ 2 + c) = fun x => (f * f) x + c := by
    funext v
    rw [sq_abs, Pi.mul_apply, pow_two]
  rw [h1]
  exact (h.mul h).add_const c

/-! ## The Lyapunov function -/

section Lyapunov

variable {a b d w : ℝ → ℝ}

/-- `√(p² + q²)`. -/
noncomputable def rhoF (a b d : ℝ → ℝ) (t : ℝ) : ℝ :=
  √((1 - a t - 3 * b t) ^ 2 + (d t - b t) ^ 2)

/-- The Lyapunov function. -/
noncomputable def lyap (a b d w : ℝ → ℝ) (t : ℝ) : ℝ :=
  d t + w t + |w t - d t| + rhoF a b d t / 6

theorem rhoF_nonneg (t : ℝ) : 0 ≤ rhoF a b d t := Real.sqrt_nonneg _

theorem rhoF_sq (t : ℝ) : rhoF a b d t ^ 2 = (1 - a t - 3 * b t) ^ 2 + (d t - b t) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem BlockFlow.small (h : BlockFlow a b d w) {t : ℝ} (ht : 0 ≤ t)
    (hs : d t + w t + rhoF a b d t ≤ 1 / 1536) :
    Small (1 - a t - 3 * b t) (d t - b t) (w t - d t) (b t) (d t) (d t + w t) (rhoF a b d t)
      (1 / 1536) where
  hρ := rhoF_sq t
  hρ0 := rhoF_nonneg t
  hb := by ring
  hd := h.d_nonneg t ht
  hdS := by linarith [h.w_nonneg t ht]
  hr := by
    rw [abs_le]
    constructor <;> linarith [h.w_nonneg t ht, h.d_nonneg t ht]
  hS := hs

/-- The Lyapunov function dominates every function that moves slower than the dissipation. -/
theorem BlockFlow.dissip (h : BlockFlow a b d w) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t)
    (hs : ∀ x ∈ Icc s t, d x + w x + rhoF a b d x ≤ 1 / 1536) {z z' : ℝ → ℝ}
    (hz : ∀ x ∈ Icc s t, HasDerivWithinAt z (z' x) (Ici 0) x)
    (hz' : ∀ x ∈ Icc s t, z' x ≤ 2000 * (|w x - d x| * (d x + w x) + rhoF a b d x / 200)) :
    z t + 2000 * lyap a b d w t ≤ z s + 2000 * lyap a b d w s := by
  have key : ∀ ε : ℝ, 0 < ε → z t + 2000 * lyap a b d w t ≤
      z s + 2000 * (lyap a b d w s + 2 * ε) + 6000 * ε * (t - s) := fun ε hε => by
    set L : ℝ → ℝ := fun x => d x + w x + √(|w x - d x| ^ 2 + ε ^ 2) +
      √(rhoF a b d x ^ 2 + ε ^ 2) / 6 with hL
    have hL1 : ∀ x, lyap a b d w x ≤ L x := fun x => by
      have h1 := (smooth_bounds (abs_nonneg (w x - d x)) hε).2.1
      have h2 := (smooth_bounds (rhoF_nonneg (a := a) (b := b) (d := d) x) hε).2.1
      simp only [hL, lyap]
      linarith
    have hL2 : ∀ x, L x ≤ lyap a b d w x + 2 * ε := fun x => by
      have h1 := (smooth_bounds (abs_nonneg (w x - d x)) hε).2.2.2.1
      have h2 := (smooth_bounds (rhoF_nonneg (a := a) (b := b) (d := d) x) hε).2.2.2.1
      simp only [hL, lyap]
      linarith
    have hd : ∀ x ∈ Icc s t, ∃ L', HasDerivWithinAt L L' (Ici 0) x ∧
        L' ≤ -(|w x - d x| * (d x + w x) + rhoF a b d x / 200) + 3 * ε := fun x hx => by
      have hx0 := hs0.trans hx.1
      have hsm := h.small hx0 (hs x hx)
      have hdp : HasDerivWithinAt (fun x => 1 - a x - 3 * b x) _ (Ici 0) x :=
        ((h.da x hx0).const_sub 1).sub ((h.db x hx0).const_mul 3)
      have hdq : HasDerivWithinAt (fun x => d x - b x) _ (Ici 0) x :=
        (h.dd x hx0).sub (h.db x hx0)
      have hdr : HasDerivWithinAt (fun x => w x - d x) _ (Ici 0) x :=
        (h.dw x hx0).sub (h.dd x hx0)
      have hr2 := sq_smooth (c := ε ^ 2) hdr
      have hρ2 : HasDerivWithinAt (fun x => rhoF a b d x ^ 2 + ε ^ 2) _ (Ici 0) x :=
        (((hdp.mul hdp).add (hdq.mul hdq)).add_const (ε ^ 2)).congr_of_mem (fun v _ => by
          rw [rhoF_sq]
          simp only [Pi.add_apply, Pi.mul_apply, pow_two]) hx0
      have hpr : |w x - d x| ^ 2 + ε ^ 2 ≠ 0 := by positivity
      have hpρ : rhoF a b d x ^ 2 + ε ^ 2 ≠ 0 := by positivity
      refine ⟨_, (((h.dd x hx0).add (h.dw x hx0)).add (hr2.sqrt hpr)).add
        ((hρ2.sqrt hpρ).div_const 6), ?_⟩
      have hmain := hsm.main (a := a x) (by ring) rfl rfl
      have hmb := mul_bounds hsm.m_le hsm.b_le'
      have hqd := mul_bounds hsm.q_le hsm.d_le
      set p := 1 - a x - 3 * b x with hp
      set q := d x - b x with hq
      set r := w x - d x with hr
      set ρ := rhoF a b d x with hρ
      set S := d x + w x with hS
      have hS0 : 0 ≤ S := hsm.S_nonneg
      have hρ0 : 0 ≤ ρ := hsm.hρ0
      have hSρ : S + ρ ≤ 1 / 1536 := hsm.hS
      have hrS : 0 ≤ |r| * S := by positivity
      have e1 := smooth_div (c := 1 / 8) (u := 4 * (|r| * S) + 56 * (ρ * (1 / 1536))) hρ0 hε
        (by norm_num) (by positivity) (hmain.trans (le_of_eq (by ring)))
      have hrr : r * (-2 * r * w x - 2 * ((3 * p + q) / 2 * b x + (r - q) * d x)) ≤
          -(2 * S) * |r| ^ 2 + |r| * (6 * (ρ * (1 / 1536))) := by
        have h1 : |-2 * ((3 * p + q) / 2 * b x) + 2 * (q * d x)| ≤ 6 * (ρ * (1 / 1536)) := by
          rw [abs_le]
          constructor <;> linarith [hmb.1, hmb.2, hqd.1, hqd.2]
        have h2 := (mul_bounds (le_refl |r|) h1).2
        have h3 : r * (-2 * r * w x - 2 * ((3 * p + q) / 2 * b x + (r - q) * d x)) =
            -(2 * S) * |r| ^ 2 +
              r * (-2 * ((3 * p + q) / 2 * b x) + 2 * (q * d x)) := by
          rw [sq_abs, hS]
          ring
        rw [h3]
        linarith
      have e2 := smooth_div (c := 2 * S) (u := 6 * (ρ * (1 / 1536))) (abs_nonneg r) hε
        (by positivity) (by positivity) hrr
      have hSε : S * ε ≤ ε := by nlinarith
      have e3 : 2 * ((3 * p + q) / 2 * b x + (r - q) * d x) + -2 * r * w x ≤
          6 * (ρ * (1 / 1536)) := by
        have h1 : 2 * ((3 * p + q) / 2 * b x + (r - q) * d x) + -2 * r * w x =
            2 * ((3 * p + q) / 2 * b x) - 2 * (q * d x) - 2 * r ^ 2 := by
          rw [hr]
          ring
        rw [h1]
        nlinarith [sq_nonneg r, hmb.2, hqd.1]
      have e1' : ∀ v : ℝ, (v + v) / (2 * √(ρ ^ 2 + ε ^ 2)) = v / √(ρ ^ 2 + ε ^ 2) := fun v => by
        rw [← two_mul, mul_div_mul_left _ _ two_ne_zero]
      have e2' : ∀ v : ℝ, (v + v) / (2 * √(|r| ^ 2 + ε ^ 2)) = v / √(|r| ^ 2 + ε ^ 2) :=
        fun v => by rw [← two_mul, mul_div_mul_left _ _ two_ne_zero]
      refine le_trans (le_of_eq ?_) (show
        2 * ((3 * p + q) / 2 * b x + (r - q) * d x) + -2 * r * w x +
        r * (-2 * r * w x - 2 * ((3 * p + q) / 2 * b x + (r - q) * d x)) / √(|r| ^ 2 + ε ^ 2) +
        (p * (-(2 * (p * a x + (3 * p + q) / 2 * b x)) -
          3 * (p * b x + (3 * p + q) / 2 * (a x + d x) + (r - q) * b x)) +
        q * (2 * ((3 * p + q) / 2 * b x + (r - q) * d x) -
          (p * b x + (3 * p + q) / 2 * (a x + d x) + (r - q) * b x))) / √(ρ ^ 2 + ε ^ 2) / 6 ≤
          -(|r| * S + ρ / 200) + 3 * ε by linarith)
      rw [← e2', ← e1']
      ring
    choose! L' hL' hle using hd
    have h1 := image_le_of_deriv_right_le_deriv_boundary (a := s) (b := t)
      (f := fun x => z x + 2000 * L x) (f' := fun x => z' x + 2000 * L' x)
      (B := fun x => z s + 2000 * L s + 6000 * ε * (x - s)) (B' := fun _ => 6000 * ε)
      (fun x hx => ((hz x hx).add ((hL' x hx).const_mul 2000)).continuousWithinAt.mono
        fun r hr => hs0.trans hr.1)
      (fun x hx => ((hz x ⟨hx.1, hx.2.le⟩).add
        ((hL' x ⟨hx.1, hx.2.le⟩).const_mul 2000)).mono fun r hr => (hs0.trans hx.1).trans hr)
      (by simp) (by fun_prop) (fun x _ => by
        simpa using ((((hasDerivAt_id x).sub_const s).const_mul (6000 * ε)).const_add
          (z s + 2000 * L s)).hasDerivWithinAt)
      (fun x hx => by
        have h2 := hz' x ⟨hx.1, hx.2.le⟩
        have h3 := hle x ⟨hx.1, hx.2.le⟩
        linarith) ⟨hst, le_rfl⟩
    linarith [hL1 t, hL2 s]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < 4000 + 6000 * (t - s) := by linarith
  have h1 := key (ε / (4000 + 6000 * (t - s))) (by positivity)
  have h2 : ε / (4000 + 6000 * (t - s)) * (4000 + 6000 * (t - s)) = ε :=
    div_mul_cancel₀ _ hc.ne'
  linarith

end Lyapunov

end NuclearBiasDimension
