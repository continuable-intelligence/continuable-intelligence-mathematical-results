import RidgeDepthSeparation.Network
import RidgeDepthSeparation.NetworkInterp

set_option autoImplicit false

/-!
# A network of depth three for an oscillating radial function

The target is `x ↦ 1/2 + 1/2 sin (2 π M ‖x‖ ^ d)` on the unit ball of `ℝ^d`, `d ≥ 2`.
-/

namespace RidgeDepthSeparation

open Finset

/-- Networks of depth three with hidden layers indexed by finite types. -/
theorem isDepthThree_of_fintype {d n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hι : Fintype.card ι ≤ n) (hκ : Fintype.card κ ≤ n) (w : ι → Space d) (b : ι → ℝ)
    (W : κ → ι → ℝ) (a v : κ → ℝ) (c : ℝ) :
    IsDepthThree n fun x => ∑ k, v k *
      max 0 (∑ j, W k j * max 0 (inner ℝ (w j) x + b j) + a k) + c := by
  rw [isDepthThree_iff]
  let e := (Fintype.equivFin ι).symm
  let e' := (Fintype.equivFin κ).symm
  refine ⟨_, hι, _, hκ, fun j => w (e j), fun j => b (e j), fun k j => W (e' k) (e j),
    fun k => a (e' k), fun k => v (e' k), c, fun x => ?_⟩
  congr 1
  rw [← e'.sum_comp]
  refine sum_congr rfl fun k _ => ?_
  rw [← e.sum_comp]

/-- The interpolant as a sum of `2 n` neurons and a constant. -/
theorem pl_eq_neurons (n : ℕ) (y : ℕ → ℝ) (t : ℝ) :
    pl n y t = ∑ p : Fin n × Bool, (bif p.2 then -(y (p.1 + 1) - y p.1) else y (p.1 + 1) - y p.1) *
      max 0 (t + (bif p.2 then -(p.1 : ℝ) - 1 else -(p.1 : ℝ))) + y 0 := by
  rw [Fintype.sum_prod_type, pl, add_comm, ← Fin.sum_univ_eq_sum_range
    (fun k => (y (k + 1) - y k) * ramp (t - k))]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_bool, cond_true, cond_false, ramp]
  rw [show t + (-(k : ℝ) - 1) = t - k - 1 by ring, show t + -(k : ℝ) = t - k by ring]
  ring

/-- The radial network: an approximate square in every coordinate, then a function of the sum. -/
noncomputable def radialNet (d K L : ℕ) (z : ℕ → ℝ) (x : Space d) : ℝ :=
  pl L z (L * ∑ i, sqNet K (x i))

theorem radialNet_isDepthThree (d K L : ℕ) (z : ℕ → ℝ) :
    IsDepthThree (max (2 * d * K) (2 * L)) (radialNet d K L z) := by
  let y : ℕ → ℝ := fun k => (2 * k / K - 1) ^ 2
  have key := isDepthThree_of_fintype (d := d) (n := max (2 * d * K) (2 * L))
    (ι := Fin d × Fin K × Bool) (κ := Fin L × Bool)
    (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        exact le_max_of_le_left (le_of_eq (by ring)))
    (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        exact le_max_of_le_right (le_of_eq (by ring)))
    (fun p => EuclideanSpace.single p.1 ((K : ℝ) / 2))
    (fun p => (K : ℝ) / 2 + (bif p.2.2 then -(p.2.1 : ℝ) - 1 else -(p.2.1 : ℝ)))
    (fun _ p => L * (bif p.2.2 then -(y (p.2.1 + 1) - y p.2.1) else y (p.2.1 + 1) - y p.2.1))
    (fun q => L * (d * y 0) + (bif q.2 then -(q.1 : ℝ) - 1 else -(q.1 : ℝ)))
    (fun q => bif q.2 then -(z (q.1 + 1) - z q.1) else z (q.1 + 1) - z q.1) (z 0)
  convert key using 2 with x
  rw [radialNet, pl_eq_neurons]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  congr 2
  rw [← add_assoc]
  congr 1
  rw [Fintype.sum_prod_type]
  have hsq : ∀ i, sqNet K (x i) = pl K y (K * (x i + 1) / 2) := fun i => rfl
  simp only [hsq, pl_eq_neurons, sum_add_distrib, mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    rw [mul_assoc]
    congr 3
    rw [EuclideanSpace.inner_single_left]
    simp
    ring
  · simp
    ring

theorem radialNet_mem_Icc {d K L : ℕ} {z : ℕ → ℝ} {a b : ℝ}
    (h : ∀ k ≤ L, z k ∈ Set.Icc a b) (x : Space d) : radialNet d K L z x ∈ Set.Icc a b :=
  pl_mem_Icc h _

theorem sum_abs_le {d : ℕ} (x : Space d) : ∑ i, |x i| ≤ √d * ‖x‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin d => (1 : ℝ)) fun i => |x i|
  simpa [EuclideanSpace.norm_eq] using h

theorem radialNet_lipschitz {d K L : ℕ} (hK : 1 ≤ K) {z : ℕ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ k < L, |z (k + 1) - z k| ≤ l / L) (x y : Space d) :
    |radialNet d K L z x - radialNet d K L z y| ≤ 2 * l * √d * ‖x - y‖ := by
  refine (pl_lipschitz h (by positivity) _ _).trans ?_
  rw [← mul_sub, abs_mul, Nat.abs_cast, ← mul_assoc]
  have h1 : l / L * L ≤ l := by
    rcases eq_or_ne (L : ℝ) 0 with h0 | h0
    · simpa [h0] using hl
    · rw [div_mul_cancel₀ _ h0]
  have h2 : |∑ i, sqNet K (x i) - ∑ i, sqNet K (y i)| ≤ 2 * (√d * ‖x - y‖) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i _ => sqNet_lipschitz hK (x i) (y i)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (by simpa using sum_abs_le (x - y)) zero_le_two
  calc l / L * L * |∑ i, sqNet K (x i) - ∑ i, sqNet K (y i)|
      ≤ l * (2 * (√d * ‖x - y‖)) := mul_le_mul h1 h2 (abs_nonneg _) hl
    _ = 2 * l * √d * ‖x - y‖ := by ring

/-- Uniform error on the unit ball, for a profile that is constant beyond `1`. -/
theorem radialNet_error {d K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) {f : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hf : ∀ s t : ℝ, |f s - f t| ≤ l * |s - t|) (hc : ∀ t, 1 ≤ t → f t = f 1)
    {x : Space d} (hx : ‖x‖ ≤ 1) :
    |radialNet d K L (fun k => f (k / L)) x - f (‖x‖ ^ 2)| ≤ l / L + l * (d / K ^ 2) := by
  have hsum : 0 ≤ ∑ i, sqNet K (x i) := sum_nonneg fun i _ => sqNet_nonneg _
  have h1 : |radialNet d K L (fun k => f (k / L)) x - f (∑ i, sqNet K (x i))| ≤ l / L :=
    pl_error hL hl hf hc hsum
  have h2 : |∑ i, sqNet K (x i) - ‖x‖ ^ 2| ≤ d / K ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i _ => sqNet_error (n := K) hK (u := x i) ?_).trans ?_
    · have := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at this
      exact this.trans hx
    · simp [div_eq_mul_inv]
  have h3 := (hf (∑ i, sqNet K (x i)) (‖x‖ ^ 2)).trans (mul_le_mul_of_nonneg_left h2 hl)
  calc |radialNet d K L (fun k => f (k / L)) x - f (‖x‖ ^ 2)|
      = |(radialNet d K L (fun k => f (k / L)) x - f (∑ i, sqNet K (x i))) +
          (f (∑ i, sqNet K (x i)) - f (‖x‖ ^ 2))| := by congr 1; ring
    _ ≤ l / L + l * (d / K ^ 2) := (abs_add_le _ _).trans (add_le_add h1 h3)

/-! ## The oscillating profile -/

theorem abs_pow_sub_pow_le_sq (e : ℕ) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : |a ^ (e + 2) - b ^ (e + 2)| ≤ (e + 1) * |a ^ 2 - b ^ 2| := by
  induction e with
  | zero => simp
  | succ e ih =>
    have e1 : a ^ (e + 1 + 2) - b ^ (e + 1 + 2) =
        a * (a ^ (e + 2) - b ^ (e + 2)) + b ^ (e + 2) * (a - b) := by ring
    have h1 : |a * (a ^ (e + 2) - b ^ (e + 2))| ≤ (e + 1) * |a ^ 2 - b ^ 2| := by
      rw [abs_mul, abs_of_nonneg ha0]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans ih
    have h2 : |b ^ (e + 2) * (a - b)| ≤ |a ^ 2 - b ^ 2| := by
      rw [abs_mul, sq_sub_sq, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), pow_succ]
      have : b ^ (e + 1) ≤ 1 := pow_le_one₀ hb0 hb1
      nlinarith
    rw [e1]
    push_cast
    linarith [abs_add_le (a * (a ^ (e + 2) - b ^ (e + 2))) (b ^ (e + 2) * (a - b))]

/-- The profile `t ↦ 1/2 + 1/2 sin (2 π M t ^ (d / 2))` on `[0, 1]`, constant outside. -/
noncomputable def wave (d M : ℕ) (t : ℝ) : ℝ :=
  1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * M * √(max 0 (min t 1)) ^ d)

theorem wave_mem_Icc (d M : ℕ) (t : ℝ) : wave d M t ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := Real.neg_one_le_sin (2 * Real.pi * M * √(max 0 (min t 1)) ^ d)
  have h2 := Real.sin_le_one (2 * Real.pi * M * √(max 0 (min t 1)) ^ d)
  constructor <;> unfold wave <;> linarith

theorem wave_const (d M : ℕ) (t : ℝ) (ht : 1 ≤ t) : wave d M t = wave d M 1 := by
  simp [wave, min_eq_right ht]

theorem wave_sq {d M : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    wave d M (t ^ 2) = 1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * M * t ^ d) := by
  rw [wave, min_eq_left (pow_le_one₀ h0 h1), max_eq_right (by positivity), Real.sqrt_sq h0]

theorem wave_lipschitz {d M : ℕ} (hd : 2 ≤ d) (s t : ℝ) :
    |wave d M s - wave d M t| ≤ Real.pi * M * d * |s - t| := by
  set a := √(max 0 (min s 1)) with ha
  set b := √(max 0 (min t 1)) with hb
  have hle : ∀ u : ℝ, √(max 0 (min u 1)) ≤ 1 := fun u => by
    exact Real.sqrt_le_one.2 (max_le zero_le_one (min_le_right _ _))
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have h1 : |a ^ (e + 2) - b ^ (e + 2)| ≤ (e + 1) * |a ^ 2 - b ^ 2| :=
    abs_pow_sub_pow_le_sq e (Real.sqrt_nonneg _) (hle s) (Real.sqrt_nonneg _) (hle t)
  have h2 : |a ^ 2 - b ^ 2| ≤ |s - t| := by
    rw [ha, hb, Real.sq_sqrt (le_max_left _ _), Real.sq_sqrt (le_max_left _ _)]
    have q1 := abs_max_sub_max_le_max 0 (min s 1) 0 (min t 1)
    have q2 := abs_min_sub_min_le_max s 1 t 1
    rw [sub_self, abs_zero] at q1 q2
    rw [max_eq_right (abs_nonneg (min s 1 - min t 1))] at q1
    rw [max_eq_left (abs_nonneg (s - t))] at q2
    exact q1.trans q2
  have hsin : ∀ u v : ℝ, |Real.sin u - Real.sin v| ≤ |u - v| := fun u v => by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul u v
  have e1 : wave (e + 2) M s - wave (e + 2) M t =
      1 / 2 * (Real.sin (2 * Real.pi * M * a ^ (e + 2)) -
        Real.sin (2 * Real.pi * M * b ^ (e + 2))) := by
    simp only [wave, ha, hb]
    ring
  have h3 := hsin (2 * Real.pi * M * a ^ (e + 2)) (2 * Real.pi * M * b ^ (e + 2))
  have hpi := Real.pi_pos
  rw [← mul_sub, abs_mul (2 * Real.pi * M), abs_of_nonneg
    (show (0 : ℝ) ≤ 2 * Real.pi * M by positivity)] at h3
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hst := abs_nonneg (s - t)
  have he : (0 : ℝ) ≤ e := e.cast_nonneg
  have hMp : (0 : ℝ) ≤ Real.pi * M := by positivity
  have h4 : |a ^ (e + 2) - b ^ (e + 2)| ≤ (e + 2) * |s - t| := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hMp
  push_cast
  linarith

/-- **The network.** For `d ≥ 2` and positive `K`, `L` a network of depth three and width at most
`max (2 d K) (2 L)` has values in `[0, 1]`, is Lipschitz on `ℝ^d` with constant `2 π M d √d`, and
differs from `1/2 + 1/2 sin (2 π M ‖x‖ ^ d)` by at most `π M d (1 / L + d / K²)` on the unit
ball. -/
theorem exists_depthThree {d M K L : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ F : Space d → ℝ, (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x y, |F x - F y| ≤ 2 * (Real.pi * M * d) * √d * ‖x - y‖) ∧
      IsDepthThree (max (2 * d * K) (2 * L)) F ∧
      ∀ x, ‖x‖ ≤ 1 → |F x - (1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * M * ‖x‖ ^ d))| ≤
        Real.pi * M * d / L + Real.pi * M * d * (d / K ^ 2) := by
  have hl : 0 ≤ Real.pi * M * d := by have := Real.pi_pos; positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨radialNet d K L fun k => wave d M (k / L),
    radialNet_mem_Icc fun k _ => wave_mem_Icc d M _, ?_, radialNet_isDepthThree d K L _, ?_⟩
  · refine radialNet_lipschitz hK hl fun k _ => (wave_lipschitz hd _ _).trans (le_of_eq ?_)
    rw [← sub_div]
    push_cast
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    ring
  · intro x hx
    rw [← wave_sq (norm_nonneg x) hx]
    exact radialNet_error hK hL hl (wave_lipschitz hd) (wave_const d M) hx

end RidgeDepthSeparation
