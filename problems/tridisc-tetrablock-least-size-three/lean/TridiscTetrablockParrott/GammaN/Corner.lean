import TridiscTetrablockParrott.GammaN.SliceThree
import TridiscTetrablockParrott.GammaN.Spectral

/-!
# The cubic gradient of a test on `Γ_n` at the diagonal corner

Let `n = m + 3`, `μ = (n − 3)/(n − 1) = m/(m + 2)` and `ζ = a + i √(1 − a²)` with
`a = −1/(n − 1)` (`cornerRoot`), a root of `z² + (1 − μ) z + 1` on the unit circle. The point
`z* = (ζ, ζ̄, 1, …, 1)` (`cornerPt`) has mean `μ`, complex variance `κ₂(z*) = 0` and
`zᵢ (zᵢ − μ)² = |zᵢ − μ|²` for every `i`, so its cubic moment is `1 − μ²`. By Newton's identities
(`newton_one`, `newton_two`, `newton_three`) its image `s* = π_n(z*)` and `s^D = π_n(1, …, 1)`
satisfy `s*₁ = μ s^D₁`, `s*₂ = μ² s^D₂`, `s*₃ = μ³ s^D₃ + n(1 − μ²)/3` (`corner_coords`).

For a quotient `P / Q` with `P(0) = 0 ≠ Q(0)` bounded by one on `Γ_n`, with gradient `t`
(coordinates numbered `0, 1, 2`) and `A` the third slice coefficient at `s^D`: the slices through
`r · s^D`, `r < 1`, give `|A| ≤ 1 − n²|t₀|²` (`add_le_one_of_radius`), the slice through `s*` gives
`|μ³ A + (n/3)(1 − μ²) t₂| ≤ 1 − μ² n²|t₀|²`, and together (`corner_of_slices`, `corner3N`)

  `(n/3)|t₂| ≤ 1 + D_n (1 − n²|t₀|²)`,  `D_n = (n − 3)²/(2(n − 1)) = m²/(2(m + 2))`.

In particular `n|t₀| = 1` forces `n|t₂| ≤ 3`, the value of Costara's maps.
-/

set_option autoImplicit false

open MvPolynomial Metric
open scoped ComplexConjugate

namespace TridiscTetrablockParrott.GammaN

/-! ## Newton's identities up to order three -/

/-- `s₁ = ∑ zᵢ`. -/
theorem newton_one {m : ℕ} (z : Fin (m + 3) → ℂ) : symmetrizeN (m + 3) z 0 = ∑ i, z i := by
  simp [symmetrizeN, esymm_one]

/-- `2 s₂ = (∑ zᵢ)² − ∑ zᵢ²`. -/
theorem newton_two {m : ℕ} (z : Fin (m + 3) → ℂ) :
    2 * symmetrizeN (m + 3) z 1 = (∑ i, z i) ^ 2 - ∑ i, z i ^ 2 :=
  two_mul_symmetrizeN_one (m := m + 1) z

/-- `3 s₃ = ∑ zᵢ³ − s₁ ∑ zᵢ² + s₂ ∑ zᵢ`. -/
theorem newton_three {m : ℕ} (z : Fin (m + 3) → ℂ) :
    3 * symmetrizeN (m + 3) z 2 =
      ∑ i, z i ^ 3 - (∑ i, z i) * ∑ i, z i ^ 2 + symmetrizeN (m + 3) z 1 * ∑ i, z i := by
  have h := congrArg (eval z) (mul_esymm_eq_sum (Fin (m + 3)) ℂ 3)
  have e2 : symmetrizeN (m + 3) z 2 = eval z (esymm (Fin (m + 3)) ℂ 3) := rfl
  have e1 : symmetrizeN (m + 3) z 1 = eval z (esymm (Fin (m + 3)) ℂ 2) := rfl
  rw [e1, e2]
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, psum, esymm_one, esymm_zero] at h
  linear_combination h

/-! ## The corner point -/

/-- `a = −1/(n − 1)`, `n = m + 3`. -/
noncomputable def cornerRe (m : ℕ) : ℝ := -1 / ((m : ℝ) + 2)

/-- `ζ = a + i √(1 − a²)`. -/
noncomputable def cornerRoot (m : ℕ) : ℂ := ⟨cornerRe m, Real.sqrt (1 - cornerRe m ^ 2)⟩

/-- `z* = (ζ, ζ̄, 1, …, 1)`. -/
noncomputable def cornerPt (m : ℕ) : Fin (m + 3) → ℂ :=
  Fin.cons (cornerRoot m) (Fin.cons (conj (cornerRoot m)) fun _ : Fin (m + 1) => (1 : ℂ))

theorem cornerRe_sq_le (m : ℕ) : cornerRe m ^ 2 ≤ 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  rw [cornerRe, div_pow, div_le_one (by positivity)]
  nlinarith

theorem cornerRoot_mul_conj (m : ℕ) : cornerRoot m * conj (cornerRoot m) = 1 := by
  rw [Complex.mul_conj, cornerRoot, Complex.normSq_mk,
    Real.mul_self_sqrt (by linarith [cornerRe_sq_le m])]
  push_cast
  ring

theorem cornerRoot_add_conj (m : ℕ) :
    cornerRoot m + conj (cornerRoot m) = -2 / ((m : ℂ) + 2) := by
  rw [Complex.add_conj]
  simp only [cornerRoot, cornerRe]
  push_cast
  ring

theorem norm_cornerRoot (m : ℕ) : ‖cornerRoot m‖ = 1 := by
  have h := congrArg Complex.re (cornerRoot_mul_conj m)
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h
  rw [← Real.sqrt_one, ← h, Complex.norm_def]

theorem cornerPt_mem (m : ℕ) :
    symmetrizeN (m + 3) (cornerPt m) ∈ closedSymmetrizedPolydisc (m + 3) := by
  refine ⟨cornerPt m, fun i => ?_, rfl⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cornerPt, norm_cornerRoot]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp [cornerPt, norm_cornerRoot]
    · simp [cornerPt]

theorem sum_pow_cornerPt (m k : ℕ) :
    ∑ i, cornerPt m i ^ k = cornerRoot m ^ k + conj (cornerRoot m) ^ k + ((m : ℂ) + 1) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [cornerPt]
  ring

theorem sum_cornerPt (m : ℕ) :
    ∑ i, cornerPt m i = cornerRoot m + conj (cornerRoot m) + ((m : ℂ) + 1) := by
  simpa using sum_pow_cornerPt m 1

theorem sum_ones (m k : ℕ) : ∑ _i : Fin (m + 3), (1 : ℂ) ^ k = (m : ℂ) + 3 := by
  simp

/-- The coordinates of `s* = π_n(z*)` against `s^D = π_n(1, …, 1)`, cleared of denominators
(`W = m + 2 = n − 1`). -/
theorem corner_coords (m : ℕ) :
    ((m : ℂ) + 2) * symmetrizeN (m + 3) (cornerPt m) 0 =
        (m : ℂ) * symmetrizeN (m + 3) (fun _ => 1) 0 ∧
      ((m : ℂ) + 2) ^ 2 * symmetrizeN (m + 3) (cornerPt m) 1 =
        (m : ℂ) ^ 2 * symmetrizeN (m + 3) (fun _ => 1) 1 ∧
      ((m : ℂ) + 2) ^ 3 * symmetrizeN (m + 3) (cornerPt m) 2 =
        (m : ℂ) ^ 3 * symmetrizeN (m + 3) (fun _ => 1) 2 +
          ((m : ℂ) + 3) * ((m : ℂ) + 2) * (4 * ((m : ℂ) + 1)) / 3 := by
  have hW : ((m : ℂ) + 2) ≠ 0 := by
    have e : (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) := by norm_cast
    rw [e]
    exact_mod_cast (show m + 2 ≠ 0 by omega)
  set ζ := cornerRoot m with hζ
  have hσ := cornerRoot_add_conj m
  have hπ := cornerRoot_mul_conj m
  rw [← hζ] at hσ hπ
  have p2 : ζ ^ 2 + conj ζ ^ 2 = (-2 / ((m : ℂ) + 2)) ^ 2 - 2 := by
    linear_combination (ζ + conj ζ + -2 / ((m : ℂ) + 2)) * hσ - 2 * hπ
  have p3 : ζ ^ 3 + conj ζ ^ 3 = (-2 / ((m : ℂ) + 2)) ^ 3 - 3 * (-2 / ((m : ℂ) + 2)) := by
    linear_combination ((ζ + conj ζ) ^ 2 + (-2 / ((m : ℂ) + 2)) * (ζ + conj ζ) +
      (-2 / ((m : ℂ) + 2)) ^ 2 - 3) * hσ - 3 * (ζ + conj ζ) * hπ
  have s1 := sum_cornerPt m
  have s2 := sum_pow_cornerPt m 2
  have s3 := sum_pow_cornerPt m 3
  rw [← hζ] at s1 s2 s3
  rw [hσ] at s1
  rw [add_assoc, ← add_assoc (ζ ^ 2), p2] at s2
  rw [add_assoc, ← add_assoc (ζ ^ 3), p3] at s3
  have a0 := newton_one (cornerPt m)
  have a1 := newton_two (cornerPt m)
  have a2 := newton_three (cornerPt m)
  have b0 := newton_one (m := m) fun _ => (1 : ℂ)
  have b1 := newton_two (m := m) fun _ => (1 : ℂ)
  have b2 := newton_three (m := m) fun _ => (1 : ℂ)
  have o1 : ∑ _i : Fin (m + 3), (1 : ℂ) = (m : ℂ) + 3 := by simp
  have o2 := sum_ones m 2
  have o3 := sum_ones m 3
  rw [o1] at b0 b1 b2
  rw [o2] at b1 b2
  rw [o3] at b2
  rw [s1] at a0 a1 a2
  rw [s2] at a1 a2
  rw [s3] at a2
  refine ⟨?_, ?_, ?_⟩
  · rw [a0, b0]
    field_simp
    ring
  · have e1 : symmetrizeN (m + 3) (cornerPt m) 1 =
        ((-2 / ((m : ℂ) + 2) + ((m : ℂ) + 1)) ^ 2 -
          ((-2 / ((m : ℂ) + 2)) ^ 2 - 2 + ((m : ℂ) + 1))) / 2 := by
      linear_combination a1 / 2
    have f1 : symmetrizeN (m + 3) (fun _ => (1 : ℂ)) 1 =
        (((m : ℂ) + 3) ^ 2 - ((m : ℂ) + 3)) / 2 := by
      linear_combination b1 / 2
    rw [e1, f1]
    field_simp
    ring
  · have e1 : symmetrizeN (m + 3) (cornerPt m) 1 =
        ((-2 / ((m : ℂ) + 2) + ((m : ℂ) + 1)) ^ 2 -
          ((-2 / ((m : ℂ) + 2)) ^ 2 - 2 + ((m : ℂ) + 1))) / 2 := by
      linear_combination a1 / 2
    have f1 : symmetrizeN (m + 3) (fun _ => (1 : ℂ)) 1 =
        (((m : ℂ) + 3) ^ 2 - ((m : ℂ) + 3)) / 2 := by
      linear_combination b1 / 2
    rw [e1] at a2
    rw [f1] at b2
    have e2 : symmetrizeN (m + 3) (cornerPt m) 2 =
        (((-2 / ((m : ℂ) + 2)) ^ 3 - 3 * (-2 / ((m : ℂ) + 2)) + ((m : ℂ) + 1)) -
          (-2 / ((m : ℂ) + 2) + ((m : ℂ) + 1)) *
            ((-2 / ((m : ℂ) + 2)) ^ 2 - 2 + ((m : ℂ) + 1)) +
          ((-2 / ((m : ℂ) + 2) + ((m : ℂ) + 1)) ^ 2 -
            ((-2 / ((m : ℂ) + 2)) ^ 2 - 2 + ((m : ℂ) + 1))) / 2 *
            (-2 / ((m : ℂ) + 2) + ((m : ℂ) + 1))) / 3 := by
      linear_combination a2 / 3
    have f2 : symmetrizeN (m + 3) (fun _ => (1 : ℂ)) 2 =
        (((m : ℂ) + 3) - ((m : ℂ) + 3) * ((m : ℂ) + 3) +
          (((m : ℂ) + 3) ^ 2 - ((m : ℂ) + 3)) / 2 * ((m : ℂ) + 3)) / 3 := by
      linear_combination b2 / 3
    rw [e2, f2]
    field_simp
    ring

/-! ## The corner bound -/

theorem norm_cast_two (m : ℕ) : ‖(m : ℂ) + 2‖ = (m : ℝ) + 2 := by
  have e : (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) := by norm_cast
  rw [e, Complex.norm_natCast]
  norm_cast

theorem norm_cast_three (m : ℕ) : ‖(m : ℂ) + 3‖ = (m : ℝ) + 3 := by
  have e : (m : ℂ) + 3 = ((m + 3 : ℕ) : ℂ) := by norm_cast
  rw [e, Complex.norm_natCast]
  norm_cast

theorem wactN_coord_zero {k : ℕ} (ζ : ℂ) (s : Fin (k + 3) → ℂ) : wactN ζ s 0 = ζ * s 0 := by
  simp [wactN]

theorem wactN_coord_one {k : ℕ} (ζ : ℂ) (s : Fin (k + 3) → ℂ) : wactN ζ s 1 = ζ ^ 2 * s 1 :=
  rfl

theorem wactN_coord_two {k : ℕ} (ζ : ℂ) (s : Fin (k + 3) → ℂ) : wactN ζ s 2 = ζ ^ 3 * s 2 :=
  rfl

/-- The real step of the corner bound: from `‖A‖ + X ≤ 1` and the cleared slice bound at `s*`. -/
theorem corner_arith (m : ℕ) {a X w : ℝ} (hA : a + X ≤ 1)
    (h : w * (((m : ℝ) + 3) * ((m : ℝ) + 2) * (4 * ((m : ℝ) + 1)) / 3) ≤
      ((m : ℝ) + 2) ^ 3 - ((m : ℝ) + 2) * (m : ℝ) ^ 2 * X + (m : ℝ) ^ 3 * a) :
    ((m : ℝ) + 3) / 3 * w ≤ 1 + (m : ℝ) ^ 2 / (2 * ((m : ℝ) + 2)) * (1 - X) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hW : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hc : (0 : ℝ) < 4 * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
  have hm3 : (m : ℝ) ^ 3 * a ≤ (m : ℝ) ^ 3 * (1 - X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine le_of_mul_le_mul_right ?_ hc
  have eR : (1 + (m : ℝ) ^ 2 / (2 * ((m : ℝ) + 2)) * (1 - X)) *
      (4 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) =
        4 * ((m : ℝ) + 1) * ((m : ℝ) + 2) + 2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) * (1 - X) := by
    field_simp
    ring
  rw [eR]
  nlinarith

/-- **The corner bound** from the order-three slice conditions on all of `Γ_n`. -/
theorem corner_core (m : ℕ) (t0 t1 t2 b c d : ℂ)
    (hS : ∀ s ∈ closedSymmetrizedPolydisc (m + 3),
      ‖t1 * s 1 + b * s 0 ^ 2‖ ≤ 1 - ‖t0 * s 0‖ ^ 2 ∧
        ‖(t2 * s 2 + c * (s 0 * s 1) + d * s 0 ^ 3) * ((1 - ‖t0 * s 0‖ ^ 2 : ℝ) : ℂ) +
          conj (t0 * s 0) * (t1 * s 1 + b * s 0 ^ 2) ^ 2‖ ≤
          (1 - ‖t0 * s 0‖ ^ 2) ^ 2 - ‖t1 * s 1 + b * s 0 ^ 2‖ ^ 2) :
    ((m : ℝ) + 3) ^ 2 * ‖t0‖ ^ 2 ≤ 1 ∧
      ((m : ℝ) + 3) / 3 * ‖t2‖ ≤
        1 + (m : ℝ) ^ 2 / (2 * ((m : ℝ) + 2)) * (1 - ((m : ℝ) + 3) ^ 2 * ‖t0‖ ^ 2) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set sD := symmetrizeN (m + 3) (fun _ => (1 : ℂ)) with hsD
  have hDm : sD ∈ closedSymmetrizedPolydisc (m + 3) := ones_mem (m + 3)
  have hD0 : sD 0 = (m : ℂ) + 3 := by
    rw [hsD, newton_one]
    simp
  have h3s : ∀ s ∈ closedSymmetrizedPolydisc (m + 3), ‖t0 * s 0‖ < 1 →
      ‖t2 * s 2 + c * (s 0 * s 1) + d * s 0 ^ 3‖ ≤ 1 - ‖t0 * s 0‖ ^ 2 :=
    fun s hs h1 => norm_third_le h1 (hS s hs).2
  -- the diagonal: n²|t₀|² ≤ 1
  have hX : ((m : ℝ) + 3) ^ 2 * ‖t0‖ ^ 2 ≤ 1 := by
    have h := (hS sD hDm).1
    have hn : ‖t0 * sD 0‖ ^ 2 = ((m : ℝ) + 3) ^ 2 * ‖t0‖ ^ 2 := by
      rw [hD0, norm_mul, norm_cast_three]
      ring
    rw [hn] at h
    linarith [norm_nonneg (t1 * sD 1 + b * sD 0 ^ 2)]
  have hx : ((m : ℝ) + 3) * ‖t0‖ ≤ 1 := by
    have h0 : 0 ≤ ((m : ℝ) + 3) * ‖t0‖ := by positivity
    nlinarith
  refine ⟨hX, ?_⟩
  set A := t2 * sD 2 + c * (sD 0 * sD 1) + d * sD 0 ^ 3 with hAdef
  -- the diagonal at radius r < 1, then r → 1
  have hA : ‖A‖ + ((m : ℝ) + 3) ^ 2 * ‖t0‖ ^ 2 ≤ 1 := by
    refine add_le_one_of_radius (norm_nonneg _) (by positivity) fun r hr0 hr1 => ?_
    have hrm : wactN (r : ℂ) sD ∈ closedSymmetrizedPolydisc (m + 3) := by
      refine wactN_mem ?_ hDm
      rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact hr1.le
    have hn1 : ‖t0 * wactN (r : ℂ) sD 0‖ = r * (((m : ℝ) + 3) * ‖t0‖) := by
      rw [wactN_coord_zero, hD0, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, norm_cast_three]
      ring
    have hlt : ‖t0 * wactN (r : ℂ) sD 0‖ < 1 := by
      rw [hn1]
      have h0 : 0 ≤ ((m : ℝ) + 3) * ‖t0‖ := by positivity
      nlinarith
    have h := h3s _ hrm hlt
    have e : t2 * wactN (r : ℂ) sD 2 + c * (wactN (r : ℂ) sD 0 * wactN (r : ℂ) sD 1) +
        d * wactN (r : ℂ) sD 0 ^ 3 = (r : ℂ) ^ 3 * A := by
      rw [wactN_coord_zero, wactN_coord_one, wactN_coord_two, hAdef]
      ring
    rw [e, hn1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h
    nlinarith
  -- the corner slice
  set sS := symmetrizeN (m + 3) (cornerPt m) with hsS
  have hSm : sS ∈ closedSymmetrizedPolydisc (m + 3) := cornerPt_mem m
  obtain ⟨c0, c1, c2⟩ := corner_coords m
  rw [← hsS, ← hsD] at c0 c1 c2
  have hW : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hn1 : ((m : ℝ) + 2) * ‖t0 * sS 0‖ = (m : ℝ) * (((m : ℝ) + 3) * ‖t0‖) := by
    have e : ((m : ℂ) + 2) * (t0 * sS 0) = (m : ℂ) * (t0 * ((m : ℂ) + 3)) := by
      rw [← hD0]
      linear_combination t0 * c0
    have := congrArg norm e
    simp only [norm_mul, norm_cast_two, norm_cast_three, Complex.norm_natCast] at this
    rw [norm_mul, this]
    ring
  have hlt : ‖t0 * sS 0‖ < 1 := by
    have h0 : 0 ≤ ((m : ℝ) + 3) * ‖t0‖ := by positivity
    have : ((m : ℝ) + 2) * ‖t0 * sS 0‖ < ((m : ℝ) + 2) * 1 := by
      rw [hn1]
      nlinarith
    exact lt_of_mul_lt_mul_left this hW.le
  have h := h3s _ hSm hlt
  set K : ℝ := ((m : ℝ) + 3) * ((m : ℝ) + 2) * (4 * ((m : ℝ) + 1)) / 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have e : ((m : ℂ) + 2) ^ 3 * (t2 * sS 2 + c * (sS 0 * sS 1) + d * sS 0 ^ 3) =
      (m : ℂ) ^ 3 * A + t2 * (K : ℂ) := by
    rw [hK, hAdef]
    push_cast
    linear_combination t2 * c2 + c * (((m : ℂ) + 2) ^ 2 * sS 1 * c0 + (m : ℂ) * sD 0 * c1) +
      d * ((((m : ℂ) + 2) * sS 0) ^ 2 + ((m : ℂ) + 2) * sS 0 * ((m : ℂ) * sD 0) +
        ((m : ℂ) * sD 0) ^ 2) * c0
  have hT : ‖t2 * (K : ℂ)‖ ≤ ((m : ℝ) + 2) ^ 3 * ‖t2 * sS 2 + c * (sS 0 * sS 1) + d * sS 0 ^ 3‖ +
      (m : ℝ) ^ 3 * ‖A‖ := by
    have e2 : t2 * (K : ℂ) = ((m : ℂ) + 2) ^ 3 * (t2 * sS 2 + c * (sS 0 * sS 1) + d * sS 0 ^ 3) -
        (m : ℂ) ^ 3 * A := by
      rw [e]
      ring
    rw [e2]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_cast_two, Complex.norm_natCast]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK0] at hT
  have hsq : ((m : ℝ) + 2) ^ 2 * ‖t0 * sS 0‖ ^ 2 =
      (m : ℝ) ^ 2 * (((m : ℝ) + 3) ^ 2 * ‖t0‖ ^ 2) := by
    have h2 : (((m : ℝ) + 2) * ‖t0 * sS 0‖) ^ 2 = ((m : ℝ) * (((m : ℝ) + 3) * ‖t0‖)) ^ 2 := by
      rw [hn1]
    linear_combination h2
  have hfin : ‖t2‖ * K ≤ ((m : ℝ) + 2) ^ 3 -
      ((m : ℝ) + 2) * (m : ℝ) ^ 2 * (((m : ℝ) + 3) ^ 2 * ‖t0‖ ^ 2) + (m : ℝ) ^ 3 * ‖A‖ := by
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 2) ^ 3)
    have e3 : ((m : ℝ) + 2) ^ 3 * (1 - ‖t0 * sS 0‖ ^ 2) = ((m : ℝ) + 2) ^ 3 -
        ((m : ℝ) + 2) * (((m : ℝ) + 2) ^ 2 * ‖t0 * sS 0‖ ^ 2) := by
      ring
    rw [e3, hsq] at h'
    nlinarith
  have := corner_arith m hA (by rw [← hK]; linarith [hfin])
  linarith

/-- **The corner bound** for a quotient whose slices through `Γ_n` are defined and bounded by
one. -/
theorem corner_of_slices {m : ℕ} {P Q : MvPolynomial (Fin (m + 3)) ℂ} (hP0 : coeff 0 P = 0)
    (hQ0 : coeff 0 Q ≠ 0)
    (hS : ∀ s ∈ closedSymmetrizedPolydisc (m + 3),
      (∀ ζ ∈ ball (0 : ℂ) 1, eval (wactN ζ s) Q ≠ 0) ∧
        ∀ ζ ∈ ball (0 : ℂ) 1, ‖eval (wactN ζ s) P / eval (wactN ζ s) Q‖ ≤ 1) :
    ((m : ℝ) + 3) ^ 2 * ‖tN P Q 0‖ ^ 2 ≤ 1 ∧
      ((m : ℝ) + 3) / 3 * ‖tN P Q 2‖ ≤
        1 + (m : ℝ) ^ 2 / (2 * ((m : ℝ) + 2)) * (1 - ((m : ℝ) + 3) ^ 2 * ‖tN P Q 0‖ ^ 2) :=
  corner_core m _ _ _ _ _ _ fun s hs => slice_schur3 hP0 hQ0 (hS s hs).1 (hS s hs).2

/-- **The corner bound** for the gradient of the normal form of a test `p/q` with `|p/q| < C`
on `Γ_n`. -/
theorem corner3N {m : ℕ} {p q : MvPolynomial (Fin (m + 3)) ℂ} {C : ℝ}
    (hq : ∀ z ∈ closedSymmetrizedPolydisc (m + 3), eval z q ≠ 0)
    (hC : ∀ z ∈ closedSymmetrizedPolydisc (m + 3), ‖eval z p / eval z q‖ < C) :
    ((m : ℝ) + 3) ^ 2 * ‖tN (nfPN C p q) (nfQN C p q) 0‖ ^ 2 ≤ 1 ∧
      ((m : ℝ) + 3) / 3 * ‖tN (nfPN C p q) (nfQN C p q) 2‖ ≤
        1 + (m : ℝ) ^ 2 / (2 * ((m : ℝ) + 2)) *
          (1 - ((m : ℝ) + 3) ^ 2 * ‖tN (nfPN C p q) (nfQN C p q) 0‖ ^ 2) := by
  have h0 := zero_mem_closedSymmetrizedPolydisc (m + 3)
  have hq0 := hq 0 h0
  have hP0 : coeff 0 (nfPN C p q) = 0 := by
    rw [← eval_zero_eq_coeff]
    simp only [nfPN, map_mul, map_sub, MvPolynomial.eval_C, czN]
    field_simp
    ring
  have hQ0 : coeff 0 (nfQN C p q) ≠ 0 := by
    rw [← eval_zero_eq_coeff]
    exact (nf_boundN hq hC h0).1
  exact corner_of_slices hP0 hQ0 fun s hs =>
    ⟨fun ζ hζ => (nf_boundN hq hC (wactN_mem (mem_ball_zero_iff.1 hζ).le hs)).1,
      fun ζ hζ => (nf_boundN hq hC (wactN_mem (mem_ball_zero_iff.1 hζ).le hs)).2⟩

end TridiscTetrablockParrott.GammaN
