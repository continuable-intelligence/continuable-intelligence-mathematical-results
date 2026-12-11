import ToeplitzSplitting.Singular
import ToeplitzSplitting.Symbol

set_option autoImplicit false

/-!
# The splitting for `b(z) = z^{-k} c(z)`

`T_n(b)` is `T_{n+k}(c)` without its first `k` rows and its last `k` columns.
-/

namespace ToeplitzSplitting

open Matrix Module

/-- Extension by `k` zeros. -/
noncomputable def ext (n k : ℕ) (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin (n + k)) :=
  WithLp.toLp 2 (Fin.append (fun j => x j) fun _ => 0)

/-- The first `n` coordinates. -/
noncomputable def trunc (n k : ℕ) :
    EuclideanSpace ℂ (Fin (n + k)) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun y := WithLp.toLp 2 fun j => y (Fin.castAdd k j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem trunc_apply {n k : ℕ} (y : EuclideanSpace ℂ (Fin (n + k))) (j : Fin n) :
    trunc n k y j = y (Fin.castAdd k j) := rfl

/-- The last `k` coordinates. -/
noncomputable def tail (n k : ℕ) (y : EuclideanSpace ℂ (Fin (n + k))) : EuclideanSpace ℂ (Fin k) :=
  WithLp.toLp 2 fun j => y (Fin.natAdd n j)

/-- The rows `k, …, n + k - 1`. -/
def hi (n k : ℕ) (i : Fin n) : Fin (n + k) := ⟨k + i, by omega⟩

/-- The rows `0, …, k - 1`. -/
def lo (n k : ℕ) (i : Fin k) : Fin (n + k) := ⟨i, by omega⟩

theorem sum_lo_hi {n k : ℕ} (f : Fin (n + k) → ℝ) :
    ∑ p, f p = ∑ i, f (lo n k i) + ∑ i, f (hi n k i) := by
  rw [← Equiv.sum_comp (finCongr (add_comm k n)) f, Fin.sum_univ_add]
  rfl

theorem norm_sq_trunc_tail {n k : ℕ} (y : EuclideanSpace ℂ (Fin (n + k))) :
    ‖y‖ ^ 2 = ‖trunc n k y‖ ^ 2 + ‖tail n k y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  rfl

theorem trunc_ext {n k : ℕ} (x : EuclideanSpace ℂ (Fin n)) : trunc n k (ext n k x) = x := by
  ext j
  simp [trunc_apply, ext]

theorem tail_ext {n k : ℕ} (x : EuclideanSpace ℂ (Fin n)) : tail n k (ext n k x) = 0 := by
  ext j
  simp [tail, ext]

theorem norm_ext {n k : ℕ} (x : EuclideanSpace ℂ (Fin n)) : ‖ext n k x‖ = ‖x‖ := by
  have h := norm_sq_trunc_tail (ext n k x)
  rw [trunc_ext, tail_ext, norm_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

variable (c : ℤ →₀ ℂ)

/-- The part of `T_{n+k}(c)` in the rows `k, …` and the last `k` columns, applied to the tail. -/
noncomputable def corner (n k : ℕ) (u : EuclideanSpace ℂ (Fin k)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => ∑ l : Fin k, c (((k : ℤ) + (i : ℕ)) - ((n : ℤ) + (l : ℕ))) * u l

theorem toeplitz_hi {n k : ℕ} (y : EuclideanSpace ℂ (Fin (n + k))) (i : Fin n) :
    toEuclideanLin (toeplitz (n + k) c) y (hi n k i) =
      toEuclideanLin (toeplitz n (shift (-k) c)) (trunc n k y) i +
        corner c n k (tail n k y) i := by
  rw [toE_apply, toE_apply, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toeplitz_apply, toeplitz_apply, shift_apply, trunc_apply]
  congr 2
  simp only [hi, Fin.val_castAdd]
  push_cast
  ring

theorem norm_hi_le {n k : ℕ} (v : EuclideanSpace ℂ (Fin (n + k))) (u : EuclideanSpace ℂ (Fin n))
    (h : ∀ i, u i = v (hi n k i)) : ‖u‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_lo_hi]
  simp_rw [h]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)

theorem norm_hi_eq {n k : ℕ} (v : EuclideanSpace ℂ (Fin (n + k))) (u : EuclideanSpace ℂ (Fin n))
    (h : ∀ i, u i = v (hi n k i)) (h0 : ∀ l, v (lo n k l) = 0) : ‖u‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, sum_lo_hi]
  simp [h, h0]

theorem toeplitz_hi_ext {n k : ℕ} (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    toEuclideanLin (toeplitz n (shift (-k) c)) x i =
      toEuclideanLin (toeplitz (n + k) c) (ext n k x) (hi n k i) := by
  rw [toeplitz_hi, trunc_ext, tail_ext]
  simp [corner]

/-- The gap: all singular values of `T_n(z^{-k} c)` but the last `k` are at least `gap c 1`. -/
theorem gap_le_sv_neg {n k i : ℕ} (hi' : i + k < n) :
    gap c 1 ≤ sv (toeplitz n (shift (-k) c)) i := by
  let g : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (Fin k → ℂ) :=
    (Matrix.of fun (l : Fin k) (j : Fin n) => c ((l : ℤ) - (j : ℤ))).mulVecLin ∘ₗ
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
  refine le_singularValues _ (LinearMap.ker g) ?_ fun x hx => ?_
  · have h1 := g.finrank_range_add_finrank_ker
    have h2 : finrank ℂ (LinearMap.range g) ≤ k := by
      simpa using (LinearMap.range g).finrank_le
    rw [finrank_euclideanSpace_fin] at h1
    omega
  · rw [norm_hi_eq (toEuclideanLin (toeplitz (n + k) c) (ext n k x)) _
      (toeplitz_hi_ext c x) ?_, ← norm_ext (k := k) x]
    · exact gap_mul_norm_le c _
    · intro l
      have := congrFun (LinearMap.mem_ker.1 hx) l
      rw [toE_apply, Fin.sum_univ_add]
      simp only [toeplitz_apply, ext, Fin.append_left, Fin.append_right, mul_zero,
        Finset.sum_const_zero, add_zero]
      exact this

theorem norm_sq_smul_add {n k : ℕ} (y : EuclideanSpace ℂ (Fin (n + k))) (α β : ℝ) :
    ∃ z : EuclideanSpace ℂ (Fin (n + k)), trunc n k z = (α : ℂ) • trunc n k y ∧
      tail n k z = (β : ℂ) • tail n k y ∧
      ‖z‖ ^ 2 = α ^ 2 * ‖trunc n k y‖ ^ 2 + β ^ 2 * ‖tail n k y‖ ^ 2 := by
  let z : EuclideanSpace ℂ (Fin (n + k)) := WithLp.toLp 2 (Fin.append
    (fun j => (α : ℂ) * y (Fin.castAdd k j)) fun l => (β : ℂ) * y (Fin.natAdd n l))
  have h1 : trunc n k z = (α : ℂ) • trunc n k y := by ext j; simp [trunc_apply, z]
  have h2 : tail n k z = (β : ℂ) • tail n k y := by ext j; simp [tail, z]
  refine ⟨z, h1, h2, ?_⟩
  rw [norm_sq_trunc_tail, h1, h2, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

theorem corner_smul {n k : ℕ} (β : ℂ) (u : EuclideanSpace ℂ (Fin k)) :
    corner c n k (β • u) = β • corner c n k u := by
  ext i
  simp only [corner, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- If the rows `k, …` of `T_{n+k}(c) y` vanish, then
`‖y‖ ‖T_n(b) y'‖ ≤ ‖c‖_∞ ‖y'‖ ‖y''‖` for the first `n` coordinates `y'` and the last `k`
coordinates `y''` of `y`. -/
theorem norm_mul_norm_le {n k : ℕ} (y : EuclideanSpace ℂ (Fin (n + k)))
    (hy : ∀ i, toEuclideanLin (toeplitz (n + k) c) y (hi n k i) = 0) :
    ‖y‖ * ‖toEuclideanLin (toeplitz n (shift (-k) c)) (trunc n k y)‖ ≤
      supNorm c 1 * (‖trunc n k y‖ * ‖tail n k y‖) := by
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact mul_nonneg (supNorm_nonneg _ _) (by positivity)
  set A := toEuclideanLin (toeplitz n (shift (-k) c))
  obtain ⟨z, hz1, hz2, hz3⟩ := norm_sq_smul_add y (‖tail n k y‖ ^ 2) (-‖trunc n k y‖ ^ 2)
  have hcorner : corner c n k (tail n k y) = -A (trunc n k y) := by
    ext i
    have := hy i
    rw [toeplitz_hi] at this
    exact eq_neg_of_add_eq_zero_right this
  have hrow : ∀ i, (((‖y‖ ^ 2 : ℝ) : ℂ) • A (trunc n k y)) i =
      toEuclideanLin (toeplitz (n + k) c) z (hi n k i) := fun i => by
    rw [toeplitz_hi, hz1, hz2, corner_smul, hcorner, norm_sq_trunc_tail y, map_smul]
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    push_cast
    ring
  have h1 := norm_hi_le _ _ hrow
  rw [norm_smul, norm_ofReal_of_nonneg (by positivity)] at h1
  have h2 := h1.trans (norm_toeplitz_apply_le c z)
  have h3 : ‖z‖ = ‖trunc n k y‖ * ‖tail n k y‖ * ‖y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hz3, mul_pow, norm_sq_trunc_tail y]
    ring
  rw [h3] at h2
  refine le_of_mul_le_mul_left ?_ h0
  calc ‖y‖ * (‖y‖ * ‖A (trunc n k y)‖) = ‖y‖ ^ 2 * ‖A (trunc n k y)‖ := by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- The decay of the tail: if the rows `k, …` of `T_{n+k}(c) y` vanish, then
`r^n gap(c, r) ‖y''‖ ≤ r^{k-1} ‖c‖_∞ ‖y‖` for `r ≥ 1`. -/
theorem tail_le {n k : ℕ} {r : ℝ} (hr : 1 ≤ r) (y : EuclideanSpace ℂ (Fin (n + k)))
    (hy : ∀ i, toEuclideanLin (toeplitz (n + k) c) y (hi n k i) = 0) :
    r ^ n * (gap c r * ‖tail n k y‖) ≤ r ^ ((k : ℤ) - 1) * (supNorm c 1 * ‖y‖) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  let w : EuclideanSpace ℂ (Fin (n + k)) := WithLp.toLp 2 fun j => (r : ℂ) ^ (j : ℕ) * y j
  have h1 := gap_mul_norm_le (dil r c) w
  rw [gap_dil hr0] at h1
  have h2 : ‖toEuclideanLin (toeplitz (n + k) (dil r c)) w‖ ≤
      r ^ ((k : ℤ) - 1) * ‖toEuclideanLin (toeplitz (n + k) c) y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [toeplitz_dil_apply hr0 c y w (fun _ => rfl) p, norm_mul, mul_pow, norm_pow,
      norm_ofReal_of_nonneg hr0.le]
    by_cases hp : (p : ℕ) < k
    · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ hr (by omega)
    · have : p = hi n k ⟨(p : ℕ) - k, by omega⟩ := by
        ext; simp only [hi]; omega
      rw [this, hy]
      simp
  have h3 : r ^ n * ‖tail n k y‖ ≤ ‖w‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h4 := norm_sq_trunc_tail w
    have h5 : (r ^ n * ‖tail n k y‖) ^ 2 ≤ ‖tail n k w‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      have : tail n k w l = (r : ℂ) ^ (n + (l : ℕ)) * tail n k y l := by simp [tail, w]
      rw [this, norm_mul, mul_pow, norm_pow, norm_ofReal_of_nonneg hr0.le]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ hr (by omega)) 2) (by positivity)
    nlinarith [sq_nonneg ‖trunc n k w‖]
  calc r ^ n * (gap c r * ‖tail n k y‖) = gap c r * (r ^ n * ‖tail n k y‖) := by ring
    _ ≤ gap c r * ‖w‖ := mul_le_mul_of_nonneg_left h3 (gap_nonneg _ _)
    _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_toeplitz_apply_le c y) (by positivity)

/-- The last `k` singular values of `T_n(z^{-k} c)`. -/
theorem sv_neg_le {n k i : ℕ} {r : ℝ} (hr : 1 ≤ r) (hgap : 0 < gap c r) (hi' : n ≤ i + k) :
    sv (toeplitz n (shift (-k) c)) i ≤
      supNorm c 1 ^ 2 / gap c r * r ^ (-((n : ℤ) + 1 - k)) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hK := supNorm_nonneg c 1
  set θ := supNorm c 1 / gap c r * r ^ (-((n : ℤ) + 1 - k)) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hgoal : supNorm c 1 ^ 2 / gap c r * r ^ (-((n : ℤ) + 1 - k)) = supNorm c 1 * θ := by
    rw [hθ]; ring
  rw [hgoal]
  rcases le_or_gt 1 θ with h1 | h1
  · refine singularValues_le _ ⊤ (by positivity) (by simp) fun x _ => ?_
    have h2 := (norm_hi_le _ _ (toeplitz_hi_ext c (k := k) x)).trans (norm_toeplitz_apply_le c _)
    rw [norm_ext] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    nlinarith
  · let g : EuclideanSpace ℂ (Fin (n + k)) →ₗ[ℂ] (Fin n → ℂ) :=
      (LinearMap.funLeft ℂ ℂ (hi n k)) ∘ₗ
        (WithLp.linearEquiv 2 ℂ (Fin (n + k) → ℂ)).toLinearMap ∘ₗ
          toEuclideanLin (toeplitz (n + k) c)
    have hg : ∀ y ∈ LinearMap.ker g,
        ∀ i, toEuclideanLin (toeplitz (n + k) c) y (hi n k i) = 0 :=
      fun y hy i => congrFun (LinearMap.mem_ker.1 hy) i
    have htail : ∀ y ∈ LinearMap.ker g, ‖tail n k y‖ ≤ θ * ‖y‖ := fun y hy => by
      have h2 := tail_le c hr y (hg y hy)
      have h3 : r ^ (-((n : ℤ) + 1 - k)) = r ^ ((k : ℤ) - 1) / r ^ n := by
        rw [← zpow_natCast, ← zpow_sub₀ hr0.ne']
        congr 1
        ring
      have h4 : r ^ n * gap c r * ‖tail n k y‖ ≤ r ^ n * gap c r * (θ * ‖y‖) := by
        rw [hθ, h3]
        calc _ = r ^ n * (gap c r * ‖tail n k y‖) := by ring
          _ ≤ _ := h2
          _ = _ := by field_simp
      exact le_of_mul_le_mul_left h4 (by positivity)
    have hinj : ∀ y ∈ LinearMap.ker g, trunc n k y = 0 → y = 0 := fun y hy h0 => by
      by_contra hne
      have hpos : 0 < ‖y‖ := norm_pos_iff.2 hne
      have h2 := norm_sq_trunc_tail y
      rw [h0, norm_zero] at h2
      have h3 := htail y hy
      have h4 : ‖y‖ = ‖tail n k y‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
      nlinarith
    refine singularValues_le _ ((LinearMap.ker g).map (trunc n k)) (by positivity) ?_ ?_
    · have h2 := g.finrank_range_add_finrank_ker
      have h3 : finrank ℂ (LinearMap.range g) ≤ n := by
        simpa using (LinearMap.range g).finrank_le
      have h4 : finrank ℂ ((LinearMap.ker g).map (trunc n k)) = finrank ℂ (LinearMap.ker g) := by
        rw [← LinearMap.range_domRestrict]
        refine LinearMap.finrank_range_of_inj ?_
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        exact fun y h => Subtype.ext (hinj y y.2 h)
      rw [finrank_euclideanSpace_fin] at h2 ⊢
      omega
    · rintro _ ⟨y, hy, rfl⟩
      rcases (norm_nonneg y).eq_or_lt with h0 | h0
      · rw [norm_eq_zero.1 h0.symm]; simp
      have h2 := norm_mul_norm_le c y (hg y hy)
      refine le_of_mul_le_mul_left (h2.trans ?_) h0
      calc supNorm c 1 * (‖trunc n k y‖ * ‖tail n k y‖)
          ≤ supNorm c 1 * (‖trunc n k y‖ * (θ * ‖y‖)) := by gcongr; exact htail y hy
        _ = _ := by ring

end ToeplitzSplitting
