import ToeplitzSplitting.Splitting

set_option autoImplicit false

/-!
# Both signs of the index, perturbations, the exponent from the coefficients
-/

namespace ToeplitzSplitting

open Matrix
open scoped Matrix.Norms.L2Operator

theorem sv_le_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, ‖toEuclideanLin A x‖ ≤ ‖toEuclideanLin B x‖ + ε * ‖x‖) (i : ℕ) :
    sv A i ≤ sv B i + ε :=
  singularValues_le_add _ _ (LinearIsometryEquiv.refl ℂ _) hε h i

theorem norm_toE_le {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    ‖toEuclideanLin E x‖ ≤ ‖E‖ * ‖x‖ := l2_opNorm_mulVec E x

/-- Weyl's inequality, upper side. -/
theorem sv_add_le {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) :
    sv (A + E) i ≤ sv A i + ‖E‖ := by
  refine sv_le_add _ _ (norm_nonneg _) (fun x => ?_) i
  rw [map_add, LinearMap.add_apply]
  exact (norm_add_le _ _).trans (by gcongr; exact norm_toE_le E x)

/-- Weyl's inequality, lower side. -/
theorem sv_le_sv_add {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) :
    sv A i ≤ sv (A + E) i + ‖E‖ := by
  have := sv_add_le (A + E) (-E) i
  rwa [add_neg_cancel_right, norm_neg] at this

/-- `‖T_n(e)‖ ≤ ‖e‖_∞`. -/
theorem norm_toeplitz_le (e : ℤ →₀ ℂ) (n : ℕ) : ‖toeplitz n e‖ ≤ supNorm e 1 := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (supNorm_nonneg _ _)
    fun x => norm_toeplitz_apply_le e x

theorem flip_flip (c : ℤ →₀ ℂ) : flip (flip c) = c := by
  ext m
  rw [flip_apply, flip_apply, neg_neg]

theorem sv_flip_le (c : ℤ →₀ ℂ) (n i : ℕ) : sv (toeplitz n (flip c)) i ≤ sv (toeplitz n c) i := by
  let P : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ Fin.revPerm
  have hP : ∀ x j, P x j = x (Fin.rev j) := fun x j => rfl
  have h := singularValues_le_add (toEuclideanLin (toeplitz n (flip c)))
    (toEuclideanLin (toeplitz n c)) P le_rfl (fun x => ?_) i
  · simpa [sv] using h
  · rw [zero_mul, add_zero]
    refine le_of_eq ?_
    rw [← P.norm_map (toEuclideanLin (toeplitz n (flip c)) x)]
    congr 1
    ext i
    rw [hP, toE_apply, toE_apply, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP, toeplitz_apply, toeplitz_apply, flip_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_rev]
    congr 2
    omega

theorem sv_flip (c : ℤ →₀ ℂ) (n i : ℕ) : sv (toeplitz n (flip c)) i = sv (toeplitz n c) i :=
  le_antisymm (sv_flip_le c n i) (by simpa [flip_flip] using sv_flip_le (flip c) n i)

/-- The index `κ` of `c` is the index `-κ` of `c(1/z)`. -/
theorem sv_shift_flip (c : ℤ →₀ ℂ) (κ : ℤ) (n i : ℕ) :
    sv (toeplitz n (shift κ c)) i = sv (toeplitz n (shift (-κ) (flip c))) i := by
  rw [← flip_shift, sv_flip]

/-- Item 1. -/
theorem gap_le_sv (c : ℤ →₀ ℂ) (κ : ℤ) {n i : ℕ} (hi : i + κ.natAbs < n) :
    gap c 1 ≤ sv (toeplitz n (shift κ c)) i := by
  rcases le_total κ 0 with hκ | hκ
  · have h := gap_le_sv_neg c (k := κ.natAbs) hi
    rwa [show (-(κ.natAbs : ℤ)) = κ by omega] at h
  · have h := gap_le_sv_neg (flip c) (k := κ.natAbs) hi
    rwa [show (-(κ.natAbs : ℤ)) = -κ by omega, ← sv_shift_flip, gap_flip one_pos, inv_one] at h

theorem sv_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) : 0 ≤ sv A i :=
  LinearMap.singularValues_nonneg _ _

theorem decay_pos (κ : ℤ) (n : ℕ) (γ : ℝ) : 0 < decay κ n γ := Real.exp_pos _

theorem decay_abs (κ : ℤ) (n : ℕ) {γ γ' : ℝ} (h : |γ| = |γ'|) : decay κ n γ = decay κ n γ' := by
  rw [decay, h, decay]

theorem exp_zpow (γ : ℝ) (m : ℤ) : Real.exp γ ^ m = Real.exp (m * γ) := by
  rw [mul_comm, Real.exp_mul, Real.rpow_intCast]

theorem sv_neg_le_decay (c : ℤ →₀ ℂ) {κ : ℤ} (hκ : κ ≤ 0) {n i : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : 0 < gap c (Real.exp γ)) (hi : n ≤ i + κ.natAbs) :
    sv (toeplitz n (shift κ c)) i ≤ supNorm c 1 ^ 2 / gap c (Real.exp γ) * decay κ n γ := by
  have h := sv_neg_le c (Real.one_le_exp hγ) hgap hi
  rw [show (-(κ.natAbs : ℤ)) = κ by omega] at h
  refine h.trans_eq ?_
  congr 1
  rw [decay, abs_of_nonneg hγ, exp_zpow]
  congr 1
  rw [Int.cast_neg, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_one]
  ring

/-- Item 2. -/
theorem sv_le (c : ℤ →₀ ℂ) (κ : ℤ) {n i : ℕ} {γ : ℝ} (hκγ : (κ : ℝ) * γ ≤ 0)
    (hgap : 0 < gap c (Real.exp γ)) (hi : n ≤ i + κ.natAbs) :
    sv (toeplitz n (shift κ c)) i ≤ supNorm c 1 ^ 2 / gap c (Real.exp γ) * decay κ n γ := by
  rcases lt_trichotomy κ 0 with hκ | hκ | hκ
  · have hκ' : (κ : ℝ) < 0 := by exact_mod_cast hκ
    exact sv_neg_le_decay c hκ.le (by nlinarith) hgap hi
  · have : sv (toeplitz n (shift κ c)) i = 0 :=
      LinearMap.singularValues_of_finrank_le _ (by subst hκ; simpa using hi)
    rw [this]
    exact mul_nonneg (by positivity) (decay_pos _ _ _).le
  · have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
    have hγ : γ ≤ 0 := by nlinarith
    have hg : gap (flip c) (Real.exp (-γ)) = gap c (Real.exp γ) := by
      rw [gap_flip (Real.exp_pos _), ← Real.exp_neg, neg_neg]
    have h := sv_neg_le_decay (flip c) (κ := -κ) (by omega) (neg_nonneg.2 hγ) (by rwa [hg])
      (by simpa using hi)
    rw [← sv_shift_flip, hg] at h
    refine h.trans ?_
    have h1 : decay (-κ) n (-γ) = decay κ n γ := by simp [decay]
    rw [h1]
    have := supNorm_flip c
    have h0 := supNorm_nonneg (flip c) 1
    have := (decay_pos κ n γ).le
    gcongr

theorem abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h])]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
    have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [sq_nonneg (Real.exp x - Real.exp (-x)), Real.add_one_le_exp x,
      Real.add_one_le_exp (-x)]

theorem offSum_nonneg (c : ℤ →₀ ℂ) : 0 ≤ offSum c := Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The gap on the circle `|z| = e^γ` from the coefficients. -/
theorem gap_le_gap_exp_add (c : ℤ →₀ ℂ) (γ : ℝ) :
    gap c 1 ≤ gap c (Real.exp γ) +
      ∑ m ∈ c.support, ‖c m‖ * |Real.exp (m * γ) - 1| := by
  have hne : (Real.exp γ : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos γ).ne'
  refine gap_le_add (Real.exp_pos γ).le (fun z => z / (Real.exp γ : ℝ)) (fun z hz => ?_)
    fun z hz => ?_
  · rw [norm_div, hz, norm_ofReal_of_nonneg (Real.exp_pos γ).le, div_self (Real.exp_pos γ).ne']
  · rw [symbol, symbol, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    set u := z / ((Real.exp γ : ℝ) : ℂ) with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_div, hz, norm_ofReal_of_nonneg (Real.exp_pos γ).le,
        div_self (Real.exp_pos γ).ne']
    have hz' : z = (Real.exp γ : ℝ) * u := by rw [hu, mul_div_cancel₀ _ hne]
    have h1 : c m * z ^ m - c m * u ^ m =
        c m * u ^ m * ((Real.exp (m * γ) - 1 : ℝ) : ℂ) := by
      rw [hz', mul_zpow, ← exp_zpow]
      push_cast
      ring
    rw [h1, norm_mul, norm_mul, norm_zpow, hu1, _root_.one_zpow, mul_one, Complex.norm_real,
      Real.norm_eq_abs]

/-- An admissible exponent from the coefficients. -/
theorem half_gap_le (c : ℤ →₀ ℂ) {L : ℝ} (hcL : offSum c ≤ L) {s : ℕ}
    (hs : ∀ m : ℤ, c m ≠ 0 → m.natAbs ≤ s) {γ : ℝ}
    (hγ : |γ| ≤ Real.log (1 + gap c 1 / (2 * L)) / s) :
    gap c 1 / 2 ≤ gap c (Real.exp γ) := by
  have h0 := gap_le_gap_exp_add c γ
  set d := gap c 1
  have hd : 0 ≤ d := gap_nonneg _ _
  have hL0 : 0 ≤ L := (offSum_nonneg c).trans hcL
  have harg : 1 ≤ 1 + d / (2 * L) := by
    have : 0 ≤ d / (2 * L) := by positivity
    linarith
  have hsγ : s * |γ| ≤ Real.log (1 + d / (2 * L)) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simpa using Real.log_nonneg harg
    · have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
      rwa [le_div_iff₀ hs', mul_comm] at hγ
  have hsum : ∑ m ∈ c.support, ‖c m‖ * |Real.exp (m * γ) - 1| ≤ d / 2 := by
    have h1 : ∑ m ∈ c.support, ‖c m‖ * |Real.exp (m * γ) - 1| =
        ∑ m ∈ c.support.erase 0, ‖c m‖ * |Real.exp (m * γ) - 1| := by
      rw [eq_comm]
      exact Finset.sum_erase _ (by simp)
    have h2 : ∑ m ∈ c.support.erase 0, ‖c m‖ * |Real.exp (m * γ) - 1| ≤
        ∑ m ∈ c.support.erase 0, ‖c m‖ * (d / (2 * L)) := by
      refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hm' := hs m (Finsupp.mem_support_iff.1 (Finset.mem_of_mem_erase hm))
      have hm2 : |(m : ℝ) * γ| ≤ s * |γ| := by
        rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm') (abs_nonneg _)
      have h3 := Real.exp_le_exp.2 (hm2.trans hsγ)
      rw [Real.exp_log (by linarith)] at h3
      linarith [abs_exp_sub_one_le ((m : ℝ) * γ)]
    rw [h1]
    refine h2.trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hcL (by positivity)).trans ?_
    rcases hL0.eq_or_lt with h | h
    · rw [← h, zero_mul]; positivity
    · refine le_of_eq ?_
      field_simp
  linarith

/-- The gap after a perturbation of the symbol. -/
theorem gap_sub_le (c e : ℤ →₀ ℂ) (r : ℝ) (hr : 0 ≤ r) :
    gap c r - supNorm e r ≤ gap (c + e) r := by
  have := gap_le_add (c := c + e) (c' := c) (r := r) (r' := r) (δ := supNorm e r) hr id
    (fun _ h => h) fun z hz => by
      rw [symbol_add, id, add_sub_cancel_left]; exact norm_symbol_le e hz
  linarith

theorem supNorm_shift_le (κ : ℤ) (e : ℤ →₀ ℂ) {r : ℝ} (hr : 0 < r) :
    supNorm (shift κ e) r ≤ r ^ κ * supNorm e r :=
  supNorm_le hr.le fun z hz => by
    have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hz]; exact hr
    rw [symbol_shift κ e hz0, norm_mul, norm_zpow, hz]
    exact mul_le_mul_of_nonneg_left (norm_symbol_le e hz) (by positivity)

theorem toeplitz_add_shift (c e : ℤ →₀ ℂ) (κ : ℤ) (n : ℕ) :
    toeplitz n (shift κ c) + toeplitz n e = toeplitz n (shift κ (c + shift (-κ) e)) := by
  ext i j
  rw [Matrix.add_apply, toeplitz_apply, toeplitz_apply, toeplitz_apply, shift_apply, shift_apply,
    Finsupp.add_apply, shift_apply]
  congr 2
  ring

/-- Item 5, the exponentially small values under a Toeplitz perturbation. -/
theorem sv_add_toeplitz_le (c e : ℤ →₀ ℂ) (κ : ℤ) {n i : ℕ} {γ : ℝ} (hκγ : (κ : ℝ) * γ ≤ 0)
    (h : Real.exp (-((κ : ℝ) * γ)) * supNorm e (Real.exp γ) < gap c (Real.exp γ))
    (hi : n ≤ i + κ.natAbs) :
    sv (toeplitz n (shift κ c) + toeplitz n e) i ≤ (supNorm c 1 + supNorm e 1) ^ 2 /
      (gap c (Real.exp γ) - Real.exp (-((κ : ℝ) * γ)) * supNorm e (Real.exp γ)) *
        decay κ n γ := by
  rw [toeplitz_add_shift]
  have h1 : gap c (Real.exp γ) - Real.exp (-((κ : ℝ) * γ)) * supNorm e (Real.exp γ) ≤
      gap (c + shift (-κ) e) (Real.exp γ) := by
    have h2 := gap_sub_le c (shift (-κ) e) (Real.exp γ) (Real.exp_pos γ).le
    have h3 := supNorm_shift_le (-κ) e (Real.exp_pos γ)
    rw [exp_zpow, Int.cast_neg, neg_mul] at h3
    linarith
  have h4 : supNorm (c + shift (-κ) e) 1 ≤ supNorm c 1 + supNorm e 1 :=
    supNorm_le zero_le_one fun z hz => by
      have hs := supNorm_shift_le (-κ) e one_pos
      rw [_root_.one_zpow, one_mul] at hs
      rw [symbol_add]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_symbol_le c hz) ((norm_symbol_le _ hz).trans hs))
  refine (sv_le _ κ hκγ ((sub_pos.2 h).trans_le h1) hi).trans ?_
  have h5 := supNorm_nonneg (c + shift (-κ) e) 1
  have h6 := (decay_pos κ n γ).le
  have h7 := sub_pos.2 h
  gcongr

theorem main : Statement := by
  intro c κ n
  refine ⟨fun i hi => gap_le_sv c κ hi, fun γ hγ hg i hi => sv_le c κ hγ hg hi, ?_, ?_, ?_⟩
  · intro hd s hs i hi
    set γ := Real.log (1 + gap c 1 / (2 * offSum c)) / s
    have hγ0 : 0 ≤ γ := by
      have : 0 ≤ gap c 1 / (2 * offSum c) := div_nonneg hd.le (by linarith [offSum_nonneg c])
      exact div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg s)
    obtain ⟨γ', hγ', hκ⟩ : ∃ γ' : ℝ, |γ'| = γ ∧ (κ : ℝ) * γ' ≤ 0 := by
      rcases le_total κ 0 with h | h
      · have : (κ : ℝ) ≤ 0 := by exact_mod_cast h
        exact ⟨γ, abs_of_nonneg hγ0, mul_nonpos_of_nonpos_of_nonneg this hγ0⟩
      · have : (0 : ℝ) ≤ κ := by exact_mod_cast h
        exact ⟨-γ, by rw [abs_neg, abs_of_nonneg hγ0],
          mul_nonpos_of_nonneg_of_nonpos this (by linarith)⟩
    have hhalf := half_gap_le c le_rfl hs (γ := γ') hγ'.le
    refine (sv_le c κ hκ (by linarith) hi).trans ?_
    rw [decay_abs κ n (γ := γ') (γ' := γ) (by rw [hγ', abs_of_nonneg hγ0])]
    refine mul_le_mul_of_nonneg_right ?_ (decay_pos κ n γ).le
    rw [div_le_div_iff₀ (by linarith) hd]
    nlinarith [sq_nonneg (supNorm c 1)]
  · refine fun E => ⟨fun i hi => ?_, fun γ hγ hg i hi => ?_⟩
    · linarith [gap_le_sv c κ hi, sv_le_sv_add (toeplitz n (shift κ c)) E i]
    · linarith [sv_le c κ hγ hg hi, sv_add_le (toeplitz n (shift κ c)) E i]
  · refine fun e => ⟨fun i hi => ?_, fun γ hγ hg i hi => sv_add_toeplitz_le c e κ hγ hg hi⟩
    linarith [gap_le_sv c κ hi, sv_le_sv_add (toeplitz n (shift κ c)) (toeplitz n e) i,
      norm_toeplitz_le e n]

end ToeplitzSplitting
