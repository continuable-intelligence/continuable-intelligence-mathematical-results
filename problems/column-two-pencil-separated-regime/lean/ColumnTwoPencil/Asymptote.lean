import ColumnTwoPencil.Near

set_option autoImplicit false

/-!
# The zero on the vertical asymptote (even `n`)

Let `n` be even, `s = (n + 1)/2` the mean of the roots of `T_n`, `H_k = hasseDeriv k T_n`, and
`sgn = Re(i^n) = ±1`. With `t = ε^{1/(n−1)}` and `z = (s + ξ) + i η/t`, Taylor's formula at `s + ξ`
gives `t^(n−1) Im T_n(z) = P` and `t^n Re T_n(z) − 2 Re z Im z · t = Q`, where
`P = Σ_k Im(i^k) H_k(s + ξ) η^k t^(n−1−k)` and `Q = Σ_k Re(i^k) H_k(s + ξ) η^k t^(n−k) − 2(s + ξ)η`
are polynomials in `(t, ξ, η)` (`asymMap`, `asym_to_member`). At `t = 0` only the top terms survive:
`P = −sgn · n ξ η^(n−1)` (because `H_(n−1)(x) = n(x − s)`) and `Q = sgn η^n − 2(s + ξ)η`
(`asymMap_zero`). The point `(0, η*)`, `η*^(n−1) = 2s · sgn`, is a zero with derivative
`v ↦ (−2ns v₁, 2s(n − 1)v₂ − 2η* v₁)`, injective; persistence gives a zero of the member with
`|z| ≍ 1/t` (`asym_piece`).
-/

open Polynomial Filter Topology

namespace ColumnTwoPencil

/-- The mean `s = (n + 1)/2` of the roots of `T_n`. -/
noncomputable def sMean (n : ℕ) : ℝ := ((n : ℝ) + 1) / 2

/-- `sgn = Re(i^n)`. -/
noncomputable def sgnI (n : ℕ) : ℝ := (Complex.I ^ n).re

theorem sMean_pos (n : ℕ) : 0 < sMean n := by
  rw [sMean]
  positivity

theorem monic_Tr (n : ℕ) : (Tr n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem sum_range_succ_cast (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem coeff_Tr_pred {n : ℕ} (hn : 1 ≤ n) :
    (Tr n).coeff (n - 1) = -((n : ℝ) * ((n : ℝ) + 1) / 2) := by
  have h := prod_X_sub_C_nextCoeff (s := Finset.range n) (fun k : ℕ => (k : ℝ) + 1)
  rw [← Tr, nextCoeff_of_natDegree_pos (by rw [natDegree_Tr]; omega), natDegree_Tr,
    sum_range_succ_cast] at h
  exact h

theorem eval_hasseDeriv_top (n : ℕ) (x : ℝ) : (hasseDeriv n (Tr n)).eval x = 1 := by
  have hd : (hasseDeriv n (Tr n)).natDegree = 0 := by
    rw [natDegree_hasseDeriv, natDegree_Tr, Nat.sub_self]
  rw [eq_C_of_natDegree_eq_zero hd, eval_C, hasseDeriv_coeff, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul]
  have := (monic_Tr n).coeff_natDegree
  rwa [natDegree_Tr] at this

theorem eval_hasseDeriv_pred {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (hasseDeriv (n - 1) (Tr n)).eval x = n * (x - sMean n) := by
  have hd : (hasseDeriv (n - 1) (Tr n)).natDegree ≤ 1 := by
    rw [natDegree_hasseDeriv, natDegree_Tr]
    omega
  rw [eq_X_add_C_of_natDegree_le_one hd]
  simp only [eval_add, eval_mul, eval_C, eval_X, hasseDeriv_coeff, zero_add]
  have h1 : 1 + (n - 1) = n := by omega
  rw [h1, Nat.choose_self, Nat.cast_one, one_mul, coeff_Tr_pred hn]
  have h2 : (Tr n).coeff n = 1 := by
    have := (monic_Tr n).coeff_natDegree
    rwa [natDegree_Tr] at this
  have h3 : (n.choose (n - 1) : ℝ) = n := by
    rw [Nat.choose_symm (by omega), Nat.choose_one_right]
  rw [h2, h3, sMean]
  ring

theorem hasseDeriv_Tr_eq_zero (n : ℕ) {k : ℕ} (hk : n < k) : hasseDeriv k (Tr n) = 0 :=
  hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw [natDegree_Tr]; exact hk)

theorem I_pow_im_of_even {n : ℕ} (he : Even n) : (Complex.I ^ n).im = 0 := by
  obtain ⟨m, rfl⟩ := he
  rw [← two_mul, pow_mul, Complex.I_sq]
  rw [show ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

theorem I_pow_re_of_even {n : ℕ} (he : Even n) : sgnI n = (-1 : ℝ) ^ (n / 2) := by
  obtain ⟨m, rfl⟩ := he
  rw [sgnI, ← two_mul, pow_mul, Complex.I_sq, Nat.mul_div_cancel_left m two_pos]
  rw [show ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

theorem sgnI_sq {n : ℕ} (he : Even n) : sgnI n ^ 2 = 1 := by
  rw [I_pow_re_of_even he, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem sgnI_ne_zero {n : ℕ} (he : Even n) : sgnI n ≠ 0 := by
  intro h
  have := sgnI_sq he
  rw [h] at this
  norm_num at this

theorem I_pow_pred {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    (Complex.I ^ (n - 1)).im = -sgnI n ∧ (Complex.I ^ (n - 1)).re = 0 := by
  have h : Complex.I ^ n = Complex.I ^ (n - 1) * Complex.I := by
    rw [← pow_succ]
    congr 1
    omega
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, add_zero] at hre him
  rw [I_pow_im_of_even he] at him
  refine ⟨?_, him.symm⟩
  rw [sgnI, hre]
  ring

/-- `Im P(x + iy) = Σ_k Im(i^k) H_k(x) y^k`. -/
theorem im_eval_map_ofReal_sum (P : ℝ[X]) (x y : ℝ) :
    ((P.map Complex.ofRealHom).eval ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      ∑ k ∈ Finset.range (P.natDegree + 2),
        (Complex.I ^ k).im * (hasseDeriv k P).eval x * y ^ k := by
  rw [eval_map_ofReal_add, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- The rescaled map `(t, (ξ, η)) ↦ (P, Q)` of the vertical asymptote. -/
noncomputable def asymMap (n : ℕ) (q : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (∑ k ∈ Finset.range (n + 2), (Complex.I ^ k).im * (hasseDeriv k (Tr n)).eval (sMean n + q.2.1) *
      q.2.2 ^ k * q.1 ^ (n - 1 - k),
    ∑ k ∈ Finset.range (n + 2), (Complex.I ^ k).re * (hasseDeriv k (Tr n)).eval (sMean n + q.2.1) *
      q.2.2 ^ k * q.1 ^ (n - k) - 2 * (sMean n + q.2.1) * q.2.2)

theorem contDiff_asymMap (n : ℕ) : ContDiff ℝ 1 (asymMap n) := by
  have hx : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) => sMean n + q.2.1) :=
    contDiff_const.add (contDiff_fst.comp contDiff_snd)
  have hη : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) => q.2.2) := contDiff_snd.comp contDiff_snd
  have ht : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) => q.1) := contDiff_fst
  unfold asymMap
  refine ContDiff.prodMk ?_ ?_
  · refine ContDiff.sum fun k _ => ?_
    exact ((contDiff_const.mul ((contDiff_eval_real _).comp hx)).mul (hη.pow k)).mul (ht.pow _)
  · refine ContDiff.sub (ContDiff.sum fun k _ => ?_) ((contDiff_const.mul hx).mul hη)
    exact ((contDiff_const.mul ((contDiff_eval_real _).comp hx)).mul (hη.pow k)).mul (ht.pow _)

/-- At `t = 0` only the top terms of `P` and `Q` survive. -/
theorem asymMap_zero {n : ℕ} (hn : 1 ≤ n) (he : Even n) (p : ℝ × ℝ) :
    asymMap n (0, p) = (-sgnI n * n * p.1 * p.2 ^ (n - 1),
      sgnI n * p.2 ^ n - 2 * (sMean n + p.1) * p.2) := by
  refine Prod.ext ?_ ?_
  · simp only [asymMap]
    rw [Finset.sum_eq_single (n - 1)]
    · rw [(I_pow_pred hn he).1, eval_hasseDeriv_pred hn, Nat.sub_self, pow_zero, mul_one]
      ring
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rcases (by omega : k < n - 1 ∨ k = n ∨ k = n + 1) with h | h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [h, I_pow_im_of_even he]
        ring
      · rw [h, hasseDeriv_Tr_eq_zero n (by omega), eval_zero]
        ring
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · simp only [asymMap]
    rw [Finset.sum_eq_single n]
    · rw [eval_hasseDeriv_top, Nat.sub_self, pow_zero, mul_one, mul_one, sgnI]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rcases (by omega : k < n ∨ k = n + 1) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [h, hasseDeriv_Tr_eq_zero n (by omega), eval_zero]
        ring
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

/-- A zero of the rescaled map at `t > 0` is a zero `(s + ξ) + iη/t` of the member at
`ε = t^(n−1)`. -/
theorem asym_to_member {n : ℕ} (hn : 1 ≤ n) (he : Even n) {t : ℝ} (ht : 0 < t) {p : ℝ × ℝ}
    (h : asymMap n (t, p) = 0) :
    toC (sMean n + p.1, p.2 / t) ∈ memberZeros n (t ^ (n - 1)) := by
  have ht0 : t ≠ 0 := ht.ne'
  set x := sMean n + p.1 with hx
  set η := p.2 with hη
  have hP : ∑ k ∈ Finset.range (n + 2), (Complex.I ^ k).im * (hasseDeriv k (Tr n)).eval x *
      η ^ k * t ^ (n - 1 - k) = t ^ (n - 1) * ((Tn n).eval (toC (x, η / t))).im := by
    rw [eval_Tn_toC, im_eval_map_ofReal_sum, natDegree_Tr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rcases (by omega : k ≤ n - 1 ∨ k = n ∨ k = n + 1) with h | h | h
    · have e : t ^ (n - 1) = t ^ (n - 1 - k) * t ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [e, div_pow]
      field_simp
    · rw [h, I_pow_im_of_even he]
      ring
    · rw [h, hasseDeriv_Tr_eq_zero n (by omega), eval_zero]
      ring
  have hQ : ∑ k ∈ Finset.range (n + 2), (Complex.I ^ k).re * (hasseDeriv k (Tr n)).eval x *
      η ^ k * t ^ (n - k) = t ^ n * ((Tn n).eval (toC (x, η / t))).re := by
    rw [eval_Tn_toC, re_eval_map_ofReal, reT, natDegree_Tr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rcases (by omega : k ≤ n ∨ k = n + 1) with h | h
    · have e : t ^ n = t ^ (n - k) * t ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [e, div_pow]
      field_simp
    · rw [h, hasseDeriv_Tr_eq_zero n (by omega), eval_zero]
      ring
  have h1 : (asymMap n (t, p)).1 = 0 := by rw [h]; rfl
  have h2 : (asymMap n (t, p)).2 = 0 := by rw [h]; rfl
  simp only [asymMap] at h1 h2
  rw [← hx, ← hη] at h1 h2
  rw [hP] at h1
  rw [hQ] at h2
  have hpow : t ^ n = t ^ (n - 1) * t := by
    rw [← pow_succ]
    congr 1
    omega
  rw [mem_zeroSet_iff n (pow_ne_zero _ ht0), toC_re, toC_im]
  refine ⟨(mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ ht0), ?_⟩
  have h3 : t * (t ^ (n - 1) * ((Tn n).eval (toC (x, η / t))).re - 2 * x * (η / t)) = 0 := by
    rw [← h2, hpow]
    field_simp
  have := (mul_eq_zero.mp h3).resolve_left ht0
  linarith

/-- The base point `η* = sgn · (2s)^{1/(n−1)}`, so that `η*^(n−1) = 2s · sgn`. -/
noncomputable def etaStar (n : ℕ) : ℝ := sgnI n * (2 * sMean n) ^ (((n - 1 : ℕ) : ℝ)⁻¹)

theorem etaStar_pow {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    etaStar n ^ (n - 1) = 2 * sMean n * sgnI n := by
  obtain ⟨m, hm⟩ := he
  have hsg : sgnI n ^ (n - 1) = sgnI n := by
    have e : n - 1 = 2 * (m - 1) + 1 := by omega
    rw [e, pow_succ, pow_mul, sgnI_sq ⟨m, hm⟩, one_pow, one_mul]
  rw [etaStar, mul_pow, hsg, Real.rpow_inv_natCast_pow (by linarith [sMean_pos n]) (by omega)]
  ring

theorem etaStar_ne_zero {n : ℕ} (hn : 2 ≤ n) (he : Even n) : etaStar n ≠ 0 := by
  intro h
  have := etaStar_pow hn he
  rw [h, zero_pow (by omega)] at this
  have h2 := sMean_pos n
  have h3 := sgnI_ne_zero he
  have : 2 * sMean n * sgnI n ≠ 0 := by positivity
  simp_all

/-- Persistence: the zero `(0, η*)` of the map at `t = 0` persists. -/
theorem asym_persist {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    ∀ U ∈ 𝓝 ((0 : ℝ), etaStar n), ∀ᶠ t in 𝓝 (0 : ℝ), ∃ p ∈ U, asymMap n (t, p) = 0 := by
  set η := etaStar n with hη
  set sg := sgnI n with hsg
  set s := sMean n with hs
  have hpow := etaStar_pow hn he
  rw [← hη, ← hs, ← hsg] at hpow
  have hsq : sg ^ 2 = 1 := sgnI_sq he
  have hkey : sg * η ^ (n - 1) = 2 * s := by
    rw [hpow]
    linear_combination (2 * s) * hsq
  have hn1 : (1 : ℕ) ≤ n := by omega
  refine persist_of_hasDerivAt (contDiff_asymMap n) ?_
    (fun v => (-sg * n * v.1 * η ^ (n - 1),
      sg * n * η ^ (n - 1) * v.2 - 2 * (v.1 * η + s * v.2))) ?_ ?_
  · rw [asymMap_zero hn1 he]
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_zero, add_zero, ← hsg, ← hs]
      have e : η ^ n = η ^ (n - 1) * η := by
        rw [← pow_succ]
        congr 1
        omega
      rw [e]
      linear_combination η * hkey
  · intro v
    have e : (fun r : ℝ => asymMap n (0, ((0 : ℝ), η) + r • v)) = fun r : ℝ =>
        (-sg * n * (r * v.1) * (η + r * v.2) ^ (n - 1),
          sg * (η + r * v.2) ^ n - 2 * (s + r * v.1) * (η + r * v.2)) := by
      funext r
      rw [asymMap_zero hn1 he]
      simp [hsg, hs, add_comm]
    rw [e]
    have h1 : HasDerivAt (fun r : ℝ => r * v.1) v.1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const v.1
    have h2 : HasDerivAt (fun r : ℝ => η + r * v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add η
    have h3 : HasDerivAt (fun r : ℝ => s + r * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add s
    refine HasDerivAt.prodMk ?_ ?_
    · have := ((h1.const_mul (-sg * n)).mul (h2.pow (n - 1)))
      refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp
      · exact Eventually.of_forall fun r => by simp only [Pi.mul_apply, Pi.pow_apply]
    · have := ((h2.pow n).const_mul sg).sub ((h3.const_mul 2).mul h2)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
      · have e2 : η ^ (n - 1) * (n : ℝ) = (n : ℝ) * η ^ (n - 1) := mul_comm _ _
        simp only [zero_mul, add_zero]
        ring
      · exact Eventually.of_forall fun r => by
          simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  · rintro ⟨v1, v2⟩ hv
    have hv1 : -sg * n * v1 * η ^ (n - 1) = 0 := congrArg Prod.fst hv
    have hv2 : sg * n * η ^ (n - 1) * v2 - 2 * (v1 * η + s * v2) = 0 := congrArg Prod.snd hv
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hη0 : η ^ (n - 1) ≠ 0 := pow_ne_zero _ (etaStar_ne_zero hn he)
    have hsg0 : sg ≠ 0 := sgnI_ne_zero he
    have e1 : v1 = 0 := by
      have : v1 * (-sg * n * η ^ (n - 1)) = 0 := by linear_combination hv1
      exact (mul_eq_zero.mp this).resolve_right (by
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsg0) hn0) hη0)
    subst e1
    have hs0 : 0 < s := sMean_pos n
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : v2 * (2 * s * ((n : ℝ) - 1)) = 0 := by
      linear_combination hv2 - (n * v2) * hkey
    have hne : 2 * s * ((n : ℝ) - 1) ≠ 0 := by
      have : 0 < 2 * s * ((n : ℝ) - 1) := by
        have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        positivity
      exact this.ne'
    rw [(mul_eq_zero.mp this).resolve_right hne]
    rfl

/-- Assembled: for even `n ≥ 4` and small `σ > 0` the member at `ε = σ^((n−1)(n−2))` has a zero
`z` with `R < ‖z‖` and `σ^(n−2) ‖z‖ < B` (one `B` for every `R`). -/
theorem asym_piece {n : ℕ} (hn : 3 ≤ n) (he : Even n) :
    ∃ B : ℝ, ∀ R : ℝ, ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ z : ℂ,
      z ∈ memberZeros n (σ ^ ((n - 1) * (n - 2))) ∧ R < ‖z‖ ∧ σ ^ (n - 2) * ‖z‖ < B := by
  set η := etaStar n with hη
  have hη0 : η ≠ 0 := etaStar_ne_zero (by omega) he
  have ha : 0 < |η| := abs_pos.mpr hη0
  set s := sMean n with hs
  have hs0 : 0 < s := sMean_pos n
  refine ⟨s + 1 + (|η| + 1), fun R => ?_⟩
  set U : Set (ℝ × ℝ) := {p | |p.1| < 1 ∧ |η| / 2 < |p.2| ∧ |p.2| < |η| + 1} with hU
  have hUo : IsOpen U := by
    refine (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
  have hU0 : ((0 : ℝ), η) ∈ U := by
    simp only [hU, Set.mem_ofPred_eq, abs_zero]
    exact ⟨one_pos, by linarith, by linarith⟩
  have htend : Tendsto (fun σ : ℝ => σ ^ (n - 2)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_pow_nhdsGT (by omega)).mono_right nhdsWithin_le_nhds
  have hP := htend.eventually (asym_persist (by omega) he U (hUo.mem_nhds hU0))
  filter_upwards [hP, self_mem_nhdsWithin, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1),
    eventually_mul_pow_lt R (half_pos ha) (k := n - 2) (by omega)] with σ ⟨p, hpU, hp0⟩ hσ hσ1 hR
  have hσ0 : 0 < σ := hσ
  have ht : 0 < σ ^ (n - 2) := pow_pos hσ0 _
  have ht1 : σ ^ (n - 2) ≤ 1 := pow_le_one₀ hσ0.le hσ1.2.le
  obtain ⟨hp1, hp2, hp3⟩ := hpU
  refine ⟨toC (s + p.1, p.2 / σ ^ (n - 2)), ?_, ?_, ?_⟩
  · have := asym_to_member (by omega) he ht hp0
    rwa [← pow_mul, mul_comm (n - 2)] at this
  · have him : |p.2 / σ ^ (n - 2)| ≤ ‖toC (s + p.1, p.2 / σ ^ (n - 2))‖ := by
      have := Complex.abs_im_le_norm (toC (s + p.1, p.2 / σ ^ (n - 2)))
      rwa [toC_im] at this
    rw [abs_div, abs_of_pos ht] at him
    have : R < |p.2| / σ ^ (n - 2) := by
      rw [lt_div_iff₀ ht]
      linarith
    linarith
  · have hle := Complex.norm_le_abs_re_add_abs_im (toC (s + p.1, p.2 / σ ^ (n - 2)))
    rw [toC_re, toC_im, abs_div, abs_of_pos ht] at hle
    have hx : |s + p.1| ≤ s + 1 := by
      rw [abs_le]
      constructor <;> linarith [abs_lt.mp hp1]
    calc σ ^ (n - 2) * ‖toC (s + p.1, p.2 / σ ^ (n - 2))‖
        ≤ σ ^ (n - 2) * (|s + p.1| + |p.2| / σ ^ (n - 2)) :=
          mul_le_mul_of_nonneg_left hle ht.le
      _ = σ ^ (n - 2) * |s + p.1| + |p.2| := by field_simp
      _ < s + 1 + (|η| + 1) := by
          have : σ ^ (n - 2) * |s + p.1| ≤ 1 * (s + 1) :=
            mul_le_mul ht1 hx (abs_nonneg _) zero_le_one
          linarith

end ColumnTwoPencil
