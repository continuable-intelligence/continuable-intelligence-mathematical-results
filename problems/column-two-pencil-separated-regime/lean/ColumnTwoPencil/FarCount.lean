import ColumnTwoPencil.Gather

set_option autoImplicit false

/-!
# The far zeros: count

The nonzero solutions of `w^n = 2 Re w Im w` (`n ≥ 3`) used here are
`w_j = ρ_j e^{iθ_j}`, `θ_j = πj/n`, `ρ_j = s_j^{1/(n−2)}`, `s_j = (−1)^j sin 2θ_j`, for the
indices `j ∈ [1, 2n − 1]` with `s_j > 0` (`farIdx`). Then `w_j^n = ρ_j^n (−1)^j = ρ_j² sin 2θ_j`.
The arguments `θ_j ∈ (0, 2π)` are distinct, so the `w_j` are distinct.

Count, uniform in `n`: the involution `j ↦ 2n − j` of `[1, 2n − 1]` sends `s_j` to `−s_j`, so as
many indices have `s_j > 0` as `s_j < 0`; and `s_j = 0` iff `n ∣ 2j`, that is `2j = n`, `j = n` or
`2j = 3n` (one index for odd `n`, three for even `n`). Hence `|farIdx n| = n − 2 + n % 2`.

Each `w_j` persists (`far_persist`): with `τ = σ^(n−1)` and `ε = σ^((n−1)(n−2))`, the member has a
zero `w/τ` with `w` near `w_j`, of modulus about `ρ_j/σ^(n−1)` (`far_piece`).
-/

open Polynomial Filter Topology

namespace ColumnTwoPencil

/-- The zero set of the member `εT_n + q + conj q`. -/
abbrev memberZeros (n : ℕ) (ε : ℝ) : Set ℂ :=
  HarmonicValenceTwo.zeroSet (C (ε : ℂ) * Tn n + qY) qY

/-- `θ_j = πj/n`. -/
noncomputable def farAngle (n j : ℕ) : ℝ := Real.pi * j / n

/-- `s_j = (−1)^j sin 2θ_j`. -/
noncomputable def farS (n j : ℕ) : ℝ := (-1 : ℝ) ^ j * Real.sin (2 * farAngle n j)

/-- `ρ_j = s_j^{1/(n−2)}`. -/
noncomputable def farRad (n j : ℕ) : ℝ := farS n j ^ (((n - 2 : ℕ) : ℝ)⁻¹)

/-- `w_j = ρ_j e^{iθ_j}` as a pair of reals. -/
noncomputable def farBase (n j : ℕ) : ℝ × ℝ :=
  (farRad n j * Real.cos (farAngle n j), farRad n j * Real.sin (farAngle n j))

/-- The indices `j ∈ [1, 2n − 1]` with `s_j > 0`. -/
noncomputable def farIdx (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * n - 1)).filter (fun j => 0 < farS n j)

theorem toC_farBase (n j : ℕ) :
    toC (farBase n j) = (farRad n j : ℂ) * Complex.exp ((farAngle n j : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [toC_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [toC_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rfl

theorem farRad_pos {n j : ℕ} (hs : 0 < farS n j) : 0 < farRad n j :=
  Real.rpow_pos_of_pos hs _

theorem farRad_pow {n j : ℕ} (hn : 3 ≤ n) (hs : 0 < farS n j) :
    farRad n j ^ (n - 2) = farS n j :=
  Real.rpow_inv_natCast_pow hs.le (by omega)

/-- `w_j` solves `w^n = 2 Re w Im w`. -/
theorem farBase_pow {n j : ℕ} (hn : 3 ≤ n) (hs : 0 < farS n j) :
    toC (farBase n j) ^ n = ((2 * (farBase n j).1 * (farBase n j).2 : ℝ) : ℂ) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set ρ := farRad n j with hρ
  set θ := farAngle n j with hθ
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) ^ n = ((((-1 : ℝ) ^ j : ℝ)) : ℂ) := by
    rw [← Complex.exp_nat_mul]
    have e : (n : ℂ) * ((θ : ℂ) * Complex.I) = (j : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      rw [hθ, farAngle]
      push_cast
      field_simp
    rw [e, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    push_cast
    rfl
  have hpow : ρ ^ n = ρ ^ 2 * farS n j := by
    rw [← farRad_pow hn hs, ← pow_add]
    congr 1
    omega
  have hreal : ρ ^ n * (-1 : ℝ) ^ j = 2 * (farBase n j).1 * (farBase n j).2 := by
    have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hpow, farS, farBase, Real.sin_two_mul]
    simp only
    rw [← hρ, ← hθ]
    linear_combination (2 * ρ ^ 2 * Real.sin θ * Real.cos θ) * hsq
  rw [toC_farBase, mul_pow, hexp, ← hreal]
  push_cast
  ring

theorem toC_farBase_ne_zero {n j : ℕ} (hs : 0 < farS n j) : toC (farBase n j) ≠ 0 := by
  rw [toC_farBase]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (farRad_pos hs).ne') (Complex.exp_ne_zero _)

theorem norm_toC_farBase {n j : ℕ} (hs : 0 < farS n j) : ‖toC (farBase n j)‖ = farRad n j := by
  rw [toC_farBase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (farRad_pos hs).le]

/-- Distinct indices of `[1, 2n − 1]` give distinct `w_j`. -/
theorem farBase_injOn {n : ℕ} (hn : 3 ≤ n) : Set.InjOn (farBase n) (farIdx n : Set ℕ) := by
  intro a ha b hb hab
  simp only [farIdx, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha hb
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hC := congrArg toC hab
  have hρ : farRad n a = farRad n b := by
    rw [← norm_toC_farBase ha.2, ← norm_toC_farBase hb.2, hC]
  rw [toC_farBase, toC_farBase, hρ] at hC
  have hE := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (farRad_pos hb.2).ne') hC
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, mul_zero,
    mul_one, sub_zero, add_zero, zero_mul, Complex.re_ofNat, Complex.im_ofNat] at him
  rw [farAngle, farAngle] at him
  have key : (a : ℝ) = b + 2 * n * m := by
    field_simp at him
    linarith
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.1.1
  have ha2 : (a : ℝ) ≤ 2 * n - 1 := by
    have : a + 1 ≤ 2 * n := by omega
    have : (a : ℝ) + 1 ≤ 2 * n := by exact_mod_cast this
    linarith
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb.1.1
  have hb2 : (b : ℝ) ≤ 2 * n - 1 := by
    have : b + 1 ≤ 2 * n := by omega
    have : (b : ℝ) + 1 ≤ 2 * n := by exact_mod_cast this
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h | h | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith
    · exact h
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  rw [hm0] at key
  push_cast at key
  exact_mod_cast (by linarith : (a : ℝ) = b)

theorem farS_reflect {n j : ℕ} (hn : n ≠ 0) (hj : j ≤ 2 * n) :
    farS n (2 * n - j) = -farS n j := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hsign : (-1 : ℝ) ^ (2 * n - j) = (-1 : ℝ) ^ j := by
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := j)]
    congr 1
    omega
  have hang : 2 * farAngle n (2 * n - j) = -(2 * farAngle n j) + 2 * Real.pi + 2 * Real.pi := by
    rw [farAngle, farAngle, Nat.cast_sub hj]
    push_cast
    field_simp
    ring
  rw [farS, farS, hsign, hang, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_neg]
  ring

theorem farS_eq_zero_iff {n j : ℕ} (hn : n ≠ 0) : farS n j = 0 ↔ n ∣ 2 * j := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [farS, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num)), Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [farAngle] at hm
    have h1 : (m : ℝ) * n = 2 * j := by
      field_simp at hm
      linarith
    have h2 : (m * n : ℤ) = 2 * j := by exact_mod_cast h1
    have h3 : (n : ℤ) ∣ ((2 * j : ℕ) : ℤ) := ⟨m, by push_cast; linarith⟩
    exact Int.natCast_dvd_natCast.mp h3
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [farAngle]
    have h1 : (2 * j : ℝ) = n * c := by exact_mod_cast hc
    push_cast
    field_simp
    linarith

/-- `n ∣ 2j` for `j ∈ [1, 2n − 1]` means `2j ∈ {n, 2n, 3n}`. -/
theorem dvd_two_mul_iff {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * n - 1) :
    n ∣ 2 * j ↔ (2 * j = n ∨ j = n ∨ 2 * j = 3 * n) := by
  constructor
  · rintro ⟨c, hc⟩
    have hc4 : c < 4 := by
      by_contra h
      have : n * 4 ≤ n * c := Nat.mul_le_mul_left n (by omega)
      omega
    interval_cases c <;> omega
  · rintro (h | h | h)
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨3, by omega⟩

/-- Count: `|farIdx n| = n − 2 + n % 2`, uniformly in `n ≥ 3`. -/
theorem card_farIdx {n : ℕ} (hn : 3 ≤ n) : (farIdx n).card = n - 2 + n % 2 := by
  classical
  have hn0 : n ≠ 0 := by omega
  set I := Finset.Icc 1 (2 * n - 1) with hI
  have hIc : I.card = 2 * n - 1 := by simp [hI]
  have hsplit1 := Finset.card_filter_add_card_filter_not (s := I) (fun j => 0 < farS n j)
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := I.filter (fun j => ¬ 0 < farS n j)) (fun j => farS n j < 0)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
  have hneg : I.filter (fun j => ¬ 0 < farS n j ∧ farS n j < 0) =
      I.filter (fun j => farS n j < 0) :=
    Finset.filter_congr fun j _ => ⟨fun h => h.2, fun h => ⟨not_lt.mpr h.le, h⟩⟩
  have hzero : I.filter (fun j => ¬ 0 < farS n j ∧ ¬ farS n j < 0) =
      I.filter (fun j => 2 * j = n ∨ j = n ∨ 2 * j = 3 * n) := by
    refine Finset.filter_congr fun j hj => ?_
    rw [hI, Finset.mem_Icc] at hj
    rw [← dvd_two_mul_iff hj.1 hj.2, ← farS_eq_zero_iff hn0]
    constructor
    · rintro ⟨h1, h2⟩
      exact le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    · intro h
      rw [h]
      exact ⟨lt_irrefl 0, lt_irrefl 0⟩
  rw [hneg, hzero] at hsplit2
  have hpn : (farIdx n).card = (I.filter (fun j => farS n j < 0)).card := by
    refine Finset.card_nbij' (fun j => 2 * n - j) (fun j => 2 * n - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, farIdx, Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_coe, Finset.mem_filter, hI, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [farS_reflect hn0 (by omega)]
      linarith [hj.2]
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter, hI, Finset.mem_Icc] at hj
      rw [Finset.mem_coe, farIdx, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [farS_reflect hn0 (by omega)]
      linarith [hj.2]
    · intro j hj
      rw [Finset.mem_coe, farIdx, Finset.mem_filter, Finset.mem_Icc] at hj
      dsimp only
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter, hI, Finset.mem_Icc] at hj
      dsimp only
      omega
  have hpos : farIdx n = I.filter (fun j => 0 < farS n j) := rfl
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hZ : I.filter (fun j => 2 * j = n ∨ j = n ∨ 2 * j = 3 * n) = {m, 2 * m, 3 * m} := by
      ext j
      simp only [Finset.mem_filter, hI, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have h3 : ({m, 2 * m, 3 * m} : Finset ℕ).card = 3 :=
      Finset.card_eq_three.mpr ⟨m, 2 * m, 3 * m, by omega, by omega, by omega, rfl⟩
    rw [hZ, h3] at hsplit2
    rw [← hpos] at hsplit1
    omega
  · have hZ : I.filter (fun j => 2 * j = n ∨ j = n ∨ 2 * j = 3 * n) = {n} := by
      ext j
      simp only [Finset.mem_filter, hI, Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [hZ, Finset.card_singleton] at hsplit2
    rw [← hpos] at hsplit1
    omega

/-- `a σ^k < c` for small `σ > 0` (`k ≥ 1`, `c > 0`). -/
theorem eventually_mul_pow_lt (a : ℝ) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≠ 0) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), a * σ ^ k < c := by
  have h : Tendsto (fun σ : ℝ => a * σ ^ k) (𝓝 0) (𝓝 (a * 0 ^ k)) :=
    ((continuous_pow k).const_mul a).tendsto 0
  rw [zero_pow hk, mul_zero] at h
  exact (h.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hc)

/-- Assembled: for small `σ > 0` the member at `ε = σ^((n−1)(n−2))` has `n − 2 + n % 2`
distinct zeros `z` with `R < ‖z‖` and `B < σ^(n−2) ‖z‖`. -/
theorem far_piece {n : ℕ} (hn : 3 ≤ n) (R B : ℝ) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ F : Set ℂ, F.Finite ∧ F.ncard = n - 2 + n % 2 ∧
      ∀ z ∈ F, z ∈ memberZeros n (σ ^ ((n - 1) * (n - 2))) ∧ R < ‖z‖ ∧ B < σ ^ (n - 2) * ‖z‖ := by
  set S : Set (ℝ × ℝ) := farBase n '' (farIdx n : Set ℕ) with hS
  have hSf : S.Finite := (farIdx n).finite_toSet.image _
  have hSc : S.ncard = n - 2 + n % 2 := by
    rw [hS, (farBase_injOn hn).ncard_image, Set.ncard_coe_finset, card_farIdx hn]
  set G : ℝ → Set (ℝ × ℝ) := fun σ =>
    {p | farMap n (σ ^ (n - 1), p) = 0} ∩ {p | R * σ ^ (n - 1) < ‖toC p‖ ∧ B * σ ^ 1 < ‖toC p‖}
    with hG
  have hpers : ∀ p₀ ∈ S, ∀ U ∈ 𝓝 p₀, ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ p ∈ U, p ∈ G σ := by
    rintro _ ⟨j, hj, rfl⟩
    simp only [farIdx, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hj
    have h0 := far_persist hn (toC_farBase_ne_zero hj.2) (farBase_pow hn hj.2)
    have htend : Tendsto (fun σ : ℝ => σ ^ (n - 1)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_pow_nhdsGT (by omega)).mono_right nhdsWithin_le_nhds
    have h1 : ∀ U ∈ 𝓝 (farBase n j), ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ p ∈ U,
        p ∈ {p | farMap n (σ ^ (n - 1), p) = 0} := fun U hU => htend.eventually (h0 U hU)
    set r := ‖toC (farBase n j)‖ with hr
    have hr0 : 0 < r := norm_pos_iff.mpr (toC_farBase_ne_zero hj.2)
    have hV : {p : ℝ × ℝ | r / 2 < ‖toC p‖} ∈ 𝓝 (farBase n j) :=
      (isOpen_lt continuous_const (continuous_norm.comp contDiff_toC.continuous)).mem_nhds
        (by simp only [Set.mem_ofPred_eq, Function.comp_apply]; linarith)
    refine persist_inter h1 hV ?_
    filter_upwards [eventually_mul_pow_lt R (half_pos hr0) (k := n - 1) (by omega),
      eventually_mul_pow_lt B (half_pos hr0) (k := 1) one_ne_zero] with σ h1 h2
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact ⟨by linarith, by linarith⟩
  filter_upwards [eventually_exists_subset hSf hpers, self_mem_nhdsWithin] with σ hσ hσpos
  obtain ⟨F, hFf, hFc, hFG⟩ := hσ
  have hσ0 : 0 < σ := hσpos
  have hτ : 0 < σ ^ (n - 1) := pow_pos hσ0 _
  set g : ℝ × ℝ → ℂ := fun p => toC p / ((σ ^ (n - 1) : ℝ) : ℂ) with hg
  have hτc : ((σ ^ (n - 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hginj : Function.Injective g := by
    intro a b hab
    simp only [hg] at hab
    exact toC_injective (by field_simp at hab; exact hab)
  refine ⟨g '' F, hFf.image g, by rw [Set.ncard_image_of_injective F hginj, hFc, hSc], ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨hp1, hp2, hp3⟩ := hFG hp
  have hmem := div_mem_zeroSet_of_farMap (by omega : 2 ≤ n) hτ hp1
  rw [← pow_mul] at hmem
  have hnorm : ‖g p‖ = ‖toC p‖ / σ ^ (n - 1) := by
    simp only [hg, norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hsplit : σ ^ (n - 1) = σ ^ (n - 2) * σ := by
    rw [← pow_succ]
    congr 1
    omega
  have hτ2 : 0 < σ ^ (n - 2) := pow_pos hσ0 _
  refine ⟨hmem, ?_, ?_⟩
  · rw [hnorm, lt_div_iff₀ hτ]
    exact hp2
  · rw [hnorm, hsplit, mul_div_assoc', lt_div_iff₀ (mul_pos hτ2 hσ0)]
    rw [pow_one] at hp3
    nlinarith
end ColumnTwoPencil
