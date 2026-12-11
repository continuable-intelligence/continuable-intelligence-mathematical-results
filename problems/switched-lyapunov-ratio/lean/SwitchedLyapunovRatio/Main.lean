import SwitchedLyapunovRatio.Bounds
import SwitchedLyapunovRatio.Modes

set_option autoImplicit false

/-!
# The lower bound and the three theorems
-/

namespace SwitchedLyapunovRatio

open Matrix Filter Topology

/-- The sign vector of a function with Boolean values. -/
def signOf {n : ℕ} (b : Fin n → Bool) (i : ℕ) : ℝ :=
  if h : i < n then (if b ⟨i, h⟩ then 1 else -1) else 1

theorem signOf_eq {n : ℕ} (b : Fin n → Bool) (i : ℕ) : signOf b i = 1 ∨ signOf b i = -1 := by
  unfold signOf
  split_ifs <;> simp

/-- **The key lemma.** For `κ < k ≤ min m n` there is a system with a certificate with `m` pieces of
rate `a` such that every form `P` is violated with the factor `κ` by some transition whose duration
lies in a prescribed interval. -/
theorem exists_system {n m N k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) (hkm : k ≤ m) (hN : 2 ≤ N) (a : ℝ)
    {κ : ℝ} (hκ : κ < k) {τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ : τ₀ < τ₁) :
    ∃ A : Fin N → Matrix (Fin n) (Fin n) ℝ, HasMaxQuad A m a ∧
      ∀ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef → ∃ t Φ x, Transition A t Φ ∧ τ₀ ≤ t ∧ t ≤ τ₁ ∧
        κ * (Real.exp (-2 * a * t) * quad P x) < quad P (Φ *ᵥ x) := by
  obtain ⟨τ, hτ0, hτ1⟩ := exists_between hτ
  have hτpos : 0 < τ := hτ₀.trans_lt hτ0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  set r := Real.exp (-a * τ) with hr
  have hr0 : 0 < r := Real.exp_pos _
  -- the parameter of Cauchy's inequality
  set ρ : ℝ := max κ 0 / k with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one hkR]
    exact max_lt hκ hkR
  set θ : ℝ := (1 - ρ) / 2 with hθ
  have hθ0 : 0 < θ := by
    rw [hθ]
    linarith
  have hθρ : (1 + θ) * ρ < 1 := by
    rw [hθ]
    nlinarith
  -- the limits for all pairs of a unit vector and a sign vector
  have hlim : ∀ (i : Fin n) (b : Fin n → Bool), (i : ℕ) < k →
      ∃ c : ℝ, c ^ 2 = 1 ∧ ∀ᶠ M in atTop, ∃ t Φ, Transition (system n k N a M) t Φ ∧
        τ₀ ≤ t ∧ t ≤ τ₁ ∧ (1 + θ) * ρ * Real.exp (-2 * a * t) + (1 + 1 / θ) * (n *
          ∑ l : Fin n, ((if (l : ℕ) < k then r * (c * signOf b l) else 0) -
            (Φ *ᵥ Pi.single i 1) l) ^ 2) < r ^ 2 := by
    intro i b hi
    obtain ⟨X, ⟨d, Φ, hΦ, hd, hX⟩, c, hc, hXi⟩ := exists_limit_sign hk0 hk
      (isLimit_op hk0 hk hN a) (isLimit_top hk0 hk hN a hτpos) i hi (signOf b) (signOf_eq b)
    refine ⟨c, hc, ?_⟩
    have hexp : Tendsto (fun M => Real.exp (-2 * a * d M)) atTop (𝓝 (r ^ 2)) := by
      have h1 : r ^ 2 = Real.exp (-2 * a * τ) := by
        rw [hr, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h1]
      exact (Real.continuous_exp.tendsto _).comp (hd.const_mul _)
    have hvec : ∀ l : Fin n, Tendsto (fun M => ((if (l : ℕ) < k then r * (c * signOf b l) else 0) -
        (Φ M *ᵥ Pi.single i 1) l) ^ 2) atTop (𝓝 0) := fun l => by
      have h1 : Tendsto (fun M => (Φ M *ᵥ Pi.single i 1) l) atTop
          (𝓝 ((X *ᵥ Pi.single i 1) l)) := by
        have hcont : Continuous fun Y : Matrix (Fin n) (Fin n) ℝ =>
            (Y *ᵥ (Pi.single i 1 : Fin n → ℝ)) l :=
          (continuous_apply l).comp (continuous_id.matrix_mulVec continuous_const)
        exact (hcont.tendsto X).comp hX
      rw [hXi l] at h1
      have h2 := (tendsto_const_nhds (x := if (l : ℕ) < k then r * (c * signOf b l) else 0)
        (f := atTop (α := ℝ))).sub h1
      rw [sub_self] at h2
      simpa using h2.pow 2
    have hsum := tendsto_finsetSum Finset.univ fun l _ => hvec l
    rw [Finset.sum_const_zero] at hsum
    have htot := (hexp.const_mul ((1 + θ) * ρ)).add
      ((hsum.const_mul (n : ℝ)).const_mul (1 + 1 / θ))
    rw [mul_zero, mul_zero, add_zero] at htot
    have hlt : (1 + θ) * ρ * r ^ 2 < r ^ 2 := by
      have := mul_lt_mul_of_pos_right hθρ (pow_pos hr0 2)
      rwa [one_mul] at this
    filter_upwards [hΦ, hd.eventually (eventually_ge_nhds hτ0),
      hd.eventually (eventually_le_nhds hτ1), htot.eventually (eventually_lt_nhds hlt)]
      with M h1 h2 h3 h4
    exact ⟨d M, Φ M, h1, h2, h3, h4⟩
  -- one value of the parameter serves all pairs
  have hall : ∀ᶠ M in atTop, ∀ (i : Fin n) (b : Fin n → Bool), (i : ℕ) < k →
      ∃ c : ℝ, c ^ 2 = 1 ∧ ∃ t Φ, Transition (system n k N a M) t Φ ∧
        τ₀ ≤ t ∧ t ≤ τ₁ ∧ (1 + θ) * ρ * Real.exp (-2 * a * t) + (1 + 1 / θ) * (n *
          ∑ l : Fin n, ((if (l : ℕ) < k then r * (c * signOf b l) else 0) -
            (Φ *ᵥ Pi.single i 1) l) ^ 2) < r ^ 2 := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro b
    by_cases hi : (i : ℕ) < k
    · obtain ⟨c, hc, hev⟩ := hlim i b hi
      filter_upwards [hev] with M hM _ using ⟨c, hc, hM⟩
    · exact Eventually.of_forall fun M h => absurd h hi
  obtain ⟨M, hM, hM1⟩ := (hall.and (eventually_ge_atTop 1)).exists
  refine ⟨system n k N a M, system_hasMaxQuad hk0 hk hkm a hM1, fun P hP => ?_⟩
  -- the diagonal of `P` below `k`
  set F : Finset (Fin n) := Finset.univ.filter fun l => (l : ℕ) < k with hF
  have hcard : F.card = k := by
    have : F = Finset.univ.map (Fin.castLEEmb hk) := by
      ext l
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h => ⟨⟨l, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.2⟩
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hFne : F.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact hk0)
  set S := ∑ l ∈ F, quad P (Pi.single l 1) with hS
  have hpos : ∀ l : Fin n, 0 < quad P (Pi.single l 1) := fun l =>
    quad_pos hP fun h => by
      have := congrFun h l
      rw [Pi.single_eq_same] at this
      exact one_ne_zero this
  have hS0 : 0 < S := Finset.sum_pos (fun l _ => hpos l) hFne
  obtain ⟨i, hiF, hiS⟩ : ∃ i ∈ F, quad P (Pi.single i 1) ≤ S / k := by
    refine Finset.exists_le_of_sum_le hFne (le_of_eq ?_)
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_div_cancel₀ _ hkR.ne']
  obtain ⟨v, hv, hvS⟩ := exists_signs P F fun l => Pi.single l (1 : ℝ)
  have hik : (i : ℕ) < k := (Finset.mem_filter.1 hiF).2
  obtain ⟨c, hc, t, Φ, hΦ, ht0, ht1, hsmall⟩ := hM i (fun l => decide (v l = 1)) hik
  refine ⟨t, Φ, Pi.single i 1, hΦ, ht0, ht1, ?_⟩
  have hsgn : ∀ l : Fin n, signOf (fun l => decide (v l = 1)) l = v l := fun l => by
    rw [signOf, dif_pos l.2]
    rcases hv l with h | h
    · simp [h]
    · simp only [Fin.eta, h]
      norm_num
  simp only [hsgn] at hsmall
  set y : Fin n → ℝ := fun l => (if (l : ℕ) < k then r * (c * v l) else 0) -
    (Φ *ᵥ Pi.single i 1) l with hy
  set D := ∑ l, y l ^ 2 with hD
  -- the target vector
  have htarget : Φ *ᵥ Pi.single i 1 + y =
      (r * c) • ∑ l ∈ F, v l • (Pi.single l (1 : ℝ) : Fin n → ℝ) := by
    ext l
    rw [Pi.add_apply, hy, add_sub_cancel, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have : ∑ j ∈ F, (v j • (Pi.single j (1 : ℝ) : Fin n → ℝ)) l = if l ∈ F then v l else 0 := by
      simp [Pi.single_apply, Finset.sum_ite_eq]
    rw [this]
    by_cases hl : (l : ℕ) < k
    · rw [if_pos hl, if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩)]
      ring
    · rw [if_neg hl, if_neg (show l ∉ F from fun h => hl (Finset.mem_filter.1 h).2), mul_zero]
  have hbig : r ^ 2 * S ≤ quad P (Φ *ᵥ Pi.single i 1 + y) := by
    rw [htarget, quad_smul, mul_pow, hc, mul_one]
    exact mul_le_mul_of_nonneg_left hvS (by positivity)
  -- the error
  have hysum : y = ∑ l ∈ F, y l • (Pi.single l (1 : ℝ) : Fin n → ℝ) := by
    ext l
    have h1 : (∑ j ∈ F, y j • (Pi.single j (1 : ℝ) : Fin n → ℝ)) l =
        if l ∈ F then y l else 0 := by
      rw [Finset.sum_apply]
      simp [Pi.single_apply, Finset.sum_ite_eq]
    rw [h1]
    by_cases hl : (l : ℕ) < k
    · rw [if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩)]
    · rw [if_neg (show l ∉ F from fun h => hl (Finset.mem_filter.1 h).2)]
      have h2 := system_preserves hk0 hk hΦ (x := Pi.single i 1)
        (fun j hj => Pi.single_eq_of_ne (fun h => by rw [h] at hj; omega) _) l (by omega)
      simp only [hy, if_neg hl, h2, sub_zero]
  have herr : quad P y ≤ n * D * S := by
    have h1 := quad_sum_le hP.posSemidef F fun l => y l • (Pi.single l (1 : ℝ) : Fin n → ℝ)
    rw [← hysum, hcard] at h1
    refine h1.trans ?_
    have h2 : ∑ l ∈ F, quad P (y l • Pi.single l (1 : ℝ)) ≤ D * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [quad_smul]
      refine mul_le_mul_of_nonneg_right ?_ (hpos l).le
      exact Finset.single_le_sum (f := fun l => y l ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ l)
    have h3 : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun l _ => sq_nonneg _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2 hkR.le).trans
      (mul_le_mul_of_nonneg_right h3 (mul_nonneg hD0 hS0.le))
  by_contra hcon
  have hcon' := not_lt.1 hcon
  set E := Real.exp (-2 * a * t) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hΦi : quad P (Φ *ᵥ Pi.single i 1) ≤ ρ * E * S := by
    refine hcon'.trans ?_
    have h1 : κ * (E * quad P (Pi.single i 1)) ≤ max κ 0 * (E * (S / k)) :=
      mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left hiS hE0.le)
        (mul_nonneg hE0.le (hpos i).le) (le_max_right _ _)
    refine h1.trans (le_of_eq ?_)
    rw [hρ]
    ring
  have hfinal : r ^ 2 * S ≤ ((1 + θ) * ρ * E + (1 + 1 / θ) * (n * D)) * S := by
    refine (hbig.trans (quad_add_le hP.posSemidef hθ0 _ _)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hΦi (by linarith : (0 : ℝ) ≤ 1 + θ)
    have h2 := mul_le_mul_of_nonneg_left herr (by positivity : (0 : ℝ) ≤ 1 + 1 / θ)
    linarith
  exact absurd hfinal (not_le.2 (mul_lt_mul_of_pos_right hsmall hS0))

/-- With `m` pieces the factor `min m n` suffices. -/
theorem HasMaxQuad.hasQuad_min {n m N : ℕ} (hm : 1 ≤ m) {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {a : ℝ} (h : HasMaxQuad A m a) : HasQuad A (min m n : ℕ) a := by
  rcases le_total m n with hmn | hmn
  · rw [min_eq_left hmn]
    exact h.hasQuad hm
  · rw [min_eq_right hmn]
    exact (h.expBounded hm).hasQuad

/-- **The ratio.** -/
theorem ratio_main : RatioStatement := by
  intro n m N hn hm hN a
  refine ⟨fun A hA => hA.hasQuad_min hm, fun κ hκ => ?_⟩
  by_contra hlt
  obtain ⟨A, hA, hP⟩ := exists_system (k := min m n) (by omega) (min_le_right _ _)
    (min_le_left _ _) hN a (not_le.1 hlt) zero_le_one one_lt_two
  obtain ⟨P, hPpos, hPdecay⟩ := hκ A hA
  obtain ⟨t, Φ, x, hΦ, -, -, hx⟩ := hP P hPpos
  exact absurd (hPdecay t Φ hΦ x) (not_le.2 hx)

/-- **The time span.** -/
theorem dwell_main : DwellStatement := by
  intro n m N hn hm hN a ha
  have hk0 : 0 < min m n := by omega
  have hkR : (0 : ℝ) < (min m n : ℕ) := by exact_mod_cast hk0
  have hk1 : (1 : ℝ) ≤ (min m n : ℕ) := by exact_mod_cast hk0
  refine ⟨⟨div_nonneg (Real.log_nonneg hk1) (by linarith), fun A hA => ?_⟩, fun τ hτ => ?_⟩
  · obtain ⟨P, hP, hdecay⟩ := hA.hasQuad_min hm
    refine ⟨P, hP, fun t Φ hΦ ht x => (hdecay t Φ hΦ x).trans ?_⟩
    rw [div_le_iff₀ (by linarith)] at ht
    have h1 : (min m n : ℕ) * Real.exp (-2 * a * t) ≤ 1 := by
      rw [← Real.exp_log hkR, ← Real.exp_add, Real.exp_le_one_iff]
      linarith
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h1 (quad_nonneg hP.posSemidef x)).trans (one_mul _).le
  · obtain ⟨hτ0, hτA⟩ := hτ
    by_contra hlt
    obtain ⟨τ₁, h1, h2⟩ := exists_between (not_le.1 hlt)
    have hκ : Real.exp (2 * a * τ₁) < (min m n : ℕ) := by
      rw [← Real.lt_log_iff_exp_lt hkR]
      rw [lt_div_iff₀ (by linarith)] at h2
      linarith
    obtain ⟨A, hA, hP⟩ := exists_system hk0 (min_le_right _ _) (min_le_left _ _) hN a hκ hτ0 h1
    obtain ⟨P, hPpos, hPdecay⟩ := hτA A hA
    obtain ⟨t, Φ, x, hΦ, ht0, ht1, hx⟩ := hP P hPpos
    refine absurd (hPdecay t Φ hΦ ht0 x) (not_le.2 (lt_of_le_of_lt ?_ hx))
    rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (quad_nonneg hPpos.posSemidef x) (Real.one_le_exp ?_)
    have := mul_le_mul_of_nonneg_left ht1 (by linarith : (0 : ℝ) ≤ 2 * a)
    linarith

/-- **Bounded solutions.** -/
theorem stable_main : StableStatement := by
  intro n N hn hN a
  refine ⟨fun A hA => hA.hasQuad, fun κ hκ => ?_⟩
  by_contra hlt
  obtain ⟨A, hA, hP⟩ := exists_system (m := n) hn le_rfl le_rfl hN a (not_le.1 hlt) zero_le_one
    one_lt_two
  obtain ⟨P, hPpos, hPdecay⟩ := hκ A (hA.expBounded hn)
  obtain ⟨t, Φ, x, hΦ, -, -, hx⟩ := hP P hPpos
  exact absurd (hPdecay t Φ hΦ x) (not_le.2 hx)

end SwitchedLyapunovRatio
