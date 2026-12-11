import SwitchedLyapunovPieces.Bounds
import SwitchedLyapunovPieces.Modes

set_option autoImplicit false

/-!
# The key lemma

One system carries every unit vector below `k` as close as desired to every sign vector on the first
`k` coordinates, up to a common sign and the factor `exp (-a t)`. Hence for every family of `m'`
positive definite forms their maximum loses a factor close to `q` as soon as `m' (q - 1) < k`.
-/

namespace SwitchedLyapunovPieces

open Matrix Filter Topology

/-- The sign vector of a function with Boolean values. -/
def signOf {n : ℕ} (b : Fin n → Bool) (i : ℕ) : ℝ :=
  if h : i < n then (if b ⟨i, h⟩ then 1 else -1) else 1

theorem signOf_eq {n : ℕ} (b : Fin n → Bool) (i : ℕ) : signOf b i = 1 ∨ signOf b i = -1 := by
  unfold signOf
  split_ifs <;> simp

/-- The sign vectors are the values of `signOf`. -/
theorem signOf_decide {n : ℕ} {v : Fin n → ℝ} (hv : ∀ l, v l = 1 ∨ v l = -1) (l : Fin n) :
    signOf (fun l => decide (v l = 1)) l = v l := by
  rw [signOf, dif_pos l.2]
  rcases hv l with h | h
  · simp [h]
  · simp only [Fin.eta, h]
    norm_num

/-- **The systems.** For every `η > 0` there is a system with a certificate with `m ≥ k` pieces of
rate `a` such that every unit vector `e_i`, `i < k`, is carried by a transition whose duration `t`
lies in a prescribed interval to a vector whose multiple by `exp (a t)` is close to a prescribed
sign vector on the first `k` coordinates, up to a common sign. -/
theorem exists_system_sign {n m N k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) (hkm : k ≤ m) (hN : 2 ≤ N)
    (a : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ : τ₀ < τ₁) {η : ℝ} (hη : 0 < η) :
    ∃ A : Fin N → Matrix (Fin n) (Fin n) ℝ, HasMaxQuad A m a ∧
      ∀ i : Fin n, (i : ℕ) < k → ∀ v : Fin n → ℝ, (∀ l, v l = 1 ∨ v l = -1) →
        ∃ c t Φ, c ^ 2 = 1 ∧ Transition A t Φ ∧ τ₀ ≤ t ∧ t ≤ τ₁ ∧
          (∀ l : Fin n, k ≤ (l : ℕ) → (Φ *ᵥ Pi.single i 1) l = 0) ∧
          ∑ l : Fin n, ((if (l : ℕ) < k then c * v l else 0) -
            Real.exp (a * t) * (Φ *ᵥ Pi.single i 1) l) ^ 2 < η := by
  obtain ⟨τ, hτ0, hτ1⟩ := exists_between hτ
  have hτpos : 0 < τ := hτ₀.trans_lt hτ0
  -- the limits for all pairs of a unit vector and a sign vector
  have hlim : ∀ (i : Fin n) (b : Fin n → Bool), (i : ℕ) < k →
      ∃ c : ℝ, c ^ 2 = 1 ∧ ∀ᶠ M in atTop, ∃ t Φ, Transition (system n k N a M) t Φ ∧
        τ₀ ≤ t ∧ t ≤ τ₁ ∧ ∑ l : Fin n, ((if (l : ℕ) < k then c * signOf b l else 0) -
          Real.exp (a * t) * (Φ *ᵥ Pi.single i 1) l) ^ 2 < η := by
    intro i b hi
    obtain ⟨X, ⟨d, Φ, hΦ, hd, hX⟩, c, hc, hXi⟩ := exists_limit_sign hk0 hk
      (isLimit_op hk0 hk hN a) (isLimit_top hk0 hk hN a hτpos) i hi (signOf b) (signOf_eq b)
    refine ⟨c, hc, ?_⟩
    have hvec : ∀ l : Fin n, Tendsto (fun M => ((if (l : ℕ) < k then c * signOf b l else 0) -
        Real.exp (a * d M) * (Φ M *ᵥ Pi.single i 1) l) ^ 2) atTop (𝓝 0) := fun l => by
      have h1 : Tendsto (fun M => (Φ M *ᵥ Pi.single i 1) l) atTop
          (𝓝 ((X *ᵥ Pi.single i 1) l)) := by
        have hcont : Continuous fun Y : Matrix (Fin n) (Fin n) ℝ =>
            (Y *ᵥ (Pi.single i 1 : Fin n → ℝ)) l :=
          (continuous_apply l).comp (continuous_id.matrix_mulVec continuous_const)
        exact (hcont.tendsto X).comp hX
      have hexp : Tendsto (fun M => Real.exp (a * d M)) atTop (𝓝 (Real.exp (a * τ))) :=
        (Real.continuous_exp.tendsto _).comp (hd.const_mul a)
      have h2 := (tendsto_const_nhds (x := if (l : ℕ) < k then c * signOf b l else 0)
        (f := atTop (α := ℝ))).sub (hexp.mul h1)
      have h3 : Real.exp (a * τ) * (X *ᵥ Pi.single i 1) l =
          if (l : ℕ) < k then c * signOf b l else 0 := by
        rw [hXi l]
        by_cases hl : (l : ℕ) < k
        · rw [if_pos hl, if_pos hl, ← mul_assoc, ← Real.exp_add]
          have : a * τ + -a * τ = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
        · rw [if_neg hl, if_neg hl, mul_zero]
      rw [h3, sub_self] at h2
      simpa using h2.pow 2
    have hsum := tendsto_finsetSum Finset.univ fun l _ => hvec l
    rw [Finset.sum_const_zero] at hsum
    filter_upwards [hΦ, hd.eventually (eventually_ge_nhds hτ0),
      hd.eventually (eventually_le_nhds hτ1), hsum.eventually (eventually_lt_nhds hη)]
      with M h1 h2 h3 h4
    exact ⟨d M, Φ M, h1, h2, h3, h4⟩
  -- one value of the parameter serves all pairs
  have hall : ∀ᶠ M in atTop, ∀ (i : Fin n) (b : Fin n → Bool), (i : ℕ) < k →
      ∃ c : ℝ, c ^ 2 = 1 ∧ ∃ t Φ, Transition (system n k N a M) t Φ ∧
        τ₀ ≤ t ∧ t ≤ τ₁ ∧ ∑ l : Fin n, ((if (l : ℕ) < k then c * signOf b l else 0) -
          Real.exp (a * t) * (Φ *ᵥ Pi.single i 1) l) ^ 2 < η := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro b
    by_cases hi : (i : ℕ) < k
    · obtain ⟨c, hc, hev⟩ := hlim i b hi
      filter_upwards [hev] with M hM _ using ⟨c, hc, hM⟩
    · exact Eventually.of_forall fun M h => absurd h hi
  obtain ⟨M, hM, hM1⟩ := (hall.and (eventually_ge_atTop 1)).exists
  refine ⟨system n k N a M, system_hasMaxQuad hk0 hk hkm a hM1, fun i hi v hv => ?_⟩
  obtain ⟨c, hc, t, Φ, hΦ, ht0, ht1, hsmall⟩ := hM i (fun l => decide (v l = 1)) hi
  simp only [signOf_decide hv] at hsmall
  exact ⟨c, t, Φ, hc, hΦ, ht0, ht1, system_preserves hk0 hk hΦ
    (fun j hj => Pi.single_eq_of_ne (fun h => by rw [h] at hj; omega) _), hsmall⟩

/-- The first `k` coordinates. -/
def below (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun l => (l : ℕ) < k

theorem mem_below {n k : ℕ} {l : Fin n} : l ∈ below n k ↔ (l : ℕ) < k := by simp [below]

theorem card_below {n k : ℕ} (hk : k ≤ n) : (below n k).card = k := by
  have : below n k = Finset.univ.map (Fin.castLEEmb hk) := by
    ext l
    simp only [mem_below, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h => ⟨⟨l, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.2⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- A vector supported on the first `k` coordinates is the combination of the unit vectors. -/
theorem sum_smul_single {n k : ℕ} {y : Fin n → ℝ} (hy : ∀ l : Fin n, k ≤ (l : ℕ) → y l = 0) :
    ∑ l ∈ below n k, y l • (Pi.single l (1 : ℝ) : Fin n → ℝ) = y := by
  ext l
  have h1 : (∑ j ∈ below n k, y j • (Pi.single j (1 : ℝ) : Fin n → ℝ)) l =
      if l ∈ below n k then y l else 0 := by
    rw [Finset.sum_apply]
    simp [Pi.single_apply, Finset.sum_ite_eq]
  rw [h1]
  by_cases hl : (l : ℕ) < k
  · rw [if_pos (mem_below.2 hl)]
  · rw [if_neg (show l ∉ below n k from fun h => hl (mem_below.1 h)), hy l (by omega)]

/-- If `z` is close to a sign vector `v` at which the form is at least the sum `S` of its diagonal,
then the form at `z` is not much smaller than `S`. -/
theorem sum_diag_le {n k : ℕ} (hk : k ≤ n) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    {v z : Fin n → ℝ} {c : ℝ} (hc : c ^ 2 = 1) (hz : ∀ l : Fin n, k ≤ (l : ℕ) → z l = 0)
    (hv : ∑ l ∈ below n k, quad P (Pi.single l 1) ≤
      quad P (∑ l ∈ below n k, v l • Pi.single l (1 : ℝ))) {θ : ℝ} (hθ : 0 < θ) :
    ∑ l ∈ below n k, quad P (Pi.single l 1) ≤ (1 + θ) * quad P z + (1 + 1 / θ) *
      (n * (∑ l : Fin n, ((if (l : ℕ) < k then c * v l else 0) - z l) ^ 2) *
        ∑ l ∈ below n k, quad P (Pi.single l 1)) := by
  set S := ∑ l ∈ below n k, quad P (Pi.single l 1) with hS
  set y : Fin n → ℝ := fun l => (if (l : ℕ) < k then c * v l else 0) - z l with hy
  set D := ∑ l, y l ^ 2 with hD
  have hyz : ∀ l : Fin n, k ≤ (l : ℕ) → y l = 0 := fun l hl => by
    simp only [hy]
    rw [if_neg (by omega), hz l hl, sub_zero]
  have htarget : z + y = c • ∑ l ∈ below n k, v l • (Pi.single l (1 : ℝ) : Fin n → ℝ) := by
    have h1 : z + y = fun l : Fin n => if (l : ℕ) < k then c * v l else 0 := by
      ext l
      simp only [hy, Pi.add_apply, add_sub_cancel]
    rw [h1, ← sum_smul_single (k := k) (y := fun l : Fin n => if (l : ℕ) < k then c * v l else 0)
      (fun l hl => if_neg (by omega)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    change (if (l : ℕ) < k then c * v l else 0) • (Pi.single l (1 : ℝ) : Fin n → ℝ) =
      c • v l • Pi.single l (1 : ℝ)
    rw [if_pos (mem_below.1 hl), smul_smul]
  have hbig : S ≤ quad P (z + y) := by
    rw [htarget, quad_smul, hc, one_mul]
    exact hv
  have hdiag : ∀ l : Fin n, 0 ≤ quad P (Pi.single l 1) := fun l => quad_nonneg hP _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => hdiag l
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun l _ => sq_nonneg _
  have herr : quad P y ≤ n * D * S := by
    have h1 := quad_sum_le hP (below n k) fun l => y l • (Pi.single l (1 : ℝ) : Fin n → ℝ)
    rw [sum_smul_single hyz, card_below hk] at h1
    refine h1.trans ?_
    have h2 : ∑ l ∈ below n k, quad P (y l • Pi.single l (1 : ℝ)) ≤ D * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [quad_smul]
      refine mul_le_mul_of_nonneg_right ?_ (hdiag l)
      exact Finset.single_le_sum (f := fun l => y l ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ l)
    have h3 : (k : ℝ) ≤ n := by exact_mod_cast hk
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)).trans
      (mul_le_mul_of_nonneg_right h3 (mul_nonneg hD0 hS0))
  have h1 := mul_le_mul_of_nonneg_left herr (by positivity : (0 : ℝ) ≤ 1 + 1 / θ)
  exact (hbig.trans (quad_add_le hP hθ _ _)).trans (by linarith)

/-- **The key lemma for maxima of forms.** Let `m' (q - 1) < k ≤ min m n`. For `κ < q` there is a
system with a certificate with `m` pieces of rate `a` such that every maximum of `m'` forms is
violated with the factor `κ` by some transition whose duration lies in a prescribed interval. -/
theorem exists_system_max {n m m' N k q : ℕ} (hk0 : 0 < k) (hk : k ≤ n) (hkm : k ≤ m)
    (hm' : 1 ≤ m') (hN : 2 ≤ N) (hq : 1 ≤ q) (hqk : m' * (q - 1) < k) (a : ℝ) {κ : ℝ}
    (hκ : κ < q) {τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ : τ₀ < τ₁) :
    ∃ A : Fin N → Matrix (Fin n) (Fin n) ℝ, HasMaxQuad A m a ∧
      ∀ P : Fin m' → Matrix (Fin n) (Fin n) ℝ, (∀ j, (P j).PosDef) →
        ∃ t Φ x, Transition A t Φ ∧ τ₀ ≤ t ∧ t ≤ τ₁ ∧
          κ * (Real.exp (-2 * a * t) * maxQuad P x) < maxQuad P (Φ *ᵥ x) := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnR : (0 : ℝ) < n := by exact_mod_cast hk0.trans_le hk
  -- the parameter of Cauchy's inequality
  set ρ : ℝ := max κ 0 / q with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one hqR]
    exact max_lt hκ hqR
  set θ : ℝ := (1 - ρ) / 2 with hθ
  have hθ0 : 0 < θ := by
    rw [hθ]
    linarith
  have hθρ : (1 + θ) * ρ < 1 := by
    rw [hθ]
    nlinarith
  have hB : 0 < (1 + 1 / θ) * n := by positivity
  obtain ⟨A, hA, hsign⟩ := exists_system_sign hk0 hk hkm hN a hτ₀ hτ
    (η := (1 - (1 + θ) * ρ) / ((1 + 1 / θ) * n)) (div_pos (by linarith) hB)
  refine ⟨A, hA, fun P hP => ?_⟩
  have hne : Nonempty (Fin m') := ⟨⟨0, hm'⟩⟩
  -- the unit vector with the least value of the maximum
  have hFne : (below n k).Nonempty := Finset.card_pos.1 (by rw [card_below hk]; exact hk0)
  obtain ⟨i, hiF, himin⟩ := Finset.exists_min_image (below n k)
    (fun l => maxQuad P (Pi.single l 1)) hFne
  -- a form that attains the maximum at many unit vectors
  have hatt : ∀ l : Fin n, ∃ j, quad (P j) (Pi.single l 1) = maxQuad P (Pi.single l 1) := fun l =>
    exists_eq_ciSup_of_finite (f := fun j => quad (P j) (Pi.single l 1))
  choose f hf using hatt
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := below n k) (t := Finset.univ) (f := f) (n := q - 1) (fun l _ => Finset.mem_univ _)
    (by rw [card_below hk, Finset.card_univ, Fintype.card_fin]; exact hqk)
  set S := ∑ l ∈ below n k, quad (P j) (Pi.single l 1) with hS
  set C := maxQuad P (Pi.single i 1) with hC
  have hCS : q * C ≤ S := by
    have h1 : ∑ l ∈ (below n k).filter (fun l => f l = j), C ≤
        ∑ l ∈ (below n k).filter (fun l => f l = j), quad (P j) (Pi.single l 1) := by
      refine Finset.sum_le_sum fun l hl => ?_
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hl
      rw [← h3, hf l]
      exact himin l h2
    have h2 : ∑ l ∈ (below n k).filter (fun l => f l = j), quad (P j) (Pi.single l 1) ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun l _ _ => quad_nonneg (hP j).posSemidef _
    have hC0 : 0 ≤ C := (quad_nonneg (hP j).posSemidef _).trans (quad_le_maxQuad P j _)
    have h3 : (q : ℝ) ≤ ((below n k).filter fun l => f l = j).card := by
      exact_mod_cast (by omega : q ≤ ((below n k).filter fun l => f l = j).card)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact (mul_le_mul_of_nonneg_right h3 hC0).trans (h1.trans h2)
  have hS0 : 0 < S := by
    refine Finset.sum_pos (fun l _ => quad_pos (hP j) fun h => ?_) hFne
    have := congrFun h l
    rw [Pi.single_eq_same] at this
    exact one_ne_zero this
  obtain ⟨v, hv, hvS⟩ := exists_signs (P j) (below n k) fun l => Pi.single l (1 : ℝ)
  obtain ⟨c, t, Φ, hc, hΦ, ht0, ht1, hz, hsmall⟩ := hsign i (mem_below.1 hiF) v hv
  refine ⟨t, Φ, Pi.single i 1, hΦ, ht0, ht1, ?_⟩
  by_contra hcon
  have hcon' := not_lt.1 hcon
  have hle := sum_diag_le hk (hP j).posSemidef hc
    (z := Real.exp (a * t) • (Φ *ᵥ Pi.single i 1))
    (fun l hl => by rw [Pi.smul_apply, hz l hl, smul_zero]) hvS hθ0
  simp only [Pi.smul_apply, smul_eq_mul] at hle
  rw [← hS] at hle
  set D := ∑ l : Fin n, ((if (l : ℕ) < k then c * v l else 0) -
    Real.exp (a * t) * (Φ *ᵥ Pi.single i 1) l) ^ 2 with hD
  have hexp : Real.exp (a * t) ^ 2 * Real.exp (-2 * a * t) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
    push_cast
    ring
  have hC0 : 0 ≤ C := (quad_nonneg (hP j).posSemidef _).trans (quad_le_maxQuad P j _)
  have hform : quad (P j) (Real.exp (a * t) • (Φ *ᵥ Pi.single i 1)) ≤ ρ * S := by
    rw [quad_smul]
    have h1 : quad (P j) (Φ *ᵥ Pi.single i 1) ≤ max κ 0 * (Real.exp (-2 * a * t) * C) :=
      ((quad_le_maxQuad P j _).trans hcon').trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (Real.exp_pos _).le hC0))
    calc Real.exp (a * t) ^ 2 * quad (P j) (Φ *ᵥ Pi.single i 1)
        ≤ Real.exp (a * t) ^ 2 * (max κ 0 * (Real.exp (-2 * a * t) * C)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = max κ 0 * (Real.exp (a * t) ^ 2 * Real.exp (-2 * a * t)) * C := by ring
      _ = ρ * (q * C) := by
          rw [hexp, hρ]
          field_simp
      _ ≤ ρ * S := mul_le_mul_of_nonneg_left hCS hρ0
  rw [lt_div_iff₀ hB] at hsmall
  have h1 := mul_le_mul_of_nonneg_left hform (by linarith : (0 : ℝ) ≤ 1 + θ)
  have h2 := mul_lt_mul_of_pos_right hsmall hS0
  linarith

end SwitchedLyapunovPieces
