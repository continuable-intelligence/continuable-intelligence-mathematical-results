import SwitchedLyapunovPieces.Reach

set_option autoImplicit false

/-!
# Two modes with separated time scales

The rates of the two modes are powers of a large parameter `M`. Each operator `op` is a limit of
transitions of durations tending to zero, the top operator also of transitions of any fixed
duration, and the modes have a certificate with `k` pieces.
-/

namespace SwitchedLyapunovPieces

open Matrix Filter Topology

variable {n N k : ℕ}

/-- A mode built on operators that increase the maximum of the pieces at most by the factor
`1 + γ` decays at the rate `a` if `b ≥ a + μ 0 γ / 2`. -/
theorem maxQuad_exp_mode_le {m : ℕ} (hm : 1 ≤ m) {Q : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ i, (Q i).PosSemidef) {T : ℕ → Matrix (Fin n) (Fin n) ℝ} (hk0 : 0 < k)
    (hT : IsChain k T) {γ : ℝ} (hγ : 0 ≤ γ)
    (hle : ∀ j < k, ∀ x i, quad (Q i) (T j *ᵥ x) ≤ (1 + γ) * maxQuad Q x) {μ : ℕ → ℝ}
    (hμ : Antitone μ) (hμk : μ (k - 1) = 0) {a b : ℝ} (hb : 2 * a + μ 0 * γ ≤ 2 * b) {t : ℝ}
    (ht : 0 ≤ t) (x : Fin n → ℝ) :
    maxQuad Q (NormedSpace.exp (t • mode T k b μ) *ᵥ x) ≤
      Real.exp (-2 * a * t) * maxQuad Q x := by
  set p := increment fun i => Real.exp (-μ i * t) with hp
  have hμ0 : 0 ≤ μ 0 := by
    have := hμ (Nat.zero_le (k - 1))
    rwa [hμk] at this
  have hpnn : ∀ j ∈ Finset.range k, 0 ≤ p j := fun j _ => by
    rcases j with _ | j
    · exact (Real.exp_pos _).le
    · simp only [hp, increment, sub_nonneg, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right (hμ (Nat.le_succ j)) ht
      linarith
  have hpsum : ∑ j ∈ Finset.range k, p j = 1 := by
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    rw [hp, sum_increment]
    rw [Nat.add_sub_cancel] at hμk
    rw [hμk, neg_zero, zero_mul, Real.exp_zero]
  set W := maxQuad Q x with hW
  have hW0 : 0 ≤ W := (quad_nonneg (hQ ⟨0, hm⟩) x).trans (quad_le_maxQuad Q _ x)
  refine maxQuad_le hm fun i => ?_
  have hvec : NormedSpace.exp (t • mode T k b μ) *ᵥ x =
      Real.exp (-b * t) • ∑ j ∈ Finset.range k, p j • (T j *ᵥ x) := by
    rw [hT.exp_mode, smul_mulVec, sum_mulVec]
    simp only [smul_mulVec, hp]
  have hterm : ∀ j ∈ Finset.range k, p j * quad (Q i) (T j *ᵥ x) ≤
      p j * ((1 + γ) * W) - if j = 0 then p 0 * (γ * W) else 0 := fun j hj => by
    by_cases h0 : j = 0
    · rw [if_pos h0, h0, hT.zero, one_mulVec]
      have h1 := mul_le_mul_of_nonneg_left (quad_le_maxQuad Q i x)
        (hpnn 0 (Finset.mem_range.2 hk0))
      rw [← hW] at h1
      linarith
    · rw [if_neg h0, sub_zero]
      exact mul_le_mul_of_nonneg_left (hle j (Finset.mem_range.1 hj) x i) (hpnn j hj)
  have hconv : quad (Q i) (∑ j ∈ Finset.range k, p j • (T j *ᵥ x)) ≤
      (1 + γ) * W - p 0 * (γ * W) := by
    refine ((quad_convex (hQ i) _ p hpnn hpsum _).trans (Finset.sum_le_sum hterm)).trans
      (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hpsum, one_mul, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.2 hk0)]
  have hp0 : 1 - μ 0 * t ≤ p 0 := by
    have := Real.add_one_le_exp (-μ 0 * t)
    simp only [hp, increment]
    linarith
  have hfac : (1 + γ) * W - p 0 * (γ * W) ≤ Real.exp (μ 0 * γ * t) * W := by
    have h1 := Real.add_one_le_exp (μ 0 * γ * t)
    have h2 := mul_le_mul_of_nonneg_right hp0 (mul_nonneg hγ hW0)
    have h3 := mul_le_mul_of_nonneg_right h1 hW0
    nlinarith
  rw [hvec, quad_smul]
  have hE : Real.exp (-b * t) ^ 2 * Real.exp (μ 0 * γ * t) ≤ Real.exp (-2 * a * t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right hb ht
    push_cast
    linarith
  calc Real.exp (-b * t) ^ 2 * quad (Q i) (∑ j ∈ Finset.range k, p j • (T j *ᵥ x))
      ≤ Real.exp (-b * t) ^ 2 * (Real.exp (μ 0 * γ * t) * W) :=
        mul_le_mul_of_nonneg_left (hconv.trans hfac) (by positivity)
    _ = Real.exp (-b * t) ^ 2 * Real.exp (μ 0 * γ * t) * W := by ring
    _ ≤ Real.exp (-2 * a * t) * W := mul_le_mul_of_nonneg_right hE hW0

/-- The rates of the modes. -/
def rate (k : ℕ) (M : ℝ) (i : ℕ) : ℝ := M ^ (2 * (k - 1 - i)) - 1

theorem rate_antitone (k : ℕ) {M : ℝ} (hM : 1 ≤ M) : Antitone (rate k M) := fun i j hij => by
  simp only [rate]
  have := pow_le_pow_right₀ hM (show 2 * (k - 1 - j) ≤ 2 * (k - 1 - i) by omega)
  linarith

theorem rate_last (k : ℕ) (M : ℝ) : rate k M (k - 1) = 0 := by simp [rate]

theorem tendsto_fast {u v : ℕ} (huv : v < u) :
    Tendsto (fun M : ℝ => (M ^ (2 * u) - 1) * (M ^ (2 * v + 1))⁻¹) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hpos : 0 < M ^ (2 * v + 1) := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have h1 := pow_le_pow_right₀ hM (show 2 * v + 2 ≤ 2 * u by omega)
  have h2 := one_le_pow₀ hM (n := 2 * v + 1)
  have h3 : M * M ^ (2 * v + 1) = M ^ (2 * v + 2) := by ring
  simp only [id]
  nlinarith

theorem tendsto_slow {u v : ℕ} (huv : u ≤ v) :
    Tendsto (fun M : ℝ => (M ^ (2 * u) - 1) * (M ^ (2 * v + 1))⁻¹) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have := one_le_pow₀ hM (n := 2 * u)
    exact mul_nonneg (by linarith) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : 0 < M := by linarith
    have hpos : 0 < M ^ (2 * v + 1) := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    have h1 := pow_le_pow_right₀ hM (show 2 * u ≤ 2 * v by omega)
    have h2 : M⁻¹ * M ^ (2 * v + 1) = M ^ (2 * v) := by
      rw [pow_succ]
      field_simp
    linarith

theorem tendsto_time (v : ℕ) : Tendsto (fun M : ℝ => (M ^ (2 * v + 1))⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop (by omega)).inv_tendsto_atTop

/-- The systems: the first matrix belongs to the chain of copies, all others to the alternating
chain. -/
noncomputable def system (n k N : ℕ) (a M : ℝ) (i : Fin N) : Matrix (Fin n) (Fin n) ℝ :=
  mode (op n k (decide ((i : ℕ) = 0))) k (a + M⁻¹) (rate k M)

theorem exists_mode_index (hN : 2 ≤ N) (s : Bool) : ∃ i : Fin N, decide ((i : ℕ) = 0) = s := by
  cases s
  · exact ⟨⟨1, by omega⟩, by simp⟩
  · exact ⟨⟨0, by omega⟩, by simp⟩

/-- A transition along one arc. -/
theorem Transition.single (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {s : ℝ} (hs : 0 ≤ s) :
    Transition A s (NormedSpace.exp (s • A i)) := by
  have := (Transition.nil (A := A)).arc i hs
  rwa [zero_add, Matrix.mul_one] at this

theorem tendsto_decay (a : ℝ) : Tendsto (fun M : ℝ => a + M⁻¹) atTop (𝓝 a) := by
  simpa using (tendsto_const_nhds (x := a)).add (tendsto_inv_atTop_zero (𝕜 := ℝ))

/-- Every operator is a limit of transitions of durations tending to zero. -/
theorem isLimit_op (hk0 : 0 < k) (hk : k ≤ n) (hN : 2 ≤ N) (a : ℝ) (s : Bool) (j : ℕ)
    (hj : j < k) : IsLimit (fun M => system n k N a M) 0 (op n k s j) := by
  obtain ⟨i, hi⟩ := exists_mode_index hN s
  refine ⟨fun M => (M ^ (2 * (k - 1 - j) + 1))⁻¹,
    fun M => NormedSpace.exp ((M ^ (2 * (k - 1 - j) + 1))⁻¹ • system n k N a M i), ?_,
    tendsto_time _, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact Transition.single _ i (by positivity)
  · have := (op_isChain hk0 hk s).tendsto_exp_mode hj (tendsto_decay a)
      (tendsto_time (k - 1 - j)) (μ := rate k) (fun l hl => tendsto_fast (by omega))
      (fun l hl hlk => tendsto_slow (by omega))
    rw [mul_zero, Real.exp_zero, one_smul] at this
    simpa only [system, hi] using this

/-- The top operator is a limit of transitions of the fixed duration `τ`. -/
theorem isLimit_top (hk0 : 0 < k) (hk : k ≤ n) (hN : 2 ≤ N) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IsLimit (fun M => system n k N a M) τ (Real.exp (-a * τ) • op n k true (k - 1)) := by
  obtain ⟨i, hi⟩ := exists_mode_index hN true
  refine ⟨fun _ => τ, fun M => NormedSpace.exp (τ • system n k N a M i),
    Eventually.of_forall fun M => Transition.single _ i hτ.le, tendsto_const_nhds, ?_⟩
  have := (op_isChain hk0 hk true).tendsto_exp_mode (j := k - 1) (by omega) (tendsto_decay a)
    (tendsto_const_nhds (x := τ)) (μ := rate k) (fun l hl => ?_) (fun l hl hlk => ?_)
  · simpa only [system, hi] using this
  · refine Tendsto.atTop_mul_const hτ (tendsto_atTop_add_const_right _ (-1) ?_)
    exact tendsto_pow_atTop (by omega)
  · have hl' : l = k - 1 := by omega
    simp only [hl', rate_last, zero_mul]
    exact tendsto_const_nhds

/-- The systems have a certificate with `m ≥ k` pieces of rate `a`. -/
theorem system_hasMaxQuad {m : ℕ} (hk0 : 0 < k) (hk : k ≤ n) (hkm : k ≤ m) (a : ℝ) {M : ℝ}
    (hM : 1 ≤ M) : HasMaxQuad (system n k N a M) m a := by
  have hM0 : 0 < M := by linarith
  have hr : 0 ≤ rate k M 0 := by
    have := rate_antitone k hM (Nat.zero_le (k - 1))
    rwa [rate_last] at this
  have hn : (0 : ℝ) < n := by exact_mod_cast hk0.trans_le hk
  set e : ℝ := 2 * M⁻¹ / ((rate k M 0 + 1) * n) with he
  have he0 : 0 < e := by positivity
  refine ⟨fun i => piece n k e i, fun i => piece_posDef he0 i, fun t Φ hΦ => ?_⟩
  have hb : 2 * a + rate k M 0 * (n * e) ≤ 2 * (a + M⁻¹) := by
    have h1 : n * e = 2 * M⁻¹ / (rate k M 0 + 1) := by
      rw [he]
      field_simp
    have h2 : rate k M 0 * (2 * M⁻¹ / (rate k M 0 + 1)) ≤ 2 * M⁻¹ := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      have : 0 < M⁻¹ := by positivity
      nlinarith
    rw [h1]
    linarith
  induction hΦ with
  | nil => intro x; simp
  | @arc t Φ i s hs _ ih =>
    intro x
    rw [← mulVec_mulVec]
    have h1 := maxQuad_exp_mode_le (by omega) (fun i : Fin m => (piece_posDef he0 (i : ℕ)
      (n := n) (k := k)).posSemidef) hk0
      (op_isChain hk0 hk (decide ((i : ℕ) = 0))) (by positivity)
      (fun j hj x l => quad_piece_op_le hk0 hk hkm he0 _ hj x l)
      (rate_antitone k hM) (rate_last k M) hb hs (Φ *ᵥ x)
    refine h1.trans ((mul_le_mul_of_nonneg_left (ih x) (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- Transitions of the systems preserve the span of the first `k` unit vectors. -/
theorem system_preserves (hk0 : 0 < k) (hk : k ≤ n) {a M t : ℝ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Transition (system n k N a M) t Φ) {x : Fin n → ℝ}
    (hx : ∀ l : Fin n, k ≤ (l : ℕ) → x l = 0) : ∀ l : Fin n, k ≤ (l : ℕ) → (Φ *ᵥ x) l = 0 := by
  induction hΦ with
  | nil => simpa using hx
  | @arc t Φ i s hs _ ih =>
    intro l hl
    rw [← mulVec_mulVec, system, (op_isChain hk0 hk _).exp_mode, smul_mulVec, sum_mulVec,
      Pi.smul_apply, Finset.sum_apply]
    rw [Finset.sum_eq_zero, smul_zero]
    intro j hj
    rw [smul_mulVec, Pi.smul_apply,
      (op_mulVec_sq hk0 hk _ (Finset.mem_range.1 hj) _ l).1 hl, ih l hl, smul_zero]

end SwitchedLyapunovPieces
