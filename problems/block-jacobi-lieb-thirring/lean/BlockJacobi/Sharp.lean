import BlockJacobi.Finite

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# The constants are the least possible

Scalar operators on `ℤ`, Examples 4.1 and 4.2 of Hundertmark, Simon (arXiv:math-ph/0112027v1).
`b_0 = 1`, the other entries free: one eigenvalue `√5`, equality.
`a_0 = a`, the other entries free: the eigenvalues `±(a + 1/a)`, and `a → 1`.
-/

namespace BlockJacobi

open Finset Matrix Filter Topology

local notation "ℓ2" => lp (fun _ : ℤ => EuclideanSpace ℂ (Fin 1)) 2

/-! ## Scalar blocks -/

/-- The scalar block. -/
def sc (a : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := diagonal fun _ => (a : ℂ)

theorem isHermitian_sc (a : ℝ) : (sc a).IsHermitian := by
  rw [sc, IsHermitian, diagonal_conjTranspose]
  congr 1
  ext i
  exact Complex.conj_ofReal a

theorem eigenvalues_sc {a : ℝ} {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M.IsHermitian) (h : M = sc a)
    (i : Fin 1) : hM.eigenvalues i = a := by
  subst h
  have h1 := hM.trace_eq_sum_eigenvalues
  simp only [sc, trace_diagonal, univ_unique, sum_singleton] at h1
  rw [Subsingleton.elim i default]
  exact (Complex.ofReal_inj.mp h1).symm

theorem traceAbs_sc (a : ℝ) (h : (sc a).IsHermitian) : traceAbs h = |a| := by
  rw [traceAbs, sum_congr rfl fun i _ => by rw [eigenvalues_sc h rfl i]]
  simp

theorem excess_sc {a : ℝ} (ha : 0 ≤ a) : excess (sc a) = max (a - 1) 0 := by
  have h : (sc a)ᴴ * sc a = sc (a ^ 2) := by
    rw [(isHermitian_sc a).eq, sc, sc, diagonal_mul_diagonal]
    congr 1
    ext i
    push_cast
    ring
  rw [excess, sum_congr rfl fun i _ => by
    rw [eigenvalues_sc (isHermitian_conjTranspose_mul_self (sc a)) h i, Real.sqrt_sq ha]]
  simp

/-! ## Geometric sequences -/

theorem summable_geom {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    Summable fun n : ℤ => (μ ^ 2) ^ n.natAbs := by
  have h : Summable fun n : ℕ => (μ ^ 2) ^ n :=
    summable_geometric_of_lt_one (by positivity) (pow_lt_one₀ h0.le h1 two_ne_zero)
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using h

theorem memlp {μ C : ℝ} (h0 : 0 < μ) (h1 : μ < 1) {w : ℤ → ℝ} (hw : ∀ n, |w n| ≤ C * μ ^ n.natAbs) :
    Memℓp (fun n => (WithLp.toLp 2 fun _ => (w n : ℂ) : EuclideanSpace ℂ (Fin 1))) 2 := by
  apply memℓp_gen
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geom h0 h1).mul_left (C ^ 2))
  have h2 : ‖(WithLp.toLp 2 fun _ => (w n : ℂ) : EuclideanSpace ℂ (Fin 1))‖ = |w n| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  rw [h2, ENNReal.toReal_ofNat, Real.rpow_ofNat, ← pow_mul, mul_comm 2, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hw n) 2

/-- A real sequence as an element of `ℓ²(ℤ; ℂ)`. -/
noncomputable def mk {μ C : ℝ} (h0 : 0 < μ) (h1 : μ < 1) {w : ℤ → ℝ}
    (hw : ∀ n, |w n| ≤ C * μ ^ n.natAbs) : ℓ2 := ⟨_, memlp h0 h1 hw⟩

theorem mk_apply {μ C : ℝ} (h0 : 0 < μ) (h1 : μ < 1) {w : ℤ → ℝ}
    (hw : ∀ n, |w n| ≤ C * μ ^ n.natAbs) (n : ℤ) (a : Fin 1) :
    (mk h0 h1 hw n).ofLp a = (w n : ℂ) := rfl

theorem mk_ne_zero {μ C : ℝ} (h0 : 0 < μ) (h1 : μ < 1) {w : ℤ → ℝ}
    (hw : ∀ n, |w n| ≤ C * μ ^ n.natAbs) (hw0 : w 0 ≠ 0) : mk h0 h1 hw ≠ 0 := by
  intro h
  have h2 := mk_apply h0 h1 hw 0 0
  rw [h] at h2
  exact hw0 (Complex.ofReal_eq_zero.mp h2.symm)

/-- The eigenvalue equation of a scalar operator passes to multiples. -/
theorem eigen_smul {a b : ℤ → ℝ} {e : ℝ} {u : ℓ2} {w : ℤ → ℝ} (hu : ∀ n i, (u n).ofLp i = (w n : ℂ))
    (h : ∀ n, a (n - 1) * w (n - 1) + b n * w n + a n * w (n + 1) = e * w n) (c : ℂ) (n : ℤ) :
    (sc (a (n - 1))).conjTranspose.mulVec ((c • u) (n - 1)) + (sc (b n)).mulVec ((c • u) n) +
      (sc (a n)).mulVec ((c • u) (n + 1)) = (e : ℂ) • ((c • u) n : Fin 1 → ℂ) := by
  ext i
  rw [(isHermitian_sc _).eq]
  simp only [sc, Pi.add_apply, mulVec_diagonal, lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, hu,
    smul_eq_mul]
  have := congrArg (fun t : ℝ => c * (t : ℂ)) (h n)
  push_cast at this
  linear_combination this

/-! ## The constant of the diagonal -/

/-- The entries `b_0 = 1`, `b_n = 0`. -/
noncomputable def point (n : ℤ) : ℝ := if n = 0 then 1 else 0

theorem traceAbs_point (n : ℤ) (hn : n ≠ 0) : traceAbs (isHermitian_sc (point n)) = 0 := by
  rw [traceAbs_sc]
  simp [point, hn]

theorem summable_point : Summable fun n => traceAbs (isHermitian_sc (point n)) :=
  summable_of_ne_finset_zero (s := {0}) fun n hn => traceAbs_point n (by simpa using hn)

theorem excess_one : excess (sc 1) = 0 := by
  rw [excess_sc zero_le_one]
  simp

/-- The operator with `b_0 = 1` has the eigenvalue `√5`. -/
theorem point_eigenvector : ∃ u : ℓ2, ‖u‖ = 1 ∧ ∀ n,
    (sc 1).conjTranspose.mulVec (u (n - 1)) + (sc (point n)).mulVec (u n) +
      (sc 1).mulVec (u (n + 1)) = ((√5 : ℝ) : ℂ) • (u n : Fin 1 → ℂ) := by
  have h5 : (2 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  obtain ⟨h0, h1, h2, h3⟩ := root_spec h5
  set μ := root (√5)
  have hgap : √5 ^ 2 - 4 = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [hgap, Real.sqrt_one] at h3
  let w : ℤ → ℝ := fun n => μ ^ n.natAbs
  have hw : ∀ n, |w n| ≤ 1 * μ ^ n.natAbs := fun n => by
    rw [one_mul, abs_of_nonneg (by positivity)]
  have hμ : 1 - μ ^ 2 = μ := by
    have := h3
    field_simp at this
    linarith
  have hE : μ * √5 = 1 + μ ^ 2 := by
    rw [← h2]
    field_simp
    ring
  have heq : ∀ n : ℤ, 1 * w (n - 1) + point n * w n + 1 * w (n + 1) = √5 * w n := by
    intro n
    apply mul_left_cancel₀ h0.ne'
    have hr : μ * (√5 * w n) = (1 + μ ^ 2) * w n := by rw [← hE]; ring
    rw [hr]
    simp only [w, point]
    rcases lt_trichotomy n 0 with hn | hn | hn
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m + 1 : ℤ) := ⟨(-n - 1).toNat, by omega⟩
      rw [if_neg (by omega), show (n - 1).natAbs = m + 2 by omega, show n.natAbs = m + 1 by omega,
        show (n + 1).natAbs = m by omega]
      ring
    · subst hn
      simp only [if_true, zero_sub, zero_add, Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero]
      nlinarith
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m + 1 : ℤ) := ⟨(n - 1).toNat, by omega⟩
      rw [if_neg (by omega), show (n - 1).natAbs = m by omega, show n.natAbs = m + 1 by omega,
        show (n + 1).natAbs = m + 2 by omega]
      ring
  set v : ℓ2 := mk h0 h1 hw
  have hv : v ≠ 0 := mk_ne_zero h0 h1 hw (by simp [w])
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, fun n =>
    eigen_smul (a := fun _ => 1) (b := point) (mk_apply h0 h1 hw) heq _ n⟩
  rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem one_le_of_lineBound {c₁ c₂ : ℝ} (h : LineBound 1 c₁ c₂) : 1 ≤ c₁ := by
  obtain ⟨u, hu, heig⟩ := point_eigenvector
  have key := h (fun _ => sc 1) (fun n => sc (point n)) (fun n => isHermitian_sc (point n))
    summable_point (by simp only [excess_one]; exact summable_zero) 1 (fun _ => √5) (fun _ => u)
    ⟨fun _ => hu, fun i j hij => absurd (Subsingleton.elim i j) hij⟩ (fun _ n => heig n)
  have h6 : √(max (√5 ^ 2 - 4) 0) = 1 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [tsum_eq_single 0 traceAbs_point, traceAbs_sc] at key
  simp only [h6, excess_one, tsum_zero, mul_zero, add_zero, univ_unique, sum_singleton] at key
  simpa [point] using key

/-! ## The constant of the off-diagonal -/

theorem two_le {c₁ c₂ : ℝ} (h : LineBound 1 c₁ c₂) {a : ℝ} (ha : 1 < a) :
    2 * (a - 1 / a) ≤ c₂ * (a - 1) := by
  have ha0 : 0 < a := by linarith
  set μ := a⁻¹ with hμdef
  have h0 : 0 < μ := inv_pos.mpr ha0
  have h1 : μ < 1 := inv_lt_one_of_one_lt₀ ha
  have haμ : a * μ = 1 := mul_inv_cancel₀ ha0.ne'
  let p : ℤ → ℕ := fun n => if 1 ≤ n then (n - 1).toNat else (-n).toNat
  let α : ℤ → ℝ := fun n => if n = 0 then a else 1
  let w : ℤ → ℝ := fun n => μ ^ p n
  let w' : ℤ → ℝ := fun n => (-1) ^ n.natAbs * μ ^ p n
  have hwb : ∀ n, w n ≤ a * μ ^ n.natAbs := by
    intro n
    have h2 : n.natAbs ≤ p n + 1 := by
      simp only [p]
      split_ifs <;> omega
    have h3 : μ ^ (p n + 1) ≤ μ ^ n.natAbs := pow_le_pow_of_le_one h0.le h1.le h2
    have h4 : w n = a * μ ^ (p n + 1) := by
      rw [pow_succ, mul_comm (μ ^ p n), ← mul_assoc, haμ, one_mul]
    rw [h4]
    exact mul_le_mul_of_nonneg_left h3 ha0.le
  have hw : ∀ n, |w n| ≤ a * μ ^ n.natAbs := fun n => by
    rw [abs_of_nonneg (by positivity)]; exact hwb n
  have hw' : ∀ n, |w' n| ≤ a * μ ^ n.natAbs := fun n => by
    simp only [w', abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_pos h0]; exact hwb n
  have hcases : ∀ n : ℤ, (∃ m : ℕ, n = -(m + 1 : ℤ)) ∨ n = 0 ∨ n = 1 ∨ ∃ m : ℕ, n = m + 2 := by
    intro n
    rcases lt_trichotomy n 0 with hn | hn | hn
    · exact Or.inl ⟨(-n - 1).toNat, by omega⟩
    · exact Or.inr (Or.inl hn)
    · rcases eq_or_ne n 1 with h1 | h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr ⟨(n - 2).toNat, by omega⟩))
  have pneg : ∀ m : ℕ, p (-m : ℤ) = m := by
    intro m; simp only [p]; rw [if_neg (by omega)]; omega
  have ppos : ∀ m : ℕ, p (m + 1 : ℤ) = m := by
    intro m; simp only [p]; rw [if_pos (by omega)]; omega
  have heq : ∀ n : ℤ, α (n - 1) * w (n - 1) + 0 * w n + α n * w (n + 1) = (a + μ) * w n := by
    intro n
    simp only [w, α]
    rcases hcases n with ⟨m, rfl⟩ | rfl | rfl | ⟨m, rfl⟩
    · rw [if_neg (by omega), if_neg (by omega),
        show (-(m + 1 : ℤ) - 1 : ℤ) = -((m + 2 : ℕ) : ℤ) by push_cast; ring,
        show (-(m + 1 : ℤ) + 1 : ℤ) = -((m : ℕ) : ℤ) by ring,
        show (-(m + 1 : ℤ) : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, pneg, pneg, pneg]
      rw [pow_succ, pow_succ]
      linear_combination (-μ ^ m) * haμ
    · simp [p]
      ring
    · simp [p]
    · rw [if_neg (by omega), if_neg (by omega),
        show ((m : ℤ) + 2 - 1) = ((m : ℕ) : ℤ) + 1 by ring,
        show ((m : ℤ) + 2 + 1) = ((m + 2 : ℕ) : ℤ) + 1 by push_cast; ring,
        show ((m : ℤ) + 2) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring, ppos, ppos, ppos]
      rw [pow_succ, pow_succ]
      linear_combination (-μ ^ m) * haμ
  have hsign : ∀ n : ℤ, ((-1 : ℝ)) ^ (n + 1).natAbs = -(-1) ^ n.natAbs := by
    intro n
    rcases le_or_gt 0 n with hn | hn
    · rw [show (n + 1).natAbs = n.natAbs + 1 by omega, pow_succ]; ring
    · rw [show n.natAbs = (n + 1).natAbs + 1 by omega, pow_succ]; ring
  have heq' : ∀ n : ℤ, α (n - 1) * w' (n - 1) + 0 * w' n + α n * w' (n + 1) =
      (-(a + μ)) * w' n := by
    intro n
    have e1 := hsign n
    have e2 := hsign (n - 1)
    rw [sub_add_cancel] at e2
    have e3 := heq n
    simp only [w'] at *
    simp only [w] at e3
    rw [e1]
    have e4 : (-1 : ℝ) ^ (n - 1).natAbs = -(-1) ^ n.natAbs := by rw [e2]; ring
    rw [e4]
    linear_combination (-(-1 : ℝ) ^ n.natAbs) * e3
  set v : ℓ2 := mk h0 h1 hw
  set v' : ℓ2 := mk h0 h1 hw'
  have hv : v ≠ 0 := mk_ne_zero h0 h1 hw (by simp [w, p])
  have hv' : v' ≠ 0 := mk_ne_zero h0 h1 hw' (by simp [w', p])
  have horth : inner ℂ v v' = 0 := by
    rw [lp.inner_eq_tsum]
    have hF : ∀ n, inner ℂ (v n) (v' n) = ((w n * w' n : ℝ) : ℂ) := by
      intro n
      rw [PiLp.inner_apply]
      simp only [univ_unique, sum_singleton, v, v', mk_apply, RCLike.inner_apply,
        Complex.conj_ofReal]
      push_cast
      ring
    simp only [hF]
    rw [← Complex.ofReal_tsum]
    have hrefl : ∑' n, w n * w' n = -∑' n, w n * w' n := by
      rw [← tsum_neg, ← (Equiv.subLeft (1 : ℤ)).tsum_eq fun n => w n * w' n]
      refine tsum_congr fun n => ?_
      have hp : p (1 - n) = p n := by
        simp only [p]
        split_ifs <;> omega
      have hs : (-1 : ℝ) ^ (1 - n).natAbs = -(-1) ^ n.natAbs := by
        rw [show (1 - n).natAbs = (n - 1).natAbs by omega]
        have := hsign (n - 1)
        rw [sub_add_cancel] at this
        rw [this]; ring
      simp only [Equiv.subLeft_apply, w, w', hp, hs]
      ring
    have h2 : ∑' n, w n * w' n = 0 := by linarith
    rw [h2, Complex.ofReal_zero]
  have hexc : ∀ n, n ≠ 0 → excess (sc (α n)) = 0 := by
    intro n hn
    simp only [α, if_neg hn]
    rw [excess_sc zero_le_one]
    simp
  have hexs : Summable fun n => excess (sc (α n)) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => hexc n (by simpa using hn)
  have hb0 : traceAbs (isHermitian_sc 0) = 0 := by rw [traceAbs_sc, abs_zero]
  have hnorm : ∀ x : ℓ2, x ≠ 0 → ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := fun x hx => by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have key := h (fun n => sc (α n)) (fun _ => sc 0) (fun _ => isHermitian_sc 0)
    (by simp only [hb0]; exact summable_zero) hexs 2 ![a + μ, -(a + μ)]
    ![((‖v‖⁻¹ : ℝ) : ℂ) • v, ((‖v'‖⁻¹ : ℝ) : ℂ) • v']
    (by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i
        · exact hnorm v hv
        · exact hnorm v' hv'
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simp [inner_smul_left, inner_smul_right, horth]
        · simp [inner_smul_left, inner_smul_right, inner_eq_zero_symm.mp horth]
        · exact absurd rfl hij)
    (by
      intro i n
      fin_cases i
      · exact eigen_smul (a := α) (b := fun _ => 0) (mk_apply h0 h1 hw) heq _ n
      · exact eigen_smul (a := α) (b := fun _ => 0) (mk_apply h0 h1 hw') heq' _ n)
  rw [tsum_eq_single 0 hexc] at key
  have h6 : √(max ((a + μ) ^ 2 - 4) 0) = a - μ := by
    have h7 : (a + μ) ^ 2 - 4 = (a - μ) ^ 2 := by linear_combination 4 * haμ
    rw [h7, max_eq_left (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [Fin.sum_univ_two] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq, h6, hb0, tsum_zero, mul_zero,
    zero_add] at key
  have h8 : excess (sc (α 0)) = a - 1 := by
    simp only [α, if_true]
    rw [excess_sc ha0.le, max_eq_left (by linarith)]
  rw [h8] at key
  rw [one_div]
  linarith

theorem four_le_of_lineBound {c₁ c₂ : ℝ} (h : LineBound 1 c₁ c₂) : 4 ≤ c₂ := by
  have h1 : ∀ᶠ a in 𝓝[>] (1 : ℝ), 2 * (1 + 1 / a) ≤ c₂ := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha : 1 < a := ha
    have h2 := two_le h ha
    have h3 : 2 * (a - 1 / a) = 2 * (1 + 1 / a) * (a - 1) := by
      have : a ≠ 0 := by linarith
      field_simp
      ring
    rw [h3] at h2
    exact le_of_mul_le_mul_right h2 (by linarith)
  have h2 : Tendsto (fun a : ℝ => 2 * (1 + 1 / a)) (𝓝[>] 1) (𝓝 (2 * (1 + 1 / 1))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((tendsto_const_nhds.div tendsto_id one_ne_zero).const_add 1).const_mul 2
  have h3 := le_of_tendsto h2 h1
  linarith

end BlockJacobi
