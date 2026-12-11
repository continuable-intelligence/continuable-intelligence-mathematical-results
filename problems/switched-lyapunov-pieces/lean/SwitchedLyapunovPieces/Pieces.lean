import SwitchedLyapunovPieces.Statement
import SwitchedLyapunovPieces.Main

set_option autoImplicit false

/-!
# Maxima of `m'` forms: the theorems
-/

namespace SwitchedLyapunovPieces

open Matrix

variable {n m m' N : ℕ}

/-- The pieces can be grouped: with `m ≤ q m'` the sums over `m'` groups of at most `q` pieces lose
at most the factor `q`. -/
theorem HasMaxQuad.hasMaxQuadFactor {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {a : ℝ} (hm : 1 ≤ m)
    {q : ℕ} (hq : m ≤ q * m') (h : HasMaxQuad A m a) : HasMaxQuadFactor A m' q a := by
  classical
  obtain ⟨Q, hQ, hV⟩ := h
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hq
    omega
  have hm' : 1 ≤ m' := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hq
    omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  let f : Fin m → Fin m' := fun i => ⟨i / q, Nat.div_lt_of_lt_mul (i.2.trans_le hq)⟩
  let g : Fin m' → Finset (Fin m) := fun j => Finset.univ.filter fun i => f i = j
  have hcard : ∀ j, (g j).card ≤ q := fun j => by
    have hmaps : ∀ i ∈ g j, (i : ℕ) % q ∈ Finset.range q := fun i _ =>
      Finset.mem_range.2 (Nat.mod_lt _ hq0)
    have hinj : Set.InjOn (fun i : Fin m => (i : ℕ) % q) (g j) := fun i hi l hl hil => by
      have h1 : f i = f l := (Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hl).2.symm
      have h2 : (i : ℕ) / q = l / q := congrArg Fin.val h1
      have h3 : (i : ℕ) % q = l % q := hil
      refine Fin.ext ?_
      rw [← Nat.div_add_mod (i : ℕ) q, h2, h3, Nat.div_add_mod]
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    rwa [Finset.card_range] at this
  let i₀ : Fin m := ⟨0, hm⟩
  let P : Fin m' → Matrix (Fin n) (Fin n) ℝ := fun j =>
    if (g j).Nonempty then ∑ i ∈ g j, Q i else Q i₀
  have hV0 : ∀ x, 0 ≤ maxQuad Q x := fun x =>
    (quad_nonneg (hQ i₀).posSemidef x).trans (quad_le_maxQuad Q i₀ x)
  have hlow : ∀ x, maxQuad Q x ≤ maxQuad P x := fun x => by
    refine maxQuad_le hm fun i => le_trans ?_ (quad_le_maxQuad P (f i) x)
    have hi : i ∈ g (f i) := Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩
    simp only [P]
    rw [if_pos ⟨i, hi⟩, quad_sum_matrix]
    exact Finset.single_le_sum (f := fun i => quad (Q i) x)
      (fun l _ => quad_nonneg (hQ l).posSemidef x) hi
  have hupp : ∀ x, maxQuad P x ≤ q * maxQuad Q x := fun x => by
    refine maxQuad_le hm' fun j => ?_
    simp only [P]
    by_cases hj : (g j).Nonempty
    · rw [if_pos hj, quad_sum_matrix]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => quad_le_maxQuad Q i x).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard j) (hV0 x)
    · rw [if_neg hj]
      exact (quad_le_maxQuad Q i₀ x).trans (le_mul_of_one_le_left (hV0 x) hq1)
  refine ⟨P, fun j => ?_, fun t Φ hΦ x => ?_⟩
  · simp only [P]
    by_cases hj : (g j).Nonempty
    · rw [if_pos hj]
      refine posDef_of_quad ?_ fun x hx => ?_
      · rw [Matrix.IsSymm, transpose_sum]
        exact Finset.sum_congr rfl fun i _ => isSymm_of_posSemidef (hQ i).posSemidef
      · rw [quad_sum_matrix]
        exact Finset.sum_pos (fun i _ => quad_pos (hQ i) hx) hj
    · rw [if_neg hj]
      exact hQ i₀
  · refine (hupp _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
    exact (hV t Φ hΦ x).trans (mul_le_mul_of_nonneg_left (hlow x) (Real.exp_pos _).le)

/-- One form is a maximum of `m'` equal forms. -/
theorem HasQuad.hasMaxQuadFactor (hm' : 1 ≤ m') {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {κ a : ℝ}
    (h : HasQuad A κ a) : HasMaxQuadFactor A m' κ a := by
  obtain ⟨P, hP, hdecay⟩ := h
  have hne : Nonempty (Fin m') := ⟨⟨0, hm'⟩⟩
  refine ⟨fun _ => P, fun _ => hP, fun t Φ hΦ x => ?_⟩
  simpa only [maxQuad, ciSup_const] using hdecay t Φ hΦ x

theorem le_ceil_mul (hm' : 1 ≤ m') : m ≤ ⌈(m : ℝ) / m'⌉₊ * m' := by
  have h0 : (0 : ℝ) < m' := by exact_mod_cast hm'
  have h1 := Nat.le_ceil ((m : ℝ) / m')
  rw [div_le_iff₀ h0] at h1
  exact_mod_cast h1

theorem one_le_ceil (hm : 1 ≤ m) (hm' : 1 ≤ m') : 1 ≤ ⌈(m : ℝ) / m'⌉₊ :=
  Nat.one_le_ceil_iff.2 (div_pos (by exact_mod_cast hm) (by exact_mod_cast hm'))

theorem mul_ceil_sub_one_lt (hm : 1 ≤ m) (hm' : 1 ≤ m') : m' * (⌈(m : ℝ) / m'⌉₊ - 1) < m := by
  by_contra hcon
  have h0 : (0 : ℝ) < m' := by exact_mod_cast hm'
  have h1 : (m : ℝ) / m' ≤ (⌈(m : ℝ) / m'⌉₊ - 1 : ℕ) := by
    rw [div_le_iff₀ h0, mul_comm]
    exact_mod_cast not_lt.1 hcon
  have h2 := Nat.ceil_le.2 h1
  have h3 := one_le_ceil hm hm'
  omega

/-- **Bounds in every dimension.** A certificate with `m` pieces can be replaced by a maximum of
`m'` forms with the factors `⌈m / m'⌉` and `n`, and never with a factor below `⌈min m n / m'⌉` for
all systems. -/
theorem pieces_bounds (n m m' N : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hm' : 1 ≤ m') (hN : 2 ≤ N)
    (a : ℝ) :
    (∀ A : Fin N → Matrix (Fin n) (Fin n) ℝ, HasMaxQuad A m a →
      HasMaxQuadFactor A m' ⌈(m : ℝ) / m'⌉₊ a ∧ HasMaxQuadFactor A m' n a) ∧
    ∀ κ : ℝ, (∀ A : Fin N → Matrix (Fin n) (Fin n) ℝ, HasMaxQuad A m a →
      HasMaxQuadFactor A m' κ a) → (⌈((min m n : ℕ) : ℝ) / m'⌉₊ : ℝ) ≤ κ := by
  refine ⟨fun A hA => ⟨hA.hasMaxQuadFactor hm (le_ceil_mul hm'),
    (hA.expBounded hm).hasQuad.hasMaxQuadFactor hm'⟩, fun κ hκ => ?_⟩
  have hk0 : 1 ≤ min m n := by omega
  by_contra hlt
  obtain ⟨A, hA, hP⟩ := exists_system_max (m := m) hk0 (min_le_right m n) (min_le_left m n) hm' hN
    (one_le_ceil hk0 hm') (mul_ceil_sub_one_lt hk0 hm') a (not_le.1 hlt) zero_le_one one_lt_two
  obtain ⟨P, hPpos, hPdecay⟩ := hκ A hA
  obtain ⟨t, Φ, x, hΦ, -, -, hx⟩ := hP P hPpos
  exact absurd (hPdecay t Φ hΦ x) (not_le.2 hx)

/-- **The factor for `m'` pieces.** -/
theorem pieces_main : PiecesStatement := by
  intro n m m' N hm hm' hmn hN a
  obtain ⟨hupp, hlow⟩ := pieces_bounds n m m' N (hm.trans hmn) hm hm' hN a
  refine ⟨fun A hA => (hupp A hA).1, fun κ hκ => ?_⟩
  have := hlow κ hκ
  rwa [min_eq_left hmn] at this

/-- **The time span for `m'` pieces.** -/
theorem pieces_span_main : PiecesSpanStatement := by
  intro n m m' N hm hm' hmn hN a ha
  set q := ⌈(m : ℝ) / m'⌉₊ with hq
  have hq1 : 1 ≤ q := one_le_ceil hm hm'
  have hqR1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqR : (0 : ℝ) < q := by linarith
  have hmax0 : ∀ P : Fin m' → Matrix (Fin n) (Fin n) ℝ, (∀ j, (P j).PosDef) → ∀ x,
      0 ≤ maxQuad P x := fun P hP x =>
    (quad_nonneg (hP ⟨0, hm'⟩).posSemidef x).trans (quad_le_maxQuad P ⟨0, hm'⟩ x)
  refine ⟨⟨div_nonneg (Real.log_nonneg hqR1) (by linarith), fun A hA => ?_⟩, fun τ hτ => ?_⟩
  · obtain ⟨P, hP, hdecay⟩ := hA.hasMaxQuadFactor hm (le_ceil_mul hm')
    refine ⟨P, hP, fun t Φ hΦ ht x => (hdecay t Φ hΦ x).trans ?_⟩
    rw [div_le_iff₀ (by linarith)] at ht
    have h1 : (q : ℝ) * Real.exp (-2 * a * t) ≤ 1 := by
      rw [← Real.exp_log hqR, ← Real.exp_add, Real.exp_le_one_iff]
      linarith
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h1 (hmax0 P hP x)).trans (one_mul _).le
  · obtain ⟨hτ0, hτA⟩ := hτ
    by_contra hlt
    obtain ⟨τ₁, h1, h2⟩ := exists_between (not_le.1 hlt)
    have hκ : Real.exp (2 * a * τ₁) < q := by
      rw [← Real.lt_log_iff_exp_lt hqR]
      rw [lt_div_iff₀ (by linarith)] at h2
      linarith
    obtain ⟨A, hA, hP⟩ := exists_system_max (m := m) hm hmn le_rfl hm' hN hq1
      (mul_ceil_sub_one_lt hm hm') a hκ hτ0 h1
    obtain ⟨P, hPpos, hPdecay⟩ := hτA A hA
    obtain ⟨t, Φ, x, hΦ, ht0, ht1, hx⟩ := hP P hPpos
    refine absurd (hPdecay t Φ hΦ ht0 x) (not_le.2 (lt_of_le_of_lt ?_ hx))
    rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (hmax0 P hPpos x) (Real.one_le_exp ?_)
    have := mul_le_mul_of_nonneg_left ht1 (by linarith : (0 : ℝ) ≤ 2 * a)
    linarith

end SwitchedLyapunovPieces
