import ExactGapFamilyTwo.ContrOdd
import ExactGapFamilyTwo.RowExact

/-!
# The odd row: `AC(m)` at `a = 1` for every odd `m ≥ 7`

For `m = 2K + 1`, `K ≥ 3`, the start `startE m 1 α` with `α = 1 / (m + 1)` is the Gram form
`(1 + s s') (α + c s s')`, `c = 1 / (m (m + 1))`, of the feature map `Φ₀(s) = u(s) ⊗ y(s)`,
`u = (1, s)`, `y = (√α, √c s)` (`α + c m s = (1 + s) / (m + 1)`: the linear factor takes the centre
root `s = -1` of `L`). The row is of rank one, `p ⊗ y(m)`, with `p = (p₁, p₂)` (`p1P`, `p2P`):
`p₁ + s p₂ = κ M₁(s)`, `p₂ - s p₁ = κ W(s)`, `κ = (1 + m²) / M₁(m)`, where `M₁ = Π_K(X + 1)` and `W`
are those of `ContrOdd`; `M₁ = (1 + X²) qO + c₁ X + c₀` (`qO_split`) makes `p` a polynomial of
degree `≤ m - 2`. By `ContrOdd.contrOdd`, `p₁² + p₂² ≤ 1 + m²` on `[-m, m]` (`p_contr`), and
Lukács' theorem on `[-m, m]` completes `(1 + m²) - (p₁² + p₂²)`; law VLS (`RowChain.vls`) gives a
chain of `m - 2` valid queries whose last level-0 kernel is `κ M₁(s) (1 + s) / (m + 1)`, zero at
every admissible `s ≠ m` (`L_zero_odd`).

Main results: `rowOdd`, `baseACAll_odd` (`BaseACAll (2K + 1) 1`, `K ≥ 3`),
`acOdd` (`∀ m, 7 ≤ m → Odd m → BaseACAll m 1`), `esd0_one` (`ESD0_1`:
`∀ m, 3 ≤ m → BaseESDAll 0 m 1`), `rowOdd_witness`.

No `decide`, no `fin_cases`. `omega` is used 25 times, only on natural-number degree and index
arithmetic: `qO_deg` 2, `p_deg` 4, `L_zero_odd` 5, `rowOdd` 13, `acOdd` 1.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

namespace RowOdd

open Polynomial Finset RowChain ContrOdd RowExact

/-- The quotient of `M₁ = Π_K(X + 1)` by `1 + X²`. -/
noncomputable def qO : ℕ → ℝ[X]
  | 0 => 0
  | K + 1 => qO K * ((X + 1) ^ 2 - C (4 * ((K : ℝ) + 1) ^ 2)) + C (ContrOdd.cR K).2 * X +
      C ((ContrOdd.cR K).1 + 2 * (ContrOdd.cR K).2)

/-- `M₁(s) = (1 + s²) qO(s) + c₁ s + c₀`. -/
theorem qO_split (K : ℕ) (s : ℝ) :
    Contr.piC K (s + 1) =
      (1 + s ^ 2) * (qO K).eval s + (ContrOdd.cR K).2 * s + (ContrOdd.cR K).1 := by
  induction K with
  | zero => simp [qO, ContrOdd.cR, Contr.piC]
  | succ K ih =>
    rw [Contr.piC_succ, ih]
    simp only [qO, ContrOdd.cR, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_one]
    ring

theorem qO_deg (K : ℕ) : (qO (K + 1)).natDegree ≤ 2 * K := by
  induction K with
  | zero => simp [qO, ContrOdd.cR]
  | succ K ih =>
    have hF : ((X + 1) ^ 2 - C (4 * (((K + 1 : ℕ) : ℝ) + 1) ^ 2) : ℝ[X]).natDegree ≤ 2 := by
      compute_degree
    rw [qO]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact natDegree_mul_le.trans (by omega)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
    · rw [natDegree_C]; exact Nat.zero_le _

/-! ### The row -/

/-- `α = 1 / (m + 1)`. -/
noncomputable def alO (K : ℕ) : ℝ := 1 / (mo K + 1)

/-- `c = 1 / (m (m + 1))`. -/
noncomputable def cO (K : ℕ) : ℝ := 1 / (mo K * (mo K + 1))

/-- `κ = (1 + m²) / M₁(m)`. -/
noncomputable def kO (K : ℕ) : ℝ := (1 + mo K ^ 2) / Contr.piC K (Contr.mm K)

/-- The coefficient `a = (m c₀ - c₁) / M₁(m)`. -/
noncomputable def aO (K : ℕ) : ℝ :=
  (mo K * (ContrOdd.cR K).1 - (ContrOdd.cR K).2) / Contr.piC K (Contr.mm K)

/-- `p₁ = κ (qO + c₀) - a X`. -/
noncomputable def p1P (K : ℕ) : ℝ[X] := C (kO K) * (qO K + C (ContrOdd.cR K).1) - C (aO K) * X

/-- `p₂ = κ (X qO + c₁) + a`. -/
noncomputable def p2P (K : ℕ) : ℝ[X] := C (kO K) * (X * qO K + C (ContrOdd.cR K).2) + C (aO K)

theorem p_dot (K : ℕ) (s : ℝ) :
    (p1P K).eval s + s * (p2P K).eval s = kO K * Contr.piC K (s + 1) := by
  rw [qO_split]
  simp only [p1P, p2P, eval_add, eval_sub, eval_mul, eval_C, eval_X]
  ring

theorem p_perp (K : ℕ) (s : ℝ) : (p2P K).eval s - s * (p1P K).eval s = kO K * wO K s := by
  have hP := (Contr.piC_pos K).ne'
  have hm : (1 + mo K ^ 2) ≠ 0 := by positivity
  simp only [p1P, p2P, kO, aO, wO, eval_add, eval_sub, eval_mul, eval_C, eval_X]
  field_simp
  ring

theorem p_top (K : ℕ) : (p1P K).eval (mo K) = 1 ∧ (p2P K).eval (mo K) = mo K := by
  have hd := p_dot K (mo K)
  have hq := p_perp K (mo K)
  have hw : wO K (mo K) = 0 := by simp [wO]
  rw [hw, mul_zero] at hq
  rw [← mm_eq] at hd
  have hP := (Contr.piC_pos K).ne'
  have hk : kO K * Contr.piC K (Contr.mm K) = 1 + mo K ^ 2 := by rw [kO]; field_simp
  rw [hk] at hd
  have h2 : (p2P K).eval (mo K) = mo K * (p1P K).eval (mo K) := by linarith
  rw [h2] at hd
  have hm : (1 + mo K ^ 2) ≠ 0 := by positivity
  have h1 : (p1P K).eval (mo K) = 1 := by
    have e : (p1P K).eval (mo K) * (1 + mo K ^ 2) = 1 * (1 + mo K ^ 2) := by
      linear_combination hd
    exact mul_right_cancel₀ hm e
  exact ⟨h1, by rw [h2, h1, mul_one]⟩

/-- **The contraction of the row** on `[-m, m]` (from `ContrOdd.contrOdd`). -/
theorem p_contr (K : ℕ) (hK : 3 ≤ K) (s : ℝ) (h1 : -mo K ≤ s) (h2 : s ≤ mo K) :
    (p1P K).eval s ^ 2 + (p2P K).eval s ^ 2 ≤ 1 + mo K ^ 2 := by
  have hc := contrOdd K hK s h1 h2
  simp only [mO, ← mm_eq] at hc
  have hP := Contr.piC_pos K
  have hd := p_dot K s
  have hq := p_perp K s
  have hnorm : (1 + s ^ 2) * ((p1P K).eval s ^ 2 + (p2P K).eval s ^ 2) =
      kO K ^ 2 * (Contr.piC K (s + 1) ^ 2 + wO K s ^ 2) := by
    have e : (1 + s ^ 2) * ((p1P K).eval s ^ 2 + (p2P K).eval s ^ 2) =
        ((p1P K).eval s + s * (p2P K).eval s) ^ 2 + ((p2P K).eval s - s * (p1P K).eval s) ^ 2 := by
      ring
    rw [e, hd, hq]; ring
  have hk : kO K ^ 2 * Contr.piC K (Contr.mm K) ^ 2 = (1 + mo K ^ 2) ^ 2 := by
    rw [kO]; field_simp
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hm : 0 < 1 + mo K ^ 2 := by positivity
  have key : (1 + s ^ 2) * ((p1P K).eval s ^ 2 + (p2P K).eval s ^ 2) * (1 + mo K ^ 2) ≤
      (1 + s ^ 2) * (1 + mo K ^ 2) * (1 + mo K ^ 2) := by
    rw [hnorm]
    calc kO K ^ 2 * (Contr.piC K (s + 1) ^ 2 + wO K s ^ 2) * (1 + mo K ^ 2)
        = kO K ^ 2 * ((1 + mo K ^ 2) * (Contr.piC K (s + 1) ^ 2 + wO K s ^ 2)) := by ring
      _ ≤ kO K ^ 2 * ((1 + s ^ 2) * Contr.piC K (Contr.mm K) ^ 2) :=
          mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = (1 + s ^ 2) * (kO K ^ 2 * Contr.piC K (Contr.mm K) ^ 2) := by ring
      _ = (1 + s ^ 2) * (1 + mo K ^ 2) * (1 + mo K ^ 2) := by rw [hk]; ring
  have k2 := le_of_mul_le_mul_right key hm
  exact le_of_mul_le_mul_left k2 hpos

theorem p_deg (K : ℕ) (hK : 1 ≤ K) :
    (p1P K).natDegree ≤ 2 * K - 1 ∧ (p2P K).natDegree ≤ 2 * K - 1 := by
  obtain ⟨K0, rfl⟩ : ∃ K0, K = K0 + 1 := ⟨K - 1, by omega⟩
  have hq := qO_deg K0
  constructor
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ (by simp)))
      omega
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
  · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ (by simp)))
    have hX := natDegree_X_le (R := ℝ)
    exact natDegree_mul_le.trans (by omega)

/-! ### The zeros of `(s + 1) M₁(s)` -/

/-- `(s + 1) M₁(s) = 0` at every admissible `s ≠ m` (the roots `-m, -m + 2, …, m - 2` of `L`). -/
theorem L_zero_odd (K : ℕ) (s : ℝ) (hs : Adm (2 * K + 1) s) (hne : s ≠ ((2 * K + 1 : ℕ) : ℝ)) :
    (s + 1) * Contr.piC K (s + 1) = 0 := by
  obtain ⟨i, hi, rfl⟩ := hs
  rcases (by omega : i = K ∨ K + 1 ≤ i ∨ i + 1 ≤ K) with h | h | h
  · subst h
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = K + 1 + j := ⟨i - K - 1, by omega⟩
    have hj : j < K := by
      by_contra hjK
      have : j = K := by omega
      subst this
      apply hne
      push_cast
      ring
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_range.2 hj) ?_)
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, K = i + 1 + j := ⟨K - i - 1, by omega⟩
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_range.2 (by omega : j < i + 1 + j)) ?_)
    push_cast
    ring

/-! ### ROW-ODD -/

/-- **Odd row.** For `m = 2K + 1`, `K ≥ 3`, a chain of `m - 2` valid tagged queries from
`startE m 1 (1 / (m + 1))` decides `AC(m)`. -/
theorem rowOdd (K : ℕ) (hK : 3 ≤ K) :
    ∃ sts : List (TStep (Fin 3)), sts.length = (2 * K + 1) - 2 ∧ (∀ st ∈ sts, st.Valid) ∧
      ChainOK (2 * K + 1) cp3 cq3 [startE (2 * K + 1) 1 (alO K)] sts ∧
        EndOK (2 * K + 1) (accAC (2 * K + 1))
          (finalS (2 * K + 1) cp3 cq3 [startE (2 * K + 1) 1 (alO K)] sts) := by
  obtain ⟨hd1, hd2⟩ := p_deg K (by omega)
  obtain ⟨ht1, ht2⟩ := p_top K
  have hmc : ((2 * K + 1 : ℕ) : ℝ) = mo K := by simp only [mo]; push_cast; ring
  have hm0 : 0 < mo K := by simp only [mo]; positivity
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ[X], p = C (1 + mo K ^ 2) - ((p1P K) ^ 2 + (p2P K) ^ 2) := ⟨_, rfl⟩
  have hpnn : ∀ x ∈ Set.Icc (-mo K) (mo K), 0 ≤ p.eval x := by
    intro x hx
    have hc := p_contr K hK x hx.1 hx.2
    simp only [hpdef, eval_sub, eval_C, eval_add, eval_pow]
    linarith
  have hpdeg : p.natDegree ≤ (2 * K - 1) + (2 * K - 1) := by
    rw [hpdef]
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_)
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_pow_le.trans (by omega)
    · exact natDegree_pow_le.trans (by omega)
  have hab : -mo K < mo K := by linarith
  have hrep := rep_mono hab (UnivariateSOS.rep_of_nonneg hab p.natDegree p rfl hpnn) _ hpdeg
  obtain ⟨Sq, Tq, hS, hT, hSd, hTd, hpS⟩ := hrep.1 ⟨2 * K - 1, rfl⟩
  obtain ⟨-, r, A, hA, hAd⟩ := sumSq_vec hS
  obtain ⟨-, q, B, hB, hBd⟩ := sumSq_vec hT
  have hα0 : 0 ≤ alO K := by rw [alO]; positivity
  have hc0 : 0 ≤ cO K := by rw [cO]; positivity
  obtain ⟨y0, e0⟩ : ∃ y : ℝ, y * y = alO K := ⟨Real.sqrt (alO K), Real.mul_self_sqrt hα0⟩
  obtain ⟨y1, e1⟩ : ∃ y : ℝ, y * y = cO K := ⟨Real.sqrt (cO K), Real.mul_self_sqrt hc0⟩
  have hyy : y0 ^ 2 + (mo K * y1) ^ 2 = 1 := by
    have e : y0 ^ 2 + (mo K * y1) ^ 2 = alO K + mo K ^ 2 * cO K := by rw [← e0, ← e1]; ring
    rw [e, alO, cO]
    field_simp
    ring
  let f : Fin (r + 1 + 1 + 1 + 1) → ℝ[X] :=
    Fin.cons (C y0 * p1P K) (Fin.cons (C (mo K * y1) * p1P K)
      (Fin.cons (C y0 * p2P K) (Fin.cons (C (mo K * y1) * p2P K) A)))
  have hyC : C y0 ^ 2 + C (mo K * y1) ^ 2 = (1 : ℝ[X]) := by
    rw [← C_pow, ← C_pow, ← C_add, hyy, C_1]
  -- the identity of law VLS
  have hid : formP ((2 * K + 1 : ℕ) : ℝ) f B = C (1 + mo K ^ 2) := by
    rw [hmc]
    simp only [formP, f, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← hA, ← hB]
    simp only [hpdef, map_add, map_one, map_pow, map_neg] at hpS ⊢
    linear_combination (p1P K ^ 2 + p2P K ^ 2) * hyC - hpS
  have hfdeg : ∀ i, (f i).natDegree ≤ 2 * K - 1 := by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_
      (fun i => Fin.cases ?_ (fun j => ?_) i) i) i) i
    · exact (natDegree_C_mul_le _ _).trans hd1
    · exact (natDegree_C_mul_le _ _).trans hd1
    · exact (natDegree_C_mul_le _ _).trans hd2
    · exact (natDegree_C_mul_le _ _).trans hd2
    · simp only [f, Fin.cons_succ]
      have := hAd j
      omega
  have hBc : ∀ j k', 2 * K - 1 ≤ k' → (B j).coeff k' = 0 := by
    intro j k' hk'
    refine coeff_eq_zero_of_natDegree_lt ?_
    have := hBd j
    rcases hTd with h0 | h0
    · rw [h0] at this
      simp at this
      omega
    · omega
  -- the start
  let Φ₀ : ℝ → Fin (r + 1 + 1 + 1 + 1) → ℝ := fun s =>
    Fin.cons y0 (Fin.cons (y1 * s) (Fin.cons (y0 * s) (Fin.cons (y1 * s ^ 2) 0)))
  let Φ₁ : ℝ → Fin q → ℝ := fun _ => 0
  have hcc : cO K = (1 - alO K) / mo K ^ 2 := by
    rw [cO, alO]
    field_simp
    ring
  have hagree : AgreeOn (2 * K + 1) [startE (2 * K + 1) 1 (alO K)]
      (stateL (Θ := Fin 3) Φ₀ Φ₁) := by
    intro j θ θ' s s' _ _
    rcases j with _ | _ | j
    · simp only [List.getD_cons_zero, stateL, gramF, startE, dot, Φ₀, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
      rw [hmc]
      linear_combination -(1 + s * s') * e0 - (s * s' + s ^ 2 * s' ^ 2) * e1 -
        s * s' * (1 + s * s') * hcc
    · simp [stateL, gramF, dot, Φ₁, tzero]
    · simp [stateL, tzero]
  have hAm : ∀ j, (A j).eval (mo K) = 0 := by
    have e := congrArg (eval (mo K)) hpS
    simp only [hpdef, eval_sub, eval_C, eval_add, eval_pow, ht1, ht2, eval_mul, eval_X,
      sub_self, mul_zero, zero_mul, add_zero] at e
    rw [hA, eval_finsetSum] at e
    have e' : ∑ j, (A j).eval (mo K) ^ 2 = 0 := by
      simp only [eval_pow] at e
      linarith
    intro j
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 e' j (mem_univ j))
  have hn0 : Φ₀ ((2 * K + 1 : ℕ) : ℝ) = evalV f ((2 * K + 1 : ℕ) : ℝ) := by
    rw [hmc]
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_
      (fun i => Fin.cases ?_ (fun j => ?_) i) i) i) i
    · simp only [Φ₀, evalV, f, Fin.cons_zero, eval_mul, eval_C, ht1]
      ring
    · simp only [Φ₀, evalV, f, Fin.cons_zero, Fin.cons_succ, eval_mul, eval_C, ht1]
      ring
    · simp only [Φ₀, evalV, f, Fin.cons_zero, Fin.cons_succ, eval_mul, eval_C, ht2]
    · simp only [Φ₀, evalV, f, Fin.cons_zero, Fin.cons_succ, eval_mul, eval_C, ht2]
      ring
    · simp only [Φ₀, evalV, f, Fin.cons_succ, Pi.zero_apply]
      exact (hAm j).symm
  obtain ⟨sts, hl, hV, hC, hE⟩ := vls (2 * K + 1) (by omega) cp3 cq3 (2 * K - 1) f B
    (1 + mo K ^ 2) hid hfdeg hBc Φ₀ Φ₁ [startE (2 * K + 1) 1 (alO K)] hagree hn0
  have hpair : ∀ s, Adm (2 * K + 1) s → s ≠ ((2 * K + 1 : ℕ) : ℝ) →
      pair ((2 * K + 1 : ℕ) : ℝ) f B Φ₀ Φ₁ s = 0 := by
    intro s hs hne
    have hL := L_zero_odd K s hs hne
    have hd := p_dot K s
    have hl' : alO K + mo K * cO K * s = (s + 1) / (mo K + 1) := by
      rw [alO, cO]
      field_simp
      ring
    rw [hmc]
    simp only [pair, dot, evalV, f, Φ₀, Φ₁, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Pi.zero_apply, mul_zero, sum_const_zero, add_zero, eval_mul, eval_C]
    linear_combination (y0 * y0 + mo K * (y1 * y1) * s) * hd +
      kO K * Contr.piC K (s + 1) * e0 + kO K * Contr.piC K (s + 1) * mo K * s * e1 +
      kO K * Contr.piC K (s + 1) * hl' + kO K / (mo K + 1) * hL
  refine ⟨sts, by omega, hV, hC, ?_⟩
  intro j θ θ' s s' hs hs' hne
  rcases j with _ | j
  · simp only [Nat.mul_zero, Nat.sub_zero] at hs hs'
    simp only [accAC] at hne
    by_cases hsm : s = ((2 * K + 1 : ℕ) : ℝ)
    · have hs'm : s' ≠ ((2 * K + 1 : ℕ) : ℝ) := fun h => hne ⟨fun _ => h, fun _ => hsm⟩
      rw [hsm, (hE θ θ' s' hs').1]
      exact hpair s' hs' hs'm
    · have hs'm : s' = ((2 * K + 1 : ℕ) : ℝ) := by
        by_contra h
        exact hne ⟨fun h' => absurd h' hsm, fun h' => absurd h' h⟩
      rw [hs'm, (hE θ θ' s hs).2]
      exact hpair s hs hsm
  · exfalso
    have h1 := adm_lt (2 * K + 1) (j + 1) (by omega) (by omega) hs
    have h2 := adm_lt (2 * K + 1) (j + 1) (by omega) (by omega) hs'
    exact hne ⟨fun h => absurd h (by simp only [accAC]; exact h1.ne),
      fun h => absurd h (by simp only [accAC]; exact h2.ne)⟩

/-- **`AC(m)` for every odd `m = 2K + 1 ≥ 7`.** -/
theorem baseACAll_odd (K : ℕ) (hK : 3 ≤ K) : BaseACAll (2 * K + 1) 1 := by
  obtain ⟨sts, hl, hV, hC, hE⟩ := rowOdd K hK
  have hα0 : 0 ≤ alO K := by rw [alO, mo]; positivity
  have hα1 : alO K ≤ 1 := by
    have hm0 : (0 : ℝ) ≤ mo K := by rw [mo]; positivity
    rw [alO, div_le_one (by linarith)]
    linarith
  exact baseACAll_of_tagCert (2 * K + 1) 1 (alO K) zero_le_one hα0 hα1 sts hl hV hC hE

/-- **`AC(m)` for odd `m`.** -/
theorem acOdd : ∀ m, 7 ≤ m → Odd m → BaseACAll m 1 := by
  intro m hm ho
  obtain ⟨K, rfl⟩ := ho
  exact baseACAll_odd K (by omega)

/-- **`ESD0_1`**: `∀ m ≥ 3, BaseESDAll 0 m 1` (`AC` at even `m` by `RowExact`, at odd `m` here). -/
theorem esd0_one : ∀ m, 3 ≤ m → BaseESDAll 0 m 1 := esd0_one_of_odd acOdd

/-- Satisfiability witness of the side condition of `rowOdd` and `baseACAll_odd` (a regression
guard on one fixed instance, not evidence): `K = 3`, `m = 7`. -/
theorem rowOdd_witness : BaseACAll 7 1 := baseACAll_odd 3 le_rfl

end RowOdd

end ExactGapFamilyTwo
