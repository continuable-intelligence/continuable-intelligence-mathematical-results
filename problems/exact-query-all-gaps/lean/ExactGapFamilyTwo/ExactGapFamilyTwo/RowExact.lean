import ExactGapFamilyTwo.RowVLS
import ExactGapFamilyTwo.RowPoly
import ExactGapFamilyTwo.CertTagAC
import ExactGapFamilyTwo.UnivariateSOS.Lukacs

/-!
# The exact row for even `m`: `AC(m)` at `a = 1`, `α = 0`

For `m = 2k + 2`, `k ≥ 2`, the closed row `(ρ₁, ρ₂)` of `Contr.lean` (polynomial of degree
`m - 2` by `RowPoly.lean`, contracting by `Contr.rho_contr`) is completed by Lukács' theorem on
`[-m, m]` (`UnivariateSOS.rep_of_nonneg`): `(1 + m²) - m² (ρ₁² + ρ₂²) = Σ Aᵢ² + (m² - X²) Σ Bⱼ²`.
The vector `F = ((m ρ₁, m ρ₂, A), B)` satisfies the hypotheses of law VLS (`RowChain.vls`) with
`t = m - 2`; from the start `startE m 1 0` (features `(s / m, s² / m)`) the last level-0 kernel
is `K(m, s) = s ρ₁(s) + s² ρ₂(s) = κ s M(s)`, which vanishes at every admissible `s ≠ m`.

Main results: `rowExact`, `baseACAll_even` (`BaseACAll (2k + 2) 1`),
`esd0_one_of_odd` (`ESD0_1` from the odd `m ≥ 7` alone), `rowExact_witness`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

namespace RowExact

open Polynomial Finset RowChain

/-! ### Sums of squares as vectors with degrees -/

theorem lc_pos_add {p q : ℝ[X]} (hp : p = 0 ∨ 0 < p.leadingCoeff)
    (hq : q = 0 ∨ 0 < q.leadingCoeff) :
    (p + q = 0 ∨ 0 < (p + q).leadingCoeff) ∧
      (p + q).natDegree = max p.natDegree q.natDegree := by
  rcases hp with rfl | hp
  · simpa using hq
  rcases hq with rfl | hq
  · simp [hp]
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  rcases lt_trichotomy p.natDegree q.natDegree with h | h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt h,
      leadingCoeff_add_of_degree_lt (degree_lt_degree h)]
    exact ⟨Or.inr hq, (max_eq_right h.le).symm⟩
  · have hd : p.degree = q.degree := by
      rw [degree_eq_natDegree hp0, degree_eq_natDegree hq0, h]
    have hne : p.leadingCoeff + q.leadingCoeff ≠ 0 := by linarith
    have hlc := leadingCoeff_add_of_degree_eq hd hne
    refine ⟨Or.inr (by rw [hlc]; linarith), ?_⟩
    have hle : (p + q).natDegree ≤ p.natDegree := by
      refine natDegree_add_le_of_degree_le le_rfl ?_
      rw [h]
    have hge : p.natDegree ≤ (p + q).natDegree := by
      refine le_natDegree_of_ne_zero ?_
      rw [coeff_add]
      have e : q.coeff p.natDegree = q.leadingCoeff := by rw [h]; rfl
      rw [e]
      exact hne
    rw [← h, max_self]
    exact le_antisymm hle hge
  · rw [natDegree_add_eq_left_of_natDegree_lt h,
      leadingCoeff_add_of_degree_lt' (degree_lt_degree h)]
    exact ⟨Or.inr hp, (max_eq_left h.le).symm⟩

theorem sq_lc (a : ℝ[X]) :
    (a * a = 0 ∨ 0 < (a * a).leadingCoeff) ∧ (a * a).natDegree = 2 * a.natDegree := by
  by_cases ha : a = 0
  · subst ha
    simp
  refine ⟨Or.inr ?_, ?_⟩
  · rw [leadingCoeff_mul]
    exact mul_self_pos.2 (leadingCoeff_ne_zero.2 ha)
  · rw [natDegree_mul ha ha]
    ring

/-- A sum of squares of polynomials as a finite vector of squares, each of half the degree. -/
theorem sumSq_vec {s : ℝ[X]} (hs : IsSumSq s) :
    (s = 0 ∨ 0 < s.leadingCoeff) ∧ ∃ (r : ℕ) (a : Fin r → ℝ[X]),
      s = ∑ i, a i ^ 2 ∧ ∀ i, 2 * (a i).natDegree ≤ s.natDegree := by
  induction hs with
  | zero => exact ⟨Or.inl rfl, 0, Fin.elim0, by simp, fun i => i.elim0⟩
  | sq_add a _ ih =>
    obtain ⟨hpos, r, v, hv, hdeg⟩ := ih
    obtain ⟨ha, hda⟩ := sq_lc a
    obtain ⟨hp', hd'⟩ := lc_pos_add ha hpos
    refine ⟨hp', r + 1, Fin.cons a v, ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_succ, hv]
      simp [sq]
    · rw [hd']
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        rw [← hda]
        exact le_max_left _ _
      · simp only [Fin.cons_succ]
        exact (hdeg j).trans (le_max_right _ _)

theorem rep_mono {a b : ℝ} (hab : a < b) {p : ℝ[X]} {d : ℕ} (h : UnivariateSOS.Rep a b d p) :
    ∀ D, d ≤ D → UnivariateSOS.Rep a b D p := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => exact h
  | succ D _ ih => exact UnivariateSOS.Rep.lift hab ih

/-! ### The zeros of `L` -/

theorem cast_m (k : ℕ) : ((2 * k + 2 : ℕ) : ℝ) = Contr.mm k := by
  simp [Contr.mm]

/-- `s M(s) = 0` at every admissible `s ≠ m` (the roots `-m, -m + 2, …, m - 2` of `L`). -/
theorem L_zero (k : ℕ) (s : ℝ) (hs : Adm (2 * k + 2) s) (hne : s ≠ Contr.mm k) :
    s * Contr.mC k s = 0 := by
  obtain ⟨i, hi, rfl⟩ := hs
  rw [cast_m] at hne ⊢
  simp only [Contr.mC, Contr.piC, Contr.mm] at hne ⊢
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    simp
  rcases (by omega : i = k + 1 ∨ k + 2 ≤ i ∨ i ≤ k) with h1 | h1 | h1
  · subst h1
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + k + 2 := ⟨i - k - 2, by omega⟩
    have hj : j < k := by
      by_contra hjk
      have : j = k := by omega
      subst this
      apply hne
      push_cast
      ring
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (prod_eq_zero (mem_range.2 hj) ?_))
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
    have hj : j < i + j := by omega
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (prod_eq_zero (mem_range.2 hj) ?_))
    push_cast
    ring

theorem adm_lt (m j : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) {s : ℝ} (hs : Adm (m - 2 * j) s) :
    s < m := by
  obtain ⟨i, hi, rfl⟩ := hs
  have h1 : ((m - 2 * j : ℕ) : ℝ) < m := by exact_mod_cast (by omega : m - 2 * j < m)
  have h2 : (i : ℝ) ≤ ((m - 2 * j : ℕ) : ℝ) := by exact_mod_cast hi
  linarith

/-! ### ROW-EXACT -/

/-- **Exact row (even `m`).** For `m = 2k + 2`, `k ≥ 2`, a chain of `m - 2` valid tagged
queries from `startE m 1 0` decides `AC(m)`. -/
theorem rowExact (k : ℕ) (hk : 2 ≤ k) :
    ∃ sts : List (TStep (Fin 3)), sts.length = (2 * k + 2) - 2 ∧ (∀ st ∈ sts, st.Valid) ∧
      ChainOK (2 * k + 2) cp3 cq3 [startE (2 * k + 2) 1 0] sts ∧
        EndOK (2 * k + 2) (accAC (2 * k + 2))
          (finalS (2 * k + 2) cp3 cq3 [startE (2 * k + 2) 1 0] sts) := by
  obtain ⟨hr2, hd2, hr1, hd1⟩ := Contr.poly k (by omega)
  set m : ℝ := Contr.mm k with hmdef
  have hm0 : 0 < m := Contr.mm_pos k
  set R1 := Contr.rho1P k
  set R2 := Contr.rho2P k
  set p : ℝ[X] := C (1 + m ^ 2) - C (m ^ 2) * (R1 ^ 2 + R2 ^ 2) with hpdef
  have hpnn : ∀ x ∈ Set.Icc (-m) m, 0 ≤ p.eval x := by
    intro x hx
    have hc := Contr.rho_contr k hk x hx.1 hx.2
    simp only [hpdef, eval_sub, eval_C, eval_mul, eval_add, eval_pow, ← hr1, ← hr2]
    linarith
  have hpdeg : p.natDegree ≤ 4 * k := by
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · exact natDegree_pow_le.trans (by omega)
    · exact natDegree_pow_le.trans (by omega)
  have hab : -m < m := by linarith
  have hrep := rep_mono hab (UnivariateSOS.rep_of_nonneg hab p.natDegree p rfl hpnn) (4 * k) hpdeg
  obtain ⟨Sq, Tq, hS, hT, hSd, hTd, hpS⟩ := hrep.1 ⟨2 * k, by ring⟩
  obtain ⟨-, r, A, hA, hAd⟩ := sumSq_vec hS
  obtain ⟨-, q, B, hB, hBd⟩ := sumSq_vec hT
  let f : Fin (r + 1 + 1) → ℝ[X] := Fin.cons (C m * R1) (Fin.cons (C m * R2) A)
  have hmc : ((2 * k + 2 : ℕ) : ℝ) = m := cast_m k
  -- the identity of law VLS
  have hid : formP ((2 * k + 2 : ℕ) : ℝ) f B = C (1 + m ^ 2) := by
    rw [hmc]
    simp only [formP, f, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← hA, ← hB]
    simp only [map_add, map_one, map_pow, map_neg] at hpS ⊢
    simp only [hpdef, map_add, map_one, map_pow] at hpS
    linear_combination -hpS
  have hfdeg : ∀ i, (f i).natDegree ≤ 2 * k := by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · exact (natDegree_C_mul_le _ _).trans hd1
    · exact (natDegree_C_mul_le _ _).trans hd2.le
    · simp only [f, Fin.cons_succ]
      have := hAd j
      omega
  have hBc : ∀ j k', 2 * k ≤ k' → (B j).coeff k' = 0 := by
    intro j k' hk'
    refine coeff_eq_zero_of_natDegree_lt ?_
    have := hBd j
    rcases hTd with h0 | h0
    · rw [h0] at this
      simp at this
      omega
    · omega
  -- the start
  let Φ₀ : ℝ → Fin (r + 1 + 1) → ℝ := fun s => Fin.cons (s / m) (Fin.cons (s ^ 2 / m) 0)
  let Φ₁ : ℝ → Fin q → ℝ := fun _ => 0
  have hagree : AgreeOn (2 * k + 2) [startE (2 * k + 2) 1 0] (stateL (Θ := Fin 3) Φ₀ Φ₁) := by
    intro j θ θ' s s' _ _
    rcases j with _ | _ | j
    · simp only [List.getD_cons_zero, stateL, gramF, startE, dot, Φ₀, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
      rw [hmc]
      field_simp
      ring
    · simp [stateL, gramF, dot, Φ₁, tzero]
    · simp [stateL, tzero]
  have hAm : ∀ j, (A j).eval m = 0 := by
    have e := congrArg (eval m) hpS
    have hr1m : R1.eval m = 1 / m := by rw [← hr1]; exact Contr.rho1_top k
    have hr2m : R2.eval m = 1 := by rw [← hr2]; exact Contr.rho2_top k
    simp only [hpdef, eval_sub, eval_C, eval_mul, eval_add, eval_pow, hr1m, hr2m, eval_X,
      sub_self, mul_zero, zero_mul, add_zero] at e
    rw [hA, eval_finsetSum] at e
    have e' : ∑ j, (A j).eval m ^ 2 = 0 := by
      simp only [eval_pow] at e
      field_simp at e
      linarith
    intro j
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 e' j (mem_univ j))
  have hn0 : Φ₀ ((2 * k + 2 : ℕ) : ℝ) = evalV f ((2 * k + 2 : ℕ) : ℝ) := by
    rw [hmc]
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · simp only [Φ₀, evalV, f, Fin.cons_zero, eval_mul, eval_C]
      rw [← hr1, Contr.rho1_top, ← hmdef]
      field_simp
    · simp only [Φ₀, evalV, f, Fin.cons_zero, Fin.cons_succ, eval_mul, eval_C]
      rw [← hr2, Contr.rho2_top]
      field_simp
    · simp only [Φ₀, evalV, f, Fin.cons_succ, Pi.zero_apply]
      exact (hAm j).symm
  obtain ⟨sts, hl, hV, hC, hE⟩ := vls (2 * k + 2) (by omega) cp3 cq3 (2 * k) f B (1 + m ^ 2)
    hid hfdeg hBc Φ₀ Φ₁ [startE (2 * k + 2) 1 0] hagree hn0
  have hpair : ∀ s, Adm (2 * k + 2) s → s ≠ ((2 * k + 2 : ℕ) : ℝ) →
      pair ((2 * k + 2 : ℕ) : ℝ) f B Φ₀ Φ₁ s = 0 := by
    intro s hs hne
    rw [hmc] at hne ⊢
    have hL := L_zero k s hs hne
    have hdot := Contr.rho_dot k s
    simp only [pair, dot, evalV, f, Φ₀, Φ₁, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Pi.zero_apply, mul_zero, sum_const_zero, add_zero, eval_mul, eval_C, ← hr1, ← hr2]
    rw [hL, mul_zero] at hdot
    field_simp
    linear_combination hdot
  refine ⟨sts, by omega, hV, hC, ?_⟩
  intro j θ θ' s s' hs hs' hne
  rcases j with _ | j
  · simp only [Nat.mul_zero, Nat.sub_zero] at hs hs'
    simp only [accAC] at hne
    by_cases hsm : s = ((2 * k + 2 : ℕ) : ℝ)
    · have hs'm : s' ≠ ((2 * k + 2 : ℕ) : ℝ) := fun h => hne ⟨fun _ => h, fun _ => hsm⟩
      rw [hsm, (hE θ θ' s' hs').1]
      exact hpair s' hs' hs'm
    · have hs'm : s' = ((2 * k + 2 : ℕ) : ℝ) := by
        by_contra h
        exact hne ⟨fun h' => absurd h' hsm, fun h' => absurd h' h⟩
      rw [hs'm, (hE θ θ' s hs).2]
      exact hpair s hs hsm
  · exfalso
    have h1 := adm_lt (2 * k + 2) (j + 1) (by omega) (by omega) hs
    have h2 := adm_lt (2 * k + 2) (j + 1) (by omega) (by omega) hs'
    exact hne ⟨fun h => absurd h (by simp only [accAC]; exact h1.ne),
      fun h => absurd h (by simp only [accAC]; exact h2.ne)⟩

/-- **`AC(m)` for every even `m ≥ 6`.** -/
theorem baseACAll_even (k : ℕ) (hk : 2 ≤ k) : BaseACAll (2 * k + 2) 1 := by
  obtain ⟨sts, hl, hV, hC, hE⟩ := rowExact k hk
  exact baseACAll_of_tagCert (2 * k + 2) 1 0 zero_le_one le_rfl zero_le_one sts hl hV hC hE

/-- **`ESD0_1` from the odd `m ≥ 7` alone.** -/
theorem esd0_one_of_odd (h : ∀ m, 7 ≤ m → Odd m → BaseACAll m 1) :
    ∀ m, 3 ≤ m → BaseESDAll 0 m 1 :=
  esd0_one_of_ACsix fun m hm => by
    rcases Nat.even_or_odd m with ⟨c, hc⟩ | ho
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 2 := ⟨c - 1, by omega⟩
      exact baseACAll_even k (by omega)
    · exact h m (by rcases ho with ⟨c, hc⟩; omega) ho

/-- Satisfiability witness of the side condition of `rowExact` and `baseACAll_even` (a regression
guard on one fixed instance, not evidence): `k = 2`, `m = 6`. -/
theorem rowExact_witness : BaseACAll 6 1 := baseACAll_even 2 le_rfl

end RowExact

end ExactGapFamilyTwo
