import Mathlib

set_option autoImplicit false

/-!
# Lemma 9 of the note: real roots from sign changes and the tangent bound

For a real polynomial all of whose roots are real, `log |P|` lies below its tangent on every
root-free interval: `|P(t)| ≤ |P(t₀)| exp((t - t₀) P'(t₀)/P(t₀))` whenever no root of `P` lies
strictly between `t` and `t₀` (Lemma 9(b)). Real-rootedness with root brackets comes from sign
changes at the bracket ends (Lemma 9(a)). Products of powers of such polynomials (`prodPow`) inherit
both, the logarithmic derivative adding up with the exponents.
-/

open Polynomial Real

namespace OddCoeffLehmer

/-- One linear factor: `|t - r| ≤ |t₀ - r| exp((t - t₀)/(t₀ - r))` when `t` and `t₀` lie on the same
side of `r` (from `x + 1 ≤ exp x`). -/
theorem abs_sub_le_tangent (t t0 r : ℝ) (h : 0 ≤ (t - r) * (t0 - r)) (hr : t0 - r ≠ 0) :
    |t - r| ≤ |t0 - r| * exp ((t - t0) * (1 / (t0 - r))) := by
  have hq : 0 ≤ (t - r) / (t0 - r) := by
    have : (t - r) / (t0 - r) = (t - r) * (t0 - r) / (t0 - r) ^ 2 := by
      field_simp
    rw [this]
    positivity
  have heq : t - r = (t0 - r) * ((t - r) / (t0 - r)) := by field_simp
  have hexp : (t - r) / (t0 - r) ≤ exp ((t - t0) * (1 / (t0 - r))) := by
    have h1 := add_one_le_exp ((t - t0) * (1 / (t0 - r)))
    have h2 : (t - t0) * (1 / (t0 - r)) + 1 = (t - r) / (t0 - r) := by field_simp; ring
    linarith
  rw [heq, abs_mul, abs_of_nonneg hq]
  exact mul_le_mul_of_nonneg_left hexp (abs_nonneg _)

/-- The tangent bound for a product of linear factors over a multiset of real roots. -/
theorem abs_prod_le_tangent (t t0 : ℝ) (s : Multiset ℝ)
    (h : ∀ r ∈ s, 0 ≤ (t - r) * (t0 - r) ∧ t0 - r ≠ 0) :
    |(s.map fun r => t - r).prod| ≤
      |(s.map fun r => t0 - r).prod| * exp ((t - t0) * (s.map fun r => 1 / (t0 - r)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have h1 := abs_sub_le_tangent t t0 a ha.1 ha.2
    have h2 := ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, abs_mul, mul_add, exp_add]
    calc |t - a| * |(s.map fun r => t - r).prod|
        ≤ (|t0 - a| * exp ((t - t0) * (1 / (t0 - a)))) *
          (|(s.map fun r => t0 - r).prod| *
            exp ((t - t0) * (s.map fun r => 1 / (t0 - r)).sum)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- The logarithmic derivative of `∏ (X - r)`. -/
theorem eval_derivative_prod_X_sub_C (s : Multiset ℝ) (x : ℝ) (h : ∀ r ∈ s, x - r ≠ 0) :
    (derivative (s.map fun r => X - C r).prod).eval x =
      (s.map fun r => x - r).prod * (s.map fun r => 1 / (x - r)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have ih' := ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, ih', eval_multiset_prod, Multiset.map_map, Function.comp_def]
    field_simp

/-- Lemma 9(b): the tangent bound for a real polynomial with all roots real. -/
theorem abs_eval_le_tangent (P : ℝ[X]) (hP : P.roots.card = P.natDegree) (t t0 : ℝ)
    (h : ∀ r ∈ P.roots, 0 ≤ (t - r) * (t0 - r) ∧ t0 - r ≠ 0) :
    |P.eval t| ≤ |P.eval t0| * exp ((t - t0) * (P.derivative.eval t0 / P.eval t0)) := by
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hP
  set s := P.roots
  have hev : ∀ x, P.eval x = P.leadingCoeff * (s.map fun r => x - r).prod := by
    intro x
    conv_lhs => rw [← hfac]
    simp [eval_multiset_prod, Multiset.map_map]
  have hder : P.derivative.eval t0 = P.leadingCoeff *
      ((s.map fun r => t0 - r).prod * (s.map fun r => 1 / (t0 - r)).sum) := by
    conv_lhs => rw [← hfac]
    rw [derivative_C_mul, eval_mul, eval_C,
      eval_derivative_prod_X_sub_C s t0 fun r hr => (h r hr).2]
  by_cases hlc : P.leadingCoeff = 0
  · rw [hev t, hev t0, hlc]
    simp
  have hprod : (s.map fun r => t0 - r).prod ≠ 0 := Multiset.prod_ne_zero fun hz => by
    obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp hz
    exact (h r hr).2 hr0
  have hk : P.derivative.eval t0 / P.eval t0 = (s.map fun r => 1 / (t0 - r)).sum := by
    rw [hder, hev t0]
    field_simp
  rw [hk, hev t, hev t0, abs_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_prod_le_tangent t t0 s h) (abs_nonneg _)

/-- Lemma 9(a): `m` disjoint ordered brackets with a sign change at their ends locate all roots of a
real polynomial of degree `m`; the roots are simple and real. -/
theorem roots_eq_of_brackets (P : ℝ[X]) (m : ℕ) (hdeg : P.natDegree = m) (lo hi : Fin m → ℝ)
    (hlh : ∀ k, lo k < hi k) (hord : ∀ i j, i < j → hi i ≤ lo j)
    (hsign : ∀ k, P.eval (lo k) * P.eval (hi k) < 0) :
    ∃ r : Fin m → ℝ, (∀ k, lo k < r k ∧ r k < hi k ∧ P.eval (r k) = 0) ∧
      P.roots = Finset.univ.val.map r := by
  have hroot : ∀ k, ∃ x, lo k < x ∧ x < hi k ∧ P.eval x = 0 := by
    intro k
    have hc : ContinuousOn (fun x => P.eval x) (Set.Icc (lo k) (hi k)) :=
      P.continuous.continuousOn
    rcases mul_neg_iff.mp (hsign k) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Ioo' (hlh k).le hc ⟨h2, h1⟩
      exact ⟨x, hx1, hx2, hx⟩
    · obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Ioo (hlh k).le hc ⟨h1, h2⟩
      exact ⟨x, hx1, hx2, hx⟩
  choose r hr using hroot
  have hmono : StrictMono r := fun i j hij =>
    ((hr i).2.1.trans_le (hord i j hij)).trans (hr j).1
  set s := Finset.univ.val.map r with hs
  have hnd : s.Nodup := Multiset.Nodup.map hmono.injective Finset.univ.nodup
  have hle : s ≤ P.roots := by
    refine (Multiset.le_iff_subset hnd).mpr fun x hx => ?_
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hx
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp at hdeg
      have := k.isLt
      omega
    exact (mem_roots hP0).mpr (hr k).2.2
  have hcard : P.roots.card ≤ s.card := by
    rw [hs, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, ← hdeg]
    exact card_roots' P
  exact ⟨r, hr, (Multiset.eq_of_le_of_card_le hle hcard).symm⟩

/-- Products of powers of polynomials. -/
noncomputable def prodPow {R : Type*} [CommSemiring R] (fs : List (R[X] × ℕ)) : R[X] :=
  (fs.map fun f => f.1 ^ f.2).prod

theorem prodPow_cons {R : Type*} [CommSemiring R] (f : R[X] × ℕ) (fs : List (R[X] × ℕ)) :
    prodPow (f :: fs) = f.1 ^ f.2 * prodPow fs := by
  simp [prodPow]

theorem prodPow_nil {R : Type*} [CommSemiring R] : prodPow ([] : List (R[X] × ℕ)) = 1 := by
  simp [prodPow]

theorem map_prodPow {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (fs : List (R[X] × ℕ)) :
    (prodPow fs).map φ = prodPow (fs.map fun f => (f.1.map φ, f.2)) := by
  induction fs with
  | nil => simp [prodPow]
  | cons f fs ih => simp [prodPow_cons, Polynomial.map_mul, Polynomial.map_pow, ih]

theorem eval_prodPow {R : Type*} [CommSemiring R] (fs : List (R[X] × ℕ)) (x : R) :
    (prodPow fs).eval x = (fs.map fun f => f.1.eval x ^ f.2).prod := by
  induction fs with
  | nil => simp [prodPow]
  | cons f fs ih => simp [prodPow_cons, eval_mul, eval_pow, ih]

theorem prodPow_ne_zero {R : Type*} [CommRing R] [IsDomain R] (fs : List (R[X] × ℕ))
    (h : ∀ f ∈ fs, f.1 ≠ 0) : prodPow fs ≠ 0 := by
  induction fs with
  | nil => simp [prodPow]
  | cons f fs ih =>
    rw [prodPow_cons]
    exact mul_ne_zero (pow_ne_zero _ (h f (by simp)))
      (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem natDegree_prodPow {R : Type*} [CommRing R] [IsDomain R] (fs : List (R[X] × ℕ))
    (h : ∀ f ∈ fs, f.1 ≠ 0) :
    (prodPow fs).natDegree = (fs.map fun f => f.2 * f.1.natDegree).sum := by
  induction fs with
  | nil => simp [prodPow]
  | cons f fs ih =>
    have h' : ∀ g ∈ fs, g.1 ≠ 0 := fun g hg => h g (List.mem_cons_of_mem _ hg)
    rw [prodPow_cons, natDegree_mul (pow_ne_zero _ (h f (by simp))) (prodPow_ne_zero fs h'),
      natDegree_pow, ih h']
    simp

/-- The tangent bound for a product of powers of real-rooted polynomials. -/
theorem abs_eval_prodPow_le (fs : List (ℝ[X] × ℕ))
    (hfs : ∀ f ∈ fs, f.1.roots.card = f.1.natDegree) (t t0 : ℝ)
    (h : ∀ f ∈ fs, ∀ r ∈ f.1.roots, 0 ≤ (t - r) * (t0 - r) ∧ t0 - r ≠ 0) :
    |(prodPow fs).eval t| ≤ |(prodPow fs).eval t0| * exp ((t - t0) *
      (fs.map fun f => (f.2 : ℝ) * (f.1.derivative.eval t0 / f.1.eval t0)).sum) := by
  induction fs with
  | nil => simp [prodPow]
  | cons f fs ih =>
    have hf := abs_eval_le_tangent f.1 (hfs f (by simp)) t t0 (h f (by simp))
    have hrest := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
      (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have hpow : |f.1.eval t| ^ f.2 ≤
        |f.1.eval t0| ^ f.2 * exp (f.2 * ((t - t0) * (f.1.derivative.eval t0 / f.1.eval t0))) := by
      rw [exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hf _
    simp only [prodPow_cons, eval_mul, eval_pow, abs_mul, abs_pow, List.map_cons, List.sum_cons,
      mul_add, exp_add]
    calc |f.1.eval t| ^ f.2 * |(prodPow fs).eval t|
        ≤ (|f.1.eval t0| ^ f.2 *
            exp (f.2 * ((t - t0) * (f.1.derivative.eval t0 / f.1.eval t0)))) *
          (|(prodPow fs).eval t0| * exp ((t - t0) *
            (fs.map fun f => (f.2 : ℝ) * (f.1.derivative.eval t0 / f.1.eval t0)).sum)) :=
          mul_le_mul hpow hrest (abs_nonneg _) (by positivity)
      _ = _ := by ring_nf

/-- One root-free gap `[L, U]` of a product of powers of real-rooted polynomials. -/
theorem gap_bound (fs : List (ℝ[X] × ℕ)) (hfs : ∀ f ∈ fs, f.1.roots.card = f.1.natDegree)
    (L U t0 δ B : ℝ) (hL : L < t0) (hU : t0 < U)
    (hside : ∀ f ∈ fs, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r)
    (hδ : ∀ t, L ≤ t → t ≤ U →
      (t - t0) * (fs.map fun f => (f.2 : ℝ) * (f.1.derivative.eval t0 / f.1.eval t0)).sum ≤ δ)
    (hB : |(prodPow fs).eval t0| * exp δ ≤ B) (t : ℝ) (ht1 : L ≤ t) (ht2 : t ≤ U) :
    |(prodPow fs).eval t| ≤ B := by
  have hs : ∀ f ∈ fs, ∀ r ∈ f.1.roots, 0 ≤ (t - r) * (t0 - r) ∧ t0 - r ≠ 0 := by
    intro f hf r hr
    rcases hside f hf r hr with h | h
    · exact ⟨mul_nonneg (by linarith) (by linarith), by linarith⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith), by linarith⟩
  calc |(prodPow fs).eval t| ≤ _ := abs_eval_prodPow_le fs hfs t t0 hs
    _ ≤ |(prodPow fs).eval t0| * exp δ :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hδ t ht1 ht2)) (abs_nonneg _)
    _ ≤ B := hB

/-- The value check of one gap, reduced to one inequality between natural numbers:
`exp 1 < 2.7182818286` and `exp (1/1000) ≤ 1000/999`. -/
theorem value_le_exp_neg (A δ : ℝ) (P q D K n : ℕ) (hq : 0 < q) (hA : (q : ℝ) ^ D * A = P)
    (hδ : δ ≤ n / 1000)
    (hnat : P * 27182818286 ^ K * 1000 ^ n ≤ q ^ D * (10 ^ 10) ^ K * 999 ^ n) :
    A * exp δ ≤ exp (-K) := by
  have hqD : (0 : ℝ) < (q : ℝ) ^ D := by positivity
  have hA' : A = P / (q : ℝ) ^ D := by rw [← hA]; field_simp
  have he1 : exp (1 / 1000) ≤ 1000 / 999 := by
    have h := add_one_le_exp (-(1 / 1000 : ℝ))
    have h2 : exp (1 / 1000) * exp (-(1 / 1000)) = 1 := by rw [← exp_add]; simp
    have hpos := exp_pos (1 / 1000 : ℝ)
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hexpδ : exp δ ≤ (1000 / 999) ^ n := by
    calc exp δ ≤ exp (n * (1 / 1000)) := exp_le_exp.mpr (by linarith)
      _ = exp (1 / 1000) ^ n := exp_nat_mul _ _
      _ ≤ (1000 / 999) ^ n := pow_le_pow_left₀ (exp_pos _).le he1 _
  have hexpK : exp K ≤ (27182818286 / 10 ^ 10) ^ K := by
    calc exp K = exp 1 ^ K := by rw [← exp_nat_mul, mul_one]
      _ ≤ (27182818286 / 10 ^ 10) ^ K :=
          pow_le_pow_left₀ (exp_pos _).le (by have := exp_one_lt_d9; norm_num at this ⊢; linarith) _
  have hnatR : (P : ℝ) * 27182818286 ^ K * 1000 ^ n ≤ (q : ℝ) ^ D * (10 ^ 10) ^ K * 999 ^ n := by
    exact_mod_cast hnat
  have hA0 : 0 ≤ A := by
    rw [hA']; positivity
  have key : A * exp δ * exp K ≤ 1 := by
    calc A * exp δ * exp K ≤ A * (1000 / 999) ^ n * (27182818286 / 10 ^ 10) ^ K := by
          gcongr
      _ = (P * 27182818286 ^ K * 1000 ^ n) / ((q : ℝ) ^ D * (10 ^ 10) ^ K * 999 ^ n) := by
          rw [hA', div_pow, div_pow]
          field_simp
      _ ≤ 1 := (div_le_one (by positivity)).mpr hnatR
  calc A * exp δ = A * exp δ * exp K * exp (-K) := by
        rw [mul_assoc (A * exp δ), ← exp_add]; simp
    _ ≤ 1 * exp (-K) := mul_le_mul_of_nonneg_right key (exp_pos _).le
    _ = exp (-K) := one_mul _

/-- Clearing denominators: `q^{Σ e_i deg P_i} |T(x)| = ∏ |q^{deg P_i} P_i(x)|^{e_i}`. -/
theorem pow_mul_abs_eval_prodPow (fs : List (ℝ[X] × ℕ)) (q x : ℝ) (hq : 0 ≤ q) :
    q ^ (fs.map fun f => f.2 * f.1.natDegree).sum * |(prodPow fs).eval x| =
      (fs.map fun f => |q ^ f.1.natDegree * f.1.eval x| ^ f.2).prod := by
  induction fs with
  | nil => simp [prodPow]
  | cons f fs ih =>
    rw [prodPow_cons, eval_mul, eval_pow, abs_mul, abs_pow, List.map_cons, List.sum_cons, pow_add,
      List.map_cons, List.prod_cons, ← ih, abs_mul, abs_of_nonneg (pow_nonneg hq _), mul_pow,
      ← pow_mul]
    ring

/-- A complex root of a product of powers of real-rooted real polynomials is a real root of one
of the factors. -/
theorem exists_root_of_eval_map_prodPow (fs : List (ℝ[X] × ℕ))
    (hfs : ∀ f ∈ fs, f.1.roots.card = f.1.natDegree) (hne : ∀ f ∈ fs, f.1 ≠ 0) (z : ℂ)
    (hz : ((prodPow fs).map Complex.ofRealHom).eval z = 0) :
    ∃ f ∈ fs, ∃ r ∈ f.1.roots, z = r := by
  rw [map_prodPow, eval_prodPow, List.map_map] at hz
  obtain ⟨f, hf, hf0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz)
  have hz' : (f.1.map Complex.ofRealHom).eval z = 0 := eq_zero_of_pow_eq_zero hf0
  have hmem : z ∈ (f.1.map Complex.ofRealHom).roots :=
    (mem_roots (Polynomial.map_ne_zero (hne f hf))).mpr hz'
  rw [← roots_map_of_injective_of_card_eq_natDegree Complex.ofRealHom.injective (hfs f hf)]
    at hmem
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hmem
  exact ⟨f, hf, r, hr, rfl⟩

end OddCoeffLehmer
