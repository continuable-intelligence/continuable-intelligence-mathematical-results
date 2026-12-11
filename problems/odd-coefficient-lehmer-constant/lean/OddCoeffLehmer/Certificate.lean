import OddCoeffLehmer.Instance
import OddCoeffLehmer.Tangent

set_option autoImplicit false

/-!
# Section 3 of the note: the auxiliary polynomial `T` and the bound `sup_{[0,1/4]} |T| ≤ exp(-2649)`

`T = t^1000 (1-4t)^193 (1-5t)^141 (1-6t)^12 (29t^2-11t+1)^51 (33t^2-12t+1)^8
(169t^3-94t^2+17t-1)^11 (941t^4-703t^3+193t^2-23t+1)^12`, of degree `1545`. The first seven
factors are the factor types of Garza, Ishak, Mossinghoff, Pinner and Wiles (2010, Sect. 3); the
quartic `941t^4 - 703t^3 + 193t^2 - 23t + 1` lies outside their family. All fifteen distinct roots
of `T` are real and lie in `[0, 1/4]` (sign changes at rational bracket ends, Lemma 9(a)). On each
of the fourteen gaps between consecutive roots, the tangent bound (Lemma 9(b)) at a rational point
`t0` and one exact natural-number inequality give `|T| ≤ exp(-2649)` (Proposition 10(c)). With
`logMahler_ge_of_sup` this yields Theorem 1 of the note (`main_explicit`, with
`c = 2649/6180 = 0.42864…`) and `Statement`.

The numbers (brackets, `t0`, the integers `q^{deg P_i} |P_i(t0)|`, the exponents `n` of
`exp(δ) ≤ (1000/999)^n`) were computed in exact rational arithmetic (see the remark on how the
numbers were found in the note), and this file is written by the generator script of the
certificate, listed in the README under "Computed outside Lean"; the kernel checks every one
of them.
-/

open Polynomial Real

namespace OddCoeffLehmer

/-- The factors of `T` over `ℝ`. -/
noncomputable def pT : ℝ[X] := X
/-- `1 - 4t`. -/
noncomputable def p4 : ℝ[X] := 1 - C 4 * X
/-- `1 - 5t`. -/
noncomputable def p5 : ℝ[X] := 1 - C 5 * X
/-- `1 - 6t`. -/
noncomputable def p6 : ℝ[X] := 1 - C 6 * X
/-- `29t^2 - 11t + 1`. -/
noncomputable def p29 : ℝ[X] := C 29 * X ^ 2 - C 11 * X + 1
/-- `33t^2 - 12t + 1`. -/
noncomputable def p33 : ℝ[X] := C 33 * X ^ 2 - C 12 * X + 1
/-- `169t^3 - 94t^2 + 17t - 1`. -/
noncomputable def p169 : ℝ[X] := C 169 * X ^ 3 - C 94 * X ^ 2 + C 17 * X - 1
/-- `941t^4 - 703t^3 + 193t^2 - 23t + 1`, the factor outside Garza's family. -/
noncomputable def pQ : ℝ[X] := C 941 * X ^ 4 - C 703 * X ^ 3 + C 193 * X ^ 2 - C 23 * X + 1

/-- The factors of `T` with their exponents. -/
noncomputable def factorsR : List (ℝ[X] × ℕ) :=
  [(pT, 1000), (p4, 193), (p5, 141), (p6, 12), (p29, 51), (p33, 8), (p169, 11), (pQ, 12)]

/-- The auxiliary polynomial `T ∈ ℤ[X]`. -/
noncomputable def certT : ℤ[X] :=
  prodPow [(X, 1000), (1 - C 4 * X, 193), (1 - C 5 * X, 141), (1 - C 6 * X, 12),
    (C 29 * X ^ 2 - C 11 * X + 1, 51), (C 33 * X ^ 2 - C 12 * X + 1, 8),
    (C 169 * X ^ 3 - C 94 * X ^ 2 + C 17 * X - 1, 11),
    (C 941 * X ^ 4 - C 703 * X ^ 3 + C 193 * X ^ 2 - C 23 * X + 1, 12)]

theorem map_certT : certT.map (Int.castRingHom ℝ) = prodPow factorsR := by
  rw [certT, map_prodPow]
  simp only [factorsR, pT, p4, p5, p6, p29, p33, p169, pQ, List.map_cons, List.map_nil,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_one, map_X, map_C, Int.coe_castRingHom, Int.cast_ofNat]

theorem natDegree_pT : pT.natDegree = 1 := natDegree_X
theorem natDegree_p4 : p4.natDegree = 1 := by unfold p4; compute_degree!
theorem natDegree_p5 : p5.natDegree = 1 := by unfold p5; compute_degree!
theorem natDegree_p6 : p6.natDegree = 1 := by unfold p6; compute_degree!
theorem natDegree_p29 : p29.natDegree = 2 := by unfold p29; compute_degree!
theorem natDegree_p33 : p33.natDegree = 2 := by unfold p33; compute_degree!
theorem natDegree_p169 : p169.natDegree = 3 := by unfold p169; compute_degree!
theorem natDegree_pQ : pQ.natDegree = 4 := by unfold pQ; compute_degree!

theorem roots_one_sub_C_mul_X (a : ℝ) (ha : a ≠ 0) : (1 - C a * X).roots = {1 / a} := by
  have h : (1 - C a * X : ℝ[X]) = C (-a) * (X - C (1 / a)) := by
    rw [mul_sub, ← C_mul, show -a * (1 / a) = -1 by field_simp]
    simp only [C_neg, C_1]
    ring
  rw [h, roots_C_mul _ (neg_ne_zero.mpr ha), roots_X_sub_C]

theorem roots_pT : pT.roots = {0} := roots_X
theorem roots_p4 : p4.roots = {1 / 4} := roots_one_sub_C_mul_X 4 (by norm_num)
theorem roots_p5 : p5.roots = {1 / 5} := roots_one_sub_C_mul_X 5 (by norm_num)
theorem roots_p6 : p6.roots = {1 / 6} := roots_one_sub_C_mul_X 6 (by norm_num)

/-- The 2 roots of `p29`, located by sign changes (Lemma 9(a)). -/
theorem roots_p29 : ∃ a b : ℝ,
    (0.1511022762 < a ∧ a < 0.1511022763) ∧ (0.2282080685 < b ∧ b < 0.2282080687) ∧
    (∀ x ∈ p29.roots, x = a ∨ x = b) ∧ p29.roots.card = p29.natDegree := by
  obtain ⟨r, hr, hroots⟩ := roots_eq_of_brackets p29 2 natDegree_p29
    ![0.1511022762, 0.2282080685]
    ![0.1511022763, 0.2282080687]
    (by intro k; fin_cases k <;> norm_num)
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all; norm_num)
    (by intro k; fin_cases k <;> norm_num [p29])
  have h0 := hr 0
  have h1 := hr 1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  refine ⟨r 0, r 1, ⟨h0.1, h0.2.1⟩, ⟨h1.1, h1.2.1⟩,
    fun x hx => ?_, ?_⟩
  · rw [hroots, Fin.univ_val_map] at hx
    simpa [List.ofFn_succ, eq_comm] using hx
  · rw [hroots, natDegree_p29, Multiset.card_map]
    simp

/-- The 2 roots of `p33`, located by sign changes (Lemma 9(a)). -/
theorem roots_p33 : ∃ a b : ℝ,
    (0.1293317936 < a ∧ a < 0.1293317938) ∧ (0.2343045698 < b ∧ b < 0.2343045700) ∧
    (∀ x ∈ p33.roots, x = a ∨ x = b) ∧ p33.roots.card = p33.natDegree := by
  obtain ⟨r, hr, hroots⟩ := roots_eq_of_brackets p33 2 natDegree_p33
    ![0.1293317936, 0.2343045698]
    ![0.1293317938, 0.2343045700]
    (by intro k; fin_cases k <;> norm_num)
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all; norm_num)
    (by intro k; fin_cases k <;> norm_num [p33])
  have h0 := hr 0
  have h1 := hr 1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  refine ⟨r 0, r 1, ⟨h0.1, h0.2.1⟩, ⟨h1.1, h1.2.1⟩,
    fun x hx => ?_, ?_⟩
  · rw [hroots, Fin.univ_val_map] at hx
    simpa [List.ofFn_succ, eq_comm] using hx
  · rw [hroots, natDegree_p33, Multiset.card_map]
    simp

/-- The 3 roots of `p169`, located by sign changes (Lemma 9(a)). -/
theorem roots_p169 : ∃ a b c : ℝ,
    (0.1379885213 < a ∧ a < 0.1379885214) ∧ (0.1800193585 < b ∧ b < 0.1800193587) ∧
    (0.2382051376 < c ∧ c < 0.2382051378) ∧
    (∀ x ∈ p169.roots, x = a ∨ x = b ∨ x = c) ∧ p169.roots.card = p169.natDegree := by
  obtain ⟨r, hr, hroots⟩ := roots_eq_of_brackets p169 3 natDegree_p169
    ![0.1379885213, 0.1800193585, 0.2382051376]
    ![0.1379885214, 0.1800193587, 0.2382051378]
    (by intro k; fin_cases k <;> norm_num)
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> norm_num)
    (by intro k; fin_cases k <;> norm_num [p169])
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  refine ⟨r 0, r 1, r 2, ⟨h0.1, h0.2.1⟩, ⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩,
    fun x hx => ?_, ?_⟩
  · rw [hroots, Fin.univ_val_map] at hx
    simpa [List.ofFn_succ, eq_comm] using hx
  · rw [hroots, natDegree_p169, Multiset.card_map]
    simp

/-- The 4 roots of `pQ`, located by sign changes (Lemma 9(a)). -/
theorem roots_pQ : ∃ a b c d : ℝ,
    (0.1191858620 < a ∧ a < 0.1191858622) ∧ (0.1712958575 < b ∧ b < 0.1712958576) ∧
    (0.2200649392 < c ∧ c < 0.2200649394) ∧ (0.2365309180 < d ∧ d < 0.2365309182) ∧
    (∀ x ∈ pQ.roots, x = a ∨ x = b ∨ x = c ∨ x = d) ∧ pQ.roots.card = pQ.natDegree := by
  obtain ⟨r, hr, hroots⟩ := roots_eq_of_brackets pQ 4 natDegree_pQ
    ![0.1191858620, 0.1712958575, 0.2200649392, 0.2365309180]
    ![0.1191858622, 0.1712958576, 0.2200649394, 0.2365309182]
    (by intro k; fin_cases k <;> norm_num)
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> norm_num)
    (by intro k; fin_cases k <;> norm_num [pQ])
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  have h3 := hr 3
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  refine ⟨r 0, r 1, r 2, r 3, ⟨h0.1, h0.2.1⟩, ⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩, ⟨h3.1, h3.2.1⟩,
    fun x hx => ?_, ?_⟩
  · rw [hroots, Fin.univ_val_map] at hx
    simpa [List.ofFn_succ, eq_comm] using hx
  · rw [hroots, natDegree_pQ, Multiset.card_map]
    simp

theorem card_factorsR : ∀ f ∈ factorsR, f.1.roots.card = f.1.natDegree := by
  obtain ⟨-, -, -, -, -, h29⟩ := roots_p29
  obtain ⟨-, -, -, -, -, h33⟩ := roots_p33
  obtain ⟨-, -, -, -, -, -, -, h169⟩ := roots_p169
  obtain ⟨-, -, -, -, -, -, -, -, -, hQ⟩ := roots_pQ
  simp only [factorsR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, h29, h33, h169, hQ⟩
  · rw [roots_pT, natDegree_pT]; rfl
  · rw [roots_p4, natDegree_p4]; rfl
  · rw [roots_p5, natDegree_p5]; rfl
  · rw [roots_p6, natDegree_p6]; rfl

theorem ne_zero_factorsR : ∀ f ∈ factorsR, f.1 ≠ 0 := by
  simp only [factorsR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_pT]; norm_num)
  · exact ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_p4]; norm_num)
  · exact ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_p5]; norm_num)
  · exact ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_p6]; norm_num)
  · exact ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_p29]; norm_num)
  · exact ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_p33]; norm_num)
  · exact ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_p169]; norm_num)
  · exact ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_pQ]; norm_num)

theorem degSum_factorsR : (factorsR.map fun f => f.2 * f.1.natDegree).sum = 1545 := by
  simp [factorsR, natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29,
    natDegree_p33, natDegree_p169, natDegree_pQ]

/-- The logarithmic derivative `T'/T` at `x`, factor by factor. -/
noncomputable def kappa (x : ℝ) : ℝ :=
  (factorsR.map fun f => (f.2 : ℝ) * (f.1.derivative.eval x / f.1.eval x)).sum

/-- Gap 0: between the roots `(0 : ℝ)` and `q1` of `T`; `t0 = 113391/10^6`,
`δ ≤ 1/1000`. -/
theorem gap0 (L U : ℝ) (hL : L < 113391 / 1000000) (hU : 113391 / 1000000 < U)
    (hb : U ≤ 0.1191858622)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : 0 ≤ kappa (113391 / 1000000) := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (0.1191858622 - 113391 / 1000000) * kappa (113391 / 1000000) ≤ 1 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (113391 / 1000000) ((1 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonneg_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (113391 / 1000000)| =
      113391 ^ 1000 * (546436 ^ 193 * (433045 ^ 141 * (319654 ^ 12 * (125567047549 ^ 51 *
        (63606123073 ^ 8 * (34570124753405401 ^ 11 * (4147676918394361123501 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (113391 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (113391 / 1000000)| = 113391 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (113391 / 1000000)| = 546436 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (113391 / 1000000)| = 433045 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (113391 / 1000000)| = 319654 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (113391 / 1000000)| = 125567047549 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (113391 / 1000000)| = 63606123073 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (113391 / 1000000)| = 34570124753405401 by
        norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (113391 / 1000000)| = 4147676918394361123501 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (113391 ^ 1000 * (546436 ^ 193 * (433045 ^ 141 * (319654 ^ 12 * (125567047549 ^ 51 *
      (63606123073 ^ 8 * (34570124753405401 ^ 11 * (4147676918394361123501 ^ 12))))))))
    1000000 1545 2649 1 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 1: between the roots `q1` and `a1` of `T`; `t0 = 125325/10^6`,
`δ ≤ 2/1000`. -/
theorem gap1 (L U : ℝ) (hL : L < 125325 / 1000000) (hU : 125325 / 1000000 < U)
    (hb : U ≤ 0.1293317938)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : 0 ≤ kappa (125325 / 1000000) := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (0.1293317938 - 125325 / 1000000) * kappa (125325 / 1000000) ≤ 2 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (125325 / 1000000) ((2 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonneg_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (125325 / 1000000)| =
      125325 ^ 1000 * (498700 ^ 193 * (373375 ^ 141 * (248050 ^ 12 * (76909313125 ^ 51 *
        (14409735625 ^ 8 * (13212994589171875 ^ 11 * (2797954318446913671875 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (125325 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (125325 / 1000000)| = 125325 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (125325 / 1000000)| = 498700 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (125325 / 1000000)| = 373375 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (125325 / 1000000)| = 248050 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (125325 / 1000000)| = 76909313125 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (125325 / 1000000)| = 14409735625 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (125325 / 1000000)| = 13212994589171875 by
        norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (125325 / 1000000)| = 2797954318446913671875 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (125325 ^ 1000 * (498700 ^ 193 * (373375 ^ 141 * (248050 ^ 12 * (76909313125 ^ 51 *
      (14409735625 ^ 8 * (13212994589171875 ^ 11 * (2797954318446913671875 ^ 12))))))))
    1000000 1545 2649 2 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 2: between the roots `a1` and `c1` of `T`; `t0 = 132939/10^6`,
`δ ≤ 2/1000`. -/
theorem gap2 (L U : ℝ) (hL : L < 132939 / 1000000) (hU : 132939 / 1000000 < U)
    (hb : U ≤ 0.1379885214)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : 0 ≤ kappa (132939 / 1000000) := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (0.1379885214 - 132939 / 1000000) * kappa (132939 / 1000000) ≤ 2 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (132939 / 1000000) ((2 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonneg_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (132939 / 1000000)| =
      132939 ^ 1000 * (468244 ^ 193 * (335305 ^ 141 * (202366 ^ 12 * (50181553909 ^ 51 *
        (12066335207 ^ 8 * (4229269604608789 ^ 11 * (4480307150071966435619 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (132939 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (132939 / 1000000)| = 132939 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (132939 / 1000000)| = 468244 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (132939 / 1000000)| = 335305 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (132939 / 1000000)| = 202366 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (132939 / 1000000)| = 50181553909 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (132939 / 1000000)| = 12066335207 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (132939 / 1000000)| = 4229269604608789 by norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (132939 / 1000000)| = 4480307150071966435619 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (132939 ^ 1000 * (468244 ^ 193 * (335305 ^ 141 * (202366 ^ 12 * (50181553909 ^ 51 *
      (12066335207 ^ 8 * (4229269604608789 ^ 11 * (4480307150071966435619 ^ 12))))))))
    1000000 1545 2649 2 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 3: between the roots `c1` and `b1` of `T`; `t0 = 141304/10^6`,
`δ ≤ 6/1000`. -/
theorem gap3 (L U : ℝ) (hL : L < 141304 / 1000000) (hU : 141304 / 1000000 < U)
    (hb : U ≤ 0.1511022763)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : 0 ≤ kappa (141304 / 1000000) := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (0.1511022763 - 141304 / 1000000) * kappa (141304 / 1000000) ≤ 6 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (141304 / 1000000) ((6 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonneg_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (141304 / 1000000)| =
      141304 ^ 1000 * (434784 ^ 193 * (293480 ^ 141 * (152176 ^ 12 * (24693792064 ^ 51 *
        (36742926272 ^ 8 * (2102059954556416 ^ 11 * (4681792541080649314304 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (141304 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (141304 / 1000000)| = 141304 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (141304 / 1000000)| = 434784 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (141304 / 1000000)| = 293480 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (141304 / 1000000)| = 152176 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (141304 / 1000000)| = 24693792064 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (141304 / 1000000)| = 36742926272 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (141304 / 1000000)| = 2102059954556416 by norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (141304 / 1000000)| = 4681792541080649314304 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (141304 ^ 1000 * (434784 ^ 193 * (293480 ^ 141 * (152176 ^ 12 * (24693792064 ^ 51 *
      (36742926272 ^ 8 * (2102059954556416 ^ 11 * (4681792541080649314304 ^ 12))))))))
    1000000 1545 2649 6 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 4: between the roots `b1` and `(1 / 6 : ℝ)` of `T`; `t0 = 162048/10^6`,
`δ ≤ 4/1000`. -/
theorem gap4 (L U : ℝ) (hL : L < 162048 / 1000000) (hU : 162048 / 1000000 < U)
    (hb : U ≤ 1 / 6)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : 0 ≤ kappa (162048 / 1000000) := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (1 / 6 - 162048 / 1000000) * kappa (162048 / 1000000) ≤ 4 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (162048 / 1000000) ((4 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonneg_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (162048 / 1000000)| =
      162048 ^ 1000 * (351808 ^ 193 * (189760 ^ 141 * (27712 ^ 12 * (21000925184 ^ 51 *
        (78010707968 ^ 8 * (5564990663426048 ^ 11 * (1611818291492022124544 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (162048 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (162048 / 1000000)| = 162048 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (162048 / 1000000)| = 351808 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (162048 / 1000000)| = 189760 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (162048 / 1000000)| = 27712 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (162048 / 1000000)| = 21000925184 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (162048 / 1000000)| = 78010707968 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (162048 / 1000000)| = 5564990663426048 by norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (162048 / 1000000)| = 1611818291492022124544 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (162048 ^ 1000 * (351808 ^ 193 * (189760 ^ 141 * (27712 ^ 12 * (21000925184 ^ 51 * (78010707968
      ^ 8 * (5564990663426048 ^ 11 * (1611818291492022124544 ^ 12))))))))
    1000000 1545 2649 4 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 5: between the roots `(1 / 6 : ℝ)` and `q2` of `T`; `t0 = 168999/10^6`,
`δ ≤ 1/1000`. -/
theorem gap5 (L U : ℝ) (hL : L < 168999 / 1000000) (hU : 168999 / 1000000 < U)
    (hb : U ≤ 0.1712958576)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : 0 ≤ kappa (168999 / 1000000) := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (0.1712958576 - 168999 / 1000000) * kappa (168999 / 1000000) ≤ 1 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (168999 / 1000000) ((1 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonneg_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (168999 / 1000000)| =
      168999 ^ 1000 * (324004 ^ 193 * (155005 ^ 141 * (13994 ^ 12 * (30729801971 ^ 51 *
        (85486153967 ^ 8 * (3997012564682831 ^ 11 * (371285501241527115059 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (168999 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (168999 / 1000000)| = 168999 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (168999 / 1000000)| = 324004 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (168999 / 1000000)| = 155005 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (168999 / 1000000)| = 13994 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (168999 / 1000000)| = 30729801971 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (168999 / 1000000)| = 85486153967 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (168999 / 1000000)| = 3997012564682831 by norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (168999 / 1000000)| = 371285501241527115059 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (168999 ^ 1000 * (324004 ^ 193 * (155005 ^ 141 * (13994 ^ 12 * (30729801971 ^ 51 * (85486153967
      ^ 8 * (3997012564682831 ^ 11 * (371285501241527115059 ^ 12))))))))
    1000000 1545 2649 1 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 6: between the roots `q2` and `c2` of `T`; `t0 = 175587/10^6`,
`δ ≤ 4/1000`. -/
theorem gap6 (L U : ℝ) (hL : L < 175587 / 1000000) (hU : 175587 / 1000000 < U)
    (hb : 0.1712958575 ≤ L)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : kappa (175587 / 1000000) ≤ 0 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (0.1712958575 - 175587 / 1000000) * kappa (175587 / 1000000) ≤ 4 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (175587 / 1000000) ((4 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonpos_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (175587 / 1000000)| =
      175587 ^ 1000 * (297652 ^ 193 * (122065 ^ 141 * (53522 ^ 12 * (37363957499 ^ 51 *
        (89627779223 ^ 8 * (1763567205803507 ^ 11 * (617341472419872911101 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (175587 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (175587 / 1000000)| = 175587 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (175587 / 1000000)| = 297652 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (175587 / 1000000)| = 122065 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (175587 / 1000000)| = 53522 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (175587 / 1000000)| = 37363957499 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (175587 / 1000000)| = 89627779223 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (175587 / 1000000)| = 1763567205803507 by norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (175587 / 1000000)| = 617341472419872911101 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (175587 ^ 1000 * (297652 ^ 193 * (122065 ^ 141 * (53522 ^ 12 * (37363957499 ^ 51 * (89627779223
      ^ 8 * (1763567205803507 ^ 11 * (617341472419872911101 ^ 12))))))))
    1000000 1545 2649 4 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 7: between the roots `c2` and `(1 / 5 : ℝ)` of `T`; `t0 = 182946/10^6`,
`δ ≤ 10/1000`. -/
theorem gap7 (L U : ℝ) (hL : L < 182946 / 1000000) (hU : 182946 / 1000000 < U)
    (hb : U ≤ 1 / 5)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : 0 ≤ kappa (182946 / 1000000) := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (1 / 5 - 182946 / 1000000) * kappa (182946 / 1000000) ≤ 10 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (182946 / 1000000) ((10 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonneg_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (182946 / 1000000)| =
      182946 ^ 1000 * (268216 ^ 193 * (85270 ^ 141 * (97676 ^ 12 * (41798071436 ^ 51 * (90867115772
        ^ 8 * (1228746423215416 ^ 11 * (1390299084173004607696 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (182946 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (182946 / 1000000)| = 182946 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (182946 / 1000000)| = 268216 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (182946 / 1000000)| = 85270 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (182946 / 1000000)| = 97676 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (182946 / 1000000)| = 41798071436 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (182946 / 1000000)| = 90867115772 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (182946 / 1000000)| = 1228746423215416 by norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (182946 / 1000000)| = 1390299084173004607696 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (182946 ^ 1000 * (268216 ^ 193 * (85270 ^ 141 * (97676 ^ 12 * (41798071436 ^ 51 * (90867115772
      ^ 8 * (1228746423215416 ^ 11 * (1390299084173004607696 ^ 12))))))))
    1000000 1545 2649 10 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 8: between the roots `(1 / 5 : ℝ)` and `q3` of `T`; `t0 = 216532/10^6`,
`δ ≤ 1/1000`. -/
theorem gap8 (L U : ℝ) (hL : L < 216532 / 1000000) (hU : 216532 / 1000000 < U)
    (hb : 1 / 5 ≤ L)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : kappa (216532 / 1000000) ≤ 0 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (1 / 5 - 216532 / 1000000) * kappa (216532 / 1000000) ≤ 1 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (216532 / 1000000) ((1 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonpos_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (216532 / 1000000)| =
      216532 ^ 1000 * (133872 ^ 193 * (82660 ^ 141 * (299192 ^ 12 * (22154896304 ^ 51 *
        (51142468208 ^ 8 * (10504173341590208 ^ 11 * (292776754989286518016 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (216532 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (216532 / 1000000)| = 216532 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (216532 / 1000000)| = 133872 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (216532 / 1000000)| = 82660 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (216532 / 1000000)| = 299192 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (216532 / 1000000)| = 22154896304 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (216532 / 1000000)| = 51142468208 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (216532 / 1000000)| = 10504173341590208 by
        norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (216532 / 1000000)| = 292776754989286518016 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (216532 ^ 1000 * (133872 ^ 193 * (82660 ^ 141 * (299192 ^ 12 * (22154896304 ^ 51 * (51142468208
      ^ 8 * (10504173341590208 ^ 11 * (292776754989286518016 ^ 12))))))))
    1000000 1545 2649 1 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 9: between the roots `q3` and `b2` of `T`; `t0 = 222333/10^6`,
`δ ≤ 4/1000`. -/
theorem gap9 (L U : ℝ) (hL : L < 222333 / 1000000) (hU : 222333 / 1000000 < U)
    (hb : 0.2200649392 ≤ L)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : kappa (222333 / 1000000) ≤ 0 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (0.2200649392 - 222333 / 1000000) * kappa (222333 / 1000000) ≤ 4 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (222333 / 1000000) ((4 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonpos_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (222333 / 1000000)| =
      222333 ^ 1000 * (110668 ^ 193 * (111665 ^ 141 * (333998 ^ 12 * (12136076219 ^ 51 *
        (36741224663 ^ 8 * (9573245320993747 ^ 11 * (159519027061705031939 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (222333 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (222333 / 1000000)| = 222333 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (222333 / 1000000)| = 110668 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (222333 / 1000000)| = 111665 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (222333 / 1000000)| = 333998 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (222333 / 1000000)| = 12136076219 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (222333 / 1000000)| = 36741224663 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (222333 / 1000000)| = 9573245320993747 by norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (222333 / 1000000)| = 159519027061705031939 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (222333 ^ 1000 * (110668 ^ 193 * (111665 ^ 141 * (333998 ^ 12 * (12136076219 ^ 51 *
      (36741224663 ^ 8 * (9573245320993747 ^ 11 * (159519027061705031939 ^ 12))))))))
    1000000 1545 2649 4 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 10: between the roots `b2` and `a2` of `T`; `t0 = 232844/10^6`,
`δ ≤ 3/1000`. -/
theorem gap10 (L U : ℝ) (hL : L < 232844 / 1000000) (hU : 232844 / 1000000 < U)
    (hb : U ≤ 0.2343045700)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : 0 ≤ kappa (232844 / 1000000) := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (0.2343045700 - 232844 / 1000000) * kappa (232844 / 1000000) ≤ 3 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (232844 / 1000000) ((3 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonneg_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (232844 / 1000000)| =
      232844 ^ 1000 * (68624 ^ 193 * (164220 ^ 141 * (397064 ^ 12 * (10989521744 ^ 51 * (4989164912
        ^ 8 * (4539861977578304 ^ 11 * (310146963535458308864 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (232844 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (232844 / 1000000)| = 232844 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (232844 / 1000000)| = 68624 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (232844 / 1000000)| = 164220 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (232844 / 1000000)| = 397064 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (232844 / 1000000)| = 10989521744 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (232844 / 1000000)| = 4989164912 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (232844 / 1000000)| = 4539861977578304 by norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (232844 / 1000000)| = 310146963535458308864 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (232844 ^ 1000 * (68624 ^ 193 * (164220 ^ 141 * (397064 ^ 12 * (10989521744 ^ 51 * (4989164912
      ^ 8 * (4539861977578304 ^ 11 * (310146963535458308864 ^ 12))))))))
    1000000 1545 2649 3 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 11: between the roots `a2` and `q4` of `T`; `t0 = 235252/10^6`,
`δ ≤ 10/1000`. -/
theorem gap11 (L U : ℝ) (hL : L < 235252 / 1000000) (hU : 235252 / 1000000 < U)
    (hb : 0.2343045698 ≤ L)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : kappa (235252 / 1000000) ≤ 0 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (0.2343045698 - 235252 / 1000000) * kappa (235252 / 1000000) ≤ 10 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (235252 / 1000000) ((10 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonpos_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (235252 / 1000000)| =
      235252 ^ 1000 * (58992 ^ 193 * (176260 ^ 141 * (411512 ^ 12 * (17189601616 ^ 51 * (3311615632
        ^ 8 * (2681118587411648 ^ 11 * (135673141552702386944 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (235252 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (235252 / 1000000)| = 235252 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (235252 / 1000000)| = 58992 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (235252 / 1000000)| = 176260 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (235252 / 1000000)| = 411512 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (235252 / 1000000)| = 17189601616 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (235252 / 1000000)| = 3311615632 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (235252 / 1000000)| = 2681118587411648 by norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (235252 / 1000000)| = 135673141552702386944 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (235252 ^ 1000 * (58992 ^ 193 * (176260 ^ 141 * (411512 ^ 12 * (17189601616 ^ 51 * (3311615632
      ^ 8 * (2681118587411648 ^ 11 * (135673141552702386944 ^ 12))))))))
    1000000 1545 2649 10 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 12: between the roots `q4` and `c3` of `T`; `t0 = 237484/10^6`,
`δ ≤ 8/1000`. -/
theorem gap12 (L U : ℝ) (hL : L < 237484 / 1000000) (hU : 237484 / 1000000 < U)
    (hb : U ≤ 0.2382051378)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : 0 ≤ kappa (237484 / 1000000) := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (0.2382051378 - 237484 / 1000000) * kappa (237484 / 1000000) ≤ 8 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (237484 / 1000000) ((8 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonneg_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (237484 / 1000000)| =
      237484 ^ 1000 * (50064 ^ 193 * (187420 ^ 141 * (424904 ^ 12 * (23236857424 ^ 51 *
        (11347458448 ^ 8 * (696801364092224 ^ 11 * (122321466070430469376 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (237484 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (237484 / 1000000)| = 237484 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (237484 / 1000000)| = 50064 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (237484 / 1000000)| = 187420 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (237484 / 1000000)| = 424904 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (237484 / 1000000)| = 23236857424 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (237484 / 1000000)| = 11347458448 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (237484 / 1000000)| = 696801364092224 by norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (237484 / 1000000)| = 122321466070430469376 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (237484 ^ 1000 * (50064 ^ 193 * (187420 ^ 141 * (424904 ^ 12 * (23236857424 ^ 51 * (11347458448
      ^ 8 * (696801364092224 ^ 11 * (122321466070430469376 ^ 12))))))))
    1000000 1545 2649 8 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- Gap 13: between the roots `c3` and `(1 / 4 : ℝ)` of `T`; `t0 = 240976/10^6`,
`δ ≤ 4/1000`. -/
theorem gap13 (L U : ℝ) (hL : L < 240976 / 1000000) (hU : 240976 / 1000000 < U)
    (hb : 0.2382051376 ≤ L)
    (hside : ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, r ≤ L ∨ U ≤ r) (t : ℝ) (ht1 : L ≤ t)
    (ht2 : t ≤ U) : |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  have hk0 : kappa (240976 / 1000000) ≤ 0 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  have hk1 : (0.2382051376 - 240976 / 1000000) * kappa (240976 / 1000000) ≤ 4 / 1000 := by
    norm_num [kappa, factorsR, pT, p4, p5, p6, p29, p33, p169, pQ]
  refine gap_bound factorsR card_factorsR L U (240976 / 1000000) ((4 : ℕ) / 1000) _ hL hU hside
    (fun s hs1 hs2 => ?_) ?_ t ht1 ht2
  · push_cast
    exact (mul_le_mul_of_nonpos_right (by linarith) hk0).trans hk1
  have hA : (1000000 : ℝ) ^ 1545 * |(prodPow factorsR).eval (240976 / 1000000)| =
      240976 ^ 1000 * (36096 ^ 193 * (204880 ^ 141 * (445856 ^ 12 * (33277544704 ^ 51 *
        (24579275008 ^ 8 * (2939727625375744 ^ 11 * (742278027166278025216 ^ 12))))))) := by
    have h := pow_mul_abs_eval_prodPow factorsR 1000000 (240976 / 1000000) (by norm_num)
    rw [degSum_factorsR] at h
    rw [h]
    simp only [factorsR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      natDegree_pT, natDegree_p4, natDegree_p5, natDegree_p6, natDegree_p29, natDegree_p33,
      natDegree_p169, natDegree_pQ]
    rw [show |(1000000 : ℝ) ^ 1 * pT.eval (240976 / 1000000)| = 240976 by norm_num [pT],
      show |(1000000 : ℝ) ^ 1 * p4.eval (240976 / 1000000)| = 36096 by norm_num [p4],
      show |(1000000 : ℝ) ^ 1 * p5.eval (240976 / 1000000)| = 204880 by norm_num [p5],
      show |(1000000 : ℝ) ^ 1 * p6.eval (240976 / 1000000)| = 445856 by norm_num [p6],
      show |(1000000 : ℝ) ^ 2 * p29.eval (240976 / 1000000)| = 33277544704 by norm_num [p29],
      show |(1000000 : ℝ) ^ 2 * p33.eval (240976 / 1000000)| = 24579275008 by norm_num [p33],
      show |(1000000 : ℝ) ^ 3 * p169.eval (240976 / 1000000)| = 2939727625375744 by norm_num [p169],
      show |(1000000 : ℝ) ^ 4 * pQ.eval (240976 / 1000000)| = 742278027166278025216 by
        norm_num [pQ]]
  have := value_le_exp_neg _ _
    (240976 ^ 1000 * (36096 ^ 193 * (204880 ^ 141 * (445856 ^ 12 * (33277544704 ^ 51 * (24579275008
      ^ 8 * (2939727625375744 ^ 11 * (742278027166278025216 ^ 12))))))))
    1000000 1545 2649 4 (by norm_num) (by exact_mod_cast hA) le_rfl (by decide +kernel)
  simpa using this

/-- The fifteen roots of `T` in increasing order (the real roots `b_i` of `p29`, `a_i` of `p33`,
`c_i` of `p169`, `q_i` of `pQ`, and the rational roots of the linear factors). -/
noncomputable def rootSeq (b1 b2 a1 a2 c1 c2 c3 q1 q2 q3 q4 : ℝ) : Fin 15 → ℝ :=
  ![(0 : ℝ), q1, a1, c1, b1, (1 / 6 : ℝ), q2, c2, (1 / 5 : ℝ), q3, b2, a2, q4, c3, (1 / 4 : ℝ)]

/-- Every root of every factor is a term of `rootSeq`. -/
theorem mem_roots_factorsR (b1 b2 a1 a2 c1 c2 c3 q1 q2 q3 q4 : ℝ)
    (h29 : ∀ x ∈ p29.roots, x = b1 ∨ x = b2) (h33 : ∀ x ∈ p33.roots, x = a1 ∨ x = a2)
    (h169 : ∀ x ∈ p169.roots, x = c1 ∨ x = c2 ∨ x = c3)
    (hQ : ∀ x ∈ pQ.roots, x = q1 ∨ x = q2 ∨ x = q3 ∨ x = q4) :
    ∀ f ∈ factorsR, ∀ r ∈ f.1.roots, ∃ k, r = rootSeq b1 b2 a1 a2 c1 c2 c3 q1 q2 q3 q4 k := by
  intro f hf r hr
  simp only [factorsR, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [roots_pT, Multiset.mem_singleton] at hr
    exact ⟨0, hr⟩
  · rw [roots_p4, Multiset.mem_singleton] at hr
    exact ⟨14, hr⟩
  · rw [roots_p5, Multiset.mem_singleton] at hr
    exact ⟨8, hr⟩
  · rw [roots_p6, Multiset.mem_singleton] at hr
    exact ⟨5, hr⟩
  · rcases h29 r hr with rfl | rfl
    exacts [⟨4, rfl⟩, ⟨10, rfl⟩]
  · rcases h33 r hr with rfl | rfl
    exacts [⟨2, rfl⟩, ⟨11, rfl⟩]
  · rcases h169 r hr with rfl | rfl | rfl
    exacts [⟨3, rfl⟩, ⟨7, rfl⟩, ⟨13, rfl⟩]
  · rcases hQ r hr with rfl | rfl | rfl | rfl
    exacts [⟨1, rfl⟩, ⟨6, rfl⟩, ⟨9, rfl⟩, ⟨12, rfl⟩]

/-- The root sequence is strictly increasing (from the disjoint brackets). -/
theorem strictMono_rootSeq (b1 b2 a1 a2 c1 c2 c3 q1 q2 q3 q4 : ℝ)
    (hb1 : 0.1511022762 < b1 ∧ b1 < 0.1511022763) (hb2 : 0.2282080685 < b2 ∧ b2 < 0.2282080687)
    (ha1 : 0.1293317936 < a1 ∧ a1 < 0.1293317938) (ha2 : 0.2343045698 < a2 ∧ a2 < 0.2343045700)
    (hc1 : 0.1379885213 < c1 ∧ c1 < 0.1379885214) (hc2 : 0.1800193585 < c2 ∧ c2 < 0.1800193587)
    (hc3 : 0.2382051376 < c3 ∧ c3 < 0.2382051378) (hq1 : 0.1191858620 < q1 ∧ q1 < 0.1191858622)
    (hq2 : 0.1712958575 < q2 ∧ q2 < 0.1712958576) (hq3 : 0.2200649392 < q3 ∧ q3 < 0.2200649394)
    (hq4 : 0.2365309180 < q4 ∧ q4 < 0.2365309182) :
    StrictMono (rootSeq b1 b2 a1 a2 c1 c2 c3 q1 q2 q3 q4) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · change (0 : ℝ) < q1
    linarith [hq1.1]
  · change q1 < a1
    linarith [hq1.2, ha1.1]
  · change a1 < c1
    linarith [ha1.2, hc1.1]
  · change c1 < b1
    linarith [hc1.2, hb1.1]
  · change b1 < (1 / 6 : ℝ)
    linarith [hb1.2]
  · change (1 / 6 : ℝ) < q2
    linarith [hq2.1]
  · change q2 < c2
    linarith [hq2.2, hc2.1]
  · change c2 < (1 / 5 : ℝ)
    linarith [hc2.2]
  · change (1 / 5 : ℝ) < q3
    linarith [hq3.1]
  · change q3 < b2
    linarith [hq3.2, hb2.1]
  · change b2 < a2
    linarith [hb2.2, ha2.1]
  · change a2 < q4
    linarith [ha2.2, hq4.1]
  · change q4 < c3
    linarith [hq4.2, hc3.1]
  · change c3 < (1 / 4 : ℝ)
    linarith [hc3.2]

/-- A strictly increasing sequence has no term strictly inside a gap `(ρ j, ρ (j + 1))`. -/
theorem side_of_strictMono {n : ℕ} (ρ : Fin (n + 2) → ℝ) (hρ : StrictMono ρ) (j : Fin (n + 1))
    (r : ℝ) (hr : ∃ k, r = ρ k) : r ≤ ρ j.castSucc ∨ ρ j.succ ≤ r := by
  obtain ⟨k, rfl⟩ := hr
  rcases le_or_gt k j.castSucc with h | h
  · exact Or.inl (hρ.monotone h)
  · exact Or.inr (hρ.monotone (Fin.castSucc_lt_iff_succ_le.mp h))

/-- Proposition 10(c): `|T(t)| ≤ exp(-2649)` on `[0, 1/4]`, gap by gap. -/
theorem sup_bound (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 4) :
    |(prodPow factorsR).eval t| ≤ exp (-2649) := by
  obtain ⟨b1, b2, hb1, hb2, h29, -⟩ := roots_p29
  obtain ⟨a1, a2, ha1, ha2, h33, -⟩ := roots_p33
  obtain ⟨c1, c2, c3, hc1, hc2, hc3, h169, -⟩ := roots_p169
  obtain ⟨q1, q2, q3, q4, hq1, hq2, hq3, hq4, hQ, -⟩ := roots_pQ
  have hρ := strictMono_rootSeq b1 b2 a1 a2 c1 c2 c3 q1 q2 q3 q4
    hb1 hb2 ha1 ha2 hc1 hc2 hc3 hq1 hq2 hq3 hq4
  have hmem := mem_roots_factorsR b1 b2 a1 a2 c1 c2 c3 q1 q2 q3 q4 h29 h33 h169 hQ
  rcases le_total t q1 with g1 | g1
  · exact gap0 (0 : ℝ) q1 (by norm_num) (by linarith [hq1.1]) hq1.2.le
      (fun f hf r hr => side_of_strictMono _ hρ 0 r (hmem f hf r hr)) t h0 g1
  rcases le_total t a1 with g2 | g2
  · exact gap1 q1 a1 (by linarith [hq1.2]) (by linarith [ha1.1]) ha1.2.le
      (fun f hf r hr => side_of_strictMono _ hρ 1 r (hmem f hf r hr)) t g1 g2
  rcases le_total t c1 with g3 | g3
  · exact gap2 a1 c1 (by linarith [ha1.2]) (by linarith [hc1.1]) hc1.2.le
      (fun f hf r hr => side_of_strictMono _ hρ 2 r (hmem f hf r hr)) t g2 g3
  rcases le_total t b1 with g4 | g4
  · exact gap3 c1 b1 (by linarith [hc1.2]) (by linarith [hb1.1]) hb1.2.le
      (fun f hf r hr => side_of_strictMono _ hρ 3 r (hmem f hf r hr)) t g3 g4
  rcases le_total t (1 / 6 : ℝ) with g5 | g5
  · exact gap4 b1 (1 / 6 : ℝ) (by linarith [hb1.2]) (by norm_num) (by norm_num)
      (fun f hf r hr => side_of_strictMono _ hρ 4 r (hmem f hf r hr)) t g4 g5
  rcases le_total t q2 with g6 | g6
  · exact gap5 (1 / 6 : ℝ) q2 (by norm_num) (by linarith [hq2.1]) hq2.2.le
      (fun f hf r hr => side_of_strictMono _ hρ 5 r (hmem f hf r hr)) t g5 g6
  rcases le_total t c2 with g7 | g7
  · exact gap6 q2 c2 (by linarith [hq2.2]) (by linarith [hc2.1]) hq2.1.le
      (fun f hf r hr => side_of_strictMono _ hρ 6 r (hmem f hf r hr)) t g6 g7
  rcases le_total t (1 / 5 : ℝ) with g8 | g8
  · exact gap7 c2 (1 / 5 : ℝ) (by linarith [hc2.2]) (by norm_num) (by norm_num)
      (fun f hf r hr => side_of_strictMono _ hρ 7 r (hmem f hf r hr)) t g7 g8
  rcases le_total t q3 with g9 | g9
  · exact gap8 (1 / 5 : ℝ) q3 (by norm_num) (by linarith [hq3.1]) (by norm_num)
      (fun f hf r hr => side_of_strictMono _ hρ 8 r (hmem f hf r hr)) t g8 g9
  rcases le_total t b2 with g10 | g10
  · exact gap9 q3 b2 (by linarith [hq3.2]) (by linarith [hb2.1]) hq3.1.le
      (fun f hf r hr => side_of_strictMono _ hρ 9 r (hmem f hf r hr)) t g9 g10
  rcases le_total t a2 with g11 | g11
  · exact gap10 b2 a2 (by linarith [hb2.2]) (by linarith [ha2.1]) ha2.2.le
      (fun f hf r hr => side_of_strictMono _ hρ 10 r (hmem f hf r hr)) t g10 g11
  rcases le_total t q4 with g12 | g12
  · exact gap11 a2 q4 (by linarith [ha2.2]) (by linarith [hq4.1]) ha2.1.le
      (fun f hf r hr => side_of_strictMono _ hρ 11 r (hmem f hf r hr)) t g11 g12
  rcases le_total t c3 with g13 | g13
  · exact gap12 q4 c3 (by linarith [hq4.2]) (by linarith [hc3.1]) hc3.2.le
      (fun f hf r hr => side_of_strictMono _ hρ 12 r (hmem f hf r hr)) t g12 g13
  exact gap13 c3 (1 / 4 : ℝ) (by linarith [hc3.2]) (by norm_num) hc3.1.le
    (fun f hf r hr => side_of_strictMono _ hρ 13 r (hmem f hf r hr)) t g13 h1

/-- `T` has degree `1545`. -/
theorem natDegree_certT : certT.natDegree = 1545 := by
  rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ)), map_certT,
    natDegree_prodPow _ ne_zero_factorsR]
  exact degSum_factorsR

/-- Every complex root of `T` is real and lies in `[0, 1/4]`. -/
theorem roots_certT (z : ℂ) (hz : (certT.map (Int.castRingHom ℂ)).eval z = 0) :
    ∃ r : ℝ, z = r ∧ 0 ≤ r ∧ r ≤ 1 / 4 := by
  have hmap : certT.map (Int.castRingHom ℂ) = (prodPow factorsR).map Complex.ofRealHom := by
    rw [← map_certT, Polynomial.map_map]
    congr 1
  rw [hmap] at hz
  obtain ⟨f, hf, r, hr, rfl⟩ :=
    exists_root_of_eval_map_prodPow factorsR card_factorsR ne_zero_factorsR z hz
  refine ⟨r, rfl, ?_⟩
  obtain ⟨b1, b2, hb1, hb2, h29, -⟩ := roots_p29
  obtain ⟨a1, a2, ha1, ha2, h33, -⟩ := roots_p33
  obtain ⟨c1, c2, c3, hc1, hc2, hc3, h169, -⟩ := roots_p169
  obtain ⟨q1, q2, q3, q4, hq1, hq2, hq3, hq4, hQ, -⟩ := roots_pQ
  have hρ := strictMono_rootSeq b1 b2 a1 a2 c1 c2 c3 q1 q2 q3 q4
    hb1 hb2 ha1 ha2 hc1 hc2 hc3 hq1 hq2 hq3 hq4
  have hmem := mem_roots_factorsR b1 b2 a1 a2 c1 c2 c3 q1 q2 q3 q4 h29 h33 h169 hQ
  obtain ⟨k, rfl⟩ := hmem f hf r hr
  exact ⟨hρ.monotone (Fin.zero_le k), hρ.monotone (Fin.le_last k)⟩

/-- Theorem 1 of the note: every integer polynomial `f` with odd coefficients and no cyclotomic
factor has `log M(f) ≥ (2649/6180) n/(n+1)`, `n = deg f`. -/
theorem main_explicit : ∀ f : ℤ[X], OddCoeffs f → NoCyclotomicFactor f →
    2649 / 6180 * ((f.natDegree : ℝ) / ((f.natDegree : ℝ) + 1)) ≤ logMahler f := by
  refine logMahler_ge_of_sup certT ?_ (exp (-2649)) (2649 / 6180) (exp_pos _) roots_certT
    ?_ ?_ ?_
  · rw [natDegree_certT]
    norm_num
  · intro t h0 h1
    rw [map_certT]
    exact sup_bound t h0 h1
  · rw [natDegree_certT, log_exp]
    norm_num
  · have := log_two_gt_d9
    norm_num at this ⊢
    linarith

/-- `Statement`: the constant `2649/6180 = 0.42864…` of `main_explicit` exceeds `0.42784`. -/
theorem main : Statement := ⟨2649 / 6180, by unfold recordConstant; norm_num, main_explicit⟩

end OddCoeffLehmer
