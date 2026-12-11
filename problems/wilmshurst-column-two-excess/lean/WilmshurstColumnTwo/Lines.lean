import WilmshurstColumnTwo.Statement
import WilmshurstColumnTwo.RealLine

set_option autoImplicit false

/-!
# The family `p = ε z^n + q`, `q = (w²/4) z² + w z + 1/2`, `w = exp(iπ/(8n))`, on `n` lines

The family `ε z^n + q + conj q` and its reduction to the
`n` lines `z^n ∈ ℝ` are Lundberg's (arXiv:2201.00788v2, Sec. 3, eqs. (3.1)-(3.4)); the choice of
`q`, of the rotation `w` and the count below are ours.

* `eval_on_line` (L0): on `z = u·exp(iπj/n)` the function `p(z) + conj q(z)` is the real polynomial
  `ε(−1)^j u^n + a_j u² + b_j u + 1`, `a_j = cos(2θ_j)/2`, `b_j = 2 cos θ_j`, `θ_j = π(8j+1)/(8n)`.
* `lineA_ne_zero`, `disc_line` (L1): `a_j ≠ 0` and `b_j² − 4a_j = 2`.
* `exists_line`, `line_index_eq`, `zeroSet_eq`, `card_zeroFinset` (L5): every zero lies on one of
  the lines, lines meet only at `0` (which is not a zero), so the zero set is the disjoint union
  of the line roots.
* `eventually_lines`, `valence_lower`: the counts of `line_count` on all lines at once.
-/

namespace WilmshurstColumnTwo

open Polynomial ComplexConjugate Filter Topology Complex


/-- Direction `exp(iπj/n)` of the `j`-th line. -/
noncomputable def dir (n j : ℕ) : ℂ := exp (↑(Real.pi * j / n) * I)

/-- The angle `θ_j = π(8j+1)/(8n)`. -/
noncomputable def ang (n j : ℕ) : ℝ := Real.pi * (8 * j + 1) / (8 * n)

/-- The rotation `exp(iπ/(8n))`. -/
noncomputable def rot (n : ℕ) : ℂ := exp (↑(Real.pi / (8 * n)) * I)

/-- The quadratic `q = (w²/4) X² + w X + 1/2`, `w = rot n`. -/
noncomputable def qPoly (n : ℕ) : ℂ[X] := C (rot n ^ 2 / 4) * X ^ 2 + C (rot n) * X + C (1 / 2)

/-- `p = ε X^n + q`. -/
noncomputable def pPoly (n : ℕ) (ε : ℝ) : ℂ[X] := C (ε : ℂ) * X ^ n + qPoly n

/-- Coefficient of `u²` on the line `j`. -/
noncomputable def lineA (n j : ℕ) : ℝ := Real.cos (2 * ang n j) / 2

/-- Coefficient of `u` on the line `j`. -/
noncomputable def lineB (n j : ℕ) : ℝ := 2 * Real.cos (ang n j)

theorem rot_mul_dir (n j : ℕ) : rot n * dir n j = exp (↑(ang n j) * I) := by
  unfold rot dir ang
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem dir_pow (n j : ℕ) (hn : n ≠ 0) : dir n j ^ n = (-1) ^ j := by
  unfold dir
  rw [← Complex.exp_nat_mul]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have : (n : ℂ) * (↑(Real.pi * j / n) * I) = j * (↑Real.pi * I) := by
    push_cast; field_simp
  rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

theorem rot_ne_zero (n : ℕ) : rot n ≠ 0 := Complex.exp_ne_zero _

theorem dir_ne_zero (n j : ℕ) : dir n j ≠ 0 := Complex.exp_ne_zero _

theorem natDegree_qPoly (n : ℕ) : (qPoly n).natDegree = 2 :=
  natDegree_quadratic (div_ne_zero (pow_ne_zero 2 (rot_ne_zero n)) (by norm_num))

theorem natDegree_pPoly (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : ε ≠ 0) :
    (pPoly n ε).natDegree = n := by
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  unfold pPoly
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow n _ hε']
  rw [natDegree_qPoly, natDegree_C_mul_X_pow n _ hε']
  omega

theorem qPoly_eval_line (n : ℕ) (u : ℝ) (j : ℕ) :
    (qPoly n).eval (↑u * dir n j) =
      ((u ^ 2 / 4 : ℝ) : ℂ) * exp (↑(2 * ang n j) * I) + ↑u * exp (↑(ang n j) * I) + 1 / 2 := by
  have h2 : exp (↑(2 * ang n j) * I) = (rot n * dir n j) ^ 2 := by
    rw [rot_mul_dir, ← Complex.exp_nat_mul]; push_cast; ring_nf
  simp only [qPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [h2, ← rot_mul_dir]
  push_cast
  ring

theorem q_add_conj_line (n : ℕ) (u : ℝ) (j : ℕ) :
    (qPoly n).eval (↑u * dir n j) + conj ((qPoly n).eval (↑u * dir n j)) =
      ((lineA n j * u ^ 2 + lineB n j * u + 1 : ℝ) : ℂ) := by
  rw [Complex.add_conj, qPoly_eval_line]
  congr 1
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp [lineA, lineB]
  ring

/-- Node L0 (Lundberg, Sec. 3, eqs. (3.2)-(3.4)): on the line `u ↦ u·exp(iπj/n)` the harmonic
polynomial `p + conj q` is the real polynomial `ε(−1)^j u^n + a_j u² + b_j u + 1`. -/
theorem eval_on_line (n : ℕ) (hn : n ≠ 0) (ε u : ℝ) (j : ℕ) :
    (pPoly n ε).eval (↑u * dir n j) + conj ((qPoly n).eval (↑u * dir n j)) =
      ↑((linePoly n (ε * (-1) ^ j) (lineA n j) (lineB n j) 1).eval u) := by
  have hq := q_add_conj_line n u j
  have hp : (pPoly n ε).eval (↑u * dir n j) =
      ↑ε * (↑u * dir n j) ^ n + (qPoly n).eval (↑u * dir n j) := by
    simp [pPoly]
  rw [hp, add_assoc, hq, eval_linePoly, mul_pow, dir_pow n j hn]
  push_cast
  ring

/-- Every nonzero `z` with `z^n` real lies on one of the `n` lines `u·exp(iπj/n)`, `j < n`. -/
theorem exists_line (n : ℕ) (hn : n ≠ 0) (z : ℂ) (hz : z ≠ 0) (him : (z ^ n).im = 0) :
    ∃ j < n, ∃ u : ℝ, z = ↑u * dir n j := by
  set θ := Complex.arg z with hθ
  have hpolar : ((‖z‖ : ℝ) : ℂ) * exp (↑θ * I) = z := Complex.norm_mul_exp_arg_mul_I z
  have hzn : z ^ n = ((‖z‖ ^ n : ℝ) : ℂ) * exp (↑((n : ℝ) * θ) * I) := by
    conv_lhs => rw [← hpolar]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  have hsin : Real.sin ((n : ℝ) * θ) = 0 := by
    rw [hzn, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at him
    have : ‖z‖ ^ n ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
    exact (mul_eq_zero.mp him).resolve_left this
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hn0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hr0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn0.ne'
  have hr1 : k % (n : ℤ) < n := Int.emod_lt_of_pos k hn0
  set j : ℕ := (k % (n : ℤ)).toNat with hj
  set m : ℤ := k / (n : ℤ) with hm
  have hjr : ((j : ℕ) : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hr0
  have hkjm : k = j + n * m := by
    have := Int.emod_add_mul_ediv k n
    rw [← hjr] at this
    linarith
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hθ' : θ = Real.pi * j / n + m * Real.pi := by
    have hkR : (k : ℝ) = j + n * m := by exact_mod_cast hkjm
    rw [hkR] at hk
    field_simp
    linarith
  refine ⟨j, ?_, ‖z‖ * (-1) ^ m, ?_⟩
  · omega
  · have hexp : exp (↑θ * I) = dir n j * (-1) ^ m := by
      rw [hθ', dir, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    conv_lhs => rw [← hpolar]
    rw [hexp]
    push_cast
    ring

theorem dir_mul_conj (n j : ℕ) : dir n j * conj (dir n j) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, dir, Complex.norm_exp_ofReal_mul_I]
  simp

/-- Distinct lines meet only at `0`. -/
theorem line_index_eq (n : ℕ) (hn : n ≠ 0) {j j' : ℕ} (hj : j < n) (hj' : j' < n) {u u' : ℝ}
    (hu : u ≠ 0) (h : (u : ℂ) * dir n j = u' * dir n j') : j = j' := by
  have hc : dir n j * conj (dir n j') = exp (↑(Real.pi * ((j : ℝ) - j') / n) * I) := by
    rw [dir, dir, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have h1 : (u : ℂ) * exp (↑(Real.pi * ((j : ℝ) - j') / n) * I) = u' := by
    rw [← hc, ← mul_assoc, h, mul_assoc, dir_mul_conj, mul_one]
  have h2 := congrArg Complex.im h1
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at h2
  have hs : Real.sin (Real.pi * ((j : ℝ) - j') / n) = 0 :=
    (mul_eq_zero.mp h2).resolve_left hu
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hkR : (k : ℝ) * n = (j : ℝ) - j' := by
    field_simp at hk
    nlinarith [Real.pi_pos]
  have hkZ : k * (n : ℤ) = (j : ℤ) - j' := by exact_mod_cast hkR
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hlt | heq | hgt
    · have : k * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
      omega
    · exact heq
    · have : (n : ℤ) ≤ k * (n : ℤ) := by nlinarith
      omega
  rw [hk0, zero_mul] at hkZ
  omega

/-- Real roots of the line polynomial of the line `j`. -/
noncomputable def lineRoots (n : ℕ) (ε : ℝ) (j : ℕ) : Finset ℝ :=
  (linePoly n (ε * (-1) ^ j) (lineA n j) (lineB n j) 1).roots.toFinset

/-- The zeros carried by the `n` lines. -/
noncomputable def zeroFinset (n : ℕ) (ε : ℝ) : Finset ℂ :=
  (Finset.range n).biUnion (fun j => (lineRoots n ε j).image (fun u : ℝ => (u : ℂ) * dir n j))

theorem mem_lineRoots (n : ℕ) (hn : n ≠ 0) (ε : ℝ) (j : ℕ) (u : ℝ) :
    u ∈ lineRoots n ε j ↔ (linePoly n (ε * (-1) ^ j) (lineA n j) (lineB n j) 1).eval u = 0 := by
  rw [lineRoots, Multiset.mem_toFinset, mem_roots (linePoly_ne_zero n hn _ _ _ _ one_ne_zero)]
  rfl

theorem ne_zero_of_mem_lineRoots (n : ℕ) (hn : n ≠ 0) (ε : ℝ) (j : ℕ) (u : ℝ)
    (hu : u ∈ lineRoots n ε j) : u ≠ 0 := by
  rintro rfl
  rw [mem_lineRoots n hn, eval_linePoly_zero n hn] at hu
  exact one_ne_zero hu

/-- Node L5: the zero set of `p + conj q` is exactly the union of the line roots. -/
theorem zeroSet_eq (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : ε ≠ 0) :
    zeroSet (pPoly n ε) (qPoly n) = ↑(zeroFinset n ε) := by
  have hn0 : n ≠ 0 := by omega
  ext z
  simp only [zeroSet, Set.mem_ofPred_eq, zeroFinset, Finset.coe_biUnion, Finset.coe_range,
    Set.mem_iUnion, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_Iio]
  constructor
  · intro hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      have h0 := eval_on_line n hn0 ε 0 0
      rw [Complex.ofReal_zero, zero_mul, hz, eval_linePoly_zero n hn0] at h0
      exact one_ne_zero (Complex.ofReal_eq_zero.mp h0.symm)
    have him : (z ^ n).im = 0 := by
      have hp : (pPoly n ε).eval z = ↑ε * z ^ n + (qPoly n).eval z := by simp [pPoly]
      rw [hp, add_assoc, Complex.add_conj] at hz
      have := congrArg Complex.im hz
      simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero,
        Complex.zero_im] at this
      exact (mul_eq_zero.mp this).resolve_left hε
    obtain ⟨j, hj, u, rfl⟩ := exists_line n hn0 z hz0 him
    refine ⟨j, hj, u, ?_, rfl⟩
    rw [mem_lineRoots n hn0]
    rw [eval_on_line n hn0] at hz
    exact_mod_cast hz
  · rintro ⟨j, -, u, hu, rfl⟩
    rw [eval_on_line n hn0, (mem_lineRoots n hn0 ε j u).mp hu, Complex.ofReal_zero]

theorem card_zeroFinset (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) :
    (zeroFinset n ε).card = ∑ j ∈ Finset.range n, (lineRoots n ε j).card := by
  have hn0 : n ≠ 0 := by omega
  rw [zeroFinset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    apply Finset.card_image_of_injective
    intro u u' h
    have := mul_right_cancel₀ (dir_ne_zero n j) h
    exact_mod_cast this
  · intro j hj j' hj' hjj'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u', -, hu'⟩ := Finset.mem_image.mp hz'
    exact hjj' (line_index_eq n hn0 (Finset.mem_coe.mp hj |> Finset.mem_range.mp)
      (Finset.mem_coe.mp hj' |> Finset.mem_range.mp) (ne_zero_of_mem_lineRoots n hn0 ε j u hu)
      hu'.symm)

/-- Node L1: the coefficient `a_j = cos(2θ_j)/2` never vanishes
(`8j + 1 = 2n(2k+1)` is impossible). -/
theorem lineA_ne_zero (n j : ℕ) (hn : n ≠ 0) : lineA n j ≠ 0 := by
  unfold lineA
  intro h
  have hc : Real.cos (2 * ang n j) = 0 := by linarith
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold ang at hk
  have hR : (8 * (j : ℝ) + 1) = 2 * n * (2 * k + 1) := by
    field_simp at hk
    nlinarith [Real.pi_pos]
  have hZ : (8 * (j : ℤ) + 1) = 2 * ((n : ℤ) * (2 * k + 1)) := by
    have : (8 * (j : ℝ) + 1) = 2 * ((n : ℝ) * (2 * k + 1)) := by rw [hR]; ring
    exact_mod_cast this
  generalize (n : ℤ) * (2 * k + 1) = t at hZ
  omega

/-- Node L1: the discriminant of the line quadratic is `b_j² − 4a_j = 2 > 0`. -/
theorem disc_line (n j : ℕ) : 4 * lineA n j * 1 < lineB n j ^ 2 := by
  unfold lineA lineB
  rw [Real.cos_two_mul]
  nlinarith

/-- Nodes L2-L3 on all `n` lines at once: one punctured neighbourhood of `ε = 0` serves
every line. -/
theorem eventually_lines (n : ℕ) (hn : 3 ≤ n) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ j ∈ Finset.range n,
      2 ≤ (lineRoots n ε j).card ∧ (Odd n → 3 ≤ (lineRoots n ε j).card) ∧
      (Even n → ε * (-1) ^ j * lineA n j < 0 → 4 ≤ (lineRoots n ε j).card) := by
  rw [Filter.eventually_all_finset]
  intro j _
  exact line_count n hn (lineA n j) (lineB n j) 1 ((-1) ^ j) (lineA_ne_zero n j (by omega))
    one_pos (disc_line n j) (pow_ne_zero _ (by norm_num))

/-- Assembly of the count: every line has at least two zeros, odd `n` gives three on each line,
and for even `n` each line of a set `G` of good lines (`ε(−1)^j a_j < 0`) gives four. -/
theorem valence_lower (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : ε ≠ 0)
    (hlines : ∀ j ∈ Finset.range n,
      2 ≤ (lineRoots n ε j).card ∧ (Odd n → 3 ≤ (lineRoots n ε j).card) ∧
      (Even n → ε * (-1) ^ j * lineA n j < 0 → 4 ≤ (lineRoots n ε j).card))
    (G : Finset ℕ) (hG : G ⊆ Finset.range n) (hgood : ∀ j ∈ G, ε * (-1) ^ j * lineA n j < 0) :
    (pPoly n ε).natDegree = n ∧ (qPoly n).natDegree = 2 ∧
      (zeroSet (pPoly n ε) (qPoly n)).Finite ∧
      (Odd n → 3 * n ≤ (zeroSet (pPoly n ε) (qPoly n)).ncard) ∧
      (Even n → 2 * n + 2 * G.card ≤ (zeroSet (pPoly n ε) (qPoly n)).ncard) := by
  refine ⟨natDegree_pPoly n hn ε hε, natDegree_qPoly n, ?_, ?_, ?_⟩
  · rw [zeroSet_eq n hn ε hε]; exact Finset.finite_toSet _
  · intro hodd
    rw [zeroSet_eq n hn ε hε, Set.ncard_coe_finset, card_zeroFinset n hn ε]
    have := Finset.card_nsmul_le_sum (Finset.range n) (fun j => (lineRoots n ε j).card) 3
      (fun j hj => (hlines j hj).2.1 hodd)
    simpa [mul_comm] using this
  · intro heven
    rw [zeroSet_eq n hn ε hε, Set.ncard_coe_finset, card_zeroFinset n hn ε,
      ← Finset.sum_sdiff hG]
    have h1 := Finset.card_nsmul_le_sum G (fun j => (lineRoots n ε j).card) 4
      (fun j hj => (hlines j (hG hj)).2.2 heven (hgood j hj))
    have h2 := Finset.card_nsmul_le_sum (Finset.range n \ G) (fun j => (lineRoots n ε j).card) 2
      (fun j hj => (hlines j (Finset.mem_sdiff.mp hj).1).1)
    have h3 := Finset.card_sdiff_add_card_eq_card hG
    simp only [smul_eq_mul, Finset.card_range] at h1 h2 h3
    omega

end WilmshurstColumnTwo
