import ToeplitzSplitting.Statement

set_option autoImplicit false

/-!
# Symbols, and the two estimates of a Toeplitz matrix by its symbol

The bilinear form of `T_N(c)` is an average over the roots of unity of a high order. Hence
`‖T_N(c) x‖ ≤ ‖c‖_∞ ‖x‖`, and the numerical range of `T_N(c)` lies in the convex hull of `c(𝕋)`.
-/

namespace ToeplitzSplitting

open Matrix ComplexConjugate Pointwise

theorem shift_apply (κ : ℤ) (c : ℤ →₀ ℂ) (m : ℤ) : shift κ c m = c (m - κ) := by
  simp [shift, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

theorem toeplitz_apply (n : ℕ) (c : ℤ →₀ ℂ) (i j : Fin n) :
    toeplitz n c i j = c ((i : ℤ) - (j : ℤ)) := rfl

theorem toE_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n))
    (i : Fin m) : toEuclideanLin A x i = ∑ j, A i j * x j := rfl

theorem symbol_eq_sum {c : ℤ →₀ ℂ} {S : Finset ℤ} (hS : c.support ⊆ S) (z : ℂ) :
    symbol c z = ∑ m ∈ S, c m * z ^ m :=
  Finsupp.sum_of_support_subset c hS _ (by simp)

theorem symbol_add (c e : ℤ →₀ ℂ) (z : ℂ) : symbol (c + e) z = symbol c z + symbol e z :=
  Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem symbol_shift (κ : ℤ) (c : ℤ →₀ ℂ) {z : ℂ} (hz : z ≠ 0) :
    symbol (shift κ c) z = z ^ κ * symbol c z := by
  rw [symbol, shift, Finsupp.sum_equivMapDomain, symbol, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [Equiv.coe_addRight, zpow_add₀ hz]
  ring

theorem norm_symbol_le_sum (c : ℤ →₀ ℂ) {r : ℝ} {z : ℂ} (hz : ‖z‖ = r) :
    ‖symbol c z‖ ≤ ∑ m ∈ c.support, ‖c m‖ * r ^ m := by
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  rw [norm_mul, norm_zpow, hz]

theorem norm_symbol_le (c : ℤ →₀ ℂ) {r : ℝ} {z : ℂ} (hz : ‖z‖ = r) :
    ‖symbol c z‖ ≤ supNorm c r := by
  refine le_csSup ⟨∑ m ∈ c.support, ‖c m‖ * r ^ m, ?_⟩ ⟨z, by simpa using hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact norm_symbol_le_sum c (by simpa using hw)

theorem norm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

theorem supNorm_nonneg (c : ℤ →₀ ℂ) (r : ℝ) : 0 ≤ supNorm c r :=
  Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)

theorem supNorm_le {c : ℤ →₀ ℂ} {r K : ℝ} (hr : 0 ≤ r) (h : ∀ z : ℂ, ‖z‖ = r → ‖symbol c z‖ ≤ K) :
    supNorm c r ≤ K := by
  refine csSup_le ⟨_, (r : ℂ), by simpa using norm_ofReal_of_nonneg hr, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z (by simpa using hz)

theorem gap_nonneg (c : ℤ →₀ ℂ) (r : ℝ) : 0 ≤ gap c r := Metric.infDist_nonneg

/-- The gap is at most the norm of any point of the convex hull. -/
theorem gap_le_norm {c : ℤ →₀ ℂ} {r : ℝ} {p : ℂ}
    (hp : p ∈ convexHull ℝ (symbol c '' Metric.sphere 0 r)) : gap c r ≤ ‖p‖ := by
  simpa [gap] using Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) hp

theorem hull_nonempty (c : ℤ →₀ ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (convexHull ℝ (symbol c '' Metric.sphere 0 r)).Nonempty :=
  (Set.Nonempty.image _ ⟨(r : ℂ), by simpa using norm_ofReal_of_nonneg hr⟩).convexHull

theorem le_gap {c : ℤ →₀ ℂ} {r d : ℝ} (hr : 0 ≤ r)
    (h : ∀ p ∈ convexHull ℝ (symbol c '' Metric.sphere 0 r), d ≤ ‖p‖) : d ≤ gap c r :=
  (Metric.le_infDist (hull_nonempty c hr)).2 fun p hp => by simpa [dist_eq_norm] using h p hp

/-- The gap moves by at most the change of the symbol. -/
theorem gap_le_add {c c' : ℤ →₀ ℂ} {r r' δ : ℝ} (hr : 0 ≤ r) (φ : ℂ → ℂ)
    (hφ : ∀ z : ℂ, ‖z‖ = r → ‖φ z‖ = r')
    (h : ∀ z : ℂ, ‖z‖ = r → ‖symbol c z - symbol c' (φ z)‖ ≤ δ) : gap c' r' ≤ gap c r + δ := by
  have hsub : convexHull ℝ (symbol c '' Metric.sphere 0 r) ⊆
      convexHull ℝ (symbol c' '' Metric.sphere 0 r') + Metric.closedBall (0 : ℂ) δ := by
    refine convexHull_min ?_ ((convex_convexHull ℝ _).add (convex_closedBall 0 δ))
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ = r := by simpa using hz
    refine Set.mem_add.2 ⟨symbol c' (φ z), subset_convexHull ℝ _ ⟨φ z, ?_, rfl⟩,
      symbol c z - symbol c' (φ z), ?_, by ring⟩
    · simpa using hφ z hz'
    · simpa using h z hz'
  rw [← sub_le_iff_le_add]
  refine le_gap hr fun p hp => ?_
  obtain ⟨q, hq, e, he, rfl⟩ := Set.mem_add.1 (hsub hp)
  have h1 := gap_le_norm hq
  have h2 : ‖e‖ ≤ δ := by simpa using he
  have h3 : ‖q‖ ≤ ‖q + e‖ + ‖e‖ := by simpa using norm_sub_le (q + e) e
  linarith

/-! ## Averages over roots of unity -/

theorem sum_zpow_root {L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L) {a : ℤ} (ha : a.natAbs < L) :
    ∑ q : Fin L, (ζ ^ (q : ℕ)) ^ a = if a = 0 then (L : ℂ) else 0 := by
  split_ifs with h0
  · simp [h0]
  · have hne : ζ ^ a ≠ 1 := fun h => by
      have := (hζ.zpow_eq_one_iff_dvd a).1 h
      exact h0 (Int.eq_zero_of_abs_lt_dvd this (by rw [Int.abs_eq_natAbs]; exact_mod_cast ha))
    have h1 : ∀ q : Fin L, (ζ ^ (q : ℕ)) ^ a = (ζ ^ a) ^ (q : ℕ) := fun q => by
      rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
    simp_rw [h1]
    rw [Fin.sum_univ_eq_sum_range (fun q => (ζ ^ a) ^ q) L, geom_sum_eq hne]
    have : (ζ ^ a) ^ L = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        hζ.pow_eq_one, _root_.one_zpow]
    rw [this, sub_self, zero_div]

/-- A coefficient is the average of the symbol against a power of the root. -/
theorem coeff_eq_avg {c : ℤ →₀ ℂ} {L : ℕ} (hL : 0 < L) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L) {p : ℤ}
    (hp : ∀ m ∈ c.support, (m - p).natAbs < L) :
    c p = (L : ℂ)⁻¹ * ∑ q : Fin L, symbol c (ζ ^ (q : ℕ)) * (ζ ^ (q : ℕ)) ^ (-p) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hL.ne'
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 : ∑ q : Fin L, symbol c (ζ ^ (q : ℕ)) * (ζ ^ (q : ℕ)) ^ (-p) =
      ∑ m ∈ c.support, c m * ∑ q : Fin L, (ζ ^ (q : ℕ)) ^ (m - p) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [symbol, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sub_eq_add_neg, zpow_add₀ (pow_ne_zero _ hζ0)]
    ring
  have h2 : ∑ m ∈ c.support, c m * ∑ q : Fin L, (ζ ^ (q : ℕ)) ^ (m - p) =
      ∑ m ∈ c.support, if m = p then c p * L else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [sum_zpow_root hζ (hp m hm)]
    by_cases h : m = p
    · simp [h]
    · simp [h, sub_eq_zero]
  rw [h1, h2, Finset.sum_ite_eq']
  split_ifs with h
  · field_simp
  · simp [Finsupp.notMem_support_iff.1 h]

/-- The value of the polynomial with coefficients `x` at the point `w`. -/
noncomputable def hat {N : ℕ} (w : ℂ) (x : Fin N → ℂ) : ℂ := ∑ j : Fin N, w ^ (j : ℕ) * x j

/-- The bilinear form of a Toeplitz matrix is an average of the symbol over roots of unity; the
roots depend on the symbol and the order only. -/
theorem exists_average (c : ℤ →₀ ℂ) (N : ℕ) : ∃ L : ℕ, 0 < L ∧ ∃ w : Fin L → ℂ, (∀ q, ‖w q‖ = 1) ∧
    (∀ x y : EuclideanSpace ℂ (Fin N), inner ℂ y (toEuclideanLin (toeplitz N c) x) =
      (L : ℂ)⁻¹ * ∑ q, symbol c (w q) * (conj (hat (w q) y) * hat (w q) x)) ∧
    (∀ x y : EuclideanSpace ℂ (Fin N), inner ℂ y x =
      (L : ℂ)⁻¹ * ∑ q, (conj (hat (w q) y) * hat (w q) x)) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∀ m ∈ c.support, m.natAbs ≤ s :=
    ⟨c.support.sup Int.natAbs, fun m hm => Finset.le_sup (f := Int.natAbs) hm⟩
  set L := s + N + 1 with hLdef
  have hL : 0 < L := by omega
  have hζ := Complex.isPrimitiveRoot_exp L hL.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / L)
  have hnorm : ∀ q : Fin L, ‖ζ ^ (q : ℕ)‖ = 1 := fun q => by
    rw [norm_pow, hζ.norm'_eq_one hL.ne', one_pow]
  have key : ∀ (a : ℤ →₀ ℂ), (∀ m ∈ a.support, m.natAbs ≤ s) →
      ∀ x y : EuclideanSpace ℂ (Fin N), inner ℂ y (toEuclideanLin (toeplitz N a) x) =
      (L : ℂ)⁻¹ * ∑ q : Fin L, symbol a (ζ ^ (q : ℕ)) *
        (conj (hat (ζ ^ (q : ℕ)) y) * hat (ζ ^ (q : ℕ)) x) := by
    intro a ha x y
    have h1 : inner ℂ y (toEuclideanLin (toeplitz N a) x) =
        ∑ i : Fin N, ∑ j : Fin N, a ((i : ℤ) - (j : ℤ)) * (conj (y i) * x j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.inner_apply, toE_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [toeplitz_apply]
      ring
    have h2 : ∀ i j : Fin N, a ((i : ℤ) - (j : ℤ)) = (L : ℂ)⁻¹ * ∑ q : Fin L,
        symbol a (ζ ^ (q : ℕ)) * (ζ ^ (q : ℕ)) ^ (-((i : ℤ) - (j : ℤ))) := fun i j =>
      coeff_eq_avg hL hζ (fun m hm => by have := ha m hm; omega)
    have h3 : ∀ (q : Fin L) (i j : Fin N), (ζ ^ (q : ℕ)) ^ (-((i : ℤ) - (j : ℤ))) =
        conj ((ζ ^ (q : ℕ)) ^ (i : ℕ)) * (ζ ^ (q : ℕ)) ^ (j : ℕ) := fun q i j => by
      have h0 : ζ ^ (q : ℕ) ≠ 0 := by
        rw [← norm_pos_iff, hnorm q]; exact one_pos
      rw [← Complex.inv_eq_conj (by rw [norm_pow, hnorm q, one_pow]), neg_sub, zpow_sub₀ h0,
        zpow_natCast, zpow_natCast, div_eq_inv_mul]
    rw [h1]
    simp_rw [h2, h3, hat, map_sum, map_mul, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨L, hL, fun q => ζ ^ (q : ℕ), hnorm, key c hs, fun x y => ?_⟩
  have h1 := key (Finsupp.single 0 1) (fun m hm => by
    have : m = 0 := by simpa using Finsupp.support_single_subset hm
    simp [this]) x y
  have h2 : toeplitz N (Finsupp.single 0 1) = 1 := by
    ext i j
    simp only [toeplitz_apply, Finsupp.single_apply, Matrix.one_apply, Fin.ext_iff]
    congr 1
    simp only [eq_iff_iff]
    omega
  have h3 : ∀ z, symbol (Finsupp.single 0 1) z = 1 := fun z => by simp [symbol]
  have h4 : toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℂ) x = x := by
    ext i
    simp
  rw [h2, h4] at h1
  simpa [h3] using h1

theorem norm_toeplitz_apply_le (c : ℤ →₀ ℂ) {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    ‖toEuclideanLin (toeplitz N c) x‖ ≤ supNorm c 1 * ‖x‖ := by
  obtain ⟨L, hL, w, hw, h1, h2⟩ := exists_average c N
  set y := toEuclideanLin (toeplitz N c) x
  have hL' : (0 : ℝ) < (L : ℝ)⁻¹ := by positivity
  have hP : ∀ v : EuclideanSpace ℂ (Fin N), ‖v‖ ^ 2 = (L : ℝ)⁻¹ * ∑ q, ‖hat (w q) v‖ ^ 2 := by
    intro v
    have h := congrArg Complex.re (h2 v v)
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h
    rw [h, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, RCLike.re_eq_complex_re,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h3 : ‖y‖ ^ 2 ≤ (L : ℝ)⁻¹ * ∑ q, supNorm c 1 * (‖hat (w q) y‖ * ‖hat (w q) x‖) := by
    have h := congrArg norm (h1 x y)
    rw [show inner ℂ y (toEuclideanLin (toeplitz N c) x) = inner ℂ y y from rfl,
      inner_self_eq_norm_sq_to_K, norm_mul, norm_inv, Complex.norm_natCast] at h
    simp only [Complex.coe_algebraMap, norm_pow, Complex.norm_real, norm_norm] at h
    rw [h]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun q _ => ?_)) hL'.le
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (norm_symbol_le c (hw q)) (by positivity)
  have hK := supNorm_nonneg c 1
  have h4 : ((L : ℝ)⁻¹ * ∑ q, ‖hat (w q) y‖ * ‖hat (w q) x‖) ^ 2 ≤ (‖y‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, hP y, hP x]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q => ‖hat (w q) y‖)
      (fun q => ‖hat (w q) x‖)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (L : ℝ)⁻¹ ^ 2)]
  have h5 := abs_le_of_sq_le_sq h4 (by positivity)
  rw [← Finset.mul_sum] at h3
  have h6 : ‖y‖ * ‖y‖ ≤ ‖y‖ * (supNorm c 1 * ‖x‖) := by
    nlinarith [(abs_le.1 h5).2]
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left h6 h0

/-- The numerical range of `T_N(c)` lies in the convex hull of `c(𝕋)`. -/
theorem gap_mul_norm_le (c : ℤ →₀ ℂ) {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    gap c 1 * ‖x‖ ≤ ‖toEuclideanLin (toeplitz N c) x‖ := by
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  obtain ⟨L, hL, w, hw, h1, h2⟩ := exists_average c N
  have hL' : (0 : ℝ) < (L : ℝ)⁻¹ := by positivity
  have hP : ‖x‖ ^ 2 = (L : ℝ)⁻¹ * ∑ q, ‖hat (w q) x‖ ^ 2 := by
    have h := congrArg Complex.re (h2 x x)
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h
    rw [h, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, RCLike.re_eq_complex_re,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hmem : ∑ q, ((L : ℝ)⁻¹ * ‖hat (w q) x‖ ^ 2 / ‖x‖ ^ 2) • symbol c (w q) ∈
      convexHull ℝ (symbol c '' Metric.sphere 0 1) := by
    refine (convex_convexHull ℝ _).sum_mem (fun q _ => by positivity) ?_
      fun q _ => subset_convexHull ℝ _ ⟨w q, by simpa using hw q, rfl⟩
    rw [← Finset.sum_div, ← Finset.mul_sum, ← hP, div_self (by positivity)]
  have h3 := gap_le_norm hmem
  have h4 : inner ℂ x (toEuclideanLin (toeplitz N c) x) = ((‖x‖ ^ 2 : ℝ) : ℂ) *
      ∑ q, ((L : ℝ)⁻¹ * ‖hat (w q) x‖ ^ 2 / ‖x‖ ^ 2) • symbol c (w q) := by
    rw [h1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.real_smul]
    have : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    push_cast
    field_simp
  have h5 : ‖x‖ ^ 2 * gap c 1 ≤ ‖x‖ * ‖toEuclideanLin (toeplitz N c) x‖ := by
    refine le_trans ?_ (norm_inner_le_norm (𝕜 := ℂ) x _)
    rw [h4, norm_mul, norm_ofReal_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine le_of_mul_le_mul_left ?_ h0
  linarith [h5, sq ‖x‖, mul_assoc ‖x‖ ‖x‖ (gap c 1), mul_comm (gap c 1) ‖x‖]

/-! ## Change of the radius -/

/-- The Laurent polynomial `c(r z)`. -/
noncomputable def dil (r : ℝ) (c : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  Finsupp.onFinset c.support (fun m => c m * (r : ℂ) ^ m) fun m h => by
    rw [Finsupp.mem_support_iff]; exact left_ne_zero_of_mul h

theorem dil_apply (r : ℝ) (c : ℤ →₀ ℂ) (m : ℤ) : dil r c m = c m * (r : ℂ) ^ m := rfl

theorem symbol_dil (r : ℝ) (c : ℤ →₀ ℂ) (z : ℂ) : symbol (dil r c) z = symbol c (r * z) := by
  rw [symbol_eq_sum (c := dil r c) (S := c.support) Finsupp.support_onFinset_subset,
    symbol_eq_sum (S := c.support) subset_rfl]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [dil_apply, mul_zpow, mul_assoc]

theorem gap_dil {r : ℝ} (hr : 0 < r) (c : ℤ →₀ ℂ) : gap (dil r c) 1 = gap c r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have : symbol (dil r c) '' Metric.sphere 0 1 = symbol c '' Metric.sphere 0 r := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨r * z, ?_, (symbol_dil r c z).symm⟩
      have hz' : ‖z‖ = 1 := by simpa using hz
      simpa [hz'] using hr.le
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(r : ℂ)⁻¹ * z, ?_, ?_⟩
      · have hz' : ‖z‖ = r := by simpa using hz
        simp [hz', abs_of_pos hr, hr.ne']
      · rw [symbol_dil, mul_inv_cancel_left₀ hr']
  rw [gap, this, gap]

theorem toeplitz_dil_apply {r : ℝ} (hr : 0 < r) (c : ℤ →₀ ℂ) {N : ℕ}
    (y w : EuclideanSpace ℂ (Fin N)) (hw : ∀ j, w j = (r : ℂ) ^ (j : ℕ) * y j) (i : Fin N) :
    toEuclideanLin (toeplitz N (dil r c)) w i =
      (r : ℂ) ^ (i : ℕ) * toEuclideanLin (toeplitz N c) y i := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [toE_apply, toE_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw, toeplitz_apply, toeplitz_apply, dil_apply, zpow_sub₀ hr', zpow_natCast, zpow_natCast]
  have : (r : ℂ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hr'
  field_simp

/-! ## Reversal -/

/-- The Laurent polynomial `c(1/z)`. -/
def flip (c : ℤ →₀ ℂ) : ℤ →₀ ℂ := c.equivMapDomain (Equiv.neg ℤ)

theorem flip_apply (c : ℤ →₀ ℂ) (m : ℤ) : flip c m = c (-m) := by
  simp [flip, Finsupp.equivMapDomain_apply]

theorem flip_shift (κ : ℤ) (c : ℤ →₀ ℂ) : flip (shift κ c) = shift (-κ) (flip c) := by
  ext m
  rw [flip_apply, shift_apply, shift_apply, flip_apply]
  congr 1
  ring

theorem symbol_flip (c : ℤ →₀ ℂ) (z : ℂ) : symbol (flip c) z = symbol c z⁻¹ := by
  rw [symbol, flip, Finsupp.sum_equivMapDomain, symbol]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [Equiv.neg_apply, _root_.zpow_neg, _root_.inv_zpow]

theorem gap_flip {r : ℝ} (hr : 0 < r) (c : ℤ →₀ ℂ) : gap (flip c) r = gap c r⁻¹ := by
  refine le_antisymm ?_ ?_
  · simpa using gap_le_add (c := c) (c' := flip c) (r := r⁻¹) (r' := r) (δ := 0) (by positivity)
      (fun z => z⁻¹) (fun z hz => by simp [hz]) (fun z _ => by simp [symbol_flip])
  · simpa using gap_le_add (c := flip c) (c' := c) (r := r) (r' := r⁻¹) (δ := 0) hr.le
      (fun z => z⁻¹) (fun z hz => by simp [hz]) (fun z _ => by simp [symbol_flip])

theorem supNorm_flip (c : ℤ →₀ ℂ) : supNorm (flip c) 1 ≤ supNorm c 1 :=
  supNorm_le zero_le_one fun z hz => by
    rw [symbol_flip]; exact norm_symbol_le c (by simp [hz])

end ToeplitzSplitting
