import ToeplitzSplitting.Main

set_option autoImplicit false

/-!
# The definitions read in other words, and the degenerate cases
-/

namespace ToeplitzSplitting

open Matrix ComplexConjugate

/-- The gap is at least `d` if and only if the values of `c` on the circle lie in a closed half
plane at distance `d` from `0`. -/
theorem le_gap_iff (c : ℤ →₀ ℂ) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) :
    d ≤ gap c r ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, ‖z‖ = r → d ≤ (u * symbol c z).re := by
  constructor
  · intro h
    set K := closure (convexHull ℝ (symbol c '' Metric.sphere 0 r)) with hK
    have hne : K.Nonempty := (hull_nonempty c hr).closure
    have hconv : Convex ℝ K := (convex_convexHull ℝ _).closure
    obtain ⟨v, hv, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex hne
      isClosed_closure.isComplete hconv (0 : ℂ)
    have hinner := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).1 hvmin
    have hdv : d ≤ ‖v‖ := by
      refine h.trans ?_
      rw [gap, ← Metric.infDist_closure]
      simpa using Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) hv
    have hv0 : 0 < ‖v‖ := hd.trans_le hdv
    refine ⟨conj v / (‖v‖ : ℝ), ?_, fun z hz => ?_⟩
    · rw [norm_div, RCLike.norm_conj, norm_ofReal_of_nonneg hv0.le, div_self hv0.ne']
    · have hmem : symbol c z ∈ K :=
        subset_closure (subset_convexHull ℝ _ ⟨z, by simpa using hz, rfl⟩)
      have h1 := hinner _ hmem
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
        Complex.inner] at h1
      rw [mul_comm, mul_div_assoc', Complex.div_ofReal_re, le_div_iff₀ hv0]
      nlinarith
  · rintro ⟨u, hu, h⟩
    refine le_gap hr fun p hp => ?_
    have hconv : Convex ℝ {p : ℂ | d ≤ (u * p).re} := by
      refine convex_halfSpace_ge (f := fun p : ℂ => (u * p).re) ⟨fun x y => ?_, fun a x => ?_⟩ d
      · simp [mul_add]
      · simp only [Complex.real_smul, smul_eq_mul]
        rw [mul_left_comm, Complex.re_ofReal_mul]
    have h1 : convexHull ℝ (symbol c '' Metric.sphere 0 r) ⊆ {p : ℂ | d ≤ (u * p).re} := by
      refine convexHull_min ?_ hconv
      rintro _ ⟨z, hz, rfl⟩
      exact h z (by simpa using hz)
    calc d ≤ (u * p).re := h1 hp
      _ ≤ ‖u * p‖ := Complex.re_le_norm _
      _ = ‖p‖ := by rw [norm_mul, hu, one_mul]

theorem continuousOn_symbol (c : ℤ →₀ ℂ) : ContinuousOn (symbol c) (Metric.sphere 0 1) := by
  unfold symbol Finsupp.sum
  refine continuousOn_finsetSum _ fun m _ => ContinuousOn.mul continuousOn_const ?_
  refine fun z hz => (continuousAt_zpow₀ z m (Or.inl ?_)).continuousWithinAt
  have : ‖z‖ = 1 := by simpa using hz
  rintro rfl
  simp at this

/-- With a positive gap `b(z) = z^κ c(z)` is `z^κ e^{g(z)}` on the unit circle with a continuous
`g`: it has no zero there and its winding number about `0` is `κ`. -/
theorem exists_log (c : ℤ →₀ ℂ) (κ : ℤ) (h : 0 < gap c 1) :
    ∃ g : ℂ → ℂ, ContinuousOn g (Metric.sphere 0 1) ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, symbol (shift κ c) z = z ^ κ * Complex.exp (g z) := by
  obtain ⟨u, hu, hre⟩ := (le_gap_iff c zero_le_one h).1 le_rfl
  have hu0 : u ≠ 0 := by rw [← norm_pos_iff, hu]; exact one_pos
  have hslit : ∀ z ∈ Metric.sphere (0 : ℂ) 1, u * symbol c z ∈ Complex.slitPlane := fun z hz =>
    Complex.mem_slitPlane_iff.2 (Or.inl (h.trans_le (hre z (by simpa using hz))))
  refine ⟨fun z => Complex.log (u * symbol c z) + Complex.log u⁻¹, ?_, fun z hz => ?_⟩
  · exact ((continuousOn_const.mul (continuousOn_symbol c)).clog hslit).add continuousOn_const
  · have hz1 : ‖z‖ = 1 := by simpa using hz
    have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hz1]; exact one_pos
    rw [symbol_shift κ c hz0, Complex.exp_add,
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz)),
      Complex.exp_log (inv_ne_zero hu0)]
    field_simp

/-- An admissible exponent exists whenever the gap is positive. -/
theorem exists_exponent (c : ℤ →₀ ℂ) (h : 0 < gap c 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ γ' : ℝ, |γ'| ≤ γ → 0 < gap c (Real.exp γ') := by
  have hL := offSum_nonneg c
  set s := c.support.sup Int.natAbs + 1
  have hs : ∀ m : ℤ, c m ≠ 0 → m.natAbs ≤ s := fun m hm =>
    (Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 hm)).trans (Nat.le_succ _)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast Nat.succ_pos _
  have hpos : 0 < gap c 1 / (2 * (offSum c + 1)) := by positivity
  refine ⟨Real.log (1 + gap c 1 / (2 * (offSum c + 1))) / s,
    div_pos (Real.log_pos (by linarith)) hs0, fun γ' hγ' => ?_⟩
  exact (half_pos h).trans_le (half_gap_le c (by linarith : offSum c ≤ offSum c + 1) hs hγ')

/-! ## The symbol `b(z) = z^{-1} (1 + z/2) = 1/2 + z^{-1}`: the shift plus one half -/

/-- The Laurent polynomial `1 + z/2`. -/
noncomputable def example₁ : ℤ →₀ ℂ := Finsupp.single 0 1 + Finsupp.single 1 (1 / 2)

theorem symbol_example₁ (z : ℂ) : symbol example₁ z = 1 + z / 2 := by
  rw [example₁, symbol_add]
  simp [symbol]
  ring

/-- The matrix is upper bidiagonal: `1/2` on the diagonal and `1` above it. -/
theorem toeplitz_example₁ (n : ℕ) (i j : Fin n) : toeplitz n (shift (-1) example₁) i j =
    if (j : ℕ) = i then 1 / 2 else if (j : ℕ) = i + 1 then 1 else 0 := by
  rw [toeplitz_apply, shift_apply, example₁, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  split_ifs with h1 h2 h3 h4 <;> first | omega | simp

theorem gap_example₁ {r : ℝ} (h0 : 0 < r) (h2 : r < 2) : gap example₁ r = 1 - r / 2 := by
  refine le_antisymm ?_ ?_
  · have hmem : symbol example₁ (-(r : ℂ)) ∈
        convexHull ℝ (symbol example₁ '' Metric.sphere 0 r) :=
      subset_convexHull ℝ _ ⟨_, by simpa using h0.le, rfl⟩
    refine (gap_le_norm hmem).trans_eq ?_
    rw [symbol_example₁, show (1 : ℂ) + -(r : ℂ) / 2 = ((1 - r / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_ofReal_of_nonneg (by linarith)]
  · refine (le_gap_iff _ h0.le (by linarith)).2 ⟨1, norm_one, fun z hz => ?_⟩
    have h3 : -‖z‖ ≤ z.re := (abs_le.1 (Complex.abs_re_le_norm z)).1
    rw [symbol_example₁, one_mul, Complex.add_re, Complex.one_re,
      show z / 2 = z / ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    linarith

/-- The hypotheses of all items are satisfiable together, with `|κ| = 1` and a nonzero
Toeplitz perturbation. -/
theorem exists_data : ∃ (c : ℤ →₀ ℂ) (κ : ℤ) (s : ℕ) (γ : ℝ) (e : ℤ →₀ ℂ),
    κ.natAbs = 1 ∧ e ≠ 0 ∧ 0 < γ ∧ (κ : ℝ) * γ ≤ 0 ∧ 0 < gap c 1 ∧ 0 < gap c (Real.exp γ) ∧
      (∀ m : ℤ, c m ≠ 0 → m.natAbs ≤ s) ∧
      Real.exp (-((κ : ℝ) * γ)) * supNorm e (Real.exp γ) < gap c (Real.exp γ) := by
  have hγ : Real.exp (Real.log (3 / 2)) = 3 / 2 := Real.exp_log (by norm_num)
  have hg : gap example₁ (3 / 2) = 1 / 4 := by
    rw [gap_example₁ (by norm_num) (by norm_num)]; norm_num
  have he : supNorm (Finsupp.single 0 (1 / 8)) (3 / 2) ≤ 1 / 8 :=
    supNorm_le (by norm_num) fun z _ => by simp [symbol]
  refine ⟨example₁, -1, 1, Real.log (3 / 2), Finsupp.single 0 (1 / 8), rfl, ?_,
    Real.log_pos (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · have := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)
    push_cast
    linarith
  · rw [gap_example₁ one_pos one_lt_two]; norm_num
  · rw [hγ, hg]; norm_num
  · intro m hm
    rw [example₁, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at hm
    by_contra! h
    apply hm
    rw [if_neg (by omega), if_neg (by omega), add_zero]
  · rw [show -(((-1 : ℤ) : ℝ) * Real.log (3 / 2)) = Real.log (3 / 2) by push_cast; ring, hγ, hg]
    linarith

/-- The hypotheses of every item of `Statement`, in order, with one object for all of them. -/
theorem statement_witness : ∃ (c : ℤ →₀ ℂ) (κ : ℤ) (n : ℕ),
    (∃ (i : ℕ) (_ : i + κ.natAbs < n), True) ∧
    (∃ (γ : ℝ) (_ : (κ : ℝ) * γ ≤ 0) (_ : 0 < gap c (Real.exp γ)) (i : ℕ)
      (_ : n ≤ i + κ.natAbs), True) ∧
    (∃ (_ : 0 < gap c 1) (s : ℕ) (_ : ∀ m : ℤ, c m ≠ 0 → m.natAbs ≤ s) (i : ℕ)
      (_ : n ≤ i + κ.natAbs), True) ∧
    (∃ _ : Matrix (Fin n) (Fin n) ℂ, (∃ (i : ℕ) (_ : i + κ.natAbs < n), True) ∧
      ∃ (γ : ℝ) (_ : (κ : ℝ) * γ ≤ 0) (_ : 0 < gap c (Real.exp γ)) (i : ℕ)
        (_ : n ≤ i + κ.natAbs), True) ∧
    ∃ e : ℤ →₀ ℂ, (∃ (i : ℕ) (_ : i + κ.natAbs < n), True) ∧
      ∃ (γ : ℝ) (_ : (κ : ℝ) * γ ≤ 0)
        (_ : Real.exp (-((κ : ℝ) * γ)) * supNorm e (Real.exp γ) < gap c (Real.exp γ)) (i : ℕ)
        (_ : n ≤ i + κ.natAbs), True := by
  obtain ⟨c, κ, s, γ, e, hκ, -, -, hγ, h1, h2, hs, he⟩ := exists_data
  have ha : 0 + κ.natAbs < 2 := by omega
  have hb : 2 ≤ 1 + κ.natAbs := by omega
  exact ⟨c, κ, 2, ⟨0, ha, trivial⟩, ⟨γ, hγ, h2, 1, hb, trivial⟩, ⟨h1, s, hs, 1, hb, trivial⟩,
    ⟨1, ⟨0, ha, trivial⟩, γ, hγ, h2, 1, hb, trivial⟩, e, ⟨0, ha, trivial⟩, γ, hγ, he, 1, hb,
    trivial⟩

/-- The bound of item 2 for the bidiagonal matrix, with any ratio `1 < r < 2`. -/
theorem sv_example₁_le {n : ℕ} {r : ℝ} (h1 : 1 < r) (h2 : r < 2) (hn : 1 ≤ n) :
    sv (toeplitz n (shift (-1) example₁)) (n - 1) ≤
      supNorm example₁ 1 ^ 2 / (1 - r / 2) * r ^ (-(n : ℤ)) ∧
    ∀ i, i + 1 < n → 1 / 2 ≤ sv (toeplitz n (shift (-1) example₁)) i := by
  have hg := gap_example₁ (by linarith) h2
  refine ⟨?_, fun i hi => ?_⟩
  · have h := sv_neg_le example₁ (n := n) (k := 1) (i := n - 1) h1.le (by rw [hg]; linarith)
      (by omega)
    rw [hg] at h
    simpa using h
  · have h := gap_le_sv example₁ (-1) (n := n) (i := i) (by simpa using hi)
    rw [gap_example₁ one_pos one_lt_two] at h
    linarith

/-! ## Degenerate cases -/

theorem gap_zero : gap 0 1 = 0 := by
  refine le_antisymm ?_ (gap_nonneg _ _)
  have h : symbol 0 1 ∈ convexHull ℝ (symbol 0 '' Metric.sphere 0 1) :=
    subset_convexHull ℝ _ ⟨1, by simp, rfl⟩
  simpa [symbol] using gap_le_norm h

/-- For `κ = 0` every singular value is at least the gap; the matrix is invertible if the gap is
positive. -/
theorem gap_le_sv_of_index_zero (c : ℤ →₀ ℂ) {n i : ℕ} (hi : i < n) :
    gap c 1 ≤ sv (toeplitz n (shift 0 c)) i := gap_le_sv c 0 (by simpa using hi)

/-- For the constant symbol `c = 1` both bounds are exact: the first `n - k` singular values of
`T_n(z^{-k})` are `1 = gap c 1`, the last `k` are `0`, and the bounds of item 2 tend to `0` as
`γ → ∞`. -/
theorem sv_shift_one {n k i : ℕ} (hk : k ≤ n) :
    (i + k < n → sv (toeplitz n (shift (-k) (Finsupp.single 0 1))) i = 1) ∧
    (n ≤ i + k → sv (toeplitz n (shift (-k) (Finsupp.single 0 1))) i = 0) := by
  have hsym : ∀ z, symbol (Finsupp.single 0 1) z = 1 := fun z => by simp [symbol]
  have hsup : supNorm (Finsupp.single 0 1) 1 ≤ 1 :=
    supNorm_le zero_le_one fun z _ => by rw [hsym, norm_one]
  have hgap : ∀ r : ℝ, 0 ≤ r → 1 ≤ gap (Finsupp.single 0 1) r := fun r hr =>
    (le_gap_iff _ hr one_pos).2 ⟨1, norm_one, fun z _ => by rw [hsym]; simp⟩
  refine ⟨fun hi => le_antisymm ?_ ((hgap 1 zero_le_one).trans (gap_le_sv_neg _ hi)),
    fun hi => le_antisymm ?_ (sv_nonneg _ _)⟩
  · refine singularValues_le _ ⊤ zero_le_one (by simp) fun x _ => ?_
    have h2 := (norm_hi_le _ _ (toeplitz_hi_ext (Finsupp.single 0 1) (k := k) x)).trans
      (norm_toeplitz_apply_le _ _)
    rw [norm_ext] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hsup (norm_nonneg _))
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set r := 1 + ε⁻¹
    have hr : 1 ≤ r := by have := inv_pos.2 hε; simp only [r]; linarith
    have hr0 : 0 < r := one_pos.trans_le hr
    have hg := hgap r hr0.le
    refine (sv_neg_le (Finsupp.single 0 1) hr (one_pos.trans_le hg) hi).trans ?_
    have h1 : supNorm (Finsupp.single 0 1) 1 ^ 2 / gap (Finsupp.single 0 1) r ≤ 1 := by
      rw [div_le_one (one_pos.trans_le hg)]
      have := supNorm_nonneg (Finsupp.single 0 1) 1
      nlinarith
    have h2 : r ^ (-((n : ℤ) + 1 - k)) ≤ r ^ (-1 : ℤ) := zpow_le_zpow_right₀ hr (by omega)
    have h3 : r ^ (-1 : ℤ) ≤ ε := by
      rw [_root_.zpow_neg_one]
      refine inv_le_of_inv_le₀ hε ?_
      simp only [r]; linarith
    calc _ ≤ 1 * r ^ (-((n : ℤ) + 1 - k)) := by gcongr
      _ ≤ 0 + ε := by linarith

end ToeplitzSplitting
