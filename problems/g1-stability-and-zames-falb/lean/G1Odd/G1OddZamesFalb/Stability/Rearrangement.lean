import G1OddZamesFalb.Stability.Defs
import G1OddZamesFalb.ZF.Frequencies

set_option autoImplicit false

/-!
# The odd rearrangement inequality on a finite window

For an odd nondecreasing `φ`, every finite window `W ⊆ ℤ`, every signal `x` and every real
sequence `h` with `∑_j |h_j| ≤ 1`,

`∑_{t ∈ W} φ(x_t) (x_t - ∑_{s ∈ W} h_{t-s} x_s) ≥ 0`

(`odd_rearrangement`), and for `x` supported in `W` the inner sum is `∑_j h_j x_{t-j}`
(`odd_zames_falb_window`). This is the time-domain inequality behind the sufficiency of odd
Zames-Falb multipliers (S. Wang, J. Carrasco, W. P. Heath, arXiv:1704.02484v2, Theorem II.8,
discrete time, odd nonlinearity); the proof here is our own and needs neither `h_0 = 0` nor a
strict bound on `∑_j |h_j|`.

The slope-restricted form (`odd_rearrangement_slope`, `odd_zames_falb_window_slope`) is the one the
loop transform uses: for an odd `φ ∈ Δ₁(0, κ)`, `κ > 0`, the pair `y = φ(v)`,
`x = v - φ(v)/κ` satisfies the same inequality.

Proof. Two scalar facts and one counting step.

* (Potential.) `F(v) = ∫_0^v φ` is even, and `F(b) - F(a) ≥ φ(a) (b - a) + (φ(b) - φ(a))²/(2κ)`
  for `φ ∈ Δ₁(0, κ)` (`prim_key`): on `[a, b]` the function `φ` lies above `φ(a)` and above the
  line `φ(b) - κ (b - u)`; the two lower bounds meet at `m = b - (φ(b) - φ(a))/κ`. With
  `X(v) = v - φ(v)/κ` and `P(v) = F(v) - φ(v)²/(2κ)` this reads
  `φ(p) (X(r) - X(p)) ≤ P(r) - P(p)` (`two_point`), and oddness gives
  `|φ(p) X(r)| ≤ P(r) + (φ(p) X(p) - P(p))`, `0 ≤ P(p) ≤ φ(p) X(p)`.
* (Counting.) A kernel `K` on `W` with every row and every column of `|K|` summing to at most `1`
  gives `∑_{t,s} K_{ts} Y_t X_s ≤ ∑_t Y_t X_t` from the pair bound
  (`window_rearrangement`); for `K_{ts} = h_{t-s}` both sums are at most `∑_j |h_j|`.
-/

namespace G1OddZamesFalb

open G1AbsStability intervalIntegral

/-! ### The counting step -/

/-- A kernel whose rows and columns have absolute sums at most `1`, against pairs with a
potential. -/
theorem window_rearrangement {ι : Type*} (W : Finset ι) (X Y P : ι → ℝ) (K : ι → ι → ℝ)
    (hP0 : ∀ t ∈ W, 0 ≤ P t) (hPle : ∀ t ∈ W, P t ≤ Y t * X t)
    (hpair : ∀ t ∈ W, ∀ s ∈ W, |Y t * X s| ≤ P s + (Y t * X t - P t))
    (hrow : ∀ t ∈ W, ∑ s ∈ W, |K t s| ≤ 1) (hcol : ∀ s ∈ W, ∑ t ∈ W, |K t s| ≤ 1) :
    ∑ t ∈ W, ∑ s ∈ W, K t s * (Y t * X s) ≤ ∑ t ∈ W, Y t * X t := by
  have h1 : ∑ t ∈ W, ∑ s ∈ W, K t s * (Y t * X s) ≤
      ∑ t ∈ W, ∑ s ∈ W, (|K t s| * P s + |K t s| * (Y t * X t - P t)) := by
    refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun s hs => ?_
    calc K t s * (Y t * X s) ≤ |K t s * (Y t * X s)| := le_abs_self _
      _ = |K t s| * |Y t * X s| := abs_mul _ _
      _ ≤ |K t s| * (P s + (Y t * X t - P t)) :=
          mul_le_mul_of_nonneg_left (hpair t ht s hs) (abs_nonneg _)
      _ = |K t s| * P s + |K t s| * (Y t * X t - P t) := by ring
  have h2 : ∑ t ∈ W, ∑ s ∈ W, (|K t s| * P s + |K t s| * (Y t * X t - P t)) =
      ∑ s ∈ W, (∑ t ∈ W, |K t s|) * P s +
        ∑ t ∈ W, (∑ s ∈ W, |K t s|) * (Y t * X t - P t) := by
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h3 : ∑ s ∈ W, (∑ t ∈ W, |K t s|) * P s ≤ ∑ s ∈ W, P s :=
    Finset.sum_le_sum fun s hs => mul_le_of_le_one_left (hP0 s hs) (hcol s hs)
  have h4 : ∑ t ∈ W, (∑ s ∈ W, |K t s|) * (Y t * X t - P t) ≤ ∑ t ∈ W, (Y t * X t - P t) :=
    Finset.sum_le_sum fun t ht =>
      mul_le_of_le_one_left (by linarith [hPle t ht]) (hrow t ht)
  have h5 : ∑ s ∈ W, P s + ∑ t ∈ W, (Y t * X t - P t) = ∑ t ∈ W, Y t * X t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-! ### The potential -/

/-- `F(v) = ∫_0^v φ`. -/
noncomputable def prim (φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..v, φ u

theorem slopeRestricted_monotone {κ : ℝ} {φ : ℝ → ℝ} (h : SlopeRestricted κ φ) : Monotone φ := by
  intro a b hab
  rcases hab.lt_or_eq with h' | h'
  · linarith [(h.2 a b h').1]
  · rw [h']

theorem prim_zero (φ : ℝ → ℝ) : prim φ 0 = 0 := integral_same

theorem prim_sub {φ : ℝ → ℝ} (hm : Monotone φ) (a b : ℝ) :
    prim φ b - prim φ a = ∫ u in a..b, φ u :=
  integral_interval_sub_left (hm.intervalIntegrable (μ := MeasureTheory.volume))
    (hm.intervalIntegrable (μ := MeasureTheory.volume))

/-- `F` is even for odd `φ`. -/
theorem prim_neg {φ : ℝ → ℝ} (ho : IsOddFun φ) (v : ℝ) : prim φ (-v) = prim φ v := by
  unfold prim
  have h1 : ∫ u in (0 : ℝ)..v, φ (-u) = ∫ u in -v..-0, φ u := integral_comp_neg _
  have h2 : ∫ u in (0 : ℝ)..v, φ (-u) = -∫ u in (0 : ℝ)..v, φ u := by
    rw [show (fun u => φ (-u)) = fun u => -φ u from funext ho]
    exact integral_neg
  have h3 : ∫ u in -v..(0 : ℝ), φ u = -∫ u in (0 : ℝ)..-v, φ u := integral_symm _ _
  rw [neg_zero] at h1
  linarith

/-- `F(b) - F(a) ≥ φ(a) (b - a)` for nondecreasing `φ`. -/
theorem prim_lower_mono {φ : ℝ → ℝ} (hm : Monotone φ) (a b : ℝ) :
    φ a * (b - a) ≤ prim φ b - prim φ a := by
  rw [prim_sub hm]
  rcases le_total a b with hab | hab
  · have i := integral_mono_on (μ := MeasureTheory.volume) hab intervalIntegrable_const
      hm.intervalIntegrable
      fun u hu => hm hu.1
    rw [integral_const, smul_eq_mul] at i
    linarith
  · have i := integral_mono_on (μ := MeasureTheory.volume) hab hm.intervalIntegrable
      intervalIntegrable_const
      fun u hu => hm hu.2
    rw [integral_const, smul_eq_mul] at i
    rw [integral_symm]
    linarith

theorem integral_affine (c k m b : ℝ) :
    ∫ u in m..b, (c - k * (b - u)) = (c - k * b) * (b - m) + k * (b ^ 2 - m ^ 2) / 2 := by
  have e : (fun u : ℝ => c - k * (b - u)) = fun u => (c - k * b) + k * u := by
    funext u
    ring
  rw [e, integral_add intervalIntegrable_const (intervalIntegrable_id.const_mul k),
    integral_const_mul, integral_id, integral_const, smul_eq_mul]
  ring

/-- `F(b) - F(a) ≥ φ(a) (b - a) + (φ(b) - φ(a))²/(2κ)` for `φ ∈ Δ₁(0, κ)` and `a < b`. -/
theorem prim_lower {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℝ} (h : SlopeRestricted κ φ) {a b : ℝ}
    (hab : a < b) :
    φ a * (b - a) + (φ b - φ a) ^ 2 / (2 * κ) ≤ prim φ b - prim φ a := by
  have hm := slopeRestricted_monotone h
  obtain ⟨hΔ0, hΔ1⟩ := h.2 a b hab
  set m := b - (φ b - φ a) / κ with hm_def
  have hq : (φ b - φ a) / κ ≤ b - a := by
    rw [div_le_iff₀ hκ]
    linarith
  have ham : a ≤ m := by rw [hm_def]; linarith
  have hmb : m ≤ b := by rw [hm_def]; linarith [div_nonneg hΔ0 hκ.le]
  rw [prim_sub hm, ← integral_add_adjacent_intervals
    (hm.intervalIntegrable (μ := MeasureTheory.volume) (a := a) (b := m))
    (hm.intervalIntegrable (μ := MeasureTheory.volume))]
  have i1 := integral_mono_on (μ := MeasureTheory.volume) ham intervalIntegrable_const
    hm.intervalIntegrable
    fun u hu => hm hu.1
  rw [integral_const, smul_eq_mul] at i1
  have i2 : ∫ u in m..b, (φ b - κ * (b - u)) ≤ ∫ u in m..b, φ u := by
    refine integral_mono_on hmb
      ((by fun_prop : Continuous fun u : ℝ => φ b - κ * (b - u)).intervalIntegrable _ _)
      hm.intervalIntegrable fun u hu => ?_
    rcases hu.2.lt_or_eq with hub | hub
    · linarith [(h.2 u b hub).2]
    · rw [hub]
      linarith
  rw [integral_affine] at i2
  have e : φ a * (b - a) + (φ b - φ a) ^ 2 / (2 * κ) =
      (m - a) * φ a + ((φ b - κ * b) * (b - m) + κ * (b ^ 2 - m ^ 2) / 2) := by
    rw [hm_def]
    field_simp
    ring
  linarith

/-- `prim_lower` for all `a, b` when `φ` is also odd. -/
theorem prim_key {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℝ} (h : SlopeRestricted κ φ) (ho : IsOddFun φ)
    (a b : ℝ) : φ a * (b - a) + (φ b - φ a) ^ 2 / (2 * κ) ≤ prim φ b - prim φ a := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact prim_lower hκ h hab
  · subst hab
    simp
  · have := prim_lower hκ h (neg_lt_neg hab)
    rw [ho, ho, prim_neg ho, prim_neg ho] at this
    have e1 : -φ a * (-b - -a) = φ a * (b - a) := by ring
    have e2 : (-φ b - -φ a) ^ 2 = (φ b - φ a) ^ 2 := by ring
    rw [e1, e2] at this
    exact this

/-- The transformed input `X(v) = v - φ(v)/κ` of the loop transform. -/
noncomputable def oddX (κ : ℝ) (φ : ℝ → ℝ) (v : ℝ) : ℝ := v - φ v / κ

/-- The potential `P(v) = F(v) - φ(v)²/(2κ)`. -/
noncomputable def oddP (κ : ℝ) (φ : ℝ → ℝ) (v : ℝ) : ℝ := prim φ v - φ v ^ 2 / (2 * κ)

theorem two_point {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℝ} (h : SlopeRestricted κ φ) (ho : IsOddFun φ)
    (p r : ℝ) : φ p * (oddX κ φ r - oddX κ φ p) ≤ oddP κ φ r - oddP κ φ p := by
  have k := prim_key hκ h ho p r
  have e : oddP κ φ r - oddP κ φ p - φ p * (oddX κ φ r - oddX κ φ p) =
      (prim φ r - prim φ p - φ p * (r - p)) - (φ r - φ p) ^ 2 / (2 * κ) := by
    unfold oddP oddX
    field_simp
    ring
  linarith

theorem oddX_neg {κ : ℝ} {φ : ℝ → ℝ} (ho : IsOddFun φ) (v : ℝ) :
    oddX κ φ (-v) = -oddX κ φ v := by
  unfold oddX
  rw [ho]
  ring

theorem oddP_neg {κ : ℝ} {φ : ℝ → ℝ} (ho : IsOddFun φ) (v : ℝ) :
    oddP κ φ (-v) = oddP κ φ v := by
  unfold oddP
  rw [ho, prim_neg ho]
  ring

theorem oddX_zero {κ : ℝ} {φ : ℝ → ℝ} (h0 : φ 0 = 0) : oddX κ φ 0 = 0 := by
  simp [oddX, h0]

theorem oddP_zero {κ : ℝ} {φ : ℝ → ℝ} (h0 : φ 0 = 0) : oddP κ φ 0 = 0 := by
  simp [oddP, h0, prim_zero]

theorem oddP_nonneg {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℝ} (h : SlopeRestricted κ φ)
    (ho : IsOddFun φ) (v : ℝ) : 0 ≤ oddP κ φ v := by
  have k := two_point hκ h ho 0 v
  rw [h.1, zero_mul, oddP_zero h.1] at k
  linarith

theorem oddP_le {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℝ} (h : SlopeRestricted κ φ)
    (ho : IsOddFun φ) (v : ℝ) : oddP κ φ v ≤ φ v * oddX κ φ v := by
  have k := two_point hκ h ho v 0
  rw [oddX_zero h.1, oddP_zero h.1] at k
  linarith

theorem abs_pair {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℝ} (h : SlopeRestricted κ φ)
    (ho : IsOddFun φ) (p r : ℝ) :
    |φ p * oddX κ φ r| ≤ oddP κ φ r + (φ p * oddX κ φ p - oddP κ φ p) := by
  have k1 := two_point hκ h ho p r
  have k2 := two_point hκ h ho p (-r)
  rw [oddX_neg ho, oddP_neg ho] at k2
  rw [abs_le]
  constructor <;> nlinarith

/-- The pair bound for a nondecreasing odd `φ` and the pair `(v, φ(v))`. -/
theorem abs_pair_mono {φ : ℝ → ℝ} (hm : Monotone φ) (ho : IsOddFun φ) (p r : ℝ) :
    |φ p * r| ≤ prim φ r + (φ p * p - prim φ p) := by
  have k1 := prim_lower_mono hm p r
  have k2 := prim_lower_mono hm p (-r)
  rw [prim_neg ho] at k2
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Toeplitz kernels -/

theorem toeplitz_row (h : ℤ → ℝ) (hs : Summable fun j => |h j|) (W : Finset ℤ) (t : ℤ) :
    ∑ s ∈ W, |h (t - s)| ≤ ∑' j, |h j| := by
  have e : ∑ s ∈ W, |h (t - s)| = ∑ j ∈ W.image (fun s => t - s), |h j| := by
    rw [Finset.sum_image fun a _ b _ hab => by simpa using hab]
  rw [e]
  exact hs.sum_le_tsum _ fun _ _ => abs_nonneg _

theorem toeplitz_col (h : ℤ → ℝ) (hs : Summable fun j => |h j|) (W : Finset ℤ) (s : ℤ) :
    ∑ t ∈ W, |h (t - s)| ≤ ∑' j, |h j| := by
  have e : ∑ t ∈ W, |h (t - s)| = ∑ j ∈ W.image (fun t => t - s), |h j| := by
    rw [Finset.sum_image fun a _ b _ hab => by simpa using hab]
  rw [e]
  exact hs.sum_le_tsum _ fun _ _ => abs_nonneg _

theorem sum_mul_sub (W : Finset ℤ) (X Y : ℤ → ℝ) (h : ℤ → ℝ) :
    ∑ t ∈ W, Y t * (X t - ∑ s ∈ W, h (t - s) * X s) =
      ∑ t ∈ W, Y t * X t - ∑ t ∈ W, ∑ s ∈ W, h (t - s) * (Y t * X s) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Window inequality** (finite window, nondecreasing odd `φ`): `∑_{t ∈ W} φ(x_t) (x_t - ∑_{s ∈ W}
h_{t-s} x_s) ≥ 0` for every real `h` with `∑_j |h_j| ≤ 1`. -/
theorem odd_rearrangement {φ : ℝ → ℝ} (hm : Monotone φ) (ho : IsOddFun φ) (h : ℤ → ℝ)
    (hs : Summable fun j => |h j|) (h1 : ∑' j, |h j| ≤ 1) (W : Finset ℤ) (x : ℤ → ℝ) :
    0 ≤ ∑ t ∈ W, φ (x t) * (x t - ∑ s ∈ W, h (t - s) * x s) := by
  rw [sum_mul_sub]
  have h0 : φ 0 = 0 := by linarith [ho 0, show φ (-0) = φ 0 by rw [neg_zero]]
  have k := window_rearrangement W x (fun t => φ (x t)) (fun t => prim φ (x t))
    (fun t s => h (t - s))
    (fun t _ => by simpa [h0, prim_zero] using prim_lower_mono hm 0 (x t))
    (fun t _ => by simpa [h0, prim_zero] using prim_lower_mono hm (x t) 0)
    (fun t _ s _ => abs_pair_mono hm ho (x t) (x s))
    (fun t _ => (toeplitz_row h hs W t).trans h1) (fun s _ => (toeplitz_col h hs W s).trans h1)
  linarith

/-- **Window inequality** (finite window, odd `φ ∈ Δ₁(0, κ)` after the loop transform): with `x = v
- φ(v)/κ`, `∑_{t ∈ W} φ(v_t) (x_t - ∑_{s ∈ W} h_{t-s} x_s) ≥ 0` for every real `h` with `∑_j |h_j| ≤
1`. -/
theorem odd_rearrangement_slope {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℝ} (hφ : SlopeRestricted κ φ)
    (ho : IsOddFun φ) (h : ℤ → ℝ) (hs : Summable fun j => |h j|) (h1 : ∑' j, |h j| ≤ 1)
    (W : Finset ℤ) (v : ℤ → ℝ) :
    0 ≤ ∑ t ∈ W, φ (v t) * (oddX κ φ (v t) - ∑ s ∈ W, h (t - s) * oddX κ φ (v s)) := by
  rw [sum_mul_sub W (fun t => oddX κ φ (v t)) (fun t => φ (v t))]
  have k := window_rearrangement W (fun t => oddX κ φ (v t)) (fun t => φ (v t))
    (fun t => oddP κ φ (v t)) (fun t s => h (t - s))
    (fun t _ => oddP_nonneg hκ hφ ho (v t)) (fun t _ => oddP_le hκ hφ ho (v t))
    (fun t _ s _ => abs_pair hκ hφ ho (v t) (v s))
    (fun t _ => (toeplitz_row h hs W t).trans h1) (fun s _ => (toeplitz_col h hs W s).trans h1)
  linarith

/-- For `x` supported in `W`, `∑_j h_j x_{t-j} = ∑_{s ∈ W} h_{t-s} x_s`. -/
theorem tsum_conv_eq (h x : ℤ → ℝ) (W : Finset ℤ) (hx : ∀ s ∉ W, x s = 0) (t : ℤ) :
    ∑' j, h j * x (t - j) = ∑ s ∈ W, h (t - s) * x s := by
  rw [tsum_eq_sum (s := W.image fun s => t - s) fun j hj => ?_]
  · rw [Finset.sum_image fun a _ b _ hab => by simpa using hab]
    exact Finset.sum_congr rfl fun s _ => by rw [sub_sub_cancel]
  · have : t - j ∉ W := fun hW => hj (Finset.mem_image.2 ⟨t - j, hW, by ring⟩)
    rw [hx _ this, mul_zero]

/-- **Window inequality** in the form of the multiplier `M = 1 - ∑_j h_j z^{-j}` of the odd class:
for a nondecreasing odd `φ`, an odd multiplier `h` and a signal `x` supported in the finite window
`W`, `∑_{t ∈ W} φ(x_t) (x_t - ∑_j h_j x_{t-j}) ≥ 0`. -/
theorem odd_zames_falb_window {φ : ℝ → ℝ} (hm : Monotone φ) (ho : IsOddFun φ) {h : ℤ → ℝ}
    (hh : ZamesFalbFrequencies.IsOddMultiplier h) (W : Finset ℤ) (x : ℤ → ℝ)
    (hx : ∀ s ∉ W, x s = 0) :
    0 ≤ ∑ t ∈ W, φ (x t) * (x t - ∑' j, h j * x (t - j)) := by
  simp_rw [tsum_conv_eq h x W hx]
  exact odd_rearrangement hm ho h hh.2.1 hh.2.2 W x

/-- **Window inequality** for an odd `φ ∈ Δ₁(0, κ)` after the loop transform, in the form of the
multiplier: for `v` supported in `W` and `x = v - φ(v)/κ`, `∑_{t ∈ W} φ(v_t) (x_t - ∑_j h_j x_{t-j})
≥ 0`. -/
theorem odd_zames_falb_window_slope {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℝ}
    (hφ : SlopeRestricted κ φ) (ho : IsOddFun φ) {h : ℤ → ℝ}
    (hh : ZamesFalbFrequencies.IsOddMultiplier h) (W : Finset ℤ) (v : ℤ → ℝ)
    (hv : ∀ s ∉ W, v s = 0) :
    0 ≤ ∑ t ∈ W, φ (v t) * (oddX κ φ (v t) - ∑' j, h j * oddX κ φ (v (t - j))) := by
  have hx : ∀ s ∉ W, oddX κ φ (v s) = 0 := fun s hs => by rw [hv s hs, oddX_zero hφ.1]
  simp_rw [tsum_conv_eq h (fun s => oddX κ φ (v s)) W hx]
  exact odd_rearrangement_slope hκ hφ ho h hh.2.1 hh.2.2 W v

end G1OddZamesFalb
