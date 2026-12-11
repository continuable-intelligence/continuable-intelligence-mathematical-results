import Mathlib

/-! Finite Cauchy partial fractions. -/

noncomputable section
namespace ArithmeticHeight.Cauchy

open Finset

/-! ## 1. The finite Blaschke product and the closed coefficients -/

/-- `B_m(s) = ∏_{i<m} (a_i - s)/(a_i + s)`. -/
def blaschke (a : ℕ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∏ i ∈ range m, (a i - s) / (a i + s)

/-- `P_{m,i} = ∏_{j<m, j ≠ i} (a_j + a_i)/(a_j - a_i)`. -/
def pfac (a : ℕ → ℝ) (m i : ℕ) : ℝ :=
  ∏ j ∈ (range m).erase i, (a j + a i) / (a j - a i)

/-- The closed coefficient `c_i(x) = 2 a_i B_m(x)/(a_i - x) · P_{m,i}`. -/
def coef (a : ℕ → ℝ) (m : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  2 * a i * blaschke a m x / (a i - x) * pfac a m i

variable {a : ℕ → ℝ}

theorem blaschke_zero (s : ℝ) : blaschke a 0 s = 1 := by
  simp [blaschke]

/-- One more scale multiplies the Blaschke product by one inner factor. -/
theorem blaschke_succ (m : ℕ) (s : ℝ) :
    blaschke a (m + 1) s = blaschke a m s * ((a m - s) / (a m + s)) :=
  prod_range_succ _ _

theorem blaschke_node {m j : ℕ} (hj : j < m) : blaschke a m (a j) = 0 :=
  prod_eq_zero (mem_range.2 hj) (by simp)

theorem blaschke_ne_zero {m : ℕ} (ha : ∀ i < m, 0 < a i) {x : ℝ} (hx : 0 < x)
    (hxa : ∀ i < m, x ≠ a i) : blaschke a m x ≠ 0 := by
  refine prod_ne_zero_iff.2 fun i hi => ?_
  have hi' := mem_range.1 hi
  have h1 : a i - x ≠ 0 := sub_ne_zero.2 (hxa i hi').symm
  have h2 : a i + x ≠ 0 := (add_pos (ha i hi') hx).ne'
  exact div_ne_zero h1 h2

theorem pfac_succ_of_lt {m i : ℕ} (hi : i < m) :
    pfac a (m + 1) i = pfac a m i * ((a m + a i) / (a m - a i)) := by
  unfold pfac
  rw [range_add_one, erase_insert_of_ne (by omega : m ≠ i),
    prod_insert (by simp : m ∉ (range m).erase i)]
  ring

theorem pfac_succ_self (m : ℕ) :
    pfac a (m + 1) m = ∏ j ∈ range m, (a j + a m) / (a j - a m) := by
  unfold pfac
  rw [range_add_one, erase_insert (by simp)]

/-- `P_{m+1,m} · B_m(a_m) = 1`. -/
theorem pfac_succ_self_mul_blaschke {m : ℕ} (ha : ∀ i ≤ m, 0 < a i)
    (hinj : ∀ i < m, a i ≠ a m) : pfac a (m + 1) m * blaschke a m (a m) = 1 := by
  rw [pfac_succ_self, blaschke, ← prod_mul_distrib]
  refine prod_eq_one fun j hj => ?_
  have hj' := mem_range.1 hj
  have h1 : a j - a m ≠ 0 := sub_ne_zero.2 (hinj j hj')
  have h2 : a j + a m ≠ 0 := (add_pos (ha j hj'.le) (ha m le_rfl)).ne'
  field_simp

/-! ## 2. The Schur step on the coefficients -/

/-- The multiplier of the new residual in the Schur step:
`α_x = 2 a_m B_m(x)/(B_m(a_m)(x + a_m))`. -/
def alpha (a : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  2 * a m * blaschke a m x / (blaschke a m (a m) * (x + a m))

theorem coef_succ_of_lt {m i : ℕ} (hi : i < m) (ha : ∀ i ≤ m, 0 < a i)
    (hinj : ∀ i < m, a i ≠ a m) {x : ℝ} (hx : 0 < x) (hxi : x ≠ a i) :
    coef a (m + 1) x i = coef a m x i - alpha a m x * coef a m (a m) i := by
  have hBa : blaschke a m (a m) ≠ 0 :=
    blaschke_ne_zero (fun j hj => ha j hj.le) (ha m le_rfl) fun j hj => (hinj j hj).symm
  have h1 : a i - x ≠ 0 := sub_ne_zero.2 hxi.symm
  have h2 : a i - a m ≠ 0 := sub_ne_zero.2 (hinj i hi)
  have h3 : a m - a i ≠ 0 := sub_ne_zero.2 (hinj i hi).symm
  have h4 : a m + x ≠ 0 := (add_pos (ha m le_rfl) hx).ne'
  have h5 : x + a m ≠ 0 := (add_pos hx (ha m le_rfl)).ne'
  unfold coef alpha
  rw [blaschke_succ, pfac_succ_of_lt hi]
  field_simp
  ring

theorem coef_succ_self {m : ℕ} (ha : ∀ i ≤ m, 0 < a i) (hinj : ∀ i < m, a i ≠ a m) {x : ℝ}
    (hx : 0 < x) (hxm : x ≠ a m) : coef a (m + 1) x m = alpha a m x := by
  have hBa : blaschke a m (a m) ≠ 0 :=
    blaschke_ne_zero (fun j hj => ha j hj.le) (ha m le_rfl) fun j hj => (hinj j hj).symm
  have hP : pfac a (m + 1) m = 1 / blaschke a m (a m) :=
    eq_one_div_of_mul_eq_one_left (pfac_succ_self_mul_blaschke ha hinj)
  have h1 : a m - x ≠ 0 := sub_ne_zero.2 hxm.symm
  have h4 : a m + x ≠ 0 := (add_pos (ha m le_rfl) hx).ne'
  have h5 : x + a m ≠ 0 := (add_pos hx (ha m le_rfl)).ne'
  unfold coef alpha
  rw [hP, blaschke_succ]
  field_simp
  ring

/-! ## 3. Partial fractions -/

/-- **Partial fractions.** For `m` distinct positive nodes, `x > 0` not a node and `s > 0`,
`∑_{i<m} c_i(x)/(a_i + s) = (1 - B_m(s) B_m(x))/(s + x)`. -/
theorem partial_fractions :
    ∀ m : ℕ, (∀ i < m, 0 < a i) → (∀ i < m, ∀ j < m, a i = a j → i = j) →
      ∀ x : ℝ, 0 < x → (∀ i < m, x ≠ a i) → ∀ s : ℝ, 0 < s →
        ∑ i ∈ range m, coef a m x i / (a i + s) =
          (1 - blaschke a m s * blaschke a m x) / (s + x)
  | 0, _, _, x, hx, _, s, hs => by
      simp [blaschke]
  | m + 1, ha, hinj, x, hx, hxa, s, hs => by
      have ha' : ∀ i < m, 0 < a i := fun i hi => ha i (by omega)
      have hinj' : ∀ i < m, ∀ j < m, a i = a j → i = j :=
        fun i hi j hj h => hinj i (by omega) j (by omega) h
      have hale : ∀ i ≤ m, 0 < a i := fun i hi => ha i (by omega)
      have hnm : ∀ i < m, a i ≠ a m := fun i hi h => by
        have := hinj i (by omega) m (by omega) h
        omega
      have hxm : x ≠ a m := hxa m (by omega)
      have IHx := partial_fractions m ha' hinj' x hx (fun i hi => hxa i (by omega)) s hs
      have IHa := partial_fractions m ha' hinj' (a m) (ha m (by omega))
        (fun i hi => (hnm i hi).symm) s hs
      rw [sum_range_succ, coef_succ_self hale hnm hx hxm]
      have hsum : ∑ i ∈ range m, coef a (m + 1) x i / (a i + s) =
          ∑ i ∈ range m, coef a m x i / (a i + s) -
            alpha a m x * ∑ i ∈ range m, coef a m (a m) i / (a i + s) := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.1 hi
        rw [coef_succ_of_lt hi' hale hnm hx (hxa i (by omega))]
        ring
      rw [hsum, IHx, IHa, blaschke_succ, blaschke_succ]
      have hBa : blaschke a m (a m) ≠ 0 :=
        blaschke_ne_zero ha' (ha m (by omega)) fun j hj => (hnm j hj).symm
      have hamp := ha m (by omega)
      have h1 : s + x ≠ 0 := (add_pos hs hx).ne'
      have h2 : s + a m ≠ 0 := (add_pos hs hamp).ne'
      have h3 : a m + s ≠ 0 := (add_pos hamp hs).ne'
      have h4 : a m + x ≠ 0 := (add_pos hamp hx).ne'
      have h5 : x + a m ≠ 0 := (add_pos hx hamp).ne'
      unfold alpha
      field_simp
      ring

end ArithmeticHeight.Cauchy
