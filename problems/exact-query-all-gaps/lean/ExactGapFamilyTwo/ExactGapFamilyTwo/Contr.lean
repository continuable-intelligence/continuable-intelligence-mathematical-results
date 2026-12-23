import Mathlib

/-!
# The contraction of the closed row for even `m`

For `m = 2k + 2` let `M(s) = (s + m) ∏_{j=1}^{k} (s² - 4 j²)` (the polynomial `L(s) / s`, `L` with
the roots `-m, -m + 2, …, m - 2`), `P = ∏_{j=1}^{k} (1 + 4 j²)` and
`W(s) = (-1)^k P (s - m) ((m² - 1) s - 2 m) / (1 + m²)` (the remainder term of the row: `W(i) = -L(i)`, `W(m) = 0`). The closed row is
`ρ₂(s) = κ (s M(s) + W(s)) / (1 + s²)`, `ρ₁(s) = κ M(s) - s ρ₂(s)`, `κ = (1 + m²) / (m M(m))`.

Main results:
* `contr`: for every `k ≥ 2` and `s ∈ [-m, m]`,
  `(1 + m²) (M(s)² + W(s)²) ≤ (1 + s²) M(m)²`;
* `rho_dot`, `rho2_top`, `rho1_top`, `rho_contr`: `s ρ₁ + s² ρ₂ = κ s M(s)`, `ρ₂(m) = 1`,
  `ρ₁(m) = 1 / m`, and `m² (ρ₁² + ρ₂²) ≤ 1 + m²` on `[-m, m]`.

The proof is uniform in `m`: the recursion `M_{k+1}(s) = M_k(s) (s + m + 2) (s - m)` and the
endpoint ratio `M_{k+1}(m + 2) = 4 m (m + 1) M_k(m)` carry the bound
`(1 + m²) M(s)² ≤ θ (1 + s²) M(m)²` on `[-m, m - 2]` from `θ = 1` at `m = 4` to `θ = 1 / 4` at every
`m ≥ 6` (`stepS`); near `s = m` one factor of `M` gives `M(s) ≤ M(m) (1 - (m - s) / 2)`
(`regionA`); `P² (1 + m²) ≤ (3 / 4) Π(m)²` for `m ≥ 6` (`qBound`) bounds the remainder.
No `decide`; the base `m = 4` is one interval inequality of degree three.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

namespace Contr

open Finset

/-- The number of variables `m = 2k + 2`. -/
noncomputable def mm (k : ℕ) : ℝ := 2 * k + 2

/-- `Π(s) = ∏_{j=1}^{k} (s² - 4 j²)`. -/
noncomputable def piC (k : ℕ) (s : ℝ) : ℝ := ∏ j ∈ range k, (s ^ 2 - 4 * ((j : ℝ) + 1) ^ 2)

/-- `M(s) = (s + m) Π(s)`. -/
noncomputable def mC (k : ℕ) (s : ℝ) : ℝ := (s + mm k) * piC k s

/-- `P = ∏_{j=1}^{k} (1 + 4 j²) = |Π(i)|`. -/
noncomputable def pC (k : ℕ) : ℝ := ∏ j ∈ range k, (1 + 4 * ((j : ℝ) + 1) ^ 2)

/-- The remainder `W(s) = (-1)^k P (s - m) ((m² - 1) s - 2 m) / (1 + m²)`. -/
noncomputable def wC (k : ℕ) (s : ℝ) : ℝ :=
  (-1) ^ k * pC k * (s - mm k) * ((mm k ^ 2 - 1) * s - 2 * mm k) / (1 + mm k ^ 2)

theorem piC_succ (k : ℕ) (s : ℝ) :
    piC (k + 1) s = piC k s * (s ^ 2 - 4 * ((k : ℝ) + 1) ^ 2) := by
  rw [piC, piC, prod_range_succ]

theorem pC_succ (k : ℕ) : pC (k + 1) = pC k * (1 + 4 * ((k : ℝ) + 1) ^ 2) := by
  rw [pC, pC, prod_range_succ]

theorem mm_succ (k : ℕ) : mm (k + 1) = mm k + 2 := by
  simp only [mm]; push_cast; ring

/-- The recursion of `M`. -/
theorem mC_succ (k : ℕ) (s : ℝ) :
    mC (k + 1) s = mC k s * ((s + mm k + 2) * (s - mm k)) := by
  simp only [mC, piC_succ, mm]; push_cast; ring

/-- Bounds of `Π` by its factors: each is nonnegative and grows with `s²`. -/
theorem piC_bounds (k : ℕ) {s t : ℝ} (h0 : (2 * (k : ℝ)) ^ 2 ≤ s ^ 2) (h1 : s ^ 2 ≤ t ^ 2) :
    0 ≤ piC k s ∧ piC k s ≤ piC k t := by
  have hf : ∀ j ∈ range k, 0 ≤ s ^ 2 - 4 * ((j : ℝ) + 1) ^ 2 := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hj)
    have hj0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    nlinarith
  exact ⟨prod_nonneg hf, prod_le_prod hf fun j _ => by linarith⟩

theorem mm_pos (k : ℕ) : 0 < mm k := by
  simp only [mm]; positivity

theorem piC_pos (k : ℕ) : 0 < piC k (mm k) := by
  refine prod_pos fun j hj => ?_
  have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hj)
  have hj0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  simp only [mm]
  nlinarith

theorem mC_top (k : ℕ) : mC k (mm k) = 2 * mm k * piC k (mm k) := by
  rw [mC]; ring

theorem mC_top_pos (k : ℕ) : 0 < mC k (mm k) := by
  rw [mC_top]; have := piC_pos k; have := mm_pos k; positivity

/-- Telescoping of a product over `range k`. -/
theorem tele (f : ℕ → ℝ) (k : ℕ) :
    (∏ j ∈ range k, f (j + 1)) * f 0 = (∏ j ∈ range k, f j) * f k := by
  rw [← prod_range_succ', prod_range_succ]

theorem piC_split (k : ℕ) (s : ℝ) : piC k s =
    (∏ j ∈ range k, (s - 2 * ((j : ℝ) + 1))) * ∏ j ∈ range k, (s + 2 * ((j : ℝ) + 1)) := by
  rw [piC, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by ring

/-- The shift of `Π` by two: `Π(m + 2) (m + 2) = m² Π(m)`. -/
theorem piC_shift (k : ℕ) : piC k (mm k + 2) * (mm k + 2) = mm k ^ 2 * piC k (mm k) := by
  have hA : (∏ j ∈ range k, ((2 * k + 2 : ℝ) - 2 * ((j : ℝ) + 1))) * (2 * k + 2) =
      (∏ j ∈ range k, ((2 * k + 2 : ℝ) - 2 * j)) * 2 := by
    have h := tele (fun j : ℕ => (2 * k + 2 : ℝ) - 2 * j) k
    push_cast at h
    linear_combination h
  have hB : (∏ j ∈ range k, ((2 * k + 4 : ℝ) + 2 * ((j : ℝ) + 1))) * (2 * k + 4) =
      (∏ j ∈ range k, ((2 * k + 4 : ℝ) + 2 * j)) * (4 * k + 4) := by
    have h := tele (fun j : ℕ => (2 * k + 4 : ℝ) + 2 * j) k
    push_cast at h
    linear_combination h
  have eA1 : ∏ j ∈ range k, (mm k + 2 - 2 * ((j : ℝ) + 1)) =
      ∏ j ∈ range k, ((2 * k + 2 : ℝ) - 2 * j) :=
    prod_congr rfl fun j _ => by simp only [mm]; ring
  have eA0 : ∏ j ∈ range k, (mm k - 2 * ((j : ℝ) + 1)) =
      ∏ j ∈ range k, ((2 * k + 2 : ℝ) - 2 * ((j : ℝ) + 1)) :=
    prod_congr rfl fun j _ => by simp only [mm]
  have eB1 : ∏ j ∈ range k, (mm k + 2 + 2 * ((j : ℝ) + 1)) =
      ∏ j ∈ range k, ((2 * k + 4 : ℝ) + 2 * ((j : ℝ) + 1)) :=
    prod_congr rfl fun j _ => by simp only [mm]; ring
  have eB0 : ∏ j ∈ range k, (mm k + 2 * ((j : ℝ) + 1)) =
      ∏ j ∈ range k, ((2 * k + 4 : ℝ) + 2 * j) :=
    prod_congr rfl fun j _ => by simp only [mm]; ring
  rw [piC_split, piC_split, eA1, eA0, eB1, eB0]
  simp only [mm]
  linear_combination (∏ j ∈ range k, ((2 * k + 2 : ℝ) - 2 * j)) * hB -
    (∏ j ∈ range k, ((2 * k + 4 : ℝ) + 2 * j)) * (2 * k + 2) * hA

/-- The endpoint ratio `M_{k+1}(m + 2) = 4 m (m + 1) M_k(m)`. -/
theorem mC_shift (k : ℕ) : mC (k + 1) (mm (k + 1)) = 4 * mm k * (mm k + 1) * mC k (mm k) := by
  have h := piC_shift k
  rw [mm_succ, mC, piC_succ, mm_succ, mC]
  have e : 4 * ((k : ℝ) + 1) ^ 2 = mm k ^ 2 := by simp only [mm]; ring
  rw [e]
  linear_combination (2 * (4 * mm k + 4)) * h

/-- One factor of `M` near the accepting value: `0 ≤ M(s) ≤ M(m) (1 - (m - s) / 2)` on
`[m - 2, m]`. -/
theorem regionA (k : ℕ) {s : ℝ} (h1 : mm (k + 1) - 2 ≤ s) (h2 : s ≤ mm (k + 1)) :
    0 ≤ mC (k + 1) s ∧ mC (k + 1) s ≤ mC (k + 1) (mm (k + 1)) * (1 - (mm (k + 1) - s) / 2) := by
  have hm : mm (k + 1) = 2 * k + 4 := by simp only [mm]; push_cast; ring
  rw [hm] at h1 h2 ⊢
  have hk0 : (0 : ℝ) ≤ k := by positivity
  obtain ⟨hP0, hP⟩ := piC_bounds k (s := s) (t := 2 * k + 4) (by nlinarith) (by nlinarith)
  have eS : mC (k + 1) s = (s + (2 * k + 4)) * piC k s * (s + 2 * k + 2) * (s - 2 * k - 2) := by
    rw [mC, piC_succ, hm]; ring
  have eM : mC (k + 1) (2 * k + 4) * (1 - (2 * k + 4 - s) / 2) =
      (2 * (2 * k + 4)) * piC k (2 * k + 4) * (2 * (2 * k + 4) - 2) * (s - 2 * k - 2) := by
    rw [mC, piC_succ, hm]; ring
  rw [eS, eM]
  have hu : 0 ≤ s - 2 * k - 2 := by linarith
  have hPM0 : 0 ≤ piC k (2 * k + 4) := hP0.trans hP
  have a1 : (s + (2 * k + 4)) * piC k s ≤ (2 * (2 * k + 4)) * piC k (2 * k + 4) :=
    mul_le_mul (by linarith) hP hP0 (by positivity)
  have a2 : (s + (2 * k + 4)) * piC k s * (s + 2 * k + 2) ≤
      (2 * (2 * k + 4)) * piC k (2 * k + 4) * (2 * (2 * k + 4) - 2) :=
    mul_le_mul a1 (by linarith) (by linarith) (by positivity)
  have a0 : 0 ≤ (s + (2 * k + 4)) * piC k s * (s + 2 * k + 2) := by
    have : 0 ≤ s + (2 * k + 4) := by linarith
    have : 0 ≤ s + 2 * k + 2 := by linarith
    positivity
  exact ⟨mul_nonneg a0 hu, mul_le_mul_of_nonneg_right a2 hu⟩

/-- The bound `(1 + m²) M(s)² ≤ θ (1 + s²) M(m)²` on `[-m, m - 2]`. -/
def S (θ : ℝ) (k : ℕ) : Prop :=
  ∀ s : ℝ, -mm k ≤ s → s ≤ mm k - 2 →
    (1 + mm k ^ 2) * mC k s ^ 2 ≤ θ * (1 + s ^ 2) * mC k (mm k) ^ 2

/-- The base `m = 4`: `17 ((s + 4)(s² - 4))² ≤ (1 + s²) 96²` on `[-4, 2]`. -/
theorem S_one : S 1 1 := by
  intro s h1 h2
  have hm : mm 1 = 4 := by simp only [mm]; norm_num
  rw [hm] at h1 h2 ⊢
  have e1 : mC 1 s = (s + 4) * (s ^ 2 - 4) := by
    simp only [mC, piC, hm, prod_range_one]; norm_num
  have e2 : mC 1 4 = 96 := by
    simp only [mC, piC, hm, prod_range_one]; norm_num
  rw [e1, e2]
  have ha : 0 ≤ s + 4 := by linarith
  have hb : 0 ≤ 2 - s := by linarith
  have up : (s + 4) * (s ^ 2 - 4) ≤ 23 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha, mul_nonneg (mul_nonneg ha hb) hb,
      sq_nonneg (s + 3)]
  have lo : -23 ≤ (s + 4) * (s ^ 2 - 4) := by
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha, mul_nonneg (mul_nonneg ha hb) hb,
      sq_nonneg (s - 1 / 2)]
  have hsq : ((s + 4) * (s ^ 2 - 4)) ^ 2 ≤ 529 := by nlinarith
  nlinarith [sq_nonneg s]

theorem S_mono {θ θ' : ℝ} (h : θ ≤ θ') {k : ℕ} (hS : S θ k) : S θ' k := fun s h1 h2 =>
  (hS s h1 h2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (by positivity))

/-- The step `S 1 (m) → S (1/4) (m + 2)` for every even `m ≥ 4`. -/
theorem stepS (k : ℕ) (hk : 1 ≤ k) (h : S 1 k) : S (1 / 4) (k + 1) := by
  intro s h1 h2
  have hE := mC_shift k
  have hm' : mm (k + 1) = mm k + 2 := mm_succ k
  rw [hm'] at h1 h2 hE ⊢
  have hm4 : 4 ≤ mm k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [mm]; linarith
  have hMm0 : 0 < mC k (mm k) := mC_top_pos k
  rcases lt_or_ge s (-mm k) with hs | hs
  · -- `[-m - 2, -m)`: every factor of `Π_{k+1}` lies between `0` and its value at `m + 2`
    have eS : mC (k + 1) s = (s + (mm k + 2)) * piC (k + 1) s := by rw [mC, hm']
    have eE : mC (k + 1) (mm k + 2) = 2 * (mm k + 2) * piC (k + 1) (mm k + 2) := by
      rw [mC, hm']; ring
    have h2k : (2 * ((k + 1 : ℕ) : ℝ)) = mm k := by simp only [mm]; push_cast; ring
    obtain ⟨hP0, hP⟩ := piC_bounds (k + 1) (s := s) (t := mm k + 2) (by rw [h2k]; nlinarith)
      (by nlinarith)
    rw [eS, eE]
    have hu0 : 0 ≤ s + (mm k + 2) := by linarith
    have hu2 : s + (mm k + 2) ≤ 2 := by linarith
    have hc : ((s + (mm k + 2)) * piC (k + 1) s) ^ 2 ≤ 4 * piC (k + 1) (mm k + 2) ^ 2 := by
      have h3 : (s + (mm k + 2)) * piC (k + 1) s ≤ 2 * piC (k + 1) (mm k + 2) :=
        mul_le_mul hu2 hP hP0 (by norm_num)
      have h4 : 0 ≤ (s + (mm k + 2)) * piC (k + 1) s := mul_nonneg hu0 hP0
      nlinarith
    have hs2 : mm k ^ 2 ≤ s ^ 2 := by nlinarith
    have hpoly : 4 * (1 + (mm k + 2) ^ 2) ≤ 1 / 4 * (1 + s ^ 2) * (2 * (mm k + 2)) ^ 2 := by
      nlinarith
    calc (1 + (mm k + 2) ^ 2) * ((s + (mm k + 2)) * piC (k + 1) s) ^ 2
        ≤ (1 + (mm k + 2) ^ 2) * (4 * piC (k + 1) (mm k + 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (4 * (1 + (mm k + 2) ^ 2)) * piC (k + 1) (mm k + 2) ^ 2 := by ring
      _ ≤ (1 / 4 * (1 + s ^ 2) * (2 * (mm k + 2)) ^ 2) * piC (k + 1) (mm k + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = 1 / 4 * (1 + s ^ 2) * (2 * (mm k + 2) * piC (k + 1) (mm k + 2)) ^ 2 := by ring
  rw [mC_succ]
  rcases le_or_gt s (mm k - 2) with hs' | hs'
  · -- `[-m, m - 2]`: the bound at `m` and `(s + m + 2)(m - s) ≤ (m + 1)²`
    have hS := h s hs hs'
    rw [one_mul] at hS
    have hb0 : 0 ≤ (s + mm k + 2) * (mm k - s) := mul_nonneg (by linarith) (by linarith)
    have hb1 : (s + mm k + 2) * (mm k - s) ≤ (mm k + 1) ^ 2 := by nlinarith [sq_nonneg (s + 1)]
    have hb2 : ((s + mm k + 2) * (s - mm k)) ^ 2 ≤ (mm k + 1) ^ 4 := by
      have e : ((s + mm k + 2) * (s - mm k)) ^ 2 = ((s + mm k + 2) * (mm k - s)) ^ 2 := by ring
      rw [e]; nlinarith
    have hpoly : (1 + (mm k + 2) ^ 2) * (mm k + 1) ^ 2 ≤ 4 * mm k ^ 2 * (1 + mm k ^ 2) := by
      nlinarith
    have key : (1 + (mm k + 2) ^ 2) * (mC k s * ((s + mm k + 2) * (s - mm k))) ^ 2 *
          (1 + mm k ^ 2) ≤ 1 / 4 * (1 + s ^ 2) * mC (k + 1) (mm k + 2) ^ 2 * (1 + mm k ^ 2) := by
      calc (1 + (mm k + 2) ^ 2) * (mC k s * ((s + mm k + 2) * (s - mm k))) ^ 2 * (1 + mm k ^ 2)
          = (1 + (mm k + 2) ^ 2) * ((s + mm k + 2) * (s - mm k)) ^ 2 *
              ((1 + mm k ^ 2) * mC k s ^ 2) := by ring
        _ ≤ (1 + (mm k + 2) ^ 2) * (mm k + 1) ^ 4 * ((1 + s ^ 2) * mC k (mm k) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb2 (by positivity)) hS (by positivity)
              (by positivity)
        _ = ((1 + (mm k + 2) ^ 2) * (mm k + 1) ^ 2) *
              ((mm k + 1) ^ 2 * (1 + s ^ 2) * mC k (mm k) ^ 2) := by ring
        _ ≤ (4 * mm k ^ 2 * (1 + mm k ^ 2)) * ((mm k + 1) ^ 2 * (1 + s ^ 2) * mC k (mm k) ^ 2) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = 1 / 4 * (1 + s ^ 2) * mC (k + 1) (mm k + 2) ^ 2 * (1 + mm k ^ 2) := by rw [hE]; ring
    exact le_of_mul_le_mul_right key (by positivity)
  · -- `(m - 2, m]`: one factor of `M_k` and `(1 - x / 2) x ≤ 1 / 2`
    obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    obtain ⟨hA0, hA⟩ := regionA k0 (s := s) (by linarith) (by linarith)
    have hx : (1 - (mm (k0 + 1) - s) / 2) * (mm (k0 + 1) - s) ≤ 1 / 2 := by
      nlinarith [sq_nonneg (mm (k0 + 1) - s - 1)]
    have hb0 : 0 ≤ (s + mm (k0 + 1) + 2) * (mm (k0 + 1) - s) :=
      mul_nonneg (by linarith) (by linarith)
    have hab : mC (k0 + 1) s * ((s + mm (k0 + 1) + 2) * (mm (k0 + 1) - s)) ≤
        mC (k0 + 1) (mm (k0 + 1)) * (mm (k0 + 1) + 1) := by
      calc mC (k0 + 1) s * ((s + mm (k0 + 1) + 2) * (mm (k0 + 1) - s))
          ≤ mC (k0 + 1) (mm (k0 + 1)) * (1 - (mm (k0 + 1) - s) / 2) *
              ((2 * mm (k0 + 1) + 2) * (mm (k0 + 1) - s)) :=
            mul_le_mul hA (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hb0
              (by nlinarith)
        _ = mC (k0 + 1) (mm (k0 + 1)) * ((2 * mm (k0 + 1) + 2) *
              ((1 - (mm (k0 + 1) - s) / 2) * (mm (k0 + 1) - s))) := by ring
        _ ≤ mC (k0 + 1) (mm (k0 + 1)) * ((2 * mm (k0 + 1) + 2) * (1 / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by linarith)) hMm0.le
        _ = mC (k0 + 1) (mm (k0 + 1)) * (mm (k0 + 1) + 1) := by ring
    have hab0 : 0 ≤ mC (k0 + 1) s * ((s + mm (k0 + 1) + 2) * (mm (k0 + 1) - s)) :=
      mul_nonneg hA0 hb0
    have hsq2 : (mC (k0 + 1) s * ((s + mm (k0 + 1) + 2) * (s - mm (k0 + 1)))) ^ 2 ≤
        mC (k0 + 1) (mm (k0 + 1)) ^ 2 * (mm (k0 + 1) + 1) ^ 2 := by
      have e : (mC (k0 + 1) s * ((s + mm (k0 + 1) + 2) * (s - mm (k0 + 1)))) ^ 2 =
          (mC (k0 + 1) s * ((s + mm (k0 + 1) + 2) * (mm (k0 + 1) - s))) ^ 2 := by ring
      rw [e]; nlinarith
    have hs2 : 4 ≤ s ^ 2 := by nlinarith
    have hpoly : 1 + (mm (k0 + 1) + 2) ^ 2 ≤ 4 * mm (k0 + 1) ^ 2 * (1 + s ^ 2) := by nlinarith
    calc (1 + (mm (k0 + 1) + 2) ^ 2) *
          (mC (k0 + 1) s * ((s + mm (k0 + 1) + 2) * (s - mm (k0 + 1)))) ^ 2
        ≤ (1 + (mm (k0 + 1) + 2) ^ 2) *
            (mC (k0 + 1) (mm (k0 + 1)) ^ 2 * (mm (k0 + 1) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (by positivity)
      _ = (1 + (mm (k0 + 1) + 2) ^ 2) *
            ((mm (k0 + 1) + 1) ^ 2 * mC (k0 + 1) (mm (k0 + 1)) ^ 2) := by ring
      _ ≤ (4 * mm (k0 + 1) ^ 2 * (1 + s ^ 2)) *
            ((mm (k0 + 1) + 1) ^ 2 * mC (k0 + 1) (mm (k0 + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = 1 / 4 * (1 + s ^ 2) * mC (k0 + 1 + 1) (mm (k0 + 1) + 2) ^ 2 := by rw [hE]; ring

theorem S_one_all (k : ℕ) (hk : 1 ≤ k) : S 1 k := by
  induction k, hk using Nat.le_induction with
  | base => exact S_one
  | succ k hk ih => exact S_mono (by norm_num) (stepS k hk ih)

/-- `S (1/4)` at every `m ≥ 6`. -/
theorem S_quarter (k : ℕ) (hk : 2 ≤ k) : S (1 / 4) k := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
  exact stepS k0 (by omega) (S_one_all k0 (by omega))

/-- The remainder bound `P² (1 + m²) ≤ (3/4) Π(m)²` at every `m ≥ 6`. -/
theorem qBound (k : ℕ) (hk : 2 ≤ k) : pC k ^ 2 * (1 + mm k ^ 2) ≤ 3 / 4 * piC k (mm k) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [pC, piC, mm, prod_range_succ, prod_range_zero]
    norm_num
  | succ k hk ih =>
    have hsh := piC_shift k
    have hm6 : 6 ≤ mm k := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [mm]; linarith
    have e1 : pC (k + 1) = pC k * (1 + mm k ^ 2) := by
      rw [pC_succ]; simp only [mm]; ring
    have e2 : piC (k + 1) (mm (k + 1)) = piC k (mm k + 2) * (4 * mm k + 4) := by
      rw [mm_succ, piC_succ]
      have : 4 * ((k : ℝ) + 1) ^ 2 = mm k ^ 2 := by simp only [mm]; ring
      rw [this]; ring
    rw [e1, e2, mm_succ]
    have hpoly : (1 + mm k ^ 2) * (1 + (mm k + 2) ^ 2) * (mm k + 2) ^ 2 ≤
        16 * mm k ^ 4 * (mm k + 1) ^ 2 := by
      have h6 : (0 : ℝ) ≤ mm k - 6 := by linarith
      nlinarith [mul_nonneg h6 (by positivity : (0 : ℝ) ≤ mm k ^ 5),
        mul_nonneg h6 (by positivity : (0 : ℝ) ≤ mm k ^ 4),
        mul_nonneg h6 (by positivity : (0 : ℝ) ≤ mm k ^ 3)]
    have key : (pC k * (1 + mm k ^ 2)) ^ 2 * (1 + (mm k + 2) ^ 2) * (mm k + 2) ^ 2 ≤
        3 / 4 * (piC k (mm k + 2) * (4 * mm k + 4)) ^ 2 * (mm k + 2) ^ 2 := by
      calc (pC k * (1 + mm k ^ 2)) ^ 2 * (1 + (mm k + 2) ^ 2) * (mm k + 2) ^ 2
          = (pC k ^ 2 * (1 + mm k ^ 2)) *
              ((1 + mm k ^ 2) * (1 + (mm k + 2) ^ 2) * (mm k + 2) ^ 2) := by ring
        _ ≤ (3 / 4 * piC k (mm k) ^ 2) * (16 * mm k ^ 4 * (mm k + 1) ^ 2) :=
            mul_le_mul ih hpoly (by positivity) (by positivity)
        _ = 3 / 4 * (mm k ^ 2 * piC k (mm k)) ^ 2 * (4 * mm k + 4) ^ 2 := by ring
        _ = 3 / 4 * (piC k (mm k + 2) * (4 * mm k + 4)) ^ 2 * (mm k + 2) ^ 2 := by
            rw [← hsh]; ring
    exact le_of_mul_le_mul_right key (by positivity)

/-- The remainder: `(1 + m²) W(s)² ≤ P² (1 + m²) (m - s)² (1 + s²)` (Lagrange's identity). -/
theorem wBound (k : ℕ) (s : ℝ) :
    (1 + mm k ^ 2) * wC k s ^ 2 ≤ pC k ^ 2 * (1 + mm k ^ 2) * (mm k - s) ^ 2 * (1 + s ^ 2) := by
  have hpos : 0 < 1 + mm k ^ 2 := by positivity
  have hsgn : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hcs : ((mm k ^ 2 - 1) * s - 2 * mm k) ^ 2 ≤ (1 + mm k ^ 2) ^ 2 * (1 + s ^ 2) := by
    nlinarith [sq_nonneg (mm k ^ 2 - 1 + 2 * mm k * s)]
  have key : (1 + mm k ^ 2) * wC k s ^ 2 * (1 + mm k ^ 2) =
      pC k ^ 2 * (s - mm k) ^ 2 * ((mm k ^ 2 - 1) * s - 2 * mm k) ^ 2 := by
    rw [wC]
    field_simp
    linear_combination (pC k ^ 2 * (s - mm k) ^ 2 * ((mm k ^ 2 - 1) * s - 2 * mm k) ^ 2) * hsgn
  have h2 : pC k ^ 2 * (s - mm k) ^ 2 * ((mm k ^ 2 - 1) * s - 2 * mm k) ^ 2 ≤
      pC k ^ 2 * (1 + mm k ^ 2) * (mm k - s) ^ 2 * (1 + s ^ 2) * (1 + mm k ^ 2) := by
    have e : pC k ^ 2 * (1 + mm k ^ 2) * (mm k - s) ^ 2 * (1 + s ^ 2) * (1 + mm k ^ 2) =
        pC k ^ 2 * (s - mm k) ^ 2 * ((1 + mm k ^ 2) ^ 2 * (1 + s ^ 2)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  rw [← key] at h2
  exact le_of_mul_le_mul_right h2 hpos

/-- The polynomial inequality of the accepting end (`x = m - s ∈ [0, 2]`, `m ≥ 6`). -/
theorem polyA {m x : ℝ} (hm : 6 ≤ m) (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    16 * m ^ 2 * (1 + m ^ 2) * (1 - x / 2) ^ 2 + 3 * x ^ 2 * (1 + (m - x) ^ 2) ≤
      16 * m ^ 2 * (1 + (m - x) ^ 2) := by
  have h1 : m * (1 - x / 2) ≤ (m - x) * (1 - x / 3) := by nlinarith
  have h0 : 0 ≤ m * (1 - x / 2) := mul_nonneg (by linarith) (by linarith)
  have h2 : m ^ 2 * (1 - x / 2) ^ 2 ≤ (m - x) ^ 2 * (1 - x / 3) ^ 2 := by nlinarith
  have h3 : (1 + m ^ 2) * (m - x) ^ 2 ≤ m ^ 2 * (1 + (m - x) ^ 2) := by nlinarith
  have h4 : 16 * m ^ 2 * (1 + m ^ 2) * (1 - x / 2) ^ 2 ≤
      16 * m ^ 2 * (1 + (m - x) ^ 2) * (1 - x / 3) ^ 2 := by
    calc 16 * m ^ 2 * (1 + m ^ 2) * (1 - x / 2) ^ 2
        = 16 * (1 + m ^ 2) * (m ^ 2 * (1 - x / 2) ^ 2) := by ring
      _ ≤ 16 * (1 + m ^ 2) * ((m - x) ^ 2 * (1 - x / 3) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 16 * ((1 + m ^ 2) * (m - x) ^ 2) * (1 - x / 3) ^ 2 := by ring
      _ ≤ 16 * (m ^ 2 * (1 + (m - x) ^ 2)) * (1 - x / 3) ^ 2 := by gcongr
      _ = 16 * m ^ 2 * (1 + (m - x) ^ 2) * (1 - x / 3) ^ 2 := by ring
  have h5 : 16 * m ^ 2 * (1 - x / 3) ^ 2 + 3 * x ^ 2 ≤ 16 * m ^ 2 := by nlinarith
  have hs : 0 ≤ 1 + (m - x) ^ 2 := by positivity
  nlinarith

/-- **Contraction**: for every even `m = 2k + 2 ≥ 6` and `s ∈ [-m, m]`,
`(1 + m²) (M(s)² + W(s)²) ≤ (1 + s²) M(m)²`. -/
theorem contr (k : ℕ) (hk : 2 ≤ k) (s : ℝ) (h1 : -mm k ≤ s) (h2 : s ≤ mm k) :
    (1 + mm k ^ 2) * (mC k s ^ 2 + wC k s ^ 2) ≤ (1 + s ^ 2) * mC k (mm k) ^ 2 := by
  have hW := wBound k s
  have hQ := qBound k hk
  have hMm := mC_top k
  have hm6 : 6 ≤ mm k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [mm]; linarith
  have hWM : 16 * mm k ^ 2 * ((1 + mm k ^ 2) * wC k s ^ 2) ≤
      3 * mC k (mm k) ^ 2 * (mm k - s) ^ 2 * (1 + s ^ 2) := by
    calc 16 * mm k ^ 2 * ((1 + mm k ^ 2) * wC k s ^ 2)
        ≤ 16 * mm k ^ 2 * (pC k ^ 2 * (1 + mm k ^ 2) * (mm k - s) ^ 2 * (1 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 16 * mm k ^ 2 * (pC k ^ 2 * (1 + mm k ^ 2)) * ((mm k - s) ^ 2 * (1 + s ^ 2)) := by ring
      _ ≤ 16 * mm k ^ 2 * (3 / 4 * piC k (mm k) ^ 2) * ((mm k - s) ^ 2 * (1 + s ^ 2)) := by gcongr
      _ = 3 * mC k (mm k) ^ 2 * (mm k - s) ^ 2 * (1 + s ^ 2) := by rw [hMm]; ring
  rcases le_or_gt s (mm k - 2) with hs | hs
  · have hS := S_quarter k hk s h1 hs
    have hx : (mm k - s) ^ 2 ≤ 4 * mm k ^ 2 := by nlinarith
    have hW' : 16 * mm k ^ 2 * ((1 + mm k ^ 2) * wC k s ^ 2) ≤
        16 * mm k ^ 2 * (3 / 4 * (1 + s ^ 2) * mC k (mm k) ^ 2) := by
      calc 16 * mm k ^ 2 * ((1 + mm k ^ 2) * wC k s ^ 2)
          ≤ 3 * mC k (mm k) ^ 2 * (mm k - s) ^ 2 * (1 + s ^ 2) := hWM
        _ ≤ 3 * mC k (mm k) ^ 2 * (4 * mm k ^ 2) * (1 + s ^ 2) := by gcongr
        _ = 16 * mm k ^ 2 * (3 / 4 * (1 + s ^ 2) * mC k (mm k) ^ 2) := by ring
    have hW'' := le_of_mul_le_mul_left hW' (by positivity)
    nlinarith
  · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    obtain ⟨hA0, hA⟩ := regionA k0 (s := s) (by linarith) h2
    have hP := polyA (x := mm (k0 + 1) - s) hm6 (by linarith) (by linarith)
    rw [sub_sub_cancel] at hP
    have ha2 : mC (k0 + 1) s ^ 2 ≤
        mC (k0 + 1) (mm (k0 + 1)) ^ 2 * (1 - (mm (k0 + 1) - s) / 2) ^ 2 := by
      calc mC (k0 + 1) s ^ 2 ≤ (mC (k0 + 1) (mm (k0 + 1)) * (1 - (mm (k0 + 1) - s) / 2)) ^ 2 :=
            pow_le_pow_left₀ hA0 hA 2
        _ = mC (k0 + 1) (mm (k0 + 1)) ^ 2 * (1 - (mm (k0 + 1) - s) / 2) ^ 2 := by ring
    have key : 16 * mm (k0 + 1) ^ 2 *
          ((1 + mm (k0 + 1) ^ 2) * (mC (k0 + 1) s ^ 2 + wC (k0 + 1) s ^ 2)) ≤
        16 * mm (k0 + 1) ^ 2 * ((1 + s ^ 2) * mC (k0 + 1) (mm (k0 + 1)) ^ 2) := by
      calc 16 * mm (k0 + 1) ^ 2 * ((1 + mm (k0 + 1) ^ 2) * (mC (k0 + 1) s ^ 2 + wC (k0 + 1) s ^ 2))
          = 16 * mm (k0 + 1) ^ 2 * (1 + mm (k0 + 1) ^ 2) * mC (k0 + 1) s ^ 2 +
              16 * mm (k0 + 1) ^ 2 * ((1 + mm (k0 + 1) ^ 2) * wC (k0 + 1) s ^ 2) := by ring
        _ ≤ 16 * mm (k0 + 1) ^ 2 * (1 + mm (k0 + 1) ^ 2) *
              (mC (k0 + 1) (mm (k0 + 1)) ^ 2 * (1 - (mm (k0 + 1) - s) / 2) ^ 2) +
              3 * mC (k0 + 1) (mm (k0 + 1)) ^ 2 * (mm (k0 + 1) - s) ^ 2 * (1 + s ^ 2) := by
            gcongr
        _ = mC (k0 + 1) (mm (k0 + 1)) ^ 2 * (16 * mm (k0 + 1) ^ 2 * (1 + mm (k0 + 1) ^ 2) *
              (1 - (mm (k0 + 1) - s) / 2) ^ 2 + 3 * (mm (k0 + 1) - s) ^ 2 * (1 + s ^ 2)) := by ring
        _ ≤ mC (k0 + 1) (mm (k0 + 1)) ^ 2 * (16 * mm (k0 + 1) ^ 2 * (1 + s ^ 2)) :=
            mul_le_mul_of_nonneg_left hP (by positivity)
        _ = 16 * mm (k0 + 1) ^ 2 * ((1 + s ^ 2) * mC (k0 + 1) (mm (k0 + 1)) ^ 2) := by ring
    exact le_of_mul_le_mul_left key (by have := mm_pos (k0 + 1); positivity)

/-! ### The closed row -/

/-- `κ = (1 + m²) / (m M(m))` (`L(m) = m M(m)`). -/
noncomputable def kap (k : ℕ) : ℝ := (1 + mm k ^ 2) / (mm k * mC k (mm k))

/-- `ρ₂(s) = κ (s M(s) + W(s)) / (1 + s²)`. -/
noncomputable def rho2 (k : ℕ) (s : ℝ) : ℝ := kap k * (s * mC k s + wC k s) / (1 + s ^ 2)

/-- `ρ₁(s) = κ M(s) - s ρ₂(s)`. -/
noncomputable def rho1 (k : ℕ) (s : ℝ) : ℝ := kap k * mC k s - s * rho2 k s

/-- The row against the start features `(s, s²)`: `κ L(s)`, zero at the roots of `L`. -/
theorem rho_dot (k : ℕ) (s : ℝ) : s * rho1 k s + s ^ 2 * rho2 k s = kap k * (s * mC k s) := by
  rw [rho1]; ring

theorem wC_top (k : ℕ) : wC k (mm k) = 0 := by
  rw [wC, sub_self]; simp

theorem rho2_top (k : ℕ) : rho2 k (mm k) = 1 := by
  have h0 := mC_top_pos k
  have hm := mm_pos k
  rw [rho2, wC_top, add_zero, kap]
  field_simp

theorem rho1_top (k : ℕ) : rho1 k (mm k) = 1 / mm k := by
  have h0 := mC_top_pos k
  have hm := mm_pos k
  rw [rho1, rho2_top, kap]
  field_simp
  ring

/-- The identity `(1 + s²) (ρ₁² + ρ₂²) = κ² (M² + W²)`. -/
theorem rho_norm (k : ℕ) (s : ℝ) :
    (1 + s ^ 2) * (rho1 k s ^ 2 + rho2 k s ^ 2) = kap k ^ 2 * (mC k s ^ 2 + wC k s ^ 2) := by
  have hs : (0 : ℝ) < 1 + s ^ 2 := by positivity
  rw [rho1, rho2]
  field_simp
  ring

/-- **The contraction of the closed row**: `m² (ρ₁² + ρ₂²) ≤ 1 + m²` on `[-m, m]` for every even
`m ≥ 6`. -/
theorem rho_contr (k : ℕ) (hk : 2 ≤ k) (s : ℝ) (h1 : -mm k ≤ s) (h2 : s ≤ mm k) :
    mm k ^ 2 * (rho1 k s ^ 2 + rho2 k s ^ 2) ≤ 1 + mm k ^ 2 := by
  have hC := contr k hk s h1 h2
  have hN := rho_norm k s
  have h0 := mC_top_pos k
  have hm := mm_pos k
  have hs : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hkap : mm k ^ 2 * kap k ^ 2 = (1 + mm k ^ 2) ^ 2 / mC k (mm k) ^ 2 := by
    rw [kap]; field_simp
  have key : (1 + s ^ 2) * (mm k ^ 2 * (rho1 k s ^ 2 + rho2 k s ^ 2)) ≤
      (1 + s ^ 2) * (1 + mm k ^ 2) := by
    calc (1 + s ^ 2) * (mm k ^ 2 * (rho1 k s ^ 2 + rho2 k s ^ 2))
        = mm k ^ 2 * kap k ^ 2 * (mC k s ^ 2 + wC k s ^ 2) := by
          linear_combination mm k ^ 2 * hN
      _ = (1 + mm k ^ 2) * ((1 + mm k ^ 2) * (mC k s ^ 2 + wC k s ^ 2)) / mC k (mm k) ^ 2 := by
          rw [hkap]; ring
      _ ≤ (1 + mm k ^ 2) * ((1 + s ^ 2) * mC k (mm k) ^ 2) / mC k (mm k) ^ 2 := by gcongr
      _ = (1 + s ^ 2) * (1 + mm k ^ 2) := by field_simp
  exact le_of_mul_le_mul_left key hs

/-- Satisfiability witness of the hypotheses of `contr` and `rho_contr` (a regression guard on one
fixed instance, not evidence): `m = 6`, `s = 0`. -/
theorem contr_witness : mm 2 ^ 2 * (rho1 2 0 ^ 2 + rho2 2 0 ^ 2) ≤ 1 + mm 2 ^ 2 :=
  rho_contr 2 le_rfl 0 (by have := mm_pos 2; linarith) (mm_pos 2).le

end Contr

end ExactGapFamilyTwo
