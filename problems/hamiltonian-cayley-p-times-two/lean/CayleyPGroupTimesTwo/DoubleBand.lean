import CayleyPGroupTimesTwo.TwistedPrism

set_option autoImplicit false

/-!
# The double band

Setting as in `TwistedPrism.lean`: `ψ : G → G₁` onto with `|ker ψ| = p`, `θ : G₁ → Q`,
`ker (θ ∘ ψ)` central of exponent `p`; a Hamiltonian cycle `t` of `K ≤ Q` (`|K| = 2k`) commuting
with `θ (ψ c)`, and `R` layers of `c` over `K`, `|G₁| = 2kp · R`. The grid has `2kp` columns (the
cycle of `K` traversed `p` times) and `R` rows.

The walk in `G₁`: from `(0, 0)` to the right through a **lower band** and
back to the left through an **upper band**. The columns `2i - 1, 2i` (`1 ≤ i < kp`) form the block
`i` of height `h i`: the lower band runs up the column `2i - 1` on the rows `[0, h i)` and down the
column `2i`; the upper band runs down the column `2i` on the rows `[h i, R)` and up the column
`2i - 1`. The column `2kp - 1` is traversed upward in full, the column `0` downward in full at the
end. The profile `h` is `k`-periodic with `1 ≤ h i < R`; `h ≡ 1` is the twisted prism.

With `γ j = c⁻¹ (t j)⁻¹ c (t j)` (central), a right step across the column edge `j` at the row `e`
multiplies the central part of the vertex by `γ j ^ e`. The lower band crosses the edge `j` at the
row `bandLo h j` (`0` for even `j`, `h - 1` for odd `j`), the upper band at `bandHi h R j` (`R - 1`
for even `j`, `h` for odd `j`). The vertex of a grid point is `walkProd t col * c ^ e * Φ`, with
`Φ = WL col = ∏_{j < col} γ j ^ bandLo h j` in the lower band and `Φ = C * WU col` in the upper
band, `WU col = ∏_{j < col} γ j ^ bandHi h R j`, `C = WL (2kp - 1) * WU (2kp - 1)⁻¹`. Per period of
`2k` columns the two bands move by `w * WL (2k)` and `w * WU (2k)` (`w = walkProd t (2k)`), so the
vertices are distinct in `G₁` when both have nontrivial image; the voltage is `C = γ (2k - 1)`,
independent of the profile, trivial in `G₁` and of order `p` in `G`.

* `bandSucc`, `bandIdx`, `bandStep`: the walk as an iterated successor map on the grid, with an
  explicit index that increases by one at every step (the walk visits the grid points without
  repetition; no enumeration of the grid).
* `hasHamiltonianCycle_of_double_band`: the statement above.

Uniform in `p`, `k`, `R` and the profile `h`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

/-- The height of the lower band in the column `col`: the value of the profile at the block
`(col + 1) / 2`. -/
def bandHt (h : ℕ → ℕ) (col : ℕ) : ℕ := h ((col + 1) / 2)

/-- `bandSum h i = h 1 + ⋯ + h i`: the lower band before the block `i + 1` has `2 bandSum h i`
vertices besides `(0, 0)`. -/
def bandSum (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => bandSum h i + h (i + 1)

/-- The position in the walk of the grid point `g = (col, row)`, `M = kp`. -/
def bandIdx (h : ℕ → ℕ) (M R : ℕ) (g : ℕ × ℕ) : ℕ :=
  if g.1 = 0 then (if g.2 = 0 then 0 else 2 * M * R - g.2)
  else if g.1 % 2 = 1 then
    1 + 2 * bandSum h (g.1 / 2) + g.2 +
      (if g.2 < bandHt h g.1 then 0 else 2 * ((M - 1 - g.1 / 2) * R))
  else
    2 * bandSum h (g.1 / 2) + (if g.2 < bandHt h g.1 then 0 else 2 * ((M - g.1 / 2) * R)) - g.2

/-- The successor of the grid point `g` on the walk. -/
def bandSucc (h : ℕ → ℕ) (M R : ℕ) (g : ℕ × ℕ) : ℕ × ℕ :=
  if g.1 = 0 then (if g.2 = 0 then (1, 0) else (0, g.2 - 1))
  else if g.1 = 2 * M - 1 then (if g.2 + 1 < R then (g.1, g.2 + 1) else (g.1 - 1, R - 1))
  else if g.2 < bandHt h g.1 then
    if g.1 % 2 = 1 then (if g.2 + 1 < bandHt h g.1 then (g.1, g.2 + 1) else (g.1 + 1, g.2))
    else (if g.2 = 0 then (g.1 + 1, 0) else (g.1, g.2 - 1))
  else
    if g.1 % 2 = 0 then (if bandHt h g.1 < g.2 then (g.1, g.2 - 1) else (g.1 - 1, g.2))
    else (if g.2 + 1 < R then (g.1, g.2 + 1) else (g.1 - 1, R - 1))

/-- The lower band of the first `i` blocks and the rest of the grid fit into the grid. -/
theorem bandSum_bound {h : ℕ → ℕ} {M R : ℕ} (hh : ∀ i, 1 ≤ h i ∧ h i < R) :
    ∀ i, i ≤ M → bandSum h i + (M - i) * R + i ≤ M * R := by
  intro i
  induction i with
  | zero => intro _; simp [bandSum]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 : (M - i) * R = (M - (i + 1)) * R + R := by
      rw [show M - i = (M - (i + 1)) + 1 by omega, add_mul, one_mul]
    have h3 := hh (i + 1)
    simp only [bandSum]
    omega

/-- The index of a grid point is below the number of grid points. -/
theorem bandIdx_lt {h : ℕ → ℕ} {M R : ℕ} (hM : 2 ≤ M) (hh : ∀ i, 1 ≤ h i ∧ h i < R)
    {g : ℕ × ℕ} (hg1 : g.1 < 2 * M) (hg2 : g.2 < R) : bandIdx h M R g < 2 * M * R := by
  obtain ⟨col, e⟩ := g
  simp only at hg1 hg2
  have hMR : 2 * M * R = 2 * (M * R) := by ring
  have hMR2 : 2 * R ≤ M * R := Nat.mul_le_mul_right R hM
  rcases Nat.even_or_odd' col with ⟨i, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [bandIdx]; split_ifs <;> omega
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hb := bandSum_bound (M := M) hh (i + 1) (by omega)
      have e1 : 2 * (i + 1) / 2 = i + 1 := by omega
      have e2 : 2 * (i + 1) % 2 = 0 := by omega
      simp only [bandIdx, e1, e2]
      split_ifs <;> omega
  · have hb := bandSum_bound (M := M) hh i (by omega)
    have h2 : (M - i) * R = (M - 1 - i) * R + R := by
      rw [show M - i = (M - 1 - i) + 1 by omega, add_mul, one_mul]
    have e1 : (2 * i + 1) / 2 = i := by omega
    have e2 : (2 * i + 1) % 2 = 1 := by omega
    simp only [bandIdx, e1, e2]
    split_ifs <;> omega

section Eval

variable (h : ℕ → ℕ) (M R : ℕ)

theorem bandIdx_zero_zero : bandIdx h M R (0, 0) = 0 := by simp [bandIdx]

theorem bandIdx_zero {e : ℕ} (he : e ≠ 0) : bandIdx h M R (0, e) = 2 * M * R - e := by
  simp [bandIdx, he]

theorem bandIdx_odd (i e : ℕ) : bandIdx h M R (2 * i + 1, e) =
    1 + 2 * bandSum h i + e + (if e < h (i + 1) then 0 else 2 * ((M - 1 - i) * R)) := by
  have e1 : (2 * i + 1) / 2 = i := by omega
  have e2 : (2 * i + 1) % 2 = 1 := by omega
  have e3 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  simp only [bandIdx, bandHt, e1, e2, e3, if_neg (show 2 * i + 1 ≠ 0 by omega), if_true]

theorem bandIdx_even (i e : ℕ) : bandIdx h M R (2 * i + 2, e) =
    2 * bandSum h (i + 1) + (if e < h (i + 1) then 0 else 2 * ((M - 1 - i) * R)) - e := by
  have e1 : (2 * i + 2) / 2 = i + 1 := by omega
  have e2 : (2 * i + 2) % 2 = 0 := by omega
  have e3 : (2 * i + 2 + 1) / 2 = i + 1 := by omega
  have e4 : M - (i + 1) = M - 1 - i := by omega
  simp only [bandIdx, bandHt, e1, e2, e3, e4, if_neg (show 2 * i + 2 ≠ 0 by omega),
    if_neg (show ¬ (0 = 1) by omega)]

theorem bandSucc_zero (e : ℕ) : bandSucc h M R (0, e) = if e = 0 then (1, 0) else (0, e - 1) := by
  simp [bandSucc]

theorem bandSucc_last {i e : ℕ} (hi : i + 1 = M) : bandSucc h M R (2 * i + 1, e) =
    if e + 1 < R then (2 * i + 1, e + 1) else (2 * i, R - 1) := by
  simp only [bandSucc, if_neg (show 2 * i + 1 ≠ 0 by omega),
    if_pos (show 2 * i + 1 = 2 * M - 1 by omega), show 2 * i + 1 - 1 = 2 * i by omega]

theorem bandSucc_odd {i e : ℕ} (hi : i + 1 < M) : bandSucc h M R (2 * i + 1, e) =
    if e < h (i + 1) then (if e + 1 < h (i + 1) then (2 * i + 1, e + 1) else (2 * i + 2, e))
    else (if e + 1 < R then (2 * i + 1, e + 1) else (2 * i, R - 1)) := by
  have e2 : (2 * i + 1) % 2 = 1 := by omega
  have e3 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  simp only [bandSucc, bandHt, e2, e3, if_neg (show 2 * i + 1 ≠ 0 by omega),
    if_neg (show 2 * i + 1 ≠ 2 * M - 1 by omega), show 2 * i + 1 - 1 = 2 * i by omega,
    show 2 * i + 1 + 1 = 2 * i + 2 by omega, if_true, if_neg (show ¬ (1 = 0) by omega)]

theorem bandSucc_even {i e : ℕ} : bandSucc h M R (2 * i + 2, e) =
    if e < h (i + 1) then (if e = 0 then (2 * (i + 1) + 1, 0) else (2 * i + 2, e - 1))
    else (if h (i + 1) < e then (2 * i + 2, e - 1) else (2 * i + 1, e)) := by
  have e2 : (2 * i + 2) % 2 = 0 := by omega
  have e3' : (2 * (i + 1) + 1) / 2 = i + 1 := by omega
  simp only [bandSucc, bandHt, e2, if_neg (show 2 * i + 2 ≠ 0 by omega),
    show 2 * i + 2 + 1 = 2 * (i + 1) + 1 by omega, e3', show 2 * i + 2 - 1 = 2 * i + 1 by omega,
    if_neg (show ¬ (0 = 1) by omega), if_true]
  by_cases hM : 2 * i + 2 = 2 * M - 1
  · omega
  · rw [if_neg hM]

end Eval

/-- The successor of a grid point other than the last point `(0, 1)` lies in the grid and has the
next index. -/
theorem bandStep {h : ℕ → ℕ} {M R : ℕ} (hM : 2 ≤ M) (hh : ∀ i, 1 ≤ h i ∧ h i < R)
    {g : ℕ × ℕ} (hg1 : g.1 < 2 * M) (hg2 : g.2 < R) (hne : g ≠ (0, 1)) :
    (bandSucc h M R g).1 < 2 * M ∧ (bandSucc h M R g).2 < R ∧
      bandIdx h M R (bandSucc h M R g) = bandIdx h M R g + 1 := by
  obtain ⟨col, e⟩ := g
  simp only at hg1 hg2
  have hMR : 2 * M * R = 2 * (M * R) := by ring
  have hMR2 : 2 * R ≤ M * R := Nat.mul_le_mul_right R hM
  have h0 := hh 0
  rcases Nat.even_or_odd' col with ⟨i, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · -- column 0
      have hne' : e ≠ 1 := fun h' => hne (by rw [h'])
      rw [mul_zero, bandSucc_zero]
      split_ifs with he
      · subst he
        refine ⟨by simp only; omega, by simp only; omega, ?_⟩
        rw [bandIdx_zero_zero, show (1, 0) = (2 * 0 + 1, 0) from rfl, bandIdx_odd]
        have := hh 1
        simp only [bandSum, zero_add]
        split_ifs <;> omega
      · rw [bandIdx_zero _ _ _ he, bandIdx_zero _ _ _ (by omega)]
        simp only
        omega
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      -- even column 2i+2, block i+1
      rw [show 2 * (i + 1) = 2 * i + 2 by ring] at hg1 ⊢
      have hb := bandSum_bound (M := M) hh (i + 1) (by omega)
      have hs1 : bandSum h (i + 1) = bandSum h i + h (i + 1) := rfl
      have hs2 : bandSum h (i + 1 + 1) = bandSum h (i + 1) + h (i + 1 + 1) := rfl
      have hhi := hh (i + 1)
      have hhi2 := hh (i + 1 + 1)
      have hm : R ≤ (M - 1 - i) * R := Nat.le_mul_of_pos_left R (by omega)
      rw [bandSucc_even]
      split_ifs with h1 h2 h3 <;> simp only
      · refine ⟨by omega, by omega, ?_⟩
        rw [bandIdx_odd, bandIdx_even, if_pos h1]
        split_ifs <;> omega
      · refine ⟨by omega, by omega, ?_⟩
        rw [bandIdx_even, bandIdx_even, if_pos h1, if_pos (by omega)]
        omega
      · refine ⟨by omega, by omega, ?_⟩
        rw [bandIdx_even, bandIdx_even, if_neg h1, if_neg (by omega)]
        omega
      · refine ⟨by omega, by omega, ?_⟩
        rw [bandIdx_odd, bandIdx_even, if_neg h1]
        omega
  · -- odd column 2i+1
    have hb := bandSum_bound (M := M) hh i (by omega)
    have hs1 : bandSum h (i + 1) = bandSum h i + h (i + 1) := rfl
    have hhi := hh (i + 1)
    have hhi0 := hh i
    have h2 : (M - i) * R = (M - 1 - i) * R + R := by
      rw [show M - i = (M - 1 - i) + 1 by omega, add_mul, one_mul]
    -- the target `(2i, R - 1)` of a left step at the top row
    have hleft : 2 * i < 2 * M ∧ R - 1 < R ∧
        bandIdx h M R (2 * i, R - 1) = 2 * bandSum h i + 2 * ((M - i) * R) - (R - 1) := by
      refine ⟨by omega, by omega, ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [mul_zero, bandIdx_zero _ _ _ (by omega)]
        simp only [bandSum, Nat.sub_zero]
        omega
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have hb' := hh i
        rw [show 2 * (i + 1) = 2 * i + 2 by ring, bandIdx_even, if_neg (by omega),
          show M - 1 - i = M - (i + 1) by omega]
    rcases Nat.lt_or_ge (i + 1) M with hiM | hiM
    · rw [bandSucc_odd _ _ _ hiM]
      have h3 : (M - (i + 1)) * R = (M - 1 - i) * R := by
        rw [show M - (i + 1) = M - 1 - i by omega]
      split_ifs with h1 h4 h5 <;> simp only
      · refine ⟨by omega, by omega, ?_⟩
        rw [bandIdx_odd, bandIdx_odd, if_pos h1, if_pos h4]
        omega
      · refine ⟨by omega, by omega, ?_⟩
        rw [bandIdx_odd, bandIdx_even, if_pos h1]
        omega
      · refine ⟨by omega, by omega, ?_⟩
        rw [bandIdx_odd, bandIdx_odd, if_neg h1, if_neg (by omega)]
        omega
      · obtain ⟨l1, l2, l3⟩ := hleft
        refine ⟨l1, l2, ?_⟩
        rw [l3, bandIdx_odd, if_neg h1]
        omega
    · have hiM' : i + 1 = M := by omega
      rw [bandSucc_last _ _ _ hiM']
      split_ifs with h1 <;> simp only
      · refine ⟨by omega, by omega, ?_⟩
        rw [bandIdx_odd, bandIdx_odd, show M - 1 - i = 0 by omega]
        split_ifs <;> omega
      · obtain ⟨l1, l2, l3⟩ := hleft
        refine ⟨l1, l2, ?_⟩
        rw [l3, bandIdx_odd, show M - 1 - i = 0 by omega, show M - i = 1 by omega]
        split_ifs <;> omega

section Group

open SimpleGraph

variable {G : Type} [Group G]

/-- The row at which the lower band crosses the column edge `j`. -/
def bandLo (h : ℕ → ℕ) (j : ℕ) : ℕ := if j % 2 = 0 then 0 else bandHt h j - 1

/-- The row at which the upper band crosses the column edge `j`. -/
def bandHi (h : ℕ → ℕ) (R j : ℕ) : ℕ := if j % 2 = 0 then R - 1 else bandHt h j

/-- The central part of the vertex at the grid point `g`. -/
def bandPhi (h : ℕ → ℕ) (A B : ℕ → G) (C : G) (g : ℕ × ℕ) : G :=
  if g.1 = 0 ∧ g.2 ≠ 0 then C else if g.2 < bandHt h g.1 then A g.1 else C * B g.1

section EvalG

variable (h : ℕ → ℕ) (A B : ℕ → G) (C : G)

theorem bandPhi_zero_zero (h0 : 1 ≤ h 0) : bandPhi h A B C (0, 0) = A 0 := by
  have e0 : bandHt h 0 = h 0 := rfl
  simp only [bandPhi, e0, ne_eq, not_true_eq_false, and_false, if_false]
  rw [if_pos (by omega)]

theorem bandPhi_zero {e : ℕ} (he : e ≠ 0) : bandPhi h A B C (0, e) = C := by
  simp [bandPhi, he]

theorem bandPhi_odd (i e : ℕ) : bandPhi h A B C (2 * i + 1, e) =
    if e < h (i + 1) then A (2 * i + 1) else C * B (2 * i + 1) := by
  simp only [bandPhi, bandHt, show (2 * i + 1 + 1) / 2 = i + 1 by omega,
    if_neg (show ¬ (2 * i + 1 = 0 ∧ e ≠ 0) by omega)]

theorem bandPhi_even (i e : ℕ) : bandPhi h A B C (2 * i + 2, e) =
    if e < h (i + 1) then A (2 * i + 2) else C * B (2 * i + 2) := by
  simp only [bandPhi, bandHt, show (2 * i + 2 + 1) / 2 = i + 1 by omega,
    if_neg (show ¬ (2 * i + 2 = 0 ∧ e ≠ 0) by omega)]

theorem bandLo_odd (i : ℕ) : bandLo h (2 * i + 1) = h (i + 1) - 1 := by
  simp only [bandLo, bandHt, show (2 * i + 1) % 2 = 1 by omega,
    show (2 * i + 1 + 1) / 2 = i + 1 by omega, if_neg (show ¬ (1 = 0) by omega)]

theorem bandLo_even (i : ℕ) : bandLo h (2 * i) = 0 := by
  simp only [bandLo, show 2 * i % 2 = 0 by omega, if_true]

theorem bandHi_odd (R i : ℕ) : bandHi h R (2 * i + 1) = h (i + 1) := by
  simp only [bandHi, bandHt, show (2 * i + 1) % 2 = 1 by omega,
    show (2 * i + 1 + 1) / 2 = i + 1 by omega, if_neg (show ¬ (1 = 0) by omega)]

theorem bandHi_even (R i : ℕ) : bandHi h R (2 * i) = R - 1 := by
  simp only [bandHi, show 2 * i % 2 = 0 by omega, if_true]

end EvalG

/-- **The double band.** See the module docstring. As `hasHamiltonianCycle_of_twisted_prism`,
with a `k`-periodic profile `h`, `1 ≤ h i < R`, and the two conditions `ψ (w * WL (2k)) ≠ 1`,
`ψ (w * WU (2k)) ≠ 1` for the per-period moves of the lower and the upper band. -/
theorem hasHamiltonianCycle_of_double_band {G₁ Q : Type} [Group G₁] [Group Q] [Fintype G]
    [DecidableEq G] [Fintype G₁] (ψ : G →* G₁) (hψ : Function.Surjective ψ) {p : ℕ}
    (hp : p.Prime) (hcardker : Nat.card ψ.ker = p) (θ : G₁ →* Q)
    (hcen : ∀ x, θ (ψ x) = 1 → ∀ g : G, g * x = x * g)
    (hexp : ∀ x, θ (ψ x) = 1 → x ^ p = 1)
    (S : Set G) {c : G} (hc : c ∈ S) (K : Subgroup Q) {k R : ℕ} (hk : 1 ≤ k)
    (t : ℕ → G) (ht : ∀ j, t j ∈ S ∨ (t j)⁻¹ ∈ S) (htper : ∀ j, t (j + 2 * k) = t j)
    (htK : ∀ j, θ (ψ (t j)) ∈ K)
    (hcomm : ∀ j, θ (ψ c) * θ (ψ (t j)) = θ (ψ (t j)) * θ (ψ c))
    (htclose : θ (ψ (walkProd t (2 * k))) = 1)
    (htinj : ∀ j j', j < 2 * k → j' < 2 * k →
      θ (ψ (walkProd t j)) = θ (ψ (walkProd t j')) → j = j')
    (hcK : ∀ e, 0 < e → e < R → θ (ψ c) ^ e ∉ K)
    (hcard : Fintype.card G₁ = 2 * (k * p) * R)
    (h : ℕ → ℕ) (hhper : ∀ i, h (i + k) = h i) (hh : ∀ i, 1 ≤ h i ∧ h i < R)
    (hlast : ψ (c⁻¹ * (t (2 * k - 1))⁻¹ * c * t (2 * k - 1)) = 1)
    (hlast1 : c⁻¹ * (t (2 * k - 1))⁻¹ * c * t (2 * k - 1) ≠ 1)
    (hwL : ψ (walkProd t (2 * k) *
      walkProd (fun j => (c⁻¹ * (t j)⁻¹ * c * t j) ^ bandLo h j) (2 * k)) ≠ 1)
    (hwH : ψ (walkProd t (2 * k) *
      walkProd (fun j => (c⁻¹ * (t j)⁻¹ * c * t j) ^ bandHi h R j) (2 * k)) ≠ 1)
    (h3 : 3 ≤ Fintype.card G) : HasHamiltonianCycle (mulCayley S) := by
  classical
  have := Fact.mk hp
  have hp2 := hp.two_le
  obtain ⟨M, hMdef⟩ : ∃ M, M = k * p := ⟨_, rfl⟩
  have hM : 2 ≤ M := by rw [hMdef]; nlinarith
  have hR : 2 ≤ R := by have := hh 0; omega
  -- the twists, opaque
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℕ → G, γ = fun m => c⁻¹ * (t m)⁻¹ * c * t m := ⟨_, rfl⟩
  have hγker : ∀ m, θ (ψ (γ m)) = 1 := by
    intro m
    rw [hγdef]
    change θ (ψ (c⁻¹ * (t m)⁻¹ * c * t m)) = 1
    simp only [map_mul, map_inv]
    calc (θ (ψ c))⁻¹ * (θ (ψ (t m)))⁻¹ * θ (ψ c) * θ (ψ (t m))
        = (θ (ψ c))⁻¹ * ((θ (ψ (t m)))⁻¹ * (θ (ψ c) * θ (ψ (t m)))) := by
          simp only [mul_assoc]
      _ = 1 := by rw [hcomm m, inv_mul_cancel_left, inv_mul_cancel]
  have hγc : ∀ m g, g * γ m = γ m * g := fun m => hcen _ (hγker m)
  have hct : ∀ m, c * t m = t m * c * γ m := fun m => by
    rw [hγdef]
    change c * t m = t m * c * (c⁻¹ * (t m)⁻¹ * c * t m)
    group
  have hcet : ∀ m e, c ^ e * t m = t m * c ^ e * γ m ^ e := by
    intro m e
    induction e with
    | zero => simp
    | succ e ih =>
      have hγe : ∀ g, g * γ m ^ e = γ m ^ e * g := fun g =>
        ((show Commute g (γ m) from hγc m g).pow_right e).eq
      rw [pow_succ', mul_assoc, ih, pow_succ']
      simp only [← mul_assoc]
      rw [hct, mul_assoc (t m * c) (γ m) (c ^ e), ← hγc m (c ^ e)]
      simp only [mul_assoc]
  have hγper : ∀ j, γ (j + 2 * k) = γ j := fun j => by rw [hγdef]; simp only [htper]
  have hHtper : ∀ j, bandHt h (j + 2 * k) = bandHt h j := fun j => by
    unfold bandHt; rw [show (j + 2 * k + 1) / 2 = (j + 1) / 2 + k by omega, hhper]
  have hLoper : ∀ j, bandLo h (j + 2 * k) = bandLo h j := fun j => by
    unfold bandLo; rw [hHtper, show (j + 2 * k) % 2 = j % 2 by omega]
  have hHiper : ∀ j, bandHi h R (j + 2 * k) = bandHi h R j := fun j => by
    unfold bandHi; rw [hHtper, show (j + 2 * k) % 2 = j % 2 by omega]
  obtain ⟨ΓL, hΓLdef⟩ : ∃ Γ : ℕ → G, Γ = fun j => γ j ^ bandLo h j := ⟨_, rfl⟩
  obtain ⟨ΓU, hΓUdef⟩ : ∃ Γ : ℕ → G, Γ = fun j => γ j ^ bandHi h R j := ⟨_, rfl⟩
  have hΓLper : ∀ j, ΓL (j + 2 * k) = ΓL j := fun j => by rw [hΓLdef]; simp only [hγper, hLoper]
  have hΓUper : ∀ j, ΓU (j + 2 * k) = ΓU j := fun j => by rw [hΓUdef]; simp only [hγper, hHiper]
  set H := (θ.comp ψ).ker with hHdef
  have hmemH : ∀ x, x ∈ H ↔ θ (ψ x) = 1 := fun x => by rw [hHdef, MonoidHom.mem_ker]; rfl
  have hΓLker : ∀ j, ΓL j ∈ H := fun j => by
    rw [hmemH, hΓLdef]; simp only [map_pow, hγker, one_pow]
  have hΓUker : ∀ j, ΓU j ∈ H := fun j => by
    rw [hmemH, hΓUdef]; simp only [map_pow, hγker, one_pow]
  obtain ⟨WL, hWLdef⟩ : ∃ W : ℕ → G, W = walkProd ΓL := ⟨_, rfl⟩
  obtain ⟨WU, hWUdef⟩ : ∃ W : ℕ → G, W = walkProd ΓU := ⟨_, rfl⟩
  have hWLker : ∀ n, WL n ∈ H := fun n => by rw [hWLdef]; exact walkProd_mem hΓLker n
  have hWUker : ∀ n, WU n ∈ H := fun n => by rw [hWUdef]; exact walkProd_mem hΓUker n
  have hcenH : ∀ x, x ∈ H → ∀ g : G, g * x = x * g := fun x hx => hcen x ((hmemH x).1 hx)
  obtain ⟨C, hCdef⟩ : ∃ C : G, C = WL (2 * M - 1) * (WU (2 * M - 1))⁻¹ := ⟨_, rfl⟩
  have hCker : C ∈ H := by
    rw [hCdef]; exact H.mul_mem (hWLker _) (H.inv_mem (hWUker _))
  -- the vertex of a grid point
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℕ × ℕ → G, Φ = bandPhi h WL WU C := ⟨_, rfl⟩
  have hΦker : ∀ g, Φ g ∈ H := by
    intro g
    rw [hΦdef]; unfold bandPhi
    split_ifs
    · exact hCker
    · exact hWLker _
    · exact H.mul_mem hCker (hWUker _)
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ × ℕ → G, f = fun g => walkProd t g.1 * c ^ g.2 * Φ g := ⟨_, rfl⟩
  -- local moves
  have hup : ∀ col e (Z : G), Z ∈ H →
      walkProd t col * c ^ (e + 1) * Z = walkProd t col * c ^ e * Z * c := by
    intro col e Z hZ
    rw [pow_succ, mul_assoc (walkProd t col * c ^ e) Z c, ← hcenH Z hZ c]
    simp only [mul_assoc]
  have hright : ∀ col e (Z : G), Z ∈ H →
      walkProd t (col + 1) * c ^ e * (Z * γ col ^ e) = walkProd t col * c ^ e * Z * t col := by
    intro col e Z hZ
    rw [mul_assoc (walkProd t col * c ^ e) Z (t col), ← hcenH Z hZ (t col),
      walkProd_succ]
    simp only [mul_assoc]
    rw [← mul_assoc (c ^ e) (t col), hcet]
    have hγe : ∀ g, g * γ col ^ e = γ col ^ e * g := fun g =>
      ((show Commute g (γ col) from hγc col g).pow_right e).eq
    simp only [mul_assoc]
    rw [hγe Z]
  -- evaluations
  have hf : ∀ col e, f (col, e) = walkProd t col * c ^ e * Φ (col, e) := fun _ _ => by
    rw [hfdef]
  have hWL0 : WL 0 = 1 := by rw [hWLdef]; rfl
  have hWU0 : WU 0 = 1 := by rw [hWUdef]; rfl
  have hWLs : ∀ n, WL (n + 1) = WL n * γ n ^ bandLo h n := fun n => by
    rw [hWLdef, walkProd_succ, hΓLdef]
  have hCU : ∀ n, C * WU (n + 1) = C * WU n * γ n ^ bandHi h R n := fun n => by
    rw [hWUdef, walkProd_succ, hΓUdef, mul_assoc]
  have hLoE : ∀ n, n % 2 = 0 → bandLo h n = 0 := fun n hn => by simp [bandLo, hn]
  have hHiE : ∀ n, n % 2 = 0 → bandHi h R n = R - 1 := fun n hn => by simp [bandHi, hn]
  have hCUker : ∀ n, C * WU n ∈ H := fun n => H.mul_mem hCker (hWUker n)
  have hΦ00 : Φ (0, 0) = WL 0 := by rw [hΦdef]; exact bandPhi_zero_zero h WL WU C (hh 0).1
  have hΦ0 : ∀ e, e ≠ 0 → Φ (0, e) = C := fun e he => by rw [hΦdef]; exact bandPhi_zero h WL WU C he
  have hΦodd : ∀ i e, Φ (2 * i + 1, e) =
      if e < h (i + 1) then WL (2 * i + 1) else C * WU (2 * i + 1) := fun i e => by
    rw [hΦdef]; exact bandPhi_odd h WL WU C i e
  have hΦeven : ∀ i e, Φ (2 * i + 2, e) =
      if e < h (i + 1) then WL (2 * i + 2) else C * WU (2 * i + 2) := fun i e => by
    rw [hΦdef]; exact bandPhi_even h WL WU C i e
  have hCWU : C * WU (2 * M - 1) = WL (2 * M - 1) := by
    rw [hCdef, inv_mul_cancel_right]
  have hΦlastU : ∀ i e, i + 1 = M → Φ (2 * i + 1, e) = C * WU (2 * i + 1) := by
    intro i e hi
    rw [hΦodd]
    split_ifs
    · rw [show 2 * i + 1 = 2 * M - 1 by omega, hCWU]
    · rfl
  have hΦlastL : ∀ i e, i + 1 = M → Φ (2 * i + 1, e) = WL (2 * i + 1) := by
    intro i e hi
    rw [hΦlastU i e hi, show 2 * i + 1 = 2 * M - 1 by omega, hCWU]
  have hΦleft : ∀ i, Φ (2 * i, R - 1) = C * WU (2 * i) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [mul_zero, hΦ0 _ (by omega), hWU0, mul_one]
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have := hh (i + 1)
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, hΦeven, if_neg (by omega)]
  -- every step of the walk is labelled by `c`, `c⁻¹`, a label of `t` or its inverse
  have hlab : ∀ g : ℕ × ℕ, g.1 < 2 * M → g.2 < R → g ≠ (0, 1) →
      f (bandSucc h M R g) = f g * c ∨ f g = f (bandSucc h M R g) * c ∨
      f (bandSucc h M R g) = f g * t g.1 ∨
      f g = f (bandSucc h M R g) * t (bandSucc h M R g).1 := by
    rintro ⟨col, e⟩ hg1 hg2 hne
    simp only at hg1 hg2
    rcases Nat.even_or_odd' col with ⟨i, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · have hne' : e ≠ 1 := fun h' => hne (by rw [h'])
        rw [mul_zero, bandSucc_zero]
        split_ifs with he
        · subst he
          right; right; left
          have h1 := hh 1
          rw [hf, hf, hΦ00, show ((1 : ℕ), (0 : ℕ)) = (2 * 0 + 1, 0) from rfl, hΦodd,
            if_pos (show 0 < h (0 + 1) by simp only [zero_add]; exact h1.1),
            show 2 * 0 + 1 = 0 + 1 from rfl, hWLs,
            hLoE 0 (by omega)]
          exact hright 0 0 _ (hWLker 0)
        · right; left
          rw [hf, hf, hΦ0 _ he, hΦ0 _ (by omega)]
          have := hup 0 (e - 1) C hCker
          rwa [Nat.sub_add_cancel (by omega)] at this
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [show 2 * (i + 1) = 2 * i + 2 by ring] at hg1 ⊢
        have hhi := hh (i + 1)
        have hhi2 := hh (i + 1 + 1)
        rw [bandSucc_even]
        split_ifs with h1 h2 h3
        · subst h2
          right; right; left
          rw [hf, hf, hΦodd, hΦeven, if_pos (by omega), if_pos h1,
            show 2 * (i + 1) + 1 = 2 * i + 2 + 1 by ring, hWLs, hLoE (2 * i + 2) (by omega)]
          exact hright _ _ _ (hWLker _)
        · right; left
          rw [hf, hf, hΦeven, hΦeven, if_pos h1, if_pos (by omega)]
          have := hup (2 * i + 2) (e - 1) _ (hWLker (2 * i + 2))
          rwa [Nat.sub_add_cancel (by omega)] at this
        · right; left
          rw [hf, hf, hΦeven, hΦeven, if_neg h1, if_neg (by omega)]
          have := hup (2 * i + 2) (e - 1) _ (hCUker (2 * i + 2))
          rwa [Nat.sub_add_cancel (by omega)] at this
        · right; right; right
          simp only
          rw [hf, hf, hΦeven, hΦodd, if_neg h1, if_neg h1,
            show 2 * i + 2 = 2 * i + 1 + 1 by ring, hCU, bandHi_odd h R i,
            show h (i + 1) = e by omega]
          exact hright _ _ _ (hCUker _)
    · have hhi := hh (i + 1)
      rcases Nat.lt_or_ge (i + 1) M with hiM | hiM
      · rw [bandSucc_odd _ _ _ hiM]
        split_ifs with h1 h4 h5
        · left
          rw [hf, hf, hΦodd, hΦodd, if_pos h1, if_pos h4]
          exact hup _ _ _ (hWLker _)
        · right; right; left
          rw [hf, hf, hΦeven, hΦodd, if_pos h1, if_pos h1, show 2 * i + 2 = 2 * i + 1 + 1 by ring,
            hWLs,
            bandLo_odd h i, show h (i + 1) - 1 = e by omega]
          exact hright _ _ _ (hWLker _)
        · left
          rw [hf, hf, hΦodd, hΦodd, if_neg h1, if_neg (by omega)]
          exact hup _ _ _ (hCUker _)
        · right; right; right
          simp only
          rw [hf, hf, hΦodd, if_neg h1, hΦleft, show e = R - 1 by omega, hCU,
            hHiE (2 * i) (by omega)]
          exact hright _ _ _ (hCUker _)
      · have hiM' : i + 1 = M := by omega
        rw [bandSucc_last _ _ _ hiM']
        split_ifs with h1
        · left
          rw [hf, hf, hΦlastL i _ hiM', hΦlastL i _ hiM']
          exact hup _ _ _ (hWLker _)
        · right; right; right
          simp only
          rw [hf, hf, hΦlastU i _ hiM', hΦleft, show e = R - 1 by omega, hCU,
            hHiE (2 * i) (by omega)]
          exact hright _ _ _ (hCUker _)
  -- the voltage `C = γ (2k - 1)`
  have hWUs : ∀ n, WU (n + 1) = WU n * γ n ^ bandHi h R n := fun n => by
    rw [hWUdef, walkProd_succ, hΓUdef]
  have h2M : 2 * M = p * (2 * k) := by rw [hMdef]; ring
  have hWL2M : WL (2 * M) = 1 := by
    rw [hWLdef, h2M, show p * (2 * k) = p * (2 * k) + 0 by rfl, walkProd_mul_add ΓL (2 * k) hΓLper,
      walkProd_zero, mul_one, hexp _ ((hmemH _).1 (walkProd_mem hΓLker _))]
  have hWU2M : WU (2 * M) = 1 := by
    rw [hWUdef, h2M, show p * (2 * k) = p * (2 * k) + 0 by rfl, walkProd_mul_add ΓU (2 * k) hΓUper,
      walkProd_zero, mul_one, hexp _ ((hmemH _).1 (walkProd_mem hΓUker _))]
  have hγlast : γ (2 * M - 1) = γ (2 * k - 1) := by
    have := periodic_add_mul γ (2 * k) hγper (2 * k - 1) (p - 1)
    rw [← this]
    congr 1
    rw [hMdef]
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [show p' + 1 - 1 = p' by omega, show 2 * (k * (p' + 1)) = p' * (2 * k) + 2 * k by ring]
    generalize p' * (2 * k) = X
    omega
  have hCγ : C = γ (2 * k - 1) := by
    have e1 := hWLs (2 * M - 1)
    have e2 := hWUs (2 * M - 1)
    rw [show 2 * M - 1 + 1 = 2 * M by omega, hWL2M] at e1
    rw [show 2 * M - 1 + 1 = 2 * M by omega, hWU2M] at e2
    have hlo : bandLo h (2 * M - 1) = h M - 1 := by
      rw [show 2 * M - 1 = 2 * (M - 1) + 1 by omega, bandLo_odd, show M - 1 + 1 = M by omega]
    have hhi : bandHi h R (2 * M - 1) = h M - 1 + 1 := by
      rw [show 2 * M - 1 = 2 * (M - 1) + 1 by omega, bandHi_odd, show M - 1 + 1 = M by omega]
      have := hh M
      omega
    rw [hlo, hγlast] at e1
    rw [hhi, hγlast, pow_succ] at e2
    rw [hCdef, eq_inv_of_mul_eq_one_left e1.symm, eq_inv_of_mul_eq_one_left e2.symm]
    group
  have hCψ : ψ C = 1 := by rw [hCγ, hγdef]; exact hlast
  have hCord : orderOf C = p := by
    rw [hCγ]
    refine orderOf_eq_prime (hexp _ (hγker _)) ?_
    rw [hγdef]; exact hlast1
  -- the image of a vertex in `G₁` depends only on the band of its grid point
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℕ × ℕ → G,
      Ψ = fun g => if g.2 < bandHt h g.1 then WL g.1 else C * WU g.1 := ⟨_, rfl⟩
  have hψΦ : ∀ g, ψ (Φ g) = ψ (Ψ g) := by
    rintro ⟨col, e⟩
    rw [hΦdef, hΨdef]
    unfold bandPhi
    dsimp only
    by_cases hg : col = 0 ∧ e ≠ 0
    · rw [if_pos hg, hCψ, hg.1, hWL0, hWU0, mul_one]
      split_ifs
      · rw [map_one]
      · rw [hCψ]
    · rw [if_neg hg]
  have hwker : walkProd t (2 * k) ∈ H := (hmemH _).2 htclose
  obtain ⟨w, hwdef⟩ : ∃ w, w = walkProd t (2 * k) := ⟨_, rfl⟩
  rw [← hwdef] at hwker
  have hwt : ∀ q ρ, walkProd t (q * (2 * k) + ρ) = w ^ q * walkProd t ρ := fun q ρ => by
    rw [hwdef]; exact walkProd_mul_add t (2 * k) htper q ρ
  have hHtq : ∀ q ρ, bandHt h (q * (2 * k) + ρ) = bandHt h ρ := fun q ρ => by
    rw [add_comm]; exact periodic_add_mul (bandHt h) (2 * k) hHtper ρ q
  obtain ⟨Mb, hMbdef⟩ : ∃ Mb : ℕ × ℕ → G,
      Mb = fun g => if g.2 < bandHt h g.1 then WL (2 * k) else WU (2 * k) := ⟨_, rfl⟩
  have hMbker : ∀ g, Mb g ∈ H := fun g => by
    rw [hMbdef]; dsimp only; split_ifs
    · exact hWLker _
    · exact hWUker _
  have hΨsplit : ∀ q ρ e, Ψ (q * (2 * k) + ρ, e) = Mb (ρ, e) ^ q * Ψ (ρ, e) := by
    intro q ρ e
    rw [hΨdef, hMbdef]
    dsimp only
    rw [hHtq]
    split_ifs
    · rw [hWLdef]; exact walkProd_mul_add ΓL (2 * k) hΓLper q ρ
    · rw [hWUdef, walkProd_mul_add ΓU (2 * k) hΓUper q ρ, ← mul_assoc, ← mul_assoc,
        hcenH C hCker]
  have hψf : ∀ g, ψ (f g) = ψ (walkProd t g.1 * c ^ g.2 * Ψ g) := by
    rintro ⟨col, e⟩
    rw [hf, map_mul, map_mul ψ _ (Ψ _), hψΦ]
  have hsplit : ∀ q ρ e, walkProd t (q * (2 * k) + ρ) * c ^ e * Ψ (q * (2 * k) + ρ, e) =
      walkProd t ρ * c ^ e * Ψ (ρ, e) * (w * Mb (ρ, e)) ^ q := by
    intro q ρ e
    have hwq : ∀ g, g * w ^ q = w ^ q * g := fun g =>
      ((show Commute g w from hcenH w hwker g).pow_right q).eq
    have hUq : ∀ g, g * Mb (ρ, e) ^ q = Mb (ρ, e) ^ q * g := fun g =>
      ((show Commute g (Mb (ρ, e)) from hcenH _ (hMbker _) g).pow_right q).eq
    rw [hwt, hΨsplit, (show Commute w (Mb (ρ, e)) from hcenH _ (hMbker _) w).mul_pow]
    simp only [mul_assoc]
    rw [← hwq (walkProd t ρ * (c ^ e * (Mb (ρ, e) ^ q * Ψ (ρ, e))))]
    rw [← hUq (Ψ (ρ, e))]
    simp only [mul_assoc]
    rw [hwq (Mb (ρ, e) ^ q)]
  have hordM : ∀ g, orderOf (ψ (w * Mb g)) = p := by
    intro g
    have hker : θ (ψ (w * Mb g)) = 1 := (hmemH _).1 (H.mul_mem hwker (hMbker g))
    refine orderOf_eq_prime (by rw [← map_pow, hexp _ hker, map_one]) ?_
    rw [hMbdef, hwdef]
    dsimp only
    split_ifs
    · rw [hWLdef, hΓLdef, hγdef]; exact hwL
    · rw [hWUdef, hΓUdef, hγdef]; exact hwH
  -- injectivity on the grid
  have hprefK : ∀ n, θ (ψ (walkProd t n)) ∈ K := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [walkProd_succ, map_mul, map_mul]; exact K.mul_mem ih (htK n)
  have hQmod : ∀ n, θ (ψ (walkProd t n)) = θ (ψ (walkProd t (n % (2 * k)))) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod' n (2 * k)]
    rw [hwt, map_mul, map_mul, map_pow, map_pow, hwdef, htclose, one_pow, one_mul]
  have hrow : ∀ a a' e e', e < R → e' < R →
      θ (ψ (walkProd t a)) * θ (ψ c) ^ e = θ (ψ (walkProd t a')) * θ (ψ c) ^ e' → e = e' := by
    have key : ∀ a a' e e', e' ≤ e → e < R →
        θ (ψ (walkProd t a)) * θ (ψ c) ^ e = θ (ψ (walkProd t a')) * θ (ψ c) ^ e' →
          e = e' := by
      intro a a' e e' hle he h'
      by_contra hne
      apply hcK (e - e') (by omega) (by omega)
      have h4 : θ (ψ (walkProd t a)) * θ (ψ c) ^ (e - e') * θ (ψ c) ^ e' =
          θ (ψ (walkProd t a')) * θ (ψ c) ^ e' := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, h']
      rw [← inv_mul_cancel_left (θ (ψ (walkProd t a))) (θ (ψ c) ^ (e - e')), mul_right_cancel h4]
      exact K.mul_mem (K.inv_mem (hprefK _)) (hprefK _)
    intro a a' e e' he he' h'
    rcases le_total e' e with hle | hle
    · exact key a a' e e' hle he h'
    · exact (key a' a e' e hle he' h'.symm).symm
  have hθf : ∀ g, θ (ψ (f g)) = θ (ψ (walkProd t g.1)) * θ (ψ c) ^ g.2 := by
    rintro ⟨col, e⟩
    rw [hf, map_mul, map_mul, map_mul, map_mul, (hmemH _).1 (hΦker _), mul_one, map_pow, map_pow]
  have hinjg : ∀ g1 g2 : ℕ × ℕ, g1.1 < 2 * M → g1.2 < R → g2.1 < 2 * M → g2.2 < R →
      ψ (f g1) = ψ (f g2) → g1 = g2 := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ ha1 hb1 ha2 hb2 hfg
    simp only at ha1 hb1 ha2 hb2
    have hQ := congrArg θ hfg
    rw [hθf, hθf] at hQ
    dsimp only at hQ
    have hb : b1 = b2 := hrow a1 a2 b1 b2 hb1 hb2 hQ
    subst hb
    have hQ' := mul_right_cancel hQ
    obtain ⟨q1, ρ1, hρ1, rfl⟩ : ∃ q ρ, ρ < 2 * k ∧ a1 = q * (2 * k) + ρ :=
      ⟨a1 / (2 * k), a1 % (2 * k), Nat.mod_lt _ (by omega), (Nat.div_add_mod' a1 (2 * k)).symm⟩
    obtain ⟨q2, ρ2, hρ2, rfl⟩ : ∃ q ρ, ρ < 2 * k ∧ a2 = q * (2 * k) + ρ :=
      ⟨a2 / (2 * k), a2 % (2 * k), Nat.mod_lt _ (by omega), (Nat.div_add_mod' a2 (2 * k)).symm⟩
    have hm : ∀ q ρ, ρ < 2 * k → (q * (2 * k) + ρ) % (2 * k) = ρ := fun q ρ hρ => by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hρ]
    rw [hQmod, hQmod (q2 * (2 * k) + ρ2), hm _ _ hρ1, hm _ _ hρ2] at hQ'
    have hρ : ρ1 = ρ2 := htinj ρ1 ρ2 hρ1 hρ2 hQ'
    subst hρ
    have hq1 : q1 < p := Nat.lt_of_mul_lt_mul_right (a := 2 * k)
      (by rw [← h2M]; exact lt_of_le_of_lt (Nat.le_add_right _ _) ha1)
    have hq2 : q2 < p := Nat.lt_of_mul_lt_mul_right (a := 2 * k)
      (by rw [← h2M]; exact lt_of_le_of_lt (Nat.le_add_right _ _) ha2)
    rw [hψf, hψf] at hfg
    dsimp only at hfg
    rw [hsplit, hsplit, map_mul, map_mul ψ _ ((w * Mb (ρ1, b1)) ^ q2), map_pow, map_pow] at hfg
    have h5 := (pow_inj_mod).1 (mul_left_cancel hfg)
    rw [hordM, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at h5
    rw [h5]
  -- the walk through the grid
  obtain ⟨N, hNdef⟩ : ∃ N, N = 2 * M * R := ⟨_, rfl⟩
  have hN2 : 2 ≤ N := by rw [hNdef]; nlinarith
  have hcardN : Fintype.card G₁ = N := by rw [hcard, hNdef, hMdef]
  obtain ⟨co, hcodef⟩ : ∃ co : ℕ → ℕ × ℕ, co = fun n => (bandSucc h M R)^[n] (0, 0) :=
    ⟨_, rfl⟩
  have hco0 : co 0 = (0, 0) := by rw [hcodef]; rfl
  have hcoS : ∀ n, co (n + 1) = bandSucc h M R (co n) := fun n => by
    rw [hcodef]; exact Function.iterate_succ_apply' _ _ _
  have hidx01 : bandIdx h M R (0, 1) = N - 1 := by
    rw [bandIdx_zero _ _ _ one_ne_zero, hNdef]
  have hcoord : ∀ n, n < N →
      (co n).1 < 2 * M ∧ (co n).2 < R ∧ bandIdx h M R (co n) = n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [hco0, bandIdx_zero_zero]
      exact ⟨by simp only; omega, by simp only; omega, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨a1, a2, a3⟩ := ih (by omega)
      have hne : co n ≠ (0, 1) := by
        intro h01
        rw [h01, hidx01] at a3
        omega
      obtain ⟨b1, b2, b3⟩ := bandStep hM hh a1 a2 hne
      rw [hcoS]
      exact ⟨b1, b2, by rw [b3, a3]⟩
  have hcolast : co (N - 1) = (0, 1) := by
    obtain ⟨a1, a2, a3⟩ := hcoord (N - 1) (by omega)
    by_contra hne
    obtain ⟨b1, b2, b3⟩ := bandStep hM hh a1 a2 hne
    have := bandIdx_lt hM hh b1 b2
    rw [b3, a3] at this
    rw [hNdef] at this
    omega
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → G, v = fun n => if n < N then f (co n) else C := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → G, s = fun n => (v (n % N))⁻¹ * v (n % N + 1) := ⟨_, rfl⟩
  have hvlt : ∀ n, n < N → v n = f (co n) := fun n hn => by rw [hvdef]; exact if_pos hn
  have hvN : v N = C := by rw [hvdef]; exact if_neg (lt_irrefl N)
  have hv0 : v 0 = 1 := by
    rw [hvlt 0 (by omega), hco0, hf, hΦ00, hWL0]
    simp
  have hsn : ∀ n, n < N → s n = (v n)⁻¹ * v (n + 1) := fun n hn => by
    rw [hsdef]; dsimp only; rw [Nat.mod_eq_of_lt hn]
  have hwalk : ∀ n, n ≤ N → walkProd s n = v n := by
    intro n
    induction n with
    | zero => intro _; rw [walkProd_zero, hv0]
    | succ n ih =>
      intro hn
      rw [walkProd_succ, ih (by omega), hsn n (by omega), mul_inv_cancel_left]
  have hper : ∀ i, s (i + N) = s i := fun i => by
    rw [hsdef]; dsimp only; rw [Nat.add_mod_right]
  have hS : ∀ i, i < N → s i ∈ S ∨ (s i)⁻¹ ∈ S := by
    intro i hi
    rw [hsn i hi]
    rcases Nat.lt_or_ge (i + 1) N with hi1 | hi1
    · obtain ⟨a1, a2, a3⟩ := hcoord i hi
      have hne : co i ≠ (0, 1) := by
        intro h01
        rw [h01, hidx01] at a3
        omega
      rw [hvlt i hi, hvlt (i + 1) hi1, hcoS]
      rcases hlab (co i) a1 a2 hne with e | e | e | e
      · rw [e, inv_mul_cancel_left]; exact Or.inl hc
      · rw [e, mul_inv_rev, inv_mul_cancel_right]
        exact Or.inr (by rw [inv_inv]; exact hc)
      · rw [e, inv_mul_cancel_left]; exact ht _
      · rw [e, mul_inv_rev, inv_mul_cancel_right]
        rcases ht (bandSucc h M R (co i)).1 with h' | h'
        · exact Or.inr (by rw [inv_inv]; exact h')
        · exact Or.inl h'
    · have hiN : i = N - 1 := by omega
      rw [hvlt i hi, show i + 1 = N by omega, hvN, hiN, hcolast, hf, hΦ0 1 one_ne_zero,
        walkProd_zero, one_mul, pow_one, mul_inv_rev, mul_assoc, hcenH C hCker c⁻¹,
        inv_mul_cancel_left]
      exact Or.inr (by rw [inv_inv]; exact hc)
  refine factor_group_lemma_hasHamiltonianCycle ψ hψ S s ?_ ?_ ?_ ?_ ?_ h3
  · rw [hcardN]; exact hS
  · rw [hcardN]; exact hper
  · intro i j hi hj hij
    rw [hcardN] at hi hj
    rw [hwalk i hi.le, hwalk j hj.le, hvlt i hi, hvlt j hj] at hij
    obtain ⟨a1, a2, a3⟩ := hcoord i hi
    obtain ⟨b1, b2, b3⟩ := hcoord j hj
    have := hinjg _ _ a1 a2 b1 b2 hij
    rw [← a3, ← b3, this]
  · rw [hcardN, hwalk N le_rfl, hvN, hCψ]
  · rw [hcardN, hwalk N le_rfl, hvN, hCord, hcardker]

end Group

end CayleyPGroupTimesTwo
