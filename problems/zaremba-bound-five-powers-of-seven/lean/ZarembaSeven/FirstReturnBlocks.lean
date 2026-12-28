import ZarembaSeven.FirstReturns

set_option autoImplicit false

namespace ZarembaSeven

open Finset

/-! Blocks and eigenfunctions of a walk with a common column.

A labelling `B` of the points that every map of the list shifts by one map `π`
(`B (σ x) = π (B x)`: an invariant set for `π = id`, a block system with a common shift, a period,
for a cycle `π`) moves along the images of the walk: every image of `x` along a word of length `L`
has the label `π^[L] (B x)` (`walkImg_block`). If every two rows of one power of the count matrix
share a column, every such labelling with `π` injective is constant (`block_const_of_count`):
the group of the maps is transitive and has no block system with a common shift. And then the
iterate has no nonconstant eigenfunction of modulus `r ^ L` (`osc_eigen_eq_zero_of_count`).

For the `36` first returns of length at most `6` at the configuration `0` of `C*(2)` both hold
(`firstReturnsSix_block_const`, `firstReturnsSix_eigen_const`), while the one first return of
length at most `5` keeps a function of an orbit (`minimal_loop_invariant`). -/

section Blocks

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- Every image of `x` along a word of length `L` has the label `π^[L] (B x)`. -/
theorem walkImg_block {β : Type} (σs : List (X → X)) (B : X → β) (π : β → β)
    (hB : ∀ σ ∈ σs, ∀ x, B (σ x) = π (B x)) :
    ∀ L x, ∀ y ∈ walkImg σs L x, B y = π^[L] (B x) := by
  intro L
  induction L with
  | zero =>
    intro x y hy
    simp only [walkImg, List.mem_singleton] at hy
    subst hy
    rfl
  | succ L ih =>
    intro x y hy
    simp only [walkImg, List.mem_flatMap] at hy
    obtain ⟨σ, hσ, hy⟩ := hy
    rw [ih (σ x) y hy, hB σ hσ x, Function.iterate_succ_apply]

omit [Fintype X] in
theorem mem_of_cnt_pos (A : List X) (y : X) (h : 0 < cnt A y) : y ∈ A := by
  unfold cnt at h
  obtain ⟨a, ha⟩ := List.length_pos_iff_exists_mem.mp h
  rw [List.mem_filter, decide_eq_true_eq] at ha
  exact ha.2 ▸ ha.1

/-- A common column of every two rows of one power of the count matrix makes every labelling
that the maps shift by one injective map constant: no invariant set and no period. -/
theorem block_const_of_count (σs : List (X → X)) (L : ℕ)
    (hm : ∀ x x', 1 ≤ ∑ y, min ((countMat σs ^ L) x y) ((countMat σs ^ L) x' y))
    {β : Type} (B : X → β) (π : β → β) (hπ : Function.Injective π)
    (hB : ∀ σ ∈ σs, ∀ x, B (σ x) = π (B x)) (x x' : X) : B x = B x' := by
  have hs := hm x x'
  obtain ⟨y, -, hy⟩ : ∃ y ∈ univ, 0 < min ((countMat σs ^ L) x y) ((countMat σs ^ L) x' y) := by
    by_contra h
    simp only [not_exists, not_and, not_lt] at h
    have h0 : ∑ y, min ((countMat σs ^ L) x y) ((countMat σs ^ L) x' y) = 0 :=
      Finset.sum_eq_zero fun y hy => Nat.le_zero.mp (h y hy)
    omega
  rw [lt_min_iff, ← cnt_walkImg, ← cnt_walkImg] at hy
  have e1 := walkImg_block σs B π hB L x y (mem_of_cnt_pos _ _ hy.1)
  have e2 := walkImg_block σs B π hB L x' y (mem_of_cnt_pos _ _ hy.2)
  exact (hπ.iterate L) (e1.symm.trans e2)

omit [DecidableEq X] in
theorem le_osc [Nonempty X] (G : X → ℝ) (a b : X) : G a - G b ≤ osc G := by
  have h1 := Finset.le_sup' G (mem_univ a)
  have h2 := Finset.inf'_le G (mem_univ b)
  unfold osc
  linarith

/-- Under a common part `m ≥ 1` of every two rows of the `L`-th power, an eigenfunction of the
`L`-th iterate with an eigenvalue of modulus `r ^ L` is constant. -/
theorem osc_eigen_eq_zero_of_count [Nonempty X] (σs : List (X → X)) (L m : ℕ) (hm1 : 1 ≤ m)
    (hm : ∀ x x', m ≤ ∑ y, min ((countMat σs ^ L) x y) ((countMat σs ^ L) x' y))
    (F : X → ℝ) (c : ℝ) (hc : |c| = ((σs.length ^ L : ℕ) : ℝ))
    (hF : (walk σs)^[L] F = fun x => c * F x) : osc F = 0 := by
  have hosc := osc_walk_iterate_le σs L _ (count_certificate σs L m hm) F
  rw [hF] at hosc
  obtain ⟨x₁, -, h₁⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := X)) F
  obtain ⟨x₂, -, h₂⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := X)) F
  have ho : osc F = F x₁ - F x₂ := by unfold osc; rw [h₁, h₂]
  have hlow : |c| * osc F ≤ osc fun x => c * F x := by
    rw [ho, ← abs_of_nonneg (show (0 : ℝ) ≤ F x₁ - F x₂ by rw [← ho]; exact osc_nonneg F),
      ← abs_mul, mul_sub]
    rcases le_total 0 (c * F x₁ - c * F x₂) with h | h
    · rw [abs_of_nonneg h]
      exact le_osc (fun x => c * F x) x₁ x₂
    · rw [abs_of_nonpos h]
      have := le_osc (fun x => c * F x) x₂ x₁
      linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h0 := osc_nonneg F
  rw [hc] at hlow
  nlinarith

end Blocks

/-- The maps of the first returns of length at most `6` at `C*(2)` keep no labelling with an
injective common shift: their group is transitive on `P¹(F_7)` with no period. -/
theorem firstReturnsSix_block_const {β : Type} (B : Option (ZMod 7) → β) (π : β → β)
    (hπ : Function.Injective π) (hB : ∀ σ ∈ loopMaps firstReturnsSix, ∀ x, B (σ x) = π (B x))
    (x x' : Option (ZMod 7)) : B x = B x' :=
  block_const_of_count (loopMaps firstReturnsSix) 1
    (fun x x' => le_trans (by norm_num) (firstReturnsSix_count x x')) B π hπ hB x x'

/-- The walk of the first returns of length at most `6` at `C*(2)` has no nonconstant
eigenfunction with an eigenvalue of modulus `36`. -/
theorem firstReturnsSix_eigen_const (F : Option (ZMod 7) → ℝ) (c : ℝ) (hc : |c| = 36)
    (hF : walk (loopMaps firstReturnsSix) F = fun x => c * F x) : osc F = 0 := by
  have hlen : (loopMaps firstReturnsSix).length = 36 := by
    simp only [loopMaps, List.length_map, firstReturnsSix_length]
  refine osc_eigen_eq_zero_of_count (loopMaps firstReturnsSix) 1 18 (by norm_num)
    firstReturnsSix_count F c ?_ ?_
  · rw [hlen, hc]
    norm_num
  · simpa using hF

end ZarembaSeven
