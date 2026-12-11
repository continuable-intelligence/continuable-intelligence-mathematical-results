import PartitionDiameter.Statement
import PartitionDiameter.Heavy
import PartitionDiameter.Bins

/-!
# The asymptotic bound for all pairs of partitions
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Finset

/-- Many large clusters, for any type of items. -/
theorem exists_within_heavy (ε : ℝ) (hε : 0 < ε) : ∃ C n₀ c : ℕ, ∀ (α : Type) [Fintype α] (n : ℕ)
    (p p' : α → Fin n), shape p = shape p' → n₀ ≤ n → (∀ v, C ≤ shape p v) →
    ∃ t : ℕ, Within p p' t ∧ (t : ℝ) ≤ (4 / 3 + ε) * maxOutDegree p p' + c := by
  obtain ⟨b, hb⟩ := exists_nat_gt (16 / (3 * ε))
  have hb0 : (0 : ℝ) < b := lt_trans (by positivity) hb
  have hb1 : 0 < b := by exact_mod_cast hb0
  refine ⟨4 * b + 4, 4 * ((b + 4) * (2 * b + 9) ^ (b + 2)) + 1, 4 * b + 16, ?_⟩
  intro α _ n p p' hs hn hsize
  obtain ⟨w, hw⟩ := main_heavy_explicit hb1 (by omega) p p' hs hsize
  refine ⟨w.length, ⟨w, le_rfl⟩, ?_⟩
  have h1 : (3 * b * w.length : ℝ) ≤ (maxOutDegree p p' + 3 * b) * (4 * b + 16) := by
    exact_mod_cast hw
  rw [div_lt_iff₀ (by positivity)] at hb
  have h2 : (0 : ℝ) ≤ maxOutDegree p p' := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ (b * (3 * ε) - 16) * maxOutDegree p p' :=
    mul_nonneg (by linarith) h2
  have h4 : (3 * b : ℝ) * w.length ≤
      3 * b * ((4 / 3 + ε) * maxOutDegree p p' + ((4 * b + 16 : ℕ) : ℝ)) := by
    push_cast
    nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- All clusters large: both the case of many and the case of few clusters. -/
theorem exists_within_large (ε : ℝ) (hε : 0 < ε) : ∃ C c : ℕ, ∀ (α : Type) [Fintype α] (n : ℕ)
    (p p' : α → Fin n), shape p = shape p' → (∀ v, C ≤ shape p v) →
    ∃ t : ℕ, Within p p' t ∧ (t : ℝ) ≤ (4 / 3 + ε) * maxOutDegree p p' + c := by
  obtain ⟨C, n₀, c, h⟩ := exists_within_heavy ε hε
  let c' := n₀.factorial * (3 * 2 ^ n₀) + 2
  refine ⟨C, max c c', ?_⟩
  intro α _ n p p' hs hsize
  have h0 : (0 : ℝ) ≤ ε * maxOutDegree p p' := by positivity
  by_cases hn : n₀ ≤ n
  · obtain ⟨t, ht, ht'⟩ := h α n p p' hs hn hsize
    have hc : (c : ℝ) ≤ (max c c' : ℕ) := by exact_mod_cast le_max_left _ _
    exact ⟨t, ht, ht'.trans (by linarith)⟩
  · obtain ⟨t, ht, ht'⟩ := exists_within_bounded (maxOutDegree p p') p p' hs fun v =>
      Finset.le_sup (f := outDegree p p') (Finset.mem_univ v)
    refine ⟨t, ht, ?_⟩
    rw [Fintype.card_fin] at ht'
    have h1 : n.factorial * (3 * 2 ^ n) ≤ n₀.factorial * (3 * 2 ^ n₀) :=
      Nat.mul_le_mul (Nat.factorial_le (by omega))
        (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : 3 * t ≤ 4 * maxOutDegree p p' + c' := by omega
    have h3 : (3 * t : ℝ) ≤ 4 * maxOutDegree p p' + c' := by exact_mod_cast h2
    have hc : (c' : ℝ) ≤ (max c c' : ℕ) := by exact_mod_cast le_max_right _ _
    have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
    linarith

/-- The bound for all pairs of partitions. -/
theorem main_asymptotic : StatementAsymptotic := by
  intro ε₀ hε₀
  set ε : ℝ := min ε₀ 1 with hεd
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεε : ε ≤ ε₀ := min_le_left _ _
  obtain ⟨C, c, h⟩ := exists_within_large (ε / 2) (by positivity)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (8 * (C + 1) / ε)
  refine ⟨max (c + 1) (2 * K₀ + 1), ?_⟩
  intro m n p p' hs
  set K := maxOutDegree p p' with hK
  have hKv : ∀ v, outDegree p p' v ≤ K := fun v =>
    Finset.le_sup (f := outDegree p p') (Finset.mem_univ v)
  have hKε : ε * (K : ℝ) ≤ ε₀ * K := mul_le_mul_of_nonneg_right hεε (Nat.cast_nonneg _)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  by_cases hsmall : K ≤ K₀
  · obtain ⟨w, hw⟩ := exists_walk_threeHalves K p p' hs hKv
    refine ⟨w, ?_⟩
    have h1 : w.length ≤ 2 * K₀ + 1 := by omega
    have h2 : (w.length : ℝ) ≤ ((2 * K₀ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((2 * K₀ + 1 : ℕ) : ℝ) ≤ (max (c + 1) (2 * K₀ + 1) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h4 : 0 ≤ (4 / 3 + ε₀) * (K : ℝ) := by positivity
    linarith
  have hKK : (K₀ : ℝ) < K := by exact_mod_cast Nat.not_le.1 hsmall
  rw [div_lt_iff₀ hε] at hK₀
  have hKC : 8 * ((C : ℝ) + 1) ≤ ε * K := by nlinarith
  set τ := ⌊ε / 8 * K⌋₊ with hτ
  have hτ1 : (τ : ℝ) ≤ ε / 8 * K := Nat.floor_le (by positivity)
  have hτ2 : ε / 8 * K < τ + 1 := Nat.lt_floor_add_one _
  have hCτ : C ≤ τ := by
    have : (C : ℝ) < τ + 1 := by linarith
    have : C < τ + 1 := by exact_mod_cast this
    omega
  have hKpos : 0 < K := by omega
  have hτK : 8 * τ ≤ K := by
    have : (8 * τ : ℝ) ≤ K := by nlinarith
    exact_mod_cast this
  have hex : ∃ v, τ < outDegree p p' v := by
    by_contra hc
    push Not at hc
    have : K ≤ τ := Finset.sup_le fun v _ => hc v
    omega
  obtain ⟨N, f, hf1, hf2⟩ := exists_bins (outDegree p p') hKv (by omega : 2 * τ ≤ K) hex
  let α' := {j // p j ≠ p' j}
  let r : α' → Fin n := fun j => p j
  let r' : α' → Fin n := fun j => p' j
  have hr : shape r = outDegree p p' := funext fun v => shape_moved p p' v
  have hrr : shape r = shape r' := shape_moved' hs
  have hbin : ∀ i, shape (f ∘ r) i = ∑ v with f v = i, outDegree p p' v := fun i => by
    rw [shape_comp, hr]
  obtain ⟨t, ht, ht'⟩ := h α' N (f ∘ r) (f ∘ r')
    (by funext i; rw [shape_comp, shape_comp, hrr])
    (fun i => by rw [hbin]; exact hCτ.trans (hf1 i).1.le)
  have hcoarse : maxOutDegree (f ∘ r) (f ∘ r') ≤ K + τ :=
    (maxOutDegree_le_maxSize _ _).trans (Finset.sup_le fun i _ => by
      rw [hbin]; exact (hf1 i).2)
  obtain ⟨q, hq, ⟨π, hπ⟩, hqw⟩ := Within.lift ht
  have hqs : shape q = shape r := by rw [hπ, shape_comp_perm]
  obtain ⟨w₂, hw₂⟩ := exists_walk_threeHalves τ q r' (hqs.trans hrr)
    (outDegree_bins (hqs.trans hrr) hq fun v => by rw [hqs, hr]; exact hf2 v)
  obtain ⟨w, hw⟩ := within_of_moved (hqw.trans ⟨w₂, le_rfl⟩)
  refine ⟨w, ?_⟩
  have e1 : (w.length : ℝ) ≤ t + w₂.length := by exact_mod_cast hw
  have e2 : (2 * w₂.length : ℝ) ≤ 3 * τ + 1 := by exact_mod_cast hw₂
  have e3 : (maxOutDegree (f ∘ r) (f ∘ r') : ℝ) ≤ K + τ := by exact_mod_cast hcoarse
  have e4 : (4 / 3 + ε / 2) * (maxOutDegree (f ∘ r) (f ∘ r') : ℝ) ≤ (4 / 3 + ε / 2) * (K + τ) :=
    mul_le_mul_of_nonneg_left e3 (by positivity)
  have e5 : ((c + 1 : ℕ) : ℝ) ≤ (max (c + 1) (2 * K₀ + 1) : ℕ) := by
    exact_mod_cast le_max_left _ _
  push_cast at e5
  have e6 : ε / 2 * (τ : ℝ) ≤ 1 / 2 * τ :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  push_cast
  linarith

/-- The bound with the size of a largest cluster. -/
theorem main_asymptotic_size : StatementAsymptoticSize := by
  intro ε hε
  obtain ⟨c, h⟩ := main_asymptotic ε hε
  refine ⟨c, fun m n p p' hs => ?_⟩
  obtain ⟨w, hw⟩ := h m n p p' hs
  have h1 : (maxOutDegree p p' : ℝ) ≤ maxSize p := by exact_mod_cast maxOutDegree_le_maxSize p p'
  have h2 : (4 / 3 + ε) * (maxOutDegree p p' : ℝ) ≤ (4 / 3 + ε) * maxSize p :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  exact ⟨w, hw.trans (by linarith)⟩

/-- A uniform constant below `3/2`: at most `17κ₁/12 + c` exchanges for all pairs. -/
theorem main_seventeen_twelfths : ∃ c : ℕ, ∀ (m n : ℕ) (p p' : Fin m → Fin n),
    shape p = shape p' →
    ∃ w : (exchangeGraph (Fin m) (Fin n)).Walk p p', 12 * w.length ≤ 17 * maxSize p + c := by
  obtain ⟨c, h⟩ := main_asymptotic_size (1 / 12) (by norm_num)
  refine ⟨12 * c, fun m n p p' hs => ?_⟩
  obtain ⟨w, hw⟩ := h m n p p' hs
  refine ⟨w, ?_⟩
  have h1 : (12 * w.length : ℝ) ≤ 17 * maxSize p + 12 * c := by linarith
  exact_mod_cast h1

end PartitionPolytope
