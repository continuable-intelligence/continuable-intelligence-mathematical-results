import PartitionDiameter.Block

/-!
# The asymptotic bound for partitions with many large clusters
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Finset

/-- Block by block. -/
theorem exists_walk_blocks {α : Type*} [Fintype α] {n b : ℕ}
    (hn : 4 * ((b + 4) * (2 * b + 9) ^ (b + 2)) < n) : ∀ (r : ℕ) (p p' : α → Fin n),
    shape p = shape p' → (∀ v, 4 * b + 4 ≤ shape p v) → (∀ v, outDegree p p' v ≤ 3 * b * r) →
    ∃ w : (exchangeGraph α (Fin n)).Walk p p', w.length ≤ r * (4 * b + 16)
  | 0, p, p', _, _, hK => by
    obtain rfl := eq_of_outDegree_le_zero hK
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | r + 1, p, p', hs, hsize, hK => by
    obtain ⟨q, h1, h2, w, hw⟩ := exists_block (g := b + 2) (L := 1) (K := 3 * b * r) (by omega)
      (by omega) hs (fun v => (hK v).trans (by rw [Nat.mul_succ])) hsize hn
    obtain ⟨w', hw'⟩ := exists_walk_blocks hn r q p' (h1.trans hs) (fun v => h1 ▸ hsize v) h2
    refine ⟨w.append w', ?_⟩
    rw [SimpleGraph.Walk.length_append, Nat.succ_mul]
    omega

/-- All clusters of size at least `4b + 4` and more than `4(b+4)(2b+9)^(b+2)` clusters: the
distance is at most `(4κ/3 + 4b)(1 + 4/b)`, where `κ` is the largest out-degree of the clustering
difference graph. -/
theorem main_heavy_explicit {α : Type*} [Fintype α] {n b : ℕ} (hb : 0 < b)
    (hn : 4 * ((b + 4) * (2 * b + 9) ^ (b + 2)) < n) (p p' : α → Fin n)
    (hs : shape p = shape p') (hsize : ∀ v, 4 * b + 4 ≤ shape p v) :
    ∃ w : (exchangeGraph α (Fin n)).Walk p p',
      3 * b * w.length ≤ (maxOutDegree p p' + 3 * b) * (4 * b + 16) := by
  set κ := maxOutDegree p p' with hκ
  obtain ⟨w, hw⟩ := exists_walk_blocks hn (κ / (3 * b) + 1) p p' hs hsize fun v => by
    have h1 : outDegree p p' v ≤ κ := Finset.le_sup (f := outDegree p p') (Finset.mem_univ v)
    have h2 := Nat.lt_mul_div_succ κ (show 0 < 3 * b by omega)
    omega
  refine ⟨w, ?_⟩
  calc 3 * b * w.length ≤ 3 * b * ((κ / (3 * b) + 1) * (4 * b + 16)) := Nat.mul_le_mul_left _ hw
    _ = (3 * b * (κ / (3 * b)) + 3 * b) * (4 * b + 16) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_div_le _ _) _)

/-- For every `ε` there are `C`, `n₀`, `c` such that the distance of two partitions of the same
shape with at least `n₀` clusters, all of size at least `C`, is at most `(4/3 + ε) κ₁ + c`. -/
theorem main_heavy (ε : ℝ) (hε : 0 < ε) : ∃ C n₀ c : ℕ, ∀ (m n : ℕ) (p p' : Fin m → Fin n),
    shape p = shape p' → n₀ ≤ n → (∀ v, C ≤ shape p v) →
    ∃ w : (exchangeGraph (Fin m) (Fin n)).Walk p p',
      (w.length : ℝ) ≤ (4 / 3 + ε) * maxOutDegree p p' + c := by
  obtain ⟨b, hb⟩ := exists_nat_gt (16 / (3 * ε))
  have hb0 : (0 : ℝ) < b := lt_trans (by positivity) hb
  have hb1 : 0 < b := by exact_mod_cast hb0
  refine ⟨4 * b + 4, 4 * ((b + 4) * (2 * b + 9) ^ (b + 2)) + 1, 4 * b + 16, ?_⟩
  intro m n p p' hs hn hsize
  obtain ⟨w, hw⟩ := main_heavy_explicit hb1 (by omega) p p' hs hsize
  refine ⟨w, ?_⟩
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

/-- The same, when every cluster has out-degree at least `η` times the largest out-degree. -/
theorem main_balanced (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) : ∃ n₀ c : ℕ,
    ∀ (m n : ℕ) (p p' : Fin m → Fin n), shape p = shape p' → n₀ ≤ n →
    (∀ v, η * maxOutDegree p p' ≤ outDegree p p' v) →
    ∃ w : (exchangeGraph (Fin m) (Fin n)).Walk p p',
      (w.length : ℝ) ≤ (4 / 3 + ε) * maxOutDegree p p' + c := by
  obtain ⟨C, n₀, c, h⟩ := main_heavy ε hε
  obtain ⟨D, hD⟩ := exists_nat_gt ((C : ℝ) / η)
  refine ⟨n₀, max c (2 * D + 1), ?_⟩
  intro m n p p' hs hn hdeg
  have hc1 : (c : ℝ) ≤ (max c (2 * D + 1) : ℕ) := by exact_mod_cast le_max_left _ _
  have hc2 : ((2 * D + 1 : ℕ) : ℝ) ≤ (max c (2 * D + 1) : ℕ) := by exact_mod_cast le_max_right _ _
  have h0 : (0 : ℝ) ≤ maxOutDegree p p' := Nat.cast_nonneg _
  by_cases hK : D ≤ maxOutDegree p p'
  · obtain ⟨w, hw⟩ := h m n p p' hs hn fun v => by
      rw [div_lt_iff₀ hη] at hD
      have h1 : (D : ℝ) ≤ maxOutDegree p p' := by exact_mod_cast hK
      have h2 : (outDegree p p' v : ℝ) ≤ shape p v := by
        have h4 : outDegree p p' v ≤ shape p v := Finset.card_le_card fun j hj =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.1⟩
        exact_mod_cast h4
      have h3 : (C : ℝ) ≤ shape p v := by nlinarith [hdeg v]
      exact_mod_cast h3
    exact ⟨w, hw.trans (by linarith)⟩
  · obtain ⟨w, hw⟩ := exists_walk_threeHalves (maxOutDegree p p') p p' hs fun v =>
      Finset.le_sup (f := outDegree p p') (Finset.mem_univ v)
    refine ⟨w, ?_⟩
    have h1 : w.length ≤ 2 * D + 1 := by omega
    have h2 : (w.length : ℝ) ≤ ((2 * D + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : 0 ≤ (4 / 3 + ε) * (maxOutDegree p p' : ℝ) := by positivity
    linarith

end PartitionPolytope
