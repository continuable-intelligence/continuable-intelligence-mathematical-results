import DepolarizingThreshold.SecondLevelSixOrbit
import Mathlib.Analysis.InnerProductSpace.Positive

/-! The blocks of the second-level law on six uses: Gram vectors and weighted tables.

The upper rows of a block give a symmetric matrix (`upAt_symm`). A passing remainder check
(`ddOk`) writes `2 ^ 240` times the matrix as a diagonally dominant remainder plus `den L D Lᵀ` with
nonnegative pivots, so the matrix over the denominator is positive semidefinite
(`posSemidef_of_ddOk`) and a sum of products of Gram vectors (`exists_gram_of_ddOk`). The weighted
tables of the entries of a block, one entry for each pair `i ≤ j`, are the tables of all ordered
pairs of columns weighted by the matrix (`sumKey_entries`).
-/

set_option autoImplicit false

open Finset Matrix

namespace DepolarizingThreshold

theorem upAt_symm (up : List (List ℤ)) (i j : ℕ) : upAt up i j = upAt up j i := by
  unfold upAt
  split_ifs with h1 h2 h2
  · have : i = j := by omega
    subst this
    rfl
  · rfl
  · rfl
  · omega

theorem list_range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- A symmetric diagonally dominant matrix has a nonnegative quadratic form. -/
theorem quad_nonneg_of_dd {r : ℕ} (E : Fin r → Fin r → ℝ) (hsym : ∀ i j, E i j = E j i)
    (hdd : ∀ i, ∑ j, (if j = i then 0 else |E i j|) ≤ E i i) (x : Fin r → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * E i j * x j := by
  set R : Fin r → Fin r → ℝ := fun i j => if j = i then 0 else |E i j| with hR
  have hb : ∀ i j, (if j = i then E i i * x i ^ 2 else 0) - R i j * x i ^ 2 / 2 -
      R i j * x j ^ 2 / 2 ≤ x i * E i j * x j := by
    intro i j
    simp only [hR]
    split_ifs with h
    · subst h
      nlinarith
    · rcases le_or_gt 0 (E i j) with hE | hE
      · rw [abs_of_nonneg hE]
        nlinarith [mul_nonneg hE (sq_nonneg (x i + x j))]
      · rw [abs_of_neg hE]
        nlinarith [mul_nonneg (le_of_lt (neg_pos.mpr hE)) (sq_nonneg (x i - x j))]
  have h3 : ∑ i, ∑ j, R i j * x j ^ 2 / 2 = ∑ i, ∑ j, R i j * x i ^ 2 / 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hR]
    by_cases h : i = j
    · subst h
      simp
    · rw [if_neg h, if_neg (Ne.symm h), hsym j i]
  have hsum : ∑ i, ∑ j, ((if j = i then E i i * x i ^ 2 else 0) - R i j * x i ^ 2 / 2 -
      R i j * x j ^ 2 / 2) = ∑ i, x i ^ 2 * (E i i - ∑ j, R i j) := by
    simp only [Finset.sum_sub_distrib, h3, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    ring
  calc (0 : ℝ) ≤ ∑ i, x i ^ 2 * (E i i - ∑ j, R i j) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hdd i))
    _ = _ := hsum.symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j

theorem ddScale_eq : (ddScale : ℝ) = 2 ^ 240 := by
  norm_num [ddScale]

theorem ddEntry_symm (den : ℕ) (up low : List (List ℤ)) (piv : List ℕ) (r i j : ℕ) :
    ddEntry den up low piv r i j = ddEntry den up low piv r j i := by
  unfold ddEntry
  rw [upAt_symm up i j]
  congr 3
  refine List.map_congr_left fun k _ => ?_
  ring

/-- A passing remainder check gives a positive semidefinite matrix over the denominator. -/
theorem posSemidef_of_ddOk {den : ℕ} {up low : List (List ℤ)} {piv : List ℕ} {r : ℕ}
    (hden : 0 < den) (h : ddOk den up low piv r = true) :
    (Matrix.of fun i j : Fin r => (upAt up i j : ℝ) / den).PosSemidef := by
  set E : Fin r → Fin r → ℝ := fun i j => (ddEntry den up low piv r i j : ℝ) with hE
  set S : Fin r → Fin r → ℝ := fun i j =>
    ∑ k ∈ Finset.range r, (piv.getD k 0 : ℝ) * (lowAt low i k : ℝ) * (lowAt low j k : ℝ) with hS
  have hsym : ∀ i j, E i j = E j i := fun i j => by
    simp only [hE]
    rw [ddEntry_symm]
  have hdd : ∀ i, ∑ j, (if j = i then 0 else |E i j|) ≤ E i i := by
    intro i
    simp only [ddOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    have hi := h i i.2
    rw [list_range_sum] at hi
    have hc : ∑ j, (if j = i then 0 else |E i j|) =
        (((∑ j ∈ Finset.range r,
          if j = (i : ℕ) then 0 else (ddEntry den up low piv r i j).natAbs : ℕ)) : ℝ) := by
      rw [Nat.cast_sum, Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hE, Fin.val_inj]
      split_ifs
      · simp
      · rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hc]
    simp only [hE]
    have hi' := (Int.cast_le (R := ℝ)).mpr hi
    rw [Int.cast_natCast] at hi'
    exact hi'
  have hup : ∀ i j : Fin r, (upAt up i j : ℝ) = (E i j + den * S i j) / 2 ^ 240 := by
    intro i j
    simp only [hE, hS, ddEntry]
    rw [list_range_sum]
    push_cast
    rw [ddScale_eq]
    field_simp
    ring
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [conjTranspose_apply, of_apply, star_trivial]
    rw [upAt_symm]
  · simp only [star_trivial, dotProduct, mulVec, of_apply]
    have hq1 := quad_nonneg_of_dd E hsym hdd x
    have hq2 : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, x i * S i j * x j := by
      have e2 : ∑ i : Fin r, ∑ j : Fin r, x i * S i j * x j = ∑ k ∈ Finset.range r,
          (piv.getD k 0 : ℝ) * (∑ i : Fin r, (lowAt low i k : ℝ) * x i) ^ 2 := by
        calc ∑ i : Fin r, ∑ j : Fin r, x i * S i j * x j
            = ∑ i : Fin r, ∑ j : Fin r, ∑ k ∈ Finset.range r, x i * ((piv.getD k 0 : ℝ) *
                (lowAt low i k : ℝ) * (lowAt low j k : ℝ)) * x j := by
              simp only [hS, Finset.mul_sum, Finset.sum_mul]
          _ = ∑ i : Fin r, ∑ k ∈ Finset.range r, ∑ j : Fin r, x i * ((piv.getD k 0 : ℝ) *
                (lowAt low i k : ℝ) * (lowAt low j k : ℝ)) * x j :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k ∈ Finset.range r, ∑ i : Fin r, ∑ j : Fin r, x i * ((piv.getD k 0 : ℝ) *
                (lowAt low i k : ℝ) * (lowAt low j k : ℝ)) * x j := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
      rw [e2]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hden' : (0 : ℝ) < den := Nat.cast_pos.mpr hden
    have hform : ∑ i : Fin r, x i * ∑ j : Fin r, (upAt up i j : ℝ) / den * x j =
        (∑ i, ∑ j, x i * E i j * x j + den * ∑ i, ∑ j, x i * S i j * x j) / (2 ^ 240 * den) := by
      simp only [hup, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [hform]
    positivity

/-- The matrix over the denominator is a sum of products of Gram vectors. -/
theorem exists_gram_of_ddOk {den : ℕ} {up low : List (List ℤ)} {piv : List ℕ} {r : ℕ}
    (hden : 0 < den) (h : ddOk den up low piv r = true) :
    ∃ (n : ℕ) (v : Fin n → Fin r → ℝ), ∀ i j : Fin r,
      (upAt up i j : ℝ) / den = ∑ k, v k i * v k j := by
  obtain ⟨n, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (posSemidef_of_ddOk hden h)
  refine ⟨n, v, fun i j => ?_⟩
  have h' := congrFun (congrFun hv i) j
  simpa [Matrix.vecMulVec_apply, Matrix.sum_apply] using h'

theorem upperPairs_succ (r : ℕ) :
    upperPairs (r + 1) = upperPairs r ++ (List.range (r + 1)).map fun i => (i, r) := by
  simp [upperPairs, List.range_succ, List.flatMap_append]

/-- The pairs `i ≤ j` with the transposed term for `i < j` give all ordered pairs. -/
theorem sum_upperPairs (G : ℕ → ℕ → ℤ) : ∀ r : ℕ,
    ((upperPairs r).map fun p => G p.1 p.2 + if p.1 < p.2 then G p.2 p.1 else 0).sum =
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, G i j
  | 0 => by simp [upperPairs]
  | r + 1 => by
    have hcol : (((List.range (r + 1)).map fun i => (i, r)).map fun p =>
        G p.1 p.2 + if p.1 < p.2 then G p.2 p.1 else 0).sum =
          ∑ i ∈ Finset.range r, (G i r + G r i) + G r r := by
      rw [List.map_map, list_range_sum, Finset.sum_range_succ]
      simp only [Function.comp_apply, lt_self_iff_false, if_false, add_zero]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
    rw [upperPairs_succ, List.map_append, List.sum_append, sum_upperPairs G r, hcol]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    ring

theorem sumKey_flatMap {α : Type*} (k : ℕ) (l : List α) (F : α → List (ℕ × ℤ)) :
    sumKey k (l.flatMap F) = (l.map fun a => sumKey k (F a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, sumKey_append, ih, List.map_cons, List.sum_cons]

theorem sumKey_entryContrib (cols : List SixColumn) (up : List (List ℤ)) (mul : ℕ)
    (e : SixEntry) (he : entryOk cols e = true) (k : ℕ) :
    sumKey k (entryContrib up mul e) =
      upAt up e.1 e.2.1 * mul * tabSum (cols.getD e.1 []) (cols.getD e.2.1 []) k +
        if e.1 < e.2.1 then
          upAt up e.2.1 e.1 * mul * tabSum (cols.getD e.2.1 []) (cols.getD e.1 []) k
        else 0 := by
  obtain ⟨i, j, t1, t2⟩ := e
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨h1, h2⟩ := he
  simp only [entryContrib, nat_blt_eq_decide, Bool.cond_decide, sumKey_append, sumKey_scaleTable]
  rw [← h1, ← h2, sumKey_pairTables_fst]
  split_ifs
  · rw [sumKey_scaleTable, sumKey_pairTables_snd]
  · rw [sumKey_nil]

/-- The weighted tables of the entries of a block: the tables of all ordered pairs of columns
weighted by the matrix. -/
theorem sumKey_entries (cols : List SixColumn) (entries : List SixEntry) (up : List (List ℤ))
    (mul : ℕ) (hshape : (entries.map fun e => (e.1, e.2.1)) = upperPairs cols.length)
    (hent : entries.all (entryOk cols) = true) (k : ℕ) :
    sumKey k (entries.flatMap (entryContrib up mul)) =
      ∑ i ∈ Finset.range cols.length, ∑ j ∈ Finset.range cols.length,
        upAt up i j * mul * tabSum (cols.getD i []) (cols.getD j []) k := by
  rw [sumKey_flatMap, ← sum_upperPairs, ← hshape, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [sumKey_entryContrib cols up mul e (List.all_eq_true.mp hent e he)]
  rfl

end DepolarizingThreshold
