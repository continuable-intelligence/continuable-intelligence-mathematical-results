import DepolarizingThreshold.ErasureValuedCone
import DepolarizingThreshold.DecomposableSchwarz

/-! The corner law of the valued recursion of the half-erasure node.

The coefficient of a coefficient function at the basis string `(4, …, 4)` (the label pair
`(2, 2)` on every site) is a diagonal entry of the label matrix of `P` plus a positive combination
of diagonal entries of the label matrix of `Q`: the column `4` of `gammaNine` is
`(1, 0, 0, 0, 3)` and the basis elements `0` and `4` carry equal labels. So it is nonnegative
on the label cone (`LabelCone.corner_nonneg`).

At the coordinate `4` the three site tables are `(1 - η)/18`, `(1 + η)/18` and `0`. Every
generator of a valued recursion certificate lies in the label cone on every number of uses
(`ValuedRecursionCertificate.labelCone_generatorValue`), so its corner on `m + 1` uses gives
`((1 - η)/18)^(m+1) evOne (E₁ j) + ((1 + η)/18)^(m+1) evOne (E₂ j) ≥ 0`
(`ValuedRecursionCertificate.corner_nonneg`). For `η ∈ (0, 1]` the ratio `(1 - η)/(1 + η)` is
below `1`, and the limit in `m` gives `evOne (E₂ j) ≥ 0` for every generator
(`ValuedRecursionCertificate.evOne_two_nonneg`). At `p < 1/4` some generator has
`evOne (E₂ j) < 0` (`exists_evOne_neg_of_certificate`). Hence no valued recursion certificate
exists at any `p ∈ [0, 1/4)` (`isEmpty_valuedRecursionCertificate_of_lt_quarter`), whatever its
generators, in particular at `p = 10/41` (`isEmpty_valuedRecursionCertificate_ten`).

Tactic marks: `decide`: 2 sites, each on one fixed table over `Fin 5` (`gammaNine_four_nonneg`,
`gammaNine_four_eq_zero`); `fin_cases`: none; `omega`: none.
-/

set_option autoImplicit false

open Matrix Filter Topology

namespace DepolarizingThreshold

/-- The column `4` of `gammaNine` is nonnegative (one fixed table). -/
theorem gammaNine_four_nonneg : ∀ c : Fin 5, 0 ≤ gammaNine c 4 := by
  decide

/-- The column `4` of `gammaNine` vanishes where the two labels differ (one fixed table). -/
theorem gammaNine_four_eq_zero : ∀ c : Fin 5, pairOne c ≠ pairTwo c → gammaNine c 4 = 0 := by
  decide

/-- A coefficient at a basis string with equal labels on every site is a diagonal entry of the
label matrix, hence nonnegative when the label matrix is positive. -/
theorem coeff_nonneg_of_posSemidef {m : ℕ} {X : (Fin m → Fin 5) → ℝ}
    (hX : (labelMatrix X).PosSemidef) {g : Fin m → Fin 5}
    (hg : ∀ i, pairOne (g i) = pairTwo (g i)) : 0 ≤ X g := by
  have e := labelMatrix_pair X g
  have hfun : (fun i => pairTwo (g i)) = (fun i => pairOne (g i)) := funext fun i => (hg i).symm
  rw [hfun] at e
  rw [← e]
  exact hX.diag_nonneg

namespace HalfErasure

noncomputable section

/-- The coefficient at the corner string `(4, …, 4)` is nonnegative on the label cone. -/
theorem LabelCone.corner_nonneg {m : ℕ} {x : (Fin m → Fin 5) → ℝ} (hx : LabelCone m x) :
    0 ≤ x (fun _ => 4) := by
  obtain ⟨P, Q, hP, hQ, hx⟩ := hx
  rw [hx]
  refine add_nonneg (coeff_nonneg_of_posSemidef hP fun _ => by decide) ?_
  unfold swapImage
  refine Finset.sum_nonneg fun g _ => ?_
  by_cases hg : ∀ i, pairOne (g i) = pairTwo (g i)
  · refine mul_nonneg (coeff_nonneg_of_posSemidef hQ hg) (Finset.prod_nonneg fun i _ => ?_)
    have h : (0 : ℝ) ≤ (gammaNine (g i) 4 : ℝ) := by exact_mod_cast gammaNine_four_nonneg (g i)
    exact h
  · obtain ⟨i, hi⟩ := not_forall.mp hg
    have h0 : (gammaNine (g i) 4 : ℝ) = 0 := by
      rw [gammaNine_four_eq_zero (g i) hi]
      simp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]

/-- The table of `S1` at the corner coordinate. -/
theorem tableOne_four (η : ℝ) : tableOne η 4 = (1 - η) / 18 := by
  simp [tableOne, dOneZero, dOneOne]
  ring

/-- The table of `S3` vanishes at the corner coordinate. -/
theorem tableThree_four (η : ℝ) : tableThree η 4 = 0 := by
  simp [tableThree, dThreeZZ, dThreeZO, dThreeOO]

/-- If `u^(m+1) a + v^(m+1) b ≥ 0` for every `m` and `0 ≤ u < v`, then `b ≥ 0`. -/
theorem nonneg_of_pow_ratio {u v a b : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (h : ∀ m : ℕ, 0 ≤ u ^ (m + 1) * a + v ^ (m + 1) * b) : 0 ≤ b := by
  have hv : 0 < v := lt_of_le_of_lt hu huv
  have hr0 : 0 ≤ u / v := div_nonneg hu hv.le
  have hr1 : u / v < 1 := (div_lt_one hv).mpr huv
  have ht : Tendsto (fun m : ℕ => (u / v) ^ (m + 1) * a + b) atTop (𝓝 (0 * a + b)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      (tendsto_add_atTop_nat 1)).mul_const a).add_const b
  have hle : ∀ m : ℕ, 0 ≤ (u / v) ^ (m + 1) * a + b := fun m => by
    have hvm : 0 < v ^ (m + 1) := pow_pos hv _
    have e : u ^ (m + 1) * a + v ^ (m + 1) * b =
        v ^ (m + 1) * ((u / v) ^ (m + 1) * a + b) := by
      rw [div_pow]
      field_simp
    have hm := h m
    rw [e] at hm
    by_contra hneg
    have := mul_neg_of_pos_of_neg hvm (not_le.mp hneg)
    linarith
  have hlim := ge_of_tendsto' ht hle
  simpa using hlim

variable {η : ℝ}

/-- The corner of a generator of a valued recursion certificate on `m + 1` uses. -/
theorem ValuedRecursionCertificate.corner_nonneg
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree η)
    (h0 : -1 / 3 ≤ η) (h1 : η ≤ 1) (m : ℕ) (j : Fin C.K) :
    0 ≤ ((1 - η) / 18) ^ (m + 1) * evOne (C.E₁ j) +
      ((1 + η) / 18) ^ (m + 1) * evOne (C.E₂ j) := by
  have h := (C.labelCone_generatorValue h0 h1 (m + 1) j).corner_nonneg
  simp only [ValuedRecursionCertificate.generatorValue, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, tableOne_four, tableTwo_apply_four, tableThree_four] at h
  rw [zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero] at h
  exact h

/-- Every generator of a valued recursion certificate at `η ∈ (0, 1]` has a slot `T2` that is
nonnegative at `L = 1`. -/
theorem ValuedRecursionCertificate.evOne_two_nonneg
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree η)
    (h0 : 0 < η) (h1 : η ≤ 1) (j : Fin C.K) : 0 ≤ evOne (C.E₂ j) :=
  nonneg_of_pow_ratio (u := (1 - η) / 18) (v := (1 + η) / 18) (by linarith) (by linarith)
    fun m => C.corner_nonneg (by linarith) h1 m j

/-- There is no valued recursion certificate of the half-erasure node at any `p ∈ [0, 1/4)`. -/
theorem isEmpty_valuedRecursionCertificate_of_lt_quarter {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 4) :
    IsEmpty (ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * p / 3)) :=
  ⟨fun C => by
    obtain ⟨i, hi⟩ := exists_evOne_neg_of_certificate hp C
    have := C.evOne_two_nonneg (by linarith) (by linarith) i
    linarith⟩

/-- There is no valued recursion certificate of the half-erasure node at `p = 10/41`. -/
theorem isEmpty_valuedRecursionCertificate_ten :
    IsEmpty (ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree
      (1 - 4 * (10 / 41) / 3)) :=
  isEmpty_valuedRecursionCertificate_of_lt_quarter (by norm_num) (by norm_num)

end

end HalfErasure

end DepolarizingThreshold
