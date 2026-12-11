import QubitMubBlocks.Statement
import QubitMubBlocks.Blocks
import QubitMubBlocks.DualD

/-!
# The main theorem

The definitions of `Statement` repeat those of the case `d = 3` word for word, so the two
vocabularies agree by `rfl`.
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder InnerProductSpace

namespace QubitMubBlocks

theorem jointlyMeasurable_iff {d : ℕ} (η : ℝ) (a b : Bases d) :
    JointlyMeasurable (depolarise η (measurement a)) (depolarise η (measurement b)) ↔
      QubitMub.JointlyMeasurable (QubitMub.depolarise η (QubitMub.measurement a))
        (QubitMub.depolarise η (QubitMub.measurement b)) := Iff.rfl

theorem robustness_eq {d : ℕ} (a b : Bases d) :
    robustness (measurement a) (measurement b) =
      QubitMub.robustness (QubitMub.measurement a) (QubitMub.measurement b) := rfl

theorem qMUBValue_eq (d : ℕ) : qMUBValue d = QubitMub.qMUBValue d := rfl

theorem le_robustness_of_jointlyMeasurable {d : ℕ} {a b : Bases d}
    (h : JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b))) :
    qMUBValue d ≤ robustness (measurement a) (measurement b) :=
  QubitMub.le_robustness_of_jointlyMeasurable h

/-- Every dimension: block-diagonal pairs with blocks of size at most three. -/
theorem jointlyMeasurable_of_blockThree {d : ℕ} (a b : Bases d) (h : BlockThree a b) :
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨σ, τ, blk, -, hcard, hz⟩ := h
  refine QubitMub.jointlyMeasurable_of_reindex σ.symm τ.symm
    (jointlyMeasurable_of_blocks hd _ _ blk hcard fun i j hij => ?_)
  rw [QubitMub.overlap_eq_inner, OrthonormalBasis.reindex_apply, OrthonormalBasis.reindex_apply,
    Equiv.symm_symm, Equiv.symm_symm]
  exact hz i j hij

/-! ### The pair qMUB of `ℂ^(n+2)` -/

theorem fin_cases_two {n : ℕ} (i : Fin (n + 2)) :
    i = 0 ∨ i = 1 ∨ ∃ k : Fin n, i = k.succ.succ := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · exact Or.inl rfl
  rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨k, rfl⟩
  · exact Or.inr (Or.inl Fin.succ_zero_eq_one)
  · exact Or.inr (Or.inr ⟨k, rfl⟩)

section entries

variable {n : ℕ}

theorem qMUBMatrix_zero_zero : qMUBMatrix (n + 2) 0 0 = ((1 / √2 : ℝ) : ℂ) := by
  simp [qMUBMatrix]

theorem qMUBMatrix_zero_one : qMUBMatrix (n + 2) 0 1 = ((1 / √2 : ℝ) : ℂ) := by
  simp [qMUBMatrix]

theorem qMUBMatrix_one_zero : qMUBMatrix (n + 2) 1 0 = ((1 / √2 : ℝ) : ℂ) := by
  simp [qMUBMatrix]

theorem qMUBMatrix_one_one : qMUBMatrix (n + 2) 1 1 = -((1 / √2 : ℝ) : ℂ) := by
  simp [qMUBMatrix]
  ring

theorem qMUBMatrix_succ_zero (k : Fin n) : qMUBMatrix (n + 2) k.succ.succ 0 = 0 := by
  simp [qMUBMatrix, Fin.val_succ]

theorem qMUBMatrix_succ_one (k : Fin n) : qMUBMatrix (n + 2) k.succ.succ 1 = 0 := by
  simp [qMUBMatrix, Fin.val_succ, Fin.succ_succ_ne_one]

theorem qMUBMatrix_zero_succ (k : Fin n) : qMUBMatrix (n + 2) 0 k.succ.succ = 0 := by
  simp [qMUBMatrix, Fin.val_succ, (Fin.succ_ne_zero _).symm]

theorem qMUBMatrix_one_succ (k : Fin n) : qMUBMatrix (n + 2) 1 k.succ.succ = 0 := by
  simp [qMUBMatrix, Fin.val_succ, (Fin.succ_succ_ne_one _).symm]

theorem qMUBMatrix_succ_succ (k k' : Fin n) :
    qMUBMatrix (n + 2) k.succ.succ k'.succ.succ = if k = k' then 1 else 0 := by
  simp [qMUBMatrix, Fin.val_succ]

end entries

theorem sum_indicator {n : ℕ} (k k' : Fin n) :
    ∑ x, (if x = k' then (1 : ℂ) else 0) * (starRingEnd ℂ) (if x = k then 1 else 0) =
      if k = k' then 1 else 0 := by
  rw [Finset.sum_eq_single k' (fun x _ hx => by simp [hx]) (by simp)]
  by_cases h : k = k'
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The columns of the overlap matrix of a pair qMUB are orthonormal. -/
theorem sum_qMUBMatrix {n : ℕ} (j j' : Fin (n + 2)) :
    ∑ i, qMUBMatrix (n + 2) i j' * star (qMUBMatrix (n + 2) i j) = if j = j' then 1 else 0 := by
  have hc : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  rw [sum_fin_two_add]
  rcases fin_cases_two j with rfl | rfl | ⟨k, rfl⟩ <;>
    rcases fin_cases_two j' with rfl | rfl | ⟨k', rfl⟩ <;>
    simp only [qMUBMatrix_zero_zero, qMUBMatrix_zero_one, qMUBMatrix_one_zero, qMUBMatrix_one_one,
      qMUBMatrix_succ_zero, qMUBMatrix_succ_one, qMUBMatrix_zero_succ, qMUBMatrix_one_succ,
      qMUBMatrix_succ_succ, star_neg, Complex.star_def, conj_ofReal, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, map_zero, neg_mul, mul_neg, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm, Fin.succ_succ_ne_one, (Fin.succ_succ_ne_one _).symm,
      zero_ne_one, one_ne_zero, Fin.succ_inj, if_false, if_true, neg_neg]
  all_goals first
    | rfl
    | exact sum_indicator _ _
    | (rw [hc]; norm_num)
    | ring

theorem exists_isQMUB {n : ℕ} : ∃ a b : Bases (n + 2), IsQMUB a b := by
  set v : Fin (n + 2) → EuclideanSpace ℂ (Fin (n + 2)) :=
    fun j => WithLp.toLp 2 fun i => qMUBMatrix (n + 2) i j with hv
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro j j'
    rw [hv, EuclideanSpace.inner_toLp_toLp, ← sum_qMUBMatrix j j']
    rfl
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin (n + 2))) (ι := Fin (n + 2)) (by simp) (v := v)
    (s := Set.univ) (ho.comp _ Subtype.val_injective)
  refine ⟨EuclideanSpace.basisFun (Fin (n + 2)) ℂ, b, fun i j => ?_⟩
  rw [hb j (Set.mem_univ j), EuclideanSpace.basisFun_inner]

/-- A pair qMUB is block diagonal: one block `{0, 1}` and the blocks `{k}`, `k ≥ 2`. -/
theorem blockThree_of_isQMUB {d : ℕ} {a b : Bases d} (hab : IsQMUB a b) : BlockThree a b := by
  classical
  refine ⟨Equiv.refl _, Equiv.refl _, fun i => if (i : ℕ) < 2 then 0 else i, fun i j hij => ?_,
    fun k => ?_, fun i j hij => ?_⟩
  · have : (i : ℕ) ≤ j := hij
    dsimp only
    split_ifs <;> omega
  · have hc := Finset.card_le_card_of_injOn (fun i : Fin d => if (i : ℕ) < 2 then (i : ℕ) else 2)
      (s := Finset.univ.filter fun i : Fin d => (if (i : ℕ) < 2 then 0 else (i : ℕ)) = k)
      (t := Finset.range 3) (fun i _ => by
        simp only [Finset.coe_range, Set.mem_Iio]
        split_ifs <;> omega) (fun i hi j hj hg => by
        have hi' : (if (i : ℕ) < 2 then 0 else (i : ℕ)) = k := by simpa using hi
        have hj' : (if (j : ℕ) < 2 then 0 else (j : ℕ)) = k := by simpa using hj
        apply Fin.ext
        dsimp only at hg
        split_ifs at hi' hj' hg <;> omega)
    simpa using hc
  · rw [Equiv.refl_apply, Equiv.refl_apply, hab]
    dsimp only at hij
    simp only [qMUBMatrix]
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; apply hij; split_ifs <;> omega)

theorem le_of_jointlyMeasurable_isQMUB {n : ℕ} {a b : Bases (n + 2)} (hab : IsQMUB a b) {η : ℝ}
    (h : JointlyMeasurable (depolarise η (measurement a)) (depolarise η (measurement b))) :
    η ≤ qMUBValue (n + 2) := by
  have hu : ∀ i j, QubitMub.overlap a b i j = qMUBMatrix (n + 2) i j := fun i j => by
    rw [QubitMub.overlap_eq_inner, hab]
  refine le_of_jointlyMeasurable_qMUB (by rw [hu, qMUBMatrix_zero_zero])
    (by rw [hu, qMUBMatrix_zero_one]) (by rw [hu, qMUBMatrix_one_zero])
    (by rw [hu, qMUBMatrix_one_one]) (fun k => by rw [hu, qMUBMatrix_succ_zero])
    (fun k => by rw [hu, qMUBMatrix_succ_one]) (fun k => by rw [hu, qMUBMatrix_zero_succ])
    (fun k => by rw [hu, qMUBMatrix_one_succ]) (fun k k' => by rw [hu, qMUBMatrix_succ_succ]) h

/-- The robustness of a pair qMUB of `ℂ^d`, `d ≥ 2`. -/
theorem robustness_of_isQMUB {d : ℕ} (hd : 2 ≤ d) {a b : Bases d} (hab : IsQMUB a b) :
    robustness (measurement a) (measurement b) = qMUBValue d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have k := jointlyMeasurable_of_blockThree a b (blockThree_of_isQMUB hab)
  refine le_antisymm ?_ (le_robustness_of_jointlyMeasurable k)
  refine csSup_le ⟨qMUBValue (n + 2), QubitMub.qMUBValue_nonneg _, QubitMub.qMUBValue_le_one _,
    k⟩ ?_
  exact fun η h => le_of_jointlyMeasurable_isQMUB hab h.2.2

theorem exists_isQMUB' {d : ℕ} (hd : 2 ≤ d) : ∃ a b : Bases d, IsQMUB a b := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  exact exists_isQMUB

/-- The theorem. -/
theorem main : Statement := by
  refine ⟨fun d a b h => ?_, fun d hd a b hab => ⟨blockThree_of_isQMUB hab,
    robustness_of_isQMUB hd hab⟩, fun d hd => ?_⟩
  · have k := jointlyMeasurable_of_blockThree a b h
    exact ⟨k, le_robustness_of_jointlyMeasurable k⟩
  · obtain ⟨a, b, hab⟩ := exists_isQMUB' hd
    refine ⟨⟨a, b, blockThree_of_isQMUB hab, (robustness_of_isQMUB hd hab).symm⟩, ?_⟩
    rintro r ⟨a, b, h, rfl⟩
    exact le_robustness_of_jointlyMeasurable (jointlyMeasurable_of_blockThree a b h)

end QubitMubBlocks
