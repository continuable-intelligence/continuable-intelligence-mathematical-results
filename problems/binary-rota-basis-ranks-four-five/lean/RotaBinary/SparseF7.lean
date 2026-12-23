import RotaBinary.SparseF4

/-!
# The sparse-edge case: the family F7

Family F7 (T-ABG): row 1 of classes `(x, c, x + c)`, row 2 of classes `(x, x, x, c)`.

* `es_indep3`: `B 1 + B 2 + B 3 /= 0` (row 1 is a basis).
* **`esGood_F7`**: if `B 2 + B 3` has nonzero P-part, `b1 = B 1`, `w0 = C 3`, and the triple-sum law
  over `C 0, C 1, C 2` (with `z := B 1`) gives the pairing `om (w + w') (B 2 + B 3) /= 0` in the
  sum form; otherwise `b1 = B 2`, `w1 = C 3` (distinct by `es_common_npz`), `B 1` has nonzero P-part
  (else `B 1 = B 2 + B 3`), and the triple-sum law with `t = B 1` chooses `w0` (`esGood_lever_xx`).

## decide sites

Inequalities of fixed indices of Fin 4, and the bijectivity of six fixed tables of Fin 4 (the
orderings); no decide on the classes `x, c`.
-/

set_option autoImplicit false

namespace RotaBinary

/-- The three off-plane vectors of row 1 do not sum to zero (row 1 is a basis). -/
theorem es_indep3 (B : Fin 4 → Fin 4 → ZMod 2) (hB : LinearIndependent (ZMod 2) B) :
    B 1 + B 2 + B 3 ≠ 0 := by
  intro e
  have := (Fintype.linearIndependent_iff.mp hB) ![0, 1, 1, 1] (by
    simpa [Fin.sum_univ_four] using e) 1
  simp at this

/-- **Family F7** (T-ABG): row 1 of classes `(x, c, x + c)`, row 2 of classes `(x, x, x, c)`,
proved from the class relations only. -/
theorem esGood_F7 (x c : ZMod 2 × ZMod 2) (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (hP : Pat x c (x + c) (fun i : Fin 3 => B i.succ)) (hQ : Pat4 x x x c C) : ESGood B C := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
  have cB1 : cls (B 1) = x := Prod.ext p1 p2
  have cB2 : cls (B 2) = c := Prod.ext p3 p4
  have cB3 : cls (B 3) = x + c := Prod.ext p5 p6
  have cC0 : cls (C 0) = x := Prod.ext q1 q2
  have cC1 : cls (C 1) = x := Prod.ext q3 q4
  have cC2 : cls (C 2) = x := Prod.ext q5 q6
  have cC3 : cls (C 3) = c := Prod.ext q7 q8
  have hCi := h.2.1.injective
  have hoB := h.2.2.2.2.1
  have hoC := h.2.2.2.2.2.1
  have o1 : ¬ (B 1 2 = 0 ∧ B 1 3 = 0) := hoB 0
  have o2 : ¬ (B 2 2 = 0 ∧ B 2 3 = 0) := hoB 1
  have o3 : ¬ (B 3 2 = 0 ∧ B 3 3 = 0) := hoB 2
  have x0 : x ≠ 0 := fun e => o1 ⟨congrArg Prod.fst (cB1.trans e), congrArg Prod.snd (cB1.trans e)⟩
  have c0 : c ≠ 0 := fun e => o2 ⟨congrArg Prod.fst (cB2.trans e), congrArg Prod.snd (cB2.trans e)⟩
  have xc : x ≠ c := by
    intro e
    apply o3
    have z : cls (B 3) = 0 := by rw [cB3, e, cls_add_self]
    exact ⟨congrArg Prod.fst z, congrArg Prod.snd z⟩
  have yx : x + c ≠ x := by
    intro e
    apply c0
    have e' : x + c = x + 0 := by rw [add_zero]; exact e
    exact add_left_cancel e'
  have yc : x + c ≠ c := by
    intro e
    apply x0
    have e' : x + c = 0 + c := by rw [zero_add]; exact e
    exact add_right_cancel e'
  have h01 : cls (C 0) = cls (C 1) := cC0.trans cC1.symm
  have h02 : cls (C 0) = cls (C 2) := cC0.trans cC2.symm
  have n01 : C 0 ≠ C 1 := hCi.ne (by decide)
  have n02 : C 0 ≠ C 2 := hCi.ne (by decide)
  have n12 : C 1 ≠ C 2 := hCi.ne (by decide)
  have g0 : Function.Bijective (![3, 0, 1, 2] : Fin 4 → Fin 4) := by decide
  have g1 : Function.Bijective (![3, 1, 0, 2] : Fin 4 → Fin 4) := by decide
  have g2 : Function.Bijective (![3, 2, 0, 1] : Fin 4 → Fin 4) := by decide
  have k0 : Function.Bijective (![0, 3, 1, 2] : Fin 4 → Fin 4) := by decide
  have k1 : Function.Bijective (![1, 3, 0, 2] : Fin 4 → Fin 4) := by decide
  have k2 : Function.Bijective (![2, 3, 0, 1] : Fin 4 → Fin 4) := by decide
  have hb : Function.Bijective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
  have w0c : ∀ k : Fin 4, cls (C k) = x → cls (C 3) ≠ cls (B 1) := fun _ _ => by
    rw [cC3, cB1]; exact fun e => xc e.symm
  have bx : ∀ k : Fin 4, cls (C k) = x → cls (B 2) ≠ cls (C k) := fun k hk => by
    rw [cB2, hk]; exact fun e => xc e.symm
  have yx' : ∀ k : Fin 4, cls (C k) = x → cls (B 3) ≠ cls (C k) := fun k hk => by
    rw [cB3, hk]; exact yx
  by_cases hp : PZ (B 2 + B 3)
  · -- b1 = B 2, w1 = C 3, b = B 1, b' = B 3
    have hne : B 2 ≠ C 3 := fun e =>
      es_common_npz B C h 2 (by decide) e h01 h02
        (by rw [cC0, cB2, cB3]) (by rw [cB2, cB3, cC0, add_comm x c, ← add_assoc, cls_add_self,
          zero_add]) (by rw [cB3, cC0]; exact yx) hp
    have t1 : ¬ PZ (B 1) := by
      intro hz
      apply es_indep3 B h.1
      have e23 : cls (B 1) = cls (B 2) + cls (B 3) := by
        rw [cB1, cB2, cB3, add_comm x c, ← add_assoc, cls_add_self, zero_add]
      have e1 : B 1 = B 2 + B 3 := by
        refine eq_of_coords _ _ ?_ ?_ ?_ ?_
        · exact hz.1.trans hp.1.symm
        · exact hz.2.trans hp.2.symm
        · exact congrArg Prod.fst e23
        · exact congrArg Prod.snd e23
      rw [e1]
      funext r
      simp only [Pi.add_apply, Pi.zero_apply]
      linear_combination CharTwo.add_self_eq_zero (B 2 r + B 3 r)
    have w1c : cls (C 3) = cls (B 2) := cC3.trans cB2.symm
    have h3 : ∀ k : Fin 4, cls (C k) = x → cls (C k) ≠ cls (B 2) := fun k hk => by
      rw [hk, cB2]; exact xc
    have bb : cls (B 3) ≠ cls (B 1) := by rw [cB3, cB1]; exact yx
    rcases triple_sum (B 1) (C 3) (C 0) (C 1) (C 2) t1 h01 h02 n01 n02 n12 with
      ⟨-, hμ⟩ | ⟨-, hμ⟩ | ⟨-, hμ⟩
    · exact esGood_lever_xx B C (perm4 _ hb) (perm4 _ k0) rfl (B 2) (B 1) (B 3) (C 0) (C 3)
        (C 1) (C 2) rfl rfl rfl rfl rfl rfl rfl o2 o3 (hoC 0) (hoC 1) (hoC 2) w1c hne
        (h3 0 cC0) (cC1.trans cB1.symm) (cC2.trans cB1.symm) bb hμ
    · exact esGood_lever_xx B C (perm4 _ hb) (perm4 _ k1) rfl (B 2) (B 1) (B 3) (C 1) (C 3)
        (C 0) (C 2) rfl rfl rfl rfl rfl rfl rfl o2 o3 (hoC 1) (hoC 0) (hoC 2) w1c hne
        (h3 1 cC1) (cC0.trans cB1.symm) (cC2.trans cB1.symm) bb hμ
    · exact esGood_lever_xx B C (perm4 _ hb) (perm4 _ k2) rfl (B 2) (B 1) (B 3) (C 2) (C 3)
        (C 0) (C 1) rfl rfl rfl rfl rfl rfl rfl o2 o3 (hoC 2) (hoC 0) (hoC 1) w1c hne
        (h3 2 cC2) (cC0.trans cB1.symm) (cC1.trans cB1.symm) bb hμ
  · -- b1 = B 1, w0 = C 3, b = B 2, b' = B 3
    rcases triple_sum (B 2 + B 3) (B 1) (C 0) (C 1) (C 2) hp h01 h02 n01 n02 n12 with
      ⟨hz, hμ⟩ | ⟨hz, hμ⟩ | ⟨hz, hμ⟩
    · exact esGood_lever_sum B C (Equiv.refl _) (perm4 _ g0) rfl (B 1) (B 2) (B 3) (C 3) (C 0)
        (C 1) (C 2) rfl rfl rfl rfl rfl rfl rfl o1 o2 o3 (hoC 3) (hoC 1) (hoC 2)
        (cC0.trans cB1.symm) (Ne.symm hz) (w0c 0 cC0) (bx 1 cC1) (yx' 2 cC2) (bx 2 cC2)
        (yx' 1 cC1) hμ
    · exact esGood_lever_sum B C (Equiv.refl _) (perm4 _ g1) rfl (B 1) (B 2) (B 3) (C 3) (C 1)
        (C 0) (C 2) rfl rfl rfl rfl rfl rfl rfl o1 o2 o3 (hoC 3) (hoC 0) (hoC 2)
        (cC1.trans cB1.symm) (Ne.symm hz) (w0c 1 cC1) (bx 0 cC0) (yx' 2 cC2) (bx 2 cC2)
        (yx' 0 cC0) hμ
    · exact esGood_lever_sum B C (Equiv.refl _) (perm4 _ g2) rfl (B 1) (B 2) (B 3) (C 3) (C 2)
        (C 0) (C 1) rfl rfl rfl rfl rfl rfl rfl o1 o2 o3 (hoC 3) (hoC 0) (hoC 1)
        (cC2.trans cB1.symm) (Ne.symm hz) (w0c 2 cC2) (bx 0 cC0) (yx' 1 cC1) (bx 1 cC1)
        (yx' 0 cC0) hμ

end RotaBinary
