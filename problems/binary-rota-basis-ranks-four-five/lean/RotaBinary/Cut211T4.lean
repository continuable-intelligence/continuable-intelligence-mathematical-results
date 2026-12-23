import RotaBinary.Cut211T1

/-!
# The cut (2,1,1) of row 2: the type (tau, tau, rho) with every common-vector branch

Row 2 of shape (2,1,1): `C 0, C 1` of class sigma, `C 2` of class tau, `C 3` of class
rho; row 1 `B 1, B 2` of class tau, `B 3` of class rho. With `U = C 0 + C 1` the exchange equations
without `ESGood` give `om U (B i) = 0` for i = 1, 2, 3 on every branch of the common vector; then
one of `B 1, B 2` has P-part zero, the P-parts of `B 3` and the other one are that of `U`, and the
two choices through the P-part-zero vector put `C 0` and `C 1` on the P-part of `B 3`: `U` would
have P-part zero.

* **`cut211_T4`**: type (tau, tau, rho), every position of the common vector.

## decide sites

Inequalities of fixed indices of Fin 4; no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- **Type (tau, tau, rho) of the cut (2,1,1)**, every position of the common vector: `B 1, B 2`
of class tau, `B 3` of class rho. -/
theorem cut211_T4 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) ≠ cls (C 2)) (h03 : cls (C 0) ≠ cls (C 3))
    (h23 : cls (C 2) ≠ cls (C 3)) (b1 : cls (B 1) = cls (C 2)) (b2 : cls (B 2) = cls (C 2))
    (b3 : cls (B 3) = cls (C 3)) : ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have two : (2 : ZMod 2) = 0 := rfl
  have n10 : cls (B 1) ≠ cls (C 0) := by rw [b1]; exact fun q => h02 q.symm
  have n20 : cls (B 2) ≠ cls (C 0) := by rw [b2]; exact fun q => h02 q.symm
  have n13 : cls (B 1) ≠ cls (C 3) := by rw [b1]; exact h23
  have n23 : cls (B 2) ≠ cls (C 3) := by rw [b2]; exact h23
  have n30 : cls (B 3) ≠ cls (C 0) := by rw [b3]; exact fun q => h03 q.symm
  -- the shadows, read from the class relations
  have L23a : ∀ a : Fin 4, cls (C a) = cls (C 0) → ell (B 2) (B 3) (C a) = B 2 + B 3 :=
    fun a ca => ell_other _ _ _ (oB 2 (by decide)) (oB 3 (by decide)) (oC a)
      (by rw [ca]; exact n20) (by rw [ca]; exact n30)
  have L23c : ell (B 2) (B 3) (C 3) = B 3 := ell_right _ _ _ (oB 2 (by decide)) (oC 3) n23 b3
  have L13a : ∀ a : Fin 4, cls (C a) = cls (C 0) → ell (B 1) (B 3) (C a) = B 1 + B 3 :=
    fun a ca => ell_other _ _ _ (oB 1 (by decide)) (oB 3 (by decide)) (oC a)
      (by rw [ca]; exact n10) (by rw [ca]; exact n30)
  have L13c : ell (B 1) (B 3) (C 3) = B 3 := ell_right _ _ _ (oB 1 (by decide)) (oC 3) n13 b3
  have L12a : ∀ a : Fin 4, cls (C a) = cls (C 0) → ell (B 1) (B 2) (C a) = B 1 + B 2 :=
    fun a ca => ell_other _ _ _ (oB 1 (by decide)) (oB 2 (by decide)) (oC a)
      (by rw [ca]; exact n10) (by rw [ca]; exact n20)
  -- the exchange equations
  have F13 : B 1 ≠ C 2 → om (C 0) (B 2 + B 3) + om (C 1) (B 2 + B 3) = 0 := by
    intro ne
    have e := mu0 B C h hn 1 2 3 3 2 0 1 (by decide) b1.symm ne
      (by rw [b1]; exact fun q => h23 q.symm)
    rwa [L23a 1 h01.symm, L23a 0 rfl] at e
  have F1a : ∀ a a' : Fin 4, ((1 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 ∧
      (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 3 ∧ a ≠ 2 ∧ a ≠ a' ∧ a ≠ 3 ∧
      (2 : Fin 4) ≠ a' ∧ (2 : Fin 4) ≠ 3 ∧ a' ≠ 3) → cls (C a) = cls (C 0) →
      cls (C a') = cls (C 0) → B 1 ≠ C 2 → om (C a') (B 3) + om (C 3) (B 2 + B 3) = 0 := by
    intro a a' hd ca ca' ne
    have e := mu0 B C h hn 1 2 3 a 2 a' 3 hd b1.symm ne (by rw [ca, b1]; exact h02)
    rwa [L23c, L23a a' ca'] at e
  have F23 : B 2 ≠ C 2 → om (C 0) (B 1 + B 3) + om (C 1) (B 1 + B 3) = 0 := by
    intro ne
    have e := mu0 B C h hn 2 1 3 3 2 0 1 (by decide) b2.symm ne
      (by rw [b2]; exact fun q => h23 q.symm)
    rwa [L13a 1 h01.symm, L13a 0 rfl] at e
  have F2a : ∀ a a' : Fin 4, ((2 : Fin 4) ≠ 0 ∧ (1 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 ∧
      (2 : Fin 4) ≠ 1 ∧ (2 : Fin 4) ≠ 3 ∧ (1 : Fin 4) ≠ 3 ∧ a ≠ 2 ∧ a ≠ a' ∧ a ≠ 3 ∧
      (2 : Fin 4) ≠ a' ∧ (2 : Fin 4) ≠ 3 ∧ a' ≠ 3) → cls (C a) = cls (C 0) →
      cls (C a') = cls (C 0) → B 2 ≠ C 2 → om (C a') (B 3) + om (C 3) (B 1 + B 3) = 0 := by
    intro a a' hd ca ca' ne
    have e := mu0 B C h hn 2 1 3 a 2 a' 3 hd b2.symm ne (by rw [ca, b2]; exact h02)
    rwa [L13c, L13a a' ca'] at e
  have F32 : B 3 ≠ C 3 → om (C 0) (B 1 + B 2) + om (C 1) (B 1 + B 2) = 0 := by
    intro ne
    have e := mu0 B C h hn 3 1 2 2 3 0 1 (by decide) b3.symm ne (by rw [b3]; exact h23)
    rwa [L12a 1 h01.symm, L12a 0 rfl] at e
  -- Step 1: om U (B i) = 0 on every branch of the common vector
  have g3 : om (C 0) (B 3) + om (C 1) (B 3) = 0 := by
    by_cases e1 : B 1 = C 2
    · have n2 := common_ne B C h 1 2 2 2 (by decide) e1
      have x := F2a 1 0 (by decide) h01.symm rfl n2
      have y := F2a 0 1 (by decide) rfl h01.symm n2
      linear_combination x + y - om (C 3) (B 1 + B 3) * two
    · have x := F1a 1 0 (by decide) h01.symm rfl e1
      have y := F1a 0 1 (by decide) rfl h01.symm e1
      linear_combination x + y - om (C 3) (B 2 + B 3) * two
  have g12 : om (C 0) (B 1) + om (C 1) (B 1) = 0 ∧ om (C 0) (B 2) + om (C 1) (B 2) = 0 := by
    by_cases e1 : B 1 = C 2
    · have x := F23 (common_ne B C h 1 2 2 2 (by decide) e1)
      have y := F32 (common_ne B C h 1 3 2 3 (by decide) e1)
      simp only [om_add_right] at x y
      have g1 : om (C 0) (B 1) + om (C 1) (B 1) = 0 := by linear_combination x - g3
      exact ⟨g1, by linear_combination y - g1⟩
    · have x := F13 e1
      simp only [om_add_right] at x
      have g2 : om (C 0) (B 2) + om (C 1) (B 2) = 0 := by linear_combination x - g3
      refine ⟨?_, g2⟩
      by_cases e2 : B 2 = C 2
      · have y := F32 (common_ne B C h 2 3 2 3 (by decide) e2)
        simp only [om_add_right] at y
        linear_combination y - g2
      · have y := F23 e2
        simp only [om_add_right] at y
        linear_combination y - g3
  -- Step 2: P-parts of row 1
  have n01 : C 0 ≠ C 1 := c_ne B C h 0 1 (by decide)
  have nu : ¬ PZ (C 0 + C 1) := not_pz_sum_two _ _ h01 n01
  have nd : ¬ PZ (B 1 + B 2) :=
    not_pz_sum_two _ _ (b1.trans b2.symm) (fun q => absurd (h.1.injective q) (by decide))
  have p1 := pp_or _ (B 1) nu (by rw [om_add_left]; exact g12.1)
  have p2 := pp_or _ (B 2) nu (by rw [om_add_left]; exact g12.2)
  have p3 := pp_or _ (B 3) nu (by rw [om_add_left]; exact g3)
  have q3 : B 3 0 = (C 0 + C 1) 0 ∧ B 3 1 = (C 0 + C 1) 1 := by
    rcases p3 with z3 | q3
    · rcases p1 with z1 | q1
      · exact (es_pz_B B C h 1 3 (by decide) z1 z3).elim
      rcases p2 with z2 | q2
      · exact (es_pz_B B C h 2 3 (by decide) z2 z3).elim
      exact (nd (pz_add_of_pp _ _ ⟨q1.1.trans q2.1.symm, q1.2.trans q2.2.symm⟩)).elim
    · exact q3
  have np3 : ¬ PZ (B 3) := fun p => nu ⟨q3.1.symm.trans p.1, q3.2.symm.trans p.2⟩
  -- Step 3: the two choices through the P-part-zero vector of row 1
  have close : ∀ k m : Fin 4, k ≠ 0 → PZ (B k) → (B m 0 = B 3 0 ∧ B m 1 = B 3 1) →
      om (C 0) (B 3) + om (C 3) (B m + B 3) = 0 → om (C 1) (B 3) + om (C 3) (B m + B 3) = 0 →
      False := by
    intro k m _ zk qm x y
    have z : om (C 3) (B m + B 3) = 0 := by
      rw [om_add_right, om_congr_right (C 3) (B m) (B 3) qm]
      exact CharTwo.add_self_eq_zero _
    rw [z, add_zero] at x y
    have a := pp_eq_of_om _ _ x (fun p => es_pz_BC B C h k 0 zk p) np3
    have b := pp_eq_of_om _ _ y (fun p => es_pz_BC B C h k 1 zk p) np3
    exact nu (pz_add_of_pp _ _ ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩)
  rcases p1 with z1 | q1
  · rcases p2 with z2 | q2
    · exact es_pz_B B C h 1 2 (by decide) z1 z2
    have n1 : B 1 ≠ C 2 := fun e => common_not_pz B C h 1 2 e z1
    exact close 1 2 (by decide) z1 ⟨q2.1.trans q3.1.symm, q2.2.trans q3.2.symm⟩
      (F1a 1 0 (by decide) h01.symm rfl n1) (F1a 0 1 (by decide) rfl h01.symm n1)
  rcases p2 with z2 | q2
  · have n2 : B 2 ≠ C 2 := fun e => common_not_pz B C h 2 2 e z2
    exact close 2 1 (by decide) z2 ⟨q1.1.trans q3.1.symm, q1.2.trans q3.2.symm⟩
      (F2a 1 0 (by decide) h01.symm rfl n2) (F2a 0 1 (by decide) rfl h01.symm n2)
  exact nd (pz_add_of_pp _ _ ⟨q1.1.trans q2.1.symm, q1.2.trans q2.2.symm⟩)

end RotaBinary
