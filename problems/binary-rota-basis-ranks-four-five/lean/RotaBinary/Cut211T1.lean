import RotaBinary.Cut211Base

/-!
# The cut (2,1,1) of row 2: the type ABG with every common-vector branch

Row 2 of shape (2,1,1): `C 0, C 1` of class sigma, `C 2` of class tau, `C 3` of class
rho; row 1 `B 1, B 2, B 3` of classes sigma, tau, rho (type ABG). With `U = C 0 + C 1`, the exchange
equations without `ESGood` give `om U (B i) = 0` for i = 1, 2, 3 on every branch of the common
vector (each branch has its replacement equation), so every P-part of row 1 is that of `U`
(`row_pp`); then a vector of `S = {C 0, C 1}` equals `B 1`, or, when `B 1` lies in `S`, the
P-parts of row 2 fall on one line against `om_cut211`.

* `pp_or`: `om u x = 0` with `u` off P-part zero gives `PZ x` or the P-part of `u`.
* `pz_add3`: one P-part zero and two equal P-parts sum to P-part zero.
* `row_pp`: the P-parts of a row 1 with three distinct classes, each zero or that of `u`, are all
  that of `u`.
* **`cut211_T1`**: type ABG, every position of the common vector.

## decide sites

Inequalities of fixed indices of Fin 4; no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- A zero pairing with a vector of nonzero P-part: P-part zero or the same P-part. -/
theorem pp_or (u x : Fin 4 → ZMod 2) (nu : ¬ PZ u) (g : om u x = 0) :
    PZ x ∨ (x 0 = u 0 ∧ x 1 = u 1) := by
  rcases om_eq_zero_cases u x g with p | p | ⟨e0, e1⟩
  · exact (nu p).elim
  · exact Or.inl p
  · exact Or.inr ⟨e0.symm, e1.symm⟩

/-- One P-part zero and two equal P-parts: the sum has P-part zero. -/
theorem pz_add3 (x y z u : Fin 4 → ZMod 2) (hx : PZ x) (hy : y 0 = u 0 ∧ y 1 = u 1)
    (hz : z 0 = u 0 ∧ z 1 = u 1) : PZ (x + y + z) := by
  have two : (2 : ZMod 2) = 0 := rfl
  exact ⟨by simp only [Pi.add_apply]; linear_combination hx.1 + hy.1 + hz.1 + u 0 * two,
    by simp only [Pi.add_apply]; linear_combination hx.2 + hy.2 + hz.2 + u 1 * two⟩

/-- **The row law.** Row 1 with three distinct classes: if every P-part is zero or that of `u`,
every P-part is that of `u` (one zero puts `B 1 + B 2 + B 3` at zero, two contradict
`es_pz_B`). -/
theorem row_pp (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (u : Fin 4 → ZMod 2)
    (c12 : cls (B 1) ≠ cls (B 2)) (c13 : cls (B 1) ≠ cls (B 3)) (c23 : cls (B 2) ≠ cls (B 3))
    (p1 : PZ (B 1) ∨ (B 1 0 = u 0 ∧ B 1 1 = u 1)) (p2 : PZ (B 2) ∨ (B 2 0 = u 0 ∧ B 2 1 = u 1))
    (p3 : PZ (B 3) ∨ (B 3 0 = u 0 ∧ B 3 1 = u 1)) :
    (B 1 0 = u 0 ∧ B 1 1 = u 1) ∧ (B 2 0 = u 0 ∧ B 2 1 = u 1) ∧ (B 3 0 = u 0 ∧ B 3 1 = u 1) := by
  have oB := es_offB B C h
  have s := cls_three_sum (B 1) (B 2) (B 3) (oB 1 (by decide)) (oB 2 (by decide))
    (oB 3 (by decide)) c12 c13 c23
  have z : ¬ PZ (B 1 + B 2 + B 3) := fun q => sum_three_ne B h.1 (eq_zero_of_pz _ q s.1 s.2)
  rcases p1 with q1 | q1
  · rcases p2 with q2 | q2
    · exact (es_pz_B B C h 1 2 (by decide) q1 q2).elim
    rcases p3 with q3 | q3
    · exact (es_pz_B B C h 1 3 (by decide) q1 q3).elim
    exact (z (pz_add3 _ _ _ u q1 q2 q3)).elim
  rcases p2 with q2 | q2
  · rcases p3 with q3 | q3
    · exact (es_pz_B B C h 2 3 (by decide) q2 q3).elim
    refine (z ?_).elim
    have e : B 1 + B 2 + B 3 = B 2 + B 1 + B 3 := by abel
    rw [e]
    exact pz_add3 _ _ _ u q2 q1 q3
  rcases p3 with q3 | q3
  · refine (z ?_).elim
    have e : B 1 + B 2 + B 3 = B 3 + B 1 + B 2 := by abel
    rw [e]
    exact pz_add3 _ _ _ u q3 q1 q2
  exact ⟨q1, q2, q3⟩

/-- **Type ABG of the cut (2,1,1)**, every position of the common vector: `B 1` of class sigma,
`B 2` of class tau, `B 3` of class rho. -/
theorem cut211_T1 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) ≠ cls (C 2)) (h03 : cls (C 0) ≠ cls (C 3))
    (h23 : cls (C 2) ≠ cls (C 3)) (b1 : cls (B 1) = cls (C 0)) (b2 : cls (B 2) = cls (C 2))
    (b3 : cls (B 3) = cls (C 3)) : ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have two : (2 : ZMod 2) = 0 := rfl
  have n12 : cls (B 1) ≠ cls (C 2) := by rw [b1]; exact h02
  have n13 : cls (B 1) ≠ cls (C 3) := by rw [b1]; exact h03
  have n20 : cls (B 2) ≠ cls (C 0) := by rw [b2]; exact fun q => h02 q.symm
  have n23 : cls (B 2) ≠ cls (C 3) := by rw [b2]; exact h23
  have n30 : cls (B 3) ≠ cls (C 0) := by rw [b3]; exact fun q => h03 q.symm
  have n32 : cls (B 3) ≠ cls (C 2) := by rw [b3]; exact fun q => h23 q.symm
  -- the shadows, read from the class relations
  have L23a : ∀ a : Fin 4, cls (C a) = cls (C 0) → ell (B 2) (B 3) (C a) = B 2 + B 3 :=
    fun a ca => ell_other _ _ _ (oB 2 (by decide)) (oB 3 (by decide)) (oC a)
      (by rw [ca]; exact n20) (by rw [ca]; exact n30)
  have L23c : ell (B 2) (B 3) (C 3) = B 3 := ell_right _ _ _ (oB 2 (by decide)) (oC 3) n23 b3
  have L23b : ell (B 2) (B 3) (C 2) = B 2 := ell_left _ _ _ (oB 3 (by decide)) (oC 2) b2 n32
  have L13a : ∀ a : Fin 4, cls (C a) = cls (C 0) → ell (B 1) (B 3) (C a) = B 1 :=
    fun a ca => ell_left _ _ _ (oB 3 (by decide)) (oC a) (b1.trans ca.symm)
      (by rw [ca]; exact n30)
  have L13c : ell (B 1) (B 3) (C 3) = B 3 := ell_right _ _ _ (oB 1 (by decide)) (oC 3) n13 b3
  have L12a : ∀ a : Fin 4, cls (C a) = cls (C 0) → ell (B 1) (B 2) (C a) = B 1 :=
    fun a ca => ell_left _ _ _ (oB 2 (by decide)) (oC a) (b1.trans ca.symm)
      (by rw [ca]; exact n20)
  have L12b : ell (B 1) (B 2) (C 2) = B 2 := ell_right _ _ _ (oB 1 (by decide)) (oC 2) n12 b2
  -- the exchange equations
  have Es2 : ∀ a a' : Fin 4, ((1 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 ∧
      (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ a ∧ (2 : Fin 4) ≠ a' ∧
      (2 : Fin 4) ≠ 3 ∧ a ≠ a' ∧ a ≠ 3 ∧ a' ≠ 3) → cls (C a) = cls (C 0) →
      cls (C a') = cls (C 0) → B 1 ≠ C a → om (C a') (B 3) + om (C 3) (B 2 + B 3) = 0 := by
    intro a a' hd ca ca' ne
    have e := mu0 B C h hn 1 2 3 2 a a' 3 hd (ca.trans b1.symm) ne
      (by rw [b1]; exact fun q => h02 q.symm)
    rwa [L23c, L23a a' ca'] at e
  have Es3 : ∀ a a' : Fin 4, ((1 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 ∧
      (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 3 ∧ (3 : Fin 4) ≠ a ∧ (3 : Fin 4) ≠ a' ∧
      (3 : Fin 4) ≠ 2 ∧ a ≠ a' ∧ a ≠ 2 ∧ a' ≠ 2) → cls (C a) = cls (C 0) →
      cls (C a') = cls (C 0) → B 1 ≠ C a → om (C a') (B 2) + om (C 2) (B 2 + B 3) = 0 := by
    intro a a' hd ca ca' ne
    have e := mu0 B C h hn 1 2 3 3 a a' 2 hd (ca.trans b1.symm) ne
      (by rw [b1]; exact fun q => h03 q.symm)
    rwa [L23b, L23a a' ca'] at e
  have Et3 : B 2 ≠ C 2 → om (C 0) (B 1) + om (C 1) (B 1) = 0 := by
    intro ne
    have e := mu0 B C h hn 2 1 3 3 2 0 1 (by decide) b2.symm ne
      (by rw [b2]; exact fun q => h23 q.symm)
    rwa [L13a 1 h01.symm, L13a 0 rfl] at e
  have Eta : ∀ a a' : Fin 4, ((2 : Fin 4) ≠ 0 ∧ (1 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 ∧
      (2 : Fin 4) ≠ 1 ∧ (2 : Fin 4) ≠ 3 ∧ (1 : Fin 4) ≠ 3 ∧ a ≠ 2 ∧ a ≠ a' ∧ a ≠ 3 ∧
      (2 : Fin 4) ≠ a' ∧ (2 : Fin 4) ≠ 3 ∧ a' ≠ 3) → cls (C a) = cls (C 0) →
      cls (C a') = cls (C 0) → B 2 ≠ C 2 → om (C a') (B 3) + om (C 3) (B 1) = 0 := by
    intro a a' hd ca ca' ne
    have e := mu0 B C h hn 2 1 3 a 2 a' 3 hd b2.symm ne (by rw [ca, b2]; exact h02)
    rwa [L13c, L13a a' ca'] at e
  have Er2 : B 3 ≠ C 3 → om (C 0) (B 1) + om (C 1) (B 1) = 0 := by
    intro ne
    have e := mu0 B C h hn 3 1 2 2 3 0 1 (by decide) b3.symm ne (by rw [b3]; exact h23)
    rwa [L12a 1 h01.symm, L12a 0 rfl] at e
  have Era : ∀ a a' : Fin 4, ((3 : Fin 4) ≠ 0 ∧ (1 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 0 ∧
      (3 : Fin 4) ≠ 1 ∧ (3 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 2 ∧ a ≠ 3 ∧ a ≠ a' ∧ a ≠ 2 ∧
      (3 : Fin 4) ≠ a' ∧ (3 : Fin 4) ≠ 2 ∧ a' ≠ 2) → cls (C a) = cls (C 0) →
      cls (C a') = cls (C 0) → B 3 ≠ C 3 → om (C a') (B 2) + om (C 2) (B 1) = 0 := by
    intro a a' hd ca ca' ne
    have e := mu0 B C h hn 3 1 2 a 3 a' 2 hd b3.symm ne (by rw [ca, b3]; exact h03)
    rwa [L12b, L12a a' ca'] at e
  -- Step 1: om U (B i) = 0 on every branch of the common vector
  have g1 : om (C 0 + C 1) (B 1) = 0 := by
    rw [om_add_left]
    by_cases e3 : B 3 = C 3
    · exact Et3 (common_ne B C h 3 2 3 2 (by decide) e3)
    · exact Er2 e3
  have g2 : om (C 0 + C 1) (B 2) = 0 := by
    rw [om_add_left]
    by_cases e3 : B 3 = C 3
    · have x := Es3 1 0 (by decide) h01.symm rfl (common_ne B C h 3 1 3 1 (by decide) e3)
      have y := Es3 0 1 (by decide) rfl h01.symm (common_ne B C h 3 1 3 0 (by decide) e3)
      linear_combination x + y - om (C 2) (B 2 + B 3) * two
    · have x := Era 1 0 (by decide) h01.symm rfl e3
      have y := Era 0 1 (by decide) rfl h01.symm e3
      linear_combination x + y - om (C 2) (B 1) * two
  have g3 : om (C 0 + C 1) (B 3) = 0 := by
    rw [om_add_left]
    by_cases e2 : B 2 = C 2
    · have x := Es2 1 0 (by decide) h01.symm rfl (common_ne B C h 2 1 2 1 (by decide) e2)
      have y := Es2 0 1 (by decide) rfl h01.symm (common_ne B C h 2 1 2 0 (by decide) e2)
      linear_combination x + y - om (C 3) (B 2 + B 3) * two
    · have x := Eta 1 0 (by decide) h01.symm rfl e2
      have y := Eta 0 1 (by decide) rfl h01.symm e2
      linear_combination x + y - om (C 3) (B 1) * two
  -- Step 2: the row law
  have n01 : C 0 ≠ C 1 := c_ne B C h 0 1 (by decide)
  have nu : ¬ PZ (C 0 + C 1) := not_pz_sum_two _ _ h01 n01
  obtain ⟨P1, P2, P3⟩ := row_pp B C h (C 0 + C 1) (by rw [b1, b2]; exact h02)
    (by rw [b1, b3]; exact h03) (by rw [b2, b3]; exact h23) (pp_or _ _ nu g1) (pp_or _ _ nu g2)
    (pp_or _ _ nu g3)
  have q : ∀ s : Fin 4 → ZMod 2, om (C 0 + C 1) s = om s (B 1) := fun s => by
    rw [om_comm]
    exact om_congr_right s _ _ ⟨P1.1.symm, P1.2.symm⟩
  -- Step 3, B 1 in S: P-parts of row 2 on one line
  have inS : ∀ a a' : Fin 4, ((2 : Fin 4) ≠ 0 ∧ (1 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 ∧
      (2 : Fin 4) ≠ 1 ∧ (2 : Fin 4) ≠ 3 ∧ (1 : Fin 4) ≠ 3 ∧ a' ≠ 2 ∧ a' ≠ a ∧ a' ≠ 3 ∧
      (2 : Fin 4) ≠ a ∧ (2 : Fin 4) ≠ 3 ∧ a ≠ 3) → ((3 : Fin 4) ≠ 0 ∧ (1 : Fin 4) ≠ 0 ∧
      (2 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 1 ∧ (3 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 2 ∧ a' ≠ 3 ∧ a' ≠ a ∧
      a' ≠ 2 ∧ (3 : Fin 4) ≠ a ∧ (3 : Fin 4) ≠ 2 ∧ a ≠ 2) → (1 : Fin 4) ≠ 2 →
      (1 : Fin 4) ≠ 3 → cls (C a) = cls (C 0) → cls (C a') = cls (C 0) → B 1 = C a →
      om (C 1) (B 1) = 0 → False := by
    intro a a' hd1 hd2 i12 i13 ca ca' e z1
    have x := Eta a' a hd1 ca' ca (common_ne B C h 1 2 a 2 i12 e)
    have y := Era a' a hd2 ca' ca (common_ne B C h 1 3 a 3 i13 e)
    rw [← e, om_congr_right (B 1) (B 3) (B 1) ⟨P3.1.trans P1.1.symm, P3.2.trans P1.2.symm⟩,
      om_self, zero_add] at x
    rw [← e, om_congr_right (B 1) (B 2) (B 1) ⟨P2.1.trans P1.1.symm, P2.2.trans P1.2.symm⟩,
      om_self, zero_add] at y
    have h12 : cls (C 1) ≠ cls (C 2) := by rw [← h01]; exact h02
    have h13 : cls (C 1) ≠ cls (C 3) := by rw [← h01]; exact h03
    refine om_cut211 C h.2.1 oC h01 h12 h13 h23 ?_
    rw [om_add_right, om_add_right, q, q, q, z1, x, y]
    ring
  by_cases s0 : B 1 = C 0
  · refine inS 0 1 (by decide) (by decide) (by decide) (by decide) rfl h01.symm s0 ?_
    have g := g1
    rw [om_add_left, ← s0, om_self, zero_add] at g
    exact g
  by_cases s1 : B 1 = C 1
  · refine inS 1 0 (by decide) (by decide) (by decide) (by decide) h01.symm rfl s1 ?_
    rw [s1, om_self]
  -- Step 3, B 1 not in S: a vector of S equals B 1
  have x := Es2 1 0 (by decide) h01.symm rfl s1
  rw [om_add_right (C 3), om_congr_right (C 3) (B 2) (B 3)
    ⟨P2.1.trans P3.1.symm, P2.2.trans P3.2.symm⟩, CharTwo.add_self_eq_zero, add_zero] at x
  have np3 : ¬ PZ (B 3) := fun p => nu ⟨P3.1.symm.trans p.1, P3.2.symm.trans p.2⟩
  have c10 : cls (C 1) = cls (B 1) := h01.symm.trans b1.symm
  rcases om_eq_zero_cases (C 0) (B 3) x with p | p | ⟨e0, e1⟩
  · refine s1 (eq_of_coords _ _ ?_ ?_ ?_ ?_)
    · rw [P1.1, Pi.add_apply, p.1, zero_add]
    · rw [P1.2, Pi.add_apply, p.2, zero_add]
    · exact (congrArg Prod.fst c10).symm
    · exact (congrArg Prod.snd c10).symm
  · exact np3 p
  · refine s0 (eq_of_coords _ _ ?_ ?_ ?_ ?_)
    · rw [P1.1, ← P3.1, e0]
    · rw [P1.2, ← P3.2, e1]
    · exact congrArg Prod.fst b1
    · exact congrArg Prod.snd b1

end RotaBinary
