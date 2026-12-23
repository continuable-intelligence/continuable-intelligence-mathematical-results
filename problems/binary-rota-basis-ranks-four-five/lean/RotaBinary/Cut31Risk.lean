import RotaBinary.Cut22

/-!
# The (3,1) cut of row 2: the risk branch

Row 2 of
shape (3,1): `C 0, C 1, C 2` of class sigma, `C 3` of class tau. There the mixed pairing gives one
equation only; the block `flatY` itself decides.

* `flatY_risk`: `flatY b' w b w' + flatY b w b' w' = om (b + w) (b + w')` when `b + b'` is
  `e 2 + e 3`, `w 3 = w' 2 = 1` and `b 2 + b 3 = 1`.
* `om_two_ne`: `om (x + v) (x + w) /= 0` for `v /= w` of one class when `x + v`, `x + w` have
  nonzero P-parts.
* `esGood_at`: an admissible choice with `flatY /= 0` at given places.
* **`cut31_risk`**: the sparse-edge Y-lemma holds on the risk branch (every frame, every position):
  the universal negation of the candidate formula of this case.
* `pz_coord_or`: a vector of P-part zero off `P` is `e 2`, `e 3` or has class `(1, 1)`.

## decide sites

Inequalities of fixed indices of Fin 4; the fixed fact over two bits `not (a, b) = (0, 0)`,
`not (a, b) = (1, 1)` implies `a + b = 1` (`cls_sum_one`); no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- Two bits, not both `0` and not both `1`, sum to `1` (`decide` on the fixed table of four
entries). -/
theorem bits_sum_one (a b : ZMod 2) (h0 : ¬ (a = 0 ∧ b = 0)) (h1 : ¬ (a = 1 ∧ b = 1)) :
    a + b = 1 := by
  revert h0 h1
  revert a b
  decide

/-- An off-plane class other than `(1, 1)` has coordinate sum `1`. -/
theorem cls_sum_one (x : Fin 4 → ZMod 2) (ox : ¬ (x 2 = 0 ∧ x 3 = 0))
    (nx : ¬ (x 2 = 1 ∧ x 3 = 1)) : x 2 + x 3 = 1 :=
  bits_sum_one _ _ ox nx

/-- **The block identity of the risk branch.** -/
theorem flatY_risk (b b' w w' : Fin 4 → ZMod 2) (pd : PZ (b + b')) (d2 : (b + b') 2 = 1)
    (d3 : (b + b') 3 = 1) (w3 : w 3 = 1) (v2 : w' 2 = 1) (hb : b 2 + b 3 = 1) :
    flatY b' w b w' + flatY b w b' w' = om (b + w) (b + w') := by
  have two : (2 : ZMod 2) = 0 := rfl
  have p0 := pd.1
  have p1 := pd.2
  simp only [Pi.add_apply] at p0 p1 d2 d3
  have e0 : b' 0 = b 0 := by linear_combination p0 - b 0 * two
  have e1 : b' 1 = b 1 := by linear_combination p1 - b 1 * two
  have e2 : b' 2 = b 2 + 1 := by linear_combination d2 - b 2 * two
  have e3 : b' 3 = b 3 + 1 := by linear_combination d3 - b 3 * two
  have h3 : b 3 = 1 + b 2 := by linear_combination hb - b 2 * two
  unfold flatY minor2 om
  simp only [Pi.add_apply]
  simp only [e0, e1, e2, e3, w3, v2, h3]
  ring_nf
  reduce_mod_char

/-- Two sums through one vector with nonzero P-parts and a difference of nonzero P-part pair to
a nonzero value. -/
theorem om_two_ne (x v w : Fin 4 → ZMod 2) (pv : ¬ PZ (x + v)) (pw : ¬ PZ (x + w))
    (hvw : cls v = cls w) (nvw : v ≠ w) : om (x + v) (x + w) ≠ 0 := by
  intro e
  rcases om_eq_zero_cases _ _ e with p | p | ⟨a0, a1⟩
  · exact pv p
  · exact pw p
  · simp only [Pi.add_apply] at a0 a1
    exact not_pz_sum_two v w hvw nvw
      ⟨by simp only [Pi.add_apply, add_left_cancel a0]; exact CharTwo.add_self_eq_zero _,
        by simp only [Pi.add_apply, add_left_cancel a1]; exact CharTwo.add_self_eq_zero _⟩

/-- Of `x + v` and `x + w` (`v /= w` of one class) at most one has P-part zero. -/
theorem not_pz_of_pz (x v w : Fin 4 → ZMod 2) (pv : PZ (x + v)) (hvw : cls v = cls w)
    (nvw : v ≠ w) : ¬ PZ (x + w) := by
  intro pw
  have two : (2 : ZMod 2) = 0 := rfl
  have a0 := pv.1
  have a1 := pv.2
  have b0 := pw.1
  have b1 := pw.2
  simp only [Pi.add_apply] at a0 a1 b0 b1
  exact not_pz_sum_two v w hvw nvw
    ⟨by simp only [Pi.add_apply]; linear_combination a0 + b0 - x 0 * two,
      by simp only [Pi.add_apply]; linear_combination a1 + b1 - x 1 * two⟩

/-- An admissible choice with `flatY /= 0` at given places. -/
theorem esGood_at (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (j k k' l0 l1 l l' : Fin 4)
    (hB : D4 0 j k k') (hC : D4 l0 l1 l l') (c1 : cls (C l1) = cls (B j)) (c2 : B j ≠ C l1)
    (c3 : cls (C l0) ≠ cls (B j)) (hY : flatY (B k) (C l) (B k') (C l') ≠ 0) : ESGood B C := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hB
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hC
  obtain ⟨β, b0, b1, b2, b3⟩ := perm4_exists 0 j k k' a1 a2 a3 a4 a5 a6
  obtain ⟨γ, g0, g1, g2, g3⟩ := perm4_exists l0 l1 l l' f1 f2 f3 f4 f5 f6
  refine ⟨β, γ, b0, by rw [g1, b1]; exact c1, by rw [g1, b1]; exact c2, ?_,
    by rw [b2, g2, b3, g3]; exact hY⟩
  rw [g0, b1]
  exact omega_ne_of_cls _ _ (h.2.2.2.2.2.1 l0) (es_offB B C h j a1.symm) c3

/-- A vector of P-part zero off `P` is `e 2`, `e 3`, or has class `(1, 1)`. -/
theorem pz_coord_or (d : Fin 4 → ZMod 2) (pd : PZ d) (od : ¬ (d 2 = 0 ∧ d 3 = 0)) :
    d = coordRow 2 ∨ d = coordRow 3 ∨ (d 2 = 1 ∧ d 3 = 1) := by
  rcases cls3 d od with ⟨a2, a3⟩ | ⟨a2, a3⟩ | q
  · exact Or.inl (eq_of_coords _ _ (by simp [coordRow, pd.1]) (by simp [coordRow, pd.2])
      (by simp [coordRow, a2]) (by simp [coordRow, a3]))
  · exact Or.inr (Or.inl (eq_of_coords _ _ (by simp [coordRow, pd.1]) (by simp [coordRow, pd.2])
      (by simp [coordRow, a2]) (by simp [coordRow, a3])))
  · exact Or.inr (Or.inr q)

/-- **The sparse-edge Y-lemma on the risk branch of the (3,1) cut** (every frame, every position):
row 2 of shape (3,1), the common vector `B m = C 3`, `B m + B n` of P-part zero and class `(1, 1)`,
`B j` of class sigma or tau. With `a` the index of `S = {C 0, C 1, C 2}` whose P-part is that of
`C 3` (if any; at most one, `not_pz_of_pz`), `w1, w0` are `C a`, `C 3` in the order the class of
`B j` asks for, and one of the two orderings of the remaining pairs has `flatY /= 0` (`flatY_risk`,
`om_two_ne`). This is the universal negation of the candidate formula of this case. -/
theorem cut31_risk (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h1 : cls (C 0) = cls (C 1)) (h2 : cls (C 0) = cls (C 2)) (h3 : cls (C 0) ≠ cls (C 3))
    (j m n : Fin 4) (hB : D4 0 j m n) (e : B m = C 3)
    (hj : cls (B j) = cls (C 0) ∨ cls (B j) = cls (C 3)) (n0 : cls (B n) ≠ cls (C 0))
    (n3 : cls (B n) ≠ cls (C 3)) (pd : PZ (B m + B n))
    (dd : (B m + B n) 2 = 1 ∧ (B m + B n) 3 = 1) : ESGood B C := by
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have two : (2 : ZMod 2) = 0 := rfl
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hB
  have s := cls_three_sum (C 0) (C 3) (B n) (oC 0) (oC 3) (oB n a3.symm) h3 (fun q => n0 q.symm)
    (fun q => n3 q.symm)
  have dd2 := dd.1
  have dd3 := dd.2
  simp only [Pi.add_apply] at s
  simp only [Pi.add_apply, e] at dd2 dd3
  have c02 : C 0 2 = 1 := by linear_combination s.1 - dd2 - two
  have c03 : C 0 3 = 1 := by linear_combination s.2 - dd3 - two
  have σS : ∀ l, cls (C l) = cls (C 0) → C l 2 = 1 ∧ C l 3 = 1 := fun l hl =>
    ⟨(congrArg Prod.fst hl).trans c02, (congrArg Prod.snd hl).trans c03⟩
  have hb : C 3 2 + C 3 3 = 1 := cls_sum_one (C 3) (oC 3)
    (fun q => h3 (Prod.ext (c02.trans q.1.symm) (c03.trans q.2.symm)))
  have key : ∀ a k k' : Fin 4, D4 3 a k k' → cls (C a) = cls (C 0) → cls (C k) = cls (C 0) →
      cls (C k') = cls (C 0) → ¬ PZ (C 3 + C k) → ¬ PZ (C 3 + C k') → ESGood B C := by
    intro a k k' hC ca ck ck' nk nk'
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hC
    have hom : om (B m + C k) (B m + C k') ≠ 0 := by
      rw [e]
      exact om_two_ne _ _ _ nk nk' (ck.trans ck'.symm) (c_ne B C h k k' f6)
    have hs := flatY_risk (B m) (B n) (C k) (C k') pd dd.1 dd.2 (σS k ck).2 (σS k' ck').1
      (by rw [e]; exact hb)
    obtain ⟨l0, l1, hC', c1, c2, c3⟩ : ∃ l0 l1 : Fin 4, D4 l0 l1 k k' ∧
        cls (C l1) = cls (B j) ∧ B j ≠ C l1 ∧ cls (C l0) ≠ cls (B j) := by
      rcases hj with bj | bj
      · exact ⟨3, a, ⟨f1, f2, f3, f4, f5, f6⟩, ca.trans bj.symm,
          common_ne B C h m j 3 a a4.symm e, by rw [bj]; exact fun q => h3 q.symm⟩
      · exact ⟨a, 3, ⟨f1.symm, f4, f5, f2, f3, f6⟩, bj.symm,
          fun q => a4 (h.1.injective (q.trans e.symm)), by rw [bj, ca]; exact h3⟩
    by_cases f : flatY (B n) (C k) (B m) (C k') = 0
    · refine esGood_at B C h j m n l0 l1 k k' ⟨a1, a2, a3, a4, a5, a6⟩ hC' c1 c2 c3 ?_
      rw [f, zero_add] at hs
      rw [hs]
      exact hom
    · exact esGood_at B C h j n m l0 l1 k k' ⟨a1, a3, a2, a5, a4, a6.symm⟩ hC' c1 c2 c3 f
  by_cases p0 : PZ (C 3 + C 0)
  · exact key 0 1 2 (by decide) rfl h1.symm h2.symm
      (not_pz_of_pz (C 3) (C 0) (C 1) p0 h1 (c_ne B C h 0 1 (by decide)))
      (not_pz_of_pz (C 3) (C 0) (C 2) p0 h2 (c_ne B C h 0 2 (by decide)))
  by_cases p1 : PZ (C 3 + C 1)
  · exact key 1 0 2 (by decide) h1.symm rfl h2.symm p0
      (not_pz_of_pz (C 3) (C 1) (C 2) p1 (h1.symm.trans h2) (c_ne B C h 1 2 (by decide)))
  · exact key 2 0 1 (by decide) h2.symm rfl h1.symm p0 p1

end RotaBinary
