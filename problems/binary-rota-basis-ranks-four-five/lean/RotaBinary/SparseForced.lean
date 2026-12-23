import RotaBinary.SparsePatterns

/-!
# The sparse-edge case: the forced half pair is never a common vector (risk "x 2 = y 3")

In the six forced pattern pairs (classes `(x, x, c)` of `B 1, B 2, B 3` and
`(y, y, y, c)` of `C`, `{x, y, c}` the three nonzero classes) the only admissible half pair is
`b1 = B 3`, `w1 = C 3`, and `ESGood` needs `B 3 /= C 3`. This module proves that on every frame
with the hypotheses `ESHyp` the two vectors differ, so `ESHyp` and `ESGood` stay as written.

* `eq_of_coords`: a vector of `F_2^4` is determined by its four coordinates.
* `coset_five`: no five pairwise distinct vectors of `F_2^4` have equal coordinates 2, 3 (a coset
  of `P = span (e 0, e 1)` has four points).
* `es_sum_ne`: on an `ESHyp` frame, if `B i = C l` then `B j + B i` (`j /= i`) is no other vector
  `C l'` of row 2: else the edge `span (B i, B j)` of row 1 holds `C l` and `C l'`.
* **`es_forced_ne`**: in a forced pattern `B 3 /= C 3`: with `v = B 3 = C 3` the five vectors
  `B 1 + v, B 2 + v, C 0, C 1, C 2` lie in one class and are pairwise distinct.
* `mixedPairing_sum_form`: when the four cross pairs have distinct classes the mixed pairing is
  `om (w + w') (b + b')`, the pairing of the sums of the P-parts.
* **`esGood_forced`**, `esGood_forced_pat`, **`esGood_forced_six`**: the sparse-edge Y-lemma on the
  six forced pattern pairs (`b1 = B 3`, `w1 = C 3`, `w0 = C 2` or `C 1`; the two pairings vanish
  together only if `C 1`, `C 2` have equal P-parts).

## decide sites

Inequalities of fixed indices of Fin 3 and Fin 4; bijectivity of three fixed tables of Fin 4
(the orderings of esGood_forced); the fixed facts `a + b = 0 -> a = b` over `ZMod 2` and the class
minor over four bits (minor23_eq_one); the three fixed class identities of each of the six forced
pairs (esGood_forced_six).
-/

set_option autoImplicit false

namespace RotaBinary

/-- A vector of `F_2^4` is determined by its four coordinates. -/
theorem eq_of_coords (u v : Fin 4 → ZMod 2) (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) : u = v := by
  funext r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **A coset of `P` has four points.** No five pairwise distinct vectors of `F_2^4` have equal
coordinates 2, 3. -/
theorem coset_five (u : Fin 5 → Fin 4 → ZMod 2) (hu : Function.Injective u) (a b : ZMod 2)
    (h2 : ∀ i, u i 2 = a) (h3 : ∀ i, u i 3 = b) : False := by
  have hinj : Function.Injective (fun i => (u i 0, u i 1)) := by
    intro i j hij
    simp only [Prod.mk.injEq] at hij
    exact hu (eq_of_coords _ _ hij.1 hij.2 ((h2 i).trans (h2 j).symm) ((h3 i).trans (h3 j).symm))
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, Fintype.card_prod, ZMod.card] at hc
  omega

/-- **The sum law at a common vector.** On an `ESHyp` frame, if `B i = C l`, then for `j /= i` the
vector `B j + B i` is no other vector `C l'` of row 2 (sparse edges of row 1). -/
theorem es_sum_ne (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (i j l l' : Fin 4) (hij : i ≠ j)
    (hv : B i = C l) (hl : l' ≠ l) : B j + B i ≠ C l' := by
  intro he
  obtain ⟨-, -, -, -, -, -, hE⟩ := h
  refine hE 1 i j hij 2 l 2 l' (by decide) (by decide) (Or.inr hl.symm) ⟨?_, ?_⟩
  · change C l ∈ Submodule.span (ZMod 2) {B i, B j}
    rw [← hv]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · change C l' ∈ Submodule.span (ZMod 2) {B i, B j}
    rw [← he]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      (Submodule.subset_span (Set.mem_insert _ _))

/-- **The forced half pair is never a common vector**. In a forced
pattern (`B 1, B 2` of one class, `C 0, C 1, C 2` of one class, and that class the sum of the
class of `B 1` and the class of `B 3`), the vectors `B 3` and `C 3` differ. -/
theorem es_forced_ne (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (hB : cls (B 1) = cls (B 2)) (hC1 : cls (C 0) = cls (C 1)) (hC2 : cls (C 1) = cls (C 2))
    (hy : cls (B 1) + cls (B 3) = cls (C 0)) : B 3 ≠ C 3 := by
  intro hv
  have hBi := h.1.injective
  have hCi := h.2.1.injective
  have n12 : B 1 + B 3 ≠ B 2 + B 3 := fun e =>
    hBi.ne (by decide : (1 : Fin 4) ≠ 2) (add_right_cancel e)
  have s1 : ∀ l : Fin 4, l ≠ 3 → B 1 + B 3 ≠ C l := fun l hl =>
    es_sum_ne B C h 3 1 3 l (by decide) hv hl
  have s2 : ∀ l : Fin 4, l ≠ 3 → B 2 + B 3 ≠ C l := fun l hl =>
    es_sum_ne B C h 3 2 3 l (by decide) hv hl
  have c01 : C 0 ≠ C 1 := hCi.ne (by decide)
  have c02 : C 0 ≠ C 2 := hCi.ne (by decide)
  have c12 : C 1 ≠ C 2 := hCi.ne (by decide)
  have hy2 : B 1 2 + B 3 2 = C 0 2 := congrArg Prod.fst hy
  have hy3 : B 1 3 + B 3 3 = C 0 3 := congrArg Prod.snd hy
  have hb2 : B 1 2 = B 2 2 := congrArg Prod.fst hB
  have hb3 : B 1 3 = B 2 3 := congrArg Prod.snd hB
  have hc12 : C 0 2 = C 1 2 := congrArg Prod.fst hC1
  have hc13 : C 0 3 = C 1 3 := congrArg Prod.snd hC1
  have hc22 : C 1 2 = C 2 2 := congrArg Prod.fst hC2
  have hc23 : C 1 3 = C 2 3 := congrArg Prod.snd hC2
  let u : Fin 5 → Fin 4 → ZMod 2 := ![B 1 + B 3, B 2 + B 3, C 0, C 1, C 2]
  refine coset_five u ?_ (C 0 2) (C 0 3) ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (exfalso
         simp only [u, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at hij
         first
          | exact n12 hij | exact n12 hij.symm
          | exact s1 0 (by decide) hij | exact s1 0 (by decide) hij.symm
          | exact s1 1 (by decide) hij | exact s1 1 (by decide) hij.symm
          | exact s1 2 (by decide) hij | exact s1 2 (by decide) hij.symm
          | exact s2 0 (by decide) hij | exact s2 0 (by decide) hij.symm
          | exact s2 1 (by decide) hij | exact s2 1 (by decide) hij.symm
          | exact s2 2 (by decide) hij | exact s2 2 (by decide) hij.symm
          | exact c01 hij | exact c01 hij.symm
          | exact c02 hij | exact c02 hij.symm
          | exact c12 hij | exact c12 hij.symm)
  · intro i
    fin_cases i
    · change B 1 2 + B 3 2 = C 0 2
      exact hy2
    · change B 2 2 + B 3 2 = C 0 2
      rw [← hb2]
      exact hy2
    · rfl
    · exact hc12.symm
    · exact (hc12.trans hc22).symm
  · intro i
    fin_cases i
    · change B 1 3 + B 3 3 = C 0 3
      exact hy3
    · change B 2 3 + B 3 3 = C 0 3
      rw [← hb3]
      exact hy3
    · rfl
    · exact hc13.symm
    · exact (hc13.trans hc23).symm

/-- In `ZMod 2`, `a + b = 0` means `a = b`. -/
theorem zmod_two_eq_of_add (a b : ZMod 2) (h : a + b = 0) : a = b := by
  revert h
  revert a b
  decide

/-- Two distinct vectors of one class have a nonzero sum of P-parts. -/
theorem not_PZ_add (u v : Fin 4 → ZMod 2) (h2 : u 2 = v 2) (h3 : u 3 = v 3) (hne : u ≠ v) :
    ¬ PZ (u + v) := by
  rintro ⟨h0, h1⟩
  exact hne (eq_of_coords _ _ (zmod_two_eq_of_add _ _ h0) (zmod_two_eq_of_add _ _ h1) h2 h3)

/-- Two off-plane vectors of distinct classes have class minor `1`. -/
theorem minor23_eq_one (u v : Fin 4 → ZMod 2) (hu : ¬ (u 2 = 0 ∧ u 3 = 0))
    (hv : ¬ (v 2 = 0 ∧ v 3 = 0)) (hne : ¬ (u 2 = v 2 ∧ u 3 = v 3)) : minor2 2 3 u v = 1 := by
  unfold minor2
  revert hu hv hne
  generalize u 2 = a
  generalize u 3 = b
  generalize v 2 = c
  generalize v 3 = d
  revert a b c d
  decide

/-- **The sum form of the mixed pairing.** If the four cross pairs have distinct classes, the
mixed pairing is the pairing of the sums of the P-parts. -/
theorem mixedPairing_sum_form (b b' w w' : Fin 4 → ZMod 2) (h1 : minor2 2 3 b w = 1)
    (h2 : minor2 2 3 b' w' = 1) (h3 : minor2 2 3 b w' = 1) (h4 : minor2 2 3 b' w = 1) :
    mixedPairing b b' w w' = om (w + w') (b + b') := by
  rw [mixedPairing_cross, h1, h2, h3, h4]
  unfold minor2 om
  simp only [Pi.add_apply]
  ring

/-- **The sparse-edge Y-lemma on the six forced pattern pairs.** Classes `(x, x, c)` of
`B 1, B 2, B 3` and `(y, y, y, c)` of `C`, with `x + c = y`, `x /= y` and `omega (y, c) /= 0`: the
half pair `b1 = B 3`, `w1 = C 3` (distinct by `es_forced_ne`) and `w0 = C 2` or `w0 = C 1` leave the
pairs `(B 1, B 2)` and `(C 0, C 1)` or `(C 0, C 2)`, whose mixed pairing is the pairing of the
P-part sums (`mixedPairing_sum_form`); both vanish only if `C 1` and `C 2` have equal P-parts,
hence are equal. -/
theorem esGood_forced (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (hB : cls (B 1) = cls (B 2)) (hC1 : cls (C 0) = cls (C 1)) (hC2 : cls (C 1) = cls (C 2))
    (hy : cls (B 1) + cls (B 3) = cls (C 0)) (hc : cls (C 3) = cls (B 3))
    (hxy : cls (B 1) ≠ cls (C 0)) (hω : C 0 3 * B 3 2 + C 0 2 * B 3 3 ≠ 0) : ESGood B C := by
  have hne := es_forced_ne B C h hB hC1 hC2 hy
  have hBi := h.1.injective
  have hCi := h.2.1.injective
  have hoB := h.2.2.2.2.1
  have hoC := h.2.2.2.2.2.1
  have hb2 : B 1 2 = B 2 2 := congrArg Prod.fst hB
  have hb3 : B 1 3 = B 2 3 := congrArg Prod.snd hB
  have hc12 : C 0 2 = C 1 2 := congrArg Prod.fst hC1
  have hc13 : C 0 3 = C 1 3 := congrArg Prod.snd hC1
  have hc22 : C 1 2 = C 2 2 := congrArg Prod.fst hC2
  have hc23 : C 1 3 = C 2 3 := congrArg Prod.snd hC2
  have hx0 : ¬ (B 1 2 = C 0 2 ∧ B 1 3 = C 0 3) := fun e => hxy (Prod.ext e.1 e.2)
  have o1 : ¬ (B 1 2 = 0 ∧ B 1 3 = 0) := hoB 0
  have o2 : ¬ (B 2 2 = 0 ∧ B 2 3 = 0) := hoB 1
  have q0 : ¬ (C 0 2 = 0 ∧ C 0 3 = 0) := hoC 0
  have q1 : ¬ (C 1 2 = 0 ∧ C 1 3 = 0) := hoC 1
  have q2 : ¬ (C 2 2 = 0 ∧ C 2 3 = 0) := hoC 2
  have m10 := minor23_eq_one _ _ o1 q0 hx0
  have m11 := minor23_eq_one _ _ o1 q1 (by rw [← hc12, ← hc13]; exact hx0)
  have m12 := minor23_eq_one _ _ o1 q2 (by rw [← hc22, ← hc23, ← hc12, ← hc13]; exact hx0)
  have m20 := minor23_eq_one _ _ o2 q0 (by rw [← hb2, ← hb3]; exact hx0)
  have m21 := minor23_eq_one _ _ o2 q1 (by rw [← hb2, ← hb3, ← hc12, ← hc13]; exact hx0)
  have m22 := minor23_eq_one _ _ o2 q2
    (by rw [← hb2, ← hb3, ← hc22, ← hc23, ← hc12, ← hc13]; exact hx0)
  have μ01 := mixedPairing_sum_form (B 1) (B 2) (C 0) (C 1) m10 m21 m11 m20
  have μ02 := mixedPairing_sum_form (B 1) (B 2) (C 0) (C 2) m10 m22 m12 m20
  have hd := not_PZ_add (B 1) (B 2) hb2 hb3 (hBi.ne (by decide))
  have h01 := not_PZ_add (C 0) (C 1) hc12 hc13 (hCi.ne (by decide))
  have h02 := not_PZ_add (C 0) (C 2) (hc12.trans hc22) (hc13.trans hc23) (hCi.ne (by decide))
  have hβ : Function.Bijective (![0, 3, 1, 2] : Fin 4 → Fin 4) := by decide
  have hγ1 : Function.Bijective (![2, 3, 0, 1] : Fin 4 → Fin 4) := by decide
  have hγ2 : Function.Bijective (![1, 3, 0, 2] : Fin 4 → Fin 4) := by decide
  by_cases e1 : om (C 0 + C 1) (B 1 + B 2) = 0
  · by_cases e2 : om (C 0 + C 2) (B 1 + B 2) = 0
    · exfalso
      rcases om_eq_zero_cases _ _ e1 with z | z | ⟨a0, a1⟩
      · exact h01 z
      · exact hd z
      rcases om_eq_zero_cases _ _ e2 with z | z | ⟨b0, b1⟩
      · exact h02 z
      · exact hd z
      have k0 : C 1 0 = C 2 0 := add_left_cancel (a0.trans b0.symm)
      have k1 : C 1 1 = C 2 1 := add_left_cancel (a1.trans b1.symm)
      exact hCi.ne (by decide : (1 : Fin 4) ≠ 2) (eq_of_coords _ _ k0 k1 hc22 hc23)
    · refine esGood_of_mu B C (perm4 _ hβ) (perm4 _ hγ2) rfl ?_ ?_ ?_ ?_
      · exact hc
      · exact hne
      · change C 1 3 * B 3 2 + C 1 2 * B 3 3 ≠ 0
        rw [← hc12, ← hc13]
        exact hω
      · change mixedPairing (B 1) (B 2) (C 0) (C 2) ≠ 0
        rw [μ02]
        exact e2
  · refine esGood_of_mu B C (perm4 _ hβ) (perm4 _ hγ1) rfl ?_ ?_ ?_ ?_
    · exact hc
    · exact hne
    · change C 2 3 * B 3 2 + C 2 2 * B 3 3 ≠ 0
      rw [← hc22, ← hc23, ← hc12, ← hc13]
      exact hω
    · change mixedPairing (B 1) (B 2) (C 0) (C 1) ≠ 0
      rw [μ01]
      exact e1

/-- **The sparse-edge Y-lemma on a forced pattern pair, in pattern form.** -/
theorem esGood_forced_pat (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (x y c : ZMod 2 × ZMod 2) (hxc : x + c = y) (hxy : x ≠ y) (hω : y.2 * c.1 + y.1 * c.2 ≠ 0)
    (hP : Pat x x c (fun i : Fin 3 => B i.succ)) (hQ : Pat4 y y y c C) : ESGood B C := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
  have cB1 : cls (B 1) = x := Prod.ext p1 p2
  have cB2 : cls (B 2) = x := Prod.ext p3 p4
  have cB3 : cls (B 3) = c := Prod.ext p5 p6
  have cC0 : cls (C 0) = y := Prod.ext q1 q2
  have cC1 : cls (C 1) = y := Prod.ext q3 q4
  have cC2 : cls (C 2) = y := Prod.ext q5 q6
  have cC3 : cls (C 3) = c := Prod.ext q7 q8
  refine esGood_forced B C h (cB1.trans cB2.symm) (cC0.trans cC1.symm) (cC1.trans cC2.symm)
    (by rw [cB1, cB3, cC0, hxc]) (cC3.trans cB3.symm) (by rw [cB1, cC0]; exact hxy) ?_
  have r2 : B 3 2 = c.1 := p5
  have r3 : B 3 3 = c.2 := p6
  rw [q1, q2, r2, r3]
  exact hω

/-- **The sparse-edge Y-lemma on the six forced pattern pairs** AAB x GGGB, AAG x BBBG, BBA x GGGA,
BBG x AAAG, GGA x BBBA, GGB x AAAB (`A = (1, 0)`, `B = (0, 1)`, `G = (1, 1)`). -/
theorem esGood_forced_six (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (hpat : (Pat (1, 0) (1, 0) (0, 1) (fun i : Fin 3 => B i.succ) ∧
        Pat4 (1, 1) (1, 1) (1, 1) (0, 1) C) ∨
      (Pat (1, 0) (1, 0) (1, 1) (fun i : Fin 3 => B i.succ) ∧
        Pat4 (0, 1) (0, 1) (0, 1) (1, 1) C) ∨
      (Pat (0, 1) (0, 1) (1, 0) (fun i : Fin 3 => B i.succ) ∧
        Pat4 (1, 1) (1, 1) (1, 1) (1, 0) C) ∨
      (Pat (0, 1) (0, 1) (1, 1) (fun i : Fin 3 => B i.succ) ∧
        Pat4 (1, 0) (1, 0) (1, 0) (1, 1) C) ∨
      (Pat (1, 1) (1, 1) (1, 0) (fun i : Fin 3 => B i.succ) ∧
        Pat4 (0, 1) (0, 1) (0, 1) (1, 0) C) ∨
      (Pat (1, 1) (1, 1) (0, 1) (fun i : Fin 3 => B i.succ) ∧
        Pat4 (1, 0) (1, 0) (1, 0) (0, 1) C)) : ESGood B C := by
  rcases hpat with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;>
    exact esGood_forced_pat B C h _ _ _ (by decide) (by decide) (by decide) hP hQ

end RotaBinary
