import RotaBinary.SparseTriple

/-!
# The sparse-edge case: the family F3

Family F3 (T-noC): row 1 of classes `(x, x, c)`, row 2 of classes `(y, y, y, x)`
with `y = x + c`. The half pair is `b1` of class `x` in row 1 and `w1 = C 3`; the remaining
pairs `b, B 3` and `w, w'` (class `y`) have four distinct cross classes, so the mixed pairing is
`om (w + w') (b + B 3)` (`mixedPairing_sum_form`) and the triple-sum law chooses `w0` once
`b + B 3` has nonzero P-part.

* `cls_add_self`, `pparts_ne`, `pz_coord`, `pparts_cover`: facts of the fixed
  plane `F_2^2` of classes and P-parts.
* `es_sum_ne2`: on an `ESHyp` frame, if `C l = B i` then `C k + C l` (`k /= l`) is no other vector
  `B i'` of row 1 (sparse edge `span (C k, C l)` of row 2).
* **`es_common_npz`**: if `B i = C 3` (a common vector) and `C 0, C 1, C 2` have one class with
  `cls (C 0) + cls (B i) = cls (B 3)`, then `B i + B 3` has nonzero P-part: else the five P-parts
  of `B i, C 0, C 1, C 2` are pairwise distinct and nonzero, or one of the two P-part-zero vectors
  `C k + C 3`, `B i + B 3` is a coordinate vector of row 0 on an edge holding the common vector.
* `esGood_lever_sum`, `esGood_F3_finish`: the lever in the sum form.
* **`esGood_F3`**: the law of family F3 from the class relations only.

## decide sites

Inequalities of fixed indices of Fin 3, Fin 4 and Fin 5, and the bijectivity of five fixed tables
of Fin 4 (the orderings of `esGood_F3`, `esGood_F3_finish`); no decide on the classes `x, c`.
`pz_coord` splits the class of one vector of the edge `span (e 2, e 3)` by `cls3` (a fact of the
fixed plane: of two distinct nonzero points of `F_2^2` one is a coordinate point).
-/

set_option autoImplicit false

namespace RotaBinary

/-- In the plane of classes, `x + x = 0`. -/
theorem cls_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 :=
  Prod.ext (CharTwo.add_self_eq_zero x.1) (CharTwo.add_self_eq_zero x.2)

/-- Two distinct vectors of one class have distinct P-parts. -/
theorem pparts_ne (u v : Fin 4 → ZMod 2) (hc : cls u = cls v) (hne : u ≠ v) :
    ¬ (u 0 = v 0 ∧ u 1 = v 1) := fun e =>
  hne (eq_of_coords _ _ e.1 e.2 (congrArg Prod.fst hc) (congrArg Prod.snd hc))

/-- Of two vectors of the edge `span (e 2, e 3)` with distinct nonzero classes, one is a coordinate
vector of row 0 (a fact of the fixed plane `F_2^2`). -/
theorem pz_coord (u u' : Fin 4 → ZMod 2) (hu : PZ u) (hu' : PZ u') (ou : ¬ (u 2 = 0 ∧ u 3 = 0))
    (ou' : ¬ (u' 2 = 0 ∧ u' 3 = 0)) (hne : cls u ≠ cls u') :
    u = coordRow 2 ∨ u = coordRow 3 ∨ u' = coordRow 2 ∨ u' = coordRow 3 := by
  rcases cls3 u ou with ⟨a2, a3⟩ | ⟨a2, a3⟩ | ⟨a2, a3⟩
  · exact Or.inl (eq_of_coords _ _ (by simp [coordRow, hu.1]) (by simp [coordRow, hu.2])
      (by simp [coordRow, a2]) (by simp [coordRow, a3]))
  · exact Or.inr (Or.inl (eq_of_coords _ _ (by simp [coordRow, hu.1]) (by simp [coordRow, hu.2])
      (by simp [coordRow, a2]) (by simp [coordRow, a3])))
  rcases cls3 u' ou' with ⟨b2, b3⟩ | ⟨b2, b3⟩ | ⟨b2, b3⟩
  · exact Or.inr (Or.inr (Or.inl (eq_of_coords _ _ (by simp [coordRow, hu'.1])
      (by simp [coordRow, hu'.2]) (by simp [coordRow, b2]) (by simp [coordRow, b3]))))
  · exact Or.inr (Or.inr (Or.inr (eq_of_coords _ _ (by simp [coordRow, hu'.1])
      (by simp [coordRow, hu'.2]) (by simp [coordRow, b2]) (by simp [coordRow, b3]))))
  · exact (hne (Prod.ext (a2.trans b2.symm) (a3.trans b3.symm))).elim

/-- **Three distinct nonzero P-parts cover every nonzero P-part** (the Pluecker relation of four
P-parts, `om_pluecker`, with all six pairings equal to `1` reads `1 = 0`). -/
theorem pparts_cover (a0 a1 a2 v : Fin 4 → ZMod 2) (h0 : ¬ PZ a0) (h1 : ¬ PZ a1) (h2 : ¬ PZ a2)
    (hv : ¬ PZ v) (n01 : ¬ (a0 0 = a1 0 ∧ a0 1 = a1 1)) (n02 : ¬ (a0 0 = a2 0 ∧ a0 1 = a2 1))
    (n12 : ¬ (a1 0 = a2 0 ∧ a1 1 = a2 1)) :
    (a0 0 = v 0 ∧ a0 1 = v 1) ∨ (a1 0 = v 0 ∧ a1 1 = v 1) ∨ (a2 0 = v 0 ∧ a2 1 = v 1) := by
  by_cases e0 : a0 0 = v 0 ∧ a0 1 = v 1
  · exact Or.inl e0
  by_cases e1 : a1 0 = v 0 ∧ a1 1 = v 1
  · exact Or.inr (Or.inl e1)
  by_cases e2 : a2 0 = v 0 ∧ a2 1 = v 1
  · exact Or.inr (Or.inr e2)
  exfalso
  have one : ∀ s t : Fin 4 → ZMod 2, ¬ PZ s → ¬ PZ t → ¬ (s 0 = t 0 ∧ s 1 = t 1) → om s t = 1 :=
    fun s t hs ht hst => (zmod_two_cases (om s t)).resolve_left fun e =>
      (om_eq_zero_cases s t e).elim hs fun e' => e'.elim ht hst
  have hp := om_pluecker a0 a1 a2 v
  rw [one _ _ h0 h1 n01, one _ _ h2 hv e2, one _ _ h0 h2 n02, one _ _ h1 hv e1, one _ _ h0 hv e0,
    one _ _ h1 h2 n12] at hp
  simp at hp

/-- **The sum law at a common vector, row 2.** On an `ESHyp` frame, if `C l = B i`, then for
`k /= l` the vector `C k + C l` is no other vector `B i'` of row 1 (sparse edges of row 2). -/
theorem es_sum_ne2 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (k l i i' : Fin 4) (hkl : k ≠ l)
    (hv : C l = B i) (hi : i ≠ i') : C k + C l ≠ B i' := by
  intro he
  obtain ⟨-, -, -, -, -, -, hE⟩ := h
  refine hE 2 k l hkl 1 i 1 i' (by decide) (by decide) (Or.inr hi) ⟨?_, ?_⟩
  · change B i ∈ Submodule.span (ZMod 2) {C k, C l}
    rw [← hv]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · change B i' ∈ Submodule.span (ZMod 2) {C k, C l}
    rw [← he]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

/-- The step of `es_common_npz` at one vector `C k` with the P-part of the common vector. -/
theorem es_common_step (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (i k : Fin 4) (hi3 : i ≠ 3)
    (hk3 : k ≠ 3) (hv : B i = C 3) (hp : PZ (B i + B 3)) (hk : C k 0 = B i 0 ∧ C k 1 = B i 1)
    (hs : cls (C k) + cls (B i) = cls (B 3)) (hz : cls (B i) + cls (B 3) = cls (C k))
    (hd : cls (B 3) ≠ cls (C k)) (o3 : ¬ (B 3 2 = 0 ∧ B 3 3 = 0))
    (ok : ¬ (C k 2 = 0 ∧ C k 3 = 0)) : False := by
  have hE := h.2.2.2.2.2.2
  have pk : PZ (C k + B i) := ⟨by
      change C k 0 + B i 0 = 0
      rw [hk.1]
      exact CharTwo.add_self_eq_zero _, by
      change C k 1 + B i 1 = 0
      rw [hk.2]
      exact CharTwo.add_self_eq_zero _⟩
  have os : ¬ ((C k + B i) 2 = 0 ∧ (C k + B i) 3 = 0) := by
    intro e
    apply o3
    exact ⟨(congrArg Prod.fst hs).symm.trans e.1, (congrArg Prod.snd hs).symm.trans e.2⟩
  have oz : ¬ ((B i + B 3) 2 = 0 ∧ (B i + B 3) 3 = 0) := by
    intro e
    apply ok
    exact ⟨(congrArg Prod.fst hz).symm.trans e.1, (congrArg Prod.snd hz).symm.trans e.2⟩
  have hne : cls (C k + B i) ≠ cls (B i + B 3) := by
    intro e
    apply hd
    have e' : cls (C k) + cls (B i) = cls (B i) + cls (B 3) := e
    rw [hs, hz] at e'
    exact e'
  rcases pz_coord _ _ pk hp os oz hne with e | e | e | e
  · refine hE 2 k 3 hk3 0 2 1 i (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
    · change coordRow 2 ∈ Submodule.span (ZMod 2) {C k, C 3}
      rw [← e, hv]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · change B i ∈ Submodule.span (ZMod 2) {C k, C 3}
      rw [hv]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · refine hE 2 k 3 hk3 0 3 1 i (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
    · change coordRow 3 ∈ Submodule.span (ZMod 2) {C k, C 3}
      rw [← e, hv]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · change B i ∈ Submodule.span (ZMod 2) {C k, C 3}
      rw [hv]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · refine hE 1 i 3 hi3 0 2 2 3 (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
    · change coordRow 2 ∈ Submodule.span (ZMod 2) {B i, B 3}
      rw [← e]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · change C 3 ∈ Submodule.span (ZMod 2) {B i, B 3}
      rw [← hv]
      exact Submodule.subset_span (Set.mem_insert _ _)
  · refine hE 1 i 3 hi3 0 3 2 3 (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
    · change coordRow 3 ∈ Submodule.span (ZMod 2) {B i, B 3}
      rw [← e]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · change C 3 ∈ Submodule.span (ZMod 2) {B i, B 3}
      rw [← hv]
      exact Submodule.subset_span (Set.mem_insert _ _)

/-- **A common vector keeps the P-part of its row partner.** If `B i = C 3` (`i /= 3`) and
`C 0, C 1, C 2` have one class with `cls (C 0) + cls (B i) = cls (B 3)` and
`cls (B i) + cls (B 3) = cls (C 0)`, `cls (B 3) /= cls (C 0)`, then `B i + B 3` has nonzero
P-part. -/
theorem es_common_npz (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (i : Fin 4)
    (hi3 : i ≠ 3) (hv : B i = C 3) (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) = cls (C 2))
    (hs : cls (C 0) + cls (B i) = cls (B 3)) (hz : cls (B i) + cls (B 3) = cls (C 0))
    (hd : cls (B 3) ≠ cls (C 0)) : ¬ PZ (B i + B 3) := by
  intro hp
  have hCi := h.2.1.injective
  have hoC := h.2.2.2.2.2.1
  have o3 : ¬ (B 3 2 = 0 ∧ B 3 3 = 0) := h.2.2.2.2.1 2
  have q0 : B 3 0 = B i 0 :=
    (zmod_two_eq_of_add _ _ hp.1).symm
  have q1 : B 3 1 = B i 1 :=
    (zmod_two_eq_of_add _ _ hp.2).symm
  -- the common vector has nonzero P-part
  have nv : ¬ PZ (B i) := fun hz' =>
    es_pz_B B C h i 3 hi3 hz' ⟨q0.trans hz'.1, q1.trans hz'.2⟩
  -- no C k (k /= 3) has P-part zero
  have nC : ∀ k : Fin 4, k ≠ 3 → cls (C k) = cls (C 0) → ¬ PZ (C k) := by
    intro k hk hck hzk
    refine es_sum_ne2 B C h k 3 i 3 hk hv.symm hi3 ?_
    have hs' := hs
    rw [← hck] at hs'
    refine eq_of_coords _ _ ?_ ?_ ?_ ?_
    · change C k 0 + C 3 0 = B 3 0
      rw [hzk.1, zero_add, ← hv, q0]
    · change C k 1 + C 3 1 = B 3 1
      rw [hzk.2, zero_add, ← hv, q1]
    · change C k 2 + C 3 2 = B 3 2
      rw [← hv]
      exact congrArg Prod.fst hs'
    · change C k 3 + C 3 3 = B 3 3
      rw [← hv]
      exact congrArg Prod.snd hs'
  have n0 := nC 0 (by decide) rfl
  have n1 := nC 1 (by decide) h01.symm
  have n2 := nC 2 (by decide) h02.symm
  rcases pparts_cover (C 0) (C 1) (C 2) (B i) n0 n1 n2 nv
      (pparts_ne _ _ h01 (hCi.ne (by decide))) (pparts_ne _ _ h02 (hCi.ne (by decide)))
      (pparts_ne _ _ (h01.symm.trans h02) (hCi.ne (by decide))) with e | e | e
  · exact es_common_step B C h i 0 hi3 (by decide) hv hp e hs hz hd o3 (hoC 0)
  · exact es_common_step B C h i 1 hi3 (by decide) hv hp e (by rw [← h01]; exact hs)
      (by rw [← h01]; exact hz) (by rw [← h01]; exact hd) o3 (hoC 1)
  · exact es_common_step B C h i 2 hi3 (by decide) hv hp e (by rw [← h02]; exact hs)
      (by rw [← h02]; exact hz) (by rw [← h02]; exact hd) o3 (hoC 2)

/-- **The lever in the sum form.** The half choice whose remaining pairs `b, b'` and `w, w'` have
four distinct cross classes gives `ESGood` when `om (w + w') (b + b') /= 0`. -/
theorem esGood_lever_sum (B C : Fin 4 → Fin 4 → ZMod 2) (β γ : Equiv.Perm (Fin 4)) (hb0 : β 0 = 0)
    (b1 b b' w0 w1 w w' : Fin 4 → ZMod 2)
    (e1 : B (β 1) = b1) (e2 : B (β 2) = b) (e3 : B (β 3) = b')
    (f0 : C (γ 0) = w0) (f1 : C (γ 1) = w1) (f2 : C (γ 2) = w) (f3 : C (γ 3) = w')
    (ob1 : ¬ (b1 2 = 0 ∧ b1 3 = 0)) (ob : ¬ (b 2 = 0 ∧ b 3 = 0)) (ob' : ¬ (b' 2 = 0 ∧ b' 3 = 0))
    (ow0 : ¬ (w0 2 = 0 ∧ w0 3 = 0)) (ow : ¬ (w 2 = 0 ∧ w 3 = 0)) (ow' : ¬ (w' 2 = 0 ∧ w' 3 = 0))
    (h1 : cls w1 = cls b1) (h2 : b1 ≠ w1) (h3 : cls w0 ≠ cls b1)
    (c1 : cls b ≠ cls w) (c2 : cls b' ≠ cls w') (c3 : cls b ≠ cls w') (c4 : cls b' ≠ cls w)
    (hμ : om (w + w') (b + b') ≠ 0) : ESGood B C := by
  subst e1 e2 e3 f0 f1 f2 f3
  refine esGood_of_mu B C β γ hb0 h1 h2 (omega_ne_of_cls _ _ ow0 ob1 h3) ?_
  rw [mixedPairing_sum_form _ _ _ _ (minor23_eq_one_cls _ _ ob ow c1)
    (minor23_eq_one_cls _ _ ob' ow' c2) (minor23_eq_one_cls _ _ ob ow' c3)
    (minor23_eq_one_cls _ _ ob' ow c4)]
  exact hμ

/-- The end of F3: with `b1 /= C 3` and `b + B 3` of nonzero P-part, the triple-sum law over
`C 0, C 1, C 2` chooses `w0`. -/
theorem esGood_F3_finish (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (β : Equiv.Perm (Fin 4))
    (hb0 : β 0 = 0) (b1 b : Fin 4 → ZMod 2) (e1 : B (β 1) = b1) (e2 : B (β 2) = b)
    (e3 : B (β 3) = B 3) (ob1 : ¬ (b1 2 = 0 ∧ b1 3 = 0)) (ob : ¬ (b 2 = 0 ∧ b 3 = 0))
    (cb1 : cls b1 = cls (C 3)) (cb : cls b = cls (C 3)) (hb1 : b1 ≠ C 3) (np : ¬ PZ (b + B 3))
    (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) = cls (C 2)) (hy3 : cls (C 0) ≠ cls (C 3))
    (hyc : cls (C 0) ≠ cls (B 3)) : ESGood B C := by
  have hCi := h.2.1.injective
  have hoC := h.2.2.2.2.2.1
  have o3 : ¬ (B 3 2 = 0 ∧ B 3 3 = 0) := h.2.2.2.2.1 2
  have g0 : Function.Bijective (![0, 3, 1, 2] : Fin 4 → Fin 4) := by decide
  have g1 : Function.Bijective (![1, 3, 0, 2] : Fin 4 → Fin 4) := by decide
  have g2 : Function.Bijective (![2, 3, 0, 1] : Fin 4 → Fin 4) := by decide
  have bw : cls b ≠ cls (C 0) := fun e => hy3 (e.symm.trans cb)
  have cw : cls (B 3) ≠ cls (C 0) := fun e => hyc e.symm
  have w1 : cls (C 3) = cls b1 := cb1.symm
  rcases triple_sum (b + B 3) (C 3) (C 0) (C 1) (C 2) np h01 h02 (hCi.ne (by decide))
      (hCi.ne (by decide)) (hCi.ne (by decide)) with ⟨-, hμ⟩ | ⟨-, hμ⟩ | ⟨-, hμ⟩
  · exact esGood_lever_sum B C β (perm4 _ g0) hb0 b1 b (B 3) (C 0) (C 3) (C 1) (C 2) e1 e2 e3
      rfl rfl rfl rfl ob1 ob o3 (hoC 0) (hoC 1) (hoC 2) w1 hb1 (by rw [cb1]; exact hy3)
      (by rw [← h01]; exact bw) (by rw [← h02]; exact cw) (by rw [← h02]; exact bw)
      (by rw [← h01]; exact cw) hμ
  · exact esGood_lever_sum B C β (perm4 _ g1) hb0 b1 b (B 3) (C 1) (C 3) (C 0) (C 2) e1 e2 e3
      rfl rfl rfl rfl ob1 ob o3 (hoC 1) (hoC 0) (hoC 2) w1 hb1
      (by rw [cb1, ← h01]; exact hy3) bw (by rw [← h02]; exact cw)
      (by rw [← h02]; exact bw) cw hμ
  · exact esGood_lever_sum B C β (perm4 _ g2) hb0 b1 b (B 3) (C 2) (C 3) (C 0) (C 1) e1 e2 e3
      rfl rfl rfl rfl ob1 ob o3 (hoC 2) (hoC 0) (hoC 1) w1 hb1
      (by rw [cb1, ← h02]; exact hy3) bw (by rw [← h01]; exact cw)
      (by rw [← h01]; exact bw) cw hμ

/-- **Family F3** (T-noC): row 1 of classes `(x, x, c)`, row 2 of classes
`(x + c, x + c, x + c, x)`, proved from the class relations only. -/
theorem esGood_F3 (x c : ZMod 2 × ZMod 2) (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (hP : Pat x x c (fun i : Fin 3 => B i.succ)) (hQ : Pat4 (x + c) (x + c) (x + c) x C) :
    ESGood B C := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
  have cB1 : cls (B 1) = x := Prod.ext p1 p2
  have cB2 : cls (B 2) = x := Prod.ext p3 p4
  have cB3 : cls (B 3) = c := Prod.ext p5 p6
  have cC0 : cls (C 0) = x + c := Prod.ext q1 q2
  have cC1 : cls (C 1) = x + c := Prod.ext q3 q4
  have cC2 : cls (C 2) = x + c := Prod.ext q5 q6
  have cC3 : cls (C 3) = x := Prod.ext q7 q8
  have hBi := h.1.injective
  have hoB := h.2.2.2.2.1
  have o1 : ¬ (B 1 2 = 0 ∧ B 1 3 = 0) := hoB 0
  have o2 : ¬ (B 2 2 = 0 ∧ B 2 3 = 0) := hoB 1
  have o3 : ¬ (B 3 2 = 0 ∧ B 3 3 = 0) := hoB 2
  have x0 : x ≠ 0 := fun e => o1 ⟨congrArg Prod.fst (cB1.trans e), congrArg Prod.snd (cB1.trans e)⟩
  have c0 : c ≠ 0 := fun e => o3 ⟨congrArg Prod.fst (cB3.trans e), congrArg Prod.snd (cB3.trans e)⟩
  have h01 : cls (C 0) = cls (C 1) := cC0.trans cC1.symm
  have h02 : cls (C 0) = cls (C 2) := cC0.trans cC2.symm
  have hy3 : cls (C 0) ≠ cls (C 3) := by
    rw [cC0, cC3]
    intro e
    apply c0
    have e' : x + c = x + 0 := by rw [add_zero]; exact e
    exact add_left_cancel e'
  have hyc : cls (C 0) ≠ cls (B 3) := by
    rw [cC0, cB3]
    intro e
    apply x0
    have e' : x + c = 0 + c := by rw [zero_add]; exact e
    exact add_right_cancel e'
  have hs : ∀ i : Fin 4, cls (B i) = x → cls (C 0) + cls (B i) = cls (B 3) := by
    intro i hi
    rw [cC0, hi, cB3, add_comm x c, add_assoc, cls_add_self, add_zero]
  have hz : ∀ i : Fin 4, cls (B i) = x → cls (B i) + cls (B 3) = cls (C 0) := by
    intro i hi
    rw [cC0, hi, cB3]
  have hd : cls (B 3) ≠ cls (C 0) := fun e => hyc e.symm
  have c31 : cls (B 1) = cls (C 3) := cB1.trans cC3.symm
  have c32 : cls (B 2) = cls (C 3) := cB2.trans cC3.symm
  have hb : Function.Bijective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
  by_cases e1 : B 1 = C 3
  · have np := es_common_npz B C h 1 (by decide) e1 h01 h02 (hs 1 cB1) (hz 1 cB1) hd
    have n2 : B 2 ≠ C 3 := fun e => hBi.ne (by decide : (1 : Fin 4) ≠ 2) (e1.trans e.symm)
    exact esGood_F3_finish B C h (perm4 _ hb) rfl (B 2) (B 1) rfl rfl rfl o2 o1 c32 c31 n2 np
      h01 h02 hy3 hyc
  · by_cases e2 : B 2 = C 3
    · have np := es_common_npz B C h 2 (by decide) e2 h01 h02 (hs 2 cB2) (hz 2 cB2) hd
      exact esGood_F3_finish B C h (Equiv.refl _) rfl (B 1) (B 2) rfl rfl rfl o1 o2 c31 c32 e1 np
        h01 h02 hy3 hyc
    · by_cases hp1 : PZ (B 1 + B 3)
      · have np : ¬ PZ (B 2 + B 3) := by
          intro hp2
          refine pparts_ne (B 1) (B 2) (cB1.trans cB2.symm) (hBi.ne (by decide)) ⟨?_, ?_⟩
          · exact (zmod_two_eq_of_add _ _ hp1.1).trans (zmod_two_eq_of_add _ _ hp2.1).symm
          · exact (zmod_two_eq_of_add _ _ hp1.2).trans (zmod_two_eq_of_add _ _ hp2.2).symm
        exact esGood_F3_finish B C h (Equiv.refl _) rfl (B 1) (B 2) rfl rfl rfl o1 o2 c31 c32 e1
          np h01 h02 hy3 hyc
      · exact esGood_F3_finish B C h (perm4 _ hb) rfl (B 2) (B 1) rfl rfl rfl o2 o1 c32 c31 e2
          hp1 h01 h02 hy3 hyc

end RotaBinary
