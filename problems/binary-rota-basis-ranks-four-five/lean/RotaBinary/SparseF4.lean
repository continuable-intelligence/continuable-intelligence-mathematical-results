import RotaBinary.SparseF3

/-!
# The sparse-edge case: the family F4

Family F4 (T-noC): row 1 of classes `(x, x, c)`, row 2 of classes `(x, x, y, y)` with
`y = x + c`. The half pair is `b1` of class `x` in row 1 and `w1` of class `x` in row 2, `w0` of
class `y`; the remaining pairs `b, B 3` and `w, w'` (`w` of class `x`, `w'` of class `y`) give the
mixed pairing `om (w + w') b + om w (B 3)` (`mixedPairing_cross`).

* `om_add_left`, `om_swap_sum`: bilinearity of `om` in characteristic 2.
* `es_pz_BC`: a vector of row 1 and a vector of row 2 do not both have P-part zero.
* `es_pz_common`: if `B p` has P-part zero and `B q = C l` is a common vector, then `B q + B 3` has
  nonzero P-part (one of the two is a coordinate vector on an edge of row 1 holding `C l`).
* `esGood_lever_mix`: the lever with the mixed remaining pair.
* `esGood_F4_A` (an x-vector of row 1 with P-part zero is `b`; then the pairing is `om w (B 3)`),
  `esGood_F4_B` (`b` pairs nonzero with `C 2 + C 3`; the two choices of `w0` differ by
  `om (C 2 + C 3) b`), **`esGood_F4`**: the law of family F4 from the class relations only.

## decide sites

Inequalities of fixed indices of Fin 3 and Fin 4, and the bijectivity of six fixed tables of Fin 4
(the orderings); no decide on the classes `x, c`.
-/

set_option autoImplicit false

namespace RotaBinary

/-- `om` is additive in its first argument. -/
theorem om_add_left (u v t : Fin 4 → ZMod 2) : om (u + v) t = om u t + om v t := by
  unfold om
  simp only [Pi.add_apply]
  ring

/-- Two choices of the partner of `w` differ by the pairing of their sum (characteristic 2). -/
theorem om_swap_sum (w u v t : Fin 4 → ZMod 2) :
    om (w + u) t + om (w + v) t = om (u + v) t := by
  rw [om_add_left, om_add_left, om_add_left]
  linear_combination CharTwo.add_self_eq_zero (om w t)

/-- **A vector of row 1 and a vector of row 2 do not both have P-part zero.** -/
theorem es_pz_BC (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (j l : Fin 4) (hj : PZ (B j))
    (hl : PZ (C l)) : False := by
  obtain ⟨-, -, -, -, -, -, hE⟩ := h
  refine hE 0 2 3 (by decide) 1 j 2 l (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
  · exact pz_mem_span23 _ hj
  · exact pz_mem_span23 _ hl

/-- **A common vector beside a P-part zero.** If `B p` has P-part zero and `B q = C l` (`p /= q`,
`q /= 3`, `B p` and `B q` of one class, `B 3` of another), then `B q + B 3` has nonzero P-part. -/
theorem es_pz_common (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (p q l : Fin 4) (hpq : p ≠ q)
    (hq3 : q ≠ 3) (hzp : PZ (B p)) (hv : B q = C l) (hs : PZ (B q + B 3))
    (op : ¬ (B p 2 = 0 ∧ B p 3 = 0)) (o3 : ¬ (B 3 2 = 0 ∧ B 3 3 = 0))
    (cpq : cls (B p) = cls (B q)) (cq3 : cls (B q) ≠ cls (B 3)) : False := by
  have hE := h.2.2.2.2.2.2
  have os : ¬ ((B q + B 3) 2 = 0 ∧ (B q + B 3) 3 = 0) := fun e =>
    cq3 (Prod.ext (zmod_two_eq_of_add _ _ e.1) (zmod_two_eq_of_add _ _ e.2))
  have hne : cls (B p) ≠ cls (B q + B 3) := by
    intro e
    apply o3
    have e2 : B q 2 + B 3 2 = B q 2 + 0 := by
      rw [add_zero]
      exact (congrArg Prod.fst e).symm.trans (congrArg Prod.fst cpq)
    have e3 : B q 3 + B 3 3 = B q 3 + 0 := by
      rw [add_zero]
      exact (congrArg Prod.snd e).symm.trans (congrArg Prod.snd cpq)
    exact ⟨add_left_cancel e2, add_left_cancel e3⟩
  rcases pz_coord _ _ hzp hs op os hne with e | e | e | e
  · refine hE 1 p q hpq 0 2 2 l (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
    · change coordRow 2 ∈ Submodule.span (ZMod 2) {B p, B q}
      rw [← e]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · change C l ∈ Submodule.span (ZMod 2) {B p, B q}
      rw [← hv]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · refine hE 1 p q hpq 0 3 2 l (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
    · change coordRow 3 ∈ Submodule.span (ZMod 2) {B p, B q}
      rw [← e]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · change C l ∈ Submodule.span (ZMod 2) {B p, B q}
      rw [← hv]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · refine hE 1 q 3 hq3 0 2 2 l (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
    · change coordRow 2 ∈ Submodule.span (ZMod 2) {B q, B 3}
      rw [← e]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · change C l ∈ Submodule.span (ZMod 2) {B q, B 3}
      rw [← hv]
      exact Submodule.subset_span (Set.mem_insert _ _)
  · refine hE 1 q 3 hq3 0 3 2 l (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
    · change coordRow 3 ∈ Submodule.span (ZMod 2) {B q, B 3}
      rw [← e]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · change C l ∈ Submodule.span (ZMod 2) {B q, B 3}
      rw [← hv]
      exact Submodule.subset_span (Set.mem_insert _ _)

/-- **The lever with the mixed remaining pair.** `w` of the class of `b`, `w'` and `b'` of other
classes than `b`, `b'` of another class than `w'`:
`mixedPairing b b' w w' = om (w + w') b + om w b'`. -/
theorem esGood_lever_mix (B C : Fin 4 → Fin 4 → ZMod 2) (β γ : Equiv.Perm (Fin 4)) (hb0 : β 0 = 0)
    (b1 b b' w0 w1 w w' : Fin 4 → ZMod 2)
    (e1 : B (β 1) = b1) (e2 : B (β 2) = b) (e3 : B (β 3) = b')
    (f0 : C (γ 0) = w0) (f1 : C (γ 1) = w1) (f2 : C (γ 2) = w) (f3 : C (γ 3) = w')
    (ob1 : ¬ (b1 2 = 0 ∧ b1 3 = 0)) (ob : ¬ (b 2 = 0 ∧ b 3 = 0)) (ob' : ¬ (b' 2 = 0 ∧ b' 3 = 0))
    (ow0 : ¬ (w0 2 = 0 ∧ w0 3 = 0)) (ow : ¬ (w 2 = 0 ∧ w 3 = 0)) (ow' : ¬ (w' 2 = 0 ∧ w' 3 = 0))
    (h1 : cls w1 = cls b1) (h2 : b1 ≠ w1) (h3 : cls w0 ≠ cls b1)
    (hw : cls w = cls b) (c1 : cls b ≠ cls w') (c2 : cls b' ≠ cls w') (c3 : cls b' ≠ cls w)
    (hμ : om (w + w') b + om w b' ≠ 0) : ESGood B C := by
  subst e1 e2 e3 f0 f1 f2 f3
  refine esGood_of_mu B C β γ hb0 h1 h2 (omega_ne_of_cls _ _ ow0 ob1 h3) ?_
  rw [mixedPairing_cross, minor23_eq_one_cls _ _ ob' ow' c2, minor23_eq_zero _ _ hw.symm,
    minor23_eq_one_cls _ _ ob' ow c3, minor23_eq_one_cls _ _ ob ow' c1]
  have s : minor2 0 1 (B (β 2)) (C (γ 2)) * 1 + minor2 0 1 (B (β 3)) (C (γ 3)) * 0 +
      minor2 0 1 (B (β 2)) (C (γ 3)) * 1 + minor2 0 1 (B (β 3)) (C (γ 2)) * 1 =
      om (C (γ 2) + C (γ 3)) (B (β 2)) + om (C (γ 2)) (B (β 3)) := by
    unfold minor2 om
    simp only [Pi.add_apply]
    ring
  rw [s]
  exact hμ

/-- F4, case A: `B p` (class `x`) has P-part zero and is `b`; `b1 = B q`; the pairing is
`om w (B 3)`. -/
theorem esGood_F4_A (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (β : Equiv.Perm (Fin 4))
    (hb0 : β 0 = 0) (q p : Fin 4) (e1 : β 1 = q) (e2 : β 2 = p) (e3 : β 3 = 3) (hpq : p ≠ q)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hzp : PZ (B p)) (op : ¬ (B p 2 = 0 ∧ B p 3 = 0))
    (oq : ¬ (B q 2 = 0 ∧ B q 3 = 0)) (cpq : cls (B p) = cls (B q)) (cq0 : cls (B q) = cls (C 0))
    (h01 : cls (C 0) = cls (C 1)) (h23 : cls (C 2) = cls (C 3)) (hyx : cls (C 2) ≠ cls (C 0))
    (hc0 : cls (B 3) ≠ cls (C 0)) (hc2 : cls (B 3) ≠ cls (C 2)) : ESGood B C := by
  have hCi := h.2.1.injective
  have hoC := h.2.2.2.2.2.1
  have o3 : ¬ (B 3 2 = 0 ∧ B 3 3 = 0) := h.2.2.2.2.1 2
  have g10 : Function.Bijective (![2, 1, 0, 3] : Fin 4 → Fin 4) := by decide
  have g01 : Function.Bijective (![2, 0, 1, 3] : Fin 4 → Fin 4) := by decide
  have cq3 : cls (B q) ≠ cls (B 3) := fun e => hc0 (e.symm.trans cq0)
  have cp0 : cls (B p) = cls (C 0) := cpq.trans cq0
  -- the pairing of a vector w of row 2 with B 3 vanishes only at a forbidden configuration
  have key : ∀ l : Fin 4, (B q = C l → om (C l) (B 3) ≠ 0) := by
    intro l hl e
    rcases om_eq_zero_cases _ _ e with z | z | ⟨a0, a1⟩
    · exact es_pz_BC B C h p l hzp z
    · exact es_pz_B B C h p 3 hp3 hzp z
    · refine es_pz_common B C h p q l hpq hq3 hzp hl ⟨?_, ?_⟩ op o3 cpq cq3
      · change B q 0 + B 3 0 = 0
        rw [hl, a0]
        exact CharTwo.add_self_eq_zero _
      · change B q 1 + B 3 1 = 0
        rw [hl, a1]
        exact CharTwo.add_self_eq_zero _
  have red : ∀ w w' : Fin 4 → ZMod 2, om (w + w') (B p) + om w (B 3) = om w (B 3) := by
    intro w w'
    rw [om_pz_right hzp, zero_add]
  have c0x : cls (C 0) ≠ cls (C 3) := fun e => hyx (h23.trans e.symm)
  -- the common arguments of the lever
  have L10 := fun (hne : B q ≠ C 1) (hμ : om (C 0) (B 3) ≠ 0) =>
    esGood_lever_mix B C β (perm4 _ g10) hb0 (B q) (B p) (B 3) (C 2) (C 1) (C 0) (C 3)
      (by rw [e1]) (by rw [e2]) (by rw [e3]) rfl rfl rfl rfl oq op o3 (hoC 2) (hoC 0) (hoC 3)
      (h01.symm.trans cq0.symm) hne (by rw [cq0]; exact hyx) cp0.symm
      (by rw [cp0]; exact c0x) (by rw [← h23]; exact hc2) hc0 (by rw [red]; exact hμ)
  have L01 := fun (hne : B q ≠ C 0) (hμ : om (C 1) (B 3) ≠ 0) =>
    esGood_lever_mix B C β (perm4 _ g01) hb0 (B q) (B p) (B 3) (C 2) (C 0) (C 1) (C 3)
      (by rw [e1]) (by rw [e2]) (by rw [e3]) rfl rfl rfl rfl oq op o3 (hoC 2) (hoC 1) (hoC 3)
      cq0.symm hne (by rw [cq0]; exact hyx) (h01.symm.trans cp0.symm)
      (by rw [cp0]; exact c0x) (by rw [← h23]; exact hc2) (by rw [← h01]; exact hc0)
      (by rw [red]; exact hμ)
  by_cases hq0 : B q = C 0
  · exact L10 (fun e => hCi.ne (by decide : (0 : Fin 4) ≠ 1) (hq0.symm.trans e)) (key 0 hq0)
  · by_cases hq1 : B q = C 1
    · exact L01 hq0 (key 1 hq1)
    · by_cases z0 : om (C 0) (B 3) = 0
      · refine L01 hq0 fun z1 => ?_
        rcases om_eq_zero_cases _ _ z0 with z | z | ⟨a0, a1⟩
        · exact es_pz_BC B C h p 0 hzp z
        · exact es_pz_B B C h p 3 hp3 hzp z
        rcases om_eq_zero_cases _ _ z1 with z | z | ⟨b0, b1⟩
        · exact es_pz_BC B C h p 1 hzp z
        · exact es_pz_B B C h p 3 hp3 hzp z
        exact pparts_ne _ _ h01 (hCi.ne (by decide)) ⟨a0.trans b0.symm, a1.trans b1.symm⟩
      · exact L10 hq1 z0

/-- F4, case B: `b = B i2` pairs nonzero with `C 2 + C 3`; `b1 = B i1`; the two choices of `w0` in
`{C 2, C 3}` differ by `om (C 2 + C 3) b`. -/
theorem esGood_F4_B (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (β : Equiv.Perm (Fin 4))
    (hb0 : β 0 = 0) (i1 i2 : Fin 4) (e1 : β 1 = i1) (e2 : β 2 = i2) (e3 : β 3 = 3)
    (o1 : ¬ (B i1 2 = 0 ∧ B i1 3 = 0)) (o2 : ¬ (B i2 2 = 0 ∧ B i2 3 = 0))
    (c1 : cls (B i1) = cls (C 0)) (c2 : cls (B i2) = cls (C 0))
    (hom : om (C 2 + C 3) (B i2) ≠ 0)
    (h01 : cls (C 0) = cls (C 1)) (h23 : cls (C 2) = cls (C 3)) (hyx : cls (C 2) ≠ cls (C 0))
    (hc0 : cls (B 3) ≠ cls (C 0)) (hc2 : cls (B 3) ≠ cls (C 2)) : ESGood B C := by
  have hCi := h.2.1.injective
  have hoC := h.2.2.2.2.2.1
  have o3 : ¬ (B 3 2 = 0 ∧ B 3 3 = 0) := h.2.2.2.2.1 2
  have ga : Function.Bijective (![2, 1, 0, 3] : Fin 4 → Fin 4) := by decide
  have gb : Function.Bijective (![3, 1, 0, 2] : Fin 4 → Fin 4) := by decide
  have gc : Function.Bijective (![2, 0, 1, 3] : Fin 4 → Fin 4) := by decide
  have gd : Function.Bijective (![3, 0, 1, 2] : Fin 4 → Fin 4) := by decide
  have c0x : cls (C 0) ≠ cls (C 3) := fun e => hyx (h23.trans e.symm)
  have c02 : cls (C 0) ≠ cls (C 2) := fun e => hyx e.symm
  have h3' : cls (C 3) ≠ cls (B i1) := by rw [c1]; exact fun e => c0x e.symm
  have h2' : cls (C 2) ≠ cls (B i1) := by rw [c1]; exact hyx
  have pair : ∀ w : Fin 4 → ZMod 2, om (w + C 3) (B i2) + om w (B 3) = 0 →
      om (w + C 2) (B i2) + om w (B 3) ≠ 0 := by
    intro w e3' e2'
    apply hom
    rw [← om_swap_sum w (C 2) (C 3)]
    linear_combination e2' + e3' - CharTwo.add_self_eq_zero (om w (B 3))
  by_cases hw : C 0 = B i1
  · have hne : B i1 ≠ C 1 := fun e => hCi.ne (by decide : (0 : Fin 4) ≠ 1) (hw.trans e)
    by_cases z : om (C 0 + C 3) (B i2) + om (C 0) (B 3) = 0
    · exact esGood_lever_mix B C β (perm4 _ gb) hb0 (B i1) (B i2) (B 3) (C 3) (C 1) (C 0) (C 2)
        (by rw [e1]) (by rw [e2]) (by rw [e3]) rfl rfl rfl rfl o1 o2 o3 (hoC 3) (hoC 0) (hoC 2)
        (h01.symm.trans c1.symm) hne h3' c2.symm (by rw [c2]; exact c02) hc2
        hc0 (pair _ z)
    · exact esGood_lever_mix B C β (perm4 _ ga) hb0 (B i1) (B i2) (B 3) (C 2) (C 1) (C 0) (C 3)
        (by rw [e1]) (by rw [e2]) (by rw [e3]) rfl rfl rfl rfl o1 o2 o3 (hoC 2) (hoC 0) (hoC 3)
        (h01.symm.trans c1.symm) hne h2' c2.symm (by rw [c2]; exact c0x)
        (by rw [← h23]; exact hc2) hc0 z
  · have hne : B i1 ≠ C 0 := fun e => hw e.symm
    by_cases z : om (C 1 + C 3) (B i2) + om (C 1) (B 3) = 0
    · exact esGood_lever_mix B C β (perm4 _ gd) hb0 (B i1) (B i2) (B 3) (C 3) (C 0) (C 1) (C 2)
        (by rw [e1]) (by rw [e2]) (by rw [e3]) rfl rfl rfl rfl o1 o2 o3 (hoC 3) (hoC 1) (hoC 2)
        c1.symm hne h3' (h01.symm.trans c2.symm) (by rw [c2]; exact c02)
        hc2 (by rw [← h01]; exact hc0) (pair _ z)
    · exact esGood_lever_mix B C β (perm4 _ gc) hb0 (B i1) (B i2) (B 3) (C 2) (C 0) (C 1) (C 3)
        (by rw [e1]) (by rw [e2]) (by rw [e3]) rfl rfl rfl rfl o1 o2 o3 (hoC 2) (hoC 1) (hoC 3)
        c1.symm hne h2' (h01.symm.trans c2.symm) (by rw [c2]; exact c0x)
        (by rw [← h23]; exact hc2) (by rw [← h01]; exact hc0) z

/-- **Family F4** (T-noC): row 1 of classes `(x, x, c)`, row 2 of classes `(x, x, x + c, x + c)`,
proved from the class relations only. -/
theorem esGood_F4 (x c : ZMod 2 × ZMod 2) (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (hP : Pat x x c (fun i : Fin 3 => B i.succ)) (hQ : Pat4 x x (x + c) (x + c) C) :
    ESGood B C := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
  have cB1 : cls (B 1) = x := Prod.ext p1 p2
  have cB2 : cls (B 2) = x := Prod.ext p3 p4
  have cB3 : cls (B 3) = c := Prod.ext p5 p6
  have cC0 : cls (C 0) = x := Prod.ext q1 q2
  have cC1 : cls (C 1) = x := Prod.ext q3 q4
  have cC2 : cls (C 2) = x + c := Prod.ext q5 q6
  have cC3 : cls (C 3) = x + c := Prod.ext q7 q8
  have hBi := h.1.injective
  have hCi := h.2.1.injective
  have hoB := h.2.2.2.2.1
  have hoC := h.2.2.2.2.2.1
  have o1 : ¬ (B 1 2 = 0 ∧ B 1 3 = 0) := hoB 0
  have o2 : ¬ (B 2 2 = 0 ∧ B 2 3 = 0) := hoB 1
  have o3 : ¬ (B 3 2 = 0 ∧ B 3 3 = 0) := hoB 2
  have x0 : x ≠ 0 := fun e => o1 ⟨congrArg Prod.fst (cB1.trans e), congrArg Prod.snd (cB1.trans e)⟩
  have c0 : c ≠ 0 := fun e => o3 ⟨congrArg Prod.fst (cB3.trans e), congrArg Prod.snd (cB3.trans e)⟩
  have h01 : cls (C 0) = cls (C 1) := cC0.trans cC1.symm
  have h23 : cls (C 2) = cls (C 3) := cC2.trans cC3.symm
  have hyx : cls (C 2) ≠ cls (C 0) := by
    rw [cC2, cC0]
    intro e
    apply c0
    have e' : x + c = x + 0 := by rw [add_zero]; exact e
    exact add_left_cancel e'
  have hc2 : cls (B 3) ≠ cls (C 2) := by
    rw [cB3, cC2]
    intro e
    apply x0
    have e' : 0 + c = x + c := by rw [zero_add]; exact e
    exact (add_right_cancel e').symm
  have hc0 : cls (B 3) ≠ cls (C 0) := by
    rw [cB3, cC0]
    intro e
    have o2' := hoC 2
    apply o2'
    have z : cls (C 2) = 0 := by rw [cC2, ← e, cls_add_self]
    exact ⟨congrArg Prod.fst z, congrArg Prod.snd z⟩
  have c10 : cls (B 1) = cls (C 0) := cB1.trans cC0.symm
  have c20 : cls (B 2) = cls (C 0) := cB2.trans cC0.symm
  have hb : Function.Bijective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
  by_cases hz1 : PZ (B 1)
  · exact esGood_F4_A B C h (perm4 _ hb) rfl 2 1 rfl rfl rfl (by decide) (by decide) (by decide)
      hz1 o1 o2 (cB1.trans cB2.symm) c20 h01 h23 hyx hc0 hc2
  · by_cases hz2 : PZ (B 2)
    · exact esGood_F4_A B C h (Equiv.refl _) rfl 1 2 rfl rfl rfl (by decide) (by decide)
        (by decide) hz2 o2 o1 (cB2.trans cB1.symm) c10 h01 h23 hyx hc0 hc2
    · have n23 : ¬ PZ (C 2 + C 3) :=
        not_PZ_add _ _ (congrArg Prod.fst h23) (congrArg Prod.snd h23) (hCi.ne (by decide))
      by_cases z2 : om (C 2 + C 3) (B 2) = 0
      · refine esGood_F4_B B C h (perm4 _ hb) rfl 2 1 rfl rfl rfl o2 o1 c20 c10 (fun z1 => ?_)
          h01 h23 hyx hc0 hc2
        rcases om_eq_zero_cases _ _ z1 with z | z | ⟨a0, a1⟩
        · exact n23 z
        · exact hz1 z
        rcases om_eq_zero_cases _ _ z2 with z | z | ⟨b0, b1⟩
        · exact n23 z
        · exact hz2 z
        exact pparts_ne _ _ (cB1.trans cB2.symm) (hBi.ne (by decide))
          ⟨a0.symm.trans b0, a1.symm.trans b1⟩
      · exact esGood_F4_B B C h (Equiv.refl _) rfl 1 2 rfl rfl rfl o1 o2 c10 c20 z2 h01 h23 hyx
          hc0 hc2

end RotaBinary
