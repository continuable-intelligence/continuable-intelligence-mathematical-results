import RotaBinary.SparseForced

/-!
# The sparse-edge case: the triple-sum law and the families F1, F2

Coordinates as in SparsePatterns: row 0 is the coordinate basis, `P = span (e 0, e 1)`,
the class of a vector is `cls v = (v 2, v 3)`, its P-part is `(v 0, v 1)`, and `om` pairs P-parts.

* `minor23_eq_zero`, `minor23_eq_one_cls`, `omega_ne_of_cls`: class minors from class relations.
* `pz_mem_span23`, `es_pz_B`: a vector with P-part zero lies on the edge `span (e 2, e 3)` of
  row 0, so at most one of `B 1, B 2, B 3` has P-part zero (sparse edges).
* `om_sum_pair`: two pairwise sums of a class triple are never both paired to zero with a vector
  of nonzero P-part (distinct vectors of one class have distinct P-parts).
* **`triple_sum`** (the triple-sum law): three pairwise distinct vectors `u0, u1, u2` of one class,
  a vector `t` with nonzero P-part and any vector `z`: some `uk` differs from `z` and the sum of
  the other two pairs nonzero with `t`.
* `esGood_lever_xx`: the half choice with a remaining pair `w, w'` of the class of `b` and `b'` of
  another class gives `ESGood` once `om (w + w') b /= 0` (mixedPairing_cross).
* **`esGood_xxxz`**: the law of the families with row 1 of classes `(x, x, c)` and row 2 of
  classes `(x, x, x, z)`, `z /= x`, proved from the class relations only; **`esGood_F1`**
  (`z = c`, family T-xxxc) and **`esGood_F2`** (`z = x + c`, family T-noC with row 2
  `(x, x, x, y)`) are its instances.

## decide sites

Inequalities of fixed indices of Fin 3 and Fin 4, and the bijectivity of five fixed tables of
Fin 4 (the orderings of `esGood_xxxz`); no decide on the classes `x, c, z`.
-/

set_option autoImplicit false

namespace RotaBinary

/-- Two vectors of one class have class minor `0`. -/
theorem minor23_eq_zero (u v : Fin 4 → ZMod 2) (h : cls u = cls v) : minor2 2 3 u v = 0 := by
  have h2 : u 2 = v 2 := congrArg Prod.fst h
  have h3 : u 3 = v 3 := congrArg Prod.snd h
  unfold minor2
  rw [h2, h3]
  ring

/-- Two off-plane vectors of distinct classes have class minor `1` (class form). -/
theorem minor23_eq_one_cls (u v : Fin 4 → ZMod 2) (hu : ¬ (u 2 = 0 ∧ u 3 = 0))
    (hv : ¬ (v 2 = 0 ∧ v 3 = 0)) (h : cls u ≠ cls v) : minor2 2 3 u v = 1 :=
  minor23_eq_one u v hu hv (fun e => h (Prod.ext e.1 e.2))

/-- The form `omega` of two off-plane vectors of distinct classes is nonzero. -/
theorem omega_ne_of_cls (w b : Fin 4 → ZMod 2) (hw : ¬ (w 2 = 0 ∧ w 3 = 0))
    (hb : ¬ (b 2 = 0 ∧ b 3 = 0)) (h : cls w ≠ cls b) : w 3 * b 2 + w 2 * b 3 ≠ 0 := by
  have e := minor23_eq_one_cls b w hb hw (Ne.symm h)
  have s : w 3 * b 2 + w 2 * b 3 = minor2 2 3 b w := by
    unfold minor2
    rw [CharTwo.sub_eq_add]
    ring
  rw [s, e]
  exact one_ne_zero

/-- A vector with P-part zero lies on the edge `span (e 2, e 3)` of row 0. -/
theorem pz_mem_span23 (v : Fin 4 → ZMod 2) (hv : PZ v) :
    v ∈ Submodule.span (ZMod 2) {coordRow 2, coordRow 3} := by
  rw [mem_span_pair_zmod_two]
  refine ⟨v 2, v 3, ?_⟩
  funext r
  fin_cases r <;> simp [coordRow, hv.1, hv.2]

/-- **At most one P-part zero in row 1** (the edge `span (e 2, e 3)` of row 0 is sparse). -/
theorem es_pz_B (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (j j' : Fin 4) (hjj : j ≠ j')
    (hj : PZ (B j)) (hj' : PZ (B j')) : False := by
  obtain ⟨-, -, -, -, -, -, hE⟩ := h
  refine hE 0 2 3 (by decide) 1 j 1 j' (by decide) (by decide) (Or.inr hjj) ⟨?_, ?_⟩
  · exact pz_mem_span23 _ hj
  · exact pz_mem_span23 _ hj'

/-- **Two sums of a class triple are not both paired to zero.** With `u, v, v'` pairwise distinct of
one class and `t` of nonzero P-part, `om (u + v) t` and `om (u + v') t` do not both vanish. -/
theorem om_sum_pair (t u v v' : Fin 4 → ZMod 2) (ht : ¬ PZ t) (hv : cls u = cls v)
    (hv' : cls u = cls v') (huv : u ≠ v) (huv' : u ≠ v') (hvv' : v ≠ v')
    (e : om (u + v) t = 0) (e' : om (u + v') t = 0) : False := by
  have a2 : u 2 = v 2 := congrArg Prod.fst hv
  have a3 : u 3 = v 3 := congrArg Prod.snd hv
  have b2 : u 2 = v' 2 := congrArg Prod.fst hv'
  have b3 : u 3 = v' 3 := congrArg Prod.snd hv'
  rcases om_eq_zero_cases _ _ e with z | z | ⟨p0, p1⟩
  · exact not_PZ_add u v a2 a3 huv z
  · exact ht z
  rcases om_eq_zero_cases _ _ e' with z | z | ⟨q0, q1⟩
  · exact not_PZ_add u v' b2 b3 huv' z
  · exact ht z
  have k0 : v 0 = v' 0 := add_left_cancel (p0.trans q0.symm)
  have k1 : v 1 = v' 1 := add_left_cancel (p1.trans q1.symm)
  exact hvv' (eq_of_coords _ _ k0 k1 (a2.symm.trans b2) (a3.symm.trans b3))

/-- **The triple-sum law.** Three pairwise distinct vectors `u0, u1, u2` of one class, a vector `t`
with nonzero P-part and any vector `z`: some `uk` differs from `z` and the sum of the other two
pairs nonzero with `t` (the three pairwise P-sums are the three nonzero points of the plane, and no
two of them vanish against `t` together). -/
theorem triple_sum (t z u0 u1 u2 : Fin 4 → ZMod 2) (ht : ¬ PZ t) (h01 : cls u0 = cls u1)
    (h02 : cls u0 = cls u2) (n01 : u0 ≠ u1) (n02 : u0 ≠ u2) (n12 : u1 ≠ u2) :
    (u0 ≠ z ∧ om (u1 + u2) t ≠ 0) ∨ (u1 ≠ z ∧ om (u0 + u2) t ≠ 0) ∨
      (u2 ≠ z ∧ om (u0 + u1) t ≠ 0) := by
  have h12 : cls u1 = cls u2 := h01.symm.trans h02
  have c21 : om (u2 + u1) t = om (u1 + u2) t := by rw [add_comm]
  have c20 : om (u2 + u0) t = om (u0 + u2) t := by rw [add_comm]
  have c10 : om (u1 + u0) t = om (u0 + u1) t := by rw [add_comm]
  by_cases e0 : om (u1 + u2) t = 0
  · have n02' : om (u0 + u2) t ≠ 0 := fun e =>
      om_sum_pair t u2 u1 u0 ht h12.symm (h02.symm) n12.symm n02.symm n01.symm
        (c21.trans e0) (c20.trans e)
    have n01' : om (u0 + u1) t ≠ 0 := fun e =>
      om_sum_pair t u1 u2 u0 ht h12 h01.symm n12 n01.symm n02.symm e0 (c10.trans e)
    by_cases hz : u1 = z
    · exact Or.inr (Or.inr ⟨fun e => n12 (hz.trans e.symm), n01'⟩)
    · exact Or.inr (Or.inl ⟨hz, n02'⟩)
  · by_cases hz : u0 = z
    · by_cases e2 : om (u0 + u2) t = 0
      · have n01' : om (u0 + u1) t ≠ 0 := fun e =>
          om_sum_pair t u0 u2 u1 ht h02 h01 n02 n01 n12.symm e2 e
        exact Or.inr (Or.inr ⟨fun e => n02 (hz.trans e.symm), n01'⟩)
      · exact Or.inr (Or.inl ⟨fun e => n01 (hz.trans e.symm), e2⟩)
    · exact Or.inl ⟨hz, e0⟩

/-- **The lever with a remaining pair of one class.** The half choice `b1 = B (β 1)`,
`w1 = C (γ 1)`, `w0 = C (γ 0)` with remaining pairs `b, b'` and `w, w'`, where `w, w'` have
the class of `b` and `b'` another class: then `mixedPairing b b' w w' = om (w + w') b`, and
`ESGood` follows when it is nonzero. -/
theorem esGood_lever_xx (B C : Fin 4 → Fin 4 → ZMod 2) (β γ : Equiv.Perm (Fin 4)) (hb0 : β 0 = 0)
    (b1 b b' w0 w1 w w' : Fin 4 → ZMod 2)
    (e1 : B (β 1) = b1) (e2 : B (β 2) = b) (e3 : B (β 3) = b')
    (f0 : C (γ 0) = w0) (f1 : C (γ 1) = w1) (f2 : C (γ 2) = w) (f3 : C (γ 3) = w')
    (ob1 : ¬ (b1 2 = 0 ∧ b1 3 = 0)) (ob' : ¬ (b' 2 = 0 ∧ b' 3 = 0))
    (ow0 : ¬ (w0 2 = 0 ∧ w0 3 = 0)) (ow : ¬ (w 2 = 0 ∧ w 3 = 0)) (ow' : ¬ (w' 2 = 0 ∧ w' 3 = 0))
    (h1 : cls w1 = cls b1) (h2 : b1 ≠ w1) (h3 : cls w0 ≠ cls b1)
    (hw : cls w = cls b) (hw' : cls w' = cls b) (hb' : cls b' ≠ cls b)
    (hμ : om (w + w') b ≠ 0) : ESGood B C := by
  subst e1 e2 e3 f0 f1 f2 f3
  refine esGood_of_mu B C β γ hb0 h1 h2 (omega_ne_of_cls _ _ ow0 ob1 h3) ?_
  have m1 : minor2 2 3 (B (β 3)) (C (γ 3)) = 1 :=
    minor23_eq_one_cls _ _ ob' ow' (by rw [hw']; exact hb')
  have m2 : minor2 2 3 (B (β 2)) (C (γ 2)) = 0 := minor23_eq_zero _ _ hw.symm
  have m3 : minor2 2 3 (B (β 3)) (C (γ 2)) = 1 :=
    minor23_eq_one_cls _ _ ob' ow (by rw [hw]; exact hb')
  have m4 : minor2 2 3 (B (β 2)) (C (γ 3)) = 0 := minor23_eq_zero _ _ hw'.symm
  rw [mixedPairing_cross, m1, m2, m3, m4]
  have s : minor2 0 1 (B (β 2)) (C (γ 2)) * 1 + minor2 0 1 (B (β 3)) (C (γ 3)) * 0 +
      minor2 0 1 (B (β 2)) (C (γ 3)) * 1 + minor2 0 1 (B (β 3)) (C (γ 2)) * 0 =
      om (C (γ 2) + C (γ 3)) (B (β 2)) := by
    unfold minor2 om
    simp only [Pi.add_apply]
    ring
  rw [s]
  exact hμ

/-- **The law of the families `(x, x, c) x (x, x, x, z)`** (`z /= x`), from the class relations
only. The vector of row 1 of class `x` with nonzero P-part is `t` (at most one of `B 1, B 2`
has P-part zero, `es_pz_B`), the other one is `b1`; `w0 = C 3`, and the triple-sum law over
`C 0, C 1, C 2` with `z := b1` gives `w1 /= b1` and `om (w + w') t /= 0`. -/
theorem esGood_xxxz (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (x c z : ZMod 2 × ZMod 2)
    (hxc : x ≠ c) (hxz : x ≠ z) (hP : Pat x x c (fun i : Fin 3 => B i.succ))
    (hQ : Pat4 x x x z C) : ESGood B C := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
  have cB1 : cls (B 1) = x := Prod.ext p1 p2
  have cB2 : cls (B 2) = x := Prod.ext p3 p4
  have cB3 : cls (B 3) = c := Prod.ext p5 p6
  have cC0 : cls (C 0) = x := Prod.ext q1 q2
  have cC1 : cls (C 1) = x := Prod.ext q3 q4
  have cC2 : cls (C 2) = x := Prod.ext q5 q6
  have cC3 : cls (C 3) = z := Prod.ext q7 q8
  have hBi := h.1.injective
  have hCi := h.2.1.injective
  have hoB := h.2.2.2.2.1
  have hoC := h.2.2.2.2.2.1
  have o1 : ¬ (B 1 2 = 0 ∧ B 1 3 = 0) := hoB 0
  have o2 : ¬ (B 2 2 = 0 ∧ B 2 3 = 0) := hoB 1
  have o3 : ¬ (B 3 2 = 0 ∧ B 3 3 = 0) := hoB 2
  have n01 : C 0 ≠ C 1 := hCi.ne (by decide)
  have n02 : C 0 ≠ C 2 := hCi.ne (by decide)
  have n12 : C 1 ≠ C 2 := hCi.ne (by decide)
  have k01 : cls (C 0) = cls (C 1) := cC0.trans cC1.symm
  have k02 : cls (C 0) = cls (C 2) := cC0.trans cC2.symm
  have w3 : cls (C 3) ≠ x := fun e => hxz (e.symm.trans cC3)
  have b3 : cls (B 3) ≠ x := fun e => hxc (e.symm.trans cB3)
  have g0 : Function.Bijective (![3, 0, 1, 2] : Fin 4 → Fin 4) := by decide
  have g1 : Function.Bijective (![3, 1, 0, 2] : Fin 4 → Fin 4) := by decide
  have g2 : Function.Bijective (![3, 2, 0, 1] : Fin 4 → Fin 4) := by decide
  -- one of B 1, B 2 has nonzero P-part: it is t, the other is b1
  by_cases hz2 : PZ (B 2)
  · have t1 : ¬ PZ (B 1) := fun hz1 => es_pz_B B C h 1 2 (by decide) hz1 hz2
    have hb : Function.Bijective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
    rcases triple_sum (B 1) (B 2) (C 0) (C 1) (C 2) t1 k01 k02 n01 n02 n12 with
      ⟨hz, hμ⟩ | ⟨hz, hμ⟩ | ⟨hz, hμ⟩
    · exact esGood_lever_xx B C (perm4 _ hb) (perm4 _ g0) rfl (B 2) (B 1) (B 3) (C 3) (C 0)
        (C 1) (C 2) rfl rfl rfl rfl rfl rfl rfl o2 o3 (hoC 3) (hoC 1) (hoC 2)
        (cC0.trans cB2.symm) (Ne.symm hz) (by rw [cB2]; exact w3)
        (cC1.trans cB1.symm) (cC2.trans cB1.symm) (by rw [cB1]; exact b3) hμ
    · exact esGood_lever_xx B C (perm4 _ hb) (perm4 _ g1) rfl (B 2) (B 1) (B 3) (C 3) (C 1)
        (C 0) (C 2) rfl rfl rfl rfl rfl rfl rfl o2 o3 (hoC 3) (hoC 0) (hoC 2)
        (cC1.trans cB2.symm) (Ne.symm hz) (by rw [cB2]; exact w3)
        (cC0.trans cB1.symm) (cC2.trans cB1.symm) (by rw [cB1]; exact b3) hμ
    · exact esGood_lever_xx B C (perm4 _ hb) (perm4 _ g2) rfl (B 2) (B 1) (B 3) (C 3) (C 2)
        (C 0) (C 1) rfl rfl rfl rfl rfl rfl rfl o2 o3 (hoC 3) (hoC 0) (hoC 1)
        (cC2.trans cB2.symm) (Ne.symm hz) (by rw [cB2]; exact w3)
        (cC0.trans cB1.symm) (cC1.trans cB1.symm) (by rw [cB1]; exact b3) hμ
  · rcases triple_sum (B 2) (B 1) (C 0) (C 1) (C 2) hz2 k01 k02 n01 n02 n12 with
      ⟨hz, hμ⟩ | ⟨hz, hμ⟩ | ⟨hz, hμ⟩
    · exact esGood_lever_xx B C (Equiv.refl _) (perm4 _ g0) rfl (B 1) (B 2) (B 3) (C 3) (C 0)
        (C 1) (C 2) rfl rfl rfl rfl rfl rfl rfl o1 o3 (hoC 3) (hoC 1) (hoC 2)
        (cC0.trans cB1.symm) (Ne.symm hz) (by rw [cB1]; exact w3)
        (cC1.trans cB2.symm) (cC2.trans cB2.symm) (by rw [cB2]; exact b3) hμ
    · exact esGood_lever_xx B C (Equiv.refl _) (perm4 _ g1) rfl (B 1) (B 2) (B 3) (C 3) (C 1)
        (C 0) (C 2) rfl rfl rfl rfl rfl rfl rfl o1 o3 (hoC 3) (hoC 0) (hoC 2)
        (cC1.trans cB1.symm) (Ne.symm hz) (by rw [cB1]; exact w3)
        (cC0.trans cB2.symm) (cC2.trans cB2.symm) (by rw [cB2]; exact b3) hμ
    · exact esGood_lever_xx B C (Equiv.refl _) (perm4 _ g2) rfl (B 1) (B 2) (B 3) (C 3) (C 2)
        (C 0) (C 1) rfl rfl rfl rfl rfl rfl rfl o1 o3 (hoC 3) (hoC 0) (hoC 1)
        (cC2.trans cB1.symm) (Ne.symm hz) (by rw [cB1]; exact w3)
        (cC0.trans cB2.symm) (cC1.trans cB2.symm) (by rw [cB2]; exact b3) hμ

/-- **Family F1** (T-xxxc): row 1 of classes `(x, x, c)`, row 2 of classes `(x, x, x, c)`. -/
theorem esGood_F1 (x c : ZMod 2 × ZMod 2) (hxc : x ≠ c) (B C : Fin 4 → Fin 4 → ZMod 2)
    (h : ESHyp B C) (hP : Pat x x c (fun i : Fin 3 => B i.succ)) (hQ : Pat4 x x x c C) :
    ESGood B C :=
  esGood_xxxz B C h x c c hxc hxc hP hQ

/-- **Family F2** (T-noC): row 1 of classes `(x, x, c)`, row 2 of classes `(x, x, x, x + c)`. -/
theorem esGood_F2 (x c : ZMod 2 × ZMod 2) (hc : c ≠ 0) (hxc : x ≠ c)
    (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (hP : Pat x x c (fun i : Fin 3 => B i.succ))
    (hQ : Pat4 x x x (x + c) C) : ESGood B C :=
  esGood_xxxz B C h x c (x + c) hxc (fun e => hc (by
    have e' : x + 0 = x + c := by rw [add_zero]; exact e
    exact (add_left_cancel e').symm)) hP hQ

end RotaBinary
