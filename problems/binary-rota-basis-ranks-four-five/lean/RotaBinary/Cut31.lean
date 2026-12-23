import RotaBinary.Cut31Risk

/-!
# The (3,1) law: `esGood_cut31`

Row 2 of shape (3,1): `C 0, C 1, C 2` of class sigma, `C 3` of class tau.

* `pz_sig`, `pz_tau`: without `ESGood`, an admissible `b1 = B j` of class sigma (`w0 = C 3`, `w1` in
  `S = {C 0, C 1, C 2}`) or of class tau (`B j /= C 3`, `w1 = C 3`, `w0` in `S`) puts the shadow
  `ell (B k) (B k') (C 0)` of the other two vectors at P-part zero: the exchange equations of two
  choices give the line test against two of `C 0 + C 1`, `C 0 + C 2`, `C 1 + C 2` (`om_two_ne`).
* The row-1 types, by class relations to sigma and tau only: two of class sigma (`es_pz_B`); one
  of class sigma and two of one class (`not_pz_sum_two`); ABG (`sum_three_ne`, or the risk
  branch `cut31_risk` when the tau vector is `C 3`); `(tau, tau, rho)` (`not_pz_sum_two`, or the
  risk branch when one tau vector is `C 3`); `(rho, rho, tau)` (`esGood_forced`).
* **`esGood_cut31`**: the sparse-edge Y-lemma for every sparse-edge frame whose row 2 has the class
  shape (3,1), every row 1.

## decide sites

Inequalities of fixed indices of Fin 4; no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- Two P-part zeros add to a P-part zero. -/
theorem pz_add_pz (u v : Fin 4 → ZMod 2) (hu : PZ u) (hv : PZ v) : PZ (u + v) :=
  ⟨by simp only [Pi.add_apply, hu.1, hv.1, add_zero],
    by simp only [Pi.add_apply, hu.2, hv.2, add_zero]⟩

/-- `PZ (x + z)` and `PZ (y + z)` give `PZ (x + y)`. -/
theorem pz_sum_cancel (x y z : Fin 4 → ZMod 2) (hx : PZ (x + z)) (hy : PZ (y + z)) :
    PZ (x + y) := by
  have two : (2 : ZMod 2) = 0 := rfl
  have a0 := hx.1
  have a1 := hx.2
  have b0 := hy.1
  have b1 := hy.2
  simp only [Pi.add_apply] at a0 a1 b0 b1
  exact ⟨by simp only [Pi.add_apply]; linear_combination a0 + b0 - z 0 * two,
    by simp only [Pi.add_apply]; linear_combination a1 + b1 - z 1 * two⟩

/-- The exchange of a pair of one class against the shadow. -/
theorem om_pair_ell (b b' x y z : Fin 4 → ZMod 2) (hx : cls x = cls z) (hy : cls y = cls z)
    (e : om x (ell b b' y) + om y (ell b b' x) = 0) : om (x + y) (ell b b' z) = 0 := by
  rw [ell_cls b b' y z (congrArg Prod.fst hy) (congrArg Prod.snd hy),
    ell_cls b b' x z (congrArg Prod.fst hx) (congrArg Prod.snd hx)] at e
  rw [om_add_left]
  exact e

/-- **Class sigma admissible.** Without `ESGood`, `b1 = B j` of class sigma puts the shadow of the
other two vectors of row 1 at P-part zero. -/
theorem pz_sig (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (hn : ¬ ESGood B C)
    (h1 : cls (C 0) = cls (C 1)) (h2 : cls (C 0) = cls (C 2)) (h3 : cls (C 0) ≠ cls (C 3))
    (j k k' : Fin 4) (hd : j ≠ 0 ∧ k ≠ 0 ∧ k' ≠ 0 ∧ j ≠ k ∧ j ≠ k' ∧ k ≠ k')
    (bj : cls (B j) = cls (C 0)) : PZ (ell (B k) (B k') (C 0)) := by
  obtain ⟨hj, hk, hk', hjk, hjk', hkk'⟩ := hd
  have c3 : cls (C 3) ≠ cls (B j) := by rw [bj]; exact fun q => h3 q.symm
  have np : ∀ l l' : Fin 4, l ≠ l' → cls (C l) = cls (C l') → ¬ PZ (C l + C l') :=
    fun l l' hl hc => not_pz_sum_two _ _ hc (c_ne B C h l l' hl)
  have E : ∀ a x y : Fin 4, ((3 : Fin 4) ≠ a ∧ (3 : Fin 4) ≠ x ∧ (3 : Fin 4) ≠ y ∧ a ≠ x ∧ a ≠ y ∧
      x ≠ y) → cls (C a) = cls (C 0) → cls (C x) = cls (C 0) → cls (C y) = cls (C 0) →
      B j ≠ C a → om (C x + C y) (ell (B k) (B k') (C 0)) = 0 := by
    intro a x y hd ca cx cy ne
    exact om_pair_ell _ _ _ _ _ cx cy (mu0 B C h hn j k k' 3 a x y
      ⟨hj, hk, hk', hjk, hjk', hkk', hd⟩ (ca.trans bj.symm) ne c3)
  by_cases e0 : B j = C 0
  · have e1 := E 1 0 2 (by decide) h1.symm rfl h2.symm
      (by rw [e0]; exact c_ne B C h 0 1 (by decide))
    have e2 := E 2 0 1 (by decide) h2.symm rfl h1.symm
      (by rw [e0]; exact c_ne B C h 0 2 (by decide))
    exact pz_of_om_two _ (C 0 + C 1) (C 0 + C 2) (by rw [om_comm]; exact e2)
      (by rw [om_comm]; exact e1)
      (om_two_ne (C 0) (C 1) (C 2) (np 0 1 (by decide) h1) (np 0 2 (by decide) h2)
        (h1.symm.trans h2) (c_ne B C h 1 2 (by decide)))
  have e1 := E 0 1 2 (by decide) rfl h1.symm h2.symm e0
  by_cases e1' : B j = C 1
  · have e2 := E 2 0 1 (by decide) h2.symm rfl h1.symm
      (by rw [e1']; exact c_ne B C h 1 2 (by decide))
    exact pz_of_om_two _ (C 1 + C 2) (C 1 + C 0) (by rw [om_comm]; exact e1)
      (by rw [om_comm, add_comm]; exact e2)
      (om_two_ne (C 1) (C 2) (C 0) (np 1 2 (by decide) (h1.symm.trans h2))
        (np 1 0 (by decide) h1.symm) h2.symm (c_ne B C h 2 0 (by decide)))
  · have e2 := E 1 0 2 (by decide) h1.symm rfl h2.symm e1'
    exact pz_of_om_two _ (C 2 + C 1) (C 2 + C 0) (by rw [om_comm, add_comm]; exact e1)
      (by rw [om_comm, add_comm]; exact e2)
      (om_two_ne (C 2) (C 1) (C 0) (np 2 1 (by decide) (h2.symm.trans h1))
        (np 2 0 (by decide) h2.symm) h1.symm (c_ne B C h 1 0 (by decide)))

/-- **Class tau admissible.** Without `ESGood`, `b1 = B j` of class tau with `B j /= C 3` puts the
shadow of the other two vectors of row 1 at P-part zero. -/
theorem pz_tau (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (hn : ¬ ESGood B C)
    (h1 : cls (C 0) = cls (C 1)) (h2 : cls (C 0) = cls (C 2)) (h3 : cls (C 0) ≠ cls (C 3))
    (j k k' : Fin 4) (hd : j ≠ 0 ∧ k ≠ 0 ∧ k' ≠ 0 ∧ j ≠ k ∧ j ≠ k' ∧ k ≠ k')
    (bj : cls (B j) = cls (C 3)) (nj : B j ≠ C 3) : PZ (ell (B k) (B k') (C 0)) := by
  obtain ⟨hj, hk, hk', hjk, hjk', hkk'⟩ := hd
  have np : ∀ l l' : Fin 4, l ≠ l' → cls (C l) = cls (C l') → ¬ PZ (C l + C l') :=
    fun l l' hl hc => not_pz_sum_two _ _ hc (c_ne B C h l l' hl)
  have E : ∀ a x y : Fin 4, (a ≠ 3 ∧ a ≠ x ∧ a ≠ y ∧ (3 : Fin 4) ≠ x ∧ (3 : Fin 4) ≠ y ∧
      x ≠ y) → cls (C a) = cls (C 0) → cls (C x) = cls (C 0) → cls (C y) = cls (C 0) →
      om (C x + C y) (ell (B k) (B k') (C 0)) = 0 := by
    intro a x y hd ca cx cy
    exact om_pair_ell _ _ _ _ _ cx cy (mu0 B C h hn j k k' a 3 x y
      ⟨hj, hk, hk', hjk, hjk', hkk', hd⟩ bj.symm nj (by rw [bj, ca]; exact h3))
  have e1 := E 0 1 2 (by decide) rfl h1.symm h2.symm
  have e2 := E 1 0 2 (by decide) h1.symm rfl h2.symm
  exact pz_of_om_two _ (C 2 + C 1) (C 2 + C 0) (by rw [om_comm, add_comm]; exact e1)
    (by rw [om_comm, add_comm]; exact e2)
    (om_two_ne (C 2) (C 1) (C 0) (np 2 1 (by decide) (h2.symm.trans h1))
      (np 2 0 (by decide) h2.symm) h1.symm (c_ne B C h 1 0 (by decide)))

/-- Type: two vectors of class sigma. -/
theorem cut31_twoSig (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h1 : cls (C 0) = cls (C 1)) (h2 : cls (C 0) = cls (C 2)) (h3 : cls (C 0) ≠ cls (C 3))
    (b1 : cls (B 1) = cls (C 0)) (b2 : cls (B 2) = cls (C 0)) (b3 : cls (B 3) ≠ cls (C 0)) :
    ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have p1 := pz_sig B C h hn h1 h2 h3 1 2 3 (by decide) b1
  rw [ell_left (B 2) (B 3) (C 0) (oB 3 (by decide)) (oC 0) b2 b3] at p1
  have p2 := pz_sig B C h hn h1 h2 h3 2 1 3 (by decide) b2
  rw [ell_left (B 1) (B 3) (C 0) (oB 3 (by decide)) (oC 0) b1 b3] at p2
  exact es_pz_B B C h 1 2 (by decide) p2 p1

/-- Type: one vector of class sigma, the other two of one class. -/
theorem cut31_oneSig (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h1 : cls (C 0) = cls (C 1)) (h2 : cls (C 0) = cls (C 2)) (h3 : cls (C 0) ≠ cls (C 3))
    (b12 : cls (B 1) = cls (B 2)) (b1 : cls (B 1) ≠ cls (C 0)) (b3 : cls (B 3) = cls (C 0)) :
    ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have p := pz_sig B C h hn h1 h2 h3 3 1 2 (by decide) b3
  rw [ell_other (B 1) (B 2) (C 0) (oB 1 (by decide)) (oB 2 (by decide)) (oC 0) b1
    (by rw [← b12]; exact b1)] at p
  exact not_pz_sum_two (B 1) (B 2) b12 (fun q => absurd (h.1.injective q) (by decide)) p

/-- **Type ABG** (`B 1` of class sigma, `B 2` of class tau): the risk branch when `B 2 = C 3`. -/
theorem cut31_ABG (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h1 : cls (C 0) = cls (C 1)) (h2 : cls (C 0) = cls (C 2)) (h3 : cls (C 0) ≠ cls (C 3))
    (b1 : cls (B 1) = cls (C 0)) (b2 : cls (B 2) = cls (C 3)) (b3a : cls (B 3) ≠ cls (C 0))
    (b3b : cls (B 3) ≠ cls (C 3)) : ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have c20 : cls (B 2) ≠ cls (C 0) := by rw [b2]; exact fun q => h3 q.symm
  have p := pz_sig B C h hn h1 h2 h3 1 2 3 (by decide) b1
  rw [ell_other (B 2) (B 3) (C 0) (oB 2 (by decide)) (oB 3 (by decide)) (oC 0) c20 b3a] at p
  by_cases e : B 2 = C 3
  · rcases pz_coord_or (B 2 + B 3) p (off_add _ _ (by rw [b2]; exact fun q => b3b q.symm)) with
      k | k | dd
    · exact es_edge_B B C h 2 3 3 (by decide) e 2 k
    · exact es_edge_B B C h 2 3 3 (by decide) e 3 k
    · exact hn (cut31_risk B C h h1 h2 h3 1 2 3 (by decide) e (Or.inl b1) b3a b3b p dd)
  · have q := pz_tau B C h hn h1 h2 h3 2 1 3 (by decide) b2 e
    rw [ell_left (B 1) (B 3) (C 0) (oB 3 (by decide)) (oC 0) b1 b3a] at q
    have hs := cls_three_sum (B 1) (B 2) (B 3) (oB 1 (by decide)) (oB 2 (by decide))
      (oB 3 (by decide)) (by rw [b1, b2]; exact h3) (by rw [b1]; exact fun q => b3a q.symm)
      (by rw [b2]; exact fun q => b3b q.symm)
    refine sum_three_ne B h.1 (eq_zero_of_pz _ ?_ hs.1 hs.2)
    rw [add_assoc]
    exact pz_add_pz _ _ q p

/-- **Type (tau, tau, rho)** (`B 1 /= C 3`): the risk branch when `B 2 = C 3`. -/
theorem cut31_TTR (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h1 : cls (C 0) = cls (C 1)) (h2 : cls (C 0) = cls (C 2)) (h3 : cls (C 0) ≠ cls (C 3))
    (b1 : cls (B 1) = cls (C 3)) (b2 : cls (B 2) = cls (C 3)) (b3a : cls (B 3) ≠ cls (C 0))
    (b3b : cls (B 3) ≠ cls (C 3)) (n1 : B 1 ≠ C 3) : ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have c10 : cls (B 1) ≠ cls (C 0) := by rw [b1]; exact fun q => h3 q.symm
  have c20 : cls (B 2) ≠ cls (C 0) := by rw [b2]; exact fun q => h3 q.symm
  have p := pz_tau B C h hn h1 h2 h3 1 2 3 (by decide) b1 n1
  rw [ell_other (B 2) (B 3) (C 0) (oB 2 (by decide)) (oB 3 (by decide)) (oC 0) c20 b3a] at p
  by_cases e : B 2 = C 3
  · rcases pz_coord_or (B 2 + B 3) p (off_add _ _ (by rw [b2]; exact fun q => b3b q.symm)) with
      k | k | dd
    · exact es_edge_B B C h 2 3 3 (by decide) e 2 k
    · exact es_edge_B B C h 2 3 3 (by decide) e 3 k
    · exact hn (cut31_risk B C h h1 h2 h3 1 2 3 (by decide) e (Or.inr b1) b3a b3b p dd)
  · have q := pz_tau B C h hn h1 h2 h3 2 1 3 (by decide) b2 e
    rw [ell_other (B 1) (B 3) (C 0) (oB 1 (by decide)) (oB 3 (by decide)) (oC 0) c10 b3a] at q
    exact not_pz_sum_two (B 1) (B 2) (b1.trans b2.symm)
      (fun q => absurd (h.1.injective q) (by decide)) (pz_sum_cancel _ _ _ q p)

/-- **Type (rho, rho, tau)**: the forced pairs (`esGood_forced`), its
hypotheses read from the class relations. -/
theorem cut31_RRT (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h1 : cls (C 0) = cls (C 1)) (h2 : cls (C 0) = cls (C 2)) (h3 : cls (C 0) ≠ cls (C 3))
    (b12 : cls (B 1) = cls (B 2)) (b1a : cls (B 1) ≠ cls (C 0)) (b1b : cls (B 1) ≠ cls (C 3))
    (b3 : cls (B 3) = cls (C 3)) : ESGood B C := by
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have two : (2 : ZMod 2) = 0 := rfl
  have s := cls_three_sum (B 1) (B 3) (C 0) (oB 1 (by decide)) (oB 3 (by decide)) (oC 0)
    (by rw [b3]; exact b1b) b1a (by rw [b3]; exact fun q => h3 q.symm)
  simp only [Pi.add_apply] at s
  refine esGood_forced B C h b12 h1 (h1.symm.trans h2) ?_ b3.symm b1a
    (omega_ne_of_cls (C 0) (B 3) (oC 0) (oB 3 (by decide)) (by rw [b3]; exact h3))
  exact Prod.ext (show B 1 2 + B 3 2 = C 0 2 by linear_combination s.1 - C 0 2 * two)
    (show B 1 3 + B 3 3 = C 0 3 by linear_combination s.2 - C 0 3 * two)

/-- Reordering of row 1 (row 2 kept). -/
theorem perm31 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (i1 i2 i3 : Fin 4)
    (hB : D4 0 i1 i2 i3)
    (H : ∀ B' : Fin 4 → Fin 4 → ZMod 2, ESHyp B' C → B' 1 = B i1 → B' 2 = B i2 →
      B' 3 = B i3 → ESGood B' C) : ESGood B C :=
  good_of_perm B C h i1 i2 i3 0 1 2 3 hB (by decide) fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => by
    have hC : C' = C := by
      funext l
      fin_cases l
      · exact f0
      · exact f1
      · exact f2
      · exact f3
    subst hC
    exact H B' h' e1 e2 e3

/-- Two vectors whose classes avoid sigma and tau have one class. -/
theorem third31 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (h3 : cls (C 0) ≠ cls (C 3))
    (u v : Fin 4 → ZMod 2) (ou : ¬ (u 2 = 0 ∧ u 3 = 0)) (ov : ¬ (v 2 = 0 ∧ v 3 = 0))
    (u0 : cls u ≠ cls (C 0)) (u3 : cls u ≠ cls (C 3)) (v0 : cls v ≠ cls (C 0))
    (v3 : cls v ≠ cls (C 3)) : cls u = cls v := by
  have oC := h.2.2.2.2.2.1
  have a := cls_three_sum (C 0) (C 3) u (oC 0) (oC 3) ou h3 (fun e => u0 e.symm)
    (fun e => u3 e.symm)
  have b := cls_three_sum (C 0) (C 3) v (oC 0) (oC 3) ov h3 (fun e => v0 e.symm)
    (fun e => v3 e.symm)
  simp only [Pi.add_apply] at a b
  exact Prod.ext (show u 2 = v 2 by linear_combination a.1 - b.1)
    (show u 3 = v 3 by linear_combination a.2 - b.2)

/-- **The (3,1) law of.** the sparse-edge Y-lemma holds for every sparse-edge frame whose row 2 has
the class shape (3,1), for every row 1 and all classes. The branch is taken on the class relations
of `B 1, B 2, B 3` to sigma = `cls (C 0)` and tau = `cls (C 3)` only. -/
theorem esGood_cut31 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h1 : cls (C 0) = cls (C 1)) (h2 : cls (C 0) = cls (C 2)) (h3 : cls (C 0) ≠ cls (C 3)) :
    ESGood B C := by
  have oB := es_offB B C h
  have tri : ∀ k : Fin 4, cls (B k) = cls (C 0) ∨ cls (B k) = cls (C 3) ∨
      (cls (B k) ≠ cls (C 0) ∧ cls (B k) ≠ cls (C 3)) := by
    intro k
    by_cases a : cls (B k) = cls (C 0)
    · exact Or.inl a
    by_cases b : cls (B k) = cls (C 3)
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr ⟨a, b⟩)
  have th : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → (cls (B i) ≠ cls (C 0) ∧ cls (B i) ≠ cls (C 3)) →
      (cls (B j) ≠ cls (C 0) ∧ cls (B j) ≠ cls (C 3)) → cls (B i) = cls (B j) :=
    fun i j hi hj a b => third31 B C h h3 _ _ (oB i hi) (oB j hj) a.1 a.2 b.1 b.2
  have tS : ∀ k : Fin 4, cls (B k) = cls (C 3) → cls (B k) ≠ cls (C 0) := fun k a => by
    rw [a]; exact fun q => h3 q.symm
  have two : ∀ i1 i2 i3 : Fin 4, D4 0 i1 i2 i3 → cls (B i1) = cls (C 0) →
      cls (B i2) = cls (C 0) → cls (B i3) ≠ cls (C 0) → ESGood B C :=
    fun i1 i2 i3 hB b1 b2 b3 => perm31 B C h i1 i2 i3 hB fun B' h' e1 e2 e3 =>
      cut31_twoSig B' C h' h1 h2 h3 (by rw [e1]; exact b1) (by rw [e2]; exact b2)
        (by rw [e3]; exact b3)
  have one : ∀ i1 i2 i3 : Fin 4, D4 0 i1 i2 i3 → cls (B i1) = cls (B i2) →
      cls (B i1) ≠ cls (C 0) → cls (B i3) = cls (C 0) → ESGood B C :=
    fun i1 i2 i3 hB b12 b1 b3 => perm31 B C h i1 i2 i3 hB fun B' h' e1 e2 e3 =>
      cut31_oneSig B' C h' h1 h2 h3 (by rw [e1, e2]; exact b12) (by rw [e1]; exact b1)
        (by rw [e3]; exact b3)
  have abg : ∀ i1 i2 i3 : Fin 4, D4 0 i1 i2 i3 → cls (B i1) = cls (C 0) →
      cls (B i2) = cls (C 3) → cls (B i3) ≠ cls (C 0) → cls (B i3) ≠ cls (C 3) → ESGood B C :=
    fun i1 i2 i3 hB b1 b2 b3a b3b => perm31 B C h i1 i2 i3 hB fun B' h' e1 e2 e3 =>
      cut31_ABG B' C h' h1 h2 h3 (by rw [e1]; exact b1) (by rw [e2]; exact b2)
        (by rw [e3]; exact b3a) (by rw [e3]; exact b3b)
  have ttr : ∀ i1 i2 i3 : Fin 4, D4 0 i1 i2 i3 → cls (B i1) = cls (C 3) →
      cls (B i2) = cls (C 3) → cls (B i3) ≠ cls (C 0) → cls (B i3) ≠ cls (C 3) → ESGood B C := by
    intro i1 i2 i3 hB b1 b2 b3a b3b
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hB
    by_cases e : B i1 = C 3
    · exact perm31 B C h i2 i1 i3 ⟨a2, a1, a3, a4.symm, a6, a5⟩ fun B' h' e1 e2 e3 =>
        cut31_TTR B' C h' h1 h2 h3 (by rw [e1]; exact b2) (by rw [e2]; exact b1)
          (by rw [e3]; exact b3a) (by rw [e3]; exact b3b)
          (by rw [e1]; exact fun q => a4 (h.1.injective (e.trans q.symm)))
    · exact perm31 B C h i1 i2 i3 ⟨a1, a2, a3, a4, a5, a6⟩ fun B' h' e1 e2 e3 =>
        cut31_TTR B' C h' h1 h2 h3 (by rw [e1]; exact b1) (by rw [e2]; exact b2)
          (by rw [e3]; exact b3a) (by rw [e3]; exact b3b) (by rw [e1]; exact e)
  have rrt : ∀ i1 i2 i3 : Fin 4, D4 0 i1 i2 i3 → cls (B i1) = cls (B i2) →
      cls (B i1) ≠ cls (C 0) → cls (B i1) ≠ cls (C 3) → cls (B i3) = cls (C 3) → ESGood B C :=
    fun i1 i2 i3 hB b12 b1a b1b b3 => perm31 B C h i1 i2 i3 hB fun B' h' e1 e2 e3 =>
      cut31_RRT B' C h' h1 h2 h3 (by rw [e1, e2]; exact b12) (by rw [e1]; exact b1a)
        (by rw [e1]; exact b1b) (by rw [e3]; exact b3)
  rcases tri 1 with a1 | a1 | a1 <;> rcases tri 2 with a2 | a2 | a2 <;>
    rcases tri 3 with a3 | a3 | a3
  · exact (not_all_eq B C h (a1.trans a2.symm) (a2.trans a3.symm)).elim
  · exact two 1 2 3 (by decide) a1 a2 (tS 3 a3)
  · exact two 1 2 3 (by decide) a1 a2 a3.1
  · exact two 1 3 2 (by decide) a1 a3 (tS 2 a2)
  · exact one 2 3 1 (by decide) (a2.trans a3.symm) (tS 2 a2) a1
  · exact abg 1 2 3 (by decide) a1 a2 a3.1 a3.2
  · exact two 1 3 2 (by decide) a1 a3 a2.1
  · exact abg 1 3 2 (by decide) a1 a3 a2.1 a2.2
  · exact one 2 3 1 (by decide) (th 2 3 (by decide) (by decide) a2 a3) a2.1 a1
  · exact two 2 3 1 (by decide) a2 a3 (tS 1 a1)
  · exact one 1 3 2 (by decide) (a1.trans a3.symm) (tS 1 a1) a2
  · exact abg 2 1 3 (by decide) a2 a1 a3.1 a3.2
  · exact one 1 2 3 (by decide) (a1.trans a2.symm) (tS 1 a1) a3
  · exact (not_all_eq B C h (a1.trans a2.symm) (a2.trans a3.symm)).elim
  · exact ttr 1 2 3 (by decide) a1 a2 a3.1 a3.2
  · exact abg 3 1 2 (by decide) a3 a1 a2.1 a2.2
  · exact ttr 1 3 2 (by decide) a1 a3 a2.1 a2.2
  · exact rrt 2 3 1 (by decide) (th 2 3 (by decide) (by decide) a2 a3) a2.1 a2.2 a1
  · exact two 2 3 1 (by decide) a2 a3 a1.1
  · exact abg 2 3 1 (by decide) a2 a3 a1.1 a1.2
  · exact one 1 3 2 (by decide) (th 1 3 (by decide) (by decide) a1 a3) a1.1 a2
  · exact abg 3 2 1 (by decide) a3 a2 a1.1 a1.2
  · exact ttr 2 3 1 (by decide) a2 a3 a1.1 a1.2
  · exact rrt 1 3 2 (by decide) (th 1 3 (by decide) (by decide) a1 a3) a1.1 a1.2 a2
  · exact one 1 2 3 (by decide) (th 1 2 (by decide) (by decide) a1 a2) a1.1 a3
  · exact rrt 1 2 3 (by decide) (th 1 2 (by decide) (by decide) a1 a2) a1.1 a1.2 a3
  · exact (not_all_eq B C h (th 1 2 (by decide) (by decide) a1 a2)
      (th 2 3 (by decide) (by decide) a2 a3)).elim

end RotaBinary
