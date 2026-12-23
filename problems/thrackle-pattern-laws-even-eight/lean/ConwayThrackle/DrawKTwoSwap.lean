import ConwayThrackle.DrawKTwoGen

/-!
Filković (arXiv:2612.01414v1), condition (K2), equation (1). Exchanging the roles of the two paths
(`z ↔ w`, `e ↔ f`) negates both sides of (1): each term by the antisymmetry of `sgn` (`term_swap`,
any pattern), and the right-hand side because for four different points of a circle `[Q₁ ∈ (P₁, P₂)]
- [Q₂ ∈ (P₁, P₂)] = -([P₁ ∈ (Q₁, Q₂)] - [P₂ ∈ (Q₁, Q₂)])` (`cycInd_swap`, the linking of two
chords). So the instances whose path `B` has an edge at a corner of the cut and whose path `A` has
side legs are the instances of `k2_gen` with the paths exchanged (`k2_swapB`); no curve with an end
at a corner is used as `σ`.

* `K2Eq`: equation (1) of `RankParity.CondK` at one instance;
* `term_swap`, `cycInd_swap`, `k2_swap`;
* `pos_side_ne`, `pos_ne_of_adm`: the positions of leg ends of different edges differ;
* `k2_swapB`: (K2) for every instance whose exchanged instance is a `GCase`.
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

variable {n : ℕ}

/-- Equation (1) of condition (K2) (`RankParity.CondK`) at the instance
`(r; z, w; e₁, e₂; f₁, f₂)`. -/
def K2Eq (P : RankParity.Pattern n) (r z w e₁ e₂ f₁ f₂ : Fin n) : Prop :=
  RankParity.term P r z w e₁ f₁ (RankParity.epsIn e₁ z) (RankParity.epsIn f₁ w)
      + RankParity.term P r z w e₁ f₂ (RankParity.epsIn e₁ z) (RankParity.epsOut f₂ w)
      + RankParity.term P r z w e₂ f₁ (RankParity.epsOut e₂ z) (RankParity.epsIn f₁ w)
      + RankParity.term P r z w e₂ f₂ (RankParity.epsOut e₂ z) (RankParity.epsOut f₂ w)
    = (if RankParity.between P r (RankParity.legEnd P r f₁ w) (RankParity.legEnd P r e₁ z)
          (RankParity.legEnd P r e₂ z) then 1 else 0)
      - (if RankParity.between P r (RankParity.legEnd P r f₂ w) (RankParity.legEnd P r e₁ z)
          (RankParity.legEnd P r e₂ z) then 1 else 0)

/-- Exchanging the two edges of a term negates it (`sgn` is antisymmetric). -/
theorem term_swap (P : RankParity.Pattern n) (r z w e f : Fin n) (a b : ℤ) :
    RankParity.term P r z w e f a b = -RankParity.term P r w z f e b a := by
  unfold RankParity.term
  by_cases h : RankParity.Indep e f ∧ RankParity.MeetsLeg P r e z f ∧
      RankParity.MeetsLeg P r f w e
  · have h' : RankParity.Indep f e ∧ RankParity.MeetsLeg P r f w e ∧
        RankParity.MeetsLeg P r e z f := ⟨indep_swap h.1, h.2.2, h.2.1⟩
    rw [if_pos h, if_pos h', P.sgn_anti e f h.1]
    ring
  · have h' : ¬ (RankParity.Indep f e ∧ RankParity.MeetsLeg P r f w e ∧
        RankParity.MeetsLeg P r e z f) := fun h' => h ⟨indep_swap h'.1, h'.2.2, h'.2.1⟩
    rw [if_neg h, if_neg h']
    ring

/-- **Linking of two chords.** For four different reals, read on the circle `[0, 4)`,
`[q₁ ∈ (p₁, p₂)] - [q₂ ∈ (p₁, p₂)] = -([p₁ ∈ (q₁, q₂)] - [p₂ ∈ (q₁, q₂)])`. -/
theorem cycInd_swap {p₁ p₂ q₁ q₂ : ℝ} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ q₁) (h14 : p₁ ≠ q₂)
    (h23 : p₂ ≠ q₁) (h24 : p₂ ≠ q₂) (h34 : q₁ ≠ q₂) :
    cycInd p₁ p₂ q₁ - cycInd p₁ p₂ q₂ = -(cycInd q₁ q₂ p₁ - cycInd q₁ q₂ p₂) := by
  rcases lt_or_gt_of_ne h12 with a | a <;> rcases lt_or_gt_of_ne h13 with b | b <;>
    rcases lt_or_gt_of_ne h14 with c | c <;> rcases lt_or_gt_of_ne h23 with d | d <;>
    rcases lt_or_gt_of_ne h24 with e | e <;> rcases lt_or_gt_of_ne h34 with f | f <;>
    simp [cycInd, a, b, c, d, e, f, a.not_gt, b.not_gt, c.not_gt, d.not_gt, e.not_gt,
      f.not_gt] <;> linarith

variable (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n) (hT : NoTriple T)

/-- **The exchange of the two paths** in the drawing pattern: (K2) at `(r; w, z; f₁, f₂; e₁, e₂)`
gives (K2) at `(r; z, w; e₁, e₂; f₁, f₂)` when the four leg ends have different positions. -/
theorem k2_swap {r z w e₁ e₂ f₁ f₂ : Fin n}
    (h12 : endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₁ z) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₂ z))
    (h13 : endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₁ z) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₁ w))
    (h14 : endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₁ z) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₂ w))
    (h23 : endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₂ z) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₁ w))
    (h24 : endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₂ z) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₂ w))
    (h34 : endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₁ w) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₂ w))
    (h : K2Eq (cyclePattern T hn hT) r w z f₁ f₂ e₁ e₂) :
    K2Eq (cyclePattern T hn hT) r z w e₁ e₂ f₁ f₂ := by
  unfold K2Eq at h ⊢
  rw [term_swap _ r z w e₁ f₁, term_swap _ r z w e₁ f₂, term_swap _ r z w e₂ f₁,
    term_swap _ r z w e₂ f₂]
  have hpy : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hpx : (7 / 2 : ℝ) ∈ Ioo (3 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have S := fun k x => sideOK_legEnd (cyclePattern T hn hT) r k x
  have B := fun (X P₁ P₂ : RankParity.LegEnd n) (hX : SideOK r X) (h₁ : SideOK r P₁)
    (h₂ : SideOK r P₂) => ite_eq_cycInd (cycInd_zero_or_one _ _ _)
      (between_cyclePattern T hn hT hpy hpx hX h₁ h₂)
  rw [B _ _ _ (S f₁ w) (S e₁ z) (S e₂ z), B _ _ _ (S f₂ w) (S e₁ z) (S e₂ z)]
  rw [B _ _ _ (S e₁ z) (S f₁ w) (S f₂ w), B _ _ _ (S e₂ z) (S f₁ w) (S f₂ w)] at h
  linarith [cycInd_swap h12 h13 h14 h23 h24 h34]

/-- The position of a side leg end differs from the position of every leg end of another edge. -/
theorem pos_side_ne {r k l : Fin n} (hk : RankParity.Indep k r) (hkl : k ≠ l) (x y : Fin n) :
    endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r k x) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r l y) := by
  rw [endPos_legEnd T hn hT hk]
  have hs := (oparam_spec T hn (indep_swap hk)).1
  by_cases hl : RankParity.Indep l r
  · rw [endPos_legEnd T hn hT hl]
    have hs' := (oparam_spec T hn (indep_swap hl)).1
    have hne := oparam_ne T hn hT (indep_swap hk) (indep_swap hl) hkl
    unfold kpos
    split_ifs <;> intro h <;>
      first
        | exact hne h
        | exact hne (by linarith)
        | linarith [hs.1, hs.2, hs'.1, hs'.2]
  · unfold RankParity.legEnd
    rw [if_neg hl]
    unfold kpos
    split_ifs <;> simp only [endPos] <;> intro h <;> linarith [hs.1, hs.2]

/-- Two different legs at one vertex `x` (not an end of `r`) have different end positions. -/
theorem pos_ne_of_adm {r k l x : Fin n} (H₁ : Adm r k x) (H₂ : Adm r l x) (hkl : k ≠ l) :
    endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r k x) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r l x) := by
  by_cases hk : RankParity.Indep k r
  · exact pos_side_ne T hn hT hk hkl x x
  by_cases hl : RankParity.Indep l r
  · exact (pos_side_ne T hn hT hl hkl.symm x x).symm
  have hck := corner_incident H₁.ne hk
  have hcl := corner_incident H₂.ne hl
  unfold RankParity.legEnd
  rw [if_neg hk, if_neg hl]
  by_cases hyk : RankParity.Incident k (RankParity.hd r) <;>
    by_cases hyl : RankParity.Incident l (RankParity.hd r) <;>
    simp only [hyk, hyl, if_true, if_false, endPos] <;> norm_num
  · have hc : corner r k = corner r l := by unfold corner; rw [if_pos hyk, if_pos hyl]
    exact hkl (edge_eq_of_ends hn (corner_ne H₁) hck H₁.hz (hc ▸ hcl) H₂.hz)
  · have hc : corner r k = corner r l := by unfold corner; rw [if_neg hyk, if_neg hyl]
    exact hkl (edge_eq_of_ends hn (corner_ne H₁) hck H₁.hz (hc ▸ hcl) H₂.hz)

/-- **(K2) for the drawing, `B` of any class and `A` on the sides** (the exchanged instance is a
`GCase`): the classes where an edge of `B` ends at a corner of the cut. -/
theorem k2_swapB {r z w e₁ e₂ f₁ f₂ : Fin n} (H : GCase r w z f₁ f₂ e₁ e₂) :
    K2Eq (cyclePattern T hn hT) r z w e₁ e₂ f₁ f₂ := by
  have hfe : ∀ {f e : Fin n}, RankParity.Incident f w → RankParity.Incident e z → e ≠ f :=
    fun hf he h => H.hzw _ hf (h ▸ he)
  exact k2_swap T hn hT (pos_side_ne T hn hT H.hf₁ H.hf z z)
    (pos_side_ne T hn hT H.hf₁ (hfe H.ha₁.hz H.hw₁) z w)
    (pos_side_ne T hn hT H.hf₁ (hfe H.ha₂.hz H.hw₁) z w)
    (pos_side_ne T hn hT H.hf₂ (hfe H.ha₁.hz H.hw₂) z w)
    (pos_side_ne T hn hT H.hf₂ (hfe H.ha₂.hz H.hw₂) z w)
    (pos_ne_of_adm T hn hT H.ha₁ H.ha₂ H.he) (k2_gen T hn hT H)

end ConwayThrackle.Draw
