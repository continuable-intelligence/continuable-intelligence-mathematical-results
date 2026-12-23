import ConwayThrackle.DrawTieEdge

/-!
Filković (arXiv:2612.01414v1), condition (K2), equation (1). When an edge `g` joins `z` and `w`, the
two edges at `z` are `g` and `e`, the two at `w` are `g` and `f` (`edge_third`). If `f` is
independent of the cut edge `r`, `k2_tie` gives the order `(g, e; g, f)`, `k2_flipB` and `k2_flipA`
the other three (`tie_four`); if `e` is independent of `r` and `f` is not, the exchange `k2_swap` of
the two paths reduces to the first case (`tie_four_swap`); `e` and `f` both adjacent to `r` close
the `4`-cycle `z w b a` and need `n = 4` (`no_two_corners`). `k2_shared` is (K2) at every instance
with an edge joining `z` and `w`.
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

variable {n : ℕ}

theorem nxt_val_cases (k : Fin n) :
    ((RankParity.nxt k).val = k.val + 1 ∧ k.val + 1 < n) ∨
      ((RankParity.nxt k).val = 0 ∧ k.val + 1 = n) := by
  have hv : (RankParity.nxt k).val = (k.val + 1) % n := rfl
  rw [hv]
  rcases Nat.lt_or_ge (k.val + 1) n with h | h
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · have e : k.val + 1 = n := by have := k.isLt; omega
    exact Or.inr ⟨by rw [e, Nat.mod_self], e⟩

/-- **A vertex of `Cₙ` has two edges**: a third edge at `z` is one of two different ones. -/
theorem edge_third (hn : 3 ≤ n) {a b c z : Fin n} (ha : RankParity.Incident a z)
    (hb : RankParity.Incident b z) (hc : RankParity.Incident c z) (hab : a ≠ b) :
    c = a ∨ c = b := by
  have h1 := nxt_val_cases a
  have h2 := nxt_val_cases b
  have h3 := nxt_val_cases c
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := z.isLt
  simp only [RankParity.Incident, RankParity.tl, RankParity.hd, ne_eq, Fin.ext_iff] at *
  omega

/-- **Two corner legs at the ends of a shared edge close a `4`-cycle**, impossible for `n ≥ 5`. -/
theorem no_two_corners (h5 : 5 ≤ n) {r z w g e f : Fin n} (hzw : z ≠ w)
    (hz₁ : z ≠ RankParity.tl r) (hz₂ : z ≠ RankParity.hd r) (hw₁ : w ≠ RankParity.tl r)
    (hw₂ : w ≠ RankParity.hd r) (hgz : RankParity.Incident g z) (hgw : RankParity.Incident g w)
    (hez : RankParity.Incident e z) (heg : e ≠ g) (hfw : RankParity.Incident f w) (hfg : f ≠ g)
    (he : ¬ RankParity.Indep e r) (hf : ¬ RankParity.Indep f r) : False := by
  have h1 := nxt_val_cases r
  have h2 := nxt_val_cases g
  have h3 := nxt_val_cases e
  have h4 := nxt_val_cases f
  have := r.isLt
  have := g.isLt
  have := e.isLt
  have := f.isLt
  have := z.isLt
  have := w.isLt
  simp only [RankParity.Incident, RankParity.Indep, RankParity.tl, RankParity.hd, ne_eq,
    Fin.ext_iff] at *
  omega

/-- An edge with the two ends `z ≠ w`, neither an end of `r`, is independent of `r`. -/
theorem indep_of_ends {r g z w : Fin n} (hzw : z ≠ w) (hz₁ : z ≠ RankParity.tl r)
    (hz₂ : z ≠ RankParity.hd r) (hw₁ : w ≠ RankParity.tl r) (hw₂ : w ≠ RankParity.hd r)
    (hgz : RankParity.Incident g z) (hgw : RankParity.Incident g w) : RankParity.Indep g r := by
  have ht : RankParity.tl g = z ∨ RankParity.tl g = w := by
    rcases hgz with h | h
    · exact Or.inl h.symm
    · rcases hgw with h' | h'
      · exact Or.inr h'.symm
      · exact absurd (h.trans h'.symm) hzw
  have hh : RankParity.hd g = z ∨ RankParity.hd g = w := by
    rcases hgz with h | h
    · rcases hgw with h' | h'
      · exact absurd (h.trans h'.symm) hzw
      · exact Or.inr h'.symm
    · exact Or.inl h.symm
  refine ⟨fun h => ?_, ?_, ?_, ?_, ?_⟩
  · subst h
    rcases hgz with h | h
    · exact hz₁ h
    · exact hz₂ h
  · rcases ht with h | h <;> rw [h] <;> assumption
  · rcases ht with h | h <;> rw [h] <;> assumption
  · rcases hh with h | h <;> rw [h] <;> assumption
  · rcases hh with h | h <;> rw [h] <;> assumption

/-- The indicator of the reversed window at a point off both ends. -/
theorem cycInd_flipA {p q x : ℝ} (h : p ≠ q) (hp : x ≠ p) (hq : x ≠ q) :
    cycInd q p x = 1 - cycInd p q x := by
  rcases lt_or_gt_of_ne h with a | a <;> rcases lt_or_gt_of_ne hp with b | b <;>
    rcases lt_or_gt_of_ne hq with c | c <;>
    simp [cycInd, a, b, c, a.not_gt, b.not_gt, c.not_gt]

theorem term_neg_left (P : RankParity.Pattern n) (r z w e f : Fin n) (a b : ℤ) :
    RankParity.term P r z w e f (-a) b = -RankParity.term P r z w e f a b := by
  unfold RankParity.term
  split_ifs <;> ring

variable (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n) (hT : NoTriple T)

/-- **Reordering the legs of `A`** in the drawing pattern, when the leg ends of `B` are off the leg
ends of `A` and these differ. -/
theorem k2_flipA {r z w e₁ e₂ f₁ f₂ : Fin n} (h₁ : RankParity.Incident e₁ z)
    (h₂ : RankParity.Incident e₂ z)
    (h12 : endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₁ z) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₂ z))
    (h13 : endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₁ w) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₁ z))
    (h23 : endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₁ w) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₂ z))
    (h14 : endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₂ w) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₁ z))
    (h24 : endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r f₂ w) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e₂ z))
    (h : K2Eq (cyclePattern T hn hT) r z w e₂ e₁ f₁ f₂) :
    K2Eq (cyclePattern T hn hT) r z w e₁ e₂ f₁ f₂ := by
  unfold K2Eq at h ⊢
  rw [epsOut_eq_neg hn h₂]
  rw [epsOut_eq_neg hn h₁] at h
  simp only [term_neg_left] at h ⊢
  have hpy : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hpx : (7 / 2 : ℝ) ∈ Ioo (3 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have S := fun k x => sideOK_legEnd (cyclePattern T hn hT) r k x
  have B := fun (X P₁ P₂ : RankParity.LegEnd n) (hX : SideOK r X) (h₁ : SideOK r P₁)
    (h₂ : SideOK r P₂) => ite_eq_cycInd (cycInd_zero_or_one _ _ _)
      (between_cyclePattern T hn hT hpy hpx hX h₁ h₂)
  rw [B _ _ _ (S f₁ w) (S e₁ z) (S e₂ z), B _ _ _ (S f₂ w) (S e₁ z) (S e₂ z)]
  rw [B _ _ _ (S f₁ w) (S e₂ z) (S e₁ z), B _ _ _ (S f₂ w) (S e₂ z) (S e₁ z),
    cycInd_flipA h12 h13 h23, cycInd_flipA h12 h14 h24] at h
  linarith

/-- The four leg ends of the shared-edge configuration have four different positions. -/
theorem tie_pos {r z w g e f : Fin n} (H : TCase r z w g e f) :
    let E := fun k x => endPos T hn r (3 / 2) (7 / 2)
      (RankParity.legEnd (cyclePattern T hn hT) r k x)
    E g z ≠ E e z ∧ E g w ≠ E g z ∧ E g w ≠ E e z ∧ E f w ≠ E g z ∧ E f w ≠ E e z ∧
      E g w ≠ E f w := by
  have hfe : f ≠ e := fun h => H.hew hn (h ▸ H.hfw)
  exact ⟨pos_side_ne T hn hT H.hg (Ne.symm H.heg) z z, endPos_g_ne T hn hT H,
    pos_side_ne T hn hT H.hg (Ne.symm H.heg) w z, pos_side_ne T hn hT H.hf H.hfg w z,
    pos_side_ne T hn hT H.hf hfe w z, pos_side_ne T hn hT H.hg (Ne.symm H.hfg) w w⟩

/-- The four orders of (K2) at a shared edge. -/
def Four (P : RankParity.Pattern n) (r z w g e f : Fin n) : Prop :=
  K2Eq P r z w g e g f ∧ K2Eq P r z w g e f g ∧ K2Eq P r z w e g g f ∧ K2Eq P r z w e g f g

/-- **(K2) in the four orders at a shared edge, `f ⫫ r`.** -/
theorem tie_four {r z w g e f : Fin n} (H : TCase r z w g e f) :
    Four (cyclePattern T hn hT) r z w g e f := by
  obtain ⟨a, b, c, d, e', f'⟩ := tie_pos T hn hT H
  have O1 := k2_tie T hn hT H
  have O3 : K2Eq (cyclePattern T hn hT) r z w e g g f :=
    k2_flipA T hn hT H.ha.hz H.hgz (Ne.symm a) c b e' d O1
  exact ⟨O1, k2_flipB hn _ H.hfw H.hgw O1, O3, k2_flipB hn _ H.hfw H.hgw O3⟩

/-- **(K2) in the four orders at a shared edge, `e ⫫ r`** (the exchange of the paths). -/
theorem tie_four_swap {r z w g e f : Fin n} (G : TCase r w z g f e) :
    Four (cyclePattern T hn hT) r z w g e f := by
  obtain ⟨a, b, c, d, e', f'⟩ := tie_pos T hn hT G
  obtain ⟨O1, O2, O3, O4⟩ := tie_four T hn hT G
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine k2_swap T hn hT ?_ ?_ ?_ ?_ ?_ ?_ O1 <;> assumption
  · refine k2_swap T hn hT ?_ ?_ ?_ ?_ ?_ ?_ O3 <;>
      first | assumption | exact Ne.symm ‹_›
  · refine k2_swap T hn hT ?_ ?_ ?_ ?_ ?_ ?_ O2 <;>
      first | assumption | exact Ne.symm ‹_›
  · refine k2_swap T hn hT ?_ ?_ ?_ ?_ ?_ ?_ O4 <;>
      first | assumption | exact Ne.symm ‹_›

/-- **(K2) for the drawing at every instance with a shared edge**, `n ≥ 5`. -/
theorem k2_shared (h5 : 5 ≤ n) {r z w g e₁ e₂ f₁ f₂ : Fin n} (hzw : z ≠ w)
    (hz₁ : z ≠ RankParity.tl r) (hz₂ : z ≠ RankParity.hd r) (hw₁ : w ≠ RankParity.tl r)
    (hw₂ : w ≠ RankParity.hd r) (he : e₁ ≠ e₂) (he₁ : RankParity.Incident e₁ z)
    (he₂ : RankParity.Incident e₂ z) (hf : f₁ ≠ f₂) (hf₁ : RankParity.Incident f₁ w)
    (hf₂ : RankParity.Incident f₂ w) (hgz : RankParity.Incident g z)
    (hgw : RankParity.Incident g w) :
    K2Eq (cyclePattern T hn hT) r z w e₁ e₂ f₁ f₂ := by
  have hg := indep_of_ends hzw hz₁ hz₂ hw₁ hw₂ hgz hgw
  have main : ∀ e f : Fin n, RankParity.Incident e z → e ≠ g → RankParity.Incident f w →
      f ≠ g → Four (cyclePattern T hn hT) r z w g e f := by
    intro e f hez heg hfw hfg
    by_cases hfI : RankParity.Indep f r
    · exact tie_four T hn hT ⟨hg, hgz, hgw, hzw, ⟨hez, hz₁, hz₂⟩, heg, hfI, hfw, hfg⟩
    · by_cases heI : RankParity.Indep e r
      · exact tie_four_swap T hn hT
          ⟨hg, hgw, hgz, Ne.symm hzw, ⟨hfw, hw₁, hw₂⟩, hfg, heI, hez, heg⟩
      · exact (no_two_corners h5 hzw hz₁ hz₂ hw₁ hw₂ hgz hgw hez heg hfw hfg heI hfI).elim
  rcases edge_third hn he₁ he₂ hgz he with h1 | h1 <;>
    rcases edge_third hn hf₁ hf₂ hgw hf with h2 | h2 <;> subst h1 <;> subst h2
  · exact (main e₂ f₂ he₂ (Ne.symm he) hf₂ (Ne.symm hf)).1
  · exact (main e₂ f₁ he₂ (Ne.symm he) hf₁ hf).2.1
  · exact (main e₁ f₂ he₁ he hf₂ (Ne.symm hf)).2.2.1
  · exact (main e₁ f₁ he₁ he hf₁ hf).2.2.2

end ConwayThrackle.Draw
