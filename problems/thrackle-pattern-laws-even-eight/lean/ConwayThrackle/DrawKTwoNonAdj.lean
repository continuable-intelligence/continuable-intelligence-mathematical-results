import ConwayThrackle.DrawKTwoCorner
import ConwayThrackle.RankParityOrder

/-!
Filković (arXiv:2612.01414v1), condition (K), (K2), equation (1), Definition 2.4: for the pattern
`cyclePattern T` of a thrackled cycle `Cₙ` without triple points, equation (1) holds at every
instance `(r; z, w; e₁, e₂; f₁, f₂)` of `RankParity.CondK` in which no edge joins `z` and `w`
(`k2_nonadj`). The classes of Definition 2.4 are read off the legs: a leg on a side, at the corner
`y = hd r` or at the corner `x = tl r`. Two edges other than `r` at one corner are equal
(`corner_edge_eq`), so the two paths never share a corner, and when both paths have a corner leg the
other leg of each is a side leg. The classes are closed by `k2_gen` (`B` on the sides), `k2_swapB`
(`A` on the sides), `k2_cornerB_x` (`B` at `x`), and `k2_swap` with `k2_cornerB_x` (`B` at `y`, so
`A` at `x`); `k2_flipB` reorders the legs of `B`.
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

variable {n : ℕ}

/-- **Two edges other than `r` at the same corner of `r` are equal.** -/
theorem corner_edge_eq {r e f : Fin n} (her : e ≠ r) (hfr : f ≠ r) (he : ¬ RankParity.Indep e r)
    (hf : ¬ RankParity.Indep f r) (h : corner r e = corner r f) : e = f := by
  have h1 := (RankParity.incident_iff _ _).1 (corner_incident her he)
  have h2 := (RankParity.incident_iff _ _).1 (corner_incident hfr hf)
  have h3 := (RankParity.incident_iff _ _).1 (corner_mem r e)
  rw [← h] at h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
      | exact h1.trans h2.symm
      | exact absurd (h1.trans h3.symm) her
      | exact absurd (h2.trans h3.symm) hfr

/-- Two different edges at one vertex never end at the same corner. -/
theorem cond_pair {r k l x : Fin n} (hk : Adm r k x) (hl : Adm r l x) (hkl : k ≠ l) :
    RankParity.Indep k r ∨ RankParity.Indep l r ∨ corner r k ≠ corner r l := by
  by_cases h1 : RankParity.Indep k r
  · exact Or.inl h1
  by_cases h2 : RankParity.Indep l r
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr fun h => hkl (corner_edge_eq hk.ne hl.ne h1 h2 h))

theorem corner_tl_or_hd (r k : Fin n) :
    corner r k = RankParity.tl r ∨ corner r k = RankParity.hd r := by
  unfold corner
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem term_neg_right (P : RankParity.Pattern n) (r z w e f : Fin n) (a b : ℤ) :
    RankParity.term P r z w e f a (-b) = -RankParity.term P r z w e f a b := by
  unfold RankParity.term
  split_ifs <;> ring

/-- **Reordering the legs of `B`** negates both sides of (1). -/
theorem k2_flipB (hn : 3 ≤ n) (P : RankParity.Pattern n) {r z w e₁ e₂ f₁ f₂ : Fin n}
    (h₁ : RankParity.Incident f₁ w) (h₂ : RankParity.Incident f₂ w)
    (h : K2Eq P r z w e₁ e₂ f₂ f₁) : K2Eq P r z w e₁ e₂ f₁ f₂ := by
  unfold K2Eq at h ⊢
  rw [epsOut_eq_neg hn h₂]
  rw [epsOut_eq_neg hn h₁] at h
  simp only [term_neg_right] at h ⊢
  linarith

variable (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n) (hT : NoTriple T)

/-- The positions of the leg ends of two different edges that do not end at one corner differ. -/
theorem pos_ne_gen {r k l : Fin n} (x y : Fin n) (hkl : k ≠ l)
    (h : RankParity.Indep k r ∨ RankParity.Indep l r ∨ corner r k ≠ corner r l) :
    endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r k x) ≠
      endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r l y) := by
  by_cases hk : RankParity.Indep k r
  · exact pos_side_ne T hn hT hk hkl x y
  by_cases hl : RankParity.Indep l r
  · exact (pos_side_ne T hn hT hl hkl.symm y x).symm
  have hc := (h.resolve_left hk).resolve_left hl
  unfold RankParity.legEnd
  rw [if_neg hk, if_neg hl]
  by_cases hyk : RankParity.Incident k (RankParity.hd r) <;>
    by_cases hyl : RankParity.Incident l (RankParity.hd r) <;>
    simp only [hyk, hyl, if_true, if_false, endPos] <;> norm_num
  · exact hc (by unfold corner; rw [if_pos hyk, if_pos hyl])
  · exact hc (by unfold corner; rw [if_neg hyk, if_neg hyl])

/-- `B` with one side leg and one leg at the corner `x`, in either order. -/
theorem k2_Bx {r z w e₁ e₂ f₁ f₂ : Fin n} (H : GGCase r z w e₁ e₂ f₁ f₂)
    (hA₁ : RankParity.Indep e₁ r ∨ RankParity.Incident e₁ (RankParity.hd r))
    (hA₂ : RankParity.Indep e₂ r ∨ RankParity.Incident e₂ (RankParity.hd r))
    (hB : (RankParity.Indep f₁ r ∧ ¬ RankParity.Indep f₂ r ∧
        ¬ RankParity.Incident f₂ (RankParity.hd r)) ∨
      (RankParity.Indep f₂ r ∧ ¬ RankParity.Indep f₁ r ∧
        ¬ RankParity.Incident f₁ (RankParity.hd r))) :
    K2Eq (cyclePattern T hn hT) r z w e₁ e₂ f₁ f₂ := by
  rcases hB with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact k2_cornerB_x T hn hT H hA₁ hA₂ h1 h2 h3
  · exact k2_flipB hn _ H.hb₁.hz H.hb₂.hz
      (k2_cornerB_x T hn hT ⟨H.ha₁, H.ha₂, H.hb₂, H.hb₁, H.he, H.hf.symm, H.hzw, H.hcc⟩
        hA₁ hA₂ h1 h2 h3)

/-- `A` with one side leg and one leg at the corner `x`, in either order: the exchange of the
paths. -/
theorem k2_By {r z w e₁ e₂ f₁ f₂ : Fin n} (H : GGCase r z w e₁ e₂ f₁ f₂)
    (hB₁ : RankParity.Indep f₁ r ∨ RankParity.Incident f₁ (RankParity.hd r))
    (hB₂ : RankParity.Indep f₂ r ∨ RankParity.Incident f₂ (RankParity.hd r))
    (hA : (RankParity.Indep e₁ r ∧ ¬ RankParity.Indep e₂ r ∧
        ¬ RankParity.Incident e₂ (RankParity.hd r)) ∨
      (RankParity.Indep e₂ r ∧ ¬ RankParity.Indep e₁ r ∧
        ¬ RankParity.Incident e₁ (RankParity.hd r))) :
    K2Eq (cyclePattern T hn hT) r z w e₁ e₂ f₁ f₂ := by
  have H' : GGCase r w z f₁ f₂ e₁ e₂ := ⟨H.hb₁, H.hb₂, H.ha₁, H.ha₂, H.hf, H.he,
    fun k h h' => H.hzw k h' h, fun f e hf he => by
      rcases H.hcc e f he hf with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Ne.symm h))⟩
  have K := k2_Bx T hn hT H' hB₁ hB₂ hA
  have hfe : ∀ {e f : Fin n}, RankParity.Incident e z → RankParity.Incident f w → e ≠ f :=
    fun he hf h => H.hzw _ he (h ▸ hf)
  exact k2_swap T hn hT (pos_ne_gen T hn hT z z H.he (cond_pair H.ha₁ H.ha₂ H.he))
    (pos_ne_gen T hn hT z w (hfe H.ha₁.hz H.hb₁.hz) (H.hcc _ _ H.ha₁.hz H.hb₁.hz))
    (pos_ne_gen T hn hT z w (hfe H.ha₁.hz H.hb₂.hz) (H.hcc _ _ H.ha₁.hz H.hb₂.hz))
    (pos_ne_gen T hn hT z w (hfe H.ha₂.hz H.hb₁.hz) (H.hcc _ _ H.ha₂.hz H.hb₁.hz))
    (pos_ne_gen T hn hT z w (hfe H.ha₂.hz H.hb₂.hz) (H.hcc _ _ H.ha₂.hz H.hb₂.hz))
    (pos_ne_gen T hn hT w w H.hf (cond_pair H.hb₁ H.hb₂ H.hf)) K

theorem inc_hd {r k : Fin n} (h : corner r k ≠ RankParity.tl r) :
    RankParity.Incident k (RankParity.hd r) := by
  by_contra hy
  exact h (by unfold corner; rw [if_neg hy])

theorem corner_hd {r k : Fin n} (h : RankParity.Incident k (RankParity.hd r)) :
    corner r k = RankParity.hd r := by
  unfold corner
  rw [if_pos h]

/-- **(K2) for the drawing at every instance with `z, w` not adjacent**. -/
theorem k2_nonadj {r z w e₁ e₂ f₁ f₂ : Fin n} (hz₁ : z ≠ RankParity.tl r)
    (hz₂ : z ≠ RankParity.hd r) (hw₁ : w ≠ RankParity.tl r) (hw₂ : w ≠ RankParity.hd r)
    (he : e₁ ≠ e₂) (he₁ : RankParity.Incident e₁ z) (he₂ : RankParity.Incident e₂ z)
    (hf : f₁ ≠ f₂) (hf₁ : RankParity.Incident f₁ w) (hf₂ : RankParity.Incident f₂ w)
    (hzw : ∀ k : Fin n, RankParity.Incident k z → ¬ RankParity.Incident k w) :
    K2Eq (cyclePattern T hn hT) r z w e₁ e₂ f₁ f₂ := by
  have A₁ : Adm r e₁ z := ⟨he₁, hz₁, hz₂⟩
  have A₂ : Adm r e₂ z := ⟨he₂, hz₁, hz₂⟩
  have B₁ : Adm r f₁ w := ⟨hf₁, hw₁, hw₂⟩
  have B₂ : Adm r f₂ w := ⟨hf₂, hw₁, hw₂⟩
  have hcc : ∀ e f : Fin n, RankParity.Incident e z → RankParity.Incident f w →
      RankParity.Indep e r ∨ RankParity.Indep f r ∨ corner r e ≠ corner r f := by
    intro e f he hf
    by_cases h1 : RankParity.Indep e r
    · exact Or.inl h1
    by_cases h2 : RankParity.Indep f r
    · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr fun h => hzw e he ?_)
    rw [corner_edge_eq (Adm.ne ⟨he, hz₁, hz₂⟩) (Adm.ne ⟨hf, hw₁, hw₂⟩) h1 h2 h]
    exact hf
  have H : GGCase r z w e₁ e₂ f₁ f₂ := ⟨A₁, A₂, B₁, B₂, he, hf, hzw, hcc⟩
  by_cases hB : RankParity.Indep f₁ r ∧ RankParity.Indep f₂ r
  · exact k2_gen T hn hT ⟨A₁, A₂, hB.1, hB.2, hf₁, hf₂, he, hf, hzw⟩
  by_cases hA : RankParity.Indep e₁ r ∧ RankParity.Indep e₂ r
  · exact k2_swapB T hn hT ⟨B₁, B₂, hA.1, hA.2, he₁, he₂, hf, he, fun k h h' => hzw k h' h⟩
  have hl := tl_ne_hd hn r
  -- the corners met by the two paths
  have key : ∀ e f, RankParity.Incident e z → RankParity.Incident f w →
      ¬ RankParity.Indep e r → ¬ RankParity.Indep f r → corner r e ≠ corner r f :=
    fun e f he hf h1 h2 => ((hcc e f he hf).resolve_left h1).resolve_left h2
  have three : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      (a = RankParity.tl r ∨ a = RankParity.hd r) → (b = RankParity.tl r ∨ b = RankParity.hd r) →
      (c = RankParity.tl r ∨ c = RankParity.hd r) → False := by
    intro a b c hab hac hbc ha hb hc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      first
        | exact hab (ha.trans hb.symm)
        | exact hac (ha.trans hc.symm)
        | exact hbc (hb.trans hc.symm)
  obtain ⟨ec, hec, hecz⟩ : ∃ e, ¬ RankParity.Indep e r ∧ RankParity.Incident e z := by
    rcases not_and_or.1 hA with h | h
    · exact ⟨e₁, h, he₁⟩
    · exact ⟨e₂, h, he₂⟩
  obtain ⟨fc, hfc, hfcw⟩ : ∃ f, ¬ RankParity.Indep f r ∧ RankParity.Incident f w := by
    rcases not_and_or.1 hB with h | h
    · exact ⟨f₁, h, hf₁⟩
    · exact ⟨f₂, h, hf₂⟩
  have kc := key ec fc hecz hfcw hec hfc
  -- the other leg of each path is a side leg
  have sideB : RankParity.Indep f₁ r ∨ RankParity.Indep f₂ r := by
    by_contra h
    rcases not_or.1 h with ⟨h1, h2⟩
    exact three (corner r ec) (corner r f₁) (corner r f₂) (key ec f₁ hecz hf₁ hec h1)
      (key ec f₂ hecz hf₂ hec h2) (fun h => hf (corner_edge_eq B₁.ne B₂.ne h1 h2 h))
      (corner_tl_or_hd r ec) (corner_tl_or_hd r f₁) (corner_tl_or_hd r f₂)
  have sideA : RankParity.Indep e₁ r ∨ RankParity.Indep e₂ r := by
    by_contra h
    rcases not_or.1 h with ⟨h1, h2⟩
    exact three (corner r fc) (corner r e₁) (corner r e₂)
      (fun h => key e₁ fc he₁ hfcw h1 hfc h.symm) (fun h => key e₂ fc he₂ hfcw h2 hfc h.symm)
      (fun h => he (corner_edge_eq A₁.ne A₂.ne h1 h2 h))
      (corner_tl_or_hd r fc) (corner_tl_or_hd r e₁) (corner_tl_or_hd r e₂)
  -- every corner leg of B is at the corner of fc, every corner leg of A at the corner of ec
  have cB : ∀ f, RankParity.Incident f w → ¬ RankParity.Indep f r → corner r f = corner r fc :=
    fun f hfw h => by
      by_contra hne
      exact three (corner r ec) (corner r f) (corner r fc) (key ec f hecz hfw hec h) kc hne
        (corner_tl_or_hd r ec) (corner_tl_or_hd r f) (corner_tl_or_hd r fc)
  have cA : ∀ e, RankParity.Incident e z → ¬ RankParity.Indep e r → corner r e = corner r ec :=
    fun e hez h => by
      by_contra hne
      exact three (corner r fc) (corner r e) (corner r ec)
        (fun h' => key e fc hez hfcw h hfc h'.symm) (fun h' => kc h'.symm) hne
        (corner_tl_or_hd r fc) (corner_tl_or_hd r e) (corner_tl_or_hd r ec)
  rcases corner_tl_or_hd r fc with hx | hy
  · -- B at the corner x, A at the corner y
    have hy : corner r ec = RankParity.hd r :=
      (corner_tl_or_hd r ec).resolve_left fun h => kc (h.trans hx.symm)
    have hAi : ∀ e, RankParity.Incident e z →
        RankParity.Indep e r ∨ RankParity.Incident e (RankParity.hd r) := fun e hez => by
      by_cases h : RankParity.Indep e r
      · exact Or.inl h
      · exact Or.inr (inc_hd (by rw [cA e hez h, hy]; exact hl.symm))
    have hnx : ∀ f, RankParity.Incident f w → ¬ RankParity.Indep f r →
        ¬ RankParity.Incident f (RankParity.hd r) := fun f hfw h hy' => by
      have := (corner_hd hy').symm.trans (cB f hfw h)
      exact hl (hx.symm.trans this.symm)
    refine k2_Bx T hn hT H (hAi e₁ he₁) (hAi e₂ he₂) ?_
    rcases sideB with h | h
    · exact Or.inl ⟨h, (not_and.1 hB) h, hnx f₂ hf₂ ((not_and.1 hB) h)⟩
    · have h1 : ¬ RankParity.Indep f₁ r := fun h1 => hB ⟨h1, h⟩
      exact Or.inr ⟨h, h1, hnx f₁ hf₁ h1⟩
  · -- B at the corner y, A at the corner x
    have hx : corner r ec = RankParity.tl r :=
      (corner_tl_or_hd r ec).resolve_right fun h => kc (h.trans hy.symm)
    have hBi : ∀ f, RankParity.Incident f w →
        RankParity.Indep f r ∨ RankParity.Incident f (RankParity.hd r) := fun f hfw => by
      by_cases h : RankParity.Indep f r
      · exact Or.inl h
      · exact Or.inr (inc_hd (by rw [cB f hfw h, hy]; exact hl.symm))
    have hnx : ∀ e, RankParity.Incident e z → ¬ RankParity.Indep e r →
        ¬ RankParity.Incident e (RankParity.hd r) := fun e hez h hy' => by
      have := (corner_hd hy').symm.trans (cA e hez h)
      exact hl (hx.symm.trans this.symm)
    refine k2_By T hn hT H (hBi f₁ hf₁) (hBi f₂ hf₂) ?_
    rcases sideA with h | h
    · exact Or.inl ⟨h, (not_and.1 hA) h, hnx e₂ he₂ ((not_and.1 hA) h)⟩
    · have h1 : ¬ RankParity.Indep e₁ r := fun h1 => hA ⟨h1, h⟩
      exact Or.inr ⟨h, h1, hnx e₁ he₁ h1⟩

end ConwayThrackle.Draw
