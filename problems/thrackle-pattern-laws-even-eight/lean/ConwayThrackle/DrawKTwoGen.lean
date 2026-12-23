import ConwayThrackle.DrawCornerPack
import ConwayThrackle.DrawKTwoSide

/-!
Filković (arXiv:2612.01414v1), condition (K), (K2), equation (1), proved for the pattern
`cyclePattern T` of a thrackled cycle `Cₙ` without triple points, for every instance `(r; z, w; e₁,
e₂; f₁, f₂)` of `GCase`: the legs of `A` of any class (an edge of `A` may end at a corner of the
cut), the edges of `B` independent of `r`, no edge joining `z` and `w` (`k2_gen`). The left-hand
side is the signed crossing count of `gpack`, the curve theorem is `k2_hat_sides`
(`CurveIndex.KTwo`, any `EndPos` of `A`; a corner end is the case `s = 1`, position `3/2`, or `s =
0`, position `7/2`), and the right-hand side is read in Definition 2.4's cyclic order by
`between_cyclePattern`.

* `gleg_endPos`, `gleg_meet`, `sfoot_ne`, `oparam_ne_sfoot`, `continuousOn_gleg`, `gleg_one_eq`: the
  contract of `k2_hat_sides` for the legs of `A`;
* `k2_gen`: equation (1) for every instance of `GCase`.
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

variable {n : ℕ} (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

theorem continuousOn_gleg (r k : Fin n) (b : ℝ) : ContinuousOn (gleg T hn r k b) (Icc 0 1) := by
  have hc := (contDiff_cwalk T hn k).continuous
  have hl : Continuous fun u : ℝ => foot T hn r k + u * (b - foot T hn r k) := by fun_prop
  exact (hc.comp hl).continuousOn

theorem gleg_one_eq {r a₁ a₂ x : Fin n} (h₁ : RankParity.Incident a₁ x)
    (h₂ : RankParity.Incident a₂ x) :
    gleg T hn r a₁ (bz a₁ x) 1 = subarc (gleg T hn r a₂ (bz a₂ x)) 1 0 0 := by
  rw [subarc_zero]
  unfold gleg
  rw [subarc_one, subarc_one, cwalk_bz T hn h₁, cwalk_bz T hn h₂]

/-- **A leg of any class meets the cut edge only at its start.** -/
theorem gleg_meet {r k z : Fin n} (H : Adm r k z) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, gleg T hn r k (bz k z) t = cwalk T hn r s →
      t = 0 := by
  by_cases h : RankParity.Indep k r
  · rw [gleg_of_indep T hn h]
    exact leg_meet T hn h (bz_mem k z) (sub_ne_zero.1 (bz_sub_ne T hn h))
  · intro t ht s hs he
    have hc := corner_incident H.ne h
    have hp := subarc_param_mem (foot_mem T hn r k) (bz_mem k z) ht
    unfold gleg subarc cwalk at he
    have hw := walk_meet_adj T hn H.ne ((mem_cedge hn).2 hc) ((mem_cedge hn).2 (corner_mem r k))
      hp hs (toC.injective he)
    rw [← walk_bz T hn hc] at hw
    have hq := walk_injOn T hn k hp (bz_mem k _) hw
    rw [foot_of_not T hn h] at hq
    have hne := gbz_ne T hn H
    rw [foot_of_not T hn h] at hne
    have h0 : t * (bz k z - bz k (corner r k)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact h0
    · exact absurd h0 hne

/-- **The end position of a leg of any class** (`EndPos` of `k2_hat_sides`): a side end at
`kpos (oparam r e) (legSide …)` (`leg_endPos`), a corner end at `3/2` (corner `y`, `s = 1`) or
`7/2` (corner `x`, `s = 0`); in each case the position `endPos` of the leg end of
Definition 2.4. -/
theorem gleg_endPos (hT : NoTriple T) (r e z : Fin n) :
    EndPos (cwalk T hn r) (gleg T hn r e (bz e z)) 0 1 (sfoot T hn r e)
      (endPos T hn r (3 / 2) (7 / 2) (RankParity.legEnd (cyclePattern T hn hT) r e z)) := by
  by_cases h : RankParity.Indep e r
  · rw [endPos_legEnd T hn hT h, gleg_of_indep T hn h]
    unfold sfoot
    rw [if_pos h]
    exact leg_endPos T hn h (sub_ne_zero.1 (bz_sub_ne T hn h))
  · have hl : RankParity.legEnd (cyclePattern T hn hT) r e z =
        if RankParity.Incident e (RankParity.hd r) then .cornerY e else .cornerX e := by
      unfold RankParity.legEnd
      rw [if_neg h]
    unfold sfoot corner
    rw [if_neg h, hl]
    by_cases hy : RankParity.Incident e (RankParity.hd r)
    · rw [if_pos hy, if_pos hy]
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [bz, if_neg (tl_ne_hd hn r).symm]
      · simp only [endPos]
        constructor <;> norm_num
    · rw [if_neg hy, if_neg hy]
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [bz, if_pos rfl]
      · simp only [endPos]
        constructor <;> norm_num

include hn in
/-- Two edges with the same two different ends are equal. -/
theorem edge_eq_of_ends {e₁ e₂ c z : Fin n} (hcz : c ≠ z) (h₁ : RankParity.Incident e₁ c)
    (h₁' : RankParity.Incident e₁ z) (h₂ : RankParity.Incident e₂ c)
    (h₂' : RankParity.Incident e₂ z) : e₁ = e₂ :=
  cedge_injective hn (Subtype.ext (Sym2.eq_of_ne_mem hcz ((mem_cedge hn).2 h₁)
    ((mem_cedge hn).2 h₁') ((mem_cedge hn).2 h₂) ((mem_cedge hn).2 h₂')))

/-- The feet of the two legs at `z` are different points of the cut arc. -/
theorem sfoot_ne (hT : NoTriple T) {r e₁ e₂ z : Fin n} (H₁ : Adm r e₁ z) (H₂ : Adm r e₂ z)
    (he : e₁ ≠ e₂) : sfoot T hn r e₁ ≠ sfoot T hn r e₂ := by
  by_cases h₁ : RankParity.Indep e₁ r <;> by_cases h₂ : RankParity.Indep e₂ r <;>
    unfold sfoot <;> simp only [h₁, h₂, if_true, if_false]
  · exact oparam_ne T hn hT (indep_swap h₁) (indep_swap h₂) he
  · have ho := (oparam_spec T hn (indep_swap h₁)).1
    unfold bz
    split_ifs <;> intro e <;> linarith [ho.1, ho.2]
  · have ho := (oparam_spec T hn (indep_swap h₂)).1
    unfold bz
    split_ifs <;> intro e <;> linarith [ho.1, ho.2]
  · intro hb
    have hc₁ := corner_incident H₁.ne h₁
    have hc₂ := corner_incident H₂.ne h₂
    have hcc : corner r e₁ = corner r e₂ := by
      by_contra hcc
      have hr := tl_ne_hd hn r
      rcases corner_mem r e₁ with a | a <;> rcases corner_mem r e₂ with b | b
      · exact hcc (a.trans b.symm)
      · rw [a, b, bz, bz, if_pos rfl, if_neg hr.symm] at hb
        norm_num at hb
      · rw [a, b, bz, bz, if_pos rfl, if_neg hr.symm] at hb
        norm_num at hb
      · exact hcc (a.trans b.symm)
    exact he (edge_eq_of_ends hn (corner_ne H₁) hc₁ H₁.hz (hcc ▸ hc₂) H₂.hz)

/-- The foot of a side leg of `B` is not a foot of a leg of `A` (different edges). -/
theorem oparam_ne_sfoot (hT : NoTriple T) {r e f : Fin n} (hf : RankParity.Indep f r)
    (hfe : f ≠ e) : oparam T hn r f ≠ sfoot T hn r e := by
  have ho := (oparam_spec T hn (indep_swap hf)).1
  by_cases h : RankParity.Indep e r
  · unfold sfoot
    rw [if_pos h]
    exact oparam_ne T hn hT (indep_swap hf) (indep_swap h) hfe
  · unfold sfoot
    rw [if_neg h]
    unfold bz
    split_ifs <;> intro e <;> linarith [ho.1, ho.2]

variable (hT : NoTriple T)

/-- **(K2) for the drawing, `A` of any class**. -/
theorem k2_gen {r z w e₁ e₂ f₁ f₂ : Fin n} (H : GCase r z w e₁ e₂ f₁ f₂) :
    RankParity.term (cyclePattern T hn hT) r z w e₁ f₁ (RankParity.epsIn e₁ z)
          (RankParity.epsIn f₁ w)
        + RankParity.term (cyclePattern T hn hT) r z w e₁ f₂ (RankParity.epsIn e₁ z)
          (RankParity.epsOut f₂ w)
        + RankParity.term (cyclePattern T hn hT) r z w e₂ f₁ (RankParity.epsOut e₂ z)
          (RankParity.epsIn f₁ w)
        + RankParity.term (cyclePattern T hn hT) r z w e₂ f₂ (RankParity.epsOut e₂ z)
          (RankParity.epsOut f₂ w)
      = (if RankParity.between (cyclePattern T hn hT) r
            (RankParity.legEnd (cyclePattern T hn hT) r f₁ w)
            (RankParity.legEnd (cyclePattern T hn hT) r e₁ z)
            (RankParity.legEnd (cyclePattern T hn hT) r e₂ z) then 1 else 0)
        - (if RankParity.between (cyclePattern T hn hT) r
            (RankParity.legEnd (cyclePattern T hn hT) r f₂ w)
            (RankParity.legEnd (cyclePattern T hn hT) r e₁ z)
            (RankParity.legEnd (cyclePattern T hn hT) r e₂ z) then 1 else 0) := by
  obtain ⟨S, τ, v, w', hS, hmeet, hcross, hsum⟩ := gpack T hn hT H
  have hbo : ∀ {k x : Fin n}, RankParity.Indep k r → bz k x ≠ oparam T hn k r :=
    fun h => sub_ne_zero.1 (bz_sub_ne T hn h)
  have hfe : ∀ {f e : Fin n}, RankParity.Incident f w → RankParity.Incident e z → f ≠ e :=
    fun hf he h => H.hzw _ (h ▸ he) hf
  have hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      subarc (gleg T hn r e₂ (bz e₂ z)) 1 0 t = cwalk T hn r s → t = 1 := by
    intro t ht s hs h
    have := gleg_meet T hn H.ha₂ _
      (subarc_param_mem ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ ht) s hs h
    linarith
  have K := k2_hat_sides (σ := pth T hn r f₁ f₂ w) (continuousOn_gleg T hn r e₁ _)
    (continuousOn_subarc (continuousOn_gleg T hn r e₂ _) ⟨zero_le_one, le_rfl⟩
      ⟨le_rfl, zero_le_one⟩)
    (contDiff_cwalk T hn r) (cwalk_injOn T hn r) (fun s hs => deriv_cwalk_ne T hn r hs)
    (sfoot_ne T hn hT H.ha₁ H.ha₂ H.he)
    (gleg_zero T hn H.ha₁ _) (gleg_one_eq T hn H.ha₁.hz H.ha₂.hz)
    (by rw [subarc_one]; exact gleg_zero T hn H.ha₂ _)
    (gleg_meet T hn H.ha₁) hm₂
    (gleg_endPos T hn hT r e₁ z) (endPos_rev (gleg_endPos T hn hT r e₂ z))
    (continuousOn_pth T hn H.hw₁ H.hw₂)
    (oparam_spec T hn (indep_swap H.hf₁)).1 (oparam_spec T hn (indep_swap H.hf₂)).1
    ⟨oparam_ne_sfoot T hn hT H.hf₁ (hfe H.hw₁ H.ha₁.hz),
      oparam_ne_sfoot T hn hT H.hf₁ (hfe H.hw₁ H.ha₂.hz)⟩
    ⟨oparam_ne_sfoot T hn hT H.hf₂ (hfe H.hw₂ H.ha₁.hz),
      oparam_ne_sfoot T hn hT H.hf₂ (hfe H.hw₂ H.ha₂.hz)⟩
    (pth_zero T hn H.hf₁ f₂ w) (pth_one T hn H.hf₂ f₁ w)
    (endPos_join_left (leg_endPos T hn H.hf₁ (hbo H.hf₁)))
    (endPos_join_right (endPos_rev (leg_endPos T hn H.hf₂ (hbo H.hf₂)))) S hS hmeet hcross
  rw [← hsum, K]
  have hpy : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hpx : (7 / 2 : ℝ) ∈ Ioo (3 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have J := fun (X : RankParity.LegEnd n) (hX : SideOK r X) =>
    between_cyclePattern T hn hT hpy hpx hX (sideOK_legEnd (cyclePattern T hn hT) r e₁ z)
      (sideOK_legEnd (cyclePattern T hn hT) r e₂ z)
  have J1 := J _ (sideOK_legEnd (cyclePattern T hn hT) r f₁ w)
  have J2 := J _ (sideOK_legEnd (cyclePattern T hn hT) r f₂ w)
  rw [endPos_legEnd T hn hT H.hf₁] at J1
  rw [endPos_legEnd T hn hT H.hf₂] at J2
  rw [ite_eq_cycInd (cycInd_zero_or_one _ _ _) J1, ite_eq_cycInd (cycInd_zero_or_one _ _ _) J2]
  rfl

end ConwayThrackle.Draw
