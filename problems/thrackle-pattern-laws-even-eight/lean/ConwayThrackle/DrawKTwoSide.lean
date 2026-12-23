import ConwayThrackle.DrawPack
import ConwayThrackle.DrawEndOrder
import CurveIndex.KTwo

/-!
Filković (arXiv:2612.01414v1), condition (K), (K2), equation (1), proved for the pattern
`cyclePattern T` of a thrackled cycle `Cₙ` without triple points, for every instance `(r; z, w; e₁,
e₂; f₁, f₂)` of the side class (`SideCase`: the four edges independent of `r`, no edge joining `z`
and `w`): `k2_side`. The left-hand side is the signed crossing count of `pack_sides` (J4d), the
curve theorem is `k2_hat_sides` (`CurveIndex.KTwo`), and the right-hand side is read in Definition
2.4's cyclic order by `between_cyclePattern` and `endPos_legEnd`.
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

theorem cycInd_zero_or_one (p q x : ℝ) : cycInd p q x = 0 ∨ cycInd p q x = 1 := by
  unfold cycInd
  split_ifs <;> simp

theorem ite_eq_cycInd {b : Bool} {c : ℤ} (hc : c = 0 ∨ c = 1) (h : b = true ↔ c = 1) :
    (if b = true then (1 : ℤ) else 0) = c := by
  by_cases hb : b = true
  · rw [if_pos hb]
    exact (h.1 hb).symm
  · rw [if_neg hb]
    rcases hc with hc | hc
    · exact hc.symm
    · exact absurd (h.2 hc) hb

variable {n : ℕ} (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n) (hT : NoTriple T)

/-- **(K2) for the drawing, side class**. -/
theorem k2_side {r z w e₁ e₂ f₁ f₂ : Fin n} (H : SideCase r z w e₁ e₂ f₁ f₂) :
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
  obtain ⟨S, τ, v, w', hS, hmeet, hcross, hsum⟩ := pack_sides T hn hT H
  have hbo : ∀ {k x : Fin n}, RankParity.Indep k r → bz k x ≠ oparam T hn k r :=
    fun h => sub_ne_zero.1 (bz_sub_ne T hn h)
  have hfe : ∀ {f e : Fin n}, RankParity.Incident f w → RankParity.Incident e z → f ≠ e :=
    fun hf he h => H.hzw _ (h ▸ he) hf
  have hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      subarc (leg T hn r e₂ (bz e₂ z)) 1 0 t = cwalk T hn r s → t = 1 := by
    intro t ht s hs h
    have := leg_meet T hn H.he₂ (bz_mem e₂ z) (hbo H.he₂) _
      (subarc_param_mem ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ ht) s hs h
    linarith
  have K := k2_hat_sides (σ := pth T hn r f₁ f₂ w) (continuousOn_leg T hn r e₁ _)
    (continuousOn_subarc (continuousOn_leg T hn r e₂ _) ⟨zero_le_one, le_rfl⟩
      ⟨le_rfl, zero_le_one⟩)
    (contDiff_cwalk T hn r) (cwalk_injOn T hn r) (fun s hs => deriv_cwalk_ne T hn r hs)
    (oparam_ne T hn hT (indep_swap H.he₁) (indep_swap H.he₂) H.he)
    (leg_zero T hn H.he₁ _) (leg_one_eq T hn H.hz₁ H.hz₂)
    (by rw [subarc_one]; exact leg_zero T hn H.he₂ _)
    (leg_meet T hn H.he₁ (bz_mem e₁ z) (hbo H.he₁)) hm₂
    (leg_endPos T hn H.he₁ (hbo H.he₁)) (endPos_rev (leg_endPos T hn H.he₂ (hbo H.he₂)))
    (continuousOn_pth T hn H.hw₁ H.hw₂)
    (oparam_spec T hn (indep_swap H.hf₁)).1 (oparam_spec T hn (indep_swap H.hf₂)).1
    ⟨oparam_ne T hn hT (indep_swap H.hf₁) (indep_swap H.he₁) (hfe H.hw₁ H.hz₁),
      oparam_ne T hn hT (indep_swap H.hf₁) (indep_swap H.he₂) (hfe H.hw₁ H.hz₂)⟩
    ⟨oparam_ne T hn hT (indep_swap H.hf₂) (indep_swap H.he₁) (hfe H.hw₂ H.hz₁),
      oparam_ne T hn hT (indep_swap H.hf₂) (indep_swap H.he₂) (hfe H.hw₂ H.hz₂)⟩
    (pth_zero T hn H.hf₁ f₂ w) (pth_one T hn H.hf₂ f₁ w)
    (endPos_join_left (leg_endPos T hn H.hf₁ (hbo H.hf₁)))
    (endPos_join_right (endPos_rev (leg_endPos T hn H.hf₂ (hbo H.hf₂)))) S hS hmeet hcross
  rw [← hsum, K]
  have hpy : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hpx : (7 / 2 : ℝ) ∈ Ioo (3 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have J := fun (X : RankParity.LegEnd n) (hX : SideOK r X) =>
    between_cyclePattern T hn hT hpy hpx hX (sideOK_legEnd (cyclePattern T hn hT) r e₁ z)
      (sideOK_legEnd (cyclePattern T hn hT) r e₂ z)
  rw [endPos_legEnd T hn hT H.he₁, endPos_legEnd T hn hT H.he₂] at J
  have J1 := J _ (sideOK_legEnd (cyclePattern T hn hT) r f₁ w)
  have J2 := J _ (sideOK_legEnd (cyclePattern T hn hT) r f₂ w)
  rw [endPos_legEnd T hn hT H.hf₁] at J1
  rw [endPos_legEnd T hn hT H.hf₂] at J2
  rw [ite_eq_cycInd (cycInd_zero_or_one _ _ _) J1, ite_eq_cycInd (cycInd_zero_or_one _ _ _) J2]
  rfl

end ConwayThrackle.Draw
