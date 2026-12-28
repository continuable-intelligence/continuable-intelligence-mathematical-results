import ConwayThrackle.EightCupCross

set_option autoImplicit false

/-!
# Two orders of the edges of a cycle, and the two-station form of the figure-eight question

**Two orders of the edges of `C_n`** (`orders_flip_false`). For `n ≥ 5` there are no two strict
linear orders on the edges of `C_n` that agree on two different edges exactly when the edges are
adjacent. Let `e` be the first edge of the first order. Its neighbours `e⁻`, `e⁺` follow it in
both orders; the edges `e⁻⁻`, `e⁺⁺` follow it in the first order and, being independent of it,
precede it in the second. If `e⁻` precedes `e⁺` in the first order, then `e⁻⁻` precedes `e⁻` in
the second order, hence in the first, hence `e⁻⁻` precedes `e⁺` in both orders, although the two
are independent. The other case is the mirror with `e⁺⁺`. In graph terms: the complement of
`C_n` is not the inversion graph of a permutation.

**Two stations of the figure-eight** (`StationFlip`, `not_stationFlip`). Two A-edges off the hub
cross every B-edge, and their orders on the B-edges never differ exactly on the independent pairs
of B-edges: every pattern, every `m ≥ 3`, `n ≥ 5`, no condition (K).

**The figure-eight question from two stations** (`eightQuestion_of_stationFlip`). If every
(K)-pattern on `C_{2p} ∨ C_{2q}` (`2q ≥ 5`) has two A-edges off the hub whose orders on the
B-edges differ exactly on the independent pairs, then `EightQuestion p q`.

decide sites: none (no `decide` tactic in this module).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv nxt_val prv_val)

section Orders

variable {n : ℕ}

/-- Two edges of `C_n` are independent, in values. -/
theorem indep_iff_val (a b : Fin n) :
    RankParity.Indep a b ↔
      (a.val ≠ b.val ∧ a.val ≠ (nxt b).val ∧ (nxt a).val ≠ b.val ∧
        (nxt a).val ≠ (nxt b).val) := by
  simp only [RankParity.Indep, RankParity.tl, RankParity.hd, ne_eq, Fin.ext_iff]
  tauto

/-- The edges around an edge `e` of `C_n`, `n ≥ 5`: with `p = prv e`, `s = nxt e`,
`pp = prv p`, `ss = nxt s`, the edges `e, p, s` are different, `pp ≠ p`, `ss ≠ s`, and the pairs
`(e, pp)`, `(e, ss)`, `(pp, s)`, `(ss, p)` are independent. -/
theorem five_edges (hn : 5 ≤ n) (e : Fin n) :
    e ≠ prv e ∧ e ≠ nxt e ∧ prv e ≠ nxt e ∧
    RankParity.Indep e (prv (prv e)) ∧ RankParity.Indep e (nxt (nxt e)) ∧
    prv (prv e) ≠ prv e ∧ nxt (nxt e) ≠ nxt e ∧
    RankParity.Indep (prv (prv e)) (nxt e) ∧ RankParity.Indep (nxt (nxt e)) (prv e) := by
  have h1 := prv_val e
  have h2 := prv_val (prv e)
  have h3 := nxt_val e
  have h4 := nxt_val (nxt e)
  have h5 := nxt_val (nxt (nxt e))
  have v6 : (nxt (prv e)).val = e.val := by rw [nxt_prv]
  have v7 : (nxt (prv (prv e))).val = (prv e).val := by rw [nxt_prv]
  have he := e.isLt
  simp only [indep_iff_val, ne_eq, Fin.ext_iff]
  split_ifs at h1 h2 h3 h4 h5 <;> omega

/-- An edge `e` of `C_n` and its neighbours: `(e, prv e)`, `(e, nxt e)`, `(prv (prv e), prv e)`
and `(nxt (nxt e), nxt e)` share a vertex. -/
theorem adj_edges (e : Fin n) :
    ¬ RankParity.Indep e (prv e) ∧ ¬ RankParity.Indep e (nxt e) ∧
    ¬ RankParity.Indep (prv (prv e)) (prv e) ∧ ¬ RankParity.Indep (nxt (nxt e)) (nxt e) :=
  ⟨fun h => h.2.2.1 (nxt_prv e).symm, fun h => h.2.2.2.1 rfl,
    fun h => h.2.2.2.1 (nxt_prv (prv e)), fun h => h.2.2.1 rfl⟩

/-- **Two orders of the edges of a cycle.** For `n ≥ 5` there are no two strict linear orders on
the edges of `C_n` that agree on two different edges exactly when the edges are adjacent. -/
theorem orders_flip_false (hn : 5 ≤ n) (lt₁ lt₂ : Fin n → Fin n → Bool)
    (irr₁ : ∀ a, lt₁ a a = false)
    (tr₁ : ∀ a b c, lt₁ a b = true → lt₁ b c = true → lt₁ a c = true)
    (tot₁ : ∀ a b, a ≠ b → lt₁ a b = true ∨ lt₁ b a = true)
    (tr₂ : ∀ a b c, lt₂ a b = true → lt₂ b c = true → lt₂ a c = true)
    (tot₂ : ∀ a b, a ≠ b → lt₂ a b = true ∨ lt₂ b a = true)
    (hflip : ∀ a b, a ≠ b → (lt₁ a b = lt₂ a b ↔ ¬ RankParity.Indep a b)) : False := by
  have wf : WellFounded (fun a b : Fin n => lt₁ a b = true) :=
    @Finite.wellFounded_of_trans_of_irrefl _ _ (fun a b : Fin n => lt₁ a b = true) ⟨tr₁⟩
      ⟨fun a h => by rw [irr₁] at h; exact Bool.false_ne_true h⟩
  obtain ⟨e, -, hmin⟩ := wf.has_min Set.univ ⟨⟨0, by omega⟩, trivial⟩
  have first : ∀ j, e ≠ j → lt₁ e j = true := fun j hj =>
    (tot₁ e j hj).resolve_right (hmin j trivial)
  have keep : ∀ a b, a ≠ b → ¬ RankParity.Indep a b → lt₁ a b = lt₂ a b :=
    fun a b hab hI => (hflip a b hab).mpr hI
  have turn : ∀ a b, a ≠ b → RankParity.Indep a b → lt₁ a b = true → lt₂ b a = true := by
    intro a b hab hI h1
    refine (tot₂ a b hab).resolve_left (fun h2 => ?_)
    exact (hflip a b hab).mp (by rw [h1, h2]) hI
  obtain ⟨np, ns, nps, ipp, iss, npp, nss, ipps, issp⟩ := five_edges hn e
  obtain ⟨ap, as, app, ass⟩ := adj_edges e
  have e_p : lt₂ e (prv e) = true := by rw [← keep _ _ np ap]; exact first _ np
  have e_s : lt₂ e (nxt e) = true := by rw [← keep _ _ ns as]; exact first _ ns
  have pp_e : lt₂ (prv (prv e)) e = true := turn _ _ ipp.1 ipp (first _ ipp.1)
  have ss_e : lt₂ (nxt (nxt e)) e = true := turn _ _ iss.1 iss (first _ iss.1)
  cases hps : lt₁ (prv e) (nxt e)
  · have hsp : lt₁ (nxt e) (prv e) = true := by
      rcases tot₁ _ _ nps with h | h
      · rw [hps] at h; exact absurd h Bool.false_ne_true
      · exact h
    have h2 : lt₂ (nxt (nxt e)) (nxt e) = true := tr₂ _ _ _ ss_e e_s
    have h1 : lt₁ (nxt (nxt e)) (nxt e) = true := by rw [keep _ _ nss ass]; exact h2
    have k1 : lt₁ (nxt (nxt e)) (prv e) = true := tr₁ _ _ _ h1 hsp
    have k2 : lt₂ (nxt (nxt e)) (prv e) = true := tr₂ _ _ _ ss_e e_p
    exact (hflip _ _ issp.1).mp (by rw [k1, k2]) issp
  · have h2 : lt₂ (prv (prv e)) (prv e) = true := tr₂ _ _ _ pp_e e_p
    have h1 : lt₁ (prv (prv e)) (prv e) = true := by rw [keep _ _ npp app]; exact h2
    have k1 : lt₁ (prv (prv e)) (nxt e) = true := tr₁ _ _ _ h1 hps
    have k2 : lt₂ (prv (prv e)) (nxt e) = true := tr₂ _ _ _ pp_e e_s
    exact (hflip _ _ ipps.1).mp (by rw [k1, k2]) ipps

end Orders

variable {m n : ℕ}

/-- The orders of the A-edges `A_x` and `A_y` on the B-edges differ exactly on the independent
pairs of B-edges. -/
def StationFlip {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x y : Fin m) : Prop :=
  ∀ a b : Fin n, a ≠ b →
    (P.lt (.inl x) (.inr a) (.inr b) = P.lt (.inl y) (.inr a) (.inr b) ↔
      ¬ (eight hm hn).Indep (.inr a) (.inr b))

/-- **No two stations flip exactly the independent pairs.** For every pattern on `C_m ∨ C_n`
(`n ≥ 5`) and every two A-edges `A_x`, `A_y` off the hub, the orders of `A_x` and `A_y` on the
B-edges do not differ exactly on the independent pairs of B-edges. -/
theorem not_stationFlip (hm : 3 ≤ m) (hn : 3 ≤ n) (h5 : 5 ≤ n) (P : Pattern (eight hm hn))
    (x y : Fin m) (hx : ¬ AtHub x) (hy : ¬ AtHub y) : ¬ StationFlip P x y := by
  intro hF
  have ix : ∀ a : Fin n, (eight hm hn).Indep (.inl x) (.inr a) := fun a =>
    (indep_lr x a).mpr (fun h => hx h.1)
  have iy : ∀ a : Fin n, (eight hm hn).Indep (.inl y) (.inr a) := fun a =>
    (indep_lr y a).mpr (fun h => hy h.1)
  have ne : ∀ a b : Fin n, a ≠ b → (Sum.inr a : Fin m ⊕ Fin n) ≠ .inr b := fun a b h e =>
    h (Sum.inr.inj e)
  exact orders_flip_false h5 (fun a b => P.lt (.inl x) (.inr a) (.inr b))
    (fun a b => P.lt (.inl y) (.inr a) (.inr b))
    (fun a => P.lt_irrefl _ _)
    (fun a b c => P.lt_trans _ _ _ _)
    (fun a b hab => P.lt_total _ _ _ (ix a) (ix b) (ne a b hab))
    (fun a b c => P.lt_trans _ _ _ _)
    (fun a b hab => P.lt_total _ _ _ (iy a) (iy b) (ne a b hab))
    (fun a b hab => (hF a b hab).trans (not_congr (indep_rr a b)))

/-- **The figure-eight question from two stations.** If every (K)-pattern on `C_{2p} ∨ C_{2q}`
(`2q ≥ 5`) has two A-edges off the hub whose orders on the B-edges differ exactly on the
independent pairs of B-edges, then `EightQuestion p q`: no pattern with (T) and (K). -/
theorem eightQuestion_of_stationFlip (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q)
    (hq5 : 5 ≤ 2 * q)
    (h : ∀ P : Pattern (eight hp hq), CondK P →
      ∃ x y : Fin (2 * p), ¬ AtHub x ∧ ¬ AtHub y ∧ StationFlip P x y) :
    EightQuestion p q hp hq := by
  apply eightQuestion_of_noK
  rintro ⟨P, hK⟩
  obtain ⟨x, y, hx, hy, hF⟩ := h P hK
  exact not_stationFlip hp hq hq5 P x y hx hy hF

end ConwayThrackle.Gen.EightHub
