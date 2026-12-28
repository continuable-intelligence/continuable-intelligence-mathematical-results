import ConwayThrackle.EightStationFlip
import ConwayThrackle.EightMirLaw

set_option autoImplicit false

/-!
# Two stations on a class of patterns, and the window of five edges

**Four points of two orders** (`four_points_false`). Let `e` precede `p`, `s`, `t` in a
transitive order `<₁` with `p <₁ s`, and let `<₂` be transitive and total on `e, t`. Then the
two orders do not agree on `(e, p)`, `(e, s)`, `(t, p)` while disagreeing on `(e, t)` and
`(t, s)`: the disagreement on `(e, t)` gives `t <₂ e`, hence `t <₂ p` and `t <₂ s`; the
agreement on `(t, p)` gives `t <₁ p <₁ s`; so the orders agree on `(t, s)`.

**The window of an edge of a cycle** (`FlipWindow`, `flipWindow_false`). For an edge `e` of
`C_n` with `p = prv e`, `s = nxt e`, `pp = prv p`, `ss = nxt s`: agreement of two orders on
`(e, p)` and `(e, s)`; if `p <₁ s`, agreement on `(pp, p)` and disagreement on `(e, pp)` and
`(pp, s)`; if `s <₁ p`, the mirror with `ss`. If `e` precedes `p`, `s`, `pp`, `ss` in `<₁`,
no window holds.

**Two stations** (`StationWindow`, `stationWindow_of_stationFlip`, `exists_first`,
`not_stationWindow`). On `C_m ∨ C_n` (`n ≥ 5`), for the orders of two A-edges off the hub on the
B-edges: two stations that differ exactly on the independent pairs have the window at every
B-edge; a station off the hub has a first B-edge, and there no window holds.

**Classes** (`stationFlip_class_iff`, `stationWindow_class_iff`). For every class of patterns
and two A-edges off the hub, the class has the two-station property, or the window at the first
B-edge of the first station, iff it is empty.

**Patterns with (K)** (`stationFlip_condK_iff`, `noK_iff_noRho0`,
`stationFlip_condK_iff_rho0`). Every (K)-pattern on `C_m ∨ C_n` (`n ≥ 5`) has two such stations
iff there is no (K)-pattern; on `C_{2p} ∨ C_{2q}` there is no (K)-pattern iff there is no
(K)-pattern with the touching rotation `ρ₀` at the hub (the hub bits agree, `xfc_hub_par`; the
mirror `jmir_pat` keeps (K) and turns two true hub bits into `ρ₀`).

decide sites: none (no `decide` tactic in this module).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv)

section Four

variable {α : Type}

/-- **Four points of two orders.** If `e <₁ p`, `e <₁ s`, `e <₁ t`, `p <₁ s`, then two orders
do not agree on `(e, p)`, `(e, s)`, `(t, p)` and disagree on `(e, t)`, `(t, s)`. -/
theorem four_points_false (lt₁ lt₂ : α → α → Bool) {e p s t : α}
    (tr₁ : ∀ a b c, lt₁ a b = true → lt₁ b c = true → lt₁ a c = true)
    (tr₂ : ∀ a b c, lt₂ a b = true → lt₂ b c = true → lt₂ a c = true)
    (tot₂ : lt₂ e t = true ∨ lt₂ t e = true)
    (hep : lt₁ e p = true) (hes : lt₁ e s = true) (het : lt₁ e t = true)
    (hps : lt₁ p s = true)
    (k₁ : lt₁ e p = lt₂ e p) (k₂ : lt₁ e s = lt₂ e s) (k₃ : lt₁ t p = lt₂ t p)
    (f₁ : lt₁ e t ≠ lt₂ e t) (f₂ : lt₁ t s ≠ lt₂ t s) : False := by
  have ep : lt₂ e p = true := k₁.symm.trans hep
  have es : lt₂ e s = true := k₂.symm.trans hes
  have te : lt₂ t e = true := by
    rcases tot₂ with h | h
    · exact absurd (het.trans h.symm) f₁
    · exact h
  have tp : lt₁ t p = true := k₃.trans (tr₂ _ _ _ te ep)
  exact f₂ ((tr₁ _ _ _ tp hps).trans (tr₂ _ _ _ te es).symm)

end Four

section Window

variable {n : ℕ}

/-- The window of two orders at an edge `e` of `C_n`: agreement on the two adjacent pairs at `e`;
on the side of the earlier neighbour in the first order, agreement on the next adjacent pair and
disagreement on the two independent pairs through the second neighbour. -/
def FlipWindow (lt₁ lt₂ : Fin n → Fin n → Bool) (e : Fin n) : Prop :=
  lt₁ e (prv e) = lt₂ e (prv e) ∧ lt₁ e (nxt e) = lt₂ e (nxt e) ∧
  (lt₁ (prv e) (nxt e) = true →
    lt₁ (prv (prv e)) (prv e) = lt₂ (prv (prv e)) (prv e) ∧
    lt₁ e (prv (prv e)) ≠ lt₂ e (prv (prv e)) ∧
    lt₁ (prv (prv e)) (nxt e) ≠ lt₂ (prv (prv e)) (nxt e)) ∧
  (lt₁ (nxt e) (prv e) = true →
    lt₁ (nxt (nxt e)) (nxt e) = lt₂ (nxt (nxt e)) (nxt e) ∧
    lt₁ e (nxt (nxt e)) ≠ lt₂ e (nxt (nxt e)) ∧
    lt₁ (nxt (nxt e)) (prv e) ≠ lt₂ (nxt (nxt e)) (prv e))

/-- **The window fails at a local first edge.** For `n ≥ 5`, if `e` precedes its two neighbours
and its two second neighbours in the first order, the window of two orders at `e` fails. -/
theorem flipWindow_false (hn : 5 ≤ n) (lt₁ lt₂ : Fin n → Fin n → Bool) (e : Fin n)
    (tr₁ : ∀ a b c, lt₁ a b = true → lt₁ b c = true → lt₁ a c = true)
    (tot₁ : ∀ a b, a ≠ b → lt₁ a b = true ∨ lt₁ b a = true)
    (tr₂ : ∀ a b c, lt₂ a b = true → lt₂ b c = true → lt₂ a c = true)
    (tot₂ : ∀ a b, a ≠ b → lt₂ a b = true ∨ lt₂ b a = true)
    (hp : lt₁ e (prv e) = true) (hs : lt₁ e (nxt e) = true)
    (hpp : lt₁ e (prv (prv e)) = true) (hss : lt₁ e (nxt (nxt e)) = true)
    (hW : FlipWindow lt₁ lt₂ e) : False := by
  obtain ⟨-, -, nps, ipp, iss, -, -, -, -⟩ := five_edges hn e
  obtain ⟨k₁, k₂, wp, ws⟩ := hW
  rcases tot₁ _ _ nps with h | h
  · obtain ⟨k₃, f₁, f₂⟩ := wp h
    exact four_points_false lt₁ lt₂ tr₁ tr₂ (tot₂ _ _ ipp.1) hp hs hpp h k₁ k₂ k₃ f₁ f₂
  · obtain ⟨k₃, f₁, f₂⟩ := ws h
    exact four_points_false lt₁ lt₂ tr₁ tr₂ (tot₂ _ _ iss.1) hs hp hss h k₂ k₁ k₃ f₁ f₂

end Window

variable {m n : ℕ}

/-- The window of the stations `A_x`, `A_y` at the B-edge `B_e`: the window of the orders of
`A_x` and `A_y` on the B-edges. -/
def StationWindow {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x y : Fin m)
    (e : Fin n) : Prop :=
  FlipWindow (fun a b => P.lt (.inl x) (.inr a) (.inr b))
    (fun a b => P.lt (.inl y) (.inr a) (.inr b)) e

/-- Two stations that differ exactly on the independent pairs of B-edges have the window at every
B-edge. -/
theorem stationWindow_of_stationFlip (hm : 3 ≤ m) (hn : 3 ≤ n) (h5 : 5 ≤ n)
    (P : Pattern (eight hm hn)) (x y : Fin m) (hF : StationFlip P x y) (e : Fin n) :
    StationWindow P x y e := by
  obtain ⟨np, ns, -, ipp, iss, npp, nss, ipps, issp⟩ := five_edges h5 e
  obtain ⟨ap, as, app, ass⟩ := adj_edges e
  have keep : ∀ a b : Fin n, a ≠ b → ¬ RankParity.Indep a b →
      P.lt (.inl x) (.inr a) (.inr b) = P.lt (.inl y) (.inr a) (.inr b) :=
    fun a b hab hI => (hF a b hab).mpr (fun h => hI ((indep_rr a b).mp h))
  have turn : ∀ a b : Fin n, RankParity.Indep a b →
      P.lt (.inl x) (.inr a) (.inr b) ≠ P.lt (.inl y) (.inr a) (.inr b) :=
    fun a b hI h => ((hF a b hI.1).mp h) ((indep_rr a b).mpr hI)
  unfold StationWindow FlipWindow
  exact ⟨keep _ _ np ap, keep _ _ ns as,
    fun _ => ⟨keep _ _ npp app, turn _ _ ipp, turn _ _ ipps⟩,
    fun _ => ⟨keep _ _ nss ass, turn _ _ iss, turn _ _ issp⟩⟩

/-- A station off the hub has a first B-edge. -/
theorem exists_first (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) :
    ∃ e : Fin n, ∀ j : Fin n, e ≠ j → P.lt (.inl x) (.inr e) (.inr j) = true := by
  have ix : ∀ a : Fin n, (eight hm hn).Indep (.inl x) (.inr a) := fun a =>
    (indep_lr x a).mpr (fun h => hx h.1)
  have wf : WellFounded (fun a b : Fin n => P.lt (.inl x) (.inr a) (.inr b) = true) :=
    @Finite.wellFounded_of_trans_of_irrefl _ _
      (fun a b : Fin n => P.lt (.inl x) (.inr a) (.inr b) = true)
      ⟨fun a b c => P.lt_trans _ _ _ _⟩
      ⟨fun a h => by rw [P.lt_irrefl] at h; exact Bool.false_ne_true h⟩
  obtain ⟨e, -, hmin⟩ := wf.has_min Set.univ ⟨⟨0, by omega⟩, trivial⟩
  refine ⟨e, fun j hj => ?_⟩
  rcases P.lt_total _ _ _ (ix e) (ix j) (fun h => hj (Sum.inr.inj h)) with h | h
  · exact h
  · exact absurd h (hmin j trivial)

/-- **No window at the first B-edge of a station.** For every pattern on `C_m ∨ C_n` (`n ≥ 5`),
two A-edges `A_x`, `A_y` off the hub and the first B-edge `B_e` along `A_x`, the window of the
two stations at `B_e` fails. -/
theorem not_stationWindow (hm : 3 ≤ m) (hn : 3 ≤ n) (h5 : 5 ≤ n) (P : Pattern (eight hm hn))
    (x y : Fin m) (hx : ¬ AtHub x) (hy : ¬ AtHub y) (e : Fin n)
    (hfirst : ∀ j : Fin n, e ≠ j → P.lt (.inl x) (.inr e) (.inr j) = true) :
    ¬ StationWindow P x y e := by
  have ix : ∀ a : Fin n, (eight hm hn).Indep (.inl x) (.inr a) := fun a =>
    (indep_lr x a).mpr (fun h => hx h.1)
  have iy : ∀ a : Fin n, (eight hm hn).Indep (.inl y) (.inr a) := fun a =>
    (indep_lr y a).mpr (fun h => hy h.1)
  have ne : ∀ a b : Fin n, a ≠ b → (Sum.inr a : Fin m ⊕ Fin n) ≠ .inr b := fun a b h h' =>
    h (Sum.inr.inj h')
  obtain ⟨np, ns, -, ipp, iss, -, -, -, -⟩ := five_edges h5 e
  exact flipWindow_false h5 (fun a b => P.lt (.inl x) (.inr a) (.inr b))
    (fun a b => P.lt (.inl y) (.inr a) (.inr b)) e
    (fun a b c => P.lt_trans _ _ _ _)
    (fun a b hab => P.lt_total _ _ _ (ix a) (ix b) (ne a b hab))
    (fun a b c => P.lt_trans _ _ _ _)
    (fun a b hab => P.lt_total _ _ _ (iy a) (iy b) (ne a b hab))
    (hfirst _ np) (hfirst _ ns) (hfirst _ ipp.1) (hfirst _ iss.1)

/-- **A class with two flipping stations is empty.** For every class of patterns on `C_m ∨ C_n`
(`n ≥ 5`) and two A-edges off the hub: every pattern of the class has the two stations differing
exactly on the independent pairs of B-edges iff the class is empty. -/
theorem stationFlip_class_iff (hm : 3 ≤ m) (hn : 3 ≤ n) (h5 : 5 ≤ n)
    (C : Pattern (eight hm hn) → Prop) (x y : Fin m) (hx : ¬ AtHub x) (hy : ¬ AtHub y) :
    (∀ P, C P → StationFlip P x y) ↔ ∀ P, ¬ C P :=
  ⟨fun h P hC => not_stationFlip hm hn h5 P x y hx hy (h P hC), fun h P hC => (h P hC).elim⟩

/-- **The window form of the class law.** For every class of patterns on `C_m ∨ C_n` (`n ≥ 5`)
and two A-edges off the hub: every pattern of the class has the window of the two stations at the
first B-edge of `A_x` iff the class is empty. -/
theorem stationWindow_class_iff (hm : 3 ≤ m) (hn : 3 ≤ n) (h5 : 5 ≤ n)
    (C : Pattern (eight hm hn) → Prop) (x y : Fin m) (hx : ¬ AtHub x) (hy : ¬ AtHub y) :
    (∀ P, C P → ∀ e : Fin n,
        (∀ j : Fin n, e ≠ j → P.lt (.inl x) (.inr e) (.inr j) = true) →
        StationWindow P x y e) ↔ ∀ P, ¬ C P := by
  constructor
  · intro h P hC
    obtain ⟨e, he⟩ := exists_first hm hn P x hx
    exact not_stationWindow hm hn h5 P x y hx hy e he (h P hC e he)
  · intro h P hC
    exact (h P hC).elim

/-- **Two flipping stations from (K).** On `C_m ∨ C_n` (`n ≥ 5`): every (K)-pattern has two
A-edges off the hub that differ exactly on the independent pairs of B-edges iff there is no
(K)-pattern. -/
theorem stationFlip_condK_iff (hm : 3 ≤ m) (hn : 3 ≤ n) (h5 : 5 ≤ n) :
    (∀ P : Pattern (eight hm hn), CondK P →
      ∃ x y : Fin m, ¬ AtHub x ∧ ¬ AtHub y ∧ StationFlip P x y) ↔
    ¬ ∃ P : Pattern (eight hm hn), CondK P := by
  constructor
  · rintro h ⟨P, hK⟩
    obtain ⟨x, y, hx, hy, hF⟩ := h P hK
    exact not_stationFlip hm hn h5 P x y hx hy hF
  · intro h P hK
    exact (h ⟨P, hK⟩).elim

/-- **No (K)-pattern iff none with `ρ₀`.** On `C_{2p} ∨ C_{2q}` there is no (K)-pattern iff there
is no (K)-pattern with the touching rotation `ρ₀` at the hub. -/
theorem noK_iff_noRho0 {p q : ℕ} (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q) :
    (¬ ∃ P : Pattern (eight hp hq), CondK P) ↔
    ∀ P : Pattern (eight hp hq), CondK P → xfc_rho0 hp hq P → False := by
  constructor
  · intro h P hK _
    exact h ⟨P, hK⟩
  · rintro h ⟨P, hK⟩
    have hb := xfc_hub_par hp hq P hK
    cases b1 : xfc_b1 hp hq P
    · exact h P hK ⟨b1, hb.symm.trans b1⟩
    · have b2 : xfc_b2 hp hq P = true := hb.symm.trans b1
      refine h (jmir_pat P) (jmir_condK P hK) ⟨?_, ?_⟩
      · unfold xfc_b1 at b1 ⊢
        exact jmir_rot_flip P b1
      · unfold xfc_b2 at b2 ⊢
        exact jmir_rot_flip P b2

/-- **Two flipping stations from (K) on the even-even eight.** On `C_{2p} ∨ C_{2q}` (`2q ≥ 5`):
every (K)-pattern has two A-edges off the hub that differ exactly on the independent pairs of
B-edges iff there is no (K)-pattern with `ρ₀` at the hub. -/
theorem stationFlip_condK_iff_rho0 {p q : ℕ} (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q)
    (h5 : 5 ≤ 2 * q) :
    (∀ P : Pattern (eight hp hq), CondK P →
      ∃ x y : Fin (2 * p), ¬ AtHub x ∧ ¬ AtHub y ∧ StationFlip P x y) ↔
    ∀ P : Pattern (eight hp hq), CondK P → xfc_rho0 hp hq P → False :=
  (stationFlip_condK_iff hp hq h5).trans (noK_iff_noRho0 hp hq)

end ConwayThrackle.Gen.EightHub
