import ConwayThrackle.GenPattern
import ConwayThrackle.RankParityProof

set_option autoImplicit false

/-!
The cycle `Cₙ` of `ConwayThrackle.RankParity` (`n ≥ 3`) is the directed graph `cycleGraph n` with
vertices and edges `Fin n`, the edge `k` going from `k` to `k + 1 (mod n)`.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt nxt_val incident_iff prv prv_ne_self)

/-- The rank of `f` along `e`: the number of edges `g ∈ I(e)` with `g <ₑ f`. -/
def rank {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] {G : DGraph V E}
    (P : Pattern G) (e f : E) : ℕ :=
  (Finset.univ.filter (fun g => G.Indep e g ∧ P.lt e g f = true)).card

variable {n : ℕ}

/-- The cycle `Cₙ` (`n ≥ 3`) as a simple graph with directed edges. -/
def cycleGraph (n : ℕ) (hn : 3 ≤ n) : DGraph (Fin n) (Fin n) where
  tl := RankParity.tl
  hd := RankParity.hd
  tl_ne_hd := RankParity.tl_ne_hd (by omega)
  simple := by
    rintro e f (⟨h1, -⟩ | ⟨h1, h2⟩)
    · exact h1
    · exfalso
      have h3 : nxt (nxt f) = f := by
        have h4 : e = nxt f := h1
        rw [← h4]
        exact h2
      have a := nxt_val (nxt f)
      have b := nxt_val f
      have c := congrArg Fin.val h3
      have := f.isLt
      have := (nxt f).isLt
      split_ifs at a b <;> omega

variable {hn : 3 ≤ n}

/-- At most two edges of `Cₙ` meet a vertex. -/
theorem cycle_not_three {u a b c : Fin n} (ha : RankParity.Incident a u)
    (hb : RankParity.Incident b u) (hc : RankParity.Incident c u) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : False := by
  rw [incident_iff] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with h | h <;>
    simp_all

/-- The rotation system of `Cₙ` is empty as a ternary relation. -/
theorem cycle_rot_false (P : Pattern (cycleGraph n hn)) (u a b c : Fin n) :
    P.rot u a b c = false := by
  cases h : P.rot u a b c
  · rfl
  · obtain ⟨ha, hb, hc, hab, hbc, hac⟩ := P.rot_dom u a b c h
    exact (cycle_not_three ha hb hc hab hbc hac).elim

def toN1 (P : Pattern (cycleGraph n hn)) : RankParity.Pattern n where
  sgn := P.sgn
  lt := P.lt
  sgn_unit := P.sgn_unit
  sgn_anti := P.sgn_anti
  lt_dom := P.lt_dom
  lt_irrefl := P.lt_irrefl
  lt_trans := P.lt_trans
  lt_total := P.lt_total

def ofN1 (hn : 3 ≤ n) (P : RankParity.Pattern n) : Pattern (cycleGraph n hn) where
  sgn := P.sgn
  lt := P.lt
  rot := fun _ _ _ _ => false
  sgn_unit := P.sgn_unit
  sgn_anti := P.sgn_anti
  lt_dom := P.lt_dom
  lt_irrefl := P.lt_irrefl
  lt_trans := P.lt_trans
  lt_total := P.lt_total
  rot_dom := fun _ _ _ _ h => absurd h Bool.false_ne_true
  rot_cyc := fun _ _ _ _ h => absurd h Bool.false_ne_true
  rot_asymm := fun _ _ _ _ _ => rfl
  rot_trans := fun _ _ _ _ _ h => absurd h Bool.false_ne_true
  rot_total := fun _ _ _ _ ha hb hc hab hbc hac =>
    (cycle_not_three ha hb hc hab hbc hac).elim

theorem toN1_ofN1 (P : RankParity.Pattern n) : toN1 (ofN1 hn P) = P := rfl

def toEnd : LegEnd (Fin n) → RankParity.LegEnd n
  | .left e => .left e
  | .cornerY e => .cornerY e
  | .right e => .right e
  | .cornerX e => .cornerX e

theorem legEnd_toN1 (P : Pattern (cycleGraph n hn)) (r e z : Fin n) :
    toEnd (legEnd P r e z) = RankParity.legEnd (toN1 P) r e z := by
  unfold legEnd RankParity.legEnd
  by_cases h1 : RankParity.Indep e r
  · have h1' : (cycleGraph n hn).Indep e r := h1
    rw [if_pos h1, if_pos h1']
    by_cases h2 : decide (z = RankParity.tl e) = decide ((toN1 P).sgn e r = 1)
    · have h2' : decide (z = (cycleGraph n hn).tl e) = decide (P.sgn e r = 1) := h2
      rw [if_pos h2, if_pos h2']
      rfl
    · have h2' : ¬ decide (z = (cycleGraph n hn).tl e) = decide (P.sgn e r = 1) := h2
      rw [if_neg h2, if_neg h2']
      rfl
  · have h1' : ¬ (cycleGraph n hn).Indep e r := h1
    rw [if_neg h1, if_neg h1']
    by_cases h3 : RankParity.Incident e (RankParity.hd r)
    · have h3' : (cycleGraph n hn).Incident e ((cycleGraph n hn).hd r) := h3
      rw [if_pos h3, if_pos h3']
      rfl
    · have h3' : ¬ (cycleGraph n hn).Incident e ((cycleGraph n hn).hd r) := h3
      rw [if_neg h3, if_neg h3']
      rfl

theorem prec_toN1 (P : Pattern (cycleGraph n hn)) (r : Fin n) (X Y : LegEnd (Fin n)) :
    prec P r X Y = RankParity.prec (toN1 P) r (toEnd X) (toEnd Y) := by
  cases X <;> cases Y <;> simp [prec, RankParity.prec, toEnd, block, RankParity.block,
    cycle_rot_false, toN1]

theorem between_toN1 (P : Pattern (cycleGraph n hn)) (r : Fin n) (X P₁ P₂ : LegEnd (Fin n)) :
    between P r X P₁ P₂ = RankParity.between (toN1 P) r (toEnd X) (toEnd P₁) (toEnd P₂) := by
  simp only [between, RankParity.between, prec_toN1]

theorem term_toN1 (P : Pattern (cycleGraph n hn)) (r z w e f : Fin n) (εe εf : ℤ) :
    term P r z w e f εe εf = RankParity.term (toN1 P) r z w e f εe εf := rfl

theorem epsIn_cycle (e z : Fin n) : epsIn (cycleGraph n hn) e z = RankParity.epsIn e z := rfl

theorem epsOut_cycle (e z : Fin n) : epsOut (cycleGraph n hn) e z = RankParity.epsOut e z := rfl

theorem condK2_iff (P : Pattern (cycleGraph n hn)) : CondK2 P ↔ RankParity.CondK (toN1 P) := by
  unfold CondK2 RankParity.CondK
  simp only [term_toN1, between_toN1, legEnd_toN1, epsIn_cycle, epsOut_cycle]
  exact Iff.rfl

/-- On `Cₙ` condition (K1) holds for every pattern. -/
theorem condK1_cycle (P : Pattern (cycleGraph n hn)) : CondK1 P := by
  intro r z _ _ a b c h
  rw [cycle_rot_false] at h
  exact absurd h Bool.false_ne_true

theorem condK_iff (P : Pattern (cycleGraph n hn)) : CondK P ↔ RankParity.CondK (toN1 P) :=
  ⟨fun h => (condK2_iff P).mp h.2, fun h => ⟨condK1_cycle P, (condK2_iff P).mpr h⟩⟩

theorem condK_ofN1 (P : RankParity.Pattern n) : CondK (ofN1 hn P) ↔ RankParity.CondK P :=
  condK_iff (ofN1 hn P)

theorem rank_toN1 (P : Pattern (cycleGraph n hn)) (e f : Fin n) :
    rank P e f = RankParity.rank (toN1 P) e f := rfl

theorem rankParity_gen (hn5 : 5 ≤ n) (P : Pattern (cycleGraph n hn)) (hK : CondK2 P)
    (i j : Fin n) (hij : i < j) (hI : (cycleGraph n hn).Indep i j) :
    ((rank P i j + rank P j i : ℕ) : ZMod 2) =
      (((j.val - i.val - 1) * (n - (j.val - i.val) - 1) + n : ℕ) : ZMod 2) := by
  rw [rank_toN1, rank_toN1]
  exact RankParity.rankParity n hn5 (toN1 P) ((condK2_iff P).mp hK) i j hij hI

end ConwayThrackle.Gen
