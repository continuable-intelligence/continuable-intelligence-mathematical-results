import ConwayThrackle.GenMalSum

set_option autoImplicit false

/-!
# Reversing edges keeps condition (K)

For a set `F` of edges (`F : E → Bool`) the graph `G.rev F` exchanges tail and head of every edge of
`F`. The pattern `P.rev F` keeps the rotations, reverses the order `<ₑ` on `I(e)` for `e ∈ F` (the
crossings are read from the other end) and multiplies the sign `sgn(e, f)` by `χ(e) χ(f)`, `χ = -1`
on `F`. Cutting along `r` labels the leg ends of `P.rev F` as those of `P` up to the exchange of the
two sides and of the two corners when `r ∈ F` (`legEnd_rev`); the cyclic order of the leg ends is
the same (the reading starts on the other side, `between_rev`); in (K2) every `ε` and every sign
changes by `χ`, and the products stay. Hence `CondK P → CondK (P.rev F)` (`condK_rev`). Two cycles
without a common edge become directed after one reversal (`dirSet_directed`, with the cycles carried
over by `GCycle.rev`), so the laws that take their cycles directed apply to every (K)-pattern.
-/

namespace ConwayThrackle.Gen

variable {V E : Type} {G : DGraph V E}

/-- The graph with the edges of `F` reversed. -/
def DGraph.rev (G : DGraph V E) (F : E → Bool) : DGraph V E where
  tl e := if F e then G.hd e else G.tl e
  hd e := if F e then G.tl e else G.hd e
  tl_ne_hd e := by
    by_cases h : F e = true
    · simp only [h, if_true]; exact (G.tl_ne_hd e).symm
    · simp only [h, Bool.false_eq_true, if_false]; exact G.tl_ne_hd e
  simple e f h := by
    apply G.simple e f
    by_cases he : F e = true <;> by_cases hf : F f = true <;>
      simp only [he, hf, Bool.false_eq_true, if_true, if_false] at h <;> tauto

theorem DGraph.rev_incident (F : E → Bool) (e : E) (z : V) :
    (G.rev F).Incident e z ↔ G.Incident e z := by
  unfold DGraph.Incident DGraph.rev
  by_cases h : F e = true
  · simp only [h, if_true]; exact or_comm
  · simp only [h, Bool.false_eq_true, if_false]

theorem DGraph.rev_indep (F : E → Bool) (e f : E) : (G.rev F).Indep e f ↔ G.Indep e f := by
  unfold DGraph.Indep DGraph.rev
  by_cases he : F e = true <;> by_cases hf : F f = true <;>
    simp only [he, hf, Bool.false_eq_true, if_true, if_false] <;> tauto

/-- `χ(e) = -1` on `F`, `1` off `F`. -/
def chi (F : E → Bool) (e : E) : ℤ := if F e then -1 else 1

theorem chi_mul_self (F : E → Bool) (e : E) : chi F e * chi F e = 1 := by
  unfold chi; split_ifs <;> norm_num

/-- The pattern on the reversed graph. -/
def Pattern.rev (P : Pattern G) (F : E → Bool) : Pattern (G.rev F) where
  sgn e f := chi F e * chi F f * P.sgn e f
  lt e f g := if F e then P.lt e g f else P.lt e f g
  rot := P.rot
  sgn_unit e f h := by
    have h' := (DGraph.rev_indep F e f).mp h
    unfold chi
    rcases P.sgn_unit e f h' with k | k <;> rw [k] <;> split_ifs <;> simp
  sgn_anti e f h := by
    rw [P.sgn_anti e f ((DGraph.rev_indep F e f).mp h)]; ring
  lt_dom e f g h := by
    rw [DGraph.rev_indep, DGraph.rev_indep]
    split_ifs at h
    · exact (P.lt_dom e g f h).symm
    · exact P.lt_dom e f g h
  lt_irrefl e f := by split_ifs <;> exact P.lt_irrefl e f
  lt_trans e f g k h1 h2 := by
    split_ifs at h1 h2 ⊢
    · exact P.lt_trans e k g f h2 h1
    · exact P.lt_trans e f g k h1 h2
  lt_total e f g hf hg hfg := by
    rw [DGraph.rev_indep] at hf hg
    split_ifs
    · exact (P.lt_total e f g hf hg hfg).symm
    · exact P.lt_total e f g hf hg hfg
  rot_dom u a b c h := by
    simp only [DGraph.rev_incident]; exact P.rot_dom u a b c h
  rot_cyc := P.rot_cyc
  rot_asymm := P.rot_asymm
  rot_trans := P.rot_trans
  rot_total u a b c ha hb hc := by
    rw [DGraph.rev_incident] at ha hb hc
    exact P.rot_total u a b c ha hb hc

/-! ## Leg ends after reversing -/

/-- The exchange of the two sides and of the two corners of the cut. -/
def swapSide : LegEnd E → LegEnd E
  | .left e => .right e
  | .cornerY e => .cornerX e
  | .right e => .left e
  | .cornerX e => .cornerY e

/-- The relabelling of leg ends when the cut edge `r` is reversed. -/
def revEnd (F : E → Bool) (r : E) (X : LegEnd E) : LegEnd E := if F r then swapSide X else X

/-- The upper half (right side and corner `x`) of the linear reading. -/
def hiHalf (X : LegEnd E) : Bool := decide (2 ≤ block X)

/-- The linear reading started at the right side. -/
def rprec (P : Pattern G) (r : E) (X Y : LegEnd E) : Bool :=
  if hiHalf X = hiHalf Y then prec P r X Y else hiHalf X

theorem prec_rev_of_false (P : Pattern G) {F : E → Bool} {r : E} (hr : F r = false)
    (X Y : LegEnd E) : prec (P.rev F) r X Y = prec P r X Y := by
  cases X <;> cases Y <;> simp [prec, Pattern.rev, DGraph.rev, hr]

theorem prec_rev_of_true (P : Pattern G) {F : E → Bool} {r : E} (hr : F r = true)
    (X Y : LegEnd E) : prec (P.rev F) r (swapSide X) (swapSide Y) = rprec P r X Y := by
  cases X <;> cases Y <;> simp [prec, Pattern.rev, DGraph.rev, hr, swapSide, rprec, hiHalf, block]

/-- The arc indicator does not depend on where the linear reading of a cyclic order starts
(a fixed propositional check on six Booleans; nothing grows with a parameter). -/
theorem rot_core (a b c x p q : Bool) (k1 : ¬ (a = true ∧ b = false ∧ c = false))
    (k2 : ¬ (a = false ∧ b = true ∧ c = true)) (l1 : x ≠ p → a = x) (l2 : x ≠ q → b = x)
    (l3 : p ≠ q → c = q) :
    (if c then a && !b else a || !b) =
      (if (if p = q then c else p) then (if p = x then a else p) && (if x = q then !b else x)
        else (if p = x then a else p) || (if x = q then !b else x)) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases p <;> cases q <;> simp at *

theorem hi_prec (P : Pattern G) (r : E) {X Y : LegEnd E} (h : hiHalf X = false)
    (h' : hiHalf Y = true) :
    prec P r X Y = true := by
  apply block_lt_prec
  simp only [hiHalf, decide_eq_false_iff_not, decide_eq_true_eq, not_le] at h h'
  omega

/-- **The cyclic order of leg ends after reversing.** -/
theorem between_rev (P : Pattern G) (F : E → Bool) (r : E) {X P₁ P₂ : LegEnd E}
    (hX : Valid G r X) (h₁ : Valid G r P₁) (h₂ : Valid G r P₂) (hX1 : X ≠ P₁) (hX2 : X ≠ P₂)
    (h12 : P₁ ≠ P₂) :
    between (P.rev F) r (revEnd F r X) (revEnd F r P₁) (revEnd F r P₂) = between P r X P₁ P₂ := by
  unfold revEnd between
  cases hr : F r
  · simp only [Bool.false_eq_true, if_false, prec_rev_of_false P hr]
  · simp only [if_true, prec_rev_of_true P hr]
    unfold rprec
    rw [prec_flip P r hX h₂ hX2]
    have f1 := prec_flip P r hX h₁ hX1
    have f2 := prec_flip P r h₁ h₂ h12
    have key := rot_core (prec P r P₁ X) (prec P r P₂ X) (prec P r P₁ P₂) (hiHalf X)
      (hiHalf P₁) (hiHalf P₂)
      (by
        rintro ⟨ha, hb, hc⟩
        have hxp2 : prec P r X P₂ = true := by rw [prec_flip P r hX h₂ hX2, hb]; rfl
        have hp21 : prec P r P₂ P₁ = true := by
          rw [prec_flip P r h₂ h₁ (Ne.symm h12), hc]; rfl
        have := prec_trans P r (prec_trans P r ha hxp2) hp21
        rw [prec_irrefl] at this; exact Bool.false_ne_true this)
      (by
        rintro ⟨ha, hb, hc⟩
        have hxp1 : prec P r X P₁ = true := by rw [f1, ha]; rfl
        have := prec_trans P r (prec_trans P r hxp1 hc) hb
        rw [prec_irrefl] at this; exact Bool.false_ne_true this)
      (by
        intro hne
        cases hx : hiHalf X <;> cases hp : hiHalf P₁ <;> rw [hx, hp] at hne <;> simp at hne
        · exact prec_asymm P r (hi_prec P r hx hp)
        · exact hi_prec P r hp hx)
      (by
        intro hne
        cases hx : hiHalf X <;> cases hq : hiHalf P₂ <;> rw [hx, hq] at hne <;> simp at hne
        · exact prec_asymm P r (hi_prec P r hx hq)
        · exact hi_prec P r hq hx)
      (by
        intro hne
        cases hp : hiHalf P₁ <;> cases hq : hiHalf P₂ <;> rw [hp, hq] at hne <;> simp at hne
        · exact hi_prec P r hp hq
        · exact prec_asymm P r (hi_prec P r hq hp))
    rw [key]

section Dec

variable [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
/-- An edge other than `r` is incident to at most one end of `r`. -/
theorem not_both_ends {r e : E} (her : e ≠ r) (h1 : G.Incident e (G.tl r))
    (h2 : G.Incident e (G.hd r)) : False := by
  apply her
  apply G.simple e r
  have hr := G.tl_ne_hd r
  unfold DGraph.Incident at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hr
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩
  · exact absurd (h1.trans h2.symm) hr

/-- **The leg ends after reversing**: those of `P`, relabelled by `revEnd`. -/
theorem legEnd_rev (P : Pattern G) (F : E → Bool) {r e : E} {z : V} (hz : G.Incident e z)
    (her : e ≠ r) : legEnd (P.rev F) r e z = revEnd F r (legEnd P r e z) := by
  unfold legEnd
  by_cases hi : G.Indep e r
  · rw [if_pos ((DGraph.rev_indep F e r).mpr hi), if_pos hi]
    have hth : G.tl e ≠ G.hd e := G.tl_ne_hd e
    unfold revEnd
    rcases P.sgn_unit e r hi with hs | hs <;>
    rcases hz with rfl | rfl <;> cases hFe : F e <;> cases hFr : F r <;>
      simp [Pattern.rev, DGraph.rev, chi, hFe, hFr, hs, hth, hth.symm, swapSide]
  · rw [if_neg (fun h => hi ((DGraph.rev_indep F e r).mp h)), if_neg hi]
    have hI : ∀ x, (G.rev F).Incident e x ↔ G.Incident e x := DGraph.rev_incident F e
    have hh : (G.rev F).hd r = if F r then G.tl r else G.hd r := rfl
    simp only [hI, hh]
    unfold revEnd
    cases hFr : F r
    · rfl
    · by_cases hy : G.Incident e (G.hd r)
      · have hx : ¬ G.Incident e (G.tl r) := fun hx => not_both_ends her hx hy
        simp [hx, hy, swapSide]
      · simp [adj_cases her hi hy, hy, swapSide]

omit [DecidableEq V] [DecidableEq E] in
theorem meetsLeg_rev (P : Pattern G) (F : E → Bool) (r e : E) (z : V) (f : E) :
    MeetsLeg (P.rev F) r e z f ↔ MeetsLeg P r e z f := by
  unfold MeetsLeg
  rw [DGraph.rev_indep]
  cases hFe : F e
  · simp [Pattern.rev, DGraph.rev, hFe]
  · simp [Pattern.rev, DGraph.rev, hFe]
    tauto

omit [DecidableEq E] in
theorem epsIn_rev (F : E → Bool) {e : E} {z : V} (hz : G.Incident e z) :
    epsIn (G.rev F) e z = chi F e * epsIn G e z := by
  have hth : G.tl e ≠ G.hd e := G.tl_ne_hd e
  unfold epsIn chi
  rcases hz with rfl | rfl <;> cases hFe : F e <;> simp [DGraph.rev, hFe, hth, hth.symm]

omit [DecidableEq E] in
theorem epsOut_rev (F : E → Bool) {e : E} {z : V} (hz : G.Incident e z) :
    epsOut (G.rev F) e z = chi F e * epsOut G e z := by
  have hth : G.tl e ≠ G.hd e := G.tl_ne_hd e
  unfold epsOut chi
  rcases hz with rfl | rfl <;> cases hFe : F e <;> simp [DGraph.rev, hFe, hth, hth.symm]

theorem term_rev (P : Pattern G) (F : E → Bool) (r : E) (z w : V) (e f : E) (εe εf : ℤ) :
    term (P.rev F) r z w e f (chi F e * εe) (chi F f * εf) = term P r z w e f εe εf := by
  unfold term
  simp only [DGraph.rev_indep, meetsLeg_rev]
  split_ifs
  · have h1 := chi_mul_self F e
    have h2 := chi_mul_self F f
    simp only [Pattern.rev]
    linear_combination (εe * εf * P.sgn e f) * (chi F f * chi F f) * h1 +
      (εe * εf * P.sgn e f) * h2
  · rfl

/-- **Reversing edges keeps condition (K).** -/
theorem condK_rev (P : Pattern G) (hK : CondK P) (F : E → Bool) : CondK (P.rev F) := by
  have hoff : ∀ r z, z ≠ (G.rev F).tl r → z ≠ (G.rev F).hd r → Off G r z := by
    intro r z h1 h2
    simp only [DGraph.rev] at h1 h2
    cases hFr : F r <;> simp only [hFr, Bool.false_eq_true, if_true, if_false] at h1 h2
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  refine ⟨?_, ?_⟩
  · intro r z h1 h2 a b c habc
    have hz := hoff r z h1 h2
    obtain ⟨ha, hb, hc, hab, hbc, hac⟩ := (P.rev F).rot_dom z a b c habc
    rw [DGraph.rev_incident] at ha hb hc
    have k := hK.1 r z hz.1 hz.2 a b c habc
    rw [legEnd_rev P F hb (ne_of_incident_off hb hz), legEnd_rev P F ha (ne_of_incident_off ha hz),
      legEnd_rev P F hc (ne_of_incident_off hc hz),
      between_rev P F r (legEnd_valid P hb hz) (legEnd_valid P ha hz) (legEnd_valid P hc hz)
        (legEnd_ne_lab P (Ne.symm hab)) (legEnd_ne_lab P hbc) (legEnd_ne_lab P hac)]
    exact k
  · intro r z w hzw hz1 hz2 hw1 hw2 e₁ e₂ f₁ f₂ he12 he1 he2 hf12 hf1 hf2
    have hz := hoff r z hz1 hz2
    have hw := hoff r w hw1 hw2
    rw [DGraph.rev_incident] at he1 he2 hf1 hf2
    have k := hK.2 r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ he12 he1 he2 hf12 hf1 hf2
    rw [epsIn_rev F he1, epsIn_rev F hf1, epsOut_rev F hf2, epsOut_rev F he2,
      term_rev, term_rev, term_rev, term_rev, k]
    have v1 := legEnd_valid P he1 hz
    have v2 := legEnd_valid P he2 hz
    have n12 : legEnd P r e₁ z ≠ legEnd P r e₂ z := legEnd_ne_lab P he12
    rw [legEnd_rev P F hf1 (ne_of_incident_off hf1 hw),
      legEnd_rev P F hf2 (ne_of_incident_off hf2 hw),
      legEnd_rev P F he1 (ne_of_incident_off he1 hz),
      legEnd_rev P F he2 (ne_of_incident_off he2 hz),
      between_rev P F r (legEnd_valid P hf1 hw) v1 v2 (legEnd_ne P hf1 he1 (Ne.symm hzw) hw hz)
        (legEnd_ne P hf1 he2 (Ne.symm hzw) hw hz) n12,
      between_rev P F r (legEnd_valid P hf2 hw) v1 v2 (legEnd_ne P hf2 he1 (Ne.symm hzw) hw hz)
        (legEnd_ne P hf2 he2 (Ne.symm hzw) hw hz) n12]

/-! ## Cycles become directed -/

open ConwayThrackle.RankParity (nxt prv) in
/-- A cycle of `G` is a cycle of the reversed graph, with the same vertices and edges. -/
def GCycle.rev {n : ℕ} (A : GCycle G n) (F : E → Bool) : GCycle (G.rev F) n where
  v := A.v
  a := A.a
  v_inj := A.v_inj
  a_ends k := by
    simp only [DGraph.rev]
    cases hF : F (A.a k) <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
      rcases A.a_ends k with h | h <;> tauto

open ConwayThrackle.RankParity (nxt prv) in
omit [DecidableEq E] in
/-- Reversing exactly the edges of `A` that run against its direction makes `A` directed. -/
theorem GCycle.rev_directed {n : ℕ} (hn : 2 ≤ n) (A : GCycle G n) (F : E → Bool)
    (hF : ∀ k, F (A.a k) = !decide (G.tl (A.a k) = A.v k)) : Directed (A.rev F) := by
  intro k
  simp only [GCycle.rev, DGraph.rev, hF k]
  have hne : A.v (nxt k) ≠ A.v k := fun h => nxt_ne_self hn k (A.v_inj h)
  rcases A.a_ends k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1, h2, hne]

/-- The reversal that makes two cycles without a common edge directed. -/
def dirSet {n m : ℕ} (A : GCycle G n) (B : GCycle G m) (e : E) : Bool :=
  decide (∃ k, A.a k = e ∧ G.tl e ≠ A.v k) || decide (∃ t, B.a t = e ∧ G.tl e ≠ B.v t)

/-- **Two cycles without a common edge are directed after one reversal**: with
`F = dirSet A B`, both `A.rev F` and `B.rev F` are directed (and `CondK` passes by `condK_rev`). -/
theorem dirSet_directed {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (A : GCycle G n) (B : GCycle G m)
    (hAB : ∀ k t, A.a k ≠ B.a t) :
    Directed (A.rev (dirSet A B)) ∧ Directed (B.rev (dirSet A B)) := by
  refine ⟨A.rev_directed (by omega) _ fun k => ?_, B.rev_directed (by omega) _ fun t => ?_⟩
  · unfold dirSet
    have h1 : (∃ k', A.a k' = A.a k ∧ G.tl (A.a k) ≠ A.v k') ↔ G.tl (A.a k) ≠ A.v k :=
      ⟨fun ⟨k', hk, h⟩ => by rwa [A.a_inj hn hk] at h, fun h => ⟨k, rfl, h⟩⟩
    have h2 : ¬ ∃ t, B.a t = A.a k ∧ G.tl (A.a k) ≠ B.v t := fun ⟨t, ht, _⟩ => hAB k t ht.symm
    rw [show decide (∃ k', A.a k' = A.a k ∧ G.tl (A.a k) ≠ A.v k') =
        decide (G.tl (A.a k) ≠ A.v k) from decide_eq_decide.mpr h1, decide_eq_false h2,
      Bool.or_false]
    simp
  · unfold dirSet
    have h1 : ¬ ∃ k, A.a k = B.a t ∧ G.tl (B.a t) ≠ A.v k := fun ⟨k, hk, _⟩ => hAB k t hk
    have h2 : (∃ t', B.a t' = B.a t ∧ G.tl (B.a t) ≠ B.v t') ↔ G.tl (B.a t) ≠ B.v t :=
      ⟨fun ⟨t', ht, h⟩ => by rwa [B.a_inj hm ht] at h, fun h => ⟨t, rfl, h⟩⟩
    rw [decide_eq_false h1, show decide (∃ t', B.a t' = B.a t ∧ G.tl (B.a t) ≠ B.v t') =
        decide (G.tl (B.a t) ≠ B.v t) from decide_eq_decide.mpr h2, Bool.false_or]
    simp

open ConwayThrackle.RankParity (nxt prv) in
/-- **The alternating sums on every orientation.** For any (K)-pattern and two cycles without a common
 edge, `A` of even length, with `ρ₀` at every common vertex and a cut `r = B_j` independent of every
 edge of `A`: after the reversal `F = dirSet A B` (which keeps (K) and the rotations), `mal` holds. -/
theorem mal_any (P : Pattern G) (hK : CondK P) {n m : ℕ} (hn : Even n) (h3 : 3 ≤ n) (hm : 3 ≤ m)
    (A : GCycle G n) (B : GCycle G m) (j : Fin m) (hAr : ∀ k, G.Indep (B.a j) (A.a k))
    (hAB : ∀ k t, A.a k ≠ B.a t)
    (hhub : ∀ k y, A.v k = B.v y →
      P.rot (B.v y) (A.a (prv k)) (A.a k) (B.a (prv y)) = true ∧
        P.rot (B.v y) (A.a (prv k)) (B.a (prv y)) (B.a y) = true) :
    ∑ t : Fin m, (if t = j then 0 else
        lamB (P.rev (dirSet A B)) (B.a j) A.a (B.a t)) =
      ∑ t : Fin m, (if nxt t = j ∨ t = j ∨ t = nxt j then 0 else
        2 * (P.rev (dirSet A B)).sgn (B.a t) (B.a j) *
          altRank (P.rev (dirSet A B)) (B.a j) A.a (B.a t)) := by
  obtain ⟨hA, hB⟩ := dirSet_directed h3 hm A B hAB
  exact mal (P.rev (dirSet A B)) (condK_rev P hK _) hn h3 hm (A.rev (dirSet A B)) hA
    (B.rev (dirSet A B)) hB j (fun k => (DGraph.rev_indep _ _ _).mpr (hAr k)) hAB hhub

end Dec

end ConwayThrackle.Gen
