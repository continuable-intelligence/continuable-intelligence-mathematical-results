import ConwayThrackle.EightSwitchRow

set_option autoImplicit false

/-!
# The parity of interleaving cups along an alternating cut

Cut the figure-eight `C_m ∨ C_n` along an A-edge `A_x` off the hub and suppose the cut changes
sign at every vertex of `B`: `sgn(B_{v-1}, A_x) = -sgn(B_v, A_x)` for all `v`. The cup at `b_v`
(the hub `b_0 = a_0` included) is the head leg of `B_{v-1}` with the tail leg of `B_v`; its chord
along `A_x` joins the crossings of `B_{v-1}` and `B_v` with the cut.

* **The cup law at every pair of vertices** (`cupCross_all`): the proof of `cupCross_eq` read at
  the vertex `tl(B_v)`, which is the hub for `v = 0`.
* **Adjacent cups** (`cupLegs_adj`): the legs of the cups at `b_v` and `b_{v+1}` meet only in the
  pair `(B_{v-1}, B_{v+1})`, and the adjacent pair law gives `0` when the signs alternate.
* **Double count** (`cupLegs_sum`, `cupLegs_total`): an independent pair of B-edges crosses on
  exactly one pair of cups, `cupOf a b` on the side of `B_a`, so the sum of `cupLegs` over the
  pairs `v < w` is the signed number of independent pairs with `cupOf a b < cupOf b a`.
* **The parity law** (`cupCount_parity`): the number of pairs of cups `v < w` with one sign of the
  cut whose chords interleave along `A_x` has the parity of the number of independent pairs of
  edges of `C_n`. For `C₁₀` this number is `35` (`indepPairs_ten`), so on the zigzag class the
  number of interleaving pairs of cups of one parity is odd along every station
  (`cupCount_zigzag`).

decide sites (fixed objects): `indepPairs_ten` (the independent pairs of edges of `C₁₀`) and the
residue of `35` modulo `2` in `cupCount_zigzag`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self)

variable {m n : ℕ}

section Vertex

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

theorem hd_prv_eq_tl (v : Fin n) :
    (eight hm hn).hd (.inr (prv v)) = (eight hm hn).tl (.inr v) := by
  change vB _ (nxt (prv v)) = vB _ v
  rw [nxt_prv]

theorem tl_ne_tl_prv (v : Fin n) :
    (eight hm hn).tl (.inr v) ≠ (eight hm hn).tl (.inr (prv v)) := by
  change vB _ v ≠ vB _ (prv v)
  exact fun h => prv_ne_self (by omega) v (vB_injective _ h).symm

theorem off_tl (x : Fin m) (hx : ¬ AtHub x) (v : Fin n) :
    Off (eight hm hn) (.inl x) ((eight hm hn).tl (.inr v)) := by
  have hx0 : x.val ≠ 0 := fun h => hx (Or.inl h)
  have hx1 : (nxt x).val ≠ 0 := fun h => hx (Or.inr h)
  constructor
  · change vB _ v ≠ (Sum.inl x : Fin m ⊕ Fin n)
    exact fun h => hx0 ((inl_eq_vB _ x v).mp h.symm).1
  · change vB _ v ≠ (Sum.inl (nxt x) : Fin m ⊕ Fin n)
    exact fun h => hx1 ((inl_eq_vB _ (nxt x) v).mp h.symm).1

theorem legEnd_headV (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n) :
    legEnd P (.inl x) (.inr (prv v)) ((eight hm hn).tl (.inr v)) =
      sideEnd (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) (.inr (prv v)) := by
  have i1 : (eight hm hn).Indep (.inr (prv v)) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have d : decide ((eight hm hn).tl (.inr v) = (eight hm hn).tl (.inr (prv v))) = false :=
    decide_eq_false (tl_ne_tl_prv v)
  unfold legEnd
  rw [if_pos i1, d]
  by_cases h : P.sgn (.inr (prv v)) (.inl x) = 1 <;> simp [h, sideEnd]

theorem legEnd_tailV (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n) :
    legEnd P (.inl x) (.inr v) ((eight hm hn).tl (.inr v)) =
      sideEnd (decide (P.sgn (.inr v) (.inl x) = 1)) (.inr v) := by
  have i1 : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  unfold legEnd
  rw [if_pos i1]
  by_cases h : P.sgn (.inr v) (.inl x) = 1 <;> simp [h, sideEnd]

theorem meetsLeg_headV (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n)
    (f : Fin m ⊕ Fin n) :
    MeetsLeg P (.inl x) (.inr (prv v)) ((eight hm hn).tl (.inr v)) f ↔
      P.lt (.inr (prv v)) (.inl x) f = true := by
  have i1 : (eight hm hn).Indep (.inr (prv v)) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  unfold MeetsLeg
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd i1 h
    · exact absurd h (tl_ne_tl_prv v)
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨(hd_prv_eq_tl v).symm, h⟩)

theorem meetsLeg_tailV (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n)
    (f : Fin m ⊕ Fin n) :
    MeetsLeg P (.inl x) (.inr v) ((eight hm hn).tl (.inr v)) f ↔
      P.lt (.inr v) f (.inl x) = true := by
  have i1 : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  unfold MeetsLeg
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd i1 h
    · exact h
    · exact absurd h ((eight hm hn).tl_ne_hd _)
  · intro h
    exact Or.inr (Or.inl ⟨rfl, h⟩)

theorem epsIn_prvV (v : Fin n) :
    epsIn (eight hm hn) (.inr (prv v)) ((eight hm hn).tl (.inr v)) = 1 := by
  unfold epsIn
  rw [if_pos (hd_prv_eq_tl v)]

theorem epsOut_vtxV (v : Fin n) :
    epsOut (eight hm hn) (.inr v) ((eight hm hn).tl (.inr v)) = 1 := by
  unfold epsOut
  rw [if_pos rfl]

end Vertex

/-- **The cup law at every pair of vertices of `B`**, the hub included: `cupCross_eq` read at the
vertex `tl(B_v)`. -/
theorem cupCross_all (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (x : Fin m) (hx : ¬ AtHub x) (v w : Fin n) (hvw : v ≠ w) (hvp : v ≠ prv w)
    (hwp : w ≠ prv v)
    (hσv : P.sgn (.inr (prv v)) (.inl x) = -P.sgn (.inr v) (.inl x))
    (hσw : P.sgn (.inr (prv w)) (.inl x) = -P.sgn (.inr w) (.inl x)) :
    cupLegs P x v w =
      if decide (P.sgn (.inr w) (.inl x) = 1) = decide (P.sgn (.inr v) (.inl x) = 1) then
        P.sgn (.inr v) (.inl x) *
          (beta P (.inl x) (.inr (prv v)) (.inr (prv w)) (.inr v) -
            beta P (.inl x) (.inr (prv v)) (.inr w) (.inr v))
      else 0 := by
  have iV : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have iW : (eight hm hn).Indep (.inr w) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have hqv : decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1) =
      decide (P.sgn (.inr v) (.inl x) = 1) := by
    rw [hσv]
    rcases P.sgn_unit _ _ iV with h | h <;> simp [h]
  have hqw : decide (P.sgn (.inr (prv w)) (.inl x) ≠ 1) =
      decide (P.sgn (.inr w) (.inl x) = 1) := by
    rw [hσw]
    rcases P.sgn_unit _ _ iW with h | h <;> simp [h]
  have hz := off_tl (hm := hm) (hn := hn) x hx v
  have hz' := off_tl (hm := hm) (hn := hn) x hx w
  have hzw : (eight hm hn).tl (.inr v) ≠ (eight hm hn).tl (.inr w) := by
    change vB _ v ≠ vB _ w
    exact fun h => hvw (vB_injective _ h)
  have nv : (Sum.inr (prv v) : Fin m ⊕ Fin n) ≠ .inr v := fun h =>
    prv_ne_self (by omega) v (Sum.inr.inj h)
  have nw : (Sum.inr (prv w) : Fin m ⊕ Fin n) ≠ .inr w := fun h =>
    prv_ne_self (by omega) w (Sum.inr.inj h)
  have npp : (Sum.inr (prv w) : Fin m ⊕ Fin n) ≠ .inr (prv v) := fun h =>
    hvw (by
      have e := congrArg nxt (Sum.inr.inj h)
      rw [nxt_prv, nxt_prv] at e
      exact e.symm)
  have npv : (Sum.inr (prv w) : Fin m ⊕ Fin n) ≠ .inr v := fun h => hvp (Sum.inr.inj h).symm
  have nwp : (Sum.inr w : Fin m ⊕ Fin n) ≠ .inr (prv v) := fun h => hwp (Sum.inr.inj h)
  have nwv : (Sum.inr w : Fin m ⊕ Fin n) ≠ .inr v := fun h => hvw (Sum.inr.inj h).symm
  have incp : (eight hm hn).Incident (.inr (prv v)) ((eight hm hn).tl (.inr v)) :=
    Or.inr (hd_prv_eq_tl v).symm
  have incv : (eight hm hn).Incident (.inr v) ((eight hm hn).tl (.inr v)) := Or.inl rfl
  have incp' : (eight hm hn).Incident (.inr (prv w)) ((eight hm hn).tl (.inr w)) :=
    Or.inr (hd_prv_eq_tl w).symm
  have incw : (eight hm hn).Incident (.inr w) ((eight hm hn).tl (.inr w)) := Or.inl rfl
  have k := hK (.inl x) _ _ hzw hz.1 hz.2 hz'.1 hz'.2 (.inr (prv v)) (.inr v)
    (.inr (prv w)) (.inr w) nv incp incv nw incp' incw
  have xP : (eight hm hn).Indep (.inl x) (.inr (prv v)) := (indep_lr _ _).mpr (fun h => hx h.1)
  have xV : (eight hm hn).Indep (.inl x) (.inr v) := (indep_lr _ _).mpr (fun h => hx h.1)
  have xQ : (eight hm hn).Indep (.inl x) (.inr (prv w)) := (indep_lr _ _).mpr (fun h => hx h.1)
  have xW : (eight hm hn).Indep (.inl x) (.inr w) := (indep_lr _ _).mpr (fun h => hx h.1)
  rw [epsIn_prvV v, epsOut_vtxV v, epsIn_prvV w, epsOut_vtxV w,
    legEnd_headV P x hx v, legEnd_tailV P x hx v, legEnd_headV P x hx w,
    legEnd_tailV P x hx w, hqv, hqw,
    between_side P _ _ _ _ xQ xP xV npp npv nv, between_side P _ _ _ _ xW xP xV nwp nwv nv] at k
  have hs : (if decide (P.sgn (.inr v) (.inl x) = 1) = true then (1 : ℤ) else -1) =
      P.sgn (.inr v) (.inl x) := by
    rcases P.sgn_unit _ _ iV with h | h <;> simp [h]
  rw [hs] at k
  unfold term at k
  simp only [meetsLeg_headV P x hx v, meetsLeg_tailV P x hx v, meetsLeg_headV P x hx w,
    meetsLeg_tailV P x hx w, one_mul] at k
  unfold cupLegs
  rw [k]
  split_ifs <;> ring

/-- **Adjacent cups.** When the cut changes sign at `b_v` and at `b_{v+1}`, the legs of the cups
at `b_v` and `b_{v+1}` do not meet: both readings of `cupLegs` vanish. -/
theorem cupLegs_adj (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (x : Fin m) (hx : ¬ AtHub x) (v : Fin n)
    (hσv : P.sgn (.inr (prv v)) (.inl x) = -P.sgn (.inr v) (.inl x))
    (hσn : P.sgn (.inr v) (.inl x) = -P.sgn (.inr (nxt v)) (.inl x)) :
    cupLegs P x v (nxt v) = 0 ∧ cupLegs P x (nxt v) v = 0 := by
  have ia : (eight hm hn).Indep (.inr (prv v)) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have ib : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have ic : (eight hm hn).Indep (.inr (nxt v)) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have hac : (Sum.inr (prv v) : Fin m ⊕ Fin n) ≠ .inr (nxt v) := by
    intro h
    have e := congrArg nxt (Sum.inr.inj h)
    rw [nxt_prv] at e
    exact Gen.nxt_nxt_ne hn v e.symm
  have law := adjacent_pair_law P hK (hd_prv_eq_tl (hm := hm) (hn := hn) v)
    (show (eight hm hn).tl (.inr v) = (eight hm hn).tl (.inr v) from rfl)
    (show (eight hm hn).hd (.inr v) = (eight hm hn).hd (.inr v) from rfl)
    (show (eight hm hn).tl (.inr (nxt v)) = (eight hm hn).hd (.inr v) from rfl)
    ia ib ic hac
  have c1 : P.sgn (.inr (prv v)) (.inl x) ≠ P.sgn (.inr v) (.inl x) := by
    rw [hσv]
    rcases P.sgn_unit _ _ ib with h | h <;> rw [h] <;> norm_num
  have c2 : P.sgn (.inr v) (.inl x) ≠ P.sgn (.inr (nxt v)) (.inl x) := by
    rw [hσn]
    rcases P.sgn_unit _ _ ic with h | h <;> rw [h] <;> norm_num
  rw [if_neg c1, if_neg c2, add_zero, mul_zero] at law
  have hcond : ¬ ((eight hm hn).Indep (.inr (prv v)) (.inr (nxt v)) ∧
      P.lt (.inr (prv v)) (.inl x) (.inr (nxt v)) = true ∧
      P.lt (.inr (nxt v)) (.inr (prv v)) (.inl x) = true) := by
    intro h
    rw [if_pos h] at law
    rcases P.sgn_unit _ _ h.1 with e | e <;> rw [e] at law <;> norm_num at law
  have hcond' : ¬ ((eight hm hn).Indep (.inr (nxt v)) (.inr (prv v)) ∧
      P.lt (.inr (nxt v)) (.inr (prv v)) (.inl x) = true ∧
      P.lt (.inr (prv v)) (.inl x) (.inr (nxt v)) = true) := fun h =>
    hcond ⟨Gen.indep_comm.mp h.1, h.2.2, h.2.1⟩
  have n1 : ¬ (eight hm hn).Indep (.inr (prv v)) (.inr v) := fun h =>
    h.2.2.2.1 (hd_prv_eq_tl v)
  have n2 : ¬ (eight hm hn).Indep (.inr v) (.inr v) := fun h => h.1 rfl
  have n3 : ¬ (eight hm hn).Indep (.inr v) (.inr (nxt v)) := fun h => h.2.2.2.1 rfl
  have n5 : ¬ (eight hm hn).Indep (.inr v) (.inr (prv v)) := fun h =>
    h.2.2.1 (hd_prv_eq_tl v).symm
  have n6 : ¬ (eight hm hn).Indep (.inr (nxt v)) (.inr v) := fun h => h.2.2.1 rfl
  refine ⟨?_, ?_⟩
  · unfold cupLegs
    rw [prv_nxt, if_neg hcond]
    simp [n1, n2, n3]
  · unfold cupLegs
    rw [prv_nxt, if_neg hcond']
    simp [n5, n2, n6]

/-- **The cup law along an alternating cut**: for `v ≠ w`, the signed meetings of the cups at
`b_v` and `b_w` are `σ_v D(x; v, w)` when the cut has one sign at both, and `0` otherwise. -/
theorem cupLegs_alt (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (x : Fin m) (hx : ¬ AtHub x)
    (halt : ∀ u : Fin n, P.sgn (.inr (prv u)) (.inl x) = -P.sgn (.inr u) (.inl x))
    (v w : Fin n) (hvw : v ≠ w) :
    cupLegs P x v w =
      if P.sgn (.inr v) (.inl x) = P.sgn (.inr w) (.inl x) then
        P.sgn (.inr v) (.inl x) * cupDiag P x v w else 0 := by
  have unit : ∀ u : Fin n, P.sgn (.inr u) (.inl x) = 1 ∨ P.sgn (.inr u) (.inl x) = -1 :=
    fun u => P.sgn_unit _ _ ((indep_rl _ _).mpr (fun h => hx h.1))
  have step : ∀ u : Fin n, P.sgn (.inr u) (.inl x) = -P.sgn (.inr (nxt u)) (.inl x) := by
    intro u
    have h := halt (nxt u)
    rw [prv_nxt] at h
    exact h
  have ne_step : ∀ u : Fin n, P.sgn (.inr u) (.inl x) ≠ P.sgn (.inr (nxt u)) (.inl x) := by
    intro u h
    have h2 := step u
    rcases unit u with e | e <;> rw [e] at h h2 <;> linarith
  by_cases h1 : w = nxt v
  · subst h1
    rw [(cupLegs_adj hm hn P hK x hx v (halt v) (step v)).1, if_neg (ne_step v)]
  by_cases h2 : v = nxt w
  · subst h2
    rw [(cupLegs_adj hm hn P hK x hx w (halt w) (step w)).2,
      if_neg (fun h => ne_step w h.symm)]
  have hvp : v ≠ prv w := fun h => h1 (by rw [h, nxt_prv])
  have hwp : w ≠ prv v := fun h => h2 (by rw [h, nxt_prv])
  rw [cupCross_all hm hn P hK x hx v w hvw hvp hwp (halt v) (halt w)]
  unfold cupDiag
  have e : (decide (P.sgn (.inr w) (.inl x) = 1) = decide (P.sgn (.inr v) (.inl x) = 1)) ↔
      P.sgn (.inr v) (.inl x) = P.sgn (.inr w) (.inl x) := by
    rcases unit v with a | a <;> rcases unit w with b | b <;> rw [a, b] <;> simp
  by_cases h : P.sgn (.inr v) (.inl x) = P.sgn (.inr w) (.inl x)
  · rw [if_pos (e.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (e.mp h')), if_neg h]

section Count

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The cup of `B_a` that carries its crossing with `B_b` along the cut `A_x`: the cup at the
head `b_{a+1}` when `B_b` lies after the cut along `B_a`, the cup at the tail `b_a` otherwise. -/
def cupOf (P : Pattern (eight hm hn)) (x : Fin m) (a b : Fin n) : Fin n :=
  if P.lt (.inr a) (.inl x) (.inr b) = true then nxt a else a

/-- The signed meeting of `B_a` and `B_b` on the cups at `b_v` and `b_w`. -/
def cupTerm (P : Pattern (eight hm hn)) (x : Fin m) (v w a b : Fin n) : ℤ :=
  if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b = v ∧ cupOf P x b a = w then
    P.sgn (.inr a) (.inr b) else 0

theorem cupOf_prv (P : Pattern (eight hm hn)) (x : Fin m) (v b : Fin n) :
    cupOf P x (prv v) b = v ↔ P.lt (.inr (prv v)) (.inl x) (.inr b) = true := by
  unfold cupOf
  by_cases h : P.lt (.inr (prv v)) (.inl x) (.inr b) = true
  · rw [if_pos h, nxt_prv]
    exact iff_of_true rfl h
  · rw [if_neg h]
    exact iff_of_false (prv_ne_self (by omega) v) h

theorem cupOf_self (P : Pattern (eight hm hn)) (x : Fin m) (v b : Fin n) :
    cupOf P x v b = v ↔ P.lt (.inr v) (.inl x) (.inr b) = false := by
  unfold cupOf
  by_cases h : P.lt (.inr v) (.inl x) (.inr b) = true
  · rw [if_pos h]
    exact iff_of_false (nxt_ne_self (by omega) v) (by simp [h])
  · rw [if_neg h]
    exact iff_of_true rfl (by simpa using h)

theorem cupOf_mem (P : Pattern (eight hm hn)) (x : Fin m) (a b v : Fin n)
    (h : cupOf P x a b = v) : a = prv v ∨ a = v := by
  unfold cupOf at h
  split_ifs at h
  · left
    rw [← h, prv_nxt]
  · right
    exact h

theorem cupOf_ne (P : Pattern (eight hm hn)) (x : Fin m) (a b : Fin n)
    (h : (eight hm hn).Indep (.inr a) (.inr b)) : cupOf P x a b ≠ cupOf P x b a := by
  have r := (indep_rr a b).mp h
  unfold cupOf
  split_ifs
  · exact r.2.2.2.2
  · exact r.2.2.2.1
  · exact r.2.2.1
  · exact r.1

theorem lt_flipB (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (a b : Fin n)
    (hab : (eight hm hn).Indep (.inr a) (.inr b)) :
    P.lt (.inr a) (.inr b) (.inl x) = !P.lt (.inr a) (.inl x) (.inr b) :=
  lt_flip P ((indep_rl _ _).mpr (fun h => hx h.1)) hab Sum.inl_ne_inr

/-- **Double count, one pair of cups.** `cupLegs` is the signed number of independent pairs of
B-edges whose crossing lies on the cups at `b_v` and `b_w`. -/
theorem cupLegs_sum (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v w : Fin n) :
    cupLegs P x v w = ∑ a : Fin n, ∑ b : Fin n, cupTerm P x v w a b := by
  have hpv : prv v ≠ v := prv_ne_self (by omega) v
  have hpw : prv w ≠ w := prv_ne_self (by omega) w
  have za : ∀ a : Fin n, a ≠ prv v → a ≠ v → (∑ b : Fin n, cupTerm P x v w a b) = 0 := by
    intro a h1 h2
    refine Finset.sum_eq_zero (fun b _ => if_neg ?_)
    rintro ⟨-, e, -⟩
    rcases cupOf_mem P x a b v e with h | h
    exacts [h1 h, h2 h]
  have zb : ∀ a b : Fin n, b ≠ prv w → b ≠ w → cupTerm P x v w a b = 0 := by
    intro a b h1 h2
    refine if_neg ?_
    rintro ⟨-, -, e⟩
    rcases cupOf_mem P x b a w e with h | h
    exacts [h1 h, h2 h]
  have s1 : (∑ a : Fin n, ∑ b : Fin n, cupTerm P x v w a b) =
      (∑ b : Fin n, cupTerm P x v w (prv v) b) + ∑ b : Fin n, cupTerm P x v w v b :=
    Fintype.sum_eq_add (prv v) v hpv (fun a ha => za a ha.1 ha.2)
  have s2 : ∀ a : Fin n, (∑ b : Fin n, cupTerm P x v w a b) =
      cupTerm P x v w a (prv w) + cupTerm P x v w a w :=
    fun a => Fintype.sum_eq_add (prv w) w hpw (fun b hb => zb a b hb.1 hb.2)
  rw [s1, s2, s2]
  unfold cupTerm
  simp only [cupOf_prv, cupOf_self]
  unfold cupLegs
  have t2 : (if (eight hm hn).Indep (.inr (prv v)) (.inr w) ∧
        P.lt (.inr (prv v)) (.inl x) (.inr w) = true ∧
        P.lt (.inr w) (.inr (prv v)) (.inl x) = true
      then P.sgn (.inr (prv v)) (.inr w) else 0) =
      (if (eight hm hn).Indep (.inr (prv v)) (.inr w) ∧
        P.lt (.inr (prv v)) (.inl x) (.inr w) = true ∧
        P.lt (.inr w) (.inl x) (.inr (prv v)) = false
      then P.sgn (.inr (prv v)) (.inr w) else 0) := by
    by_cases h : (eight hm hn).Indep (.inr (prv v)) (.inr w)
    · rw [lt_flipB P x hx _ _ (Gen.indep_comm.mp h)]
      cases P.lt (.inr w) (.inl x) (.inr (prv v)) <;> simp
    · simp [h]
  have t3 : (if (eight hm hn).Indep (.inr v) (.inr (prv w)) ∧
        P.lt (.inr v) (.inr (prv w)) (.inl x) = true ∧
        P.lt (.inr (prv w)) (.inl x) (.inr v) = true
      then P.sgn (.inr v) (.inr (prv w)) else 0) =
      (if (eight hm hn).Indep (.inr v) (.inr (prv w)) ∧
        P.lt (.inr v) (.inl x) (.inr (prv w)) = false ∧
        P.lt (.inr (prv w)) (.inl x) (.inr v) = true
      then P.sgn (.inr v) (.inr (prv w)) else 0) := by
    by_cases h : (eight hm hn).Indep (.inr v) (.inr (prv w))
    · rw [lt_flipB P x hx _ _ h]
      cases P.lt (.inr v) (.inl x) (.inr (prv w)) <;> simp
    · simp [h]
  have t4 : (if (eight hm hn).Indep (.inr v) (.inr w) ∧
        P.lt (.inr v) (.inr w) (.inl x) = true ∧
        P.lt (.inr w) (.inr v) (.inl x) = true
      then P.sgn (.inr v) (.inr w) else 0) =
      (if (eight hm hn).Indep (.inr v) (.inr w) ∧
        P.lt (.inr v) (.inl x) (.inr w) = false ∧
        P.lt (.inr w) (.inl x) (.inr v) = false
      then P.sgn (.inr v) (.inr w) else 0) := by
    by_cases h : (eight hm hn).Indep (.inr v) (.inr w)
    · rw [lt_flipB P x hx _ _ h, lt_flipB P x hx _ _ (Gen.indep_comm.mp h)]
      cases P.lt (.inr v) (.inl x) (.inr w) <;>
        cases P.lt (.inr w) (.inl x) (.inr v) <;> simp
    · simp [h]
  rw [t2, t3, t4]
  ring

theorem sum_swap4 (F : Fin n → Fin n → Fin n → Fin n → ℤ) :
    (∑ v : Fin n, ∑ w : Fin n, ∑ a : Fin n, ∑ b : Fin n, F v w a b) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ v : Fin n, ∑ w : Fin n, F v w a b := by
  calc (∑ v : Fin n, ∑ w : Fin n, ∑ a : Fin n, ∑ b : Fin n, F v w a b)
      = ∑ v : Fin n, ∑ a : Fin n, ∑ w : Fin n, ∑ b : Fin n, F v w a b :=
        Finset.sum_congr rfl (fun v _ => Finset.sum_comm)
    _ = ∑ a : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ b : Fin n, F v w a b := Finset.sum_comm
    _ = ∑ a : Fin n, ∑ v : Fin n, ∑ b : Fin n, ∑ w : Fin n, F v w a b :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun v _ => Finset.sum_comm))
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ v : Fin n, ∑ w : Fin n, F v w a b :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

/-- **Double count, all pairs of cups.** The sum of `cupLegs` over the pairs `v < w` is the signed
number of independent pairs `(a, b)` of B-edges with `cupOf a b < cupOf b a`. -/
theorem cupLegs_total (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) :
    (∑ v : Fin n, ∑ w : Fin n, if v < w then cupLegs P x v w else 0) =
      ∑ a : Fin n, ∑ b : Fin n,
        if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b < cupOf P x b a then
          P.sgn (.inr a) (.inr b) else 0 := by
  have inner : ∀ a b : Fin n,
      (∑ v : Fin n, ∑ w : Fin n, if v < w then cupTerm P x v w a b else 0) =
      if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b < cupOf P x b a then
        P.sgn (.inr a) (.inr b) else 0 := by
    intro a b
    unfold cupTerm
    rw [Finset.sum_eq_single (cupOf P x a b)]
    · rw [Finset.sum_eq_single (cupOf P x b a)]
      · by_cases h : (eight hm hn).Indep (.inr a) (.inr b) <;>
          by_cases h' : cupOf P x a b < cupOf P x b a <;> simp [h, h']
      · intro w _ hw
        simp [Ne.symm hw]
      · simp
    · intro v _ hv
      refine Finset.sum_eq_zero (fun w _ => ?_)
      simp [Ne.symm hv]
    · simp
  calc (∑ v : Fin n, ∑ w : Fin n, if v < w then cupLegs P x v w else 0)
      = ∑ v : Fin n, ∑ w : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          if v < w then cupTerm P x v w a b else 0 := by
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
        rw [cupLegs_sum P x hx v w]
        by_cases h : v < w <;> simp [h]
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          if v < w then cupTerm P x v w a b else 0 :=
        sum_swap4 (fun v w a b => if v < w then cupTerm P x v w a b else 0)
    _ = _ := Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => inner a b))

end Count

/-- Two sums over ordered pairs agree when the symmetrized summands agree. -/
theorem pair_swap_sum (f g : Fin n → Fin n → ℤ) (h : ∀ a b, f a b + f b a = g a b + g b a) :
    (∑ a : Fin n, ∑ b : Fin n, f a b) = ∑ a : Fin n, ∑ b : Fin n, g a b := by
  have sf : (∑ a : Fin n, ∑ b : Fin n, f b a) = ∑ a : Fin n, ∑ b : Fin n, f a b :=
    Finset.sum_comm
  have sg : (∑ a : Fin n, ∑ b : Fin n, g b a) = ∑ a : Fin n, ∑ b : Fin n, g a b :=
    Finset.sum_comm
  have e : (∑ a : Fin n, ∑ b : Fin n, (f a b + f b a)) =
      ∑ a : Fin n, ∑ b : Fin n, (g a b + g b a) :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => h a b))
  simp only [Finset.sum_add_distrib] at e
  linarith

theorem cast_sum2_congr (f g : Fin n → Fin n → ℤ)
    (h : ∀ a b, ((f a b : ℤ) : ZMod 2) = ((g a b : ℤ) : ZMod 2)) :
    ((∑ a : Fin n, ∑ b : Fin n, f a b : ℤ) : ZMod 2) =
      ((∑ a : Fin n, ∑ b : Fin n, g a b : ℤ) : ZMod 2) := by
  simp only [Int.cast_sum]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => h a b))

theorem zmod2_abs (d : ℤ) : ((|d| : ℤ) : ZMod 2) = ((d : ℤ) : ZMod 2) := by
  rcases abs_choice d with h | h
  · rw [h]
  · rw [h, Int.cast_neg]
    exact ZMod.neg_eq_self_mod_two _

theorem zmod2_unit (s : ℤ) (h : s = 1 ∨ s = -1) : ((s : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
  rcases h with h | h
  · rw [h]
  · rw [h, Int.cast_neg]
    exact ZMod.neg_eq_self_mod_two _

/-- **The parity law of interleaving cups.** For every `m, n ≥ 3`, every pattern with (K2) on
`C_m ∨ C_n` and every cut `A_x` off the hub that changes sign at every vertex of `B`: the number of
pairs of cups `v < w` with one sign of the cut whose chords interleave along `A_x` has the parity
of the number of independent pairs of edges of `C_n`. -/
theorem cupCount_parity (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (x : Fin m) (hx : ¬ AtHub x)
    (halt : ∀ u : Fin n, P.sgn (.inr (prv u)) (.inl x) = -P.sgn (.inr u) (.inl x)) :
    ((∑ v : Fin n, ∑ w : Fin n,
        if v < w ∧ P.sgn (.inr v) (.inl x) = P.sgn (.inr w) (.inl x) then
          |cupDiag P x v w| else 0 : ℤ) : ZMod 2) =
      ((∑ a : Fin n, ∑ b : Fin n,
        if RankParity.Indep a b ∧ a < b then (1 : ℤ) else 0 : ℤ) : ZMod 2) := by
  have unit : ∀ u : Fin n, P.sgn (.inr u) (.inl x) = 1 ∨ P.sgn (.inr u) (.inl x) = -1 :=
    fun u => P.sgn_unit _ _ ((indep_rl _ _).mpr (fun h => hx h.1))
  have e1 : (∑ v : Fin n, ∑ w : Fin n, if v < w then cupLegs P x v w else 0) =
      ∑ v : Fin n, ∑ w : Fin n,
        if v < w ∧ P.sgn (.inr v) (.inl x) = P.sgn (.inr w) (.inl x) then
          P.sgn (.inr v) (.inl x) * cupDiag P x v w else 0 := by
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
    by_cases h : v < w
    · rw [if_pos h, cupLegs_alt hm hn P hK x hx halt v w (ne_of_lt h)]
      by_cases h' : P.sgn (.inr v) (.inl x) = P.sgn (.inr w) (.inl x)
      · rw [if_pos h', if_pos ⟨h, h'⟩]
      · rw [if_neg h', if_neg (fun k => h' k.2)]
    · rw [if_neg h, if_neg (fun k => h k.1)]
  have e3 : (∑ a : Fin n, ∑ b : Fin n,
        if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b < cupOf P x b a then
          (1 : ℤ) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if RankParity.Indep a b ∧ a < b then (1 : ℤ) else 0 := by
    refine pair_swap_sum _ _ (fun a b => ?_)
    by_cases h : RankParity.Indep a b
    · have h' : (eight hm hn).Indep (.inr a) (.inr b) := (indep_rr a b).mpr h
      have hs : (eight hm hn).Indep (.inr b) (.inr a) := Gen.indep_comm.mp h'
      have hr : RankParity.Indep b a := (indep_rr b a).mp hs
      have hne := cupOf_ne P x a b h'
      have hab : a ≠ b := h.1
      rcases lt_or_gt_of_ne hne with c | c <;> rcases lt_or_gt_of_ne hab with d | d <;>
        simp [h, h', hs, hr, c, d, _root_.lt_asymm c, _root_.lt_asymm d]
    · have h' : ¬ (eight hm hn).Indep (.inr a) (.inr b) := fun k => h ((indep_rr a b).mp k)
      have hs : ¬ (eight hm hn).Indep (.inr b) (.inr a) := fun k => h' (Gen.indep_comm.mp k)
      have hr : ¬ RankParity.Indep b a := fun k => hs ((indep_rr b a).mpr k)
      simp [h, h', hs, hr]
  calc ((∑ v : Fin n, ∑ w : Fin n,
        if v < w ∧ P.sgn (.inr v) (.inl x) = P.sgn (.inr w) (.inl x) then
          |cupDiag P x v w| else 0 : ℤ) : ZMod 2)
      = ((∑ v : Fin n, ∑ w : Fin n,
          if v < w ∧ P.sgn (.inr v) (.inl x) = P.sgn (.inr w) (.inl x) then
            P.sgn (.inr v) (.inl x) * cupDiag P x v w else 0 : ℤ) : ZMod 2) := by
        refine cast_sum2_congr _ _ (fun v w => ?_)
        split_ifs with h
        · rw [zmod2_abs, Int.cast_mul, zmod2_unit _ (unit v), Int.cast_one, one_mul]
        · rfl
    _ = ((∑ v : Fin n, ∑ w : Fin n, if v < w then cupLegs P x v w else 0 : ℤ) : ZMod 2) := by
        rw [e1]
    _ = ((∑ a : Fin n, ∑ b : Fin n,
          if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b < cupOf P x b a then
            P.sgn (.inr a) (.inr b) else 0 : ℤ) : ZMod 2) := by
        rw [cupLegs_total P x hx]
    _ = ((∑ a : Fin n, ∑ b : Fin n,
          if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b < cupOf P x b a then
            (1 : ℤ) else 0 : ℤ) : ZMod 2) := by
        refine cast_sum2_congr _ _ (fun a b => ?_)
        split_ifs with h
        · exact zmod2_unit _ (P.sgn_unit _ _ h.1)
        · rfl
    _ = _ := by rw [e3]

/-- The independent pairs of edges of `C₁₀` (one fixed object, evaluated by `decide`). -/
theorem indepPairs_ten :
    (∑ a : Fin 10, ∑ b : Fin 10, if RankParity.Indep a b ∧ a < b then (1 : ℤ) else 0) = 35 := by
  decide

/-- **The odd cup count.**
On the zigzag class, along every station the number of pairs of cups of one
parity whose chords interleave is odd. The residue of `35` modulo `2` is evaluated by `decide`. -/
theorem cupCount_zigzag (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hZ : ZigClass P) (x : Fin 10) (hx : ¬ AtHub x) :
    ((∑ v : Fin 10, ∑ w : Fin 10,
        if v < w ∧ v.val % 2 = w.val % 2 then |cupDiag P x v w| else 0 : ℤ) : ZMod 2) = 1 := by
  have hσ : ∀ v : Fin 10, P.sgn (.inr v) (.inl x) = zigSgn v x := fun v => hZ.1 v x hx
  have halt : ∀ u : Fin 10, P.sgn (.inr (prv u)) (.inl x) = -P.sgn (.inr u) (.inl x) := by
    intro u
    rw [hσ, hσ, zigSgn_prv]
  have u0 := P.sgn_unit _ _ ((indep_rl (0 : Fin 10) x).mpr (fun h => hx h.1))
  rw [hσ] at u0
  have hc : besideLastSgn x = 1 ∨ besideLastSgn x = -1 := by
    unfold zigSgn at u0
    simpa using u0
  have par : ∀ v w : Fin 10,
      P.sgn (.inr v) (.inl x) = P.sgn (.inr w) (.inl x) ↔ v.val % 2 = w.val % 2 := by
    intro v w
    rw [hσ, hσ]
    unfold zigSgn
    rcases hc with h | h <;> rw [h] <;> split_ifs <;> constructor <;> intro k <;> omega
  have key := cupCount_parity _ _ P hK x hx halt
  have e : (∑ v : Fin 10, ∑ w : Fin 10,
        if v < w ∧ P.sgn (.inr v) (.inl x) = P.sgn (.inr w) (.inl x) then
          |cupDiag P x v w| else 0 : ℤ) =
      ∑ v : Fin 10, ∑ w : Fin 10,
        if v < w ∧ v.val % 2 = w.val % 2 then |cupDiag P x v w| else 0 :=
    Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => by simp only [par v w]))
  rw [← e, key, indepPairs_ten]
  decide

end ConwayThrackle.Gen.EightHub
