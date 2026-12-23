import ConwayThrackle.GenRegime

set_option autoImplicit false

/-!
# The adjacent-pair law of (K2)

Let `a → b → c` be a directed path (`hd a = u = tl b`, `hd b = v = tl c`) with all three edges
independent of an edge `r`. Condition (K2) at `(r; u, v)` with the edges `a, b` at `u` and `b, c` at
`v` has one term on its left-hand side, the pair `(a, c)` (the other three pairs touch), and its
right-hand side is a closed form in the three signs `sₓ = sgn(x, r)` and the order of `a, b, c`
along `r` (`apl_rhs`):

`[r <_a c] [a <_c r] [a ∥ c] sgn(a, c) = s_b ([s_a = s_b] β(b; a; c) + [s_b = s_c] β(b; c; a))`,

`β(x; y; w) = [x <ᵣ y ∧ y <ᵣ w] - [w <ᵣ y ∧ y <ᵣ x]` (`adjacent_pair_law`). The proof of `apl_rhs`
is a case split on the three signs and the three comparisons along `r` (a constant number of cases,
independent of every size parameter); the left-hand side is read off the definitions.
-/

namespace ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- `β(x; y; w) = [x <ᵣ y ∧ y <ᵣ w] - [w <ᵣ y ∧ y <ᵣ x]`: `y` lies between `x` and `w` along `r`,
with the sign of the direction. -/
def beta (P : Pattern G) (r x y w : E) : ℤ :=
  (if P.lt r x y = true ∧ P.lt r y w = true then 1 else 0) -
    (if P.lt r w y = true ∧ P.lt r y x = true then 1 else 0)

section APL

variable (P : Pattern G) {r a b c : E} {u v : V}

omit [DecidableEq V] [DecidableEq E] in
theorem lt_flip {x y : E} (hx : G.Indep r x) (hy : G.Indep r y) (hxy : x ≠ y) :
    P.lt r y x = !P.lt r x y := by
  rcases P.lt_total r x y hx hy hxy with h | h
  · rw [h, lt_asymm P h]; rfl
  · rw [h, lt_asymm P h]; rfl

/-- **The right-hand side of (K2) at an adjacent pair of vertices, closed form.** -/
theorem apl_rhs (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v) (hc : G.tl c = v)
    (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    ((if between P r (legEnd P r b v) (legEnd P r a u) (legEnd P r b u) then 1 else 0 : ℤ)
      - (if between P r (legEnd P r c v) (legEnd P r a u) (legEnd P r b u) then 1 else 0))
      = P.sgn b r * ((if P.sgn a r = P.sgn b r then beta P r b a c else 0) +
          (if P.sgn b r = P.sgn c r then beta P r b c a else 0)) := by
  rw [legEnd_head P hb' ib, legEnd_head P ha ia, legEnd_tail P hb ib, legEnd_tail P hc ic]
  have ia' := indep_comm.mp ia
  have ib' := indep_comm.mp ib
  have ic' := indep_comm.mp ic
  have fba := lt_flip P ia' ib' hab
  have fcb := lt_flip P ib' ic' hbc
  have fca := lt_flip P ia' ic' hac
  have t1 : P.lt r a b = true → P.lt r b c = true → P.lt r a c = true :=
    fun h1 h2 => P.lt_trans _ _ _ _ h1 h2
  have t2 : P.lt r c b = true → P.lt r b a = true → P.lt r c a = true :=
    fun h1 h2 => P.lt_trans _ _ _ _ h1 h2
  unfold beta
  rcases P.sgn_unit a r ia with sa | sa <;> rcases P.sgn_unit b r ib with sb | sb <;>
    rcases P.sgn_unit c r ic with sc | sc <;>
    cases x : P.lt r a b <;> cases y : P.lt r b c <;> cases w : P.lt r a c <;>
    simp_all [between, prec, block]

/-- The left-hand side of (K2) at an adjacent pair: the one term of `(a, c)`. -/
theorem apl_lhs (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v) (hc : G.tl c = v)
    (ia : G.Indep a r) (ic : G.Indep c r) :
    term P r u v a b (epsIn G a u) (epsIn G b v)
        + term P r u v a c (epsIn G a u) (epsOut G c v)
        + term P r u v b b (epsOut G b u) (epsIn G b v)
        + term P r u v b c (epsOut G b u) (epsOut G c v)
      = if G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then P.sgn a c else 0 := by
  have hab : ¬ G.Indep a b := fun h => h.2.2.2.1 (ha.trans hb.symm)
  have hbc : ¬ G.Indep b c := fun h => h.2.2.2.1 (hb'.trans hc.symm)
  have hbb : ¬ G.Indep b b := fun h => h.1 rfl
  have e1 : epsIn G a u = 1 := by unfold epsIn; rw [if_pos ha]
  have e2 : epsOut G c v = 1 := by unfold epsOut; rw [if_pos hc]
  have hu : u ≠ G.tl a := fun h => G.tl_ne_hd a (h.symm.trans ha.symm)
  have hv : v ≠ G.hd c := fun h => G.tl_ne_hd c (hc.trans h)
  have m1 : MeetsLeg P r a u c ↔ P.lt a r c = true := by
    unfold MeetsLeg
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd ia h
      · exact absurd h hu
      · exact h
    · exact fun h => Or.inr (Or.inr ⟨ha.symm, h⟩)
  have m2 : MeetsLeg P r c v a ↔ P.lt c a r = true := by
    unfold MeetsLeg
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd ic h
      · exact h
      · exact absurd h hv
    · exact fun h => Or.inr (Or.inl ⟨hc.symm, h⟩)
  have t1 : term P r u v a b (epsIn G a u) (epsIn G b v) = 0 := by
    unfold term; rw [if_neg (fun h => hab h.1)]
  have t3 : term P r u v b b (epsOut G b u) (epsIn G b v) = 0 := by
    unfold term; rw [if_neg (fun h => hbb h.1)]
  have t4 : term P r u v b c (epsOut G b u) (epsOut G c v) = 0 := by
    unfold term; rw [if_neg (fun h => hbc h.1)]
  have t2 : term P r u v a c (epsIn G a u) (epsOut G c v) =
      if G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then P.sgn a c else 0 := by
    unfold term
    rw [e1, e2, one_mul, one_mul]
    simp only [m1, m2]
  rw [t1, t2, t3, t4, zero_add, add_zero, add_zero]

/-- **Adjacent-pair law.** For a pattern with (K2), a directed path `a → b → c` with all three edges
 independent of `r`: `[a ∥ c ∧ r <_a c ∧ a <_c r] sgn(a, c) = s_b ([s_a = s_b] β(b; a; c) + [s_b =
 s_c] β(b; c; a))`. -/
theorem adjacent_pair_law (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u)
    (hb' : G.hd b = v) (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r)
    (ic : G.Indep c r) (hac : a ≠ c) :
    (if G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then P.sgn a c else 0) =
      P.sgn b r * ((if P.sgn a r = P.sgn b r then beta P r b a c else 0) +
        (if P.sgn b r = P.sgn c r then beta P r b c a else 0)) := by
  have hab := ne_of_head_tail ha hb
  have hbc := ne_of_head_tail hb' hc
  have huv : u ≠ v := fun h => G.tl_ne_hd b (hb.trans (h.trans hb'.symm))
  have k := hK r u v huv (hb ▸ ib.2.1) (hb ▸ ib.2.2.1) (hb' ▸ ib.2.2.2.1) (hb' ▸ ib.2.2.2.2)
    a b b c hab (Or.inr ha.symm) (Or.inl hb.symm) hbc (Or.inr hb'.symm) (Or.inl hc.symm)
  rw [apl_lhs P ha hb hb' hc ia ic, apl_rhs P ha hb hb' hc ia ib ic hab hbc hac] at k
  exact k

end APL

end ConwayThrackle.Gen
