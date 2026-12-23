import ConwayThrackle.GenHubSwitch
import ConwayThrackle.GenCutSide

set_option autoImplicit false

/-!
# Re-signing a pattern: the adjacent-pair law stabilizer law

The adjacent-pair law (`adjacent_pair_law`) at a directed path `a → b → c` with a cut `r`
independent of all three reads `W = R`, with `W = [a ∥ c ∧ r <_a c ∧ a <_c r] sgn(a, c)` (`aplWin`,
GenCutSide) and `R = s_b ([s_a = s_b] β(b; a; c) + [s_b = s_c] β(b; c; a))` (`aplVal`, GenCutSide),
`s_x = sgn(x, r)`.

**The stabilizer law** (`stab_iff`): when `P` meets the adjacent-pair law at the instance, the
re-signed pattern meets it exactly when

* `β(b; a; c) ≠ 0 → φ(a, r) = φ(b, r)` (`b` extreme, `a` the middle one along `r`),
* `β(b; c; a) ≠ 0 → φ(c, r) = φ(b, r)` (`b` extreme, `c` the middle one), and
* `W ≠ 0 → φ(a, c) = φ(b, r)` (an active window).

Every clause is an the adjacent-pair law-linear equation in `φ`; which clauses are present is read
off the orders and the window of `P`. So the re-signings that keep every instance of the adjacent-pair law
instance of a fixed pattern form a linear subspace. `stab_of_condK2` is the necessity direction for
two patterns with (K2); its corollaries are `win_zero_of_condK2` (an active window pins `φ(a, c) =
φ(b, r)`: the oddness law as a law) and `pair_of_condK2` (an extreme `b` pins `φ` on itself and the
middle edge).

Laws for every graph and every pattern; no size parameter.
-/

namespace ConwayThrackle.ReSign

open ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- `(-1)^b`. -/
def fl (b : Bool) : ℤ := if b then -1 else 1

/-- The re-signed pattern: `sgn'(e, f) = (-1)^{φ(e, f)} sgn(e, f)`, orders and rotations kept. -/
def reSign (P : Pattern G) (φ : E → E → Bool) (hφ : ∀ e f, φ e f = φ f e) : Pattern G where
  sgn e f := fl (φ e f) * P.sgn e f
  lt := P.lt
  rot := P.rot
  sgn_unit e f h := by
    rcases P.sgn_unit e f h with h1 | h1 <;> cases φ e f <;> simp [fl, h1]
  sgn_anti e f h := by rw [P.sgn_anti e f h, hφ f e]; ring
  lt_dom := P.lt_dom
  lt_irrefl := P.lt_irrefl
  lt_trans := P.lt_trans
  lt_total := P.lt_total
  rot_dom := P.rot_dom
  rot_cyc := P.rot_cyc
  rot_asymm := P.rot_asymm
  rot_trans := P.rot_trans
  rot_total := P.rot_total

section Laws

variable (P : Pattern G) (φ : E → E → Bool) (hφ : ∀ e f, φ e f = φ f e)

omit [DecidableEq V] [DecidableEq E] in
theorem reSign_sgn (e f : E) : (reSign P φ hφ).sgn e f = fl (φ e f) * P.sgn e f := rfl

omit [DecidableEq V] [DecidableEq E] in
theorem reSign_lt : (reSign P φ hφ).lt = P.lt := rfl

/-- The window side changes by `(-1)^{φ(a, c)}`. -/
theorem aplWin_reSign (r a c : E) :
    aplWin (reSign P φ hφ) r a c = fl (φ a c) * aplWin P r a c := by
  change (if G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then fl (φ a c) * P.sgn a c
    else 0) = fl (φ a c) * (if G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then P.sgn a c
    else 0)
  split_ifs <;> simp

omit [DecidableEq V] [DecidableEq E] in
/-- The right side after the change, in the data of `P`. -/
theorem aplVal_reSign (r a b c : E) :
    aplVal (reSign P φ hφ) r a b c = fl (φ b r) * P.sgn b r *
      ((if fl (φ a r) * P.sgn a r = fl (φ b r) * P.sgn b r then beta P r b a c else 0) +
        (if fl (φ b r) * P.sgn b r = fl (φ c r) * P.sgn c r then beta P r b c a else 0)) := rfl

omit [DecidableEq V] [DecidableEq E] in
/-- `β` reads only the orders, which a re-signing keeps. -/
theorem beta_reSign (r x y w : E) : beta (reSign P φ hφ) r x y w = beta P r x y w := rfl

omit [DecidableEq V] [DecidableEq E] in
/-- At most one of `a`, `c` is strictly between the other two along `r`. -/
theorem beta_excl {r a b c : E} (h : beta P r b a c ≠ 0) : beta P r b c a = 0 := by
  unfold beta at h ⊢
  by_cases h1 : P.lt r b a = true ∧ P.lt r a c = true
  · have x1 : P.lt r c a = false := lt_asymm P h1.2
    have x3 : P.lt r c b = false := lt_asymm P (P.lt_trans _ _ _ _ h1.1 h1.2)
    simp [x1, x3]
  · by_cases h2 : P.lt r c a = true ∧ P.lt r a b = true
    · have x1 : P.lt r a c = false := lt_asymm P h2.1
      have x3 : P.lt r b c = false := lt_asymm P (P.lt_trans _ _ _ _ h2.1 h2.2)
      simp [x1, x3]
    · simp [h1, h2] at h

omit [DecidableEq V] [DecidableEq E] in
/-- `β` takes the values `0, ±1`. -/
theorem beta_val (r x y w : E) :
    beta P r x y w = 0 ∨ beta P r x y w = 1 ∨ beta P r x y w = -1 := by
  unfold beta
  split_ifs <;> simp

end Laws

/-- The core case: one middle edge `μ` against the extreme `b` (signs `sμ`, `sb`, changes `fμ`,
`fb`), the window change `fw`, and `W = R` before the change. -/
theorem core (sμ sb β W : ℤ) (hμ : sμ = 1 ∨ sμ = -1) (hb : sb = 1 ∨ sb = -1)
    (hβ : β = 1 ∨ β = -1) (fμ fb fw : Bool) (hW : W = sb * (if sμ = sb then β else 0)) :
    (fl fw * W = fl fb * sb * (if fl fμ * sμ = fl fb * sb then β else 0)) ↔
      (fμ = fb ∧ (W ≠ 0 → fw = fb)) := by
  subst hW
  rcases hμ with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hβ with rfl | rfl <;>
    cases fμ <;> cases fb <;> cases fw <;> simp [fl]

section Stab

variable (P : Pattern G) (φ : E → E → Bool) (hφ : ∀ e f, φ e f = φ f e)

/-- **The adjacent-pair law stabilizer law.** If `P` meets the adjacent-pair law at the path `a → b
 → c` and the cut `r` (all three independent of `r`), the re-signed pattern meets it there iff the
 three clauses hold. -/
theorem stab_iff {r a b c : E} (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r)
    (h : aplVal P r a b c = aplWin P r a c) :
    (aplVal (reSign P φ hφ) r a b c = aplWin (reSign P φ hφ) r a c ↔
      ((beta P r b a c ≠ 0 → φ a r = φ b r) ∧ (beta P r b c a ≠ 0 → φ c r = φ b r) ∧
        (aplWin P r a c ≠ 0 → φ a c = φ b r))) := by
  have sa := P.sgn_unit a r ia
  have sb := P.sgn_unit b r ib
  have sc := P.sgn_unit c r ic
  rw [aplWin_reSign, aplVal_reSign, eq_comm]
  unfold aplVal at h
  by_cases h1 : beta P r b a c = 0
  · by_cases h2 : beta P r b c a = 0
    · have hW : aplWin P r a c = 0 := by rw [← h, h1, h2]; simp
      rw [h1, h2, hW]
      simp
    · have hβ : beta P r b c a = 1 ∨ beta P r b c a = -1 := by
        rcases beta_val P r b c a with x | x | x
        · exact absurd x h2
        · exact Or.inl x
        · exact Or.inr x
      have hW : aplWin P r a c =
          P.sgn b r * (if P.sgn c r = P.sgn b r then beta P r b c a else 0) := by
        rw [← h, h1]
        by_cases e : P.sgn b r = P.sgn c r
        · simp [e]
        · have e' : ¬ P.sgn c r = P.sgn b r := fun x => e x.symm
          simp [e, e']
      have e1 : (fl (φ b r) * P.sgn b r * ((if fl (φ a r) * P.sgn a r = fl (φ b r) * P.sgn b r
            then beta P r b a c else 0) + (if fl (φ b r) * P.sgn b r = fl (φ c r) * P.sgn c r
            then beta P r b c a else 0))) =
          fl (φ b r) * P.sgn b r * (if fl (φ c r) * P.sgn c r = fl (φ b r) * P.sgn b r
            then beta P r b c a else 0) := by
        rw [h1]
        by_cases e : fl (φ b r) * P.sgn b r = fl (φ c r) * P.sgn c r
        · simp [e]
        · have e' : ¬ fl (φ c r) * P.sgn c r = fl (φ b r) * P.sgn b r := fun x => e x.symm
          simp [e, e']
      rw [e1, core (P.sgn c r) (P.sgn b r) (beta P r b c a) _ sc sb hβ (φ c r) (φ b r) (φ a c) hW]
      simp [h1, h2]
  · have h2 := beta_excl P h1
    have hβ : beta P r b a c = 1 ∨ beta P r b a c = -1 := by
      rcases beta_val P r b a c with x | x | x
      · exact absurd x h1
      · exact Or.inl x
      · exact Or.inr x
    have hW : aplWin P r a c =
        P.sgn b r * (if P.sgn a r = P.sgn b r then beta P r b a c else 0) := by
      rw [← h, h2]; simp
    rw [h2]
    simp only [ite_self, add_zero]
    rw [core (P.sgn a r) (P.sgn b r) (beta P r b a c) _ sa sb hβ (φ a r) (φ b r) (φ a c) hW]
    simp [h1]

/-- **Necessity for two (K2)-patterns.** If `P` and its re-signing both meet (K2), every instance of the adjacent-pair law instance `(a, b, c; r)` gives the three clauses of the stabilizer law. -/
theorem stab_of_condK2 (hK : CondK2 P) (hK' : CondK2 (reSign P φ hφ)) {r a b c : E} {u v : V}
    (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v) (hc : G.tl c = v)
    (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r) (hac : a ≠ c) :
    (beta P r b a c ≠ 0 → φ a r = φ b r) ∧ (beta P r b c a ≠ 0 → φ c r = φ b r) ∧
      (aplWin P r a c ≠ 0 → φ a c = φ b r) :=
  (stab_iff P φ hφ ia ib ic (aplVal_eq P hK ha hb hb' hc ia ib ic hac)).mp
    (aplVal_eq (reSign P φ hφ) hK' ha hb hb' hc ia ib ic hac)

/-- **Oddness law** : for two (K2)-patterns related by a re-signing with `φ(a, c) ≠ φ(b, r)`, the
 window of `(a, c)` at `r` is inactive. -/
theorem win_zero_of_condK2 (hK : CondK2 P) (hK' : CondK2 (reSign P φ hφ)) {r a b c : E}
    {u v : V} (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v) (hc : G.tl c = v)
    (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r) (hac : a ≠ c)
    (hne : φ a c ≠ φ b r) : aplWin P r a c = 0 := by
  by_contra hw
  exact hne ((stab_of_condK2 P φ hφ hK hK' ha hb hb' hc ia ib ic hac).2.2 hw)

/-- **Pair law**: for two (K2)-patterns related by a re-signing, an edge `b` extreme along `r`
with middle `a` (resp. `c`) has `φ(a, r) = φ(b, r)` (resp. `φ(c, r) = φ(b, r)`). -/
theorem pair_of_condK2 (hK : CondK2 P) (hK' : CondK2 (reSign P φ hφ)) {r a b c : E} {u v : V}
    (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v) (hc : G.tl c = v)
    (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r) (hac : a ≠ c) :
    (beta P r b a c ≠ 0 → φ a r = φ b r) ∧ (beta P r b c a ≠ 0 → φ c r = φ b r) :=
  ⟨(stab_of_condK2 P φ hφ hK hK' ha hb hb' hc ia ib ic hac).1,
    (stab_of_condK2 P φ hφ hK hK' ha hb hb' hc ia ib ic hac).2.1⟩

end Stab

end ConwayThrackle.ReSign
