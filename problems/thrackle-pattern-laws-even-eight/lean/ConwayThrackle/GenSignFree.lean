import ConwayThrackle.GenMalNo
import ConwayThrackle.GenBlock

set_option autoImplicit false

/-!
The sign law asked for there is `CondK P → BlockTable P A B → sgn(A_{n-2}, B_0) = -sgn(B_{m-2},
A_0)` on the even-even figure-eight, to be derived from the named system `N`: the adjacent-pair law
(`adjacent_pair_law`) at `(A_{n-3}, A_{n-2}, A_{n-1}; B_j)` and `(A_{n-2}, A_{n-1}, A_0; B_j)` for
`1 ≤ j ≤ m-2` and at `(A_{n-2}, A_{n-1}, B_0; B_j)` for `2 ≤ j ≤ m-2` (`block_hub_c`).

In `N` the entry `sgn(B_{m-2}, A_0)` occurs once, as `s_c` in `(A_{n-2}, A_{n-1}, A_0; B_{m-2})`,
multiplied by `β_{B_{m-2}}(A_{n-1}; A_0; A_{n-2})`. So no derivation of the sign law from `N`,
`BlockTable` and `ρ₀` exists at `p = q = 3`, hence none uniform in `p, q`.

`T'` fails the adjacent-pair law at `(A_5, A_0, A_1; B_4)` and the alternating sums(1)
(`rnd_apl_fail`, `rnd_mal_fail`); so `T'` is not a (K)-pattern (`signFree_not_condK2`), and the
class is excluded. These two failures name the places where a derivation of the sign law can read
`sgn(B_{m-2}, A_0)`.
-/

namespace ConwayThrackle.SignFree

open ConwayThrackle.RankParity (nxt prv)
open ConwayThrackle.MalNo

/-- The one pair of cross signs that `T'` negates: `(A_0, B_4)` and `(B_4, A_0)`. -/
def flp (e f : Fin 6 ⊕ Fin 6) : Bool :=
  (e == .inl 0 && f == .inr 4) || (e == .inr 4 && f == .inl 0)

/-- **The table `T'`**: `T` with the pair `(A_0, B_4)` of cross signs negated; orders and rotations are
 those of `T`. -/
def T' : Gen.Pattern G8 :=
  { T with
    sgn := fun e f => if flp e f then -tsgn e f else tsgn e f
    sgn_unit := by decide
    sgn_anti := by decide }

/-- The left side of the adjacent-pair law (`adjacent_pair_law`) on a pattern of the eight. -/
def aplL (P : Gen.Pattern G8) (a c r : Fin 6 ⊕ Fin 6) : ℤ :=
  if G8.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then P.sgn a c else 0

/-- The right side of the adjacent-pair law on a pattern of the eight. -/
def aplR (P : Gen.Pattern G8) (a b c r : Fin 6 ⊕ Fin 6) : ℤ :=
  P.sgn b r * ((if P.sgn a r = P.sgn b r then Gen.beta P r b a c else 0) +
    (if P.sgn b r = P.sgn c r then Gen.beta P r b c a else 0))

def Named (P : Gen.Pattern G8) : Prop :=
  ∀ j : Fin 6, j ≠ 0 → j ≠ 5 →
    aplL P (cA.a 3) (cA.a 5) (cB.a j) = aplR P (cA.a 3) (cA.a 4) (cA.a 5) (cB.a j) ∧
    aplL P (cA.a 4) (cA.a 0) (cB.a j) = aplR P (cA.a 4) (cA.a 5) (cA.a 0) (cB.a j) ∧
    (j ≠ 1 → aplL P (cA.a 4) (cB.a 0) (cB.a j) = aplR P (cA.a 4) (cA.a 5) (cB.a 0) (cB.a j))

/-- Every equation of `N` is an instance of the adjacent-pair law: `F2Inst` of `GenMalNo` (path,
 independence of the three edges from the cut, `a ≠ c`) holds at each of them. -/
theorem named_are_F2 : ∀ j : Fin 6, j ≠ 0 → j ≠ 5 →
    F2Inst (cA.a 3) (cA.a 4) (cA.a 5) (cB.a j) ∧ F2Inst (cA.a 4) (cA.a 5) (cA.a 0) (cB.a j) ∧
      (j ≠ 1 → F2Inst (cA.a 4) (cA.a 5) (cB.a 0) (cB.a j)) := by
  decide

/-- `T'` satisfies `N`. -/
theorem named_T' : Named T' := by
  unfold Named
  decide

/-- Along an edge of `B` the crossings with `A` form one block of `T'`. -/
theorem block_BA : Gen.Block T' (fun e => ∃ t, cB.a t = e) (fun e => ∃ k, cA.a k = e) := by
  intro e f g k he hf hg hk
  obtain ⟨t, rfl⟩ := he
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨y, rfl⟩ := hg
  obtain ⟨s, rfl⟩ := hk
  revert t x y s
  decide

/-- Along an edge of `A` the crossings with `B` form one block of `T'`. -/
theorem block_AB : Gen.Block T' (fun e => ∃ k, cA.a k = e) (fun e => ∃ t, cB.a t = e) := by
  intro e f g k he hf hg hk
  obtain ⟨t, rfl⟩ := he
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨y, rfl⟩ := hg
  obtain ⟨s, rfl⟩ := hk
  revert t x y s
  decide

/-- The hub rotation of `T'` is `ρ₀` (the hypothesis `hρ` of `mal_eight`). -/
theorem rho0_T' :
    T'.rot (cB.v 0) (cA.a (prv 0)) (cA.a 0) (cB.a (prv 0)) = true ∧
      T'.rot (cB.v 0) (cA.a (prv 0)) (cB.a (prv 0)) (cB.a 0) = true := by
  decide

/-- The two hub signs of `T'` are equal: `sgn(A_4, B_0) = sgn(B_4, A_0) = -1`. -/
theorem sigma_T' : T'.sgn (cA.a 4) (cB.a 0) = -1 ∧ T'.sgn (cB.a 4) (cA.a 0) = -1 := by
  decide

/-- On `T` itself the two hub signs are opposite. -/
theorem sigma_T : T.sgn (cA.a 4) (cB.a 0) = -1 ∧ T.sgn (cB.a 4) (cA.a 0) = 1 := by
  decide

/-- **The sign law is not a consequence of `N`**: a block table with `ρ₀` at the hub satisfying
every equation of `N` with `sgn(A_4, B_0) = sgn(B_4, A_0)`. -/
theorem signLaw_not_of_named :
    ∃ P : Gen.Pattern G8,
      Gen.BlockTable P (fun e => ∃ t, cB.a t = e) (fun e => ∃ k, cA.a k = e) ∧
      (P.rot (cB.v 0) (cA.a (prv 0)) (cA.a 0) (cB.a (prv 0)) = true ∧
        P.rot (cB.v 0) (cA.a (prv 0)) (cB.a (prv 0)) (cB.a 0) = true) ∧
      Named P ∧ P.sgn (cA.a 4) (cB.a 0) = P.sgn (cB.a 4) (cA.a 0) :=
  ⟨T', ⟨block_BA, block_AB⟩, rho0_T', named_T', sigma_T'.1.trans sigma_T'.2.symm⟩

/-- The adjacent-pair law fails on `T'` at `(A_5, A_0, A_1; B_4)`. -/
theorem rnd_apl_fail :
    aplL T' (cA.a 5) (cA.a 1) (cB.a 4) ≠ aplR T' (cA.a 5) (cA.a 0) (cA.a 1) (cB.a 4) := by
  decide

/-- The alternating sums(1) fails on `T'` (left side `-2`, right side `0`). -/
theorem rnd_mal_fail :
    ∑ t : Fin 6, (if t = 1 then 0 else Gen.lamB T' (cB.a 1) cA.a (cB.a t)) = -2 ∧
      ∑ t : Fin 6, (if nxt t = 1 ∨ t = 1 ∨ t = nxt 1 then 0 else
        2 * T'.sgn (cB.a t) (cB.a 1) * Gen.altRank T' (cB.a 1) cA.a (cB.a t)) = 0 := by
  decide

/-- `T'` is not a (K)-pattern: the adjacent-pair law fails at `(A_5, A_0, A_1; B_4)`. -/
theorem signFree_not_condK2 : ¬ Gen.CondK2 T' := by
  intro hK
  have k := Gen.adjacent_pair_law T' hK (a := .inl 5) (b := .inl 0) (c := .inl 1) (r := .inr 4)
    (u := .inl 0) (v := .inl 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact rnd_apl_fail k

end ConwayThrackle.SignFree
