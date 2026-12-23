import ConwayThrackle.EightOmegaConsist

set_option autoImplicit false

/-!
# The hub flip system on one object: the table `N3H` (chessboard class, `p = q = 3`)

* self data of both cycles `MalNo.P6` (the Conway double of the empty pattern on `C₃`);
* chessboard cross signs `sgn(B_t, A_y) = (-1)^(t+y)`, `sgn(A_y, B_t) = -(-1)^(t+y)`;
* cross orders: along an edge of odd index the other cycle in the order `5, 0, 1, 2, 3, 4` (the hub
  pair adjacent), along an edge of even index the reverse;
* places by parity: along an edge of even index the cross block first, of odd index last;
* the rotation of `Glue.glue` (`ρ₀` at the hub).

What the kernel checks on this one table:
* `n3h_blockTable`: a block table of the edges of `B` and `A`;
* `n3h_flip`: every A-edge off the hub changes its sign at every `b_l`, `l ≠ 0` (the chessboard
  class of the hub flip system);
* `n3h_place`: every (K2) instance of the place law family (`omg_place`: cut `A_x` off the hub,
  `z = b_l`, `l ≠ 0`, `w = a_k`, `k ∉ {x, x+1}`, `(B_{l-1}, B_l)`, `(A_{k-1}, A_k)`) holds;
* `n3h_chain`: the flip chains are supported on the hub pair of the two hub rows only, with
  `(g(A_5), g(A_0)) = (1, -1)` at `l = 1` and `(-1, 1)` at `l = 5` for every `x` off the hub;
* `n3h_transversal_fail`, `n3h_hubMix_fail`, `n3h_not_condK2`: (K2) fails at the cut `A_2` on the
  B-cycle instance `(b_1, b_3)` and at the mixed hub instance `(b_1, a₀)`.

The table is no (K)-pattern; a closing law of the no-block law reads (K2) instances outside the
place law family (the transversal instances on the other cycle, the mixed instances at the hub).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv)

/-- The place of `A_y` (or `B_y`) in the cross order along an edge of index `t`: the hub pair
`5, 0` first and then the index order for odd `t`, the reverse for even `t`. -/
def n3h_cpos (t y : Fin 6) : ℕ :=
  if t.val % 2 = 0 then 5 - (y.val + 1) % 6 else (y.val + 1) % 6

/-- The key of a crossing along an edge: on an edge of even index the cross block first, on an
edge of odd index the self block first; self crossings in the order of `P6`. -/
def n3h_key : Fin 6 ⊕ Fin 6 → Fin 6 ⊕ Fin 6 → ℕ
  | .inl k, .inl l => if k.val % 2 = 0 then 10 + MalNo.srk k l else MalNo.srk k l
  | .inl k, .inr t => if k.val % 2 = 0 then n3h_cpos k t else 10 + n3h_cpos k t
  | .inr k, .inr l => if k.val % 2 = 0 then 10 + MalNo.srk k l else MalNo.srk k l
  | .inr k, .inl x => if k.val % 2 = 0 then n3h_cpos k x else 10 + n3h_cpos k x

/-- The chessboard sign `(-1)^(t+y)`. -/
def n3h_chs (t y : Fin 6) : ℤ := if (t.val + y.val) % 2 = 0 then 1 else -1

/-- The signs of `N3H`. -/
def n3h_sgn : Fin 6 ⊕ Fin 6 → Fin 6 ⊕ Fin 6 → ℤ
  | .inl x, .inl y => MalNo.P6.sgn x y
  | .inr s, .inr t => MalNo.P6.sgn s t
  | .inl x, .inr t => -n3h_chs t x
  | .inr t, .inl x => n3h_chs t x

/-- The orders of `N3H`. -/
def n3h_lt (e f g : Fin 6 ⊕ Fin 6) : Bool :=
  decide (MalNo.G8.Indep e f) && decide (MalNo.G8.Indep e g) &&
    decide (n3h_key e f < n3h_key e g)

/-- **The table.** The rotation is that of `Glue.glue` (`ρ₀` at the hub). -/
def N3H : Pattern MalNo.G8 :=
  { Glue.glue (m := 6) (n := 6) (by norm_num) (by norm_num) MalNo.P6 MalNo.P6 with
    sgn := n3h_sgn
    lt := n3h_lt
    sgn_unit := by decide
    sgn_anti := by decide
    lt_dom := by
      intro e f g hh
      simp only [n3h_lt, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ⟨hh.1.1, hh.1.2⟩
    lt_irrefl := by intro e f; simp [n3h_lt]
    lt_trans := by
      intro e f g k h1 h2
      simp only [n3h_lt, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
      exact ⟨⟨h1.1.1, h2.1.2⟩, lt_trans h1.2 h2.2⟩
    lt_total := by
      intro e f g hf hg hfg
      have key_ne : n3h_key e f ≠ n3h_key e g := by
        revert e f g
        decide
      simp only [n3h_lt, Bool.and_eq_true, decide_eq_true_eq]
      rcases Nat.lt_or_gt_of_ne key_ne with hh | hh
      · exact Or.inl ⟨⟨hf, hg⟩, hh⟩
      · exact Or.inr ⟨⟨hg, hf⟩, hh⟩ }

/-- `N3H` is a block table of the edges of `B` and `A` (the hypothesis of the no-block law). -/
theorem n3h_blockTable : BlockTable N3H xfc_S xfc_T := by
  refine ⟨?_, ?_⟩
  · intro e f g k he hf hg hk
    obtain ⟨i, rfl⟩ := he
    obtain ⟨t, rfl⟩ := hf
    obtain ⟨s, rfl⟩ := hg
    obtain ⟨j, rfl⟩ := hk
    revert i t s j
    decide
  · intro e f g k he hf hg hk
    obtain ⟨i, rfl⟩ := he
    obtain ⟨t, rfl⟩ := hf
    obtain ⟨s, rfl⟩ := hg
    obtain ⟨j, rfl⟩ := hk
    revert i t s j
    decide

/-- The chessboard class: every A-edge off the hub changes its sign at every `b_l`, `l ≠ 0` (the
hypothesis `hs` of `omg_flipChain` holds for every such pair). -/
theorem n3h_flip : ∀ x l : Fin 6, x.val ≠ 0 → (nxt x).val ≠ 0 → l.val ≠ 0 →
    N3H.sgn (.inr (prv l)) (.inl x) ≠ N3H.sgn (.inr l) (.inl x) := by
  decide

/-- The equation of one (K2) instance on `N3H` (the body of `CondK2`). -/
abbrev n3h_K2 (r z w e₁ e₂ f₁ f₂ : Fin 6 ⊕ Fin 6) : Prop :=
  term N3H r z w e₁ f₁ (epsIn MalNo.G8 e₁ z) (epsIn MalNo.G8 f₁ w)
      + term N3H r z w e₁ f₂ (epsIn MalNo.G8 e₁ z) (epsOut MalNo.G8 f₂ w)
      + term N3H r z w e₂ f₁ (epsOut MalNo.G8 e₂ z) (epsIn MalNo.G8 f₁ w)
      + term N3H r z w e₂ f₂ (epsOut MalNo.G8 e₂ z) (epsOut MalNo.G8 f₂ w)
    = (if between N3H r (legEnd N3H r f₁ w) (legEnd N3H r e₁ z) (legEnd N3H r e₂ z)
        then 1 else 0)
      - (if between N3H r (legEnd N3H r f₂ w) (legEnd N3H r e₁ z) (legEnd N3H r e₂ z)
        then 1 else 0)

/-- **The place law family holds on `N3H`**: every (K2) instance of `omg_place` (cut `A_x` off the
 hub, `z = b_l`, `l ≠ 0`, `w = a_k`, `k ∉ {x, x+1}`, `(B_{l-1}, B_l)`, `(A_{k-1}, A_k)`), the hub
 vertex `w = a₀` included. -/
theorem n3h_place : ∀ x l k : Fin 6, x.val ≠ 0 → (nxt x).val ≠ 0 → l.val ≠ 0 → k ≠ x →
    k ≠ nxt x →
    n3h_K2 (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl (prv k)) (.inl k) := by
  decide

/-- **The flip chains of `N3H`**: for every `x` off the hub and `l ≠ 0` the chain term `omg_g` is
`0` off the hub pair of the hub rows, `(g(A_5), g(A_0)) = (1, -1)` at `l = 1` and `(-1, 1)` at
`l = 5`: both hub chains are active, with the place bits `Π(A_5, x) = 0`, `Π(A_0, x) = 1`. -/
theorem n3h_chain : ∀ x l k : Fin 6, x.val ≠ 0 → (nxt x).val ≠ 0 → l.val ≠ 0 →
    omg_g N3H x l k =
      if l.val = 1 ∧ k.val = 5 then 1 else if l.val = 1 ∧ k.val = 0 then -1
      else if l.val = 5 ∧ k.val = 5 then -1 else if l.val = 5 ∧ k.val = 0 then 1 else 0 := by
  decide

/-- (K2) fails on `N3H` at the cut `A_2`, `z = b_1`, `w = b_3`, `(B_0, B_1)`, `(B_2, B_3)`: the
B-cycle instance under a transversal A-edge (left side `1`, right side `0`). -/
theorem n3h_transversal_fail :
    ¬ n3h_K2 (.inl 2) (.inr 1) (.inr 3) (.inr 0) (.inr 1) (.inr 2) (.inr 3) := by
  decide

/-- (K2) fails on `N3H` at the cut `A_2`, `z = b_1`, `w = a₀`, `(B_0, B_1)`, `(A_5, B_0)`: the
mixed instance at the hub (left side `1`, right side `0`). -/
theorem n3h_hubMix_fail :
    ¬ n3h_K2 (.inl 2) (.inr 1) (.inl 0) (.inr 0) (.inr 1) (.inl 5) (.inr 0) := by
  decide

/-- **`N3H` is no (K)-pattern** (class N3H excluded). -/
theorem n3h_not_condK2 : ¬ CondK2 N3H := fun hK =>
  n3h_transversal_fail (hK (.inl 2) (.inr 1) (.inr 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.inr 0) (.inr 1) (.inr 2) (.inr 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))

end ConwayThrackle.Gen.EightHub
