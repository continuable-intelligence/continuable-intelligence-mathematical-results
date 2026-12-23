import ConwayThrackle.GenMalEight
import ConwayThrackle.GenAdjPair
import ConwayThrackle.GenPinch

set_option autoImplicit false

/-!
The table `T` lives on the figure-eight `Glue.eight 6 6` (`A_x = inl x`, `B_t = inr t`, both cycles
directed, hub `a₀ = b₀`, rotation `ρ₀` of `Glue.grot`):

* self data of both cycles: `P6 = dbl tri`, the Conway double of the empty pattern on `C₃`, a
  (K)-pattern on `C₆` (`P6_condK`);
* cross signs `sgn(A_x, B_t) = h(x) h(t)`, `sgn(B_t, A_x) = -h(x) h(t)`, with `h(k) = +1` for `k ∈
  {0, 5}` and `-1` otherwise;
* orders: on an edge of even index the self crossings (in the order of `P6`) and then the cross
  crossings in the index order of the other cycle; on an edge of odd index the cross block first.

Law behind the design: with one contiguous cross block per edge every `α_A(B_t; B_j)` vanishes, and
the left side of the alternating sum along B is `S(j) Σ_x (-1)^x u_x + (w₅ - w₀)(u₀ - u₅)`, zero for
`u = w = h`.

What the kernel checks on this one table:
* `malNo_mal`, `malNo_mal'`: the law `mal` (the alternating sum along B) for every cut `B_j` off the
  hub, and the law `mal` on `(B, A)` (the alternating sum along A) for every cut `A_i` off the hub;
* `malNo_vertex`, `malNo_vertex'`: every per-vertex instance of `mal_vertex` behind them;
* `malNo_regimes`: the regime law (`last_regime_false`, `first_regime_false`) is never contradicted:
  for every such cut neither regime holds on either cycle;
* `malNo_apl`: the adjacent-pair law (`adjacent_pair_law`) at every instance except the two
  hub-switch paths `(A₄, A₅, B₀; A₁)` and `(B₄, B₅, A₀; B₁)`, where it fails (`malNo_apl_fail`: left
  side `0`, right side `-1`), so `T` is not a (K)-pattern (`malNo_not_condK2`);
* `malNo_rho0`: the hub hypothesis of `mal_eight`.
-/

namespace ConwayThrackle.MalNo

open ConwayThrackle.RankParity (nxt prv)

/-- The empty pattern on `C₃` (no two edges of `C₃` are independent). -/
def tri : RankParity.Pattern 3 where
  sgn _ _ := 0
  lt _ _ _ := false
  sgn_unit := by decide
  sgn_anti := by decide
  lt_dom := by decide
  lt_irrefl := by decide
  lt_trans := by decide
  lt_total := by decide

/-- The self data of both cycles: the Conway double of `tri` on `C₆`. -/
def P6 : RankParity.Pattern 6 := Double.dbl (k := 3) (by norm_num) (by norm_num) tri

/-- `P6` satisfies (K) on `C₆`: `decide` checks the `6³` instances of `condK2_cycle` for this one
fixed pattern. -/
theorem P6_condK : RankParity.CondK P6 :=
  (Gen.condK_ofN1 (hn := by norm_num) _).mp
    ⟨Gen.condK1_cycle _, Double.condK2_cycle (by norm_num) _ (by decide)⟩

/-- The figure-eight `C₆ ∨ C₆`. -/
abbrev G8 := Glue.eight (m := 6) (n := 6) (by norm_num) (by norm_num)

/-- The hub weight: `+1` on the two edges of a cycle at the hub, `-1` on the others. -/
def h (k : Fin 6) : ℤ := if k.val = 0 ∨ k.val = 5 then 1 else -1

/-- The signs of `T`. -/
def tsgn : Fin 6 ⊕ Fin 6 → Fin 6 ⊕ Fin 6 → ℤ
  | .inl x, .inl y => P6.sgn x y
  | .inr s, .inr t => P6.sgn s t
  | .inl x, .inr t => h x * h t
  | .inr t, .inl x => -(h x * h t)

/-- The rank of `e_l` along `e_k` in `P6`. -/
def srk (k l : Fin 6) : ℕ := ((List.finRange 6).filter (fun g => P6.lt k g l)).length

/-- The place of a crossing along an edge: self crossings by `srk`, cross crossings by index; on
an edge of even index the self block comes first, on an edge of odd index the cross block. -/
def key : Fin 6 ⊕ Fin 6 → Fin 6 ⊕ Fin 6 → ℕ
  | .inl k, .inl l => if k.val % 2 = 0 then srk k l else 10 + srk k l
  | .inl k, .inr t => if k.val % 2 = 0 then 10 + t.val else t.val
  | .inr k, .inr l => if k.val % 2 = 0 then srk k l else 10 + srk k l
  | .inr k, .inl x => if k.val % 2 = 0 then 10 + x.val else x.val

/-- The orders of `T`. -/
def tlt (e f g : Fin 6 ⊕ Fin 6) : Bool :=
  decide (G8.Indep e f) && decide (G8.Indep e g) && decide (key e f < key e g)

/-- **The table.** The rotation is that of `Glue.glue` (`ρ₀` at the hub). -/
def T : Gen.Pattern G8 :=
  { Glue.glue (m := 6) (n := 6) (by norm_num) (by norm_num) P6 P6 with
    sgn := tsgn
    lt := tlt
    sgn_unit := by decide
    sgn_anti := by decide
    lt_dom := by
      intro e f g hh
      simp only [tlt, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ⟨hh.1.1, hh.1.2⟩
    lt_irrefl := by intro e f; simp [tlt]
    lt_trans := by
      intro e f g k h1 h2
      simp only [tlt, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
      exact ⟨⟨h1.1.1, h2.1.2⟩, lt_trans h1.2 h2.2⟩
    lt_total := by
      intro e f g hf hg hfg
      have key_ne : key e f ≠ key e g := by
        revert e f g
        decide
      simp only [tlt, Bool.and_eq_true, decide_eq_true_eq]
      rcases Nat.lt_or_gt_of_ne key_ne with hh | hh
      · exact Or.inl ⟨⟨hf, hg⟩, hh⟩
      · exact Or.inr ⟨⟨hg, hf⟩, hh⟩ }

/-- The cycle `A` of the eight, directed. -/
def cA : Gen.GCycle G8 6 where
  v x := .inl x
  a x := .inl x
  v_inj := Sum.inl_injective
  a_ends _ := Or.inl ⟨rfl, rfl⟩

/-- The cycle `B` of the eight, directed, `b₀` the hub. -/
def cB : Gen.GCycle G8 6 where
  v t := Glue.vB (m := 6) (by norm_num) t
  a t := .inr t
  v_inj := Glue.vB_injective _
  a_ends _ := Or.inl ⟨rfl, rfl⟩

/-- The hub hypothesis of `mal_eight` for `T` (`ρ₀` at `a₀ = b₀`). -/
theorem malNo_rho0 :
    T.rot (cB.v 0) (cA.a (prv 0)) (cA.a 0) (cB.a (prv 0)) = true ∧
      T.rot (cB.v 0) (cA.a (prv 0)) (cB.a (prv 0)) (cB.a 0) = true := by
  decide

/-- **The alternating sum along B on `T`** for every cut `B_j` off the hub (the conclusion of `mal`). -/
theorem malNo_mal : ∀ j : Fin 6, j ≠ 0 → nxt j ≠ 0 →
    ∑ t : Fin 6, (if t = j then 0 else Gen.lamB T (cB.a j) cA.a (cB.a t)) =
      ∑ t : Fin 6, (if nxt t = j ∨ t = j ∨ t = nxt j then 0 else
        2 * T.sgn (cB.a t) (cB.a j) * Gen.altRank T (cB.a j) cA.a (cB.a t)) := by
  decide

/-- **The alternating sum along A on `T`** for every cut `A_i` off the hub (`mal` on `(B, A)`). -/
theorem malNo_mal' : ∀ i : Fin 6, i ≠ 0 → nxt i ≠ 0 →
    ∑ t : Fin 6, (if t = i then 0 else Gen.lamB T (cA.a i) cB.a (cA.a t)) =
      ∑ t : Fin 6, (if nxt t = i ∨ t = i ∨ t = nxt i then 0 else
        2 * T.sgn (cA.a t) (cA.a i) * Gen.altRank T (cA.a i) cB.a (cA.a t)) := by
  decide

/-- **The per-vertex laws on `T`**: `mal_vertex` at every vertex `b_y` off the cut `B_j`. -/
theorem malNo_vertex : ∀ j y : Fin 6, j ≠ 0 → nxt j ≠ 0 → y ≠ j → y ≠ nxt j →
    Gen.legWB T (cB.a j) cA.a (cB.a (prv y)) (cB.v y)
        + Gen.legWB T (cB.a j) cA.a (cB.a y) (cB.v y) =
      - Gen.sideAlt T (cB.a j) cA.a (Gen.legEnd T (cB.a j) (cB.a (prv y)) (cB.v y))
        + Gen.sideAlt T (cB.a j) cA.a (Gen.legEnd T (cB.a j) (cB.a y) (cB.v y)) := by
  decide

/-- **The per-vertex laws on `T`, cycles exchanged**: at every vertex `a_x` off the cut `A_i`. -/
theorem malNo_vertex' : ∀ i x : Fin 6, i ≠ 0 → nxt i ≠ 0 → x ≠ i → x ≠ nxt i →
    Gen.legWB T (cA.a i) cB.a (cA.a (prv x)) (cA.v x)
        + Gen.legWB T (cA.a i) cB.a (cA.a x) (cA.v x) =
      - Gen.sideAlt T (cA.a i) cB.a (Gen.legEnd T (cA.a i) (cA.a (prv x)) (cA.v x))
        + Gen.sideAlt T (cA.a i) cB.a (Gen.legEnd T (cA.a i) (cA.a x) (cA.v x)) := by
  decide

/-- **The regime law is never contradicted on `T`**: for every cut off the hub neither the regime "cut
 last on every edge" nor "cut first on every edge" holds, on either cycle. -/
theorem malNo_regimes : ∀ j : Fin 6, j ≠ 0 → nxt j ≠ 0 →
    ¬ (∀ k l : Fin 6, G8.Indep (cA.a k) (cA.a l) → T.lt (cA.a k) (cA.a l) (cB.a j) = true) ∧
    ¬ (∀ k l : Fin 6, G8.Indep (cA.a k) (cA.a l) → T.lt (cA.a k) (cB.a j) (cA.a l) = true) ∧
    ¬ (∀ k l : Fin 6, G8.Indep (cB.a k) (cB.a l) → T.lt (cB.a k) (cB.a l) (cA.a j) = true) ∧
    ¬ (∀ k l : Fin 6, G8.Indep (cB.a k) (cB.a l) → T.lt (cB.a k) (cA.a j) (cB.a l) = true) := by
  decide

/-- The left side of the adjacent-pair law (`adjacent_pair_law`) on `T`. -/
def aplL (a c r : Fin 6 ⊕ Fin 6) : ℤ :=
  if G8.Indep a c ∧ T.lt a r c = true ∧ T.lt c a r = true then T.sgn a c else 0

/-- The right side of the adjacent-pair law on `T`. -/
def aplR (a b c r : Fin 6 ⊕ Fin 6) : ℤ :=
  T.sgn b r * ((if T.sgn a r = T.sgn b r then Gen.beta T r b a c else 0) +
    (if T.sgn b r = T.sgn c r then Gen.beta T r b c a else 0))

/-- An instance of the adjacent-pair law on the eight other than the two hub-switch paths. -/
def F2Inst (a b c r : Fin 6 ⊕ Fin 6) : Prop :=
  G8.hd a = G8.tl b ∧ G8.hd b = G8.tl c ∧ G8.Indep a r ∧ G8.Indep b r ∧ G8.Indep c r ∧ a ≠ c ∧
    ¬ (a = .inl 4 ∧ b = .inl 5 ∧ c = .inr 0 ∧ r = .inl 1) ∧
    ¬ (a = .inr 4 ∧ b = .inr 5 ∧ c = .inl 0 ∧ r = .inr 1)

instance (a b c r : Fin 6 ⊕ Fin 6) : Decidable (F2Inst a b c r) := by
  unfold F2Inst; infer_instance

theorem malNo_apl_inst : ∀ a b c r : Fin 6 ⊕ Fin 6, F2Inst a b c r → aplL a c r = aplR a b c r := by
  decide

/-- **The adjacent-pair law on `T` off the two hub-switch paths**: at every directed path `a → b → c`
 with all three edges independent of `r`, except `(A₄, A₅, B₀; A₁)` and `(B₄, B₅, A₀; B₁)`. -/
theorem malNo_apl (a b c r : Fin 6 ⊕ Fin 6) (h1 : G8.hd a = G8.tl b) (h2 : G8.hd b = G8.tl c)
    (ia : G8.Indep a r) (ib : G8.Indep b r) (ic : G8.Indep c r) (hac : a ≠ c)
    (n1 : ¬ (a = .inl 4 ∧ b = .inl 5 ∧ c = .inr 0 ∧ r = .inl 1))
    (n2 : ¬ (a = .inr 4 ∧ b = .inr 5 ∧ c = .inl 0 ∧ r = .inr 1)) :
    aplL a c r = aplR a b c r :=
  malNo_apl_inst a b c r ⟨h1, h2, ia, ib, ic, hac, n1, n2⟩

/-- **The adjacent-pair law fails on `T` at the two hub-switch paths**: left side `0`, right side `-1`. -/
theorem malNo_apl_fail :
    aplL (.inl 4) (.inr 0) (.inl 1) = 0 ∧ aplR (.inl 4) (.inl 5) (.inr 0) (.inl 1) = -1 ∧
      aplL (.inr 4) (.inl 0) (.inr 1) = 0 ∧ aplR (.inr 4) (.inr 5) (.inl 0) (.inr 1) = -1 := by
  decide

/-- `T` is not a (K)-pattern: the adjacent-pair law (`adjacent_pair_law`) fails at `(A₄, A₅, B₀; A₁)`. -/
theorem malNo_not_condK2 : ¬ Gen.CondK2 T := by
  intro hK
  have k := Gen.adjacent_pair_law T hK (a := .inl 4) (b := .inl 5) (c := .inr 0) (r := .inl 1)
    (u := .inl 5) (v := .inl 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have e1 := malNo_apl_fail.1
  have e2 := malNo_apl_fail.2.1
  unfold aplL at e1
  unfold aplR at e2
  rw [e1, e2] at k
  exact absurd k (by decide)

end ConwayThrackle.MalNo
