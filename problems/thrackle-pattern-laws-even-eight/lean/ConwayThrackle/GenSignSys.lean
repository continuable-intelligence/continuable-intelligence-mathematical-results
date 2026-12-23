import ConwayThrackle.GenMalNo
import ConwayThrackle.GenBlock

set_option autoImplicit false

/-!
# The block-table sign law does not follow from its named system

The set `N_c = {3, 5, m-2, m-1}` (`m ≥ 8`) negates `σ' = sgn(B_{m-2}, A_0)` and keeps `σ =
sgn(A_{n-2}, B_0)`.

The table `TN` is this class at `n = 6`, `m = 10` (`p = 3`, `q = 5`), self data `P6 = dbl tri` on
`A` and `P10 = dbl pentagram` on `B`, both (K)-patterns of their cycles, rotation `ρ₀` of
`Glue.glue`. On `TN` (`signLaw_not_of_system`): `BlockTable`, `ρ₀`, the named system `SLNamed`, the
adjacent-pair law on all six families that cross the two cycles, the alternating sums and the
alternating sums along A at every cut off the hub, and `sgn(A_4, B_0) = sgn(B_8, A_0) = -1`. So no
derivation of the sign law from its named system exists at `(p, q) = (3, 5)`, hence none uniform in
`p, q`.
-/

namespace ConwayThrackle.SignSys

open ConwayThrackle.RankParity (nxt prv)

abbrev EE := Fin 6 ⊕ Fin 10

/-- The self data of `B`: the Conway double of the pentagram, a (K)-pattern on `C₁₀`
(`Double.dbl_pentagram_condK`). -/
def P10 : RankParity.Pattern 10 :=
  Double.dbl (k := 5) (by norm_num) (by norm_num) RankParity.pentagram

/-- The figure-eight `C₆ ∨ C₁₀`. -/
abbrev GN := Glue.eight (m := 6) (n := 10) (by norm_num) (by norm_num)

/-- The hub weight of `A = C₆`: `+1` on its two hub edges. -/
def hA (k : Fin 6) : ℤ := if k.val = 0 ∨ k.val = 5 then 1 else -1

/-- The hub weight of `B = C₁₀`: `+1` on its two hub edges. -/
def hB (k : Fin 10) : ℤ := if k.val = 0 ∨ k.val = 9 then 1 else -1

/-- The column weight: `-1` exactly on the negated columns `N_c = {3, 5, 8, 9}`. -/
def ep (t : Fin 10) : ℤ := if t.val = 3 ∨ t.val = 5 ∨ t.val = 8 ∨ t.val = 9 then -1 else 1

/-- The signs of `T_NF`. -/
def tsgn : Fin 6 ⊕ Fin 10 → Fin 6 ⊕ Fin 10 → ℤ
  | .inl x, .inl y => MalNo.P6.sgn x y
  | .inr s, .inr t => P10.sgn s t
  | .inl x, .inr t => hA x * hB t * ep t
  | .inr t, .inl x => -(hA x * hB t * ep t)

/-- The parity of the index of an edge. -/
def par : Fin 6 ⊕ Fin 10 → ℕ
  | .inl i => i.val % 2
  | .inr j => j.val % 2

/-- The side of an edge: `true` on `A`. -/
def sideA : Fin 6 ⊕ Fin 10 → Bool
  | .inl _ => true
  | .inr _ => false

/-- The block of a crossing `f` along `e`: on an edge of even index the self crossings (block `0`) come
 before the cross crossings (block `1`), on an edge of odd index after. -/
def cls (e f : Fin 6 ⊕ Fin 10) : ℕ :=
  if sideA f = sideA e then (if par e = 0 then 0 else 1) else (if par e = 0 then 1 else 0)

/-- The order inside one block: the cycle pattern for self crossings, the index for cross ones. -/
def within : Fin 6 ⊕ Fin 10 → Fin 6 ⊕ Fin 10 → Fin 6 ⊕ Fin 10 → Bool
  | .inl i, .inl a, .inl b => MalNo.P6.lt i a b
  | .inl _, .inr a, .inr b => decide (a < b)
  | .inr j, .inr a, .inr b => P10.lt j a b
  | .inr _, .inl a, .inl b => decide (a < b)
  | _, _, _ => false

/-- The orders of `T_NF`: by block, then inside the block. -/
def tlt (e f g : Fin 6 ⊕ Fin 10) : Bool :=
  decide (GN.Indep e f) && decide (GN.Indep e g) &&
    (decide (cls e f < cls e g) || (decide (cls e f = cls e g) && within e f g))

theorem cls_le (e f : Fin 6 ⊕ Fin 10) : cls e f ≤ 1 := by
  unfold cls; split_ifs <;> omega

theorem side_of_cls {e f g : Fin 6 ⊕ Fin 10} (h : cls e f = cls e g) : sideA f = sideA g := by
  unfold cls at h
  by_cases hp : par e = 0 <;> cases hf : sideA f <;> cases hg : sideA g <;> cases he : sideA e <;>
    simp_all

theorem within_irrefl (e f : Fin 6 ⊕ Fin 10) : within e f f = false := by
  rcases e with i | j <;> rcases f with a | a <;>
    simp [within, MalNo.P6.lt_irrefl, P10.lt_irrefl]

theorem within_trans {e f g k : Fin 6 ⊕ Fin 10} (h1 : within e f g = true)
    (h2 : within e g k = true) : within e f k = true := by
  rcases e with i | j <;> rcases f with a | a <;> rcases g with b | b <;> rcases k with c | c <;>
    simp only [within, decide_eq_true_eq, Bool.false_eq_true] at h1 h2 ⊢
  · exact MalNo.P6.lt_trans _ _ _ _ h1 h2
  · exact lt_trans h1 h2
  · exact lt_trans h1 h2
  · exact P10.lt_trans _ _ _ _ h1 h2

theorem within_total {e f g : Fin 6 ⊕ Fin 10} (hf : GN.Indep e f) (hg : GN.Indep e g)
    (hs : sideA f = sideA g) (hfg : f ≠ g) : within e f g = true ∨ within e g f = true := by
  rcases e with i | j <;> rcases f with a | a <;> rcases g with b | b <;>
    simp only [sideA, Bool.true_eq_false, Bool.false_eq_true] at hs <;>
    simp only [within, decide_eq_true_eq]
  · exact MalNo.P6.lt_total i a b ((Glue.indep_ll i a).mp hf) ((Glue.indep_ll i b).mp hg)
      (fun h => hfg (congrArg Sum.inl h))
  · exact lt_or_gt_of_ne (fun h => hfg (congrArg Sum.inr h))
  · exact lt_or_gt_of_ne (fun h => hfg (congrArg Sum.inl h))
  · exact P10.lt_total j a b ((Glue.indep_rr j a).mp hf) ((Glue.indep_rr j b).mp hg)
      (fun h => hfg (congrArg Sum.inr h))

/-- The rotation is that of `Glue.glue` (`ρ₀` at the hub). -/
def TN : Gen.Pattern GN :=
  { Glue.glue (m := 6) (n := 10) (by norm_num) (by norm_num) MalNo.P6 P10 with
    sgn := tsgn
    lt := tlt
    sgn_unit := by decide
    sgn_anti := by decide
    lt_dom := by
      intro e f g hh
      simp only [tlt, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ⟨hh.1.1, hh.1.2⟩
    lt_irrefl := by intro e f; simp [tlt, within_irrefl]
    lt_trans := by
      intro e f g k h1 h2
      simp only [tlt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h2 ⊢
      refine ⟨⟨h1.1.1, h2.1.2⟩, ?_⟩
      rcases h1.2 with a | ⟨a1, a2⟩ <;> rcases h2.2 with b | ⟨b1, b2⟩
      · exact Or.inl (lt_trans a b)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨a1.trans b1, within_trans a2 b2⟩
    lt_total := by
      intro e f g hf hg hfg
      simp only [tlt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      rcases Nat.lt_trichotomy (cls e f) (cls e g) with h | h | h
      · exact Or.inl ⟨⟨hf, hg⟩, Or.inl h⟩
      · rcases within_total hf hg (side_of_cls h) hfg with w | w
        · exact Or.inl ⟨⟨hf, hg⟩, Or.inr ⟨h, w⟩⟩
        · exact Or.inr ⟨⟨hg, hf⟩, Or.inr ⟨h.symm, w⟩⟩
      · exact Or.inr ⟨⟨hg, hf⟩, Or.inl h⟩ }

/-- The cycle `A` of the eight, directed. -/
def cA : Gen.GCycle GN 6 where
  v x := .inl x
  a x := .inl x
  v_inj := Sum.inl_injective
  a_ends _ := Or.inl ⟨rfl, rfl⟩

/-- The cycle `B` of the eight, directed, `b₀` the hub. -/
def cB : Gen.GCycle GN 10 where
  v t := Glue.vB (m := 6) (by norm_num) t
  a t := .inr t
  v_inj := Glue.vB_injective _
  a_ends _ := Or.inl ⟨rfl, rfl⟩

/-- Along an edge of one cycle the crossings with the other cycle form one block of `TN`. -/
theorem tlt_block {e f g k : Fin 6 ⊕ Fin 10} (hfk : sideA f ≠ sideA k) (hgk : sideA g ≠ sideA k)
    (h1 : tlt e f k = true) (h2 : tlt e k g = true) : False := by
  simp only [tlt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
  have c1 := cls_le e f
  have c2 := cls_le e k
  have c3 := cls_le e g
  rcases h1.2 with a | ⟨a, -⟩ <;> rcases h2.2 with b | ⟨b, -⟩
  · omega
  · exact hgk (side_of_cls b).symm
  · exact hfk (side_of_cls a)
  · exact hfk (side_of_cls a)

theorem block_BA : Gen.Block TN (fun e => ∃ t, cB.a t = e) (fun e => ∃ k, cA.a k = e) := by
  rintro e f g k - ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨s, rfl⟩ h1 h2
  exact tlt_block (by simp [cA, cB, sideA]) (by simp [cA, cB, sideA]) h1 h2

theorem block_AB : Gen.Block TN (fun e => ∃ k, cA.a k = e) (fun e => ∃ t, cB.a t = e) := by
  rintro e f g k - ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨s, rfl⟩ h1 h2
  exact tlt_block (by simp [cA, cB, sideA]) (by simp [cA, cB, sideA]) h1 h2

/-- The hub rotation of `TN` is `ρ₀`. -/
theorem sys_rho0 :
    TN.rot (cB.v 0) (cA.a (prv 0)) (cA.a 0) (cB.a (prv 0)) = true ∧
      TN.rot (cB.v 0) (cA.a (prv 0)) (cB.a (prv 0)) (cB.a 0) = true := by
  decide

/-- The two hub signs of `TN` are equal: `sgn(A_4, B_0) = sgn(B_8, A_0) = -1`. -/
theorem sys_sigma : TN.sgn (cA.a 4) (cB.a 0) = -1 ∧ TN.sgn (cB.a 8) (cA.a 0) = -1 := by
  decide

/-- The left side of the adjacent-pair law (`adjacent_pair_law`). -/
def aplL (P : Gen.Pattern GN) (a c r : EE) : ℤ :=
  if GN.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then P.sgn a c else 0

/-- The right side of the adjacent-pair law. -/
def aplR (P : Gen.Pattern GN) (a b c r : EE) : ℤ :=
  P.sgn b r * ((if P.sgn a r = P.sgn b r then Gen.beta P r b a c else 0) +
    (if P.sgn b r = P.sgn c r then Gen.beta P r b c a else 0))

/-- The adjacent-pair law at `(a, b, c; r)` whenever the three edges are independent of the cut. -/
def F2Ok (P : Gen.Pattern GN) (a b c r : EE) : Prop :=
  GN.Indep a r → GN.Indep b r → GN.Indep c r → aplL P a c r = aplR P a b c r

instance (P : Gen.Pattern GN) (a b c r : EE) [Decidable (aplL P a c r = aplR P a b c r)] :
    Decidable (F2Ok P a b c r) := by
  unfold F2Ok; infer_instance

def SLNamed (P : Gen.Pattern GN) : Prop :=
  (∀ j : Fin 10, j ≠ 0 → j ≠ 9 →
    aplL P (cA.a 3) (cA.a 5) (cB.a j) = aplR P (cA.a 3) (cA.a 4) (cA.a 5) (cB.a j) ∧
    aplL P (cA.a 4) (cA.a 0) (cB.a j) = aplR P (cA.a 4) (cA.a 5) (cA.a 0) (cB.a j) ∧
    (j ≠ 1 → aplL P (cA.a 4) (cB.a 0) (cB.a j) = aplR P (cA.a 4) (cA.a 5) (cB.a 0) (cB.a j))) ∧
  aplL P (cA.a 5) (cA.a 1) (cB.a 8) = aplR P (cA.a 5) (cA.a 0) (cA.a 1) (cB.a 8) ∧
  aplL P (cA.a 0) (cA.a 2) (cB.a 8) = aplR P (cA.a 0) (cA.a 1) (cA.a 2) (cB.a 8) ∧
  aplL P (cB.a 9) (cB.a 1) (cA.a 4) = aplR P (cB.a 9) (cB.a 0) (cB.a 1) (cA.a 4) ∧
  aplL P (cB.a 8) (cB.a 0) (cA.a 4) = aplR P (cB.a 8) (cB.a 9) (cB.a 0) (cA.a 4)

def Families (P : Gen.Pattern GN) : Prop :=
  (∀ x : Fin 6, ∀ j : Fin 10, F2Ok P (cA.a (prv x)) (cA.a x) (cA.a (nxt x)) (cB.a j)) ∧
  (∀ y : Fin 10, ∀ i : Fin 6, F2Ok P (cB.a (prv y)) (cB.a y) (cB.a (nxt y)) (cA.a i)) ∧
  (∀ j : Fin 10, F2Ok P (cA.a 4) (cA.a 5) (cB.a 0) (cB.a j)) ∧
  (∀ i : Fin 6, F2Ok P (cA.a 5) (cB.a 0) (cB.a 1) (cA.a i)) ∧
  (∀ i : Fin 6, F2Ok P (cB.a 8) (cB.a 9) (cA.a 0) (cA.a i)) ∧
  (∀ j : Fin 10, F2Ok P (cB.a 9) (cA.a 0) (cA.a 1) (cB.a j))

/-- `TN` satisfies the named system. -/
theorem sys_named : SLNamed TN := by
  unfold SLNamed
  decide

/-- `TN` satisfies the adjacent-pair law on the six crossing families. -/
theorem sys_families : Families TN := by
  unfold Families F2Ok
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **The alternating sum along B on `TN`** at every cut `B_j` off the hub (the conclusion of `mal`). -/
theorem sys_mal : ∀ j : Fin 10, j ≠ 0 → nxt j ≠ 0 →
    ∑ t : Fin 10, (if t = j then 0 else Gen.lamB TN (cB.a j) cA.a (cB.a t)) =
      ∑ t : Fin 10, (if nxt t = j ∨ t = j ∨ t = nxt j then 0 else
        2 * TN.sgn (cB.a t) (cB.a j) * Gen.altRank TN (cB.a j) cA.a (cB.a t)) := by
  decide

/-- **The alternating sum along A on `TN`** at every cut `A_i` off the hub (`mal` on `(B, A)`). -/
theorem sys_mal' : ∀ i : Fin 6, i ≠ 0 → nxt i ≠ 0 →
    ∑ x : Fin 6, (if x = i then 0 else Gen.lamB TN (cA.a i) cB.a (cA.a x)) =
      ∑ x : Fin 6, (if nxt x = i ∨ x = i ∨ x = nxt i then 0 else
        2 * TN.sgn (cA.a x) (cA.a i) * Gen.altRank TN (cA.a i) cB.a (cA.a x)) := by
  decide

/-- **The sign law is not a consequence of its named system**: a block table with `ρ₀` at the hub of
 `C₆ ∨ C₁₀` satisfying the named system, the adjacent-pair law on the six crossing families, the
 alternating sums and the alternating sums along A, with `sgn(A_4, B_0) = sgn(B_8, A_0)`. -/
theorem signLaw_not_of_system :
    ∃ P : Gen.Pattern GN,
      Gen.BlockTable P (fun e => ∃ t, cB.a t = e) (fun e => ∃ k, cA.a k = e) ∧
      (P.rot (cB.v 0) (cA.a (prv 0)) (cA.a 0) (cB.a (prv 0)) = true ∧
        P.rot (cB.v 0) (cA.a (prv 0)) (cB.a (prv 0)) (cB.a 0) = true) ∧
      SLNamed P ∧ Families P ∧
      (∀ j : Fin 10, j ≠ 0 → nxt j ≠ 0 →
        ∑ t : Fin 10, (if t = j then 0 else Gen.lamB P (cB.a j) cA.a (cB.a t)) =
          ∑ t : Fin 10, (if nxt t = j ∨ t = j ∨ t = nxt j then 0 else
            2 * P.sgn (cB.a t) (cB.a j) * Gen.altRank P (cB.a j) cA.a (cB.a t))) ∧
      (∀ i : Fin 6, i ≠ 0 → nxt i ≠ 0 →
        ∑ x : Fin 6, (if x = i then 0 else Gen.lamB P (cA.a i) cB.a (cA.a x)) =
          ∑ x : Fin 6, (if nxt x = i ∨ x = i ∨ x = nxt i then 0 else
            2 * P.sgn (cA.a x) (cA.a i) * Gen.altRank P (cA.a i) cB.a (cA.a x))) ∧
      P.sgn (cA.a 4) (cB.a 0) = P.sgn (cB.a 8) (cA.a 0) :=
  ⟨TN, ⟨block_BA, block_AB⟩, sys_rho0, sys_named, sys_families, sys_mal, sys_mal',
    sys_sigma.1.trans sys_sigma.2.symm⟩

/-- The adjacent-pair law fails on `TN` at the self-cut hub instance `(B_8, B_9, A_0; B_3)`. -/
theorem sys_selfcut_fail :
    aplL TN (cB.a 8) (cA.a 0) (cB.a 3) ≠ aplR TN (cB.a 8) (cB.a 9) (cA.a 0) (cB.a 3) := by
  decide

/-- `TN` is not a (K)-pattern: the adjacent-pair law fails at `(B_8, B_9, A_0; B_3)`. -/
theorem signSys_not_condK2 : ¬ Gen.CondK2 TN := by
  intro hK
  have k := Gen.adjacent_pair_law TN hK (a := .inr 8) (b := .inr 9) (c := .inl 0) (r := .inr 3)
    (u := .inr 9) (v := .inl 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact sys_selfcut_fail k

end ConwayThrackle.SignSys
