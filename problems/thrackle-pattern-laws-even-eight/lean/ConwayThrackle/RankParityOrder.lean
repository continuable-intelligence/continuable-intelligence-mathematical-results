import ConwayThrackle.RankParity
import ConwayThrackle.Sanity

set_option autoImplicit false

/-!
# Cyclic basics and the cyclic order of leg ends modulo 2

Facts about the cycle `Cₙ` of `ConwayThrackle.RankParity` and about the order `prec` of leg ends.
The main result is the bilinear form of the arc indicator modulo 2: for pairwise different leg ends
`X, P, Q` that can occur after cutting along `r`, `[X ∈ (P, Q)] = [P ≺ X] + [Q ≺ X] + [Q ≺ P]` in
`ZMod 2` (`between_bz`).
-/

namespace ConwayThrackle.RankParity

variable {n : ℕ}

/-! ## The cycle -/

/-! `nxt_val` (the successor in values) is `ConwayThrackle.RankParity.nxt_val` of `Sanity`. -/

theorem nxt_inj {a b : Fin n} (h : nxt a = nxt b) : a = b := by
  have ha := nxt_val a
  have hb := nxt_val b
  have hab := congrArg Fin.val h
  have := a.isLt
  have := b.isLt
  ext
  split_ifs at ha hb <;> omega

theorem tl_ne_hd (hn : 2 ≤ n) (e : Fin n) : tl e ≠ hd e := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 := nxt_val e
  have := e.isLt
  simp only [tl, hd] at h1
  split_ifs at h2 <;> omega

def prv (k : Fin n) : Fin n :=
  ⟨if k.val = 0 then n - 1 else k.val - 1, by have := k.isLt; split_ifs <;> omega⟩

theorem prv_val (k : Fin n) : (prv k).val = if k.val = 0 then n - 1 else k.val - 1 := rfl

theorem nxt_prv (k : Fin n) : nxt (prv k) = k := by
  have hk := k.isLt
  ext
  rw [nxt_val, prv_val]
  split_ifs <;> omega

theorem nxt_eq_iff (e k : Fin n) : nxt e = k ↔ e = prv k := by
  constructor
  · intro h
    apply nxt_inj
    rw [h, nxt_prv]
  · intro h
    rw [h, nxt_prv]

theorem prv_ne_self (hn : 2 ≤ n) (k : Fin n) : prv k ≠ k := by
  intro h
  have h1 := congrArg Fin.val h
  rw [prv_val] at h1
  have := k.isLt
  split_ifs at h1 <;> omega

/-- The edges at the vertex `z` are `z` (leaving `z`) and `prv z` (entering `z`). -/
theorem incident_iff (e z : Fin n) : Incident e z ↔ e = z ∨ e = prv z := by
  unfold Incident tl hd
  rw [eq_comm (a := z), eq_comm (a := z) (b := nxt e), nxt_eq_iff]

theorem indep_comm (e f : Fin n) : Indep e f ↔ Indep f e := by
  unfold Indep
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
    exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h4, Ne.symm h3, Ne.symm h5⟩

theorem not_indep_self (e : Fin n) : ¬ Indep e e := fun h => h.1 rfl

/-! ## Values in `ZMod 2` -/

/-- The `0/1` value of a Boolean in `ZMod 2`. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem bz_true : bz true = 1 := rfl
@[simp] theorem bz_false : bz false = 0 := rfl

theorem bz_xor (a b : Bool) : bz (xor a b) = bz a + bz b := by
  cases a <;> cases b <;> rfl

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

/-! ## The orders `<ₑ` -/

theorem lt_asymm (P : Pattern n) {e f g : Fin n} (h : P.lt e f g = true) : P.lt e g f = false := by
  cases h' : P.lt e g f
  · rfl
  · have := P.lt_trans e f g f h h'
    rw [P.lt_irrefl] at this
    exact absurd this Bool.false_ne_true

/-- For `f, g ∈ I(e)`, `f ≠ g`: `[g <ₑ f] = 1 + [f <ₑ g]` in `ZMod 2`. -/
theorem bz_lt_flip (P : Pattern n) {e f g : Fin n} (hf : Indep e f) (hg : Indep e g) (hfg : f ≠ g) :
    bz (P.lt e g f) = 1 + bz (P.lt e f g) := by
  rcases P.lt_total e f g hf hg hfg with h | h
  · rw [h, lt_asymm P h]; rfl
  · rw [h, lt_asymm P h]; rfl

/-- For `f ≠ g` with `g ∈ I(e)`: `[g <ₑ f] = [f ∈ I(e)] + [f <ₑ g]` in `ZMod 2`. -/
theorem bz_lt_flip' (P : Pattern n) {e f g : Fin n} (hg : Indep e g) (hfg : f ≠ g) :
    bz (P.lt e g f) = (if Indep e f then 1 else 0) + bz (P.lt e f g) := by
  by_cases hf : Indep e f
  · rw [if_pos hf, bz_lt_flip P hf hg hfg]
  · rw [if_neg hf]
    have h1 : P.lt e g f = false := by
      cases h : P.lt e g f
      · rfl
      · exact absurd (P.lt_dom e g f h).2 hf
    have h2 : P.lt e f g = false := by
      cases h : P.lt e f g
      · rfl
      · exact absurd (P.lt_dom e f g h).1 hf
    rw [h1, h2]; rfl

/-! ## The order of leg ends -/

/-- The edge of a leg end. -/
def lab : LegEnd n → Fin n
  | .left e => e
  | .cornerY e => e
  | .right e => e
  | .cornerX e => e

/-- A leg end that occurs after cutting along `r`: a side end of an edge of `I(r)`, the end at the
corner `y` of the edge leaving `y = hd r`, or the end at the corner `x` of the edge entering
`x = tl r`. -/
def Valid (r : Fin n) : LegEnd n → Prop
  | .left e => Indep r e
  | .cornerY e => e = hd r
  | .right e => Indep r e
  | .cornerX e => hd e = tl r

theorem block_lt_prec (P : Pattern n) (r : Fin n) {X Y : LegEnd n} (h : block X < block Y) :
    prec P r X Y = true := by
  cases X <;> cases Y <;> simp_all [prec, block]

theorem block_le_of_prec (P : Pattern n) (r : Fin n) {X Y : LegEnd n}
    (h : prec P r X Y = true) : block X ≤ block Y := by
  cases X <;> cases Y <;> simp_all [prec, block]

theorem prec_irrefl (P : Pattern n) (r : Fin n) (X : LegEnd n) : prec P r X X = false := by
  cases X <;> simp [prec, block, P.lt_irrefl]

theorem prec_trans (P : Pattern n) (r : Fin n) {X Y Z : LegEnd n} (h1 : prec P r X Y = true)
    (h2 : prec P r Y Z = true) : prec P r X Z = true := by
  have b1 := block_le_of_prec P r h1
  have b2 := block_le_of_prec P r h2
  rcases Nat.lt_or_ge (block X) (block Z) with h | h
  · exact block_lt_prec P r h
  · cases X <;> cases Y <;> cases Z <;> simp only [prec, block] at h1 h2 h b1 b2 ⊢ <;>
      first
      | omega
      | exact P.lt_trans _ _ _ _ h1 h2
      | exact P.lt_trans _ _ _ _ h2 h1
      | simp_all

theorem prec_asymm (P : Pattern n) (r : Fin n) {X Y : LegEnd n} (h : prec P r X Y = true) :
    prec P r Y X = false := by
  cases h' : prec P r Y X
  · rfl
  · have := prec_trans P r h h'
    rw [prec_irrefl] at this
    exact absurd this Bool.false_ne_true

theorem prec_total (P : Pattern n) (r : Fin n) {X Y : LegEnd n} (hX : Valid r X) (hY : Valid r Y)
    (hXY : X ≠ Y) : prec P r X Y = true ∨ prec P r Y X = true := by
  cases X with
  | left a =>
    cases Y with
    | left b => exact P.lt_total r a b hX hY (fun h => hXY (by rw [h]))
    | cornerY b => exact Or.inl rfl
    | right b => exact Or.inl rfl
    | cornerX b => exact Or.inl rfl
  | cornerY a =>
    cases Y with
    | left b => exact Or.inr rfl
    | cornerY b =>
      exact absurd ((hX : a = hd r).trans (hY : b = hd r).symm) (fun h => hXY (by rw [h]))
    | right b => exact Or.inl rfl
    | cornerX b => exact Or.inl rfl
  | right a =>
    cases Y with
    | left b => exact Or.inr rfl
    | cornerY b => exact Or.inr rfl
    | right b => exact (P.lt_total r a b hX hY (fun h => hXY (by rw [h]))).symm
    | cornerX b => exact Or.inl rfl
  | cornerX a =>
    cases Y with
    | left b => exact Or.inr rfl
    | cornerY b => exact Or.inr rfl
    | right b => exact Or.inr rfl
    | cornerX b =>
      exact absurd (nxt_inj ((hX : nxt a = tl r).trans (hY : nxt b = tl r).symm))
        (fun h => hXY (by rw [h]))

/-! ## The arc indicator modulo 2 -/

/-- Propositional core: for a strict order given by six Booleans on three elements
`X, P₁, P₂` (`a = [X ≺ P₁]`, `a' = [P₁ ≺ X]`, `b = [P₂ ≺ X]`, `b' = [X ≺ P₂]`,
`c = [P₁ ≺ P₂]`, `c' = [P₂ ≺ P₁]`), total, asymmetric and transitive, the indicator of the arc
from `P₁` to `P₂` is
`[P₁ ≺ X] + [P₂ ≺ X] + [P₂ ≺ P₁]` modulo 2. The proof splits the six Booleans (a fixed
propositional check; nothing grows with a parameter). -/
theorem bet_core (a a' b b' c c' : Bool)
    (ta : a = true ∨ a' = true) (tb : b = true ∨ b' = true) (tc : c = true ∨ c' = true)
    (aa : a = true → a' = false) (ab : b = true → b' = false) (ac : c = true → c' = false)
    (t1 : a = true → c = true → b' = true) (t2 : b' = true → c' = true → a = true)
    (t3 : a' = true → b' = true → c = true) (t4 : b = true → a = true → c' = true)
    (t5 : c = true → b = true → a' = true) (t6 : c' = true → a' = true → b = true) :
    bz (if c then a' && b' else a' || b') = bz a' + bz b + bz c' := by
  have key : (if c then a' && b' else a' || b') = xor (xor a' b) c' := by
    cases a <;> cases a' <;> cases b <;> cases b' <;> cases c <;> cases c' <;>
      simp at *
  rw [key, bz_xor, bz_xor]

/-- **The arc indicator in `ZMod 2`.** For pairwise different valid leg ends `X, P₁, P₂`:
`[X ∈ (P₁, P₂)] = [P₁ ≺ X] + [P₂ ≺ X] + [P₂ ≺ P₁]`. -/
theorem between_bz (P : Pattern n) (r : Fin n) {X P₁ P₂ : LegEnd n} (hX : Valid r X)
    (h₁ : Valid r P₁) (h₂ : Valid r P₂) (hX1 : X ≠ P₁) (hX2 : X ≠ P₂) (h12 : P₁ ≠ P₂) :
    bz (between P r X P₁ P₂) =
      bz (prec P r P₁ X) + bz (prec P r P₂ X) + bz (prec P r P₂ P₁) := by
  unfold between
  exact bet_core (prec P r X P₁) (prec P r P₁ X) (prec P r P₂ X) (prec P r X P₂)
    (prec P r P₁ P₂) (prec P r P₂ P₁) (prec_total P r hX h₁ hX1)
    (prec_total P r h₂ hX (Ne.symm hX2)) (prec_total P r h₁ h₂ h12)
    (prec_asymm P r) (prec_asymm P r) (prec_asymm P r)
    (fun h1 h2 => prec_trans P r h1 h2) (fun h1 h2 => prec_trans P r h1 h2)
    (fun h1 h2 => prec_trans P r h1 h2) (fun h1 h2 => prec_trans P r h1 h2)
    (fun h1 h2 => prec_trans P r h1 h2) (fun h1 h2 => prec_trans P r h1 h2)

/-- **Arc additivity.** For pairwise different valid leg ends `X, P, Q, R`, the sum `[X ∈ (P,Q)] + [X ∈
 (Q,R)] + [X ∈ (P,R)]` in `ZMod 2` equals `[Q ≺ P] + [R ≺ Q] + [R ≺ P]`; in particular it does not
 depend on `X`. -/
theorem arc_add (P : Pattern n) (r : Fin n) {X A B C : LegEnd n} (hX : Valid r X)
    (hA : Valid r A) (hB : Valid r B) (hC : Valid r C) (hXA : X ≠ A) (hXB : X ≠ B) (hXC : X ≠ C)
    (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) :
    bz (between P r X A B) + bz (between P r X B C) + bz (between P r X A C) =
      bz (prec P r B A) + bz (prec P r C B) + bz (prec P r C A) := by
  rw [between_bz P r hX hA hB hXA hXB hAB, between_bz P r hX hB hC hXB hXC hBC,
    between_bz P r hX hA hC hXA hXC hAC]
  have e1 := zmod2_add_self (bz (prec P r A X))
  have e2 := zmod2_add_self (bz (prec P r B X))
  have e3 := zmod2_add_self (bz (prec P r C X))
  linear_combination e1 + e2 + e3

end ConwayThrackle.RankParity
