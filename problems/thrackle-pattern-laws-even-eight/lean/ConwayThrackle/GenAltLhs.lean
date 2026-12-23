import ConwayThrackle.GenAltRhs

set_option autoImplicit false

/-!
# The left-hand side of (K2) summed with the character of an even cycle

Cut along an edge `r`. For a directed cycle `A` of even length whose edges are independent of `r`, a
vertex `w` and edges `f₁, f₂`, the left-hand side of (K2) at `(r; a_k, w; A_{k-1}, A_k; f₁, f₂)`
(with `a_k = A.v k`, the edge `A_{k-1}` into `a_k` and `A_k` out of it) is summed over `k` with the
weights `(-1)^k` and regrouped by the edges of `A`: the edge `A_x` enters with its tail leg at `k =
x` (weight `(-1)^x`, it meets `f` iff `f <_{A_x} r`) and with its head leg at `k = x + 1` (weight
`(-1)^{x+1}`, it meets `f` iff `r <_{A_x} f`), so the coefficient of `sgn(A_x, f)` is `(-1)^x
σ_{A_x}(f)` with `σ_e(f) = [f <ₑ r] - [r <ₑ f]` (`legW`). Result (`alt_lhs`): `Σ_k (-1)^k LHS_k =
Σ_x (-1)^x (ε_w(f₁) legW(A_x, f₁) + ε'_w(f₂) legW(A_x, f₂))`, where `ε_w(f₁) = epsIn G f₁ w`,
`ε'_w(f₂) = epsOut G f₂ w` and `legW(e, f) = [e ∥ f ∧ f meets e on the leg of f at w] sgn(e, f)
σ_e(f)`. No part of condition (K) is used.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv nxt_val nxt_prv)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- `σ_e(f) = [f <ₑ r] - [r <ₑ f]`: which leg of `e` (cut along `r`) meets `f`. -/
def legSide (P : Pattern G) (r e f : E) : ℤ :=
  (if P.lt e f r then 1 else 0) - (if P.lt e r f then 1 else 0)

/-- The weight of an edge `e` against the leg of `f` at `w`:
`[e ∥ f ∧ f meets e on its leg at w] sgn(e, f) σ_e(f)`. -/
def legW (P : Pattern G) (r e f : E) (w : V) : ℤ :=
  if G.Indep e f ∧ MeetsLeg P r f w e then P.sgn e f * legSide P r e f else 0

/-- A term of (K2) whose first edge `e` has its head at `z` and is independent of `r`: it meets
`f` iff `r <ₑ f`. -/
theorem term_head (P : Pattern G) {r e : E} {z : V} (hd : G.hd e = z) (hi : G.Indep e r)
    (w : V) (f : E) (εf : ℤ) :
    term P r z w e f (epsIn G e z) εf =
      if G.Indep e f ∧ MeetsLeg P r f w e then
        εf * P.sgn e f * (if P.lt e r f then 1 else 0) else 0 := by
  have hε : epsIn G e z = 1 := by unfold epsIn; rw [if_pos hd]
  have hz : z ≠ G.tl e := fun h => G.tl_ne_hd e (h.symm.trans hd.symm)
  have hm : MeetsLeg P r e z f ↔ P.lt e r f = true := by
    unfold MeetsLeg
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd hi h
      · exact absurd h hz
      · exact h
    · intro h; exact Or.inr (Or.inr ⟨hd.symm, h⟩)
  unfold term
  rw [hε]
  by_cases h1 : G.Indep e f ∧ MeetsLeg P r f w e
  · by_cases h2 : P.lt e r f = true
    · rw [if_pos ⟨h1.1, hm.mpr h2, h1.2⟩, if_pos h1, if_pos h2]; ring
    · rw [if_neg (fun h => h2 (hm.mp h.2.1)), if_pos h1, if_neg h2]; ring
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.2⟩), if_neg h1]

/-- A term of (K2) whose first edge `e` has its tail at `z` and is independent of `r`: it meets
`f` iff `f <ₑ r`. -/
theorem term_tail (P : Pattern G) {r e : E} {z : V} (tl : G.tl e = z) (hi : G.Indep e r)
    (w : V) (f : E) (εf : ℤ) :
    term P r z w e f (epsOut G e z) εf =
      if G.Indep e f ∧ MeetsLeg P r f w e then
        εf * P.sgn e f * (if P.lt e f r then 1 else 0) else 0 := by
  have hε : epsOut G e z = 1 := by unfold epsOut; rw [if_pos tl]
  have hz : z ≠ G.hd e := fun h => G.tl_ne_hd e (tl.trans h)
  have hm : MeetsLeg P r e z f ↔ P.lt e f r = true := by
    unfold MeetsLeg
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd hi h
      · exact h
      · exact absurd h hz
    · intro h; exact Or.inr (Or.inl ⟨tl.symm, h⟩)
  unfold term
  rw [hε]
  by_cases h1 : G.Indep e f ∧ MeetsLeg P r f w e
  · by_cases h2 : P.lt e f r = true
    · rw [if_pos ⟨h1.1, hm.mpr h2, h1.2⟩, if_pos h1, if_pos h2]; ring
    · rw [if_neg (fun h => h2 (hm.mp h.2.1)), if_pos h1, if_neg h2]; ring
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.2⟩), if_neg h1]

/-- The tail term minus the head term of one edge is `ε legW`. -/
theorem tail_sub_head (P : Pattern G) (r e f : E) (w : V) (ε : ℤ) :
    ((if G.Indep e f ∧ MeetsLeg P r f w e then
        ε * P.sgn e f * (if P.lt e f r then 1 else 0) else 0) -
      (if G.Indep e f ∧ MeetsLeg P r f w e then
        ε * P.sgn e f * (if P.lt e r f then 1 else 0) else 0) : ℤ) =
      ε * legW P r e f w := by
  unfold legW legSide
  split_ifs <;> ring

theorem alt_lhs (P : Pattern G) {n : ℕ} (hn : Even n) (A : GCycle G n) (hA : Directed A)
    {r : E} (hAr : ∀ k, G.Indep r (A.a k)) (w : V) (f₁ f₂ : E) :
    ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) *
        (term P r (A.v k) w (A.a (prv k)) f₁ (epsIn G (A.a (prv k)) (A.v k)) (epsIn G f₁ w)
          + term P r (A.v k) w (A.a (prv k)) f₂ (epsIn G (A.a (prv k)) (A.v k)) (epsOut G f₂ w)
          + term P r (A.v k) w (A.a k) f₁ (epsOut G (A.a k) (A.v k)) (epsIn G f₁ w)
          + term P r (A.v k) w (A.a k) f₂ (epsOut G (A.a k) (A.v k)) (epsOut G f₂ w)) =
      ∑ x : Fin n, (-1 : ℤ) ^ (x : ℕ) *
        (epsIn G f₁ w * legW P r (A.a x) f₁ w + epsOut G f₂ w * legW P r (A.a x) f₂ w) := by
  have hd : ∀ k : Fin n, G.hd (A.a (prv k)) = A.v k := by
    intro k; have := (hA (prv k)).2; rwa [nxt_prv] at this
  have hi : ∀ k, G.Indep (A.a k) r := fun k => indep_comm.mp (hAr k)
  -- head and tail parts
  set Hd : Fin n → ℤ := fun x =>
    (if G.Indep (A.a x) f₁ ∧ MeetsLeg P r f₁ w (A.a x) then
        epsIn G f₁ w * P.sgn (A.a x) f₁ * (if P.lt (A.a x) r f₁ then 1 else 0) else 0) +
      (if G.Indep (A.a x) f₂ ∧ MeetsLeg P r f₂ w (A.a x) then
        epsOut G f₂ w * P.sgn (A.a x) f₂ * (if P.lt (A.a x) r f₂ then 1 else 0) else 0) with hHd
  set Tl : Fin n → ℤ := fun x =>
    (if G.Indep (A.a x) f₁ ∧ MeetsLeg P r f₁ w (A.a x) then
        epsIn G f₁ w * P.sgn (A.a x) f₁ * (if P.lt (A.a x) f₁ r then 1 else 0) else 0) +
      (if G.Indep (A.a x) f₂ ∧ MeetsLeg P r f₂ w (A.a x) then
        epsOut G f₂ w * P.sgn (A.a x) f₂ * (if P.lt (A.a x) f₂ r then 1 else 0) else 0) with hTl
  have hk : ∀ k : Fin n,
      term P r (A.v k) w (A.a (prv k)) f₁ (epsIn G (A.a (prv k)) (A.v k)) (epsIn G f₁ w)
          + term P r (A.v k) w (A.a (prv k)) f₂ (epsIn G (A.a (prv k)) (A.v k)) (epsOut G f₂ w)
          + term P r (A.v k) w (A.a k) f₁ (epsOut G (A.a k) (A.v k)) (epsIn G f₁ w)
          + term P r (A.v k) w (A.a k) f₂ (epsOut G (A.a k) (A.v k)) (epsOut G f₂ w) =
        Hd (prv k) + Tl k := by
    intro k
    rw [term_head P (hd k) (hi (prv k)), term_head P (hd k) (hi (prv k)),
      term_tail P (hA k).1 (hi k), term_tail P (hA k).1 (hi k), hHd, hTl]
    ring
  have hre : ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) * Hd (prv k) =
      - ∑ x : Fin n, (-1 : ℤ) ^ (x : ℕ) * Hd x := by
    rw [← (nxt_bijective (p := n)).sum_comp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [prv_nxt, neg_one_pow_nxt hn]
    ring
  rw [Finset.sum_congr rfl fun (k : Fin n) _ => by rw [hk k]]
  rw [Finset.sum_congr rfl fun k _ => mul_add _ _ _, Finset.sum_add_distrib, hre,
    neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 := tail_sub_head P r (A.a x) f₁ w (epsIn G f₁ w)
  have e2 := tail_sub_head P r (A.a x) f₂ w (epsOut G f₂ w)
  rw [hHd, hTl]
  simp only
  rw [← e1, ← e2]
  ring

end ConwayThrackle.Gen
