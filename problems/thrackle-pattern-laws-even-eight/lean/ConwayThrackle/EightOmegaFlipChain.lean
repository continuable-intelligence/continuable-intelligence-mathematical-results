import ConwayThrackle.EightOmegaPlace

set_option autoImplicit false

/-!
# The flip chain along the A-cycle (the flip chain)

* `omg_flipChain`: `c_i g_i = -(g_0 + ... + g_{i-1})` for `1 ≤ i ≤ m-2`, `c_i = Π(κ_i, x)` and
  `c_{m-2} = 1` (the neighbour `A_{x-1}`);
* `omg_flipChain_bound`: every partial sum `-(g_0 + ... + g_{i-1})`, `1 ≤ i ≤ m-3`, is `0` or `g_i`:
  the walk of the `g` has height at most one, and a zero `g_i` occurs only at partial sum `0`;
* `omg_g_hub`, `omg_g_hub'`: on the hub pairs of rows (`l = 1`, `l = n-1`) a hub A-edge enters with
  one term only (`B_0`, `B_{n-1}` miss it), the entry point of the hub flip system.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv nxt_inj)

variable {m n : ℕ}

/-- The `i`-th A-edge after the cut `A_x`: `κ_i = A_{x+1+i}`. -/
def omg_arc (x : Fin m) (i : ℕ) : Fin m := (nxt : Fin m → Fin m)^[i + 1] x

theorem omg_arc_val (x : Fin m) (i : ℕ) : (omg_arc x i).val = (x.val + (i + 1)) % m := by
  unfold omg_arc
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change (((nxt : Fin m → Fin m)^[i + 1] x).val + 1) % m = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem omg_arc_succ (x : Fin m) (i : ℕ) : omg_arc x (i + 1) = nxt (omg_arc x i) := by
  unfold omg_arc
  rw [Function.iterate_succ_apply']

theorem omg_arc_ne (x : Fin m) {i : ℕ} (hi : i + 2 ≤ m) : omg_arc x i ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  rw [omg_arc_val] at hv
  have hx := x.isLt
  by_cases hlt : x.val + (i + 1) < m
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega

/-- The whole-edge (K2) terms of `A_k` against `B_{l-1}, B_l` at `b_l`, cut `A_x`. -/
def omg_g {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (l : Fin n)
    (k : Fin m) : ℤ :=
  omg_G P (.inl x) (.inr l) (.inr (prv l)) (.inr l) (.inl k)

/-- **The flip chain**: at a sign flip of `A_x` at `b_l`, the place bit of `κ_i` times its term is the
 negative partial sum of the terms before it; at `i = m-2` (`κ_i = A_{x-1}`) the factor is `1`. -/
theorem omg_flipChain (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (l : Fin n) (hl : l.val ≠ 0)
    (hs : P.sgn (.inr (prv l)) (.inl x) ≠ P.sgn (.inr l) (.inl x)) :
    ∀ i : ℕ, 1 ≤ i → i + 2 ≤ m →
      (if omg_arc x i = prv x then 1 else if omg_Pi P (omg_arc x i) x = true then 1 else 0) *
          omg_g P x l (omg_arc x i) =
        -∑ j ∈ Finset.range i, omg_g P x l (omg_arc x j) := by
  have hprv : ∀ i, prv (omg_arc x (i + 1)) = omg_arc x i := fun i => by
    rw [omg_arc_succ]
    exact prv_nxt _
  have hne1 : ∀ i, 1 ≤ i → i + 2 ≤ m → omg_arc x i ≠ nxt x := by
    intro i h1 h2 h
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [omg_arc_succ] at h
    exact omg_arc_ne x (i := j) (by omega) (nxt_inj h)
  have hnp : ∀ i, i + 3 ≤ m → omg_arc x i ≠ prv x := by
    intro i h2 h
    apply omg_arc_ne x (i := i + 1) (by omega)
    rw [omg_arc_succ, h, nxt_prv]
  have fl : ∀ i, 1 ≤ i → i + 2 ≤ m → _ := fun i h1 h2 =>
    omg_flip hm hn P hK hB x hx0 hx1 l hl (omg_arc x i) (omg_arc_ne x h2) (hne1 i h1 h2) hs
  intro i h1 h2
  induction i, h1 using Nat.le_induction with
  | base =>
    have f := fl 1 le_rfl h2
    have h0 : omg_arc x 0 = nxt x := rfl
    rw [hprv 0, if_pos h0, one_mul] at f
    rw [Finset.sum_range_one]
    unfold omg_g
    change omg_G P _ _ _ _ (.inl (omg_arc x 0)) + _ = 0 at f
    linarith
  | succ i hi ih =>
    have f := fl (i + 1) (by omega) h2
    have e := ih (by omega)
    rw [hprv i, if_neg (hne1 i hi (by omega))] at f
    rw [if_neg (hnp i (by omega))] at e
    rw [Finset.sum_range_succ]
    unfold omg_g at e ⊢
    cases hP : omg_Pi P (omg_arc x i) x
    · simp only [hP] at f e
      simp only [Bool.false_eq_true, if_false, one_mul, zero_mul] at f e
      linarith
    · simp only [hP] at f e
      simp only [if_true, zero_mul, one_mul, zero_add] at f e
      linarith

/-- **Height at most one**: off the neighbour `A_{x-1}`, every partial sum of the flip chain is `0`
or the next term. -/
theorem omg_flipChain_bound (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0)
    (hx1 : (nxt x).val ≠ 0) (l : Fin n) (hl : l.val ≠ 0)
    (hs : P.sgn (.inr (prv l)) (.inl x) ≠ P.sgn (.inr l) (.inl x)) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i + 3 ≤ m) :
    -∑ j ∈ Finset.range i, omg_g P x l (omg_arc x j) = 0 ∨
      -∑ j ∈ Finset.range i, omg_g P x l (omg_arc x j) = omg_g P x l (omg_arc x i) := by
  have c := omg_flipChain hm hn P hK hB x hx0 hx1 l hl hs i h1 (by omega)
  have hnp : omg_arc x i ≠ prv x := by
    intro h
    apply omg_arc_ne x (i := i + 1) (by omega)
    rw [omg_arc_succ, h, nxt_prv]
  rw [if_neg hnp] at c
  cases hP : omg_Pi P (omg_arc x i) x
  · left
    rw [← c, hP]
    simp
  · right
    rw [← c, hP]
    simp

/-- **Hub entry at `l = 1`**: `B_0` misses the hub A-edges, so a hub `A_k` enters the chain at
`b_1` with the one term of `B_1`: `g(A_k) = [A_k <_{B_1} A_x] σ_1(k)`. -/
theorem omg_g_hub (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0) (l : Fin n) (hl : l.val ≠ 0)
    (hl1 : (prv l).val = 0) (k : Fin m) (hk : AtHub k) :
    omg_g P x l k =
      if P.lt (.inr l) (.inl k) (.inl x) = true then P.sgn (.inr l) (.inl k) else 0 := by
  have h1 : (eight hm hn).hd (.inr (prv l)) = .inr l := by
    change vB _ (nxt (prv l)) = _
    rw [nxt_prv, vB_of_ne _ hl]
  have h2 : (eight hm hn).tl (.inr l) = .inr l := by
    change vB _ l = _
    rw [vB_of_ne _ hl]
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have i1 : (eight hm hn).Indep (.inr (prv l)) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hxh h.1)
  have i2 : (eight hm hn).Indep (.inr l) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hxh h.1)
  have z : P.lt (.inr (prv l)) (.inl x) (.inl k) = false := by
    cases h : P.lt (.inr (prv l)) (.inl x) (.inl k)
    · rfl
    · exact absurd ((indep_rl _ _).mp (P.lt_dom _ _ _ h).2) (fun c => c ⟨hk, Or.inl hl1⟩)
  unfold omg_g
  rw [omg_G_eq P h1 h2 i1 i2, z]
  simp

/-- **Hub entry at `l = n-1`**: `B_{n-1}` misses the hub A-edges, so a hub `A_k` enters the chain at
`b_{n-1}` with the one term of `B_{n-2}`: `g(A_k) = [A_x <_{B_{n-2}} A_k] σ_{n-2}(k)`. -/
theorem omg_g_hub' (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0) (l : Fin n) (hl : l.val ≠ 0)
    (hl2 : (nxt l).val = 0) (k : Fin m) (hk : AtHub k) :
    omg_g P x l k =
      if P.lt (.inr (prv l)) (.inl x) (.inl k) = true then P.sgn (.inr (prv l)) (.inl k)
        else 0 := by
  have h1 : (eight hm hn).hd (.inr (prv l)) = .inr l := by
    change vB _ (nxt (prv l)) = _
    rw [nxt_prv, vB_of_ne _ hl]
  have h2 : (eight hm hn).tl (.inr l) = .inr l := by
    change vB _ l = _
    rw [vB_of_ne _ hl]
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have i1 : (eight hm hn).Indep (.inr (prv l)) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hxh h.1)
  have i2 : (eight hm hn).Indep (.inr l) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hxh h.1)
  have z : P.lt (.inr l) (.inl k) (.inl x) = false := by
    cases h : P.lt (.inr l) (.inl k) (.inl x)
    · rfl
    · exact absurd ((indep_rl _ _).mp (P.lt_dom _ _ _ h).1) (fun c => c ⟨hk, Or.inr hl2⟩)
  unfold omg_g
  rw [omg_G_eq P h1 h2 i1 i2, z]
  simp

end ConwayThrackle.Gen.EightHub
