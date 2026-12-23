import ConwayThrackle.GenGlue

set_option autoImplicit false

/-!
# The path-last law of (K2)

Let `r` be an edge and `e₀ → e₁ → e₂ → e₃` a directed path of four edges (the head of each is the
tail of the next) with `e₁, e₃` independent, all four independent of `r`, all four with one sign `s
= ±1` against `r`, and on each of the four every crossing with another of the four before the
crossing with `r` (`r` is crossed last on the path). Then (K2) fails (`not_condK2_of_path_last`).

Proof: three instances of the cross-last law (`Gen.cross_last_law`, `Gen.cross_last_law_neg`), at
the cut edge `r` and the vertex pairs `(v₁, v₂)`, `(v₂, v₃)`, `(v₁, v₃)` of the path (`vₖ = hd
eₖ₋₁`). At the two adjacent pairs the left-hand side vanishes (the out-edges touch), so the order
`<ᵣ` compares consecutive path edges in one direction: `[e₀ <ᵣ e₁] = [e₁ <ᵣ e₂] = [e₂ <ᵣ e₃]` (sign
`-1`; reversed for `+1`). A linear order that is monotone on the chain compares `e₀, e₂` as it
compares `e₁, e₃` (`lt_chain`), so the right-hand side at `(v₁, v₃)` is `0`, while the left-hand
side is `sgn(e₁, e₃) = ±1`.

So no order along `r` rescues a design in which `r` is crossed after the mutual crossings of a
four-edge path with one sign against `r`: the law holds for every pattern on every graph.

Consumers:
* `not_compatible`: the sign-compatible order `L` of the brief (`[L (B_{z-1}) (B_{w-1})] - [L (B_z)
  (B_w)] = [B_z ∥ B_w] sgn(B_z, B_w)` for all vertices `z ≠ w` of `C_n` off the hub) does not exist
  for any `n ≥ 4` and any cycle pattern; condition (K) is not needed.
-/

namespace ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

section Chain

variable (P : Pattern G) {r a b c d : E}

omit [DecidableEq V] [DecidableEq E] in
/-- A linear order that compares the consecutive members of a chain `a, b, c, d` in one direction
compares `a, c` as it compares `b, d`. -/
theorem lt_chain (ha : G.Indep r a) (hb : G.Indep r b) (hc : G.Indep r c) (hd : G.Indep r d)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (h1 : P.lt r a b = P.lt r b c)
    (h2 : P.lt r b c = P.lt r c d) : P.lt r a c = P.lt r b d := by
  cases hx : P.lt r a b with
  | true =>
    have hbc' : P.lt r b c = true := h1 ▸ hx
    have hcd' : P.lt r c d = true := h2 ▸ hbc'
    rw [P.lt_trans r a b c hx hbc', P.lt_trans r b c d hbc' hcd']
  | false =>
    have hbc' : P.lt r b c = false := h1 ▸ hx
    have hcd' : P.lt r c d = false := h2 ▸ hbc'
    have hba : P.lt r b a = true := by
      rcases P.lt_total r a b ha hb hab with h | h
      · rw [hx] at h; exact absurd h Bool.false_ne_true
      · exact h
    have hcb : P.lt r c b = true := by
      rcases P.lt_total r b c hb hc hbc with h | h
      · rw [hbc'] at h; exact absurd h Bool.false_ne_true
      · exact h
    have hdc : P.lt r d c = true := by
      rcases P.lt_total r c d hc hd hcd with h | h
      · rw [hcd'] at h; exact absurd h Bool.false_ne_true
      · exact h
    rw [lt_asymm P (P.lt_trans r c b a hcb hba), lt_asymm P (P.lt_trans r d c b hdc hcb)]

end Chain

theorem bool_eq_of_ite_sub {x y : Bool}
    (h : (0 : ℤ) = (if x = true then 1 else 0) - (if y = true then 1 else 0)) : x = y := by
  cases x <;> cases y <;> simp_all

theorem ite_sub_self (x : Bool) :
    ((if x = true then 1 else 0 : ℤ) - (if x = true then 1 else 0)) = 0 := sub_self _

section Law

variable (P : Pattern G) {r e₀ e₁ e₂ e₃ : E}

omit [DecidableEq V] [DecidableEq E] in
theorem not_indep_of_head_tail {e f : E} (h : G.hd e = G.tl f) : ¬ G.Indep e f :=
  fun hi => hi.2.2.2.1 h

/-- The four edges of the path, as the hypothesis `last` of the cross-last law reads them. -/
def OnPath (e₀ e₁ e₂ e₃ e : E) : Prop := e = e₀ ∨ e = e₁ ∨ e = e₂ ∨ e = e₃

omit [DecidableEq V] [DecidableEq E] in
theorem onPath_of_sub {e₀ e₁ e₂ e₃ x₁ x₂ x₃ x₄ : E} (h₁ : OnPath e₀ e₁ e₂ e₃ x₁)
    (h₂ : OnPath e₀ e₁ e₂ e₃ x₂) (h₃ : OnPath e₀ e₁ e₂ e₃ x₃) (h₄ : OnPath e₀ e₁ e₂ e₃ x₄) (e : E)
    (he : e = x₁ ∨ e = x₂ ∨ e = x₃ ∨ e = x₄) : OnPath e₀ e₁ e₂ e₃ e := by
  rcases he with rfl | rfl | rfl | rfl <;> assumption

/-- **Path-last law, sign `-1`.** -/
theorem not_condK2_of_path_last_neg (h01 : G.hd e₀ = G.tl e₁) (h12 : G.hd e₁ = G.tl e₂)
    (h23 : G.hd e₂ = G.tl e₃) (i₀ : G.Indep e₀ r) (i₁ : G.Indep e₁ r) (i₂ : G.Indep e₂ r)
    (i₃ : G.Indep e₃ r) (s₀ : P.sgn e₀ r = -1) (s₁ : P.sgn e₁ r = -1) (s₂ : P.sgn e₂ r = -1)
    (s₃ : P.sgn e₃ r = -1)
    (last : ∀ e g : E, OnPath e₀ e₁ e₂ e₃ e → OnPath e₀ e₁ e₂ e₃ g → G.Indep e g →
      P.lt e g r = true)
    (h13 : G.Indep e₁ e₃) : ¬ CondK2 P := by
  intro hK
  have p₀ : OnPath e₀ e₁ e₂ e₃ e₀ := Or.inl rfl
  have p₁ : OnPath e₀ e₁ e₂ e₃ e₁ := Or.inr (Or.inl rfl)
  have p₂ : OnPath e₀ e₁ e₂ e₃ e₂ := Or.inr (Or.inr (Or.inl rfl))
  have p₃ : OnPath e₀ e₁ e₂ e₃ e₃ := Or.inr (Or.inr (Or.inr rfl))
  -- adjacent pair `(v₁, v₂)`
  have A := cross_last_law_neg P hK (z := G.hd e₀) (w := G.hd e₁)
    (by rw [h01]; exact G.tl_ne_hd e₁) rfl h01.symm rfl h12.symm i₀ i₁ i₁ i₂ s₀ s₁ s₁ s₂
    (fun e g he hg => last e g (onPath_of_sub p₀ p₁ p₁ p₂ e he) (onPath_of_sub p₀ p₁ p₁ p₂ g hg))
  rw [if_neg (not_indep_of_head_tail h12)] at A
  -- adjacent pair `(v₂, v₃)`
  have B := cross_last_law_neg P hK (z := G.hd e₁) (w := G.hd e₂)
    (by rw [h12]; exact G.tl_ne_hd e₂) rfl h12.symm rfl h23.symm i₁ i₂ i₂ i₃ s₁ s₂ s₂ s₃
    (fun e g he hg => last e g (onPath_of_sub p₁ p₂ p₂ p₃ e he) (onPath_of_sub p₁ p₂ p₂ p₃ g hg))
  rw [if_neg (not_indep_of_head_tail h23)] at B
  -- the pair `(v₁, v₃)`
  have C := cross_last_law_neg P hK (z := G.hd e₀) (w := G.hd e₂)
    (by rw [h01, h23]; exact h13.2.1) rfl h01.symm rfl h23.symm i₀ i₁ i₂ i₃ s₀ s₁ s₂ s₃
    (fun e g he hg => last e g (onPath_of_sub p₀ p₁ p₂ p₃ e he) (onPath_of_sub p₀ p₁ p₂ p₃ g hg))
  rw [if_pos h13] at C
  have hch := lt_chain P (indep_comm.mp i₀) (indep_comm.mp i₁) (indep_comm.mp i₂)
    (indep_comm.mp i₃) (ne_of_head_tail rfl h01.symm) (ne_of_head_tail rfl h12.symm)
    (ne_of_head_tail rfl h23.symm) (bool_eq_of_ite_sub A) (bool_eq_of_ite_sub B)
  rw [hch, ite_sub_self] at C
  rcases P.sgn_unit e₁ e₃ h13 with h | h <;> rw [h] at C <;> norm_num at C

/-- **Path-last law, sign `+1`.** -/
theorem not_condK2_of_path_last_pos (h01 : G.hd e₀ = G.tl e₁) (h12 : G.hd e₁ = G.tl e₂)
    (h23 : G.hd e₂ = G.tl e₃) (i₀ : G.Indep e₀ r) (i₁ : G.Indep e₁ r) (i₂ : G.Indep e₂ r)
    (i₃ : G.Indep e₃ r) (s₀ : P.sgn e₀ r = 1) (s₁ : P.sgn e₁ r = 1) (s₂ : P.sgn e₂ r = 1)
    (s₃ : P.sgn e₃ r = 1)
    (last : ∀ e g : E, OnPath e₀ e₁ e₂ e₃ e → OnPath e₀ e₁ e₂ e₃ g → G.Indep e g →
      P.lt e g r = true)
    (h13 : G.Indep e₁ e₃) : ¬ CondK2 P := by
  intro hK
  have p₀ : OnPath e₀ e₁ e₂ e₃ e₀ := Or.inl rfl
  have p₁ : OnPath e₀ e₁ e₂ e₃ e₁ := Or.inr (Or.inl rfl)
  have p₂ : OnPath e₀ e₁ e₂ e₃ e₂ := Or.inr (Or.inr (Or.inl rfl))
  have p₃ : OnPath e₀ e₁ e₂ e₃ e₃ := Or.inr (Or.inr (Or.inr rfl))
  have A := cross_last_law P hK (z := G.hd e₀) (w := G.hd e₁)
    (by rw [h01]; exact G.tl_ne_hd e₁) rfl h01.symm rfl h12.symm i₀ i₁ i₁ i₂ s₀ s₁ s₁ s₂
    (fun e g he hg => last e g (onPath_of_sub p₀ p₁ p₁ p₂ e he) (onPath_of_sub p₀ p₁ p₁ p₂ g hg))
  rw [if_neg (not_indep_of_head_tail h12)] at A
  have B := cross_last_law P hK (z := G.hd e₁) (w := G.hd e₂)
    (by rw [h12]; exact G.tl_ne_hd e₂) rfl h12.symm rfl h23.symm i₁ i₂ i₂ i₃ s₁ s₂ s₂ s₃
    (fun e g he hg => last e g (onPath_of_sub p₁ p₂ p₂ p₃ e he) (onPath_of_sub p₁ p₂ p₂ p₃ g hg))
  rw [if_neg (not_indep_of_head_tail h23)] at B
  have C := cross_last_law P hK (z := G.hd e₀) (w := G.hd e₂)
    (by rw [h01, h23]; exact h13.2.1) rfl h01.symm rfl h23.symm i₀ i₁ i₂ i₃ s₀ s₁ s₂ s₃
    (fun e g he hg => last e g (onPath_of_sub p₀ p₁ p₂ p₃ e he) (onPath_of_sub p₀ p₁ p₂ p₃ g hg))
  rw [if_pos h13] at C
  -- here the chain is read backwards: `[e₁ <ᵣ e₀] = [e₂ <ᵣ e₁] = [e₃ <ᵣ e₂]`
  have hch := lt_chain P (indep_comm.mp i₃) (indep_comm.mp i₂) (indep_comm.mp i₁)
    (indep_comm.mp i₀) (ne_of_head_tail rfl h23.symm).symm (ne_of_head_tail rfl h12.symm).symm
    (ne_of_head_tail rfl h01.symm).symm (bool_eq_of_ite_sub B).symm (bool_eq_of_ite_sub A).symm
  rw [← hch, ite_sub_self] at C
  rcases P.sgn_unit e₁ e₃ h13 with h | h <;> rw [h] at C <;> norm_num at C

/-- **Path-last law.** If `r` is crossed last on a directed path `e₀ → e₁ → e₂ → e₃` with
independent `e₁, e₃`, all four independent of `r` and with one sign `s = ±1` against `r`, then
(K2) fails, whatever the order along `r`. -/
theorem not_condK2_of_path_last (s : ℤ) (hs : s = 1 ∨ s = -1) (h01 : G.hd e₀ = G.tl e₁)
    (h12 : G.hd e₁ = G.tl e₂) (h23 : G.hd e₂ = G.tl e₃) (i₀ : G.Indep e₀ r) (i₁ : G.Indep e₁ r)
    (i₂ : G.Indep e₂ r) (i₃ : G.Indep e₃ r) (s₀ : P.sgn e₀ r = s) (s₁ : P.sgn e₁ r = s)
    (s₂ : P.sgn e₂ r = s) (s₃ : P.sgn e₃ r = s)
    (last : ∀ e g : E, OnPath e₀ e₁ e₂ e₃ e → OnPath e₀ e₁ e₂ e₃ g → G.Indep e g →
      P.lt e g r = true)
    (h13 : G.Indep e₁ e₃) : ¬ CondK2 P := by
  rcases hs with rfl | rfl
  · exact not_condK2_of_path_last_pos P h01 h12 h23 i₀ i₁ i₂ i₃ s₀ s₁ s₂ s₃ last h13
  · exact not_condK2_of_path_last_neg P h01 h12 h23 i₀ i₁ i₂ i₃ s₀ s₁ s₂ s₃ last h13

end Law

end ConwayThrackle.Gen

namespace ConwayThrackle.Glue

open ConwayThrackle.RankParity (nxt nxt_val)

theorem nxt_mk {k i : ℕ} (h : i + 1 < k) : nxt (⟨i, by omega⟩ : Fin k) = ⟨i + 1, h⟩ := by
  apply Fin.ext
  rw [nxt_val, if_neg (by simp only; omega)]

/-- Every pattern in which `B_1, …, B_4` have one sign `s = ±1` against `A_i` and, on each of them, the
 crossings with the others of the four come before the crossing with `A_i`, violates (K2), whatever
 the order of the edges of `B` along `A_i`. -/
theorem eight_not_condK2_of_path_last {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} (hn6 : 6 ≤ n)
    (P : Gen.Pattern (eight hm hn)) (i : Fin m) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (sgnB : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ 4 → P.sgn (.inr k) (.inl i) = s)
    (last : ∀ k l : Fin n, 1 ≤ k.val → k.val ≤ 4 → 1 ≤ l.val → l.val ≤ 4 →
      (eight hm hn).Indep (.inr k) (.inr l) → P.lt (.inr k) (.inr l) (.inl i) = true) :
    ¬ Gen.CondK2 P := by
  have hm0 : 0 < m := by omega
  have ht : ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (eight hm hn).tl (.inr ⟨k, hk⟩) = .inr ⟨k, hk⟩ := by
    intro k hk h1
    change vB hm0 ⟨k, hk⟩ = _
    exact vB_of_ne hm0 (by simp only; omega)
  have hh : ∀ (k : ℕ) (hk : k + 1 < n),
      (eight hm hn).hd (.inr ⟨k, by omega⟩) = .inr ⟨k + 1, hk⟩ := by
    intro k hk
    change vB hm0 (nxt ⟨k, by omega⟩) = _
    rw [nxt_mk hk]
    exact vB_of_ne hm0 (by simp only; omega)
  have hind : ∀ (k : ℕ) (hk : k < n), 1 ≤ k → k ≤ 4 →
      (eight hm hn).Indep (.inr ⟨k, hk⟩) (.inl i) := by
    intro k hk h1 h4
    rw [indep_rl]
    rintro ⟨-, h | h⟩
    · simp only at h; omega
    · rw [nxt_mk (by omega)] at h; simp only at h; omega
  have h13 : (eight hm hn).Indep (.inr ⟨2, by omega⟩) (.inr ⟨4, by omega⟩) := by
    rw [indep_rr]
    simp only [RankParity.Indep, RankParity.tl, RankParity.hd, nxt_mk (show 2 + 1 < n by omega),
      nxt_mk (show 4 + 1 < n by omega), ne_eq, Fin.mk.injEq]
    omega
  refine Gen.not_condK2_of_path_last P s hs
    (e₀ := .inr ⟨1, by omega⟩) (e₁ := .inr ⟨2, by omega⟩) (e₂ := .inr ⟨3, by omega⟩)
    (e₃ := .inr ⟨4, by omega⟩)
    (by rw [hh 1 (by omega), ht 2 (by omega) (by omega)])
    (by rw [hh 2 (by omega), ht 3 (by omega) (by omega)])
    (by rw [hh 3 (by omega), ht 4 (by omega) (by omega)])
    (hind 1 _ (by omega) (by omega)) (hind 2 _ (by omega) (by omega))
    (hind 3 _ (by omega) (by omega)) (hind 4 _ (by omega) (by omega))
    (sgnB _ (by simp) (by simp)) (sgnB _ (by simp) (by simp)) (sgnB _ (by simp) (by simp))
    (sgnB _ (by simp) (by simp)) ?_ h13
  intro e g he hg hi'
  rcases he with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl <;>
    exact last _ _ (by simp) (by simp) (by simp) (by simp) hi'

end ConwayThrackle.Glue

namespace ConwayThrackle.RankParity

/-- A linear order that compares the consecutive members of a chain `a, b, c, d` in one direction
compares `a, c` as it compares `b, d`. -/
theorem rel_chain {α : Type} (L : α → α → Bool) (irr : ∀ a, L a a = false)
    (trans : ∀ a b c, L a b = true → L b c = true → L a c = true)
    (tot : ∀ a b, a ≠ b → L a b = true ∨ L b a = true) {a b c d : α} (hab : a ≠ b) (hbc : b ≠ c)
    (hcd : c ≠ d) (h1 : L a b = L b c) (h2 : L b c = L c d) : L a c = L b d := by
  have asymm : ∀ x y, L x y = true → L y x = false := by
    intro x y h
    cases h' : L y x
    · rfl
    · have := trans x y x h h'
      rw [irr] at this
      exact absurd this Bool.false_ne_true
  have flip : ∀ x y, x ≠ y → L x y = false → L y x = true := by
    intro x y hxy h
    rcases tot x y hxy with h' | h'
    · rw [h] at h'; exact absurd h' Bool.false_ne_true
    · exact h'
  cases hx : L a b with
  | true =>
    have hbc' : L b c = true := h1 ▸ hx
    have hcd' : L c d = true := h2 ▸ hbc'
    rw [trans a b c hx hbc', trans b c d hbc' hcd']
  | false =>
    have hbc' : L b c = false := h1 ▸ hx
    have hcd' : L c d = false := h2 ▸ hbc'
    have hba := flip a b hab hx
    have hcb := flip b c hbc hbc'
    have hdc := flip c d hcd hcd'
    rw [asymm c a (trans c b a hcb hba), asymm d b (trans d c b hdc hcb)]

/-- The order `L` on the edges of `Cₙ` is *sign-compatible* with the cycle pattern `PB`: `L` is a
 strict linear order and, for all vertices `z ≠ w` off the hub `0` (the edge `z` leaves `z`, the
 edge `prv z` enters it), `[L (prv z) (prv w)] - [L z w] = [z ∥ w] sgn_PB(z, w)`. -/
def Compatible {n : ℕ} (hn : 0 < n) (L : Fin n → Fin n → Bool) (PB : Pattern n) : Prop :=
  (∀ a, L a a = false) ∧ (∀ a b c, L a b = true → L b c = true → L a c = true) ∧
    (∀ a b, a ≠ b → L a b = true ∨ L b a = true) ∧
    ∀ z w : Fin n, z ≠ w → z ≠ ⟨0, hn⟩ → w ≠ ⟨0, hn⟩ →
      ((if L (prv z) (prv w) = true then 1 else 0 : ℤ) - (if L z w = true then 1 else 0)) =
        if Indep z w then PB.sgn z w else 0

theorem prv_mk {n i : ℕ} (h : i + 1 < n) : prv (⟨i + 1, h⟩ : Fin n) = ⟨i, by omega⟩ := by
  apply Fin.ext
  rw [prv_val, if_neg (by simp only; omega)]
  simp

theorem nxt_mk' {n i : ℕ} (h : i + 1 < n) : nxt (⟨i, by omega⟩ : Fin n) = ⟨i + 1, h⟩ := by
  apply Fin.ext
  rw [nxt_val, if_neg (by simp only; omega)]

/-- **No sign-compatible order exists**: for every `n ≥ 4`, every cycle pattern `PB` on `Cₙ` and every
 `L`, `L` is not sign-compatible with `PB`. The adjacent vertex pairs `(1, 2)`, `(2, 3)` force `L`
 to compare consecutive edges in one direction, and then the pair `(1, 3)` reads `0 = sgn(1, 3) =
 ±1`. -/
theorem not_compatible {n : ℕ} (hn : 4 ≤ n) (PB : Pattern n) (L : Fin n → Fin n → Bool) :
    ¬ Compatible (by omega) L PB := by
  rintro ⟨irr, trans, tot, h⟩
  have v0 : prv (⟨1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := prv_mk (by omega)
  have v1 : prv (⟨2, by omega⟩ : Fin n) = ⟨1, by omega⟩ := prv_mk (by omega)
  have v2 : prv (⟨3, by omega⟩ : Fin n) = ⟨2, by omega⟩ := prv_mk (by omega)
  have n12 : ¬ Indep (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ := by
    rintro ⟨-, -, -, h', -⟩
    apply h'
    rw [hd, nxt_mk' (by omega)]
    rfl
  have n23 : ¬ Indep (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ := by
    rintro ⟨-, -, -, h', -⟩
    apply h'
    rw [hd, nxt_mk' (by omega)]
    rfl
  have i13 : Indep (⟨1, by omega⟩ : Fin n) ⟨3, by omega⟩ := by
    have h4 := nxt_val (⟨3, by omega⟩ : Fin n)
    simp only [Indep, tl, hd, nxt_mk' (show 1 + 1 < n by omega), ne_eq, Fin.ext_iff] at h4 ⊢
    split_ifs at h4 <;> omega
  have A := h ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff])
  have B := h ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff])
  have C := h ⟨1, by omega⟩ ⟨3, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff])
  rw [v0, v1, if_neg n12] at A
  rw [v1, v2, if_neg n23] at B
  rw [v0, v2, if_pos i13] at C
  have hch := rel_chain L irr trans tot (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    (c := ⟨2, by omega⟩) (d := ⟨3, by omega⟩) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (Gen.bool_eq_of_ite_sub A.symm) (Gen.bool_eq_of_ite_sub B.symm)
  rw [hch, sub_self] at C
  rcases PB.sgn_unit _ _ i13 with hs | hs <;> rw [hs] at C <;> norm_num at C

theorem not_exists_compatible {n : ℕ} (hn : 4 ≤ n) (PB : Pattern n) (_ : CondK PB) :
    ¬ ∃ L : Fin n → Fin n → Bool, Compatible (by omega) L PB :=
  fun ⟨L, hL⟩ => not_compatible hn PB L hL

end ConwayThrackle.RankParity
