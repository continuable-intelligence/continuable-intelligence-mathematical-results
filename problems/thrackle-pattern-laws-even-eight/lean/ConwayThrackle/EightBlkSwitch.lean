import ConwayThrackle.EightXFCons

set_option autoImplicit false

/-!
# The block property on the figure-eight read as "no switch" at consecutive edges

* `jblk_noSwitchA` (no switch along the edges of B), `jblk_noSwitchB` (no switch along the edges of
  A, `A` and `B` exchanged).
* `jblk_block_iff` (the switch law along B): `Block P xfc_S xfc_T ↔ jblk_noSwitchA P`.
* `jblk_block_iff'` (the switch law along A): `Block P xfc_T xfc_S ↔ jblk_noSwitchB P`.
* `jblk_blk_iff` (the switch law): `xfc_BLK` holds iff every (K)-pattern on an F-eight with `ρ₀` has
  no switch on either side.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.Glue (eight indep_rl indep_lr CrossI AtHub nxt_zero_iff)

section Eight

variable {m n : ℕ}

/-- **No switch along the edges of B.** Along an edge `B_t`, two consecutive `A`-edges in `I(B_t)` lie
 on the same side of every `B`-edge `B_s` in `I(B_t)`. -/
def jblk_noSwitchA (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) : Prop :=
  ∀ (t s : Fin n) (x : ℕ) (hx : x + 1 < m),
    (eight hm hn).Indep (.inr t) (.inl ⟨x, by omega⟩) →
    (eight hm hn).Indep (.inr t) (.inl ⟨x + 1, hx⟩) →
    (eight hm hn).Indep (.inr t) (.inr s) →
    P.lt (.inr t) (.inl ⟨x, by omega⟩) (.inr s) = P.lt (.inr t) (.inl ⟨x + 1, hx⟩) (.inr s)

/-- **No switch along the edges of A.** Along an edge `A_i`, two consecutive `B`-edges in `I(A_i)` lie
 on the same side of every `A`-edge `A_k` in `I(A_i)`. -/
def jblk_noSwitchB (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) : Prop :=
  ∀ (i k : Fin m) (y : ℕ) (hy : y + 1 < n),
    (eight hm hn).Indep (.inl i) (.inr ⟨y, by omega⟩) →
    (eight hm hn).Indep (.inl i) (.inr ⟨y + 1, hy⟩) →
    (eight hm hn).Indep (.inl i) (.inl k) →
    P.lt (.inl i) (.inr ⟨y, by omega⟩) (.inl k) = P.lt (.inl i) (.inr ⟨y + 1, hy⟩) (.inl k)

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The `A`-edges in `I(B_t)` form an interval of indices. -/
theorem jblk_indep_mid_A (t : Fin n) (i j : Fin m) (x : ℕ) (hx : x < m)
    (hi : (eight hm hn).Indep (.inr t) (.inl i)) (hj : (eight hm hn).Indep (.inr t) (.inl j))
    (h1 : i.val ≤ x) (h2 : x ≤ j.val) : (eight hm hn).Indep (.inr t) (.inl ⟨x, hx⟩) := by
  rw [indep_rl] at hi hj ⊢
  simp only [CrossI, AtHub, nxt_zero_iff] at hi hj ⊢
  omega

/-- The `B`-edges in `I(A_i)` form an interval of indices. -/
theorem jblk_indep_mid_B (i : Fin m) (j k : Fin n) (y : ℕ) (hy : y < n)
    (hj : (eight hm hn).Indep (.inl i) (.inr j)) (hk : (eight hm hn).Indep (.inl i) (.inr k))
    (h1 : j.val ≤ y) (h2 : y ≤ k.val) : (eight hm hn).Indep (.inl i) (.inr ⟨y, hy⟩) := by
  rw [indep_lr] at hj hk ⊢
  simp only [CrossI, AtHub, nxt_zero_iff] at hj hk ⊢
  omega

/-- The chain along `A`: no switch on an interval of indices keeps the side of `B_s` along `B_t`. -/
theorem jblk_chain_A (P : Pattern (eight hm hn)) (hS : jblk_noSwitchA hm hn P) (t s : Fin n)
    (hts : (eight hm hn).Indep (.inr t) (.inr s)) :
    ∀ (d a : ℕ) (h : a + d < m),
      (∀ (x : ℕ) (hx : x < m), a ≤ x → x ≤ a + d →
        (eight hm hn).Indep (.inr t) (.inl ⟨x, hx⟩)) →
      P.lt (.inr t) (.inl ⟨a, by omega⟩) (.inr s) = P.lt (.inr t) (.inl ⟨a + d, h⟩) (.inr s) := by
  intro d
  induction d with
  | zero => intro a h _; rfl
  | succ d ih =>
    intro a h hI
    have h' : a + d < m := by omega
    have e1 := ih a h' (fun x hx h1 h2 => hI x hx h1 (by omega))
    have e2 := hS t s (a + d) (by omega) (hI (a + d) h' (by omega) (by omega))
      (hI (a + d + 1) (by omega) (by omega) (by omega)) hts
    have e3 : (⟨a + (d + 1), h⟩ : Fin m) = ⟨a + d + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e3, e1, e2]

/-- The chain along `B`. -/
theorem jblk_chain_B (P : Pattern (eight hm hn)) (hS : jblk_noSwitchB hm hn P) (i k : Fin m)
    (hik : (eight hm hn).Indep (.inl i) (.inl k)) :
    ∀ (d a : ℕ) (h : a + d < n),
      (∀ (y : ℕ) (hy : y < n), a ≤ y → y ≤ a + d →
        (eight hm hn).Indep (.inl i) (.inr ⟨y, hy⟩)) →
      P.lt (.inl i) (.inr ⟨a, by omega⟩) (.inl k) = P.lt (.inl i) (.inr ⟨a + d, h⟩) (.inl k) := by
  intro d
  induction d with
  | zero => intro a h _; rfl
  | succ d ih =>
    intro a h hI
    have h' : a + d < n := by omega
    have e1 := ih a h' (fun y hy h1 h2 => hI y hy h1 (by omega))
    have e2 := hS i k (a + d) (by omega) (hI (a + d) h' (by omega) (by omega))
      (hI (a + d + 1) (by omega) (by omega) (by omega)) hik
    have e3 : (⟨a + (d + 1), h⟩ : Fin n) = ⟨a + d + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e3, e1, e2]

/-- Two edges `f <ₑ k <ₑ g`: then `g` is not before `k`. -/
theorem jblk_not_lt_of_lt {V E : Type} {G : DGraph V E} (P : Pattern G) {e k g : E}
    (h : P.lt e k g = true) : P.lt e g k = false := by
  cases h' : P.lt e g k
  · rfl
  · have := P.lt_trans e k g k h h'
    rw [P.lt_irrefl] at this
    exact absurd this (by simp)

/-- **The switch law along B.** On the eight, `Block P S T` (the `A`-crossings form one block along
 every `B`-edge) holds iff there is no switch at two consecutive `A`-edges. -/
theorem jblk_block_iff (P : Pattern (eight hm hn)) :
    Block P xfc_S xfc_T ↔ jblk_noSwitchA hm hn P := by
  constructor
  · intro hB t s x hx h1 h2 h3
    exact block_side P hB ⟨t, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨s, rfl⟩ h1 h2 h3 (by simp) (by simp)
  · rintro hS e f g k ⟨t, rfl⟩ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨s, rfl⟩ hfk hkg
    have hti := (P.lt_dom _ _ _ hfk).1
    have hts := (P.lt_dom _ _ _ hfk).2
    have htj := (P.lt_dom _ _ _ hkg).2
    have hj : P.lt (.inr t) (.inl j) (.inr s) = false := jblk_not_lt_of_lt P hkg
    rcases le_total i.val j.val with hij | hji
    · have key := jblk_chain_A P hS t s hts (j.val - i.val) i.val (by omega)
        (fun x hx h1 h2 => jblk_indep_mid_A t i j x hx hti htj h1 (by omega))
      have e1 : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
      have e2 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin m) = j := Fin.ext (by simp; omega)
      rw [e1, e2, hfk, hj] at key
      exact absurd key (by simp)
    · have key := jblk_chain_A P hS t s hts (i.val - j.val) j.val (by omega)
        (fun x hx h1 h2 => jblk_indep_mid_A t j i x hx htj hti h1 (by omega))
      have e1 : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
      have e2 : (⟨j.val + (i.val - j.val), by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
      rw [e1, e2, hfk, hj] at key
      exact absurd key (by simp)

/-- **The switch law along A.** On the eight, `Block P T S` holds iff there is no switch at two
 consecutive `B`-edges. -/
theorem jblk_block_iff' (P : Pattern (eight hm hn)) :
    Block P xfc_T xfc_S ↔ jblk_noSwitchB hm hn P := by
  constructor
  · intro hB i k y hy h1 h2 h3
    exact block_side P hB ⟨i, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨k, rfl⟩ h1 h2 h3 (by simp) (by simp)
  · rintro hS e f g k ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨l, rfl⟩ ⟨k, rfl⟩ hfk hkg
    have hij := (P.lt_dom _ _ _ hfk).1
    have hik := (P.lt_dom _ _ _ hfk).2
    have hil := (P.lt_dom _ _ _ hkg).2
    have hl : P.lt (.inl i) (.inr l) (.inl k) = false := jblk_not_lt_of_lt P hkg
    rcases le_total j.val l.val with hjl | hlj
    · have key := jblk_chain_B P hS i k hik (l.val - j.val) j.val (by omega)
        (fun y hy h1 h2 => jblk_indep_mid_B i j l y hy hij hil h1 (by omega))
      have e1 : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
      have e2 : (⟨j.val + (l.val - j.val), by omega⟩ : Fin n) = l := Fin.ext (by simp; omega)
      rw [e1, e2, hfk, hl] at key
      exact absurd key (by simp)
    · have key := jblk_chain_B P hS i k hik (j.val - l.val) l.val (by omega)
        (fun y hy h1 h2 => jblk_indep_mid_B i l j y hy hil hij h1 (by omega))
      have e1 : (⟨l.val, by omega⟩ : Fin n) = l := Fin.ext rfl
      have e2 : (⟨l.val + (j.val - l.val), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
      rw [e1, e2, hfk, hl] at key
      exact absurd key (by simp)

end Eight

/-- **The switch law.** `xfc_BLK` holds iff every (K)-pattern on an F-eight with `ρ₀` has no switch at
 two consecutive edges of either cycle (no switch along the edges of B and no switch along the edges
 of A). -/
theorem jblk_blk_iff : xfc_BLK ↔
    ∀ (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q), xfc_F p q →
      ∀ P : Pattern (eight hp hq), CondK P → xfc_rho0 hp hq P →
        jblk_noSwitchA hp hq P ∧ jblk_noSwitchB hp hq P := by
  constructor
  · intro h p q hp hq hF P hK hρ
    obtain ⟨h1, h2⟩ := h p q hp hq hF P hK hρ
    exact ⟨(jblk_block_iff P).mp h1, (jblk_block_iff' P).mp h2⟩
  · intro h p q hp hq hF P hK hρ
    obtain ⟨h1, h2⟩ := h p q hp hq hF P hK hρ
    exact ⟨(jblk_block_iff P).mpr h1, (jblk_block_iff' P).mpr h2⟩

end ConwayThrackle.Gen
