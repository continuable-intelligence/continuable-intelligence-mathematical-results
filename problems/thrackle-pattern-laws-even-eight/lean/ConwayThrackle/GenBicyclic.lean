import ConwayThrackle.GenCycles

set_option autoImplicit false

/-!
# Dumbbell, figure-eight or theta in a graph with `|E| > |V|`

Filković (arXiv:2612.01414v1), Lemma 3.1, structural step: a graph with more edges than vertices
contains two vertex-disjoint cycles, two cycles with exactly one common vertex, or a theta graph
(`bicyclic_of_card`). Combined with the parity laws of (K)-patterns (`parity_laws`), a (K)-pattern
on such a graph leaves only the parity-admissible configurations of Filković, Section 5
(`parity_admissible`).

Proof of the structural step: by `exists_two_cycles` there are cycles `C`, `D` and an edge of `C`
that `D` does not use. If `C` and `D` share no vertex, or exactly one, we are done. Otherwise
`exists_ear` finds a stretch of `C` that starts with an edge not in `D`, leaves `D` at a vertex `x`,
has no vertex of `D` inside, and returns to `D` at a vertex `y ≠ x`; together with the two arcs of
`D` between `x` and `y` it is a theta graph (`theta_of_ear`). If the stretch is a single edge, it is
a chord of `D` (the graph is simple), so both arcs have at least two edges.

Cycles are read with indices modulo their length (`GCycle.cv`, `GCycle.ca`), and the arcs are the
paths `GCycle.fwd`, `GCycle.bwd`.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt nxt_val prv)

variable {V E : Type} {G : DGraph V E} {p q : ℕ}

/-- Cancellation of a common summand modulo `p` for summands below `p`. -/
theorem mod_cancel {a x y : ℕ} (hx : x < p) (hy : y < p) (h : (a + x) % p = (a + y) % p) :
    x = y := by
  have h' : x % p = y % p := Nat.ModEq.add_left_cancel' a h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'

/-- An end of an edge joining `x'` and `y'` is `x'` or `y'`. -/
theorem Joins.eq_or {e : E} {x y x' y' : V} (h : Joins G e x y) (h' : Joins G e x' y') :
    y = x' ∨ y = y' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inr (h2.symm.trans h4)
  · exact Or.inl (h2.symm.trans h4)
  · exact Or.inl (h1.symm.trans h3)
  · exact Or.inr (h1.symm.trans h3)

namespace GCycle

/-- The vertex of a cycle at an index read modulo `p`. -/
def cv (C : GCycle G p) (hp : 0 < p) (t : ℕ) : V := C.v ⟨t % p, Nat.mod_lt _ hp⟩

/-- The edge of a cycle at an index read modulo `p`. -/
def ca (C : GCycle G p) (hp : 0 < p) (t : ℕ) : E := C.a ⟨t % p, Nat.mod_lt _ hp⟩

variable (C : GCycle G p) (hp : 0 < p)

theorem cv_fin (k : Fin p) : C.cv hp k.val = C.v k :=
  congrArg C.v (Fin.ext (Nat.mod_eq_of_lt k.isLt))

theorem cv_eq_iff (s t : ℕ) : C.cv hp s = C.cv hp t ↔ s % p = t % p :=
  ⟨fun h => congrArg Fin.val (C.v_inj h), fun h => congrArg C.v (Fin.ext h)⟩

theorem ca_joins (t : ℕ) : Joins G (C.ca hp t) (C.cv hp t) (C.cv hp (t + 1)) := by
  have h := C.a_ends ⟨t % p, Nat.mod_lt _ hp⟩
  have hn : nxt (⟨t % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨(t + 1) % p, Nat.mod_lt _ hp⟩ :=
    Fin.ext (Nat.mod_add_mod t p 1)
  rw [hn] at h
  exact h

/-- The path along the cycle from index `i`, forwards, of length `l < p`. -/
def fwd (i l : ℕ) (hl : l < p) : GPath G l where
  v t := C.cv hp (i + t)
  a t := C.ca hp (i + t)
  v_inj s t hs ht h := mod_cancel (by omega) (by omega) ((C.cv_eq_iff hp _ _).mp h)
  a_ends k _ := by
    have h := C.ca_joins hp (i + k)
    rw [Nat.add_assoc] at h
    exact h

/-- The path along the cycle from index `i`, backwards, of length `l < p`. -/
def bwd (i l : ℕ) (hl : l < p) : GPath G l where
  v t := C.cv hp (i + (p - t))
  a t := C.ca hp (i + (p - t - 1))
  v_inj s t hs ht h := by
    have h' := (C.cv_eq_iff hp _ _).mp h
    rw [show i + (p - s) = (i + 1) + (p - s - 1) by omega,
      show i + (p - t) = (i + 1) + (p - t - 1) by omega] at h'
    have := mod_cancel (by omega) (by omega) h'
    omega
  a_ends k hk := by
    have h := C.ca_joins hp (i + (p - k - 1))
    rw [show i + (p - k - 1) + 1 = i + (p - k) by omega] at h
    change Joins G _ (C.cv hp (i + (p - k))) (C.cv hp (i + (p - (k + 1))))
    rw [show p - (k + 1) = p - k - 1 by omega]
    exact h.symm

end GCycle

/-- **A theta from an ear.** Let `C` be a cycle (length `p ≥ 3`) and `D` a cycle whose stretch
`D_j, …, D_{j+l}` (`1 ≤ l < q`) leaves `C` at `D_j = C_i` and comes back at `D_{j+l} = C_{i+s}`
(`1 ≤ s < p`), with no vertex of `C` inside and with a first edge that is not an edge of `C`.
Then the two arcs of `C` between `C_i` and `C_{i+s}` and the stretch of `D` form a theta graph,
and at most one of its three paths is a single edge. -/
theorem theta_of_ear (C : GCycle G p) (hp : 3 ≤ p) (D : GCycle G q) (hq : 0 < q) {i s j l : ℕ}
    (hs1 : 1 ≤ s) (hsp : s < p) (hl1 : 1 ≤ l) (hlq : l < q)
    (hx : D.cv hq j = C.cv (by omega) i) (hy : D.cv hq (j + l) = C.cv (by omega) (i + s))
    (hin : ∀ t, 0 < t → t < l → ∀ k, C.v k ≠ D.cv hq (j + t))
    (hedge : ∀ k, D.ca hq j ≠ C.a k) :
    ∃ (a b c : ℕ) (_ : GTheta G a b c), 2 ≤ a ∧ 2 ≤ b ∨ 2 ≤ a ∧ 2 ≤ c ∨ 2 ≤ b ∧ 2 ≤ c := by
  have hp0 : 0 < p := by omega
  have hmem : ∀ t, ∃ k, C.v k = C.cv hp0 t := fun t => ⟨_, rfl⟩
  have hD0 : D.cv hq (j + 0) = C.cv hp0 i := hx
  have hC0 : C.cv hp0 (i + (p - 0)) = C.cv hp0 i := by
    rw [C.cv_eq_iff, Nat.sub_zero, Nat.add_mod_right]
  have hCs : C.cv hp0 (i + (p - (p - s))) = C.cv hp0 (i + s) := by
    rw [show p - (p - s) = s by omega]
  let A := C.fwd hp0 i s hsp
  let B := C.bwd hp0 i (p - s) (by omega)
  let K := D.fwd hq j l hlq
  have AB : Opposite A B := by
    refine ⟨hC0.symm, hCs.symm, fun t t' ht ht' h => ?_⟩
    have h' := (C.cv_eq_iff hp0 _ _).mp h
    by_cases h0 : t' = 0
    · subst h0
      rw [show i + (p - 0) = i + p by omega, Nat.add_mod_right,
        show i % p = (i + 0) % p by rw [Nat.add_zero]] at h'
      have := mod_cancel (by omega) (by omega) h'
      omega
    · have := mod_cancel (by omega) (by omega) h'
      omega
  have AK : Opposite A K := by
    refine ⟨hD0.symm, hy.symm, fun t t' ht ht' h => ?_⟩
    by_cases h0 : t' = 0
    · subst h0
      have h' := (C.cv_eq_iff hp0 _ _).mp (h.trans hD0)
      rw [show i % p = (i + 0) % p by rw [Nat.add_zero]] at h'
      have := mod_cancel (by omega) (by omega) h'
      omega
    · by_cases hl : t' = l
      · subst hl
        have h' := (C.cv_eq_iff hp0 _ _).mp (h.trans hy)
        have := mod_cancel (by omega) (by omega) h'
        omega
      · obtain ⟨k, hk⟩ := hmem (i + t)
        exact absurd (hk.trans h) (hin t' (by omega) (by omega) k)
  have BK : Opposite B K := by
    refine ⟨hC0.trans hD0.symm, hCs.trans hy.symm, fun t t' ht ht' h => ?_⟩
    by_cases h0 : t' = 0
    · subst h0
      have h' := (C.cv_eq_iff hp0 _ _).mp ((h.trans hD0).trans hC0.symm)
      rw [show i + (p - t) = (i + 1) + (p - t - 1) by omega,
        show i + (p - 0) = (i + 1) + (p - 1) by omega] at h'
      have := mod_cancel (by omega) (by omega) h'
      omega
    · by_cases hl : t' = l
      · subst hl
        have h' := (C.cv_eq_iff hp0 _ _).mp (h.trans hy)
        rw [show i + (p - t) = (i + 1) + (p - t - 1) by omega,
          show i + s = (i + 1) + (s - 1) by omega] at h'
        have := mod_cancel (by omega) (by omega) h'
        omega
      · obtain ⟨k, hk⟩ := hmem (i + (p - t))
        exact absurd (hk.trans h) (hin t' (by omega) (by omega) k)
  refine ⟨s, p - s, l, ⟨A, B, K, hs1, by omega, hl1, AB, AK, BK⟩, ?_⟩
  by_cases hl2 : 2 ≤ l
  · by_cases hs2 : 2 ≤ s
    · exact Or.inr (Or.inl ⟨hs2, hl2⟩)
    · exact Or.inr (Or.inr ⟨by omega, hl2⟩)
  · have hl : l = 1 := by omega
    subst hl
    have hj := D.ca_joins hq j
    rw [hx, hy] at hj
    refine Or.inl ⟨?_, ?_⟩
    · by_contra hs
      have hs' : s = 1 := by omega
      subst hs'
      exact hedge _ (hj.unique (C.ca_joins hp0 i))
    · by_contra hs
      have hc := C.ca_joins hp0 (i + (p - 1))
      rw [show i + (p - 1) + 1 = i + p by omega, show i + (p - 1) = i + s by omega] at hc
      have hc' : C.cv hp0 (i + p) = C.cv hp0 i := by rw [C.cv_eq_iff, Nat.add_mod_right]
      rw [hc'] at hc
      exact hedge _ (hj.unique hc.symm)

end ConwayThrackle.Gen

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt nxt_val prv ind)

variable {V E : Type} {G : DGraph V E} {p q : ℕ}

/-- **An ear exists.** If a cycle `D` has an edge `D.a m` that is not an edge of the cycle `C`, and
two different vertices of `D` lie on `C`, then some stretch `D_j, …, D_{j+l}` (`1 ≤ l < q`) starts
and ends on `C`, has no vertex of `C` inside, and its first edge is not an edge of `C`. (The stretch
is located by two least-index choices, `Nat.find`, in the proof; no search is run.) -/
theorem exists_ear (C : GCycle G p) (D : GCycle G q) (hq : 0 < q) (m : Fin q)
    (hm : ∀ k, D.a m ≠ C.a k) (m₁ m₂ : Fin q) (h12 : m₁ ≠ m₂) (h1 : ∃ k, C.v k = D.v m₁)
    (h2 : ∃ k, C.v k = D.v m₂) :
    ∃ j l, 1 ≤ l ∧ l < q ∧ (∃ k, C.v k = D.cv hq j) ∧ (∃ k, C.v k = D.cv hq (j + l)) ∧
      (∀ t, 0 < t → t < l → ∀ k, C.v k ≠ D.cv hq (j + t)) ∧ ∀ k, D.ca hq j ≠ C.a k := by
  classical
  have hm₁ := m₁.isLt
  have hmq := m.isLt
  -- the last vertex of `C` before the edge `D.a m`
  have hex : ∃ t, ∃ k, C.v k = D.cv hq (m.val + q - t) := by
    obtain ⟨k, hk⟩ := h1
    refine ⟨m.val + q - m₁.val, k, ?_⟩
    rw [hk, ← D.cv_fin hq m₁, show m.val + q - (m.val + q - m₁.val) = m₁.val by omega]
  have ht₀le : Nat.find hex ≤ m.val + q - m₁.val := by
    obtain ⟨k, hk⟩ := h1
    refine Nat.find_min' hex ⟨k, ?_⟩
    rw [hk, ← D.cv_fin hq m₁, show m.val + q - (m.val + q - m₁.val) = m₁.val by omega]
  set t₀ := Nat.find hex with ht₀def
  set j := m.val + q - t₀ with hj
  have hjC := Nat.find_spec hex
  have hedge : ∀ k, D.ca hq j ≠ C.a k := by
    by_cases h0 : t₀ = 0
    · have e : D.ca hq j = D.a m := by
        unfold GCycle.ca
        congr 1
        apply Fin.ext
        simp only [hj, h0, Nat.sub_zero, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hmq
      rw [e]
      exact hm
    · intro k hk
      have hnot := Nat.find_min hex (show t₀ - 1 < t₀ by omega)
      have hj1 : D.cv hq (j + 1) = D.cv hq (m.val + q - (t₀ - 1)) := by
        rw [show j + 1 = m.val + q - (t₀ - 1) by omega]
      have hjo := D.ca_joins hq j
      rw [hk] at hjo
      have hCa : Joins G (C.a k) (C.v k) (C.v (nxt k)) := C.a_ends k
      rcases Joins.eq_or hjo hCa with h | h
      · exact hnot ⟨k, h.symm.trans hj1⟩
      · exact hnot ⟨nxt k, h.symm.trans hj1⟩
  -- a second vertex of `D` on `C`, at forward distance `l'` from `D_j`
  have hfar : ∃ m' : Fin q, (∃ k, C.v k = D.v m') ∧ m'.val ≠ j % q := by
    by_cases e : m₁.val = j % q
    · exact ⟨m₂, h2, fun e' => h12 (Fin.ext (e.trans e'.symm))⟩
    · exact ⟨m₁, h1, e⟩
  obtain ⟨m', hm'C, hm'j⟩ := hfar
  have hjq := Nat.mod_lt j hq
  have hm'q := m'.isLt
  have hex2 : ∃ l, 1 ≤ l ∧ ∃ k, C.v k = D.cv hq (j + l) := by
    obtain ⟨k, hk⟩ := hm'C
    refine ⟨if j % q < m'.val then m'.val - j % q else m'.val + q - j % q, by split_ifs <;> omega,
      k, ?_⟩
    rw [hk, ← D.cv_fin hq m', D.cv_eq_iff, Nat.mod_eq_of_lt hm'q, ← Nat.mod_add_mod]
    split_ifs with hlt
    · rw [show j % q + (m'.val - j % q) = m'.val by omega, Nat.mod_eq_of_lt hm'q]
    · rw [show j % q + (m'.val + q - j % q) = m'.val + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hm'q]
  have hlle : Nat.find hex2 ≤ if j % q < m'.val then m'.val - j % q else m'.val + q - j % q := by
    obtain ⟨k, hk⟩ := hm'C
    refine Nat.find_min' hex2 ⟨by split_ifs <;> omega, k, ?_⟩
    rw [hk, ← D.cv_fin hq m', D.cv_eq_iff, Nat.mod_eq_of_lt hm'q, ← Nat.mod_add_mod]
    split_ifs with hlt
    · rw [show j % q + (m'.val - j % q) = m'.val by omega, Nat.mod_eq_of_lt hm'q]
    · rw [show j % q + (m'.val + q - j % q) = m'.val + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hm'q]
  obtain ⟨hl1, hlC⟩ := Nat.find_spec hex2
  refine ⟨j, Nat.find hex2, hl1, ?_, hjC, hlC, fun t ht0 htl k hk => ?_, hedge⟩
  · split_ifs at hlle <;> omega
  · exact Nat.find_min hex2 htl ⟨ht0, k, hk⟩

/-- **A graph with more edges than vertices contains a dumbbell, a figure-eight or a theta**: two
 vertex-disjoint cycles, or two cycles with exactly one common vertex, or a theta graph at most one
 of whose three paths is a single edge. -/
theorem bicyclic_of_card [Finite V] [Finite E] (h : Nat.card V < Nat.card E) :
    (∃ (p q : ℕ) (C : GCycle G p) (D : GCycle G q), 3 ≤ p ∧ 3 ≤ q ∧ ∀ k m, C.v k ≠ D.v m) ∨
    (∃ (p q : ℕ) (C : GCycle G p) (D : GCycle G q) (i₀ : Fin p) (j₀ : Fin q), 3 ≤ p ∧ 3 ≤ q ∧
      C.v i₀ = D.v j₀ ∧ ∀ k m, C.v k = D.v m → k = i₀ ∧ m = j₀) ∨
    (∃ (a b c : ℕ) (_ : GTheta G a b c), 2 ≤ a ∧ 2 ≤ b ∨ 2 ≤ a ∧ 2 ≤ c ∨ 2 ≤ b ∧ 2 ≤ c) := by
  classical
  obtain ⟨p, q, C, D, hp, hq, k₀, hk₀⟩ := exists_two_cycles (G := G) h
  by_cases h0 : ∀ k m, C.v k ≠ D.v m
  · exact Or.inl ⟨p, q, C, D, hp, hq, h0⟩
  simp only [ne_eq, not_forall, not_not] at h0
  obtain ⟨i₀, j₀, hij⟩ := h0
  by_cases h1 : ∀ k m, C.v k = D.v m → k = i₀ ∧ m = j₀
  · exact Or.inr (Or.inl ⟨p, q, C, D, i₀, j₀, hp, hq, hij, h1⟩)
  simp only [not_forall] at h1
  obtain ⟨k₁, m₁, hkm, hne⟩ := h1
  have hk₁ : k₁ ≠ i₀ := by
    rintro rfl
    exact hne ⟨rfl, D.v_inj (hkm.symm.trans hij)⟩
  -- the ear: a stretch of `C` between two vertices of `D`, starting with the edge `C.a k₀`
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  obtain ⟨j, l, hl1, hlp, ⟨x, hx⟩, ⟨y, hy⟩, hin, hedge⟩ := exists_ear D C hp0 k₀
    (fun k e => hk₀ k e.symm) k₁ i₀ hk₁ ⟨m₁, hkm.symm⟩ ⟨j₀, hij.symm⟩
  have hxy : x ≠ y := by
    rintro rfl
    have e := (C.cv_eq_iff hp0 _ _).mp (hx.symm.trans hy)
    have := mod_cancel (a := j) (x := 0) (y := l) (by omega) hlp
      (by rw [Nat.add_zero]; exact e)
    omega
  have hxq := x.isLt
  have hyq := y.isLt
  have hxy' : x.val ≠ y.val := fun e => hxy (Fin.ext e)
  refine Or.inr (Or.inr (theta_of_ear D hq C hp0 (i := x.val)
    (s := if x.val < y.val then y.val - x.val else y.val + q - x.val)
    (by split_ifs <;> omega) (by split_ifs <;> omega) hl1 hlp
    (by rw [D.cv_fin, hx]) ?_ hin hedge))
  rw [← hy, ← D.cv_fin hq0 y, D.cv_eq_iff]
  split_ifs with hlt
  · rw [show x.val + (y.val - x.val) = y.val by omega]
  · rw [show x.val + (y.val + q - x.val) = y.val + q by omega, Nat.add_mod_right]

variable [DecidableEq V] [DecidableEq E]

/-- **The parity-admissible configurations of a (K)-pattern on a graph with `|E| > |V|`**: such a graph
 contains two vertex-disjoint cycles of lengths `p, q` with `pq` even, or two cycles with exactly
 one common vertex `h` obeying the figure-eight law `(pq - 4) + [ρ = ρ₁] ≡ 0`, or a theta graph (at
 most one of its paths a single edge) obeying the theta law `ab + bc + ca + [ρ = ρ₀] ≡ 0`; and it
 has no 4-cycle. These are the cases that remain in Filković, Section 5. -/
theorem parity_admissible [Finite V] [Finite E] (P : Pattern G) (hK : CondK P)
    (h : Nat.card V < Nat.card E) :
    ((∃ (p q : ℕ) (C : GCycle G p) (D : GCycle G q), 3 ≤ p ∧ 3 ≤ q ∧ (∀ k m, C.v k ≠ D.v m) ∧
        ((p * q : ℕ) : ZMod 2) = 0) ∨
      (∃ (p q : ℕ) (C : GCycle G p) (D : GCycle G q) (i₀ : Fin p) (j₀ : Fin q), 3 ≤ p ∧ 3 ≤ q ∧
        C.v i₀ = D.v j₀ ∧ (∀ k m, C.v k = D.v m → k = i₀ ∧ m = j₀) ∧
        ((p * q - 4 : ℕ) : ZMod 2) + ind (P.rot (C.v i₀) (C.a (prv i₀)) (D.a (prv j₀)) (C.a i₀) ≠
          P.rot (C.v i₀) (C.a (prv i₀)) (D.a j₀) (C.a i₀)) = 0) ∨
      (∃ (a b c : ℕ) (T : GTheta G a b c), (2 ≤ a ∧ 2 ≤ b ∨ 2 ≤ a ∧ 2 ≤ c ∨ 2 ≤ b ∧ 2 ≤ c) ∧
        ((a * b + b * c + c * a : ℕ) : ZMod 2) +
          ind (P.rot (T.A.v 0) (T.A.a 0) (T.B.a 0) (T.C.a 0) =
            P.rot (T.A.v a) (T.A.a (a - 1)) (T.B.a (b - 1)) (T.C.a (c - 1))) = 0)) ∧
    (GCycle G 4 → False) := by
  obtain ⟨hdb, hfe, hth, h4⟩ := parity_laws P hK
  refine ⟨?_, h4⟩
  rcases bicyclic_of_card (G := G) h with ⟨p, q, C, D, hp, hq, hCD⟩ |
    ⟨p, q, C, D, i₀, j₀, hp, hq, hhub, hCD⟩ | ⟨a, b, c, T, hT⟩
  · exact Or.inl ⟨p, q, C, D, hp, hq, hCD, hdb p q C D hp hq hCD⟩
  · exact Or.inr (Or.inl ⟨p, q, C, D, i₀, j₀, hp, hq, hhub, hCD,
      hfe p q C D i₀ j₀ hp hq hhub hCD⟩)
  · exact Or.inr (Or.inr ⟨a, b, c, T, hT, hth a b c T⟩)

end ConwayThrackle.Gen
