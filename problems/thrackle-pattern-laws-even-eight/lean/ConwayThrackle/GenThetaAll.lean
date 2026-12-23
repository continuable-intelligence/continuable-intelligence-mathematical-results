import ConwayThrackle.GenFour

set_option autoImplicit false

/-!
# The theta law for every theta graph

A theta graph in `G` is given by three paths `A`, `B`, `C` (lengths `a, b, c ≥ 1`) from a vertex `u`
to a vertex `v`, pairwise without common vertices other than `u` and `v` (`GTheta`). For a pattern
satisfying (K):

`ab + bc + ca + [rot(u) on (A_u, B_u, C_u) = rot(v) on (A_v, B_v, C_v)] ≡ 0 (mod 2)` (`theta_all`;
Filković, Lemma 3.3 (c), after Lovász, Pach and Szegedy, Lemma 2.3), with `A_u`, `A_v` the first and
the last edge of `A`, and so on. The indicator is `[ρ = ρ₀]`.

Proof: two paths with the same ends and no other common vertex close to a cycle (`cyc`). If a path
has at least three edges, it is put in the role of `C` in `theta_law` (the law and the indicator are
invariant under permutations of the paths: `rot_swap`, `rot_cycle`). If two paths are single edges,
they are the same edge (the graph is simple) and both rotation values are `false`. Otherwise two
paths have two edges each and close to a 4-cycle, which no (K2)-pattern allows (`no_four_cycle`).
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (bz ind ind_pos ind_neg nxt nxt_val prv)

variable {V E : Type} {G : DGraph V E}

/-- A path of length `n` in `G`: vertices `v 0, …, v n`, pairwise different, and edges `a k`
joining `v k` and `v (k + 1)` for `k < n`, in either direction. -/
structure GPath (G : DGraph V E) (n : ℕ) where
  /-- The vertices (only `v 0, …, v n` matter) -/
  v : ℕ → V
  /-- The edges (only `a 0, …, a (n - 1)` matter) -/
  a : ℕ → E
  v_inj : ∀ i j, i ≤ n → j ≤ n → v i = v j → i = j
  a_ends : ∀ k, k < n → (G.tl (a k) = v k ∧ G.hd (a k) = v (k + 1)) ∨
    (G.tl (a k) = v (k + 1) ∧ G.hd (a k) = v k)

/-- Two paths with the same first and the same last vertex and no other common vertex. -/
structure Opposite {m n : ℕ} (P : GPath G m) (Q : GPath G n) : Prop where
  start : P.v 0 = Q.v 0
  stop : P.v m = Q.v n
  disj : ∀ i j, i ≤ m → j ≤ n → P.v i = Q.v j → (i = 0 ∧ j = 0) ∨ (i = m ∧ j = n)

theorem Opposite.symm {m n : ℕ} {P : GPath G m} {Q : GPath G n} (h : Opposite P Q) :
    Opposite Q P where
  start := h.start.symm
  stop := h.stop.symm
  disj i j hi hj e := by
    rcases h.disj j i hj hi e.symm with h' | h'
    · exact Or.inl ⟨h'.2, h'.1⟩
    · exact Or.inr ⟨h'.2, h'.1⟩

/-- The cycle `P` followed by `Q` backwards (`P` from `u` to `v`, then `Q` from `v` back to `u`):
vertex `k` is `P.v k` for `k ≤ m` and `Q.v (m + n - k)` after; edge `k` is `P.a k` for `k < m` and
`Q.a (m + n - 1 - k)` after. -/
def cyc {m n : ℕ} (P : GPath G m) (Q : GPath G n) (h : Opposite P Q) (hn : 1 ≤ n) :
    GCycle G (m + n) where
  v k := if k.val ≤ m then P.v k.val else Q.v (m + n - k.val)
  a k := if k.val < m then P.a k.val else Q.a (m + n - 1 - k.val)
  v_inj := by
    intro k j hkj
    have hk := k.isLt
    have hj := j.isLt
    apply Fin.ext
    simp only at hkj
    split_ifs at hkj with h1 h2 h2
    · exact P.v_inj _ _ h1 h2 hkj
    · rcases h.disj _ _ h1 (by omega) hkj with h' | h' <;> omega
    · rcases h.disj _ _ h2 (by omega) hkj.symm with h' | h' <;> omega
    · have := Q.v_inj _ _ (by omega) (by omega) hkj
      omega
  a_ends := by
    intro k
    have hk := k.isLt
    have hnv := nxt_val k
    by_cases h1 : k.val < m
    · rw [if_pos h1, if_pos (by omega : k.val ≤ m)]
      have e : (nxt k).val = k.val + 1 := by rw [hnv, if_neg (by omega)]
      rw [e, if_pos (by omega : k.val + 1 ≤ m)]
      exact P.a_ends _ h1
    · rw [if_neg h1]
      have hq := Q.a_ends (m + n - 1 - k.val) (by omega)
      have e1 : m + n - 1 - k.val + 1 = m + n - k.val := by omega
      rw [e1] at hq
      have hv1 : (if k.val ≤ m then P.v k.val else Q.v (m + n - k.val)) = Q.v (m + n - k.val) := by
        split_ifs with h2
        · have : k.val = m := by omega
          rw [this, h.stop]
          congr 1
          omega
        · rfl
      have hv2 : (if (nxt k).val ≤ m then P.v (nxt k).val else Q.v (m + n - (nxt k).val)) =
          Q.v (m + n - 1 - k.val) := by
        by_cases h3 : k.val + 1 = m + n
        · rw [hnv, if_pos h3, if_pos (Nat.zero_le m), h.start]
          congr 1
          omega
        · rw [hnv, if_neg h3, if_neg (by omega : ¬ (k.val + 1 ≤ m))]
          congr 1
          omega
      rw [hv1, hv2]
      rcases hq with hq | hq
      · exact Or.inr ⟨hq.1, hq.2⟩
      · exact Or.inl ⟨hq.1, hq.2⟩

section cyc

variable {m n : ℕ} (P : GPath G m) (Q : GPath G n) (h : Opposite P Q) (hn : 1 ≤ n)

theorem cyc_v_of_le (k : Fin (m + n)) (hk : k.val ≤ m) : (cyc P Q h hn).v k = P.v k.val :=
  if_pos hk

theorem cyc_v_of_gt (k : Fin (m + n)) (hk : m < k.val) :
    (cyc P Q h hn).v k = Q.v (m + n - k.val) :=
  if_neg (by omega)

theorem cyc_a_of_lt (k : Fin (m + n)) (hk : k.val < m) : (cyc P Q h hn).a k = P.a k.val :=
  if_pos hk

theorem cyc_a_of_ge (k : Fin (m + n)) (hk : m ≤ k.val) :
    (cyc P Q h hn).a k = Q.a (m + n - 1 - k.val) :=
  if_neg (by omega)

end cyc

/-- A theta graph in `G`: three paths from `u = A.v 0` to `v = A.v a`, pairwise without other
common vertices. -/
structure GTheta (G : DGraph V E) (a b c : ℕ) where
  /-- The first path -/
  A : GPath G a
  /-- The second path -/
  B : GPath G b
  /-- The third path -/
  C : GPath G c
  ha : 1 ≤ a
  hb : 1 ≤ b
  hc : 1 ≤ c
  AB : Opposite A B
  AC : Opposite A C
  BC : Opposite B C

/-! ## Rotations under a permutation of three edges -/

theorem rot_cycle (P : Pattern G) (u : V) (x y z : E) : P.rot u y z x = P.rot u x y z := by
  cases h : P.rot u x y z
  · cases h' : P.rot u y z x
    · rfl
    · rw [← h, P.rot_cyc _ _ _ _ (P.rot_cyc _ _ _ _ h')]
  · exact P.rot_cyc _ _ _ _ h

theorem rot_swap (P : Pattern G) {u : V} {x y z : E} (hx : G.Incident x u) (hy : G.Incident y u)
    (hz : G.Incident z u) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    P.rot u x z y = !P.rot u x y z := by
  cases h : P.rot u x y z
  · rcases P.rot_total u x y z hx hy hz hxy hyz hxz with h' | h'
    · rw [h] at h'
      exact absurd h' Bool.false_ne_true
    · exact P.rot_cyc _ _ _ _ (P.rot_cyc _ _ _ _ h')
  · cases h' : P.rot u x z y
    · rfl
    · have := P.rot_asymm _ _ _ _ h
      rw [P.rot_cyc _ _ _ _ h'] at this
      exact absurd this (by simp)

theorem rot_eq_left (P : Pattern G) (u : V) (x z : E) : P.rot u x x z = false := by
  cases h : P.rot u x x z
  · rfl
  · exact absurd rfl (P.rot_dom _ _ _ _ h).2.2.2.1

theorem rot_eq_out (P : Pattern G) (u : V) (x y : E) : P.rot u x y x = false := by
  cases h : P.rot u x y x
  · rfl
  · exact absurd rfl (P.rot_dom _ _ _ _ h).2.2.2.2.2

theorem ind_not_eq (x y : Bool) : ind ((!x) = !y) = ind (x = y) := by
  cases x <;> cases y <;> rfl

/-! ## Facts on opposite paths -/

theorem edge_ends {e : E} {x y z : V}
    (he : (G.tl e = x ∧ G.hd e = y) ∨ (G.tl e = y ∧ G.hd e = x)) (hz : G.Incident e z) :
    z = x ∨ z = y := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with hz | hz
  · exact Or.inl (hz.trans h1)
  · exact Or.inr (hz.trans h2)
  · exact Or.inr (hz.trans h1)
  · exact Or.inl (hz.trans h2)

theorem incident_of_ends {e : E} {x y : V}
    (he : (G.tl e = x ∧ G.hd e = y) ∨ (G.tl e = y ∧ G.hd e = x)) :
    G.Incident e x ∧ G.Incident e y := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1.symm, Or.inr h2.symm⟩
  · exact ⟨Or.inr h2.symm, Or.inl h1.symm⟩

section opp

variable {m n : ℕ} {P : GPath G m} {Q : GPath G n}

/-- Opposite paths with the same first edge are single edges. -/
theorem first_eq (h : Opposite P Q) (hm : 1 ≤ m) (hn : 1 ≤ n) (he : P.a 0 = Q.a 0) :
    m = 1 ∧ n = 1 := by
  have hP := P.a_ends 0 (by omega)
  have hQ := Q.a_ends 0 (by omega)
  have i1 := (incident_of_ends hP).2
  rw [he] at i1
  rcases edge_ends hQ i1 with e | e
  · rw [← h.start] at e
    exact absurd (P.v_inj _ _ (by omega) (by omega) e) (by omega)
  · rcases h.disj 1 1 hm hn e with h' | h' <;> omega

/-- Opposite paths with the same last edge are single edges. -/
theorem last_eq (h : Opposite P Q) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (he : P.a (m - 1) = Q.a (n - 1)) : m = 1 ∧ n = 1 := by
  have hP := P.a_ends (m - 1) (by omega)
  have hQ := Q.a_ends (n - 1) (by omega)
  have em : m - 1 + 1 = m := by omega
  have en : n - 1 + 1 = n := by omega
  rw [em] at hP
  rw [en] at hQ
  have i1 := (incident_of_ends hP).1
  rw [he] at i1
  rcases edge_ends hQ i1 with e | e
  · rcases h.disj _ _ (by omega) (by omega) e with h' | h' <;> omega
  · rw [← h.stop] at e
    exact absurd (P.v_inj _ _ (by omega) (by omega) e) (by omega)

/-- Two opposite single edges are the same edge. -/
theorem single_eq (h : Opposite P Q) (h1 : m = 1) (h2 : n = 1) : P.a 0 = Q.a 0 := by
  subst h1 h2
  have hP := P.a_ends 0 (by omega)
  have hQ := Q.a_ends 0 (by omega)
  have s := h.start
  have t := h.stop
  apply G.simple
  rcases hP with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hQ with ⟨q1, q2⟩ | ⟨q1, q2⟩
  · exact Or.inl ⟨p1.trans (s.trans q1.symm), p2.trans (t.trans q2.symm)⟩
  · exact Or.inr ⟨p1.trans (s.trans q2.symm), p2.trans (t.trans q1.symm)⟩
  · exact Or.inr ⟨p1.trans (t.trans q2.symm), p2.trans (s.trans q1.symm)⟩
  · exact Or.inl ⟨p1.trans (t.trans q1.symm), p2.trans (s.trans q2.symm)⟩

end opp

/-! ## The law -/

variable [DecidableEq V] [DecidableEq E]

/-- The theta law with the third path of length at least three (from `theta_law`). -/
theorem theta_core (P : Pattern G) (hK : CondK P) {a b c : ℕ} (A : GPath G a) (B : GPath G b)
    (C : GPath G c) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 3 ≤ c) (hab : 3 ≤ a + b)
    (AB : Opposite A B) (AC : Opposite A C) (BC : Opposite B C) :
    ((a * b + b * c + c * a : ℕ) : ZMod 2) +
      ind (P.rot (A.v 0) (A.a 0) (B.a 0) (C.a 0) =
        P.rot (A.v a) (A.a (a - 1)) (B.a (b - 1)) (C.a (c - 1))) = 0 := by
  set X := cyc A C AC (by omega) with hX
  set Y := cyc A B AB hb with hY
  have hv : ∀ k j, X.v k = Y.v j ↔ (k.val = j.val ∧ k.val ≤ a) := by
    intro k j
    have hk := k.isLt
    have hj := j.isLt
    constructor
    · intro e
      by_cases h1 : k.val ≤ a <;> by_cases h2 : j.val ≤ a
      · rw [hX, hY, cyc_v_of_le _ _ _ _ _ h1, cyc_v_of_le _ _ _ _ _ h2] at e
        exact ⟨A.v_inj _ _ h1 h2 e, h1⟩
      · rw [hX, hY, cyc_v_of_le _ _ _ _ _ h1, cyc_v_of_gt _ _ _ _ _ (by omega)] at e
        rcases AB.disj _ _ h1 (by omega) e with h' | h' <;> omega
      · rw [hX, hY, cyc_v_of_gt _ _ _ _ _ (by omega), cyc_v_of_le _ _ _ _ _ h2] at e
        rcases AC.disj _ _ h2 (by omega) e.symm with h' | h' <;> omega
      · rw [hX, hY, cyc_v_of_gt _ _ _ _ _ (by omega), cyc_v_of_gt _ _ _ _ _ (by omega)] at e
        rcases BC.disj _ _ (by omega) (by omega) e.symm with h' | h' <;> omega
    · rintro ⟨h1, h2⟩
      rw [hX, hY, cyc_v_of_le _ _ _ _ _ h2, cyc_v_of_le _ _ _ _ _ (h1 ▸ h2), h1]
  have he : ∀ (k : Fin (a + c)) (j : Fin (a + b)), k.val = j.val → k.val < a → X.a k = Y.a j := by
    intro k j h1 h2
    rw [hX, hY, cyc_a_of_lt _ _ _ _ _ h2, cyc_a_of_lt _ _ _ _ _ (h1 ▸ h2), h1]
  have key := theta_law P hK ha hb hc hab X Y hv he
  have e1 : X.v ⟨0, by omega⟩ = A.v 0 := cyc_v_of_le _ _ _ _ _ (by simp)
  have e2 : X.a ⟨0, by omega⟩ = A.a 0 := cyc_a_of_lt _ _ _ _ _ (by dsimp only; omega)
  have e3 : Y.a ⟨a + b - 1, by omega⟩ = B.a 0 := by
    rw [hY, cyc_a_of_ge _ _ _ _ _ (by dsimp only; omega)]
    congr 1
    dsimp only
    omega
  have e4 : X.a ⟨a + c - 1, by omega⟩ = C.a 0 := by
    rw [hX, cyc_a_of_ge _ _ _ _ _ (by dsimp only; omega)]
    congr 1
    dsimp only
    omega
  have e5 : X.v ⟨a, by omega⟩ = A.v a := cyc_v_of_le _ _ _ _ _ (by simp)
  have e6 : X.a ⟨a - 1, by omega⟩ = A.a (a - 1) := cyc_a_of_lt _ _ _ _ _ (by dsimp only; omega)
  have e7 : Y.a ⟨a, by omega⟩ = B.a (b - 1) := by
    rw [hY, cyc_a_of_ge _ _ _ _ _ (by simp)]
    congr 1
    dsimp only
    omega
  have e8 : X.a ⟨a, by omega⟩ = C.a (c - 1) := by
    rw [hX, cyc_a_of_ge _ _ _ _ _ (by simp)]
    congr 1
    dsimp only
    omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8] at key
  exact key

/-- **Theta law for every theta graph (Filković, Lemma 3.3 (c); Lovász–Pach–Szegedy, Lemma 2.3),
for abstract (K)-patterns.** For a theta graph with paths of lengths `a, b, c` from `u` to `v`:
`ab + bc + ca + [rot(u) on (A_u, B_u, C_u) = rot(v) on (A_v, B_v, C_v)] ≡ 0 (mod 2)`. -/
theorem theta_all (P : Pattern G) (hK : CondK P) {a b c : ℕ} (T : GTheta G a b c) :
    ((a * b + b * c + c * a : ℕ) : ZMod 2) +
      ind (P.rot (T.A.v 0) (T.A.a 0) (T.B.a 0) (T.C.a 0) =
        P.rot (T.A.v a) (T.A.a (a - 1)) (T.B.a (b - 1)) (T.C.a (c - 1))) = 0 := by
  obtain ⟨A, B, C, ha, hb, hc, AB, AC, BC⟩ := T
  simp only
  -- the hub edges and the hubs
  have iu : ∀ {k : ℕ} (Q : GPath G k), 1 ≤ k → G.Incident (Q.a 0) (Q.v 0) :=
    fun Q hk => (incident_of_ends (Q.a_ends 0 (by omega))).1
  have iv : ∀ {k : ℕ} (Q : GPath G k), 1 ≤ k → G.Incident (Q.a (k - 1)) (Q.v k) := by
    intro k Q hk
    have := (incident_of_ends (Q.a_ends (k - 1) (by omega))).2
    rwa [show k - 1 + 1 = k by omega] at this
  have uB : B.v 0 = A.v 0 := AB.start.symm
  have uC : C.v 0 = A.v 0 := AC.start.symm
  have vB : B.v b = A.v a := AB.stop.symm
  have vC : C.v c = A.v a := AC.stop.symm
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  -- two single edges
  have single : ∀ x y : ℕ, x = 1 → y = 1 → ∀ z : ℕ,
      ((x * y + y * z + z * x : ℕ) : ZMod 2) = 1 := by
    intro x y hx hy z
    subst hx hy
    rw [show 1 * 1 + 1 * z + z * 1 = 1 + 2 * z by ring]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  by_cases hc3 : 3 ≤ c
  · by_cases hab : 3 ≤ a + b
    · exact theta_core P hK A B C ha hb hc3 hab AB AC BC
    · have h1 : a = 1 := by omega
      have h2 : b = 1 := by omega
      have e0 := single_eq AB h1 h2
      have e1 : A.a (a - 1) = B.a (b - 1) := by
        rw [show a - 1 = 0 by omega, show b - 1 = 0 by omega]
        exact e0
      rw [e0, rot_eq_left, e1, rot_eq_left, single a b h1 h2 c, ind_pos rfl, two]
  · by_cases hb3 : 3 ≤ b
    · by_cases hac : 3 ≤ a + c
      · have k := theta_core P hK A C B ha hc hb3 hac AC AB BC.symm
        have nu1 : A.a 0 ≠ C.a 0 := fun e => by have := first_eq AC ha hc e; omega
        have nu2 : C.a 0 ≠ B.a 0 := fun e => by have := first_eq BC.symm hc hb e; omega
        have nu3 : A.a 0 ≠ B.a 0 := fun e => by have := first_eq AB ha hb e; omega
        have nv1 : A.a (a - 1) ≠ C.a (c - 1) := fun e => by have := last_eq AC ha hc e; omega
        have nv2 : C.a (c - 1) ≠ B.a (b - 1) := fun e => by
          have := last_eq BC.symm hc hb e; omega
        have nv3 : A.a (a - 1) ≠ B.a (b - 1) := fun e => by have := last_eq AB ha hb e; omega
        have jB : G.Incident (B.a 0) (A.v 0) := uB ▸ iu B hb
        have jC : G.Incident (C.a 0) (A.v 0) := uC ▸ iu C hc
        have kB : G.Incident (B.a (b - 1)) (A.v a) := vB ▸ iv B hb
        have kC : G.Incident (C.a (c - 1)) (A.v a) := vC ▸ iv C hc
        rw [rot_swap P (iu A ha) jB jC nu3 (Ne.symm nu2) nu1,
          rot_swap P (iv A ha) kB kC nv3 (Ne.symm nv2) nv1, ind_not_eq] at k
        rw [show a * b + b * c + c * a = a * c + c * b + b * a by ring]
        exact k
      · have h1 : a = 1 := by omega
        have h2 : c = 1 := by omega
        have e0 := single_eq AC h1 h2
        have e1 : A.a (a - 1) = C.a (c - 1) := by
          rw [show a - 1 = 0 by omega, show c - 1 = 0 by omega]
          exact e0
        rw [e0, rot_eq_out, e1, rot_eq_out, ind_pos rfl,
          show a * b + b * c + c * a = a * c + c * b + b * a by ring, single a c h1 h2 b, two]
    · by_cases ha3 : 3 ≤ a
      · by_cases hbc : 3 ≤ b + c
        · have k := theta_core P hK B C A hb hc ha3 hbc BC AB.symm AC.symm
          rw [uB, vB, rot_cycle P (A.v 0) (A.a 0) (B.a 0) (C.a 0),
            rot_cycle P (A.v a) (A.a (a - 1)) (B.a (b - 1)) (C.a (c - 1))] at k
          rw [show a * b + b * c + c * a = b * c + c * a + a * b by ring]
          exact k
        · have h1 : b = 1 := by omega
          have h2 : c = 1 := by omega
          have e0 := single_eq BC h1 h2
          have e1 : B.a (b - 1) = C.a (c - 1) := by
            rw [show b - 1 = 0 by omega, show c - 1 = 0 by omega]
            exact e0
          rw [e0, rot_irrefl, e1, rot_irrefl, ind_pos rfl,
            show a * b + b * c + c * a = b * c + c * a + a * b by ring, single b c h1 h2 a, two]
      · -- all paths have at most two edges
        by_cases h12 : a = 1 ∧ b = 1
        · have e0 := single_eq AB h12.1 h12.2
          have e1 : A.a (a - 1) = B.a (b - 1) := by
            rw [show a - 1 = 0 by omega, show b - 1 = 0 by omega]
            exact e0
          rw [e0, rot_eq_left, e1, rot_eq_left, single a b h12.1 h12.2 c, ind_pos rfl, two]
        · by_cases h13 : a = 1 ∧ c = 1
          · have e0 := single_eq AC h13.1 h13.2
            have e1 : A.a (a - 1) = C.a (c - 1) := by
              rw [show a - 1 = 0 by omega, show c - 1 = 0 by omega]
              exact e0
            rw [e0, rot_eq_out, e1, rot_eq_out, ind_pos rfl,
              show a * b + b * c + c * a = a * c + c * b + b * a by ring,
              single a c h13.1 h13.2 b, two]
          · by_cases h23 : b = 1 ∧ c = 1
            · have e0 := single_eq BC h23.1 h23.2
              have e1 : B.a (b - 1) = C.a (c - 1) := by
                rw [show b - 1 = 0 by omega, show c - 1 = 0 by omega]
                exact e0
              rw [e0, rot_irrefl, e1, rot_irrefl, ind_pos rfl,
                show a * b + b * c + c * a = b * c + c * a + a * b by ring,
                single b c h23.1 h23.2 a, two]
            · exfalso
              by_cases g12 : a = 2 ∧ b = 2
              · obtain ⟨rfl, rfl⟩ := g12
                exact no_four_cycle P hK.2 (cyc A B AB hb)
              · by_cases g13 : a = 2 ∧ c = 2
                · obtain ⟨rfl, rfl⟩ := g13
                  exact no_four_cycle P hK.2 (cyc A C AC hc)
                · have g23 : b = 2 ∧ c = 2 := by omega
                  obtain ⟨rfl, rfl⟩ := g23
                  exact no_four_cycle P hK.2 (cyc B C BC hc)

end ConwayThrackle.Gen
