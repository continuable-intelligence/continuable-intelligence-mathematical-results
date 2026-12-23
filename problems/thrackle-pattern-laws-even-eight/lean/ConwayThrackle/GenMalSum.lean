import ConwayThrackle.GenMal

set_option autoImplicit false

/-!
# The mixed alternating law summed along the second cycle

Let `A` be a directed cycle of even length `n ≥ 3` and `B` a directed cycle of length `m ≥ 3`, with
no common edge, cut along `r = B_j`, every edge of `A` independent of `r`, and the rotation `ρ₀`
(`A_{k-1}, A_k, B_{y-1}, B_y` in this cyclic order) at every common vertex `a_k = b_y`. The
per-vertex law `mal_vertex` at every `w = b_y` with `y ∉ {j, j+1}` and `(f₁, f₂) = (B_{y-1}, B_y)`,
summed over `y` and regrouped by the edges of `B`, gives (`mal`): `Σ_{t ≠ j} Λ_t = Σ_{t ∉ {j-1, j,
j+1}} 2 sgn(B_t, r) α_A(B_t)`, with `Λ_t = Σ_x (-1)^x [A_x ∥ B_t] sgn(A_x, B_t) σ_{A_x}(B_t)`
(`lamB`), `σ_e(f) = [f <ₑ r] - [r <ₑ f]` and `α_A(f) = Σ_x (-1)^x [A_x <ᵣ f]`.

Regrouping: an edge `B_t` independent of `r` enters with its two legs, and the two legs of `B_t`
meet exactly one of `A_x`, `r` first (`legW_pair`); on the right its tail and head ends are its two
copies, so they give `2 sgn(B_t, r) α_A(B_t)` (`sideAlt_pair`). The edges `B_{j±1}` enter once, as
one leg that meets everything (`legW_of_not_indep`), and end at a corner of `r`
(`sideAlt_legEnd_of_not_indep`).
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv nxt_val nxt_prv nxt_inj)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- `[e ∥ f] sgn(e, f) σ_e(f)`: the weight of `e` against the whole edge `f`. -/
def lam (P : Pattern G) (r e f : E) : ℤ :=
  if G.Indep e f then P.sgn e f * legSide P r e f else 0

/-- An edge `f` adjacent to `r` has one leg, which meets everything. -/
theorem legW_of_not_indep (P : Pattern G) {r f : E} (hf : ¬ G.Indep f r) (e : E) (w : V) :
    legW P r e f w = lam P r e f := by
  unfold legW lam
  by_cases h : G.Indep e f
  · rw [if_pos ⟨h, Or.inl hf⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.1), if_neg h]

/-- The two legs of an edge `f` independent of `r`: exactly one meets an edge `e ∥ r`. -/
theorem legW_pair (P : Pattern G) {r e f : E} (hf : G.Indep f r) (he : G.Indep e r) :
    legW P r e f (G.tl f) + legW P r e f (G.hd f) = lam P r e f := by
  unfold legW lam
  by_cases hef : G.Indep e f
  · have hth : G.tl f ≠ G.hd f := G.tl_ne_hd f
    have m1 : MeetsLeg P r f (G.tl f) e ↔ P.lt f e r = true := by
      unfold MeetsLeg
      constructor
      · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd hf h
        · exact h
        · exact absurd h hth
      · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)
    have m2 : MeetsLeg P r f (G.hd f) e ↔ P.lt f r e = true := by
      unfold MeetsLeg
      constructor
      · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd hf h
        · exact absurd h.symm hth
        · exact h
      · intro h; exact Or.inr (Or.inr ⟨rfl, h⟩)
    rw [if_pos hef]
    simp only [hef, true_and, m1, m2]
    rcases P.lt_total f e r (indep_comm.mp hef) hf he.1 with h | h
    · simp [h, lt_asymm P h]
    · simp [h, lt_asymm P h]
  · rw [if_neg (fun h => hef h.1), if_neg (fun h => hef h.1), if_neg hef]
    simp

/-- The leg end of an edge adjacent to `r` is a corner, of side weight `0`. -/
theorem sideAlt_legEnd_of_not_indep (P : Pattern G) {r e : E} (he : ¬ G.Indep e r) {n : ℕ}
    (a : Fin n → E) (z : V) : sideAlt P r a (legEnd P r e z) = 0 := by
  unfold legEnd
  rw [if_neg he]
  split_ifs <;> rfl

/-- The tail end minus the head end of an edge `f` independent of `r`: `2 sgn(f, r) α_A(f)`. -/
theorem sideAlt_pair (P : Pattern G) {r f : E} (hf : G.Indep f r) {n : ℕ} (a : Fin n → E) :
    - sideAlt P r a (legEnd P r f (G.hd f)) + sideAlt P r a (legEnd P r f (G.tl f)) =
      2 * P.sgn f r * altRank P r a f := by
  rw [legEnd_tail P rfl hf, legEnd_head P rfl hf]
  rcases P.sgn_unit f r hf with h | h
  · rw [if_pos h, if_pos h, h]
    simp only [sideAlt]
    ring
  · have h1 : ¬ P.sgn f r = 1 := by rw [h]; decide
    rw [if_neg h1, if_neg h1, h]
    simp only [sideAlt]
    ring

/-- `Λ_t = Σ_x (-1)^x [A_x ∥ f] sgn(A_x, f) σ_{A_x}(f)`. -/
def lamB (P : Pattern G) (r : E) {n : ℕ} (a : Fin n → E) (f : E) : ℤ :=
  ∑ x : Fin n, (-1 : ℤ) ^ (x : ℕ) * lam P r (a x) f

/-- The `A`-weight of the leg of `f` at `w`. -/
def legWB (P : Pattern G) (r : E) {n : ℕ} (a : Fin n → E) (f : E) (w : V) : ℤ :=
  ∑ x : Fin n, (-1 : ℤ) ^ (x : ℕ) * legW P r (a x) f w

theorem legWB_of_not_indep (P : Pattern G) {r f : E} (hf : ¬ G.Indep f r) {n : ℕ}
    (a : Fin n → E) (w : V) : legWB P r a f w = lamB P r a f := by
  unfold legWB lamB
  exact Finset.sum_congr rfl fun x _ => by rw [legW_of_not_indep P hf]

theorem legWB_pair (P : Pattern G) {r f : E} (hf : G.Indep f r) {n : ℕ} (a : Fin n → E)
    (ha : ∀ x, G.Indep (a x) r) :
    legWB P r a f (G.tl f) + legWB P r a f (G.hd f) = lamB P r a f := by
  unfold legWB lamB
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [← mul_add, legW_pair P hf (ha x)]

theorem mal (P : Pattern G) (hK : CondK P) {n m : ℕ} (hn : Even n) (h3 : 3 ≤ n) (hm : 3 ≤ m)
    (A : GCycle G n) (hA : Directed A) (B : GCycle G m) (hB : Directed B) (j : Fin m)
    (hAr : ∀ k, G.Indep (B.a j) (A.a k)) (hAB : ∀ k t, A.a k ≠ B.a t)
    (hhub : ∀ k y, A.v k = B.v y →
      P.rot (B.v y) (A.a (prv k)) (A.a k) (B.a (prv y)) = true ∧
        P.rot (B.v y) (A.a (prv k)) (B.a (prv y)) (B.a y) = true) :
    ∑ t : Fin m, (if t = j then 0 else lamB P (B.a j) A.a (B.a t)) =
      ∑ t : Fin m, (if nxt t = j ∨ t = j ∨ t = nxt j then 0 else
        2 * P.sgn (B.a t) (B.a j) * altRank P (B.a j) A.a (B.a t)) := by
  set r := B.a j with hr
  have hm2 : 2 ≤ m := by omega
  have hrt : G.tl r = B.v j := (hB j).1
  have hrh : G.hd r = B.v (nxt j) := (hB j).2
  have hAr' : ∀ k, G.Indep (A.a k) r := fun k => indep_comm.mp (hAr k)
  -- the per-vertex law at every vertex off r
  have hv : ∀ y : Fin m, ¬ (y = j ∨ y = nxt j) →
      legWB P r A.a (B.a (prv y)) (B.v y) + legWB P r A.a (B.a y) (B.v y) =
        - sideAlt P r A.a (legEnd P r (B.a (prv y)) (B.v y))
          + sideAlt P r A.a (legEnd P r (B.a y) (B.v y)) := by
    intro y hy
    have hw : Off G r (B.v y) := by
      refine ⟨fun h => hy (Or.inl (B.v_inj (h.trans hrt))), fun h => hy (Or.inr
        (B.v_inj (h.trans hrh)))⟩
    have hin : epsIn G (B.a (prv y)) (B.v y) = 1 := by
      unfold epsIn; rw [if_pos]; have := (hB (prv y)).2; rwa [nxt_prv] at this
    have hout : epsOut G (B.a y) (B.v y) = 1 := by
      unfold epsOut; rw [if_pos (hB y).1]
    have key := mal_vertex P hK hn h3 A hA hAr hw (B.a_prv_ne hm y) (B.inc_prv y) (B.inc_v y)
      (fun k => hAB k _) (fun k => hAB k _) (fun k hk => hhub k y hk)
    rw [hin, hout] at key
    unfold legWB
    rw [← Finset.sum_add_distrib, ← key]
    exact Finset.sum_congr rfl fun x _ => by ring
  -- the vertices of B off r
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl
    (fun y _ => show (if y = j ∨ y = nxt j then 0 else
        legWB P r A.a (B.a (prv y)) (B.v y) + legWB P r A.a (B.a y) (B.v y)) =
      (if y = j ∨ y = nxt j then 0 else
        - sideAlt P r A.a (legEnd P r (B.a (prv y)) (B.v y))
          + sideAlt P r A.a (legEnd P r (B.a y) (B.v y))) by
      split_ifs with h
      · rfl
      · exact hv y h)
  -- reindex the first leg of every vertex by the successor
  have reidx : ∀ F : Fin m → Fin m → ℤ,
      ∑ y : Fin m, F y (prv y) = ∑ t : Fin m, F (nxt t) t := by
    intro F
    rw [← (nxt_bijective (p := m)).sum_comp]
    exact Finset.sum_congr rfl fun t _ => by rw [prv_nxt]
  have splitL : ∀ y : Fin m, (if y = j ∨ y = nxt j then 0 else
        legWB P r A.a (B.a (prv y)) (B.v y) + legWB P r A.a (B.a y) (B.v y)) =
      (if y = j ∨ y = nxt j then 0 else legWB P r A.a (B.a (prv y)) (B.v y)) +
        (if y = j ∨ y = nxt j then 0 else legWB P r A.a (B.a y) (B.v y)) := by
    intro y; split_ifs <;> simp
  have splitR : ∀ y : Fin m, (if y = j ∨ y = nxt j then 0 else
        - sideAlt P r A.a (legEnd P r (B.a (prv y)) (B.v y))
          + sideAlt P r A.a (legEnd P r (B.a y) (B.v y))) =
      - (if y = j ∨ y = nxt j then 0 else
          sideAlt P r A.a (legEnd P r (B.a (prv y)) (B.v y))) +
        (if y = j ∨ y = nxt j then 0 else sideAlt P r A.a (legEnd P r (B.a y) (B.v y))) := by
    intro y; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun y _ => splitL y, Finset.sum_congr rfl fun y _ => splitR y,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  rw [reidx (fun y y' => if y = j ∨ y = nxt j then 0 else legWB P r A.a (B.a y') (B.v y)),
    reidx (fun y y' => if y = j ∨ y = nxt j then 0 else
      sideAlt P r A.a (legEnd P r (B.a y') (B.v y)))] at hsum
  rw [← Finset.sum_add_distrib] at hsum
  -- per edge of B
  have edgeL : ∀ t : Fin m,
      (if nxt t = j ∨ nxt t = nxt j then 0 else legWB P r A.a (B.a t) (B.v (nxt t))) +
        (if t = j ∨ t = nxt j then 0 else legWB P r A.a (B.a t) (B.v t)) =
      (if t = j then 0 else lamB P r A.a (B.a t)) := by
    intro t
    have tlt : G.tl (B.a t) = B.v t := (hB t).1
    have hdt : G.hd (B.a t) = B.v (nxt t) := (hB t).2
    by_cases h1 : t = j
    · simp [h1]
    · by_cases h2 : nxt t = j
      · have h3' : ¬ t = nxt j := fun h => nxt_nxt_ne hm j (by rw [h] at h2; exact h2)
        have hni : ¬ G.Indep (B.a t) r := fun hi => hi.2.2.2.1 (by rw [hdt, hrt, h2])
        rw [if_pos (Or.inl h2), if_neg (by tauto), if_neg h1, zero_add,
          legWB_of_not_indep P hni]
      · by_cases h3' : t = nxt j
        · have h4 : ¬ nxt t = nxt j := fun h => h1 (nxt_inj h)
          have hni : ¬ G.Indep (B.a t) r := fun hi => hi.2.2.1 (by rw [tlt, hrh, h3'])
          rw [if_neg (by tauto), if_pos (Or.inr h3'), if_neg h1, add_zero,
            legWB_of_not_indep P hni]
        · have h4 : ¬ nxt t = nxt j := fun h => h1 (nxt_inj h)
          have hi : G.Indep (B.a t) r := by
            refine ⟨fun h => h1 (B.a_inj hm h), ?_, ?_, ?_, ?_⟩
            · rw [tlt, hrt]; exact fun h => h1 (B.v_inj h)
            · rw [tlt, hrh]; exact fun h => h3' (B.v_inj h)
            · rw [hdt, hrt]; exact fun h => h2 (B.v_inj h)
            · rw [hdt, hrh]; exact fun h => h4 (B.v_inj h)
          rw [if_neg (by tauto), if_neg (by tauto), if_neg h1, add_comm, ← tlt, ← hdt]
          exact legWB_pair P hi A.a hAr'
  have edgeR : ∀ t : Fin m,
      - (if nxt t = j ∨ nxt t = nxt j then 0 else
          sideAlt P r A.a (legEnd P r (B.a t) (B.v (nxt t)))) +
        (if t = j ∨ t = nxt j then 0 else sideAlt P r A.a (legEnd P r (B.a t) (B.v t))) =
      (if nxt t = j ∨ t = j ∨ t = nxt j then 0 else
        2 * P.sgn (B.a t) r * altRank P r A.a (B.a t)) := by
    intro t
    have tlt : G.tl (B.a t) = B.v t := (hB t).1
    have hdt : G.hd (B.a t) = B.v (nxt t) := (hB t).2
    by_cases h1 : t = j
    · simp [h1]
    · by_cases h2 : nxt t = j
      · have h3' : ¬ t = nxt j := fun h => nxt_nxt_ne hm j (by rw [h] at h2; exact h2)
        have hni : ¬ G.Indep (B.a t) r := fun hi => hi.2.2.2.1 (by rw [hdt, hrt, h2])
        rw [if_pos (Or.inl h2), if_neg (by tauto), if_pos (Or.inl h2),
          sideAlt_legEnd_of_not_indep P hni]
        simp
      · by_cases h3' : t = nxt j
        · have h4 : ¬ nxt t = nxt j := fun h => h1 (nxt_inj h)
          have hni : ¬ G.Indep (B.a t) r := fun hi => hi.2.2.1 (by rw [tlt, hrh, h3'])
          rw [if_neg (by tauto), if_pos (Or.inr h3'), if_pos (Or.inr (Or.inr h3')),
            sideAlt_legEnd_of_not_indep P hni]
          simp
        · have h4 : ¬ nxt t = nxt j := fun h => h1 (nxt_inj h)
          have hi : G.Indep (B.a t) r := by
            refine ⟨fun h => h1 (B.a_inj hm h), ?_, ?_, ?_, ?_⟩
            · rw [tlt, hrt]; exact fun h => h1 (B.v_inj h)
            · rw [tlt, hrh]; exact fun h => h3' (B.v_inj h)
            · rw [hdt, hrt]; exact fun h => h2 (B.v_inj h)
            · rw [hdt, hrh]; exact fun h => h4 (B.v_inj h)
          rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), ← tlt, ← hdt]
          exact sideAlt_pair P hi A.a
  rw [Finset.sum_congr rfl fun t _ => edgeL t, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ => edgeR t] at hsum
  exact hsum

end ConwayThrackle.Gen
