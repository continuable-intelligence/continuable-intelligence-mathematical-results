import ConwayThrackle.GenDoubleSanity

set_option autoImplicit false

/-!
# Condition (K) of the doubled pattern at the generic instances

On `C_{2k}` condition (K) reduces to the instances `(r, z, w)` with the edges `prv z, z` at `z` and
`prv w, w` at `w` (`condK2_cycle`); `K2R P r z w` is equation (1) of such an instance.

An instance of `dbl P` is *generic* when the projection `C_{2k} → C_k` is faithful on the five edges
`r, prv z, z, prv w, w`: on each pair it is injective and preserves independence (`Faith`). Then
every ingredient of (1) - the signs, the meeting of legs, the leg ends and their cyclic order
- is the projection of the corresponding ingredient of `P` (`meetsLeg_dbl`, `term_dbl`,
  `legEnd_dbl`, `prec_dbl`, `between_dbl`), so the instance of `dbl P` is the instance `(proj r,
  proj z, proj w)` of `P` (`k2R_dbl_iff`), and (K) of `P` gives it (`k2R_dbl_generic`). The
  instances where the projection is not faithful on the five edges (an edge of the instance is the
  twin of another one, or `s ± (k - 1)`, `s ± (k + 1)` of it) are the remaining part of `dbl_condK`.
-/

namespace ConwayThrackle.Double

open ConwayThrackle.RankParity

/-! ## Equation (1) at the instances `(prv z, z, prv w, w)` -/

/-- Equation (1) of condition (K) on `Cₙ` for the cut edge `r`, the edges `prv z, z` at `z` and
`prv w, w` at `w`. -/
def K2R {n : ℕ} (P : Pattern n) (r z w : Fin n) : Prop :=
  term P r z w (prv z) (prv w) (epsIn (prv z) z) (epsIn (prv w) w)
      + term P r z w (prv z) w (epsIn (prv z) z) (epsOut w w)
      + term P r z w z (prv w) (epsOut z z) (epsIn (prv w) w)
      + term P r z w z w (epsOut z z) (epsOut w w)
    = (if between P r (legEnd P r (prv w) w) (legEnd P r (prv z) z) (legEnd P r z z) then 1 else 0)
      - (if between P r (legEnd P r w w) (legEnd P r (prv z) z) (legEnd P r z z) then 1 else 0)

theorem k2R_of_condK {n : ℕ} (hn : 3 ≤ n) (P : Pattern n) (h : CondK P) (r z w : Fin n)
    (hzw : z ≠ w) (hz1 : z ≠ tl r) (hz2 : z ≠ hd r) (hw1 : w ≠ tl r) (hw2 : w ≠ hd r) :
    K2R P r z w :=
  h r z w hzw hz1 hz2 hw1 hw2 (prv z) z (prv w) w (prv_ne_self (by omega) z)
    ((incident_iff _ _).mpr (Or.inr rfl)) ((incident_iff _ _).mpr (Or.inl rfl))
    (prv_ne_self (by omega) w) ((incident_iff _ _).mpr (Or.inr rfl))
    ((incident_iff _ _).mpr (Or.inl rfl))

/-- `(K)` on `Cₙ` from the instances `K2R`. -/
theorem condK_of_k2R {n : ℕ} (hn : 3 ≤ n) (P : Pattern n)
    (h : ∀ r z w : Fin n, z ≠ w → z ≠ tl r → z ≠ hd r → w ≠ tl r → w ≠ hd r → K2R P r z w) :
    CondK P := by
  have hK2 : Gen.CondK2 (Gen.ofN1 hn P) := by
    refine condK2_cycle hn _ (fun r z w hzw hz hw => ?_)
    have k := h r z w hzw hz.1 hz.2 hw.1 hw.2
    unfold Gen.K2At
    unfold K2R at k
    simp only [Gen.term_toN1, Gen.epsIn_cycle, Gen.epsOut_cycle, Gen.between_toN1,
      Gen.legEnd_toN1]
    exact k
  exact (Gen.condK_ofN1 (hn := hn) P).mp ⟨Gen.condK1_cycle _, hK2⟩

/-! ## The projection on the cycle -/

variable {k : ℕ}

theorem proj_nxt (s : Fin (2 * k)) : proj (nxt s) = nxt (proj s) := by
  have := s.isLt
  apply Fin.ext
  rw [proj_val, nxt_val, nxt_val, proj_val]
  split_ifs <;> omega

theorem proj_prv (s : Fin (2 * k)) : proj (prv s) = prv (proj s) := by
  have := s.isLt
  apply Fin.ext
  rw [proj_val, prv_val, prv_val, proj_val]
  split_ifs <;> omega

theorem nxt_ne {n : ℕ} (hn : 2 ≤ n) (s : Fin n) : nxt s ≠ s := by
  intro h
  have := prv_ne_self hn (nxt s)
  rw [show prv (nxt s) = s from nxt_inj (nxt_prv (nxt s))] at this
  exact this h.symm

/-- At an end `z` of `e ∈ {prv z, z}`, the role of `z` as tail or head is seen by the projection. -/
theorem tl_hd_proj (hk : 3 ≤ k) {e z : Fin (2 * k)} (hez : e = prv z ∨ e = z) :
    (z = tl e ↔ proj z = tl (proj e)) ∧ (z = hd e ↔ proj z = hd (proj e)) := by
  unfold tl hd
  rcases hez with rfl | rfl
  · rw [proj_prv, nxt_prv, nxt_prv]
    exact ⟨⟨fun h => absurd h.symm (prv_ne_self (by omega) z),
      fun h => absurd h.symm (prv_ne_self (by omega) _)⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => absurd h.symm (nxt_ne (by omega) _),
      fun h => absurd h.symm (nxt_ne (by omega) _)⟩⟩

/-- Two different edges of `Cₙ` that are not independent are neighbours. -/
theorem adj_cases {n : ℕ} (hn : 3 ≤ n) {e r : Fin n} (hne : e ≠ r) (hi : ¬ Indep e r) :
    e = prv r ∨ e = nxt r := by
  by_contra hc
  rw [not_or] at hc
  apply hi
  have h1 : e.val ≠ (prv r).val := fun h => hc.1 (Fin.ext h)
  have h2 : e.val ≠ (nxt r).val := fun h => hc.2 (Fin.ext h)
  have hne' : e.val ≠ r.val := fun h => hne (Fin.ext h)
  rw [prv_val] at h1
  rw [nxt_val] at h2
  rw [indep_val]
  have := e.isLt
  have := r.isLt
  split_ifs at h1 h2 <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem not_inc_prv_hd {n : ℕ} (hn : 3 ≤ n) (r : Fin n) : ¬ Incident (prv r) (hd r) := by
  unfold Incident tl hd
  have := r.isLt
  rintro (h | h)
  · rw [Fin.ext_iff, nxt_val, prv_val] at h
    split_ifs at h <;> omega
  · rw [nxt_prv, Fin.ext_iff, nxt_val] at h
    split_ifs at h <;> omega

/-- A faithful pair: the projection is injective on it and preserves independence. -/
def Faith (a b : Fin (2 * k)) : Prop :=
  (proj a = proj b → a = b) ∧ (Indep a b ↔ Indep (proj a) (proj b))

theorem Faith.symm {a b : Fin (2 * k)} (h : Faith a b) : Faith b a :=
  ⟨fun h' => (h.1 h'.symm).symm, by rw [indep_comm, h.2, indep_comm]⟩

theorem Faith.proj_ne {a b : Fin (2 * k)} (h : Faith a b) (hab : a ≠ b) : proj a ≠ proj b :=
  fun h' => hab (h.1 h')

theorem blk_of_faith (hk : 3 ≤ k) {a b : Fin (2 * k)} (h : Faith a b) (hi : Indep a b) :
    blk a b = 2 :=
  (blk_two_iff a b).mpr ((indep_proj_iff hk a b).mp (h.2.mp hi)).2

theorem dsgn_mid (P : Pattern k) {a b : Fin (2 * k)} (h : blk a b = 2) :
    dsgn P a b = P.sgn (proj a) (proj b) := by
  obtain ⟨h1, h2, h3⟩ := (blk_two_iff a b).mp h
  unfold dsgn
  rw [if_neg h1, if_neg h2, if_neg h3]

theorem dlt_mid (P : Pattern k) {a b c : Fin (2 * k)} (hb : Indep a b) (hc : Indep a c)
    (hb2 : blk a b = 2) (hc2 : blk a c = 2) (hbc : proj b ≠ proj c) :
    dlt P a b c = P.lt (proj a) (proj b) (proj c) := by
  unfold dlt inner
  rw [hb2, hc2, if_neg hbc]
  simp [hb, hc]

variable (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k)

/-! ## Transfer of the ingredients of (1) along a faithful projection -/

include hk in
theorem meetsLeg_dbl {r e z f : Fin (2 * k)} (hez : e = prv z ∨ e = z) (her : Faith e r)
    (hef : Faith e f) (hie : Indep e f) (hfr : proj f ≠ proj r) :
    MeetsLeg (dbl hk hodd P) r e z f ↔ MeetsLeg P (proj r) (proj e) (proj z) (proj f) := by
  unfold MeetsLeg
  by_cases hi : Indep e r
  · have hip := her.2.mp hi
    have hlt1 : (dbl hk hodd P).lt e f r = P.lt (proj e) (proj f) (proj r) :=
      dlt_mid P hie hi (blk_of_faith hk hef hie) (blk_of_faith hk her hi) hfr
    have hlt2 : (dbl hk hodd P).lt e r f = P.lt (proj e) (proj r) (proj f) :=
      dlt_mid P hi hie (blk_of_faith hk her hi) (blk_of_faith hk hef hie) (Ne.symm hfr)
    rw [hlt1, hlt2, (tl_hd_proj hk hez).1, (tl_hd_proj hk hez).2]
    simp only [hi, hip, not_true_eq_false, false_or]
  · have hip : ¬ Indep (proj e) (proj r) := fun h => hi (her.2.mpr h)
    simp only [hi, hip, not_false_eq_true, true_or]

include hk in
theorem term_dbl {r z w e f : Fin (2 * k)} (hez : e = prv z ∨ e = z) (hfw : f = prv w ∨ f = w)
    (her : Faith e r) (hfr : Faith f r) (hef : Faith e f) (her' : e ≠ r) (hfr' : f ≠ r)
    (εe εf : ℤ) :
    term (dbl hk hodd P) r z w e f εe εf =
      term P (proj r) (proj z) (proj w) (proj e) (proj f) εe εf := by
  unfold term
  by_cases hi : Indep e f
  · have hip := hef.2.mp hi
    have m1 := meetsLeg_dbl hk hodd P hez her hef hi (hfr.proj_ne hfr')
    have m2 := meetsLeg_dbl hk hodd P hfw hfr hef.symm ((indep_comm e f).mp hi)
      (her.proj_ne her')
    have hs : (dbl hk hodd P).sgn e f = P.sgn (proj e) (proj f) :=
      dsgn_mid P (blk_of_faith hk hef hi)
    by_cases hm : MeetsLeg (dbl hk hodd P) r e z f ∧ MeetsLeg (dbl hk hodd P) r f w e
    · rw [if_pos ⟨hi, hm⟩, if_pos ⟨hip, m1.mp hm.1, m2.mp hm.2⟩, hs]
    · rw [if_neg (fun h => hm ⟨h.2.1, h.2.2⟩),
        if_neg (fun h => hm ⟨m1.mpr h.2.1, m2.mpr h.2.2⟩)]
  · have hip : ¬ Indep (proj e) (proj f) := fun h => hi (hef.2.mpr h)
    rw [if_neg (fun h => hi h.1), if_neg (fun h => hip h.1)]

/-- The projection of a leg end (the label goes to its projection). -/
def mapE : LegEnd (2 * k) → LegEnd k
  | .left e => .left (proj e)
  | .cornerY e => .cornerY (proj e)
  | .right e => .right (proj e)
  | .cornerX e => .cornerX (proj e)

include hk in
theorem legEnd_dbl {r e z : Fin (2 * k)} (hez : e = prv z ∨ e = z) (her : Faith e r)
    (her' : e ≠ r) :
    mapE (legEnd (dbl hk hodd P) r e z) = legEnd P (proj r) (proj e) (proj z) := by
  unfold legEnd
  by_cases hi : Indep e r
  · have hip := her.2.mp hi
    have hs : (dbl hk hodd P).sgn e r = P.sgn (proj e) (proj r) :=
      dsgn_mid P (blk_of_faith hk her hi)
    rw [if_pos hi, if_pos hip, hs]
    have ht : decide (z = tl e) = decide (proj z = tl (proj e)) := by
      rw [decide_eq_decide]
      exact (tl_hd_proj hk hez).1
    rw [ht]
    split_ifs <;> rfl
  · have hip : ¬ Indep (proj e) (proj r) := fun h => hi (her.2.mpr h)
    rw [if_neg hi, if_neg hip]
    have hpe : proj e ≠ proj r := her.proj_ne her'
    have hy : Incident e (hd r) ↔ Incident (proj e) (hd (proj r)) := by
      rcases adj_cases (by omega) her' hi with rfl | rfl
      · rw [proj_prv]
        exact ⟨fun h => absurd h (not_inc_prv_hd (by omega) r),
          fun h => absurd h (not_inc_prv_hd hk _)⟩
      · rw [proj_nxt]
        exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    by_cases h1 : Incident e (hd r)
    · rw [if_pos h1, if_pos (hy.mp h1)]
      rfl
    · rw [if_neg h1, if_neg (fun h => h1 (hy.mpr h))]
      rfl

theorem block_mapE (X : LegEnd (2 * k)) : block (mapE X) = block X := by
  cases X <;> rfl

/-- The order of leg ends commutes with the projection once the orders along `r` do. -/
theorem prec_dbl {r : Fin (2 * k)} {X Y : LegEnd (2 * k)}
    (hl : (dbl hk hodd P).lt r (lab X) (lab Y) = P.lt (proj r) (proj (lab X)) (proj (lab Y)) ∧
      (dbl hk hodd P).lt r (lab Y) (lab X) = P.lt (proj r) (proj (lab Y)) (proj (lab X))) :
    prec (dbl hk hodd P) r X Y = prec P (proj r) (mapE X) (mapE Y) := by
  cases X <;> cases Y <;> first
    | exact hl.1
    | exact hl.2
    | rfl

theorem between_dbl {r : Fin (2 * k)} {X P₁ P₂ : LegEnd (2 * k)}
    (h12 : prec (dbl hk hodd P) r P₁ P₂ = prec P (proj r) (mapE P₁) (mapE P₂))
    (h1X : prec (dbl hk hodd P) r P₁ X = prec P (proj r) (mapE P₁) (mapE X))
    (hX2 : prec (dbl hk hodd P) r X P₂ = prec P (proj r) (mapE X) (mapE P₂)) :
    between (dbl hk hodd P) r X P₁ P₂ = between P (proj r) (mapE X) (mapE P₁) (mapE P₂) := by
  unfold between
  rw [h12, h1X, hX2]

include hk in
/-- Along `r`, the doubled order of two edges is the order of their projections when the pairs
with `r` are faithful. -/
theorem lt_dbl {r x y : Fin (2 * k)} (hx : Faith r x) (hy : Faith r y)
    (hxy : x = y ∨ proj x ≠ proj y) :
    (dbl hk hodd P).lt r x y = P.lt (proj r) (proj x) (proj y) := by
  change dlt P r x y = _
  by_cases ix : Indep r x
  · by_cases iy : Indep r y
    · rcases hxy with rfl | hxy
      · unfold dlt
        rw [inner_irrefl, P.lt_irrefl]
        simp
      · exact dlt_mid P ix iy (blk_of_faith hk hx ix) (blk_of_faith hk hy iy) hxy
    · have h1 : dlt P r x y = false := by
        unfold dlt
        simp [iy]
      rw [h1]
      cases h : P.lt (proj r) (proj x) (proj y)
      · rfl
      · exact absurd (hy.2.mpr (P.lt_dom _ _ _ h).2) iy
  · have h1 : dlt P r x y = false := by
      unfold dlt
      simp [ix]
    rw [h1]
    cases h : P.lt (proj r) (proj x) (proj y)
    · rfl
    · exact absurd (hx.2.mpr (P.lt_dom _ _ _ h).1) ix

include hk in
theorem prec_dbl_of {r : Fin (2 * k)} {X Y : LegEnd (2 * k)} (hx : Faith r (lab X))
    (hy : Faith r (lab Y)) (hxy : lab X = lab Y ∨ proj (lab X) ≠ proj (lab Y)) :
    prec (dbl hk hodd P) r X Y = prec P (proj r) (mapE X) (mapE Y) :=
  prec_dbl hk hodd P ⟨lt_dbl hk hodd P hx hy hxy,
    lt_dbl hk hodd P hy hx (hxy.imp Eq.symm Ne.symm)⟩

theorem epsIn_prv {n : ℕ} (z : Fin n) : epsIn (prv z) z = 1 := by
  unfold epsIn hd
  rw [if_pos (nxt_prv z)]

theorem epsOut_self {n : ℕ} (z : Fin n) : epsOut z z = 1 := by
  unfold epsOut tl
  rw [if_pos rfl]

theorem proj_ne_or {a b : Fin (2 * k)} (h : Faith a b) : a = b ∨ proj a ≠ proj b := by
  by_cases hab : a = b
  · exact Or.inl hab
  · exact Or.inr (h.proj_ne hab)

include hk in
theorem proj_prv_ne (z : Fin (2 * k)) : prv z = z ∨ proj (prv z) ≠ proj z := by
  right
  rw [proj_prv]
  exact prv_ne_self (by omega) _

include hk in
/-- **The generic instances of the doubled pattern are instances of `P`.** If the projection is
faithful on the pairs of the edges `r, prv z, z, prv w, w` that enter equation (1), then (1) for
`dbl P` at `(r, z, w)` is (1) for `P` at `(proj r, proj z, proj w)`. -/
theorem k2R_dbl_iff {r z w : Fin (2 * k)} (hz1 : z ≠ tl r) (hz2 : z ≠ hd r) (hw1 : w ≠ tl r)
    (hw2 : w ≠ hd r) (a1 : Faith (prv z) r) (a2 : Faith z r) (a3 : Faith (prv w) r)
    (a4 : Faith w r) (b1 : Faith (prv z) (prv w)) (b2 : Faith (prv z) w) (b3 : Faith z (prv w))
    (b4 : Faith z w) :
    K2R (dbl hk hodd P) r z w ↔ K2R P (proj r) (proj z) (proj w) := by
  have n1 : prv z ≠ r := fun h => hz2 (by rw [← h]; exact (nxt_prv z).symm)
  have n2 : z ≠ r := fun h => hz1 h
  have n3 : prv w ≠ r := fun h => hw2 (by rw [← h]; exact (nxt_prv w).symm)
  have n4 : w ≠ r := fun h => hw1 h
  have pz : prv z = prv z ∨ prv z = z := Or.inl rfl
  have zz : z = prv z ∨ z = z := Or.inr rfl
  have pw : prv w = prv w ∨ prv w = w := Or.inl rfl
  have ww : w = prv w ∨ w = w := Or.inr rfl
  -- the orders along `r` of the labels of the four leg ends
  have c12 := prec_dbl_of hk hodd P (X := legEnd (dbl hk hodd P) r (prv z) z)
    (Y := legEnd (dbl hk hodd P) r z z) (by rw [lab_legEnd]; exact a1.symm)
    (by rw [lab_legEnd]; exact a2.symm) (by rw [lab_legEnd, lab_legEnd]; exact proj_prv_ne hk z)
  have q1 : ∀ (f : Fin (2 * k)) (zw : Fin (2 * k)), Faith f r → Faith (prv z) f → Faith z f →
      prec (dbl hk hodd P) r (legEnd (dbl hk hodd P) r (prv z) z) (legEnd (dbl hk hodd P) r f zw)
          = prec P (proj r) (mapE (legEnd (dbl hk hodd P) r (prv z) z))
            (mapE (legEnd (dbl hk hodd P) r f zw)) ∧
        prec (dbl hk hodd P) r (legEnd (dbl hk hodd P) r f zw) (legEnd (dbl hk hodd P) r z z)
          = prec P (proj r) (mapE (legEnd (dbl hk hodd P) r f zw))
            (mapE (legEnd (dbl hk hodd P) r z z)) := by
    intro f zw hf h1 h2
    refine ⟨prec_dbl_of hk hodd P ?_ ?_ ?_, prec_dbl_of hk hodd P ?_ ?_ ?_⟩ <;>
      simp only [lab_legEnd]
    · exact a1.symm
    · exact hf.symm
    · exact proj_ne_or h1
    · exact hf.symm
    · exact a2.symm
    · exact proj_ne_or h2.symm
  obtain ⟨d1, e1⟩ := q1 (prv w) w a3 b1 b3
  obtain ⟨d2, e2⟩ := q1 w w a4 b2 b4
  unfold K2R
  rw [term_dbl hk hodd P pz pw a1 a3 b1 n1 n3, term_dbl hk hodd P pz ww a1 a4 b2 n1 n4,
    term_dbl hk hodd P zz pw a2 a3 b3 n2 n3, term_dbl hk hodd P zz ww a2 a4 b4 n2 n4,
    between_dbl hk hodd P c12 d1 e1, between_dbl hk hodd P c12 d2 e2,
    legEnd_dbl hk hodd P pz a1 n1, legEnd_dbl hk hodd P zz a2 n2,
    legEnd_dbl hk hodd P pw a3 n3, legEnd_dbl hk hodd P ww a4 n4,
    proj_prv, proj_prv, epsIn_prv, epsIn_prv, epsOut_self, epsOut_self, epsIn_prv,
    epsIn_prv, epsOut_self, epsOut_self]

include hk in
/-- **(K) of `P` gives (1) for `dbl P` at every generic instance.** -/
theorem k2R_dbl_generic (hP : CondK P) {r z w : Fin (2 * k)} (hz1 : z ≠ tl r) (hz2 : z ≠ hd r)
    (hw1 : w ≠ tl r) (hw2 : w ≠ hd r) (hzw : proj z ≠ proj w) (hz1' : proj z ≠ tl (proj r))
    (hz2' : proj z ≠ hd (proj r)) (hw1' : proj w ≠ tl (proj r)) (hw2' : proj w ≠ hd (proj r))
    (a1 : Faith (prv z) r) (a2 : Faith z r) (a3 : Faith (prv w) r) (a4 : Faith w r)
    (b1 : Faith (prv z) (prv w)) (b2 : Faith (prv z) w) (b3 : Faith z (prv w))
    (b4 : Faith z w) :
    K2R (dbl hk hodd P) r z w :=
  (k2R_dbl_iff hk hodd P hz1 hz2 hw1 hw2 a1 a2 a3 a4 b1 b2 b3 b4).mpr
    (k2R_of_condK hk P hP _ _ _ hzw hz1' hz2' hw1' hw2')

end ConwayThrackle.Double
