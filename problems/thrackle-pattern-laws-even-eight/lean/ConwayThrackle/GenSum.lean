import ConwayThrackle.GenBridge
import ConwayThrackle.RankParitySum

set_option autoImplicit false

/-!
# (K2) modulo 2 on a general graph, and the double sum over two cycles

Cut along an edge `r`. For vertices `z ≠ w` off `r` and edges `e₁ ≠ e₂` at `z`, `f₁ ≠ f₂` at `w`,
condition (K2) read in `ZMod 2`, with the arc indicator in its bilinear form (`between_bz`), is
`Σ_{e ∈ {e₁,e₂}, f ∈ {f₁,f₂}} F(e, z, f, w) = 0` (`K2_mod2`), where
`F(e, z, f, w) = [Indep e f ∧ f meets leg(e,z) ∧ e meets leg(f,w)] + [E(e,z) ≺ E(f,w)]`.

For two cycles `C` (length `p`) and `D` (length `q`) of the graph, the sum of the left-hand
sides over all vertex pairs `(v_k, w_m)` off `r` (`vsum`) equals the sum over all edge pairs
`(a_k, b_m)` of `psi(a_k, b_m)`, the sum of `F` over the legs of `a_k` and of `b_m` attached to
vertices off `r` (`vsum_eq_esum`). For an edge `e ≠ r`, an edge `f ∈ I(r)` and `e ≠ f`,
`psi(e, f) = [Indep e f] + [e meets r at its head y]` (`psi_eq`).
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (bz ind ind_pos ind_neg ind_and ind_congr zmod2_add_self
  ite_cast_bz zmod2_sub nxt nxt_val prv nxt_prv nxt_inj nxt_eq_iff prv_ne_self)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-! ## Basic facts -/

omit [DecidableEq E] [DecidableEq V] in
theorem indep_comm {e f : E} : G.Indep e f ↔ G.Indep f e := by
  unfold DGraph.Indep
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
    exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h4, Ne.symm h3, Ne.symm h5⟩

/-- The vertex `z` is off the edge `r`. -/
def Off (G : DGraph V E) (r : E) (z : V) : Prop := z ≠ G.tl r ∧ z ≠ G.hd r

instance (r : E) : DecidablePred (Off G r) := fun z => by unfold Off; infer_instance

omit [DecidableEq E] [DecidableEq V] in
theorem ne_of_incident_off {r e : E} {z : V} (hez : G.Incident e z) (hz : Off G r z) : e ≠ r := by
  rintro rfl
  rcases hez with h | h
  · exact hz.1 h
  · exact hz.2 h

theorem lab_legEnd (P : Pattern G) (r e : E) (z : V) : lab (legEnd P r e z) = e := by
  unfold legEnd
  split_ifs <;> rfl

omit [DecidableEq E] [DecidableEq V] in
/-- An edge adjacent to `r`, other than `r`, meets `r` at its tail or at its head. -/
theorem adj_cases {r e : E} (her : e ≠ r) (hi : ¬ G.Indep e r) :
    ¬ G.Incident e (G.hd r) → G.Incident e (G.tl r) := by
  intro hy
  by_contra hx
  apply hi
  unfold DGraph.Incident at hx hy
  simp only [not_or] at hx hy
  exact ⟨her, fun h => hx.1 h.symm, fun h => hy.1 h.symm, fun h => hx.2 h.symm,
    fun h => hy.2 h.symm⟩

theorem legEnd_valid (P : Pattern G) {r e : E} {z : V} (hez : G.Incident e z) (hz : Off G r z) :
    Valid G r (legEnd P r e z) := by
  have her := ne_of_incident_off hez hz
  unfold legEnd
  by_cases hi : G.Indep e r
  · rw [if_pos hi]
    split_ifs <;> exact indep_comm.mp hi
  · rw [if_neg hi]
    by_cases hy : G.Incident e (G.hd r)
    · rw [if_pos hy]
      exact ⟨hy, her⟩
    · rw [if_neg hy]
      exact ⟨adj_cases her hi hy, her⟩

/-- The two legs of one edge at different vertices off `r` end at different places. -/
theorem legEnd_ne_same (P : Pattern G) {r e : E} {z w : V} (hez : G.Incident e z)
    (hew : G.Incident e w) (hzw : z ≠ w) (hz : Off G r z) (hw : Off G r w) :
    legEnd P r e z ≠ legEnd P r e w := by
  have her := ne_of_incident_off hez hz
  have key : (z = G.tl e ∧ w = G.hd e) ∨ (z = G.hd e ∧ w = G.tl e) := by
    rcases hez with h | h <;> rcases hew with h' | h'
    · exact absurd (h.trans h'.symm) hzw
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) hzw
  have hi : G.Indep e r := by
    rcases key with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨her, fun x => hz.1 (h.trans x), fun x => hz.2 (h.trans x),
        fun x => hw.1 (h'.trans x), fun x => hw.2 (h'.trans x)⟩
    · exact ⟨her, fun x => hw.1 (h'.trans x), fun x => hw.2 (h'.trans x),
        fun x => hz.1 (h.trans x), fun x => hz.2 (h.trans x)⟩
  unfold legEnd
  rw [if_pos hi, if_pos hi]
  rcases key with ⟨h, h'⟩ | ⟨h, h'⟩
  · have hw' : ¬ w = G.tl e := fun x => hzw (h.trans x.symm)
    by_cases hs : P.sgn e r = 1 <;> simp [h, hw', hs]
  · have hz' : ¬ z = G.tl e := fun x => hzw (x.trans h'.symm)
    by_cases hs : P.sgn e r = 1 <;> simp [h', hz', hs]

theorem legEnd_ne_lab (P : Pattern G) {r e f : E} {z w : V} (hef : e ≠ f) :
    legEnd P r e z ≠ legEnd P r f w := by
  intro h
  apply hef
  have := congrArg lab h
  rwa [lab_legEnd, lab_legEnd] at this

/-- Leg ends at different vertices off `r` are different. -/
theorem legEnd_ne (P : Pattern G) {r e f : E} {z w : V} (hez : G.Incident e z)
    (hfw : G.Incident f w) (hzw : z ≠ w) (hz : Off G r z) (hw : Off G r w) :
    legEnd P r e z ≠ legEnd P r f w := by
  by_cases hef : e = f
  · subst hef
    exact legEnd_ne_same P hez hfw hzw hz hw
  · exact legEnd_ne_lab P hef

omit [DecidableEq E] [DecidableEq V] in
theorem lt_asymm (P : Pattern G) {e f g : E} (h : P.lt e f g = true) : P.lt e g f = false := by
  cases h' : P.lt e g f
  · rfl
  · have := P.lt_trans e f g f h h'
    rw [P.lt_irrefl] at this
    exact absurd this Bool.false_ne_true

omit [DecidableEq E] [DecidableEq V] in
/-- For `f ≠ g` in `I(e)`: `[g <ₑ f] = 1 + [f <ₑ g]` in `ZMod 2`. -/
theorem bz_lt_flip (P : Pattern G) {e f g : E} (hf : G.Indep e f) (hg : G.Indep e g)
    (hfg : f ≠ g) : bz (P.lt e g f) = 1 + bz (P.lt e f g) := by
  rcases P.lt_total e f g hf hg hfg with h | h
  · rw [h, lt_asymm P h]; rfl
  · rw [h, lt_asymm P h]; rfl

/-- An edge `f ∈ I(e)`, `f ≠ r`, meets exactly one of the two legs of `e ∈ I(r)`. -/
theorem meets_one_leg (P : Pattern G) {r e f : E} (hi : G.Indep e r) (hf : G.Indep e f)
    (hfr : f ≠ r) :
    ind (MeetsLeg P r e (G.tl e) f) + ind (MeetsLeg P r e (G.hd e) f) = 1 := by
  have hth := G.tl_ne_hd e
  have h1 : MeetsLeg P r e (G.tl e) f ↔ P.lt e f r = true := by
    simp [MeetsLeg, hi, hth]
  have h2 : MeetsLeg P r e (G.hd e) f ↔ P.lt e r f = true := by
    simp [MeetsLeg, hi, hth.symm]
  rcases P.lt_total e f r hf hi hfr with h | h
  · rw [ind_pos (h1.mpr h), ind_neg (fun x => absurd (h2.mp x) (by simp [lt_asymm P h]))]
    rfl
  · rw [ind_neg (fun x => absurd (h1.mp x) (by simp [lt_asymm P h])), ind_pos (h2.mpr h)]
    rfl

/-- The two legs of `e ∈ I(r)` end on the two sides of `r`. -/
theorem legEnd_pair (P : Pattern G) {r e : E} (hi : G.Indep e r) (g : LegEnd E → ZMod 2) :
    g (legEnd P r e (G.tl e)) + g (legEnd P r e (G.hd e)) = g (.left e) + g (.right e) := by
  have hth : G.hd e ≠ G.tl e := (G.tl_ne_hd e).symm
  unfold legEnd
  rw [if_pos hi, if_pos hi]
  by_cases hs : P.sgn e r = 1
  · simp [hs, hth]
  · simp [hs, hth, add_comm]

/-! ## (K2) modulo 2 -/

/-- The crossing indicator of a pair of legs. -/
def mi (P : Pattern G) (r e : E) (z : V) (f : E) (w : V) : ZMod 2 :=
  ind (G.Indep e f ∧ MeetsLeg P r e z f ∧ MeetsLeg P r f w e)

/-- The order indicator of a pair of legs: `[E(e, z) ≺ E(f, w)]`. -/
def pc (P : Pattern G) (r e : E) (z : V) (f : E) (w : V) : ZMod 2 :=
  bz (prec P r (legEnd P r e z) (legEnd P r f w))

/-- One pair of legs in (K2) modulo 2. -/
def F (P : Pattern G) (r e : E) (z : V) (f : E) (w : V) : ZMod 2 :=
  mi P r e z f w + pc P r e z f w

theorem term_cast (P : Pattern G) (r : E) (z w : V) (e f : E) {εe εf : ℤ}
    (he : εe = 1 ∨ εe = -1) (hf : εf = 1 ∨ εf = -1) :
    ((term P r z w e f εe εf : ℤ) : ZMod 2) = mi P r e z f w := by
  unfold term mi ind
  split_ifs with h
  · rcases P.sgn_unit e f h.1 with hs | hs <;> rcases he with h1 | h1 <;>
      rcases hf with h2 | h2 <;> rw [hs, h1, h2] <;> rfl
  · rfl

omit [DecidableEq E] in
theorem epsIn_unit (e : E) (z : V) : epsIn G e z = 1 ∨ epsIn G e z = -1 := by
  unfold epsIn
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [DecidableEq E] in
theorem epsOut_unit (e : E) (z : V) : epsOut G e z = 1 ∨ epsOut G e z = -1 := by
  unfold epsOut
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **(K2) modulo 2 as a sum over the four pairs of legs** (general graph). -/
theorem K2_mod2 (P : Pattern G) (hK : CondK2 P) {r : E} {z w : V} (hzw : z ≠ w)
    (hz : Off G r z) (hw : Off G r w) {e₁ e₂ f₁ f₂ : E} (he : e₁ ≠ e₂) (he1 : G.Incident e₁ z)
    (he2 : G.Incident e₂ z) (hf : f₁ ≠ f₂) (hf1 : G.Incident f₁ w) (hf2 : G.Incident f₂ w) :
    F P r e₁ z f₁ w + F P r e₁ z f₂ w + F P r e₂ z f₁ w + F P r e₂ z f₂ w = 0 := by
  have h := hK r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ he he1 he2 hf hf1 hf2
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
  rw [Int.cast_sub, Int.cast_add, Int.cast_add, Int.cast_add,
    term_cast P r z w e₁ f₁ (epsIn_unit _ _) (epsIn_unit _ _),
    term_cast P r z w e₁ f₂ (epsIn_unit _ _) (epsOut_unit _ _),
    term_cast P r z w e₂ f₁ (epsOut_unit _ _) (epsIn_unit _ _),
    term_cast P r z w e₂ f₂ (epsOut_unit _ _) (epsOut_unit _ _),
    ite_cast_bz, ite_cast_bz, zmod2_sub] at h2
  have vP1 := legEnd_valid P he1 hz
  have vP2 := legEnd_valid P he2 hz
  have vQ1 := legEnd_valid P hf1 hw
  have vQ2 := legEnd_valid P hf2 hw
  have n12 : legEnd P r e₁ z ≠ legEnd P r e₂ z := legEnd_ne_lab P he
  rw [between_bz P r vQ1 vP1 vP2 (legEnd_ne P hf1 he1 (Ne.symm hzw) hw hz)
      (legEnd_ne P hf1 he2 (Ne.symm hzw) hw hz) n12,
    between_bz P r vQ2 vP1 vP2 (legEnd_ne P hf2 he1 (Ne.symm hzw) hw hz)
      (legEnd_ne P hf2 he2 (Ne.symm hzw) hw hz) n12] at h2
  unfold F pc
  linear_combination h2 + zmod2_add_self (bz (prec P r (legEnd P r e₂ z) (legEnd P r e₁ z)))
    + zmod2_add_self (bz (prec P r (legEnd P r e₁ z) (legEnd P r f₁ w)))
    + zmod2_add_self (bz (prec P r (legEnd P r e₁ z) (legEnd P r f₂ w)))
    + zmod2_add_self (bz (prec P r (legEnd P r e₂ z) (legEnd P r f₁ w)))
    + zmod2_add_self (bz (prec P r (legEnd P r e₂ z) (legEnd P r f₂ w)))

/-! ## Cycles -/

/-- A cycle of length `p` in `G`: distinct vertices `v 0, …, v (p-1)` and edges `a k` joining
`v k` and `v (k + 1 mod p)`, in either direction. -/
structure GCycle (G : DGraph V E) (p : ℕ) where
  /-- The vertices -/
  v : Fin p → V
  /-- The edges -/
  a : Fin p → E
  v_inj : Function.Injective v
  a_ends : ∀ k, (G.tl (a k) = v k ∧ G.hd (a k) = v (nxt k)) ∨
    (G.tl (a k) = v (nxt k) ∧ G.hd (a k) = v k)

variable {p q : ℕ}

theorem prv_nxt (k : Fin p) : prv (nxt k) = k := nxt_inj (nxt_prv (nxt k))

theorem nxt_bijective : Function.Bijective (nxt : Fin p → Fin p) :=
  Finite.injective_iff_bijective.mp (fun _ _ h => nxt_inj h)

theorem nxt_ne_self (hp : 2 ≤ p) (k : Fin p) : nxt k ≠ k := by
  intro h
  have h1 := prv_ne_self hp (nxt k)
  rw [prv_nxt] at h1
  exact h1 h.symm

theorem nxt_nxt_ne (hp : 3 ≤ p) (k : Fin p) : nxt (nxt k) ≠ k := by
  intro h
  have a := nxt_val (nxt k)
  have b := nxt_val k
  have c := congrArg Fin.val h
  have := k.isLt
  have := (nxt k).isLt
  split_ifs at a b <;> omega

namespace GCycle

variable (C : GCycle G p)

omit [DecidableEq E] [DecidableEq V] in
/-- The ends of the edge `a k` are `v k` and `v (k+1)`. -/
theorem incident_iff (k : Fin p) (x : V) :
    G.Incident (C.a k) x ↔ x = C.v k ∨ x = C.v (nxt k) := by
  unfold DGraph.Incident
  rcases C.a_ends k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact or_comm

omit [DecidableEq E] [DecidableEq V] in
theorem inc_v (k : Fin p) : G.Incident (C.a k) (C.v k) := (C.incident_iff k _).mpr (Or.inl rfl)

omit [DecidableEq E] [DecidableEq V] in
theorem inc_prv (k : Fin p) : G.Incident (C.a (prv k)) (C.v k) :=
  (C.incident_iff (prv k) _).mpr (Or.inr (by rw [nxt_prv]))

omit [DecidableEq E] [DecidableEq V] in
theorem inc_vv (k j : Fin p) : G.Incident (C.a k) (C.v j) ↔ j = k ∨ j = nxt k := by
  rw [C.incident_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (C.v_inj h)
    · exact Or.inr (C.v_inj h)
  · rintro (h | h) <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl

omit [DecidableEq E] [DecidableEq V] in
theorem a_inj (hp : 3 ≤ p) {k k' : Fin p} (h : C.a k = C.a k') : k = k' := by
  have h1 := C.inc_v k
  have h2 := (C.incident_iff k _).mpr (Or.inr rfl)
  rw [h, C.inc_vv] at h1 h2
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exfalso
      apply nxt_nxt_ne hp k'
      rw [← h1, h2]
    · exact nxt_inj h2

omit [DecidableEq E] [DecidableEq V] in
theorem a_prv_ne (hp : 3 ≤ p) (k : Fin p) : C.a (prv k) ≠ C.a k :=
  fun h => prv_ne_self (by omega) k (C.a_inj hp h)

omit [DecidableEq E] in
/-- The two edges of the cycle at `v j`. -/
theorem sum_at (hp : 2 ≤ p) (j : Fin p) (g : Fin p → ZMod 2) :
    ∑ k, ind (G.Incident (C.a k) (C.v j)) * g k = g j + g (prv j) := by
  have : ∀ k, ind (G.Incident (C.a k) (C.v j)) = ind (RankParity.Incident k j) := by
    intro k
    apply ind_congr
    rw [C.inc_vv]
    rfl
  simp only [this]
  rw [RankParity.sum_at hp j g, add_comm]

end GCycle

/-! ## Sums over the legs -/

/-- The sum of `g` over the ends of `e` with property `s`. -/
def endsSum (G : DGraph V E) (s : V → Prop) [DecidablePred s] (e : E) (g : V → ZMod 2) :
    ZMod 2 :=
  ind (s (G.tl e)) * g (G.tl e) + ind (s (G.hd e)) * g (G.hd e)

omit [DecidableEq E] [DecidableEq V] in
/-- Regrouping a sum over the vertices of a cycle by its edges. -/
theorem cycle_regroup (C : GCycle G p) (s : V → Prop) [DecidablePred s] (H : E → V → ZMod 2) :
    ∑ k, ind (s (C.v k)) * (H (C.a (prv k)) (C.v k) + H (C.a k) (C.v k)) =
      ∑ k, endsSum G s (C.a k) (H (C.a k)) := by
  have h1 : ∑ k, ind (s (C.v k)) * H (C.a (prv k)) (C.v k) =
      ∑ k, ind (s (C.v (nxt k))) * H (C.a k) (C.v (nxt k)) := by
    rw [← nxt_bijective.sum_comp (fun k => ind (s (C.v k)) * H (C.a (prv k)) (C.v k))]
    simp only [prv_nxt]
  simp only [mul_add, Finset.sum_add_distrib, h1]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold endsSum
  rcases C.a_ends k with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · rw [ht, hh]
    ring
  · rw [ht, hh]

/-- The left-hand sides of (K2) modulo 2 at `(v_k, w_m)`, for the cycle edges at the two
vertices. -/
def phi (P : Pattern G) (r : E) (C : GCycle G p) (D : GCycle G q) (k : Fin p) (m : Fin q) :
    ZMod 2 :=
  F P r (C.a (prv k)) (C.v k) (D.a (prv m)) (D.v m) + F P r (C.a (prv k)) (C.v k) (D.a m) (D.v m)
    + F P r (C.a k) (C.v k) (D.a (prv m)) (D.v m) + F P r (C.a k) (C.v k) (D.a m) (D.v m)

/-- The sum of `F` over the legs of `e` and of `f` attached to vertices off `r`. -/
def psi (P : Pattern G) (r e f : E) : ZMod 2 :=
  endsSum G (Off G r) e (fun z => endsSum G (Off G r) f (fun w => F P r e z f w))

/-- The vertex sum. -/
def vsum (P : Pattern G) (r : E) (C : GCycle G p) (D : GCycle G q) : ZMod 2 :=
  ∑ k, ∑ m, ind (Off G r (C.v k)) * (ind (Off G r (D.v m)) * phi P r C D k m)

/-- **The vertex sum is the edge sum.** -/
theorem vsum_eq_esum (P : Pattern G) (r : E) (C : GCycle G p) (D : GCycle G q) :
    vsum P r C D = ∑ k, ∑ m, psi P r (C.a k) (D.a m) := by
  let J : E → V → ZMod 2 := fun e z =>
    ∑ m, endsSum G (Off G r) (D.a m) (fun w => F P r e z (D.a m) w)
  have inner : ∀ k, ∑ m, ind (Off G r (C.v k)) * (ind (Off G r (D.v m)) * phi P r C D k m)
      = ind (Off G r (C.v k)) * (J (C.a (prv k)) (C.v k) + J (C.a k) (C.v k)) := by
    intro k
    have e1 := cycle_regroup D (Off G r) (fun f w => F P r (C.a (prv k)) (C.v k) f w)
    have e2 := cycle_regroup D (Off G r) (fun f w => F P r (C.a k) (C.v k) f w)
    simp only [J]
    rw [← e1, ← e2, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    unfold phi
    ring
  unfold vsum
  rw [Finset.sum_congr rfl (fun k _ => inner k), cycle_regroup C (Off G r) J]
  apply Finset.sum_congr rfl
  intro k _
  simp only [J, psi, endsSum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-! ## The edge pairs -/

omit [DecidableEq E] in
theorem endsSum_indep {r e : E} (hi : G.Indep e r) (g : V → ZMod 2) :
    endsSum G (Off G r) e g = g (G.tl e) + g (G.hd e) := by
  have h1 : Off G r (G.tl e) := ⟨hi.2.1, hi.2.2.1⟩
  have h2 : Off G r (G.hd e) := ⟨hi.2.2.2.1, hi.2.2.2.2⟩
  unfold endsSum
  rw [ind_pos h1, ind_pos h2, one_mul, one_mul]

omit [DecidableEq E] in
theorem endsSum_self (r : E) (g : V → ZMod 2) : endsSum G (Off G r) r g = 0 := by
  unfold endsSum
  rw [ind_neg (fun h => h.1 rfl), ind_neg (fun h => h.2 rfl)]
  ring

omit [DecidableEq E] in
/-- An edge adjacent to `r`, other than `r`, has exactly one end off `r`. -/
theorem endsSum_adj {r e : E} (her : e ≠ r) (hi : ¬ G.Indep e r) :
    ∃ z₀, G.Incident e z₀ ∧ Off G r z₀ ∧ ∀ g, endsSum G (Off G r) e g = g z₀ := by
  have hnot : ∀ z, ¬ Off G r z ↔ (z = G.tl r ∨ z = G.hd r) := by
    intro z
    unfold Off
    tauto
  by_cases h1 : Off G r (G.tl e)
  · by_cases h2 : Off G r (G.hd e)
    · exact absurd ⟨her, h1.1, h1.2, h2.1, h2.2⟩ hi
    · refine ⟨G.tl e, Or.inl rfl, h1, fun g => ?_⟩
      unfold endsSum
      rw [ind_pos h1, ind_neg h2]
      ring
  · by_cases h2 : Off G r (G.hd e)
    · refine ⟨G.hd e, Or.inr rfl, h2, fun g => ?_⟩
      unfold endsSum
      rw [ind_neg h1, ind_pos h2]
      ring
    · exfalso
      rw [hnot] at h1 h2
      have hth := G.tl_ne_hd e
      have htr := G.tl_ne_hd r
      apply her
      apply G.simple
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hth
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hth

theorem mi_split (P : Pattern G) (r e : E) (z : V) (f : E) (w : V) :
    mi P r e z f w = ind (G.Indep e f) * (ind (MeetsLeg P r e z f) * ind (MeetsLeg P r f w e)) := by
  unfold mi
  rw [ind_and, ind_and]

/-- **The edge pairs.** For `e ≠ r`, `f ∈ I(r)`, `e ≠ f`:
`psi(e, f) = [Indep e f] + [e has the head y of r as an end]`. -/
theorem psi_eq (P : Pattern G) {r e f : E} (hfr : G.Indep f r) (her : e ≠ r) (hef : e ≠ f) :
    psi P r e f = ind (G.Indep e f) + ind (G.Incident e (G.hd r)) := by
  have hrf : G.Indep r f := indep_comm.mp hfr
  -- the sum over the two legs of `f`
  have fsum : ∀ z : V, endsSum G (Off G r) f (fun w => F P r e z f w)
      = ind (G.Indep e f) * (ind (MeetsLeg P r e z f)
          * (ind (MeetsLeg P r f (G.tl f) e) + ind (MeetsLeg P r f (G.hd f) e)))
        + (bz (prec P r (legEnd P r e z) (.left f))
          + bz (prec P r (legEnd P r e z) (.right f))) := by
    intro z
    rw [endsSum_indep hfr]
    unfold F pc
    rw [mi_split, mi_split]
    have := legEnd_pair P hfr (fun Y => bz (prec P r (legEnd P r e z) Y))
    linear_combination this
  have hmf : G.Indep e f →
      ind (MeetsLeg P r f (G.tl f) e) + ind (MeetsLeg P r f (G.hd f) e) = 1 :=
    fun h => meets_one_leg P hfr (indep_comm.mp h) her
  unfold psi
  by_cases hi : G.Indep e r
  · -- two legs of `e`, on the two sides of `r`
    have hre : G.Indep r e := indep_comm.mp hi
    have hy : ¬ G.Incident e (G.hd r) := by
      rintro (h | h)
      · exact hi.2.2.1 h.symm
      · exact hi.2.2.2.2 h.symm
    rw [endsSum_indep hi, fsum, fsum, ind_neg hy]
    have hp := legEnd_pair P hi (fun X => bz (prec P r X (.left f)) + bz (prec P r X (.right f)))
    have horder : bz (prec P r (.left e) (.left f)) + bz (prec P r (.left e) (.right f))
        + (bz (prec P r (.right e) (.left f)) + bz (prec P r (.right e) (.right f))) = 0 := by
      have o1 : prec P r (.left e) (.left f) = P.lt r e f := rfl
      have o2 : prec P r (.left e) (.right f) = true := rfl
      have o3 : prec P r (.right e) (.left f) = false := rfl
      have o4 : prec P r (.right e) (.right f) = P.lt r f e := rfl
      rw [o1, o2, o3, o4, bz_lt_flip P hre hrf hef, RankParity.bz_true, RankParity.bz_false]
      linear_combination zmod2_add_self (bz (P.lt r e f)) + zmod2_add_self 1
    by_cases hI : G.Indep e f
    · have hme := meets_one_leg P hi hI hfr.1
      rw [ind_pos hI]
      linear_combination
        (ind (MeetsLeg P r e (G.tl e) f) + ind (MeetsLeg P r e (G.hd e) f)) * hmf hI
          + hme + hp + horder
    · rw [ind_neg hI]
      linear_combination hp + horder
  · obtain ⟨z₀, -, -, hsum⟩ := endsSum_adj her hi
    have hml : MeetsLeg P r e z₀ f := Or.inl hi
    rw [hsum, fsum, ind_pos hml]
    by_cases hy : G.Incident e (G.hd r)
    · have hle : legEnd P r e z₀ = .cornerY e := by
        unfold legEnd
        rw [if_neg hi, if_pos hy]
      have h1 : prec P r (.cornerY e) (.left f) = false := rfl
      have h2 : prec P r (.cornerY e) (.right f) = true := rfl
      rw [hle, h1, h2, ind_pos hy, RankParity.bz_false, RankParity.bz_true]
      by_cases hI : G.Indep e f
      · rw [ind_pos hI]
        linear_combination hmf hI
      · rw [ind_neg hI]
        ring
    · have hle : legEnd P r e z₀ = .cornerX e := by
        unfold legEnd
        rw [if_neg hi, if_neg hy]
      have h1 : prec P r (.cornerX e) (.left f) = false := rfl
      have h2 : prec P r (.cornerX e) (.right f) = false := rfl
      rw [hle, h1, h2, ind_neg hy, RankParity.bz_false]
      by_cases hI : G.Indep e f
      · rw [ind_pos hI]
        linear_combination hmf hI
      · rw [ind_neg hI]
        ring

end ConwayThrackle.Gen
