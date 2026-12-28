import ConwayThrackle.EightPentaStation
import ConwayThrackle.GenDoubleSanity
import ConwayThrackle.GenRestrict

set_option autoImplicit false

/-!
# The linking law at the hub: its content beyond the cup law, and a model of the B side

Cut the figure-eight `C_m ∨ C_n` along a station `A_x` off the hub.

* **Exchange and hub split** (`cupLegs_swap`, `cupLegs_hub_split`). The signed meetings of two
  cups change sign when the two cups are exchanged, and the cup at the hub vertex is the sum of
  the leg terms of the two hub B-edges, `cupLegs(0, v) = L_{n-1}(v) + L_0(v)`. Every `m, n ≥ 3`.
* **The two halves of the linking law** (`hubLinkSum`, `hubLink_halves`). On `C₁₀ ∨ C₁₀` with
  (K2) and the signs of the zigzag class, the cup law at `(b_v, a₀)` says that the left side of
  the linking law at `B₉` equals the one at `B₀`, for every `v ≠ 0`: beyond the cup law the
  linking law is its half at `B₀`.
* **Symmetric cuts** (`SymCut`, `hubLegPair_odd_symCut`). When the crossing of any two
  independent B-edges lies on cups of one parity, the hub legs meet no cup at an odd vertex.
* **Both directions on models of the B side.** The doubled-pentagram station with the hub at an
  even vertex meets the cup law and fails the linking law at `(B₀, b₆)` (`penta_hubLink_ne`).
  With the hub at an odd vertex of the doubled pentagram (`oddC10`, the pull-back of `P10`
  along the rotation of `C₁₀`, a (K)-pattern by `oddC10_condK`), the region bits
  `[B_b <_{B_a} A_x] = [a odd]` and the station order of `pentaPos` on the shifted labels meet
  the cup law at every pair of B-vertices (`odd_cupLaw`) and the linking law at both hub
  B-edges and every vertex (`odd_hubLink`), with symmetric cuts (`odd_symCut`): the hub legs
  meet no B-edge and the hub chord lies at the end of the station order (`oddHub_model`).

decide sites (fixed objects of size `10`): `nxt_inj_ten` (the rotation of `C₁₀` is injective),
`epsIn_hub_ten` (the signs `ε_in(B_t, a₀)` of the hub B-edges), `odd_cupLaw_model` and
`odd_hubLink_model` (one check per sign of the station), and in `penta_hubLink_ne`,
`hubLink_halves`, `odd_hubLink` single values of size `10` (independence, `prv`, signs and region
bits of `P10`).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv)

variable {m n : ℕ}

section Split

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- One leg term with the two edges exchanged is the negative leg term. -/
theorem legPair_swap (P : Pattern (eight hm hn)) (a b : Fin m ⊕ Fin n) (c d : Bool) :
    (if (eight hm hn).Indep b a ∧ d = true ∧ c = true then P.sgn b a else 0 : ℤ) =
      -(if (eight hm hn).Indep a b ∧ c = true ∧ d = true then P.sgn a b else 0) := by
  by_cases h : (eight hm hn).Indep a b
  · have h' : (eight hm hn).Indep b a := Gen.indep_comm.mp h
    rw [P.sgn_anti a b h]
    by_cases hc : c = true <;> by_cases hd : d = true <;> simp [h, h', hc, hd]
  · have h' : ¬ (eight hm hn).Indep b a := fun k => h (Gen.indep_comm.mp k)
    simp [h, h']

/-- **Exchanging the two cups negates their signed meetings.** -/
theorem cupLegs_swap (P : Pattern (eight hm hn)) (x : Fin m) (v w : Fin n) :
    cupLegs P x w v = -cupLegs P x v w := by
  unfold cupLegs
  rw [legPair_swap P (.inr (prv v)) (.inr (prv w)), legPair_swap P (.inr v) (.inr (prv w)),
    legPair_swap P (.inr (prv v)) (.inr w), legPair_swap P (.inr v) (.inr w)]
  ring

end Split

/-- **The hub cup splits into the leg terms of the two hub B-edges**: the signed meetings of the
cup at the hub vertex with the cup at `b_v` are the leg terms of `B_{n-1}` plus those of
`B₀`. -/
theorem cupLegs_hub_split (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (v : Fin n) :
    cupLegs P x ⟨0, by omega⟩ v =
      hubLegPair P x v (prv ⟨0, by omega⟩) + hubLegPair P x v ⟨0, by omega⟩ := by
  have h9 : (prv (⟨0, by omega⟩ : Fin n)).val ≠ 0 := by
    rw [RankParity.prv_val, if_pos rfl]
    omega
  have e9 : ∀ s : Fin n, hubLegB P x (prv ⟨0, by omega⟩) s =
      P.lt (.inr (prv ⟨0, by omega⟩)) (.inl x) (.inr s) := fun _ => if_neg h9
  have e0 : ∀ s : Fin n, hubLegB P x ⟨0, by omega⟩ s =
      P.lt (.inr ⟨0, by omega⟩) (.inr s) (.inl x) := fun _ => if_pos rfl
  unfold cupLegs hubLegPair
  simp only [e9, e0]
  ring

section Ten

/-- The left side of the linking law of the zigzag class at the hub B-edge `B_t` and the
vertex `b_v`. -/
def hubLinkSum (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x t v : Fin 10) : ℤ :=
  epsIn (eight (m := 10) (n := 10) (by norm_num) (by norm_num)) (.inr t)
      (.inl ⟨0, by norm_num⟩) * hubLegPair P x v t +
    (if v.val % 2 = 0 then
      besideLastSgn x * beta P (.inl x) (.inr (prv v)) (.inr t) (.inr v) else 0)

/-- On the zigzag class every pattern meets the linking law (`linkRow_zigzag`). -/
theorem hubLinkSum_zigzag (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hZ : ZigClass P) (x : Fin 10) (hx : ¬ AtHub x) (v : Fin 10) (hv : v.val ≠ 0)
    (t : Fin 10) (ht : AtHub t) (htp : t ≠ prv v) (htv : t ≠ v) :
    hubLinkSum P x t v = 0 :=
  linkRow_zigzag P hK hB hl hZ x hx v hv t ht htp htv

/-- The signs `ε_in(B₀, a₀) = -1` and `ε_in(B₉, a₀) = 1` (one fixed object, evaluated by
`decide`). -/
theorem epsIn_hub_ten :
    epsIn (eight (m := 10) (n := 10) (by norm_num) (by norm_num)) (.inr 0)
        (.inl ⟨0, by norm_num⟩) = -1 ∧
      epsIn (eight (m := 10) (n := 10) (by norm_num) (by norm_num)) (.inr 9)
        (.inl ⟨0, by norm_num⟩) = 1 := by
  decide

/-- **The two halves of the linking law.** Under (K2) and the signs of the zigzag class, the cup
law at the pair `(b_v, a₀)` makes the left side of the linking law at `B₉` equal to the one at
`B₀`, for every vertex `b_v ≠ a₀`. -/
theorem hubLink_halves (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hS : ∀ v x : Fin 10, ¬ AtHub x → P.sgn (.inr v) (.inl x) = zigSgn v x)
    (x : Fin 10) (hx : ¬ AtHub x) (v : Fin 10) (hv : v ≠ 0) :
    hubLinkSum P x 9 v = hubLinkSum P x 0 v := by
  have halt : ∀ u : Fin 10, P.sgn (.inr (prv u)) (.inl x) = -P.sgn (.inr u) (.inl x) := by
    intro u
    rw [hS _ _ hx, hS _ _ hx, (zig_side x u hx).1]
  have c := cupLegs_alt (by norm_num) (by norm_num) P hK x hx halt v 0 hv
  have sp := cupLegs_hub_split (by norm_num) (by norm_num) P x v
  have z0 : (⟨0, by norm_num⟩ : Fin 10) = 0 := rfl
  have p0 : prv (0 : Fin 10) = 9 := by decide
  rw [z0, p0] at sp
  rw [cupLegs_swap, sp] at c
  unfold cupDiag at c
  rw [p0, hS _ _ hx, hS _ _ hx] at c
  obtain ⟨e0, e9⟩ := epsIn_hub_ten
  unfold hubLinkSum
  rw [e0, e9]
  have zz : zigSgn 0 x = besideLastSgn x := (zig_side x 0 hx).2.2.2 rfl
  by_cases hev : v.val % 2 = 0
  · have zv : zigSgn v x = besideLastSgn x := (zig_side x v hx).2.2.2 hev
    rw [zv, zz, if_pos rfl] at c
    rw [if_pos hev, if_pos hev]
    linear_combination (-1 : ℤ) * c
  · have zv : zigSgn v x = -besideLastSgn x := by
      unfold zigSgn
      rw [if_neg hev]
      ring
    have ne : -besideLastSgn x ≠ besideLastSgn x := by
      rcases besideLastSgn_unit x hx with h | h <;> rw [h] <;> norm_num
    rw [zv, zz, if_neg ne] at c
    rw [if_neg hev, if_neg hev]
    linear_combination (-1 : ℤ) * c

/-- **Symmetric cuts** at the station `A_x`: the crossing of two independent B-edges lies on
cups of one parity, `[B_b <_{B_a} A_x] + [a odd] = [B_a <_{B_b} A_x] + [b odd]` mod `2`. -/
def SymCut (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (x : Fin 10) :
    Prop :=
  ∀ a b : Fin 10, RankParity.Indep a b →
    xor (P.lt (.inr a) (.inr b) (.inl x)) (decide (a.val % 2 = 1)) =
      xor (P.lt (.inr b) (.inr a) (.inl x)) (decide (b.val % 2 = 1))

/-- **With symmetric cuts the hub legs meet no cup at an odd vertex.** -/
theorem hubLegPair_odd_symCut
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (x : Fin 10)
    (hx : ¬ AtHub x) (hC : SymCut P x) (v t : Fin 10) (hv : v.val % 2 = 1)
    (ht : t.val = 0 ∨ t.val = 9) : hubLegPair P x v t = 0 := by
  have pv : (prv v).val % 2 = 0 := by
    rw [RankParity.prv_val]
    split_ifs with h <;> omega
  have dpv : decide ((prv v).val % 2 = 1) = false := by simp [pv]
  have dv : decide (v.val % 2 = 1) = true := by simp [hv]
  have dt : decide (t.val % 2 = 1) = decide (t.val ≠ 0) := by
    rcases ht with h | h <;> simp [h]
  have tz : decide (t.val = 0) = !decide (t.val ≠ 0) := by simp
  unfold hubLegPair hubLegB
  have T1 : (if (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr t)
        (.inr (prv v)) ∧
        (if t.val = 0 then P.lt (.inr t) (.inr (prv v)) (.inl x)
          else P.lt (.inr t) (.inl x) (.inr (prv v))) = true ∧
        P.lt (.inr (prv v)) (.inl x) (.inr t) = true
      then P.sgn (.inr t) (.inr (prv v)) else 0) = 0 := by
    rw [if_neg]
    rintro ⟨i, h1, h2⟩
    have i' := (indep_rr t (prv v)).mp i
    have j := Gen.indep_comm.mp i
    have s := hC t (prv v) i'
    have f1 := lt_flipB P x hx t (prv v) i
    have f2 := lt_flipB P x hx (prv v) t j
    rw [dpv, dt] at s
    by_cases h0 : t.val = 0
    · rw [if_pos h0] at h1
      simp only [h0, ne_eq, not_true_eq_false, decide_false] at s
      cases a1 : P.lt (.inr t) (.inr (prv v)) (.inl x) <;>
        cases a2 : P.lt (.inr (prv v)) (.inr t) (.inl x) <;> simp_all
    · rw [if_neg h0] at h1
      simp only [h0, ne_eq, not_false_eq_true, decide_true] at s
      cases a1 : P.lt (.inr t) (.inr (prv v)) (.inl x) <;>
        cases a2 : P.lt (.inr (prv v)) (.inr t) (.inl x) <;> simp_all
  have T2 : (if (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr t) (.inr v) ∧
        (if t.val = 0 then P.lt (.inr t) (.inr v) (.inl x)
          else P.lt (.inr t) (.inl x) (.inr v)) = true ∧
        P.lt (.inr v) (.inr t) (.inl x) = true
      then P.sgn (.inr t) (.inr v) else 0) = 0 := by
    rw [if_neg]
    rintro ⟨i, h1, h2⟩
    have i' := (indep_rr t v).mp i
    have s := hC t v i'
    have f1 := lt_flipB P x hx t v i
    rw [dv, dt] at s
    by_cases h0 : t.val = 0
    · rw [if_pos h0] at h1
      simp only [h0, ne_eq, not_true_eq_false, decide_false] at s
      cases a1 : P.lt (.inr t) (.inr v) (.inl x) <;>
        cases a2 : P.lt (.inr v) (.inr t) (.inl x) <;> simp_all
    · rw [if_neg h0] at h1
      simp only [h0, ne_eq, not_false_eq_true, decide_true] at s
      cases a1 : P.lt (.inr t) (.inr v) (.inl x) <;>
        cases a2 : P.lt (.inr v) (.inr t) (.inl x) <;> simp_all
  rw [T1, T2, add_zero]

/-- **The station of the hub at an even vertex fails the linking law**: on the doubled-pentagram
station the legs of `B₀` meet both legs of the cup at `b₆` with sign `+1`, while the cup law
holds there at every pair (`penta_cupLaw`). -/
theorem penta_hubLink_ne (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hx : ¬ AtHub x) (hP : PentaStation P x) : hubLinkSum P x 0 6 ≠ 0 := by
  have i05 : RankParity.Indep (0 : Fin 10) 5 := by decide
  have i06 : RankParity.Indep (0 : Fin 10) 6 := by decide
  have i60 : RankParity.Indep (6 : Fin 10) 0 := by decide
  have i50 : RankParity.Indep (5 : Fin 10) 0 := by decide
  have p6 : prv (6 : Fin 10) = 5 := by decide
  have s05 : EvenTouch.P10.sgn 0 5 = 1 := by decide
  have s06 : EvenTouch.P10.sgn 0 6 = 1 := by decide
  have t0 : pentaTau 0 = true := by decide
  have t6 : pentaTau 6 = true := by decide
  have l50 : P.lt (.inr 5) (.inl x) (.inr 0) = true := by
    rw [lt_cut_tau P x hx hP.2.1 5 0 i50]
    decide
  have hlp : hubLegPair P x 6 0 = 2 := by
    unfold hubLegPair hubLegB
    have h0 : (0 : Fin 10).val = 0 := rfl
    rw [p6, if_pos h0, if_pos h0, hP.2.1 0 5 i05, hP.2.1 0 6 i06, hP.2.1 6 0 i60, l50, t0, t6,
      if_pos ⟨(indep_rr 0 5).mpr i05, rfl, rfl⟩, if_pos ⟨(indep_rr 0 6).mpr i06, rfl, rfl⟩,
      hP.1 0 5 i05, hP.1 0 6 i06, s05, s06]
    norm_num
  have c6 : (6 : Fin 10).val % 2 = 0 := by decide
  unfold hubLinkSum
  rw [epsIn_hub_ten.1, hlp, if_pos c6]
  have hb := beta_range P (.inl x) (.inr (prv 6)) (.inr 0) (.inr 6)
  rcases besideLastSgn_unit x hx with h | h <;> rcases hb with b | b | b <;> rw [h, b] <;>
    norm_num

end Ten

section OddHub

/-- The rotation `k ↦ k + 1` of `C₁₀` is injective (one fixed object, evaluated by
`decide`). -/
theorem nxt_inj_ten : ∀ a b : Fin 10, nxt a = nxt b → a = b := by
  decide

/-- The rotation `k ↦ k + 1` of `C₁₀` as an embedding of the cycle into itself. -/
def rotTen : DEmb (cycleGraph 10 (by norm_num)) (cycleGraph 10 (by norm_num)) where
  fv := nxt
  fe := nxt
  fv_inj a b h := nxt_inj_ten a b h
  fe_inj a b h := nxt_inj_ten a b h
  tl_map _ := rfl
  hd_map _ := rfl

/-- **The doubled pentagram with the hub at an odd vertex**: the pull-back of `P10` along the
rotation of `C₁₀`, so that `B_a` is the edge `a + 1` of `P10`. -/
def oddC10 : Pattern (cycleGraph 10 (by norm_num)) :=
  rotTen.comap (ofN1 (by norm_num) EvenTouch.P10)

/-- The rotated doubled pentagram satisfies (K). -/
theorem oddC10_condK : CondK oddC10 :=
  rotTen.condK_comap _ ((condK_ofN1 _).mpr Double.dbl_pentagram_condK)

/-- The region bit of the odd-hub station: `[B_b <_{B_a} A_x] = [a odd]`. -/
def oddTau (a : Fin 10) : Bool := decide (a.val % 2 = 1)

/-- The station order of the odd-hub station: the order `pentaLt` on the labels shifted by
one. -/
def oddLt (c : ℤ) (s u : Fin 10) : Bool := pentaLt c (nxt s) (nxt u)

/-- `β` along an odd-hub station of orientation `c`. -/
def oddBeta (c : ℤ) (a b d : Fin 10) : ℤ :=
  (if oddLt c a b = true ∧ oddLt c b d = true then 1 else 0) -
    (if oddLt c d b = true ∧ oddLt c b a = true then 1 else 0)

/-- The signed interleaving of the chords of the cups at `b_v`, `b_w` along an odd-hub station. -/
def oddDiag (c : ℤ) (v w : Fin 10) : ℤ :=
  oddBeta c (prv v) (prv w) v - oddBeta c (prv v) w v

/-- The B-signs of the odd-hub station, those of `oddC10`. -/
def oddSgn (a b : Fin 10) : ℤ := EvenTouch.P10.sgn (nxt a) (nxt b)

theorem oddC10_sgn (a b : Fin 10) : oddC10.sgn a b = oddSgn a b := rfl

/-- One leg term of two cups on the odd-hub station. -/
def oddTerm (a b : Fin 10) (p q : Bool) : ℤ :=
  if RankParity.Indep a b ∧ cond p (oddTau a) (!oddTau a) = true ∧
      cond q (oddTau b) (!oddTau b) = true then oddSgn a b else 0

/-- The meetings of the cups at `b_v` and `b_w` on the odd-hub station. -/
def oddCupLegs (v w : Fin 10) : ℤ :=
  oddTerm (prv v) (prv w) false false + oddTerm (prv v) w false true +
    oddTerm v (prv w) true false + oddTerm v w true true

/-- The leg terms of a hub B-edge `B_t` against the cup at `b_v` on the odd-hub station. -/
def oddHubPair (v t : Fin 10) : ℤ :=
  (if RankParity.Indep t (prv v) ∧ (if t.val = 0 then oddTau t else !oddTau t) = true ∧
        (!oddTau (prv v)) = true then oddSgn t (prv v) else 0) +
    (if RankParity.Indep t v ∧ (if t.val = 0 then oddTau t else !oddTau t) = true ∧
        oddTau v = true then oddSgn t v else 0)

/-- **The cup law on the odd-hub station** (one fixed object per sign, evaluated by `decide`). -/
theorem odd_cupLaw_model (c : ℤ) (hc : c = 1 ∨ c = -1) :
    ∀ v w : Fin 10, v ≠ w → oddCupLegs v w =
      if v.val % 2 = w.val % 2 then
        ((if v.val % 2 = 0 then 1 else -1) * (-c)) * oddDiag c v w else 0 := by
  rcases hc with rfl | rfl
  · decide +kernel
  · decide +kernel

/-- **The linking law on the odd-hub station** (one fixed object per sign, evaluated by
`decide`). -/
theorem odd_hubLink_model (c : ℤ) (hc : c = 1 ∨ c = -1) :
    ∀ t v : Fin 10, (t.val = 0 ∨ t.val = 9) →
      (if t.val = 0 then -1 else 1) * oddHubPair v t +
        (if v.val % 2 = 0 then (-c) * oddBeta c (prv v) t v else 0) = 0 := by
  rcases hc with rfl | rfl
  · decide +kernel
  · decide +kernel

/-- **The model of the B side with the hub at an odd vertex.** A (K)-pattern on `C₁₀`, region
bits with symmetric cuts, and a station order of either orientation that meet the cup law at
every pair of B-vertices and the linking law at both hub B-edges and every vertex. -/
theorem oddHub_model :
    CondK oddC10 ∧ (∀ a b : Fin 10, oddC10.sgn a b = oddSgn a b) ∧
    (∀ a b : Fin 10, xor (oddTau a) (decide (a.val % 2 = 1)) =
      xor (oddTau b) (decide (b.val % 2 = 1))) ∧
    (∀ c : ℤ, (c = 1 ∨ c = -1) → ∀ v w : Fin 10, v ≠ w → oddCupLegs v w =
      if v.val % 2 = w.val % 2 then
        ((if v.val % 2 = 0 then 1 else -1) * (-c)) * oddDiag c v w else 0) ∧
    (∀ c : ℤ, (c = 1 ∨ c = -1) → ∀ t v : Fin 10, (t.val = 0 ∨ t.val = 9) →
      (if t.val = 0 then -1 else 1) * oddHubPair v t +
        (if v.val % 2 = 0 then (-c) * oddBeta c (prv v) t v else 0) = 0) :=
  ⟨oddC10_condK, oddC10_sgn, fun a b => by simp [oddTau], odd_cupLaw_model, odd_hubLink_model⟩

/-- **The odd-hub station** along the cut `A_x`: the B-signs of `oddC10`, the region bits
`[B_b <_{B_a} A_x] = [a odd]` and the station order `oddLt` of orientation `-s(x)`. -/
def OddStation (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) : Prop :=
  (∀ a b : Fin 10, RankParity.Indep a b → P.sgn (.inr a) (.inr b) = oddSgn a b) ∧
  (∀ a b : Fin 10, RankParity.Indep a b → P.lt (.inr a) (.inr b) (.inl x) = oddTau a) ∧
  (∀ s u : Fin 10, P.lt (.inl x) (.inr s) (.inr u) = oddLt (-besideLastSgn x) s u)

theorem lt_cut_odd (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hx : ¬ AtHub x)
    (hτ : ∀ a b : Fin 10, RankParity.Indep a b → P.lt (.inr a) (.inr b) (.inl x) = oddTau a)
    (a b : Fin 10) (i : RankParity.Indep a b) :
    P.lt (.inr a) (.inl x) (.inr b) = !oddTau a := by
  have e := lt_flipB P x hx a b ((indep_rr a b).mpr i)
  rw [hτ a b i] at e
  rw [e, Bool.not_not]

theorem legTerm_odd (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hx : ¬ AtHub x) (hP : OddStation P x) (a b : Fin 10) (p q : Bool) :
    cupLegTerm P x a b p q = oddTerm a b p q := by
  unfold cupLegTerm oddTerm
  by_cases i : RankParity.Indep a b
  · have gi : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr a) (.inr b) :=
      (indep_rr a b).mpr i
    have j : RankParity.Indep b a := (indep_rr b a).mp (Gen.indep_comm.mp gi)
    rw [hP.2.1 a b i, hP.2.1 b a j, lt_cut_odd P x hx hP.2.1 a b i,
      lt_cut_odd P x hx hP.2.1 b a j, hP.1 a b i]
    simp only [gi, i, true_and]
  · have gi : ¬ (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr a) (.inr b) :=
      fun k => i ((indep_rr a b).mp k)
    simp [i, gi]

theorem cupDiag_odd (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hP : OddStation P x) (v w : Fin 10) :
    cupDiag P x v w = oddDiag (-besideLastSgn x) v w := by
  unfold cupDiag beta oddDiag oddBeta
  simp only [hP.2.2]

theorem neg_besideLastSgn_unit (x : Fin 10) (hx : ¬ AtHub x) :
    -besideLastSgn x = 1 ∨ -besideLastSgn x = -1 := by
  rcases besideLastSgn_unit x hx with h | h <;> rw [h] <;> norm_num

/-- **The cup law holds on the odd-hub station**: along every station off the hub and for every
pair of vertices `b_v ≠ b_w` of `B`, the hub included, the conclusion of `cupLegs_alt` on the
zigzag class. -/
theorem odd_cupLaw (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hx : ¬ AtHub x) (hP : OddStation P x) (v w : Fin 10) (hvw : v ≠ w) :
    cupLegs P x v w = if v.val % 2 = w.val % 2 then zigSgn v x * cupDiag P x v w else 0 := by
  have md := odd_cupLaw_model _ (neg_besideLastSgn_unit x hx) v w hvw
  unfold oddCupLegs at md
  rw [cupLegs_cupLegTerm, legTerm_odd P x hx hP, legTerm_odd P x hx hP,
    legTerm_odd P x hx hP, legTerm_odd P x hx hP, cupDiag_odd P x hP, md, neg_neg]
  rfl

theorem hubLegPair_odd (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hx : ¬ AtHub x) (hP : OddStation P x) (v t : Fin 10) :
    hubLegPair P x v t = oddHubPair v t := by
  unfold hubLegPair hubLegB oddHubPair
  congr 1
  · by_cases i : RankParity.Indep t (prv v)
    · have gi : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr t)
          (.inr (prv v)) := (indep_rr t (prv v)).mpr i
      have j : RankParity.Indep (prv v) t := (indep_rr (prv v) t).mp (Gen.indep_comm.mp gi)
      rw [hP.2.1 t (prv v) i, lt_cut_odd P x hx hP.2.1 t (prv v) i,
        lt_cut_odd P x hx hP.2.1 (prv v) t j, hP.1 t (prv v) i]
      simp only [gi, i, true_and]
    · have gi : ¬ (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr t)
          (.inr (prv v)) := fun k => i ((indep_rr t (prv v)).mp k)
      simp [i, gi]
  · by_cases i : RankParity.Indep t v
    · have gi : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr t)
          (.inr v) := (indep_rr t v).mpr i
      have j : RankParity.Indep v t := (indep_rr v t).mp (Gen.indep_comm.mp gi)
      rw [hP.2.1 t v i, lt_cut_odd P x hx hP.2.1 t v i, hP.2.1 v t j, hP.1 t v i]
      simp only [gi, i, true_and]
    · have gi : ¬ (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr t)
          (.inr v) := fun k => i ((indep_rr t v).mp k)
      simp [i, gi]

/-- **The linking law holds on the odd-hub station**, at both hub B-edges and every vertex. -/
theorem odd_hubLink (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hx : ¬ AtHub x) (hP : OddStation P x) (t v : Fin 10)
    (ht : t.val = 0 ∨ t.val = 9) : hubLinkSum P x t v = 0 := by
  have md := odd_hubLink_model _ (neg_besideLastSgn_unit x hx) t v ht
  have eps : epsIn (eight (m := 10) (n := 10) (by norm_num) (by norm_num)) (.inr t)
      (.inl ⟨0, by norm_num⟩) = if t.val = 0 then -1 else 1 := by
    rcases ht with h | h
    · have e : t = 0 := Fin.ext h
      subst e
      decide
    · have e : t = 9 := Fin.ext h
      subst e
      decide
  have bb : beta P (.inl x) (.inr (prv v)) (.inr t) (.inr v) =
      oddBeta (-besideLastSgn x) (prv v) t v := by
    unfold beta oddBeta
    simp only [hP.2.2]
  unfold hubLinkSum
  rw [eps, hubLegPair_odd P x hx hP v t, bb]
  rw [neg_neg] at md
  exact md

/-- The odd-hub station has symmetric cuts. -/
theorem odd_symCut (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hP : OddStation P x) : SymCut P x := by
  intro a b i
  have j : RankParity.Indep b a := (RankParity.indep_comm a b).mp i
  rw [hP.2.1 a b i, hP.2.1 b a j]
  simp [oddTau]

end OddHub

end ConwayThrackle.Gen.EightHub
