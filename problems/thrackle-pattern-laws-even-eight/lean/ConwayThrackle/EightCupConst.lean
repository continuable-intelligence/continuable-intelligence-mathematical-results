import ConwayThrackle.EightFlipWindow

set_option autoImplicit false

/-!
# The cup chord diagram along the stations

**Station-free cup legs** (`cupLegs_cut_free`, `hubLegPair_cut_free`). When along every B-edge the
A-crossings form one block (`Block P xfc_S xfc_T`), a B-crossing of a B-edge lies on the same
side of every station, so the signed meetings of the legs of two cups (`cupLegs`, the class (b)
self invariant of the instance at two vertices of `B`, `selfInv_cut_free`) and the leg terms
of a hub B-edge against a cup (`hubLegPair`) do not depend on the station. No (K) is used.

**The cup diagram on the zigzag class** (`cupDiag`, `cupDiag_cut_free`, `hubPlace_cut_free`).
With `D(x; v, w) = β(B_{v-1}; B_{w-1}; B_v) - β(B_{v-1}; B_w; B_v)` along `A_x` (the signed
interleaving of the cup chords at `b_v` and `b_w`), the cup law `cupRow_zigzag` gives
`s(x) D(x; v, w) = s(y) D(y; v, w)` for cups of one parity, `s = besideLastSgn`; the linking law
`linkRow_zigzag` gives `s(x) β(B_{v-1}; B_t; B_v) = s(y) β(...)` along `A_y` for even `v` and a
hub B-edge `B_t`. Since `s(5) = s(8) = 1`, the stations `A_5` and `A_8` carry one signed cup
diagram and one place of the hub B-edges inside the even cups (`cupDiag_five_eight`,
`hubPlace_five_eight`).

decide sites: none (no `decide` tactic in this module).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv)

variable {m n : ℕ}

section Free

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- On a block of A-crossings along every B-edge, the place of a B-crossing of a B-edge against a
station does not depend on the station. -/
theorem lt_station_free (P : Pattern (eight hm hn)) (hB : Block P xfc_S xfc_T) (x y : Fin m)
    (hx : ¬ AtHub x) (hy : ¬ AtHub y) (a b : Fin n)
    (hab : (eight hm hn).Indep (.inr a) (.inr b)) :
    P.lt (.inr a) (.inl x) (.inr b) = P.lt (.inr a) (.inl y) (.inr b) ∧
      P.lt (.inr a) (.inr b) (.inl x) = P.lt (.inr a) (.inr b) (.inl y) := by
  have ix : (eight hm hn).Indep (.inr a) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have iy : (eight hm hn).Indep (.inr a) (.inl y) := (indep_rl _ _).mpr (fun h => hy h.1)
  exact ⟨block_side P hB ⟨a, rfl⟩ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨b, rfl⟩ ix iy hab Sum.inl_ne_inr
      Sum.inl_ne_inr,
    block_side' P hB ⟨a, rfl⟩ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨b, rfl⟩ ix iy hab Sum.inl_ne_inr
      Sum.inl_ne_inr⟩

/-- **The cup legs are station-free.** On `Block P xfc_S xfc_T`, for two stations `A_x`, `A_y`
off the hub, the signed meetings of the legs of the cups at `b_v` and `b_w` agree. -/
theorem cupLegs_cut_free (P : Pattern (eight hm hn)) (hB : Block P xfc_S xfc_T) (x y : Fin m)
    (hx : ¬ AtHub x) (hy : ¬ AtHub y) (v w : Fin n) :
    cupLegs P x v w = cupLegs P y v w := by
  have k := lt_station_free P hB x y hx hy
  unfold cupLegs
  congr 1
  · congr 1
    · congr 1
      · by_cases h : (eight hm hn).Indep (.inr (prv v)) (.inr (prv w))
        · rw [(k _ _ h).1, (k _ _ (indep_comm.mp h)).1]
        · simp [h]
      · by_cases h : (eight hm hn).Indep (.inr (prv v)) (.inr w)
        · rw [(k _ _ h).1, (k _ _ (indep_comm.mp h)).2]
        · simp [h]
    · by_cases h : (eight hm hn).Indep (.inr v) (.inr (prv w))
      · rw [(k _ _ h).2, (k _ _ (indep_comm.mp h)).1]
      · simp [h]
  · by_cases h : (eight hm hn).Indep (.inr v) (.inr w)
    · rw [(k _ _ h).2, (k _ _ (indep_comm.mp h)).2]
    · simp [h]

/-- **The hub leg terms are station-free.** On `Block P xfc_S xfc_T`, the leg terms of a B-edge
`B_t` against the cup at `b_v` agree along two stations off the hub. -/
theorem hubLegPair_cut_free (P : Pattern (eight hm hn)) (hB : Block P xfc_S xfc_T) (x y : Fin m)
    (hx : ¬ AtHub x) (hy : ¬ AtHub y) (v t : Fin n) :
    hubLegPair P x v t = hubLegPair P y v t := by
  have k := lt_station_free P hB x y hx hy
  unfold hubLegPair hubLegB
  congr 1
  · by_cases h : (eight hm hn).Indep (.inr t) (.inr (prv v))
    · rw [(k _ _ (indep_comm.mp h)).1, (k _ _ h).1, (k _ _ h).2]
    · simp [h]
  · by_cases h : (eight hm hn).Indep (.inr t) (.inr v)
    · rw [(k _ _ (indep_comm.mp h)).2, (k _ _ h).1, (k _ _ h).2]
    · simp [h]

/-- The signed interleaving of the cup chords at `b_v` and `b_w` along `A_x`:
`β(B_{v-1}; B_{w-1}; B_v) - β(B_{v-1}; B_w; B_v)`. -/
def cupDiag (P : Pattern (eight hm hn)) (x : Fin m) (v w : Fin n) : ℤ :=
  beta P (.inl x) (.inr (prv v)) (.inr (prv w)) (.inr v) -
    beta P (.inl x) (.inr (prv v)) (.inr w) (.inr v)

end Free

section Zigzag

theorem zigSgn_eq (v x : Fin 10) :
    zigSgn v x = (if v.val % 2 = 0 then 1 else -1) * besideLastSgn x := rfl

/-- **The constant cup diagram on the zigzag class.**
For every pattern with (K2), the B-block along every
B-edge and the zigzag data, two stations off the hub and two vertices `b_v ≠ b_w` (`v, w ≠ 0`)
of one parity whose cups have four different edges: `s(x) D(x; v, w) = s(y) D(y; v, w)`. -/
theorem cupDiag_cut_free (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_S xfc_T) (hZ : ZigClass P) (x y : Fin 10)
    (hx : ¬ AtHub x) (hy : ¬ AtHub y) (v w : Fin 10) (hv : v.val ≠ 0) (hw : w.val ≠ 0)
    (hvw : v ≠ w) (hvp : v ≠ prv w) (hwp : w ≠ prv v) (hpar : v.val % 2 = w.val % 2) :
    besideLastSgn x * cupDiag P x v w = besideLastSgn y * cupDiag P y v w := by
  have ex := cupRow_zigzag P hK hZ x hx v w hv hw hvw hvp hwp
  have ey := cupRow_zigzag P hK hZ y hy v w hv hw hvw hvp hwp
  rw [if_pos hpar] at ex ey
  have c := cupLegs_cut_free P hB x y hx hy v w
  rw [ex, ey, zigSgn_eq, zigSgn_eq] at c
  unfold cupDiag
  by_cases h : v.val % 2 = 0
  · rw [if_pos h] at c
    linarith
  · rw [if_neg h] at c
    linarith

/-- **The place of a hub B-edge inside an even cup, on the zigzag class.** For every block pattern
with (K2), the doubled pentagram on `A` and the zigzag data, two stations off the hub, an even
`v ≠ 0` and a hub B-edge `B_t ∉ {B_{v-1}, B_v}`: `s(x) β(B_{v-1}; B_t; B_v)` along `A_x` equals
the same along `A_y`. -/
theorem hubPlace_cut_free (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S) (hB' : Block P xfc_S xfc_T)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hZ : ZigClass P) (x y : Fin 10) (hx : ¬ AtHub x) (hy : ¬ AtHub y) (v : Fin 10)
    (hv : v.val ≠ 0) (hev : v.val % 2 = 0) (t : Fin 10) (ht : AtHub t) (htp : t ≠ prv v)
    (htv : t ≠ v) :
    besideLastSgn x * beta P (.inl x) (.inr (prv v)) (.inr t) (.inr v) =
      besideLastSgn y * beta P (.inl y) (.inr (prv v)) (.inr t) (.inr v) := by
  have ex := linkRow_zigzag P hK hB hl hZ x hx v hv t ht htp htv
  have ey := linkRow_zigzag P hK hB hl hZ y hy v hv t ht htp htv
  rw [if_pos hev] at ex ey
  rw [hubLegPair_cut_free P hB' x y hx hy v t] at ex
  linarith

theorem five_off_hub : ¬ AtHub (⟨5, by norm_num⟩ : Fin 10) := by
  unfold AtHub
  simp [RankParity.nxt_val]

theorem eight_off_hub : ¬ AtHub (⟨8, by norm_num⟩ : Fin 10) := by
  unfold AtHub
  simp [RankParity.nxt_val]

/-- **The stations `A_5` and `A_8` carry one signed cup diagram** (`s(5) = s(8) = 1`). -/
theorem cupDiag_five_eight (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_S xfc_T) (hZ : ZigClass P) (v w : Fin 10)
    (hv : v.val ≠ 0) (hw : w.val ≠ 0) (hvw : v ≠ w) (hvp : v ≠ prv w) (hwp : w ≠ prv v)
    (hpar : v.val % 2 = w.val % 2) :
    cupDiag P ⟨5, by norm_num⟩ v w = cupDiag P ⟨8, by norm_num⟩ v w := by
  have h := cupDiag_cut_free P hK hB hZ _ _ five_off_hub eight_off_hub v w hv hw hvw hvp hwp
    hpar
  have s5 : besideLastSgn ⟨5, by norm_num⟩ = 1 := rfl
  have s8 : besideLastSgn ⟨8, by norm_num⟩ = 1 := rfl
  rw [s5, s8, one_mul, one_mul] at h
  exact h

/-- **The stations `A_5` and `A_8` place the hub B-edges alike inside the even cups.** -/
theorem hubPlace_five_eight
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S) (hB' : Block P xfc_S xfc_T)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hZ : ZigClass P) (v : Fin 10) (hv : v.val ≠ 0) (hev : v.val % 2 = 0) (t : Fin 10)
    (ht : AtHub t) (htp : t ≠ prv v) (htv : t ≠ v) :
    beta P (.inl ⟨5, by norm_num⟩) (.inr (prv v)) (.inr t) (.inr v) =
      beta P (.inl ⟨8, by norm_num⟩) (.inr (prv v)) (.inr t) (.inr v) := by
  have h := hubPlace_cut_free P hK hB hB' hl hZ _ _ five_off_hub eight_off_hub v hv hev t ht
    htp htv
  have s5 : besideLastSgn ⟨5, by norm_num⟩ = 1 := rfl
  have s8 : besideLastSgn ⟨8, by norm_num⟩ = 1 := rfl
  rw [s5, s8, one_mul, one_mul] at h
  exact h

end Zigzag

end ConwayThrackle.Gen.EightHub
