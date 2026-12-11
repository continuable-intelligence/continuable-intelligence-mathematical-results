import G1AbsStability.CertN5.Cones0
import G1AbsStability.CertN5.Cones1
import G1AbsStability.CertN5.Cones2
import G1AbsStability.CertN5.Cones3
import G1AbsStability.CertN5.Cones4
import G1AbsStability.CertN5.Cones5

set_option autoImplicit false

/-!
# All 360 cones of the certificate N = 5, κ = 107/50

`allCones` concatenates the 36 chunks; `allCones_ok` collects their kernel checks. `sigmaCover`
is the list of the cones' permutations followed by their partners `σ(5 - k)` (the reversed
lists); `cover_ok` is its kernel check: no repetition, every entry a permutation of `0..5`,
length `720`. With `6! = 720` this makes the representatives meet every sign pair
(`Lower.lean`).
-/

namespace G1AbsStability.CertN5

/-- The 360 cone entries. -/
def allCones : List (List ℕ × List ℕ) :=
  cones0 ++ cones1 ++ cones2 ++ cones3 ++ cones4 ++ cones5 ++ cones6 ++ cones7 ++ cones8 ++
    cones9 ++ cones10 ++ cones11 ++ cones12 ++ cones13 ++ cones14 ++ cones15 ++ cones16 ++
    cones17 ++ cones18 ++ cones19 ++ cones20 ++ cones21 ++ cones22 ++ cones23 ++ cones24 ++
    cones25 ++ cones26 ++ cones27 ++ cones28 ++ cones29 ++ cones30 ++ cones31 ++ cones32 ++
    cones33 ++ cones34 ++ cones35

theorem coneCheck_append (a b : List (List ℕ × List ℕ)) :
    coneCheck (a ++ b) = (coneCheck a && coneCheck b) := by
  simp [coneCheck, List.all_append]

theorem coneCheck_append_true {a b : List (List ℕ × List ℕ)} (ha : coneCheck a = true)
    (hb : coneCheck b = true) : coneCheck (a ++ b) = true := by
  rw [coneCheck_append, ha, hb]
  rfl

theorem allCones_ok : coneCheck allCones = true := by
  have h1 := coneCheck_append_true cones0_ok cones1_ok
  have h2 := coneCheck_append_true h1 cones2_ok
  have h3 := coneCheck_append_true h2 cones3_ok
  have h4 := coneCheck_append_true h3 cones4_ok
  have h5 := coneCheck_append_true h4 cones5_ok
  have h6 := coneCheck_append_true h5 cones6_ok
  have h7 := coneCheck_append_true h6 cones7_ok
  have h8 := coneCheck_append_true h7 cones8_ok
  have h9 := coneCheck_append_true h8 cones9_ok
  have h10 := coneCheck_append_true h9 cones10_ok
  have h11 := coneCheck_append_true h10 cones11_ok
  have h12 := coneCheck_append_true h11 cones12_ok
  have h13 := coneCheck_append_true h12 cones13_ok
  have h14 := coneCheck_append_true h13 cones14_ok
  have h15 := coneCheck_append_true h14 cones15_ok
  have h16 := coneCheck_append_true h15 cones16_ok
  have h17 := coneCheck_append_true h16 cones17_ok
  have h18 := coneCheck_append_true h17 cones18_ok
  have h19 := coneCheck_append_true h18 cones19_ok
  have h20 := coneCheck_append_true h19 cones20_ok
  have h21 := coneCheck_append_true h20 cones21_ok
  have h22 := coneCheck_append_true h21 cones22_ok
  have h23 := coneCheck_append_true h22 cones23_ok
  have h24 := coneCheck_append_true h23 cones24_ok
  have h25 := coneCheck_append_true h24 cones25_ok
  have h26 := coneCheck_append_true h25 cones26_ok
  have h27 := coneCheck_append_true h26 cones27_ok
  have h28 := coneCheck_append_true h27 cones28_ok
  have h29 := coneCheck_append_true h28 cones29_ok
  have h30 := coneCheck_append_true h29 cones30_ok
  have h31 := coneCheck_append_true h30 cones31_ok
  have h32 := coneCheck_append_true h31 cones32_ok
  have h33 := coneCheck_append_true h32 cones33_ok
  have h34 := coneCheck_append_true h33 cones34_ok
  have h35 := coneCheck_append_true h34 cones35_ok
  exact h35

/-- The cones' permutations, then their partners. -/
def sigmaCover : List (List ℕ) :=
  allCones.map Prod.fst ++ (allCones.map Prod.fst).map List.reverse

theorem cover_ok :
    (sigmaCover.Nodup ∧ ∀ l ∈ sigmaCover, l.isPerm [0, 1, 2, 3, 4, 5] = true) ∧
      sigmaCover.length = 720 := by
  decide +kernel

end G1AbsStability.CertN5
