import G1AbsExact.Family.Cones0
import G1AbsExact.Family.Cones1
import G1AbsExact.Family.Cones2
import G1AbsExact.Family.Cones3
import G1AbsExact.Family.Cones4
import G1AbsExact.Family.Cones5

set_option autoImplicit false

/-!
# All 360 cones of the family certificate

`fallCones` concatenates the 36 chunks; `fallCones_ok` collects their kernel checks.
-/

namespace G1AbsExact.Family

/-- The 360 cone entries. -/
def fallCones : List (List ℕ × List ℕ × List ℕ) :=
  fcones0 ++ fcones1 ++ fcones2 ++ fcones3 ++ fcones4 ++ fcones5 ++ fcones6 ++ fcones7 ++
    fcones8 ++ fcones9 ++ fcones10 ++ fcones11 ++ fcones12 ++ fcones13 ++ fcones14 ++ fcones15 ++
    fcones16 ++ fcones17 ++ fcones18 ++ fcones19 ++ fcones20 ++ fcones21 ++ fcones22 ++
    fcones23 ++ fcones24 ++ fcones25 ++ fcones26 ++ fcones27 ++ fcones28 ++ fcones29 ++
    fcones30 ++ fcones31 ++ fcones32 ++ fcones33 ++ fcones34 ++ fcones35

theorem fconeCheck_append_true {a b : List (List ℕ × List ℕ × List ℕ)}
    (ha : fconeCheck a = true) (hb : fconeCheck b = true) : fconeCheck (a ++ b) = true := by
  simp only [fconeCheck, List.all_append, Bool.and_eq_true] at ha hb ⊢
  exact ⟨ha, hb⟩

theorem fallCones_ok : fconeCheck fallCones = true := by
  unfold fallCones
  have h0 := fcones0_ok
  have h1 := fconeCheck_append_true h0 fcones1_ok
  have h2 := fconeCheck_append_true h1 fcones2_ok
  have h3 := fconeCheck_append_true h2 fcones3_ok
  have h4 := fconeCheck_append_true h3 fcones4_ok
  have h5 := fconeCheck_append_true h4 fcones5_ok
  have h6 := fconeCheck_append_true h5 fcones6_ok
  have h7 := fconeCheck_append_true h6 fcones7_ok
  have h8 := fconeCheck_append_true h7 fcones8_ok
  have h9 := fconeCheck_append_true h8 fcones9_ok
  have h10 := fconeCheck_append_true h9 fcones10_ok
  have h11 := fconeCheck_append_true h10 fcones11_ok
  have h12 := fconeCheck_append_true h11 fcones12_ok
  have h13 := fconeCheck_append_true h12 fcones13_ok
  have h14 := fconeCheck_append_true h13 fcones14_ok
  have h15 := fconeCheck_append_true h14 fcones15_ok
  have h16 := fconeCheck_append_true h15 fcones16_ok
  have h17 := fconeCheck_append_true h16 fcones17_ok
  have h18 := fconeCheck_append_true h17 fcones18_ok
  have h19 := fconeCheck_append_true h18 fcones19_ok
  have h20 := fconeCheck_append_true h19 fcones20_ok
  have h21 := fconeCheck_append_true h20 fcones21_ok
  have h22 := fconeCheck_append_true h21 fcones22_ok
  have h23 := fconeCheck_append_true h22 fcones23_ok
  have h24 := fconeCheck_append_true h23 fcones24_ok
  have h25 := fconeCheck_append_true h24 fcones25_ok
  have h26 := fconeCheck_append_true h25 fcones26_ok
  have h27 := fconeCheck_append_true h26 fcones27_ok
  have h28 := fconeCheck_append_true h27 fcones28_ok
  have h29 := fconeCheck_append_true h28 fcones29_ok
  have h30 := fconeCheck_append_true h29 fcones30_ok
  have h31 := fconeCheck_append_true h30 fcones31_ok
  have h32 := fconeCheck_append_true h31 fcones32_ok
  have h33 := fconeCheck_append_true h32 fcones33_ok
  have h34 := fconeCheck_append_true h33 fcones34_ok
  have h35 := fconeCheck_append_true h34 fcones35_ok
  exact h35

end G1AbsExact.Family
