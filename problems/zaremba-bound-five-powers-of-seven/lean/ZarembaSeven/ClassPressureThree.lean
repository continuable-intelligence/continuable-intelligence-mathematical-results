import ZarembaSeven.ClassPressure

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The pressure of the class of `C*(3)` of the translate automaton at `t = 1 / 2` is positive.

The Collatz-Wielandt law of `wordsIdx_sum` with the ratio as an argument: a vector `v` of naturals
with `∑ (60 / (a + 1)) v j ≥ r v i` over the checked edges at every `i` gives
`(r / 60) ^ n v i ≤ (max v) ∑ 1 / den w` over `wordsIdx E n i` (`wordsIdx_sum_ratio`; `r = 66` is
`wordsIdx_sum`). For the class of `C*(3)` (106 configurations, 356 edges) the certificate holds at
`r = 63`, so the sum of `1 / den w` over the words of length `n` read in the class from `C*(3)`
is at least `(572709 / 1000001) (63 / 60) ^ n` (`class_pressure_three`).

Decide sites: the one certificate of the class of `C*(3)` (`tableThree`, `edgesThree`, `vecThree`):
`edges_ok_three`, `det_ok_three`, `vec_ok_three`, `table_zero_three`. -/

/-- The Collatz-Wielandt law at the ratio `r / 60`: a vector with `∑ (60 / (a + 1)) v j ≥ r v i`
over the edges at every `i` gives `(r / 60) ^ n v i ≤ V ∑ 1 / den w` over the words of length `n`
from `i`. -/
theorem wordsIdx_sum_ratio (E : List (ℕ × ℕ × ℕ)) (v : List ℕ) (V r : ℕ)
    (hE1 : ∀ e ∈ E, 1 ≤ e.2.1) (hpos : ∀ n i, ∀ w ∈ wordsIdx E n i, ∀ x ∈ w, 1 ≤ x)
    (hV : ∀ i, v.getD i 0 ≤ V)
    (hv : ∀ i, r * v.getD i 0 ≤
      ((E.filter fun e => e.1 == i).map fun e => 60 / (e.2.1 + 1) * v.getD e.2.2 0).sum) :
    ∀ n i, ((r : ℚ) / 60) ^ n * v.getD i 0 ≤ V * wsum (wordsIdx E n i) := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [wordsIdx, wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, den,
      pow_zero, one_mul]
    have := hV i
    norm_num
    exact_mod_cast this
  | succ n ih =>
    intro i
    set F := E.filter fun e => e.1 == i
    have step : ∀ e ∈ F, ((60 / (e.2.1 + 1) : ℕ) : ℚ) / 60 * (((r : ℚ) / 60) ^ n * v.getD e.2.2 0)
        ≤ V * wsum ((wordsIdx E n e.2.2).map (e.2.1 :: ·)) := by
      intro e he
      have h1 := ih e.2.2
      have h2 := wsum_cons_ge e.2.1 (hE1 e (List.mem_filter.mp he).1) (wordsIdx E n e.2.2)
        (hpos n e.2.2)
      have h3 : (0 : ℚ) ≤ ((60 / (e.2.1 + 1) : ℕ) : ℚ) / 60 := by positivity
      have hV0 : (0 : ℚ) ≤ V := by positivity
      calc ((60 / (e.2.1 + 1) : ℕ) : ℚ) / 60 * (((r : ℚ) / 60) ^ n * v.getD e.2.2 0)
          ≤ ((60 / (e.2.1 + 1) : ℕ) : ℚ) / 60 * (V * wsum (wordsIdx E n e.2.2)) :=
            mul_le_mul_of_nonneg_left h1 h3
        _ = V * (((60 / (e.2.1 + 1) : ℕ) : ℚ) / 60 * wsum (wordsIdx E n e.2.2)) := by ring
        _ ≤ V * wsum ((wordsIdx E n e.2.2).map (e.2.1 :: ·)) :=
            mul_le_mul_of_nonneg_left h2 hV0
    have hsum := List.sum_le_sum step
    have hcast : (r : ℚ) * (v.getD i 0 : ℚ) ≤
        (F.map fun e => ((60 / (e.2.1 + 1) : ℕ) : ℚ) * (v.getD e.2.2 0 : ℚ)).sum := by
      have h' : ((r * v.getD i 0 : ℕ) : ℚ) ≤
          (((F.map fun e => 60 / (e.2.1 + 1) * v.getD e.2.2 0).sum : ℕ) : ℚ) := by
        exact_mod_cast hv i
      rw [cast_sum_map] at h'
      have e3 : (F.map fun e => ((60 / (e.2.1 + 1) * v.getD e.2.2 0 : ℕ) : ℚ)) =
          F.map fun e => ((60 / (e.2.1 + 1) : ℕ) : ℚ) * (v.getD e.2.2 0 : ℚ) := by
        apply List.map_congr_left
        intro e _
        rw [Nat.cast_mul]
      rw [e3, Nat.cast_mul] at h'
      simpa using h'
    have e1 : (F.map fun e => ((60 / (e.2.1 + 1) : ℕ) : ℚ) / 60 *
        (((r : ℚ) / 60) ^ n * v.getD e.2.2 0)).sum =
        ((r : ℚ) / 60) ^ n / 60 *
          (F.map fun e => ((60 / (e.2.1 + 1) : ℕ) : ℚ) * (v.getD e.2.2 0 : ℚ)).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro e _
      ring
    have e2 : V * wsum (wordsIdx E (n + 1) i) =
        (F.map fun e => V * wsum ((wordsIdx E n e.2.2).map (e.2.1 :: ·))).sum := by
      simp only [wordsIdx, wsum_flatMap]
      rw [List.sum_map_mul_left]
    rw [e2]
    refine le_trans ?_ hsum
    rw [e1]
    have h11 : (0 : ℚ) ≤ ((r : ℚ) / 60) ^ n / 60 := by positivity
    calc ((r : ℚ) / 60) ^ (n + 1) * v.getD i 0 =
        ((r : ℚ) / 60) ^ n / 60 * ((r : ℚ) * v.getD i 0) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcast h11

/-- The 106 configurations of the class of `C*(3)`, ordered as in the certificate
(`C*(3)` first). -/
def tableThree : List Cfg := [
   (⟨1, 2, 0, 9⟩, false, some (false, 2)), (⟨1, 3, 0, 9⟩, false, some (false, 3)),
   (⟨2, 1, 1, 5⟩, false, some (false, 1)), (⟨2, 1, 1, 5⟩, false, some (false, 2)),
   (⟨2, 1, 1, 5⟩, false, some (true, 1)), (⟨2, 1, 1, 5⟩, false, some (true, 2)),
   (⟨2, 1, 1, 5⟩, false, some (true, 3)), (⟨2, 1, 1, 5⟩, false, some (true, 4)),
   (⟨2, 1, 1, 5⟩, false, some (true, 5)), (⟨2, 3, 1, 6⟩, false, some (false, 1)),
   (⟨2, 3, 1, 6⟩, false, some (false, 2)), (⟨2, 3, 1, 6⟩, false, some (true, 1)),
   (⟨2, 3, 1, 6⟩, false, some (true, 2)), (⟨2, 3, 1, 6⟩, false, some (true, 3)),
   (⟨2, 3, 1, 6⟩, false, some (true, 4)), (⟨2, 3, 1, 6⟩, false, some (true, 5)),
   (⟨2, 5, 1, 7⟩, false, some (false, 1)), (⟨2, 5, 1, 7⟩, false, some (false, 2)),
   (⟨2, 5, 1, 7⟩, false, some (true, 1)), (⟨2, 5, 1, 7⟩, false, some (true, 2)),
   (⟨2, 5, 1, 7⟩, false, some (true, 3)), (⟨2, 5, 1, 7⟩, false, some (true, 4)),
   (⟨2, 5, 1, 7⟩, false, some (true, 5)), (⟨3, 0, 1, 3⟩, true, some (false, 1)),
   (⟨3, 0, 1, 3⟩, true, some (false, 2)), (⟨3, 0, 1, 3⟩, true, some (false, 3)),
   (⟨3, 0, 1, 3⟩, true, some (false, 4)), (⟨3, 0, 1, 3⟩, true, some (false, 5)),
   (⟨3, 0, 1, 3⟩, true, some (true, 1)), (⟨3, 0, 1, 3⟩, false, some (true, 2)),
   (⟨3, 0, 1, 3⟩, false, some (true, 3)), (⟨3, 0, 1, 3⟩, false, some (true, 4)),
   (⟨3, 0, 2, 3⟩, true, some (false, 1)), (⟨3, 0, 2, 3⟩, true, some (false, 2)),
   (⟨3, 0, 2, 3⟩, true, some (false, 3)), (⟨3, 0, 2, 3⟩, true, some (false, 4)),
   (⟨3, 0, 2, 3⟩, true, some (false, 5)), (⟨3, 0, 2, 3⟩, true, some (true, 1)),
   (⟨3, 0, 2, 3⟩, false, some (true, 5)), (⟨3, 1, 0, 3⟩, false, some (false, 1)),
   (⟨3, 1, 0, 3⟩, true, some (false, 2)), (⟨3, 1, 0, 3⟩, true, some (false, 3)),
   (⟨3, 1, 0, 3⟩, true, some (false, 4)), (⟨3, 1, 0, 3⟩, false, some (true, 1)),
   (⟨3, 1, 0, 3⟩, false, some (true, 2)), (⟨3, 1, 0, 3⟩, false, some (true, 3)),
   (⟨3, 1, 0, 3⟩, false, some (true, 4)), (⟨3, 1, 0, 3⟩, false, some (true, 5)),
   (⟨3, 2, 0, 3⟩, false, some (false, 1)), (⟨3, 2, 0, 3⟩, true, some (false, 5)),
   (⟨3, 2, 0, 3⟩, false, some (true, 1)), (⟨3, 2, 0, 3⟩, false, some (true, 2)),
   (⟨3, 2, 0, 3⟩, false, some (true, 3)), (⟨3, 2, 0, 3⟩, false, some (true, 4)),
   (⟨3, 2, 0, 3⟩, false, some (true, 5)), (⟨3, 3, 1, 4⟩, false, some (false, 1)),
   (⟨3, 3, 1, 4⟩, false, some (false, 2)), (⟨3, 3, 1, 4⟩, false, some (false, 3)),
   (⟨3, 3, 1, 4⟩, false, some (false, 4)), (⟨3, 3, 1, 4⟩, false, some (true, 1)),
   (⟨3, 3, 1, 4⟩, false, some (true, 2)), (⟨3, 3, 1, 4⟩, false, some (true, 3)),
   (⟨3, 3, 1, 4⟩, false, some (true, 4)), (⟨3, 3, 2, 5⟩, false, some (false, 1)),
   (⟨3, 3, 2, 5⟩, false, some (false, 2)), (⟨3, 3, 2, 5⟩, false, some (false, 3)),
   (⟨3, 3, 2, 5⟩, false, some (false, 4)), (⟨3, 3, 2, 5⟩, false, some (true, 1)),
   (⟨3, 3, 2, 5⟩, false, some (true, 5)), (⟨4, 1, 3, 3⟩, true, some (false, 1)),
   (⟨4, 1, 3, 3⟩, true, some (false, 2)), (⟨4, 1, 3, 3⟩, true, some (false, 3)),
   (⟨4, 1, 3, 3⟩, true, some (false, 4)), (⟨4, 1, 3, 3⟩, true, some (true, 1)),
   (⟨4, 1, 3, 3⟩, true, some (true, 2)), (⟨4, 1, 3, 3⟩, true, some (true, 3)),
   (⟨4, 1, 3, 3⟩, true, some (true, 4)), (⟨5, 1, 1, 2⟩, true, some (false, 1)),
   (⟨5, 1, 1, 2⟩, true, some (false, 2)), (⟨5, 1, 1, 2⟩, true, some (false, 3)),
   (⟨5, 1, 1, 2⟩, true, some (false, 4)), (⟨5, 1, 1, 2⟩, true, some (false, 5)),
   (⟨5, 1, 1, 2⟩, true, some (true, 1)), (⟨5, 1, 1, 2⟩, true, some (true, 2)),
   (⟨5, 2, 3, 3⟩, true, some (false, 1)), (⟨5, 2, 3, 3⟩, true, some (false, 5)),
   (⟨5, 2, 3, 3⟩, true, some (true, 1)), (⟨5, 2, 3, 3⟩, true, some (true, 2)),
   (⟨5, 2, 3, 3⟩, true, some (true, 3)), (⟨5, 2, 3, 3⟩, true, some (true, 4)),
   (⟨6, 1, 3, 2⟩, true, some (false, 1)), (⟨6, 1, 3, 2⟩, true, some (false, 2)),
   (⟨6, 1, 3, 2⟩, true, some (false, 3)), (⟨6, 1, 3, 2⟩, true, some (false, 4)),
   (⟨6, 1, 3, 2⟩, true, some (false, 5)), (⟨6, 1, 3, 2⟩, true, some (true, 1)),
   (⟨6, 1, 3, 2⟩, true, some (true, 2)), (⟨7, 1, 5, 2⟩, true, some (false, 1)),
   (⟨7, 1, 5, 2⟩, true, some (false, 2)), (⟨7, 1, 5, 2⟩, true, some (false, 3)),
   (⟨7, 1, 5, 2⟩, true, some (false, 4)), (⟨7, 1, 5, 2⟩, true, some (false, 5)),
   (⟨7, 1, 5, 2⟩, true, some (true, 1)), (⟨7, 1, 5, 2⟩, true, some (true, 2)),
   (⟨9, 0, 2, 1⟩, true, some (true, 2)), (⟨9, 0, 3, 1⟩, true, some (true, 3))]

/-- The 356 edges `(i, a, j)` of the class of `C*(3)`. -/
def edgesThree : List (ℕ × ℕ × ℕ) := [
   (0, 1, 49), (0, 2, 85), (1, 1, 28), (1, 2, 23), (1, 3, 24), (1, 4, 25), (1, 5, 26), (2, 1, 41),
   (2, 2, 71), (2, 3, 80), (2, 4, 93), (2, 5, 100), (3, 1, 42), (3, 2, 72), (3, 3, 81), (3, 4, 94),
   (3, 5, 101), (4, 1, 40), (4, 2, 70), (4, 3, 79), (4, 4, 92), (4, 5, 99), (5, 1, 40), (5, 2, 70),
   (5, 3, 79), (5, 4, 92), (5, 5, 99), (6, 1, 40), (6, 2, 70), (6, 3, 79), (6, 4, 92), (6, 5, 99),
   (7, 1, 40), (7, 2, 70), (7, 3, 79), (7, 4, 92), (7, 5, 99), (8, 1, 40), (8, 2, 70), (8, 3, 79),
   (8, 4, 92), (8, 5, 99), (9, 1, 37), (9, 2, 32), (9, 3, 33), (9, 4, 34), (9, 5, 35), (10, 1, 37),
   (10, 2, 32), (10, 3, 33), (10, 4, 34), (10, 5, 35), (11, 1, 37), (11, 2, 32), (11, 3, 33),
   (11, 4, 34), (11, 5, 35), (12, 1, 37), (12, 2, 32), (12, 3, 33), (12, 4, 34), (12, 5, 35),
   (13, 1, 37), (13, 2, 32), (13, 3, 33), (13, 4, 34), (13, 5, 35), (14, 1, 37), (14, 2, 32),
   (14, 3, 33), (14, 4, 34), (14, 5, 35), (15, 1, 37), (15, 2, 32), (15, 3, 33), (15, 4, 34),
   (15, 5, 35), (16, 1, 83), (16, 2, 96), (16, 3, 103), (17, 1, 83), (17, 2, 96), (17, 3, 103),
   (18, 1, 83), (18, 2, 96), (18, 3, 103), (19, 1, 83), (19, 2, 96), (19, 3, 103), (20, 1, 83),
   (20, 2, 96), (20, 3, 103), (21, 1, 83), (21, 2, 96), (21, 3, 103), (22, 1, 83), (22, 2, 96),
   (22, 3, 103), (23, 1, 55), (23, 2, 4), (23, 3, 11), (23, 4, 18), (24, 1, 56), (24, 2, 4),
   (24, 3, 11), (24, 4, 18), (25, 1, 57), (25, 2, 4), (25, 3, 11), (25, 4, 18), (26, 1, 58),
   (26, 2, 4), (26, 3, 11), (26, 4, 18), (27, 2, 4), (27, 3, 11), (27, 4, 18), (28, 1, 59),
   (28, 2, 5), (28, 3, 12), (28, 4, 19), (29, 1, 23), (29, 2, 24), (29, 3, 25), (29, 4, 26),
   (29, 5, 27), (30, 1, 23), (30, 2, 24), (30, 3, 25), (30, 4, 26), (30, 5, 27), (31, 1, 23),
   (31, 2, 24), (31, 3, 25), (31, 4, 26), (31, 5, 27), (32, 1, 63), (32, 5, 0), (33, 1, 64),
   (33, 5, 0), (34, 1, 65), (34, 5, 0), (35, 1, 66), (35, 5, 0), (36, 5, 0), (37, 1, 67),
   (37, 5, 0), (38, 1, 32), (38, 2, 33), (38, 3, 34), (38, 4, 35), (38, 5, 36), (39, 1, 69),
   (39, 2, 78), (39, 3, 91), (39, 4, 98), (40, 1, 43), (40, 2, 44), (40, 3, 45), (40, 4, 46),
   (40, 5, 47), (41, 1, 43), (41, 2, 44), (41, 3, 45), (41, 4, 46), (41, 5, 47), (42, 1, 43),
   (42, 2, 44), (42, 3, 45), (42, 4, 46), (42, 5, 47), (43, 1, 73), (43, 2, 77), (43, 3, 90),
   (43, 4, 97), (44, 1, 74), (44, 2, 77), (44, 3, 90), (44, 4, 97), (45, 1, 75), (45, 2, 77),
   (45, 3, 90), (45, 4, 97), (46, 1, 76), (46, 2, 77), (46, 3, 90), (46, 4, 97), (47, 2, 77),
   (47, 3, 90), (47, 4, 97), (48, 1, 84), (48, 5, 104), (49, 1, 50), (49, 2, 51), (49, 3, 52),
   (49, 4, 53), (49, 5, 54), (50, 1, 86), (50, 5, 104), (51, 1, 87), (51, 5, 104), (52, 1, 88),
   (52, 5, 104), (53, 1, 89), (53, 5, 104), (54, 5, 104), (55, 5, 105), (56, 5, 105), (57, 5, 105),
   (58, 5, 105), (59, 5, 105), (60, 5, 105), (61, 5, 105), (62, 5, 105), (63, 1, 82), (63, 2, 95),
   (63, 3, 102), (64, 1, 82), (64, 2, 95), (64, 3, 102), (65, 1, 82), (65, 2, 95), (65, 3, 102),
   (66, 1, 82), (66, 2, 95), (66, 3, 102), (67, 1, 82), (67, 2, 95), (67, 3, 102), (68, 1, 82),
   (68, 2, 95), (68, 3, 102), (69, 5, 1), (70, 5, 1), (71, 5, 1), (72, 5, 1), (73, 5, 1),
   (74, 5, 1), (75, 5, 1), (76, 5, 1), (77, 1, 29), (77, 2, 60), (77, 3, 6), (77, 4, 13),
   (77, 5, 20), (78, 1, 29), (78, 2, 60), (78, 3, 6), (78, 4, 13), (78, 5, 20), (79, 1, 29),
   (79, 2, 60), (79, 3, 6), (79, 4, 13), (79, 5, 20), (80, 1, 29), (80, 2, 60), (80, 3, 6),
   (80, 4, 13), (80, 5, 20), (81, 1, 29), (81, 2, 60), (81, 3, 6), (81, 4, 13), (81, 5, 20),
   (82, 1, 30), (82, 2, 61), (82, 3, 7), (82, 4, 14), (82, 5, 21), (83, 1, 31), (83, 2, 62),
   (83, 3, 8), (83, 4, 15), (83, 5, 22), (84, 1, 2), (84, 2, 9), (84, 3, 16), (85, 1, 2),
   (85, 2, 9), (85, 3, 16), (86, 1, 2), (86, 2, 9), (86, 3, 16), (87, 1, 2), (87, 2, 9),
   (87, 3, 16), (88, 1, 2), (88, 2, 9), (88, 3, 16), (89, 1, 2), (89, 2, 9), (89, 3, 16),
   (90, 1, 48), (90, 2, 50), (90, 3, 51), (90, 4, 52), (90, 5, 53), (91, 1, 48), (91, 2, 50),
   (91, 3, 51), (91, 4, 52), (91, 5, 53), (92, 1, 48), (92, 2, 50), (92, 3, 51), (92, 4, 52),
   (92, 5, 53), (93, 1, 48), (93, 2, 50), (93, 3, 51), (93, 4, 52), (93, 5, 53), (94, 1, 48),
   (94, 2, 50), (94, 3, 51), (94, 4, 52), (94, 5, 53), (95, 1, 48), (95, 2, 50), (95, 3, 51),
   (95, 4, 52), (95, 5, 53), (96, 1, 48), (96, 2, 50), (96, 3, 51), (96, 4, 52), (96, 5, 53),
   (97, 1, 3), (97, 2, 10), (97, 3, 17), (98, 1, 3), (98, 2, 10), (98, 3, 17), (99, 1, 3),
   (99, 2, 10), (99, 3, 17), (100, 1, 3), (100, 2, 10), (100, 3, 17), (101, 1, 3), (101, 2, 10),
   (101, 3, 17), (102, 1, 3), (102, 2, 10), (102, 3, 17), (103, 1, 3), (103, 2, 10), (103, 3, 17),
   (104, 1, 38), (104, 2, 68), (105, 1, 39), (105, 2, 43), (105, 3, 44), (105, 4, 45), (105, 5, 46)]

/-- The Collatz-Wielandt vector of the class of `C*(3)` at the ratio `63 / 60`. -/
def vecThree : List ℕ := [
   572709, 969186, 1000001, 1000001, 1000001, 1000001, 1000001, 1000001, 1000001, 691267, 691267,
   691267, 691267, 691267, 691267, 691267, 894235, 894235, 894235, 894235, 894235, 894235, 894235,
   713063, 713063, 713063, 713063, 642097, 713063, 958099, 958099, 958099, 508589, 508589, 508589,
   508589, 89474, 508589, 625790, 713063, 958099, 958099, 958099, 713063, 713063, 713063, 713063,
   642097, 508589, 625790, 508589, 508589, 508589, 508589, 89474, 151415, 151415, 151415, 151415,
   151415, 151415, 151415, 151415, 894235, 894235, 894235, 894235, 894235, 894235, 151415, 151415,
   151415, 151415, 151415, 151415, 151415, 151415, 1000001, 1000001, 1000001, 1000001, 1000001,
   1000001, 1000001, 894235, 894235, 894235, 894235, 894235, 894235, 691267, 691267, 691267,
   691267, 691267, 691267, 691267, 894235, 894235, 894235, 894235, 894235, 894235, 894235, 572709,
   969186]

/-- The edges of the class of `C*(3)` are steps of the automaton, checked by `decide` on this one
certificate. -/
theorem edges_ok_three : edgesThree.all (edgeOk tableThree) = true := by decide +kernel

/-- The letters at each configuration are pairwise distinct, checked by `decide` on this one
certificate. -/
theorem det_ok_three : (List.range 106).all (fun i =>
    decide ((edgesThree.filter fun e => e.1 == i).map fun e => e.2.1).Nodup) = true ∧
      edgesThree.all (fun e => decide (e.1 < 106)) = true := by
  constructor <;> decide +kernel

/-- The vector inequality `∑ (60 / (a + 1)) v j ≥ 63 v i` and the bound `v i ≤ 1000001`,
checked by `decide` on this one certificate. -/
theorem vec_ok_three : vecThree.length = 106 ∧ (List.range 106).all (fun i =>
    decide (63 * vecThree.getD i 0 ≤ ((edgesThree.filter fun e => e.1 == i).map
      fun e => 60 / (e.2.1 + 1) * vecThree.getD e.2.2 0).sum) &&
    decide (vecThree.getD i 0 ≤ 1000001)) = true ∧ vecThree.getD 0 0 = 572709 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The first configuration of the table is `C*(3)`. -/
theorem table_zero_three : tableThree[0]? = some (loopState_three, false, some (false, 2)) := by
  decide +kernel

/-- The pressure at `s = 3`: the words of length `n` read along the class of `C*(3)` from `C*(3)`
are pairwise distinct, those of positive length are paths of the configuration graph from
`C*(3)`, and `∑ 1 / den w ≥ (572709 / 1000001) (63 / 60) ^ n`. -/
theorem class_pressure_three (n : ℕ) :
    ((63 : ℚ) / 60) ^ n * 572709 ≤ 1000001 * wsum (wordsIdx edgesThree n 0) ∧
      (wordsIdx edgesThree n 0).Nodup ∧
      (∀ w ∈ wordsIdx edgesThree n 0, w.length = n) ∧
      ∀ w ∈ wordsIdx edgesThree (n + 1) 0,
        ∃ y : Cfg, CPath loopState_three false (some (false, 2)) w y.1 y.2.2 := by
  have hE : ∀ e ∈ edgesThree, edgeOk tableThree e = true := List.all_eq_true.mp edges_ok_three
  obtain ⟨hd1, hd2⟩ := det_ok_three
  obtain ⟨hlen, hvc, hv0⟩ := vec_ok_three
  have hpos := wordsIdx_letters tableThree edgesThree hE
  have hdet : ∀ i, ((edgesThree.filter fun e => e.1 == i).map fun e => e.2.1).Nodup := by
    intro i
    by_cases hi : i < 106
    · have := List.all_eq_true.mp hd1 i (List.mem_range.mpr hi)
      simpa using this
    · have hnil : (edgesThree.filter fun e => e.1 == i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        have := List.all_eq_true.mp hd2 e he
        simp only [decide_eq_true_eq] at this
        simp only [beq_iff_eq]
        omega
      rw [hnil]
      simp
  have hcheck := List.all_eq_true.mp hvc
  have hV : ∀ i, vecThree.getD i 0 ≤ 1000001 := by
    intro i
    by_cases hi : i < 106
    · have := hcheck i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    · rw [List.getD_eq_default _ _ (by omega)]
      omega
  have hv : ∀ i, 63 * vecThree.getD i 0 ≤ ((edgesThree.filter fun e => e.1 == i).map
      fun e => 60 / (e.2.1 + 1) * vecThree.getD e.2.2 0).sum := by
    intro i
    by_cases hi : i < 106
    · have := hcheck i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    · rw [List.getD_eq_default _ _ (by omega)]
      omega
  have hE1 : ∀ e ∈ edgesThree, 1 ≤ e.2.1 := fun e he => (edgeOk_letters (hE e he)).1
  have hs := wordsIdx_sum_ratio edgesThree vecThree 1000001 63 hE1 hpos hV hv n 0
  rw [hv0] at hs
  refine ⟨by exact_mod_cast hs, wordsIdx_nodup edgesThree hdet n 0,
    wordsIdx_length edgesThree n 0, ?_⟩
  exact wordsIdx_path tableThree edgesThree hE n 0 _ table_zero_three

end ZarembaSeven
