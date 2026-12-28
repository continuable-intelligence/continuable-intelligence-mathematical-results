import ZarembaSeven.TranslateTransducer

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Loops of the translate automaton and their residues modulo seven.

A configuration of the automaton of `x ↦ x + 1 / s` is a state `B` of `Run`, the last output
symbol with the length of its run, and the symbol (`R` or `L`) with which the next input letter
is read. A loop at a configuration with last output `L` of run `r` is an input word `g` of even
length that leads the state `B` back to `B` and whose output keeps every run at most five and
ends again in `L` with run `r` (`Loop`). Loops compose (`loop_append`), so the residues of
their matrices modulo seven form a submonoid (`loopMonoid`). A submonoid of `2 × 2` matrices
over `ZMod p` that contains `[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]` contains every matrix of
determinant one (`sl2_mem_of_unipotent`: `U x = U 1 ^ x.val`, `L c = L 1 ^ c.val`,
`M = U ((a - 1) / c) L c U ((d - 1) / c)` for `c ≠ 0`, `M = (M L 1) L (-1)` for `c = 0`). At the
configuration `C*` of the largest strongly connected class of the automaton of `1 / s`,
`s = 2, 3, 4`, two fixed loops have the residues `[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]`
(the shortest-then-lexicographically least loops with these residues), so every matrix of
`SL2 (ZMod 7)` is the residue of a loop (`loop_residues_two`, `loop_residues_three`,
`loop_residues_four`).

Decide sites: the six fixed loops in `loop_upper_*` and `loop_lower_*` (letters, state,
output runs and residue of one fixed word each). -/

/-- One output symbol with the bookkeeping of the last symbol and its run; a run longer than five
is refused. -/
def outStep : Option (Bool × ℕ) → Bool → Option (Bool × ℕ)
  | none, _ => none
  | some (l, k), o => if o = l then (if k + 1 ≤ 5 then some (l, k + 1) else none) else some (o, 1)

/-- The bookkeeping along an output path. -/
def outRun (c : Option (Bool × ℕ)) (O : List Bool) : Option (Bool × ℕ) := O.foldl outStep c

/-- A loop at the configuration with state `B`, next input symbol `π` and last output `L` with
run `r`. -/
def Loop (B : Mat) (π : Bool) (r : ℕ) (g : List ℕ) : Prop :=
  Even g.length ∧ ∃ O, Run B (lrWord π g) O B ∧ outRun (some (false, r)) O = some (false, r)

theorem lrWord_append_parity (b : Bool) (g1 g2 : List ℕ) :
    lrWord b (g1 ++ g2) = lrWord b g1 ++ lrWord (if g1.length % 2 = 0 then b else !b) g2 := by
  induction g1 generalizing b with
  | nil => simp [lrWord]
  | cons k l ih =>
    rcases Nat.mod_two_eq_zero_or_one l.length with h | h
    · have h' : (l.length + 1) % 2 = 1 := by omega
      simp [lrWord, ih, h, h']
    · have h' : (l.length + 1) % 2 = 0 := by omega
      simp [lrWord, ih, h, h']

theorem loop_append {B : Mat} {π : Bool} {r : ℕ} {g1 g2 : List ℕ} (h1 : Loop B π r g1)
    (h2 : Loop B π r g2) : Loop B π r (g1 ++ g2) := by
  obtain ⟨e1, O1, r1, o1⟩ := h1
  obtain ⟨e2, O2, r2, o2⟩ := h2
  refine ⟨by rw [List.length_append]; exact e1.add e2, O1 ++ O2, ?_, ?_⟩
  · rw [lrWord_append_parity, if_pos (Nat.even_iff.mp e1)]
    exact run_append r1 r2
  · simp only [outRun, List.foldl_append] at o1 o2 ⊢
    rw [o1, o2]

theorem loop_nil {B : Mat} (π : Bool) (r : ℕ) (hB : NonNeg B) (hb : Balanced B) :
    Loop B π r [] :=
  ⟨⟨0, rfl⟩, [], ⟨by simp [lrWord, lrMat, mul_matI, matI_mul], hB, hb⟩, rfl⟩

/-- The residue of an integer matrix modulo `p`. -/
def toZMod (p : ℕ) (M : Mat) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(M.q : ZMod p), M.b; M.a, M.s]

theorem toZMod_mul (p : ℕ) (X Y : Mat) : toZMod p (mul X Y) = toZMod p X * toZMod p Y := by
  simp [toZMod, Mat.mul]

theorem toZMod_mat_nil (p : ℕ) : toZMod p (mat []) = 1 := by
  simp [toZMod, mat, Matrix.one_fin_two]

/-- A submonoid of `2 × 2` matrices over `ZMod p` containing the two unipotents contains every
matrix of determinant one. -/
theorem sl2_mem_of_unipotent {p : ℕ} [Fact p.Prime]
    (S : Submonoid (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (hU : !![1, 1; 0, 1] ∈ S) (hL : !![1, 0; 1, 1] ∈ S) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : M.det = 1) : M ∈ S := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hUn : ∀ n : ℕ, !![1, (n : ZMod p); 0, 1] ∈ S := by
    intro n
    induction n with
    | zero => simpa [Matrix.one_fin_two] using S.one_mem
    | succ n ih =>
      have h := S.mul_mem ih hU
      convert h using 1
      simp [add_comm]
  have hLn : ∀ n : ℕ, !![1, 0; (n : ZMod p), 1] ∈ S := by
    intro n
    induction n with
    | zero => simpa [Matrix.one_fin_two] using S.one_mem
    | succ n ih =>
      have h := S.mul_mem ih hL
      convert h using 1
      simp
  have hUx : ∀ x : ZMod p, !![1, x; 0, 1] ∈ S := fun x => by
    simpa [ZMod.natCast_zmod_val] using hUn x.val
  have hLx : ∀ x : ZMod p, !![1, 0; x, 1] ∈ S := fun x => by
    simpa [ZMod.natCast_zmod_val] using hLn x.val
  have main : ∀ N : Matrix (Fin 2) (Fin 2) (ZMod p), N.det = 1 → N 1 0 ≠ 0 → N ∈ S := by
    intro N hN hc
    rw [Matrix.det_fin_two] at hN
    have hinv : N 1 0 * (N 1 0)⁻¹ = 1 := mul_inv_cancel₀ hc
    have e : N = !![1, (N 0 0 - 1) * (N 1 0)⁻¹; 0, 1] * !![1, 0; N 1 0, 1] *
        !![1, (N 1 1 - 1) * (N 1 0)⁻¹; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination (1 - N 0 0) * hinv
      · linear_combination (-N 0 1 - (N 0 0 - 1) * (N 1 1 - 1) * (N 1 0)⁻¹) * hinv
          - (N 1 0)⁻¹ * hN
      · linear_combination (1 - N 1 1) * hinv
    rw [e]
    exact S.mul_mem (S.mul_mem (hUx _) (hLx _)) (hUx _)
  by_cases hc : M 1 0 = 0
  · have hd : M 1 1 ≠ 0 := by
      intro h
      rw [Matrix.det_fin_two, hc, h] at hM
      simp at hM
    have h1 : M * !![1, 0; 1, 1] ∈ S := by
      refine main _ ?_ ?_
      · rw [Matrix.det_mul, hM]; simp [Matrix.det_fin_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hd]
    have hLL : !![(1 : ZMod p), 0; 1, 1] * !![1, 0; -1, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have e : M = M * !![1, 0; 1, 1] * !![1, 0; -1, 1] := by
      rw [_root_.mul_assoc, hLL, mul_one]
    rw [e]
    exact S.mul_mem h1 (hLx _)
  · exact main M hM hc

/-- The residues modulo seven of the loops at one configuration. -/
def loopMonoid (B : Mat) (π : Bool) (r : ℕ) (hB : NonNeg B) (hb : Balanced B) :
    Submonoid (Matrix (Fin 2) (Fin 2) (ZMod 7)) where
  carrier := {M | ∃ g, Letters g ∧ Loop B π r g ∧ toZMod 7 (mat g) = M}
  one_mem' := ⟨[], by simp [Letters], loop_nil π r hB hb, toZMod_mat_nil 7⟩
  mul_mem' := by
    rintro _ _ ⟨g1, l1, h1, rfl⟩ ⟨g2, l2, h2, rfl⟩
    refine ⟨g1 ++ g2, fun x hx => (List.mem_append.mp hx).elim (l1 x) (l2 x),
      loop_append h1 h2, ?_⟩
    rw [mat_append, toZMod_mul]

/-- Two loops with the unipotent residues make every matrix of `SL2 (ZMod 7)` the residue of a
loop. -/
theorem loop_residues (B : Mat) (π : Bool) (r : ℕ) (gU gL : List ℕ)
    (hU : Letters gU ∧ Loop B π r gU ∧ toZMod 7 (mat gU) = !![1, 1; 0, 1])
    (hL : Letters gL ∧ Loop B π r gL ∧ toZMod 7 (mat gL) = !![1, 0; 1, 1])
    (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) (hM : M.det = 1) :
    ∃ g, Letters g ∧ Loop B π r g ∧ toZMod 7 (mat g) = M := by
  obtain ⟨O, hr, -⟩ := hU.2.1.2
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact sl2_mem_of_unipotent (loopMonoid B π r hr.2.1 hr.2.2) ⟨gU, hU⟩ ⟨gL, hL⟩ M hM

/-- The state of the configuration `C*` of the translate automaton of `1 / 2`. -/
def loopState_two : Mat := ⟨1, 0, 0, 4⟩

/-- The least loop at `C*` of the automaton of `1 / 2` (next input symbol `L`, last output
`L` with run 1) whose matrix is `[[1, 1], [0, 1]]` modulo seven. -/
def loopUpper_two : List ℕ := [1, 4, 1, 5, 4, 2, 3, 2, 3, 3]

/-- The output path of `loopUpper_two`. -/
def loopUpperOut_two : List Bool :=
  [false, false, false, false, true, false, false, false, false, true, false, false, false, true,
   true, true, false, true, true, true, false, true, false, true, true, true, true, false]

/-- The least loop at `C*` of the automaton of `1 / 2` whose matrix is `[[1, 0], [1, 1]]`
modulo seven. -/
def loopLower_two : List ℕ := [1, 4, 1, 2, 2, 1, 2, 3]

/-- The output path of `loopLower_two`. -/
def loopLowerOut_two : List Bool :=
  [false, false, false, false, true, false, false, false, false, false, true, false, false, true,
   true, true, true, true, false]

/-- The fixed loop `loopUpper_two`, checked by `decide` on this one word. -/
theorem loop_upper_two :
    Letters loopUpper_two ∧ Loop loopState_two false 1 loopUpper_two ∧
      toZMod 7 (mat loopUpper_two) = !![1, 1; 0, 1] := by
  refine ⟨by unfold Letters; decide +kernel, ⟨⟨5, rfl⟩, loopUpperOut_two, ?_, by decide +kernel⟩,
    by decide +kernel⟩
  exact ⟨Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by unfold NonNeg; decide +kernel, by unfold Balanced; decide +kernel⟩

/-- The fixed loop `loopLower_two`, checked by `decide` on this one word. -/
theorem loop_lower_two :
    Letters loopLower_two ∧ Loop loopState_two false 1 loopLower_two ∧
      toZMod 7 (mat loopLower_two) = !![1, 0; 1, 1] := by
  refine ⟨by unfold Letters; decide +kernel, ⟨⟨4, rfl⟩, loopLowerOut_two, ?_, by decide +kernel⟩,
    by decide +kernel⟩
  exact ⟨Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by unfold NonNeg; decide +kernel, by unfold Balanced; decide +kernel⟩

/-- Loop residues at `s = 2`: every matrix of determinant one over `ZMod 7` is the residue of a
loop at `C*` of the translate automaton of `1 / 2`. -/
theorem loop_residues_two (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) (hM : M.det = 1) :
    ∃ g, Letters g ∧ Loop loopState_two false 1 g ∧ toZMod 7 (mat g) = M :=
  loop_residues _ _ _ _ _ loop_upper_two loop_lower_two M hM

/-- The state of the configuration `C*` of the translate automaton of `1 / 3`. -/
def loopState_three : Mat := ⟨1, 2, 0, 9⟩

/-- The least loop at `C*` of the automaton of `1 / 3` (next input symbol `L`, last output
`L` with run 2) whose matrix is `[[1, 1], [0, 1]]` modulo seven. -/
def loopUpper_three : List ℕ := [2, 1, 2, 5, 2, 3, 4, 5]

/-- The output path of `loopUpper_three`. -/
def loopUpperOut_three : List Bool :=
  [false, false, false, true, false, false, false, true, false, false, false, false, false, true,
   false, true, false, true, false, false, false, true, false, false]

/-- The least loop at `C*` of the automaton of `1 / 3` whose matrix is `[[1, 0], [1, 1]]`
modulo seven. -/
def loopLower_three : List ℕ := [1, 2, 5, 2, 1, 4, 5, 5]

/-- The output path of `loopLower_three`. -/
def loopLowerOut_three : List Bool :=
  [false, false, false, true, true, false, true, true, true, true, true, false, true, true, true,
   true, false, true, false, false, false, false, true, false, false]

/-- The fixed loop `loopUpper_three`, checked by `decide` on this one word. -/
theorem loop_upper_three :
    Letters loopUpper_three ∧ Loop loopState_three false 2 loopUpper_three ∧
      toZMod 7 (mat loopUpper_three) = !![1, 1; 0, 1] := by
  refine ⟨by unfold Letters; decide +kernel, ⟨⟨4, rfl⟩, loopUpperOut_three, ?_, by decide +kernel⟩,
    by decide +kernel⟩
  exact ⟨Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by unfold NonNeg; decide +kernel, by unfold Balanced; decide +kernel⟩

/-- The fixed loop `loopLower_three`, checked by `decide` on this one word. -/
theorem loop_lower_three :
    Letters loopLower_three ∧ Loop loopState_three false 2 loopLower_three ∧
      toZMod 7 (mat loopLower_three) = !![1, 0; 1, 1] := by
  refine ⟨by unfold Letters; decide +kernel, ⟨⟨4, rfl⟩, loopLowerOut_three, ?_, by decide +kernel⟩,
    by decide +kernel⟩
  exact ⟨Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by unfold NonNeg; decide +kernel, by unfold Balanced; decide +kernel⟩

/-- Loop residues at `s = 3`: every matrix of determinant one over `ZMod 7` is the residue of a
loop at `C*` of the translate automaton of `1 / 3`. -/
theorem loop_residues_three (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) (hM : M.det = 1) :
    ∃ g, Letters g ∧ Loop loopState_three false 2 g ∧ toZMod 7 (mat g) = M :=
  loop_residues _ _ _ _ _ loop_upper_three loop_lower_three M hM

/-- The state of the configuration `C*` of the translate automaton of `1 / 4`. -/
def loopState_four : Mat := ⟨10, 1, 4, 2⟩

/-- The least loop at `C*` of the automaton of `1 / 4` (next input symbol `R`, last output
`L` with run 1) whose matrix is `[[1, 1], [0, 1]]` modulo seven. -/
def loopUpper_four : List ℕ := [4, 4, 5, 5, 5, 2, 1, 5]

/-- The output path of `loopUpper_four`. -/
def loopUpperOut_four : List Bool :=
  [true, true, false, false, false, true, true, false, false, false, false, false, true, false,
   false, false, false, false, true, false, false, false, true, true, false, false, true, false]

/-- The least loop at `C*` of the automaton of `1 / 4` whose matrix is `[[1, 0], [1, 1]]`
modulo seven. -/
def loopLower_four : List ℕ := [3, 1, 4, 4, 5, 2, 1, 5]

/-- The output path of `loopLower_four`. -/
def loopLowerOut_four : List Bool :=
  [true, true, false, false, false, true, false, false, true, false, false, true, false, false,
   false, true, true, false, false, true, false]

/-- The fixed loop `loopUpper_four`, checked by `decide` on this one word. -/
theorem loop_upper_four :
    Letters loopUpper_four ∧ Loop loopState_four true 1 loopUpper_four ∧
      toZMod 7 (mat loopUpper_four) = !![1, 1; 0, 1] := by
  refine ⟨by unfold Letters; decide +kernel, ⟨⟨4, rfl⟩, loopUpperOut_four, ?_, by decide +kernel⟩,
    by decide +kernel⟩
  exact ⟨Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by unfold NonNeg; decide +kernel, by unfold Balanced; decide +kernel⟩

/-- The fixed loop `loopLower_four`, checked by `decide` on this one word. -/
theorem loop_lower_four :
    Letters loopLower_four ∧ Loop loopState_four true 1 loopLower_four ∧
      toZMod 7 (mat loopLower_four) = !![1, 0; 1, 1] := by
  refine ⟨by unfold Letters; decide +kernel, ⟨⟨4, rfl⟩, loopLowerOut_four, ?_, by decide +kernel⟩,
    by decide +kernel⟩
  exact ⟨Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by unfold NonNeg; decide +kernel, by unfold Balanced; decide +kernel⟩

/-- Loop residues at `s = 4`: every matrix of determinant one over `ZMod 7` is the residue of a
loop at `C*` of the translate automaton of `1 / 4`. -/
theorem loop_residues_four (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) (hM : M.det = 1) :
    ∃ g, Letters g ∧ Loop loopState_four true 1 g ∧ toZMod 7 (mat g) = M :=
  loop_residues _ _ _ _ _ loop_upper_four loop_lower_four M hM

end ZarembaSeven
