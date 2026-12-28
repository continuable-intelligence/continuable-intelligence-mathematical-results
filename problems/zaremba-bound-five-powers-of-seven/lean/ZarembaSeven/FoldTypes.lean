import ZarembaSeven.LoopResidues

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Types of the halves of a fold for the translate automaton.

A run of the automaton through a concatenation splits into the runs through its parts
(`run_split`). A word is accepted from a configuration (state, next input symbol, output
bookkeeping) under a final condition `P` on the bookkeeping and the last state (`Accepts`). The
acceptance of `u ++ w` is the acceptance of `w` from the configuration reached after `u`
(`accepts_append`); for a fold `u ++ [x] ++ v.reverse` it is decided by the configuration after its
left half and the set of configurations from which `x :: v.reverse` is accepted
(`fold_accepts_iff`), and two left halves with the same end configuration are interchangeable
(`accepts_congr_left`).

No decide site. -/

theorem run_split {B B' : Mat} (hB : NonNeg B) (hd : det B ≠ 0) (U V O : List Bool) :
    Run B (U ++ V) O B' ↔ ∃ O1 O2 B1, Run B U O1 B1 ∧ Run B1 V O2 B' ∧ O = O1 ++ O2 := by
  constructor
  · intro h
    obtain ⟨O1, B1, h1, d1⟩ := run_exists B hB hd U
    obtain ⟨O2, B2, h2, -⟩ := run_exists B1 h1.2.1 (by rw [d1]; exact hd) V
    obtain ⟨e1, e2⟩ := run_unique hd h (run_append h1 h2)
    refine ⟨O1, O2, B1, h1, ?_, e1⟩
    rw [e2]
    exact h2
  · rintro ⟨O1, O2, B1, h1, h2, rfl⟩
    exact run_append h1 h2

/-- The word `w` is accepted from the configuration with state `B`, next input symbol `π` and
output bookkeeping `c`, under the final condition `P` on the bookkeeping and the last state. -/
def Accepts (B : Mat) (π : Bool) (c : Option (Bool × ℕ)) (P : Option (Bool × ℕ) → Mat → Prop)
    (w : List ℕ) : Prop :=
  ∃ O B', Run B (lrWord π w) O B' ∧ P (outRun c O) B'

theorem accepts_append {B : Mat} (hB : NonNeg B) (hd : det B ≠ 0) (π : Bool)
    (c : Option (Bool × ℕ)) (P : Option (Bool × ℕ) → Mat → Prop) (u w : List ℕ) :
    Accepts B π c P (u ++ w) ↔ ∃ O1 B1, Run B (lrWord π u) O1 B1 ∧
      Accepts B1 (if u.length % 2 = 0 then π else !π) (outRun c O1) P w := by
  unfold Accepts
  rw [lrWord_append_parity]
  constructor
  · rintro ⟨O, B', h, hP⟩
    obtain ⟨O1, O2, B1, h1, h2, rfl⟩ := (run_split hB hd _ _ O).mp h
    refine ⟨O1, B1, h1, O2, B', h2, ?_⟩
    simpa only [outRun, List.foldl_append] using hP
  · rintro ⟨O1, B1, h1, O2, B', h2, hP⟩
    refine ⟨O1 ++ O2, B', run_append h1 h2, ?_⟩
    simpa only [outRun, List.foldl_append] using hP

/-- Fold types: the acceptance of a fold `u ++ [x] ++ v.reverse` is decided by the configuration
reached after its left half and by the configurations from which `x :: v.reverse` is accepted. -/
theorem fold_accepts_iff {B : Mat} (hB : NonNeg B) (hd : det B ≠ 0) (π : Bool)
    (c : Option (Bool × ℕ)) (P : Option (Bool × ℕ) → Mat → Prop) (u : List ℕ) (x : ℕ)
    (v : List ℕ) :
    Accepts B π c P (u ++ [x] ++ v.reverse) ↔ ∃ O1 B1, Run B (lrWord π u) O1 B1 ∧
      Accepts B1 (if u.length % 2 = 0 then π else !π) (outRun c O1) P (x :: v.reverse) := by
  rw [List.append_assoc, List.singleton_append]
  exact accepts_append hB hd π c P u (x :: v.reverse)

/-- Two left halves with the same end state, parity and output bookkeeping are interchangeable
before every right half. -/
theorem accepts_congr_left {B B1 : Mat} (hB : NonNeg B) (hd : det B ≠ 0) (π : Bool)
    (c : Option (Bool × ℕ)) (P : Option (Bool × ℕ) → Mat → Prop) {u u' : List ℕ}
    {O1 O1' : List Bool} (h : Run B (lrWord π u) O1 B1) (h' : Run B (lrWord π u') O1' B1)
    (hpar : u.length % 2 = u'.length % 2) (hout : outRun c O1 = outRun c O1') (w : List ℕ) :
    Accepts B π c P (u ++ w) ↔ Accepts B π c P (u' ++ w) := by
  rw [accepts_append hB hd, accepts_append hB hd]
  constructor
  · rintro ⟨O2, B2, h2, hA⟩
    obtain ⟨e1, e2⟩ := run_unique hd h2 h
    refine ⟨O1', B1, h', ?_⟩
    rw [← hpar, ← hout, ← e1, ← e2]
    exact hA
  · rintro ⟨O2, B2, h2, hA⟩
    obtain ⟨e1, e2⟩ := run_unique hd h2 h'
    refine ⟨O1, B1, h, ?_⟩
    rw [hpar, hout, ← e1, ← e2]
    exact hA

end ZarembaSeven
