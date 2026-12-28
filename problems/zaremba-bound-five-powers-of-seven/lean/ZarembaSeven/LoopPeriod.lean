import ZarembaSeven.LoopResidues

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Paths of the configuration graph of the translate automaton, their period, and the
aperiodicity of the two-letter steps at `C*`.

A configuration is a state `B` of `Run`, the next input symbol `π` and the output bookkeeping
`c` of `outRun`. Reading a word `g` with letters `1..5` is a path `CPath B π c g B' c'`;
paths compose (`cpath_append`), and the next input symbol after `g` is `nextSym π g`, which
returns to `π` exactly when `g` has even length (`nextSym_eq_self_iff`). So every closed path
has even length and every class of the one-letter graph has even period; at `C*` of the
automaton of `1 / 2` the loops of lengths `8` and `10` make that period exactly `2`.

The two-letter steps are aperiodic: at `C*(2)` the loops of lengths `8` and `10` give a loop
of length `2 m` for every `m ≥ 12` (`loops_every_length_two`, `m = 4 i + 5 j`); at `C*(3)` and
`C*(4)` the loops of length `8` and one fixed loop of length `6` give every `m ≥ 6`
(`m = 3 i + 4 j`). A path into `C*` and a path out of it are then joined by a path of every
length `|u| + 2 m + |v|` (`class_paths`): the two-letter matrix of the class of `C*` is primitive,
with the exponent read off the two paths.

Decide sites: the two fixed loops `loopSix_three` and `loopSix_four` (letters, state, output
runs of one fixed word each), each the shortlex-least loop at `C*` whose length is `2` modulo
`4`. -/

/-- The next input symbol after reading `g` from the symbol `π`. -/
def nextSym (π : Bool) (g : List ℕ) : Bool := if g.length % 2 = 0 then π else !π

/-- A path of the configuration graph: from the state `B` with next input symbol `π` and
output bookkeeping `c`, the word `g` with letters `1..5` is read, a path `O` is written, the
run stops in `B'` and the bookkeeping becomes `c'`. -/
def CPath (B : Mat) (π : Bool) (c : Option (Bool × ℕ)) (g : List ℕ) (B' : Mat)
    (c' : Option (Bool × ℕ)) : Prop :=
  Letters g ∧ ∃ O, Run B (lrWord π g) O B' ∧ outRun c O = c'

theorem nextSym_append (π : Bool) (g1 g2 : List ℕ) :
    nextSym (nextSym π g1) g2 = nextSym π (g1 ++ g2) := by
  unfold nextSym
  rw [List.length_append]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

/-- The period law: the next input symbol returns exactly after an even number of letters. -/
theorem nextSym_eq_self_iff (π : Bool) (g : List ℕ) : nextSym π g = π ↔ Even g.length := by
  unfold nextSym
  rw [Nat.even_iff]
  by_cases h : g.length % 2 = 0
  · simp [h]
  · cases π <;> simp [h]

theorem cpath_append {B B1 B2 : Mat} {π : Bool} {c c1 c2 : Option (Bool × ℕ)}
    {g1 g2 : List ℕ} (h1 : CPath B π c g1 B1 c1) (h2 : CPath B1 (nextSym π g1) c1 g2 B2 c2) :
    CPath B π c (g1 ++ g2) B2 c2 := by
  obtain ⟨l1, O1, r1, o1⟩ := h1
  obtain ⟨l2, O2, r2, o2⟩ := h2
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (l1 x) (l2 x), O1 ++ O2, ?_, ?_⟩
  · rw [lrWord_append_parity]
    exact run_append r1 r2
  · simp only [outRun, List.foldl_append] at o1 o2 ⊢
    rw [o1, o2]

theorem cpath_of_loop {B : Mat} {π : Bool} {r : ℕ} {g : List ℕ} (hl : Letters g)
    (h : Loop B π r g) : CPath B π (some (false, r)) g B (some (false, r)) ∧ nextSym π g = π :=
  ⟨⟨hl, h.2⟩, (nextSym_eq_self_iff π g).2 h.1⟩

/-- The `n`-fold concatenation of a word. -/
def wordPow (g : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => wordPow g n ++ g

theorem wordPow_length (g : List ℕ) (n : ℕ) : (wordPow g n).length = n * g.length := by
  induction n with
  | zero => simp [wordPow]
  | succ n ih => simp [wordPow, ih, Nat.succ_mul]

theorem loop_pow {B : Mat} {π : Bool} {r : ℕ} {g : List ℕ} (hl : Letters g) (h : Loop B π r g) :
    ∀ n, Letters (wordPow g n) ∧ Loop B π r (wordPow g n)
  | 0 => by
    obtain ⟨O, hr, -⟩ := h.2
    exact ⟨by simp [wordPow, Letters], loop_nil π r hr.2.1 hr.2.2⟩
  | n + 1 => by
    obtain ⟨l, h'⟩ := loop_pow hl h n
    exact ⟨fun x hx => (List.mem_append.mp hx).elim (l x) (hl x), loop_append h' h⟩

/-- Two loops at one configuration, repeated `i` and `j` times and joined, give a loop of length
`i |g1| + j |g2|`. -/
theorem loop_combine {B : Mat} {π : Bool} {r : ℕ} {g1 g2 : List ℕ} (l1 : Letters g1)
    (h1 : Loop B π r g1) (l2 : Letters g2) (h2 : Loop B π r g2) (i j : ℕ) :
    Letters (wordPow g1 i ++ wordPow g2 j) ∧ Loop B π r (wordPow g1 i ++ wordPow g2 j) ∧
      (wordPow g1 i ++ wordPow g2 j).length = i * g1.length + j * g2.length := by
  obtain ⟨a1, b1⟩ := loop_pow l1 h1 i
  obtain ⟨a2, b2⟩ := loop_pow l2 h2 j
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (a1 x) (a2 x), loop_append b1 b2, ?_⟩
  rw [List.length_append, wordPow_length, wordPow_length]

/-- Aperiodicity at `C*(2)`: a loop of length `2 m` for every `m ≥ 12`. -/
theorem loops_every_length_two (m : ℕ) (hm : 12 ≤ m) :
    ∃ g, Letters g ∧ Loop loopState_two false 1 g ∧ g.length = 2 * m := by
  obtain ⟨lL, hL, -⟩ := loop_lower_two
  obtain ⟨lU, hU, -⟩ := loop_upper_two
  obtain ⟨l, h, e⟩ := loop_combine lL hL lU hU (m / 4 - m % 4) (m % 4)
  refine ⟨_, l, h, ?_⟩
  rw [e]
  have e1 : loopLower_two.length = 8 := rfl
  have e2 : loopUpper_two.length = 10 := rfl
  rw [e1, e2]
  omega

/-- The shortlex-least loop at `C*` of the automaton of `1 / 3` whose length is `2` modulo
`4`. -/
def loopSix_three : List ℕ := [1, 1, 1, 2, 1, 5]

/-- The output path of `loopSix_three`. -/
def loopSixOut_three : List Bool :=
  [false, false, false, true, true, false, false, true, true, false, false]

/-- The fixed loop `loopSix_three`, checked by `decide` on this one word. -/
theorem loop_six_three : Letters loopSix_three ∧ Loop loopState_three false 2 loopSix_three := by
  refine ⟨by unfold Letters; decide +kernel, ⟨⟨3, rfl⟩, loopSixOut_three, ?_, by decide +kernel⟩⟩
  exact ⟨Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by unfold NonNeg; decide +kernel, by unfold Balanced; decide +kernel⟩

/-- The shortlex-least loop at `C*` of the automaton of `1 / 4` whose length is `2` modulo
`4`. -/
def loopSix_four : List ℕ := [2, 1, 1, 1, 1, 5]

/-- The output path of `loopSix_four`. -/
def loopSixOut_four : List Bool :=
  [true, true, false, false, false, false, false, true, false, true, false]

/-- The fixed loop `loopSix_four`, checked by `decide` on this one word. -/
theorem loop_six_four : Letters loopSix_four ∧ Loop loopState_four true 1 loopSix_four := by
  refine ⟨by unfold Letters; decide +kernel, ⟨⟨3, rfl⟩, loopSixOut_four, ?_, by decide +kernel⟩⟩
  exact ⟨Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by unfold NonNeg; decide +kernel, by unfold Balanced; decide +kernel⟩

/-- Aperiodicity at `C*(3)`: a loop of length `2 m` for every `m ≥ 6`. -/
theorem loops_every_length_three (m : ℕ) (hm : 6 ≤ m) :
    ∃ g, Letters g ∧ Loop loopState_three false 2 g ∧ g.length = 2 * m := by
  obtain ⟨lS, hS⟩ := loop_six_three
  obtain ⟨lU, hU, -⟩ := loop_upper_three
  obtain ⟨l, h, e⟩ := loop_combine lS hS lU hU ((m - 4 * (m % 3)) / 3) (m % 3)
  refine ⟨_, l, h, ?_⟩
  rw [e]
  have e1 : loopSix_three.length = 6 := rfl
  have e2 : loopUpper_three.length = 8 := rfl
  rw [e1, e2]
  omega

/-- Aperiodicity at `C*(4)`: a loop of length `2 m` for every `m ≥ 6`. -/
theorem loops_every_length_four (m : ℕ) (hm : 6 ≤ m) :
    ∃ g, Letters g ∧ Loop loopState_four true 1 g ∧ g.length = 2 * m := by
  obtain ⟨lS, hS⟩ := loop_six_four
  obtain ⟨lU, hU, -⟩ := loop_upper_four
  obtain ⟨l, h, e⟩ := loop_combine lS hS lU hU ((m - 4 * (m % 3)) / 3) (m % 3)
  refine ⟨_, l, h, ?_⟩
  rw [e]
  have e1 : loopSix_four.length = 6 := rfl
  have e2 : loopUpper_four.length = 8 := rfl
  rw [e1, e2]
  omega

/-- Primitivity of the class of a configuration `C*` with loops of every length `2 m`,
`m ≥ m0`: a path `u` into `C*` and a path `v` out of it are joined by a path of every length
`|u| + 2 m + |v|`, `m ≥ m0`. -/
theorem class_paths {Bs B B' : Mat} {πs π : Bool} {r m0 : ℕ} {c c' : Option (Bool × ℕ)}
    {u v : List ℕ}
    (hloops : ∀ m, m0 ≤ m → ∃ g, Letters g ∧ Loop Bs πs r g ∧ g.length = 2 * m)
    (hu : CPath B π c u Bs (some (false, r))) (hπ : nextSym π u = πs)
    (hv : CPath Bs πs (some (false, r)) v B' c') (m : ℕ) (hm : m0 ≤ m) :
    ∃ g, CPath B π c g B' c' ∧ g.length = u.length + 2 * m + v.length := by
  obtain ⟨g, hl, hg, hlen⟩ := hloops m hm
  obtain ⟨hc, hn⟩ := cpath_of_loop hl hg
  have h1 : CPath B π c (u ++ g) Bs (some (false, r)) := cpath_append hu (by rw [hπ]; exact hc)
  have h2 : nextSym π (u ++ g) = πs := by rw [← nextSym_append, hπ, hn]
  refine ⟨u ++ g ++ v, cpath_append h1 (by rw [h2]; exact hv), ?_⟩
  simp only [List.length_append, hlen]

/-- The class of `C*(2)`: every length `|u| + 2 m + |v|` with `m ≥ 12`. -/
theorem class_paths_two {B B' : Mat} {π : Bool} {c c' : Option (Bool × ℕ)} {u v : List ℕ}
    (hu : CPath B π c u loopState_two (some (false, 1))) (hπ : nextSym π u = false)
    (hv : CPath loopState_two false (some (false, 1)) v B' c') (m : ℕ) (hm : 12 ≤ m) :
    ∃ g, CPath B π c g B' c' ∧ g.length = u.length + 2 * m + v.length :=
  class_paths loops_every_length_two hu hπ hv m hm

/-- The class of `C*(3)`: every length `|u| + 2 m + |v|` with `m ≥ 6`. -/
theorem class_paths_three {B B' : Mat} {π : Bool} {c c' : Option (Bool × ℕ)} {u v : List ℕ}
    (hu : CPath B π c u loopState_three (some (false, 2))) (hπ : nextSym π u = false)
    (hv : CPath loopState_three false (some (false, 2)) v B' c') (m : ℕ) (hm : 6 ≤ m) :
    ∃ g, CPath B π c g B' c' ∧ g.length = u.length + 2 * m + v.length :=
  class_paths loops_every_length_three hu hπ hv m hm

/-- The class of `C*(4)`: every length `|u| + 2 m + |v|` with `m ≥ 6`. -/
theorem class_paths_four {B B' : Mat} {π : Bool} {c c' : Option (Bool × ℕ)} {u v : List ℕ}
    (hu : CPath B π c u loopState_four (some (false, 1))) (hπ : nextSym π u = true)
    (hv : CPath loopState_four true (some (false, 1)) v B' c') (m : ℕ) (hm : 6 ≤ m) :
    ∃ g, CPath B π c g B' c' ∧ g.length = u.length + 2 * m + v.length :=
  class_paths loops_every_length_four hu hπ hv m hm

end ZarembaSeven
