import ZarembaSeven.LoopPeriod

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The pressure of the class of `C*` of the translate automaton of `1 / 2` at `t = 1 / 2` is
positive.

One letter of the automaton is computed: `runSyms` reads the symbols of a letter and peels `R`
and `L` factors after every symbol (`peelOut`), and ends with the check that the state is
nonnegative and row-balanced; every computed step is a path of the configuration graph
(`stepC_sound`). Along a list of checked edges `(i, a, j)` between the configurations of a table,
`wordsIdx E n i` lists the words of length `n` read from the configuration `i`; they are
pairwise distinct when the letters at each configuration are (`wordsIdx_nodup`). Since
`den (a :: w) ≤ (a + 1) den w`, a positive vector `v` with
`∑ (60 / (a + 1)) v j ≥ 66 v i` over the edges at every `i` gives
`(11 / 10) ^ n v i ≤ (max v) ∑ 1 / den w` over `wordsIdx E n i` (`wordsIdx_sum`): a
Collatz-Wielandt certificate. For the class of `C*(2)` (70 configurations, 292 edges) the
certificate holds, so the sum of `1 / den w` over the words of length `n` read in the class from
`C*(2)` is at least `(83562 / 1000001) (11 / 10) ^ n` (`class_pressure_two`).

Decide sites: the one certificate of the class of `C*(2)` (`tableTwo`, `edgesTwo`, `vecTwo`):
`edges_ok_two`, `det_ok_two`, `vec_ok_two`, `table_zero_two`. -/

deriving instance DecidableEq for Mat

/-- Peel `R` and `L` factors off the left of a matrix until it is row-balanced, at most `f`
times. -/
def peelOut : ℕ → Mat → Option (List Bool × Mat)
  | 0, _ => none
  | f + 1, M =>
    if (M.a < M.q ∧ M.b < M.s) ∨ (M.q < M.a ∧ M.s < M.b) then some ([], M)
    else if M.q ≤ M.a ∧ M.b ≤ M.s then
      (peelOut f ⟨M.q, M.b, M.a - M.q, M.s - M.b⟩).map fun p => (false :: p.1, p.2)
    else
      (peelOut f ⟨M.q - M.a, M.b - M.s, M.a, M.s⟩).map fun p => (true :: p.1, p.2)

theorem peelOut_sound : ∀ (f : ℕ) (M : Mat) (O : List Bool) (B : Mat),
    peelOut f M = some (O, B) → M = mul (lrMat O) B := by
  intro f
  induction f with
  | zero => intro M O B h; simp [peelOut] at h
  | succ f ih =>
    intro M O B h
    simp only [peelOut] at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [lrMat_nil, matI_mul]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, h3, h4⟩ := h
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      have e := ih _ _ _ h3
      rw [lrMat_false, Mat.mul_assoc, ← e]
      ext <;> simp only [mul, matL] <;> ring
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, h3, h4⟩ := h
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      have e := ih _ _ _ h3
      rw [lrMat_true, Mat.mul_assoc, ← e]
      ext <;> simp only [mul, matR] <;> ring

/-- Read the symbols `U` from the state `B`, peeling after every symbol; the end state is
checked to be nonnegative and row-balanced. -/
def runSyms : Mat → List Bool → Option (List Bool × Mat)
  | B, [] =>
    if (0 ≤ B.q ∧ 0 ≤ B.b ∧ 0 ≤ B.a ∧ 0 ≤ B.s) ∧
        ((B.a < B.q ∧ B.b < B.s) ∨ (B.q < B.a ∧ B.s < B.b)) then some ([], B) else none
  | B, x :: U =>
    match peelOut 64 (mul B (if x then matR else matL)) with
    | none => none
    | some (O1, B1) => (runSyms B1 U).map fun p => (O1 ++ p.1, p.2)

theorem runSyms_sound : ∀ (U : List Bool) (B : Mat) (O : List Bool) (B' : Mat),
    runSyms B U = some (O, B') → Run B U O B' := by
  intro U
  induction U with
  | nil =>
    intro B O B' h
    simp only [runSyms] at h
    split_ifs at h with h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by rw [lrMat_nil, mul_matI, matI_mul], h1.1, h1.2⟩
  | cons x U ih =>
    intro B O B' h
    simp only [runSyms] at h
    rcases hp : peelOut 64 (mul B (if x then matR else matL)) with _ | ⟨O1, B1⟩
    · simp [hp] at h
    · simp only [hp, Option.map_eq_some_iff] at h
      obtain ⟨p, h3, h4⟩ := h
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      have e1 := peelOut_sound _ _ _ _ hp
      have r := ih _ _ _ h3
      refine ⟨?_, r.2⟩
      calc mul B (lrMat (x :: U)) = mul (mul B (if x then matR else matL)) (lrMat U) := by
            rw [Mat.mul_assoc]; rfl
        _ = mul (lrMat O1) (mul B1 (lrMat U)) := by rw [e1, Mat.mul_assoc]
        _ = mul (lrMat (O1 ++ p.1)) p.2 := by rw [r.1, lrMat_append, Mat.mul_assoc]

/-- A configuration: state, next input symbol, output bookkeeping. -/
abbrev Cfg := Mat × Bool × Option (Bool × ℕ)

/-- One letter of the automaton, computed. -/
def stepC (x : Cfg) (a : ℕ) : Option Cfg :=
  match runSyms x.1 (List.replicate a x.2.1) with
  | none => none
  | some (O, B') =>
    match outRun x.2.2 O with
    | none => none
    | some c' => some (B', !x.2.1, some c')

theorem stepC_sound {x y : Cfg} {a : ℕ} (ha1 : 1 ≤ a) (ha5 : a ≤ 5) (h : stepC x a = some y) :
    CPath x.1 x.2.1 x.2.2 [a] y.1 y.2.2 ∧ y.2.1 = nextSym x.2.1 [a] := by
  unfold stepC at h
  rcases hr : runSyms x.1 (List.replicate a x.2.1) with _ | ⟨O, B'⟩
  · simp [hr] at h
  · rcases ho : outRun x.2.2 O with _ | c'
    · simp [hr, ho] at h
    · simp only [hr, ho, Option.some.injEq] at h
      subst h
      refine ⟨⟨?_, O, ?_, ho⟩, ?_⟩
      · intro z hz
        rw [List.mem_singleton] at hz
        subst hz
        exact ⟨ha1, ha5⟩
      · have r := runSyms_sound _ _ _ _ hr
        simpa [lrWord] using r
      · simp [nextSym]

/-- A checked edge `(i, a, j)` of a table: the letter is in `1..5` and the computed step from the
configuration `i` is the configuration `j`. -/
def edgeOk (T : List Cfg) (e : ℕ × ℕ × ℕ) : Bool :=
  decide (1 ≤ e.2.1) && decide (e.2.1 ≤ 5) &&
    match T[e.1]?, T[e.2.2]? with
    | some x, some y => decide (stepC x e.2.1 = some y)
    | _, _ => false

/-- The words of length `n` read from the configuration `i` along the edges `E`. -/
def wordsIdx (E : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, i =>
    (E.filter fun e => e.1 == i).flatMap fun e => (wordsIdx E n e.2.2).map (e.2.1 :: ·)

theorem mem_wordsIdx_succ {E : List (ℕ × ℕ × ℕ)} {n i : ℕ} {w : List ℕ} :
    w ∈ wordsIdx E (n + 1) i ↔
      ∃ e, (e ∈ E ∧ e.1 = i) ∧ ∃ w' ∈ wordsIdx E n e.2.2, e.2.1 :: w' = w := by
  rw [wordsIdx]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]

theorem cast_sum_map {α : Type} (l : List α) (f : α → ℕ) :
    (((l.map f).sum : ℕ) : ℚ) = (l.map fun x => (f x : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

theorem edgeOk_letters {T : List Cfg} {e : ℕ × ℕ × ℕ} (h : edgeOk T e = true) :
    1 ≤ e.2.1 ∧ e.2.1 ≤ 5 := by
  simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem edgeOk_step {T : List Cfg} {e : ℕ × ℕ × ℕ} (h : edgeOk T e = true) {x : Cfg}
    (hx : T[e.1]? = some x) : ∃ y, T[e.2.2]? = some y ∧ stepC x e.2.1 = some y := by
  simp only [edgeOk, Bool.and_eq_true, hx] at h
  obtain ⟨-, h⟩ := h
  rcases hy : T[e.2.2]? with _ | y
  · simp [hy] at h
  · simp only [hy, decide_eq_true_eq] at h
    exact ⟨y, rfl, h⟩

theorem wordsIdx_length (E : List (ℕ × ℕ × ℕ)) :
    ∀ n i, ∀ w ∈ wordsIdx E n i, w.length = n := by
  intro n
  induction n with
  | zero => intro i w hw; simp [wordsIdx] at hw; simp [hw]
  | succ n ih =>
    intro i w hw
    simp only [wordsIdx, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨e, -, w', hw', rfl⟩ := hw
    simp [ih _ _ hw']

theorem wordsIdx_letters (T : List Cfg) (E : List (ℕ × ℕ × ℕ)) (hE : ∀ e ∈ E, edgeOk T e = true) :
    ∀ n i, ∀ w ∈ wordsIdx E n i, ∀ x ∈ w, 1 ≤ x := by
  intro n
  induction n with
  | zero => intro i w hw; simp [wordsIdx] at hw; simp [hw]
  | succ n ih =>
    intro i w hw
    simp only [wordsIdx, List.mem_flatMap, List.mem_map, List.mem_filter] at hw
    obtain ⟨e, ⟨he, -⟩, w', hw', rfl⟩ := hw
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (edgeOk_letters (hE e he)).1
    · exact ih _ _ hw' x hx

/-- Every word of length `n + 1` read along checked edges from a configuration of the table is
a path of the configuration graph. -/
theorem wordsIdx_path (T : List Cfg) (E : List (ℕ × ℕ × ℕ)) (hE : ∀ e ∈ E, edgeOk T e = true) :
    ∀ n i x, T[i]? = some x → ∀ w ∈ wordsIdx E (n + 1) i,
      ∃ y : Cfg, CPath x.1 x.2.1 x.2.2 w y.1 y.2.2 := by
  intro n
  induction n with
  | zero =>
    intro i x hx w hw
    simp only [wordsIdx, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq,
      List.mem_singleton] at hw
    obtain ⟨e, ⟨he, rfl⟩, w', rfl, rfl⟩ := hw
    obtain ⟨y, -, hy⟩ := edgeOk_step (hE e he) hx
    obtain ⟨l1, l5⟩ := edgeOk_letters (hE e he)
    exact ⟨y, (stepC_sound l1 l5 hy).1⟩
  | succ n ih =>
    intro i x hx w hw
    rw [mem_wordsIdx_succ] at hw
    obtain ⟨e, ⟨he, rfl⟩, w', hw', rfl⟩ := hw
    obtain ⟨y, hyT, hy⟩ := edgeOk_step (hE e he) hx
    obtain ⟨l1, l5⟩ := edgeOk_letters (hE e he)
    obtain ⟨p1, p2⟩ := stepC_sound l1 l5 hy
    obtain ⟨z, hz⟩ := ih _ _ hyT w' hw'
    refine ⟨z, ?_⟩
    have := cpath_append p1 (by rw [← p2]; exact hz)
    simpa using this

theorem wordsIdx_nodup (E : List (ℕ × ℕ × ℕ))
    (hdet : ∀ i, ((E.filter fun e => e.1 == i).map fun e => e.2.1).Nodup) :
    ∀ n i, (wordsIdx E n i).Nodup := by
  intro n
  induction n with
  | zero => intro i; simp [wordsIdx]
  | succ n ih =>
    intro i
    simp only [wordsIdx]
    rw [List.nodup_flatMap]
    refine ⟨fun e _ => (ih _).map List.cons_injective, ?_⟩
    have hp := hdet i
    rw [List.Nodup, List.pairwise_map] at hp
    refine hp.imp ?_
    intro e e' hne w h1 h2
    obtain ⟨w1, -, rfl⟩ := List.mem_map.mp h1
    obtain ⟨w2, -, h⟩ := List.mem_map.mp h2
    exact hne (List.cons.inj h).1.symm

theorem num_le_den_pos : ∀ w : List ℕ, (∀ x ∈ w, 1 ≤ x) → num w ≤ den w ∧ 1 ≤ den w
  | [], _ => by simp [num, den]
  | k :: l, h => by
    obtain ⟨h1, h2⟩ := num_le_den_pos l fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hk : 1 ≤ k := h k List.mem_cons_self
    rw [den_cons, num]
    constructor <;> nlinarith

/-- The weighted sum `∑ 1 / den w` over a list of words. -/
def wsum (W : List (List ℕ)) : ℚ := (W.map fun w => (1 : ℚ) / den w).sum

theorem wsum_nonneg (W : List (List ℕ)) : 0 ≤ wsum W := by
  unfold wsum
  apply List.sum_nonneg
  intro x hx
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
  positivity

theorem wsum_cons_ge (a : ℕ) (ha : 1 ≤ a) (W : List (List ℕ)) (hW : ∀ w ∈ W, ∀ x ∈ w, 1 ≤ x) :
    ((60 / (a + 1) : ℕ) : ℚ) / 60 * wsum W ≤ wsum (W.map (a :: ·)) := by
  unfold wsum
  rw [List.map_map, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro w hw
  obtain ⟨h1, h2⟩ := num_le_den_pos w (hW w hw)
  have hd : (den (a :: w) : ℚ) ≤ (a + 1) * den w := by
    rw [den_cons]
    push_cast
    have : (num w : ℚ) ≤ den w := by exact_mod_cast h1
    nlinarith
  have hpos : (0 : ℚ) < den w := by exact_mod_cast h2
  have hpos' : (0 : ℚ) < den (a :: w) := by
    rw [den_cons]
    push_cast
    have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
    have hn : (0 : ℚ) ≤ num w := by positivity
    nlinarith
  have hwt : ((60 / (a + 1) : ℕ) : ℚ) * (a + 1) ≤ 60 := by
    have := Nat.div_mul_le_self 60 (a + 1)
    exact_mod_cast this
  simp only [Function.comp]
  rw [div_mul_eq_mul_div, mul_one_div, div_div, div_le_div_iff₀ (by positivity) hpos']
  nlinarith

theorem wsum_flatMap {α : Type} (l : List α) (F : α → List (List ℕ)) :
    wsum (l.flatMap F) = (l.map fun e => wsum (F e)).sum := by
  induction l with
  | nil => simp [wsum]
  | cons e l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [wsum, List.map_append, List.sum_append]

/-- The Collatz-Wielandt law: a positive vector with `∑ (60 / (a + 1)) v j ≥ 66 v i` over the
edges at every `i` gives `(11 / 10) ^ n v i ≤ V ∑ 1 / den w` over the words of length `n` from
`i`. -/
theorem wordsIdx_sum (E : List (ℕ × ℕ × ℕ)) (v : List ℕ) (V : ℕ)
    (hE1 : ∀ e ∈ E, 1 ≤ e.2.1) (hpos : ∀ n i, ∀ w ∈ wordsIdx E n i, ∀ x ∈ w, 1 ≤ x)
    (hV : ∀ i, v.getD i 0 ≤ V)
    (hv : ∀ i, 66 * v.getD i 0 ≤
      ((E.filter fun e => e.1 == i).map fun e => 60 / (e.2.1 + 1) * v.getD e.2.2 0).sum) :
    ∀ n i, (11 / 10 : ℚ) ^ n * v.getD i 0 ≤ V * wsum (wordsIdx E n i) := by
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
    have step : ∀ e ∈ F, ((60 / (e.2.1 + 1) : ℕ) : ℚ) / 60 * ((11 / 10 : ℚ) ^ n * v.getD e.2.2 0)
        ≤ V * wsum ((wordsIdx E n e.2.2).map (e.2.1 :: ·)) := by
      intro e he
      have h1 := ih e.2.2
      have h2 := wsum_cons_ge e.2.1 (hE1 e (List.mem_filter.mp he).1) (wordsIdx E n e.2.2)
        (hpos n e.2.2)
      have h3 : (0 : ℚ) ≤ ((60 / (e.2.1 + 1) : ℕ) : ℚ) / 60 := by positivity
      have hV0 : (0 : ℚ) ≤ V := by positivity
      calc ((60 / (e.2.1 + 1) : ℕ) : ℚ) / 60 * ((11 / 10 : ℚ) ^ n * v.getD e.2.2 0)
          ≤ ((60 / (e.2.1 + 1) : ℕ) : ℚ) / 60 * (V * wsum (wordsIdx E n e.2.2)) :=
            mul_le_mul_of_nonneg_left h1 h3
        _ = V * (((60 / (e.2.1 + 1) : ℕ) : ℚ) / 60 * wsum (wordsIdx E n e.2.2)) := by ring
        _ ≤ V * wsum ((wordsIdx E n e.2.2).map (e.2.1 :: ·)) :=
            mul_le_mul_of_nonneg_left h2 hV0
    have hsum := List.sum_le_sum step
    have hcast : 66 * (v.getD i 0 : ℚ) ≤
        (F.map fun e => ((60 / (e.2.1 + 1) : ℕ) : ℚ) * (v.getD e.2.2 0 : ℚ)).sum := by
      have h' : ((66 * v.getD i 0 : ℕ) : ℚ) ≤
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
        ((11 / 10 : ℚ) ^ n * v.getD e.2.2 0)).sum =
        (11 / 10 : ℚ) ^ n / 60 *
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
    have h11 : (0 : ℚ) ≤ (11 / 10 : ℚ) ^ n / 60 := by positivity
    calc (11 / 10 : ℚ) ^ (n + 1) * v.getD i 0 = (11 / 10 : ℚ) ^ n / 60 * (66 * v.getD i 0) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcast h11

/-- The 70 configurations of the class of `C*(2)`, ordered as in the guide (`C*(2)` first). -/
def tableTwo : List Cfg := [
   (⟨1, 0, 0, 4⟩, false, some (false, 1)), (⟨1, 0, 0, 4⟩, true, some (false, 4)),
   (⟨1, 0, 0, 4⟩, true, some (false, 5)), (⟨1, 0, 0, 4⟩, false, some (true, 1)),
   (⟨1, 1, 0, 4⟩, false, some (false, 1)), (⟨1, 1, 0, 4⟩, false, some (false, 2)),
   (⟨1, 1, 0, 4⟩, false, some (false, 3)), (⟨1, 1, 0, 4⟩, false, some (true, 1)),
   (⟨1, 2, 0, 4⟩, false, some (false, 1)), (⟨1, 2, 0, 4⟩, false, some (false, 2)),
   (⟨1, 2, 0, 4⟩, false, some (false, 3)), (⟨1, 2, 0, 4⟩, false, some (false, 4)),
   (⟨1, 3, 0, 4⟩, false, some (false, 1)), (⟨1, 3, 0, 4⟩, false, some (false, 2)),
   (⟨1, 3, 0, 4⟩, false, some (false, 3)), (⟨1, 3, 0, 4⟩, false, some (false, 4)),
   (⟨2, 0, 1, 2⟩, true, some (false, 1)), (⟨2, 0, 1, 2⟩, true, some (false, 2)),
   (⟨2, 0, 1, 2⟩, true, some (false, 3)), (⟨2, 0, 1, 2⟩, true, some (false, 4)),
   (⟨2, 0, 1, 2⟩, true, some (false, 5)), (⟨2, 0, 1, 2⟩, true, some (true, 1)),
   (⟨2, 0, 1, 2⟩, false, some (true, 2)), (⟨2, 0, 1, 2⟩, false, some (true, 3)),
   (⟨2, 0, 1, 2⟩, false, some (true, 4)), (⟨2, 0, 1, 2⟩, false, some (true, 5)),
   (⟨2, 1, 0, 2⟩, false, some (false, 1)), (⟨2, 1, 0, 2⟩, true, some (false, 2)),
   (⟨2, 1, 0, 2⟩, true, some (false, 3)), (⟨2, 1, 0, 2⟩, true, some (false, 4)),
   (⟨2, 1, 0, 2⟩, true, some (false, 5)), (⟨2, 1, 0, 2⟩, false, some (true, 1)),
   (⟨2, 1, 0, 2⟩, false, some (true, 2)), (⟨2, 1, 0, 2⟩, false, some (true, 3)),
   (⟨2, 1, 0, 2⟩, false, some (true, 4)), (⟨2, 1, 0, 2⟩, false, some (true, 5)),
   (⟨2, 2, 1, 3⟩, false, some (false, 1)), (⟨2, 2, 1, 3⟩, false, some (false, 2)),
   (⟨2, 2, 1, 3⟩, false, some (false, 3)), (⟨2, 2, 1, 3⟩, false, some (false, 4)),
   (⟨2, 2, 1, 3⟩, false, some (true, 1)), (⟨2, 2, 1, 3⟩, false, some (true, 2)),
   (⟨2, 2, 1, 3⟩, false, some (true, 3)), (⟨2, 2, 1, 3⟩, false, some (true, 4)),
   (⟨2, 2, 1, 3⟩, false, some (true, 5)), (⟨3, 1, 2, 2⟩, true, some (false, 1)),
   (⟨3, 1, 2, 2⟩, true, some (false, 2)), (⟨3, 1, 2, 2⟩, true, some (false, 3)),
   (⟨3, 1, 2, 2⟩, true, some (false, 4)), (⟨3, 1, 2, 2⟩, true, some (false, 5)),
   (⟨3, 1, 2, 2⟩, true, some (true, 1)), (⟨3, 1, 2, 2⟩, true, some (true, 2)),
   (⟨3, 1, 2, 2⟩, true, some (true, 3)), (⟨3, 1, 2, 2⟩, true, some (true, 4)),
   (⟨4, 0, 0, 1⟩, true, some (false, 1)), (⟨4, 0, 0, 1⟩, true, some (true, 1)),
   (⟨4, 0, 0, 1⟩, false, some (true, 4)), (⟨4, 0, 0, 1⟩, false, some (true, 5)),
   (⟨4, 0, 1, 1⟩, true, some (false, 1)), (⟨4, 0, 1, 1⟩, true, some (true, 1)),
   (⟨4, 0, 1, 1⟩, true, some (true, 2)), (⟨4, 0, 1, 1⟩, true, some (true, 3)),
   (⟨4, 0, 2, 1⟩, true, some (true, 1)), (⟨4, 0, 2, 1⟩, true, some (true, 2)),
   (⟨4, 0, 2, 1⟩, true, some (true, 3)), (⟨4, 0, 2, 1⟩, true, some (true, 4)),
   (⟨4, 0, 3, 1⟩, true, some (true, 1)), (⟨4, 0, 3, 1⟩, true, some (true, 2)),
   (⟨4, 0, 3, 1⟩, true, some (true, 3)), (⟨4, 0, 3, 1⟩, true, some (true, 4))]

/-- The 292 edges `(i, a, j)` of the class of `C*(2)`. -/
def edgesTwo : List (ℕ × ℕ × ℕ) := [
   (0, 1, 2), (1, 2, 11), (1, 3, 15), (1, 4, 3), (1, 5, 7), (2, 4, 3), (2, 5, 7), (3, 1, 1),
   (4, 1, 28), (4, 2, 47), (4, 3, 55), (4, 4, 59), (4, 5, 62), (5, 1, 29), (5, 2, 48), (5, 3, 55),
   (5, 4, 59), (5, 5, 62), (6, 1, 30), (6, 2, 49), (7, 1, 27), (7, 2, 46), (7, 3, 55), (7, 4, 59),
   (7, 5, 62), (8, 1, 21), (8, 2, 16), (8, 3, 17), (8, 4, 18), (8, 5, 19), (9, 1, 21), (9, 2, 16),
   (9, 3, 17), (9, 4, 18), (9, 5, 19), (10, 1, 21), (10, 2, 16), (10, 3, 17), (10, 4, 18),
   (10, 5, 19), (11, 1, 21), (11, 2, 16), (11, 3, 17), (11, 4, 18), (11, 5, 19), (12, 2, 61),
   (12, 3, 64), (12, 4, 68), (12, 5, 54), (13, 2, 61), (13, 3, 64), (13, 4, 68), (13, 5, 54),
   (14, 2, 61), (14, 3, 64), (14, 4, 68), (14, 5, 54), (15, 2, 61), (15, 3, 64), (15, 4, 68),
   (15, 5, 54), (16, 1, 36), (16, 2, 0), (16, 3, 4), (16, 4, 8), (16, 5, 12), (17, 1, 37),
   (17, 2, 0), (17, 3, 4), (17, 4, 8), (17, 5, 12), (18, 1, 38), (18, 2, 0), (18, 3, 4),
   (18, 4, 8), (18, 5, 12), (19, 1, 39), (19, 2, 0), (19, 3, 4), (19, 4, 8), (19, 5, 12),
   (20, 2, 0), (20, 3, 4), (20, 4, 8), (20, 5, 12), (21, 1, 40), (21, 2, 0), (21, 3, 4),
   (21, 4, 8), (21, 5, 12), (22, 1, 16), (22, 2, 17), (22, 3, 18), (22, 4, 19), (22, 5, 20),
   (23, 1, 16), (23, 2, 17), (23, 3, 18), (23, 4, 19), (23, 5, 20), (24, 1, 16), (24, 2, 17),
   (24, 3, 18), (24, 4, 19), (24, 5, 20), (25, 1, 16), (25, 2, 17), (25, 3, 18), (25, 4, 19),
   (25, 5, 20), (26, 1, 45), (26, 2, 55), (26, 3, 59), (26, 4, 62), (26, 5, 66), (27, 1, 31),
   (27, 2, 32), (27, 3, 33), (27, 4, 34), (27, 5, 35), (28, 1, 31), (28, 2, 32), (28, 3, 33),
   (28, 4, 34), (28, 5, 35), (29, 1, 31), (29, 2, 32), (29, 3, 33), (29, 4, 34), (29, 5, 35),
   (30, 1, 31), (30, 2, 32), (30, 3, 33), (30, 4, 34), (30, 5, 35), (31, 1, 50), (31, 2, 55),
   (31, 3, 59), (31, 4, 62), (31, 5, 66), (32, 1, 51), (32, 2, 55), (32, 3, 59), (32, 4, 62),
   (32, 5, 66), (33, 1, 52), (33, 2, 55), (33, 3, 59), (33, 4, 62), (33, 5, 66), (34, 1, 53),
   (34, 2, 55), (34, 3, 59), (34, 4, 62), (34, 5, 66), (35, 2, 55), (35, 3, 59), (35, 4, 62),
   (35, 5, 66), (36, 2, 60), (36, 3, 63), (36, 4, 67), (36, 5, 54), (37, 2, 60), (37, 3, 63),
   (37, 4, 67), (37, 5, 54), (38, 2, 60), (38, 3, 63), (38, 4, 67), (38, 5, 54), (39, 2, 60),
   (39, 3, 63), (39, 4, 67), (39, 5, 54), (40, 2, 60), (40, 3, 63), (40, 4, 67), (40, 5, 54),
   (41, 2, 60), (41, 3, 63), (41, 4, 67), (41, 5, 54), (42, 2, 60), (42, 3, 63), (42, 4, 67),
   (42, 5, 54), (43, 2, 60), (43, 3, 63), (43, 4, 67), (43, 5, 54), (44, 2, 60), (44, 3, 63),
   (44, 4, 67), (44, 5, 54), (45, 2, 5), (45, 3, 9), (45, 4, 13), (45, 5, 3), (46, 2, 5),
   (46, 3, 9), (46, 4, 13), (46, 5, 3), (47, 2, 5), (47, 3, 9), (47, 4, 13), (47, 5, 3),
   (48, 2, 5), (48, 3, 9), (48, 4, 13), (48, 5, 3), (49, 2, 5), (49, 3, 9), (49, 4, 13),
   (49, 5, 3), (50, 2, 5), (50, 3, 9), (50, 4, 13), (50, 5, 3), (51, 2, 5), (51, 3, 9),
   (51, 4, 13), (51, 5, 3), (52, 2, 5), (52, 3, 9), (52, 4, 13), (52, 5, 3), (53, 2, 5),
   (53, 3, 9), (53, 4, 13), (53, 5, 3), (54, 1, 56), (55, 1, 57), (56, 2, 65), (56, 3, 69),
   (56, 4, 54), (56, 5, 58), (57, 4, 54), (57, 5, 58), (58, 1, 22), (58, 2, 41), (58, 3, 0),
   (58, 4, 4), (58, 5, 8), (59, 1, 23), (59, 2, 42), (59, 3, 0), (59, 4, 4), (59, 5, 8),
   (60, 1, 24), (60, 2, 43), (60, 3, 0), (60, 4, 4), (60, 5, 8), (61, 1, 25), (61, 2, 44),
   (62, 1, 26), (62, 2, 31), (62, 3, 32), (62, 4, 33), (62, 5, 34), (63, 1, 26), (63, 2, 31),
   (63, 3, 32), (63, 4, 33), (63, 5, 34), (64, 1, 26), (64, 2, 31), (64, 3, 32), (64, 4, 33),
   (64, 5, 34), (65, 1, 26), (65, 2, 31), (65, 3, 32), (65, 4, 33), (65, 5, 34), (66, 2, 6),
   (66, 3, 10), (66, 4, 14), (66, 5, 3), (67, 2, 6), (67, 3, 10), (67, 4, 14), (67, 5, 3),
   (68, 2, 6), (68, 3, 10), (68, 4, 14), (68, 5, 3), (69, 2, 6), (69, 3, 10), (69, 4, 14),
   (69, 5, 3)]

/-- The Collatz-Wielandt vector of the class of `C*(2)`. -/
def vecTwo : List ℕ := [
   83562, 603962, 188191, 268176, 949671, 949671, 614438, 949671, 1000001, 1000001, 1000001,
   1000001, 539394, 539394, 539394, 539394, 776591, 776591, 776591, 776591, 493022, 776591,
   958030, 958030, 958030, 958030, 776591, 958030, 958030, 958030, 958030, 776591, 776591, 776591,
   776591, 493022, 638629, 638629, 638629, 638629, 638629, 638629, 638629, 638629, 638629, 638629,
   638629, 638629, 638629, 638629, 638629, 638629, 638629, 638629, 268176, 83562, 603962, 188191,
   949671, 949671, 949671, 614438, 1000001, 1000001, 1000001, 1000001, 539394, 539394, 539394,
   539394]

/-- The edges of the class of `C*(2)` are steps of the automaton, checked by `decide` on this one
certificate. -/
theorem edges_ok_two : edgesTwo.all (edgeOk tableTwo) = true := by decide +kernel

/-- The letters at each configuration are pairwise distinct, checked by `decide` on this one
certificate. -/
theorem det_ok_two : (List.range 70).all (fun i =>
    decide ((edgesTwo.filter fun e => e.1 == i).map fun e => e.2.1).Nodup) = true ∧
      edgesTwo.all (fun e => decide (e.1 < 70)) = true := by
  constructor <;> decide +kernel

/-- The vector inequality `∑ (60 / (a + 1)) v j ≥ 66 v i` and the bound `v i ≤ 1000001`,
checked by `decide` on this one certificate. -/
theorem vec_ok_two : vecTwo.length = 70 ∧ (List.range 70).all (fun i =>
    decide (66 * vecTwo.getD i 0 ≤ ((edgesTwo.filter fun e => e.1 == i).map
      fun e => 60 / (e.2.1 + 1) * vecTwo.getD e.2.2 0).sum) &&
    decide (vecTwo.getD i 0 ≤ 1000001)) = true ∧ vecTwo.getD 0 0 = 83562 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The first configuration of the table is `C*(2)`. -/
theorem table_zero_two : tableTwo[0]? = some (loopState_two, false, some (false, 1)) := by
  decide +kernel

/-- The pressure at `s = 2`: the words of length `n` read along the class of `C*(2)` from `C*(2)`
are pairwise distinct, those of positive length are paths of the configuration graph from
`C*(2)`, and `∑ 1 / den w ≥ (83562 / 1000001) (11 / 10) ^ n`. -/
theorem class_pressure_two (n : ℕ) :
    (11 / 10 : ℚ) ^ n * 83562 ≤ 1000001 * wsum (wordsIdx edgesTwo n 0) ∧
      (wordsIdx edgesTwo n 0).Nodup ∧
      (∀ w ∈ wordsIdx edgesTwo n 0, w.length = n) ∧
      ∀ w ∈ wordsIdx edgesTwo (n + 1) 0,
        ∃ y : Cfg, CPath loopState_two false (some (false, 1)) w y.1 y.2.2 := by
  have hE : ∀ e ∈ edgesTwo, edgeOk tableTwo e = true := List.all_eq_true.mp edges_ok_two
  obtain ⟨hd1, hd2⟩ := det_ok_two
  obtain ⟨hlen, hvc, hv0⟩ := vec_ok_two
  have hpos := wordsIdx_letters tableTwo edgesTwo hE
  have hdet : ∀ i, ((edgesTwo.filter fun e => e.1 == i).map fun e => e.2.1).Nodup := by
    intro i
    by_cases hi : i < 70
    · have := List.all_eq_true.mp hd1 i (List.mem_range.mpr hi)
      simpa using this
    · have hnil : (edgesTwo.filter fun e => e.1 == i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        have := List.all_eq_true.mp hd2 e he
        simp only [decide_eq_true_eq] at this
        simp only [beq_iff_eq]
        omega
      rw [hnil]
      simp
  have hcheck := List.all_eq_true.mp hvc
  have hV : ∀ i, vecTwo.getD i 0 ≤ 1000001 := by
    intro i
    by_cases hi : i < 70
    · have := hcheck i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    · rw [List.getD_eq_default _ _ (by omega)]
      omega
  have hv : ∀ i, 66 * vecTwo.getD i 0 ≤ ((edgesTwo.filter fun e => e.1 == i).map
      fun e => 60 / (e.2.1 + 1) * vecTwo.getD e.2.2 0).sum := by
    intro i
    by_cases hi : i < 70
    · have := hcheck i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    · rw [List.getD_eq_default _ _ (by omega)]
      omega
  have hE1 : ∀ e ∈ edgesTwo, 1 ≤ e.2.1 := fun e he => (edgeOk_letters (hE e he)).1
  have hs := wordsIdx_sum edgesTwo vecTwo 1000001 hE1 hpos hV hv n 0
  rw [hv0] at hs
  refine ⟨by exact_mod_cast hs, wordsIdx_nodup edgesTwo hdet n 0,
    wordsIdx_length edgesTwo n 0, ?_⟩
  exact wordsIdx_path tableTwo edgesTwo hE n 0 _ table_zero_two

end ZarembaSeven
