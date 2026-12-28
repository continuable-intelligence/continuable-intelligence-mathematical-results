import ZarembaSeven.MoebiusLetters

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Normal forms of Moebius states, the exact fold transducer, and the product walk of one class.

* `carries_scaleMat`: a common nonzero factor does not change what a state carries.
* `writes_scaleMat`: a common positive factor does not change what a state writes;
  `not_writes_neg_scaleMat`: a negative factor removes every write, so a run with writes is
  invariant under positive factors only (`letterRun_scaleMat`).
* `NormRun`: runs with rescaling steps by nonzero factors; `normRun_carries` and
  `normRun_first_cut` are the laws `path_carries` and `path_first_cut` for them.
* `normalForm`: the entries divided by their greatest common divisor and the sign making the
  lower-left entry positive; `normalForm_scale` writes every state as a nonzero multiple of it.
* `carries_affine`: the start state `[[D, 0], [B, A]]` carries every word of `γ = e / g` to every
  word of `(A γ + B) / D`; `carries_fold_point` is the case of
  `x = (2N γ + (2j + 1) N + 7) / (8N)`, `N = 2 · 7 ^ 9 + 1`, and `fold_point_value` reads it as
  `x = (2γ + 2j + 1) / 8 + 7 / (8N)`.
* `junction_value`: `[0; W, z] = p_n / q_n + δ` for the word `W ++ [c]` of denominator `q_n`
  when `z (ε q_n - δ q_n ^ 2 q_(n-1)) = ε q_n c + δ q_n ^ 2 q_(n-2)`,
  `ε = p_(n-1) q_(n-2) - p_(n-2) q_(n-1)`.
* `productWalk_three_two_three`, `productWalk_three_two_seven`: the product of the transducers of
  `7/2 - 3 - γ`, `(γ + 2)/4`, `x` and `(γ + 3)/4` with the mod-16 middle laws, read on the
  letters one to five, has no path of length eight, and no path and no forced word has
  denominator `7 ^ 4`, at both residues `B = 3, 7` (one fixed object each, `decide +kernel`).
-/

/-- A state multiplied by a common factor. -/
def scaleMat (c : ℤ) (S : Mat) : Mat := ⟨c * S.q, c * S.b, c * S.a, c * S.s⟩

theorem mul_scaleMat (c : ℤ) (S X : Mat) : mul (scaleMat c S) X = scaleMat c (mul S X) := by
  ext <;> simp only [mul, scaleMat] <;> ring

theorem scaleMat_scaleMat (c d : ℤ) (S : Mat) :
    scaleMat c (scaleMat d S) = scaleMat (c * d) S := by
  ext <;> simp only [scaleMat] <;> ring

theorem readStep_scaleMat (c : ℤ) (S : Mat) (w : ℕ) :
    readStep (scaleMat c S) w = scaleMat c (readStep S w) :=
  mul_scaleMat c S (mat [w])

theorem writeStep_scaleMat (c : ℤ) (S : Mat) (o : ℕ) :
    writeStep (scaleMat c S) o = scaleMat c (writeStep S o) := by
  ext <;> simp only [writeStep, scaleMat] <;> ring

theorem carries_scaleMat (c : ℤ) (hc : c ≠ 0) (S : Mat) (v u : List ℕ) :
    Carries (scaleMat c S) v u ↔ Carries S v u := by
  unfold Carries
  rw [mul_scaleMat]
  simp only [scaleMat]
  constructor
  · intro h
    apply mul_left_cancel₀ hc
    linear_combination h
  · intro h
    linear_combination c * h

theorem writes_scaleMat (c : ℤ) (hc : 0 < c) (S : Mat) (o : ℕ) :
    Writes (scaleMat c S) o ↔ Writes S o := by
  have l : ∀ x y : ℤ, c * x ≤ c * y ↔ x ≤ y :=
    fun x y => ⟨fun h => le_of_mul_le_mul_left h hc, fun h => mul_le_mul_of_nonneg_left h hc.le⟩
  have m : ∀ x y : ℤ, c * x < c * y ↔ x < y :=
    fun x y => ⟨fun h => lt_of_mul_lt_mul_left h hc.le, fun h => mul_lt_mul_of_pos_left h hc⟩
  unfold Writes
  simp only [scaleMat]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨(m 0 _).1 (by linarith), (m 0 _).1 (by linarith), (l _ _).1 (by linarith),
      (m _ _).1 (by linarith), (l _ _).1 (by linarith), (m _ _).1 (by linarith)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by linarith [(m 0 _).2 h1], by linarith [(m 0 _).2 h2], by linarith [(l _ _).2 h3],
      by linarith [(m _ _).2 h4], by linarith [(l _ _).2 h5], by linarith [(m _ _).2 h6]⟩

theorem not_writes_neg_scaleMat (c : ℤ) (hc : c < 0) (S : Mat) (o : ℕ) (h : Writes S o) :
    ¬ Writes (scaleMat c S) o := by
  rintro ⟨h1, -⟩
  obtain ⟨h1', -⟩ := h
  simp only [scaleMat] at h1
  nlinarith

theorem letterRun_scaleMat (c : ℤ) (hc : 0 < c) (S : Mat) (x y : List ℕ) (S' : Mat)
    (hp : LetterRun S x y S') : LetterRun (scaleMat c S) x y (scaleMat c S') := by
  induction hp with
  | nil S => exact LetterRun.nil _
  | read S w x y S' _ ih =>
    refine LetterRun.read _ w x y _ ?_
    rw [readStep_scaleMat]
    exact ih
  | write S o x y S' hw _ ih =>
    refine LetterRun.write _ o x y _ ((writes_scaleMat c hc S o).2 hw) ?_
    rw [writeStep_scaleMat]
    exact ih

/-- Runs of reads, writes and rescalings by nonzero factors. -/
inductive NormRun : Mat → List ℕ → List ℕ → Mat → Prop
  | nil (S : Mat) : NormRun S [] [] S
  | read (S : Mat) (w : ℕ) (x y : List ℕ) (S' : Mat) :
      NormRun (readStep S w) x y S' → NormRun S (w :: x) y S'
  | write (S : Mat) (o : ℕ) (x y : List ℕ) (S' : Mat) :
      Writes S o → NormRun (writeStep S o) x y S' → NormRun S x (o :: y) S'
  | rescale (S T : Mat) (c : ℤ) (x y : List ℕ) (S' : Mat) :
      c ≠ 0 → S = scaleMat c T → NormRun T x y S' → NormRun S x y S'

theorem normRun_of_letterRun (S : Mat) (x y : List ℕ) (S' : Mat) (hp : LetterRun S x y S') :
    NormRun S x y S' := by
  induction hp with
  | nil S => exact NormRun.nil S
  | read S w x y S' _ ih => exact NormRun.read S w x y S' ih
  | write S o x y S' hw _ ih => exact NormRun.write S o x y S' hw ih

theorem normRun_ended (S : Mat) (x y : List ℕ) (S' : Mat) (hp : NormRun S x y S') :
    ∀ v, Pos (x ++ v) → Carries S (x ++ v) [] → y = [] ∧ Carries S' v [] := by
  induction hp with
  | nil S => exact fun v _ hc => ⟨rfl, hc⟩
  | read S w x y S' _ ih =>
    intro v hv hc
    have hv' : Pos (x ++ v) := fun z hz => hv z (List.mem_cons_of_mem _ hz)
    exact ih v hv' ((carries_read S w (x ++ v) []).1 hc)
  | write S o x y S' hw _ _ =>
    intro v hv hc
    exfalso
    obtain ⟨hA, -, -⟩ := writes_floor S o hw (x ++ v) hv
    have e0 : (mat ([] : List ℕ)).a = 0 := rfl
    have e1 : (mat ([] : List ℕ)).q = 1 := rfl
    unfold Carries at hc
    rw [e0, e1] at hc
    linarith
  | rescale S T c x y S' hc0 hST _ ih =>
    intro v hv hc
    rw [hST] at hc
    exact ih v hv ((carries_scaleMat c hc0 T (x ++ v) []).1 hc)

theorem normRun_carries (S : Mat) (x y : List ℕ) (S' : Mat) (hp : NormRun S x y S') :
    ∀ v u, Pos (x ++ v) → Pos u → Carries S (x ++ v) u →
      (∃ u', u = y ++ u' ∧ Carries S' v u') ∨
        (∃ y₀ k, y = y₀ ++ [k + 1] ∧ u = y₀ ++ [k, 1] ∧ Carries S' v []) := by
  induction hp with
  | nil S => exact fun v u _ _ hc => Or.inl ⟨u, rfl, hc⟩
  | read S w x y S' _ ih =>
    intro v u hv hu hc
    have hv' : Pos (x ++ v) := fun z hz => hv z (List.mem_cons_of_mem _ hz)
    exact ih v u hv' hu ((carries_read S w (x ++ v) u).1 hc)
  | write S o x y S' hw hp ih =>
    intro v u hv hu hc
    rcases carries_write S o hw (x ++ v) u hv hu hc with ⟨u'', rfl, hc''⟩ | ⟨k, hk, rfl, hc0⟩
    · have hu'' : Pos u'' := fun z hz => hu z (List.mem_cons_of_mem _ hz)
      rcases ih v u'' hv hu'' hc'' with ⟨u', rfl, hc'⟩ | ⟨y₀, k, rfl, rfl, hc'⟩
      · exact Or.inl ⟨u', rfl, hc'⟩
      · exact Or.inr ⟨o :: y₀, k, rfl, rfl, hc'⟩
    · obtain ⟨rfl, hc'⟩ := normRun_ended _ x y S' hp v hv hc0
      exact Or.inr ⟨[], k, by rw [← hk]; rfl, rfl, hc'⟩
  | rescale S T c x y S' hc0 hST _ ih =>
    intro v u hv hu hc
    rw [hST] at hc
    exact ih v u hv hu ((carries_scaleMat c hc0 T (x ++ v) u).1 hc)

theorem normRun_first_cut (S : Mat) (x y : List ℕ) (o : ℕ) (S' : Mat)
    (hp : NormRun S x (y ++ [o]) S') (ho : 6 ≤ o) (v u : List ℕ) (hv : Pos (x ++ v))
    (hu : Letters u) (hc : Carries S (x ++ v) u) :
    o = 6 ∧ u = y ++ [5, 1] ∧ Carries S' v [] := by
  have hu' : Pos u := fun z hz => (hu z hz).1
  rcases normRun_carries S x (y ++ [o]) S' hp v u hv hu' hc with
    ⟨u', rfl, -⟩ | ⟨y₀, k, he, rfl, hc'⟩
  · exfalso
    have := (hu o (by simp)).2
    omega
  · obtain ⟨rfl, hk⟩ := List.append_inj' he rfl
    have hko : o = k + 1 := by simpa using hk
    have h5 : k ≤ 5 := (hu k (by simp)).2
    have hk5 : k = 5 := by omega
    subst hk5
    exact ⟨by omega, rfl, hc'⟩

/-- The greatest common divisor of the four entries. -/
def gcdMat (S : Mat) : ℤ := ((Int.gcd S.q S.b).gcd (Int.gcd S.a S.s) : ℕ)

/-- The entries divided by `g` (unchanged when `g = 0`). -/
def divMat (S : Mat) (g : ℤ) : Mat :=
  if g = 0 then S else ⟨S.q / g, S.b / g, S.a / g, S.s / g⟩

/-- The sign making the lower-left entry positive, or the lower-right one nonnegative when the
lower-left entry is zero. -/
def signMat (T : Mat) : Mat :=
  if T.a < 0 ∨ (T.a = 0 ∧ T.s < 0) then scaleMat (-1) T else T

/-- The normal form of a state. -/
def normalForm (S : Mat) : Mat := signMat (divMat S (gcdMat S))

theorem divMat_gcdMat_scale (S : Mat) :
    ∃ c : ℤ, c ≠ 0 ∧ S = scaleMat c (divMat S (gcdMat S)) := by
  have dq : gcdMat S ∣ S.q :=
    (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_left _ _)
  have db : gcdMat S ∣ S.b :=
    (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_right _ _)
  have da : gcdMat S ∣ S.a :=
    (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)).trans (Int.gcd_dvd_left _ _)
  have ds : gcdMat S ∣ S.s :=
    (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)).trans (Int.gcd_dvd_right _ _)
  by_cases h0 : gcdMat S = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [divMat, if_pos h0]
    ext <;> simp [scaleMat]
  · refine ⟨gcdMat S, h0, ?_⟩
    rw [divMat, if_neg h0]
    ext <;> simp only [scaleMat]
    · exact (Int.mul_ediv_cancel' dq).symm
    · exact (Int.mul_ediv_cancel' db).symm
    · exact (Int.mul_ediv_cancel' da).symm
    · exact (Int.mul_ediv_cancel' ds).symm

theorem signMat_scale (T : Mat) : ∃ c : ℤ, c ≠ 0 ∧ T = scaleMat c (signMat T) := by
  unfold signMat
  split_ifs
  · refine ⟨-1, by norm_num, ?_⟩
    rw [scaleMat_scaleMat]
    ext <;> simp [scaleMat]
  · refine ⟨1, one_ne_zero, ?_⟩
    ext <;> simp [scaleMat]

theorem normalForm_scale (S : Mat) : ∃ c : ℤ, c ≠ 0 ∧ S = scaleMat c (normalForm S) := by
  obtain ⟨c, hc, h1⟩ := divMat_gcdMat_scale S
  obtain ⟨d, hd, h2⟩ := signMat_scale (divMat S (gcdMat S))
  refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
  rw [normalForm, ← scaleMat_scaleMat, ← h2, ← h1]

theorem carries_affine (D B A g e : ℤ) (hg : g ≠ 0) (w u : List ℕ)
    (hw : (mat w).a * g = e * (mat w).q)
    (hu : (mat u).a * (D * g) = (B * g + A * e) * (mat u).q) :
    Carries ⟨D, 0, B, A⟩ w u := by
  unfold Carries
  simp only [mul]
  apply mul_right_cancel₀ hg
  linear_combination (mat w).q * hu - A * (mat u).q * hw

theorem carries_fold_point (j g e : ℤ) (hg : g ≠ 0) (w u : List ℕ)
    (hw : (mat w).a * g = e * (mat w).q)
    (hu : (mat u).a * (8 * (2 * 7 ^ 9 + 1) * g) =
      (((2 * j + 1) * (2 * 7 ^ 9 + 1) + 7) * g + 2 * (2 * 7 ^ 9 + 1) * e) * (mat u).q) :
    Carries ⟨8 * (2 * 7 ^ 9 + 1), 0, (2 * j + 1) * (2 * 7 ^ 9 + 1) + 7, 2 * (2 * 7 ^ 9 + 1)⟩
      w u :=
  carries_affine _ _ _ g e hg w u hw hu

theorem fold_point_value (j γ : ℚ) :
    (2 * (2 * 7 ^ 9 + 1) * γ + ((2 * j + 1) * (2 * 7 ^ 9 + 1) + 7)) / (8 * (2 * 7 ^ 9 + 1)) =
      (2 * γ + 2 * j + 1) / 8 + 7 / (8 * (2 * 7 ^ 9 + 1)) := by
  ring

theorem junction_value (W : List ℕ) (c : ℕ) (δ z : ℚ)
    (hQ : ((mat (W ++ [c])).q : ℚ) ≠ 0)
    (hz : z * ((((mat W).a * (mat W).b - (mat W).s * (mat W).q : ℤ) : ℚ) *
          (mat (W ++ [c])).q - δ * ((mat (W ++ [c])).q : ℚ) ^ 2 * (mat W).q) =
      (((mat W).a * (mat W).b - (mat W).s * (mat W).q : ℤ) : ℚ) * (mat (W ++ [c])).q * c +
        δ * ((mat (W ++ [c])).q : ℚ) ^ 2 * (mat W).b) :
    (((mat (W ++ [c])).a : ℚ) / (mat (W ++ [c])).q + δ) * ((mat W).q * z + (mat W).b) =
      (mat W).a * z + (mat W).s := by
  have e : mat (W ++ [c]) =
      ⟨c * (mat W).q + (mat W).b, (mat W).q, c * (mat W).a + (mat W).s, (mat W).a⟩ := by
    rw [mat_append, mat_single]
    ext <;> simp only [mul] <;> ring
  rw [e] at hQ hz ⊢
  push_cast at hQ hz ⊢
  rw [div_add' _ _ _ hQ, div_mul_eq_mul_div, div_eq_iff hQ]
  apply mul_left_cancel₀ hQ
  linear_combination (-1 : ℚ) * hz


/-- The outcome of the writes after one read: the state goes on, the image is cut, the input is
forced to end (tail `[]`) or to end with one more letter (tail `[1]`), or the fuel ran out. -/
inductive Drained
  | live (S : Mat) (count : ℕ)
  | cut
  | forced (tails : List (List ℕ))
  | stuck

/-- The writes of one transducer: the letter `o` is written when the remainder at `t = ∞` and
at `t = 1` has the same floor `o`; a letter `o ≤ 0` or `o ≥ 7` cuts; `o = 6` cuts unless
`R(∞) = 6` or `R(1) = 6`; the tail transducer writes its first letter freely and admits `6`
as its second letter. -/
def drainWrites (tail : Bool) : ℕ → Mat → ℕ → Drained
  | 0, _, _ => Drained.stuck
  | fuel + 1, S, count =>
    if 0 < S.a ∧ 0 < S.a + S.s then
      if S.q / S.a = (S.q + S.b) / (S.a + S.s) then
        if S.q / S.a ≤ 0 then Drained.cut
        else if S.q / S.a ≤ 5 ∨ (tail = true ∧ count = 0) ∨
            (tail = true ∧ count = 1 ∧ S.q / S.a = 6) then
          drainWrites tail fuel (normalForm (writeStep S (S.q / S.a).toNat)) (count + 1)
        else if S.q / S.a = 6 then
          if S.q = 6 * S.a then
            if S.q + S.b = 6 * (S.a + S.s) then Drained.forced [[], [1]]
            else Drained.forced [[]]
          else if S.q + S.b = 6 * (S.a + S.s) then Drained.forced [[1]]
          else Drained.cut
        else Drained.cut
      else Drained.live S count
    else Drained.live S count

/-- The outcome of reading one letter in the product of transducers. -/
inductive ProductStep
  | live (states : List (Bool × Mat × ℕ))
  | dead
  | forced (tails : List (List ℕ))
  | stuck

/-- Reading the letter `r` in every transducer of the product, in order. -/
def productStep (r : ℕ) : List (Bool × Mat × ℕ) → ProductStep
  | [] => ProductStep.live []
  | (tl, S, c) :: rest =>
    match drainWrites tl 60 (normalForm (readStep S r)) c with
    | Drained.cut => ProductStep.dead
    | Drained.stuck => ProductStep.stuck
    | Drained.live S' c' =>
      match productStep r rest with
      | ProductStep.live l => ProductStep.live ((tl, S', c') :: l)
      | other => other
    | Drained.forced ts =>
      match productStep r rest with
      | ProductStep.dead => ProductStep.dead
      | ProductStep.stuck => ProductStep.stuck
      | ProductStep.forced ts' => ProductStep.forced (ts ++ ts')
      | ProductStep.live _ => ProductStep.forced ts

/-- The mod-16 middle laws at the letter `r` after the prefix with matrix `M` (residue `B`). -/
def middleLaw (B : ℤ) (M : Mat) (r : ℕ) : Bool :=
  let X := (6 * M.a - (6 * B + 1) * M.q) % 16
  let Y := (6 * M.s - (6 * B + 1) * M.b) % 16
  decide (X ≠ 0) && (decide (r < 3) || decide (X % 8 ≠ 0)) &&
    (if r = 2 then decide ((X + Y) % 16 ≠ 0)
     else if r = 3 then decide ((X + Y) % 16 ≠ 0) && decide ((2 * X + Y) % 16 ≠ 0)
     else if r = 4 then decide ((X + Y) % 16 ≠ 0) && decide ((3 * X + Y) % 16 ≠ 0)
     else true)

/-- One layer of the walk: the children of a node, the forced words, and whether the fuel ran
out. -/
def expandNode (B : ℤ) (states : List (Bool × Mat × ℕ)) (word : List ℕ) :
    List (List (Bool × Mat × ℕ) × List ℕ) × List (List ℕ) × Bool :=
  [1, 2, 3, 4, 5].foldr (fun r acc =>
    if middleLaw B (mat word) r then
      match productStep r states with
      | ProductStep.live l => ((l, word ++ [r]) :: acc.1, acc.2.1, acc.2.2)
      | ProductStep.dead => acc
      | ProductStep.forced ts => (acc.1, ts.map (fun t => word ++ [r] ++ t) ++ acc.2.1, acc.2.2)
      | ProductStep.stuck => (acc.1, acc.2.1, true)
    else acc) ([], [], false)

/-- The walk: no fuel runs out, no node and no forced word has denominator `7 ^ 4`, and the layer
reached after the given number of letters is empty. -/
def productWalk (B : ℤ) : ℕ → List (List (Bool × Mat × ℕ) × List ℕ) → Bool
  | 0, layer => layer.isEmpty
  | n + 1, layer =>
    let parts := layer.map (fun nd => expandNode B nd.1 nd.2)
    let next := (parts.map (fun p => p.1)).flatten
    let forced := (parts.map (fun p => p.2.1)).flatten
    !(parts.any (fun p => p.2.2)) && forced.all (fun w => (mat w).q != 2401) &&
      next.all (fun nd => (mat nd.2).q != 2401) && productWalk B n next

/-- The start states of the class `(k, j) = (3, 2)` of the left cell `(2, 4)`: the images
`7/2 - k - γ`, `(γ + j)/4`, `x = (2N γ + (2j + 1) N + 7)/(8N)` with `N = 2 · 7 ^ 9 + 1`, and
the tail `(γ + j + 1)/4`. -/
def startsThreeTwo : List (Bool × Mat × ℕ) :=
  [(false, normalForm ⟨2, 0, 1, -2⟩, 0), (false, normalForm ⟨4, 0, 2, 1⟩, 0),
    (false, normalForm ⟨8 * 80707215, 0, 5 * 80707215 + 7, 2 * 80707215⟩, 0),
    (true, normalForm ⟨4, 0, 3, 1⟩, 0)]

/-- The walk of the class `(3, 2)` at the residue `B = 3`: one fixed object, checked by
`decide +kernel`. -/
theorem productWalk_three_two_three : productWalk 3 8 [(startsThreeTwo, [])] = true := by
  decide +kernel

/-- The walk of the class `(3, 2)` at the residue `B = 7`: one fixed object, checked by
`decide +kernel`. -/
theorem productWalk_three_two_seven : productWalk 7 8 [(startsThreeTwo, [])] = true := by
  decide +kernel

end ZarembaSeven
