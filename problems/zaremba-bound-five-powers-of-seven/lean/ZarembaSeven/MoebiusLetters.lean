import ZarembaSeven.MiddleSemiconvergent
import ZarembaSeven.ConvergentCut

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The letter law of a Moebius transducer over continued fraction words.

A state `S = [[q, b], [a, s]]` stands for the remainder `R(t) = (q t + b) / (a t + s)` of an
image at the input tail `t = [w₁; w₂, ...]` in `[1, ∞]`. Reading the letter `w` gives
`S [[w, 1], [1, 0]]` (`readStep`); writing the letter `o` gives `[[0, 1], [1, -o]] S`
(`writeStep`, with `mat [o] · writeStep S o = S`). The letter `o` is written when `a > 0`,
`a + s > 0` and both
`R(∞) = q / a` and `R(1) = (q + b) / (a + s)` lie in `[o, o + 1)` (`Writes`). A state carries the
remaining input `v` to the remaining output `u` when the first column of `S · mat v` is
proportional to the first column of `mat u` (`Carries`).

* `writes_floor`: at every input tail of positive letters the remainder lies in `[o, o + 1)`.
* `eq_one_of_a_eq_q`: a word of positive letters with `a = q` is `[1]`.
* `carries_write`: a written letter is the next letter of every carried word of positive
  letters, or the carried word is the twin `[o - 1, 1]` and the output ends there.
* `path_carries`: along every run the written word is a prefix of the carried word, or the
  run wrote the twin letter and nothing after it.
* `path_first_cut`: if the carried word has letters at most five, a written letter at least
  six after letters of the carried word is `6` and the carried word ends with `[5, 1]` there.
* `writes_six_locus`: such a write carries the remaining input `[]` with `R(∞) = 6` or the
  remaining input `[1]` with `R(1) = 6`.
* `writes_six_twin`, `writes_six_twin_one`: both loci are reached: there the state carries the
  remaining input to `[5, 1]`, a word of letters at most five.
* `carries_quarter`, `quarter_first_cut`: the start state `[[4, 0], [j, 1]]` carries a word of
  `γ = e / g` to a word of `(γ + j) / 4`, so its runs obey `path_first_cut`.
-/

/-- Reading the letter `w`. -/
def readStep (S : Mat) (w : ℕ) : Mat := mul S (mat [w])

/-- Writing the letter `o`. -/
def writeStep (S : Mat) (o : ℕ) : Mat := ⟨S.a, S.s, S.q - o * S.a, S.b - o * S.s⟩

/-- The state writes the letter `o`: the remainder at `t = ∞` and at `t = 1` lies in
`[o, o + 1)` and has no pole on `[1, ∞]`. -/
def Writes (S : Mat) (o : ℕ) : Prop :=
  0 < S.a ∧ 0 < S.a + S.s ∧ (o : ℤ) * S.a ≤ S.q ∧ S.q < ((o : ℤ) + 1) * S.a ∧
    (o : ℤ) * (S.a + S.s) ≤ S.q + S.b ∧ S.q + S.b < ((o : ℤ) + 1) * (S.a + S.s)

/-- The state carries the remaining input `v` to the remaining output `u`. -/
def Carries (S : Mat) (v u : List ℕ) : Prop :=
  (mul S (mat v)).q * (mat u).a = (mul S (mat v)).a * (mat u).q

/-- A run of reads and writes from one state to another: input `x`, output `y`. -/
inductive LetterRun : Mat → List ℕ → List ℕ → Mat → Prop
  | nil (S : Mat) : LetterRun S [] [] S
  | read (S : Mat) (w : ℕ) (x y : List ℕ) (S' : Mat) :
      LetterRun (readStep S w) x y S' → LetterRun S (w :: x) y S'
  | write (S : Mat) (o : ℕ) (x y : List ℕ) (S' : Mat) :
      Writes S o → LetterRun (writeStep S o) x y S' → LetterRun S x (o :: y) S'

theorem mul_mat_writeStep (S : Mat) (o : ℕ) : mul (mat [o]) (writeStep S o) = S := by
  rw [mat_single]
  ext <;> simp only [mul, writeStep] <;> ring

theorem carries_read (S : Mat) (w : ℕ) (v u : List ℕ) :
    Carries S (w :: v) u ↔ Carries (readStep S w) v u := by
  have e : mul S (mat (w :: v)) = mul (readStep S w) (mat v) := by
    rw [readStep, Mat.mul_assoc, ← mat_append]
    rfl
  simp only [Carries, e]

theorem writes_floor (S : Mat) (o : ℕ) (h : Writes S o) (v : List ℕ) (hv : Pos v) :
    0 < (mul S (mat v)).a ∧ (o : ℤ) * (mul S (mat v)).a ≤ (mul S (mat v)).q ∧
      (mul S (mat v)).q < ((o : ℤ) + 1) * (mul S (mat v)).a := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨ha0, haq⟩ := mat_a_le_q v hv
  have hq := one_le_mat_q v hv
  simp only [mul]
  have t1 : 0 ≤ (S.q - o * S.a) * ((mat v).q - (mat v).a) :=
    mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ (S.q + S.b - o * (S.a + S.s)) * (mat v).a :=
    mul_nonneg (by linarith) ha0
  rcases lt_or_eq_of_le haq with hlt | heq
  · have u1 : 0 < S.a * ((mat v).q - (mat v).a) := mul_pos h1 (by linarith)
    have u2 : 0 ≤ (S.a + S.s) * (mat v).a := mul_nonneg h2.le ha0
    have u3 : 0 < ((o + 1) * S.a - S.q) * ((mat v).q - (mat v).a) :=
      mul_pos (by linarith) (by linarith)
    have u4 : 0 ≤ ((o + 1) * (S.a + S.s) - (S.q + S.b)) * (mat v).a :=
      mul_nonneg (by linarith) ha0
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have u2 : 0 < (S.a + S.s) * (mat v).q := mul_pos h2 (by linarith)
    have u4 : 0 < ((o + 1) * (S.a + S.s) - (S.q + S.b)) * (mat v).q :=
      mul_pos (by linarith) (by linarith)
    rw [heq] at t2 ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem eq_nil_of_a_eq_zero (v : List ℕ) (hv : Pos v) (h : (mat v).a = 0) : v = [] := by
  rcases v with _ | ⟨m, l⟩
  · rfl
  · exfalso
    have hl : Pos l := fun x hx => hv x (List.mem_cons_of_mem _ hx)
    have := one_le_mat_q l hl
    have e : (mat (m :: l)).a = (mat l).q := rfl
    rw [e] at h
    linarith

theorem eq_one_of_a_eq_q (u : List ℕ) (hu : Pos u) (h : (mat u).a = (mat u).q) : u = [1] := by
  rcases u with _ | ⟨k, l⟩
  · simp [mat] at h
  · have hl : Pos l := fun x hx => hu x (List.mem_cons_of_mem _ hx)
    have hk : 1 ≤ k := hu k List.mem_cons_self
    have hq := one_le_mat_q l hl
    obtain ⟨ha0, -⟩ := mat_a_le_q l hl
    have e1 : (mat (k :: l)).a = (mat l).q := rfl
    have e2 : (mat (k :: l)).q = k * (mat l).q + (mat l).a := rfl
    rw [e1, e2] at h
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hk1 : (k : ℤ) = 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hk') (by linarith : (0 : ℤ) ≤ (mat l).q - 1)]
    have hk2 : k = 1 := by exact_mod_cast hk1
    rw [hk1] at h
    have ha : (mat l).a = 0 := by linarith
    rw [eq_nil_of_a_eq_zero l hl ha, hk2]

theorem carries_write (S : Mat) (o : ℕ) (h : Writes S o) (v u : List ℕ) (hv : Pos v)
    (hu : Pos u) (hc : Carries S v u) :
    (∃ u', u = o :: u' ∧ Carries (writeStep S o) v u') ∨
      (∃ k, k + 1 = o ∧ u = [k, 1] ∧ Carries (writeStep S o) v []) := by
  obtain ⟨hA, h1, h2⟩ := writes_floor S o h v hv
  have eq1 : (mul (writeStep S o) (mat v)).q = (mul S (mat v)).a := by
    simp only [mul, writeStep]
  have eq2 : (mul (writeStep S o) (mat v)).a = (mul S (mat v)).q - o * (mul S (mat v)).a := by
    simp only [mul, writeStep]
    ring
  unfold Carries at hc
  generalize (mul S (mat v)).q = Q at hA h1 h2 eq1 eq2 hc
  generalize (mul S (mat v)).a = A at hA h1 h2 eq1 eq2 hc
  rcases u with _ | ⟨k, l⟩
  · exfalso
    have e0 : (mat ([] : List ℕ)).a = 0 := rfl
    have e1 : (mat ([] : List ℕ)).q = 1 := rfl
    rw [e0, e1] at hc
    linarith
  · have hl : Pos l := fun x hx => hu x (List.mem_cons_of_mem _ hx)
    have hql := one_le_mat_q l hl
    obtain ⟨ha0, haq⟩ := mat_a_le_q l hl
    have e1 : (mat (k :: l)).a = (mat l).q := rfl
    have e2 : (mat (k :: l)).q = k * (mat l).q + (mat l).a := rfl
    rw [e1, e2] at hc
    have m1 : (o : ℤ) * A * (mat l).q ≤ Q * (mat l).q :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have m2 : Q * (mat l).q < ((o : ℤ) + 1) * A * (mat l).q :=
      mul_lt_mul_of_pos_right h2 (by linarith)
    have n1 : A * ((o : ℤ) * (mat l).q) ≤ A * (k * (mat l).q + (mat l).a) := by linarith
    have n2 : A * (k * (mat l).q + (mat l).a) < A * (((o : ℤ) + 1) * (mat l).q) := by linarith
    have p1 : (o : ℤ) * (mat l).q ≤ k * (mat l).q + (mat l).a := le_of_mul_le_mul_left n1 hA
    have p2 : (k : ℤ) * (mat l).q + (mat l).a < ((o : ℤ) + 1) * (mat l).q :=
      lt_of_mul_lt_mul_left n2 hA.le
    have r1 : (o : ℤ) ≤ k + 1 :=
      le_of_mul_le_mul_right (by linarith) (by linarith : (0 : ℤ) < (mat l).q)
    have r2 : (k : ℤ) < o + 1 :=
      lt_of_mul_lt_mul_right (by linarith) (by linarith : (0 : ℤ) ≤ (mat l).q)
    have s1 : o ≤ k + 1 := by exact_mod_cast r1
    have s2 : k < o + 1 := by exact_mod_cast r2
    rcases (by omega : k = o ∨ k + 1 = o) with hk | hk
    · subst hk
      refine Or.inl ⟨l, rfl, ?_⟩
      unfold Carries
      rw [eq1, eq2]
      linear_combination -hc
    · have hko : (o : ℤ) = k + 1 := by exact_mod_cast hk.symm
      have hal : (mat l).a = (mat l).q := by
        rw [hko] at p1
        linarith
      have hl1 : l = [1] := eq_one_of_a_eq_q l hl hal
      refine Or.inr ⟨k, hk, by rw [hl1], ?_⟩
      unfold Carries
      rw [eq1, eq2]
      have e0 : (mat ([] : List ℕ)).a = 0 := rfl
      have e1' : (mat ([] : List ℕ)).q = 1 := rfl
      rw [e0, e1']
      rw [hal] at hc
      have hq0 : Q * (mat l).q = ((k + 1) * A) * (mat l).q := by linarith
      have hq1 : Q = (k + 1) * A := mul_right_cancel₀ (by linarith) hq0
      rw [hko, hq1]
      ring

theorem path_ended (S : Mat) (x y : List ℕ) (S' : Mat) (hp : LetterRun S x y S') :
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

theorem path_carries (S : Mat) (x y : List ℕ) (S' : Mat) (hp : LetterRun S x y S') :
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
    · obtain ⟨rfl, hc'⟩ := path_ended _ x y S' hp v hv hc0
      exact Or.inr ⟨[], k, by rw [← hk]; rfl, rfl, hc'⟩

theorem path_first_cut (S : Mat) (x y : List ℕ) (o : ℕ) (S' : Mat)
    (hp : LetterRun S x (y ++ [o]) S') (ho : 6 ≤ o) (v u : List ℕ) (hv : Pos (x ++ v))
    (hu : Letters u) (hc : Carries S (x ++ v) u) :
    o = 6 ∧ u = y ++ [5, 1] ∧ Carries S' v [] := by
  have hu' : Pos u := fun z hz => (hu z hz).1
  rcases path_carries S x (y ++ [o]) S' hp v u hv hu' hc with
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

theorem writes_six_locus (S : Mat) (h : Writes S 6) (hd : det S ≠ 0) (v : List ℕ) (hv : Pos v)
    (hc : Carries S v [5, 1]) :
    (S.q = 6 * S.a ∧ v = []) ∨ (S.q + S.b = 6 * (S.a + S.s) ∧ v = [1]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  push_cast at h3 h5
  obtain ⟨ha0, haq⟩ := mat_a_le_q v hv
  have hq := one_le_mat_q v hv
  have e51q : (mat [5, 1]).q = 6 := by simp [mat]
  have e51a : (mat [5, 1]).a = 1 := by simp [mat]
  unfold Carries at hc
  rw [e51q, e51a] at hc
  simp only [mul] at hc
  have t1 : 0 ≤ (S.q - 6 * S.a) * ((mat v).q - (mat v).a) :=
    mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ (S.q + S.b - 6 * (S.a + S.s)) * (mat v).a := mul_nonneg (by linarith) ha0
  have z1 : (S.q - 6 * S.a) * ((mat v).q - (mat v).a) = 0 := by nlinarith
  have z2 : (S.q + S.b - 6 * (S.a + S.s)) * (mat v).a = 0 := by nlinarith
  rcases mul_eq_zero.1 z2 with hb | hb
  · rcases mul_eq_zero.1 z1 with hc1 | hc1
    · exfalso
      apply hd
      have eq : S.q = 6 * S.a := by linarith
      have eb : S.b = 6 * S.s := by linarith
      simp only [det]
      rw [eq, eb]
      ring
    · exact Or.inr ⟨by linarith, eq_one_of_a_eq_q v hv (by linarith)⟩
  · have hv0 : v = [] := eq_nil_of_a_eq_zero v hv hb
    subst hv0
    have e0 : (mat ([] : List ℕ)).a = 0 := rfl
    have e1 : (mat ([] : List ℕ)).q = 1 := rfl
    rw [e0, e1] at z1
    exact Or.inl ⟨by linarith, rfl⟩

theorem letters_five_one : Letters [5, 1] := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;> omega

theorem writes_six_twin (S : Mat) (h : S.q = 6 * S.a) : Carries S [] [5, 1] := by
  have e51q : (mat [5, 1]).q = 6 := by simp [mat]
  have e51a : (mat [5, 1]).a = 1 := by simp [mat]
  have e : mul S (mat []) = S := by
    ext <;> simp [mul, mat]
  unfold Carries
  rw [e, e51q, e51a, h]
  ring

theorem writes_six_twin_one (S : Mat) (h : S.q + S.b = 6 * (S.a + S.s)) :
    Carries S [1] [5, 1] := by
  have e51q : (mat [5, 1]).q = 6 := by simp [mat]
  have e51a : (mat [5, 1]).a = 1 := by simp [mat]
  unfold Carries
  rw [e51q, e51a, mat_single]
  simp only [mul]
  push_cast
  linarith

theorem carries_quarter (j g e : ℤ) (hg : g ≠ 0) (w u : List ℕ)
    (hw : (mat w).a * g = e * (mat w).q) (hu : (mat u).a * (4 * g) = (j * g + e) * (mat u).q) :
    Carries ⟨4, 0, j, 1⟩ w u := by
  unfold Carries
  simp only [mul]
  apply mul_right_cancel₀ hg
  linear_combination (mat w).q * hu - (mat u).q * hw

theorem quarter_first_cut (j g e : ℤ) (hg : g ≠ 0) (x v y u : List ℕ) (o : ℕ) (S' : Mat)
    (hw : (mat (x ++ v)).a * g = e * (mat (x ++ v)).q)
    (hu : (mat u).a * (4 * g) = (j * g + e) * (mat u).q) (hpos : Pos (x ++ v))
    (hl : Letters u) (hp : LetterRun ⟨4, 0, j, 1⟩ x (y ++ [o]) S') (ho : 6 ≤ o) :
    o = 6 ∧ u = y ++ [5, 1] ∧ Carries S' v [] :=
  path_first_cut _ x y o S' hp ho v u hpos hl (carries_quarter j g e hg (x ++ v) u hw hu)

end ZarembaSeven
