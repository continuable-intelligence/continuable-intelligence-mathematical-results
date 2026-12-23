import ZarembaSeven.Certificate
import ZarembaSeven.TwistedLayer

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! An obstruction as a function of a finite-state property: a forbidden factor.
For a word `w` with `M(w) = [[q, r], [p, s]]` the tail of the twisted step `T_t` is the canonical
word of `(7 q - t r) / (t q)`, and `(7 q - t r, t q)` is the first column of
`G_t · M(reverse w)`, `G_t = [[7, -t], [t, 0]]`. If `w = P ++ reverse killWord ++ S` with `P`,
`S` nonempty and letters at most five, Raney's machine reads `killWord` from a state of the fixed
certificate and writes six equal symbols, so the expansion of `(7 q - t r) / (t q)` has a partial
quotient at least six for every `t ∈ {2, 3, 4, 5}` (`forbidden_factor`). By `pure_prefix_letters`
every step `q → 7 q²` with a pure prefix and letters at most five is such a `T_t`, so no word
containing the factor strictly inside is the prefix of such a step (`forbidden_step`), uniformly
in the word and the exponent. The general forms `forbidden_factor_of`, `forbidden_step_of`,
`forbidden_step_pow_of` take any word `K` of letters `1..5` that passes the kill check `killB` on
the certified state lists for `t = 2, ..., 5`; the set of such `K` is closed under extension on
both sides. -/

/-- The matrix of the tail of `T_t`: `(7 q - t r, t q) = G_t (q, r)`. -/
def gMat (t : ℕ) : Mat := ⟨7, -(t : ℤ), t, 0⟩

theorem mul_step (A X C D Z : Mat) (h : mul A X = mul C D) :
    mul A (mul X Z) = mul C (mul D Z) := by
  rw [← Mat.mul_assoc, h, Mat.mul_assoc]

/-- The first column of `J ^ n · M(v)` is positive for a nonempty word of positive letters. -/
theorem jPow_mat_pos (n : ℕ) (v : List ℕ) (hv : v ≠ []) (hp : Pos v) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (mul (jPow n) (mat v)).q = x ∧
      (mul (jPow n) (mat v)).a = y := by
  obtain ⟨h1, h2, -, -, -⟩ := mat_bounds v hv hp
  have ha : 1 ≤ (mat v).a := by
    obtain ⟨k, l, rfl⟩ := List.exists_cons_of_ne_nil hv
    change 1 ≤ (mat l).q
    rcases l with _ | ⟨k', l'⟩
    · simp [mat]
    · obtain ⟨g1, g2, -, -, -⟩ := mat_bounds (k' :: l') (List.cons_ne_nil _ _)
        fun x hx => hp x (List.mem_cons_of_mem _ hx)
      linarith
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ (mat v).q by linarith)
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ (mat v).a by linarith)
  unfold jPow
  split_ifs
  · exact ⟨x, y, by omega, by omega, by simp [mul, matI, hx], by simp [mul, matI, hy]⟩
  · exact ⟨y, x, by omega, by omega, by simp [mul, matJ, hy], by simp [mul, matJ, hx]⟩

/-- The kill check of a word `K` on a list of states: reading `K` from every listed state writes
six equal symbols in a row. -/
def killB (S : List (Q4 × Bool)) (K : List ℕ) : Bool :=
  S.all fun e => hasRun 6 (readCF K e.2 [] e.1).1

/-- The certified state lists, by the factor `t`. -/
def statesFor : ℕ → List (Q4 × Bool)
  | 2 => statesTwo
  | 3 => statesThree
  | 4 => statesFour
  | _ => statesFive

theorem certFor (t : ℕ) (ht : 2 ≤ t ∧ t ≤ 5) : certB (statesFor t) t = true := by
  obtain ⟨h2, h5⟩ := ht
  interval_cases t
  · exact certTwo
  · exact certThree
  · exact certFour
  · exact certFive

/-- The image of a reversed word through `G_t` and Raney's machine: if the reversed word is
`b₁ :: (v₁ ++ K ++ v₂)` with letters at most five before the factor and `v₂` nonempty, the
certificate for `t` holds and `K` passes the kill check on its states, the first column `(X, Y)`
of `G_t · M(b₁ :: ...)` has a partial
quotient of `X / Y` at least six. -/
theorem tail_big (S : List (Q4 × Bool)) (t : ℕ) (ht : t ≤ 7) (hc : certB S t = true)
    (K : List ℕ) (hK : ∀ x ∈ K, 1 ≤ x ∧ x ≤ 5)
    (hk : killB S K = true)
    (b₁ : ℕ) (hb : 1 ≤ b₁ ∧ b₁ ≤ 5) (v₁ v₂ : List ℕ) (hv₁ : ∀ x ∈ v₁, 1 ≤ x ∧ x ≤ 5)
    (hv₂ : v₂ ≠ []) (hp₂ : Pos v₂) :
    ∃ X Y : ℕ, (mul (gMat t) (mat (b₁ :: (v₁ ++ K ++ v₂)))).q = X ∧
      (mul (gMat t) (mat (b₁ :: (v₁ ++ K ++ v₂)))).a = Y ∧ Big 6 X Y := by
  have h0 : mul (gMat t) (mat [b₁]) = toMat (7 * b₁ - t, 7, t * b₁, t) := by
    have e : ((7 * b₁ - t : ℕ) : ℤ) = 7 * b₁ - t := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    ext <;> simp [gMat, mat, mul, toMat, e]
    ring
  obtain ⟨o₁, B₁, p₁, hr₁⟩ : ∃ o B p, readCF v₁ true [] (7 * b₁ - t, 7, t * b₁, t) = (o, B, p) :=
    ⟨_, _, _, rfl⟩
  have hS₁ : (B₁, p₁) ∈ S := by
    have := certB_closed S t hc v₁ hv₁ _ (certB_init S t hc b₁ hb) []
    rwa [hr₁] at this
  obtain ⟨o₂, B₂, p₂, hr₂⟩ : ∃ o B p, readCF K p₁ [] B₁ = (o, B, p) := ⟨_, _, _, rfl⟩
  have hS₂ : (B₂, p₂) ∈ S := by
    have := certB_closed S t hc K hK (B₁, p₁) hS₁ []
    dsimp only at this
    rwa [hr₂] at this
  have hrun : hasRun 6 (readCF K p₁ [] B₁).1 = true := by
    simp only [killB, List.all_eq_true] at hk
    exact hk _ hS₁
  obtain ⟨-, -, hpos₁, hpos₂⟩ := certB_state S t hc _ hS₂
  simp only [hr₂] at hrun hpos₁ hpos₂
  have sp₁ := readCF_spec v₁ true [] (7 * b₁ - t, 7, t * b₁, t)
  have sp₂ := readCF_spec K p₁ [] B₁
  rw [hr₁] at sp₁
  rw [hr₂] at sp₂
  simp only [lrMat, matI_mul] at sp₁ sp₂
  have hlw := lrWord_append v₁ K true [] (7 * b₁ - t, 7, t * b₁, t)
  rw [hr₁] at hlw
  obtain ⟨x, y, hx, hy, hxq, hya⟩ := jPow_mat_pos (v₁ ++ K).length v₂ hv₂ hp₂
  have key : mul (gMat t) (mat (b₁ :: (v₁ ++ K ++ v₂))) =
      mul (lrMat (o₁ ++ o₂))
        (mul (toMat B₂) (mul (jPow (v₁ ++ K).length) (mat v₂))) := by
    rw [show b₁ :: (v₁ ++ K ++ v₂) = [b₁] ++ ((v₁ ++ K) ++ v₂) by simp,
      mat_append, mat_append, (mat_lr (v₁ ++ K)).1, hlw, lrMat_append, lrMat_append]
    simp only [Mat.mul_assoc]
    rw [← Mat.mul_assoc (gMat t), h0, mul_step _ _ _ _ _ sp₁, mul_step _ _ _ _ _ sp₂]
  have hYq : (mul (toMat B₂) (mul (jPow (v₁ ++ K).length) (mat v₂))).q =
      ((B₂.1 * x + B₂.2.1 * y : ℕ) : ℤ) := by
    change (toMat B₂).q * (mul (jPow (v₁ ++ K).length) (mat v₂)).q +
      (toMat B₂).b * (mul (jPow (v₁ ++ K).length) (mat v₂)).a = _
    rw [hxq, hya]
    simp [toMat]
  have hYa : (mul (toMat B₂) (mul (jPow (v₁ ++ K).length) (mat v₂))).a =
      ((B₂.2.2.1 * x + B₂.2.2.2 * y : ℕ) : ℤ) := by
    change (toMat B₂).a * (mul (jPow (v₁ ++ K).length) (mat v₂)).q +
      (toMat B₂).s * (mul (jPow (v₁ ++ K).length) (mat v₂)).a = _
    rw [hxq, hya]
    simp [toMat]
  have hX0 : 0 < B₂.1 * x + B₂.2.1 * y := by
    rcases Nat.eq_zero_or_pos B₂.1 with h | h
    · have : 0 < B₂.2.1 := by omega
      positivity
    · positivity
  have hY0 : 0 < B₂.2.2.1 * x + B₂.2.2.2 * y := by
    rcases Nat.eq_zero_or_pos B₂.2.2.1 with h | h
    · have : 0 < B₂.2.2.2 := by omega
      positivity
    · positivity
  obtain ⟨m1, m2⟩ := lrAct_mat (o₁ ++ o₂) (B₂.1 * x + B₂.2.1 * y) (B₂.2.2.1 * x + B₂.2.2.2 * y)
  refine ⟨(lrAct (o₁ ++ o₂) (B₂.1 * x + B₂.2.1 * y, B₂.2.2.1 * x + B₂.2.2.2 * y)).1,
    (lrAct (o₁ ++ o₂) (B₂.1 * x + B₂.2.1 * y, B₂.2.2.1 * x + B₂.2.2.2 * y)).2, ?_, ?_, ?_⟩
  · rw [key, ← m1]
    change (lrMat (o₁ ++ o₂)).q * _ + (lrMat (o₁ ++ o₂)).b * _ = _
    rw [hYq, hYa]
  · rw [key, ← m2]
    change (lrMat (o₁ ++ o₂)).a * _ + (lrMat (o₁ ++ o₂)).s * _ = _
    rw [hYq, hYa]
  · obtain ⟨U, W, b, hU⟩ := hasRun_spec 6 o₂ hrun
    rw [hU, show o₁ ++ (U ++ List.replicate 6 b ++ W) = (o₁ ++ U) ++ List.replicate 6 b ++ W by
      simp]
    exact big_run 6 (by norm_num) _ _ b _ hX0 hY0

theorem nat_sub_of_int (X a b : ℕ) (h : (X : ℤ) = a - b) : X = a - b := by
  omega

/-- A forbidden factor: if `K` (letters `1..5`) passes the kill check for `t = 2, ..., 5` and a word
with letters between one and five contains `reverse K` strictly inside, then for every
`t ∈ {2, 3, 4, 5}` the
expansion of `(7 q - t r) / (t q)` (the tail of the twisted step `T_t`, `q`, `r` the first row of
the word's matrix) has a partial quotient at least six. -/
theorem forbidden_factor_of (K : List ℕ) (hK : ∀ x ∈ K, 1 ≤ x ∧ x ≤ 5)
    (hk : ∀ t, 2 ≤ t ∧ t ≤ 5 → killB (statesFor t) K = true) (P S : List ℕ) (hP : P ≠ [])
    (hS : S ≠ [])
    (hw : Letters (P ++ K.reverse ++ S)) (t q r : ℕ) (ht : 2 ≤ t ∧ t ≤ 5)
    (hq : (mat (P ++ K.reverse ++ S)).q = q)
    (hr : (mat (P ++ K.reverse ++ S)).b = r) :
    ∃ x ∈ quotients (t * q) (7 * q - t * r), 6 ≤ x := by
  obtain ⟨b₁, v₁, hSr⟩ : ∃ b₁ v₁, S.reverse = b₁ :: v₁ :=
    List.exists_cons_of_ne_nil (by simpa using hS)
  have hrev : (P ++ K.reverse ++ S).reverse = b₁ :: (v₁ ++ K ++ P.reverse) := by
    simp [List.reverse_append, hSr]
  have hS' : ∀ x ∈ b₁ :: v₁, 1 ≤ x ∧ x ≤ 5 := by
    intro x hx
    rw [← hSr, List.mem_reverse] at hx
    exact hw x (List.mem_append_right _ hx)
  have hP' : Pos P.reverse := by
    intro x hx
    rw [List.mem_reverse] at hx
    exact (hw x (List.mem_append_left _ (List.mem_append_left _ hx))).1
  obtain ⟨X, Y, hX, hY, hbig⟩ := tail_big (statesFor t) t (by omega) (certFor t ht) K hK (hk t ht)
    b₁ (hS' b₁ List.mem_cons_self) v₁
    P.reverse (fun x hx => hS' x (List.mem_cons_of_mem _ hx)) (by simpa using hP) hP'
  rw [← hrev, mat_reverse] at hX hY
  simp only [gMat, mul, tr, hq, hr] at hX hY
  have hX' : X = 7 * q - t * r :=
    nat_sub_of_int X (7 * q) (t * r) (by push_cast; linarith)
  have hY' : Y = t * q := by
    have e : ((Y : ℕ) : ℤ) = ((t * q : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast e
  rw [← hX', ← hY']
  exact hbig

/-- No odd pure-prefix step below the forbidden factor: a word `w` with letters between one and
five that contains `reverse K` strictly inside is never the prefix of a word of
denominator `7 (den w)²` with letters between one and five (the canonical expansion). -/
theorem forbidden_step_of (K : List ℕ) (hK : ∀ x ∈ K, 1 ≤ x ∧ x ≤ 5)
    (hk : ∀ t, 2 ≤ t ∧ t ≤ 5 → killB (statesFor t) K = true) (P S v : List ℕ) (e q : ℕ)
    (he : 2 ≤ e) (hP : P ≠ []) (hS : S ≠ [])
    (hw : Letters (P ++ K.reverse ++ S)) (hv : Letters (v ++ [e]))
    (hq : den (P ++ K.reverse ++ S) = q) :
    den (P ++ K.reverse ++ S ++ v ++ [e]) ≠ 7 * q ^ 2 := by
  intro hW
  have hw0 : P ++ K.reverse ++ S ≠ [] := by simp [hP]
  have hwp : Pos (P ++ K.reverse ++ S) := fun x hx => (hw x hx).1
  obtain ⟨b1, b2, -, -, -⟩ := mat_bounds _ hw0 hwp
  have hq1 : 1 ≤ q := by
    have := (mat_den (P ++ K.reverse ++ S)).1
    rw [hq] at this
    have : (1 : ℤ) ≤ q := by linarith
    exact_mod_cast this
  obtain ⟨t, ht2, ht5, hD, hN⟩ := pure_prefix_letters _ v e q he hw0 hw hv hq1 hq hW
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ (mat (P ++ K.reverse ++ S)).b
    by linarith)
  have hq' : (mat (P ++ K.reverse ++ S)).q = q := by
    rw [(mat_den _).1, hq]
  obtain ⟨x, hx, h6⟩ := forbidden_factor_of K hK hk P S hP hS hw t q r ⟨ht2, ht5⟩ hq' hr
  obtain ⟨-, -, hqw⟩ := quotients_word v e he fun y hy => (hv y (by simp [hy])).1
  have hden : den (v ++ [e]) = 7 * q - t * r := by
    rw [hr] at hN
    exact nat_sub_of_int _ (7 * q) (t * r) (by push_cast; linarith)
  rw [← hD, ← hden, hqw] at hx
  have := (hv x hx).2
  omega

/-- The same in terms of powers of seven: a witness word of `7 ^ c` that contains the factor
strictly inside is never the prefix of a witness word of `7 ^ (2 c + 1)`. -/
theorem forbidden_step_pow_of (K : List ℕ) (hK : ∀ x ∈ K, 1 ≤ x ∧ x ≤ 5)
    (hk : ∀ t, 2 ≤ t ∧ t ≤ 5 → killB (statesFor t) K = true) (P S v : List ℕ) (e c : ℕ)
    (he : 2 ≤ e) (hP : P ≠ []) (hS : S ≠ [])
    (hw : Letters (P ++ K.reverse ++ S)) (hv : Letters (v ++ [e]))
    (hq : den (P ++ K.reverse ++ S) = 7 ^ c) :
    den (P ++ K.reverse ++ S ++ v ++ [e]) ≠ 7 ^ (2 * c + 1) := by
  rw [show 7 ^ (2 * c + 1) = 7 * (7 ^ c) ^ 2 by ring]
  exact forbidden_step_of K hK hk P S v e (7 ^ c) he hP hS hw hv hq

/-- The killing word passes the kill check for every `t ∈ {2, 3, 4, 5}` (part of `certB`). -/
theorem killB_killWord (t : ℕ) (ht : 2 ≤ t ∧ t ≤ 5) : killB (statesFor t) killWord = true := by
  have h := certFor t ht
  simp only [certB, Bool.and_eq_true, List.all_eq_true] at h
  simp only [killB, List.all_eq_true]
  exact fun e he => (h.2 e he).1.2

theorem killWord_letters : ∀ x ∈ killWord, 1 ≤ x ∧ x ≤ 5 := by
  simp [killWord]

/-- The forbidden factor `reverse killWord = (4, 1)⁵ (5, 2)⁴`: for every `t ∈ {2, 3, 4, 5}` the
tail of `T_t` on a word that contains it strictly inside has a partial quotient at least six. -/
theorem forbidden_factor (P S : List ℕ) (hP : P ≠ []) (hS : S ≠ [])
    (hw : Letters (P ++ killWord.reverse ++ S)) (t q r : ℕ) (ht : 2 ≤ t ∧ t ≤ 5)
    (hq : (mat (P ++ killWord.reverse ++ S)).q = q)
    (hr : (mat (P ++ killWord.reverse ++ S)).b = r) :
    ∃ x ∈ quotients (t * q) (7 * q - t * r), 6 ≤ x :=
  forbidden_factor_of killWord killWord_letters killB_killWord P S hP hS hw t q r ht hq hr

/-- No odd pure-prefix step `q → 7 q²` from a word containing `reverse killWord` strictly
inside. -/
theorem forbidden_step (P S v : List ℕ) (e q : ℕ) (he : 2 ≤ e) (hP : P ≠ []) (hS : S ≠ [])
    (hw : Letters (P ++ killWord.reverse ++ S)) (hv : Letters (v ++ [e]))
    (hq : den (P ++ killWord.reverse ++ S) = q) :
    den (P ++ killWord.reverse ++ S ++ v ++ [e]) ≠ 7 * q ^ 2 :=
  forbidden_step_of killWord killWord_letters killB_killWord P S v e q he hP hS hw hv hq

/-- No step `7 ^ c → 7 ^ (2 c + 1)` with a pure prefix that contains `reverse killWord` strictly
inside. -/
theorem forbidden_step_pow (P S v : List ℕ) (e c : ℕ) (he : 2 ≤ e) (hP : P ≠ []) (hS : S ≠ [])
    (hw : Letters (P ++ killWord.reverse ++ S)) (hv : Letters (v ++ [e]))
    (hq : den (P ++ killWord.reverse ++ S) = 7 ^ c) :
    den (P ++ killWord.reverse ++ S ++ v ++ [e]) ≠ 7 ^ (2 * c + 1) :=
  forbidden_step_pow_of killWord killWord_letters killB_killWord P S v e c he hP hS hw hv hq

end ZarembaSeven
