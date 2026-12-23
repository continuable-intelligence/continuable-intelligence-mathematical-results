import ZarembaSeven.Runs

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The Raney layer as a machine: a computable greedy left division by `R` and `L`
(`peel`), the reading of one symbol (`rdSym`), of an `R`/`L` word (`readLR`) and of a continued
fraction word (`readCF`, letters read as alternating runs). Every reading satisfies the matrix
identity `B · lrMat X = lrMat (output) · B'` (`readLR_spec`, `readCF_spec`), whatever the fuel;
the fuel only decides how far the normalisation goes, and the certificates that use the machine
check the states they reach. -/

/-- A state: a matrix `[[q, b], [a, s]]` with natural entries, written `(q, b, a, s)`. -/
abbrev Q4 := ℕ × ℕ × ℕ × ℕ

/-- The integer matrix of a state. -/
def toMat (B : Q4) : Mat := ⟨B.1, B.2.1, B.2.2.1, B.2.2.2⟩

/-- Greedy left division by `R` (when the first row dominates the second) and by `L` (when the
second row dominates the first), with fuel, the output appended to the accumulator. -/
def peel : ℕ → List Bool → Q4 → List Bool × Q4
  | 0, o, B => (o, B)
  | n + 1, o, (q, b, a, s) =>
    if a ≤ q ∧ s ≤ b ∧ 0 < a + s then peel n (o ++ [true]) (q - a, b - s, a, s)
    else if q ≤ a ∧ b ≤ s ∧ 0 < q + b then peel n (o ++ [false]) (q, b, a - q, s - b)
    else (o, (q, b, a, s))

/-- Read one symbol, `R` (`true`) or `L` (`false`): multiply on the right, then divide on the
left; the fuel is the entry sum, which every division lowers. -/
def rdSym (x : Bool) (o : List Bool) : Q4 → List Bool × Q4
  | (q, b, a, s) =>
    if x then peel (q + (q + b) + a + (a + s)) o (q, q + b, a, a + s)
    else peel ((q + b) + b + (a + s) + s) o (q + b, b, a + s, s)

/-- Read an `R`/`L` word. -/
def readLR : List Bool → List Bool → Q4 → List Bool × Q4
  | [], o, B => (o, B)
  | x :: X, o, B =>
    match rdSym x o B with
    | (o', B') => readLR X o' B'

/-- Read a continued fraction word: the letter `k` is the run of `k` symbols `p`, and the
symbol alternates. Returns the output, the state and the next symbol. -/
def readCF : List ℕ → Bool → List Bool → Q4 → List Bool × Q4 × Bool
  | [], p, o, B => (o, B, p)
  | k :: l, p, o, B =>
    match readLR (List.replicate k p) o B with
    | (o', B') => readCF l (!p) o' B'

theorem lrMat_one (x : Bool) : lrMat [x] = if x then matR else matL := by
  cases x <;> simp [lrMat, mul_matI]

theorem peel_spec (n : ℕ) (o : List Bool) (B : Q4) :
    mul (lrMat o) (toMat B) = mul (lrMat (peel n o B).1) (toMat (peel n o B).2) := by
  induction n generalizing o B with
  | zero => rfl
  | succ n ih =>
    obtain ⟨q, b, a, s⟩ := B
    simp only [peel]
    split_ifs with h1 h2
    · rw [← ih, lrMat_append, Mat.mul_assoc, lrMat_one, if_pos rfl]
      congr 1
      obtain ⟨ha, hs, -⟩ := h1
      ext <;> simp [toMat, mul, matR, Nat.cast_sub ha, Nat.cast_sub hs]
    · rw [← ih, lrMat_append, Mat.mul_assoc, lrMat_one, if_neg (by simp)]
      congr 1
      obtain ⟨hq, hb, -⟩ := h2
      ext <;> simp [toMat, mul, matL, Nat.cast_sub hq, Nat.cast_sub hb]
    · rfl

theorem peel_acc (n : ℕ) (o : List Bool) (B : Q4) :
    peel n o B = (o ++ (peel n [] B).1, (peel n [] B).2) := by
  induction n generalizing o B with
  | zero => simp [peel]
  | succ n ih =>
    obtain ⟨q, b, a, s⟩ := B
    simp only [peel]
    split_ifs
    · rw [ih (o ++ [true]), ih ([] ++ [true])]
      simp
    · rw [ih (o ++ [false]), ih ([] ++ [false])]
      simp
    · simp

theorem rdSym_spec (x : Bool) (o : List Bool) (B : Q4) :
    mul (lrMat o) (mul (toMat B) (lrMat [x])) =
      mul (lrMat (rdSym x o B).1) (toMat (rdSym x o B).2) := by
  obtain ⟨q, b, a, s⟩ := B
  cases x
  · simp only [rdSym, Bool.false_eq_true, ↓reduceIte]
    rw [← peel_spec, lrMat_one, if_neg (by simp)]
    congr 1
    ext <;> simp [toMat, mul, matL]
  · simp only [rdSym, ↓reduceIte]
    rw [← peel_spec, lrMat_one, if_pos rfl]
    congr 1
    ext <;> simp [toMat, mul, matR]

theorem rdSym_acc (x : Bool) (o : List Bool) (B : Q4) :
    rdSym x o B = (o ++ (rdSym x [] B).1, (rdSym x [] B).2) := by
  obtain ⟨q, b, a, s⟩ := B
  cases x <;> simp only [rdSym, Bool.false_eq_true, ↓reduceIte] <;> exact peel_acc _ _ _

theorem readLR_spec (X o : List Bool) (B : Q4) :
    mul (lrMat o) (mul (toMat B) (lrMat X)) =
      mul (lrMat (readLR X o B).1) (toMat (readLR X o B).2) := by
  induction X generalizing o B with
  | nil => simp [readLR, lrMat, mul_matI]
  | cons x X ih =>
    simp only [readLR]
    rw [← ih, show x :: X = [x] ++ X from rfl, lrMat_append, ← Mat.mul_assoc (toMat B),
      ← Mat.mul_assoc, rdSym_spec, Mat.mul_assoc]

theorem readLR_acc (X o : List Bool) (B : Q4) :
    readLR X o B = (o ++ (readLR X [] B).1, (readLR X [] B).2) := by
  induction X generalizing o B with
  | nil => simp [readLR]
  | cons x X ih =>
    simp only [readLR]
    rw [rdSym_acc x o B, ih, ih (rdSym x [] B).1]
    simp

theorem readCF_spec (w : List ℕ) (p : Bool) (o : List Bool) (B : Q4) :
    mul (lrMat o) (mul (toMat B) (lrMat (lrWord p w))) =
      mul (lrMat (readCF w p o B).1) (toMat (readCF w p o B).2.1) := by
  induction w generalizing p o B with
  | nil => simp [readCF, lrWord, lrMat, mul_matI]
  | cons k l ih =>
    simp only [readCF, lrWord]
    rw [← ih, lrMat_append, ← Mat.mul_assoc (toMat B), ← Mat.mul_assoc, readLR_spec,
      Mat.mul_assoc]

theorem readCF_acc (w : List ℕ) (p : Bool) (o : List Bool) (B : Q4) :
    readCF w p o B = (o ++ (readCF w p [] B).1, (readCF w p [] B).2) := by
  induction w generalizing p o B with
  | nil => simp [readCF]
  | cons k l ih =>
    simp only [readCF]
    rw [readLR_acc _ o B, ih, ih _ (readLR _ [] B).1]
    simp

/-- The `R`/`L` word of a concatenation: the second part starts with the symbol the reading of
the first part ends on. -/
theorem lrWord_append (u v : List ℕ) (p : Bool) (o : List Bool) (B : Q4) :
    lrWord p (u ++ v) = lrWord p u ++ lrWord (readCF u p o B).2.2 v := by
  induction u generalizing p o B with
  | nil => simp [lrWord, readCF]
  | cons k l ih =>
    simp only [List.cons_append, lrWord, readCF, List.append_assoc]
    rw [ih]

theorem readCF_append (u v : List ℕ) (p : Bool) (o : List Bool) (B : Q4) :
    readCF (u ++ v) p o B =
      readCF v (readCF u p o B).2.2 (readCF u p o B).1 (readCF u p o B).2.1 := by
  induction u generalizing p o B with
  | nil => simp [readCF]
  | cons k l ih =>
    simp only [List.cons_append, readCF]
    rw [ih]

end ZarembaSeven
