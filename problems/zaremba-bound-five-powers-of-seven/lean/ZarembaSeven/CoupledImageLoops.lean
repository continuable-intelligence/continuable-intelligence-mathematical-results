import ZarembaSeven.LoopLift
import ZarembaSeven.OddOrbitTower

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Loops of three image transducers read together, and their residues modulo every power of
seven.

A state of an image transducer is an integer matrix `S`. A word `g` read from `S` with the
output `h` returns to `S` when `mul S (mat g) = mul (mat h) S` (`ImageLoop`); such loops compose
(`imageLoop_append`). A coupled loop at three states is a word of even length with letters from
one to five that is a loop with lettered output at each of them (`CoupledLoop`). The integer
matrices of the coupled loops form a submonoid of determinant one (`coupledSubmonoid`). If two
coupled loops have the residues `[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]` modulo seven, every
matrix of determinant one over `ZMod (7 ^ k)` is the residue of a coupled loop, for every `k`
(`coupled_residues_pow`, through `sl2_mem_of_unipotent` and `sl2_cover_zmod`).

The rows `(3, 2, 5)` and `(5, 2, 3)` of the connector one at the level `18`
(`connector_one_unit_lift_letters_thirty_seven`) tie the list `D` to three lists `B`, `A`, `C`
through Moebius maps of `x = num W / den W`, `W = D.reverse`: `x ↦ (x + 1) / 4`,
`x ↦ (3 x + 5) / 12`, `x ↦ x - 1 / 3` in the first row (start states `[[4, 0], [1, 1]]`,
`[[12, 0], [5, 3]]`, `[[3, 0], [-1, 3]]`), `x ↦ (x + 2) / 4`, `x ↦ (5 x + 4) / 20`,
`x ↦ x - 1 / 5` in the second. An identity `mul S (mat W) = mul (mat Y) N` with `N.a = 0` and
`0 < N.q` makes `(den Y, num Y)` proportional to the first column of `S` times `mat W`, so
`num Y / den Y` is the image of `x` and `Y.reverse` is the image list. Through one
configuration `C*` of the three states, reached from the start states by the prefix `[1, 3]` and
left by a fixed suffix, every word `W = [1, 3] ++ g ++ v` with a coupled loop `g` has all four
lists lettered and shaped (`RowOneWords`, `RowTwoWords`; `image_word_chain`,
`shapedList_of_ends`). Two fixed coupled loops at `C*` have the unipotent residues, so for every
`k` and every matrix `M` of determinant one over `ZMod (7 ^ k)` such a quadruple has the residue
`M` for `mat g` (`image_words_residues_row_one`, `image_words_residues_row_two`), and some
quadruple has `7 ^ k ∣ den W` (`image_words_seven_pow_row_one`, `image_words_seven_pow_row_two`).
So the residues modulo `7 ^ k` of the four continuant matrices of the lettered shaped quadruples
of a row fill every class of their determinant at every level `k`: no condition on these
residues alone separates a quadruple with `den D = 7 ^ 18` from the others.

Decide sites: the fixed words of the two rows (`rowOne_*`, `rowTwo_*`): the letters, the
identities of the prefix, of the two loops and of the suffix at the three states, and the residues
of the two loops modulo seven, each on one fixed word. -/

section CoupledImageLoops

theorem mul_mat_nil (S : Mat) : mul S (mat []) = S := by
  ext <;> simp [mat, mul]

theorem mat_nil_mul (S : Mat) : mul (mat []) S = S := by
  ext <;> simp [mat, mul]

/-- The word `g` read from the state `S` returns to `S` with a lettered output. -/
def ImageLoop (S : Mat) (g : List ℕ) : Prop :=
  ∃ h, Letters h ∧ mul S (mat g) = mul (mat h) S

theorem imageLoop_nil (S : Mat) : ImageLoop S [] :=
  ⟨[], by simp [Letters], by rw [mul_mat_nil, mat_nil_mul]⟩

theorem imageLoop_append {S : Mat} {g₁ g₂ : List ℕ} (h₁ : ImageLoop S g₁)
    (h₂ : ImageLoop S g₂) : ImageLoop S (g₁ ++ g₂) := by
  obtain ⟨k₁, l₁, e₁⟩ := h₁
  obtain ⟨k₂, l₂, e₂⟩ := h₂
  refine ⟨k₁ ++ k₂, letters_append.2 ⟨l₁, l₂⟩, ?_⟩
  calc mul S (mat (g₁ ++ g₂)) = mul (mul S (mat g₁)) (mat g₂) := by
        rw [mat_append, Mat.mul_assoc]
    _ = mul (mul (mat k₁) S) (mat g₂) := by rw [e₁]
    _ = mul (mat k₁) (mul S (mat g₂)) := Mat.mul_assoc _ _ _
    _ = mul (mat k₁) (mul (mat k₂) S) := by rw [e₂]
    _ = mul (mat (k₁ ++ k₂)) S := by rw [mat_append, Mat.mul_assoc]

/-- A coupled loop at the states `SB`, `SA`, `SC`: a word of even length with letters from one
to five that returns each of the three states to itself with a lettered output. -/
def CoupledLoop (SB SA SC : Mat) (g : List ℕ) : Prop :=
  Letters g ∧ Even g.length ∧ ImageLoop SB g ∧ ImageLoop SA g ∧ ImageLoop SC g

theorem coupledLoop_nil (SB SA SC : Mat) : CoupledLoop SB SA SC [] :=
  ⟨by simp [Letters], by simp, imageLoop_nil SB, imageLoop_nil SA, imageLoop_nil SC⟩

theorem coupledLoop_append {SB SA SC : Mat} {g₁ g₂ : List ℕ} (h₁ : CoupledLoop SB SA SC g₁)
    (h₂ : CoupledLoop SB SA SC g₂) : CoupledLoop SB SA SC (g₁ ++ g₂) :=
  ⟨letters_append.2 ⟨h₁.1, h₂.1⟩, by rw [List.length_append]; exact h₁.2.1.add h₂.2.1,
    imageLoop_append h₁.2.2.1 h₂.2.2.1, imageLoop_append h₁.2.2.2.1 h₂.2.2.2.1,
    imageLoop_append h₁.2.2.2.2 h₂.2.2.2.2⟩

/-- The integer matrices of the coupled loops at three states. -/
def coupledSubmonoid (SB SA SC : Mat) : Submonoid (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {A | ∃ g, CoupledLoop SB SA SC g ∧ toInt (mat g) = A}
  one_mem' := ⟨[], coupledLoop_nil SB SA SC, toInt_mat_nil⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, h₁, rfl⟩ ⟨g₂, h₂, rfl⟩
    exact ⟨g₁ ++ g₂, coupledLoop_append h₁ h₂, by rw [mat_append, toInt_mul]⟩

theorem coupledSubmonoid_det (SB SA SC : Mat) :
    ∀ t ∈ coupledSubmonoid SB SA SC, t.det = 1 := by
  rintro _ ⟨g, hg, rfl⟩
  rw [det_toInt, det_mat, hg.2.1.neg_one_pow]

/-- The residues modulo seven of the coupled loops at three states. -/
def coupledMonoid (SB SA SC : Mat) : Submonoid (Matrix (Fin 2) (Fin 2) (ZMod 7)) where
  carrier := {M | ∃ g, CoupledLoop SB SA SC g ∧ toZMod 7 (mat g) = M}
  one_mem' := ⟨[], coupledLoop_nil SB SA SC, toZMod_mat_nil 7⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, h₁, rfl⟩ ⟨g₂, h₂, rfl⟩
    exact ⟨g₁ ++ g₂, coupledLoop_append h₁ h₂, by rw [mat_append, toZMod_mul]⟩

/-- Two coupled loops with the unipotent residues modulo seven make every matrix of determinant
one over `ZMod (7 ^ k)` the residue of a coupled loop, for every `k`. -/
theorem coupled_residues_pow (SB SA SC : Mat) (gU gL : List ℕ)
    (hU : CoupledLoop SB SA SC gU ∧ toZMod 7 (mat gU) = !![1, 1; 0, 1])
    (hL : CoupledLoop SB SA SC gL ∧ toZMod 7 (mat gL) = !![1, 0; 1, 1])
    (k : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ k))) (hM : M.det = 1) :
    ∃ g, CoupledLoop SB SA SC g ∧ toZMod (7 ^ k) (mat g) = M := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h1 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 7), M.det = 1 →
      ∃ t ∈ coupledSubmonoid SB SA SC, redMat 7 t = M := by
    intro M hM
    obtain ⟨g, hg, e⟩ := sl2_mem_of_unipotent (coupledMonoid SB SA SC) ⟨gU, hU⟩ ⟨gL, hL⟩ M hM
    exact ⟨toInt (mat g), ⟨g, hg, rfl⟩, by rw [← toZMod_eq_redMat, e]⟩
  obtain ⟨t, ⟨g, hg, rfl⟩, e⟩ := sl2_cover_zmod _ (coupledSubmonoid_det SB SA SC) h1 k M hM
  exact ⟨g, hg, by rw [toZMod_eq_redMat, e]⟩

/-- A prefix to the state `C`, a loop at `C` and a suffix from `C` give the identity of the
whole word. -/
theorem image_word_chain {S C N : Mat} {u g v ou h ov : List ℕ}
    (hu : mul S (mat u) = mul (mat ou) C) (hg : mul C (mat g) = mul (mat h) C)
    (hv : mul C (mat v) = mul (mat ov) N) :
    mul S (mat (u ++ g ++ v)) = mul (mat (ou ++ h ++ ov)) N := by
  calc mul S (mat (u ++ g ++ v)) = mul (mul (mul S (mat u)) (mat g)) (mat v) := by
        simp only [mat_append, Mat.mul_assoc]
    _ = mul (mat ou) (mul (mul C (mat g)) (mat v)) := by rw [hu]; simp only [Mat.mul_assoc]
    _ = mul (mat ou) (mul (mat h) (mul C (mat v))) := by rw [hg]; simp only [Mat.mul_assoc]
    _ = mul (mat (ou ++ h ++ ov)) N := by rw [hv]; simp only [mat_append, Mat.mul_assoc]

/-- The words of a row through `C*`: a prefix, a coupled loop and a suffix, with the three image
identities. -/
theorem coupled_words {SB SA SC CB CA CC NB NA NC : Mat}
    {u v gU gL ouB ouA ouC ovB ovA ovC : List ℕ}
    (hU : CoupledLoop CB CA CC gU ∧ toZMod 7 (mat gU) = !![1, 1; 0, 1])
    (hL : CoupledLoop CB CA CC gL ∧ toZMod 7 (mat gL) = !![1, 0; 1, 1])
    (pB : mul SB (mat u) = mul (mat ouB) CB) (pA : mul SA (mat u) = mul (mat ouA) CA)
    (pC : mul SC (mat u) = mul (mat ouC) CC)
    (sB : mul CB (mat v) = mul (mat ovB) NB) (sA : mul CA (mat v) = mul (mat ovA) NA)
    (sC : mul CC (mat v) = mul (mat ovC) NC)
    (k : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ k))) (hM : M.det = 1) :
    ∃ g hB hA hC : List ℕ, Letters g ∧ Letters hB ∧ Letters hA ∧ Letters hC ∧
      mul SB (mat (u ++ g ++ v)) = mul (mat (ouB ++ hB ++ ovB)) NB ∧
      mul SA (mat (u ++ g ++ v)) = mul (mat (ouA ++ hA ++ ovA)) NA ∧
      mul SC (mat (u ++ g ++ v)) = mul (mat (ouC ++ hC ++ ovC)) NC ∧
      toZMod (7 ^ k) (mat g) = M := by
  obtain ⟨g, ⟨hg, -, ⟨hB, lB, eB⟩, ⟨hA, lA, eA⟩, ⟨hC, lC, eC⟩⟩, e⟩ :=
    coupled_residues_pow CB CA CC gU gL hU hL k M hM
  exact ⟨g, hB, hA, hC, hg, lB, lA, lC, image_word_chain pB eB sB, image_word_chain pA eA sA,
    image_word_chain pC eC sC, e⟩

theorem startA_append {P : List ℕ} (x : List ℕ) (h : StartA P) : StartA (P ++ x) := by
  obtain ⟨k, s, h1, h2, rfl⟩ := h
  exact ⟨k, s ++ x, h1, h2, by simp⟩

theorem startB_append {P : List ℕ} (x : List ℕ) (h : StartB P) : StartB (P ++ x) := by
  obtain ⟨c, s, h1, h2, rfl⟩ := h
  exact ⟨c, s ++ x, h1, h2, by simp⟩

/-- The shapes of a lettered list are fixed by its two ends. -/
theorem shapedList_of_ends (P m S₀ S : List ℕ) (hP : StartA P ∨ StartB P)
    (hS : EndA S₀ S ∨ EndB S₀ S) (hl : Letters (P ++ m ++ S)) :
    oddOrb_shapedList (P ++ m ++ S) := by
  refine ⟨P ++ m ++ S₀, ?_, ?_, hl⟩
  · rw [List.append_assoc]
    rcases hP with h | h
    · exact Or.inl (startA_append _ h)
    · exact Or.inr (startB_append _ h)
  · rcases hS with ⟨k, h1, h2, rfl⟩ | ⟨c, h1, h2, rfl⟩
    · exact Or.inl ⟨k, h1, h2, by simp⟩
    · exact Or.inr ⟨c, h1, h2, by simp⟩

/-- An image list `(ou ++ h ++ ovT).reverse` with lettered parts and shaped ends. -/
theorem image_word_facts (ou h ovT S₀ : List ℕ) (lou : Letters ou) (lh : Letters h)
    (lov : Letters ovT) (hP : StartA ovT.reverse ∨ StartB ovT.reverse)
    (hS : EndA S₀ ou.reverse ∨ EndB S₀ ou.reverse) :
    Letters (ou ++ h ++ ovT) ∧ oddOrb_shapedList (ou ++ h ++ ovT).reverse := by
  have hl : Letters (ou ++ h ++ ovT) := letters_append.2 ⟨letters_append.2 ⟨lou, lh⟩, lov⟩
  refine ⟨hl, ?_⟩
  have e : (ou ++ h ++ ovT).reverse = ovT.reverse ++ h.reverse ++ ou.reverse := by simp
  rw [e]
  refine shapedList_of_ends _ _ S₀ _ hP hS ?_
  intro x hx
  rw [← e] at hx
  exact hl x (List.mem_reverse.1 hx)

/-- The least coupled loop at `C*` of the row `(3, 2, 5)` whose matrix is `[[1, 1], [0, 1]]` modulo
seven. -/
def rowOne_loopU : List ℕ := [1, 3, 1, 1, 2, 4, 4, 5, 1, 3, 1, 3]

/-- The least coupled loop at `C*` of the row `(3, 2, 5)` whose matrix is `[[1, 0], [1, 1]]` modulo
seven. -/
def rowOne_loopL : List ℕ := [1, 3, 3, 1, 3, 3, 3, 1, 2, 3, 1, 3]

/-- The loop `rowOne_loopU` at `C*` of the row `(3, 2, 5)`, checked by `decide` on this one word and
its three output words. -/
theorem rowOne_upper :
    CoupledLoop ⟨7, 2, 2, 0⟩ ⟨9, 0, 1, 4⟩ ⟨5, 2, 2, -1⟩ rowOne_loopU ∧
      toZMod 7 (mat rowOne_loopU) = !![1, 1; 0, 1] := by
  refine ⟨⟨by unfold Letters; decide +kernel, ⟨6, by decide +kernel⟩, ?_, ?_, ?_⟩,
    by decide +kernel⟩
  · exact ⟨[4, 3, 1, 1, 5, 4, 4, 2, 2, 3],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[2, 5, 1, 1, 3, 1, 1, 3, 5, 1, 2, 1, 1, 1],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[5, 2, 1, 1, 3, 1, 1, 3, 1, 5, 4, 2],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The loop `rowOne_loopL` at `C*` of the row `(3, 2, 5)`, checked by `decide` on this one word and
its three output words. -/
theorem rowOne_lower :
    CoupledLoop ⟨7, 2, 2, 0⟩ ⟨9, 0, 1, 4⟩ ⟨5, 2, 2, -1⟩ rowOne_loopL ∧
      toZMod 7 (mat rowOne_loopL) = !![1, 0; 1, 1] := by
  refine ⟨⟨by unfold Letters; decide +kernel, ⟨6, by decide +kernel⟩, ?_, ?_, ?_⟩,
    by decide +kernel⟩
  · exact ⟨[4, 3, 1, 3, 3, 1, 2, 1, 3, 2, 1, 3],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[2, 4, 1, 1, 1, 3, 2, 3, 1, 2, 3, 1, 1, 1],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[5, 3, 2, 3, 1, 1, 1, 3, 2, 1, 3, 2],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The prefix `[1, 3]` of the row `(3, 2, 5)`, image map B: the start state goes to the state at
`C*` with the output `[2]`. -/
theorem rowOne_preB : mul ⟨4, 0, 1, 1⟩ (mat [1, 3]) = mul (mat [2]) ⟨7, 2, 2, 0⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The suffix `[2]` of the row `(3, 2, 5)`, image map B: the state at `C*` goes to the output
`[4]` and a matrix with lower left entry zero. -/
theorem rowOne_sufB : mul ⟨7, 2, 2, 0⟩ (mat [2]) = mul (mat [4]) ⟨4, 2, 0, -1⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The prefix `[1, 3]` of the row `(3, 2, 5)`, image map A: the start state goes to the state at
`C*` with the output `[1, 1, 1, 1]`. -/
theorem rowOne_preA : mul ⟨12, 0, 5, 3⟩ (mat [1, 3]) = mul (mat [1, 1, 1, 1]) ⟨9, 0, 1, 4⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The suffix `[2]` of the row `(3, 2, 5)`, image map A: the state at `C*` goes to the output
`[3]` and a matrix with lower left entry zero. -/
theorem rowOne_sufA : mul ⟨9, 0, 1, 4⟩ (mat [2]) = mul (mat [3]) ⟨6, 1, 0, 6⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The prefix `[1, 3]` of the row `(3, 2, 5)`, image map C: the start state goes to the state at
`C*` with the output `[2]`. -/
theorem rowOne_preC : mul ⟨3, 0, -1, 3⟩ (mat [1, 3]) = mul (mat [2]) ⟨5, 2, 2, -1⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The suffix `[2]` of the row `(3, 2, 5)`, image map C: the state at `C*` goes to the output
`[4]` and a matrix with lower left entry zero. -/
theorem rowOne_sufC : mul ⟨5, 2, 2, -1⟩ (mat [2]) = mul (mat [4]) ⟨3, 2, 0, -3⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The least coupled loop at `C*` of the row `(5, 2, 3)` whose matrix is `[[1, 1], [0, 1]]` modulo
seven. -/
def rowTwo_loopU : List ℕ := [4, 2, 3, 1, 3, 2, 2, 1, 5, 5, 3, 1, 3, 4]

/-- The least coupled loop at `C*` of the row `(5, 2, 3)` whose matrix is `[[1, 0], [1, 1]]` modulo
seven. -/
def rowTwo_loopL : List ℕ := [2, 4, 3, 2, 1, 3, 2, 1, 4, 2, 1, 2, 3, 4]

/-- The loop `rowTwo_loopU` at `C*` of the row `(5, 2, 3)`, checked by `decide` on this one word and
its three output words. -/
theorem rowTwo_upper :
    CoupledLoop ⟨5, 1, 1, 1⟩ ⟨31, 9, 18, 2⟩ ⟨9, 1, 2, 3⟩ rowTwo_loopU ∧
      toZMod 7 (mat rowTwo_loopU) = !![1, 1; 0, 1] := by
  refine ⟨⟨by unfold Letters; decide +kernel, ⟨7, by decide +kernel⟩, ?_, ?_, ?_⟩,
    by decide +kernel⟩
  · exact ⟨[4, 3, 1, 3, 2, 3, 1, 4, 5, 1, 2, 4, 2, 4],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[1, 1, 3, 1, 3, 4, 1, 5, 4, 1, 3, 1, 1, 3, 1, 1, 3, 1],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[3, 2, 4, 3, 5, 1, 2, 2, 3, 1, 1, 3, 1, 1, 3, 2],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The loop `rowTwo_loopL` at `C*` of the row `(5, 2, 3)`, checked by `decide` on this one word and
its three output words. -/
theorem rowTwo_lower :
    CoupledLoop ⟨5, 1, 1, 1⟩ ⟨31, 9, 18, 2⟩ ⟨9, 1, 2, 3⟩ rowTwo_loopL ∧
      toZMod 7 (mat rowTwo_loopL) = !![1, 0; 1, 1] := by
  refine ⟨⟨by unfold Letters; decide +kernel, ⟨7, by decide +kernel⟩, ?_, ?_, ?_⟩,
    by decide +kernel⟩
  · exact ⟨[3, 1, 3, 4, 1, 2, 3, 1, 2, 3, 5, 2, 1, 4],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[1, 1, 5, 1, 5, 2, 4, 2, 1, 1, 1, 2, 2, 2, 4, 1],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[2, 1, 4, 1, 2, 1, 3, 5, 2, 4, 1, 5, 3, 2],
      by unfold Letters; decide +kernel,
      Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The prefix `[1, 3]` of the row `(5, 2, 3)`, image map B: the start state goes to the state at
`C*` with the output `[1, 2]`. -/
theorem rowTwo_preB : mul ⟨4, 0, 2, 1⟩ (mat [1, 3]) = mul (mat [1, 2]) ⟨5, 1, 1, 1⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The suffix `[4, 3]` of the row `(5, 2, 3)`, image map B: the state at `C*` goes to the output
`[4, 4]` and a matrix with lower left entry zero. -/
theorem rowTwo_sufB : mul ⟨5, 1, 1, 1⟩ (mat [4, 3]) = mul (mat [4, 4]) ⟨4, 1, 0, 1⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The prefix `[1, 3]` of the row `(5, 2, 3)`, image map A: the start state goes to the state at
`C*` with the output `[2]`. -/
theorem rowTwo_preA : mul ⟨20, 0, 4, 5⟩ (mat [1, 3]) = mul (mat [2]) ⟨31, 9, 18, 2⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The suffix `[4, 3]` of the row `(5, 2, 3)`, image map A: the state at `C*` goes to the output
`[1, 1, 3, 1, 4]` and a matrix with lower left entry zero. -/
theorem rowTwo_sufA : mul ⟨31, 9, 18, 2⟩ (mat [4, 3]) = mul (mat [1, 1, 3, 1, 4]) ⟨10, 1, 0, 10⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The prefix `[1, 3]` of the row `(5, 2, 3)`, image map C: the start state goes to the state at
`C*` with the output `[1, 1]`. -/
theorem rowTwo_preC : mul ⟨5, 0, -1, 5⟩ (mat [1, 3]) = mul (mat [1, 1]) ⟨9, 1, 2, 3⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The suffix `[4, 3]` of the row `(5, 2, 3)`, image map C: the state at `C*` goes to the output
`[3, 2, 3]` and a matrix with lower left entry zero. -/
theorem rowTwo_sufC : mul ⟨9, 1, 2, 3⟩ (mat [4, 3]) = mul (mat [3, 2, 3]) ⟨5, 3, 0, -5⟩ :=
  Mat.ext (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The quadruples of the row `(3, 2, 5)` through `C*`: the read word `W = [1, 3] ++ g ++ [2]` and
the image words of `x ↦ (x + 1) / 4`, `x ↦ (3 x + 5) / 12`, `x ↦ x - 1 / 3`, all lettered, the four
reversed lists shaped, with the identities of the start states. -/
def RowOneWords (g hB hA hC : List ℕ) : Prop :=
  Letters ([1, 3] ++ g ++ [2]) ∧ oddOrb_shapedList ([1, 3] ++ g ++ [2]).reverse ∧
    Letters ([2] ++ hB ++ [4]) ∧ oddOrb_shapedList ([2] ++ hB ++ [4]).reverse ∧
    mul ⟨4, 0, 1, 1⟩ (mat ([1, 3] ++ g ++ [2])) = mul (mat ([2] ++ hB ++ [4])) ⟨4, 2, 0, -1⟩ ∧
    Letters ([1, 1, 1, 1] ++ hA ++ [3]) ∧ oddOrb_shapedList ([1, 1, 1, 1] ++ hA ++ [3]).reverse ∧
    mul ⟨12, 0, 5, 3⟩ (mat ([1, 3] ++ g ++ [2])) =
      mul (mat ([1, 1, 1, 1] ++ hA ++ [3])) ⟨6, 1, 0, 6⟩ ∧
    Letters ([2] ++ hC ++ [4]) ∧ oddOrb_shapedList ([2] ++ hC ++ [4]).reverse ∧
    mul ⟨3, 0, -1, 3⟩ (mat ([1, 3] ++ g ++ [2])) = mul (mat ([2] ++ hC ++ [4])) ⟨3, 2, 0, -3⟩

/-- The row `(3, 2, 5)`: for every `k` and every matrix `M` of determinant one over
`ZMod (7 ^ k)` there is a quadruple through `C*` whose loop has the residue `M`. -/
theorem image_words_residues_row_one (k : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ k)))
    (hM : M.det = 1) :
    ∃ g hB hA hC : List ℕ, RowOneWords g hB hA hC ∧ toZMod (7 ^ k) (mat g) = M := by
  obtain ⟨g, hB, hA, hC, lg, lB, lA, lC, eB, eA, eC, e⟩ :=
    coupled_words rowOne_upper rowOne_lower rowOne_preB rowOne_preA rowOne_preC rowOne_sufB
      rowOne_sufA rowOne_sufC k M hM
  obtain ⟨wl, wsh⟩ := image_word_facts [1, 3] g [2] [] (by unfold Letters; decide) lg
    (by unfold Letters; decide) (Or.inl ⟨2, [], by norm_num, by norm_num, rfl⟩)
    (Or.inr ⟨3, by norm_num, by norm_num, rfl⟩)
  obtain ⟨bl, bsh⟩ := image_word_facts [2] hB [4] [] (by unfold Letters; decide) lB
    (by unfold Letters; decide) (Or.inl ⟨4, [], by norm_num, by norm_num, rfl⟩)
    (Or.inl ⟨1, by norm_num, by norm_num, rfl⟩)
  obtain ⟨al, ash⟩ := image_word_facts [1, 1, 1, 1] hA [3] [1, 1] (by unfold Letters; decide) lA
    (by unfold Letters; decide) (Or.inl ⟨3, [], by norm_num, by norm_num, rfl⟩)
    (Or.inr ⟨1, by norm_num, by norm_num, rfl⟩)
  obtain ⟨cl, csh⟩ := image_word_facts [2] hC [4] [] (by unfold Letters; decide) lC
    (by unfold Letters; decide) (Or.inl ⟨4, [], by norm_num, by norm_num, rfl⟩)
    (Or.inl ⟨1, by norm_num, by norm_num, rfl⟩)
  refine ⟨g, hB, hA, hC, ?_, e⟩
  unfold RowOneWords
  exact ⟨wl, wsh, bl, bsh, eB, al, ash, eA, cl, csh, eC⟩

/-- The row `(3, 2, 5)`: for every `k` some quadruple through `C*` has `7 ^ k ∣ den W`. -/
theorem image_words_seven_pow_row_one (k : ℕ) :
    ∃ g hB hA hC : List ℕ, RowOneWords g hB hA hC ∧ (7 : ℤ) ^ k ∣ (mat ([1, 3] ++ g ++ [2])).q := by
  have hM : (!![1, -3; -3, 10] : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ k))).det = 1 := by
    rw [Matrix.det_fin_two_of]
    ring
  obtain ⟨g, hB, hA, hC, hw, hg⟩ := image_words_residues_row_one k _ hM
  refine ⟨g, hB, hA, hC, hw, ?_⟩
  have e : toZMod (7 ^ k) (mat ([1, 3] ++ g ++ [2])) = !![0, 1; 1, 0] := by
    rw [mat_append, mat_append, toZMod_mul, toZMod_mul, hg]
    have h13 : toZMod (7 ^ k) (mat [1, 3]) = !![4, 1; 3, 1] := by
      norm_num [toZMod, mat]
    have h2 : toZMod (7 ^ k) (mat [2]) = !![2, 1; 1, 0] := by
      norm_num [toZMod, mat]
    rw [h13, h2]
    simp only [Matrix.mul_fin_two]
    norm_num
  have h0 : ((mat ([1, 3] ++ g ++ [2])).q : ZMod (7 ^ k)) = 0 := by
    have := congrFun (congrFun e 0) 0
    simpa [toZMod] using this
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (7 ^ k)).mp h0
  exact_mod_cast this

/-- The quadruples of the row `(5, 2, 3)` through `C*`: the read word `W = [1, 3] ++ g ++ [4, 3]`
and the image words of `x ↦ (x + 2) / 4`, `x ↦ (5 x + 4) / 20`, `x ↦ x - 1 / 5`, all lettered,
the four reversed lists shaped, with the identities of the start states. -/
def RowTwoWords (g hB hA hC : List ℕ) : Prop :=
  Letters ([1, 3] ++ g ++ [4, 3]) ∧ oddOrb_shapedList ([1, 3] ++ g ++ [4, 3]).reverse ∧
    Letters ([1, 2] ++ hB ++ [4, 4]) ∧ oddOrb_shapedList ([1, 2] ++ hB ++ [4, 4]).reverse ∧
    mul ⟨4, 0, 2, 1⟩ (mat ([1, 3] ++ g ++ [4, 3])) =
      mul (mat ([1, 2] ++ hB ++ [4, 4])) ⟨4, 1, 0, 1⟩ ∧
    Letters ([2] ++ hA ++ [1, 1, 3, 1, 4]) ∧
    oddOrb_shapedList ([2] ++ hA ++ [1, 1, 3, 1, 4]).reverse ∧
    mul ⟨20, 0, 4, 5⟩ (mat ([1, 3] ++ g ++ [4, 3])) =
      mul (mat ([2] ++ hA ++ [1, 1, 3, 1, 4])) ⟨10, 1, 0, 10⟩ ∧
    Letters ([1, 1] ++ hC ++ [3, 2, 3]) ∧ oddOrb_shapedList ([1, 1] ++ hC ++ [3, 2, 3]).reverse ∧
    mul ⟨5, 0, -1, 5⟩ (mat ([1, 3] ++ g ++ [4, 3])) =
      mul (mat ([1, 1] ++ hC ++ [3, 2, 3])) ⟨5, 3, 0, -5⟩

/-- The row `(5, 2, 3)`: for every `k` and every matrix `M` of determinant one over
`ZMod (7 ^ k)` there is a quadruple through `C*` whose loop has the residue `M`. -/
theorem image_words_residues_row_two (k : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ k)))
    (hM : M.det = 1) :
    ∃ g hB hA hC : List ℕ, RowTwoWords g hB hA hC ∧ toZMod (7 ^ k) (mat g) = M := by
  obtain ⟨g, hB, hA, hC, lg, lB, lA, lC, eB, eA, eC, e⟩ :=
    coupled_words rowTwo_upper rowTwo_lower rowTwo_preB rowTwo_preA rowTwo_preC rowTwo_sufB
      rowTwo_sufA rowTwo_sufC k M hM
  obtain ⟨wl, wsh⟩ := image_word_facts [1, 3] g [4, 3] [] (by unfold Letters; decide) lg
    (by unfold Letters; decide) (Or.inl ⟨3, [4], by norm_num, by norm_num, rfl⟩)
    (Or.inr ⟨3, by norm_num, by norm_num, rfl⟩)
  obtain ⟨bl, bsh⟩ := image_word_facts [1, 2] hB [4, 4] [] (by unfold Letters; decide) lB
    (by unfold Letters; decide) (Or.inl ⟨4, [4], by norm_num, by norm_num, rfl⟩)
    (Or.inr ⟨2, by norm_num, by norm_num, rfl⟩)
  obtain ⟨al, ash⟩ := image_word_facts [2] hA [1, 1, 3, 1, 4] [] (by unfold Letters; decide) lA
    (by unfold Letters; decide) (Or.inl ⟨4, [1, 3, 1, 1], by norm_num, by norm_num, rfl⟩)
    (Or.inl ⟨1, by norm_num, by norm_num, rfl⟩)
  obtain ⟨cl, csh⟩ := image_word_facts [1, 1] hC [3, 2, 3] [] (by unfold Letters; decide) lC
    (by unfold Letters; decide) (Or.inl ⟨3, [2, 3], by norm_num, by norm_num, rfl⟩)
    (Or.inr ⟨1, by norm_num, by norm_num, rfl⟩)
  refine ⟨g, hB, hA, hC, ?_, e⟩
  unfold RowTwoWords
  exact ⟨wl, wsh, bl, bsh, eB, al, ash, eA, cl, csh, eC⟩

/-- The row `(5, 2, 3)`: for every `k` some quadruple through `C*` has `7 ^ k ∣ den W`. -/
theorem image_words_seven_pow_row_two (k : ℕ) :
    ∃ g hB hA hC : List ℕ, RowTwoWords g hB hA hC ∧
      (7 : ℤ) ^ k ∣ (mat ([1, 3] ++ g ++ [4, 3])).q := by
  have hM : (!![2, -9; -5, 23] : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ k))).det = 1 := by
    rw [Matrix.det_fin_two_of]
    ring
  obtain ⟨g, hB, hA, hC, hw, hg⟩ := image_words_residues_row_two k _ hM
  refine ⟨g, hB, hA, hC, hw, ?_⟩
  have e : toZMod (7 ^ k) (mat ([1, 3] ++ g ++ [4, 3])) = !![0, -1; 1, 0] := by
    rw [mat_append, mat_append, toZMod_mul, toZMod_mul, hg]
    have h13 : toZMod (7 ^ k) (mat [1, 3]) = !![4, 1; 3, 1] := by
      norm_num [toZMod, mat]
    have h43 : toZMod (7 ^ k) (mat [4, 3]) = !![13, 4; 3, 1] := by
      norm_num [toZMod, mat]
    rw [h13, h43]
    simp only [Matrix.mul_fin_two]
    norm_num
  have h0 : ((mat ([1, 3] ++ g ++ [4, 3])).q : ZMod (7 ^ k)) = 0 := by
    have := congrFun (congrFun e 0) 0
    simpa [toZMod] using this
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (7 ^ k)).mp h0
  exact_mod_cast this

end CoupledImageLoops

end ZarembaSeven
