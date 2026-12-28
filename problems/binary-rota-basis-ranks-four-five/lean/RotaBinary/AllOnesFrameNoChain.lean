import RotaBinary.AllOnesRowWindow

/-!
# The frame `(e, e, J - I, allOnesRow, allOnesRow)` has no chain at any row

**The column window count.** A column `f` of a `6 × 6` matrix over `𝔽₂` with a zero and a nonzero
entry has a zero followed by a nonzero entry in the cyclic order (`exists_zero_succ_ne_zero`), so
its support and its double-zero windows (`w` with `f w = f (w + 1) = 0`) number at most five
(`card_support_add_card_doubleZero_le`). Counted over the six columns, the weights of the rows
and the common zeros of the six windows number at most thirty
(`sum_card_row_add_sum_card_window_le`).

**Row `0`.** The companions are `e, J - I, allOnesRow, allOnesRow`. Every row of `Φ` has
weight at least two (the complement basis, `one_lt_card_support_of_complementWindows`), and
every window has three common zeros: three distinct coordinates, or beside `J` two coordinates
and the coordinate `t` of `J - e_t`. So the weights sum to at most `30 - 18 = 12`, while an odd
row, which `det Φ ≠ 0` demands, makes them at least `13` (`false_of_complementWindows`). Row
`1` is row `0` after the swap of the two coordinate rows.

**Row `2`.** The companions are `e, e, allOnesRow, allOnesRow`: four common zeros off the two
windows with `J`, three on them, so the weights sum to at most `30 - 22 = 8`, while every row
is nonzero and the at least three rows of the two windows with `J` have even nonzero weight
(`not_twoWindow_allOnesRow_allOnesRow`).

With the rows `3, 4` (`allOnesFrame_remainder_no_chain`) the frame lies in `ChainRemainderSix`
(`chainRemainderSix_allOnesFrame`), so not every member of the remainder of `R2' 5`
has a chain at some row (`not_forall_remainderSix_exists_codimTwoChain`).

## decide sites

Inequalities of fixed elements of `Fin 4`, `Fin 5` and `Fin 6` only.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The support of the row `x` of `Φ`. -/
def rowSupport (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (x : Fin 6) : Finset (Fin 6) :=
  univ.filter fun t => Φ x t ≠ 0

/-- The common zeros of the rows `w` and `w + 1` of `Φ`: the window `w`. -/
def windowZeros (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (w : Fin 6) : Finset (Fin 6) :=
  univ.filter fun t => Φ w t = 0 ∧ Φ (w + 1) t = 0

theorem mem_windowZeros (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (w t : Fin 6) :
    t ∈ windowZeros Φ w ↔ Φ w t = 0 ∧ Φ (w + 1) t = 0 := by
  simp [windowZeros]

/-- **A zero followed by a nonzero entry** in the cyclic order of `Fin 6`. -/
theorem exists_zero_succ_ne_zero (f : Fin 6 → ZMod 2) {r0 r1 : Fin 6} (h0 : f r0 = 0)
    (h1 : f r1 ≠ 0) : ∃ w, f w = 0 ∧ f (w + 1) ≠ 0 := by
  by_contra hno
  push Not at hno
  let g : ℕ → Fin 6 := fun k => ⟨(r0.val + k) % 6, Nat.mod_lt _ (by norm_num)⟩
  have g0 : g 0 = r0 := Fin.ext (by simp [g, Nat.mod_eq_of_lt r0.isLt])
  have gs : ∀ k, g (k + 1) = g k + 1 := by
    intro k
    apply Fin.ext
    rw [Fin.val_add]
    simp only [g, Fin.val_one]
    omega
  have hk : ∀ k : ℕ, f (g k) = 0 := by
    intro k
    induction k with
    | zero => rw [g0]; exact h0
    | succ k ih =>
      rw [gs]
      exact hno _ ih
  apply h1
  have e : g (r1.val + 6 - r0.val) = r1 := by
    apply Fin.ext
    simp only [g]
    have := r0.isLt
    have := r1.isLt
    omega
  rw [← e]
  exact hk _

/-- **The column window count**: for a column with a zero and a nonzero entry, its support and
its double-zero windows number at most five. -/
theorem card_support_add_card_doubleZero_le (f : Fin 6 → ZMod 2) {r0 r1 : Fin 6}
    (h0 : f r0 = 0) (h1 : f r1 ≠ 0) :
    (univ.filter fun r => f r ≠ 0).card +
      (univ.filter fun w => f w = 0 ∧ f (w + 1) = 0).card ≤ 5 := by
  obtain ⟨w0, hw0, hw1⟩ := exists_zero_succ_ne_zero f h0 h1
  have hdisj : Disjoint (univ.filter fun r => f r ≠ 0)
      (univ.filter fun w => f w = 0 ∧ f (w + 1) = 0) := by
    rw [disjoint_filter]
    exact fun r _ hr h => hr h.1
  have hsub : (univ.filter fun r => f r ≠ 0) ∪
      (univ.filter fun w => f w = 0 ∧ f (w + 1) = 0) ⊆ univ.erase w0 := by
    intro x hx
    refine mem_erase.2 ⟨fun e => ?_, mem_univ x⟩
    rw [e] at hx
    rcases mem_union.1 hx with h | h
    · exact (mem_filter.1 h).2 hw0
    · exact hw1 (mem_filter.1 h).2.2
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ w0), card_univ,
    Fintype.card_fin] at hc
  omega

/-- **The double count**: if every column of `Φ` has a zero and a nonzero entry, the weights of
the rows and the common zeros of the six windows number at most thirty. -/
theorem sum_card_row_add_sum_card_window_le (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (hz : ∀ t, ∃ r, Φ r t = 0) (hn : ∀ t, ∃ r, Φ r t ≠ 0) :
    ∑ x, (rowSupport Φ x).card + ∑ w, (windowZeros Φ w).card ≤ 30 := by
  have e1 : ∑ x, (rowSupport Φ x).card = ∑ t, (univ.filter fun r => Φ r t ≠ 0).card := by
    simp only [rowSupport, card_filter]
    exact sum_comm
  have e2 : ∑ w, (windowZeros Φ w).card =
      ∑ t, (univ.filter fun w => Φ w t = 0 ∧ Φ (w + 1) t = 0).card := by
    simp only [windowZeros, card_filter]
    exact sum_comm
  rw [e1, e2, ← sum_add_distrib]
  calc ∑ t, ((univ.filter fun r => Φ r t ≠ 0).card +
        (univ.filter fun w => Φ w t = 0 ∧ Φ (w + 1) t = 0).card)
      ≤ ∑ _t : Fin 6, 5 := by
        refine sum_le_sum fun t _ => ?_
        obtain ⟨r0, h0⟩ := hz t
        obtain ⟨r1, h1⟩ := hn t
        exact card_support_add_card_doubleZero_le (fun r => Φ r t) h0 h1
    _ = 30 := by simp

/-- A row over `𝔽₂` sums to its weight. -/
theorem sum_eq_card_support (g : Fin 6 → ZMod 2) :
    ∑ d, g d = ((univ.filter fun d => g d ≠ 0).card : ZMod 2) := by
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : g d = 0
  · rw [if_neg (not_not.2 h), h]
  · rw [if_pos h, zmod_two_eq_one_of_ne_zero _ h]

/-- A nonzero row with sum zero has weight at least two. -/
theorem two_le_card_support_of_sum_eq_zero (g : Fin 6 → ZMod 2) (hg : ∃ d, g d ≠ 0)
    (hs : ∑ d, g d = 0) : 2 ≤ (univ.filter fun d => g d ≠ 0).card := by
  obtain ⟨d, hd⟩ := hg
  have h1 : 0 < (univ.filter fun d => g d ≠ 0).card :=
    card_pos.2 ⟨d, mem_filter.2 ⟨mem_univ d, hd⟩⟩
  by_contra hlt
  have e : (univ.filter fun d => g d ≠ 0).card = 1 := by omega
  rw [sum_eq_card_support, e, Nat.cast_one] at hs
  exact one_ne_zero hs

/-- A row of weight at least two with sum one has weight at least three. -/
theorem three_le_card_support_of_sum_ne_zero (g : Fin 6 → ZMod 2)
    (h2 : 2 ≤ (univ.filter fun d => g d ≠ 0).card) (hs : ∑ d, g d ≠ 0) :
    3 ≤ (univ.filter fun d => g d ≠ 0).card := by
  by_contra hlt
  have e : (univ.filter fun d => g d ≠ 0).card = 2 := by omega
  rw [sum_eq_card_support, e] at hs
  exact hs (ZMod.natCast_self 2)

/-- An invertible matrix over `𝔽₂` has a row of odd weight. -/
theorem exists_sum_ne_zero_of_det_ne_zero (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (hΦ : Φ.det ≠ 0) : ∃ c, ∑ d, Φ c d ≠ 0 := by
  by_contra hno
  push Not at hno
  apply hΦ
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ => 1, fun h => by simpa using congrFun h 0, ?_⟩
  funext r
  simpa [Matrix.mulVec, dotProduct] using hno r

theorem exists_ne_zero_row (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hΦ : Φ.det ≠ 0) (x : Fin 6) :
    ∃ d, Φ x d ≠ 0 := by
  by_contra h
  push Not at h
  exact hΦ (Matrix.det_eq_zero_of_row_eq_zero x h)

theorem exists_ne_zero_column (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hΦ : Φ.det ≠ 0)
    (t : Fin 6) : ∃ r, Φ r t ≠ 0 := by
  by_contra h
  push Not at h
  exact hΦ (Matrix.det_eq_zero_of_column_eq_zero t h)

theorem mulVec_coord_apply (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (t x : Fin 6) :
    (Φ *ᵥ Pi.single t 1) x = Φ x t := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem allOnesRow_zero_apply (d : Fin 6) : allOnesRow 0 d = 1 := by
  rw [allOnesRow_zero]

theorem mulVec_allOnesRow_zero_apply (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (x : Fin 6) :
    (Φ *ᵥ allOnesRow 0) x = ∑ d, Φ x d := by
  rw [allOnesRow_zero]
  simp [Matrix.mulVec, dotProduct]

theorem mulVec_complementBasis_apply (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (t x : Fin 6) :
    (Φ *ᵥ complementBasis t) x = ∑ d, Φ x d - Φ x t := by
  have e : complementBasis t = (fun _ => (1 : ZMod 2)) - Pi.single t 1 := by
    funext s
    by_cases h : s = t
    · subst h
      simp [complementBasis]
    · simp [complementBasis, h]
  rw [e, Matrix.mulVec_sub, Pi.sub_apply, mulVec_coord_apply]
  simp [Matrix.mulVec, dotProduct]

/-- **Every row has weight at least two** when every window `c` kills the vector `J - e_{r c}`
of the complement basis, `r` a permutation. -/
theorem one_lt_card_support_of_complementWindows (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (hΦ : Φ.det ≠ 0) (r : Equiv.Perm (Fin 6))
    (hr : ∀ c, (Φ *ᵥ complementBasis (r c)) c = 0 ∧ (Φ *ᵥ complementBasis (r c)) (c + 1) = 0)
    (x : Fin 6) : 1 < (univ.filter fun d => Φ x d ≠ 0).card := by
  obtain ⟨d, hd⟩ := exists_ne_zero_row Φ hΦ x
  by_contra hno
  have hsing : ∀ d', Φ x d' ≠ 0 → d' = d := by
    intro d' hd'
    by_contra hne'
    exact hno (one_lt_card.2 ⟨d', by simp [hd'], d, by simp [hd], hne'⟩)
  have hform : ∀ v : Fin 6 → ZMod 2, (Φ *ᵥ v) x = v d := by
    intro v
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single d (fun d' _ hd' => by
        rw [not_not.1 fun h' => hd' (hsing d' h'), zero_mul])
      (fun h => absurd (mem_univ d) h), zmod_two_eq_one_of_ne_zero _ hd, one_mul]
  have ha := (hr x).1
  have hb := (hr (x - 1)).2
  rw [sub_add_cancel] at hb
  rw [hform] at ha hb
  have hrr : x = x - 1 :=
    r.injective ((eq_of_complementBasis_eq_zero ha).symm.trans (eq_of_complementBasis_eq_zero hb))
  exact absurd (sub_eq_self.1 hrr.symm) (by decide)

/-- In an independent family of four vectors the three vectors other than `i` do not sum to
zero. -/
theorem sum_ne_zero_of_linearIndependent (v : Fin 4 → Fin 6 → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) (i : Fin 4) :
    ∑ j, (if j = i then 0 else v j) ≠ 0 := by
  intro h
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 := Fintype.linearIndependent_iff.1 hv (fun k => if k = i then 0 else 1)
    (by simpa [ite_smul] using h) j
  simp [hj] at h1

/-- In an independent family of four vectors no three of them sum to zero. -/
theorem three_sums_ne_zero (v : Fin 4 → Fin 6 → ZMod 2) (hv : LinearIndependent (ZMod 2) v) :
    v 0 + v 1 + v 2 ≠ 0 ∧ v 0 + v 1 + v 3 ≠ 0 ∧ v 1 + v 2 + v 3 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := sum_ne_zero_of_linearIndependent v hv 3
    simpa [Fin.sum_univ_four] using h
  · have h := sum_ne_zero_of_linearIndependent v hv 2
    simpa [Fin.sum_univ_four] using h
  · have h := sum_ne_zero_of_linearIndependent v hv 0
    simpa [Fin.sum_univ_four] using h

/-- `e_t + (J - e_t) + J = 0` over `𝔽₂`, read at one coordinate. -/
theorem single_add_complementBasis_add_one (t d : Fin 6) :
    (Pi.single t 1 : Fin 6 → ZMod 2) d + complementBasis t d + 1 = 0 := by
  by_cases h : d = t
  · subst h
    simp only [Pi.single_eq_same, complementBasis]
    rfl
  · simp only [Pi.single_apply, complementBasis, if_neg h, zero_add]
    rfl

/-- **The window count at row `0`**: no invertible `Φ` and permutations `a, r, p, q` place the
companions `e, J - I, allOnesRow, allOnesRow` in the windows of `Φ` with four independent vectors
in every window. -/
theorem false_of_complementWindows (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hΦ : Φ.det ≠ 0)
    (a r p q : Equiv.Perm (Fin 6))
    (ha : ∀ c, Φ c (a c) = 0 ∧ Φ (c + 1) (a c) = 0)
    (hr : ∀ c, (Φ *ᵥ complementBasis (r c)) c = 0 ∧ (Φ *ᵥ complementBasis (r c)) (c + 1) = 0)
    (hp : ∀ c, (Φ *ᵥ allOnesRow (p c)) c = 0 ∧ (Φ *ᵥ allOnesRow (p c)) (c + 1) = 0)
    (hq : ∀ c, (Φ *ᵥ allOnesRow (q c)) c = 0 ∧ (Φ *ᵥ allOnesRow (q c)) (c + 1) = 0)
    (hli : ∀ c, LinearIndependent (ZMod 2)
      ![(Pi.single (a c) 1 : Fin 6 → ZMod 2), complementBasis (r c), allOnesRow (p c),
        allOnesRow (q c)]) : False := by
  have hcoord : ∀ c (k : Fin 6), k ≠ 0 →
      (Φ *ᵥ allOnesRow k) c = 0 ∧ (Φ *ᵥ allOnesRow k) (c + 1) = 0 → k ∈ windowZeros Φ c := by
    intro c k hk h
    rw [allOnesRow_of_ne hk, mulVec_coord_apply, mulVec_coord_apply] at h
    exact (mem_windowZeros Φ c k).2 h
  have hJ : ∀ c (k : Fin 6), k = 0 →
      (Φ *ᵥ allOnesRow k) c = 0 ∧ (Φ *ᵥ allOnesRow k) (c + 1) = 0 → r c ∈ windowZeros Φ c := by
    intro c k hk h
    rw [hk, mulVec_allOnesRow_zero_apply, mulVec_allOnesRow_zero_apply] at h
    have h1 := (hr c).1
    have h2 := (hr c).2
    rw [mulVec_complementBasis_apply, h.1, zero_sub, neg_eq_zero] at h1
    rw [mulVec_complementBasis_apply, h.2, zero_sub, neg_eq_zero] at h2
    exact (mem_windowZeros Φ c (r c)).2 ⟨h1, h2⟩
  have d02 : ∀ c, p c ≠ 0 → a c ≠ p c := by
    intro c hp0 e
    apply (hli c).injective.ne (show (0 : Fin 4) ≠ 2 by decide)
    change (Pi.single (a c) 1 : Fin 6 → ZMod 2) = allOnesRow (p c)
    rw [allOnesRow_of_ne hp0, e]
  have d03 : ∀ c, q c ≠ 0 → a c ≠ q c := by
    intro c hq0 e
    apply (hli c).injective.ne (show (0 : Fin 4) ≠ 3 by decide)
    change (Pi.single (a c) 1 : Fin 6 → ZMod 2) = allOnesRow (q c)
    rw [allOnesRow_of_ne hq0, e]
  have d23 : ∀ c, p c ≠ q c := by
    intro c e
    apply (hli c).injective.ne (show (2 : Fin 4) ≠ 3 by decide)
    change allOnesRow (p c) = allOnesRow (q c)
    rw [e]
  have dra2 : ∀ c, p c = 0 → r c ≠ a c := by
    intro c hp0 e
    apply (three_sums_ne_zero _ (hli c)).1
    funext d
    change (Pi.single (a c) 1 : Fin 6 → ZMod 2) d + complementBasis (r c) d + allOnesRow (p c) d = 0
    rw [hp0, allOnesRow_zero_apply, e]
    exact single_add_complementBasis_add_one (a c) d
  have dra3 : ∀ c, q c = 0 → r c ≠ a c := by
    intro c hq0 e
    apply (three_sums_ne_zero _ (hli c)).2.1
    funext d
    change (Pi.single (a c) 1 : Fin 6 → ZMod 2) d + complementBasis (r c) d + allOnesRow (q c) d = 0
    rw [hq0, allOnesRow_zero_apply, e]
    exact single_add_complementBasis_add_one (a c) d
  have drq : ∀ c, p c = 0 → q c ≠ 0 → r c ≠ q c := by
    intro c hp0 hq0 e
    apply (three_sums_ne_zero _ (hli c)).2.2
    funext d
    change complementBasis (r c) d + allOnesRow (p c) d + allOnesRow (q c) d = 0
    rw [hp0, allOnesRow_zero_apply, allOnesRow_of_ne hq0, e]
    linear_combination single_add_complementBasis_add_one (q c) d
  have drp : ∀ c, q c = 0 → p c ≠ 0 → r c ≠ p c := by
    intro c hq0 hp0 e
    apply (three_sums_ne_zero _ (hli c)).2.2
    funext d
    change complementBasis (r c) d + allOnesRow (p c) d + allOnesRow (q c) d = 0
    rw [hq0, allOnesRow_zero_apply, allOnesRow_of_ne hp0, e]
    linear_combination single_add_complementBasis_add_one (p c) d
  have hD : ∀ c, 2 < (windowZeros Φ c).card := by
    intro c
    rw [two_lt_card_iff]
    have mA : a c ∈ windowZeros Φ c := (mem_windowZeros Φ c (a c)).2 (ha c)
    by_cases hp0 : p c = 0
    · have hq0 : q c ≠ 0 := fun h => d23 c (hp0.trans h.symm)
      exact ⟨a c, q c, r c, mA, hcoord c (q c) hq0 (hq c), hJ c (p c) hp0 (hp c), d03 c hq0,
        (dra2 c hp0).symm, (drq c hp0 hq0).symm⟩
    · by_cases hq0 : q c = 0
      · exact ⟨a c, p c, r c, mA, hcoord c (p c) hp0 (hp c), hJ c (q c) hq0 (hq c),
          d02 c hp0, (dra3 c hq0).symm, (drp c hq0 hp0).symm⟩
      · exact ⟨a c, p c, q c, mA, hcoord c (p c) hp0 (hp c), hcoord c (q c) hq0 (hq c),
          d02 c hp0, d03 c hq0, d23 c⟩
  have hz : ∀ t, ∃ x, Φ x t = 0 := fun t => ⟨a.symm t, by simpa using (ha (a.symm t)).1⟩
  have hsum := sum_card_row_add_sum_card_window_le Φ hz (exists_ne_zero_column Φ hΦ)
  have hW : 18 ≤ ∑ w, (windowZeros Φ w).card := by
    calc 18 = ∑ _w : Fin 6, 3 := by simp
      _ ≤ _ := sum_le_sum fun w _ => hD w
  obtain ⟨c0, hc0⟩ := exists_sum_ne_zero_of_det_ne_zero Φ hΦ
  have h2 := one_lt_card_support_of_complementWindows Φ hΦ r hr
  have hS : 12 < ∑ x, (rowSupport Φ x).card := by
    calc 12 = ∑ _x : Fin 6, 2 := by simp
      _ < _ := sum_lt_sum (fun x _ => h2 x)
        ⟨c0, mem_univ _, three_le_card_support_of_sum_ne_zero (Φ c0) (h2 c0) hc0⟩
  omega

/-- Two distinct windows of the cyclic order of `Fin 6` cover at least three rows. -/
theorem two_lt_card_window_pair {c1 c2 : Fin 6} (h : c1 ≠ c2) :
    2 < ({c1, c1 + 1, c2, c2 + 1} : Finset (Fin 6)).card := by
  have h01 : ∀ x : Fin 6, x ≠ x + 1 := fun x e =>
    absurd (add_left_cancel ((add_zero x).trans e)) (by decide)
  have h02 : ∀ x : Fin 6, x ≠ x + 1 + 1 := fun x e =>
    absurd (add_left_cancel (((add_zero x).trans e).trans (add_assoc x 1 1))) (by decide)
  rw [two_lt_card_iff]
  by_cases h12 : c1 + 1 = c2
  · refine ⟨c1, c1 + 1, c2 + 1, by simp, by simp, by simp, h01 c1, ?_, ?_⟩
    · rw [← h12]
      exact h02 c1
    · rw [← h12]
      exact h01 (c1 + 1)
  · exact ⟨c1, c1 + 1, c2, by simp, by simp, by simp, h01 c1, h, h12⟩

/-- **The window count at row `2`**: the rows `(e, e, allOnesRow, allOnesRow)` have no two-window
chain. -/
theorem not_twoWindow_allOnesRow_allOnesRow : ¬ TwoWindow allOnesRow allOnesRow := by
  rintro ⟨Φ, a, b, p, q, hΦ, hab, hcoord, hp, hq, hli⟩
  have ha : ∀ c, Φ c (a c) = 0 ∧ Φ (c + 1) (a c) = 0 := fun c =>
    (doubleZero_single_iff Φ (a c) c).1 (hcoord c).1
  have hb : ∀ c, Φ c (b c) = 0 ∧ Φ (c + 1) (b c) = 0 := fun c =>
    (doubleZero_single_iff Φ (b c) c).1 (hcoord c).2
  have hp' : ∀ c, (Φ *ᵥ allOnesRow (p c)) c = 0 ∧ (Φ *ᵥ allOnesRow (p c)) (c + 1) = 0 := hp
  have hq' : ∀ c, (Φ *ᵥ allOnesRow (q c)) c = 0 ∧ (Φ *ᵥ allOnesRow (q c)) (c + 1) = 0 := hq
  have hcoord' : ∀ c (k : Fin 6), k ≠ 0 →
      (Φ *ᵥ allOnesRow k) c = 0 ∧ (Φ *ᵥ allOnesRow k) (c + 1) = 0 → k ∈ windowZeros Φ c := by
    intro c k hk h
    rw [allOnesRow_of_ne hk, mulVec_coord_apply, mulVec_coord_apply] at h
    exact (mem_windowZeros Φ c k).2 h
  have hJ : ∀ c (k : Fin 6), k = 0 →
      (Φ *ᵥ allOnesRow k) c = 0 ∧ (Φ *ᵥ allOnesRow k) (c + 1) = 0 →
      ∑ d, Φ c d = 0 ∧ ∑ d, Φ (c + 1) d = 0 := by
    intro c k hk h
    rwa [hk, mulVec_allOnesRow_zero_apply, mulVec_allOnesRow_zero_apply] at h
  have d02 : ∀ c, p c ≠ 0 → a c ≠ p c := by
    intro c hp0 e
    apply (hli c).injective.ne (show (0 : Fin 4) ≠ 2 by decide)
    change (Pi.single (a c) 1 : Fin 6 → ZMod 2) = allOnesRow (p c)
    rw [allOnesRow_of_ne hp0, e]
  have d03 : ∀ c, q c ≠ 0 → a c ≠ q c := by
    intro c hq0 e
    apply (hli c).injective.ne (show (0 : Fin 4) ≠ 3 by decide)
    change (Pi.single (a c) 1 : Fin 6 → ZMod 2) = allOnesRow (q c)
    rw [allOnesRow_of_ne hq0, e]
  have d12 : ∀ c, p c ≠ 0 → b c ≠ p c := by
    intro c hp0 e
    apply (hli c).injective.ne (show (1 : Fin 4) ≠ 2 by decide)
    change (Pi.single (b c) 1 : Fin 6 → ZMod 2) = allOnesRow (p c)
    rw [allOnesRow_of_ne hp0, e]
  have d13 : ∀ c, q c ≠ 0 → b c ≠ q c := by
    intro c hq0 e
    apply (hli c).injective.ne (show (1 : Fin 4) ≠ 3 by decide)
    change (Pi.single (b c) 1 : Fin 6 → ZMod 2) = allOnesRow (q c)
    rw [allOnesRow_of_ne hq0, e]
  have d23 : ∀ c, p c ≠ q c := by
    intro c e
    apply (hli c).injective.ne (show (2 : Fin 4) ≠ 3 by decide)
    change allOnesRow (p c) = allOnesRow (q c)
    rw [e]
  have hD : ∀ c, 4 ≤ (windowZeros Φ c).card + (if p c = 0 then 1 else 0) +
      (if q c = 0 then 1 else 0) := by
    intro c
    have mA : a c ∈ windowZeros Φ c := (mem_windowZeros Φ c (a c)).2 (ha c)
    have mB : b c ∈ windowZeros Φ c := (mem_windowZeros Φ c (b c)).2 (hb c)
    by_cases hp0 : p c = 0
    · have hq0 : q c ≠ 0 := fun h => d23 c (hp0.trans h.symm)
      have h3 : 2 < (windowZeros Φ c).card := two_lt_card_iff.2
        ⟨a c, b c, q c, mA, mB, hcoord' c (q c) hq0 (hq' c), hab c, d03 c hq0, d13 c hq0⟩
      rw [if_pos hp0, if_neg hq0]
      omega
    · by_cases hq0 : q c = 0
      · have h3 : 2 < (windowZeros Φ c).card := two_lt_card_iff.2
          ⟨a c, b c, p c, mA, mB, hcoord' c (p c) hp0 (hp' c), hab c, d02 c hp0, d12 c hp0⟩
        rw [if_neg hp0, if_pos hq0]
        omega
      · have hsub : ({a c, b c, p c, q c} : Finset (Fin 6)) ⊆ windowZeros Φ c := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with h | h | h | h <;> rw [h]
          · exact mA
          · exact mB
          · exact hcoord' c (p c) hp0 (hp' c)
          · exact hcoord' c (q c) hq0 (hq' c)
        have h4 : ({a c, b c, p c, q c} : Finset (Fin 6)).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (d23 c)]
          · simp [d12 c hp0, d13 c hq0]
          · simp [hab c, d02 c hp0, d03 c hq0]
        have := card_le_card hsub
        rw [if_neg hp0, if_neg hq0]
        omega
  have hz : ∀ t, ∃ x, Φ x t = 0 := fun t => ⟨a.symm t, by simpa using (ha (a.symm t)).1⟩
  have hsum := sum_card_row_add_sum_card_window_le Φ hz (exists_ne_zero_column Φ hΦ)
  have hone : ∀ e : Equiv.Perm (Fin 6), ∑ c, (if e c = 0 then 1 else 0 : ℕ) = 1 := by
    intro e
    calc ∑ c, (if e c = 0 then 1 else 0 : ℕ) = ∑ t, (if t = 0 then 1 else 0 : ℕ) :=
          Equiv.sum_comp e fun t => if t = 0 then 1 else 0
      _ = 1 := by simp
  have hW : 22 ≤ ∑ w, (windowZeros Φ w).card := by
    have h24 : ∑ _w : Fin 6, 4 ≤ ∑ w, ((windowZeros Φ w).card + (if p w = 0 then 1 else 0) +
        (if q w = 0 then 1 else 0)) := sum_le_sum fun w _ => hD w
    rw [sum_add_distrib, sum_add_distrib, hone p, hone q] at h24
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h24
    omega
  set c1 := p.symm 0 with hc1
  set c2 := q.symm 0 with hc2
  have hpc1 : p c1 = 0 := by rw [hc1, Equiv.apply_symm_apply]
  have hqc2 : q c2 = 0 := by rw [hc2, Equiv.apply_symm_apply]
  have h12 : c1 ≠ c2 := by
    intro e
    apply d23 c1
    rw [hpc1, e, hqc2]
  have hJ1 := hJ c1 (p c1) hpc1 (hp' c1)
  have hJ2 := hJ c2 (q c2) hqc2 (hq' c2)
  have hrow : ∀ x, 1 + (if x ∈ ({c1, c1 + 1, c2, c2 + 1} : Finset (Fin 6)) then 1 else 0) ≤
      (rowSupport Φ x).card := by
    intro x
    have hnz := exists_ne_zero_row Φ hΦ x
    by_cases hx : x ∈ ({c1, c1 + 1, c2, c2 + 1} : Finset (Fin 6))
    · rw [if_pos hx]
      have hs : ∑ d, Φ x d = 0 := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with h | h | h | h <;> rw [h]
        · exact hJ1.1
        · exact hJ1.2
        · exact hJ2.1
        · exact hJ2.2
      exact two_le_card_support_of_sum_eq_zero (Φ x) hnz hs
    · rw [if_neg hx]
      obtain ⟨d, hd⟩ := hnz
      exact card_pos.2 ⟨d, mem_filter.2 ⟨mem_univ d, hd⟩⟩
  have hR : ∑ x, (if x ∈ ({c1, c1 + 1, c2, c2 + 1} : Finset (Fin 6)) then 1 else 0 : ℕ) =
      ({c1, c1 + 1, c2, c2 + 1} : Finset (Fin 6)).card := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  have hS : 6 + ({c1, c1 + 1, c2, c2 + 1} : Finset (Fin 6)).card ≤ ∑ x, (rowSupport Φ x).card := by
    have h := sum_le_sum fun x (_ : x ∈ univ) => hrow x
    rw [sum_add_distrib, hR] at h
    simpa using h
  have h3 := two_lt_card_window_pair h12
  omega

/-- The companions of column `c` at row `0` of the frame, numbered by `Fin 4`. -/
theorem allOnesFrame_column_zero (σ : Fin 5 → Equiv.Perm (Fin 6)) (c : Fin 6) :
    (fun i : {i : Fin 5 // i ≠ 0} =>
        twoWindowFrame complementBasis allOnesRow allOnesRow i.1 (σ i.1 c)) ∘
        finSuccAboveEquiv (0 : Fin 5) =
      ![(Pi.single (σ 1 c) 1 : Fin 6 → ZMod 2), complementBasis (σ 2 c), allOnesRow (σ 3 c),
        allOnesRow (σ 4 c)] := by
  funext j
  fin_cases j <;> rfl

/-- **No chain at row `0`** of the frame `(e, e, J - I, allOnesRow, allOnesRow)`. -/
theorem not_codimTwoChain_allOnesFrame_zero :
    ¬ CodimTwoChain (twoWindowFrame complementBasis allOnesRow allOnesRow) 0 := by
  rintro ⟨Φ, σ0, hΦ, hker, hind⟩
  have hli : ∀ c, LinearIndependent (ZMod 2)
      ![(Pi.single (σ0 1 c) 1 : Fin 6 → ZMod 2), complementBasis (σ0 2 c), allOnesRow (σ0 3 c),
        allOnesRow (σ0 4 c)] := by
    intro c
    rw [← allOnesFrame_column_zero σ0 c]
    exact (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 5))).2 (hind c)
  have h1 : ∀ c, Φ c (σ0 1 c) = 0 ∧ Φ (c + 1) (σ0 1 c) = 0 := by
    intro c
    have h := hker c 1 (by decide)
    rw [twoWindowFrame_one, mulVec_coord_apply, mulVec_coord_apply] at h
    exact h
  have h2 : ∀ c, (Φ *ᵥ complementBasis (σ0 2 c)) c = 0 ∧
      (Φ *ᵥ complementBasis (σ0 2 c)) (c + 1) = 0 := by
    intro c
    have h := hker c 2 (by decide)
    rw [twoWindowFrame_two] at h
    exact h
  have h3 : ∀ c, (Φ *ᵥ allOnesRow (σ0 3 c)) c = 0 ∧ (Φ *ᵥ allOnesRow (σ0 3 c)) (c + 1) = 0 := by
    intro c
    have h := hker c 3 (by decide)
    rw [twoWindowFrame_three] at h
    exact h
  have h4 : ∀ c, (Φ *ᵥ allOnesRow (σ0 4 c)) c = 0 ∧ (Φ *ᵥ allOnesRow (σ0 4 c)) (c + 1) = 0 := by
    intro c
    have h := hker c 4 (by decide)
    rw [twoWindowFrame_four] at h
    exact h
  exact false_of_complementWindows Φ hΦ (σ0 1) (σ0 2) (σ0 3) (σ0 4) h1 h2 h3 h4 hli

/-- **No chain at row `1`**: the swap of the two coordinate rows fixes the frame. -/
theorem not_codimTwoChain_allOnesFrame_one :
    ¬ CodimTwoChain (twoWindowFrame complementBasis allOnesRow allOnesRow) 1 := by
  have e : (fun i => twoWindowFrame complementBasis allOnesRow allOnesRow (Equiv.swap 0 1 i)) =
      twoWindowFrame complementBasis allOnesRow allOnesRow := by
    funext i
    by_cases h0 : i = 0
    · rw [h0, Equiv.swap_apply_left, twoWindowFrame_one, twoWindowFrame_zero]
    · by_cases h1 : i = 1
      · rw [h1, Equiv.swap_apply_right, twoWindowFrame_one, twoWindowFrame_zero]
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have h := codimTwoChain_perm_rows_iff (twoWindowFrame complementBasis allOnesRow allOnesRow)
    (Equiv.swap 0 1) 0
  rw [e, Equiv.swap_apply_left] at h
  rw [← h]
  exact not_codimTwoChain_allOnesFrame_zero

/-- **No chain at row `2`**: the companions are `(e, e, allOnesRow, allOnesRow)`. -/
theorem not_codimTwoChain_allOnesFrame_two :
    ¬ CodimTwoChain (twoWindowFrame complementBasis allOnesRow allOnesRow) 2 := by
  have hrow : ∀ i : Fin 5, i ≠ 4 → ∀ k : Fin 6,
      (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) *ᵥ
          twoWindowFrame complementBasis allOnesRow allOnesRow (Equiv.swap 2 4 i)
            ((1 : Equiv.Perm (Fin 6)) k) =
        twoWindowFrame allOnesRow allOnesRow 0 i k := by
    intro i hi k
    rw [Matrix.one_mulVec, Equiv.Perm.one_apply]
    by_cases h2 : i = 2
    · rw [h2, Equiv.swap_apply_left, twoWindowFrame_four, twoWindowFrame_two]
    · rw [Equiv.swap_apply_of_ne_of_ne h2 hi]
      by_cases h3 : i = 3
      · rw [h3, twoWindowFrame_three, twoWindowFrame_three]
      · have hlt : (i : ℕ) < 2 := by
          have hne2 : (i : ℕ) ≠ 2 := fun h => h2 (Fin.ext h)
          have hne3 : (i : ℕ) ≠ 3 := fun h => h3 (Fin.ext h)
          have hne4 : (i : ℕ) ≠ 4 := fun h => hi (Fin.ext h)
          have := i.isLt
          omega
        simp [twoWindowFrame, hlt]
  have e := codimTwoChain_iff_twoWindow (twoWindowFrame complementBasis allOnesRow allOnesRow)
    (Equiv.swap 2 4) 1 (by rw [Matrix.det_one]; exact one_ne_zero) (fun _ => 1) allOnesRow
    allOnesRow hrow
  rw [Equiv.swap_apply_right] at e
  rw [e]
  exact not_twoWindow_allOnesRow_allOnesRow

/-- **The frame `(e, e, J - I, allOnesRow, allOnesRow)` lies in the remainder after the chain
law**: it is in the remainder of `R2' 5` and has no chain at any row. -/
theorem chainRemainderSix_allOnesFrame :
    ChainRemainderSix (twoWindowFrame complementBasis allOnesRow allOnesRow) := by
  obtain ⟨hR, h3, h4⟩ := allOnesFrame_remainder_no_chain
  refine ⟨hR, fun i0 => ?_⟩
  fin_cases i0
  · exact not_codimTwoChain_allOnesFrame_zero
  · exact not_codimTwoChain_allOnesFrame_one
  · exact not_codimTwoChain_allOnesFrame_two
  · exact h3
  · exact h4

/-- **Not every member of the remainder has a chain**: the chain route to `R2' 5`
fails at the frame `(e, e, J - I, allOnesRow, allOnesRow)`. -/
theorem not_forall_remainderSix_exists_codimTwoChain :
    ¬ ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, RemainderSix A → ∃ i0, CodimTwoChain A i0 := by
  intro h
  obtain ⟨i0, hi0⟩ := h _ chainRemainderSix_allOnesFrame.1
  exact chainRemainderSix_allOnesFrame.2 i0 hi0

end RotaBinary
