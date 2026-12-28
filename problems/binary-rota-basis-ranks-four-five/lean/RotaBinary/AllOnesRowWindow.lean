import RotaBinary.DoubleZeroGraph

/-!
# The coordinate basis with `e_0` replaced by `J` has no two-window chain

Let `allOnesRow` be the coordinate basis of `𝔽₂⁶` with `e_0` replaced by the all-ones vector
`J`. For every row `U` whose coordinates vanish on at most one vector of `U`, as for the
complement basis `J + e_t`, the rows `(e, e, U, allOnesRow)` admit no two-window chain
(`not_twoWindow_allOnesRow`). The window holding `J` forces its two forms to even weight; every
other window holds three distinct coordinate vectors. An odd form, which `det Φ ≠ 0` demands,
sits at a row `c` whose windows `c - 1` and `c` carry one coordinate set, its support `T` is the
complement of that set, and the coordinates of `T` meet the windows `3 + 3 + |T \ {0}| ≥ 8`
times (`sum_windowCount`), more than the forms of weight at least two at the rows
`c + 1, c + 2, c + 4, c + 5` leave room for (`windowCount_add_card_le`,
`sum_row_eq_zero_of_allOnesWindow`). So every form has even weight, `Φ J = 0` and `Φ` is
singular.

Hence the statement "every basis `u` that is neither the coordinate basis nor the complement basis
as a set gives `TwoWindow complementBasis u`" is false (`not_forall_twoWindow_complementBasis`);
every frame whose rows other than one are, after one change of coordinates, orders and a
renumbering of the rows, `(b, b, b^c, b with b_s replaced by the sum of b)` has no chain at that
row (`not_codimTwoChain_of_allOnes_rows`); and the frame `(e, e, J - I, allOnesRow, allOnesRow)`
lies in the remainder of `R2' 5` with no chain at the rows `3` and `4`
(`allOnesFrame_remainder_no_chain`).

## decide sites

`allOnesRowInv_spec` (one fixed matrix against the fixed row), `allOnesRow_zero_not_single` and
`allOnesRow_one_not_complement` (fixed vectors against the fixed bases), and the numeral facts
`(1 : Fin 6) ≠ 0`, `(1 : Fin 6) ≠ 4`, `(3 : Fin 4) ≠ 0`, `(3 : Fin 4) ≠ 1`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The coordinate basis of `𝔽₂⁶` with `e_0` replaced by the all-ones vector `J`. -/
def allOnesRow (k : Fin 6) : Fin 6 → ZMod 2 :=
  if k = 0 then fun _ => 1 else Pi.single k 1

theorem allOnesRow_zero : allOnesRow 0 = fun _ => 1 := by
  simp [allOnesRow]

theorem allOnesRow_of_ne {k : Fin 6} (hk : k ≠ 0) : allOnesRow k = Pi.single k 1 := by
  simp [allOnesRow, hk]

/-- The number of coordinates of a window in `X`: the coordinate companions `x`, `y` and, when
`z ≠ 0`, the coordinate companion `z`. -/
def windowCount (X : Finset (Fin 6)) (x y z : Fin 6) : ℕ :=
  (if x ∈ X then 1 else 0) + (if y ∈ X then 1 else 0) + (if z ≠ 0 ∧ z ∈ X then 1 else 0)

/-- **The kill bound**: a form `f` vanishing on the distinct coordinates of a window leaves at most
`|X|` for the coordinates of the window in `X` and its own support in `X` together. -/
theorem windowCount_add_card_le (X : Finset (Fin 6)) (f : Fin 6 → ZMod 2) {x y z : Fin 6}
    (hxy : x ≠ y) (hzx : z ≠ 0 → z ≠ x) (hzy : z ≠ 0 → z ≠ y) (hx : f x = 0) (hy : f y = 0)
    (hz : z ≠ 0 → f z = 0) :
    windowCount X x y z + (X.filter fun d => f d ≠ 0).card ≤ X.card := by
  have hsplit : (X.filter fun d => f d = 0).card + (X.filter fun d => f d ≠ 0).card = X.card :=
    card_filter_add_card_filter_not _
  have hle : windowCount X x y z ≤ (X.filter fun d => f d = 0).card := by
    by_cases hz0 : z = 0
    · have e : windowCount X x y z = (({x, y} : Finset (Fin 6)).filter fun d => d ∈ X).card := by
        rw [card_filter, sum_pair hxy]
        simp [windowCount, hz0]
      rw [e]
      refine card_le_card fun d hd => ?_
      rw [mem_filter] at hd ⊢
      refine ⟨hd.2, ?_⟩
      rcases mem_insert.1 hd.1 with h | h
      · rw [h]
        exact hx
      · rw [mem_singleton.1 h]
        exact hy
    · have e : windowCount X x y z =
          (({x, y, z} : Finset (Fin 6)).filter fun d => d ∈ X).card := by
        rw [card_filter, sum_insert (by simp [hxy, Ne.symm (hzx hz0)]),
          sum_pair (Ne.symm (hzy hz0))]
        simp [windowCount, hz0, add_assoc]
      rw [e]
      refine card_le_card fun d hd => ?_
      rw [mem_filter] at hd ⊢
      refine ⟨hd.2, ?_⟩
      rcases mem_insert.1 hd.1 with h | h
      · rw [h]
        exact hx
      rcases mem_insert.1 h with h | h
      · rw [h]
        exact hy
      · rw [mem_singleton.1 h]
        exact hz hz0
  omega

/-- The coordinates of a window lie in `X` or in its complement. -/
theorem windowCount_add_compl (X : Finset (Fin 6)) (x y z : Fin 6) :
    windowCount X x y z + windowCount Xᶜ x y z = 2 + if z ≠ 0 then 1 else 0 := by
  unfold windowCount
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> by_cases hz : z ∈ X <;>
    by_cases h0 : z = 0 <;> simp [hx, hy, hz, h0, mem_compl]

/-- A support splits along `X` and its complement. -/
theorem card_filter_le_compl (X : Finset (Fin 6)) (g : Fin 6 → ZMod 2) :
    (univ.filter fun d => g d ≠ 0).card ≤
      (X.filter fun d => g d ≠ 0).card + (Xᶜ.filter fun d => g d ≠ 0).card := by
  calc (univ.filter fun d => g d ≠ 0).card
      = ((X.filter fun d => g d ≠ 0) ∪ (Xᶜ.filter fun d => g d ≠ 0)).card := by
        rw [← filter_union, union_compl]
    _ ≤ _ := card_union_le _ _

/-- **The incidence count**: over the six windows the coordinates of `T` occur `|T|` times as
the first companion, `|T|` times as the second and `|T \ {0}|` times as the third. -/
theorem sum_windowCount (T : Finset (Fin 6)) (a b q : Equiv.Perm (Fin 6)) :
    ∑ w, windowCount T (a w) (b w) (q w) =
      T.card + T.card + (T.filter fun t => t ≠ 0).card := by
  have hmem : ∀ e : Equiv.Perm (Fin 6), ∑ w, (if e w ∈ T then 1 else 0 : ℕ) = T.card := by
    intro e
    calc ∑ w, (if e w ∈ T then 1 else 0 : ℕ) = ∑ t, (if t ∈ T then 1 else 0 : ℕ) :=
          Equiv.sum_comp e fun t => if t ∈ T then 1 else 0
      _ = (univ.filter fun t => t ∈ T).card := (card_filter _ _).symm
      _ = T.card := by
          congr 1
          ext t
          simp
  have hq : ∑ w, (if q w ≠ 0 ∧ q w ∈ T then 1 else 0 : ℕ) =
      (T.filter fun t => t ≠ 0).card := by
    calc ∑ w, (if q w ≠ 0 ∧ q w ∈ T then 1 else 0 : ℕ) =
          ∑ t, (if t ≠ 0 ∧ t ∈ T then 1 else 0 : ℕ) :=
          Equiv.sum_comp q fun t => if t ≠ 0 ∧ t ∈ T then 1 else 0
      _ = (univ.filter fun t => t ≠ 0 ∧ t ∈ T).card := (card_filter _ _).symm
      _ = (T.filter fun t => t ≠ 0).card := by
          congr 1
          ext t
          simp [and_comm]
  unfold windowCount
  rw [sum_add_distrib, sum_add_distrib, hmem a, hmem b, hq]

/-- A sum over the six windows read from the window `c`. -/
theorem sum_fin_six_shift (g : Fin 6 → ℕ) (c : Fin 6) :
    ∑ w, g w = g c + g (c + 1) + g (c + 2) + g (c + 3) + g (c + 4) + g (c + 5) := by
  rw [← Equiv.sum_comp (Equiv.addLeft c) g, Fin.sum_univ_six]
  simp only [Equiv.coe_addLeft, add_zero]

/-- **The window count for the row with `J`**: let a matrix `Φ` with forms of weight at least two
kill, at the rows `w` and `w + 1`, the coordinate companions `a w ≠ b w` of every window and the
third coordinate companion `q w` when `q w ≠ 0`, distinct from them, and let the rows `w` and
`w + 1` of the window with `q w = 0` have even weight. Then every row has even weight. -/
theorem sum_row_eq_zero_of_allOnesWindow (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (a b q : Equiv.Perm (Fin 6)) (hsupp : ∀ r, 1 < (univ.filter fun d => Φ r d ≠ 0).card)
    (hab : ∀ w, a w ≠ b w) (hqa : ∀ w, q w ≠ 0 → q w ≠ a w)
    (hqb : ∀ w, q w ≠ 0 → q w ≠ b w) (hka : ∀ w, Φ w (a w) = 0 ∧ Φ (w + 1) (a w) = 0)
    (hkb : ∀ w, Φ w (b w) = 0 ∧ Φ (w + 1) (b w) = 0)
    (hkq : ∀ w, q w ≠ 0 → Φ w (q w) = 0 ∧ Φ (w + 1) (q w) = 0)
    (hJ : ∀ w, q w = 0 → ∑ d, Φ w d = 0 ∧ ∑ d, Φ (w + 1) d = 0) (c : Fin 6) :
    ∑ d, Φ c d = 0 := by
  by_contra hne
  have h11 : c + 1 + 1 = c + 2 := by rw [add_assoc, show (1 : Fin 6) + 1 = 2 from rfl]
  have h31 : c + 3 + 1 = c + 4 := by rw [add_assoc, show (3 : Fin 6) + 1 = 4 from rfl]
  have h41 : c + 4 + 1 = c + 5 := by rw [add_assoc, show (4 : Fin 6) + 1 = 5 from rfl]
  have h51 : c + 5 + 1 = c := by rw [add_assoc, show (5 : Fin 6) + 1 = 0 from rfl, add_zero]
  have hq0 : q c ≠ 0 := fun h => hne (hJ c h).1
  have hq5 : q (c + 5) ≠ 0 := by
    intro h
    have h' := (hJ (c + 5) h).2
    rw [h51] at h'
    exact hne h'
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin 6), T = univ.filter fun d => Φ c d ≠ 0 := ⟨_, rfl⟩
  have hmemT : ∀ d, d ∈ T ↔ Φ c d ≠ 0 := by
    intro d
    rw [hT, mem_filter]
    simp only [mem_univ, true_and]
  have hsumT : ∑ d, Φ c d = (T.card : ZMod 2) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, hT, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : Φ c d = 0
    · rw [if_neg (not_not.2 h), h]
    · rw [if_pos h, zmod_two_eq_one_of_ne_zero _ h]
  have hT2 : 1 < T.card := by
    rw [hT]
    exact hsupp c
  have K : ∀ (X : Finset (Fin 6)) (r w : Fin 6), r = w ∨ r = w + 1 →
      windowCount X (a w) (b w) (q w) + (X.filter fun d => Φ r d ≠ 0).card ≤ X.card := by
    intro X r w hr
    refine windowCount_add_card_le X (Φ r) (hab w) (hqa w) (hqb w) ?_ ?_ fun hw => ?_
    · rcases hr with h | h
      · rw [h]
        exact (hka w).1
      · rw [h]
        exact (hka w).2
    · rcases hr with h | h
      · rw [h]
        exact (hkb w).1
      · rw [h]
        exact (hkb w).2
    · rcases hr with h | h
      · rw [h]
        exact (hkq w hw).1
      · rw [h]
        exact (hkq w hw).2
  have hTT : (T.filter fun d => Φ c d ≠ 0) = T := filter_true_of_mem fun d hd => (hmemT d).1 hd
  have k0 := K univ c c (Or.inl rfl)
  rw [← hT, card_univ, Fintype.card_fin] at k0
  have hw0 : windowCount univ (a c) (b c) (q c) = 3 := by
    simp [windowCount, hq0]
  have hT3 : T.card = 3 := by
    rcases (by omega : T.card = 2 ∨ T.card = 3) with h | h
    · exfalso
      apply hne
      rw [hsumT, h]
      exact ZMod.natCast_self 2
    · exact h
  have hTc : Tᶜ.card = 6 - T.card := by
    rw [card_compl, Fintype.card_fin]
  have hCi0 : windowCount T (a c) (b c) (q c) = 0 := by
    have h := K T c c (Or.inl rfl)
    rw [hTT] at h
    omega
  have hCi5 : windowCount T (a (c + 5)) (b (c + 5)) (q (c + 5)) = 0 := by
    have h := K T c (c + 5) (Or.inr h51.symm)
    rw [hTT] at h
    omega
  have hsp : ∀ r,
      1 < (T.filter fun d => Φ r d ≠ 0).card + (Tᶜ.filter fun d => Φ r d ≠ 0).card :=
    fun r => lt_of_lt_of_le (hsupp r) (card_filter_le_compl T (Φ r))
  have kc1 := K Tᶜ (c + 1) c (Or.inr rfl)
  have kc5 := K Tᶜ (c + 5) (c + 5) (Or.inl rfl)
  have k11 := K T (c + 1) (c + 1) (Or.inl rfl)
  have k54 := K T (c + 5) (c + 4) (Or.inr h41.symm)
  have k22 := K T (c + 2) (c + 2) (Or.inl rfl)
  have k21 := K Tᶜ (c + 2) (c + 1) (Or.inr h11.symm)
  have k43 := K T (c + 4) (c + 3) (Or.inr h31.symm)
  have k44 := K Tᶜ (c + 4) (c + 4) (Or.inl rfl)
  have hs1 := hsp (c + 1)
  have hs2 := hsp (c + 2)
  have hs4 := hsp (c + 4)
  have hs5 := hsp (c + 5)
  have hE : windowCount T (a c) (b c) (q c) + windowCount T (a (c + 1)) (b (c + 1)) (q (c + 1)) +
      windowCount T (a (c + 2)) (b (c + 2)) (q (c + 2)) +
      windowCount T (a (c + 3)) (b (c + 3)) (q (c + 3)) +
      windowCount T (a (c + 4)) (b (c + 4)) (q (c + 4)) +
      windowCount T (a (c + 5)) (b (c + 5)) (q (c + 5)) =
      T.card + T.card + (T.filter fun t => t ≠ 0).card :=
    (sum_fin_six_shift (fun w => windowCount T (a w) (b w) (q w)) c).symm.trans
      (sum_windowCount T a b q)
  have hT0 : 2 ≤ (T.filter fun t => t ≠ 0).card := by
    rw [filter_ne' T 0]
    have h := pred_card_le_card_erase (s := T) (a := 0)
    omega
  have hq14 : q (c + 1) ≠ 0 ∨ q (c + 4) ≠ 0 := by
    by_cases h1 : q (c + 1) = 0
    · refine Or.inr fun h4 => ?_
      have e : c + 1 = c + 4 := q.injective (h1.trans h4.symm)
      exact absurd (add_left_cancel e) (by decide)
    · exact Or.inl h1
  have hId0 := windowCount_add_compl T (a c) (b c) (q c)
  have hId5 := windowCount_add_compl T (a (c + 5)) (b (c + 5)) (q (c + 5))
  have hId1 := windowCount_add_compl T (a (c + 1)) (b (c + 1)) (q (c + 1))
  have hId4 := windowCount_add_compl T (a (c + 4)) (b (c + 4)) (q (c + 4))
  rw [if_pos hq0] at hId0
  rw [if_pos hq5] at hId5
  rcases hq14 with h | h
  · rw [if_pos h] at hId1
    omega
  · rw [if_pos h] at hId4
    omega

/-- **The rows `(e, e, U, allOnesRow)` have no two-window chain** when every coordinate vanishes
on at most one vector of `U`. -/
theorem not_twoWindow_allOnesRow (U : Fin 6 → Fin 6 → ZMod 2)
    (hH : ∀ d k k', U k d = 0 → U k' d = 0 → k = k') : ¬ TwoWindow U allOnesRow := by
  rintro ⟨Φ, a, b, p, q, hΦ, hab, hcoord, hp, hq, hli⟩
  have hcol : ∀ r t : Fin 6, (Φ *ᵥ Pi.single t 1) r = Φ r t := by
    intro r t
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hka : ∀ w, Φ w (a w) = 0 ∧ Φ (w + 1) (a w) = 0 := fun w =>
    (doubleZero_single_iff Φ (a w) w).1 (hcoord w).1
  have hkb : ∀ w, Φ w (b w) = 0 ∧ Φ (w + 1) (b w) = 0 := fun w =>
    (doubleZero_single_iff Φ (b w) w).1 (hcoord w).2
  have hkq : ∀ w, q w ≠ 0 → Φ w (q w) = 0 ∧ Φ (w + 1) (q w) = 0 := by
    intro w hw
    have h : (Φ *ᵥ allOnesRow (q w)) w = 0 ∧ (Φ *ᵥ allOnesRow (q w)) (w + 1) = 0 := hq w
    rw [allOnesRow_of_ne hw, hcol, hcol] at h
    exact h
  have hJ : ∀ w, q w = 0 → ∑ d, Φ w d = 0 ∧ ∑ d, Φ (w + 1) d = 0 := by
    intro w hw
    have h : (Φ *ᵥ allOnesRow (q w)) w = 0 ∧ (Φ *ᵥ allOnesRow (q w)) (w + 1) = 0 := hq w
    rw [hw, allOnesRow_zero] at h
    simpa [Matrix.mulVec, dotProduct] using h
  have hli' : ∀ w, q w ≠ 0 → LinearIndependent (ZMod 2)
      ![(Pi.single (a w) 1 : Fin 6 → ZMod 2), Pi.single (b w) 1, U (p w), Pi.single (q w) 1] := by
    intro w hw
    have h := hli w
    rwa [allOnesRow_of_ne hw] at h
  have hqa : ∀ w, q w ≠ 0 → q w ≠ a w := by
    intro w hw e
    have h30 : (3 : Fin 4) = 0 :=
      (hli' w hw).injective (congrArg (fun t => (Pi.single t 1 : Fin 6 → ZMod 2)) e)
    exact absurd h30 (by decide)
  have hqb : ∀ w, q w ≠ 0 → q w ≠ b w := by
    intro w hw e
    have h31 : (3 : Fin 4) = 1 :=
      (hli' w hw).injective (congrArg (fun t => (Pi.single t 1 : Fin 6 → ZMod 2)) e)
    exact absurd h31 (by decide)
  have hsupp : ∀ r, 1 < (univ.filter fun d => Φ r d ≠ 0).card := by
    intro r
    obtain ⟨d, hd⟩ : ∃ d, Φ r d ≠ 0 := by
      by_contra h
      exact hΦ (Matrix.det_eq_zero_of_row_eq_zero r fun j => not_not.1 fun hj => h ⟨j, hj⟩)
    by_contra hno
    have hsing : ∀ d', Φ r d' ≠ 0 → d' = d := by
      intro d' hd'
      by_contra hne'
      exact hno (one_lt_card.2 ⟨d', by simp [hd'], d, by simp [hd], hne'⟩)
    have hform : ∀ v : Fin 6 → ZMod 2, (Φ *ᵥ v) r = v d := by
      intro v
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single d (fun d' _ hd' => by
          rw [not_not.1 fun h' => hd' (hsing d' h'), zero_mul])
        (fun h => absurd (mem_univ d) h), zmod_two_eq_one_of_ne_zero _ hd, one_mul]
    have hpa : (Φ *ᵥ U (p r)) r = 0 ∧ (Φ *ᵥ U (p r)) (r + 1) = 0 := hp r
    have hpb : (Φ *ᵥ U (p (r - 1))) (r - 1) = 0 ∧
        (Φ *ᵥ U (p (r - 1))) (r - 1 + 1) = 0 := hp (r - 1)
    have ha := hpa.1
    have hb := hpb.2
    rw [sub_add_cancel] at hb
    rw [hform] at ha hb
    have hrr : r = r - 1 := p.injective (hH d _ _ ha hb)
    exact absurd (sub_eq_self.1 hrr.symm) (by decide)
  have hrows := sum_row_eq_zero_of_allOnesWindow Φ a b q hsupp hab hqa hqb hka hkb hkq hJ
  apply hΦ
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ => 1, fun h => by simpa using congrFun h 0, ?_⟩
  funext r
  simpa [Matrix.mulVec, dotProduct] using hrows r

/-- **The complement basis and the row with `J`**: no two-window chain. -/
theorem not_twoWindow_complementBasis_allOnesRow : ¬ TwoWindow complementBasis allOnesRow :=
  not_twoWindow_allOnesRow complementBasis fun _ _ _ hk hk' =>
    (eq_of_complementBasis_eq_zero hk).symm.trans (eq_of_complementBasis_eq_zero hk')

/-- The matrix `x ↦ x + x_0 (J - e_0)`, which inverts the row with `J`. -/
def allOnesRowInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1]]

/-- The inverse reads the identity off the row with `J` (decide site). -/
theorem allOnesRowInv_spec : ∀ k i : Fin 6,
    (allOnesRowInv *ᵥ allOnesRow k) i = if k = i then 1 else 0 := by
  decide

theorem linearIndependent_allOnesRow : LinearIndependent (ZMod 2) allOnesRow := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 6) (Fin 6) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin allOnesRowInv) ?_
  convert hstd using 1
  funext k i
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact allOnesRowInv_spec k i

/-- `J` is no coordinate vector (decide site). -/
theorem allOnesRow_zero_not_single : ∀ k' : Fin 6, allOnesRow 0 ≠ Pi.single k' 1 := by
  decide

/-- `e_1` is no vector of the complement basis (decide site). -/
theorem allOnesRow_one_not_complement : ∀ k' : Fin 6, allOnesRow 1 ≠ complementBasis k' := by
  decide

/-- **The class statement fails**: not every basis that is neither the coordinate basis nor the
complement basis as a set gives a two-window chain with the complement basis. -/
theorem not_forall_twoWindow_complementBasis :
    ¬ ∀ u : Fin 6 → Fin 6 → ZMod 2, LinearIndependent (ZMod 2) u →
      (∃ k, ∀ k', u k ≠ Pi.single k' 1) → (∃ k, ∀ k', u k ≠ complementBasis k') →
      TwoWindow complementBasis u :=
  fun h => not_twoWindow_complementBasis_allOnesRow
    (h allOnesRow linearIndependent_allOnesRow ⟨0, allOnesRow_zero_not_single⟩
      ⟨1, allOnesRow_one_not_complement⟩)

/-- **The class `(b, b, b^c, b with b_s replaced by the sum of b)`**: if after one change of
coordinates, orders and a renumbering of the rows the rows other than `τ 4` are the coordinate
basis twice, the complement basis and the row with `J`, then the frame has no chain at `τ 4`. -/
theorem not_codimTwoChain_of_allOnes_rows (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (τ : Equiv.Perm (Fin 5)) (P : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hP : P.det ≠ 0)
    (π : Fin 5 → Equiv.Perm (Fin 6))
    (h : ∀ i, i ≠ 4 → ∀ k,
      P *ᵥ A (τ i) (π i k) = twoWindowFrame complementBasis allOnesRow 0 i k) :
    ¬ CodimTwoChain A (τ 4) := fun hA =>
  not_twoWindow_complementBasis_allOnesRow ((codimTwoChain_iff_twoWindow A τ P hP π _ _ h).1 hA)

/-- **The frame `(e, e, J - I, allOnesRow, allOnesRow)`** lies in the remainder of `R2' 5`
and has no chain at the rows `3` and `4`. -/
theorem allOnesFrame_remainder_no_chain :
    RemainderSix (twoWindowFrame complementBasis allOnesRow allOnesRow) ∧
      ¬ CodimTwoChain (twoWindowFrame complementBasis allOnesRow allOnesRow) 3 ∧
      ¬ CodimTwoChain (twoWindowFrame complementBasis allOnesRow allOnesRow) 4 := by
  have hrow : ∀ i : Fin 5, i ≠ 4 → ∀ k : Fin 6,
      (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) *ᵥ
          twoWindowFrame complementBasis allOnesRow allOnesRow (Equiv.swap 3 4 i)
            ((1 : Equiv.Perm (Fin 6)) k) =
        twoWindowFrame complementBasis allOnesRow 0 i k := by
    intro i hi k
    rw [Matrix.one_mulVec, Equiv.Perm.one_apply]
    by_cases hi3 : i = 3
    · rw [hi3, Equiv.swap_apply_left, twoWindowFrame_four, twoWindowFrame_three]
    · rw [Equiv.swap_apply_of_ne_of_ne hi3 hi,
        twoWindowFrame_of_ne complementBasis allOnesRow allOnesRow 0 hi]
  have e := codimTwoChain_iff_twoWindow (twoWindowFrame complementBasis allOnesRow allOnesRow)
    (Equiv.swap 3 4) 1 (by rw [Matrix.det_one]; exact one_ne_zero) (fun _ => 1) complementBasis
    allOnesRow hrow
  rw [Equiv.swap_apply_right] at e
  refine ⟨remainderSix_twoWindowFrame _ _ linearIndependent_allOnesRow
    linearIndependent_allOnesRow ⟨0, allOnesRow_zero_not_single⟩
    ⟨1, allOnesRow_one_not_complement⟩ ⟨0, allOnesRow_zero_not_single⟩,
    fun h => not_twoWindow_complementBasis_allOnesRow (e.1 h), fun h =>
    not_twoWindow_complementBasis_allOnesRow ((codimTwoChain_twoWindowFrame_iff _ _ _).1 h)⟩

end RotaBinary
