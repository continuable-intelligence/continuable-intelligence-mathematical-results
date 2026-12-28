import DepolarizingThreshold.ErasureSeparableStep

/-! One more use of the generator `1` of the separable step at `p = 10/41`.

Five generators carry the slots `S1` and `-S3`: the half-erasure tables `(e₁, 2 e₃)` and the slots
`(stepSlotOne i, stepSlotThree i)` of the four generators of `separableStep` (`closureOne`,
`closureThree`). At `η = 83/123` the generator `1` has no identities of these two slots for one
more use of `D_p` over the five generators, with qubit tables in `SideP ∩ SideQ` and atoms of
`SideP` times `FlagP` (`false_of_oneUse_stepSlot_one`): a linear functional of the two slots,
integer rows `oneUseRowOne`, `oneUseRowThree`, is nonnegative on every atom (the forms
`tableForm` of its rows are sums of `s₀ x xᵀ + s₁ x yᵀ + s₂ y xᵀ + s₃ y yᵀ` and `s₄ z zᵀ` on the
label pairs, `tableForm_nonneg_of_certificate`), nonnegative on every qubit table of
`SideP ∩ SideQ` times each generator (`sum_nonneg_of_sideCertificate`), and negative on the left
sides. So no `ValuedRecursionCertificate` at `p = 10/41` whose generators have their slots `S1`,
`-S3` among the five has a generator with the slots of the generator `1`
(`ValuedRecursionCertificate.not_slots_stepSlot_one`); every certificate with a generator carrying
the slots of the generator `1` has a generator on whose slots the functional is negative at a
qubit table of `SideP ∩ SideQ` (`ValuedRecursionCertificate.exists_neg_of_slots_stepSlot_one`).

Tactic marks: `decide +kernel`: 2 sites (`flagFlipFun_involutive`, one fixed table of thirty-three
pairs; `oneUse_certificate`, one fixed object: the sign of the value, the coefficient tables of
the two atom certificates and the five qubit certificates); `fin_cases`: 2 sites (`stepDual_eq`,
the twenty entries of `stepDual`; `SideP.flip`, the five qubit coordinates); `omega`: none.
-/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

namespace HalfErasure

noncomputable section

/-! ### The label forms of an erasure table -/

/-- The form of an erasure table at two label vectors. -/
def flagForm (f : Fin 33 → ℝ) (x y : Fin 13 → ℝ) : ℝ :=
  ∑ h, f h * x (flagPairOne h) * y (flagPairTwo h)

theorem flagForm_eq_dotProduct (f : Fin 33 → ℝ) (x y : Fin 13 → ℝ) :
    flagForm f x y = x ⬝ᵥ (flagMatrix f *ᵥ y) := by
  have e : x ⬝ᵥ (flagMatrix f *ᵥ y) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 13 × Fin 13 => eType p.1 = eType p.2),
        f (flagPairIdx p.1 p.2) * x p.1 * y p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, flagMatrix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    split_ifs <;> ring
  rw [e, flagForm]
  refine Finset.sum_nbij' (fun h => (flagPairOne h, flagPairTwo h))
    (fun p => flagPairIdx p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro h _
    simpa using flagPair_type h
  · intro p _
    exact Finset.mem_univ _
  · intro h _
    exact flagPair_idx h
  · intro p hp
    obtain ⟨h1, h2⟩ := flagPair_of_type p.1 p.2 (Finset.mem_filter.mp hp).2
    exact Prod.ext h1 h2
  · intro h _
    rw [flagPair_idx h]

theorem FlagP.flagForm_nonneg {f : Fin 33 → ℝ} (hf : FlagP f) (x : Fin 13 → ℝ) :
    0 ≤ flagForm f x x := by
  rw [flagForm_eq_dotProduct]
  have h := hf.dotProduct_mulVec_nonneg x
  rwa [star_trivial] at h

theorem flagForm_comb (f : Fin 33 → ℝ) (x y : Fin 13 → ℝ) (a b : ℝ) :
    flagForm f (a • x + b • y) (a • x + b • y) = a ^ 2 * flagForm f x x +
      a * b * (flagForm f x y + flagForm f y x) + b ^ 2 * flagForm f y y := by
  simp only [flagForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ => by ring

theorem SideP.one_eq_two {t : Fin 5 → ℝ} (h : SideP t) : t 1 = t 2 := by
  have e := h.isHermitian.apply 1 0
  simpa [siteMatrix] using e

/-- The exchange of the two labels of a pair. -/
def flagFlipFun (h : Fin 33) : Fin 33 :=
  flagPairIdx (flagPairTwo h) (flagPairOne h)

theorem flagFlipFun_involutive : Function.Involutive flagFlipFun := by
  unfold Function.Involutive flagFlipFun
  decide +kernel

/-- The exchange of the two labels of a pair, a permutation of the thirty-three pairs. -/
def flagFlip : Equiv.Perm (Fin 33) :=
  flagFlipFun_involutive.toPerm _

theorem FlagP.flip {f : Fin 33 → ℝ} (hf : FlagP f) (h : Fin 33) : f (flagFlip h) = f h := by
  have e := hf.isHermitian.apply (flagPairOne h) (flagPairTwo h)
  have ht := flagPair_type h
  simp only [flagMatrix, ht, if_true, flagPair_idx, star_trivial] at e
  exact e

/-- The exchange of the qubit coordinates `1`, `2`. -/
abbrev siteFlip : Equiv.Perm (Fin 5) :=
  Equiv.swap 1 2

theorem SideP.flip {t : Fin 5 → ℝ} (h : SideP t) (k : Fin 5) : t (siteFlip k) = t k := by
  have h12 := h.one_eq_two
  fin_cases k <;> simp [Equiv.swap_apply_def, h12]

/-! ### The forms of coefficient tables on the products -/

/-- The form of a table of coefficients on a qubit table and an erasure table. -/
def tableForm (M : Fin 5 → Fin 33 → ℝ) (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) : ℝ :=
  ∑ k, ∑ h, M k h * s k * f h

theorem tableForm_add (M N : Fin 5 → Fin 33 → ℝ) (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) :
    tableForm (fun k h => M k h + N k h) s f = tableForm M s f + tableForm N s f := by
  simp only [tableForm, add_mul, Finset.sum_add_distrib]

theorem tableForm_mul (c : ℝ) (M : Fin 5 → Fin 33 → ℝ) (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) :
    tableForm (fun k h => c * M k h) s f = c * tableForm M s f := by
  simp only [tableForm, Finset.mul_sum, mul_assoc]

theorem sum_siteFlip (M : Fin 5 → Fin 33 → ℝ) {s : Fin 5 → ℝ} (hs : SideP s) (f : Fin 33 → ℝ) :
    ∑ k, ∑ h, M (siteFlip k) h * s k * f h = ∑ k, ∑ h, M k h * s k * f h :=
  Fintype.sum_equiv siteFlip _ _ fun k => by
    simp only [hs.flip]

theorem sum_flagFlip (M : Fin 5 → Fin 33 → ℝ) (s : Fin 5 → ℝ) {f : Fin 33 → ℝ} (hf : FlagP f) :
    ∑ k, ∑ h, M k (flagFlip h) * s k * f h = ∑ k, ∑ h, M k h * s k * f h :=
  Finset.sum_congr rfl fun k _ => Fintype.sum_equiv flagFlip _ _ fun h => by
    rw [hf.flip]

/-- The sum of a table of coefficients over the exchanges `siteFlip` and `flagFlip`. -/
def symTable (M : Fin 5 → Fin 33 → ℤ) (k : Fin 5) (h : Fin 33) : ℤ :=
  M k h + M (siteFlip k) h + M k (flagFlip h) + M (siteFlip k) (flagFlip h)

theorem tableForm_symTable (M : Fin 5 → Fin 33 → ℤ) {s : Fin 5 → ℝ} {f : Fin 33 → ℝ}
    (hs : SideP s) (hf : FlagP f) :
    tableForm (fun k h => (symTable M k h : ℝ)) s f =
      4 * tableForm (fun k h => (M k h : ℝ)) s f := by
  have e1 := sum_siteFlip (fun k h => (M k h : ℝ)) hs f
  have e2 := sum_flagFlip (fun k h => (M k h : ℝ)) s hf
  have e3 := sum_siteFlip (fun k h => (M k (flagFlip h) : ℝ)) hs f
  simp only [tableForm, symTable, Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [e1, e3, e2]
  ring

/-! ### Certificates of the atoms -/

/-- The coefficients of `s₀ x xᵀ + s₁ x yᵀ + s₂ y xᵀ + s₃ y yᵀ` at the qubit coordinate `k` and the
label pair `h`. -/
def pairCoef (x y : Fin 13 → ℤ) (k : Fin 5) (h : Fin 33) : ℤ :=
  ![x (flagPairOne h) * x (flagPairTwo h), x (flagPairOne h) * y (flagPairTwo h),
    y (flagPairOne h) * x (flagPairTwo h), y (flagPairOne h) * y (flagPairTwo h), 0] k

/-- The coefficients of `s₄ z zᵀ` at the qubit coordinate `k` and the label pair `h`. -/
def singleCoef (z : Fin 13 → ℤ) (k : Fin 5) (h : Fin 33) : ℤ :=
  ![0, 0, 0, 0, z (flagPairOne h) * z (flagPairTwo h)] k

/-- The coefficients of a weighted list of pairs of label vectors. -/
def pairListCoef : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)) → Fin 5 → Fin 33 → ℤ
  | [] => fun _ _ => 0
  | p :: P => fun k h => p.1 * pairCoef p.2.1 p.2.2 k h + pairListCoef P k h

/-- The coefficients of a weighted list of label vectors. -/
def singleListCoef : List (ℕ × (Fin 13 → ℤ)) → Fin 5 → Fin 33 → ℤ
  | [] => fun _ _ => 0
  | p :: P => fun k h => p.1 * singleCoef p.2 k h + singleListCoef P k h

theorem tableForm_pairCoef (x y : Fin 13 → ℤ) (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) :
    tableForm (fun k h => (pairCoef x y k h : ℝ)) s f =
      s 0 * flagForm f (fun l => x l) (fun l => x l) +
        s 1 * flagForm f (fun l => x l) (fun l => y l) +
        s 2 * flagForm f (fun l => y l) (fun l => x l) +
        s 3 * flagForm f (fun l => y l) (fun l => y l) := by
  simp only [tableForm, flagForm, Fin.sum_univ_five, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [pairCoef]
  ring

theorem tableForm_singleCoef (z : Fin 13 → ℤ) (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) :
    tableForm (fun k h => (singleCoef z k h : ℝ)) s f =
      s 4 * flagForm f (fun l => z l) (fun l => z l) := by
  simp only [tableForm, flagForm, Fin.sum_univ_five, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [singleCoef]
  ring

theorem pairBracket_nonneg {s : Fin 5 → ℝ} {f : Fin 33 → ℝ} (hs : SideP s) (hf : FlagP f)
    (x y : Fin 13 → ℝ) :
    0 ≤ s 0 * flagForm f x x + s 1 * flagForm f x y + s 2 * flagForm f y x +
      s 3 * flagForm f y y := by
  have h12 := hs.one_eq_two
  rw [← h12]
  have hX := hf.flagForm_nonneg x
  have hY := hf.flagForm_nonneg y
  have q := hs.form_nonneg
  rw [← h12] at q
  have h0 : 0 ≤ s 0 := by nlinarith [q 1 0]
  have h3 : 0 ≤ s 3 := hs.three_nonneg
  rcases h0.lt_or_eq with hp | hz
  · have hd : 0 ≤ s 0 * s 3 - s 1 ^ 2 := by
      have := q (s 1) (-s 0)
      nlinarith
    have key := hf.flagForm_nonneg (s 0 • x + s 1 • y)
    rw [flagForm_comb] at key
    have : 0 ≤ s 0 * (s 0 * flagForm f x x + s 1 * flagForm f x y + s 1 * flagForm f y x +
        s 3 * flagForm f y y) := by
      nlinarith [mul_nonneg hd hY]
    exact (mul_nonneg_iff_of_pos_left hp).mp this
  · rcases h3.lt_or_eq with hp3 | hz3
    · have hd : 0 ≤ s 0 * s 3 - s 1 ^ 2 := by
        have := q (-s 3) (s 1)
        nlinarith
      have key := hf.flagForm_nonneg (s 1 • x + s 3 • y)
      rw [flagForm_comb] at key
      have : 0 ≤ s 3 * (s 0 * flagForm f x x + s 1 * flagForm f x y + s 1 * flagForm f y x +
          s 3 * flagForm f y y) := by
        nlinarith [mul_nonneg hd hX]
      exact (mul_nonneg_iff_of_pos_left hp3).mp this
    · have h1 : s 1 = 0 := by
        have a := q 1 1
        have b := q 1 (-1)
        rw [← hz, ← hz3] at a b
        linarith
      rw [← hz, ← hz3, h1]
      simp

theorem tableForm_pairListCoef_nonneg (P : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)))
    {s : Fin 5 → ℝ} {f : Fin 33 → ℝ} (hs : SideP s) (hf : FlagP f) :
    0 ≤ tableForm (fun k h => (pairListCoef P k h : ℝ)) s f := by
  induction P with
  | nil => simp [tableForm, pairListCoef]
  | cons p P ih =>
    have e : tableForm (fun k h => (pairListCoef (p :: P) k h : ℝ)) s f =
        (p.1 : ℝ) * tableForm (fun k h => (pairCoef p.2.1 p.2.2 k h : ℝ)) s f +
          tableForm (fun k h => (pairListCoef P k h : ℝ)) s f := by
      rw [← tableForm_mul, ← tableForm_add]
      simp only [pairListCoef, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [e, tableForm_pairCoef]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pairBracket_nonneg hs hf _ _)) ih

theorem tableForm_singleListCoef_nonneg (S : List (ℕ × (Fin 13 → ℤ)))
    {s : Fin 5 → ℝ} {f : Fin 33 → ℝ} (hs : SideP s) (hf : FlagP f) :
    0 ≤ tableForm (fun k h => (singleListCoef S k h : ℝ)) s f := by
  induction S with
  | nil => simp [tableForm, singleListCoef]
  | cons p S ih =>
    have e : tableForm (fun k h => (singleListCoef (p :: S) k h : ℝ)) s f =
        (p.1 : ℝ) * tableForm (fun k h => (singleCoef p.2 k h : ℝ)) s f +
          tableForm (fun k h => (singleListCoef S k h : ℝ)) s f := by
      rw [← tableForm_mul, ← tableForm_add]
      simp only [singleListCoef, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [e, tableForm_singleCoef]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hs.four_nonneg (hf.flagForm_nonneg _))) ih

/-- A table of coefficients whose sum over the exchanges is `1/d` times that of the coefficients of
weighted pairs and weighted label vectors has a nonnegative form on `SideP` times `FlagP`. -/
theorem tableForm_nonneg_of_certificate (M : Fin 5 → Fin 33 → ℤ)
    (P : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ))) (S : List (ℕ × (Fin 13 → ℤ))) (d : ℕ)
    (hd : 0 < d)
    (hc : ∀ k h, symTable (fun k h => pairListCoef P k h + singleListCoef S k h) k h =
      d * symTable M k h)
    {s : Fin 5 → ℝ} {f : Fin 33 → ℝ} (hs : SideP s) (hf : FlagP f) :
    0 ≤ tableForm (fun k h => (M k h : ℝ)) s f := by
  have e1 := tableForm_symTable M hs hf
  have e2 := tableForm_symTable (fun k h => pairListCoef P k h + singleListCoef S k h) hs hf
  have e3 : (fun k h => ((symTable (fun k h => pairListCoef P k h + singleListCoef S k h) k h :
      ℤ) : ℝ)) = fun k h => (d : ℝ) * (symTable M k h : ℝ) := by
    funext k h
    rw [hc k h]
    push_cast
    ring
  rw [e3, tableForm_mul, e1] at e2
  have e4 : tableForm (fun k h => ((pairListCoef P k h + singleListCoef S k h : ℤ) : ℝ)) s f =
      tableForm (fun k h => (pairListCoef P k h : ℝ)) s f +
        tableForm (fun k h => (singleListCoef S k h : ℝ)) s f := by
    rw [← tableForm_add]
    simp only [Int.cast_add]
  rw [e4] at e2
  have hP := tableForm_pairListCoef_nonneg P hs hf
  have hS := tableForm_singleListCoef_nonneg S hs hf
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith

/-! ### Certificates of the qubit tables -/

theorem sideForm_nonneg {t : Fin 5 → ℝ} (ht : SideP t) {a m c w : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hm : m ^ 2 ≤ a * c) (hw : 0 ≤ w) : 0 ≤ a * t 0 + m * (t 1 + t 2) + c * t 3 + w * t 4 := by
  have q := ht.form_nonneg
  have h0 : 0 ≤ t 0 := by nlinarith [q 1 0]
  have h3 := ht.three_nonneg
  have hw4 := mul_nonneg hw ht.four_nonneg
  rcases ha.lt_or_eq with hp | hz
  · have e := q a m
    have : 0 ≤ a * (a * t 0 + m * (t 1 + t 2) + c * t 3) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) h3]
    have := (mul_nonneg_iff_of_pos_left hp).mp this
    linarith
  · rcases hc.lt_or_eq with hp3 | hz3
    · have e := q m c
      have : 0 ≤ c * (a * t 0 + m * (t 1 + t 2) + c * t 3) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) h0]
      have := (mul_nonneg_iff_of_pos_left hp3).mp this
      linarith
    · have hm0 : m = 0 := by
        rw [← hz, ← hz3, mul_zero] at hm
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hm (sq_nonneg m))
      rw [← hz, ← hz3, hm0]
      linarith

/-- The coordinates of a linear form on qubit tables composed with `siteGamma`. -/
def gammaDual (c : Fin 5 → ℤ) (i : Fin 5) : ℤ :=
  ∑ k, gammaD i k * c k

/-- The slack of a pair `(p, β)` for a linear form `c`: the coefficients left for the table
`b` with `t = siteGamma b` once `β` times the form `p` of `t` is taken away. -/
def sideSlack (c : Fin 5 → ℤ) (p : Fin 4 → ℤ) (β : ℤ) : Fin 4 → ℤ :=
  ![gammaDual c 0 - β * gammaDual ![p 0, p 1, p 1, p 2, p 3] 0,
    gammaDual c 1 + gammaDual c 2 -
      β * (gammaDual ![p 0, p 1, p 1, p 2, p 3] 1 + gammaDual ![p 0, p 1, p 1, p 2, p 3] 2),
    gammaDual c 3 - β * gammaDual ![p 0, p 1, p 1, p 2, p 3] 3,
    gammaDual c 4 - β * gammaDual ![p 0, p 1, p 1, p 2, p 3] 4]

/-- A certificate of a linear form on `SideP ∩ SideQ`: a positive form `p` of `t` and a positive
slack of `b`, `t = siteGamma b`. -/
abbrev SideCertificate (c : Fin 5 → ℤ) (p : Fin 4 → ℤ) (β : ℤ) : Prop :=
  0 ≤ β ∧ 0 ≤ p 0 ∧ 0 ≤ p 2 ∧ p 1 ^ 2 ≤ p 0 * p 2 ∧ 0 ≤ p 3 ∧ 0 ≤ sideSlack c p β 0 ∧
    0 ≤ sideSlack c p β 2 ∧ sideSlack c p β 1 ^ 2 ≤ 4 * sideSlack c p β 0 * sideSlack c p β 2 ∧
    0 ≤ sideSlack c p β 3

theorem sum_nonneg_of_sideCertificate {c : Fin 5 → ℤ} {p : Fin 4 → ℤ} {β : ℤ}
    (hc : SideCertificate c p β) {t : Fin 5 → ℝ} (ht : SideP t ∧ SideQ t) :
    0 ≤ ∑ k, (c k : ℝ) * t k := by
  obtain ⟨hβ, hp0, hp2, hp1, hp3, hy0, hy2, hy1, hy3⟩ := hc
  obtain ⟨b, hb, rfl⟩ := ht.2
  have hP := sideForm_nonneg ht.1 (a := (p 0 : ℝ)) (m := (p 1 : ℝ)) (c := (p 2 : ℝ))
    (w := (p 3 : ℝ)) (by exact_mod_cast hp0) (by exact_mod_cast hp2) (by exact_mod_cast hp1)
    (by exact_mod_cast hp3)
  have hQ := sideForm_nonneg hb (a := (sideSlack c p β 0 : ℝ)) (m := (sideSlack c p β 1 : ℝ) / 2)
    (c := (sideSlack c p β 2 : ℝ)) (w := (sideSlack c p β 3 : ℝ)) (by exact_mod_cast hy0)
    (by exact_mod_cast hy2) (by
      have : ((sideSlack c p β 1 : ℤ) : ℝ) ^ 2 ≤
          4 * (sideSlack c p β 0 : ℝ) * (sideSlack c p β 2 : ℝ) := by exact_mod_cast hy1
      nlinarith) (by exact_mod_cast hy3)
  have hβ' : (0 : ℝ) ≤ β := by exact_mod_cast hβ
  have h12 := hb.one_eq_two
  have e : ∑ k, (c k : ℝ) * siteGamma b k =
      (β : ℝ) * ((p 0 : ℝ) * siteGamma b 0 + (p 1 : ℝ) * (siteGamma b 1 + siteGamma b 2) +
        (p 2 : ℝ) * siteGamma b 3 + (p 3 : ℝ) * siteGamma b 4) +
      ((sideSlack c p β 0 : ℝ) * b 0 + (sideSlack c p β 1 : ℝ) / 2 * (b 1 + b 2) +
        (sideSlack c p β 2 : ℝ) * b 3 + (sideSlack c p β 3 : ℝ) * b 4) := by
    simp only [siteGamma_apply, Fin.sum_univ_five, sideSlack, gammaDual, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, Int.cast_add, Int.cast_sub, Int.cast_mul]
    rw [← h12]
    ring
  rw [e]
  exact add_nonneg (mul_nonneg hβ' hP) hQ

/-! ### The slots of the generators as integer tables -/

/-- The integer row form of an erasure table. -/
def rowForm (w : Fin 33 → ℤ) : (Fin 33 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ h, (w h : ℝ) * v h
  map_add' u v := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring

theorem rowForm_apply (w : Fin 33 → ℤ) (v : Fin 33 → ℝ) : rowForm w v = ∑ h, (w h : ℝ) * v h :=
  rfl

theorem sum_mul_rowForm (M : Fin 5 → Fin 33 → ℤ) (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) :
    ∑ k, s k * rowForm (M k) f = tableForm (fun k h => (M k h : ℝ)) s f := by
  simp only [rowForm_apply, tableForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by ring

/-- The slots `S1` of the five generators: `e₁` and the slots of `separableStep`. -/
def closureOne : Fin 5 → Fin 33 → ℝ :=
  Matrix.vecCons eOne stepSlotOne

/-- The slots `-S3` of the five generators: `2 e₃` and the slots of `separableStep`. -/
def closureThree : Fin 5 → Fin 33 → ℝ :=
  Matrix.vecCons ((2 : ℝ) • eThree) stepSlotThree

/-- `648` times the coordinate functionals of the basis `siteGamma (stepBase i)`. -/
def stepDualInt : Fin 4 → Fin 5 → ℤ :=
  ![![-50, -27, -27, -18, 606], ![-50, -27, -27, 54, 174], ![30, 9, 9, -18, -234],
    ![48, 36, 36, 0, -288]]

theorem stepDual_eq (i : Fin 4) (k : Fin 5) : stepDual i k = (stepDualInt i k : ℝ) / 648 := by
  fin_cases i <;> fin_cases k <;> norm_num [stepDual, stepDualInt]

/-- The slot `S1` of the generator `i`, times `5184 stepScale`. -/
def slotOneInt (i : Fin 4) (h : Fin 33) : ℤ :=
  ∑ k, stepDualInt i k * ((stepRatioTwo : ℤ) * (123 * dOneZero k + 83 * dOneOne k) * fOne h -
    8 * sideOneInt k h)

/-- The slot `-S3` of the generator `i`, times `648 · 121032`. -/
def slotThreeInt (i : Fin 4) (h : Fin 33) : ℤ :=
  ∑ k, stepDualInt i k * (15129 * dThreeZZ k + 10209 * dThreeZO k + 6889 * dThreeOO k) * fThree h

theorem stepRatioTwo_pos : (0 : ℝ) < stepRatioTwo := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := separableStep_certificate
  exact_mod_cast h

theorem stepSlotOne_apply (i : Fin 4) (h : Fin 33) :
    stepSlotOne i h = (slotOneInt i h : ℝ) / (5184 * stepScale) := by
  have hR := stepRatioTwo_pos.ne'
  simp only [stepSlotOne, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    stepSideOne_apply, stepDual_eq, slotOneInt, Int.cast_sum, Int.cast_mul, Int.cast_sub,
    Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [stepScale_two]
  simp only [tableOne, eOne]
  field_simp
  ring

theorem stepSlotThree_apply (i : Fin 4) (h : Fin 33) :
    stepSlotThree i h = (slotThreeInt i h : ℝ) / (648 * 121032) := by
  simp only [stepSlotThree, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stepDual_eq,
    slotThreeInt, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [tableThree, eThree]
  field_simp
  ring

/-- The slot `S1` of the generator `l` of the five, times `5184 stepScale`. -/
def closureOneInt (l : Fin 5) (h : Fin 33) : ℤ :=
  Matrix.vecCons (648 * (stepScale : ℤ) * fOne h) (fun i => slotOneInt i h) l

/-- The slot `-S3` of the generator `l` of the five, times `648 · 121032`. -/
def closureThreeInt (l : Fin 5) (h : Fin 33) : ℤ :=
  Matrix.vecCons (324 * 121032 * fThree h) (fun i => slotThreeInt i h) l

theorem closureOne_apply (l : Fin 5) (h : Fin 33) :
    closureOne l h = (closureOneInt l h : ℝ) / (5184 * stepScale) := by
  refine Fin.cases ?_ (fun i => ?_) l
  · have hs : (stepScale : ℝ) ≠ 0 := by
      rw [stepScale_two]
      exact mul_ne_zero stepRatioTwo_pos.ne' (by norm_num)
    simp only [closureOne, closureOneInt, Matrix.cons_val_zero, eOne]
    push_cast
    field_simp
    ring
  · simp only [closureOne, closureOneInt, Matrix.cons_val_succ, stepSlotOne_apply]

theorem closureThree_apply (l : Fin 5) (h : Fin 33) :
    closureThree l h = (closureThreeInt l h : ℝ) / (648 * 121032) := by
  refine Fin.cases ?_ (fun i => ?_) l
  · simp only [closureThree, closureThreeInt, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      eThree]
    push_cast
    ring
  · simp only [closureThree, closureThreeInt, Matrix.cons_val_succ, stepSlotThree_apply]


/-! ### The functional at `p = 10/41` -/

/-- The row of the slot `S1` of the functional, times `10⁶`. -/
def oneUseRowOne : Fin 5 → Fin 33 → ℤ :=
  ![![9625421, 0, -5659488, 8440360, 0, 5907420, 0, 0, -5659488, 0, 9543523, -5647116, 8440360, 0,
      -5647116, 9775843, 6033109, 8657501, 0, 7483193, 0, 5925412, 0, 7483193, 0, 9656686, 4545098,
      0, 0, 5957773, 7819814, 7906882, 1537762],
    ![-8861495, 0, 5766478, -8654801, 0, 0, 0, 0, 5766478, 0, -8689929, 5603878, -8654801, 0,
      5603878, -7114888, 0, -7651023, 0, -7845642, 0, 0, 0, -7845642, 0, -8720284, -102085, 0, 0, 0,
      -798780, 1936309, -221686],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0],
    ![8468828, 0, -2351860, 4851710, 0, 5907420, 0, 0, -2351860, 0, 8274593, -2296501, 4851710, 0,
      -2296501, 9652844, 6033109, 4608470, 0, 2988268, 0, 5925412, 0, 2988268, 0, 8061995, 4382079,
      0, 0, 5957773, 7372941, 8465683, 1234206],
    ![6185850, 0, 835162, 209090, 0, 5957773, 0, 0, 835162, 0, 4982752, 945051, 209090, 0, 945051,
      10000000, 6126794, 124, 0, 22, 0, 5986056, 0, 22, 0, 3587575, 124, 0, 0, 6033109, 10000000,
      10000000, 124]]

/-- The row of the slot `-S3` of the functional, times `10⁶`. -/
def oneUseRowThree : Fin 5 → Fin 33 → ℤ :=
  ![![-4445822, 0, 338115, -3870807, 0, -2698582, 0, 0, 338115, 0, -2299632, 361706, -3870807, 0,
      361706, -4554900, -2744906, -6971755, 0, -6994382, 0, -2705254, 0, -6994382, 0, -8669870,
      -2152912, 0, 0, -2717221, -3335524, -3280532, -788088],
    ![3187656, 0, 763401, 3113288, 0, 0, 0, 0, 763401, 0, 1289117, 750712, 3113288, 0, 750712,
      2475004, 0, 6102289, 0, 6900425, 0, 0, 0, 6900425, 0, 7866443, 45776, 0, 0, 0, 234533,
      -408931, 103476],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0],
    ![-4264828, 0, -655244, -2583563, 0, -2698582, 0, 0, -655244, 0, -3213908, -688452, -2583563, 0,
      -688452, -4859031, -2744906, -3106408, 0, -2986560, 0, -2705254, 0, -2986560, 0, -6706211,
      -2090629, 0, 0, -2717221, -3199288, -3458644, -631001],
    ![-3546125, 0, -1031085, -1217062, 0, -2717221, 0, 0, -1031085, 0, -2994317, -1361739, -1217062,
      0, -1361739, -5325161, -2778983, -62, 0, -6, 0, -2727643, 0, -6, 0, -2543854, -62, 0, 0,
      -2744906, -3858074, -3885771, -62]]

/-- The row of the atoms of `S1 - S3`: the sum of the two rows. -/
def oneUseAtom (k : Fin 5) (h : Fin 33) : ℤ :=
  oneUseRowOne k h + oneUseRowThree k h

/-- The row of the atoms of `S3`: minus the row of `-S3`. -/
def oneUseNeg (k : Fin 5) (h : Fin 33) : ℤ :=
  -oneUseRowThree k h

/-- The weighted pairs of label vectors of the atom certificate of `S1 - S3`. -/
def oneUseAtomPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)) :=
  [(1,
    ![2315783886, 0, -2526536057, 2169579246, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1346941740, 0, 1508674353, -1259458371, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 1787730509, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 1117668830, -295122803, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![253042092, 0, -229870661, 320453996, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 783671897, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-228857564, 0, 134863234, 352526128, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1536071100, 0, -771590541, 518873685, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1787730509, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1513151943, -631397136, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1567668889, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (332174319170674682,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1034678946,
    ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (48125828,
    ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (441674392,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (259829614,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (104697366,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (332174319840085207,
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (332174319636456231,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1090344648,
    ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1136561420,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (635234305,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (433964717,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (332174318124129697,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (751727192,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (552396223,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (216905246,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (332174319714130832,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (589796596,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (403225408,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (332174319840085207,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (332174318121384278,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (214113328,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (332174320880853740,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 1344510586, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1344510586, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1807708717121863132,
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1807708717121863132,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 1252679539, 0, 429042993, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -679683426, 0, -436936399, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 1804524830, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 785268410, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -255100526, 0, -359035904, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 916622875, 0, -421864565, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1804524830, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 841795143, 0, 0, 0, 0, 0]),
   (284291300050183505,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (397605891,
    ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (81602822,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (518236157,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
   (284291302189379708,
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (284291300357694405,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (92425810,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
   (41348961,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
   (284291301260063008,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (288542695,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
   (284291302189379708,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
   (284291300791314480,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1172403814, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -26404042, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1518986170, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1123865262, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1518986170, 0, 0, 0]),
   (1255705619142808536,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (578403204,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]),
   (1255705619761503452,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1255705618324645588,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
   (1255705619761503452,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1651575526, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -187819487, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1533256849, 0, 0]),
   (2202827278553675190,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (683787174,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
   (2202827278416046584,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1694522528, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 495528930, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1744829407, 0]),
   (2215319020918096192,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (343890624,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (2215319020885108091,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 710025531],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -91527180]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 578545297]),
   (320139025190245163,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (179267900,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
   (320139025893783571,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted label vectors of the atom certificate of `S1 - S3`. -/
def oneUseAtomSingles : List (ℕ × (Fin 13 → ℤ)) :=
  [(1,
    ![1397364879, 0, -154161322, -793119214, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 1616553395, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 1101254723, -527054818, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 1812025177, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (949779726123009335,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (414252790,
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (31054834,
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (949779725526746327,
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (949779724945761975,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (86161382,
    ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (949779727488639599,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 1356642385, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1840478561317910111,
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 5838236, 0, 3013271, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 1892783373, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 1071233033, 0, 0, 0, 0, 0]),
   (34084720144876,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (1185540,
    ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
   (34084491222359,
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
   (34084860310426,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 5838224, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1901416143, 0, 0, 0]),
   (34084861447936,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
   (34084126930079,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1837541708, 0, 0]),
   (3376559525300179312,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1833393831, 0]),
   (3361332940836368143,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5838224]),
   (34084861447936,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The scale of the atom certificate of `S1 - S3`. -/
def oneUseAtomScale : ℕ :=
  1099511627776

/-- The weighted pairs of label vectors of the atom certificate of `S3`. -/
def oneUseNegPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)) :=
  [(1,
    ![2133352015, 0, -174261618, 1994981266, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-821445503, 0, -305465686, -769788257, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 1621752177, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 1470055390, -34047213, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-225058773, 0, -518300545, -233080113, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 830670744, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-180289558, 0, -30299385, 201198353, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1895852664, 0, 183249597, 1156279566, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1621752177, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1673392915, 116661157, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1722656548, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (337042159930605327,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (128021970,
    ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1668384242,
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (362772017,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (926643594,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1101364497,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (337042163902774303,
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (337042160733301878,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (558369398,
    ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (477179864,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (400509294,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (132366004,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (337042159700801476,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (502553165,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (859528567,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (725721891,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (337042159939894865,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1136682237,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (22659582,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (337042163902774303,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (337042157364366649,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (139592787,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (337042162492233559,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 1228425021, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1228425021, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1509028031933258615,
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1509028031933258615,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 2694366446, 0, 2854253307, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1245104897, 0, -1526737367, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 1602667491, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 989922116, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 81155050, 0, 33409097, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1205298398, 0, 1145025963, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1602667491, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1823325045, 0, 0, 0, 0, 0]),
   (405915141826782294,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (658182490,
    ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (452296430,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (237534750,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
   (405915142379300023,
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (405915137921423681,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (644576211,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (815773033,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
   (405915139780573691,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (843692763,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
   (405915142379300023,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
   (405915139697538698,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1105415293, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -22765763, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1357353041, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1073752210, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1357353041, 0, 0, 0]),
   (1145208807139731392,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (440476471,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
   (1145208806825182815,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1145208805980378364,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
   (1145208806825182815,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1394893274, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -92434226, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1336933092, 0, 0]),
   (1721720176711677168,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (163798380,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
   (1721720177819525568,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1370086870, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164086088, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1430402042, 0]),
   (1729845047934290764,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (10569168,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (1729845048294213068,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 726733582],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -78277011]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591012205]),
   (338370220498590278,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (5591286,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
   (338370219722636344,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted label vectors of the atom certificate of `S3`. -/
def oneUseNegSingles : List (ℕ × (Fin 13 → ℤ)) :=
  [(1,
    ![1650637717, 0, 686819364, 810701105, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 1346556826, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 1283029509, 732985984, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 1867129055, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1174400797602997710,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (258935028,
    ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (402263173,
    ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1174400799089936220,
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1174400798747804999,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (10463388,
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1174400796452683069,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 1236026723, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1527762061921713079,
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 5838225, 0, 1129979, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 1731773978, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 1672411938, 0, 0, 0, 0, 0]),
   (34084847890868,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (1880619,
    ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
   (34084043867484,
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
   (34085145151800,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 5838224, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1737245515, 0, 0, 0]),
   (34084861447936,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
   (34084764493831,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1456364862, 0, 0]),
   (2120998612551984380,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1461583114, 0]),
   (2136225198244838300,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5838224]),
   (34084861447936,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The scale of the atom certificate of `S3`. -/
def oneUseNegScale : ℕ :=
  1099511627776

/-- The forms `p` of the qubit certificates of the five generators. -/
def oneUseSide : Fin 5 → Fin 4 → ℤ :=
  ![![7713435, -2880804, 5926829, 2112785], ![2747, -367, 2654, 62], ![733, 17, 615, 62],
    ![10489, -6675, 7337, 62], ![1369, -18, 942, 62]]


/-- The functional at the qubit coordinate `k` on the generator `l` of the five, times
`5184 stepScale · 648 · 121032`. -/
def oneUseSideTable (l k : Fin 5) : ℤ :=
  ∑ h, (oneUseRowOne k h * closureOneInt l h * (648 * 121032) +
    oneUseRowThree k h * closureThreeInt l h * (5184 * stepScale))

/-- The functional on the left sides of the generator `1`, times
`2214 · 60516 · 5184 stepScale · 648 · 121032`. -/
def oneUseValue : ℤ :=
  ∑ k, ∑ h, ((123 * dOneZero k + 83 * dOneOne k) * oneUseRowOne k h * slotOneInt 1 h *
      (60516 * (648 * 121032)) +
    (15129 * dThreeZZ k + 10209 * dThreeZO k + 6889 * dThreeOO k) * oneUseRowThree k h *
      slotThreeInt 1 h * (2214 * (5184 * stepScale)))

/-- The fixed certificate (one `decide +kernel`): the functional is negative on the left sides, the
two atom tables are certified, and the five qubit forms are certified. -/
theorem oneUse_certificate :
    oneUseValue < 0 ∧
    (∀ k h, symTable (fun k h => pairListCoef oneUseAtomPairs k h +
      singleListCoef oneUseAtomSingles k h) k h = (oneUseAtomScale : ℤ) * symTable oneUseAtom k h) ∧
    (∀ k h, symTable (fun k h => pairListCoef oneUseNegPairs k h +
      singleListCoef oneUseNegSingles k h) k h = (oneUseNegScale : ℤ) * symTable oneUseNeg k h) ∧
    ∀ l, SideCertificate (oneUseSideTable l) (oneUseSide l)
      (5184 * stepScale * (648 * 121032)) := by
  decide +kernel

theorem stepScale_pos : (0 : ℝ) < stepScale := by
  rw [stepScale_two]
  exact mul_pos stepRatioTwo_pos (by norm_num)

theorem oneUse_lhs :
    ∑ k, (tableOne (1 - 4 * (10 / 41) / 3) k * rowForm (oneUseRowOne k) (stepSlotOne 1) +
      tableThree (1 - 4 * (10 / 41) / 3) k * rowForm (oneUseRowThree k) (stepSlotThree 1)) =
      (oneUseValue : ℝ) / (2214 * 60516 * (5184 * stepScale) * (648 * 121032)) := by
  have hs := stepScale_pos.ne'
  simp only [rowForm_apply, stepSlotOne_apply, stepSlotThree_apply, oneUseValue, Int.cast_sum,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
  simp only [tableOne, tableThree]
  field_simp
  ring

theorem oneUse_side (l k : Fin 5) :
    rowForm (oneUseRowOne k) (closureOne l) + rowForm (oneUseRowThree k) (closureThree l) =
      (oneUseSideTable l k : ℝ) / (5184 * stepScale * (648 * 121032)) := by
  have hs := stepScale_pos.ne'
  simp only [rowForm_apply, closureOne_apply, closureThree_apply, oneUseSideTable, Int.cast_sum,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  field_simp

theorem oneUse_atom_form (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) :
    ∑ k, s k * (rowForm (oneUseRowOne k) f + rowForm (oneUseRowThree k) f) =
      tableForm (fun k h => (oneUseAtom k h : ℝ)) s f := by
  simp only [tableForm, rowForm_apply, oneUseAtom, Int.cast_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by ring

theorem oneUse_one_form (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) :
    ∑ k, s k * rowForm (oneUseRowOne k) f =
      tableForm (fun k h => (oneUseAtom k h : ℝ)) s f +
        tableForm (fun k h => (oneUseNeg k h : ℝ)) s f := by
  simp only [tableForm, rowForm_apply, oneUseAtom, oneUseNeg, Int.cast_add, Int.cast_neg,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by ring

theorem oneUse_three_form (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) :
    -∑ k, s k * rowForm (oneUseRowThree k) f = tableForm (fun k h => (oneUseNeg k h : ℝ)) s f := by
  simp only [tableForm, rowForm_apply, oneUseNeg, Int.cast_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by ring

/-! ### One more use of the generator `1` -/

/-- The functional on the qubit tables of one more use of a generator with slots `E₁`, `E₃`. -/
theorem oneUse_closure_nonneg (l : Fin 5) {t : Fin 5 → ℝ} (ht : SideP t) (htq : SideQ t) :
    0 ≤ ∑ k, t k * (rowForm (oneUseRowOne k) (closureOne l) +
      rowForm (oneUseRowThree k) (closureThree l)) := by
  obtain ⟨-, -, -, hS⟩ := oneUse_certificate
  have h := sum_nonneg_of_sideCertificate (hS l) ⟨ht, htq⟩
  have e : ∑ k, t k * (rowForm (oneUseRowOne k) (closureOne l) +
      rowForm (oneUseRowThree k) (closureThree l)) =
      (∑ k, (oneUseSideTable l k : ℝ) * t k) / (5184 * stepScale * (648 * 121032)) := by
    simp only [oneUse_side, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact div_nonneg h (mul_pos (mul_pos (by norm_num) stepScale_pos) (by norm_num)).le

/-- At `η = 83/123` the generator `1` of `separableStep` has no identities of the slots `S1` and
`-S3` for one more use over generators on whose slots the functional is nonnegative at every qubit
table of `SideP ∩ SideQ`, with atoms of `SideP` times `FlagP`. -/
theorem false_of_oneUse_stepSlot_one {K n : ℕ} (E₁ E₃ : Fin K → Fin 33 → ℝ)
    (hE : ∀ i t, SideP t → SideQ t → 0 ≤ ∑ k, t k * (rowForm (oneUseRowOne k) (E₁ i) +
      rowForm (oneUseRowThree k) (E₃ i)))
    (ρ : Fin K → Fin 5 → ℝ) (aq bq cq : Fin n → Fin 5 → ℝ) (ae be ce : Fin n → Fin 33 → ℝ)
    (hρ : ∀ i, SideP (ρ i) ∧ SideQ (ρ i)) (ha : ∀ r, SideP (aq r) ∧ FlagP (ae r))
    (hb : ∀ r, SideP (bq r) ∧ FlagP (be r)) (hc : ∀ r, SideP (cq r) ∧ FlagP (ce r))
    (h₁ : ∀ k, tableOne (1 - 4 * (10 / 41) / 3) k • stepSlotOne 1 =
      ∑ i, ρ i k • E₁ i + ∑ r, (aq r k • ae r + bq r k • be r))
    (h₃ : ∀ k, tableThree (1 - 4 * (10 / 41) / 3) k • stepSlotThree 1 =
      ∑ i, ρ i k • E₃ i + ∑ r, (aq r k • ae r - cq r k • ce r)) : False := by
  obtain ⟨hv, hA, hC, -⟩ := oneUse_certificate
  have key : ∀ k, tableOne (1 - 4 * (10 / 41) / 3) k * rowForm (oneUseRowOne k) (stepSlotOne 1) +
      tableThree (1 - 4 * (10 / 41) / 3) k * rowForm (oneUseRowThree k) (stepSlotThree 1) =
      ∑ i, ρ i k * (rowForm (oneUseRowOne k) (E₁ i) + rowForm (oneUseRowThree k) (E₃ i)) +
      ∑ r, (aq r k * (rowForm (oneUseRowOne k) (ae r) + rowForm (oneUseRowThree k) (ae r)) +
        bq r k * rowForm (oneUseRowOne k) (be r) - cq r k * rowForm (oneUseRowThree k) (ce r)) := by
    intro k
    have e1 := congrArg (rowForm (oneUseRowOne k)) (h₁ k)
    have e3 := congrArg (rowForm (oneUseRowThree k)) (h₃ k)
    simp only [map_add, map_sub, map_sum, map_smul, smul_eq_mul] at e1 e3
    rw [e1, e3, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => key k
  rw [oneUse_lhs, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ) (f := fun k r => aq r k * (rowForm (oneUseRowOne k) (ae r) +
      rowForm (oneUseRowThree k) (ae r)) + bq r k * rowForm (oneUseRowOne k) (be r) -
      cq r k * rowForm (oneUseRowThree k) (ce r))] at hsum
  have hρs : 0 ≤ ∑ i, ∑ k, ρ i k * (rowForm (oneUseRowOne k) (E₁ i) +
      rowForm (oneUseRowThree k) (E₃ i)) :=
    Finset.sum_nonneg fun i _ => hE i (ρ i) (hρ i).1 (hρ i).2
  have hat : 0 ≤ ∑ r, ∑ k, (aq r k * (rowForm (oneUseRowOne k) (ae r) +
      rowForm (oneUseRowThree k) (ae r)) + bq r k * rowForm (oneUseRowOne k) (be r) -
      cq r k * rowForm (oneUseRowThree k) (ce r)) := by
    refine Finset.sum_nonneg fun r _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, oneUse_atom_form, oneUse_one_form]
    have e3 := oneUse_three_form (cq r) (ce r)
    have n1 := tableForm_nonneg_of_certificate oneUseAtom oneUseAtomPairs oneUseAtomSingles
      oneUseAtomScale (by norm_num [oneUseAtomScale]) hA (ha r).1 (ha r).2
    have n2 := tableForm_nonneg_of_certificate oneUseAtom oneUseAtomPairs oneUseAtomSingles
      oneUseAtomScale (by norm_num [oneUseAtomScale]) hA (hb r).1 (hb r).2
    have n3 := tableForm_nonneg_of_certificate oneUseNeg oneUseNegPairs oneUseNegSingles
      oneUseNegScale (by norm_num [oneUseNegScale]) hC (hb r).1 (hb r).2
    have n4 := tableForm_nonneg_of_certificate oneUseNeg oneUseNegPairs oneUseNegSingles
      oneUseNegScale (by norm_num [oneUseNegScale]) hC (hc r).1 (hc r).2
    linarith
  have hneg : (oneUseValue : ℝ) / (2214 * 60516 * (5184 * stepScale) * (648 * 121032)) < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hv)
      (mul_pos (mul_pos (by norm_num) (mul_pos (by norm_num) stepScale_pos)) (by norm_num))
  linarith

/-- Every valued recursion certificate at `p = 10/41` with a generator carrying the slots `S1`,
`-S3` of the generator `1` of `separableStep` has a generator on whose slots the functional is
negative at a qubit table of `SideP ∩ SideQ`. -/
theorem ValuedRecursionCertificate.exists_neg_of_slots_stepSlot_one
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3))
    (j : Fin C.K) (h1 : C.E₁ j = stepSlotOne 1) (h3 : C.E₃ j = stepSlotThree 1) :
    ∃ i t, SideP t ∧ SideQ t ∧ ∑ k, t k * (rowForm (oneUseRowOne k) (C.E₁ i) +
      rowForm (oneUseRowThree k) (C.E₃ i)) < 0 := by
  by_contra hneg
  simp only [not_exists, not_and, not_lt] at hneg
  refine false_of_oneUse_stepSlot_one C.E₁ C.E₃ (fun i t ht htq => hneg i t ht htq) (C.ρ j)
    (C.aq j) (C.bq j) (C.cq j) (C.ae j) (C.be j) (C.ce j) (C.ρ_mem j) (C.a_mem j) (C.b_mem j)
    (C.c_mem j) (fun k => ?_) (fun k => ?_)
  · rw [← h1]
    exact C.slot_one j k
  · rw [← h3]
    exact C.slot_three j k

/-- No valued recursion certificate at `p = 10/41` whose generators have their slots `S1`, `-S3`
among the five generators `closureOne`, `closureThree` has a generator with the slots of the
generator `1` of `separableStep`. -/
theorem ValuedRecursionCertificate.not_slots_stepSlot_one
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3))
    (hgen : ∀ i, ∃ l, C.E₁ i = closureOne l ∧ C.E₃ i = closureThree l) (j : Fin C.K) :
    ¬ (C.E₁ j = stepSlotOne 1 ∧ C.E₃ j = stepSlotThree 1) := by
  rintro ⟨h1, h3⟩
  obtain ⟨i, t, ht, htq, hlt⟩ := C.exists_neg_of_slots_stepSlot_one j h1 h3
  obtain ⟨l, hl1, hl3⟩ := hgen i
  rw [hl1, hl3] at hlt
  exact absurd (oneUse_closure_nonneg l ht htq) (not_le.mpr hlt)

end

end HalfErasure

end DepolarizingThreshold
