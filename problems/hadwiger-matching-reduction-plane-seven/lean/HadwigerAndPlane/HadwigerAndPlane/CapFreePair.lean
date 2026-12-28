import HadwigerAndPlane.CapDerivative

set_option autoImplicit false

/-!
# Free pairs of directions for a function constant on a cap

For `C : V → ZMod 2` on a ZMod 2-module `V`, directions `a, b` form a free pair when the second
derivative `C w + C (w + a) + C (w + b) + C (w + a + b)` equals `1` at every `w`. For a function
with third derivative `T`, that is
`C (x + y + z) + C (x + y) + C (x + z) + C (y + z) + C x + C y + C z + C 0 = T x y z`, this is
`T (·, a, b) = 0` together with `C 0 + C a + C b + C (a + b) = 1` (`free_iff`).

* `plane_empty_of_free`: for `C` constant on `S`, a free pair leaves
  `P(a, b) = {w | w, w + a, w + b, w + a + b ∈ S}` empty.
* `card_mul_card_le_cm_of_free_pairs`, `card_le_eight_mul_cm_of_free_pairs`: pairwise free
  directions `d a` with `C (d a) ≠ C 0`, and a subgroup `K` on which each derivative
  `C (u + d a) + C u + C (d a) + C 0` vanishes, give `|I| |K| ≤ cm (capGraph S)`.
* `add_sum_of_free`, `derivative_add_sum_of_free`, `second_derivative_sum_of_free`: along the
  subset sums `e_A = Σ_(a ∈ A) d a` of a pairwise free family `C` is quadratic, and the second
  derivative along `e_A, e_B` is the constant `|A| |B| + |B ∩ A|`.
* `sum_eq_sum_of_free`, `sum_injOn_of_even`, `exists_isotropic_of_free`: two subsets with the
  same sum are equal or complementary in `I`; an even family of `r` pairwise free directions
  spans a subgroup of order at least `2 ^ r` on which every second derivative of `C` is
  constant.
* `card_le_four_mul_card_of_rank_two`: the polar radical of `u v + l` has at least `|V| / 4`
  elements.
* `not_free_of_cubic_prod`, `not_rank_two_of_cubic_prod`: on `W × ZMod 2` the cubic
  `C (x, t) = t Q x`, with `Q` quadratic of nondegenerate polar form, has no free pair through a
  direction `d` with `C d ≠ C 0`, and its derivative along such `d` has polar radical
  `{0, d}`, so it is not of rank two once `4 < |W|`.
-/

namespace HadwigerAndPlane

open Finset

section FreePairs

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

omit [Module (ZMod 2) V] in
/-- The two forms of a free pair: for a function `C` with third derivative `T`,
`T (·, a, b) = 0` and `C 0 + C a + C b + C (a + b) = 1` iff the second derivative along `a, b`
equals `1` at every point. -/
theorem free_iff (C : V → ZMod 2) (T : V → V → V → ZMod 2)
    (hT : ∀ x y z, C (x + y + z) + C (x + y) + C (x + z) + C (y + z) + C x + C y + C z + C 0 =
      T x y z) (a b : V) :
    ((∀ w, T w a b = 0) ∧ C 0 + C a + C b + C (a + b) = 1) ↔
      ∀ w, C w + C (w + a) + C (w + b) + C (w + a + b) = 1 := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  constructor
  · rintro ⟨hTab, hfree⟩ w
    have h := hT w a b
    rw [hTab w] at h
    linear_combination h + hfree - (C (a + b) + C a + C b + C 0) * c2
  · intro h
    have h0 := h 0
    simp only [zero_add] at h0
    refine ⟨fun w => ?_, h0⟩
    have hw := hT w a b
    linear_combination h w + h0 - hw + c2

omit [Module (ZMod 2) V] in
/-- For `C` constant on `S`, a free pair `a, b` leaves `P(a, b)` empty: the second derivative
vanishes on `P(a, b)` and equals `1` everywhere. -/
theorem plane_empty_of_free {S : Finset V} (C : V → ZMod 2) {ε : ZMod 2}
    (hS : ∀ s ∈ S, C s = ε) {a b : V}
    (hfree : ∀ w, C w + C (w + a) + C (w + b) + C (w + a + b) = 1) (w : V) :
    ¬ (w ∈ S ∧ w + a ∈ S ∧ w + b ∈ S ∧ w + a + b ∈ S) := fun h => by
  have h0 := second_derivative_eq_zero_of_plane C hS h
  rw [hfree w] at h0
  exact one_ne_zero h0

/-- The law of pairwise free directions: `K` closed under `+`, directions `d a ∉ S ∪ K` with
`C (d a) ≠ C 0` whose derivatives `C (u + d a) + C u + C (d a) + C 0` vanish on `K`, cosets
`y a` with `y a + y b ∉ K + {0, d a, d b, d a + d b}` for `a ≠ b`, and pairwise free directions
give `|I| |K| ≤ cm (capGraph S)`. -/
theorem card_mul_card_le_cm_of_free_pairs {ι : Type} [Finite V] {S K : Finset V}
    {I : Finset ι} {d y : ι → V} (C : V → ZMod 2) {ε : ZMod 2} (hS : ∀ s ∈ S, C s = ε)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hdS : ∀ a ∈ I, d a ∉ S) (hdK : ∀ a ∈ I, d a ∉ K)
    (hCd : ∀ a ∈ I, C (d a) ≠ C 0)
    (hsing : ∀ a ∈ I, ∀ u ∈ K, C (u + d a) + C u + C (d a) + C 0 = 0)
    (hY : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → y a + y b ∉ K ∧ y a + y b + d a ∉ K ∧
      y a + y b + d b ∉ K ∧ y a + y b + d a + d b ∉ K)
    (hfree : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w,
      C w + C (w + d a) + C (w + d b) + C (w + d a + d b) = 1) :
    I.card * K.card ≤ connectedMatchingNumber (capGraph S) := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  refine card_mul_card_le_cm_of_derivative_directions C hS hKadd hdS hdK
    (fun a ha u hu h => hCd a ha ?_) hY (fun a ha b hb hab w _ h => ?_)
  · have hs := hsing a ha u hu
    rw [h] at hs
    linear_combination hs - (C u + C 0) * c2
  · rw [hfree a ha b hb hab (w + (y a + y b))] at h
    exact one_ne_zero h

/-- With `|V| ≤ 8 |I| |K|` the law of pairwise free directions gives `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_free_pairs {ι : Type} [Fintype V] {S K : Finset V}
    {I : Finset ι} {d y : ι → V} (C : V → ZMod 2) {ε : ZMod 2} (hS : ∀ s ∈ S, C s = ε)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hdS : ∀ a ∈ I, d a ∉ S) (hdK : ∀ a ∈ I, d a ∉ K)
    (hCd : ∀ a ∈ I, C (d a) ≠ C 0)
    (hsing : ∀ a ∈ I, ∀ u ∈ K, C (u + d a) + C u + C (d a) + C 0 = 0)
    (hY : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → y a + y b ∉ K ∧ y a + y b + d a ∉ K ∧
      y a + y b + d b ∉ K ∧ y a + y b + d a + d b ∉ K)
    (hfree : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w,
      C w + C (w + d a) + C (w + d b) + C (w + d a + d b) = 1)
    (hN : Fintype.card V ≤ 8 * (I.card * K.card)) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) :=
  hN.trans (Nat.mul_le_mul_left 8
    (card_mul_card_le_cm_of_free_pairs C hS hKadd hdS hdK hCd hsing hY hfree))

omit [Module (ZMod 2) V] in
/-- Along the subset sums of a pairwise free family `C` is quadratic: for `A ⊆ I`,
`C (x + Σ_(a ∈ A) d a) = C x + Σ_(a ∈ A) (C (x + d a) + C x) + binom(|A|, 2)`. -/
theorem add_sum_of_free {ι : Type} (C : V → ZMod 2) {I : Finset ι}
    {d : ι → V}
    (hfree : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w,
      C w + C (w + d a) + C (w + d b) + C (w + d a + d b) = 1) {A : Finset ι} (hA : A ⊆ I) :
    ∀ x, C (x + ∑ a ∈ A, d a) =
      C x + ∑ a ∈ A, (C (x + d a) + C x) + ((A.card.choose 2 : ℕ) : ZMod 2) := by
  classical
  have c2 : (2 : ZMod 2) = 0 := rfl
  induction A using Finset.induction_on with
  | empty => intro x; simp [show Nat.choose 0 2 = 0 from rfl]
  | insert b A hb ih =>
    intro x
    have hbI : b ∈ I := hA (mem_insert_self b A)
    have hAI : A ⊆ I := (subset_insert b A).trans hA
    have hstep : ∀ a ∈ A, C (x + d b + d a) + C (x + d b) = C (x + d a) + C x + 1 := by
      intro a ha
      have hab : a ≠ b := fun h => hb (h ▸ ha)
      have h := hfree a (hAI ha) b hbI hab x
      rw [add_right_comm x (d b) (d a)]
      linear_combination h - (C (x + d a) + C x) * c2
    have hsum : ∑ a ∈ A, (C (x + d b + d a) + C (x + d b)) =
        ∑ a ∈ A, (C (x + d a) + C x) + (A.card : ZMod 2) := by
      rw [sum_congr rfl hstep]
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have hch : (((A.card + 1).choose 2 : ℕ) : ZMod 2) =
        (A.card : ZMod 2) + ((A.card.choose 2 : ℕ) : ZMod 2) := by
      have e : (A.card + 1).choose 2 = A.card.choose 1 + A.card.choose 2 :=
        Nat.choose_succ_succ' A.card 1
      rw [e, Nat.choose_one_right, Nat.cast_add]
    rw [sum_insert hb, sum_insert hb, card_insert_of_notMem hb, hch, ← add_assoc x (d b),
      ih hAI (x + d b), hsum]
    linear_combination (-C x) * c2

/-- The derivative along a member `d c` of a pairwise free family at `x + e_A` is the derivative
at `x` plus `|A| + [c ∈ A]`. -/
theorem derivative_add_sum_of_free {ι : Type} [DecidableEq ι] (C : V → ZMod 2) {I : Finset ι}
    {d : ι → V}
    (hfree : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w,
      C w + C (w + d a) + C (w + d b) + C (w + d a + d b) = 1) {A : Finset ι} (hA : A ⊆ I)
    {c : ι} (hc : c ∈ I) (x : V) :
    C (x + ∑ a ∈ A, d a + d c) + C (x + ∑ a ∈ A, d a) =
      C (x + d c) + C x + (A.card : ZMod 2) + (if c ∈ A then 1 else 0) := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  have hterm : ∀ a ∈ A, C (x + d c + d a) + C (x + d c) =
      C (x + d a) + C x + 1 + (if a = c then 1 else 0) := by
    intro a ha
    by_cases hac : a = c
    · rw [hac, if_pos rfl, add_assoc x (d c) (d c), add_self_zmod_two, add_zero]
      linear_combination -c2
    · rw [if_neg hac, add_zero, add_right_comm x (d c) (d a)]
      linear_combination hfree a (hA ha) c hc hac x - (C (x + d a) + C x) * c2
  have hs : ∑ a ∈ A, (C (x + d c + d a) + C (x + d c)) =
      ∑ a ∈ A, (C (x + d a) + C x) + (A.card : ZMod 2) + (if c ∈ A then 1 else 0) := by
    rw [sum_congr rfl hterm]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq']
  rw [add_right_comm x (∑ a ∈ A, d a) (d c), add_sum_of_free C hfree hA (x + d c),
    add_sum_of_free C hfree hA x, hs]
  linear_combination (∑ a ∈ A, (C (x + d a) + C x) + ((A.card.choose 2 : ℕ) : ZMod 2)) * c2

/-- Along the subset sums of a pairwise free family every second derivative is constant:
`C x + C (x + e_A) + C (x + e_B) + C (x + e_A + e_B) = |A| |B| + |B ∩ A|` for `A, B ⊆ I`. -/
theorem second_derivative_sum_of_free {ι : Type} [DecidableEq ι] (C : V → ZMod 2)
    {I : Finset ι} {d : ι → V}
    (hfree : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w,
      C w + C (w + d a) + C (w + d b) + C (w + d a + d b) = 1) {A B : Finset ι} (hA : A ⊆ I)
    (hB : B ⊆ I) (x : V) :
    C x + C (x + ∑ a ∈ A, d a) + C (x + ∑ b ∈ B, d b) +
        C (x + ∑ a ∈ A, d a + ∑ b ∈ B, d b) =
      (A.card : ZMod 2) * B.card + (B ∩ A).card := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  have hs : ∑ b ∈ B, (C (x + ∑ a ∈ A, d a + d b) + C (x + ∑ a ∈ A, d a)) =
      ∑ b ∈ B, (C (x + d b) + C x) + (A.card : ZMod 2) * B.card + (B ∩ A).card := by
    rw [sum_congr rfl fun b hb => derivative_add_sum_of_free C hfree hA (hB hb) x]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole, filter_mem_eq_inter]
    ring
  rw [add_sum_of_free C hfree hB (x + ∑ a ∈ A, d a), add_sum_of_free C hfree hB x, hs]
  linear_combination (C x + C (x + ∑ a ∈ A, d a) + ∑ b ∈ B, (C (x + d b) + C x) +
    ((B.card.choose 2 : ℕ) : ZMod 2)) * c2

/-- Two subsets of a pairwise free family with the same sum have `|A| + [c ∈ A] = |B| + [c ∈ B]`
for every `c ∈ I`. -/
theorem card_add_eq_of_sum_eq {ι : Type} [DecidableEq ι] (C : V → ZMod 2) {I : Finset ι}
    {d : ι → V}
    (hfree : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w,
      C w + C (w + d a) + C (w + d b) + C (w + d a + d b) = 1) {A B : Finset ι} (hA : A ⊆ I)
    (hB : B ⊆ I) (h : ∑ a ∈ A, d a = ∑ b ∈ B, d b) {c : ι} (hc : c ∈ I) :
    (A.card : ZMod 2) + (if c ∈ A then 1 else 0) =
      (B.card : ZMod 2) + (if c ∈ B then 1 else 0) := by
  have h1 := derivative_add_sum_of_free C hfree hA hc 0
  have h2 := derivative_add_sum_of_free C hfree hB hc 0
  rw [h] at h1
  linear_combination h2 - h1

/-- Two subsets of a pairwise free family with the same sum are equal or complementary in `I`. -/
theorem sum_eq_sum_of_free {ι : Type} [DecidableEq ι] (C : V → ZMod 2) {I : Finset ι}
    {d : ι → V}
    (hfree : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w,
      C w + C (w + d a) + C (w + d b) + C (w + d a + d b) = 1) {A B : Finset ι} (hA : A ⊆ I)
    (hB : B ⊆ I) (h : ∑ a ∈ A, d a = ∑ b ∈ B, d b) : A = B ∨ B = I \ A := by
  have key := fun c (hc : c ∈ I) => card_add_eq_of_sum_eq C hfree hA hB h hc
  by_cases hex : ∃ c ∈ I, (c ∈ A ↔ c ∈ B)
  · left
    obtain ⟨c, hc, hcAB⟩ := hex
    have hcard : (A.card : ZMod 2) = B.card := by
      have hk := key c hc
      by_cases hcA : c ∈ A
      · have hcB := hcAB.1 hcA
        simp only [hcA, hcB, if_true] at hk
        linear_combination hk
      · have hcB : c ∉ B := fun hb => hcA (hcAB.2 hb)
        simp only [hcA, hcB, if_false, add_zero] at hk
        exact hk
    ext e
    constructor
    · intro heA
      have hk := key e (hA heA)
      rw [hcard] at hk
      by_contra heB
      simp only [heA, heB, if_true, if_false, add_zero] at hk
      exact one_ne_zero (by linear_combination hk)
    · intro heB
      have hk := key e (hB heB)
      rw [hcard] at hk
      by_contra heA
      simp only [heA, heB, if_true, if_false, add_zero] at hk
      exact one_ne_zero (by linear_combination -hk)
  · right
    have hex' : ∀ c ∈ I, ¬ (c ∈ A ↔ c ∈ B) := fun c hc hcAB => hex ⟨c, hc, hcAB⟩
    ext e
    rw [mem_sdiff]
    constructor
    · intro heB
      exact ⟨hB heB, fun heA => hex' e (hB heB) ⟨fun _ => heB, fun _ => heA⟩⟩
    · rintro ⟨heI, heA⟩
      by_contra heB
      exact hex' e heI ⟨fun h => absurd h heA, fun h => absurd h heB⟩

/-- For a pairwise free family with `|I|` even, distinct subsets of `I` have distinct sums. -/
theorem sum_injOn_of_even {ι : Type} (C : V → ZMod 2) {I : Finset ι}
    {d : ι → V}
    (hfree : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w,
      C w + C (w + d a) + C (w + d b) + C (w + d a + d b) = 1)
    (heven : (I.card : ZMod 2) = 0) :
    Set.InjOn (fun A : Finset ι => ∑ a ∈ A, d a) (I.powerset : Set (Finset ι)) := by
  classical
  have c2 : (2 : ZMod 2) = 0 := rfl
  intro A hA B hB h
  rw [mem_coe, mem_powerset] at hA hB
  have h' : ∑ a ∈ A, d a = ∑ b ∈ B, d b := h
  rcases sum_eq_sum_of_free C hfree hA hB h' with hAB | hBA
  · exact hAB
  · rcases I.eq_empty_or_nonempty with hI | ⟨c, hc⟩
    · rw [hI, subset_empty] at hA hB
      rw [hA, hB]
    · exfalso
      have hk := card_add_eq_of_sum_eq C hfree hA hB h' hc
      have hcB : c ∈ B ↔ c ∉ A := by
        rw [hBA, mem_sdiff]
        exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
      have hBc : (B.card : ZMod 2) = A.card := by
        have h1 := card_sdiff_add_card_eq_card hA
        rw [← hBA] at h1
        have h2 : (B.card : ZMod 2) + A.card = I.card := by rw [← Nat.cast_add, h1]
        rw [heven] at h2
        linear_combination h2 - (A.card : ZMod 2) * c2
      by_cases hcA : c ∈ A
      · have hcB' : c ∉ B := fun hb => hcB.1 hb hcA
        simp only [hcA, hcB', if_true, if_false, add_zero, hBc] at hk
        exact one_ne_zero (by linear_combination hk)
      · have hcB' : c ∈ B := hcB.2 hcA
        simp only [hcA, hcB', if_true, if_false, add_zero, hBc] at hk
        exact one_ne_zero (by linear_combination -hk)

/-- In a ZMod 2-module `Σ_A d + Σ_B d = Σ_((A \ B) ∪ (B \ A)) d`. -/
theorem sum_add_sum_eq_sum_sdiff {ι : Type} [DecidableEq ι] (d : ι → V) (A B : Finset ι) :
    ∑ a ∈ A, d a + ∑ b ∈ B, d b = ∑ a ∈ A \ B ∪ B \ A, d a := by
  rw [sum_union disjoint_sdiff_sdiff, ← sum_inter_add_sum_sdiff A B d,
    ← sum_inter_add_sum_sdiff B A d, inter_comm B A, add_add_add_comm, add_self_zmod_two,
    zero_add]

/-- An even family of `r` pairwise free directions spans a subgroup `E` of order at least
`2 ^ r` on which every second derivative of `C` is constant: the pairing
`(e, f) ↦ T (·, e, f)` of the third derivative vanishes on `E × E`. -/
theorem exists_isotropic_of_free {ι : Type} (C : V → ZMod 2) {I : Finset ι}
    {d : ι → V}
    (hfree : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w,
      C w + C (w + d a) + C (w + d b) + C (w + d a + d b) = 1)
    (heven : (I.card : ZMod 2) = 0) :
    ∃ E : Finset V, (0 : V) ∈ E ∧ (∀ e ∈ E, ∀ f ∈ E, e + f ∈ E) ∧ (∀ a ∈ I, d a ∈ E) ∧
      2 ^ I.card ≤ E.card ∧ ∀ e ∈ E, ∀ f ∈ E, ∀ x,
        C x + C (x + e) + C (x + f) + C (x + e + f) = C 0 + C e + C f + C (e + f) := by
  classical
  refine ⟨I.powerset.image fun A => ∑ a ∈ A, d a, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_image.2 ⟨∅, empty_mem_powerset I, sum_empty⟩
  · intro e he f hf
    obtain ⟨A, hA, rfl⟩ := mem_image.1 he
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hf
    rw [mem_powerset] at hA hB
    refine mem_image.2 ⟨A \ B ∪ B \ A, mem_powerset.2 ?_, (sum_add_sum_eq_sum_sdiff d A B).symm⟩
    exact union_subset (sdiff_subset.trans hA) (sdiff_subset.trans hB)
  · intro a ha
    exact mem_image.2 ⟨{a}, mem_powerset.2 (singleton_subset_iff.2 ha), sum_singleton _ _⟩
  · rw [card_image_of_injOn (sum_injOn_of_even C hfree heven), card_powerset]
  · intro e he f hf x
    obtain ⟨A, hA, rfl⟩ := mem_image.1 he
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hf
    rw [mem_powerset] at hA hB
    have h0 := second_derivative_sum_of_free C hfree hA hB 0
    simp only [zero_add] at h0
    rw [second_derivative_sum_of_free C hfree hA hB x, h0]

/-- The polar radical of a function of rank two: if `ψ x = u x * v x + l x` for linear
`u, v, l` and every `z` with `ψ (x + z) + ψ x + ψ z + ψ 0 = 0` for all `x` lies in `R`, then
`|V| ≤ 4 |R|`. -/
theorem card_le_four_mul_card_of_rank_two [Fintype V] (ψ : V → ZMod 2)
    (u v l : V →ₗ[ZMod 2] ZMod 2) (hψ : ∀ x, ψ x = u x * v x + l x) (R : Finset V)
    (hR : ∀ z, (∀ x, ψ (x + z) + ψ x + ψ z + ψ 0 = 0) → z ∈ R) :
    Fintype.card V ≤ 4 * R.card := by
  classical
  have c2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨H1, hH1⟩ : ∃ H1 : Finset V, H1 = (univ : Finset V).filter fun x => u x = 0 :=
    ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Finset V, H = H1.filter fun x => v x = 0 := ⟨_, rfl⟩
  have hH1add : ∀ x ∈ H1, ∀ y ∈ H1, x + y ∈ H1 := by
    intro x hx y hy
    rw [hH1, mem_filter] at hx hy ⊢
    exact ⟨mem_univ _, by rw [map_add, hx.2, hy.2, add_zero]⟩
  have hsub : H ⊆ R := by
    intro z hz
    rw [hH, hH1, mem_filter, mem_filter] at hz
    refine hR z fun x => ?_
    simp only [hψ, map_add, map_zero, hz.1.2, hz.2, add_zero, zero_add, mul_zero]
    linear_combination (u x * v x + l x + l z) * c2
  have h3 := card_le_two_mul_card_filter (U := (univ : Finset V)) (fun x _ y _ => mem_univ _) u
  rw [← hH1, card_univ] at h3
  have h4 := card_le_two_mul_card_filter hH1add v
  rw [← hH] at h4
  have h5 := card_le_card hsub
  omega

end FreePairs

section ProductCubic

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

omit [Module (ZMod 2) W] in
/-- A quadratic function `Q` with polar form `β` additive in its first argument has
`β 0 z = 0`, `Q 0 = 0` and a symmetric polar form. -/
theorem polar_zero_and_symm (Q : W → ZMod 2) (β : W → W → ZMod 2)
    (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y) (hβ : ∀ x y z, β (x + y) z = β x z + β y z) :
    (∀ z, β 0 z = 0) ∧ Q 0 = 0 ∧ ∀ x y, β x y = β y x := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  have hβ0 : ∀ z, β 0 z = 0 := fun z => by
    have h := hβ 0 0 z
    rw [zero_add] at h
    linear_combination h + β 0 z * c2
  refine ⟨hβ0, ?_, fun x y => ?_⟩
  · have h := hQ 0 0
    rw [zero_add] at h
    linear_combination h + Q 0 * c2 + hβ0 0
  · have h1 := hQ x y
    have h2 := hQ y x
    rw [add_comm y x] at h2
    linear_combination h2 - h1

omit [Module (ZMod 2) W] in
/-- For the cubic `C (x, t) = t Q x` on `W × ZMod 2`, `C d ≠ C 0` forces `d.2 = 1` and
`Q d.1 = 1`. -/
theorem snd_eq_one_of_cubic_prod (Q : W → ZMod 2) (C : W × ZMod 2 → ZMod 2)
    (hC : ∀ p, C p = p.2 * Q p.1) {d : W × ZMod 2} (hd : C d ≠ C 0) :
    d.2 = 1 ∧ Q d.1 = 1 := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  have h01 : ∀ t : ZMod 2, t ≠ 0 → t = 1 := fun t ht => by
    rcases zmod_two_cases t with h | h
    · exact absurd h ht
    · linear_combination h - c2
  have hC0 : C 0 = 0 := by
    rw [hC]
    simp
  rw [hC0, hC] at hd
  exact ⟨h01 _ fun h => hd (by rw [h, zero_mul]), h01 _ fun h => hd (by rw [h, mul_zero])⟩

/-- On `W × ZMod 2` the cubic `C (x, t) = t Q x`, with `Q` quadratic of nondegenerate polar
form `β`, has no free pair through a direction `d` with `C d ≠ C 0`: the second derivative
along `d = (d', 1)` and `b = (b', s)` is constant only for `b' = s d'`, where it is `0`. -/
theorem not_free_of_cubic_prod (Q : W → ZMod 2) (β : W → W → ZMod 2)
    (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y) (hβ : ∀ x y z, β (x + y) z = β x z + β y z)
    (hnd : ∀ y, (∀ x, β x y = 0) → y = 0) (C : W × ZMod 2 → ZMod 2)
    (hC : ∀ p, C p = p.2 * Q p.1) {d : W × ZMod 2} (hd : C d ≠ C 0) (b : W × ZMod 2) :
    ¬ ∀ w, C w + C (w + d) + C (w + b) + C (w + d + b) = 1 := by
  intro hfree
  have c2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨hβ0, hQ0, hsymm⟩ := polar_zero_and_symm Q β hQ hβ
  obtain ⟨hd2, hQd⟩ := snd_eq_one_of_cubic_prod Q C hC hd
  obtain ⟨d1, d2⟩ := d
  obtain ⟨b1, s⟩ := b
  dsimp only at hd2 hQd
  subst hd2
  have hR : ∀ x, s + s * β x d1 + Q b1 + β x b1 + (1 + s) * β d1 b1 = 1 := by
    intro x
    have h := hfree (x, 0)
    simp only [hC, Prod.mk_add_mk, zero_add, zero_mul, one_mul] at h
    linear_combination h - (2 + s) * hQ x d1 - s * hQ x b1 - (1 + s) * hQ (x + d1) b1 -
      (1 + s) * hβ x d1 b1 - s * hQd -
      ((1 + s) * Q x + Q d1 + β x d1 + s * Q b1 + s * β x b1) * c2
  have hrel : ∀ x, s * β x d1 + β x b1 = 0 := fun x => by
    linear_combination hR x - hR 0 + s * hβ0 d1 + hβ0 b1
  rcases zmod_two_cases s with hs | hs
  · subst hs
    have hb1 : b1 = 0 := hnd b1 fun x => by linear_combination hrel x
    have h := hR 0
    rw [hb1] at h
    exact one_ne_zero (by
      linear_combination -h + hQ0 + hβ0 0 + (hsymm d1 0).trans (hβ0 d1))
  · have hs1 : s = 1 := by linear_combination hs - c2
    subst hs1
    have hz : d1 + b1 = 0 := hnd (d1 + b1) fun x => by
      rw [hsymm, hβ, hsymm d1, hsymm b1]
      linear_combination hrel x
    have hb1 : b1 = d1 := by
      calc b1 = d1 + (d1 + b1) := by rw [← add_assoc, add_self_zmod_two, zero_add]
        _ = d1 := by rw [hz, add_zero]
    have h := hR 0
    rw [hb1] at h
    exact one_ne_zero (by linear_combination h - hQd - (β 0 d1 + β d1 d1) * c2)

/-- On `W × ZMod 2` with `4 < |W|`, the derivative of the cubic `C (x, t) = t Q x` along `d`
with `C d ≠ C 0` is not of rank two: its polar radical is `{0, d}`. -/
theorem not_rank_two_of_cubic_prod [Fintype W] (Q : W → ZMod 2) (β : W → W → ZMod 2)
    (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y) (hβ : ∀ x y z, β (x + y) z = β x z + β y z)
    (hnd : ∀ y, (∀ x, β x y = 0) → y = 0) (C : W × ZMod 2 → ZMod 2)
    (hC : ∀ p, C p = p.2 * Q p.1) (hW : 4 < Fintype.card W) {d : W × ZMod 2}
    (hd : C d ≠ C 0) (u v l : W × ZMod 2 →ₗ[ZMod 2] ZMod 2) :
    ¬ ∀ x, C (x + d) + C x + C d + C 0 = u x * v x + l x := by
  intro hrank
  classical
  have c2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨-, -, hsymm⟩ := polar_zero_and_symm Q β hQ hβ
  obtain ⟨hd2, -⟩ := snd_eq_one_of_cubic_prod Q C hC hd
  obtain ⟨d1, d2⟩ := d
  dsimp only at hd2
  subst hd2
  obtain ⟨ψ, hψ⟩ : ∃ ψ : W × ZMod 2 → ZMod 2,
      ψ = fun x => C (x + (d1, 1)) + C x + C (d1, 1) + C 0 := ⟨_, rfl⟩
  have hrank' : ∀ x, ψ x = u x * v x + l x := fun x => by rw [hψ]; exact hrank x
  have hrad : ∀ z, (∀ x, ψ (x + z) + ψ x + ψ z + ψ 0 = 0) →
      z ∈ ({0, (d1, 1)} : Finset (W × ZMod 2)) := by
    rintro ⟨z1, r⟩ hz
    have key : ∀ x1, β x1 z1 + r * β x1 d1 = 0 := by
      intro x1
      have h := hz (x1, 0)
      simp only [hψ, hC, Prod.mk_add_mk, zero_add, add_zero, zero_mul, one_mul, Prod.fst_zero,
        Prod.snd_zero] at h
      linear_combination h - (r + 1) * hQ (x1 + z1) d1 - (r + 1) * hβ x1 z1 d1 -
        (2 * r + 1) * hQ x1 z1 - hQ x1 d1 - (r + 1) * hQ z1 d1 -
        ((r + 1) * Q x1 + (2 * r + 1) * Q z1 + (r + 4) * Q d1 + r * β x1 z1 + β x1 d1 +
          (r + 1) * β z1 d1) * c2
    rcases zmod_two_cases r with hr | hr
    · subst hr
      have hz1 : z1 = 0 := hnd z1 fun x => by linear_combination key x
      subst hz1
      exact mem_insert_self _ _
    · have hr1 : r = 1 := by linear_combination hr - c2
      subst hr1
      have hz : z1 + d1 = 0 := hnd (z1 + d1) fun x => by
        rw [hsymm, hβ, hsymm z1, hsymm d1]
        linear_combination key x
      have hz1 : z1 = d1 := by
        calc z1 = z1 + d1 + d1 := by rw [add_assoc, add_self_zmod_two, add_zero]
          _ = d1 := by rw [hz, zero_add]
      subst hz1
      exact mem_insert_of_mem (mem_singleton_self _)
  have h := card_le_four_mul_card_of_rank_two ψ u v l hrank' _ hrad
  have h2 := card_le_two (a := (0 : W × ZMod 2)) (b := (d1, 1))
  rw [Fintype.card_prod, ZMod.card] at h
  omega

end ProductCubic

end HadwigerAndPlane
