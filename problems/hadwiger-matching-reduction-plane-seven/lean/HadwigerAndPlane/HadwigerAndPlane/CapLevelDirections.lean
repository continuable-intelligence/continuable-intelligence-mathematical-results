import HadwigerAndPlane.CapCosetChoice
import HadwigerAndPlane.CapEnergyCoset
import HadwigerAndPlane.CapGreedy

set_option autoImplicit false

/-!
# The level law: a threshold chosen from the whole distribution of the directions

For a cap `A` of a finite ZMod 2-module `W` write `T_d = {a ∈ A | a + d ∈ A}` and `O` for the
outer points (`d ≠ 0`, `d ∉ A`).

* `six_mul_sum_range_sq`: `6 ∑_{τ ≤ M} τ² = M (M + 1) (2 M + 1)`.
* `exists_level_of_sum_lt` (level law, a count by layers): for `u : ι → ℕ` on a finset `R`,
  `4 ∑_R u + ∑_{τ ≤ M} τ² < 4 (M + 1) |R|` gives a level `τ ≤ M` with
  `R_τ = {i ∈ R | u i ≤ τ}` nonempty and `τ² ≤ 4 |R_τ|`. Otherwise every level has
  `4 |{i ∈ R | τ < u i}| + τ² ≥ 4 |R|`, and `∑_{τ ≤ M} |{i ∈ R | τ < u i}| ≤ ∑_R u`.
* `card_le_eight_mul_cm_of_level_sum`: a cap with `|W| = 8 r` and
  `4 (|A|² - |A|) + ∑_{τ ≤ M} τ² < 4 (M + 1) |O|` has `|W| ≤ 8 cm`: the directions of
  `O` with `|T_d| ≤ τ` run the greedy law `le_cm_of_directions` to `k = r`. With `M`
  near `2 √|O|` the condition reads `|A|² < (4/3) |O|^(3/2)` to leading order; one threshold
  (Markov) reads `|A|² < 2^(-1/2) |O|^(3/2)`.
* `level_sum_le_of_eight_mul_cm_lt`: a cap with `8 cm < |W| = 8 r` has
  `4 (M + 1) |O| ≤ 4 (|A|² - |A|) + ∑_{τ ≤ M} τ²` for every `M`.
* `card_le_eight_mul_cm_of_coset_level_sum`: the level law over the cosets of a subgroup
  `K`: with `q(δ) = ∑_{x ∈ X} min(|K|, σ(x) σ(x + δ))` and any `u` with
  `q(δ) ≤ u(δ) |K|` on a partial transversal `R` of cosets missing `S` and `K`,
  `4 ∑_R u + ∑_{τ ≤ M} τ² < 4 (M + 1) |R|` and `|V| = 8 r |K|` give `|V| ≤ 8 cm`.
* `card_outerPoints_add`: `|O| + |A| + 1 = |W|` when `0 ∉ A`.
* `two_pow_eighteen_le_eight_mul_cm_of_card_le`: every cap of a space of `2 ^ 18` points
  with at most `12886` points has `2 ^ 18 ≤ 8 cm` (the level law at `M = 997`).

No enumeration: one exchange of two finite sums, one case split per level, the choice of one
level.
-/

namespace HadwigerAndPlane

open Finset
open scoped Pointwise

/-- `6 ∑_{τ ≤ M} τ² = M (M + 1) (2 M + 1)`. -/
theorem six_mul_sum_range_sq (M : ℕ) :
    6 * ∑ τ ∈ range (M + 1), τ * τ = M * (M + 1) * (2 * M + 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-- Level law: `4 ∑_R u + ∑_{τ ≤ M} τ² < 4 (M + 1) |R|` gives a level `τ ≤ M` at which
`{i ∈ R | u i ≤ τ}` is nonempty and has at least `τ² / 4` elements. -/
theorem exists_level_of_sum_lt {ι : Type} (R : Finset ι) (u : ι → ℕ) (M : ℕ)
    (h : 4 * ∑ i ∈ R, u i + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card) :
    ∃ τ ≤ M, (R.filter fun i => u i ≤ τ).Nonempty ∧
      τ * τ ≤ 4 * (R.filter fun i => u i ≤ τ).card := by
  by_contra hno
  have hlev : ∀ τ ∈ range (M + 1),
      4 * R.card ≤ 4 * (R.filter fun i => τ < u i).card + τ * τ := by
    intro τ hτ
    have hτM : τ ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hτ)
    have hsplit := card_filter_add_card_filter_not (s := R) (fun i => u i ≤ τ)
    have hnot : (R.filter fun i => ¬ u i ≤ τ) = R.filter fun i => τ < u i :=
      filter_congr fun i _ => not_le
    rw [hnot] at hsplit
    rcases (R.filter fun i => u i ≤ τ).eq_empty_or_nonempty with he | hne
    · rw [he, card_empty] at hsplit
      omega
    · have hlt : 4 * (R.filter fun i => u i ≤ τ).card < τ * τ :=
        not_le.1 fun hle => hno ⟨τ, hτM, hne, hle⟩
      omega
  have hsum := sum_le_sum hlev
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at hsum
  have hswap : ∑ τ ∈ range (M + 1), (R.filter fun i => τ < u i).card ≤ ∑ i ∈ R, u i := by
    calc ∑ τ ∈ range (M + 1), (R.filter fun i => τ < u i).card
        = ∑ i ∈ R, ((range (M + 1)).filter fun τ => τ < u i).card := by
          simp only [card_filter]
          exact sum_comm
      _ ≤ ∑ i ∈ R, u i := sum_le_sum fun i _ => by
          calc ((range (M + 1)).filter fun τ => τ < u i).card
              ≤ (range (u i)).card :=
                card_le_card fun τ hτ => mem_range.2 (mem_filter.1 hτ).2
            _ = u i := card_range _
  have e : (M + 1) * (4 * R.card) = 4 * (M + 1) * R.card := by ring
  rw [e] at hsum
  linarith

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The level law for a cap: `|W| = 8 r` and
`4 (|A|² - |A|) + ∑_{τ ≤ M} τ² < 4 (M + 1) |O|` give `|W| ≤ 8 cm (capGraph A)`. -/
theorem card_le_eight_mul_cm_of_level_sum [Fintype W] [DecidableEq W] {A : Finset W}
    {r M : ℕ} (hcap : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) (hV : Fintype.card W = 8 * r)
    (h : 4 * (A.card * A.card - A.card) + ∑ τ ∈ range (M + 1), τ * τ <
      4 * (M + 1) * (outerPoints A).card) :
    Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph A) := by
  rw [← sum_card_outer_eq_of_cap hcap] at h
  obtain ⟨τ, -, hne, hτ⟩ := exists_level_of_sum_lt (outerPoints A)
    (fun d => (A.filter fun a => a + d ∈ A).card) M h
  have hk := le_cm_of_directions (S := A)
    (D := (outerPoints A).filter fun d => (A.filter fun a => a + d ∈ A).card ≤ τ)
    (B := τ * τ) (k := r)
    (fun d hd => mem_outerPoints.1 (mem_filter.1 hd).1) hne
    (fun d hd => Nat.mul_le_mul (mem_filter.1 hd).2 (mem_filter.1 hd).2)
    (by
      rw [hV]
      have h1 := Nat.mul_le_mul_left r hτ
      nlinarith)
  rw [hV]
  omega

/-- The class law of a witness: a cap with `8 cm < |W| = 8 r` has
`4 (M + 1) |O| ≤ 4 (|A|² - |A|) + ∑_{τ ≤ M} τ²` for every `M`. -/
theorem level_sum_le_of_eight_mul_cm_lt [Fintype W] [DecidableEq W] {A : Finset W} {r : ℕ}
    (hcap : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) (hV : Fintype.card W = 8 * r)
    (hcm : 8 * connectedMatchingNumber (capGraph A) < Fintype.card W) (M : ℕ) :
    4 * (M + 1) * (outerPoints A).card ≤
      4 * (A.card * A.card - A.card) + ∑ τ ∈ range (M + 1), τ * τ := by
  by_contra h
  exact absurd (card_le_eight_mul_cm_of_level_sum hcap hV (not_le.1 h)) (not_le.2 hcm)

/-- The level law over the cosets of a subgroup `K`: a partial transversal `R` of cosets
missing `S` and `K`, `∑_{x ∈ X} min(|K|, σ(x) σ(x + δ)) ≤ u(δ) |K|` on `R`,
`4 ∑_R u + ∑_{τ ≤ M} τ² < 4 (M + 1) |R|` and `|V| = 8 r |K|` give `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_coset_level_sum [Fintype W] [DecidableEq W]
    {S K X R : Finset W} {r M : ℕ} (u : W → ℕ) (hK0 : (0 : W) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hRK : ∀ δ ∈ R, δ ∉ K) (hRS : ∀ δ ∈ R, ∀ v ∈ K, δ + v ∉ S)
    (hu : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card) ≤ u δ * K.card)
    (h : 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card)
    (hV : Fintype.card W = 8 * r * K.card) :
    Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph S) := by
  obtain ⟨τ, -, hne, hτ⟩ := exists_level_of_sum_lt R u M h
  exact card_le_eight_mul_cm_of_coset_choice (R := R.filter fun δ => u δ ≤ τ) (τ := τ)
    hK0 hKadd hX hne (fun e he e' he' => htr e (mem_filter.1 he).1 e' (mem_filter.1 he').1)
    (fun δ hδ => hRK δ (mem_filter.1 hδ).1) (fun δ hδ => hRS δ (mem_filter.1 hδ).1)
    (fun δ hδ => (hu δ (mem_filter.1 hδ).1).trans
      (Nat.mul_le_mul_right _ (mem_filter.1 hδ).2)) hτ hV

omit [Module (ZMod 2) W] in
/-- The outer points, `A` and `0` fill `W`: `|O| + |A| + 1 = |W|` when `0 ∉ A`. -/
theorem card_outerPoints_add [Fintype W] [DecidableEq W] {A : Finset W} (h0 : (0 : W) ∉ A) :
    (outerPoints A).card + A.card + 1 = Fintype.card W := by
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset W))
    (fun x => x ≠ 0 ∧ x ∉ A)
  have hc : ((univ : Finset W).filter fun x => ¬ (x ≠ 0 ∧ x ∉ A)) = insert 0 A := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hx : x = 0 <;> simp [hx]
  rw [hc, card_insert_of_notMem h0, card_univ,
    show ((univ : Finset W).filter fun x => x ≠ 0 ∧ x ∉ A) = outerPoints A from rfl] at hsplit
  omega

/-- At `|W| = 2 ^ 18` every cap with at most `12886` points has
`2 ^ 18 ≤ 8 cm (capGraph A)`: the level law at `M = 997`. -/
theorem two_pow_eighteen_le_eight_mul_cm_of_card_le [Fintype W] {A : Finset W}
    (hW : Fintype.card W = 2 ^ 18) (hcap : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A)
    (hA : A.card ≤ 12886) :
    2 ^ 18 ≤ 8 * connectedMatchingNumber (capGraph A) := by
  classical
  have h0 : (0 : W) ∉ A := fun h => hcap 0 h 0 h (by rw [add_zero]; exact h)
  have hO := card_outerPoints_add h0
  rw [hW] at hO
  have hsq := six_mul_sum_range_sq 997
  have h1 : A.card * A.card ≤ 12886 * A.card := Nat.mul_le_mul_right _ hA
  rw [← hW]
  refine card_le_eight_mul_cm_of_level_sum (r := 2 ^ 15) (M := 997) hcap (by rw [hW]; norm_num) ?_
  generalize A.card * A.card = x at h1 ⊢
  generalize (∑ τ ∈ range (997 + 1), τ * τ) = s at hsq ⊢
  generalize (outerPoints A).card = o at hO ⊢
  norm_num at hsq hO ⊢
  omega

end HadwigerAndPlane
