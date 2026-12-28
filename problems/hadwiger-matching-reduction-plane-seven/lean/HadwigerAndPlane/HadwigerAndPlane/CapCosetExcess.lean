import HadwigerAndPlane.CapCosetLevelLift

set_option autoImplicit false

/-!
# The heavy excess of a coset level

For a set `S` of a finite ZMod 2-module `V`, a subgroup `K`, a cover `S ⊆ X + K` and
`σ(y) = |{v ∈ K | y + v ∈ S}|`, the profile of the coset level law is
`q(δ) = ∑_{x ∈ X} min(|K|, σ(x) σ(x + δ))`; write `T_d = {a ∈ S | a + d ∈ S}` and
`e(δ) = ∑_{x ∈ X} (σ(x) σ(x + δ) - |K|)` (truncated subtraction) for the heavy excess of the class
`δ + K`.

* `sum_mul_eq_sum_min_add_sum_excess`: `∑_{x ∈ X} σ(x) σ(x + δ) = q(δ) + e(δ)`.
* `level_sum_add_lt_of_excess_le` (excess lift): class sums at most `q`, `q(δ) ≤ u(δ) |K|`,
  `4 ∑_R u + ∑_{τ ≤ M} τ² < 4 (M + 1) |R|` and `4 ∑_R e ≤ (|K| - 1) ∑_{τ ≤ M} τ²` give
  `4 ∑_{d ∈ R + K} |T_d| + ∑_{τ ≤ M} τ² < 4 (M + 1) |R + K|`: the averaging margin
  `(|K| - 1) ∑_{τ ≤ M} τ²` absorbs the excess. Light pairs are the case `e = 0`.
* `excess_gt_of_coset_level_sum_of_level_le`: if `R + K` has no level at `K = {0}` at `M`, a
  coset level at `(K, X, R, M)` has `(|K| - 1) ∑_{τ ≤ M} τ² < 4 ∑_R e`.
* `four_mul_card_mul_excess_le_sq`: `4 |K| ∑_R e ≤ (∑_{x ∈ X} σ(x)²)²` for a partial
  transversal `R`.
* `energy_gt_of_coset_level_sum_of_level_le`: in the same situation
  `|K| (|K| - 1) ∑_{τ ≤ M} τ² < (∑_{x ∈ X} σ(x)²)²`.
* `coset_level_le_of_eight_mul_cm_lt`: a set with `8 cm < |V| = 8 r |K|` has
  `4 (M + 1) |R| ≤ 4 ∑_R u + ∑_{τ ≤ M} τ²` for every `u` above the profile and every `M`.

No enumeration: exchanges of finite sums, one injection per point of `X`, one square inequality.
-/

namespace HadwigerAndPlane

open Finset
open scoped Pointwise

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

omit [Module (ZMod 2) V] in
/-- The class sum splits at the cut `|K|`: `∑_{x ∈ X} σ(x) σ(x + δ)` is
`∑_{x ∈ X} min(|K|, σ(x) σ(x + δ)) + ∑_{x ∈ X} (σ(x) σ(x + δ) - |K|)`. -/
theorem sum_mul_eq_sum_min_add_sum_excess [DecidableEq V] (S K X : Finset V) (δ : V) :
    ∑ x ∈ X, (K.filter fun v => x + v ∈ S).card * (K.filter fun v => x + δ + v ∈ S).card =
      ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
        (K.filter fun v => x + δ + v ∈ S).card) +
      ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
        (K.filter fun v => x + δ + v ∈ S).card - K.card) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  generalize (K.filter fun v => x + v ∈ S).card * (K.filter fun v => x + δ + v ∈ S).card = a
  omega

/-- Class sums against the profile and the excess: for a cover `S ⊆ X + K`,
`∑_{k ∈ K} |T_{δ + k}| ≤ q(δ) + e(δ)`. -/
theorem sum_card_filter_add_le_sum_min_add_excess [DecidableEq V] {S K X : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K) (δ : V) :
    ∑ k ∈ K, (S.filter fun a => a + (δ + k) ∈ S).card ≤
      ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
        (K.filter fun v => x + δ + v ∈ S).card) +
      ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
        (K.filter fun v => x + δ + v ∈ S).card - K.card) := by
  rw [← sum_mul_eq_sum_min_add_sum_excess]
  exact sum_card_filter_add_le_sum_mul hKadd hX δ

/-- Excess lift: a coset level whose heavy excess stays within the averaging margin,
`4 ∑_R e ≤ (|K| - 1) ∑_{τ ≤ M} τ²`, is a level of `|T_d|` over `R + K` at the same `M`. -/
theorem level_sum_add_lt_of_excess_le [DecidableEq V] {S K X R : Finset V} {M : ℕ}
    (u : V → ℕ) (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hu : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card) ≤ u δ * K.card)
    (hexc : 4 * ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card - K.card) ≤
        (K.card - 1) * ∑ τ ∈ range (M + 1), τ * τ)
    (h : 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card) :
    4 * ∑ d ∈ R + K, (S.filter fun a => a + d ∈ S).card + ∑ τ ∈ range (M + 1), τ * τ <
      4 * (M + 1) * (R + K).card := by
  have hKpos : 0 < K.card := card_pos.2 ⟨0, hK0⟩
  rw [sum_add_eq_sum_sum_of_transversal hKadd htr, card_add_eq_mul_of_transversal hKadd htr]
  have hT : ∑ δ ∈ R, ∑ k ∈ K, (S.filter fun a => a + (δ + k) ∈ S).card ≤
      (∑ δ ∈ R, u δ) * K.card + ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
        (K.filter fun v => x + δ + v ∈ S).card - K.card) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun δ hδ =>
      (sum_card_filter_add_le_sum_min_add_excess hKadd hX δ).trans
        (Nat.add_le_add_right (hu δ hδ) _)
  have h2 := Nat.mul_lt_mul_of_pos_right h hKpos
  have key : (K.card - 1) * ∑ τ ∈ range (M + 1), τ * τ + ∑ τ ∈ range (M + 1), τ * τ =
      K.card * ∑ τ ∈ range (M + 1), τ * τ := by
    have hk1 : K.card - 1 + 1 = K.card := by omega
    rw [← add_one_mul, hk1]
  generalize ∑ δ ∈ R, ∑ k ∈ K, (S.filter fun a => a + (δ + k) ∈ S).card = T at hT ⊢
  generalize ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
    (K.filter fun v => x + δ + v ∈ S).card - K.card) = E at hT hexc
  generalize ∑ τ ∈ range (M + 1), τ * τ = B at hexc h2 key ⊢
  generalize ∑ δ ∈ R, u δ = A at hT h2
  generalize K.card - 1 = j at hexc key
  nlinarith

/-- The excess lift with the outer points: cosets of `R` missing `S` and `K` and the premise of
`card_le_eight_mul_cm_of_coset_level_sum` with `4 ∑_R e ≤ (|K| - 1) ∑_{τ ≤ M} τ²` give a level at
`K = {0}` over the outer points `R + K` at the same `M`. -/
theorem level_sum_add_lt_of_coset_level_sum_of_excess [Fintype V] [DecidableEq V]
    {S K X R : Finset V} {M : ℕ} (u : V → ℕ) (hK0 : (0 : V) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hRK : ∀ δ ∈ R, δ ∉ K) (hRS : ∀ δ ∈ R, ∀ v ∈ K, δ + v ∉ S)
    (hu : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card) ≤ u δ * K.card)
    (hexc : 4 * ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card - K.card) ≤
        (K.card - 1) * ∑ τ ∈ range (M + 1), τ * τ)
    (h : 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card) :
    R + K ⊆ outerPoints S ∧
      4 * ∑ d ∈ R + K, (S.filter fun a => a + d ∈ S).card + ∑ τ ∈ range (M + 1), τ * τ <
        4 * (M + 1) * (R + K).card :=
  ⟨add_subset_outerPoints hRK hRS, level_sum_add_lt_of_excess_le u hK0 hKadd hX htr hu hexc h⟩

/-- The gain of a coset level is heavy excess: if `R + K` carries no level at `K = {0}` at `M`,
`4 (M + 1) |R + K| ≤ 4 ∑_{d ∈ R + K} |T_d| + ∑_{τ ≤ M} τ²`, a coset level at `(K, X, R, M)` has
`(|K| - 1) ∑_{τ ≤ M} τ² < 4 ∑_R e`. -/
theorem excess_gt_of_coset_level_sum_of_level_le [DecidableEq V] {S K X R : Finset V} {M : ℕ}
    (u : V → ℕ) (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hno : 4 * (M + 1) * (R + K).card ≤
      4 * ∑ d ∈ R + K, (S.filter fun a => a + d ∈ S).card + ∑ τ ∈ range (M + 1), τ * τ)
    (hu : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card) ≤ u δ * K.card)
    (h : 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card) :
    (K.card - 1) * ∑ τ ∈ range (M + 1), τ * τ <
      4 * ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
        (K.filter fun v => x + δ + v ∈ S).card - K.card) := by
  by_contra hle
  exact absurd (level_sum_add_lt_of_excess_le u hK0 hKadd hX htr hu (not_lt.1 hle) h)
    (not_lt.2 hno)

/-- `4 k (a - k) ≤ a²` (truncated subtraction). -/
theorem four_mul_mul_tsub_le_sq (k a : ℕ) : 4 * k * (a - k) ≤ a * a := by
  rcases le_total a k with hak | hka
  · rw [Nat.sub_eq_zero_of_le hak, mul_zero]
    exact Nat.zero_le _
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hka
    rw [Nat.add_sub_cancel_left]
    zify
    nlinarith [sq_nonneg ((k : ℤ) - c)]

/-- For a cover `S ⊆ X + K` and a partial transversal `R` of `V / K`,
`∑_{δ ∈ R} σ(x + δ)² ≤ ∑_{y ∈ X} σ(y)²`: the classes `x + δ + K` that meet `S` inject into `X`
and `σ` is constant on each class. -/
theorem sum_sq_add_le_sum_sq [DecidableEq V] {S K X R : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e') (x : V) :
    ∑ δ ∈ R, (K.filter fun v => x + δ + v ∈ S).card * (K.filter fun v => x + δ + v ∈ S).card ≤
      ∑ y ∈ X, (K.filter fun v => y + v ∈ S).card * (K.filter fun v => y + v ∈ S).card := by
  rw [← sum_filter_add_sum_filter_not R (fun δ => ∃ v ∈ K, x + δ + v ∈ S)]
  have hzero : ∑ δ ∈ R.filter (fun δ => ¬ ∃ v ∈ K, x + δ + v ∈ S),
      (K.filter fun v => x + δ + v ∈ S).card * (K.filter fun v => x + δ + v ∈ S).card = 0 := by
    refine sum_eq_zero fun δ hδ => ?_
    have h0 : (K.filter fun v => x + δ + v ∈ S).card = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv hvS => (mem_filter.1 hδ).2 ⟨v, hv, hvS⟩)
    rw [h0, zero_mul]
  rw [hzero, add_zero]
  have hch : ∀ δ ∈ R.filter (fun δ => ∃ v ∈ K, x + δ + v ∈ S), ∃ y ∈ X, x + δ + y ∈ K := by
    intro δ hδ
    obtain ⟨-, v, hv, hvS⟩ := mem_filter.1 hδ
    obtain ⟨y, hy, w, hw, hyw⟩ := mem_add.1 (hX hvS)
    refine ⟨y, hy, ?_⟩
    rw [add_eq_add_swap_zmod_two hyw.symm]
    exact hKadd v hv w hw
  have : Nonempty V := ⟨0⟩
  choose! g hgX hgK using hch
  have hinj : Set.InjOn g (R.filter (fun δ => ∃ v ∈ K, x + δ + v ∈ S) : Set V) := by
    intro δ hδ δ' hδ' hgg
    have hδR := (mem_filter.1 hδ).1
    have hδR' := (mem_filter.1 hδ').1
    have h1 := hKadd _ (hgK δ hδ) _ (hgK δ' hδ')
    have hgg' : g δ = g δ' := hgg
    rw [hgg'] at h1
    rw [show x + δ + g δ' + (x + δ' + g δ') = δ + δ' + ((x + x) + (g δ' + g δ')) by abel,
      add_self_zmod_two, add_self_zmod_two, add_zero, add_zero] at h1
    exact htr δ hδR δ' hδR' h1
  have hval : ∀ δ ∈ R.filter (fun δ => ∃ v ∈ K, x + δ + v ∈ S),
      (K.filter fun v => x + δ + v ∈ S).card = (K.filter fun v => g δ + v ∈ S).card := by
    intro δ hδ
    have hc := card_filter_add_add_eq (S := S) hKadd (hgK δ hδ) (x + δ)
    have e : x + δ + (x + δ + g δ) = g δ := by rw [← add_assoc, add_self_zmod_two, zero_add]
    rw [e] at hc
    exact hc.symm
  calc ∑ δ ∈ R.filter (fun δ => ∃ v ∈ K, x + δ + v ∈ S),
        (K.filter fun v => x + δ + v ∈ S).card * (K.filter fun v => x + δ + v ∈ S).card
      = ∑ δ ∈ R.filter (fun δ => ∃ v ∈ K, x + δ + v ∈ S),
          (K.filter fun v => g δ + v ∈ S).card * (K.filter fun v => g δ + v ∈ S).card :=
        sum_congr rfl fun δ hδ => by rw [hval δ hδ]
    _ = ∑ y ∈ (R.filter (fun δ => ∃ v ∈ K, x + δ + v ∈ S)).image g,
          (K.filter fun v => y + v ∈ S).card * (K.filter fun v => y + v ∈ S).card :=
        (sum_image (f := fun y =>
          (K.filter fun v => y + v ∈ S).card * (K.filter fun v => y + v ∈ S).card) hinj).symm
    _ ≤ ∑ y ∈ X, (K.filter fun v => y + v ∈ S).card * (K.filter fun v => y + v ∈ S).card :=
        sum_le_sum_of_subset (image_subset_iff.2 fun δ hδ => hgX δ hδ)

/-- Energy bound of the excess: for a cover `S ⊆ X + K` and a partial transversal `R`,
`4 |K| ∑_R e ≤ (∑_{x ∈ X} σ(x)²)²`. -/
theorem four_mul_card_mul_excess_le_sq [DecidableEq V] {S K X R : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e') :
    4 * K.card * ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card - K.card) ≤
      (∑ x ∈ X, (K.filter fun v => x + v ∈ S).card * (K.filter fun v => x + v ∈ S).card) *
        ∑ x ∈ X, (K.filter fun v => x + v ∈ S).card * (K.filter fun v => x + v ∈ S).card := by
  calc 4 * K.card * ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
        (K.filter fun v => x + δ + v ∈ S).card - K.card)
      = ∑ δ ∈ R, ∑ x ∈ X, 4 * K.card * ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + δ + v ∈ S).card - K.card) := by
        simp only [mul_sum]
    _ ≤ ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + δ + v ∈ S).card) * ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + δ + v ∈ S).card) :=
        sum_le_sum fun δ _ => sum_le_sum fun x _ => four_mul_mul_tsub_le_sq _ _
    _ = ∑ x ∈ X, (K.filter fun v => x + v ∈ S).card * (K.filter fun v => x + v ∈ S).card *
          ∑ δ ∈ R, (K.filter fun v => x + δ + v ∈ S).card *
            (K.filter fun v => x + δ + v ∈ S).card := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun δ _ => ?_
        ring
    _ ≤ ∑ x ∈ X, (K.filter fun v => x + v ∈ S).card * (K.filter fun v => x + v ∈ S).card *
          ∑ y ∈ X, (K.filter fun v => y + v ∈ S).card * (K.filter fun v => y + v ∈ S).card :=
        sum_le_sum fun x _ => Nat.mul_le_mul_left _ (sum_sq_add_le_sum_sq hKadd hX htr x)
    _ = _ := by rw [sum_mul]

/-- The subgroup energy law: if `R + K` carries no level at `K = {0}` at `M`, a coset level at
`(K, X, R, M)` has `|K| (|K| - 1) ∑_{τ ≤ M} τ² < (∑_{x ∈ X} σ(x)²)²`. -/
theorem energy_gt_of_coset_level_sum_of_level_le [DecidableEq V] {S K X R : Finset V} {M : ℕ}
    (u : V → ℕ) (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hno : 4 * (M + 1) * (R + K).card ≤
      4 * ∑ d ∈ R + K, (S.filter fun a => a + d ∈ S).card + ∑ τ ∈ range (M + 1), τ * τ)
    (hu : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card) ≤ u δ * K.card)
    (h : 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card) :
    K.card * (K.card - 1) * ∑ τ ∈ range (M + 1), τ * τ <
      (∑ x ∈ X, (K.filter fun v => x + v ∈ S).card * (K.filter fun v => x + v ∈ S).card) *
        ∑ x ∈ X, (K.filter fun v => x + v ∈ S).card * (K.filter fun v => x + v ∈ S).card := by
  have hKpos : 0 < K.card := card_pos.2 ⟨0, hK0⟩
  have h1 := excess_gt_of_coset_level_sum_of_level_le u hK0 hKadd hX htr hno hu h
  have h2 := four_mul_card_mul_excess_le_sq (S := S) (R := R) hKadd hX htr
  have h3 := Nat.mul_lt_mul_of_pos_left h1 hKpos
  calc K.card * (K.card - 1) * ∑ τ ∈ range (M + 1), τ * τ
      = K.card * ((K.card - 1) * ∑ τ ∈ range (M + 1), τ * τ) := mul_assoc _ _ _
    _ < K.card * (4 * ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + δ + v ∈ S).card - K.card)) := h3
    _ = 4 * K.card * ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + δ + v ∈ S).card - K.card) := by ring
    _ ≤ _ := h2

/-- A witness has no coset level: a set with `8 cm < |V| = 8 r |K|` has
`4 (M + 1) |R| ≤ 4 ∑_R u + ∑_{τ ≤ M} τ²` for every cover `X`, every partial transversal `R` of
cosets missing `S` and `K`, every `u` with `q(δ) ≤ u(δ) |K|` on `R` and every `M`. -/
theorem coset_level_le_of_eight_mul_cm_lt [Fintype V] [DecidableEq V]
    {S K X R : Finset V} {r : ℕ} (u : V → ℕ) (hK0 : (0 : V) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hRK : ∀ δ ∈ R, δ ∉ K) (hRS : ∀ δ ∈ R, ∀ v ∈ K, δ + v ∉ S)
    (hu : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card) ≤ u δ * K.card)
    (hV : Fintype.card V = 8 * r * K.card)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V) (M : ℕ) :
    4 * (M + 1) * R.card ≤ 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ := by
  by_contra hlt
  exact absurd (card_le_eight_mul_cm_of_coset_level_sum (M := M) u hK0 hKadd hX htr hRK hRS hu
    (not_le.1 hlt) hV) (not_le.2 hcm)

end HadwigerAndPlane
