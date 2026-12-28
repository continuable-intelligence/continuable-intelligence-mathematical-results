import HadwigerAndPlane.CapCosetExcess

set_option autoImplicit false

/-!
# The pair energy of a coset level

For a set `S` of a finite ZMod 2-module `V`, a subgroup `K`, a cover `S ⊆ X + K` and
`σ(y) = |{v ∈ K | y + v ∈ S}|`, the heavy excess of the class `δ + K` is
`e(δ) = ∑_{x ∈ X} (σ(x) σ(x + δ) - |K|)` (truncated subtraction). A pair with `σ(x) ≤ 1` or
`σ(x + δ) ≤ 1` carries no excess, so the excess is bounded by the pair energy
`∑_{x ∈ X} (σ(x)² - σ(x))`, which for a partial transversal `X` is at most
`∑_{k ∈ K, k ≠ 0} |T_k|` with `T_k = {a ∈ S | a + k ∈ S}`: the term `T_0 = S` of
`four_mul_card_mul_excess_le_sq` drops out.

* `mul_tsub_le_mul_tsub_mul_tsub`: `a, b ≤ k` give `k (a b - k) ≤ (a² - a) (b² - b)`.
* `sum_comp_card_filter_add_le`: `f 0 = 0` and a partial transversal `R` give
  `∑_{δ ∈ R} f (σ(x + δ)) ≤ ∑_{y ∈ X} f (σ(y))`.
* `card_mul_sum_excess_le_sq_pair`: `|K| ∑_R e ≤ (∑_{x ∈ X} (σ(x)² - σ(x)))²`.
* `pair_energy_gt_of_coset_level_sum_of_level_le`: if `R + K` has no level at `K = {0}` at
  `M`, a coset level at `(K, X, R, M)` has `|K| (|K| - 1) ∑_{τ ≤ M} τ² < 4 (∑_X (σ² - σ))²`.
* `level_sum_add_lt_of_pair_energy_le`: `4 (∑_X (σ² - σ))² ≤ |K| (|K| - 1) ∑_{τ ≤ M} τ²` and
  a coset level give a level of `|T_d|` over `R + K` at the same `M`.
* `card_mul_card_filter_eq_sum`: `σ(x)² = ∑_{k ∈ K} |{v ∈ K | x + v ∈ S, x + v + k ∈ S}|`.
* `sum_pair_le_sum_card_filter`: for a partial transversal `X`,
  `∑_{x ∈ X} (σ(x)² - σ(x)) ≤ ∑_{k ∈ K, k ≠ 0} |T_k|`.
* `sum_range_sq_lt_of_coset_level_of_card_filter_le`: `|T_k| ≤ B` for `k ∈ K`, `k ≠ 0`, no
  level on `R + K` at `M` and a coset level give `|K| ∑_{τ ≤ M} τ² < 4 (|K| - 1) B²`.
* `level_sum_add_lt_of_card_filter_le`: `4 (|K| - 1) B² ≤ |K| ∑_{τ ≤ M} τ²` and a coset level
  give a level of `|T_d|` over `R + K` at the same `M`.
* `level_sum_le_of_le_of_four_mul_card_le`: `t ≤ u` on `R` and `4 |R| ≤ t²` give
  `4 (M + 1) |R| ≤ 4 ∑_R u + ∑_{τ ≤ M} τ²` for every `M` (no level at any `M`).

No enumeration: one case split per pair, exchanges of finite sums, one injection per point.
-/

namespace HadwigerAndPlane

open Finset
open scoped Pointwise

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

omit [AddCommGroup V] [Module (ZMod 2) V] in
/-- `a, b ≤ k` give `k (a b - k) ≤ (a² - a) (b² - b)` (truncated subtraction): a factor at
most `1` gives `a b ≤ k`, otherwise `4 k (a b - k) ≤ (a b)² ≤ 4 (a² - a) (b² - b)`. -/
theorem mul_tsub_le_mul_tsub_mul_tsub {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    k * (a * b - k) ≤ (a * a - a) * (b * b - b) := by
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · have hab : a * b ≤ k := by
      interval_cases a <;> omega
    rw [Nat.sub_eq_zero_of_le hab, mul_zero]
    exact Nat.zero_le _
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · have hab : a * b ≤ k := by
      interval_cases b <;> omega
    rw [Nat.sub_eq_zero_of_le hab, mul_zero]
    exact Nat.zero_le _
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb2
  have hc : (2 + c) * (2 + c) - (2 + c) = (2 + c) * (1 + c) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
    ring
  have hd : (2 + d) * (2 + d) - (2 + d) = (2 + d) * (1 + d) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
    ring
  rw [hc, hd]
  have h1 : (2 + c) * (2 + c) ≤ 2 * ((2 + c) * (1 + c)) := by nlinarith
  have h2 : (2 + d) * (2 + d) ≤ 2 * ((2 + d) * (1 + d)) := by nlinarith
  have hsq : (2 + c) * (2 + d) * ((2 + c) * (2 + d)) ≤
      4 * ((2 + c) * (1 + c) * ((2 + d) * (1 + d))) := by
    calc (2 + c) * (2 + d) * ((2 + c) * (2 + d))
        = ((2 + c) * (2 + c)) * ((2 + d) * (2 + d)) := by ring
      _ ≤ (2 * ((2 + c) * (1 + c))) * (2 * ((2 + d) * (1 + d))) := Nat.mul_le_mul h1 h2
      _ = 4 * ((2 + c) * (1 + c) * ((2 + d) * (1 + d))) := by ring
  have h5 : 4 * (k * ((2 + c) * (2 + d) - k)) ≤
      4 * ((2 + c) * (1 + c) * ((2 + d) * (1 + d))) := by
    calc 4 * (k * ((2 + c) * (2 + d) - k)) = 4 * k * ((2 + c) * (2 + d) - k) := by ring
      _ ≤ (2 + c) * (2 + d) * ((2 + c) * (2 + d)) := four_mul_mul_tsub_le_sq _ _
      _ ≤ _ := hsq
  exact Nat.le_of_mul_le_mul_left h5 (by norm_num)

/-- For a cover `S ⊆ X + K`, a partial transversal `R` of `V / K` and `f 0 = 0`,
`∑_{δ ∈ R} f (σ(x + δ)) ≤ ∑_{y ∈ X} f (σ(y))`: the classes `x + δ + K` that meet `S` inject
into `X` and `σ` is constant on each class. -/
theorem sum_comp_card_filter_add_le [DecidableEq V] {S K X R : Finset V} (f : ℕ → ℕ)
    (hf : f 0 = 0) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e') (x : V) :
    ∑ δ ∈ R, f (K.filter fun v => x + δ + v ∈ S).card ≤
      ∑ y ∈ X, f (K.filter fun v => y + v ∈ S).card := by
  rw [← sum_filter_add_sum_filter_not R (fun δ => ∃ v ∈ K, x + δ + v ∈ S)]
  have hzero : ∑ δ ∈ R.filter (fun δ => ¬ ∃ v ∈ K, x + δ + v ∈ S),
      f (K.filter fun v => x + δ + v ∈ S).card = 0 := by
    refine sum_eq_zero fun δ hδ => ?_
    have h0 : (K.filter fun v => x + δ + v ∈ S).card = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv hvS => (mem_filter.1 hδ).2 ⟨v, hv, hvS⟩)
    rw [h0, hf]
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
  calc ∑ δ ∈ R.filter (fun δ => ∃ v ∈ K, x + δ + v ∈ S), f (K.filter fun v => x + δ + v ∈ S).card
      = ∑ δ ∈ R.filter (fun δ => ∃ v ∈ K, x + δ + v ∈ S), f (K.filter fun v => g δ + v ∈ S).card :=
        sum_congr rfl fun δ hδ => by rw [hval δ hδ]
    _ = ∑ y ∈ (R.filter (fun δ => ∃ v ∈ K, x + δ + v ∈ S)).image g,
          f (K.filter fun v => y + v ∈ S).card :=
        (sum_image (f := fun y => f (K.filter fun v => y + v ∈ S).card) hinj).symm
    _ ≤ ∑ y ∈ X, f (K.filter fun v => y + v ∈ S).card :=
        sum_le_sum_of_subset (image_subset_iff.2 fun δ hδ => hgX δ hδ)

/-- Pair energy bound of the excess: for a cover `S ⊆ X + K` and a partial transversal `R`,
`|K| ∑_R e ≤ (∑_{x ∈ X} (σ(x)² - σ(x)))²`. -/
theorem card_mul_sum_excess_le_sq_pair [DecidableEq V] {S K X R : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e') :
    K.card * ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card - K.card) ≤
      (∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
        (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card)) *
        ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card) := by
  calc K.card * ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
        (K.filter fun v => x + δ + v ∈ S).card - K.card)
      = ∑ δ ∈ R, ∑ x ∈ X, K.card * ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + δ + v ∈ S).card - K.card) := by
        simp only [mul_sum]
    _ ≤ ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card) *
          ((K.filter fun v => x + δ + v ∈ S).card *
            (K.filter fun v => x + δ + v ∈ S).card - (K.filter fun v => x + δ + v ∈ S).card) :=
        sum_le_sum fun δ _ => sum_le_sum fun x _ =>
          mul_tsub_le_mul_tsub_mul_tsub (card_filter_le _ _) (card_filter_le _ _)
    _ = ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card) *
          ∑ δ ∈ R, ((K.filter fun v => x + δ + v ∈ S).card *
            (K.filter fun v => x + δ + v ∈ S).card - (K.filter fun v => x + δ + v ∈ S).card) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
    _ ≤ ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card) *
          ∑ y ∈ X, ((K.filter fun v => y + v ∈ S).card *
            (K.filter fun v => y + v ∈ S).card - (K.filter fun v => y + v ∈ S).card) :=
        sum_le_sum fun x _ => Nat.mul_le_mul_left _
          (sum_comp_card_filter_add_le (fun a => a * a - a) (by simp) hKadd hX htr x)
    _ = _ := by rw [sum_mul]

/-- The pair energy law: if `R + K` carries no level at `K = {0}` at `M`, a coset level at
`(K, X, R, M)` has `|K| (|K| - 1) ∑_{τ ≤ M} τ² < 4 (∑_{x ∈ X} (σ(x)² - σ(x)))²`. -/
theorem pair_energy_gt_of_coset_level_sum_of_level_le [DecidableEq V] {S K X R : Finset V}
    {M : ℕ} (u : V → ℕ) (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hX : S ⊆ X + K) (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hno : 4 * (M + 1) * (R + K).card ≤
      4 * ∑ d ∈ R + K, (S.filter fun a => a + d ∈ S).card + ∑ τ ∈ range (M + 1), τ * τ)
    (hu : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card) ≤ u δ * K.card)
    (h : 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card) :
    K.card * (K.card - 1) * ∑ τ ∈ range (M + 1), τ * τ <
      4 * ((∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
        (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card)) *
        ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card)) := by
  have hKpos : 0 < K.card := card_pos.2 ⟨0, hK0⟩
  have h1 := excess_gt_of_coset_level_sum_of_level_le u hK0 hKadd hX htr hno hu h
  have h2 := card_mul_sum_excess_le_sq_pair (S := S) (R := R) hKadd hX htr
  have h3 := Nat.mul_lt_mul_of_pos_left h1 hKpos
  generalize ∑ δ ∈ R, ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
    (K.filter fun v => x + δ + v ∈ S).card - K.card) = E at h2 h3
  generalize ∑ τ ∈ range (M + 1), τ * τ = Q at h3 ⊢
  generalize (∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
    (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card)) *
    ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card) = P at h2 ⊢
  calc K.card * (K.card - 1) * Q = K.card * ((K.card - 1) * Q) := mul_assoc _ _ _
    _ < K.card * (4 * E) := h3
    _ = 4 * (K.card * E) := by ring
    _ ≤ 4 * P := Nat.mul_le_mul_left 4 h2

/-- The no law in pair energy form: `4 (∑_X (σ² - σ))² ≤ |K| (|K| - 1) ∑_{τ ≤ M} τ²` and a coset
level at `(K, X, R, M)` give a level of `|T_d|` over `R + K` at the same `M`. -/
theorem level_sum_add_lt_of_pair_energy_le [DecidableEq V] {S K X R : Finset V} {M : ℕ}
    (u : V → ℕ) (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hE : 4 * ((∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
        (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card)) *
        ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card)) ≤
      K.card * (K.card - 1) * ∑ τ ∈ range (M + 1), τ * τ)
    (hu : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card) ≤ u δ * K.card)
    (h : 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card) :
    4 * ∑ d ∈ R + K, (S.filter fun a => a + d ∈ S).card + ∑ τ ∈ range (M + 1), τ * τ <
      4 * (M + 1) * (R + K).card := by
  by_contra hno
  exact absurd hE (not_le.2 (pair_energy_gt_of_coset_level_sum_of_level_le u hK0 hKadd hX htr
    (not_lt.1 hno) hu h))

/-- `σ(x)² = ∑_{k ∈ K} |{v ∈ K | x + v ∈ S, x + v + k ∈ S}|`. -/
theorem card_mul_card_filter_eq_sum [DecidableEq V] {S K : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (x : V) :
    (K.filter fun v => x + v ∈ S).card * (K.filter fun v => x + v ∈ S).card =
      ∑ k ∈ K, (K.filter fun v => x + v ∈ S ∧ x + v + k ∈ S).card := by
  calc (K.filter fun v => x + v ∈ S).card * (K.filter fun v => x + v ∈ S).card
      = ∑ v ∈ K.filter (fun v => x + v ∈ S), (K.filter fun v => x + v ∈ S).card := by
        rw [sum_const, smul_eq_mul]
    _ = ∑ v ∈ K.filter (fun v => x + v ∈ S), (K.filter fun k => x + v + k ∈ S).card :=
        sum_congr rfl fun v hv => (card_filter_add_add_eq hKadd (mem_filter.1 hv).1 x).symm
    _ = ∑ k ∈ K, ((K.filter fun v => x + v ∈ S).filter fun v => x + v + k ∈ S).card := by
        simp only [card_filter]
        exact sum_comm
    _ = ∑ k ∈ K, (K.filter fun v => x + v ∈ S ∧ x + v + k ∈ S).card :=
        sum_congr rfl fun k _ => by rw [filter_filter]

/-- For a partial transversal `X` of `V / K`,
`∑_{x ∈ X} (σ(x)² - σ(x)) ≤ ∑_{k ∈ K, k ≠ 0} |T_k|` with `T_k = {a ∈ S | a + k ∈ S}`. -/
theorem sum_pair_le_sum_card_filter [DecidableEq V] {S K X : Finset V} (hK0 : (0 : V) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (htrX : ∀ x ∈ X, ∀ x' ∈ X, x + x' ∈ K → x = x') :
    ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card) ≤
      ∑ k ∈ K.erase 0, (S.filter fun a => a + k ∈ S).card := by
  have hpt : ∀ x, ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card) =
      ∑ k ∈ K.erase 0, (K.filter fun v => x + v ∈ S ∧ x + v + k ∈ S).card := by
    intro x
    rw [card_mul_card_filter_eq_sum hKadd x, ← add_sum_erase K _ hK0]
    have h0 : (K.filter fun v => x + v ∈ S ∧ x + v + 0 ∈ S) = K.filter fun v => x + v ∈ S :=
      filter_congr fun v _ => by rw [add_zero, and_self]
    rw [h0, Nat.add_sub_cancel_left]
  rw [sum_congr rfl fun x _ => hpt x, sum_comm]
  refine sum_le_sum fun k _ => ?_
  calc ∑ x ∈ X, (K.filter fun v => x + v ∈ S ∧ x + v + k ∈ S).card
      = ((X ×ˢ K).filter fun p => p.1 + p.2 ∈ S ∧ p.1 + p.2 + k ∈ S).card := by
        rw [card_filter, sum_product]
        simp only [card_filter]
    _ ≤ (S.filter fun a => a + k ∈ S).card := by
        refine card_le_card_of_injOn (fun p => p.1 + p.2) ?_ ?_
        · intro p hp
          exact mem_filter.2 (mem_filter.1 (mem_coe.1 hp)).2
        · intro p hp q hq hpq
          have hp' := mem_filter.1 (mem_coe.1 hp)
          have hq' := mem_filter.1 (mem_coe.1 hq)
          have hpXK := mem_product.1 hp'.1
          have hqXK := mem_product.1 hq'.1
          have hpq' : p.1 + p.2 = q.1 + q.2 := hpq
          have h1 : p.1 = q.1 := htrX p.1 hpXK.1 q.1 hqXK.1
            (by rw [add_eq_add_swap_zmod_two hpq']; exact hKadd _ hpXK.2 _ hqXK.2)
          have h2 : p.2 = q.2 := by
            rw [h1] at hpq'
            exact add_left_cancel hpq'
          exact Prod.ext h1 h2

/-- The no law at small `T`: for a transversal cover `X`, `|T_k| ≤ B` for every `k ∈ K`,
`k ≠ 0`, no level on `R + K` at `M` and a coset level at `(K, X, R, M)` give
`|K| ∑_{τ ≤ M} τ² < 4 (|K| - 1) B²`. -/
theorem sum_range_sq_lt_of_coset_level_of_card_filter_le [DecidableEq V]
    {S K X R : Finset V} {M B : ℕ} (u : V → ℕ) (hK0 : (0 : V) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htrX : ∀ x ∈ X, ∀ x' ∈ X, x + x' ∈ K → x = x')
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hB : ∀ k ∈ K, k ≠ 0 → (S.filter fun a => a + k ∈ S).card ≤ B)
    (hno : 4 * (M + 1) * (R + K).card ≤
      4 * ∑ d ∈ R + K, (S.filter fun a => a + d ∈ S).card + ∑ τ ∈ range (M + 1), τ * τ)
    (hu : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card) ≤ u δ * K.card)
    (h : 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card) :
    K.card * ∑ τ ∈ range (M + 1), τ * τ < 4 * (K.card - 1) * (B * B) := by
  have h1 := pair_energy_gt_of_coset_level_sum_of_level_le u hK0 hKadd hX htr hno hu h
  have h2 := sum_pair_le_sum_card_filter (S := S) hK0 hKadd htrX
  have h3 : ∑ k ∈ K.erase 0, (S.filter fun a => a + k ∈ S).card ≤ (K.card - 1) * B := by
    calc ∑ k ∈ K.erase 0, (S.filter fun a => a + k ∈ S).card ≤ ∑ _k ∈ K.erase 0, B :=
          sum_le_sum fun k hk => hB k (mem_erase.1 hk).2 (mem_erase.1 hk).1
      _ = (K.card - 1) * B := by rw [sum_const, card_erase_of_mem hK0, smul_eq_mul]
  generalize ∑ x ∈ X, ((K.filter fun v => x + v ∈ S).card *
    (K.filter fun v => x + v ∈ S).card - (K.filter fun v => x + v ∈ S).card) = E at h1 h2
  generalize ∑ k ∈ K.erase 0, (S.filter fun a => a + k ∈ S).card = F at h2 h3
  generalize ∑ τ ∈ range (M + 1), τ * τ = Q at h1 ⊢
  generalize K.card - 1 = j at h1 h3 ⊢
  have hE : E ≤ j * B := h2.trans h3
  have h4 : 4 * (E * E) ≤ 4 * ((j * B) * (j * B)) :=
    Nat.mul_le_mul_left 4 (Nat.mul_le_mul hE hE)
  have h5 : j * (K.card * Q) < j * (4 * j * (B * B)) := by
    calc j * (K.card * Q) = K.card * j * Q := by ring
      _ < 4 * (E * E) := h1
      _ ≤ 4 * ((j * B) * (j * B)) := h4
      _ = j * (4 * j * (B * B)) := by ring
  exact lt_of_mul_lt_mul_left h5 (Nat.zero_le _)

/-- The no law in `T` form: for a transversal cover `X` with `|T_k| ≤ B` for every `k ∈ K`,
`k ≠ 0`, `4 (|K| - 1) B² ≤ |K| ∑_{τ ≤ M} τ²` and a coset level at `(K, X, R, M)` give a level
of `|T_d|` over `R + K` at the same `M`. -/
theorem level_sum_add_lt_of_card_filter_le [DecidableEq V] {S K X R : Finset V} {M B : ℕ}
    (u : V → ℕ) (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htrX : ∀ x ∈ X, ∀ x' ∈ X, x + x' ∈ K → x = x')
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hB : ∀ k ∈ K, k ≠ 0 → (S.filter fun a => a + k ∈ S).card ≤ B)
    (hBM : 4 * (K.card - 1) * (B * B) ≤ K.card * ∑ τ ∈ range (M + 1), τ * τ)
    (hu : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card) ≤ u δ * K.card)
    (h : 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card) :
    4 * ∑ d ∈ R + K, (S.filter fun a => a + d ∈ S).card + ∑ τ ∈ range (M + 1), τ * τ <
      4 * (M + 1) * (R + K).card := by
  by_contra hno
  exact absurd hBM (not_le.2 (sum_range_sq_lt_of_coset_level_of_card_filter_le u hK0 hKadd hX
    htrX htr hB (not_lt.1 hno) hu h))

omit [AddCommGroup V] [Module (ZMod 2) V] in
/-- A level-free criterion: `t ≤ u` on `R` and `4 |R| ≤ t²` give
`4 (M + 1) |R| ≤ 4 ∑_R u + ∑_{τ ≤ M} τ²` for every `M`: below `t` the values pay the level,
above it the layers `τ ≥ t` do. -/
theorem level_sum_le_of_le_of_four_mul_card_le {ι : Type} (R : Finset ι) (u : ι → ℕ) {t : ℕ}
    (ht : ∀ i ∈ R, t ≤ u i) (hR : 4 * R.card ≤ t * t) (M : ℕ) :
    4 * (M + 1) * R.card ≤ 4 * ∑ i ∈ R, u i + ∑ τ ∈ range (M + 1), τ * τ := by
  have hsum : R.card * t ≤ ∑ i ∈ R, u i := by
    calc R.card * t = ∑ _i ∈ R, t := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ R, u i := sum_le_sum ht
  rcases Nat.lt_or_ge M t with hMt | hMt
  · have h1 : (M + 1) * R.card ≤ t * R.card := Nat.mul_le_mul_right _ hMt
    generalize ∑ i ∈ R, u i = U at hsum ⊢
    generalize ∑ τ ∈ range (M + 1), τ * τ = Q
    nlinarith
  · have hIco : ∑ _τ ∈ Ico t (M + 1), t * t ≤ ∑ τ ∈ range (M + 1), τ * τ := by
      calc ∑ _τ ∈ Ico t (M + 1), t * t ≤ ∑ τ ∈ Ico t (M + 1), τ * τ :=
            sum_le_sum fun τ hτ => Nat.mul_le_mul (mem_Ico.1 hτ).1 (mem_Ico.1 hτ).1
        _ ≤ ∑ τ ∈ range (M + 1), τ * τ :=
            sum_le_sum_of_subset fun τ hτ => mem_range.2 (mem_Ico.1 hτ).2
    rw [sum_const, Nat.card_Ico, smul_eq_mul] at hIco
    have h2 : (M + 1 - t) * (4 * R.card) ≤ (M + 1 - t) * (t * t) := Nat.mul_le_mul_left _ hR
    obtain ⟨A, hA⟩ : ∃ A, M + 1 = t + A := ⟨M + 1 - t, by omega⟩
    have hA' : M + 1 - t = A := by omega
    rw [hA'] at hIco h2
    generalize ∑ i ∈ R, u i = U at hsum ⊢
    generalize ∑ τ ∈ range (M + 1), τ * τ = Q at hIco ⊢
    rw [hA]
    nlinarith

end HadwigerAndPlane
