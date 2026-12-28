import HadwigerAndPlane.CapLevelDirections

set_option autoImplicit false

/-!
# Coset levels against the level at `K = {0}`: the lift and the projection

For a cap `S` of a finite ZMod 2-module `V`, a subgroup `K` and `σ(y) = |{v ∈ K | y + v ∈ S}|`,
the profile of the coset level law `card_le_eight_mul_cm_of_coset_level_sum` is
`q(δ) = ∑_{x ∈ X} min(|K|, σ(x) σ(x + δ))`; write `T_d = {a ∈ S | a + d ∈ S}`.

* `sum_add_eq_sum_sum_of_transversal`, `card_add_eq_mul_of_transversal`: over a partial
  transversal `R` of `V / K`, `∑_{d ∈ R + K} f d = ∑_{δ ∈ R} ∑_{k ∈ K} f (δ + k)` and
  `|R + K| = |R| |K|`.
* `sum_card_filter_add_le_sum_mul` (class sums): for a cover `S ⊆ X + K`,
  `∑_{k ∈ K} |T_{δ + k}| ≤ ∑_{x ∈ X} σ(x) σ(x + δ)`.
* `level_sum_add_lt_of_coset_level_sum` (lift): class sums at most `u(δ) |K|` on `R` and
  `4 ∑_R u + ∑_{τ ≤ M} τ² < 4 (M + 1) |R|` give
  `4 ∑_{d ∈ R + K} |T_d| + ∑_{τ ≤ M} τ² < 4 (M + 1) |R + K|`: the class average keeps the
  total and divides the count by `|K|`, so the level inequality of `u` is a level inequality
  of `|T_d|` at the same `M`.
* `add_subset_outerPoints`: `R + K` lies in the outer points when the cosets of `R` miss `S`
  and `K`.
* `level_sum_add_lt_of_coset_level_sum_of_light`: when `σ(x) σ(x + δ) ≤ |K|` for `x ∈ X` and
  `δ ∈ R`, the premise of the coset level law is a level inequality at `K = {0}` over the outer
  points `R + K` at the same `M`.
* `sum_card_filter_meets_le`, `card_le_eight_mul_cm_of_projection_level` (projection): each
  coset pair contributes at most `|K|` to `q`, and `4 |X|² + ∑_{τ ≤ M} τ² < 4 (M + 1) |R|` with
  `|V| = 8 r |K|` gives `|V| ≤ 8 cm`.
* `projection_level_le_of_eight_mul_cm_lt`: a set with `8 cm < |V| = 8 r |K|` has
  `4 (M + 1) |R| ≤ 4 |X|² + ∑_{τ ≤ M} τ²` for every cover `X`, every such `R` and every `M`.

No enumeration: exchanges of finite sums, one injection per coset, the choice of one level.
-/

namespace HadwigerAndPlane

open Finset
open scoped Pointwise

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Over a partial transversal `R` of `V / K`,
`∑_{d ∈ R + K} f d = ∑_{δ ∈ R} ∑_{k ∈ K} f (δ + k)`. -/
theorem sum_add_eq_sum_sum_of_transversal [DecidableEq V] {R K : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (f : V → ℕ) :
    ∑ d ∈ R + K, f d = ∑ δ ∈ R, ∑ k ∈ K, f (δ + k) := by
  have hinj : Set.InjOn (fun p : V × V => p.1 + p.2) (R ×ˢ K : Finset (V × V)) := by
    intro p hp p' hp' h
    simp only [mem_coe, mem_product] at hp hp'
    have h1 : p.1 + p.2 = p'.1 + p'.2 := h
    have h' : p.1 + p'.1 = p.2 + p'.2 := add_eq_add_swap_zmod_two h1
    have he : p.1 = p'.1 := htr _ hp.1 _ hp'.1 (by rw [h']; exact hKadd _ hp.2 _ hp'.2)
    rw [he] at h1
    exact Prod.ext he (add_left_cancel h1)
  rw [add_def, sum_image hinj, sum_product]

/-- Over a partial transversal `R` of `V / K`, `|R + K| = |R| |K|`. -/
theorem card_add_eq_mul_of_transversal [DecidableEq V] {R K : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e') :
    (R + K).card = R.card * K.card := by
  have h := sum_add_eq_sum_sum_of_transversal hKadd htr (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  exact h

/-- Class sums: for a cover `S ⊆ X + K`,
`∑_{k ∈ K} |T_{δ + k}| ≤ ∑_{x ∈ X} σ(x) σ(x + δ)`. -/
theorem sum_card_filter_add_le_sum_mul [DecidableEq V] {S K X : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K) (δ : V) :
    ∑ k ∈ K, (S.filter fun a => a + (δ + k) ∈ S).card ≤
      ∑ x ∈ X, (K.filter fun v => x + v ∈ S).card * (K.filter fun v => x + δ + v ∈ S).card := by
  calc ∑ k ∈ K, (S.filter fun a => a + (δ + k) ∈ S).card
      = ∑ a ∈ S, (K.filter fun k => a + (δ + k) ∈ S).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ a ∈ S, ∑ x ∈ X.filter (fun x => a + x ∈ K),
          (K.filter fun v => x + δ + v ∈ S).card := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨x, hx, v, hv, rfl⟩ := mem_add.1 (hX ha)
        have hxm : x ∈ X.filter (fun y => x + v + y ∈ K) := by
          refine mem_filter.2 ⟨hx, ?_⟩
          rwa [show x + v + x = v + (x + x) by abel, add_self_zmod_two, add_zero]
        refine le_trans (le_of_eq ?_)
          (single_le_sum (f := fun y => (K.filter fun w => y + δ + w ∈ S).card)
            (fun _ _ => Nat.zero_le _) hxm)
        show _ = (K.filter fun w => x + δ + w ∈ S).card
        rw [← card_filter_add_add_eq hKadd hv (x + δ)]
        congr 1
        exact filter_congr fun k _ => by rw [show x + v + (δ + k) = x + δ + v + k by abel]
    _ = ∑ x ∈ X, ∑ a ∈ S.filter (fun a => a + x ∈ K),
          (K.filter fun v => x + δ + v ∈ S).card := by
        simp only [sum_filter]
        exact sum_comm
    _ = ∑ x ∈ X, (K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + δ + v ∈ S).card := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_const, smul_eq_mul]
        congr 1
        refine card_bij (fun a _ => a + x) (fun a ha => ?_) (fun a _ b _ h => add_right_cancel h)
          (fun v hv => ⟨x + v, ?_, ?_⟩)
        · obtain ⟨haS, hax⟩ := mem_filter.1 ha
          refine mem_filter.2 ⟨hax, ?_⟩
          rwa [show x + (a + x) = a + (x + x) by abel, add_self_zmod_two, add_zero]
        · obtain ⟨hvK, hvS⟩ := mem_filter.1 hv
          refine mem_filter.2 ⟨hvS, ?_⟩
          rwa [show x + v + x = v + (x + x) by abel, add_self_zmod_two, add_zero]
        · show x + v + x = v
          rw [show x + v + x = v + (x + x) by abel, add_self_zmod_two, add_zero]

/-- Lift of a coset level: class sums `∑_{k ∈ K} |T_{δ + k}| ≤ u(δ) |K|` on a partial
transversal `R` and `4 ∑_R u + ∑_{τ ≤ M} τ² < 4 (M + 1) |R|` give
`4 ∑_{d ∈ R + K} |T_d| + ∑_{τ ≤ M} τ² < 4 (M + 1) |R + K|`. -/
theorem level_sum_add_lt_of_coset_level_sum [DecidableEq V] {S K R : Finset V} {M : ℕ}
    (u : V → ℕ) (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hu : ∀ δ ∈ R, ∑ k ∈ K, (S.filter fun a => a + (δ + k) ∈ S).card ≤ u δ * K.card)
    (h : 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card) :
    4 * ∑ d ∈ R + K, (S.filter fun a => a + d ∈ S).card + ∑ τ ∈ range (M + 1), τ * τ <
      4 * (M + 1) * (R + K).card := by
  have hKpos : 0 < K.card := card_pos.2 ⟨0, hK0⟩
  rw [sum_add_eq_sum_sum_of_transversal hKadd htr, card_add_eq_mul_of_transversal hKadd htr]
  have hT : ∑ δ ∈ R, ∑ k ∈ K, (S.filter fun a => a + (δ + k) ∈ S).card ≤
      (∑ δ ∈ R, u δ) * K.card := by
    rw [sum_mul]
    exact sum_le_sum hu
  have h2 := Nat.mul_lt_mul_of_pos_right h hKpos
  have h3 : ∑ τ ∈ range (M + 1), τ * τ ≤ (∑ τ ∈ range (M + 1), τ * τ) * K.card :=
    Nat.le_mul_of_pos_right _ hKpos
  nlinarith

omit [Module (ZMod 2) V] in
/-- `R + K` lies in the outer points when every point of every coset `δ + K` of `R` is
nonzero and outside `S`. -/
theorem add_subset_outerPoints_of_ne [Fintype V] [DecidableEq V] {S K R : Finset V}
    (hR0 : ∀ δ ∈ R, ∀ v ∈ K, δ + v ≠ 0) (hRS : ∀ δ ∈ R, ∀ v ∈ K, δ + v ∉ S) :
    R + K ⊆ outerPoints S := by
  intro d hd
  obtain ⟨δ, hδ, v, hv, rfl⟩ := mem_add.1 hd
  exact mem_outerPoints.2 ⟨hR0 δ hδ v hv, hRS δ hδ v hv⟩

/-- `R + K` lies in the outer points when the cosets of `R` miss `S` and `K`. -/
theorem add_subset_outerPoints [Fintype V] [DecidableEq V] {S K R : Finset V}
    (hRK : ∀ δ ∈ R, δ ∉ K) (hRS : ∀ δ ∈ R, ∀ v ∈ K, δ + v ∉ S) :
    R + K ⊆ outerPoints S := by
  refine add_subset_outerPoints_of_ne (fun δ hδ v hv h0 => hRK δ hδ ?_) hRS
  have e : δ = v := by
    calc δ = δ + v + v := by rw [add_assoc, add_self_zmod_two, add_zero]
      _ = v := by rw [h0, zero_add]
  rw [e]
  exact hv

/-- On light pairs a coset level is a level at `K = {0}`: if `σ(x) σ(x + δ) ≤ |K|` for `x ∈ X`
and `δ ∈ R`, the premise of `card_le_eight_mul_cm_of_coset_level_sum` gives the level
inequality of `|T_d|` over the outer points `R + K` at the same `M`. -/
theorem level_sum_add_lt_of_coset_level_sum_of_light [Fintype V] [DecidableEq V]
    {S K X R : Finset V} {M : ℕ} (u : V → ℕ) (hK0 : (0 : V) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hRK : ∀ δ ∈ R, δ ∉ K) (hRS : ∀ δ ∈ R, ∀ v ∈ K, δ + v ∉ S)
    (hlight : ∀ δ ∈ R, ∀ x ∈ X, (K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card ≤ K.card)
    (hu : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
      (K.filter fun v => x + δ + v ∈ S).card) ≤ u δ * K.card)
    (h : 4 * ∑ δ ∈ R, u δ + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card) :
    R + K ⊆ outerPoints S ∧
      4 * ∑ d ∈ R + K, (S.filter fun a => a + d ∈ S).card + ∑ τ ∈ range (M + 1), τ * τ <
        4 * (M + 1) * (R + K).card := by
  refine ⟨add_subset_outerPoints hRK hRS,
    level_sum_add_lt_of_coset_level_sum u hK0 hKadd htr (fun δ hδ => ?_) h⟩
  refine (sum_card_filter_add_le_sum_mul hKadd hX δ).trans (le_trans (le_of_eq ?_) (hu δ hδ))
  exact sum_congr rfl fun x hx => (min_eq_right (hlight δ hδ x hx)).symm

/-- For a cover `S ⊆ X + K` and a partial transversal `R` of `V / K`, the pairs `(δ, x)` with
`δ ∈ R`, `x ∈ X` and `x + δ + K` meeting `S` number at most `|X|²`. -/
theorem sum_card_filter_meets_le [DecidableEq V] {S K X R : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e') :
    ∑ δ ∈ R, (X.filter fun x => ∃ v ∈ K, x + δ + v ∈ S).card ≤ X.card * X.card := by
  have hswap : ∑ δ ∈ R, (X.filter fun x => ∃ v ∈ K, x + δ + v ∈ S).card =
      ∑ x ∈ X, (R.filter fun δ => ∃ v ∈ K, x + δ + v ∈ S).card := by
    simp only [card_filter]
    exact sum_comm
  rw [hswap]
  calc ∑ x ∈ X, (R.filter fun δ => ∃ v ∈ K, x + δ + v ∈ S).card
      ≤ ∑ _x ∈ X, X.card := by
        refine sum_le_sum fun x _ => ?_
        have hch : ∀ δ ∈ R.filter (fun δ => ∃ v ∈ K, x + δ + v ∈ S),
            ∃ y ∈ X, x + δ + y ∈ K := by
          intro δ hδ
          obtain ⟨-, v, hv, hvS⟩ := mem_filter.1 hδ
          obtain ⟨y, hy, w, hw, hyw⟩ := mem_add.1 (hX hvS)
          refine ⟨y, hy, ?_⟩
          rw [add_eq_add_swap_zmod_two hyw.symm]
          exact hKadd v hv w hw
        have : Nonempty V := ⟨0⟩
        choose! g hgX hgK using hch
        refine card_le_card_of_injOn g (fun δ hδ => hgX δ hδ) ?_
        intro δ hδ δ' hδ' hgg
        have hδR := (mem_filter.1 hδ).1
        have hδR' := (mem_filter.1 hδ').1
        have h1 := hKadd _ (hgK δ hδ) _ (hgK δ' hδ')
        have hgg' : g δ = g δ' := hgg
        rw [hgg'] at h1
        rw [show x + δ + g δ' + (x + δ' + g δ') = δ + δ' + ((x + x) + (g δ' + g δ')) by abel,
          add_self_zmod_two, add_self_zmod_two, add_zero, add_zero] at h1
        exact htr δ hδR δ' hδR' h1
    _ = X.card * X.card := by rw [sum_const, smul_eq_mul]

/-- Projection level law: `S ⊆ X + K`, a partial transversal `R` of cosets missing `S` and `K`,
`4 |X|² + ∑_{τ ≤ M} τ² < 4 (M + 1) |R|` and `|V| = 8 r |K|` give `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_projection_level [Fintype V] [DecidableEq V]
    {S K X R : Finset V} {r M : ℕ} (hK0 : (0 : V) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hRK : ∀ δ ∈ R, δ ∉ K) (hRS : ∀ δ ∈ R, ∀ v ∈ K, δ + v ∉ S)
    (h : 4 * (X.card * X.card) + ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card)
    (hV : Fintype.card V = 8 * r * K.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  refine card_le_eight_mul_cm_of_coset_level_sum (M := M)
    (fun δ => (X.filter fun x => ∃ v ∈ K, x + δ + v ∈ S).card) hK0 hKadd hX htr hRK hRS
    (fun δ _ => ?_) ?_ hV
  · calc ∑ x ∈ X, min K.card ((K.filter fun v => x + v ∈ S).card *
          (K.filter fun v => x + δ + v ∈ S).card)
        ≤ ∑ x ∈ X, if (∃ v ∈ K, x + δ + v ∈ S) then K.card else 0 := by
          refine sum_le_sum fun x _ => ?_
          split_ifs with hx
          · exact min_le_left _ _
          · have h0 : (K.filter fun v => x + δ + v ∈ S).card = 0 :=
              card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv hvS => hx ⟨v, hv, hvS⟩)
            rw [h0, mul_zero]
            exact min_le_right _ _
      _ = (X.filter fun x => ∃ v ∈ K, x + δ + v ∈ S).card * K.card := by
          rw [← sum_filter, sum_const, smul_eq_mul]
  · have hs := Nat.mul_le_mul_left 4 (sum_card_filter_meets_le (S := S) hKadd hX htr)
    change 4 * ∑ δ ∈ R, (X.filter fun x => ∃ v ∈ K, x + δ + v ∈ S).card +
      ∑ τ ∈ range (M + 1), τ * τ < 4 * (M + 1) * R.card
    omega

/-- The class law of a witness at every scale: a set with `8 cm < |V| = 8 r |K|` has
`4 (M + 1) |R| ≤ 4 |X|² + ∑_{τ ≤ M} τ²` for every cover `X`, every partial transversal `R` of
cosets missing `S` and `K`, and every `M`. -/
theorem projection_level_le_of_eight_mul_cm_lt [Fintype V] [DecidableEq V]
    {S K X R : Finset V} {r : ℕ} (hK0 : (0 : V) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hRK : ∀ δ ∈ R, δ ∉ K) (hRS : ∀ δ ∈ R, ∀ v ∈ K, δ + v ∉ S)
    (hV : Fintype.card V = 8 * r * K.card)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V) (M : ℕ) :
    4 * (M + 1) * R.card ≤ 4 * (X.card * X.card) + ∑ τ ∈ range (M + 1), τ * τ := by
  by_contra h
  exact absurd (card_le_eight_mul_cm_of_projection_level hK0 hKadd hX htr hRK hRS
    (not_le.1 h) hV) (not_le.2 hcm)

end HadwigerAndPlane
