import HadwigerAndPlane.CapLiftDefect
import HadwigerAndPlane.CapPointGraph

set_option autoImplicit false

/-!
# The defect of a lifted matching through the image of the set

For a ZMod 2-module `V`, `S : Finset V` and a surjective additive `π : V → W` with kernel `N`,
let `S₁ ⊆ W`, `E = {s ∈ S | π s ≠ 0, π s ∉ S₁}` and let `M` be a touching matching of
`capGraph S₁` with pair labels `e = {a e, b e}` and touching labels `v e f ∈ e`, `w e f ∈ f`.
The defect of `CapLiftDefect` is `Φ(E) = ∑_e |E_(a e + b e)| + ∑_(e ≠ f) |E_(v e f + w e f)|`.

* `sum_mul_sumMult` (multiplicity form): `Φ(E) = ∑_x |E_x| mult_M(x)`, with `mult_M(x)`
  (`sumMult`) the number of pair sums and touching sums equal to `x`; `defect_eq_zero_iff`:
  `Φ(E) = 0` iff `mult_M` vanishes on `π(E)`.
* `defect_eq_zero_iff_notMem_image`: `Φ(E) = 0` iff every pair sum and every touching sum lies
  off `π(S)`.
* `card_le_cm_image_add_defect` (deletion against the image): `|M| ≤ cm (capGraph (π S)) + Φ(E)`;
  `card_ker_mul_cm_image_le`: `|N| cm (capGraph (π S)) ≤ cm (capGraph S)`, so the defect law
  factors through the image of `S`.
* `card_le_eight_mul_cm_image_add_defect`, `eight_mul_cm_image_lt`: under `CapBound j`,
  `|W| ≤ 8 cm (capGraph (π S)) + 8 Φ(E)`; `8 cm (capGraph S) < |V|` gives
  `8 cm (capGraph (π S)) < |W|` for every quotient.
* `card_le_cm_image_of_sumMult_eq_zero`: `mult_M = 0` on a set `R` holding `π(E)` gives
  `|M| ≤ cm (capGraph (π S))`, whatever `R` is.
* `card_mul_cm_base_le`, `card_le_eight_mul_cm_of_base`, `card_le_eight_mul_cm_of_base_coset`:
  a set of `W × U` with first coordinates in `X` has `|U| cm (capGraph X) ≤ cm (capGraph S)`;
  a coset family of `capGraph X` with `|W| ≤ 8 |K|` gives `|W × U| ≤ 8 cm (capGraph S)`.
* `nineImage`: the image of `nineCap` under the first projection carries the triple
  `e₁, e₄, e₁ + e₄` and has `2 ≤ cm`, so the base law gives `|V| ≤ 8 cm (capGraph nineCap)`.

Regrouping by fibres, one deletion, the zero-fibre law, and `decide` on the one fixed set
`nineCap` and its image.
-/

namespace HadwigerAndPlane

open Finset

section Mult

/-- The multiplicity of `x` among the pair sums `a e + b e` (`e ∈ M`) and the touching sums
`v e f + w e f` (`e ≠ f` in `M`). -/
def sumMult {W ι : Type} [AddCommGroup W] [DecidableEq W] [DecidableEq ι] (M : Finset ι)
    (a b : ι → W) (v w : ι → ι → W) (x : W) : ℕ :=
  (M.filter fun e => a e + b e = x).card +
    ∑ e ∈ M, ((M.erase e).filter fun f => v e f + w e f = x).card

/-- Regrouping by fibres: `∑_(i ∈ s) g (σ i) = ∑_x g x |{i ∈ s | σ i = x}|`. -/
theorem sum_comp_eq_sum_mul_card {W ι : Type} [Fintype W] [DecidableEq W] (s : Finset ι)
    (σ : ι → W) (g : W → ℕ) :
    ∑ i ∈ s, g (σ i) = ∑ x, g x * (s.filter fun i => σ i = x).card := by
  calc ∑ i ∈ s, g (σ i) = ∑ x, ∑ i ∈ s with σ i = x, g (σ i) :=
        (sum_fiberwise s σ fun i => g (σ i)).symm
    _ = ∑ x, g x * (s.filter fun i => σ i = x).card := by
      refine sum_congr rfl fun x _ => ?_
      calc ∑ i ∈ s with σ i = x, g (σ i) = ∑ i ∈ s with σ i = x, g x :=
            sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
        _ = g x * (s.filter fun i => σ i = x).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Multiplicity form: the masses over the pair sums and over the touching sums add up to
`∑_x g x mult_M(x)`. -/
theorem sum_mul_sumMult {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
    [DecidableEq ι] (g : W → ℕ) (M : Finset ι) (a b : ι → W) (v w : ι → ι → W) :
    ∑ e ∈ M, g (a e + b e) + ∑ e ∈ M, ∑ f ∈ M.erase e, g (v e f + w e f) =
      ∑ x, g x * sumMult M a b v w x := by
  have h1 : ∑ e ∈ M, g (a e + b e) = ∑ x, g x * (M.filter fun e => a e + b e = x).card :=
    sum_comp_eq_sum_mul_card M (fun e => a e + b e) g
  have h2 : ∑ e ∈ M, ∑ f ∈ M.erase e, g (v e f + w e f) =
      ∑ x, g x * ∑ e ∈ M, ((M.erase e).filter fun f => v e f + w e f = x).card := by
    calc ∑ e ∈ M, ∑ f ∈ M.erase e, g (v e f + w e f)
        = ∑ e ∈ M, ∑ x, g x * ((M.erase e).filter fun f => v e f + w e f = x).card :=
          sum_congr rfl fun e _ =>
            sum_comp_eq_sum_mul_card (M.erase e) (fun f => v e f + w e f) g
      _ = ∑ x, ∑ e ∈ M, g x * ((M.erase e).filter fun f => v e f + w e f = x).card := sum_comm
      _ = ∑ x, g x * ∑ e ∈ M, ((M.erase e).filter fun f => v e f + w e f = x).card :=
          sum_congr rfl fun x _ => by rw [mul_sum]
  rw [h1, h2, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sumMult, mul_add]

/-- A sum of products over a finite type vanishes iff the second factor vanishes wherever the
first does not. -/
theorem sum_mul_eq_zero_iff {W : Type} [Fintype W] (g m : W → ℕ) :
    ∑ x, g x * m x = 0 ↔ ∀ x, g x ≠ 0 → m x = 0 := by
  rw [sum_eq_zero_iff]
  refine ⟨fun h x hx => (mul_eq_zero.1 (h x (mem_univ x))).resolve_left hx, fun h x _ => ?_⟩
  by_cases hx : g x = 0
  · rw [hx, zero_mul]
  · rw [h x hx, mul_zero]

/-- The defect vanishes iff the multiplicity vanishes at the image of every point of `E`. -/
theorem defect_eq_zero_iff {V W ι : Type} [AddCommGroup V] [AddCommGroup W] [Finite W]
    [DecidableEq W] [DecidableEq ι] (π : V →+ W) (E : Finset V) (M : Finset ι)
    (a b : ι → W) (v w : ι → ι → W) :
    ∑ e ∈ M, (E.filter fun s => π s = a e + b e).card +
        ∑ e ∈ M, ∑ f ∈ M.erase e, (E.filter fun s => π s = v e f + w e f).card = 0 ↔
      ∀ s ∈ E, sumMult M a b v w (π s) = 0 := by
  have := Fintype.ofFinite W
  have key : ∑ e ∈ M, (E.filter fun s => π s = a e + b e).card +
        ∑ e ∈ M, ∑ f ∈ M.erase e, (E.filter fun s => π s = v e f + w e f).card =
      ∑ x, (E.filter fun s => π s = x).card * sumMult M a b v w x :=
    sum_mul_sumMult (fun x => (E.filter fun s => π s = x).card) M a b v w
  rw [key, sum_mul_eq_zero_iff]
  refine ⟨fun h s hs => h (π s) (card_ne_zero.2 ⟨s, mem_filter.2 ⟨hs, rfl⟩⟩), fun h x hx => ?_⟩
  obtain ⟨s, hs⟩ := card_ne_zero.1 hx
  obtain ⟨hsE, rfl⟩ := mem_filter.1 hs
  exact h s hsE

end Mult

section Image

/-- Deletion by weights: `|M| ≤ |{e ∈ M | t e = 0}| + ∑_e t e`. -/
theorem card_le_card_filter_add_sum {ι : Type} (M : Finset ι) (t : ι → ℕ) :
    M.card ≤ (M.filter fun e => t e = 0).card + ∑ e ∈ M, t e := by
  have h1 := card_filter_add_card_filter_not (s := M) (fun e => t e = 0)
  have h2 : (M.filter fun e => ¬ t e = 0).card ≤ ∑ e ∈ M, t e := by
    calc (M.filter fun e => ¬ t e = 0).card = ∑ e ∈ M.filter (fun e => ¬ t e = 0), 1 :=
          card_eq_sum_ones _
      _ ≤ ∑ e ∈ M.filter (fun e => ¬ t e = 0), t e :=
          sum_le_sum fun e he => Nat.one_le_iff_ne_zero.2 (mem_filter.1 he).2
      _ ≤ ∑ e ∈ M, t e :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  omega

/-- The labels of a touching matching of `capGraph S₁`: `a e ≠ b e`, `a e + b e ≠ 0` and
`a e + b e ∉ S₁`. -/
theorem labels_of_touchingMatching {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [DecidableEq W] {S1 : Finset W} {M : Finset (Finset W)}
    (hM : IsTouchingMatching (capGraph S1) M) (a b : Finset W → W)
    (hab : ∀ e ∈ M, e = {a e, b e}) :
    ∀ e ∈ M, a e ≠ b e ∧ a e + b e ≠ 0 ∧ a e + b e ∉ S1 := by
  intro e he
  have hc := (hM.1 e he).2
  have h2 := (hM.1 e he).1
  rw [hab e he] at hc h2
  have hne : a e ≠ b e := fun h => by
    rw [h, pair_eq_singleton, card_singleton] at h2
    omega
  rw [coe_pair] at hc
  have hadj := SimpleGraph.isClique_pair.1 hc hne
  exact ⟨hne, fun h => hne (eq_of_add_eq_zero_of_two h), (capGraph_adj.1 hadj).2⟩

/-- Deletion with weights: a weight `g` that vanishes at a nonzero point off `S₁` only when the
point is off `T` gives `|M| ≤ cm (capGraph T) + ∑_e g (a e + b e) + ∑_(e ≠ f) g (v e f + w e f)`. -/
theorem card_le_cm_add_of_weights {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    [DecidableEq W] {S1 T : Finset W} {M : Finset (Finset W)}
    (hM : IsTouchingMatching (capGraph S1) M) (a b : Finset W → W)
    (hab : ∀ e ∈ M, e = {a e, b e}) (v w : Finset W → Finset W → W)
    (hvw : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      v e f ∈ e ∧ w e f ∈ f ∧ (capGraph S1).Adj (v e f) (w e f))
    (g : W → ℕ) (hg : ∀ x : W, x ≠ 0 → x ∉ S1 → g x = 0 → x ∉ T) :
    M.card ≤ connectedMatchingNumber (capGraph T) +
      (∑ e ∈ M, g (a e + b e) + ∑ e ∈ M, ∑ f ∈ M.erase e, g (v e f + w e f)) := by
  have hedge := labels_of_touchingMatching hM a b hab
  have key := card_le_card_filter_add_sum M fun e =>
    g (a e + b e) + ∑ f ∈ M.erase e, g (v e f + w e f)
  rw [sum_add_distrib] at key
  refine key.trans (Nat.add_le_add_right (card_le_connectedMatchingNumber_of_family _
    (fun e => e) (fun e he => (hM.1 e (mem_filter.1 he).1).1) (fun e he => ?_)
    (fun e he f hf hef => hM.2.1 e (mem_filter.1 he).1 f (mem_filter.1 hf).1 hef)
    (fun e he f hf hef => ?_)) _)
  · obtain ⟨heM, h0⟩ := mem_filter.1 he
    obtain ⟨hne, hs0, hs1⟩ := hedge e heM
    show (capGraph T).IsClique (e : Set W)
    rw [hab e heM, coe_pair]
    exact SimpleGraph.isClique_pair.2 fun _ => capGraph_adj.2 ⟨hne, hg _ hs0 hs1 (by omega)⟩
  · obtain ⟨heM, h0⟩ := mem_filter.1 he
    have hfM := (mem_filter.1 hf).1
    obtain ⟨hv, hw, hadj⟩ := hvw e heM f hfM hef
    obtain ⟨hne, hS1⟩ := capGraph_adj.1 hadj
    have hle : g (v e f + w e f) ≤ ∑ f' ∈ M.erase e, g (v e f' + w e f') :=
      single_le_sum (f := fun f' => g (v e f' + w e f')) (fun _ _ => Nat.zero_le _)
        (mem_erase.2 ⟨Ne.symm hef, hfM⟩)
    exact ⟨v e f, hv, w e f, hw, capGraph_adj.2
      ⟨hne, hg _ (fun h => hne (eq_of_add_eq_zero_of_two h)) hS1 (by omega)⟩⟩

/-- The defect fibre over a nonzero point off `S₁` is empty iff the point lies off `π(S)`. -/
theorem card_defect_fibre_eq_zero_iff {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [DecidableEq W] (π : V →+ W) (S : Finset V) (S1 : Finset W) {x : W} (hx0 : x ≠ 0)
    (hx1 : x ∉ S1) :
    ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter fun s => π s = x).card = 0 ↔
      x ∉ S.image π := by
  rw [card_filter_defect_eq π S S1 hx0 hx1, card_eq_zero, filter_eq_empty_iff, mem_image]
  exact ⟨fun h ⟨_, hs, hsx⟩ => h hs hsx, fun h s hs hsx => h ⟨s, hs, hsx⟩⟩

/-- Deletion against the image: `|M| ≤ cm (capGraph (π S)) + Φ(E)` for every touching matching
of `capGraph S₁` with its labels. -/
theorem card_le_cm_image_add_defect {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) W] [Finite W] [DecidableEq W] (π : V →+ W) {S : Finset V}
    {S1 : Finset W} {M : Finset (Finset W)} (hM : IsTouchingMatching (capGraph S1) M)
    (a b : Finset W → W) (hab : ∀ e ∈ M, e = {a e, b e}) (v w : Finset W → Finset W → W)
    (hvw : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      v e f ∈ e ∧ w e f ∈ f ∧ (capGraph S1).Adj (v e f) (w e f)) :
    M.card ≤ connectedMatchingNumber (capGraph (S.image π)) +
      (∑ e ∈ M, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
          fun s => π s = a e + b e).card +
        ∑ e ∈ M, ∑ f ∈ M.erase e, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
          fun s => π s = v e f + w e f).card) :=
  card_le_cm_add_of_weights hM a b hab v w hvw
    (fun x => ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter fun s => π s = x).card)
    fun _ hx0 hx1 h => (card_defect_fibre_eq_zero_iff π S S1 hx0 hx1).1 h

/-- The defect vanishes iff every pair sum and every touching sum lies off `π(S)`. -/
theorem defect_eq_zero_iff_notMem_image {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) W] [DecidableEq W] (π : V →+ W) {S : Finset V} {S1 : Finset W}
    {M : Finset (Finset W)} (hM : IsTouchingMatching (capGraph S1) M) (a b : Finset W → W)
    (hab : ∀ e ∈ M, e = {a e, b e}) (v w : Finset W → Finset W → W)
    (hvw : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      v e f ∈ e ∧ w e f ∈ f ∧ (capGraph S1).Adj (v e f) (w e f)) :
    ∑ e ∈ M, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter fun s => π s = a e + b e).card +
        ∑ e ∈ M, ∑ f ∈ M.erase e, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
          fun s => π s = v e f + w e f).card = 0 ↔
      (∀ e ∈ M, a e + b e ∉ S.image π) ∧
        ∀ e ∈ M, ∀ f ∈ M.erase e, v e f + w e f ∉ S.image π := by
  have hedge := labels_of_touchingMatching hM a b hab
  have hvw' : ∀ e ∈ M, ∀ f ∈ M.erase e, v e f + w e f ≠ 0 ∧ v e f + w e f ∉ S1 := by
    intro e he f hf
    obtain ⟨hfe, hfM⟩ := mem_erase.1 hf
    obtain ⟨hne, hS1⟩ := capGraph_adj.1 (hvw e he f hfM (Ne.symm hfe)).2.2
    exact ⟨fun h => hne (eq_of_add_eq_zero_of_two h), hS1⟩
  rw [Nat.add_eq_zero_iff, sum_eq_zero_iff, sum_eq_zero_iff]
  refine and_congr (forall₂_congr fun e he =>
    card_defect_fibre_eq_zero_iff π S S1 (hedge e he).2.1 (hedge e he).2.2)
    (forall₂_congr fun e he => ?_)
  rw [sum_eq_zero_iff]
  exact forall₂_congr fun f hf =>
    card_defect_fibre_eq_zero_iff π S S1 (hvw' e he f hf).1 (hvw' e he f hf).2

/-- The zero-fibre law at the image: `|N| cm (capGraph (π S)) ≤ cm (capGraph S)`. -/
theorem card_ker_mul_cm_image_le {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype V] [Finite W] [DecidableEq W] (π : V →+ W)
    (hπ : Function.Surjective π) (S : Finset V) :
    ((univ : Finset V).filter fun x => π x = 0).card *
        connectedMatchingNumber (capGraph (S.image π)) ≤
      connectedMatchingNumber (capGraph S) :=
  card_ker_mul_cm_le_of_zero_fibre π hπ fun _ hs => Or.inr (mem_image_of_mem π hs)

/-- Under `CapBound j` for `W`, a cap `S₁` and a maximum touching matching give
`|W| ≤ 8 cm (capGraph (π S)) + 8 Φ(E)`. -/
theorem card_le_eight_mul_cm_image_add_defect {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] [DecidableEq W] {j : ℕ} (hj : CapBound j)
    (hW : Fintype.card W = 2 ^ j) (π : V →+ W) {S : Finset V} {S1 : Finset W}
    (hcap1 : ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1) {M : Finset (Finset W)}
    (hM : IsTouchingMatching (capGraph S1) M)
    (hMc : M.card = connectedMatchingNumber (capGraph S1)) (a b : Finset W → W)
    (hab : ∀ e ∈ M, e = {a e, b e}) (v w : Finset W → Finset W → W)
    (hvw : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      v e f ∈ e ∧ w e f ∈ f ∧ (capGraph S1).Adj (v e f) (w e f)) :
    Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph (S.image π)) +
      8 * (∑ e ∈ M, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
          fun s => π s = a e + b e).card +
        ∑ e ∈ M, ∑ f ∈ M.erase e, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
          fun s => π s = v e f + w e f).card) := by
  have h1 := hj W hW S1 hcap1
  have h2 := card_le_cm_image_add_defect π (S := S) hM a b hab v w hvw
  rw [hW]
  omega

/-- A set with `8 cm (capGraph S) < |V|` has `8 cm (capGraph (π S)) < |W|` for every quotient. -/
theorem eight_mul_cm_image_lt {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype V] [Fintype W] [DecidableEq W] (π : V →+ W)
    (hπ : Function.Surjective π) {S : Finset V}
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V) :
    8 * connectedMatchingNumber (capGraph (S.image π)) < Fintype.card W := by
  have h := card_ker_mul_cm_image_le π hπ S
  rw [card_eq_card_ker_mul π hπ] at hlt
  by_contra hc
  have h3 := Nat.mul_le_mul_left ((univ : Finset V).filter fun x => π x = 0).card (not_lt.1 hc)
  nlinarith

/-- A labelled matching whose multiplicity vanishes on a set `R` holding the images of the
defect gives `|M| ≤ cm (capGraph (π S))`, whatever `R` is. -/
theorem card_le_cm_image_of_sumMult_eq_zero {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) W] [Finite W] [DecidableEq W] (π : V →+ W) {S : Finset V}
    {S1 R : Finset W} (hSR : ∀ s ∈ S, π s = 0 ∨ π s ∈ S1 ∨ π s ∈ R)
    {M : Finset (Finset W)} (hM : IsTouchingMatching (capGraph S1) M) (a b : Finset W → W)
    (hab : ∀ e ∈ M, e = {a e, b e}) (v w : Finset W → Finset W → W)
    (hvw : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      v e f ∈ e ∧ w e f ∈ f ∧ (capGraph S1).Adj (v e f) (w e f))
    (hR : ∀ x ∈ R, sumMult M a b v w x = 0) :
    M.card ≤ connectedMatchingNumber (capGraph (S.image π)) := by
  have h0 := (defect_eq_zero_iff π (S.filter fun s => π s ≠ 0 ∧ π s ∉ S1) M a b v w).2
    fun s hs => by
      obtain ⟨hsS, hs0, hs1⟩ := mem_filter.1 hs
      rcases hSR s hsS with h | h | h
      · exact absurd h hs0
      · exact absurd h hs1
      · exact hR _ h
  have h := card_le_cm_image_add_defect π (S := S) hM a b hab v w hvw
  omega

/-- The same with the kernel: `|N| |M| ≤ cm (capGraph S)`. -/
theorem card_ker_mul_card_le_cm_of_sumMult_eq_zero {V W : Type} [AddCommGroup V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype V] [Finite W] [DecidableEq W] (π : V →+ W)
    (hπ : Function.Surjective π) {S : Finset V} {S1 R : Finset W}
    (hSR : ∀ s ∈ S, π s = 0 ∨ π s ∈ S1 ∨ π s ∈ R)
    {M : Finset (Finset W)} (hM : IsTouchingMatching (capGraph S1) M) (a b : Finset W → W)
    (hab : ∀ e ∈ M, e = {a e, b e}) (v w : Finset W → Finset W → W)
    (hvw : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      v e f ∈ e ∧ w e f ∈ f ∧ (capGraph S1).Adj (v e f) (w e f))
    (hR : ∀ x ∈ R, sumMult M a b v w x = 0) :
    ((univ : Finset V).filter fun x => π x = 0).card * M.card ≤
      connectedMatchingNumber (capGraph S) :=
  (Nat.mul_le_mul_left _
    (card_le_cm_image_of_sumMult_eq_zero π hSR hM a b hab v w hvw hR)).trans
    (card_ker_mul_cm_image_le π hπ S)

end Image

section Base

/-- Base law: a set of `W × U` with first coordinates in `X` has
`|U| cm (capGraph X) ≤ cm (capGraph S)`. -/
theorem card_mul_cm_base_le {W U : Type} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup U]
    [Finite W] [Fintype U] {S : Finset (W × U)} {X : Finset W} (hSX : ∀ p ∈ S, p.1 ∈ X) :
    Fintype.card U * connectedMatchingNumber (capGraph X) ≤
      connectedMatchingNumber (capGraph S) := by
  classical
  have := Fintype.ofFinite W
  have hπ : Function.Surjective (AddMonoidHom.fst W U) := fun x => ⟨(x, 0), rfl⟩
  have h := card_ker_mul_cm_le_of_zero_fibre (AddMonoidHom.fst W U) hπ (S := S) (S1 := X)
    fun s hs => Or.inr (hSX s hs)
  have hk := card_eq_card_ker_mul (AddMonoidHom.fst W U) hπ
  rw [Fintype.card_prod] at hk
  have hW : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨0⟩
  have hU : ((univ : Finset (W × U)).filter fun x => (AddMonoidHom.fst W U) x = 0).card =
      Fintype.card U := Nat.eq_of_mul_eq_mul_right hW (by rw [← hk, mul_comm])
  rw [hU] at h
  exact h

/-- Base law: `|W| ≤ 8 cm (capGraph X)` gives `|W × U| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_base {W U : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Fintype W] [Fintype U] {S : Finset (W × U)}
    {X : Finset W} (hSX : ∀ p ∈ S, p.1 ∈ X)
    (h8 : Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph X)) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h := card_mul_cm_base_le (U := U) hSX
  have h2 := Nat.mul_le_mul_right (Fintype.card U) h8
  rw [Fintype.card_prod]
  nlinarith

/-- Base coset law: a subgroup `K` of `W` with `|W| ≤ 8 |K|`, `d ∉ X ∪ K` and no `k ∈ K` with
`k, k + d ∈ X` gives `|W × U| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_base_coset {W U : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Fintype W] [Fintype U] {S : Finset (W × U)}
    {X K : Finset W} {d : W} (hSX : ∀ p ∈ S, p.1 ∈ X) (hK0 : (0 : W) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) (hdX : d ∉ X) (hdK : d ∉ K)
    (hT : ∀ k ∈ K, ¬ (k ∈ X ∧ k + d ∈ X)) (h8 : Fintype.card W ≤ 8 * K.card) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) :=
  card_le_eight_mul_cm_of_base hSX
    (h8.trans (Nat.mul_le_mul_left 8 (card_le_cm_of_coset hK0 hKadd hdX hdK hT)))

end Base

section NineImage

/-- The nine points `L ∪ O` of `(ZMod 2)⁴` with `L = ⟨e₁, e₄⟩` and `O = ovoidFour`. -/
def nineImage : Finset FourSpace :=
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (1, 1, 0, 0), (0, 0, 1, 0),
    (1, 0, 1, 0), (0, 0, 1, 1), (0, 1, 1, 1)}

/-- `nineImage` holds the first coordinates of `nineCap` (`decide` on the fixed set `nineCap`). -/
theorem fst_mem_nineImage : ∀ p ∈ nineCap, p.1 ∈ nineImage := by
  decide

/-- Every point of `nineImage` is a first coordinate of `nineCap` (`decide` on the fixed set
`nineCap`). -/
theorem exists_mem_nineCap_of_mem_nineImage : ∀ x ∈ nineImage, ∃ p ∈ nineCap, p.1 = x := by
  decide

/-- The points `(e₁, 1)`, `(e₄, 1)`, `(e₁ + e₄, 1)` of `nineCap` lie off the kernel `{0, (0, 1)}`
of the first projection and their sum lies in it, so the image carries the triple
`e₁, e₄, e₁ + e₄` (`decide` on fixed points of `nineCap`). -/
theorem nineCap_triple :
    (((1, 0, 0, 0), 1) : FourSpace × ZMod 2) ∈ nineCap ∧
      (((0, 0, 0, 1), 1) : FourSpace × ZMod 2) ∈ nineCap ∧
      (((1, 0, 0, 1), 1) : FourSpace × ZMod 2) ∈ nineCap ∧
      (((1, 0, 0, 0), 1) : FourSpace × ZMod 2) + ((0, 0, 0, 1), 1) + ((1, 0, 0, 1), 1) =
        ((0 : FourSpace), (1 : ZMod 2)) :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- `2 ≤ cm (capGraph nineImage)` from the coset `{0, e₃}` with `d = e₂` (`decide` on the fixed
set `nineImage`). -/
theorem two_le_cm_nineImage : 2 ≤ connectedMatchingNumber (capGraph nineImage) := by
  calc 2 = ({(0, 0, 0, 0), (0, 0, 1, 0)} : Finset FourSpace).card := by decide
    _ ≤ connectedMatchingNumber (capGraph nineImage) :=
      card_le_cm_of_coset (d := (0, 1, 0, 0)) (by decide) (by decide) (by decide) (by decide)
        (by decide)

/-- The image law closes `nineCap` at the kernel `{0, (0, 1)}`, whose image is not a cap:
`|(ZMod 2)⁴ × ZMod 2| ≤ 8 cm (capGraph nineCap)`. -/
theorem card_le_eight_mul_cm_nineCap_of_image :
    Fintype.card (FourSpace × ZMod 2) ≤ 8 * connectedMatchingNumber (capGraph nineCap) := by
  have h := two_le_cm_nineImage
  exact card_le_eight_mul_cm_of_base fst_mem_nineImage (by rw [card_fourSpace]; omega)

end NineImage

end HadwigerAndPlane
