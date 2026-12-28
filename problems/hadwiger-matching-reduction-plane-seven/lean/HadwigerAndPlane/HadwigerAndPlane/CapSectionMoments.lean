import HadwigerAndPlane.CapFourScalarPoints
import HadwigerAndPlane.CapShiftSection

set_option autoImplicit false

/-!
# Third moment of the hyperplane sections of a cap over a scalar of order three

Let `ρ` be a ZMod 2-linear map of `W` with `ρ (ρ x) = ρ x + x` and `P` a cap of the projective
space of `W` over `F₄` (`CapFourScalarPoints`). A functional `f` cuts the `F₄`-hyperplane
`{w | f w = 0 ∧ f (ρ w) = 0}`, which meets `P` in `sectionCount ρ P f` points.

* `card_filter_dual_mul_natCard`: the functionals vanishing on a submodule `V` number
  `|W| / |V|`.
* `sum_sectionCount`, `sum_sectionCount_pair`, `sum_sectionCount_triple`: the falling moments
  `∑_f (k f)_j = (|P|)_j |W| / 4 ^ j` for `j = 1, 2, 3` (one, two, three independent lines).
* `exists_sectionCount_le_twenty_one` (cubic section law): `(k - 22)(k - s)(k - s - 1) ≥ 0` at
  every integer `k ≥ 22`, so a negative moment sum gives `f ≠ 0` with `sectionCount ρ P f ≤ 21`.
* `exists_pair_free_of_sectionCount_le`: at `|W| = 4096` a section with at most `21` points
  has a point `a` off `X_P` with at most one pair `{x, x + a}` of `X_P` in the section.
* `card_le_eight_mul_cm_of_pointBase_shift_of_le`: at `|W| = 4096` every union of shifted
  graphs over `X_P` with `|P| ≤ 143` has `|W × U| ≤ 8 cm (capGraph S)`.

Dual annihilators and dimension, double counting over the functionals, a cubic certificate in
the moments, the count of sums inside the section, and the section law of `CapShiftSection`.
-/

namespace HadwigerAndPlane

open Finset

section SectionMoments

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- A submodule of a finite ZMod 2-module has `2 ^ dim` elements. -/
theorem natCard_submodule_eq_two_pow [Finite W] (V : Submodule (ZMod 2) W) :
    Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
  have : Fintype V := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := V), ZMod.card]

open Classical in
/-- The functionals vanishing on a submodule `V`: their number times `|V|` is `|W|`. -/
theorem card_filter_dual_mul_natCard [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]
    (V : Submodule (ZMod 2) W) :
    (univ.filter fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0).card * Nat.card V =
      Fintype.card W := by
  have h1 : (univ.filter fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0).card =
      Nat.card V.dualAnnihilator := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun f => by
      rw [mem_filter, Submodule.mem_dualAnnihilator]
      simp)
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  have : Finite (Module.Dual (ZMod 2) W) := Finite.of_fintype _
  rw [h1, natCard_submodule_eq_two_pow V.dualAnnihilator, natCard_submodule_eq_two_pow V,
    ← pow_add, add_comm, h2, Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]

/-- Vanishing on the line `⟨p⟩` is vanishing at `p` and `ρ p`. -/
theorem forall_fourLine_iff (ρ : W →ₗ[ZMod 2] W) (f : Module.Dual (ZMod 2) W) (p : W) :
    (∀ v ∈ fourLine ρ p, f v = 0) ↔ f p = 0 ∧ f (ρ p) = 0 := by
  constructor
  · intro h
    exact ⟨h p (mem_fourLine_self ρ p), h (ρ p) (map_mem_fourLine ρ p)⟩
  · rintro ⟨h1, h2⟩ v hv
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
    rw [map_add, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero]

/-- Vanishing on a sum of submodules is vanishing on both. -/
theorem forall_sup_iff (f : Module.Dual (ZMod 2) W) (A B : Submodule (ZMod 2) W) :
    (∀ v ∈ A ⊔ B, f v = 0) ↔ (∀ v ∈ A, f v = 0) ∧ (∀ v ∈ B, f v = 0) := by
  constructor
  · intro h
    exact ⟨fun v hv => h v (Submodule.mem_sup_left hv),
      fun v hv => h v (Submodule.mem_sup_right hv)⟩
  · rintro ⟨hA, hB⟩ v hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add, hA y hy, hB z hz, add_zero]

/-- A line `⟨p⟩`, `p ≠ 0`, has dimension `2` over ZMod 2. -/
theorem finrank_fourLine [Finite W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {p : W} (hp : p ≠ 0) : Module.finrank (ZMod 2) (fourLine ρ p) = 2 := by
  have hρ0 : ρ p ≠ 0 := fun h => hp (by have := hρ p; rwa [h, map_zero, zero_add, eq_comm] at this)
  have hli : LinearIndependent (ZMod 2) ![p, ρ p] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rcases zmodTwo_cases s with rfl | rfl <;> rcases zmodTwo_cases t with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp only [zero_smul, one_smul, zero_add] at hst
      exact absurd hst hρ0
    · simp only [zero_smul, one_smul, add_zero] at hst
      exact absurd hst hp
    · simp only [one_smul] at hst
      exfalso
      have e : ρ p = p := by
        have h2 : p + (p + ρ p) = ρ p := by rw [← add_assoc, add_self_zmod_two, zero_add]
        rw [hst, add_zero] at h2
        exact h2.symm
      have h3 := hρ p
      rw [e, e, add_self_zmod_two] at h3
      exact hp h3
  have h := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h
  have e : Set.range ![p, ρ p] = ({p, ρ p} : Set W) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [e] at h
  exact h

/-- Dimensions add over submodules meeting in `0`. -/
theorem finrank_sup_of_inf_eq_bot [Finite W] {A B : Submodule (ZMod 2) W} (h : A ⊓ B = ⊥) :
    Module.finrank (ZMod 2) ↥(A ⊔ B) =
      Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [h, finrank_bot] at this
  omega

/-- Two distinct lines meet in `0`. -/
theorem fourLine_inf_eq_bot (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {p q : W}
    (hq : q ∉ fourLine ρ p) : fourLine ρ p ⊓ fourLine ρ q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  rw [Submodule.mem_inf] at hx
  exact hq (fourLine_le ρ (fun _ hy => map_mem_fourLine_of_mem ρ hρ hy) hx.1
    (mem_fourLine_of_mem ρ hρ hx.2 hx0))

/-- A line off a plane `⟨p⟩ + ⟨q⟩` meets it in `0`. -/
theorem sup_inf_fourLine_eq_bot (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {p q r : W} (hr : r ∉ fourLine ρ p ⊔ fourLine ρ q) :
    (fourLine ρ p ⊔ fourLine ρ q) ⊓ fourLine ρ r = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  rw [Submodule.mem_inf] at hx
  exact hr (mem_sup_of_mem_fourLine ρ hρ hx.2 hx0 hx.1)

/-- The number of points of `P` on the `F₄`-hyperplane `{w | f w = 0 ∧ f (ρ w) = 0}`. -/
def sectionCount (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (f : Module.Dual (ZMod 2) W) : ℕ :=
  (P.filter fun p => f p = 0 ∧ f (ρ p) = 0).card

variable [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]

/-- There are `|W|` functionals. -/
theorem card_univ_dual : (univ : Finset (Module.Dual (ZMod 2) W)).card = Fintype.card W := by
  classical
  have h := card_filter_dual_mul_natCard (W := W) ⊥
  rw [natCard_submodule_eq_two_pow, finrank_bot, pow_zero, mul_one,
    Finset.filter_true_of_mem fun f _ v hv => by rw [(Submodule.mem_bot _).1 hv, map_zero]] at h
  exact h

/-- The functionals vanishing on one line: `|W| / 4`. -/
theorem card_filter_vanish_one (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {p : W}
    (hp : p ≠ 0) :
    (univ.filter fun f : Module.Dual (ZMod 2) W => f p = 0 ∧ f (ρ p) = 0).card * 4 =
      Fintype.card W := by
  classical
  have h := card_filter_dual_mul_natCard (W := W) (fourLine ρ p)
  rw [natCard_submodule_eq_two_pow, finrank_fourLine ρ hρ hp,
    Finset.filter_congr fun f _ => forall_fourLine_iff ρ f p] at h
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at h
  exact h

/-- The functionals vanishing on two independent lines: `|W| / 16`. -/
theorem card_filter_vanish_two (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {p q : W}
    (hp : p ≠ 0) (hq : q ∉ fourLine ρ p) :
    (univ.filter fun f : Module.Dual (ZMod 2) W =>
      (f p = 0 ∧ f (ρ p) = 0) ∧ (f q = 0 ∧ f (ρ q) = 0)).card * 16 = Fintype.card W := by
  classical
  have hq0 : q ≠ 0 := fun h => hq (h ▸ (fourLine ρ p).zero_mem)
  have h := card_filter_dual_mul_natCard (W := W) (fourLine ρ p ⊔ fourLine ρ q)
  rw [natCard_submodule_eq_two_pow, finrank_sup_of_inf_eq_bot (fourLine_inf_eq_bot ρ hρ hq),
    finrank_fourLine ρ hρ hp, finrank_fourLine ρ hρ hq0,
    Finset.filter_congr fun f _ => by rw [forall_sup_iff, forall_fourLine_iff,
      forall_fourLine_iff]] at h
  rw [show (2 : ℕ) ^ (2 + 2) = 16 by norm_num] at h
  exact h

/-- The functionals vanishing on three independent lines: `|W| / 64`. -/
theorem card_filter_vanish_three (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {p q r : W} (hp : p ≠ 0) (hq : q ∉ fourLine ρ p) (hr : r ∉ fourLine ρ p ⊔ fourLine ρ q) :
    (univ.filter fun f : Module.Dual (ZMod 2) W =>
      (f p = 0 ∧ f (ρ p) = 0) ∧ (f q = 0 ∧ f (ρ q) = 0) ∧ (f r = 0 ∧ f (ρ r) = 0)).card * 64 =
      Fintype.card W := by
  classical
  have hq0 : q ≠ 0 := fun h => hq (h ▸ (fourLine ρ p).zero_mem)
  have hr0 : r ≠ 0 := fun h => hr (h ▸ (fourLine ρ p ⊔ fourLine ρ q).zero_mem)
  have h := card_filter_dual_mul_natCard (W := W) (fourLine ρ p ⊔ fourLine ρ q ⊔ fourLine ρ r)
  rw [natCard_submodule_eq_two_pow, finrank_sup_of_inf_eq_bot (sup_inf_fourLine_eq_bot ρ hρ hr),
    finrank_sup_of_inf_eq_bot (fourLine_inf_eq_bot ρ hρ hq), finrank_fourLine ρ hρ hp,
    finrank_fourLine ρ hρ hq0, finrank_fourLine ρ hρ hr0,
    Finset.filter_congr fun f _ => by rw [forall_sup_iff, forall_sup_iff, forall_fourLine_iff,
      forall_fourLine_iff, forall_fourLine_iff, and_assoc]] at h
  rw [show (2 : ℕ) ^ (2 + 2 + 2) = 64 by norm_num] at h
  exact h


omit [Fintype W] in
/-- Double count over the functionals. -/
theorem sum_card_filter_dual_comm {β : Type} (s : Finset β)
    (C : Module.Dual (ZMod 2) W → β → Prop) [∀ f b, Decidable (C f b)] :
    ∑ f : Module.Dual (ZMod 2) W, (s.filter fun b => C f b).card =
      ∑ b ∈ s, (univ.filter fun f => C f b).card := by
  simp only [card_filter]
  exact sum_comm

/-- First moment: `4 ∑_f k f = |P| |W|`. -/
theorem sum_sectionCount (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hP0 : (0 : W) ∉ P) :
    (∑ f : Module.Dual (ZMod 2) W, sectionCount ρ P f) * 4 = P.card * Fintype.card W := by
  unfold sectionCount
  rw [sum_card_filter_dual_comm P (fun f p => f p = 0 ∧ f (ρ p) = 0), sum_mul,
    card_eq_sum_ones P, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [card_filter_vanish_one ρ hρ (fun h => hP0 (h ▸ hp)), one_mul]

/-- Second falling moment: `16 ∑_f k f (k f - 1) = |P| (|P| - 1) |W|`. -/
theorem sum_sectionCount_pair (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) :
    (∑ f : Module.Dual (ZMod 2) W, sectionCount ρ P f * (sectionCount ρ P f - 1)) * 16 =
      P.card * (P.card - 1) * Fintype.card W := by
  have e : ∀ f : Module.Dual (ZMod 2) W, sectionCount ρ P f * (sectionCount ρ P f - 1) =
      (P.offDiag.filter fun pq =>
        (f pq.1 = 0 ∧ f (ρ pq.1) = 0) ∧ (f pq.2 = 0 ∧ f (ρ pq.2) = 0)).card := by
    intro f
    rw [sectionCount, Nat.mul_sub_one, ← offDiag_card]
    congr 1
    ext ⟨p, q⟩
    simp only [mem_offDiag, mem_filter]
    tauto
  simp_rw [e]
  rw [sum_card_filter_dual_comm P.offDiag
    (fun f pq => (f pq.1 = 0 ∧ f (ρ pq.1) = 0) ∧ (f pq.2 = 0 ∧ f (ρ pq.2) = 0)), sum_mul]
  have hc : P.card * (P.card - 1) = P.offDiag.card := by rw [offDiag_card, Nat.mul_sub_one]
  rw [hc, card_eq_sum_ones P.offDiag, sum_mul]
  refine sum_congr rfl fun pq hpq => ?_
  rw [mem_offDiag] at hpq
  rw [card_filter_vanish_two ρ hρ (fun h => hP0 (h ▸ hpq.1))
    (hPdist _ hpq.1 _ hpq.2.1 hpq.2.2), one_mul]

/-- `k ((k - 1)(k - 1) - (k - 1)) = k (k - 1)(k - 2)` in `ℕ`. -/
theorem mul_sub_one_mul_sub_one_sub (k : ℕ) :
    k * ((k - 1) * (k - 1) - (k - 1)) = k * (k - 1) * (k - 2) := by
  rw [← Nat.mul_sub_one (k - 1) (k - 1), Nat.sub_sub, mul_assoc]

/-- Third falling moment: `64 ∑_f (k f)_3 = (|P|)_3 |W|` for a cap `P`. -/
theorem sum_sectionCount_triple (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q) :
    (∑ f : Module.Dual (ZMod 2) W,
      sectionCount ρ P f * (sectionCount ρ P f - 1) * (sectionCount ρ P f - 2)) * 64 =
      P.card * (P.card - 1) * (P.card - 2) * Fintype.card W := by
  classical
  have hT : ∀ s : Finset W, (s.sigma fun p => (s.erase p).offDiag).card =
      s.card * (s.card - 1) * (s.card - 2) := by
    intro s
    rw [card_sigma]
    have : ∀ p ∈ s, ((s.erase p).offDiag).card = (s.card - 1) * (s.card - 1) - (s.card - 1) :=
      fun p hp => by rw [offDiag_card, card_erase_of_mem hp]
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_sub_one_mul_sub_one_sub]
  have e : ∀ f : Module.Dual (ZMod 2) W,
      sectionCount ρ P f * (sectionCount ρ P f - 1) * (sectionCount ρ P f - 2) =
      ((P.sigma fun p => (P.erase p).offDiag).filter fun t =>
        (f t.1 = 0 ∧ f (ρ t.1) = 0) ∧ (f t.2.1 = 0 ∧ f (ρ t.2.1) = 0) ∧
          (f t.2.2 = 0 ∧ f (ρ t.2.2) = 0)).card := by
    intro f
    rw [sectionCount, ← hT]
    congr 1
    ext ⟨p, q, r⟩
    simp only [mem_sigma, mem_offDiag, mem_erase, mem_filter]
    tauto
  simp_rw [e]
  rw [sum_card_filter_dual_comm (P.sigma fun p => (P.erase p).offDiag)
    (fun f t => (f t.1 = 0 ∧ f (ρ t.1) = 0) ∧ (f t.2.1 = 0 ∧ f (ρ t.2.1) = 0) ∧
      (f t.2.2 = 0 ∧ f (ρ t.2.2) = 0)), sum_mul, ← hT, card_eq_sum_ones, sum_mul]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨p, q, r⟩ := t
  simp only [mem_sigma, mem_offDiag, mem_erase] at ht
  obtain ⟨hp, ⟨⟨hqp, hq⟩, ⟨hrp, hr⟩, hqr⟩⟩ := ht
  rw [card_filter_vanish_three ρ hρ (fun h => hP0 (h ▸ hp)) (hPdist _ hp _ hq (Ne.symm hqp))
    (hPcap _ hp _ hq _ hr (Ne.symm hqp) (Ne.symm hrp) hqr), one_mul]

/-- `(k (k - 1) : ℕ)` read in `ℤ`. -/
theorem cast_mul_sub_one (k : ℕ) : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  rcases k with _ | k
  · simp
  · push_cast [Nat.add_sub_cancel]
    ring

/-- `(k (k - 1) (k - 2) : ℕ)` read in `ℤ`. -/
theorem cast_mul_sub_one_mul_sub_two (k : ℕ) :
    ((k * (k - 1) * (k - 2) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
  rcases k with _ | _ | k
  · simp
  · simp
  · push_cast [Nat.add_sub_cancel, show k + 1 + 1 - 2 = k by omega]
    ring

omit [Fintype (Module.Dual (ZMod 2) W)] in
/-- Cubic section law: if
`|W| ((x)_3 - 4 (2s + 20)(x)_2 + 16 (s² + 43 s) x - 1408 s (s + 1)) < 64 (x - 22)(x - s)(x - s - 1)`
at `x = |P|`, some functional `f ≠ 0` has `sectionCount ρ P f ≤ 21`: the moment sum of
`(k - 22)(k - s)(k - s - 1)` over `f ≠ 0` is negative, and the summand is `≥ 0` at
`k ≥ 22`. -/
theorem exists_sectionCount_le_twenty_one (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q) (s : ℤ)
    (hneg : (Fintype.card W : ℤ) * ((P.card : ℤ) * (P.card - 1) * (P.card - 2) -
        4 * (2 * s + 20) * ((P.card : ℤ) * (P.card - 1)) + 16 * (s ^ 2 + 43 * s) * P.card -
        1408 * s * (s + 1)) <
      64 * (((P.card : ℤ) - 22) * (P.card - s) * (P.card - s - 1))) :
    ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f ≤ 21 := by
  have : Finite (Module.Dual (ZMod 2) W) :=
    Finite.of_injective (fun g : Module.Dual (ZMod 2) W => (g : W → ZMod 2))
      fun a b h => LinearMap.ext (congrFun h)
  let _ : Fintype (Module.Dual (ZMod 2) W) := Fintype.ofFinite _
  by_contra hno
  push Not at hno
  set K : Module.Dual (ZMod 2) W → ℤ := fun f => (sectionCount ρ P f : ℤ) with hK
  have hφ : ∀ f : Module.Dual (ZMod 2) W, f ≠ 0 →
      0 ≤ (K f - 22) * (K f - s) * (K f - s - 1) := by
    intro f hf
    have h22 : (22 : ℤ) ≤ K f := by
      have := hno f hf
      simp only [hK]
      omega
    have hn : 0 ≤ (K f - s) * (K f - s - 1) := by
      rcases le_or_gt (K f - s) 0 with h | h
      · nlinarith
      · nlinarith
    have h1 : 0 ≤ K f - 22 := by linarith
    rw [mul_assoc]
    exact mul_nonneg h1 hn
  have hK0 : K 0 = P.card := by
    simp only [hK, sectionCount, LinearMap.zero_apply, and_self, filter_true_of_mem,
      implies_true]
  have c0 : ∑ _f : Module.Dual (ZMod 2) W, (1 : ℤ) = Fintype.card W := by
    rw [sum_const, card_univ_dual, nsmul_eq_mul, mul_one]
  have c1 : 4 * ∑ f : Module.Dual (ZMod 2) W, K f = (P.card : ℤ) * Fintype.card W := by
    have := sum_sectionCount ρ hρ hP0
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    push_cast at h
    simp only [hK]
    linarith
  have c2 : 16 * ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) =
      (P.card : ℤ) * (P.card - 1) * Fintype.card W := by
    have := sum_sectionCount_pair ρ hρ hP0 hPdist
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
    rw [← cast_mul_sub_one P.card]
    simp only [hK, ← cast_mul_sub_one]
    push_cast at h ⊢
    linarith
  have c3 : 64 * ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) * (K f - 2) =
      (P.card : ℤ) * (P.card - 1) * (P.card - 2) * Fintype.card W := by
    have := sum_sectionCount_triple ρ hρ hP0 hPdist hPcap
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
    rw [← cast_mul_sub_one_mul_sub_two P.card]
    simp only [hK, ← cast_mul_sub_one_mul_sub_two]
    push_cast at h ⊢
    linarith
  have hexp : ∑ f : Module.Dual (ZMod 2) W, (K f - 22) * (K f - s) * (K f - s - 1) =
      ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) * (K f - 2) -
        (2 * s + 20) * ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) +
        (s ^ 2 + 43 * s) * ∑ f : Module.Dual (ZMod 2) W, K f -
        22 * s * (s + 1) * ∑ _f : Module.Dual (ZMod 2) W, (1 : ℤ) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun f _ => by ring
  have hge : (K 0 - 22) * (K 0 - s) * (K 0 - s - 1) ≤
      ∑ f : Module.Dual (ZMod 2) W, (K f - 22) * (K f - s) * (K f - s - 1) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Module.Dual (ZMod 2) W))]
    have : 0 ≤ ∑ f ∈ univ.erase (0 : Module.Dual (ZMod 2) W),
        (K f - 22) * (K f - s) * (K f - s - 1) :=
      sum_nonneg fun f hf => hφ f (mem_erase.1 hf).1
    linarith
  rw [hK0] at hge
  have key : 64 * ∑ f : Module.Dual (ZMod 2) W, (K f - 22) * (K f - s) * (K f - s - 1) =
      (Fintype.card W : ℤ) * ((P.card : ℤ) * (P.card - 1) * (P.card - 2) -
        4 * (2 * s + 20) * ((P.card : ℤ) * (P.card - 1)) + 16 * (s ^ 2 + 43 * s) * P.card -
        1408 * s * (s + 1)) := by
    rw [hexp]
    linear_combination c3 - 4 * (2 * s + 20) * c2 + 16 * (s ^ 2 + 43 * s) * c1 -
      1408 * s * (s + 1) * c0
  linarith

omit [Fintype W] [Fintype (Module.Dual (ZMod 2) W)] in
/-- Two pairs `{x, x + a}`, `{y, y + a}` in `Y` give `|{z ∈ Y | z + a ∈ Y}| ≥ 4`. -/
theorem four_le_card_filter_of_two_pairs [DecidableEq W] {Y : Finset W} {a x y : W}
    (ha : a ≠ 0) (hx : x ∈ Y) (hxa : x + a ∈ Y) (hy : y ∈ Y) (hya : y + a ∈ Y) (hyx : y ≠ x)
    (hyxa : y ≠ x + a) : 4 ≤ (Y.filter fun z => z + a ∈ Y).card := by
  have hsub : ({x, x + a, y, y + a} : Finset W) ⊆ Y.filter fun z => z + a ∈ Y := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [mem_filter]
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨hx, hxa⟩
    · rw [add_assoc, add_self_zmod_two, add_zero]
      exact ⟨hxa, hx⟩
    · exact ⟨hy, hya⟩
    · rw [add_assoc, add_self_zmod_two, add_zero]
      exact ⟨hya, hy⟩
  have h1 : x ≠ x + a := fun h => ha (by
    have := congrArg (fun z => x + z) h
    simp only [← add_assoc, add_self_zmod_two, zero_add] at this
    exact this.symm)
  have h2 : y + a ≠ x := fun h => hyxa (by
    rw [← h, add_assoc, add_self_zmod_two, add_zero])
  have h3 : y + a ≠ x + a := fun h => hyx (add_right_cancel h)
  have h4 : y ≠ y + a := fun h => ha (by
    have := congrArg (fun z => y + z) h
    simp only [← add_assoc, add_self_zmod_two, zero_add] at this
    exact this.symm)
  have hcard : ({x, x + a, y, y + a} : Finset W).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h4]
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hyxa h.symm, fun h => h3 h.symm⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨h1, fun h => hyx h.symm, fun h => h2 h.symm⟩
  rw [← hcard]
  exact card_le_card hsub

omit [Fintype (Module.Dual (ZMod 2) W)] in
/-- A section with at most `21` points at `|W| = 4096`: the section `A` has index at most
`4` and a point `a ∉ X_P`, `a ≠ 0`, with at most one pair `{x, x + a}` of `X_P` in `A`;
the count `∑_(a ∈ A) |{y ∈ Y | y + a ∈ Y}| = |Y|²` for `Y = X_P ∩ A`, `|Y| ≤ 3 · 21 + 1`. -/
theorem exists_pair_free_of_sectionCount_le [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (f : Module.Dual (ZMod 2) W)
    (hk : sectionCount ρ P f ≤ 21) (hW : Fintype.card W = 4096) :
    ∃ A : Finset W, (0 : W) ∈ A ∧ (∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) ∧
      Fintype.card W ≤ 4 * A.card ∧ ∃ a ∈ A, a ≠ 0 ∧ a ∉ pointBase ρ P ∧
      ∀ x ∈ pointBase ρ P, x ∈ A → x + a ∈ pointBase ρ P → ∀ y ∈ pointBase ρ P, y ∈ A →
        y + a ∈ pointBase ρ P → y = x ∨ y = x + a := by
  classical
  set L : W →ₗ[ZMod 2] ZMod 2 × ZMod 2 := f.prod (f ∘ₗ ρ) with hL
  set M : Submodule (ZMod 2) W := LinearMap.ker L with hM
  have hmemM : ∀ w, w ∈ M ↔ f w = 0 ∧ f (ρ w) = 0 := fun w => by
    rw [hM, LinearMap.mem_ker, Prod.ext_iff]
    exact Iff.rfl
  have hMρ : ∀ y ∈ M, ρ y ∈ M := fun y hy => by
    rw [hmemM] at hy ⊢
    exact ⟨hy.2, by rw [hρ, map_add, hy.1, hy.2, add_zero]⟩
  set A : Finset W := univ.filter fun w => w ∈ M with hA
  have hmemA : ∀ w, w ∈ A ↔ w ∈ M := fun w => by simp [hA]
  have hA0 : (0 : W) ∈ A := (hmemA 0).2 M.zero_mem
  have hAadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A := fun x hx y hy =>
    (hmemA _).2 (M.add_mem ((hmemA x).1 hx) ((hmemA y).1 hy))
  have hA4 : Fintype.card W ≤ 4 * A.card := by
    have hker : A.card = Nat.card M := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun w => hmemA w)
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hr2 : Module.finrank (ZMod 2) (LinearMap.range L) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range L)
      rwa [Module.finrank_prod, Module.finrank_self] at this
    rw [hker, natCard_submodule_eq_two_pow, Module.card_eq_pow_finrank (K := ZMod 2) (V := W),
      ZMod.card, ← hrk, pow_add]
    calc 2 ^ Module.finrank (ZMod 2) (LinearMap.range L) * 2 ^ Module.finrank (ZMod 2) M
        ≤ 2 ^ 2 * 2 ^ Module.finrank (ZMod 2) M :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hr2)
      _ = 4 * 2 ^ Module.finrank (ZMod 2) M := by norm_num
  refine ⟨A, hA0, hAadd, hA4, ?_⟩
  set X := pointBase ρ P with hX
  set Y := X.filter fun x => x ∈ A with hY
  have hmemY : ∀ y, y ∈ Y ↔ y ∈ X ∧ y ∈ A := fun y => by rw [hY, mem_filter]
  have hYcard : Y.card ≤ 64 := by
    have hsub : Y ⊆ insert 0 ((P.filter fun p => f p = 0 ∧ f (ρ p) = 0).biUnion
        fun p => ({p, ρ p, p + ρ p} : Finset W)) := by
      intro y hy
      rw [hmemY] at hy
      by_cases hy0 : y = 0
      · rw [hy0]
        exact mem_insert_self _ _
      have hyX := hy.1
      rw [hX, pointBase, mem_insert] at hyX
      rcases hyX with h | hyX
      · exact absurd h hy0
      obtain ⟨p, hp, hyp⟩ := mem_biUnion.1 hyX
      refine mem_insert_of_mem (mem_biUnion.2 ⟨p, mem_filter.2 ⟨hp, ?_⟩, hyp⟩)
      have hyl : y ∈ fourLine ρ p := by
        rw [mem_insert, mem_insert, mem_singleton] at hyp
        rcases hyp with h | h | h <;> rw [h]
        · exact mem_fourLine_self ρ p
        · exact map_mem_fourLine ρ p
        · exact (fourLine ρ p).add_mem (mem_fourLine_self ρ p) (map_mem_fourLine ρ p)
      have hpM : p ∈ M := fourLine_le ρ hMρ ((hmemA y).1 hy.2) (mem_fourLine_of_mem ρ hρ hyl hy0)
      exact (hmemM p).1 hpM
    have hc := (card_le_card hsub).trans (card_insert_le _ _)
    have hb := card_biUnion_le (s := P.filter fun p => f p = 0 ∧ f (ρ p) = 0)
      (t := fun p => ({p, ρ p, p + ρ p} : Finset W))
    have h3 : ∑ p ∈ P.filter (fun p => f p = 0 ∧ f (ρ p) = 0),
        ({p, ρ p, p + ρ p} : Finset W).card ≤
        ∑ _p ∈ P.filter (fun p => f p = 0 ∧ f (ρ p) = 0), 3 :=
      sum_le_sum fun p _ => card_le_three
    rw [sum_const, smul_eq_mul] at h3
    have hk' : (P.filter fun p => f p = 0 ∧ f (ρ p) = 0).card ≤ 21 := hk
    omega
  by_contra hno
  push Not at hno
  have hsum := sum_card_filter_add_mem Y
  have hout : ∀ d ∉ A, (Y.filter fun y => y + d ∈ Y).card = 0 := by
    intro d hd
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy hyd
    apply hd
    have h1 := ((hmemY y).1 hy).2
    have h2 := ((hmemY _).1 hyd).2
    have := hAadd _ h1 _ h2
    rwa [← add_assoc, add_self_zmod_two, zero_add] at this
  have hsumA : ∑ d ∈ A, (Y.filter fun y => y + d ∈ Y).card = Y.card * Y.card := by
    rw [← hsum]
    exact sum_subset (subset_univ A) fun d _ hd => hout d hd
  have hzero : (Y.filter fun y => y + 0 ∈ Y).card = Y.card := by
    congr 1
    exact filter_true_of_mem fun y hy => by rw [add_zero]; exact hy
  have hfour : ∀ a ∈ A.erase 0, 4 ≤ (Y.filter fun y => y + a ∈ Y).card := by
    intro a ha
    rw [mem_erase] at ha
    obtain ⟨ha0, haA⟩ := ha
    by_cases haX : a ∈ X
    · obtain ⟨p, hp, hap⟩ := exists_of_mem_pointBase ρ haX ha0
      have hle : fourLine ρ a ≤ fourLine ρ p :=
        fourLine_le ρ (fun _ hy => map_mem_fourLine_of_mem ρ hρ hy) hap
      have hlY : ∀ z ∈ fourLine ρ a, z ∈ Y := fun z hz =>
        (hmemY z).2 ⟨mem_pointBase_of_mem ρ hp (hle hz),
          (hmemA z).2 (fourLine_le ρ hMρ ((hmemA a).1 haA) hz)⟩
      have hρa0 : ρ a ≠ 0 := fun h => ha0 (by
        have := hρ a
        rwa [h, map_zero, zero_add, eq_comm] at this)
      refine four_le_card_filter_of_two_pairs ha0 (hlY 0 (fourLine ρ a).zero_mem)
        (by rw [zero_add]; exact hlY a (mem_fourLine_self ρ a)) (hlY _ (map_mem_fourLine ρ a))
        (hlY _ ((fourLine ρ a).add_mem (map_mem_fourLine ρ a) (mem_fourLine_self ρ a)))
        hρa0 ?_
      rw [zero_add]
      intro h
      have h3 := hρ a
      rw [h, h, add_self_zmod_two] at h3
      exact ha0 h3
    · obtain ⟨x, hxX, hxA, hxa, y, hyX, hyA, hya, hyx, hyxa⟩ := hno a haA ha0 haX
      exact four_le_card_filter_of_two_pairs ha0 ((hmemY x).2 ⟨hxX, hxA⟩)
        ((hmemY _).2 ⟨hxa, hAadd _ hxA _ haA⟩) ((hmemY y).2 ⟨hyX, hyA⟩)
        ((hmemY _).2 ⟨hya, hAadd _ hyA _ haA⟩) hyx hyxa
  have hlow : 4 * (A.erase 0).card ≤ ∑ d ∈ A.erase 0, (Y.filter fun y => y + d ∈ Y).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hfour
  rw [← add_sum_erase _ _ hA0, hzero] at hsumA
  have hAe : (A.erase 0).card + 1 = A.card := card_erase_add_one hA0
  have hsq : Y.card * Y.card ≤ 64 * Y.card := Nat.mul_le_mul_right _ hYcard
  rw [hW] at hA4
  generalize Y.card * Y.card = m at hsumA hsq
  omega

omit [Fintype (Module.Dual (ZMod 2) W)] in
/-- At `|W| = 4096` (the space of `PG(5, 4)`): every union of shifted graphs
`S = {(x, F x + c) | x ∈ X_P, c ∈ C}` over a cap `P` with `|P| ≤ 143` and a nonempty cap `C`
has `|W × U| ≤ 8 cm (capGraph S)`: a section with at most `21` points exists by the cubic
section law (`s = 34` at `|P| ≤ 135`, `s = 36` at `136..141`, `s = 37` at `142, 143`),
and it carries a point with at most one pair. -/
theorem card_le_eight_mul_cm_of_pointBase_shift_of_le [DecidableEq W] {U : Type}
    [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hW : Fintype.card W = 4096) (hP : P.card ≤ 143)
    {S : Finset (W × U)} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ pointBase ρ P ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) (hCne : C.Nonempty) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hX : pointBase ρ (P.erase 0) = pointBase ρ P := by
    apply le_antisymm
    · exact insert_subset_insert _ (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _))
    · intro x hx
      rw [pointBase, mem_insert] at hx ⊢
      rcases hx with h | hx
      · exact Or.inl h
      obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hx
      by_cases hp0 : p = 0
      · left
        rw [hp0, map_zero, add_zero, mem_insert, mem_insert, mem_singleton] at hxp
        rcases hxp with h | h | h <;> exact h
      · exact Or.inr (mem_biUnion.2 ⟨p, mem_erase.2 ⟨hp0, hp⟩, hxp⟩)
  have h0 : (0 : W) ∉ P.erase 0 := fun h => (mem_erase.1 h).1 rfl
  have hd' : ∀ p ∈ P.erase 0, ∀ q ∈ P.erase 0, p ≠ q → q ∉ fourLine ρ p :=
    fun p hp q hq => hPdist p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)
  have hc' : ∀ p ∈ P.erase 0, ∀ q ∈ P.erase 0, ∀ r ∈ P.erase 0, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q :=
    fun p hp q hq r hr => hPcap p (mem_of_mem_erase hp) q (mem_of_mem_erase hq) r
      (mem_of_mem_erase hr)
  have hP' : (P.erase 0).card ≤ 143 := (card_erase_le).trans hP
  obtain ⟨f, -, hk⟩ :
      ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ (P.erase 0) f ≤ 21 := by
    have hx0 : (0 : ℤ) ≤ ((P.erase 0).card : ℤ) := Nat.cast_nonneg _
    have hx143 : ((P.erase 0).card : ℤ) ≤ 143 := by exact_mod_cast hP'
    rcases le_or_gt ((P.erase 0).card : ℤ) 135 with h1 | h1
    · refine exists_sectionCount_le_twenty_one ρ hρ h0 hd' hc' 34 ?_
      rw [hW]
      push_cast
      set x : ℤ := ((P.erase 0).card : ℤ)
      have hq : 0 < 21 * x ^ 2 - 4708 * x + 264680 := by nlinarith [sq_nonneg (21 * x - 2354)]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) hq.le]
    rcases le_or_gt ((P.erase 0).card : ℤ) 141 with h2 | h2
    · refine exists_sectionCount_le_twenty_one ρ hρ h0 hd' hc' 36 ?_
      rw [hW]
      push_cast
      set x : ℤ := ((P.erase 0).card : ℤ)
      have ha : 0 ≤ x - 132 := by linarith
      have hb : 0 ≤ 141 - x := by linarith
      have hc : 0 ≤ 21 * x - 2150 := by linarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) hc]
    · refine exists_sectionCount_le_twenty_one ρ hρ h0 hd' hc' 37 ?_
      rw [hW]
      push_cast
      set x : ℤ := ((P.erase 0).card : ℤ)
      have ha : 0 ≤ x - 140 := by linarith
      have hb : 0 ≤ 143 - x := by linarith
      have hc : 0 ≤ 21 * x - 2110 := by linarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) hc]
  obtain ⟨A, hA0, hAadd, hA4, a, haA, ha0, haX, hpair⟩ :=
    exists_pair_free_of_sectionCount_le ρ hρ f hk hW
  rw [hX] at haX hpair
  exact card_le_eight_mul_cm_of_shift_pair hS hC hCne hA0 hAadd hA4 haA ha0 haX hpair

end SectionMoments

end HadwigerAndPlane
