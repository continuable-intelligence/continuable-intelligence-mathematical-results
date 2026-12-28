import HadwigerAndPlane.CapOrderThreeSplit
import HadwigerAndPlane.CapAnnihilatorFlat
import HadwigerAndPlane.CapPlaneBridge

set_option autoImplicit false

/-!
# Elations of a 2-saturated cap with ten points on the axis

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, so that W is a space over F₄ and
⟨p⟩ = fourLine ρ p is the point of p. A cap P is a set of representatives on distinct points with
no three on a line; sec x counts the ordered pairs (p, q) of distinct points of P with
x ∈ ⟨p⟩ + ⟨q⟩. An elation is 1 + N with N ρ-linear, N (N x) = 0 and image of N the point ⟨c⟩;
its axis is the kernel of N, and x is normalized when N x = c.

* sum_bitSign_on_capLines: over the union of the points of P the sign sum of h is
  1 + 4 k - |P|, k = sectionCount ρ P h.
* sum_bitSign_off_capLines_mul_secants: off the points of P,
  ∑ bitSign (h x) sec x = 16 k (k - 1) - 8 k (|P| - 1) + |P| (|P| - 1).
* four_mul_ite_normal_eq: on ⟨c⟩, for g c = 0 and g (ρ c) = 1,
  4 [y = c] = 1 + χ(g y) - χ(g (ρ y)) - χ(g y + g (ρ y)).
* sectionCount_comp_elation: sectionCount is invariant under composition with 1 + N when 1 + N
  preserves P.
* sum_sq_sum_bitSign_normal_cap: Parseval over the functionals vanishing on ⟨c⟩ for the
  normalized vectors on the points of P.
* card_normal_capLines: there are |P| - t normalized vectors on the points of P, t the number of
  points of P on the axis.
* sq_sum_ite_normal_bitSign_le: at |W| = 1024, |P| = 22, t = 10 and P 2-saturated, every sign
  sum over the normalized vectors has square at most 16.
* false_of_elation_axis_ten: no 2-saturated 22-cap with |W| = 1024 is preserved by an elation
  with 10 points of the cap on the axis (Parseval gives the mean square 2 · 12 = 24 > 16).
-/

namespace HadwigerAndPlane

open Finset

section ElationAxisTen

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The four vectors of the line ⟨c⟩. -/
theorem mem_fourLine_four_cases (ρ : W →ₗ[ZMod 2] W) {c y : W} (hy : y ∈ fourLine ρ c) :
    y = 0 ∨ y = c ∨ y = ρ c ∨ y = c + ρ c := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;> simp

open Classical in
/-- The sign sum of a functional over a submodule V: |V| when it vanishes on V, else 0. -/
theorem sum_bitSign_mem_submodule [Fintype W] (V : Submodule (ZMod 2) W)
    (h : Module.Dual (ZMod 2) W) :
    ∑ x ∈ univ.filter (fun x : W => x ∈ V), bitSign (h x) =
      if ∀ v ∈ V, h v = 0 then (Nat.card V : ℤ) else 0 := by
  split_ifs with hV
  · have h1 : ∀ x ∈ univ.filter (fun x : W => x ∈ V), bitSign (h x) = 1 := by
      intro x hx
      rw [hV x (mem_filter.1 hx).2]
      exact if_pos rfl
    rw [sum_congr rfl h1, sum_const, card_filter_mem_eq_natCard, nsmul_eq_mul, mul_one]
  · push Not at hV
    obtain ⟨v, hv, hv1⟩ := hV
    refine sum_bitSign_eq_zero_of_invariant (fun y hy => ?_)
      (eq_one_of_ne_zero_of_zmod_two hv1)
    rw [mem_filter] at hy ⊢
    exact ⟨mem_univ _, V.add_mem hy.2 hv⟩

open Classical in
/-- The sign sum over a line ⟨p⟩, p ≠ 0: 4 when h vanishes at p and ρ p, else 0. -/
theorem sum_bitSign_mem_fourLine [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {p : W} (hp : p ≠ 0) (h : Module.Dual (ZMod 2) W) :
    ∑ x ∈ univ.filter (fun x : W => x ∈ fourLine ρ p), bitSign (h x) =
      if h p = 0 ∧ h (ρ p) = 0 then 4 else 0 := by
  rw [sum_bitSign_mem_submodule, natCard_fourLine_eq_four ρ hρ hp]
  simp only [forall_fourLine_iff]
  norm_num

open Classical in
/-- Over the union of the points of a cap the sign sum of h is 1 + 4 k - |P|. -/
theorem sum_bitSign_on_capLines [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) (hPne : P.Nonempty)
    (h : Module.Dual (ZMod 2) W) :
    ∑ x ∈ univ.filter (fun x : W => ∃ p ∈ P, x ∈ fourLine ρ p), bitSign (h x) =
      1 + 4 * (sectionCount ρ P h : ℤ) - P.card := by
  have hb0 : bitSign (h 0) = 1 := by rw [map_zero]; exact if_pos rfl
  have hpt : ∀ x : W, (if ∃ p ∈ P, x ∈ fourLine ρ p then bitSign (h x) else 0) =
      (if x = 0 then 1 else 0) + ∑ p ∈ P, ((if x ∈ fourLine ρ p then bitSign (h x) else 0) -
        (if x = 0 then 1 else 0)) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨p0, hp0⟩ := hPne
      have hex : ∃ p ∈ P, (0 : W) ∈ fourLine ρ p := ⟨p0, hp0, (fourLine ρ p0).zero_mem⟩
      have hz : ∑ p ∈ P, ((if (0 : W) ∈ fourLine ρ p then bitSign (h 0) else 0) -
          (if (0 : W) = 0 then (1 : ℤ) else 0)) = 0 :=
        sum_eq_zero fun p _ => by rw [if_pos (fourLine ρ p).zero_mem, if_pos rfl, hb0, sub_self]
      rw [hz, if_pos hex, if_pos rfl, hb0, add_zero]
    · rw [if_neg hx0, zero_add]
      simp only [sub_zero]
      split_ifs with hex
      · obtain ⟨p, hp, hxp⟩ := hex
        rw [sum_eq_single p]
        · rw [if_pos hxp]
        · intro q hq hqp
          rw [if_neg]
          intro hxq
          exact hqp (eq_of_mem_fourLine ρ hρ hPdist hq hp hxq hxp hx0)
        · intro hpP
          exact absurd hp hpP
      · push Not at hex
        symm
        refine sum_eq_zero fun p hp => ?_
        rw [if_neg (hex p hp)]
  rw [sum_filter, sum_congr rfl fun x _ => hpt x, sum_add_distrib, sum_ite_eq' univ (0 : W)
    (fun _ => (1 : ℤ)), if_pos (mem_univ _), sum_comm]
  have hline : ∀ p ∈ P, ∑ x : W, ((if x ∈ fourLine ρ p then bitSign (h x) else 0) -
      (if x = 0 then 1 else 0)) = (if h p = 0 ∧ h (ρ p) = 0 then 4 else 0) - 1 := by
    intro p hp
    have hp0 : p ≠ 0 := fun e => hP0 (e ▸ hp)
    rw [sum_sub_distrib, ← sum_filter, sum_bitSign_mem_fourLine ρ hρ hp0,
      sum_ite_eq' univ (0 : W) (fun _ => (1 : ℤ)), if_pos (mem_univ _)]
  rw [sum_congr rfl hline, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  have hk : ∑ p ∈ P, (if h p = 0 ∧ h (ρ p) = 0 then (4 : ℤ) else 0) =
      4 * (sectionCount ρ P h : ℤ) := by
    rw [sectionCount, ← sum_boole, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    split_ifs <;> norm_num
  rw [hk]
  ring

open Classical in
/-- One secant pair: off the points of P, the sign sum of h over ⟨p⟩ + ⟨q⟩ is
16 a_p a_q - 4 a_p - 4 a_q + 1, where a_p = 1 when h vanishes on ⟨p⟩ and 0 otherwise. -/
theorem sum_bitSign_off_capLines_mul_mem_sup [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {p q : W} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) (h : Module.Dual (ZMod 2) W) :
    ∑ x ∈ univ.filter (fun x : W => ¬ ∃ r ∈ P, x ∈ fourLine ρ r),
      bitSign (h x) * (if x ∈ fourLine ρ p ⊔ fourLine ρ q then 1 else 0) =
      16 * (if h p = 0 ∧ h (ρ p) = 0 then 1 else 0) *
          (if h q = 0 ∧ h (ρ q) = 0 then 1 else 0) -
        4 * (if h p = 0 ∧ h (ρ p) = 0 then 1 else 0) -
        4 * (if h q = 0 ∧ h (ρ q) = 0 then 1 else 0) + 1 := by
  have hp0 : p ≠ 0 := fun e => hP0 (e ▸ hp)
  have hq0 : q ≠ 0 := fun e => hP0 (e ▸ hq)
  have hqp : q ∉ fourLine ρ p := hPdist p hp q hq hpq
  have hpt : ∀ x : W, (if ¬ ∃ r ∈ P, x ∈ fourLine ρ r then
      bitSign (h x) * (if x ∈ fourLine ρ p ⊔ fourLine ρ q then 1 else 0) else 0) =
      bitSign (h x) * (if x ∈ fourLine ρ p ⊔ fourLine ρ q then 1 else 0) -
      bitSign (h x) * (if x ∈ fourLine ρ p then 1 else 0) -
      bitSign (h x) * (if x ∈ fourLine ρ q then 1 else 0) +
      bitSign (h x) * (if x = 0 then 1 else 0) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      rw [if_neg (not_not.2 ⟨p, hp, (fourLine ρ p).zero_mem⟩),
        if_pos (fourLine ρ p ⊔ fourLine ρ q).zero_mem, if_pos (fourLine ρ p).zero_mem,
        if_pos (fourLine ρ q).zero_mem, if_pos rfl]
      ring
    · rw [if_neg hx0]
      by_cases hxp : x ∈ fourLine ρ p
      · have hxq : x ∉ fourLine ρ q := fun hxq =>
          hpq (eq_of_mem_fourLine ρ hρ hPdist hp hq hxp hxq hx0)
        rw [if_neg (not_not.2 ⟨p, hp, hxp⟩), if_pos (Submodule.mem_sup_left hxp), if_pos hxp,
          if_neg hxq]
        ring
      · by_cases hxq : x ∈ fourLine ρ q
        · rw [if_neg (not_not.2 ⟨q, hq, hxq⟩), if_pos (Submodule.mem_sup_right hxq),
            if_neg hxp, if_pos hxq]
          ring
        · rw [if_neg hxp, if_neg hxq]
          by_cases hxU : x ∈ fourLine ρ p ⊔ fourLine ρ q
          · have hoff : ¬ ∃ r ∈ P, x ∈ fourLine ρ r := by
              rintro ⟨r, hr, hxr⟩
              have hrU := mem_sup_of_mem_fourLine ρ hρ hxr hx0 hxU
              have hrp : p ≠ r := fun e => hxp (e ▸ hxr)
              have hrq : q ≠ r := fun e => hxq (e ▸ hxr)
              exact hPcap p hp q hq r hr hpq hrp hrq hrU
            rw [if_pos hoff, if_pos hxU]
            ring
          · rw [if_neg hxU]
            split_ifs <;> ring
  rw [sum_filter, sum_congr rfl fun x _ => hpt x]
  simp only [sum_add_distrib, sum_sub_distrib]
  have hsub : ∀ (V : Submodule (ZMod 2) W),
      ∑ x : W, bitSign (h x) * (if x ∈ V then 1 else 0) =
        ∑ x ∈ univ.filter (fun x : W => x ∈ V), bitSign (h x) := by
    intro V
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have h0 : ∑ x : W, bitSign (h x) * (if x = 0 then (1 : ℤ) else 0) = 1 := by
    rw [sum_eq_single (0 : W)]
    · rw [if_pos rfl, map_zero, mul_one]
      exact if_pos rfl
    · intro x _ hx
      rw [if_neg hx, mul_zero]
    · intro h0
      exact absurd (mem_univ _) h0
  rw [hsub, hsub, hsub, sum_bitSign_mem_fourLine ρ hρ hp0, sum_bitSign_mem_fourLine ρ hρ hq0,
    sum_bitSign_mem_submodule, natCard_sup_fourLine_pair ρ hρ hp0 hq0 hqp, h0]
  simp only [forall_sup_iff, forall_fourLine_iff]
  split_ifs <;> simp_all

omit [AddCommGroup W] [Module (ZMod 2) W] in
open Classical in
/-- A sum over the ordered pairs of distinct elements. -/
theorem sum_offDiag_eq_sum_sum_sub (s : Finset W) (f : W → W → ℤ) :
    ∑ pq ∈ s.offDiag, f pq.1 pq.2 = ∑ p ∈ s, ∑ q ∈ s, f p q - ∑ p ∈ s, f p p := by
  have e : s.offDiag = (s ×ˢ s).filter (fun pq : W × W => pq.1 ≠ pq.2) := by
    ext pq
    simp [mem_offDiag, mem_product, and_assoc]
  rw [e, sum_filter, sum_product, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h1 : ∑ q ∈ s, (if p ≠ q then f p q else 0) =
      ∑ q ∈ s, f p q - ∑ q ∈ s, (if p = q then f p q else 0) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases hpq : p = q <;> simp [hpq]
  rw [h1, sum_ite_eq, if_pos hp]

open Classical in
/-- Off the points of a cap, ∑ bitSign (h x) sec x = 16 k (k - 1) - 8 k (|P| - 1) + |P| (|P| - 1),
where sec x counts the ordered secant pairs through x and k = sectionCount ρ P h. -/
theorem sum_bitSign_off_capLines_mul_secants [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (h : Module.Dual (ZMod 2) W) :
    ∑ x ∈ univ.filter (fun x : W => ¬ ∃ r ∈ P, x ∈ fourLine ρ r),
      bitSign (h x) * ((P.offDiag.filter fun pq : W × W =>
        x ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card : ℤ) =
      16 * (sectionCount ρ P h : ℤ) * (sectionCount ρ P h - 1) -
        8 * (sectionCount ρ P h : ℤ) * (P.card - 1) + (P.card : ℤ) * (P.card - 1) := by
  have hcard : ∀ x : W, ((P.offDiag.filter fun pq : W × W =>
      x ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card : ℤ) =
      ∑ pq ∈ P.offDiag, (if x ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2 then 1 else 0) := by
    intro x
    rw [sum_boole]
  simp only [hcard, mul_sum]
  rw [sum_comm]
  set a : W → ℤ := fun p => if h p = 0 ∧ h (ρ p) = 0 then 1 else 0 with ha
  have hpair : ∀ pq ∈ P.offDiag,
      ∑ x ∈ univ.filter (fun x : W => ¬ ∃ r ∈ P, x ∈ fourLine ρ r),
        bitSign (h x) * (if x ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2 then 1 else 0) =
      16 * a pq.1 * a pq.2 - 4 * a pq.1 - 4 * a pq.2 + 1 := by
    intro pq hpq
    rw [mem_offDiag] at hpq
    exact sum_bitSign_off_capLines_mul_mem_sup ρ hρ hP0 hPdist hPcap hpq.1 hpq.2.1 hpq.2.2 h
  rw [sum_congr rfl hpair,
    sum_offDiag_eq_sum_sum_sub P (fun p q => 16 * a p * a q - 4 * a p - 4 * a q + 1)]
  have hk : ∑ p ∈ P, a p = (sectionCount ρ P h : ℤ) := by
    rw [sectionCount, ← sum_boole]
  have hsq : ∀ p, a p * a p = a p := by
    intro p
    simp only [ha]
    split_ifs <;> norm_num
  have hdiag : ∑ p ∈ P, (16 * a p * a p - 4 * a p - 4 * a p + 1) = 8 * ∑ p ∈ P, a p + P.card := by
    have e : ∀ p ∈ P, 16 * a p * a p - 4 * a p - 4 * a p + 1 = 8 * a p + 1 := by
      intro p _
      rw [mul_assoc, hsq]
      ring
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  have hdouble : ∑ p ∈ P, ∑ q ∈ P, (16 * a p * a q - 4 * a p - 4 * a q + 1) =
      16 * (∑ p ∈ P, a p) * (∑ p ∈ P, a p) - 8 * (∑ p ∈ P, a p) * P.card +
        (P.card : ℤ) * P.card := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
      ← sum_mul]
    ring
  rw [hdiag, hdouble, hk]
  ring

open Classical in
/-- On the line ⟨c⟩, with g c = 0 and g (ρ c) = 1, the indicator of c is a sign combination:
4 [y = c] = 1 + bitSign (g y) - bitSign (g (ρ y)) - bitSign (g y + g (ρ y)).
The value tables of ZMod 2 are checked by decide. -/
theorem four_mul_ite_normal_eq (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {c y : W}
    (hc : c ≠ 0) (hy : y ∈ fourLine ρ c) (g : Module.Dual (ZMod 2) W) (hg0 : g c = 0)
    (hg1 : g (ρ c) = 1) :
    4 * (if y = c then (1 : ℤ) else 0) =
      1 + bitSign (g y) - bitSign (g (ρ y)) - bitSign (g y + g (ρ y)) := by
  have hρc : ρ c ≠ c := fun e => hc (eq_zero_of_rho_eq_self ρ hρ e)
  have hρc0 : ρ c ≠ 0 := fun e => hc (eq_zero_of_rho_eq_zero ρ hρ e)
  have hb0 : bitSign (0 : ZMod 2) = 1 := if_pos rfl
  have hb1 : bitSign (1 : ZMod 2) = -1 := if_neg one_ne_zero
  have hgρρ : g (ρ (ρ c)) = 1 := by
    rw [hρ, map_add, hg0, hg1, add_zero]
  rcases mem_fourLine_four_cases ρ hy with e | e | e | e <;> rw [e]
  · simp only [if_neg (Ne.symm hc), map_zero, add_zero, hb0]
    ring
  · rw [if_pos rfl, hg0, hg1, zero_add, hb0, hb1]
    ring
  · have h2 : g (ρ c) + g (ρ (ρ c)) = 0 := by rw [hg1, hgρρ]; decide
    rw [if_neg hρc, h2, hg1, hgρρ, hb0, hb1]
    ring
  · have hne : c + ρ c ≠ c := fun e => hρc0 (by
      have e2 : c + ρ c + c = c + c := by rw [e]
      rwa [add_comm c (ρ c), add_assoc, add_self_zmod_two, add_zero] at e2)
    have h1 : g (c + ρ c) = 1 := by rw [map_add, hg0, hg1, zero_add]
    have h2 : g (ρ (c + ρ c)) = 0 := by
      rw [map_add, map_add, hg1, hgρρ]
      decide
    rw [if_neg hne, h1, h2, add_zero, hb0, hb1]
    ring

/-- An elation σ = 1 + N (N ρ-linear, N² = 0) preserving the points of a cap P leaves every section
count unchanged: sectionCount ρ P (h ∘ σ) = sectionCount ρ P h. -/
theorem sectionCount_comp_elation (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hNρ : ∀ x, N (ρ x) = ρ (N x)) (hNN : ∀ x, N (N x) = 0) {P : Finset W}
    (hP0 : (0 : W) ∉ P) (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, p + N p ∈ fourLine ρ q) (h : Module.Dual (ZMod 2) W) :
    sectionCount ρ P (h.comp (LinearMap.id + N)) = sectionCount ρ P h := by
  classical
  set σ : W →ₗ[ZMod 2] W := LinearMap.id + N with hσdef
  have hσ : ∀ x, σ x = x + N x := fun x => rfl
  have hσσ : ∀ x, σ (σ x) = x := by
    intro x
    rw [hσ, hσ, map_add, hNN, add_zero, add_assoc, add_self_zmod_two, add_zero]
  have hσρ : ∀ x, σ (ρ x) = ρ (σ x) := by
    intro x
    rw [hσ, hσ, hNρ, map_add]
  have hσ0 : ∀ x, x ≠ 0 → σ x ≠ 0 := by
    intro x hx e
    apply hx
    rw [← hσσ x, e, map_zero]
  have hσL : ∀ {v w : W}, v ∈ fourLine ρ w → σ v ∈ fourLine ρ (σ w) := by
    intro v w hv
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
    rw [map_add, map_smul, map_smul, hσρ]
    exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
  have hlineρ : ∀ {r : W}, ∀ y ∈ fourLine ρ r, ρ y ∈ fourLine ρ r :=
    fun y hy => map_mem_fourLine_of_mem ρ hρ hy
  have hlineEq : ∀ {u v : W}, u ≠ 0 → u ∈ fourLine ρ v → fourLine ρ u = fourLine ρ v := by
    intro u v hu huv
    exact le_antisymm (fourLine_le ρ hlineρ huv)
      (fourLine_le ρ hlineρ (mem_fourLine_of_mem ρ hρ huv hu))
  let τ : W → W := fun p => if hp : p ∈ P then Classical.choose (hinv p hp) else p
  have hτP : ∀ p ∈ P, τ p ∈ P := by
    intro p hp
    simp only [τ, dif_pos hp]
    exact (Classical.choose_spec (hinv p hp)).1
  have hτL : ∀ p ∈ P, σ p ∈ fourLine ρ (τ p) := by
    intro p hp
    simp only [τ, dif_pos hp]
    exact (Classical.choose_spec (hinv p hp)).2
  have hp0 : ∀ p ∈ P, p ≠ 0 := fun p hp e => hP0 (e ▸ hp)
  have hτLeq : ∀ p ∈ P, fourLine ρ (σ p) = fourLine ρ (τ p) :=
    fun p hp => hlineEq (hσ0 p (hp0 p hp)) (hτL p hp)
  have hττ : ∀ p ∈ P, τ (τ p) = p := by
    intro p hp
    have h1 : τ p ∈ fourLine ρ (σ p) := by
      rw [hτLeq p hp]
      exact mem_fourLine_self ρ (τ p)
    have h2 : σ (τ p) ∈ fourLine ρ p := by
      have := hσL h1
      rwa [hσσ] at this
    have h3 := hτL (τ p) (hτP p hp)
    exact (eq_of_mem_fourLine ρ hρ hPdist hp (hτP _ (hτP p hp)) h2 h3
      (hσ0 _ (hp0 _ (hτP p hp)))).symm
  have hcond : ∀ p ∈ P, ((h.comp σ) p = 0 ∧ (h.comp σ) (ρ p) = 0) ↔
      (h (τ p) = 0 ∧ h (ρ (τ p)) = 0) := by
    intro p hp
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hσρ, ← forall_fourLine_iff,
      ← forall_fourLine_iff, hτLeq p hp]
  unfold sectionCount
  refine card_nbij' τ τ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter] at hp ⊢
    exact ⟨hτP p hp.1, (hcond p hp.1).1 hp.2⟩
  · intro q hq
    simp only [mem_coe, mem_filter] at hq ⊢
    refine ⟨hτP q hq.1, (hcond (τ q) (hτP q hq.1)).2 ?_⟩
    rw [hττ q hq.1]
    exact hq.2
  · intro p hp
    simp only [mem_coe, mem_filter] at hp
    exact hττ p hp.1
  · intro q hq
    simp only [mem_coe, mem_filter] at hq
    exact hττ q hq.1

/-- The values of g (g c = 0, g (ρ c) = 1) along the orbit of a nonzero vector e of ⟨c⟩ under ρ:
(g e, g (ρ e), g (ρ (ρ e))) is (0, 1, 1), (1, 1, 0) or (1, 0, 1).
The value tables of ZMod 2 are checked by decide. -/
theorem normal_triple_cases (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {c e : W}
    (he : e = c ∨ e = ρ c ∨ e = c + ρ c) (g : Module.Dual (ZMod 2) W) (hg0 : g c = 0)
    (hg1 : g (ρ c) = 1) :
    (g e = 0 ∧ g (ρ e) = 1 ∧ g (ρ (ρ e)) = 1) ∨ (g e = 1 ∧ g (ρ e) = 1 ∧ g (ρ (ρ e)) = 0) ∨
      (g e = 1 ∧ g (ρ e) = 0 ∧ g (ρ (ρ e)) = 1) := by
  have hgρρ : g (ρ (ρ c)) = 1 := by rw [hρ, map_add, hg0, hg1, add_zero]
  have hgρρρ : g (ρ (ρ (ρ c))) = 0 := by rw [rho_rho_rho ρ hρ, hg0]
  rcases he with e1 | e1 | e1 <;> rw [e1]
  · exact Or.inl ⟨hg0, hg1, hgρρ⟩
  · exact Or.inr (Or.inl ⟨hg1, hgρρ, hgρρρ⟩)
  · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
    · rw [map_add, hg0, hg1, zero_add]
    · rw [map_add, map_add, hg1, hgρρ]
      decide
    · rw [map_add, map_add, map_add, hgρρ, hgρρρ]
      decide

/-- A nonzero vector of ⟨c⟩ is c, ρ c or c + ρ c. -/
theorem eq_normal_of_mem_fourLine (ρ : W →ₗ[ZMod 2] W) {c y : W} (hy : y ∈ fourLine ρ c)
    (hy0 : y ≠ 0) : y = c ∨ y = ρ c ∨ y = c + ρ c := by
  rcases mem_fourLine_four_cases ρ hy with e | e | e | e
  · exact absurd e hy0
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)

open Classical in
/-- A point p off the axis (N p ≠ 0) lies in exactly one of the four sections of g, g + g N,
g + g ρ N, g + g N + g ρ N.
The value tables of ZMod 2 are checked by decide. -/
theorem sum_four_sections_of_ne (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hNρ : ∀ x, N (ρ x) = ρ (N x)) {c p : W} (hNp : N p = c ∨ N p = ρ c ∨ N p = c + ρ c)
    (g : Module.Dual (ZMod 2) W) (hg0 : g c = 0) (hg1 : g (ρ c) = 1) :
    (if g p = 0 ∧ g (ρ p) = 0 then (1 : ℤ) else 0) +
      (if (g + g.comp N) p = 0 ∧ (g + g.comp N) (ρ p) = 0 then 1 else 0) +
      (if (g + g.comp (ρ ∘ₗ N)) p = 0 ∧ (g + g.comp (ρ ∘ₗ N)) (ρ p) = 0 then 1 else 0) +
      (if (g + g.comp N + g.comp (ρ ∘ₗ N)) p = 0 ∧
        (g + g.comp N + g.comp (ρ ∘ₗ N)) (ρ p) = 0 then 1 else 0) = 1 := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hNρ]
  rcases normal_triple_cases ρ hρ hNp g hg0 hg1 with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ <;>
    rw [hu, hv, hw] <;>
    rcases zmodTwo_cases (g p) with ha | ha <;> rcases zmodTwo_cases (g (ρ p)) with hb | hb <;>
    rw [ha, hb] <;> decide

open Classical in
/-- Summed over P: k(g) + k(g + g N) + k(g + g ρ N) + k(g + g N + g ρ N) =
4 #{p : N p = 0, g vanishes on ⟨p⟩} + #{p : N p ≠ 0}. -/
theorem sum_sectionCount_four_elation (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hNρ : ∀ x, N (ρ x) = ρ (N x)) {c : W} (hNc : ∀ x, N x ∈ fourLine ρ c) (P : Finset W)
    (g : Module.Dual (ZMod 2) W) (hg0 : g c = 0) (hg1 : g (ρ c) = 1) :
    (sectionCount ρ P g : ℤ) + sectionCount ρ P (g + g.comp N) +
        sectionCount ρ P (g + g.comp (ρ ∘ₗ N)) +
        sectionCount ρ P (g + g.comp N + g.comp (ρ ∘ₗ N)) =
      4 * ((P.filter fun p => N p = 0 ∧ g p = 0 ∧ g (ρ p) = 0).card : ℤ) +
        (P.filter fun p => N p ≠ 0).card := by
  simp only [sectionCount]
  rw [← sum_boole, ← sum_boole, ← sum_boole, ← sum_boole, ← sum_boole, ← sum_boole, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hNp : N p = 0
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, hNρ, hNp, map_zero, add_zero,
      true_and]
    split_ifs <;> simp_all
  · have h1 := sum_four_sections_of_ne ρ N hρ hNρ
      (eq_normal_of_mem_fourLine ρ (hNc p) hNp) g hg0 hg1
    rw [h1, if_neg (fun h => hNp h.1), if_pos hNp]
    ring

open Classical in
/-- For φ ∈ {g, g ρ, g + g ρ}, the section of φ ∘ N is the set of points of P on the axis.
The value tables of ZMod 2 are checked by decide. -/
theorem sectionCount_comp_normal (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hNρ : ∀ x, N (ρ x) = ρ (N x)) {c : W} (hNc : ∀ x, N x ∈ fourLine ρ c) (P : Finset W)
    (g : Module.Dual (ZMod 2) W) (hg0 : g c = 0) (hg1 : g (ρ c) = 1)
    {φ : Module.Dual (ZMod 2) W} (hφ : φ = g ∨ φ = g.comp ρ ∨ φ = g + g.comp ρ) :
    sectionCount ρ P (φ.comp N) = (P.filter fun p => N p = 0).card := by
  unfold sectionCount
  congr 1
  refine filter_congr fun p _ => ?_
  simp only [LinearMap.comp_apply, hNρ]
  constructor
  · intro h
    by_contra hNp
    rcases normal_triple_cases ρ hρ (eq_normal_of_mem_fourLine ρ (hNc p) hNp) g hg0 hg1 with
      ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ <;>
    rcases hφ with rfl | rfl | rfl <;>
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hu, hv, hw] at h <;>
    revert h <;> decide
  · intro h
    rw [h, map_zero, map_zero, map_zero]
    exact ⟨rfl, rfl⟩

open Classical in
/-- A point off the points of a 2-saturated cap carries at least 4 ordered secant pairs. -/
theorem four_le_secantPairs_of_twoSaturated {P : Finset W} (ρ : W →ₗ[ZMod 2] W)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    {x : W} (hx0 : x ≠ 0) (hoff : ¬ ∃ r ∈ P, x ∈ fourLine ρ r) :
    4 ≤ (P.offDiag.filter fun pq : W × W => x ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
  push Not at hoff
  obtain ⟨p, hp, q, hq, p', hp', q', hq', hpq, hpq', hne1, hne2, hx1, hx2⟩ := hsat x hx0 hoff
  have hsub : ({(p, q), (q, p), (p', q'), (q', p')} : Finset (W × W)) ⊆
      P.offDiag.filter fun pq : W × W => x ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2 := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [mem_filter, mem_offDiag]
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨⟨hp, hq, hpq⟩, hx1⟩
    · exact ⟨⟨hq, hp, Ne.symm hpq⟩, by rw [sup_comm]; exact hx1⟩
    · exact ⟨⟨hp', hq', hpq'⟩, hx2⟩
    · exact ⟨⟨hq', hp', Ne.symm hpq'⟩, by rw [sup_comm]; exact hx2⟩
  have hcard : ({(p, q), (q, p), (p', q'), (q', p')} : Finset (W × W)).card = 4 := by
    have h4 : (p', q') ≠ (q', p') := fun h => hpq' (Prod.ext_iff.1 h).1
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h4]
    · simp only [mem_insert, mem_singleton, not_or, Prod.ext_iff]
      exact ⟨fun h => hne2 ⟨h.2, h.1⟩, fun h => hne1 ⟨h.2, h.1⟩⟩
    · simp only [mem_insert, mem_singleton, not_or, Prod.ext_iff]
      exact ⟨fun h => hpq h.1, fun h => hne1 h, fun h => hne2 h⟩
  rw [← hcard]
  exact card_le_card hsub

/-- A functional with a value 1 has sign sum 0 over W. -/
theorem sum_bitSign_univ_eq_zero [Fintype W] {h : Module.Dual (ZMod 2) W} {v : W}
    (hv : h v = 1) : ∑ x : W, bitSign (h x) = 0 :=
  sum_bitSign_eq_zero_of_invariant (fun _ _ => mem_univ _) hv

open Classical in
/-- Off the points of a cap: ∑ bitSign (h x) (sec x - 4) = Φ(k) - 4 (∑_W bitSign h - (1 + 4k - |P|))
with Φ(k) = 16 k (k - 1) - 8 k (|P| - 1) + |P| (|P| - 1). -/
theorem sum_bitSign_off_capLines_mul_sub_four [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q) (hPne : P.Nonempty)
    (h : Module.Dual (ZMod 2) W) :
    ∑ x ∈ univ.filter (fun x : W => ¬ ∃ r ∈ P, x ∈ fourLine ρ r),
      bitSign (h x) * (((P.offDiag.filter fun pq : W × W =>
        x ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card : ℤ) - 4) =
      16 * (sectionCount ρ P h : ℤ) * (sectionCount ρ P h - 1) -
        8 * (sectionCount ρ P h : ℤ) * (P.card - 1) + (P.card : ℤ) * (P.card - 1) -
        4 * (∑ x : W, bitSign (h x) - (1 + 4 * (sectionCount ρ P h : ℤ) - P.card)) := by
  have hsplit := sum_filter_add_sum_filter_not univ (fun x : W => ∃ r ∈ P, x ∈ fourLine ρ r)
    (fun x => bitSign (h x))
  rw [sum_bitSign_on_capLines ρ hρ hP0 hPdist hPne h] at hsplit
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_bitSign_off_capLines_mul_secants ρ hρ hP0 hPdist hPcap h, ← sum_mul]
  linear_combination (-4 : ℤ) * hsplit

open Classical in
/-- On the line ⟨c⟩ the indicator of c turns g into four sign characters:
4 [N x = c] bitSign (g x) = χ(g) + χ(g + g N) - χ(g + g ρ N) - χ(g + g N + g ρ N). -/
theorem four_mul_ite_mul_bitSign_eq (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {c : W} (hc : c ≠ 0) (hNc : ∀ x, N x ∈ fourLine ρ c) (g : Module.Dual (ZMod 2) W)
    (hg0 : g c = 0) (hg1 : g (ρ c) = 1) (x : W) :
    4 * ((if N x = c then (1 : ℤ) else 0) * bitSign (g x)) =
      bitSign (g x) + bitSign ((g + g.comp N) x) - bitSign ((g + g.comp (ρ ∘ₗ N)) x) -
        bitSign ((g + g.comp N + g.comp (ρ ∘ₗ N)) x) := by
  rw [← mul_assoc, four_mul_ite_normal_eq ρ hρ hc (hNc x) g hg0 hg1]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, bitSign_add]
  ring

open Classical in
/-- The same with the trivial character:
4 [N x = c] = 1 + χ(g N) - χ(g ρ N) - χ(g N + g ρ N). -/
theorem four_mul_ite_eq_comp (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {c : W} (hc : c ≠ 0) (hNc : ∀ x, N x ∈ fourLine ρ c) (g : Module.Dual (ZMod 2) W)
    (hg0 : g c = 0) (hg1 : g (ρ c) = 1) (x : W) :
    4 * (if N x = c then (1 : ℤ) else 0) =
      bitSign ((0 : Module.Dual (ZMod 2) W) x) + bitSign ((g.comp N) x) -
        bitSign ((g.comp (ρ ∘ₗ N)) x) - bitSign ((g.comp N + g.comp (ρ ∘ₗ N)) x) := by
  rw [four_mul_ite_normal_eq ρ hρ hc (hNc x) g hg0 hg1]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  rfl

/-- Two vectors with the same nonzero image under N on one point ⟨t⟩ are equal: their difference
lies on ⟨t⟩ and in the kernel of N, which would put ⟨t⟩ inside the kernel. -/
theorem eq_of_mem_fourLine_of_map_eq (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hNρ : ∀ x, N (ρ x) = ρ (N x)) {t u v : W} (hu : u ∈ fourLine ρ t) (hv : v ∈ fourLine ρ t)
    (huv : N u = N v) (hNu : N u ≠ 0) : u = v := by
  by_contra hne
  have hd0 : u + v ≠ 0 := fun h => hne (by
    calc u = u + v + v := by rw [add_assoc, add_self_zmod_two, add_zero]
      _ = v := by rw [h, zero_add])
  have hNd : N (u + v) = 0 := by rw [map_add, huv, add_self_zmod_two]
  have hdt : u + v ∈ fourLine ρ t := (fourLine ρ t).add_mem hu hv
  have hline : fourLine ρ t ≤ fourLine ρ (u + v) :=
    fourLine_le ρ (fun _ hy => map_mem_fourLine_of_mem ρ hρ hy) (mem_fourLine_of_mem ρ hρ hdt hd0)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (hline hu)
  apply hNu
  rw [← hab, map_add, map_smul, map_smul, hNρ, hNd, map_zero, smul_zero, smul_zero, add_zero]

/-- Two normalized vectors x, y (N x = N y = c) on the points of a cap preserved by 1 + N, with
x + y on ⟨c⟩, satisfy y = x or y = x + c: otherwise x, x + c, y lie on three points of the cap on
the line ⟨x⟩ + ⟨c⟩. -/
theorem eq_or_eq_add_of_normal_cap (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hNρ : ∀ x, N (ρ x) = ρ (N x)) (hNN : ∀ x, N (N x) = 0) {c : W} (hc : c ≠ 0)
    {P : Finset W} (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, p + N p ∈ fourLine ρ q) {x y : W} (hx : N x = c)
    (hy : N y = c) (hxP : ∃ p ∈ P, x ∈ fourLine ρ p) (hyP : ∃ r ∈ P, y ∈ fourLine ρ r)
    (hxy : x + y ∈ fourLine ρ c) : y = x ∨ y = x + c := by
  have hyxy : y = x + (x + y) := by rw [← add_assoc, add_self_zmod_two, zero_add]
  by_cases h0 : x + y = 0
  · left
    rw [hyxy, h0, add_zero]
  by_cases h1 : x + y = c
  · right
    rw [hyxy, h1]
  exfalso
  obtain ⟨p, hp, hxp⟩ := hxP
  obtain ⟨r, hr, hyr⟩ := hyP
  obtain ⟨q, hq, hσq⟩ := hinv p hp
  have hNc0 : N c = 0 := by rw [← hx, hNN]
  have hxcq : x + c ∈ fourLine ρ q := by
    have hle : fourLine ρ (p + N p) ≤ fourLine ρ q :=
      fourLine_le ρ (fun _ hz => map_mem_fourLine_of_mem ρ hρ hz) hσq
    apply hle
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hxp
    refine Submodule.mem_span_pair.2 ⟨a, b, ?_⟩
    rw [← hx, ← hab]
    simp only [map_add, map_smul, hNρ, smul_add]
    abel
  have hNxc : N (x + c) = c := by rw [map_add, hx, hNc0, add_zero]
  have hsupρ : ∀ z ∈ fourLine ρ p ⊔ fourLine ρ q, ρ z ∈ fourLine ρ p ⊔ fourLine ρ q :=
    fun _ hz => map_mem_sup_of_mem ρ hρ hz
  have hcU : c ∈ fourLine ρ p ⊔ fourLine ρ q := by
    have e : c = x + (x + c) := by rw [← add_assoc, add_self_zmod_two, zero_add]
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hxp) (Submodule.mem_sup_right hxcq)
  have hyU : y ∈ fourLine ρ p ⊔ fourLine ρ q := by
    rw [hyxy]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hxp) (fourLine_le ρ hsupρ hcU hxy)
  have hy0 : y ≠ 0 := fun e => hc (by rw [← hy, e, map_zero])
  have hrU := mem_sup_of_mem_fourLine ρ hρ hyr hy0 hyU
  have hcne : N x ≠ 0 := by rw [hx]; exact hc
  have hpq : p ≠ q := by
    intro e
    rw [← e] at hxcq
    have := eq_of_mem_fourLine_of_map_eq ρ N hρ hNρ hxp hxcq (by rw [hNxc, hx]) hcne
    exact hc (by
      calc c = x + (x + c) := by rw [← add_assoc, add_self_zmod_two, zero_add]
        _ = 0 := by rw [← this, add_self_zmod_two])
  have hpr : p ≠ r := by
    intro e
    rw [← e] at hyr
    have := eq_of_mem_fourLine_of_map_eq ρ N hρ hNρ hxp hyr (by rw [hx, hy]) hcne
    exact h0 (by rw [← this, add_self_zmod_two])
  have hqr : q ≠ r := by
    intro e
    rw [← e] at hyr
    have := eq_of_mem_fourLine_of_map_eq ρ N hρ hNρ hxcq hyr (by rw [hNxc, hy])
      (by rw [hNxc]; exact hc)
    exact h1 (by rw [← this, ← add_assoc, add_self_zmod_two, zero_add])
  exact hPcap p hp q hq r hr hpq hpr hqr hrU

open Classical in
/-- Parseval over the functionals vanishing on ⟨c⟩: for the normalized vectors Pa of the points of a
cap preserved by 1 + N and any g₀ with g₀ c = 0,
∑_{l ⊥ ⟨c⟩} (∑_{x ∈ Pa} bitSign ((g₀ + l) x))² = 2 |Pa| |L|. -/
theorem sum_sq_sum_bitSign_normal_cap [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]
    (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hNρ : ∀ x, N (ρ x) = ρ (N x))
    (hNN : ∀ x, N (N x) = 0) {c : W} (hc : c ≠ 0) {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, p + N p ∈ fourLine ρ q) (g₀ : Module.Dual (ZMod 2) W)
    (hg₀ : g₀ c = 0) :
    ∑ l ∈ univ.filter (fun l : Module.Dual (ZMod 2) W => l c = 0 ∧ l (ρ c) = 0),
      (∑ x ∈ univ.filter (fun x : W => N x = c ∧ ∃ p ∈ P, x ∈ fourLine ρ p),
        bitSign ((g₀ + l) x)) ^ 2 =
      2 * ((univ.filter (fun x : W => N x = c ∧ ∃ p ∈ P, x ∈ fourLine ρ p)).card : ℤ) *
        (univ.filter (fun l : Module.Dual (ZMod 2) W => l c = 0 ∧ l (ρ c) = 0)).card := by
  set Pa := univ.filter (fun x : W => N x = c ∧ ∃ p ∈ P, x ∈ fourLine ρ p) with hPa
  set L := univ.filter (fun l : Module.Dual (ZMod 2) W => l c = 0 ∧ l (ρ c) = 0) with hL
  have hNc0 : ∀ x ∈ Pa, N c = 0 := by
    intro x hx
    rw [hPa, mem_filter] at hx
    rw [← hx.2.1, hNN]
  have hLadd : ∀ ξ ∈ L, ∀ η ∈ L, ξ + η ∈ L := by
    intro ξ hξ η hη
    rw [hL, mem_filter] at hξ hη ⊢
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [LinearMap.add_apply, hξ.2.1, hη.2.1, add_zero]
    · rw [LinearMap.add_apply, hξ.2.2, hη.2.2, add_zero]
  have hperp : ∀ z : W, (∀ l ∈ L, l z = 0) ↔ z ∈ fourLine ρ c := by
    intro z
    constructor
    · intro hz
      by_contra hzc
      obtain ⟨f, hfz, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzc inferInstance
      have hvan : ∀ y ∈ fourLine ρ c, f y = 0 := fun y hy => by
        have h : f y ∈ (fourLine ρ c).map f := ⟨y, hy, rfl⟩
        rw [hfp] at h
        exact (Submodule.mem_bot _).1 h
      have hfL : f ∈ L := by
        rw [hL, mem_filter]
        exact ⟨mem_univ _, hvan c (mem_fourLine_self ρ c), hvan (ρ c) (map_mem_fourLine ρ c)⟩
      exact hfz (hz f hfL)
    · intro hz l hl
      rw [hL, mem_filter] at hl
      exact (forall_fourLine_iff ρ l c).2 hl.2 z hz
  have hcPa : ∀ x ∈ Pa, x + c ∈ Pa := by
    intro x hx
    rw [hPa, mem_filter] at hx ⊢
    obtain ⟨-, hxc, p, hp, hxp⟩ := hx
    obtain ⟨q, hq, hσq⟩ := hinv p hp
    have hNc0' : N c = 0 := by rw [← hxc, hNN]
    refine ⟨mem_univ _, by rw [map_add, hxc, hNc0', add_zero], q, hq, ?_⟩
    have hle : fourLine ρ (p + N p) ≤ fourLine ρ q :=
      fourLine_le ρ (fun _ hz => map_mem_fourLine_of_mem ρ hρ hz) hσq
    apply hle
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hxp
    refine Submodule.mem_span_pair.2 ⟨a, b, ?_⟩
    rw [← hxc, ← hab]
    simp only [map_add, map_smul, hNρ, smul_add]
    abel
  have hxc : ∀ x : W, x ≠ x + c := fun x h => hc (by
    calc c = x + (x + c) := by rw [← add_assoc, add_self_zmod_two, zero_add]
      _ = 0 := by rw [← h, add_self_zmod_two])
  have hpt : ∀ x ∈ Pa, ∀ y ∈ Pa, bitSign (g₀ (x + y)) * ∑ l ∈ L, bitSign (l (x + y)) =
      if y = x ∨ y = x + c then (L.card : ℤ) else 0 := by
    intro x hx y hy
    rw [sum_bitSign_subgroup_dual hLadd (x + y)]
    have hx' := hx
    have hy' := hy
    rw [hPa, mem_filter] at hx' hy'
    by_cases hcase : y = x ∨ y = x + c
    · have hz : x + y = 0 ∨ x + y = c := by
        rcases hcase with e | e
        · left
          rw [e, add_self_zmod_two]
        · right
          rw [e, ← add_assoc, add_self_zmod_two, zero_add]
      have hzc : x + y ∈ fourLine ρ c := by
        rcases hz with e | e <;> rw [e]
        · exact (fourLine ρ c).zero_mem
        · exact mem_fourLine_self ρ c
      have hg : g₀ (x + y) = 0 := by
        rcases hz with e | e <;> rw [e]
        · exact map_zero g₀
        · exact hg₀
      rw [if_pos ((hperp _).2 hzc), if_pos hcase, hg]
      have hb0 : bitSign (0 : ZMod 2) = 1 := if_pos rfl
      rw [hb0, one_mul]
    · rw [if_neg hcase, if_neg, mul_zero]
      intro hall
      exact hcase (eq_or_eq_add_of_normal_cap ρ N hρ hNρ hNN hc hPcap hinv hx'.2.1 hy'.2.1
        hx'.2.2 hy'.2.2 ((hperp _).1 hall))
  have hinner : ∀ x ∈ Pa, ∑ y ∈ Pa, bitSign (g₀ (x + y)) * ∑ l ∈ L, bitSign (l (x + y)) =
      2 * (L.card : ℤ) := by
    intro x hx
    rw [sum_congr rfl (hpt x hx), sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have hfil : Pa.filter (fun y => y = x ∨ y = x + c) = {x, x + c} := by
      ext y
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (e | e)
        · exact ⟨e ▸ hx, Or.inl e⟩
        · exact ⟨e ▸ hcPa x hx, Or.inr e⟩
    rw [hfil, card_pair (hxc x)]
    norm_num
  have hexp : ∀ l ∈ L, (∑ x ∈ Pa, bitSign ((g₀ + l) x)) ^ 2 =
      ∑ x ∈ Pa, ∑ y ∈ Pa, bitSign (g₀ (x + y)) * bitSign (l (x + y)) := by
    intro l _
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← bitSign_add, ← bitSign_add, LinearMap.add_apply, LinearMap.add_apply, map_add g₀,
      map_add l]
    congr 1
    ring
  rw [sum_congr rfl hexp, sum_comm]
  have hswap : ∀ x ∈ Pa, ∑ l ∈ L, ∑ y ∈ Pa, bitSign (g₀ (x + y)) * bitSign (l (x + y)) =
      2 * (L.card : ℤ) := by
    intro x hx
    rw [sum_comm, ← hinner x hx]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
  rw [sum_congr rfl hswap, sum_const, nsmul_eq_mul]
  ring

omit [AddCommGroup W] [Module (ZMod 2) W] in
/-- For nonnegative weights a, w: |∑ a bitSign (f) w| ≤ ∑ a w. -/
theorem abs_sum_mul_bitSign_mul_le (s : Finset W) (a w : W → ℤ) (f : W → ZMod 2)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hw : ∀ x ∈ s, 0 ≤ w x) :
    |∑ x ∈ s, a x * bitSign (f x) * w x| ≤ ∑ x ∈ s, a x * w x := by
  have hb : ∀ x, bitSign (f x) = 1 ∨ bitSign (f x) = -1 := fun x => by
    unfold bitSign
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [abs_le]
  constructor
  · rw [← sum_neg_distrib]
    refine sum_le_sum fun x hx => ?_
    have h0 := mul_nonneg (ha x hx) (hw x hx)
    rcases hb x with h | h <;> rw [h] <;> nlinarith
  · refine sum_le_sum fun x hx => ?_
    have h0 := mul_nonneg (ha x hx) (hw x hx)
    rcases hb x with h | h <;> rw [h] <;> nlinarith

open Classical in
/-- The weighted form of the indicator of c:
4 ∑ [N x = c] bitSign (g x) w(x) = ∑ (χ(g) + χ(g + g N) - χ(g + g ρ N) - χ(g + g N + g ρ N)) w. -/
theorem four_mul_sum_ite_bitSign_mul (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {c : W} (hc : c ≠ 0) (hNc : ∀ x, N x ∈ fourLine ρ c) (g : Module.Dual (ZMod 2) W)
    (hg0 : g c = 0) (hg1 : g (ρ c) = 1) (s : Finset W) (w : W → ℤ) :
    4 * ∑ x ∈ s, (if N x = c then (1 : ℤ) else 0) * bitSign (g x) * w x =
      ∑ x ∈ s, bitSign (g x) * w x + ∑ x ∈ s, bitSign ((g + g.comp N) x) * w x -
        ∑ x ∈ s, bitSign ((g + g.comp (ρ ∘ₗ N)) x) * w x -
        ∑ x ∈ s, bitSign ((g + g.comp N + g.comp (ρ ∘ₗ N)) x) * w x := by
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, four_mul_ite_mul_bitSign_eq ρ N hρ hc hNc g hg0 hg1 x]
  ring

open Classical in
/-- The weighted form with the trivial character:
4 ∑ [N x = c] w(x) = ∑ (1 + χ(g N) - χ(g ρ N) - χ(g N + g ρ N)) w. -/
theorem four_mul_sum_ite_mul (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {c : W} (hc : c ≠ 0) (hNc : ∀ x, N x ∈ fourLine ρ c) (g : Module.Dual (ZMod 2) W)
    (hg0 : g c = 0) (hg1 : g (ρ c) = 1) (s : Finset W) (w : W → ℤ) :
    4 * ∑ x ∈ s, (if N x = c then (1 : ℤ) else 0) * w x =
      ∑ x ∈ s, bitSign ((0 : Module.Dual (ZMod 2) W) x) * w x +
        ∑ x ∈ s, bitSign ((g.comp N) x) * w x -
        ∑ x ∈ s, bitSign ((g.comp (ρ ∘ₗ N)) x) * w x -
        ∑ x ∈ s, bitSign ((g.comp N + g.comp (ρ ∘ₗ N)) x) * w x := by
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, four_mul_ite_eq_comp ρ N hρ hc hNc g hg0 hg1 x]
  ring

open Classical in
/-- The sections of g N, g ρ N, g N + g ρ N are the points on the axis, the section of 0 is P. -/
theorem sectionCount_normal_values (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hNρ : ∀ x, N (ρ x) = ρ (N x)) {c : W} (hNc : ∀ x, N x ∈ fourLine ρ c) (P : Finset W)
    (g : Module.Dual (ZMod 2) W) (hg0 : g c = 0) (hg1 : g (ρ c) = 1) :
    sectionCount ρ P (0 : Module.Dual (ZMod 2) W) = P.card ∧
      sectionCount ρ P (g.comp N) = (P.filter fun p => N p = 0).card ∧
      sectionCount ρ P (g.comp (ρ ∘ₗ N)) = (P.filter fun p => N p = 0).card ∧
      sectionCount ρ P (g.comp N + g.comp (ρ ∘ₗ N)) = (P.filter fun p => N p = 0).card := by
  refine ⟨?_, sectionCount_comp_normal ρ N hρ hNρ hNc P g hg0 hg1 (Or.inl rfl), ?_, ?_⟩
  · unfold sectionCount
    congr 1
    exact filter_true_of_mem fun p _ => ⟨rfl, rfl⟩
  · have e : g.comp (ρ ∘ₗ N) = (g.comp ρ).comp N := LinearMap.ext fun _ => rfl
    rw [e]
    exact sectionCount_comp_normal ρ N hρ hNρ hNc P g hg0 hg1 (Or.inr (Or.inl rfl))
  · have e : g.comp N + g.comp (ρ ∘ₗ N) = (g + g.comp ρ).comp N := LinearMap.ext fun _ => rfl
    rw [e]
    exact sectionCount_comp_normal ρ N hρ hNρ hNc P g hg0 hg1 (Or.inr (Or.inr rfl))

open Classical in
/-- The normalized vectors on the points of P: one on each point off the axis,
|{x : N x = c, x on a point of P}| = |P| - #{p : N p = 0}. -/
theorem card_normal_capLines [Fintype W] (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hNρ : ∀ x, N (ρ x) = ρ (N x)) {c : W} (hc : c ≠ 0) (hNc : ∀ x, N x ∈ fourLine ρ c)
    (g : Module.Dual (ZMod 2) W) (hg0 : g c = 0) (hg1 : g (ρ c) = 1) {P : Finset W}
    (hP0 : (0 : W) ∉ P) (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPne : P.Nonempty) :
    ((univ.filter fun x : W => N x = c ∧ ∃ p ∈ P, x ∈ fourLine ρ p).card : ℤ) =
      P.card - (P.filter fun p => N p = 0).card := by
  have h4 := four_mul_sum_ite_mul ρ N hρ hc hNc g hg0 hg1
    (univ.filter fun x : W => ∃ p ∈ P, x ∈ fourLine ρ p) (fun _ => 1)
  beta_reduce at h4
  simp only [mul_one] at h4
  obtain ⟨k0, k1, k2, k3⟩ := sectionCount_normal_values ρ N hρ hNρ hNc P g hg0 hg1
  rw [sum_bitSign_on_capLines ρ hρ hP0 hPdist hPne 0,
    sum_bitSign_on_capLines ρ hρ hP0 hPdist hPne (g.comp N),
    sum_bitSign_on_capLines ρ hρ hP0 hPdist hPne (g.comp (ρ ∘ₗ N)),
    sum_bitSign_on_capLines ρ hρ hP0 hPdist hPne (g.comp N + g.comp (ρ ∘ₗ N)), k0, k1, k2, k3,
    sum_boole, filter_filter] at h4
  have e : (univ.filter fun x : W => N x = c ∧ ∃ p ∈ P, x ∈ fourLine ρ p) =
      univ.filter fun x : W => (∃ p ∈ P, x ∈ fourLine ρ p) ∧ N x = c := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  rw [e]
  linarith

open Classical in
/-- At |W| = 1024, |P| = 22 and 10 points of P on the axis, every g with g c = 0, g (ρ c) = 1
has (∑_{N x = c, x on P} bitSign (g x))² ≤ 16: the sum is 2 (A - B) for A = k(g),
B = k(g + g ρ N), and the weights sec x - 4 ≥ 0 off the points of P, with total 8 on the
normalized vectors, give |(A - B) (2 (A + B) - 21)| ≤ 2.
The value tables of ZMod 2 are checked by decide. -/
theorem sq_sum_ite_normal_bitSign_le [Fintype W] (ρ N : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hNρ : ∀ x, N (ρ x) = ρ (N x)) (hNN : ∀ x, N (N x) = 0)
    {c : W} (hc : c ≠ 0) (hNc : ∀ x, N x ∈ fourLine ρ c) {x₀ : W} (hx₀ : N x₀ = c)
    (hW : Fintype.card W = 1024) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, p + N p ∈ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (hP : P.card = 22) (ht : (P.filter fun p => N p = 0).card = 10)
    (g : Module.Dual (ZMod 2) W) (hg0 : g c = 0) (hg1 : g (ρ c) = 1) :
    (∑ x ∈ univ.filter (fun x : W => ∃ p ∈ P, x ∈ fourLine ρ p),
      (if N x = c then (1 : ℤ) else 0) * bitSign (g x)) ^ 2 ≤ 16 := by
  have hPne : P.Nonempty := card_pos.1 (by rw [hP]; norm_num)
  have hNc0 : N c = 0 := by rw [← hx₀, hNN]
  have hb0 : bitSign (0 : ZMod 2) = 1 := if_pos rfl
  have e2 : (g + g.comp N).comp (LinearMap.id + N) = g := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add, hNN,
      map_zero, add_zero]
    generalize g x = a
    generalize g (N x) = b
    revert a b
    decide
  have e4 : (g + g.comp N + g.comp (ρ ∘ₗ N)).comp (LinearMap.id + N) = g + g.comp (ρ ∘ₗ N) := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add, hNN,
      map_zero, add_zero]
    generalize g x = a
    generalize g (N x) = b
    generalize g (ρ (N x)) = d
    revert a b d
    decide
  have hA2 : sectionCount ρ P (g + g.comp N) = sectionCount ρ P g := by
    have := sectionCount_comp_elation ρ N hρ hNρ hNN hP0 hPdist hinv (g + g.comp N)
    rw [e2] at this
    exact this.symm
  have hB2 : sectionCount ρ P (g + g.comp N + g.comp (ρ ∘ₗ N)) =
      sectionCount ρ P (g + g.comp (ρ ∘ₗ N)) := by
    have := sectionCount_comp_elation ρ N hρ hNρ hNN hP0 hPdist hinv
      (g + g.comp N + g.comp (ρ ∘ₗ N))
    rw [e4] at this
    exact this.symm
  have z1 := sum_bitSign_univ_eq_zero (h := g) hg1
  have z2 := sum_bitSign_univ_eq_zero (h := g + g.comp N) (v := ρ c) (by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hNρ, hNc0, map_zero, add_zero, hg1])
  have z3 := sum_bitSign_univ_eq_zero (h := g + g.comp (ρ ∘ₗ N)) (v := ρ c) (by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hNρ, hNc0, map_zero, add_zero, hg1])
  have z4 := sum_bitSign_univ_eq_zero (h := g + g.comp N + g.comp (ρ ∘ₗ N)) (v := ρ c) (by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hNρ, hNc0, map_zero, add_zero, hg1])
  have u1 := sum_bitSign_univ_eq_zero (h := g.comp N) (v := ρ x₀) (by
    simp only [LinearMap.comp_apply, hNρ, hx₀, hg1])
  have u2 := sum_bitSign_univ_eq_zero (h := g.comp (ρ ∘ₗ N)) (v := x₀) (by
    simp only [LinearMap.comp_apply, hx₀, hg1])
  have u3 := sum_bitSign_univ_eq_zero (h := g.comp N + g.comp (ρ ∘ₗ N)) (v := x₀) (by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hx₀, hg0, hg1, zero_add])
  have u0 : ∑ x : W, bitSign ((0 : Module.Dual (ZMod 2) W) x) = 1024 := by
    simp only [LinearMap.zero_apply, hb0, sum_const, card_univ, hW]
    norm_num
  obtain ⟨k0, k1, k2, k3⟩ := sectionCount_normal_values ρ N hρ hNρ hNc P g hg0 hg1
  have hS := four_mul_sum_ite_bitSign_mul ρ N hρ hc hNc g hg0 hg1
    (univ.filter fun x : W => ∃ p ∈ P, x ∈ fourLine ρ p) (fun _ => 1)
  beta_reduce at hS
  simp only [mul_one] at hS
  rw [sum_bitSign_on_capLines ρ hρ hP0 hPdist hPne g,
    sum_bitSign_on_capLines ρ hρ hP0 hPdist hPne (g + g.comp N),
    sum_bitSign_on_capLines ρ hρ hP0 hPdist hPne (g + g.comp (ρ ∘ₗ N)),
    sum_bitSign_on_capLines ρ hρ hP0 hPdist hPne (g + g.comp N + g.comp (ρ ∘ₗ N)),
    hA2, hB2] at hS
  have hT := four_mul_sum_ite_bitSign_mul ρ N hρ hc hNc g hg0 hg1
    (univ.filter fun x : W => ¬ ∃ r ∈ P, x ∈ fourLine ρ r)
    (fun x => ((P.offDiag.filter fun pq : W × W =>
      x ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card : ℤ) - 4)
  beta_reduce at hT
  rw [sum_bitSign_off_capLines_mul_sub_four ρ hρ hP0 hPdist hPcap hPne g,
    sum_bitSign_off_capLines_mul_sub_four ρ hρ hP0 hPdist hPcap hPne (g + g.comp N),
    sum_bitSign_off_capLines_mul_sub_four ρ hρ hP0 hPdist hPcap hPne (g + g.comp (ρ ∘ₗ N)),
    sum_bitSign_off_capLines_mul_sub_four ρ hρ hP0 hPdist hPcap hPne
      (g + g.comp N + g.comp (ρ ∘ₗ N)), hA2, hB2, z1, z2, z3, z4] at hT
  have hT0 := four_mul_sum_ite_mul ρ N hρ hc hNc g hg0 hg1
    (univ.filter fun x : W => ¬ ∃ r ∈ P, x ∈ fourLine ρ r)
    (fun x => ((P.offDiag.filter fun pq : W × W =>
      x ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card : ℤ) - 4)
  beta_reduce at hT0
  rw [sum_bitSign_off_capLines_mul_sub_four ρ hρ hP0 hPdist hPcap hPne 0,
    sum_bitSign_off_capLines_mul_sub_four ρ hρ hP0 hPdist hPcap hPne (g.comp N),
    sum_bitSign_off_capLines_mul_sub_four ρ hρ hP0 hPdist hPcap hPne (g.comp (ρ ∘ₗ N)),
    sum_bitSign_off_capLines_mul_sub_four ρ hρ hP0 hPdist hPcap hPne
      (g.comp N + g.comp (ρ ∘ₗ N)), u0, u1, u2, u3, k0, k1, k2, k3, ht, hP] at hT0
  have habs := abs_sum_mul_bitSign_mul_le (univ.filter fun x : W => ¬ ∃ r ∈ P, x ∈ fourLine ρ r)
    (fun x => if N x = c then (1 : ℤ) else 0)
    (fun x => ((P.offDiag.filter fun pq : W × W =>
      x ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card : ℤ) - 4) (fun x => g x)
    (fun x _ => by split_ifs <;> norm_num)
    (fun x hx => by
      rw [mem_filter] at hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        obtain ⟨p, hp⟩ := hPne
        exact hx.2 ⟨p, hp, (fourLine ρ p).zero_mem⟩
      have h4 := four_le_secantPairs_of_twoSaturated ρ hsat hx0 hx.2
      exact sub_nonneg.2 (by exact_mod_cast h4))
  beta_reduce at habs
  rw [abs_le] at habs
  rw [hP] at hS hT
  push_cast at hS hT hT0
  generalize (sectionCount ρ P g : ℤ) = A at hS hT
  generalize (sectionCount ρ P (g + g.comp (ρ ∘ₗ N)) : ℤ) = B at hS hT
  generalize (∑ x ∈ univ.filter (fun x : W => ∃ p ∈ P, x ∈ fourLine ρ p),
    (if N x = c then (1 : ℤ) else 0) * bitSign (g x)) = S at hS ⊢
  have hDE : 16 * ((A - B) * (2 * (A + B) - 21)) =
      4 * ∑ x ∈ univ.filter (fun x : W => ¬ ∃ r ∈ P, x ∈ fourLine ρ r),
        (if N x = c then (1 : ℤ) else 0) * bitSign (g x) *
          (((P.offDiag.filter fun pq : W × W =>
            x ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card : ℤ) - 4) := by
    rw [hT]
    ring
  have hD1 : (A - B) * (2 * (A + B) - 21) ≤ 2 := by linarith [habs.2]
  have hD2 : -2 ≤ (A - B) * (2 * (A + B) - 21) := by linarith [habs.1]
  have hE : 1 ≤ (2 * (A + B) - 21) ^ 2 := by
    rcases (by omega : 2 * (A + B) - 21 ≤ -1 ∨ 1 ≤ 2 * (A + B) - 21) with h | h <;> nlinarith
  have hD : (A - B) ^ 2 ≤ 4 :=
    calc (A - B) ^ 2 = (A - B) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (A - B) ^ 2 * (2 * (A + B) - 21) ^ 2 := mul_le_mul_of_nonneg_left hE (sq_nonneg _)
      _ = ((A - B) * (2 * (A + B) - 21)) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ 2 ^ 2 := sq_le_sq' hD2 hD1
      _ = 4 := by norm_num
  have hS' : S = 2 * (A - B) := by linarith
  calc S ^ 2 = 4 * (A - B) ^ 2 := by rw [hS']; ring
    _ ≤ 16 := by linarith

open Classical in
/-- No 2-saturated 22-cap of the space W with |W| = 1024 is preserved by an elation 1 + N
with image of N the point ⟨c⟩ and exactly 10 points of the cap on the axis: Parseval over the
functionals vanishing on ⟨c⟩ gives the mean square 2 · 12 = 24 against the bound 16. -/
theorem false_of_elation_axis_ten [Fintype W]
    (ρ N : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hNρ : ∀ x, N (ρ x) = ρ (N x))
    (hNN : ∀ x, N (N x) = 0) {c : W} (hc : c ≠ 0) (hNc : LinearMap.range N = fourLine ρ c)
    (hW : Fintype.card W = 1024) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, p + N p ∈ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (hP : P.card = 22) (ht : (P.filter fun p => N p = 0).card = 10) : False := by
  have : Fintype (Module.Dual (ZMod 2) W) := @Fintype.ofFinite _
    (Finite.of_injective (fun f : Module.Dual (ZMod 2) W => (f : W → ZMod 2))
      DFunLike.coe_injective)
  have hNc' : ∀ x, N x ∈ fourLine ρ c := fun x => by
    rw [← hNc]
    exact LinearMap.mem_range_self N x
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, N x₀ = c := LinearMap.mem_range.1 (by
    rw [hNc]
    exact mem_fourLine_self ρ c)
  obtain ⟨g, hg0, hg1⟩ : ∃ g : Module.Dual (ZMod 2) W, g c = 0 ∧ g (ρ c) = 1 := by
    have hρc : ρ c ∉ Submodule.span (ZMod 2) ({c} : Set W) := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      have h2 := hρ c
      rcases zmodTwo_cases a with rfl | rfl
      · rw [zero_smul] at ha
        rw [← ha, map_zero, zero_add] at h2
        exact hc h2.symm
      · rw [one_smul] at ha
        rw [← ha, ← ha, add_self_zmod_two] at h2
        exact hc h2
    obtain ⟨f, hfz, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hρc inferInstance
    refine ⟨f, ?_, zmodTwo_eq_one_of_ne_zero _ hfz⟩
    have h : f c ∈ (Submodule.span (ZMod 2) ({c} : Set W)).map f :=
      ⟨c, Submodule.subset_span (Set.mem_singleton c), rfl⟩
    rw [hfp] at h
    exact (Submodule.mem_bot _).1 h
  have hPne : P.Nonempty := card_pos.1 (by rw [hP]; norm_num)
  have hpars := sum_sq_sum_bitSign_normal_cap ρ N hρ hNρ hNN hc hPcap hinv g hg0
  have hcard := card_normal_capLines ρ N hρ hNρ hc hNc' g hg0 hg1 hP0 hPdist hPne
  have hconv : ∀ f : W → ℤ,
      ∑ x ∈ univ.filter (fun x : W => N x = c ∧ ∃ p ∈ P, x ∈ fourLine ρ p), f x =
        ∑ x ∈ univ.filter (fun x : W => ∃ p ∈ P, x ∈ fourLine ρ p),
          (if N x = c then (1 : ℤ) else 0) * f x := by
    intro f
    simp only [boole_mul]
    rw [← sum_filter, filter_filter]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  have hle := sum_le_sum (s := univ.filter (fun l : Module.Dual (ZMod 2) W =>
      l c = 0 ∧ l (ρ c) = 0))
    (f := fun l => (∑ x ∈ univ.filter (fun x : W => N x = c ∧ ∃ p ∈ P, x ∈ fourLine ρ p),
      bitSign ((g + l) x)) ^ 2) (g := fun _ => (16 : ℤ)) (fun l hl => by
        rw [mem_filter] at hl
        rw [hconv]
        exact sq_sum_ite_normal_bitSign_le ρ N hρ hNρ hNN hc hNc' hx₀ hW hP0 hPdist hPcap hinv
          hsat hP ht (g + l) (by rw [LinearMap.add_apply, hg0, hl.2.1, add_zero])
          (by rw [LinearMap.add_apply, hg1, hl.2.2, add_zero]))
  rw [hpars, sum_const, nsmul_eq_mul, hcard, hP, ht] at hle
  have hL : (0 : ℤ) < (univ.filter (fun l : Module.Dual (ZMod 2) W =>
      l c = 0 ∧ l (ρ c) = 0)).card := by
    have : (0 : Module.Dual (ZMod 2) W) ∈ univ.filter (fun l : Module.Dual (ZMod 2) W =>
        l c = 0 ∧ l (ρ c) = 0) := by
      rw [mem_filter]
      exact ⟨mem_univ _, rfl, rfl⟩
    exact_mod_cast card_pos.2 ⟨_, this⟩
  push_cast at hle
  linarith

end ElationAxisTen

end HadwigerAndPlane
