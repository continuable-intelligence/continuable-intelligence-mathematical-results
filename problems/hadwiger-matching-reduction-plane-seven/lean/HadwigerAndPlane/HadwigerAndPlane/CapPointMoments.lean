import HadwigerAndPlane.CapSectionPencil

set_option autoImplicit false

/-!
# Point moments of the hyperplane sections of a cap

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, P a cap of the projective space of W
over F₄, k f = sectionCount ρ P f, and Q a vector of W. The functionals vanishing on the line ⟨Q⟩
cut the F₄-hyperplanes through the point ⟨Q⟩.

* sum_sectionCount_point: 16 ∑_(f ⊥ ⟨Q⟩) k f = |W| (|P| + 3 |P ∩ ⟨Q⟩|) for Q ≠ 0.
* sum_sectionCount_pair_point: 64 ∑_(f ⊥ ⟨Q⟩) k f (k f - 1) = |W| (|P| (|P| - 1) + 3 σ(Q)), where
  σ(Q) counts the ordered pairs (p, q) of distinct points of P with Q ∈ ⟨p⟩ + ⟨q⟩; no hypothesis
  on Q.
* four_le_card_secantPairs: a vector a off X_P = pointBase ρ P on two pairs {x, x + a} and
  {y, y + a} of X_P has σ(a) ≥ 4.
* sum_sectionCount_pair_point_ge: at such a vector,
  64 ∑_(f ⊥ ⟨a⟩) k f (k f - 1) ≥ |W| (|P| (|P| - 1) + 12).

At |W| = 1024 the functional 0 and three functionals for each of the 85 solids through a point
⟨Q⟩ off the cap give ∑ t = 21 k and ∑ t (t - 1) = 5 k (k - 1) + 16 σ(Q) over these solids, with
σ(Q) twice the number of secants through ⟨Q⟩.

Double counting over the functionals vanishing on ⟨Q⟩: a pair (p, q) with Q ∈ ⟨p⟩ + ⟨q⟩ is seen
by |W| / 16 of them, any other pair by |W| / 64.
-/

namespace HadwigerAndPlane

open Finset

section PointMoments

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- A vector a off X_P with z and z + a in X_P: z and z + a lie on the lines of two distinct
points of P. -/
theorem exists_secant_of_pair [DecidableEq W] (ρ : W →ₗ[ZMod 2] W) {P : Finset W} {a z : W}
    (ha : a ∉ pointBase ρ P) (hz : z ∈ pointBase ρ P) (hza : z + a ∈ pointBase ρ P) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ z ∈ fourLine ρ p ∧ z + a ∈ fourLine ρ q := by
  have hsplit : a = z + (z + a) := by rw [← add_assoc, add_self_zmod_two, zero_add]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_add] at hza
    exact ha hza
  have hza0 : z + a ≠ 0 := by
    intro h
    rw [h, add_zero] at hsplit
    rw [hsplit] at ha
    exact ha hz
  obtain ⟨p, hp, hzp⟩ := exists_of_mem_pointBase ρ hz hz0
  obtain ⟨q, hq, hzq⟩ := exists_of_mem_pointBase ρ hza hza0
  refine ⟨p, hp, q, hq, ?_, hzp, hzq⟩
  intro hpq
  rw [← hpq] at hzq
  apply ha
  rw [hsplit]
  exact mem_pointBase_of_mem ρ hp ((fourLine ρ p).add_mem hzp hzq)

/-- z on ⟨p⟩ and z + a on ⟨q⟩ put a on ⟨p⟩ + ⟨q⟩. -/
theorem mem_sup_of_pair (ρ : W →ₗ[ZMod 2] W) {p q a z : W} (hz : z ∈ fourLine ρ p)
    (hza : z + a ∈ fourLine ρ q) : a ∈ fourLine ρ p ⊔ fourLine ρ q := by
  have hsplit : a = z + (z + a) := by rw [← add_assoc, add_self_zmod_two, zero_add]
  rw [hsplit]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hz) (Submodule.mem_sup_right hza)

open Classical in
/-- A vector a off X_P on two pairs {x, x + a} and {y, y + a} of X_P lies on ⟨p⟩ + ⟨q⟩ for at
least four ordered pairs (p, q) of distinct points of P. -/
theorem four_le_card_secantPairs [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) {a x y : W}
    (ha : a ∉ pointBase ρ P) (hx : x ∈ pointBase ρ P) (hxa : x + a ∈ pointBase ρ P)
    (hy : y ∈ pointBase ρ P) (hya : y + a ∈ pointBase ρ P) (hyx : y ≠ x) (hyxa : y ≠ x + a) :
    4 ≤ (P.offDiag.filter fun pq => a ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
  obtain ⟨p1, hp1, q1, hq1, hpq1, hx1, hx2⟩ := exists_secant_of_pair ρ ha hx hxa
  obtain ⟨p2, hp2, q2, hq2, hpq2, hy1, hy2⟩ := exists_secant_of_pair ρ ha hy hya
  have hinf : fourLine ρ p1 ⊓ fourLine ρ q1 = ⊥ :=
    fourLine_inf_eq_bot ρ hρ (hPdist p1 hp1 q1 hq1 hpq1)
  have hsame : ¬ (p2 = p1 ∧ q2 = q1) := by
    rintro ⟨h1, h2⟩
    rw [h1] at hy1
    rw [h2] at hy2
    apply hyx
    have hm1 : x + y ∈ fourLine ρ p1 := (fourLine ρ p1).add_mem hx1 hy1
    have e : (x + a) + (y + a) = x + y := by
      rw [show (x + a) + (y + a) = (x + y) + (a + a) by abel, add_self_zmod_two, add_zero]
    have hm2 : x + y ∈ fourLine ρ q1 := by
      rw [← e]
      exact (fourLine ρ q1).add_mem hx2 hy2
    have h0 : x + y ∈ fourLine ρ p1 ⊓ fourLine ρ q1 := Submodule.mem_inf.2 ⟨hm1, hm2⟩
    rw [hinf, Submodule.mem_bot] at h0
    have ey : y = x + (x + y) := by rw [← add_assoc, add_self_zmod_two, zero_add]
    rw [ey, h0, add_zero]
  have hswap : ¬ (p2 = q1 ∧ q2 = p1) := by
    rintro ⟨h1, h2⟩
    rw [h1] at hy1
    rw [h2] at hy2
    apply hyxa
    have hm1 : x + (y + a) ∈ fourLine ρ p1 := (fourLine ρ p1).add_mem hx1 hy2
    have e : (x + a) + y = x + (y + a) := by abel
    have hm2 : x + (y + a) ∈ fourLine ρ q1 := by
      rw [← e]
      exact (fourLine ρ q1).add_mem hx2 hy1
    have h0 : x + (y + a) ∈ fourLine ρ p1 ⊓ fourLine ρ q1 := Submodule.mem_inf.2 ⟨hm1, hm2⟩
    rw [hinf, Submodule.mem_bot] at h0
    have ey : y = (x + a) + (x + (y + a)) := by
      rw [show (x + a) + (x + (y + a)) = (x + x) + (a + a) + y by abel, add_self_zmod_two,
        add_self_zmod_two, zero_add, zero_add]
    rw [ey, h0, add_zero]
  have hsub : ({(p1, q1), (q1, p1), (p2, q2), (q2, p2)} : Finset (W × W)) ⊆
      P.offDiag.filter fun pq => a ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2 := by
    intro pq hpq
    simp only [mem_insert, mem_singleton] at hpq
    rw [mem_filter, mem_offDiag]
    rcases hpq with h | h | h | h <;> rw [h]
    · exact ⟨⟨hp1, hq1, hpq1⟩, mem_sup_of_pair ρ hx1 hx2⟩
    · exact ⟨⟨hq1, hp1, Ne.symm hpq1⟩, by rw [sup_comm]; exact mem_sup_of_pair ρ hx1 hx2⟩
    · exact ⟨⟨hp2, hq2, hpq2⟩, mem_sup_of_pair ρ hy1 hy2⟩
    · exact ⟨⟨hq2, hp2, Ne.symm hpq2⟩, by rw [sup_comm]; exact mem_sup_of_pair ρ hy1 hy2⟩
  have hcard : ({(p1, q1), (q1, p1), (p2, q2), (q2, p2)} : Finset (W × W)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair_eq_two_iff.2]
    · intro h
      exact hpq2 (Prod.ext_iff.1 h).1
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hswap ⟨h.1.symm, h.2.symm⟩, fun h => hsame ⟨h.2.symm, h.1.symm⟩⟩
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hpq1 h.1, fun h => hsame ⟨h.1.symm, h.2.symm⟩,
        fun h => hswap ⟨h.2.symm, h.1.symm⟩⟩
  calc 4 = _ := hcard.symm
    _ ≤ _ := card_le_card hsub

variable [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]

open Classical in
/-- First point moment: 16 ∑_(f ⊥ ⟨Q⟩) k f = |W| (|P| + 3 |P ∩ ⟨Q⟩|) for Q ≠ 0. -/
theorem sum_sectionCount_point (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (P : Finset W) {Q : W} (hQ : Q ≠ 0) :
    (∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => f Q = 0 ∧ f (ρ Q) = 0),
        sectionCount ρ P f) * 16 =
      Fintype.card W * (P.card + 3 * (P.filter fun p => p ∈ fourLine ρ Q).card) := by
  have : Finite W := Finite.of_fintype W
  have hV : ∀ v ∈ fourLine ρ Q, ρ v ∈ fourLine ρ Q := fun v hv => map_mem_fourLine_of_mem ρ hρ hv
  have h := sum_sectionCount_annihilator (P := P) ρ hρ (fourLine ρ Q) hV
  have h4 : Nat.card (fourLine ρ Q) = 4 := by
    rw [natCard_submodule_eq_two_pow, finrank_fourLine ρ hρ hQ]
    norm_num
  rw [h4, Finset.filter_congr fun f _ => forall_fourLine_iff ρ f Q,
    show (4 : ℕ) * 4 = 16 by norm_num] at h
  exact h

open Classical in
/-- Second point moment: 64 ∑_(f ⊥ ⟨Q⟩) k f (k f - 1) = |W| (|P| (|P| - 1) + 3 σ(Q)), where
σ(Q) counts the ordered pairs (p, q) of distinct points of P with Q ∈ ⟨p⟩ + ⟨q⟩. -/
theorem sum_sectionCount_pair_point (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) (Q : W) :
    (∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => f Q = 0 ∧ f (ρ Q) = 0),
        sectionCount ρ P f * (sectionCount ρ P f - 1)) * 64 =
      Fintype.card W * (P.card * (P.card - 1) +
        3 * (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card) := by
  set A := univ.filter (fun f : Module.Dual (ZMod 2) W => f Q = 0 ∧ f (ρ Q) = 0) with hA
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
  have hswap : ∑ f ∈ A, (P.offDiag.filter fun pq =>
        (f pq.1 = 0 ∧ f (ρ pq.1) = 0) ∧ (f pq.2 = 0 ∧ f (ρ pq.2) = 0)).card =
      ∑ pq ∈ P.offDiag, (A.filter fun f =>
        (f pq.1 = 0 ∧ f (ρ pq.1) = 0) ∧ (f pq.2 = 0 ∧ f (ρ pq.2) = 0)).card := by
    simp only [card_filter]
    exact sum_comm
  have hterm : ∀ pq ∈ P.offDiag, (A.filter fun f =>
        (f pq.1 = 0 ∧ f (ρ pq.1) = 0) ∧ (f pq.2 = 0 ∧ f (ρ pq.2) = 0)).card * 64 =
      Fintype.card W * (1 + 3 * (if Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2 then 1 else 0)) := by
    rintro ⟨p, q⟩ hpq
    rw [mem_offDiag] at hpq
    obtain ⟨hp, hq, hne⟩ := hpq
    have hp0 : p ≠ 0 := fun h => hP0 (h ▸ hp)
    have hqp : q ∉ fourLine ρ p := hPdist p hp q hq hne
    dsimp only
    by_cases hQ : Q ∈ fourLine ρ p ⊔ fourLine ρ q
    · have hρQ : ρ Q ∈ fourLine ρ p ⊔ fourLine ρ q := map_mem_sup_of_mem ρ hρ hQ
      have hfa : (A.filter fun f : Module.Dual (ZMod 2) W =>
          (f p = 0 ∧ f (ρ p) = 0) ∧ (f q = 0 ∧ f (ρ q) = 0)) =
          univ.filter fun f : Module.Dual (ZMod 2) W =>
            (f p = 0 ∧ f (ρ p) = 0) ∧ (f q = 0 ∧ f (ρ q) = 0) := by
        rw [hA, filter_filter]
        apply filter_congr
        intro f _
        constructor
        · exact fun h => h.2
        · intro h
          have hv : ∀ v ∈ fourLine ρ p ⊔ fourLine ρ q, f v = 0 := by
            rw [forall_sup_iff, forall_fourLine_iff, forall_fourLine_iff]
            exact h
          exact ⟨⟨hv Q hQ, hv (ρ Q) hρQ⟩, h⟩
      rw [hfa, if_pos hQ]
      have h2 := card_filter_vanish_two (W := W) ρ hρ hp0 hqp
      omega
    · have hfa : (A.filter fun f : Module.Dual (ZMod 2) W =>
          (f p = 0 ∧ f (ρ p) = 0) ∧ (f q = 0 ∧ f (ρ q) = 0)) =
          univ.filter fun f : Module.Dual (ZMod 2) W =>
            (f p = 0 ∧ f (ρ p) = 0) ∧ (f q = 0 ∧ f (ρ q) = 0) ∧ (f Q = 0 ∧ f (ρ Q) = 0) := by
        rw [hA, filter_filter]
        apply filter_congr
        intro f _
        tauto
      rw [hfa, if_neg hQ]
      have h3 := card_filter_vanish_three (W := W) ρ hρ hp0 hqp hQ
      omega
  have hsum : ∑ pq ∈ P.offDiag,
      (1 + 3 * (if Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2 then 1 else 0)) =
      P.card * (P.card - 1) +
        3 * (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum, card_filter, offDiag_card,
      Nat.mul_sub_one]
  rw [hswap, sum_mul, sum_congr rfl hterm, ← mul_sum, hsum]

open Classical in
/-- At a vector a off X_P on two pairs {x, x + a} and {y, y + a} of X_P:
64 ∑_(f ⊥ ⟨a⟩) k f (k f - 1) ≥ |W| (|P| (|P| - 1) + 12). -/
theorem sum_sectionCount_pair_point_ge [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) {a x y : W}
    (ha : a ∉ pointBase ρ P) (hx : x ∈ pointBase ρ P) (hxa : x + a ∈ pointBase ρ P)
    (hy : y ∈ pointBase ρ P) (hya : y + a ∈ pointBase ρ P) (hyx : y ≠ x) (hyxa : y ≠ x + a) :
    Fintype.card W * (P.card * (P.card - 1) + 12) ≤
      (∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => f a = 0 ∧ f (ρ a) = 0),
        sectionCount ρ P f * (sectionCount ρ P f - 1)) * 64 := by
  rw [sum_sectionCount_pair_point ρ hρ hP0 hPdist a]
  have h4 := four_le_card_secantPairs ρ hρ hPdist ha hx hxa hy hya hyx hyxa
  exact Nat.mul_le_mul_left _ (by omega)

end PointMoments

end HadwigerAndPlane
