import HadwigerAndPlane.CapOrderThreeSplit
import HadwigerAndPlane.CapPlaneBridge

set_option autoImplicit false

/-!
# Order-three collineations of a 2-saturated cap: excess, hyperplane split, orbit, concurrency

A cap P of W is a finset of vectors on pairwise distinct lines ⟨p⟩ = span {p, ρ p} with no
three of its points on one line ⟨p⟩ + ⟨q⟩; X_P = {0} ∪ ⋃_(p ∈ P) ⟨p⟩ is its point base, and for
Q ∉ X_P the number N₂(Q) counts the ordered pairs (p, q) of distinct points of P with
Q ∈ ⟨p⟩ + ⟨q⟩. P is 2-saturated when every x ≠ 0 off the lines of P lies on two secants given
by distinct unordered pairs.

* card_pointBase_eq: |X_P| = 3 |P| + 1.
* four_le_card_secantPairs_of_twoSaturated: on a 2-saturated cap N₂(Q) ≥ 4 for Q ∉ X_P.
* sum_card_secantPairs_univ: Σ_(Q ∉ X_P) N₂(Q) = 9 |P| (|P| - 1), nine vectors off X_P on the
  line of each ordered pair.
* sum_card_secantPairs_sub_four_eq: at |W| = 1024 (PG(4, 4)) and |P| = 22 a 2-saturated cap has
  Σ_(Q ∉ X_P) (N₂(Q) - 4) = 330 = 6 · 55.
* sum_card_secantPairs_hyperplane: for a ρ-closed V with 4 |V| = |W| (a solid of PG(4, 4)) and
  t = |P ∩ V|, Σ_(Q ∉ V, Q ∉ X_P) N₂(Q) + 6 t (t - 1) = 6 |P| (|P| - 1) + 6 t (|P| - t).
* one_le_and_le_ten_of_hyperplane: at |W| = 1024 and |P| = 22 a 2-saturated cap meets every
  solid in t points with 1 ≤ t ≤ 10, since 2 t² - 21 t + 6 ≤ 0.
* map_mem_fourLine_or_eigenParts_ne_zero (three-component orbit law): for h with h ∘ ρ = ρ ∘ h
  and h³ = 1, a point p of a cap preserved by h is fixed (h p ∈ ⟨p⟩) or has all three parts
  a p = p + h p + h² p, b p = p + ρ² h p + ρ h² p, c p = p + ρ h p + ρ² h² p nonzero.
* add_mem_sup_of_eigenParts_eq (concurrency law): b p = b q and c p = c q give p + q = a p + a q,
  fixed by h and on the three lines ⟨p⟩ + ⟨q⟩, ⟨h p⟩ + ⟨h q⟩, ⟨h² p⟩ + ⟨h² q⟩.
-/

namespace HadwigerAndPlane

open Finset

section OrderThreeExcess

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The base X_P of a set P of nonzero vectors on pairwise distinct lines has 3 |P| + 1
vectors. -/
theorem card_pointBase_eq [DecidableEq W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) :
    (pointBase ρ P).card = 3 * P.card + 1 := by
  have hne : ∀ p ∈ P, p ≠ 0 := fun p hp h => hP0 (h ▸ hp)
  have hmem : ∀ p ∈ P, ∀ x ∈ ({p, ρ p, p + ρ p} : Finset W), x ∈ fourLine ρ p ∧ x ≠ 0 := by
    intro p hp x hx
    have hp0 := hne p hp
    have hρ0 : ρ p ≠ 0 := fun h => hp0 (eq_zero_of_rho_eq_zero ρ hρ h)
    have hs0 : p + ρ p ≠ 0 := fun h =>
      hp0 (eq_zero_of_rho_eq_self ρ hρ (eq_of_add_eq_zero_of_two h).symm)
    rw [mem_insert, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨mem_fourLine_self ρ _, hp0⟩
    · exact ⟨map_mem_fourLine ρ p, hρ0⟩
    · exact ⟨(fourLine ρ p).add_mem (mem_fourLine_self ρ p) (map_mem_fourLine ρ p), hs0⟩
  have hthree : ∀ p ∈ P, ({p, ρ p, p + ρ p} : Finset W).card = 3 := by
    intro p hp
    have hp0 := hne p hp
    have hρ0 : ρ p ≠ 0 := fun h => hp0 (eq_zero_of_rho_eq_zero ρ hρ h)
    have h1 : p ≠ ρ p := fun h => hp0 (eq_zero_of_rho_eq_self ρ hρ h.symm)
    have h2 : p ≠ p + ρ p := fun h =>
      hρ0 (add_left_cancel (a := p) (by rw [add_zero]; exact h)).symm
    have h3 : ρ p ≠ p + ρ p := fun h =>
      hp0 (add_right_cancel (b := ρ p) (by rw [zero_add]; exact h)).symm
    rw [card_insert_of_notMem, card_pair h3]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h1, h2⟩
  have hdisj : (P : Set W).PairwiseDisjoint fun p => ({p, ρ p, p + ρ p} : Finset W) := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxp hxq
    obtain ⟨hx1, hx0⟩ := hmem p hp x hxp
    obtain ⟨hx2, -⟩ := hmem q hq x hxq
    exact hpq (eq_of_mem_fourLine ρ hρ hPdist hp hq hx1 hx2 hx0)
  have h0 : (0 : W) ∉ P.biUnion fun p => ({p, ρ p, p + ρ p} : Finset W) := by
    rw [mem_biUnion]
    rintro ⟨p, hp, h⟩
    exact (hmem p hp 0 h).2 rfl
  calc (pointBase ρ P).card
      = (P.biUnion fun p => ({p, ρ p, p + ρ p} : Finset W)).card + 1 := by
        rw [pointBase, card_insert_of_notMem h0]
    _ = ∑ u ∈ P, ({u, ρ u, u + ρ u} : Finset W).card + 1 := by rw [card_biUnion hdisj]
    _ = 3 * P.card + 1 := by
      rw [sum_congr rfl hthree, sum_const, smul_eq_mul]
      ring

open Classical in
/-- On a 2-saturated cap every vector Q off X_P lies on at least four ordered pairs of distinct
points of P. -/
theorem four_le_card_secantPairs_of_twoSaturated [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    {P : Finset W}
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    {Q : W} (hQ : Q ∉ pointBase ρ P) :
    4 ≤ (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
  have hQ0 : Q ≠ 0 := fun h => hQ (by rw [h, pointBase]; exact mem_insert_self 0 _)
  have hQl : ∀ p ∈ P, Q ∉ fourLine ρ p := fun p hp h => hQ (mem_pointBase_of_mem ρ hp h)
  obtain ⟨p, hp, q, hq, p', hp', q', hq', hpq, hpq', hne1, hne2, hx, hx'⟩ := hsat Q hQ0 hQl
  have hsub : ({(p, q), (q, p), (p', q'), (q', p')} : Finset (W × W)) ⊆
      P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2 := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rw [mem_filter, mem_offDiag]
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨⟨hp, hq, hpq⟩, hx⟩
    · exact ⟨⟨hq, hp, Ne.symm hpq⟩, by rw [sup_comm]; exact hx⟩
    · exact ⟨⟨hp', hq', hpq'⟩, hx'⟩
    · exact ⟨⟨hq', hp', Ne.symm hpq'⟩, by rw [sup_comm]; exact hx'⟩
  have hcard : ({(p, q), (q, p), (p', q'), (q', p')} : Finset (W × W)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    all_goals
      first
      | rfl
      | (simp only [mem_insert, mem_singleton, ne_eq, Prod.mk.injEq, not_or]
         tauto)
  calc 4 = ({(p, q), (q, p), (p', q'), (q', p')} : Finset (W × W)).card := hcard.symm
    _ ≤ _ := card_le_card hsub

open Classical in
/-- Each ordered pair of distinct points of a cap has nine vectors off X_P on its line:
Σ_(Q ∉ X_P) N₂(Q) = 9 |P| (|P| - 1). -/
theorem sum_card_secantPairs_univ [Fintype W] [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q) :
    ∑ Q ∈ univ.filter (fun Q : W => Q ∉ pointBase ρ P),
        (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card =
      9 * (P.card * (P.card - 1)) := by
  have h := sum_card_secantPairs_plane ρ hρ hP0 hPdist hPcap ⊤ (fun _ _ => Submodule.mem_top)
  have e1 : (univ.filter fun Q : W => Q ∈ (⊤ : Submodule (ZMod 2) W) ∧ Q ∉ pointBase ρ P) =
      univ.filter fun Q : W => Q ∉ pointBase ρ P := by
    ext Q
    simp
  have e2 : (P.filter fun p => p ∈ (⊤ : Submodule (ZMod 2) W)) = P := by
    ext p
    simp
  have e3 : (P.offDiag.filter fun pq =>
      (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ (⊤ : Submodule (ZMod 2) W) ≠ ⊥) = P.offDiag := by
    refine filter_true_of_mem fun pq hpq hbot => ?_
    have hp0 : pq.1 ≠ 0 := fun h0 => hP0 (h0 ▸ (mem_offDiag.1 hpq).1)
    have hmem : pq.1 ∈ (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ (⊤ : Submodule (ZMod 2) W) :=
      Submodule.mem_inf.2 ⟨Submodule.mem_sup_left (mem_fourLine_self ρ pq.1), Submodule.mem_top⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hp0 hmem
  have e4 : (P.offDiag.filter fun pq =>
      pq.1 ∈ (⊤ : Submodule (ZMod 2) W) ∧ pq.2 ∈ (⊤ : Submodule (ZMod 2) W)) = P.offDiag := by
    ext pq
    simp
  rw [e1, e2, e3, e4, Nat.sub_self, mul_zero, mul_zero, add_zero, offDiag_card] at h
  rw [h, Nat.mul_sub_one]
  ring

open Classical in
/-- At |W| = 1024 and |P| = 22 a 2-saturated cap has Σ_(Q ∉ X_P) (N₂(Q) - 4) = 330: the 957
vectors off X_P carry 9 · 22 · 21 = 4158 incidences, 4 each at least. -/
theorem sum_card_secantPairs_sub_four_eq [Fintype W] [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (hW : Fintype.card W = 1024) (hP22 : P.card = 22) :
    ∑ Q ∈ univ.filter (fun Q : W => Q ∉ pointBase ρ P),
        ((P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card - 4) = 330 := by
  have htot := sum_card_secantPairs_univ ρ hρ hP0 hPdist hPcap
  have hX := card_pointBase_eq ρ hρ hP0 hPdist
  have hadd : ∑ Q ∈ univ.filter (fun Q : W => Q ∉ pointBase ρ P),
        ((P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card - 4) +
      ∑ _Q ∈ univ.filter (fun Q : W => Q ∉ pointBase ρ P), 4 =
      ∑ Q ∈ univ.filter (fun Q : W => Q ∉ pointBase ρ P),
        (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun Q hQ => ?_
    have h4 := four_le_card_secantPairs_of_twoSaturated ρ hsat (mem_filter.1 hQ).2
    omega
  have hc : (univ.filter fun Q : W => Q ∉ pointBase ρ P).card + (pointBase ρ P).card =
      Fintype.card W := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset W))
      (fun Q : W => Q ∈ pointBase ρ P)
    beta_reduce at h1
    have h2 : (univ.filter fun Q : W => Q ∈ pointBase ρ P) = pointBase ρ P := by
      ext Q
      simp
    rw [h2, card_univ] at h1
    omega
  rw [sum_const, smul_eq_mul, htot, hP22] at hadd
  rw [hX, hP22, hW] at hc
  omega

open Classical in
/-- Hyperplane split: for a ρ-closed V with 4 |V| = |W| and t = |P ∩ V|,
Σ_(Q ∉ V, Q ∉ X_P) N₂(Q) + 6 t (t - 1) = 6 |P| (|P| - 1) + 6 t (|P| - t); every line of two
points of P meets V. -/
theorem sum_card_secantPairs_hyperplane [Fintype W] [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V)
    (hVW : 4 * Nat.card V = Fintype.card W) :
    ∑ Q ∈ univ.filter (fun Q : W => Q ∉ V ∧ Q ∉ pointBase ρ P),
        (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card +
      6 * ((P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1)) =
    6 * (P.card * (P.card - 1)) +
      6 * ((P.filter fun p => p ∈ V).card * (P.card - (P.filter fun p => p ∈ V).card)) := by
  have : Finite W := Finite.of_fintype W
  have hin := sum_card_secantPairs_plane ρ hρ hP0 hPdist hPcap V hV
  have htot := sum_card_secantPairs_univ ρ hρ hP0 hPdist hPcap
  have hsplit : ∑ Q ∈ univ.filter (fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P),
        (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card +
      ∑ Q ∈ univ.filter (fun Q : W => Q ∉ V ∧ Q ∉ pointBase ρ P),
        (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card =
      ∑ Q ∈ univ.filter (fun Q : W => Q ∉ pointBase ρ P),
        (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
    rw [← sum_filter_add_sum_filter_not (univ.filter fun Q : W => Q ∉ pointBase ρ P)
      (fun Q => Q ∈ V)]
    congr 1
    · refine sum_congr ?_ fun _ _ => rfl
      ext Q
      simp only [mem_filter, mem_univ, true_and]
      tauto
    · refine sum_congr ?_ fun _ _ => rfl
      ext Q
      simp only [mem_filter, mem_univ, true_and]
      tauto
  have hmeet : ∀ pq ∈ P.offDiag, (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ V ≠ ⊥ := by
    intro pq hpq hbot
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
    have hp0 : pq.1 ≠ 0 := fun h => hP0 (h ▸ hp)
    have hq0 : pq.2 ≠ 0 := fun h => hP0 (h ▸ hq)
    have hL := natCard_sup_fourLine_pair ρ hρ hp0 hq0 (hPdist pq.1 hp pq.2 hq hne)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) V
    rw [hbot, finrank_bot, add_zero] at hdim
    have hle := Submodule.finrank_le ((fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊔ V)
    have hpow : 2 ^ (Module.finrank (ZMod 2) ↥(fourLine ρ pq.1 ⊔ fourLine ρ pq.2) +
        Module.finrank (ZMod 2) ↥V) ≤ 2 ^ Module.finrank (ZMod 2) W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hWc : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]
    rw [pow_add, ← natCard_submodule_eq_two_pow, ← natCard_submodule_eq_two_pow, hL, ← hWc] at hpow
    have hVpos : 0 < Nat.card V := Nat.card_pos
    omega
  have hboth : (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∈ V).card =
      (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) := by
    have e : (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∈ V) =
        (P.filter fun p => p ∈ V).offDiag := by
      ext ⟨p, q⟩
      simp only [mem_filter, mem_offDiag]
      tauto
    rw [e, offDiag_card, Nat.mul_sub_one]
  have hoff : P.offDiag.card = P.card * (P.card - 1) := by rw [offDiag_card, Nat.mul_sub_one]
  rw [filter_true_of_mem hmeet, hoff, hboth] at hin
  generalize (P.filter fun p => p ∈ V).card * (P.card - (P.filter fun p => p ∈ V).card) = Y
    at hin ⊢
  generalize (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) = Z
    at hin ⊢
  generalize P.card * (P.card - 1) = X at hin htot ⊢
  omega

open Classical in
/-- At |W| = 1024 and |P| = 22 a 2-saturated cap meets every ρ-closed V with 4 |V| = |W| in t
points, 1 ≤ t ≤ 10: the vectors off V and off X_P number at least 702 + 3 t and carry
2772 + 138 t - 12 t² incidences, 4 each at least, so 2 t² - 21 t + 6 ≤ 0. -/
theorem one_le_and_le_ten_of_hyperplane [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (hW : Fintype.card W = 1024) (hP22 : P.card = 22)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V)
    (hVW : 4 * Nat.card V = Fintype.card W) :
    1 ≤ (P.filter fun p => p ∈ V).card ∧ (P.filter fun p => p ∈ V).card ≤ 10 := by
  have hlaw := sum_card_secantPairs_hyperplane ρ hρ hP0 hPdist hPcap V hV hVW
  have hVc : Nat.card V = 256 := by omega
  have hnotV : (univ.filter fun Q : W => Q ∉ V).card = 768 := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun Q : W => Q ∈ V)
    beta_reduce at h1
    rw [card_filter_mem_eq_natCard V, card_univ, hVc, hW] at h1
    omega
  have hPV : (P.filter fun p => p ∉ V).card + (P.filter fun p => p ∈ V).card = 22 := by
    have h1 := card_filter_add_card_filter_not (s := P) (fun p : W => p ∈ V)
    beta_reduce at h1
    omega
  have hsubX : (univ.filter fun Q : W => Q ∉ V ∧ Q ∈ pointBase ρ P) ⊆
      (P.filter fun p => p ∉ V).biUnion fun p => ({p, ρ p, p + ρ p} : Finset W) := by
    intro x hx
    obtain ⟨-, hxV, hxX⟩ := mem_filter.1 hx
    rw [pointBase, mem_insert] at hxX
    rcases hxX with rfl | hxX
    · exact absurd V.zero_mem hxV
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hxX
    refine mem_biUnion.2 ⟨p, mem_filter.2 ⟨hp, fun hpV => hxV ?_⟩, hxp⟩
    rw [mem_insert, mem_insert, mem_singleton] at hxp
    rcases hxp with rfl | rfl | rfl
    · exact hpV
    · exact hV _ hpV
    · exact V.add_mem hpV (hV _ hpV)
  have hX3 : (univ.filter fun Q : W => Q ∉ V ∧ Q ∈ pointBase ρ P).card ≤
      3 * (P.filter fun p => p ∉ V).card := by
    refine (card_le_card hsubX).trans (card_biUnion_le.trans ?_)
    calc ∑ p ∈ P.filter (fun p => p ∉ V), ({p, ρ p, p + ρ p} : Finset W).card
        ≤ ∑ _p ∈ P.filter (fun p => p ∉ V), 3 := sum_le_sum fun p _ => card_le_three
      _ = 3 * (P.filter fun p => p ∉ V).card := by
          rw [sum_const, smul_eq_mul]
          ring
  have hcov : (univ.filter fun Q : W => Q ∉ V) ⊆
      (univ.filter fun Q : W => Q ∉ V ∧ Q ∉ pointBase ρ P) ∪
        (univ.filter fun Q : W => Q ∉ V ∧ Q ∈ pointBase ρ P) := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, mem_filter, mem_filter]
    by_cases hxX : x ∈ pointBase ρ P
    · exact Or.inr ⟨mem_univ x, hx.2, hxX⟩
    · exact Or.inl ⟨mem_univ x, hx.2, hxX⟩
  have hge := (card_le_card hcov).trans (card_union_le _ _)
  have hsum4 : 4 * (univ.filter fun Q : W => Q ∉ V ∧ Q ∉ pointBase ρ P).card ≤
      ∑ Q ∈ univ.filter (fun Q : W => Q ∉ V ∧ Q ∉ pointBase ρ P),
        (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
    calc 4 * (univ.filter fun Q : W => Q ∉ V ∧ Q ∉ pointBase ρ P).card
        = ∑ _Q ∈ univ.filter (fun Q : W => Q ∉ V ∧ Q ∉ pointBase ρ P), 4 := by
          rw [sum_const, smul_eq_mul]
          ring
      _ ≤ _ := sum_le_sum fun Q hQ =>
          four_le_card_secantPairs_of_twoSaturated ρ hsat (mem_filter.1 hQ).2.2
  rw [hP22] at hlaw
  have h2772 : 6 * (22 * (22 - 1)) = 2772 := by norm_num
  rw [h2772] at hlaw
  have ht22 : (P.filter fun p => p ∈ V).card ≤ 22 := hP22 ▸ card_filter_le _ _
  rw [hnotV] at hge
  generalize (P.filter fun p => p ∉ V).card = u at hPV hX3
  generalize (∑ Q ∈ univ.filter (fun Q : W => Q ∉ V ∧ Q ∉ pointBase ρ P),
    (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card) = S at hlaw hsum4
  generalize (univ.filter fun Q : W => Q ∉ V ∧ Q ∉ pointBase ρ P).card = b at hsum4 hge
  generalize (univ.filter fun Q : W => Q ∉ V ∧ Q ∈ pointBase ρ P).card = c at hX3 hge
  generalize (P.filter fun p => p ∈ V).card = t at hlaw hPV ht22 ⊢
  rcases Nat.eq_zero_or_pos t with h0 | h1
  · subst h0
    norm_num at hlaw
    omega
  refine ⟨h1, ?_⟩
  by_contra h11
  push Not at h11
  have hsub1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  have hsub2 : ((22 - t : ℕ) : ℤ) = 22 - (t : ℤ) := by omega
  have hlawZ : (S : ℤ) + 6 * ((t : ℤ) * ((t : ℤ) - 1)) = 2772 + 6 * ((t : ℤ) * (22 - (t : ℤ))) := by
    rw [← hsub1, ← hsub2]
    exact_mod_cast hlaw
  have hu : (u : ℤ) = 22 - (t : ℤ) := by omega
  have h4 : (4 : ℤ) * b ≤ S := by exact_mod_cast hsum4
  have hgeZ : (768 : ℤ) ≤ b + c := by exact_mod_cast hge
  have hX3Z : (c : ℤ) ≤ 3 * u := by exact_mod_cast hX3
  have h11Z : (11 : ℤ) ≤ t := by omega
  nlinarith [mul_nonneg (sub_nonneg.2 h11Z) (Int.natCast_nonneg t)]

/-- Orbit law at one point: c p = 0 for a point p of a cap preserved by h gives a p = 0 or
b p = 0. -/
theorem eigenPart_eq_zero_of_mem_cap_of_eq (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) {p : W} (hp : p ∈ P)
    (hc : p + ρ (h p) + ρ (ρ (h (h p))) = 0) :
    p + h p + h (h p) = 0 ∨ p + ρ (ρ (h p)) + ρ (h (h p)) = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  obtain ⟨q1, hq1, hpq1⟩ := hinv p hp
  obtain ⟨q2, hq2, hq12⟩ := hinv q1 hq1
  have hp0 : p ≠ 0 := fun h0 => hP0 (h0 ▸ hp)
  have hhp0 : h p ≠ 0 := fun h0 => hp0 (by rw [← hh3 p, h0, map_zero, map_zero])
  have hhhp0 : h (h p) ≠ 0 := fun h0 => hp0 (by rw [← hh3 p, h0, map_zero])
  have hmove := map_not_mem_fourLine_of_eigenParts ρ h hρ hhρ hh3 ha hb
  have ha' : h p + h (h p) + h (h (h p)) ≠ 0 := by
    have e : h p + h (h p) + p = p + h p + h (h p) := by abel
    rw [hh3, e]
    exact ha
  have hb' : h p + ρ (ρ (h (h p))) + ρ (h (h (h p))) ≠ 0 := by
    have e : h p + ρ (ρ (h (h p))) + ρ (h (h (h p))) = ρ (p + ρ (ρ (h p)) + ρ (h (h p))) := by
      simp only [map_add, hh3, rho_rho_rho ρ hρ]
      abel
    rw [e]
    exact fun h0 => hb (eq_zero_of_rho_eq_zero ρ hρ h0)
  have hmove' := map_not_mem_fourLine_of_eigenParts ρ h hρ hhρ hh3 ha' hb'
  have hlineM : ∀ {r : W}, ∀ y ∈ fourLine ρ r, ρ y ∈ fourLine ρ r :=
    fun y hy => map_mem_fourLine_of_mem ρ hρ hy
  have hq1mem : q1 ∈ fourLine ρ (h p) := mem_fourLine_of_mem ρ hρ hpq1 hhp0
  have hhh : h (h p) ∈ fourLine ρ q2 :=
    fourLine_le ρ hlineM hq12 (map_mem_fourLine_map ρ h hhρ hpq1)
  have hne01 : p ≠ q1 := by
    rintro rfl
    exact hmove hpq1
  have hne12 : q1 ≠ q2 := by
    rintro rfl
    exact hmove' (fourLine_le ρ hlineM hq1mem hhh)
  have hne02 : p ≠ q2 := by
    rintro rfl
    have h1 := map_mem_fourLine_map ρ h hhρ hhh
    rw [hh3] at h1
    exact hmove (mem_fourLine_of_mem ρ hρ h1 hp0)
  have hcol : h (h p) = ρ p + ρ (ρ (h p)) := by
    have e := congrArg ρ hc
    rw [map_add, map_add, rho_rho_rho ρ hρ, map_zero] at e
    exact (eq_of_add_eq_zero_of_two e).symm
  have hline : h (h p) ∈ fourLine ρ p ⊔ fourLine ρ q1 := by
    rw [hcol]
    exact Submodule.add_mem_sup (map_mem_fourLine ρ p) (hlineM _ (hlineM _ hpq1))
  exact hPcap p hp q1 hq1 q2 hq2 hne01 hne02 hne12 (mem_sup_of_mem_fourLine ρ hρ hhh hhhp0 hline)

/-- Three-component orbit law: a point p of a cap preserved by h is fixed (h p ∈ ⟨p⟩) or has all
three eigen-parts a p, b p, c p nonzero. -/
theorem map_mem_fourLine_or_eigenParts_ne_zero (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hhρ : ∀ x, h (ρ x) = ρ (h x))
    (hh3 : ∀ x, h (h (h x)) = x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) {p : W} (hp : p ∈ P) :
    h p ∈ fourLine ρ p ∨ (p + h p + h (h p) ≠ 0 ∧ p + ρ (ρ (h p)) + ρ (h (h p)) ≠ 0 ∧
      p + ρ (h p) + ρ (ρ (h (h p))) ≠ 0) := by
  have hlineM : ∀ {r : W}, ∀ y ∈ fourLine ρ r, ρ y ∈ fourLine ρ r :=
    fun y hy => map_mem_fourLine_of_mem ρ hρ hy
  have hsum := eigenPart_sum ρ h hρ p
  have hA := map_eigenPart_one h hh3 p
  have hB := map_eigenPart_rho ρ h hρ hhρ hh3 p
  have hC := map_eigenPart_rho_sq ρ h hρ hhρ hh3 p
  have hhρ1 : ∀ x, (ρ ∘ₗ h) (ρ x) = ρ ((ρ ∘ₗ h) x) := by
    intro x
    simp only [LinearMap.comp_apply, hhρ]
  have hh31 : ∀ x, (ρ ∘ₗ h) ((ρ ∘ₗ h) ((ρ ∘ₗ h) x)) = x := by
    intro x
    simp only [LinearMap.comp_apply, hhρ, hh3, rho_rho_rho ρ hρ]
  have hinv1 : ∀ p ∈ P, ∃ q ∈ P, (ρ ∘ₗ h) p ∈ fourLine ρ q := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := hinv p hp
    exact ⟨q, hq, hlineM _ hpq⟩
  have hhρ2 : ∀ x, (ρ ∘ₗ ρ ∘ₗ h) (ρ x) = ρ ((ρ ∘ₗ ρ ∘ₗ h) x) := by
    intro x
    simp only [LinearMap.comp_apply, hhρ]
  have hh32 : ∀ x, (ρ ∘ₗ ρ ∘ₗ h) ((ρ ∘ₗ ρ ∘ₗ h) ((ρ ∘ₗ ρ ∘ₗ h) x)) = x := by
    intro x
    simp only [LinearMap.comp_apply, hhρ, hh3, rho_rho_rho ρ hρ]
  have hinv2 : ∀ p ∈ P, ∃ q ∈ P, (ρ ∘ₗ ρ ∘ₗ h) p ∈ fourLine ρ q := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := hinv p hp
    exact ⟨q, hq, hlineM _ (hlineM _ hpq)⟩
  have T0 := eigenPart_eq_zero_of_mem_cap_of_eq ρ h hρ hhρ hh3 hP0 hPcap hinv hp
  have T1 : p + ρ (ρ (h p)) + ρ (h (h p)) = 0 →
      p + ρ (h p) + ρ (ρ (h (h p))) = 0 ∨ p + h p + h (h p) = 0 := by
    intro hb
    have := eigenPart_eq_zero_of_mem_cap_of_eq ρ (ρ ∘ₗ h) hρ hhρ1 hh31 hP0 hPcap hinv1 hp
      (by simpa only [LinearMap.comp_apply, hhρ, rho_rho_rho ρ hρ] using hb)
    simpa only [LinearMap.comp_apply, hhρ, rho_rho_rho ρ hρ] using this
  have T2 : p + h p + h (h p) = 0 →
      p + ρ (ρ (h p)) + ρ (h (h p)) = 0 ∨ p + ρ (h p) + ρ (ρ (h (h p))) = 0 := by
    intro ha
    have := eigenPart_eq_zero_of_mem_cap_of_eq ρ (ρ ∘ₗ ρ ∘ₗ h) hρ hhρ2 hh32 hP0 hPcap hinv2 hp
      (by simpa only [LinearMap.comp_apply, hhρ, rho_rho_rho ρ hρ] using ha)
    simpa only [LinearMap.comp_apply, hhρ, rho_rho_rho ρ hρ] using this
  have fixA : p + h p + h (h p) = p → h p ∈ fourLine ρ p := by
    intro e
    rw [e] at hA
    rw [hA]
    exact mem_fourLine_self ρ p
  have fixB : p + ρ (ρ (h p)) + ρ (h (h p)) = p → h p ∈ fourLine ρ p := by
    intro e
    rw [e] at hB
    rw [hB]
    exact map_mem_fourLine ρ p
  have fixC : p + ρ (h p) + ρ (ρ (h (h p))) = p → h p ∈ fourLine ρ p := by
    intro e
    rw [e] at hC
    rw [hC]
    exact hlineM _ (map_mem_fourLine ρ p)
  by_cases hfix : h p ∈ fourLine ρ p
  · exact Or.inl hfix
  refine Or.inr ⟨fun ha => ?_, fun hb => ?_, fun hc => ?_⟩
  · rcases T2 ha with hb | hc
    · have e := hsum
      rw [ha, hb, zero_add, zero_add] at e
      exact hfix (fixC e)
    · have e := hsum
      rw [ha, hc, zero_add, add_zero] at e
      exact hfix (fixB e)
  · rcases T1 hb with hc | ha
    · have e := hsum
      rw [hb, hc, add_zero, add_zero] at e
      exact hfix (fixA e)
    · have e := hsum
      rw [ha, hb, zero_add, zero_add] at e
      exact hfix (fixC e)
  · rcases T0 hc with ha | hb
    · have e := hsum
      rw [ha, hc, zero_add, add_zero] at e
      exact hfix (fixB e)
    · have e := hsum
      rw [hb, hc, add_zero, add_zero] at e
      exact hfix (fixA e)

/-- Concurrency law: b p = b q and c p = c q give p + q = a p + a q, fixed by h and on the three
lines ⟨p⟩ + ⟨q⟩, ⟨h p⟩ + ⟨h q⟩, ⟨h² p⟩ + ⟨h² q⟩. -/
theorem add_mem_sup_of_eigenParts_eq (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hh3 : ∀ x, h (h (h x)) = x) {p q : W}
    (hb : p + ρ (ρ (h p)) + ρ (h (h p)) = q + ρ (ρ (h q)) + ρ (h (h q)))
    (hc : p + ρ (h p) + ρ (ρ (h (h p))) = q + ρ (h q) + ρ (ρ (h (h q)))) :
    p + q = (p + h p + h (h p)) + (q + h q + h (h q)) ∧ h (p + q) = p + q ∧
      p + q ∈ fourLine ρ p ⊔ fourLine ρ q ∧ p + q ∈ fourLine ρ (h p) ⊔ fourLine ρ (h q) ∧
      p + q ∈ fourLine ρ (h (h p)) ⊔ fourLine ρ (h (h q)) := by
  have e1 : p + q = (p + h p + h (h p)) + (q + h q + h (h q)) := by
    have hp := eigenPart_sum ρ h hρ p
    have hq := eigenPart_sum ρ h hρ q
    rw [hb, hc] at hp
    calc p + q = ((p + h p + h (h p)) + (q + ρ (ρ (h q)) + ρ (h (h q))) +
            (q + ρ (h q) + ρ (ρ (h (h q))))) +
          ((q + h q + h (h q)) + (q + ρ (ρ (h q)) + ρ (h (h q))) +
            (q + ρ (h q) + ρ (ρ (h (h q))))) := by rw [hp, hq]
      _ = (p + h p + h (h p)) + (q + h q + h (h q)) +
          ((q + ρ (ρ (h q)) + ρ (h (h q))) + (q + ρ (ρ (h q)) + ρ (h (h q)))) +
          ((q + ρ (h q) + ρ (ρ (h (h q)))) + (q + ρ (h q) + ρ (ρ (h (h q))))) := by abel
      _ = (p + h p + h (h p)) + (q + h q + h (h q)) := by
          rw [add_self_zmod_two, add_self_zmod_two, add_zero, add_zero]
  have e2 : h (p + q) = p + q := by
    rw [e1, map_add, map_eigenPart_one h hh3 p, map_eigenPart_one h hh3 q]
  have e2' : h (h (p + q)) = p + q := by rw [e2, e2]
  refine ⟨e1, e2, Submodule.add_mem_sup (mem_fourLine_self ρ p) (mem_fourLine_self ρ q), ?_, ?_⟩
  · rw [← e2, map_add]
    exact Submodule.add_mem_sup (mem_fourLine_self ρ (h p)) (mem_fourLine_self ρ (h q))
  · rw [← e2', map_add, map_add]
    exact Submodule.add_mem_sup (mem_fourLine_self ρ (h (h p))) (mem_fourLine_self ρ (h (h q)))

end OrderThreeExcess

end HadwigerAndPlane
