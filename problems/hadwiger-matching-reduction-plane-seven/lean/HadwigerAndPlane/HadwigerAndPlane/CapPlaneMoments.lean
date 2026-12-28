import HadwigerAndPlane.CapSectionPencil

set_option autoImplicit false

/-!
# The second pencil moment of the hyperplane sections of a cap

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, P a cap of the projective space of W
over F₄, k f = sectionCount ρ P f, and V a submodule of W closed under ρ (a subspace over F₄).

* sum_sectionCount_pair_annihilator: 16 |V| ∑_(f ∈ V^⊥) k f (k f - 1) =
  |W| (|P| (|P| - 1) + 3 τ(V) + 12 α(V)), where τ(V) counts the ordered pairs (p, q) of distinct
  points of P whose line ⟨p⟩ + ⟨q⟩ meets V and α(V) the ordered pairs with p, q ∈ V.
* sum_sectionCount_plane and sum_sectionCount_pair_plane: the first and second moments at
  |W| = 1024 and |V| = 64, a plane of PG(4, 4).

At |W| = 1024 the functional 0 and three functionals for each of the five solids through a plane
V give, with a = |P ∩ V| and t_i the counts of the solids through V, ∑ t_i = |P| + 4a and
∑ t_i (t_i - 1) = τ(V) + 4 a (a - 1).

Double counting over the functionals vanishing on V: a pair (p, q) is seen by |W| / |U| of them,
U = V + ⟨p⟩ + ⟨q⟩, and |U| is |V|, 4 |V| or 16 |V| as the pair lies in V, its line meets V, or
neither.
-/

namespace HadwigerAndPlane

open Finset

section PlaneMoments

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The sum of a submodule closed under ρ and a line ⟨p⟩ is closed under ρ. -/
theorem map_mem_sup_fourLine (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) (p : W) :
    ∀ v ∈ V ⊔ fourLine ρ p, ρ v ∈ V ⊔ fourLine ρ p := by
  intro v hv
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact Submodule.add_mem_sup (hV y hy) (map_mem_fourLine_of_mem ρ hρ hz)

/-- q ∈ V + ⟨p⟩ with q off ⟨p⟩: the line ⟨p⟩ + ⟨q⟩ meets V. -/
theorem inf_ne_bot_of_mem_sup_fourLine (ρ : W →ₗ[ZMod 2] W) {V : Submodule (ZMod 2) W}
    {p q : W} (hq : q ∉ fourLine ρ p) (hqV : q ∈ V ⊔ fourLine ρ p) :
    (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ≠ ⊥ := by
  obtain ⟨v, hv, x, hx, hvx⟩ := Submodule.mem_sup.1 hqV
  have ev : v = x + q := by
    rw [← hvx, add_comm v x, ← add_assoc, add_self_zmod_two, zero_add]
  have hv0 : v ≠ 0 := by
    intro h0
    apply hq
    rw [h0, zero_add] at hvx
    rw [← hvx]
    exact hx
  intro hbot
  apply hv0
  have hmem : v ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V := by
    refine Submodule.mem_inf.2 ⟨?_, hv⟩
    rw [ev]
    exact Submodule.add_mem_sup hx (mem_fourLine_self ρ q)
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

/-- With p off V, a line ⟨p⟩ + ⟨q⟩ meeting V puts q on V + ⟨p⟩. -/
theorem mem_sup_fourLine_of_inf_ne_bot (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {p q : W} (hp : p ∉ V)
    (hne : (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ≠ ⊥) : q ∈ V ⊔ fourLine ρ p := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hvl, hvV⟩ := Submodule.mem_inf.1 hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hvl
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hvV hv0
    have hb := inf_fourLine_eq_bot_of_notMem ρ hρ hV hp
    have hm : x ∈ V ⊓ fourLine ρ p := Submodule.mem_inf.2 ⟨hvV, hx⟩
    rw [hb, Submodule.mem_bot] at hm
    exact hv0 hm
  have hyU : y ∈ V ⊔ fourLine ρ p := by
    have e : y = (x + y) + x := by
      rw [add_comm x y, add_assoc, add_self_zmod_two, add_zero]
    rw [e]
    exact Submodule.add_mem_sup hvV hx
  exact fourLine_le ρ (map_mem_sup_fourLine ρ hρ hV p) hyU (mem_fourLine_of_mem ρ hρ hy hy0)

variable [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]

open Classical in
/-- Per pair: the functionals vanishing on V, ⟨p⟩ and ⟨q⟩ number |W| / |V| times 1, 1/4 or 1/16
as the pair lies in V, its line meets V, or neither. -/
theorem card_filter_vanish_pair_annihilator (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V)
    {p q : W} (hp0 : p ≠ 0) (hq : q ∉ fourLine ρ p) :
    ((univ.filter fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0).filter fun f =>
        (f p = 0 ∧ f (ρ p) = 0) ∧ (f q = 0 ∧ f (ρ q) = 0)).card * (16 * Nat.card V) =
      Fintype.card W * (1 + 3 * (if (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ≠ ⊥ then 1 else 0) +
        12 * (if p ∈ V ∧ q ∈ V then 1 else 0)) := by
  have : Finite W := Finite.of_fintype W
  have hq0 : q ≠ 0 := fun h => hq (h ▸ (fourLine ρ p).zero_mem)
  have hfa : ((univ.filter fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0).filter fun f =>
      (f p = 0 ∧ f (ρ p) = 0) ∧ (f q = 0 ∧ f (ρ q) = 0)) =
      univ.filter fun f : Module.Dual (ZMod 2) W =>
        ∀ v ∈ V ⊔ fourLine ρ p ⊔ fourLine ρ q, f v = 0 := by
    rw [filter_filter]
    apply filter_congr
    intro f _
    rw [forall_sup_iff, forall_sup_iff, forall_fourLine_iff, forall_fourLine_iff]
    tauto
  rw [hfa]
  have h := card_filter_dual_mul_natCard (W := W) (V ⊔ fourLine ρ p ⊔ fourLine ρ q)
  set c := (univ.filter fun f : Module.Dual (ZMod 2) W =>
    ∀ v ∈ V ⊔ fourLine ρ p ⊔ fourLine ρ q, f v = 0).card with hc
  have hVp : ∀ v ∈ V ⊔ fourLine ρ p, ρ v ∈ V ⊔ fourLine ρ p := map_mem_sup_fourLine ρ hρ hV p
  by_cases hpV : p ∈ V
  · have e1 : V ⊔ fourLine ρ p = V := sup_eq_left.2 (fourLine_le ρ hV hpV)
    have hmeet : (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ≠ ⊥ := by
      intro hbot
      have hm : p ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V :=
        Submodule.mem_inf.2 ⟨Submodule.mem_sup_left (mem_fourLine_self ρ p), hpV⟩
      rw [hbot, Submodule.mem_bot] at hm
      exact hp0 hm
    rw [if_pos hmeet]
    by_cases hqV : q ∈ V
    · have e2 : V ⊔ fourLine ρ p ⊔ fourLine ρ q = V := by
        rw [e1]
        exact sup_eq_left.2 (fourLine_le ρ hV hqV)
      rw [e2] at h
      rw [if_pos (show p ∈ V ∧ q ∈ V from ⟨hpV, hqV⟩)]
      calc c * (16 * Nat.card V) = 16 * (c * Nat.card V) := by ring
        _ = _ := by rw [h]; ring
    · rw [e1, natCard_sup_fourLine ρ hρ hV hqV] at h
      rw [if_neg (show ¬ (p ∈ V ∧ q ∈ V) from fun h' => hqV h'.2)]
      calc c * (16 * Nat.card V) = 4 * (c * (4 * Nat.card V)) := by ring
        _ = _ := by rw [h]; ring
  · have hc4 : Nat.card ↥(V ⊔ fourLine ρ p) = 4 * Nat.card V := natCard_sup_fourLine ρ hρ hV hpV
    rw [if_neg (show ¬ (p ∈ V ∧ q ∈ V) from fun h' => hpV h'.1)]
    by_cases hqU : q ∈ V ⊔ fourLine ρ p
    · have e2 : V ⊔ fourLine ρ p ⊔ fourLine ρ q = V ⊔ fourLine ρ p :=
        sup_eq_left.2 (fourLine_le ρ hVp hqU)
      rw [e2, hc4] at h
      rw [if_pos (inf_ne_bot_of_mem_sup_fourLine ρ hq hqU)]
      calc c * (16 * Nat.card V) = 4 * (c * (4 * Nat.card V)) := by ring
        _ = _ := by rw [h]; ring
    · have hmeet : ¬ ((fourLine ρ p ⊔ fourLine ρ q) ⊓ V ≠ ⊥) := fun hne =>
        hqU (mem_sup_fourLine_of_inf_ne_bot ρ hρ hV hpV hne)
      rw [natCard_sup_fourLine ρ hρ hVp hqU, hc4] at h
      rw [if_neg hmeet]
      calc c * (16 * Nat.card V) = c * (4 * (4 * Nat.card V)) := by ring
        _ = _ := by rw [h]; ring

open Classical in
/-- Second pencil moment: for a submodule V closed under ρ,
16 |V| ∑_(f ∈ V^⊥) k f (k f - 1) = |W| (|P| (|P| - 1) + 3 τ(V) + 12 α(V)), τ(V) the ordered pairs
of distinct points of P whose line meets V, α(V) the ordered pairs inside V. -/
theorem sum_sectionCount_pair_annihilator (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) (V : Submodule (ZMod 2) W)
    (hV : ∀ v ∈ V, ρ v ∈ V) :
    (∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
        sectionCount ρ P f * (sectionCount ρ P f - 1)) * (16 * Nat.card V) =
      Fintype.card W * (P.card * (P.card - 1) +
        3 * (P.offDiag.filter fun pq => (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ V ≠ ⊥).card +
        12 * (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∈ V).card) := by
  set A := univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0) with hA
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
        (f pq.1 = 0 ∧ f (ρ pq.1) = 0) ∧ (f pq.2 = 0 ∧ f (ρ pq.2) = 0)).card * (16 * Nat.card V) =
      Fintype.card W * (1 + 3 * (if (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ V ≠ ⊥ then 1 else 0) +
        12 * (if pq.1 ∈ V ∧ pq.2 ∈ V then 1 else 0)) := by
    rintro ⟨p, q⟩ hpq
    rw [mem_offDiag] at hpq
    obtain ⟨hp, hq, hne⟩ := hpq
    have hp0 : p ≠ 0 := fun h => hP0 (h ▸ hp)
    exact card_filter_vanish_pair_annihilator ρ hρ hV hp0 (hPdist p hp q hq hne)
  have hsum : ∑ pq ∈ P.offDiag,
      (1 + 3 * (if (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ V ≠ ⊥ then 1 else 0) +
        12 * (if pq.1 ∈ V ∧ pq.2 ∈ V then 1 else 0)) =
      P.card * (P.card - 1) +
        3 * (P.offDiag.filter fun pq => (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ V ≠ ⊥).card +
        12 * (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∈ V).card := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum, ← mul_sum,
      card_filter, card_filter, offDiag_card, Nat.mul_sub_one]
  rw [hswap, sum_mul, sum_congr rfl hterm, ← mul_sum, hsum]

open Classical in
/-- At |W| = 1024 and |V| = 64 (a plane of PG(4, 4) closed under ρ), the sixteen functionals
vanishing on V carry ∑ k f = 4 |P| + 12 |P ∩ V|. -/
theorem sum_sectionCount_plane (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V)
    (hW : Fintype.card W = 1024) (hV64 : Nat.card V = 64) :
    ∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
        sectionCount ρ P f = 4 * P.card + 12 * (P.filter fun p => p ∈ V).card := by
  have h := sum_sectionCount_annihilator (P := P) ρ hρ V hV
  rw [hV64, hW] at h
  omega

open Classical in
/-- At |W| = 1024 and |V| = 64 (a plane of PG(4, 4) closed under ρ):
∑_(f ∈ V^⊥) k f (k f - 1) = |P| (|P| - 1) + 3 τ(V) + 12 α(V). -/
theorem sum_sectionCount_pair_plane (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) (V : Submodule (ZMod 2) W)
    (hV : ∀ v ∈ V, ρ v ∈ V) (hW : Fintype.card W = 1024) (hV64 : Nat.card V = 64) :
    ∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
        sectionCount ρ P f * (sectionCount ρ P f - 1) =
      P.card * (P.card - 1) +
        3 * (P.offDiag.filter fun pq => (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ V ≠ ⊥).card +
        12 * (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∈ V).card := by
  have h := sum_sectionCount_pair_annihilator ρ hρ hP0 hPdist V hV
  rw [hV64, hW] at h
  generalize P.card * (P.card - 1) = x at h ⊢
  omega

end PlaneMoments

end HadwigerAndPlane
