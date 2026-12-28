import HadwigerAndPlane.CapPlaneMoments

set_option autoImplicit false

/-!
# Secant pairs at the vectors of a plane off the cap

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, P a cap of the projective space of W
over F₄, X_P = pointBase ρ P, V a submodule of W closed under ρ, a = |P ∩ V|, and
σ(Q) = |{(p, q) ∈ P.offDiag : Q ∈ ⟨p⟩ + ⟨q⟩}| for a vector Q.

* card_filter_plane_secant_pair: the vectors of V off X_P on the line ⟨p⟩ + ⟨q⟩ of two distinct
  points of P number 9 when p, q ∈ V, 3 when p, q ∉ V and the line meets V, and 0 otherwise.
* sum_card_secantPairs_plane: ∑_(Q ∈ V, Q ∉ X_P) σ(Q) + 6 a (|P| - a) = 3 τ(V) + 6 α(V), with
  τ(V) and α(V) as in sum_sectionCount_pair_annihilator.
* sum_sectionCount_pair_plane_secant: at |W| = 1024 and |V| = 64,
  ∑_(f ∈ V^⊥) k f (k f - 1) = |P| (|P| - 1) + 6 a (|P| - 1) + ∑_(Q ∈ V, Q ∉ X_P) σ(Q);
  sum_sectionCount_pair_plane_secant_22 is the case |P| = 22.

A point of the plane V off the cap carries three vectors, each with σ twice the number of
secants through the point, so the last sum is 6 S, S the secant incidences of the points of the
plane off the cap. With three functionals for each of the five solids through V and t_i their
counts, ∑ t_i (t_i - 1) = 2 a (|P| - 1) + 2 S; at |P| = 22 and S = ε + 2 (21 - a) this is
∑ t_i ^ 2 = 106 + 42 a + 2 ε.
-/

namespace HadwigerAndPlane

open Finset

section PlaneBridge

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- With p ∈ V and q ∉ V, a vector of V on ⟨p⟩ + ⟨q⟩ lies on ⟨p⟩. -/
theorem mem_fourLine_of_mem_sup_of_mem (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {p q x : W} (hp : p ∈ V) (hq : q ∉ V)
    (hx : x ∈ fourLine ρ p ⊔ fourLine ρ q) (hxV : x ∈ V) : x ∈ fourLine ρ p := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have hyV : y ∈ V := fourLine_le ρ hV hp hy
  have hzV : z ∈ V := by
    have e : z = (y + z) + y := by
      rw [add_comm y z, add_assoc, add_self_zmod_two, add_zero]
    rw [e]
    exact V.add_mem hxV hyV
  have hm : z ∈ V ⊓ fourLine ρ q := Submodule.mem_inf.2 ⟨hzV, hz⟩
  rw [inf_fourLine_eq_bot_of_notMem ρ hρ hV hq, Submodule.mem_bot] at hm
  rw [hm, add_zero]
  exact hy

/-- P a cap: a vector of X_P on the line ⟨p⟩ + ⟨q⟩ of two distinct points of P lies on ⟨p⟩ or
on ⟨q⟩. -/
theorem mem_fourLine_or_of_mem_pointBase [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {p q x : W} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) (hx : x ∈ fourLine ρ p ⊔ fourLine ρ q)
    (hxX : x ∈ pointBase ρ P) : x ∈ fourLine ρ p ∨ x ∈ fourLine ρ q := by
  by_cases hx0 : x = 0
  · left
    rw [hx0]
    exact (fourLine ρ p).zero_mem
  obtain ⟨r, hr, hxr⟩ := exists_of_mem_pointBase ρ hxX hx0
  have hrL : r ∈ fourLine ρ p ⊔ fourLine ρ q := mem_sup_of_mem_fourLine ρ hρ hxr hx0 hx
  by_cases hrp : r = p
  · left
    rw [← hrp]
    exact hxr
  by_cases hrq : r = q
  · right
    rw [← hrq]
    exact hxr
  exact absurd hrL (hPcap p hp q hq r hr hpq (Ne.symm hrp) (Ne.symm hrq))

open Classical in
/-- The vectors of a submodule M number Nat.card M. -/
theorem card_filter_mem_eq_natCard [Fintype W] (M : Submodule (ZMod 2) W) :
    (univ.filter fun x : W => x ∈ M).card = Nat.card M := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp)

/-- The line ⟨p⟩ of a vector p ≠ 0 has 4 vectors. -/
theorem natCard_fourLine_eq_four [Finite W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {p : W} (hp : p ≠ 0) : Nat.card (fourLine ρ p) = 4 := by
  rw [natCard_submodule_eq_two_pow, finrank_fourLine ρ hρ hp]
  norm_num

/-- The line ⟨p⟩ + ⟨q⟩ of two distinct points has 16 vectors. -/
theorem natCard_sup_fourLine_pair [Finite W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {p q : W} (hp : p ≠ 0) (hq0 : q ≠ 0)
    (hq : q ∉ fourLine ρ p) : Nat.card ↥(fourLine ρ p ⊔ fourLine ρ q) = 16 := by
  rw [natCard_submodule_eq_two_pow, finrank_sup_of_inf_eq_bot (fourLine_inf_eq_bot ρ hρ hq),
    finrank_fourLine ρ hρ hp, finrank_fourLine ρ hρ hq0]
  norm_num

/-- With p ∉ V, a line ⟨p⟩ + ⟨q⟩ meeting V meets it in 4 vectors (one point). -/
theorem natCard_sup_inf_eq_four [Finite W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V)
    {p q : W} (hp : p ∉ V) (hq0 : q ≠ 0) (hq : q ∉ fourLine ρ p)
    (hne : (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ≠ ⊥) :
    Nat.card ↥((fourLine ρ p ⊔ fourLine ρ q) ⊓ V) = 4 := by
  have hp0 : p ≠ 0 := fun h => hp (h ▸ V.zero_mem)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hMρ : ∀ y ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V,
      ρ y ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V := fun y hy =>
    Submodule.mem_inf.2
      ⟨map_mem_sup_of_mem ρ hρ (Submodule.mem_inf.1 hy).1, hV y (Submodule.mem_inf.1 hy).2⟩
  have hlow := Submodule.finrank_mono (fourLine_le ρ hMρ hv)
  rw [finrank_fourLine ρ hρ hv0] at hlow
  have hbot : (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ⊓ fourLine ρ p = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : x ∈ V ⊓ fourLine ρ p :=
      Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 (Submodule.mem_inf.1 hx).1).2,
        (Submodule.mem_inf.1 hx).2⟩
    rw [inf_fourLine_eq_bot_of_notMem ρ hρ hV hp, Submodule.mem_bot] at hx'
    exact hx'
  have hup := Submodule.finrank_mono
    (show (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ⊔ fourLine ρ p ≤ fourLine ρ p ⊔ fourLine ρ q from
      sup_le inf_le_left le_sup_left)
  rw [finrank_sup_of_inf_eq_bot hbot, finrank_fourLine ρ hρ hp0,
    finrank_sup_of_inf_eq_bot (fourLine_inf_eq_bot ρ hρ hq), finrank_fourLine ρ hρ hp0,
    finrank_fourLine ρ hρ hq0] at hup
  have h2 : Module.finrank (ZMod 2) ↥((fourLine ρ p ⊔ fourLine ρ q) ⊓ V) = 2 := by omega
  rw [natCard_submodule_eq_two_pow, h2]
  norm_num

open Classical in
/-- For distinct points p, q of a cap P, the vectors of V off X_P on ⟨p⟩ + ⟨q⟩, plus 3 for each
of p, q alone in V, equal 3 [⟨p⟩ + ⟨q⟩ meets V] + 6 [p, q ∈ V]: the count is 9 when p, q ∈ V,
0 when one of them is in V, 3 when neither is and the line meets V, 0 otherwise. -/
theorem card_filter_plane_secant_pair [Fintype W] [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {p q : W} (hp : p ∈ P) (hq : q ∈ P)
    (hpq : p ≠ q) :
    ((univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P).filter fun Q =>
        Q ∈ fourLine ρ p ⊔ fourLine ρ q).card +
      3 * ((if p ∈ V ∧ q ∉ V then 1 else 0) + (if p ∉ V ∧ q ∈ V then 1 else 0)) =
    3 * (if (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ≠ ⊥ then 1 else 0) +
      6 * (if p ∈ V ∧ q ∈ V then 1 else 0) := by
  have : Finite W := Finite.of_fintype W
  have hp0 : p ≠ 0 := fun h => hP0 (h ▸ hp)
  have hq0 : q ≠ 0 := fun h => hP0 (h ▸ hq)
  have hqp : q ∉ fourLine ρ p := hPdist p hp q hq hpq
  have hT : ((univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P).filter fun Q =>
      Q ∈ fourLine ρ p ⊔ fourLine ρ q) =
      univ.filter fun Q : W => Q ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ∧ Q ∉ pointBase ρ P := by
    rw [filter_filter]
    apply filter_congr
    intro Q _
    rw [Submodule.mem_inf]
    tauto
  rw [hT]
  by_cases hpV : p ∈ V <;> by_cases hqV : q ∈ V
  · have hLV : fourLine ρ p ⊔ fourLine ρ q ≤ V :=
      sup_le (fourLine_le ρ hV hpV) (fourLine_le ρ hV hqV)
    have hmeet : (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ≠ ⊥ := by
      intro hb
      have hm : p ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V :=
        Submodule.mem_inf.2 ⟨Submodule.mem_sup_left (mem_fourLine_self ρ p), hpV⟩
      rw [hb, Submodule.mem_bot] at hm
      exact hp0 hm
    rw [if_pos hmeet, if_pos (show p ∈ V ∧ q ∈ V from ⟨hpV, hqV⟩),
      if_neg (show ¬ (p ∈ V ∧ q ∉ V) from fun h => h.2 hqV),
      if_neg (show ¬ (p ∉ V ∧ q ∈ V) from fun h => h.1 hpV)]
    have hA : (univ.filter fun Q : W => Q ∈ fourLine ρ p ⊔ fourLine ρ q).card = 16 := by
      rw [card_filter_mem_eq_natCard, natCard_sup_fourLine_pair ρ hρ hp0 hq0 hqp]
    have hX : ((univ.filter fun Q : W => Q ∈ fourLine ρ p ⊔ fourLine ρ q).filter fun Q =>
        Q ∈ pointBase ρ P) = (univ.filter fun Q : W => Q ∈ fourLine ρ p) ∪
          (univ.filter fun Q : W => Q ∈ fourLine ρ q) := by
      ext Q
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨hQL, hQX⟩
        exact mem_fourLine_or_of_mem_pointBase ρ hρ hPcap hp hq hpq hQL hQX
      · rintro (h | h)
        · exact ⟨Submodule.mem_sup_left h, mem_pointBase_of_mem ρ hp h⟩
        · exact ⟨Submodule.mem_sup_right h, mem_pointBase_of_mem ρ hq h⟩
    have hI : (univ.filter fun Q : W => Q ∈ fourLine ρ p) ∩
        (univ.filter fun Q : W => Q ∈ fourLine ρ q) = {0} := by
      ext Q
      simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        have hm : Q ∈ fourLine ρ p ⊓ fourLine ρ q := Submodule.mem_inf.2 ⟨h1, h2⟩
        rw [fourLine_inf_eq_bot ρ hρ hqp, Submodule.mem_bot] at hm
        exact hm
      · rintro rfl
        exact ⟨(fourLine ρ p).zero_mem, (fourLine ρ q).zero_mem⟩
    have hU := card_union_add_card_inter (univ.filter fun Q : W => Q ∈ fourLine ρ p)
      (univ.filter fun Q : W => Q ∈ fourLine ρ q)
    rw [hI, card_singleton, card_filter_mem_eq_natCard, card_filter_mem_eq_natCard,
      natCard_fourLine_eq_four ρ hρ hp0, natCard_fourLine_eq_four ρ hρ hq0] at hU
    have hS := card_filter_add_card_filter_not
      (s := univ.filter fun Q : W => Q ∈ fourLine ρ p ⊔ fourLine ρ q)
      (fun Q => Q ∈ pointBase ρ P)
    rw [hX, hA] at hS
    have hT2 : (univ.filter fun Q : W =>
        Q ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ∧ Q ∉ pointBase ρ P) =
        ((univ.filter fun Q : W => Q ∈ fourLine ρ p ⊔ fourLine ρ q).filter fun Q =>
          ¬ Q ∈ pointBase ρ P) := by
      rw [filter_filter]
      apply filter_congr
      intro Q _
      rw [Submodule.mem_inf]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, hLV h1⟩, h2⟩
    rw [hT2]
    omega
  · have hmeet : (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ≠ ⊥ := by
      intro hb
      have hm : p ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V :=
        Submodule.mem_inf.2 ⟨Submodule.mem_sup_left (mem_fourLine_self ρ p), hpV⟩
      rw [hb, Submodule.mem_bot] at hm
      exact hp0 hm
    rw [if_pos hmeet, if_pos (show p ∈ V ∧ q ∉ V from ⟨hpV, hqV⟩),
      if_neg (show ¬ (p ∉ V ∧ q ∈ V) from fun h => h.1 hpV),
      if_neg (show ¬ (p ∈ V ∧ q ∈ V) from fun h => hqV h.2)]
    have h0 : (univ.filter fun Q : W =>
        Q ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ∧ Q ∉ pointBase ρ P).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro Q - ⟨hQ, hQX⟩
      rw [Submodule.mem_inf] at hQ
      exact hQX (mem_pointBase_of_mem ρ hp
        (mem_fourLine_of_mem_sup_of_mem ρ hρ hV hpV hqV hQ.1 hQ.2))
    omega
  · have hmeet : (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ≠ ⊥ := by
      intro hb
      have hm : q ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V :=
        Submodule.mem_inf.2 ⟨Submodule.mem_sup_right (mem_fourLine_self ρ q), hqV⟩
      rw [hb, Submodule.mem_bot] at hm
      exact hq0 hm
    rw [if_pos hmeet, if_neg (show ¬ (p ∈ V ∧ q ∉ V) from fun h => hpV h.1),
      if_pos (show p ∉ V ∧ q ∈ V from ⟨hpV, hqV⟩),
      if_neg (show ¬ (p ∈ V ∧ q ∈ V) from fun h => hpV h.1)]
    have h0 : (univ.filter fun Q : W =>
        Q ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ∧ Q ∉ pointBase ρ P).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro Q - ⟨hQ, hQX⟩
      rw [Submodule.mem_inf] at hQ
      have hQL : Q ∈ fourLine ρ q ⊔ fourLine ρ p := by
        rw [sup_comm]
        exact hQ.1
      exact hQX (mem_pointBase_of_mem ρ hq
        (mem_fourLine_of_mem_sup_of_mem ρ hρ hV hqV hpV hQL hQ.2))
    omega
  · rw [if_neg (show ¬ (p ∈ V ∧ q ∉ V) from fun h => hpV h.1),
      if_neg (show ¬ (p ∉ V ∧ q ∈ V) from fun h => hqV h.2),
      if_neg (show ¬ (p ∈ V ∧ q ∈ V) from fun h => hpV h.1)]
    have hT3 : (univ.filter fun Q : W =>
        Q ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ∧ Q ∉ pointBase ρ P) =
        (univ.filter fun Q : W => Q ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V).erase 0 := by
      ext Q
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨hQ, hQX⟩
        refine ⟨fun h => hQX ?_, hQ⟩
        rw [h]
        exact mem_insert_self 0 _
      · rintro ⟨hQ0, hQ⟩
        refine ⟨hQ, fun hQX => ?_⟩
        rw [Submodule.mem_inf] at hQ
        rcases mem_fourLine_or_of_mem_pointBase ρ hρ hPcap hp hq hpq hQ.1 hQX with h | h
        · exact hpV (fourLine_le ρ hV hQ.2 (mem_fourLine_of_mem ρ hρ h hQ0))
        · exact hqV (fourLine_le ρ hV hQ.2 (mem_fourLine_of_mem ρ hρ h hQ0))
    have hc := card_erase_of_mem (show (0 : W) ∈
      (univ.filter fun Q : W => Q ∈ (fourLine ρ p ⊔ fourLine ρ q) ⊓ V) by simp)
    rw [card_filter_mem_eq_natCard] at hc
    rw [hT3, hc]
    by_cases hmeet : (fourLine ρ p ⊔ fourLine ρ q) ⊓ V ≠ ⊥
    · have h4 := natCard_sup_inf_eq_four ρ hρ hV hpV hq0 hqp hmeet
      rw [if_pos hmeet]
      omega
    · have hb : (fourLine ρ p ⊔ fourLine ρ q) ⊓ V = ⊥ := not_not.1 hmeet
      have h1 : Nat.card ↥((fourLine ρ p ⊔ fourLine ρ q) ⊓ V) = 1 := by
        rw [hb, natCard_submodule_eq_two_pow, finrank_bot]
        norm_num
      rw [if_neg hmeet]
      omega

open Classical in
/-- Plane bridge: ∑_(Q ∈ V, Q ∉ X_P) σ(Q) + 6 a (|P| - a) = 3 τ(V) + 6 α(V), σ(Q) the ordered
pairs of distinct points of P whose line contains Q, a = |P ∩ V|, τ(V) the ordered pairs whose
line meets V, α(V) the ordered pairs inside V. -/
theorem sum_card_secantPairs_plane [Fintype W] [DecidableEq W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) :
    (∑ Q ∈ univ.filter (fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P),
        (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card) +
      6 * ((P.filter fun p => p ∈ V).card * (P.card - (P.filter fun p => p ∈ V).card)) =
    3 * (P.offDiag.filter fun pq => (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ V ≠ ⊥).card +
      6 * (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∈ V).card := by
  have hswap : ∑ Q ∈ univ.filter (fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P),
        (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card =
      ∑ pq ∈ P.offDiag, ((univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P).filter fun Q =>
        Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
    simp only [card_filter]
    exact sum_comm
  have hterm : ∀ pq ∈ P.offDiag,
      ((univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P).filter fun Q =>
        Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card +
        3 * ((if pq.1 ∈ V ∧ pq.2 ∉ V then 1 else 0) + (if pq.1 ∉ V ∧ pq.2 ∈ V then 1 else 0)) =
      3 * (if (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ V ≠ ⊥ then 1 else 0) +
        6 * (if pq.1 ∈ V ∧ pq.2 ∈ V then 1 else 0) := by
    rintro ⟨p, q⟩ hpq
    rw [mem_offDiag] at hpq
    obtain ⟨hp, hq, hne⟩ := hpq
    exact card_filter_plane_secant_pair ρ hρ hP0 hPdist hPcap hV hp hq hne
  have hsum := sum_congr rfl hterm
  simp only [sum_add_distrib, ← mul_sum, ← card_filter] at hsum
  have hc := card_filter_add_card_filter_not (s := P) (fun p => p ∈ V)
  have hmix1 : (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∉ V).card =
      (P.filter fun p => p ∈ V).card * (P.card - (P.filter fun p => p ∈ V).card) := by
    have e : (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∉ V) =
        (P.filter fun p => p ∈ V) ×ˢ (P.filter fun p => p ∉ V) := by
      ext ⟨p, q⟩
      simp only [mem_filter, mem_offDiag, mem_product]
      constructor
      · rintro ⟨⟨hp, hq, _⟩, hpV, hqV⟩
        exact ⟨⟨hp, hpV⟩, hq, hqV⟩
      · rintro ⟨⟨hp, hpV⟩, hq, hqV⟩
        exact ⟨⟨hp, hq, fun h => hqV (h ▸ hpV)⟩, hpV, hqV⟩
    rw [e, card_product]
    congr 1
    omega
  have hmix2 : (P.offDiag.filter fun pq => pq.1 ∉ V ∧ pq.2 ∈ V).card =
      (P.filter fun p => p ∈ V).card * (P.card - (P.filter fun p => p ∈ V).card) := by
    have e : (P.offDiag.filter fun pq => pq.1 ∉ V ∧ pq.2 ∈ V) =
        (P.filter fun p => p ∉ V) ×ˢ (P.filter fun p => p ∈ V) := by
      ext ⟨p, q⟩
      simp only [mem_filter, mem_offDiag, mem_product]
      constructor
      · rintro ⟨⟨hp, hq, _⟩, hpV, hqV⟩
        exact ⟨⟨hp, hpV⟩, hq, hqV⟩
      · rintro ⟨⟨hp, hpV⟩, hq, hqV⟩
        exact ⟨⟨hp, hq, fun h => hpV (h ▸ hqV)⟩, hpV, hqV⟩
    rw [e, card_product, mul_comm]
    congr 1
    omega
  rw [hmix1, hmix2] at hsum
  rw [hswap]
  generalize (P.filter fun p => p ∈ V).card * (P.card - (P.filter fun p => p ∈ V).card) = X
    at hsum ⊢
  omega

open Classical in
/-- At |W| = 1024 and |V| = 64 (a plane of PG(4, 4)):
∑_(f ∈ V^⊥) k f (k f - 1) = |P| (|P| - 1) + 6 a (|P| - 1) + ∑_(Q ∈ V, Q ∉ X_P) σ(Q). -/
theorem sum_sectionCount_pair_plane_secant [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]
    [DecidableEq W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hP0 : (0 : W) ∉ P) (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hW : Fintype.card W = 1024)
    (hV64 : Nat.card V = 64) :
    ∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
        sectionCount ρ P f * (sectionCount ρ P f - 1) =
      P.card * (P.card - 1) + 6 * ((P.filter fun p => p ∈ V).card * (P.card - 1)) +
        ∑ Q ∈ univ.filter (fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P),
          (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
  have h1 := sum_sectionCount_pair_plane ρ hρ hP0 hPdist V hV hW hV64
  have h2 := sum_card_secantPairs_plane ρ hρ hP0 hPdist hPcap V hV
  have h3 : (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∈ V).card =
      (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) := by
    have e : (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∈ V) =
        (P.filter fun p => p ∈ V).offDiag := by
      ext ⟨p, q⟩
      simp only [mem_filter, mem_offDiag]
      tauto
    rw [e, offDiag_card, Nat.mul_sub_one]
  have hle : (P.filter fun p => p ∈ V).card ≤ P.card := card_filter_le _ _
  have h4 : (P.filter fun p => p ∈ V).card * (P.card - (P.filter fun p => p ∈ V).card) +
      (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) =
      (P.filter fun p => p ∈ V).card * (P.card - 1) := by
    rcases Nat.eq_zero_or_pos (P.filter fun p => p ∈ V).card with h0 | hpos
    · rw [h0]
      simp
    · rw [← Nat.mul_add]
      congr 1
      omega
  rw [h1]
  generalize (P.filter fun p => p ∈ V).card * (P.card - (P.filter fun p => p ∈ V).card) = Y1
    at h2 h4
  generalize (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) = Y2
    at h2 h3 h4
  generalize (P.filter fun p => p ∈ V).card * (P.card - 1) = Y3 at h4 ⊢
  omega

open Classical in
/-- The case |P| = 22: ∑_(f ∈ V^⊥) k f (k f - 1) = 462 + 126 a + ∑_(Q ∈ V, Q ∉ X_P) σ(Q). -/
theorem sum_sectionCount_pair_plane_secant_22 [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]
    [DecidableEq W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hP0 : (0 : W) ∉ P) (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hW : Fintype.card W = 1024)
    (hV64 : Nat.card V = 64) (hP22 : P.card = 22) :
    ∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
        sectionCount ρ P f * (sectionCount ρ P f - 1) =
      462 + 126 * (P.filter fun p => p ∈ V).card +
        ∑ Q ∈ univ.filter (fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P),
          (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card := by
  rw [sum_sectionCount_pair_plane_secant ρ hρ hP0 hPdist hPcap V hV hW hV64, hP22]
  omega

end PlaneBridge

end HadwigerAndPlane
