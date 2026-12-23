import Mathlib
import HadwigerAndPlane.Peeling

set_option autoImplicit false

/-!
# The first peeling as a finite procedure

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Lemma lem:peeling (a) and its proof (Section 4), with
eq:reference-image-cap and eq:pin-budgets. Definitions and proofs are ours, from mathlib alone; the
Lean code of the claim is not used. All data are arguments.

The procedure is stated abstractly: pin states `P` with a rank `rk` and a pinned event `Pin`,
and at each pin state a set of constraints `(E, t, p')` (an exact-image event `E` of rank `t ≥ 1`
modulo the pins, whose conditioning moves to the pin state `p'` of rank `rk p + t`), subject to the
reference image cap `ν (Pin p') ≤ 2 ^ (-(1 - ε) rk p' N)` (`PeelConstraints`).

* `peel_leaf`: a part of mass above `2 ^ (-ζ N - (1 - ζ) rk p N)` contains a leaf: a sub-part with a
  pin state of rank at most `K₁`, the same mass bound, and no violated constraint
  (eq:leaf-minentropy).
  Termination is the rank comparison `peeling_rank_lt` (eq:peeling-rank-comparison).
* `peel_partition`: pairwise disjoint leaves inside the residual support whose complement has
  mass at most `2 ^ (-ζ N)`.
* `peel_partition_density`: every leaf also has normalized density at most
  `2 ^ ((D + K₁ + 1) N) ν` (`leaf_density_le`).
* Fixed instance (regression guard, not evidence): `peel_hyps_witness`, with one non-empty
  constraint.
-/

namespace HadwigerAndPlane

open Real

section PeelProc

variable {X P : Type*} [DecidableEq X]

/-- The constraints of the peeling (Section 4 with eq:reference-image-cap): a constraint
`(E, t, p')` at the pin state `p` has rank `t ≥ 1` modulo the pins, moves to the pin state `p'` of
rank `rk p + t`, conditioning on it stays inside `Pin p'`, and the reference law gives `Pin p'` mass
at most `2 ^ (-(1 - ε) rk p' N)`. -/
def PeelConstraints (ν : X → ℝ) (rk : P → ℕ) (Pin : P → Finset X)
    (C : P → Set (Finset X × ℕ × P)) (ε N : ℝ) : Prop :=
  ∀ p, ∀ c ∈ C p, 1 ≤ c.2.1 ∧ rk c.2.2 = rk p + c.2.1 ∧ c.1 ∩ Pin p ⊆ Pin c.2.2 ∧
    ∑ x ∈ Pin c.2.2, ν x ≤ (2 : ℝ) ^ (-(1 - ε) * (rk c.2.2 : ℝ) * N)

/-- A leaf of the peeling at the pin state `p` (Section 4): the part `S` lies in `Pin p`, its mass
exceeds `2 ^ (-ζ N - (1 - ζ) rk p N)`, and no constraint at `p` is violated:
`σ (S ∩ E) ≤ 2 ^ (-(1 - ζ) t N) σ S` (eq:leaf-minentropy). -/
def IsPeelLeaf (σ : X → ℝ) (rk : P → ℕ) (Pin : P → Finset X) (C : P → Set (Finset X × ℕ × P))
    (ζ N : ℝ) (S : Finset X) (p : P) : Prop :=
  S ⊆ Pin p ∧ (2 : ℝ) ^ (-ζ * N - (1 - ζ) * (rk p : ℝ) * N) < ∑ x ∈ S, σ x ∧
    ∀ c ∈ C p, ∑ x ∈ S ∩ c.1, σ x ≤ (2 : ℝ) ^ (-(1 - ζ) * (c.2.1 : ℝ) * N) * ∑ x ∈ S, σ x

/-- Lemma lem:peeling (a), one leaf (Section 4): under the density cap `σ ≤ 2 ^ (D N) ν` and
`D + ζ ≤ (ζ - ε) K₁`, a part of mass above `2 ^ (-ζ N - (1 - ζ) rk p N)` contains a leaf whose pin
state has rank at most `K₁`. -/
theorem peel_leaf {σ ν : X → ℝ} {rk : P → ℕ} {Pin : P → Finset X}
    {C : P → Set (Finset X × ℕ × P)} {D ζ ε N : ℝ} {K₁ : ℕ} (hN : 0 < N) (hεζ : ε < ζ)
    (hK : D + ζ ≤ (ζ - ε) * K₁) (hν : ∀ x, 0 ≤ ν x) (hcap : ∀ x, σ x ≤ (2 : ℝ) ^ (D * N) * ν x)
    (hC : PeelConstraints ν rk Pin C ε N) :
    ∀ (p : P) (S : Finset X), S ⊆ Pin p → rk p ≤ K₁ →
      (2 : ℝ) ^ (-ζ * N - (1 - ζ) * (rk p : ℝ) * N) < ∑ x ∈ S, σ x →
      ∃ (p' : P) (S' : Finset X), S' ⊆ S ∧ rk p' ≤ K₁ ∧ IsPeelLeaf σ rk Pin C ζ N S' p' := by
  suffices h : ∀ n : ℕ, ∀ (p : P) (S : Finset X), K₁ - rk p = n → S ⊆ Pin p → rk p ≤ K₁ →
      (2 : ℝ) ^ (-ζ * N - (1 - ζ) * (rk p : ℝ) * N) < ∑ x ∈ S, σ x →
      ∃ (p' : P) (S' : Finset X), S' ⊆ S ∧ rk p' ≤ K₁ ∧ IsPeelLeaf σ rk Pin C ζ N S' p' from
    fun p S => h _ p S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p S hn hS hrk hmass
  by_cases hv : ∀ c ∈ C p,
      ∑ x ∈ S ∩ c.1, σ x ≤ (2 : ℝ) ^ (-(1 - ζ) * (c.2.1 : ℝ) * N) * ∑ x ∈ S, σ x
  · exact ⟨p, S, subset_rfl, hrk, hS, hmass, hv⟩
  push Not at hv
  obtain ⟨c, hc, hviol⟩ := hv
  obtain ⟨ht, hrk', hpin, href⟩ := hC p c hc
  have hS' : S ∩ c.1 ⊆ Pin c.2.2 := fun x hx => by
    rw [Finset.mem_inter] at hx
    exact hpin (Finset.mem_inter.2 ⟨hx.2, hS hx.1⟩)
  have hmass' : (2 : ℝ) ^ (-ζ * N - (1 - ζ) * (rk c.2.2 : ℝ) * N) < ∑ x ∈ S ∩ c.1, σ x := by
    have e : -ζ * N - (1 - ζ) * (rk c.2.2 : ℝ) * N =
        -(1 - ζ) * (c.2.1 : ℝ) * N + (-ζ * N - (1 - ζ) * (rk p : ℝ) * N) := by
      rw [hrk']
      push_cast
      ring
    rw [e, Real.rpow_add two_pos]
    exact lt_trans (mul_lt_mul_of_pos_left hmass (by positivity)) hviol
  have hlt := peeling_rank_lt (u := (rk c.2.2 : ℝ)) hN (fun x _ => hcap x)
    ((Finset.sum_le_sum_of_subset_of_nonneg hS' fun x _ _ => hν x).trans href) hmass'
  have hlt' : rk c.2.2 < K₁ := by
    have h1 : (ζ - ε) * (rk c.2.2 : ℝ) < (ζ - ε) * K₁ := lt_of_lt_of_le hlt hK
    exact_mod_cast lt_of_mul_lt_mul_left h1 (sub_nonneg.2 hεζ.le)
  obtain ⟨p', S'', hsub, hrk'', hleaf⟩ :=
    ih (K₁ - rk c.2.2) (by omega) c.2.2 (S ∩ c.1) rfl hS' hlt'.le hmass'
  exact ⟨p', S'', hsub.trans Finset.inter_subset_left, hrk'', hleaf⟩

/-- Lemma lem:peeling (a), the procedure (Section 4): the residual support `R` inside the root pin
state (rank `0`) is split into pairwise disjoint leaves of rank at most `K₁`, and the part outside
the leaves has mass at most `2 ^ (-ζ N)`. -/
theorem peel_partition {σ ν : X → ℝ} {rk : P → ℕ} {Pin : P → Finset X}
    {C : P → Set (Finset X × ℕ × P)} {D ζ ε N : ℝ} {K₁ : ℕ} {p₀ : P} (hN : 0 < N) (hεζ : ε < ζ)
    (hK : D + ζ ≤ (ζ - ε) * K₁) (hν : ∀ x, 0 ≤ ν x) (hcap : ∀ x, σ x ≤ (2 : ℝ) ^ (D * N) * ν x)
    (hC : PeelConstraints ν rk Pin C ε N) (hroot : rk p₀ = 0) :
    ∀ R : Finset X, R ⊆ Pin p₀ → ∃ L : List (Finset X × P),
      (∀ l ∈ L, l.1 ⊆ R ∧ rk l.2 ≤ K₁ ∧ IsPeelLeaf σ rk Pin C ζ N l.1 l.2) ∧
      L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      ∑ x ∈ R.filter (fun x => ∀ l ∈ L, x ∉ l.1), σ x ≤ (2 : ℝ) ^ (-ζ * N) := by
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
  intro hR
  by_cases hsmall : ∑ x ∈ R, σ x ≤ (2 : ℝ) ^ (-ζ * N)
  · exact ⟨[], by simp, List.Pairwise.nil, by simpa using hsmall⟩
  push Not at hsmall
  have hm0 : (2 : ℝ) ^ (-ζ * N - (1 - ζ) * (rk p₀ : ℝ) * N) < ∑ x ∈ R, σ x := by
    rw [hroot]
    simpa using hsmall
  obtain ⟨p, S, hSR, hrk, hleaf⟩ := peel_leaf hN hεζ hK hν hcap hC p₀ R hR (by omega) hm0
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · have h2 := hleaf.2.1
      rw [h, Finset.sum_empty] at h2
      exact absurd h2 (not_lt.2 (by positivity))
    · exact h
  obtain ⟨L, hL, hpw, hres⟩ :=
    ih (R \ S) (Finset.sdiff_ssubset hSR hne) (Finset.sdiff_subset.trans hR)
  refine ⟨(S, p) :: L, ?_, ?_, ?_⟩
  · intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨hSR, hrk, hleaf⟩
    · obtain ⟨h1, h2, h3⟩ := hL l hl
      exact ⟨h1.trans Finset.sdiff_subset, h2, h3⟩
  · exact List.Pairwise.cons (fun l hl => Finset.disjoint_of_subset_right (hL l hl).1
      Finset.disjoint_sdiff) hpw
  · have e : R.filter (fun x => ∀ l ∈ (S, p) :: L, x ∉ l.1) =
        (R \ S).filter (fun x => ∀ l ∈ L, x ∉ l.1) := by
      ext x
      simp [and_assoc]
    rw [e]
    exact hres

/-- Lemma lem:peeling (a) with the leaf density (Section 4): the leaves of `peel_partition` also
have normalized density at most `2 ^ ((D + K₁ + 1) N) ν`. -/
theorem peel_partition_density {σ ν : X → ℝ} {rk : P → ℕ} {Pin : P → Finset X}
    {C : P → Set (Finset X × ℕ × P)} {D ζ ε N : ℝ} {K₁ : ℕ} {p₀ : P} (hN : 0 < N) (hεζ : ε < ζ)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hK : D + ζ ≤ (ζ - ε) * K₁) (hν : ∀ x, 0 ≤ ν x)
    (hcap : ∀ x, σ x ≤ (2 : ℝ) ^ (D * N) * ν x) (hC : PeelConstraints ν rk Pin C ε N)
    (hroot : rk p₀ = 0) (R : Finset X) (hR : R ⊆ Pin p₀) :
    ∃ L : List (Finset X × P),
      (∀ l ∈ L, l.1 ⊆ R ∧ rk l.2 ≤ K₁ ∧ IsPeelLeaf σ rk Pin C ζ N l.1 l.2 ∧
        ∀ x ∈ l.1, σ x / ∑ y ∈ l.1, σ y ≤ (2 : ℝ) ^ ((D + K₁ + 1) * N) * ν x) ∧
      L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      ∑ x ∈ R.filter (fun x => ∀ l ∈ L, x ∉ l.1), σ x ≤ (2 : ℝ) ^ (-ζ * N) := by
  obtain ⟨L, hL, hpw, hres⟩ := peel_partition hN hεζ hK hν hcap hC hroot R hR
  refine ⟨L, fun l hl => ?_, hpw, hres⟩
  obtain ⟨h1, h2, h3⟩ := hL l hl
  exact ⟨h1, h2, h3, leaf_density_le hN.le hζ0 hζ1 (Nat.cast_nonneg _) (by exact_mod_cast h2)
    (fun x _ => hν x) (fun x _ => hcap x) h3.2.1⟩

/-- Fixed instance (regression guard, not evidence): the hypotheses of `peel_partition` and
`peel_partition_density` hold on one point with `σ = ν = 1`, pin states `ℕ` ranked by
themselves, `Pin 0 = univ`, `Pin n = ∅` for `n ≥ 1`, one constraint `(∅, 1, 1)` at the root,
`D = ε = 0`, `ζ = 1 / 2`, `N = K₁ = 1`. -/
theorem peel_hyps_witness :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      (0 : ℝ) + 1 / 2 ≤ (1 / 2 - 0) * ((1 : ℕ) : ℝ) ∧ (∀ _x : Fin 1, (0 : ℝ) ≤ 1) ∧
      (∀ _x : Fin 1, (1 : ℝ) ≤ (2 : ℝ) ^ ((0 : ℝ) * 1) * 1) ∧
      PeelConstraints (fun _ : Fin 1 => (1 : ℝ)) id
        (fun n : ℕ => if n = 0 then (Finset.univ : Finset (Fin 1)) else ∅)
        (fun n : ℕ => if n = 0 then {((∅ : Finset (Fin 1)), 1, 1)} else ∅) 0 1 ∧
      (id 0 : ℕ) = 0 ∧
      (Finset.univ : Finset (Fin 1)) ⊆ (fun n : ℕ => if n = 0 then Finset.univ else ∅) 0 ∧
      ((fun n : ℕ => if n = 0 then {((∅ : Finset (Fin 1)), 1, 1)} else ∅) 0 :
        Set (Finset (Fin 1) × ℕ × ℕ)).Nonempty := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num,
    fun _ => by norm_num, ?_, rfl, by simp, by simp⟩
  unfold PeelConstraints
  intro p c hc
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [if_true, Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨le_rfl, rfl, by simp, ?_⟩
    simp only [id, Nat.one_ne_zero, if_false, Finset.sum_empty]
    positivity
  · simp [hp.ne'] at hc

end PeelProc

end HadwigerAndPlane
