import CayleyPGroupTimesTwo.ExchangeJump

set_option autoImplicit false

/-!
# The square switch of a reversed orbit

A reference 2-factor whose voltage differs
from a prescribed one, without a jump label. Setting of `Exchange.lean` and `ExchangeJump.lean`:
`φ: G →* Q` with `ker φ` central, `s: Q → G` a section.

Data: labels `a`, `b` with `⁅b, a⁆ ∈ ker φ` (their images commute in `Q`), and a point `q₀`.
Put `x₀ = q₀ φ(b)` and `q₁ = q₀ φ(b) φ(a)`.

* `commutatorElement_eq_one_of_mem_zpowers`: `φ b ∈ ⟨φ a⟩` forces `⁅b, a⁆ = 1`; so a nontrivial
  commutator puts `q₀` outside the coset `x₀ ⟨φ a⟩`, which contains `q₁`.
* `sqLabel φ a b q₀` is `revLabel φ a x₀` (the orbit 2-factor of `a` with the coset `x₀ ⟨φ a⟩`
  reversed) changed to `b` at `q₀` and to `b⁻¹` at `q₁`: the forward orbit of `q₀` and the reversed
  orbit of `x₀` merged through the square `q₀, q₀ φ(a), q₁, x₀`.
* **`factorVolt_sqLabel`**: `factorVolt sqLabel = factorVolt revLabel · ⁅b, a⁆`.

Every statement is uniform in the groups, the labels and the point; no
enumeration.
-/

namespace CayleyPGroupTimesTwo

section ExchangeSquare

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative
open scoped commutatorElement

/-- A label whose image is a power of the image of `a` commutes with `a` (`ker φ` central). -/
theorem commutatorElement_eq_one_of_mem_zpowers (φ : G →* Q)
    (hker : φ.ker ≤ Subgroup.center G) {a b : G} (h : φ b ∈ Subgroup.zpowers (φ a)) :
    ⁅b, a⁆ = 1 := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
  have hn : b * (a ^ k)⁻¹ ∈ Subgroup.center G := by
    apply hker
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hk, mul_inv_cancel]
  have key : ∀ n ∈ Subgroup.center G, n * a ^ k * a = a * (n * a ^ k) := by
    intro n hn'
    rw [mul_assoc, ((Commute.refl a).zpow_left k).eq, ← mul_assoc,
      (Subgroup.mem_center_iff.1 hn' a).symm, mul_assoc]
  have hb : b = b * (a ^ k)⁻¹ * a ^ k := by group
  rw [commutatorElement_eq_one_iff_mul_comm, hb]
  exact key _ hn

/-- The images of two labels commute when their commutator lies in `ker φ`. -/
theorem map_mul_comm_of_commutatorElement_mem_ker (φ : G →* Q) {a b : G}
    (hc : ⁅b, a⁆ ∈ φ.ker) : φ b * φ a = φ a * φ b := by
  rw [MonoidHom.mem_ker, map_commutatorElement] at hc
  exact commutatorElement_eq_one_iff_mul_comm.1 hc

/-- `q₁ = q₀ φ(b) φ(a)` lies in the coset `x₀ ⟨φ a⟩`, `x₀ = q₀ φ(b)`. -/
theorem sq_mem_orbitSet [Finite Q] [DecidableEq Q] (φ : G →* Q) (a b : G) (q₀ : Q) :
    q₀ * φ b * φ a ∈ orbitSet φ a (q₀ * φ b) := by
  rw [mem_orbitSet]
  have e : (q₀ * φ b)⁻¹ * (q₀ * φ b * φ a) = φ a := by group
  rw [e]
  exact Subgroup.mem_zpowers _

/-- A nontrivial commutator puts `q₀` outside the coset `x₀ ⟨φ a⟩`. -/
theorem sq_not_mem_orbitSet [Finite Q] [DecidableEq Q] (φ : G →* Q)
    (hker : φ.ker ≤ Subgroup.center G) {a b : G} (hne : ⁅b, a⁆ ≠ 1) (q₀ : Q) :
    q₀ ∉ orbitSet φ a (q₀ * φ b) := by
  rw [mem_orbitSet]
  intro h
  have e : (q₀ * φ b)⁻¹ * q₀ = (φ b)⁻¹ := by group
  rw [e] at h
  exact hne (commutatorElement_eq_one_of_mem_zpowers φ hker (by simpa using inv_mem h))

/-- The square switch: `revLabel φ a x₀` with `b` at `q₀` and `b⁻¹` at `q₁`. -/
noncomputable def sqLabel [DecidableEq Q] (φ : G →* Q) (a b : G) (q₀ : Q) : Q → G :=
  Function.update (Function.update (revLabel φ a (q₀ * φ b)) q₀ b) (q₀ * φ b * φ a) b⁻¹

theorem sqLabel_apply_ne [DecidableEq Q] (φ : G →* Q) (a b : G) (q₀ q : Q) (h₀ : q ≠ q₀)
    (h₁ : q ≠ q₀ * φ b * φ a) : sqLabel φ a b q₀ q = revLabel φ a (q₀ * φ b) q := by
  rw [sqLabel, Function.update_of_ne h₁, Function.update_of_ne h₀]

/-- **The voltage of the square switch.** -/
theorem factorVolt_sqLabel [Fintype Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (a b : G)
    (hc : ⁅b, a⁆ ∈ φ.ker) (hne : ⁅b, a⁆ ≠ 1) (q₀ : Q) :
    ∃ e : Subgroup.center G, (e : G) = ⁅b, a⁆ ∧
      factorVolt φ s hs hker (sqLabel φ a b q₀) =
        factorVolt φ s hs hker (revLabel φ a (q₀ * φ b)) * e := by
  have hcomm := map_mul_comm_of_commutatorElement_mem_ker φ hc
  have hq₁ := sq_mem_orbitSet φ a b q₀
  have hq₀ := sq_not_mem_orbitSet φ hker hne q₀
  have h01 : q₀ ≠ q₀ * φ b * φ a := by
    intro h
    apply hq₀
    have h' := hq₁
    rw [← h] at h'
    exact h'
  set q₁ := q₀ * φ b * φ a with hq₁def
  set A := cVolt φ s hs hker q₀ b
  set B := cVolt φ s hs hker q₀ a
  set C := cVolt φ s hs hker q₁ b⁻¹
  set D := cVolt φ s hs hker q₁ a⁻¹
  refine ⟨A * D⁻¹ * (C * B⁻¹), ?_, ?_⟩
  · have e1 : q₁ * φ a⁻¹ = q₀ * φ b := by rw [hq₁def, map_inv]; group
    have e2 : q₁ * φ b⁻¹ = q₀ * φ a := by
      rw [hq₁def, map_inv, mul_assoc q₀, hcomm]
      group
    simp only [A, B, C, D, Subgroup.coe_mul, Subgroup.coe_inv, cVolt_coe, e1, e2]
    have e3 : s q₀ * b * (s (q₀ * φ b))⁻¹ * (s q₁ * a⁻¹ * (s (q₀ * φ b))⁻¹)⁻¹ *
        (s q₁ * b⁻¹ * (s (q₀ * φ a))⁻¹ * (s q₀ * a * (s (q₀ * φ a))⁻¹)⁻¹) =
        s q₀ * ⁅b, a⁆ * (s q₀)⁻¹ := by
      rw [commutatorElement_def]
      group
    rw [e3]
    exact conj_central (hker hc)
  · rw [factorVolt_update φ s hs hker (revLabel φ a (q₀ * φ b)) (sqLabel φ a b q₀) {q₀, q₁}
      (fun q hq => by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        exact sqLabel_apply_ne φ a b q₀ q hq.1 hq.2),
      Finset.prod_pair h01]
    congr 1
    have v0 : sqLabel φ a b q₀ q₀ = b := by
      rw [sqLabel, Function.update_of_ne h01, Function.update_self]
    have v1 : sqLabel φ a b q₀ q₁ = b⁻¹ := by
      rw [sqLabel, Function.update_self]
    have r0 : revLabel φ a (q₀ * φ b) q₀ = a := by rw [revLabel, if_neg hq₀]
    have r1 : revLabel φ a (q₀ * φ b) q₁ = a⁻¹ := by rw [revLabel, if_pos hq₁]
    rw [v0, v1, r0, r1]
    change A * B⁻¹ * (C * D⁻¹) = A * D⁻¹ * (C * B⁻¹)
    rw [mul_mul_mul_comm A B⁻¹ C D⁻¹, mul_comm B⁻¹ D⁻¹, mul_mul_mul_comm A C D⁻¹ B⁻¹]

end ExchangeSquare

end CayleyPGroupTimesTwo
