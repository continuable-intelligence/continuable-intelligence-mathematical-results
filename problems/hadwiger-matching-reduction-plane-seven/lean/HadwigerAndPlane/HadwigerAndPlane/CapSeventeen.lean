import HadwigerAndPlane.CapCosetPlaneMass
import HadwigerAndPlane.CapCompleteSection

set_option autoImplicit false

/-!
# The sequential paid chain and every cap in a space of `2 ^ 17` elements

For a cap `S` in a finite
ZMod 2-module `V`, `T_e = S ∩ (S + e)`; a direction `e` is outer when `e ≠ 0` and `e ∉ S`.

* `exists_three_starts_first_paid`: three clique starts along `d₁, d₂, d₃`; the pair `(d₁, d₂)`
  pays its planes at the second insertion, the third start is plane-free with both.
* `sub_le_four_mul_of_seq_starts`: the product form
  `|V|³ - ∏ᵢ (|V| - 4 rᵢ) - 4 π r₁ r₂ (|V| - 4 r₃) ≤ 4 |V|² cm`.
* `loss_le_of_budget`, `le_of_seq_paid_chain_arith`: the loss through one budget of the shift
  minimiser.
* `le_cm_of_cap_of_seq_paid_chain`: the chain `d, d + f, d + w` (`f` the outer direction of least
  `|T_f|`, `w ∈ T_f`) inserted in this order, in every dimension.
* `two_pow_le_eight_mul_cm_of_seventeen`, `two_pow_fourteen_le_cm_of_seventeen`: every cap in a
  space of `2 ^ 17` elements has `2 ^ 14 ≤ cm (capGraph S)`.
* `two_pow_le_eight_mul_cm_of_le_seventeen`, `not_eight_mul_cm_add_four_lt_of_le_seventeen`,
  `card_le_eight_mul_cm_of_cap_quotient_of_le_seventeen`.
* `exists_section_complete_witness_of_eighteen`, `capBound_of_section_complete_of_eighteen`: the
  complete aperiodic witness lives in a dimension `m ≥ 18`.

No enumeration: every bound is a double count, a minimiser over a set of translates of
directions, a split by one functional, or one inequality on each interval of a fixed cover,
checked by `omega` after a chord or by `norm_num` on closed numbers.
-/

namespace HadwigerAndPlane

open Finset

section Starts

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Three clique starts along `d₁, d₂, d₃` (inserted in this order) with `(d₁, d₃)` and
`(d₂, d₃)` plane-free: a family of `m` pairs after the second insertion with
`|V| (|R₁| + |R₂|) ≤ |V| m + |R₁| |R₂| (4 + |capPlanes S d₁ d₂|)` and
`|V| (m + |R₃|) ≤ |V| cm + 4 |R₃| m`. -/
theorem exists_three_starts_first_paid [Fintype V] [DecidableEq V] {S R1 R2 R3 : Finset V}
    {d1 d2 d3 : V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hd1 : d1 ≠ 0 ∧ d1 ∉ S) (hd2 : d2 ≠ 0 ∧ d2 ∉ S) (hd3 : d3 ≠ 0 ∧ d3 ∉ S)
    (hR1S : R1 ⊆ S) (hR1d : ∀ x ∈ R1, x + d1 ∉ R1) (hR2S : R2 ⊆ S)
    (hR2d : ∀ x ∈ R2, x + d2 ∉ R2) (hR3S : R3 ⊆ S) (hR3d : ∀ x ∈ R3, x + d3 ∉ R3)
    (h13 : capPlanes S d1 d3 = ∅) (h23 : capPlanes S d2 d3 = ∅) :
    ∃ m : ℕ, Fintype.card V * (R1.card + R2.card) ≤
        Fintype.card V * m + R1.card * R2.card * (4 + (capPlanes S d1 d2).card) ∧
      Fintype.card V * (m + R3.card) ≤
        Fintype.card V * connectedMatchingNumber (capGraph S) + 4 * R3.card * m := by
  have hDo : ∀ e ∈ ({d1, d2, d3} : Finset V), e ≠ 0 ∧ e ∉ S := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hd1
    · exact hd2
    · exact hd3
  have h1D : d1 ∈ ({d1, d2, d3} : Finset V) := by simp
  have h2D : d2 ∈ ({d1, d2, d3} : Finset V) := by simp
  have h3D : d3 ∈ ({d1, d2, d3} : Finset V) := by simp
  have hP0 : IsPairFamily S {d1, d2, d3} (R1.image fun x => (x, d1)) :=
    isPairFamily_clique hcap hR1S hR1d h1D
  have hP0c : (R1.image fun x => (x, d1)).card = R1.card :=
    card_image_of_injective _ fun x y h => (Prod.mk.inj h).1
  have hP0d : ∀ p ∈ R1.image (fun x => (x, d1)), p.2 = d1 := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    rfl
  obtain ⟨P1, hP1, -, hP1n, -, hm1⟩ := exists_insert_start_growth hcap hP0 h2D hR2S hR2d
  have hs1 : ∑ p ∈ R1.image (fun x => (x, d1)), (4 + (capPlanes S p.2 d2).card) =
      ∑ _p ∈ R1.image (fun x => (x, d1)), (4 + (capPlanes S d1 d2).card) :=
    sum_congr rfl fun p hp => by rw [hP0d p hp]
  rw [hs1, sum_const, smul_eq_mul, hP0c] at hm1
  have hP1d : ∀ p ∈ P1, p.2 = d1 ∨ p.2 = d2 := fun p hp => by
    by_cases h : p ∈ R1.image fun x => (x, d1)
    · exact Or.inl (hP0d p h)
    · exact Or.inr (hP1n p hp h)
  have hf2 : ∀ p ∈ P1, capPlanes S p.2 d3 = ∅ := fun p hp => by
    rcases hP1d p hp with h | h
    · rw [h]; exact h13
    · rw [h]; exact h23
  obtain ⟨P2, hP2, -, -, -, hm2⟩ := exists_insert_start_growth hcap hP1 h3D hR3S hR3d
  rw [sum_four_add_card_capPlanes_eq _ _ hf2] at hm2
  have hcm := Nat.mul_le_mul_left (Fintype.card V) (le_cm_of_pairFamily hDo hP2)
  refine ⟨P1.card, ?_, ?_⟩
  · have e : R2.card * (R1.card * (4 + (capPlanes S d1 d2).card)) =
        R1.card * R2.card * (4 + (capPlanes S d1 d2).card) := by ring
    rw [e] at hm1
    exact hm1
  · have e : R3.card * (4 * P1.card) = 4 * R3.card * P1.card := by ring
    rw [e] at hm2
    exact hm2.trans (Nat.add_le_add_right hcm _)

end Starts

/-- Product form of three sequential insertions whose first pair pays `π` per pair:
`|V|³ - ∏ᵢ (|V| - 4 rᵢ) - 4 π r₁ r₂ (|V| - 4 r₃) ≤ 4 |V|² c`. -/
theorem sub_le_four_mul_of_seq_starts {N r1 r2 r3 π m c : ℕ} (h4 : 4 * r3 ≤ N)
    (hA : N * (r1 + r2) ≤ N * m + r1 * r2 * (4 + π))
    (hC : N * (m + r3) ≤ N * c + 4 * r3 * m) :
    (N : ℤ) * N * N - (N - 4 * r1) * (N - 4 * r2) * (N - 4 * r3) -
      4 * (π * (r1 * r2) * (N - 4 * r3)) ≤ 4 * (N * N * c) := by
  have zA : (N : ℤ) * (r1 + r2) ≤ N * m + r1 * r2 * (4 + π) := by exact_mod_cast hA
  have zC : (N : ℤ) * (m + r3) ≤ N * c + 4 * r3 * m := by exact_mod_cast hC
  have hK3 : (0 : ℤ) ≤ N - 4 * r3 := by omega
  have h1 : (N : ℤ) * (m * (N - 4 * r3) + N * r3) ≤ N * (N * c) :=
    mul_le_mul_of_nonneg_left (by linarith only [zC]) (by positivity)
  have h2 : ((N : ℤ) * (r1 + r2) - r1 * r2 * (4 + π)) * (N - 4 * r3) ≤
      (N * m) * (N - 4 * r3) :=
    mul_le_mul_of_nonneg_right (by linarith only [zA]) hK3
  linarith only [h1, h2]

/-- The loss of three starts through one budget `2a L + b π ≤ B` with `L = l₁ + l₂ + l₃ ≤ Λ`. -/
theorem loss_le_of_budget {k σ a b B Λ γ l1 l2 l3 π : ℕ}
    (hbud : 2 * a * (l1 + l2 + l3) + b * π ≤ B) (hL : l1 + l2 + l3 ≤ Λ)
    (hγ1 : 36 * (k * k) + 48 * k * Λ + 64 * (Λ * Λ) ≤ 18 * a * γ)
    (hγ2 : 4 * k * (σ * σ) ≤ b * γ) :
    9 * ((a : ℤ) * b) * ((k + 4 * l1) * (k + 4 * l2) * (k + 4 * l3) +
      4 * (π * (σ * σ) * (k + 4 * l3))) ≤
      9 * (a * b) * (k * k * k + γ * B) + 18 * (σ * σ) * (B * B) := by
  have zbud : (2 * a * (l1 + l2 + l3) + b * π : ℤ) ≤ B := by exact_mod_cast hbud
  have zγ1 : (36 * (k * k) + 48 * k * Λ + 64 * (Λ * Λ) : ℤ) ≤ 18 * a * γ := by
    exact_mod_cast hγ1
  have zγ2 : (4 * k * (σ * σ) : ℤ) ≤ b * γ := by exact_mod_cast hγ2
  have zL : (l1 + l2 + l3 : ℤ) ≤ Λ := by exact_mod_cast hL
  have hL0 : (0 : ℤ) ≤ l1 + l2 + l3 := by positivity
  have F1 : 3 * ((l1 : ℤ) * l2 + l1 * l3 + l2 * l3) ≤ (l1 + l2 + l3) * (l1 + l2 + l3) := by
    nlinarith only [sq_nonneg ((l1 : ℤ) - l2), sq_nonneg ((l1 : ℤ) - l3),
      sq_nonneg ((l2 : ℤ) - l3)]
  have F2 : 3 * ((l1 : ℤ) * l2 * l3) ≤ (l1 + l2 + l3) * (l1 * l2 + l1 * l3 + l2 * l3) := by
    have p : (0 : ℤ) ≤ l1 * l1 * l2 + l1 * l1 * l3 + l2 * l2 * l1 + l2 * l2 * l3 +
        l3 * l3 * l1 + l3 * l3 * l2 := by positivity
    linarith only [p]
  have s1a : 48 * (k : ℤ) * (3 * ((l1 : ℤ) * l2 + l1 * l3 + l2 * l3)) ≤
      48 * k * ((l1 + l2 + l3) * (l1 + l2 + l3)) :=
    mul_le_mul_of_nonneg_left F1 (by positivity)
  have s1b : 64 * (l1 + l2 + l3 : ℤ) * (3 * ((l1 : ℤ) * l2 + l1 * l3 + l2 * l3)) ≤
      64 * (l1 + l2 + l3) * ((l1 + l2 + l3) * (l1 + l2 + l3)) :=
    mul_le_mul_of_nonneg_left F1 (by positivity)
  have s1c : 48 * (k : ℤ) * ((l1 + l2 + l3) * (l1 + l2 + l3)) ≤
      48 * k * (Λ * (l1 + l2 + l3)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right zL hL0) (by positivity)
  have s1d : 64 * (l1 + l2 + l3 : ℤ) * ((l1 + l2 + l3) * (l1 + l2 + l3)) ≤
      64 * (l1 + l2 + l3) * (Λ * Λ) :=
    mul_le_mul_of_nonneg_left (mul_self_le_mul_self hL0 zL) (by positivity)
  have s1e : (l1 + l2 + l3 : ℤ) * (36 * (k * k) + 48 * k * Λ + 64 * (Λ * Λ)) ≤
      (l1 + l2 + l3) * (18 * a * γ) :=
    mul_le_mul_of_nonneg_left zγ1 hL0
  have S1 : 9 * (((k : ℤ) + 4 * l1) * (k + 4 * l2) * (k + 4 * l3)) ≤
      9 * (k * k * k) + 18 * a * γ * (l1 + l2 + l3) := by
    linarith only [s1a, s1b, s1c, s1d, s1e, F2]
  have s2a : (π : ℤ) * (4 * k * (σ * σ)) ≤ π * (b * γ) :=
    mul_le_mul_of_nonneg_left zγ2 (by positivity)
  have s2b : 16 * ((π : ℤ) * (σ * σ)) * l3 ≤ 16 * (π * (σ * σ)) * (l1 + l2 + l3) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have s3a : (γ : ℤ) * (2 * a * (l1 + l2 + l3) + b * π) ≤ γ * B :=
    mul_le_mul_of_nonneg_left zbud (by positivity)
  have hX9 : 9 * (((k : ℤ) + 4 * l1) * (k + 4 * l2) * (k + 4 * l3) +
      4 * (π * (σ * σ) * (k + 4 * l3))) ≤
      9 * (k * k * k) + 9 * γ * B + 144 * (σ * σ) * (π * (l1 + l2 + l3)) := by
    linarith only [S1, s2a, s2b, s3a]
  have s4a : ((2 : ℤ) * a * (l1 + l2 + l3) + b * π) * (2 * a * (l1 + l2 + l3) + b * π) ≤
      B * B := mul_self_le_mul_self (by positivity) zbud
  have s4b : 8 * (a : ℤ) * b * (π * (l1 + l2 + l3)) ≤
      ((2 : ℤ) * a * (l1 + l2 + l3) + b * π) * (2 * a * (l1 + l2 + l3) + b * π) := by
    nlinarith only [sq_nonneg ((2 : ℤ) * a * (l1 + l2 + l3) - b * π)]
  have s5a := mul_le_mul_of_nonneg_left hX9 (show (0 : ℤ) ≤ a * b by positivity)
  have s5b : 18 * ((σ : ℤ) * σ) * (8 * a * b * (π * (l1 + l2 + l3))) ≤
      18 * (σ * σ) * (B * B) :=
    mul_le_mul_of_nonneg_left (s4b.trans s4a) (by positivity)
  linarith only [s5a, s5b]

/-- The arithmetic of the sequential paid chain: the two insertion records, the budget of the
shift minimiser and one numerical condition give `t ≤ c`. -/
theorem le_of_seq_paid_chain_arith {N s σ k t a b B Λ γ r1 r2 r3 l1 l2 l3 π m c : ℕ}
    (e1 : r1 + l1 = s) (e2 : r2 + l2 = s) (e3 : r3 + l3 = s) (hs : s ≤ σ)
    (hk : N ≤ 4 * s + k) (h4 : 4 * σ ≤ N) (hN : 0 < N)
    (hA : N * (r1 + r2) ≤ N * m + r1 * r2 * (4 + π))
    (hC : N * (m + r3) ≤ N * c + 4 * r3 * m)
    (hbud : 2 * a * (l1 + l2 + l3) + b * π ≤ B) (hΛ : B < 2 * a * (Λ + 1))
    (hγ1 : 36 * (k * k) + 48 * k * Λ + 64 * (Λ * Λ) ≤ 18 * a * γ)
    (hγ2 : 4 * k * (σ * σ) ≤ b * γ)
    (hmain : a * b * (4 * (N * N) * t + k * k * k + γ * B) + 2 * (σ * σ) * (B * B) ≤
      a * b * (N * N * N))
    (ha : 0 < a) (hb : 0 < b) : t ≤ c := by
  have hL : l1 + l2 + l3 ≤ Λ := by
    by_contra h
    have h1 : 2 * a * (Λ + 1) ≤ 2 * a * (l1 + l2 + l3) := Nat.mul_le_mul_left _ (by omega)
    exact absurd (hΛ.trans_le (h1.trans ((Nat.le_add_right _ _).trans hbud))) (lt_irrefl _)
  have hseq := sub_le_four_mul_of_seq_starts (π := π) (by omega) hA hC
  have hloss := loss_le_of_budget (k := k) (σ := σ) (π := π) hbud hL hγ1 hγ2
  have zmain : (a * b * (4 * (N * N) * t + k * k * k + γ * B) + 2 * (σ * σ) * (B * B) : ℤ) ≤
      a * b * (N * N * N) := by exact_mod_cast hmain
  have hK1 : (0 : ℤ) ≤ N - 4 * r1 := by omega
  have hK2 : (0 : ℤ) ≤ N - 4 * r2 := by omega
  have hK3 : (0 : ℤ) ≤ N - 4 * r3 := by omega
  have hK1' : (N : ℤ) - 4 * r1 ≤ k + 4 * l1 := by omega
  have hK2' : (N : ℤ) - 4 * r2 ≤ k + 4 * l2 := by omega
  have hK3' : (N : ℤ) - 4 * r3 ≤ k + 4 * l3 := by omega
  have hprod : ((N : ℤ) - 4 * r1) * (N - 4 * r2) * (N - 4 * r3) ≤
      (k + 4 * l1) * (k + 4 * l2) * (k + 4 * l3) :=
    mul_le_mul (mul_le_mul hK1' hK2' hK2 (by positivity)) hK3' hK3 (by positivity)
  have hrr : (r1 : ℤ) * r2 ≤ σ * σ :=
    mul_le_mul (by omega) (by omega) (by positivity) (by positivity)
  have hpaid : (π : ℤ) * (r1 * r2) * (N - 4 * r3) ≤ π * (σ * σ) * (k + 4 * l3) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hrr (by positivity)) hK3' hK3 (by positivity)
  have hc4 : (N : ℤ) * N * N - ((k + 4 * l1) * (k + 4 * l2) * (k + 4 * l3) +
      4 * (π * (σ * σ) * (k + 4 * l3))) ≤ 4 * (N * N * c) := by
    linarith only [hseq, hprod, hpaid]
  have s6 := mul_le_mul_of_nonneg_left hc4 (show (0 : ℤ) ≤ 9 * (a * b) by positivity)
  have key : (36 * a * b * (N * N) : ℤ) * t ≤ (36 * a * b * (N * N)) * c := by
    linarith only [s6, hloss, zmain]
  have hpos : (0 : ℤ) < 36 * a * b * (N * N) := by positivity
  exact_mod_cast le_of_mul_le_mul_left key hpos


section Law

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The sequential paid chain in every dimension: `f` the outer direction of least `|T_f|`,
`w ∈ T_f`, and the chain `d, d + f, d + w` from the shift minimiser with weight `a` on the
three sets `T` and cost `b |capPlanes S f d|`, inserted in this order; with `|S| ≤ σ`,
`|V| ≤ 4 |S| + k` and closed numerical conditions on `τ, B, Λ, γ`, one condition gives
`t ≤ cm (capGraph S)`. -/
theorem le_cm_of_cap_of_seq_paid_chain [Fintype V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {t τ a b B Λ γ k σ : ℕ}
    (hs : S.card ≤ σ) (hk : Fintype.card V ≤ 4 * S.card + k)
    (h4 : 4 * σ ≤ Fintype.card V) (h4t : 4 * t ≤ Fintype.card V)
    (hτ : σ * σ - σ < (τ + 1) * (Fintype.card V - 1 - σ))
    (hpos : 3 * (σ + 1) < Fintype.card V) (ha : 0 < a) (hb : 0 < b)
    (hB : 3 * a * (σ * σ) + b * (τ * τ) < (B + 1) * (Fintype.card V - 3 * (σ + 1)))
    (hΛ : B < 2 * a * (Λ + 1))
    (hγ1 : 36 * (k * k) + 48 * k * Λ + 64 * (Λ * Λ) ≤ 18 * a * γ)
    (hγ2 : 4 * k * (σ * σ) ≤ b * γ)
    (hmain : a * b * (4 * (Fintype.card V * Fintype.card V) * t + k * k * k + γ * B) +
      2 * (σ * σ) * (B * B) ≤
        a * b * (Fintype.card V * Fintype.card V * Fintype.card V)) :
    t ≤ connectedMatchingNumber (capGraph S) := by
  classical
  have hN : 0 < Fintype.card V := by omega
  have hss : S.card * S.card ≤ σ * σ := Nat.mul_le_mul hs hs
  have hs2 : S.card * S.card + σ ≤ σ * σ + S.card := by
    rcases Nat.eq_or_lt_of_le hs with h | h
    · rw [h]
    · have h1 := Nat.mul_le_mul_right σ (Nat.succ_le_of_lt h)
      have h2 := Nat.mul_le_mul_left S.card (Nat.succ_le_of_lt h)
      nlinarith
  have hτs : S.card * S.card - S.card < (τ + 1) * (Fintype.card V - 1 - S.card) := by
    have h1 : (τ + 1) * (Fintype.card V - 1 - σ) ≤ (τ + 1) * (Fintype.card V - 1 - S.card) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : S.card * S.card - S.card ≤ σ * σ - σ := by
      generalize S.card * S.card = q at hs2 ⊢
      generalize σ * σ = Q at hs2 ⊢
      omega
    exact h2.trans_lt (hτ.trans_le h1)
  obtain ⟨f, hf0, hfS, -, hfmass⟩ := exists_outer_of_mass (S := S) ∅
    (by rw [card_empty]; omega)
  rw [card_empty, Nat.sub_zero] at hfmass
  by_cases hT : (S.filter fun x => x + f ∈ S) = ∅
  · have := card_le_two_mul_cm_of_filter_eq_empty hf0 hfS hT
    omega
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hT
  obtain ⟨hwS, hwfS⟩ := mem_filter.1 hw
  have hTτ : (S.filter fun x => x + f ∈ S).card ≤ τ := by
    by_contra hlt
    have h1 : (τ + 1) * (Fintype.card V - 1 - S.card) ≤
        (S.filter fun x => x + f ∈ S).card * (Fintype.card V - 1 - S.card) :=
      Nat.mul_le_mul_right _ (by omega)
    exact absurd (lt_of_lt_of_le hτs (h1.trans hfmass)) (lt_irrefl _)
  obtain ⟨d, -, hout, hdmass⟩ := exists_shift_direction S ∅ (![0, f, w] : Fin 3 → V) a
    (fun e => b * (capPlanes S f e).card) (by rw [card_empty]; omega)
  have e0 : (![0, f, w] : Fin 3 → V) 0 = 0 := rfl
  have e1 : (![0, f, w] : Fin 3 → V) 1 = f := rfl
  have e2 : (![0, f, w] : Fin 3 → V) 2 = w := rfl
  have hd := hout 0
  have hdf := hout 1
  have hdw := hout 2
  rw [e0, add_zero] at hd
  rw [e1] at hdf
  rw [e2] at hdw
  simp only [Fin.sum_univ_three, e0, e1, e2, add_zero, card_empty, Nat.sub_zero] at hdmass
  rw [← mul_sum, sum_card_capPlanes] at hdmass
  have h13 : capPlanes S d (d + w) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [← add_assoc, add_self_zmod_two, zero_add]
    exact hwS)
  have h23 : capPlanes S (d + f) (d + w) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [add_add_add_comm, add_self_zmod_two, zero_add, add_comm f w]
    exact hwfS)
  have hπ : capPlanes S d (d + f) = capPlanes S f d := by
    rw [capPlanes_add_right_self, capPlanes_comm]
  obtain ⟨L1, R1, hR1S, hR1d, hRL1, hTL1, -⟩ := exists_half (S := S) hd.1
  obtain ⟨L2, R2, hR2S, hR2d, hRL2, hTL2, -⟩ := exists_half (S := S) hdf.1
  obtain ⟨L3, R3, hR3S, hR3d, hRL3, hTL3, -⟩ := exists_half (S := S) hdw.1
  obtain ⟨m, hA, hC⟩ := exists_three_starts_first_paid hcap hd hdf hdw hR1S hR1d hR2S hR2d
    hR3S hR3d h13 h23
  rw [hπ] at hA
  rw [hTL1, hTL2, hTL3] at hdmass
  have hTT := Nat.mul_le_mul hTτ hTτ
  have hD : Fintype.card V - 3 * (σ + 1) ≤ Fintype.card V - 3 * (S.card + 1) := by omega
  have hbud : 2 * a * (L1.card + L2.card + L3.card) + b * (capPlanes S f d).card ≤ B := by
    by_contra hlt
    have hlt' : B + 1 ≤ 2 * a * (L1.card + L2.card + L3.card) + b * (capPlanes S f d).card :=
      Nat.lt_of_not_le hlt
    have h1 := Nat.mul_le_mul hlt' hD
    have h2 : 3 * a * (S.card * S.card) + b * ((S.filter fun x => x + f ∈ S).card *
        (S.filter fun x => x + f ∈ S).card) ≤ 3 * a * (σ * σ) + b * (τ * τ) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hss) (Nat.mul_le_mul_left _ hTT)
    generalize Fintype.card V - 3 * (σ + 1) = Dσ at h1 hB
    generalize Fintype.card V - 3 * (S.card + 1) = Ds at h1 hdmass
    linarith only [h1, hdmass, hB, h2]
  exact le_of_seq_paid_chain_arith hRL1 hRL2 hRL3 hs hk h4 hN hA hC hbud hΛ hγ1 hγ2 hmain ha hb

/-- Every cap in a space of `2 ^ 17` elements has `2 ^ 17 ≤ 8 cm` (the greedy energy law up to
`4096`; one clique start with `β = 466`, `|L| ≤ 134` on `4097 ≤ |S| ≤ 5796`; the coset law on
four intervals of `5797 ≤ |S| ≤ 7145`; the coset mass law on `7146 ≤ |S| ≤ 8107`; the sequential
paid chain on five intervals of `8108 ≤ |S| ≤ 10239`; the band law from `10240`). -/
theorem two_pow_le_eight_mul_cm_of_seventeen [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 17) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ 17 ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hV' : Fintype.card V = 131072 := by rw [hV]; norm_num
  by_cases h1 : S.card ≤ 4096
  · refine two_pow_le_eight_mul_cm_of_sq_le hV (by norm_num) (by omega) ?_
    have := Nat.mul_le_mul h1 h1
    norm_num
    omega
  by_cases h2 : S.card ≤ 5796
  · have hchord : S.card * S.card + 23746212 ≤ 9893 * S.card := by nlinarith
    have hc : Nat.choose 134 2 = 8911 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_bounds (t := 16384) (β := 466) (l := 134)
      (b := (S.card * S.card - S.card) / 467) hcap (by omega) (by omega) ?_ ?_ ?_ ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      generalize S.card * S.card = q at hchord ⊢
      omega
  by_cases h3 : S.card ≤ 6122
  · have hchord : S.card * S.card + 35489234 ≤ 11919 * S.card := by nlinarith
    have hc : Nat.choose 149 2 = 11026 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_coset (t := 16384) (l := 149) (κ := 52173) hcap (by omega) ?_ ?_
      (by omega) ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      omega
    · rw [hV', hc, show (131072 - 52173 : ℕ) = 78899 by norm_num]
      have hden : 62472 ≤ 131072 - 4 * (S.card + 1) - 4 * (1 + 11026) := by omega
      have hdiv := Nat.div_le_div_left (a := 4 * (S.card * S.card)) hden (by norm_num)
      generalize 4 * (S.card * S.card) / (131072 - 4 * (S.card + 1) - 4 * (1 + 11026)) = Q
        at hdiv ⊢
      generalize S.card * S.card = q at hchord hdiv ⊢
      omega
  by_cases h4 : S.card ≤ 6817
  · have hchord : S.card * S.card + 41740491 ≤ 12940 * S.card := by nlinarith
    have hc : Nat.choose 186 2 = 17205 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_coset (t := 16384) (l := 186) (κ := 55107) hcap (by omega) ?_ ?_
      (by omega) ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      omega
    · rw [hV', hc, show (131072 - 55107 : ℕ) = 75965 by norm_num]
      have hden : 34976 ≤ 131072 - 4 * (S.card + 1) - 4 * (1 + 17205) := by omega
      have hdiv := Nat.div_le_div_left (a := 4 * (S.card * S.card)) hden (by norm_num)
      generalize 4 * (S.card * S.card) / (131072 - 4 * (S.card + 1) - 4 * (1 + 17205)) = Q
        at hdiv ⊢
      generalize S.card * S.card = q at hchord hdiv ⊢
      omega
  by_cases h5 : S.card ≤ 7095
  · have hchord : S.card * S.card + 48373710 ≤ 13913 * S.card := by nlinarith
    have hc : Nat.choose 202 2 = 20301 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_coset (t := 16384) (l := 202) (κ := 61362) hcap (by omega) ?_ ?_
      (by omega) ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      omega
    · rw [hV', hc, show (131072 - 61362 : ℕ) = 69710 by norm_num]
      have hden : 21480 ≤ 131072 - 4 * (S.card + 1) - 4 * (1 + 20301) := by omega
      have hdiv := Nat.div_le_div_left (a := 4 * (S.card * S.card)) hden (by norm_num)
      generalize 4 * (S.card * S.card) / (131072 - 4 * (S.card + 1) - 4 * (1 + 20301)) = Q
        at hdiv ⊢
      generalize S.card * S.card = q at hchord hdiv ⊢
      omega
  by_cases h6 : S.card ≤ 7145
  · have hchord : S.card * S.card + 50700920 ≤ 14241 * S.card := by nlinarith
    have hc : Nat.choose 205 2 = 20910 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_coset (t := 16384) (l := 205) (κ := 63864) hcap (by omega) ?_ ?_
      (by omega) ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      omega
    · rw [hV', hc, show (131072 - 63864 : ℕ) = 67208 by norm_num]
      have hden : 18844 ≤ 131072 - 4 * (S.card + 1) - 4 * (1 + 20910) := by omega
      have hdiv := Nat.div_le_div_left (a := 4 * (S.card * S.card)) hden (by norm_num)
      generalize 4 * (S.card * S.card) / (131072 - 4 * (S.card + 1) - 4 * (1 + 20910)) = Q
        at hdiv ⊢
      generalize S.card * S.card = q at hchord hdiv ⊢
      omega
  by_cases h7 : S.card ≤ 8107
  · exact two_pow_le_eight_mul_cm_of_seventeen_of_band hV hcap (by omega) h7
  by_cases h8 : S.card ≤ 8771
  · have hcm := le_cm_of_cap_of_seq_paid_chain (t := 16384) (τ := 628) (a := 1) (b := 1477)
      (B := 7763) (Λ := 3881) (γ := 20550896954) (k := 98640) (σ := 8771) hcap h8 (by omega)
      (by omega) (by omega) (by rw [hV']; norm_num) (by omega) (by norm_num) (by norm_num)
      (by rw [hV']; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hV']; norm_num)
    norm_num
    omega
  by_cases h9 : S.card ≤ 9422
  · have hcm := le_cm_of_cap_of_seq_paid_chain (t := 16384) (τ := 729) (a := 1) (b := 1703)
      (B := 11394) (Λ := 5697) (γ := 20013838353) (k := 95984) (σ := 9422) hcap h9 (by omega)
      (by omega) (by omega) (by rw [hV']; norm_num) (by omega) (by norm_num) (by norm_num)
      (by rw [hV']; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hV']; norm_num)
    norm_num
    omega
  by_cases h10 : S.card ≤ 9877
  · have hcm := le_cm_of_cap_of_seq_paid_chain (t := 16384) (τ := 804) (a := 1) (b := 1869)
      (B := 14795) (Λ := 7397) (γ := 19496410800) (k := 93380) (σ := 9877) hcap h10 (by omega)
      (by omega) (by omega) (by rw [hV']; norm_num) (by omega) (by norm_num) (by norm_num)
      (by rw [hV']; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hV']; norm_num)
    norm_num
    omega
  by_cases h11 : S.card ≤ 10133
  · have hcm := le_cm_of_cap_of_seq_paid_chain (t := 16384) (τ := 848) (a := 1) (b := 1966)
      (B := 17103) (Λ := 8551) (γ := 19127506012) (k := 91560) (σ := 10133) hcap h11 (by omega)
      (by omega) (by omega) (by rw [hV']; norm_num) (by omega) (by norm_num) (by norm_num)
      (by rw [hV']; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hV']; norm_num)
    norm_num
    omega
  by_cases h12 : S.card ≤ 10239
  · have hcm := le_cm_of_cap_of_seq_paid_chain (t := 16384) (τ := 867) (a := 1) (b := 2009)
      (B := 18182) (Λ := 9091) (γ := 18898026057) (k := 90536) (σ := 10239) hcap h12 (by omega)
      (by omega) (by omega) (by rw [hV']; norm_num) (by omega) (by norm_num) (by norm_num)
      (by rw [hV']; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hV']; norm_num)
    norm_num
    omega
  exact two_pow_le_eight_mul_cm_of_five_mul_le hV (by norm_num) hcap (by norm_num; omega)

/-- Every cap in a space of `2 ^ 17` elements has `2 ^ 14 ≤ cm (capGraph S)`. -/
theorem two_pow_fourteen_le_cm_of_seventeen [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 17) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ 14 ≤ connectedMatchingNumber (capGraph S) := by
  have h := two_pow_le_eight_mul_cm_of_seventeen hV hcap
  norm_num at h ⊢
  omega

/-- Every cap in a space of `2 ^ n` elements, `3 ≤ n ≤ 17`, has `2 ^ n ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_le_seventeen [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn3 : 3 ≤ n) (hn : n ≤ 17)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  rcases (show n ≤ 16 ∨ n = 17 by omega) with h | rfl
  · exact two_pow_le_eight_mul_cm_of_le_sixteen hV hn3 h hcap
  · exact two_pow_le_eight_mul_cm_of_seventeen hV hcap

/-- No cap in a space of `2 ^ n` elements with `n ≤ 17` satisfies `8 cm + 4 < 2 ^ n`. -/
theorem not_eight_mul_cm_add_four_lt_of_le_seventeen [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : n ≤ 17) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    ¬ 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n := by
  intro hlt
  by_cases hn3 : 3 ≤ n
  · have := two_pow_le_eight_mul_cm_of_le_seventeen hV hn3 hn hcap
    omega
  · have : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

omit [Module (ZMod 2) V] in
/-- A cap whose image under a surjection onto a space of `2 ^ m` elements, `3 ≤ m ≤ 17`,
lies in a cap has `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_cap_quotient_of_le_seventeen {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype V] [Fintype W] (π : V →+ W) (hπ : Function.Surjective π)
    {S : Finset V} {S1 : Finset W} (hcap1 : ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1)
    (hS : ∀ s ∈ S, π s ∈ S1) {m : ℕ} (hW : Fintype.card W = 2 ^ m) (hm3 : 3 ≤ m)
    (hm : m ≤ 17) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h0 : (0 : W) ∉ S1 := fun h => hcap1 0 h 0 h (by rw [add_zero]; exact h)
  refine card_le_eight_mul_cm_of_lift π hπ h0 hS ?_
  rw [hW]
  exact two_pow_le_eight_mul_cm_of_le_seventeen hW hm3 hm hcap1

end Law

/-- A cap with `8 cm + 4 < 2 ^ n` in a space of `2 ^ n` elements gives a complete cap `S1` in a
space of `2 ^ m` elements, `18 ≤ m ≤ n`, with every nonzero `f` in `3 S1`, `64 |S1| < 5 * 2 ^ m`,
`8 cm (capGraph S1) + 4 < 2 ^ m`, density `2 ^ m |S| ≤ 2 ^ n |S1|`, and `S1 ∩ H` complete in `H` for
every subgroup `H` with `2 ^ m ≤ 4 |H|`. -/
theorem exists_section_complete_witness_of_eighteen (n : ℕ) (X : Type) [AddCommGroup X]
    [Module (ZMod 2) X] [Fintype X] (hX : Fintype.card X = 2 ^ n) (S : Finset X)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n) :
    ∃ m, 18 ≤ m ∧ m ≤ n ∧ ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ZMod 2) W)
      (_ : Fintype W), Fintype.card W = 2 ^ m ∧ ∃ S1 : Finset W,
      (∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1) ∧
      (∀ x : W, x ≠ 0 → x ∈ S1 ∨ ∃ a ∈ S1, ∃ b ∈ S1, a + b = x) ∧
      (∀ f : W, f ≠ 0 → ∃ a ∈ S1, ∃ b ∈ S1, ∃ c ∈ S1, a + b + c = f) ∧
      64 * S1.card < 5 * 2 ^ m ∧ 8 * connectedMatchingNumber (capGraph S1) + 4 < 2 ^ m ∧
      2 ^ m * S.card ≤ 2 ^ n * S1.card ∧
      ∀ H : Finset W, (0 : W) ∈ H → (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) → 2 ^ m ≤ 4 * H.card →
        ∀ d ∈ H, d ≠ 0 → d ∉ S1 → ∃ s ∈ S1, s ∈ H ∧ s + d ∈ S1 := by
  obtain ⟨m, -, hmn, W, i1, i2, i3, hW, S1, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_section_complete_witness n X hX S hcap hlt
  refine ⟨m, ?_, hmn, W, i1, i2, i3, hW, S1, h1, h2, h3, h4, h5, h6, h7⟩
  by_contra h
  exact not_eight_mul_cm_add_four_lt_of_le_seventeen hW (by omega) h1 h5

/-- The bound `2 ^ n ≤ 8 cm` for every cap and every `n ≥ 3` follows from the bound for complete
caps with every nonzero `f` in `3S`, in dimensions `n ≥ 18`, with `64 |S| < 5 * 2 ^ n` and every
section by a subgroup of index at most `4` complete. -/
theorem capBound_of_section_complete_of_eighteen
    (hsec : ∀ n, 18 ≤ n → ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W],
      Fintype.card W = 2 ^ n → ∀ S : Finset W, (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) →
      (∀ x : W, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) →
      (∀ f : W, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f) →
      64 * S.card < 5 * 2 ^ n →
      (∀ H : Finset W, (0 : W) ∈ H → (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) → 2 ^ n ≤ 4 * H.card →
        ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s ∈ H ∧ s + d ∈ S) →
      2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S)) :
    ∀ n, 3 ≤ n → CapBound n := by
  intro n hn3 W _ _ _ hW S hcap
  by_contra hlt0
  have h8 : 2 ^ n = 8 * 2 ^ (n - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' hn3]
  have hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n := by omega
  obtain ⟨m, hm, -, W1, i1, i2, i3, hW1, S1, h1, h2, h4, h5, h6, -, h7⟩ :=
    exists_section_complete_witness_of_eighteen n W hW S hcap hlt
  have hb := hsec m hm W1 hW1 S1 h1 h2 h4 h5 h7
  omega

end HadwigerAndPlane
