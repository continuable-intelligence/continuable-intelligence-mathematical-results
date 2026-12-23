import PairMortalityOrbit.Orbit

/-!
# The p-adic trap: immortality of the pairs `{diag(1, 1, ρ), pairB H}` under `Trap p ρ H`

`Good p w` says `w₁ ≠ 0`, `w₂ ≠ 0` and `v_p(w₂) ≤ v_p(w₁)` (the ball `v_p(w₁ / w₂) ≥ 0` of the
projective line, without its point `0`). Under the trap:

* `H e₁ = (h₁₁, h₂₁)` is good;
* for every member `M = D(1 - ρᵏ) H` and every `w` with `H w` good, `H (M w)` is good: for `k = 0`,
  `H D(0) u = u₁ (h₁₁, h₂₁)`; for `k ≥ 1`, `v_p(1 - ρᵏ) = k v_p(ρ) < 0` and the terms
  `h₁₂ (1 - ρᵏ) u₂`, `h₂₂ (1 - ρᵏ) u₂` dominate (`dom`);
* the first entry of `M w` is `(H w)₁ ≠ 0`, so no nonempty product of members vanishes.

One induction over the list of exponents; no case is checked by search.
-/

set_option autoImplicit false

namespace PairMortalityOrbit

open Matrix PairMortalityThree

section Valuation

variable {p : ℕ} [Fact p.Prime]

/-- Ultrametric domination: a sum with a strictly dominant nonzero term is nonzero and has the
valuation of that term. -/
theorem dom (x y : ℚ) (hx : x ≠ 0) (h : y ≠ 0 → padicValRat p x < padicValRat p y) :
    x + y ≠ 0 ∧ padicValRat p (x + y) = padicValRat p x := by
  by_cases hy : y = 0
  · simp [hy, hx]
  · have hlt := h hy
    have hne : x + y ≠ 0 := by
      intro h0
      have hyx : y = -x := by linarith
      rw [hyx, padicValRat.neg] at hlt
      exact lt_irrefl _ hlt
    exact ⟨hne, padicValRat.add_eq_of_lt hne hx hy hlt⟩

theorem val_one_sub_pow (ρ : ℚ) (hρ : padicValRat p ρ < 0) (k : ℕ) (hk : 1 ≤ k) :
    1 - ρ ^ k ≠ 0 ∧ padicValRat p (1 - ρ ^ k) < 0 := by
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    simp at hρ
  have hval : padicValRat p (-ρ ^ k) = k * padicValRat p ρ := by
    rw [padicValRat.neg, padicValRat.pow]
  have hneg : (k : ℤ) * padicValRat p ρ < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hk) hρ
  obtain ⟨hne, hv⟩ := dom (p := p) (-ρ ^ k) 1 (neg_ne_zero.2 (pow_ne_zero k hρ0))
    (fun _ => by rw [hval, padicValRat.one]; exact hneg)
  have he : -ρ ^ k + 1 = 1 - ρ ^ k := by ring
  rw [he] at hne hv
  exact ⟨hne, by rw [hv, hval]; exact hneg⟩

/-- Nonzero entries, and the second entry has the smaller valuation. -/
def Good (p : ℕ) (w : Fin 2 → ℚ) : Prop :=
  w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ padicValRat p (w 1) ≤ padicValRat p (w 0)

theorem mulVec_fin_two_zero (M : Matrix (Fin 2) (Fin 2) ℚ) (w : Fin 2 → ℚ) :
    (M *ᵥ w) 0 = M 0 0 * w 0 + M 0 1 * w 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem mulVec_fin_two_one (M : Matrix (Fin 2) (Fin 2) ℚ) (w : Fin 2 → ℚ) :
    (M *ᵥ w) 1 = M 1 0 * w 0 + M 1 1 * w 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem diagStep_mulVec (t : ℚ) (u : Fin 2 → ℚ) : diagStep t *ᵥ u = ![u 0, t * u 1] := by
  ext i
  fin_cases i <;> simp [diagStep, mulVec, dotProduct, Fin.sum_univ_two]

/-- One step keeps the trap. -/
theorem good_step (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (hT : Trap p ρ H) (k : ℕ)
    (w : Fin 2 → ℚ) (hw : Good p (H *ᵥ w)) : Good p (H *ᵥ (member ρ H k *ᵥ w)) := by
  obtain ⟨hρ, h00, h01, h10, h11, v01, v11, v10, v1101⟩ := hT
  obtain ⟨u0, u1, vu⟩ := hw
  set u := H *ᵥ w with hu
  have hm : member ρ H k *ᵥ w = ![u 0, (1 - ρ ^ k) * u 1] := by
    rw [member, ← mulVec_mulVec, ← hu, diagStep_mulVec]
  rw [hm, Good, mulVec_fin_two_zero, mulVec_fin_two_one]
  simp only [cons_val_zero, cons_val_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero]
    refine ⟨mul_ne_zero h00 u0, mul_ne_zero h10 u0, ?_⟩
    rw [padicValRat.mul h10 u0, padicValRat.mul h00 u0]
    omega
  · obtain ⟨ht, vt⟩ := val_one_sub_pow (p := p) ρ hρ k hk
    set t := 1 - ρ ^ k
    have hx0 : H 0 1 * (t * u 1) ≠ 0 := mul_ne_zero h01 (mul_ne_zero ht u1)
    have hx1 : H 1 1 * (t * u 1) ≠ 0 := mul_ne_zero h11 (mul_ne_zero ht u1)
    have vx0 : padicValRat p (H 0 1 * (t * u 1)) =
        padicValRat p (H 0 1) + (padicValRat p t + padicValRat p (u 1)) := by
      rw [padicValRat.mul h01 (mul_ne_zero ht u1), padicValRat.mul ht u1]
    have vx1 : padicValRat p (H 1 1 * (t * u 1)) =
        padicValRat p (H 1 1) + (padicValRat p t + padicValRat p (u 1)) := by
      rw [padicValRat.mul h11 (mul_ne_zero ht u1), padicValRat.mul ht u1]
    obtain ⟨n0, w0⟩ := dom (p := p) (H 0 1 * (t * u 1)) (H 0 0 * u 0) hx0 (fun _ => by
      rw [vx0, padicValRat.mul h00 u0]; omega)
    obtain ⟨n1, w1⟩ := dom (p := p) (H 1 1 * (t * u 1)) (H 1 0 * u 0) hx1 (fun _ => by
      rw [vx1, padicValRat.mul h10 u0]; omega)
    rw [add_comm] at n0 n1 w0 w1
    refine ⟨n0, n1, ?_⟩
    rw [w0, w1, vx0, vx1]
    omega

theorem good_prod (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (hT : Trap p ρ H) (ks : List ℕ) :
    Good p (H *ᵥ ((ks.map (member ρ H)).prod *ᵥ ![1, 0])) := by
  induction ks with
  | nil =>
    obtain ⟨-, h00, -, h10, -, -, -, v10, -⟩ := hT
    simp only [List.map_nil, List.prod_nil, one_mulVec]
    refine ⟨?_, ?_, ?_⟩ <;> simp [mulVec_fin_two_zero, mulVec_fin_two_one, h00, h10, v10]
  | cons k ks ih =>
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec]
    exact good_step ρ H hT k _ ih

theorem prod_ne_zero_of_trap (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (hT : Trap p ρ H)
    (ks : List ℕ) (hks : ks ≠ []) : (ks.map (member ρ H)).prod ≠ 0 := by
  obtain ⟨k, ks', rfl⟩ := List.exists_cons_of_ne_nil hks
  intro h0
  have hg := good_prod ρ H hT ks'
  have hv : (((k :: ks').map (member ρ H)).prod *ᵥ ![1, 0]) 0 =
      (H *ᵥ ((ks'.map (member ρ H)).prod *ᵥ ![1, 0])) 0 := by
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, member, ← mulVec_mulVec,
      diagStep_mulVec]
    simp
  rw [h0, zero_mulVec] at hv
  exact hg.1 (by simpa using hv.symm)

end Valuation

theorem not_mortal_of_trap (p : ℕ) (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (hp : p.Prime)
    (hT : Trap p ρ H) : ¬ Mortal ({pairA ρ, pairB H} : Set (Matrix (Fin 3) (Fin 3) ℚ)) := by
  have := Fact.mk hp
  rw [mortal_iff_member]
  rintro ⟨ks, hks, h0⟩
  exact prod_ne_zero_of_trap ρ H hT ks hks h0

end PairMortalityOrbit
