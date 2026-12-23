import CayleyPGroupTimesTwo.CrossFibre

set_option autoImplicit false

/-!
# Two interleaved swaps through two fibres and their holonomy

On a one-cycle successor map `f = succMap φ ℓ` take four points at positions
`a₀ < a₁ < a₂ < a₃ < |Q|` of the orbit of `1` and the permutation
`T = (x₀ x₂)(x₁ x₃)` (each point exchanged with the point two places further in cyclic order).

* **`isOneCycle_doubleSwap`**: the switch along `{x₀, x₁, x₂, x₃}` is one cycle (return map
  `i ↦ i + 3 mod 4`).
* **`prod_exchangeFactor_doubleSwap`**: the exchange product over the four points is
  `R₀₂ · R₁₃`, `R_ij = κ x_i · (ℓ x_j)⁻¹ · κ x_j · (ℓ x_i)⁻¹` (the square relators).
* **`centralLift_of_square_relator`**: at the level `N × 1`, with `x₁ = z x₀`, `x₃ = z x₂` for a
  translation `z` preserving `ℓ` (the `c`-invariance of `λ₀`), labels `σ` at `x₀, x₁` and `τ` at
  `x₂, x₃`, a non-trivial relator `R = σ · (ℓ x₂)⁻¹ · τ · (ℓ x₀)⁻¹` gives `CentralLift P S`
  (holonomy `R²`, `R ∈ N × 1`, `p` odd).
* **`centralLift_of_commutator_relator`**: the instance `σ = s`, `τ = s⁻¹`, `ℓ x₂ = t`,
  `ℓ x₀ = t⁻¹`: `R = ⁅s, t⁻¹⁆`.

Uniform in `p`, `P`, `N`, `S`, the labellings, `z` and the positions; no
enumeration of labels, points or cycles.
-/

namespace CayleyPGroupTimesTwo

open Subgroup
open scoped IsMulCommutative commutatorElement

section DoubleSwap

variable {G Q : Type} [Group G] [Group Q]

/-- Iterates of a one-cycle map at `1` depend only on the residue mod `|Q|`. -/
theorem iterate_mod_card_of_isOneCycle [Fintype Q] {f : Q → Q} (hf : IsOneCycle f) (k : ℕ) :
    f^[k] 1 = f^[k % Fintype.card Q] 1 := by
  conv_lhs => rw [← Nat.mod_add_div k (Fintype.card Q)]
  rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hf.close]

/-- Two positions of a one-cycle orbit give different vertices when they differ mod `|Q|`. -/
theorem iterate_ne_of_mod_ne [Fintype Q] {f : Q → Q} (hf : IsOneCycle f) (k j : ℕ)
    (hj : j < Fintype.card Q) (h : k % Fintype.card Q ≠ j) : f^[k] 1 ≠ f^[j] 1 := by
  intro heq
  rw [iterate_mod_card_of_isOneCycle hf k] at heq
  exact h (hf.inj _ _ (Nat.mod_lt _ Fintype.card_pos) hj heq)

/-- **Two interleaved swaps keep one cycle.** -/
theorem isOneCycle_doubleSwap [Fintype Q] [DecidableEq Q] (φ : G →* Q) (ℓ κ : Q → G)
    (hcyc₀ : IsOneCycle (succMap φ ℓ)) (a₀ a₁ a₂ a₃ : ℕ) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (h23 : a₂ < a₃) (h3 : a₃ < Fintype.card Q) (x₀ x₁ x₂ x₃ : Q)
    (hx₀ : (succMap φ ℓ)^[a₀] 1 = x₀) (hx₁ : (succMap φ ℓ)^[a₁] 1 = x₁)
    (hx₂ : (succMap φ ℓ)^[a₂] 1 = x₂) (hx₃ : (succMap φ ℓ)^[a₃] 1 = x₃) (T : Equiv.Perm Q)
    (hTd : T = Equiv.swap x₀ x₂ * Equiv.swap x₁ x₃)
    (hT : ∀ x, x * φ (κ x) = T x * φ (ℓ (T x))) :
    IsOneCycle (succMap φ (switchLabel {x₀, x₁, x₂, x₃} κ ℓ)) := by
  set f := succMap φ ℓ with hf
  set n := Fintype.card Q with hn
  have hd : ∀ i j, i < n → j < n → i ≠ j → f^[i] 1 ≠ f^[j] 1 :=
    fun i j hi hj hij h => hij (hcyc₀.inj i j hi hj h)
  have e01 : x₀ ≠ x₁ := by rw [← hx₀, ← hx₁]; exact hd _ _ (by omega) (by omega) (by omega)
  have e03 : x₀ ≠ x₃ := by rw [← hx₀, ← hx₃]; exact hd _ _ (by omega) (by omega) (by omega)
  have e12 : x₁ ≠ x₂ := by rw [← hx₁, ← hx₂]; exact hd _ _ (by omega) (by omega) (by omega)
  have e23 : x₂ ≠ x₃ := by rw [← hx₂, ← hx₃]; exact hd _ _ (by omega) (by omega) (by omega)
  have hT0 : T x₀ = x₂ := by
    rw [hTd, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e01 e03, Equiv.swap_apply_left]
  have hT1 : T x₁ = x₃ := by
    rw [hTd, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne e03.symm e23.symm]
  have hT2 : T x₂ = x₀ := by
    rw [hTd, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e12.symm e23,
      Equiv.swap_apply_right]
  have hT3 : T x₃ = x₁ := by
    rw [hTd, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne e01.symm e12]
  set pos : ℕ → ℕ := fun j => if j % 4 = 0 then a₀ else if j % 4 = 1 then a₁ else
    if j % 4 = 2 then a₂ else a₃ with hpos
  have hp0 : pos 0 = a₀ := by simp [hpos]
  have hp1 : pos 1 = a₁ := by simp [hpos]
  have hp2 : pos 2 = a₂ := by simp [hpos]
  have hp3 : pos 3 = a₃ := by simp [hpos]
  have hposj : ∀ j, j < 4 → pos j = a₀ ∨ pos j = a₁ ∨ pos j = a₂ ∨ pos j = a₃ := by
    intro j hj
    interval_cases j
    · exact Or.inl hp0
    · exact Or.inr (Or.inl hp1)
    · exact Or.inr (Or.inr (Or.inl hp2))
    · exact Or.inr (Or.inr (Or.inr hp3))
  have hposlt : ∀ j, j < 4 → pos j < n := by
    intro j hj
    rcases hposj j hj with h | h | h | h <;> omega
  set u : ℕ → Q := fun i => f^[pos i] 1 with hu
  have hu0 : u 0 = x₀ := by rw [hu]; dsimp only; rw [hp0, hx₀]
  have hu1 : u 1 = x₁ := by rw [hu]; dsimp only; rw [hp1, hx₁]
  have hu2 : u 2 = x₂ := by rw [hu]; dsimp only; rw [hp2, hx₂]
  have hu3 : u 3 = x₃ := by rw [hu]; dsimp only; rw [hp3, hx₃]
  have hne : ∀ k j, j < 4 → k % n ≠ pos j → f^[k] 1 ≠ u j :=
    fun k j hj h => iterate_ne_of_mod_ne hcyc₀ k (pos j) (hposlt j hj) h
  -- an arc of the orbit strictly between two consecutive points avoids every point
  have harc : ∀ a b, a < b → b ≤ n → (∀ j, j < 4 → pos j ≤ a ∨ b ≤ pos j) →
      ∀ e, 1 ≤ e → e < b - a → ∀ j, j < 4 → f^[e] (f^[a] 1) ≠ u j := by
    intro a b hab hbn hgap e he1 heb j hj
    rw [← Function.iterate_add_apply]
    refine hne _ j hj ?_
    rw [Nat.mod_eq_of_lt (by omega)]
    rcases hgap j hj with h | h <;> omega
  have hU : ∀ x ∈ ({x₀, x₁, x₂, x₃} : Finset Q), T x ∈ ({x₀, x₁, x₂, x₃} : Finset Q) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> rw [h] <;> simp [hT0, hT1, hT2, hT3]
  refine isOneCycle_switchLabel_of_return φ ℓ κ hcyc₀ T hT _ hU 4 (by norm_num) u
    (fun i => ?_) (fun i hi => ?_) (fun q hq => ?_) (fun i => (i + 3) % 4) (fun i hi => ?_)
    (fun j hj => ?_)
  · rw [hu]
    dsimp only
    rw [hpos]
    dsimp only
    rw [Nat.add_mod_right]
  · interval_cases i <;> simp [hu0, hu1, hu2, hu3]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h | h | h
    · exact ⟨0, by norm_num, by rw [hu0, h]⟩
    · exact ⟨1, by norm_num, by rw [hu1, h]⟩
    · exact ⟨2, by norm_num, by rw [hu2, h]⟩
    · exact ⟨3, by norm_num, by rw [hu3, h]⟩
  · interval_cases i
    · -- from `T x₀ = x₂` to `x₃`
      refine ⟨a₃ - a₂, by omega, ?_, ?_⟩
      · rw [hu0, hT0, ← hx₂, ← Function.iterate_add_apply, show a₃ - a₂ + a₂ = a₃ by omega]
        exact (hx₃.trans hu3.symm)
      · rw [hu0, hT0, ← hx₂]
        refine harc a₂ a₃ h23 (by omega) (fun j hj => ?_)
        rcases hposj j hj with h | h | h | h <;> omega
    · -- from `T x₁ = x₃` around `1` to `x₀`
      refine ⟨n - a₃ + a₀, by omega, ?_, ?_⟩
      · rw [hu1, hT1, ← hx₃, ← Function.iterate_add_apply, iterate_mod_card_of_isOneCycle hcyc₀,
          show n - a₃ + a₀ + a₃ = a₀ + n * 1 by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega), hx₀]
        exact hu0.symm
      · rw [hu1, hT1, ← hx₃]
        intro e he1 he j hj
        rw [← Function.iterate_add_apply]
        refine hne _ j hj ?_
        by_cases hk : e + a₃ < n
        · rw [Nat.mod_eq_of_lt hk]
          rcases hposj j hj with h | h | h | h <;> omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rcases hposj j hj with h | h | h | h <;> omega
    · -- from `T x₂ = x₀` to `x₁`
      refine ⟨a₁ - a₀, by omega, ?_, ?_⟩
      · rw [hu2, hT2, ← hx₀, ← Function.iterate_add_apply, show a₁ - a₀ + a₀ = a₁ by omega]
        exact (hx₁.trans hu1.symm)
      · rw [hu2, hT2, ← hx₀]
        refine harc a₀ a₁ h01 (by omega) (fun j hj => ?_)
        rcases hposj j hj with h | h | h | h <;> omega
    · -- from `T x₃ = x₁` to `x₂`
      refine ⟨a₂ - a₁, by omega, ?_, ?_⟩
      · rw [hu3, hT3, ← hx₁, ← Function.iterate_add_apply, show a₂ - a₁ + a₁ = a₂ by omega]
        exact (hx₂.trans hu2.symm)
      · rw [hu3, hT3, ← hx₁]
        refine harc a₁ a₂ h12 (by omega) (fun j hj => ?_)
        rcases hposj j hj with h | h | h | h <;> omega
  · interval_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

/-- **The holonomy of two swaps** is the product of the two square relators. -/
theorem prod_exchangeFactor_doubleSwap [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (x₀ x₁ x₂ x₃ : Q) (e01 : x₀ ≠ x₁) (e02 : x₀ ≠ x₂) (e03 : x₀ ≠ x₃) (e12 : x₁ ≠ x₂)
    (e13 : x₁ ≠ x₃) (e23 : x₂ ≠ x₃) (T : Equiv.Perm Q)
    (hT : ∀ w, w * φ (κ w) = T w * φ (ℓ (T w)))
    (hT0 : T x₀ = x₂) (hT1 : T x₁ = x₃) (hT2 : T x₂ = x₀) (hT3 : T x₃ = x₁) :
    ((∏ w ∈ ({x₀, x₁, x₂, x₃} : Finset Q), exchangeFactor φ s hs hker ℓ κ T w :
        Subgroup.center G) : G) =
      (κ x₀ * (ℓ x₂)⁻¹ * κ x₂ * (ℓ x₀)⁻¹) * (κ x₁ * (ℓ x₃)⁻¹ * κ x₃ * (ℓ x₁)⁻¹) := by
  rw [Finset.prod_insert (by simp [e01, e02, e03]), Finset.prod_insert (by simp [e12, e13]),
    Finset.prod_insert (by simp [e23]), Finset.prod_singleton]
  have hpair : ∀ a b, T a = b → T b = a →
      ((exchangeFactor φ s hs hker ℓ κ T a * exchangeFactor φ s hs hker ℓ κ T b :
        Subgroup.center G) : G) = κ a * (ℓ b)⁻¹ * κ b * (ℓ a)⁻¹ := by
    intro a b hab hba
    refine (eq_of_conj_central (g := s a) _ (SetLike.coe_mem _) ?_).symm
    rw [Subgroup.coe_mul, exchangeFactor_coe φ s hs hker ℓ κ T hT,
      exchangeFactor_coe φ s hs hker ℓ κ T hT, hab, hba]
    group
  rw [mul_left_comm (exchangeFactor φ s hs hker ℓ κ T x₁), ← mul_assoc, Subgroup.coe_mul,
    hpair x₀ x₂ hT0 hT2, hpair x₁ x₃ hT1 hT3]

/-- An element of odd prime order has a non-trivial square. -/
theorem mul_self_ne_one_of_card_eq_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (H : Subgroup G)
    (hH : Nat.card H = p) {x : G} (hx : x ∈ H) (hx1 : x ≠ 1) : x * x ≠ 1 := by
  intro h
  have h2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h)
  have hpd : orderOf x ∣ p := hH ▸ Subgroup.orderOf_dvd_natCard H hx
  have hcop : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
  have h1 : orderOf x ∣ 1 := by
    have := Nat.dvd_gcd hpd h2
    rwa [hcop.gcd_eq_one] at this
  exact hx1 (orderOf_eq_one_iff.1 (Nat.dvd_one.1 h1))

end DoubleSwap

section SquareRelator

variable {P : Type} [Group P]

/-- **Square relator at `N × 1`.** Four points `x₀, z x₀, x₂, z x₂` in this cyclic order along
a one-cycle `ℓ` preserved by the translation `z`, the label `σ` at `x₀, z x₀` and `τ` at
`x₂, z x₂` (each closing a square with `ℓ`): a non-trivial relator
`σ · (ℓ x₂)⁻¹ · τ · (ℓ x₀)⁻¹` gives a central lift. -/
theorem centralLift_of_square_relator {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : Subgroup P)
    [N.Normal]
    [Fintype (P ⧸ N)] (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p)
    (S : Set (P × C2)) (ℓ : (P ⧸ N) × C2 → P × C2) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S)
    (hcyc₀ : IsOneCycle (succMap (quotMap N) ℓ)) (z : (P ⧸ N) × C2)
    (hz : ∀ q, ℓ (z * q) = ℓ q) (a₀ a₁ a₂ a₃ : ℕ) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (h23 : a₂ < a₃) (h3 : a₃ < Fintype.card ((P ⧸ N) × C2)) (x₀ x₂ : (P ⧸ N) × C2)
    (hx₀ : (succMap (quotMap N) ℓ)^[a₀] 1 = x₀) (hx₁ : (succMap (quotMap N) ℓ)^[a₁] 1 = z * x₀)
    (hx₂ : (succMap (quotMap N) ℓ)^[a₂] 1 = x₂) (hx₃ : (succMap (quotMap N) ℓ)^[a₃] 1 = z * x₂)
    (σ τ : P × C2) (hσS : σ ∈ S ∨ σ⁻¹ ∈ S) (hτS : τ ∈ S ∨ τ⁻¹ ∈ S)
    (hσ : x₀ * quotMap N σ = x₂ * quotMap N (ℓ x₂))
    (hτ : x₂ * quotMap N τ = x₀ * quotMap N (ℓ x₀))
    (hR : σ * (ℓ x₂)⁻¹ * τ * (ℓ x₀)⁻¹ ≠ 1) : CentralLift P S := by
  classical
  set f := succMap (quotMap N) ℓ with hf
  have hker := ker_quotMap_le_center N hNc
  set s := Function.surjInv (quotMap_surjective N) with hsd
  have hs : ∀ q, quotMap N (s q) = q := Function.surjInv_eq (quotMap_surjective N)
  have hd : ∀ i j, i < Fintype.card ((P ⧸ N) × C2) → j < Fintype.card ((P ⧸ N) × C2) →
      i ≠ j → f^[i] 1 ≠ f^[j] 1 := fun i j hi hj hij h => hij (hcyc₀.inj i j hi hj h)
  have e01 : x₀ ≠ z * x₀ := by rw [← hx₁, ← hx₀]; exact hd _ _ (by omega) (by omega) (by omega)
  have e02 : x₀ ≠ x₂ := by rw [← hx₀, ← hx₂]; exact hd _ _ (by omega) (by omega) (by omega)
  have e03 : x₀ ≠ z * x₂ := by rw [← hx₃, ← hx₀]; exact hd _ _ (by omega) (by omega) (by omega)
  have e12 : z * x₀ ≠ x₂ := by rw [← hx₁, ← hx₂]; exact hd _ _ (by omega) (by omega) (by omega)
  have e13 : z * x₀ ≠ z * x₂ := by
    rw [← hx₁, ← hx₃]; exact hd _ _ (by omega) (by omega) (by omega)
  have e23 : x₂ ≠ z * x₂ := by rw [← hx₃, ← hx₂]; exact hd _ _ (by omega) (by omega) (by omega)
  set κ : (P ⧸ N) × C2 → P × C2 := fun x =>
    if x = x₀ ∨ x = z * x₀ then σ else if x = x₂ ∨ x = z * x₂ then τ else ℓ x with hκd
  have hκ0 : κ x₀ = σ := by rw [hκd]; dsimp only; rw [if_pos (Or.inl rfl)]
  have hκ1 : κ (z * x₀) = σ := by rw [hκd]; dsimp only; rw [if_pos (Or.inr rfl)]
  have hκ2 : κ x₂ = τ := by
    rw [hκd]; dsimp only
    rw [if_neg (by rintro (h | h); exacts [e02 h.symm, e12 h.symm]), if_pos (Or.inl rfl)]
  have hκ3 : κ (z * x₂) = τ := by
    rw [hκd]; dsimp only
    rw [if_neg (by rintro (h | h); exacts [e03 h.symm, e13 h.symm]), if_pos (Or.inr rfl)]
  have hκS : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S := by
    intro q
    rw [hκd]; dsimp only
    split_ifs
    · exact hσS
    · exact hτS
    · exact hℓ q
  set T : Equiv.Perm ((P ⧸ N) × C2) := Equiv.swap x₀ x₂ * Equiv.swap (z * x₀) (z * x₂) with hTd
  have hT0 : T x₀ = x₂ := by
    rw [hTd, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e01 e03, Equiv.swap_apply_left]
  have hT1 : T (z * x₀) = z * x₂ := by
    rw [hTd, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne e03.symm e23.symm]
  have hT2 : T x₂ = x₀ := by
    rw [hTd, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e12.symm e23,
      Equiv.swap_apply_right]
  have hT3 : T (z * x₂) = z * x₀ := by
    rw [hTd, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne e01.symm e12]
  have hT : ∀ w, w * quotMap N (κ w) = T w * quotMap N (ℓ (T w)) := by
    intro w
    by_cases w0 : w = x₀
    · rw [w0, hκ0, hT0]; exact hσ
    by_cases w1 : w = z * x₀
    · rw [w1, hκ1, hT1, hz, mul_assoc, hσ, mul_assoc]
    by_cases w2 : w = x₂
    · rw [w2, hκ2, hT2]; exact hτ
    by_cases w3 : w = z * x₂
    · rw [w3, hκ3, hT3, hz, mul_assoc, hτ, mul_assoc]
    have hκw : κ w = ℓ w := by
      rw [hκd]; dsimp only
      rw [if_neg (by rintro (h | h); exacts [w0 h, w1 h]),
        if_neg (by rintro (h | h); exacts [w2 h, w3 h])]
    have hTw : T w = w := by
      rw [hTd, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne w1 w3,
        Equiv.swap_apply_of_ne_of_ne w0 w2]
    rw [hκw, hTw]
  have hU : ∀ x ∈ ({x₀, z * x₀, x₂, z * x₂} : Finset ((P ⧸ N) × C2)),
      T x ∈ ({x₀, z * x₀, x₂, z * x₂} : Finset ((P ⧸ N) × C2)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> rw [h] <;> simp [hT0, hT1, hT2, hT3]
  have hcyc := isOneCycle_doubleSwap (quotMap N) ℓ κ hcyc₀ a₀ a₁ a₂ a₃ h01 h12 h23 h3
    x₀ (z * x₀) x₂ (z * x₂) hx₀ hx₁ hx₂ hx₃ T rfl hT
  have hval := prod_exchangeFactor_doubleSwap (quotMap N) s hs hker ℓ κ x₀ (z * x₀) x₂ (z * x₂)
    e01 e02 e03 e12 e13 e23 T hT hT0 hT1 hT2 hT3
  rw [hκ0, hκ1, hκ2, hκ3, hz, hz] at hval
  -- the relator lies in the kernel
  have e1 : quotMap N σ = x₀⁻¹ * (x₂ * quotMap N (ℓ x₂)) := by rw [← hσ]; group
  have e2 : quotMap N τ = x₂⁻¹ * (x₀ * quotMap N (ℓ x₀)) := by rw [← hτ]; group
  have hRk : σ * (ℓ x₂)⁻¹ * τ * (ℓ x₀)⁻¹ ∈ (quotMap N).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, e1, e2]
    group
  have hsq := mul_self_ne_one_of_card_eq_prime hp hp2 (quotMap N).ker
    (by rw [card_ker_quotMap, hNp]) hRk hR
  by_contra hL
  obtain ⟨-, halt⟩ := exchange_eq_one_of_not_centralLift hp N hNc hNp S hL s hs ℓ hℓ hcyc₀
  have h1 := halt κ hκS T _ hU hcyc
  rw [h1, Subgroup.coe_one] at hval
  exact hsq hval.symm

/-- **The commutator relator.** With `ℓ x₀ = t⁻¹`, `ℓ x₂ = t`, `σ = s` and
`τ = s⁻¹` the relator is `⁅s, t⁻¹⁆`. -/
theorem centralLift_of_commutator_relator {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : Subgroup P)
    [N.Normal] [Fintype (P ⧸ N)] (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p)
    (S : Set (P × C2)) (ℓ : (P ⧸ N) × C2 → P × C2) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S)
    (hcyc₀ : IsOneCycle (succMap (quotMap N) ℓ)) (z : (P ⧸ N) × C2)
    (hz : ∀ q, ℓ (z * q) = ℓ q) (a₀ a₁ a₂ a₃ : ℕ) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (h23 : a₂ < a₃) (h3 : a₃ < Fintype.card ((P ⧸ N) × C2)) (x₀ x₂ : (P ⧸ N) × C2)
    (hx₀ : (succMap (quotMap N) ℓ)^[a₀] 1 = x₀) (hx₁ : (succMap (quotMap N) ℓ)^[a₁] 1 = z * x₀)
    (hx₂ : (succMap (quotMap N) ℓ)^[a₂] 1 = x₂) (hx₃ : (succMap (quotMap N) ℓ)^[a₃] 1 = z * x₂)
    (s t : P × C2) (hsS : s ∈ S ∨ s⁻¹ ∈ S) (hℓ₀ : ℓ x₀ = t⁻¹) (hℓ₂ : ℓ x₂ = t)
    (hσ : x₀ * quotMap N s = x₂ * quotMap N t)
    (hτ : x₂ * quotMap N s⁻¹ = x₀ * quotMap N t⁻¹) (hc : ⁅s, t⁻¹⁆ ≠ 1) :
    CentralLift P S := by
  refine centralLift_of_square_relator hp hp2 N hNc hNp S ℓ hℓ hcyc₀ z hz a₀ a₁ a₂ a₃ h01 h12 h23 h3
    x₀ x₂ hx₀ hx₁ hx₂ hx₃ s s⁻¹ hsS ?_ (by rw [hℓ₂]; exact hσ) (by rw [hℓ₀]; exact hτ) ?_
  · rcases hsS with h | h
    · exact Or.inr (by rwa [inv_inv])
    · exact Or.inl h
  · rw [hℓ₀, hℓ₂, inv_inv]
    rwa [commutatorElement_def, inv_inv] at hc

end SquareRelator

end CayleyPGroupTimesTwo
