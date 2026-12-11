import SsmOneFamilyExplicit.Statement

set_option autoImplicit false

/-!
# A closed bound for the number of functions

`chunkLength n j < (n + 1) ^ j`; one removed layer raises the length to the power `D` after a
factor `(4 r + 1) 2 ^ (r⁴)`; with `L ≤ r` layers, `Kexp r ≤ 2 ^ ((r + 2) ^ (r + 5))`.
-/

namespace SsmOneFamilyExplicit

theorem chunkLength_lt (n : ℕ) : ∀ j, chunkLength n j + 1 ≤ (n + 1) ^ j
  | 0 => le_rfl
  | j + 1 => by
    have h := chunkLength_lt n j
    have h1 : 1 ≤ (n + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    rw [chunkLength, pow_succ]
    nlinarith

theorem four_mul_add_three_le (R : ℕ) : 4 * R + 3 ≤ 2 ^ (R + 4) := by
  have h := Nat.lt_two_pow_self (n := R)
  rw [pow_add]
  omega

/-- The bound for one depth. -/
theorem depthLength_le (R D Nc : ℕ) (hD : D ≤ R + 1) (hNc : Nc ≤ 2 ^ (R ^ 2)) :
    ∀ L r, r ≤ R → depthLength D Nc L r ≤ 2 ^ ((R ^ 4 + R + 4) * (R + 2) ^ (L + 1))
  | 0, r, _ => Nat.one_le_two_pow
  | L + 1, r, hr => by
    set M := R ^ 4 + R + 4 with hM
    set e := (R + 2) ^ (L + 1) with he
    have hK := depthLength_le R D Nc hD hNc L (r - D) (by omega)
    rw [← he] at hK
    set K' := depthLength D Nc L (r - D)
    have h1 : max 1 (Nc ^ (r * r)) ≤ 2 ^ (R ^ 4) := by
      refine max_le Nat.one_le_two_pow ?_
      calc Nc ^ (r * r) ≤ (2 ^ (R ^ 2)) ^ (R * R) :=
            Nat.pow_le_pow_left hNc _ |>.trans (Nat.pow_le_pow_right (by positivity)
              (Nat.mul_le_mul hr hr))
        _ = 2 ^ (R ^ 4) := by rw [← pow_mul]; ring_nf
    have h2 : (4 * (r - D) + 1) * max 1 (Nc ^ (r * r)) + 2 ≤ 2 ^ M := by
      have h3 := four_mul_add_three_le R
      have h4 : 1 ≤ 2 ^ (R ^ 4) := Nat.one_le_two_pow
      calc (4 * (r - D) + 1) * max 1 (Nc ^ (r * r)) + 2
          ≤ (4 * R + 1) * 2 ^ (R ^ 4) + 2 * 2 ^ (R ^ 4) :=
            Nat.add_le_add (Nat.mul_le_mul (by omega) h1) (by omega)
        _ = (4 * R + 3) * 2 ^ (R ^ 4) := by ring
        _ ≤ 2 ^ (R + 4) * 2 ^ (R ^ 4) := Nat.mul_le_mul h3 le_rfl
        _ = 2 ^ M := by rw [← pow_add, hM]; ring_nf
    have hn : K' * ((4 * (r - D) + 1) * max 1 (Nc ^ (r * r))) + 1 + 1 ≤ 2 ^ (M * (e + 1)) := by
      have h5 : 1 ≤ K' := by
        cases L <;> simp only [K', depthLength] <;> omega
      calc K' * ((4 * (r - D) + 1) * max 1 (Nc ^ (r * r))) + 1 + 1
          ≤ K' * ((4 * (r - D) + 1) * max 1 (Nc ^ (r * r)) + 2) := by nlinarith
        _ ≤ 2 ^ (M * e) * 2 ^ M := Nat.mul_le_mul hK h2
        _ = 2 ^ (M * (e + 1)) := by rw [← pow_add]; ring_nf
    have he1 : R + 1 ≤ e := by
      rw [he, pow_succ]
      have := Nat.one_le_pow L (R + 2) (by omega)
      nlinarith
    rw [depthLength]
    calc chunkLength (K' * ((4 * (r - D) + 1) * max 1 (Nc ^ (r * r))) + 1) D + 1
        ≤ (K' * ((4 * (r - D) + 1) * max 1 (Nc ^ (r * r))) + 1 + 1) ^ D := chunkLength_lt _ _
      _ ≤ (2 ^ (M * (e + 1))) ^ (R + 1) :=
          (Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right (by positivity) hD)
      _ = 2 ^ (M * ((e + 1) * (R + 1))) := by rw [← pow_mul, mul_assoc]
      _ ≤ 2 ^ (M * (R + 2) ^ (L + 1 + 1)) := by
          refine Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul le_rfl ?_)
          rw [pow_succ, ← he]
          nlinarith

theorem main_bound : BoundStatement := by
  intro r
  set M := r ^ 4 + r + 4 with hM
  have hterm : ∀ q ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1) ×ˢ Finset.range (r ^ 2 + 1),
      depthLength (q.2.1 + 1) (2 ^ q.2.2) q.1 r ≤ 2 ^ (M * (r + 2) ^ (r + 1)) := by
    intro q hq
    simp only [Finset.mem_product, Finset.mem_range] at hq
    refine (depthLength_le r _ _ (by omega) (Nat.pow_le_pow_right (by omega) (by omega)) q.1 r
      le_rfl).trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul le_rfl
        (Nat.pow_le_pow_right (by omega) (by omega))))
  have h1 := Finset.sup_le hterm
  have h2 : M * (r + 2) ^ (r + 1) + 1 ≤ (r + 2) ^ (r + 5) := by
    have h3 : M + 1 ≤ (r + 2) ^ 4 := by
      rw [hM, show (r + 2) ^ 4 = r ^ 4 + 8 * r ^ 3 + 24 * r ^ 2 + 32 * r + 16 by ring]
      have := Nat.zero_le (r ^ 3)
      have := Nat.zero_le (r ^ 2)
      linarith
    have h4 : 1 ≤ (r + 2) ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
    calc M * (r + 2) ^ (r + 1) + 1 ≤ (M + 1) * (r + 2) ^ (r + 1) := by nlinarith
      _ ≤ (r + 2) ^ 4 * (r + 2) ^ (r + 1) := Nat.mul_le_mul h3 le_rfl
      _ = (r + 2) ^ (r + 5) := by rw [← pow_add]; ring_nf
  calc Kexp r ≤ 2 ^ (M * (r + 2) ^ (r + 1)) + 1 := Nat.add_le_add_right h1 1
    _ ≤ 2 ^ (M * (r + 2) ^ (r + 1) + 1) := by
      have h5 := pow_succ 2 (M * (r + 2) ^ (r + 1))
      have := Nat.one_le_two_pow (n := M * (r + 2) ^ (r + 1))
      omega
    _ ≤ 2 ^ ((r + 2) ^ (r + 5)) := Nat.pow_le_pow_right (by omega) h2

end SsmOneFamilyExplicit
