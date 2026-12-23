import CayleyPGroupTimesTwo.SingleLadder

set_option autoImplicit false

/-!
# The chord law of an odd ladder (the ladder value is a product of local chord defects)

Step "", first separately compiled joint.

Setting: `φ: G →* Q` with central kernel, `ℓ: Q → G` a labelling whose successor map
`f = succMap φ ℓ` is one cycle through `1`, `t = orbitWord φ ℓ 1` the label word along it, and
an odd coherent ladder (ladder vertices `w i = f^[α i] 1`, `w i φ(r i) = f (w (i + 1))`).

* `chordDefect φ ℓ α r i = t_{< α i} · r i · (t_{< α (i + 1) + 1})⁻¹`: the voltage of the closed
  walk that runs along the cycle from `1` to `w i`, takes the ladder step `r i` to `f (w (i + 1))`
  and
  runs back along the cycle to `1`. It lies in `ker φ` (`chordDefect_mem_ker`), so it is central
  and depends only on the chord cycle (the ladder step with the arc of the cycle it short-cuts).
* **`walkProd_ladder_eq`** (telescoping): the partial ladder products are
  `Π_{i < n} r i (ℓ (w (i + 1)))⁻¹ = (Π_{i < n} chordDefect i) · t_{< α 0}⁻¹ · t_{< α n}`.
* **`ladderValue_eq`** (chord law): with `α (i + m) = α i + |Q|`,
  `Π_{i < m} r i (ℓ (w (i + 1)))⁻¹ = (Π_{i < m} chordDefect i) · t_{< |Q|}`: the ladder value is the
  voltage of the cycle times the product of the local chord defects.
* **`hasHamiltonianCycle_of_odd_chords`**: the odd ladder lifts as soon as the product of the
  chord defects is `≠ 1`, whatever the voltage of the cycle (if the voltage is `≠ 1` the cycle
  lifts itself; if it is `1` the ladder value is the product of the chord defects).
* **`hasHamiltonianCycle_of_parallel_label`** (`m = 1`): a one-cycle labelling of the quotient
  and a second label `r ∈ S ∪ S⁻¹` with `φ r = φ (ℓ q)`, `r ≠ ℓ q` at one vertex `q` give a
  Hamiltonian cycle of `mulCayley S`.

Uniform in the groups, the labellings, `m` and the positions; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section OddChords

variable {G Q : Type} [Group G] [Group Q]

/-- The chord defect of ladder step `i`: along the cycle from `1` to `w i`, the ladder step `r i`,
and back
from `f (w (i + 1))` to `1` along the cycle. -/
def chordDefect (φ : G →* Q) (ℓ : Q → G) (α : ℕ → ℕ) (r : ℕ → G) (i : ℕ) : G :=
  walkProd (orbitWord φ ℓ 1) (α i) * r i * (walkProd (orbitWord φ ℓ 1) (α (i + 1) + 1))⁻¹

theorem map_walkProd_orbitWord_one (φ : G →* Q) (ℓ : Q → G) (a : ℕ) :
    φ (walkProd (orbitWord φ ℓ 1) a) = (succMap φ ℓ)^[a] 1 := by
  have h := map_walkProd_orbitWord φ ℓ 1 a
  rwa [one_mul] at h

/-- The chord defect lies in the kernel. -/
theorem chordDefect_mem_ker (φ : G →* Q) (ℓ : Q → G) (α : ℕ → ℕ) (r : ℕ → G)
    (hrung : ∀ i, (succMap φ ℓ)^[α i] 1 * φ (r i) =
      (succMap φ ℓ)^[α (i + 1)] 1 * φ (ℓ ((succMap φ ℓ)^[α (i + 1)] 1))) (i : ℕ) :
    chordDefect φ ℓ α r i ∈ φ.ker := by
  rw [MonoidHom.mem_ker, chordDefect, map_mul, map_mul, map_inv, walkProd_succ, map_mul,
    map_walkProd_orbitWord_one, map_walkProd_orbitWord_one, hrung i]
  simp only [orbitWord]
  group

/-- **Telescoping of the ladder products through the chord defects.** -/
theorem walkProd_ladder_eq (φ : G →* Q) (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G)
    (α : ℕ → ℕ) (r : ℕ → G)
    (hrung : ∀ i, (succMap φ ℓ)^[α i] 1 * φ (r i) =
      (succMap φ ℓ)^[α (i + 1)] 1 * φ (ℓ ((succMap φ ℓ)^[α (i + 1)] 1))) (n : ℕ) :
    walkProd (fun i => r i * (ℓ ((succMap φ ℓ)^[α (i + 1)] 1))⁻¹) n =
      walkProd (chordDefect φ ℓ α r) n *
        ((walkProd (orbitWord φ ℓ 1) (α 0))⁻¹ * walkProd (orbitWord φ ℓ 1) (α n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := Subgroup.mem_center_iff.1 (hker (chordDefect_mem_ker φ ℓ α r hrung n))
    have hstep : walkProd (orbitWord φ ℓ 1) (α n) * (r n * (ℓ ((succMap φ ℓ)^[α (n + 1)] 1))⁻¹) =
        chordDefect φ ℓ α r n * walkProd (orbitWord φ ℓ 1) (α (n + 1)) := by
      rw [chordDefect, walkProd_succ]
      simp only [orbitWord]
      group
    rw [walkProd_succ, ih, walkProd_succ, mul_assoc, mul_assoc, hstep, ← mul_assoc _ _
      (walkProd (orbitWord φ ℓ 1) (α (n + 1))), hc, mul_assoc, mul_assoc]

/-- **The chord law**: the ladder value is the voltage of the cycle times the product of the chord
defects. -/
theorem ladderValue_eq [Fintype Q] (φ : G →* Q) (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G)
    (hcyc : IsOneCycle (succMap φ ℓ)) (m : ℕ) (α : ℕ → ℕ)
    (hαm : ∀ i, α (i + m) = α i + Fintype.card Q) (r : ℕ → G)
    (hrung : ∀ i, (succMap φ ℓ)^[α i] 1 * φ (r i) =
      (succMap φ ℓ)^[α (i + 1)] 1 * φ (ℓ ((succMap φ ℓ)^[α (i + 1)] 1))) :
    walkProd (fun i => r i * (ℓ ((succMap φ ℓ)^[α (i + 1)] 1))⁻¹) m =
      walkProd (chordDefect φ ℓ α r) m * walkProd (orbitWord φ ℓ 1) (Fintype.card Q) := by
  have hper : ∀ i, orbitWord φ ℓ 1 (i + Fintype.card Q) = orbitWord φ ℓ 1 i := by
    intro i
    simp only [orbitWord]
    rw [Function.iterate_add_apply, hcyc.close]
  have hν : walkProd (orbitWord φ ℓ 1) (Fintype.card Q) ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_walkProd_orbitWord_one, hcyc.close]
  have hc := Subgroup.mem_center_iff.1 (hker hν)
  rw [walkProd_ladder_eq φ hker ℓ α r hrung m, show α m = α 0 + Fintype.card Q by
    simpa using hαm 0, add_comm, walkProd_add_period _ _ hper]
  congr 1
  rw [← mul_assoc, hc, inv_mul_cancel_right]

/-- **An odd ladder whose chord defects have product `≠ 1` lifts** (any voltage of the cycle). -/
theorem hasHamiltonianCycle_of_odd_chords [Fintype G] [Fintype Q] [DecidableEq G] (φ : G →* Q)
    (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G)
    (ℓ ℓ' : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc₀ : IsOneCycle (succMap φ ℓ))
    (m : ℕ) (hm : 0 < m) (hodd : Odd m) (α : ℕ → ℕ) (hα : StrictMono α)
    (hαm : ∀ i, α (i + m) = α i + Fintype.card Q) (r : ℕ → G)
    (hrung : ∀ i, (succMap φ ℓ)^[α i] 1 * φ (r i) =
      (succMap φ ℓ)^[α (i + 1)] 1 * φ (ℓ ((succMap φ ℓ)^[α (i + 1)] 1)))
    (hℓw : ∀ i, i < m → ℓ' ((succMap φ ℓ)^[α i] 1) = r i)
    (hℓoff : ∀ q, (∀ i, i < m → (succMap φ ℓ)^[α i] 1 ≠ q) → ℓ' q = ℓ q)
    (hℓ' : ∀ q, ℓ' q ∈ S ∨ (ℓ' q)⁻¹ ∈ S)
    (hC : walkProd (chordDefect φ ℓ α r) m ≠ 1)
    (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  by_cases hν : factorVolt φ (Function.surjInv hφ) (Function.surjInv_eq hφ) hker ℓ = 1
  · have h1 : walkProd (orbitWord φ ℓ 1) (Fintype.card Q) = 1 := by
      rw [walkProd_orbitWord_of_oneCycle φ (Function.surjInv hφ) (Function.surjInv_eq hφ) hker ℓ
        hcyc₀, hν]
      rfl
    refine hasHamiltonianCycle_of_odd_ladder φ hφ hker hp S ℓ ℓ' hℓ hcyc₀ m hm hodd α hα hαm r
      hrung hℓw hℓoff hℓ' ?_ h3
    rw [ladderValue_eq φ hker ℓ hcyc₀ m α hαm r hrung, h1, mul_one]
    exact hC
  · exact hasHamiltonianCycle_of_oneCycle φ hφ hker hp S (Function.surjInv hφ)
      (Function.surjInv_eq hφ) ℓ hℓ hcyc₀ hν h3

/-- **A parallel label at one vertex of a one-cycle labelling lifts** (the ladder with `m = 1`). -/
theorem hasHamiltonianCycle_of_parallel_label [Fintype G] [Fintype Q] [DecidableEq G]
    (φ : G →* Q) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime) (S : Set G)
    (ℓ : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc₀ : IsOneCycle (succMap φ ℓ)) (q : Q)
    (r : G) (hr : r ∈ S ∨ r⁻¹ ∈ S) (hφr : φ r = φ (ℓ q)) (hne : r ≠ ℓ q)
    (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  obtain ⟨a, -, ha⟩ := hcyc₀.exists_iterate q
  have hpos : 0 < Fintype.card Q := Fintype.card_pos
  have hw : ∀ i, (succMap φ ℓ)^[a + i * Fintype.card Q] 1 = q := by
    intro i
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      rw [show a + (i + 1) * Fintype.card Q = Fintype.card Q + (a + i * Fintype.card Q) by ring,
        Function.iterate_add_apply, ih]
      have hcl := hcyc₀.close
      rw [← ha, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hcl]
  refine hasHamiltonianCycle_of_odd_ladder φ hφ hker hp S ℓ (Function.update ℓ q r) hℓ hcyc₀ 1
    one_pos odd_one (fun i => a + i * Fintype.card Q) ?_ ?_ (fun _ => r) ?_ ?_ ?_ ?_ ?_ h3
  · intro i j hij
    have := Nat.mul_lt_mul_of_pos_right hij hpos
    change a + i * Fintype.card Q < a + j * Fintype.card Q
    omega
  · intro i
    ring
  · intro i
    rw [hw, hw, hφr]
  · intro i hi
    rw [hw, Function.update_self]
  · intro q' hq'
    have hq : q ≠ q' := fun h => hq' 0 one_pos ((hw 0).trans h)
    rw [Function.update_of_ne (Ne.symm hq)]
  · intro q'
    by_cases hq : q' = q
    · subst hq
      rw [Function.update_self]
      exact hr
    · rw [Function.update_of_ne hq]
      exact hℓ q'
  · simp only [walkProd_succ, walkProd_zero, one_mul]
    rw [hw]
    exact fun h => hne (mul_inv_eq_one.1 h)

end OddChords

end CayleyPGroupTimesTwo
