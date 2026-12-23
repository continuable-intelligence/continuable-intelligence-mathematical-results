import CayleyPGroupTimesTwo.ParallelLadder
import CayleyPGroupTimesTwo.LadderPair

set_option autoImplicit false

/-!
# The single odd ladder on one cycle (the one-cycle law at `c = 2`)

Step "c = 2 one-cycle law".

* `IsOneCycle.exists_iterate`, `IsOneCycle.surjective`: the orbit of `1` under a one-cycle map
  covers the set.
* **`isOneCycle_single_ladder`**: `f` one cycle, ladder vertices `w i = f^[α i] 1` with `α` strictly
  increasing and `α (i + m) = α i + |Q|`, `m` odd, `f'` equal to `f` off the ladder vertices,
  `f' (w i) = f (w (i + 1))`. Then `f'` is one cycle (the return map on the ladder vertices is
  `i ↦ i + 2 (mod m)`; `isOneCycle_of_return` with `c = 2`).
* **`hasHamiltonianCycle_of_odd_ladder`**: a Hamiltonian cycle `ℓ` of the quotient (one cycle,
  any voltage), an odd coherent ladder on it in cyclic order (ladder steps `w i → f (w (i + 1))`)
  with labels in `S ∪ S⁻¹` and ladder value `Π_i r i (ℓ (w (i + 1)))⁻¹ ≠ 1` ⟹
  `HasHamiltonianCycle (mulCayley S)`. The one-cycle hypothesis on the switched labelling
  of `hasHamiltonianCycle_of_ladder_pair` is discharged by `isOneCycle_single_ladder`.

Uniform in the set, the maps, `m` and the positions; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section SingleLadder

/-- The orbit of `1` under a one-cycle map covers the set. -/
theorem IsOneCycle.exists_iterate {Q : Type} [Group Q] [Fintype Q] {f : Q → Q}
    (hf : IsOneCycle f) (q : Q) : ∃ s, s < Fintype.card Q ∧ f^[s] 1 = q := by
  have hinj : Function.Injective (fun i : Fin (Fintype.card Q) => f^[i.val] 1) := by
    intro i j h
    exact Fin.ext (hf.inj i.val j.val i.isLt j.isLt h)
  have hbij : Function.Bijective (fun i : Fin (Fintype.card Q) => f^[i.val] 1) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, Fintype.card_fin _⟩
  obtain ⟨i, hi⟩ := hbij.2 q
  exact ⟨i.val, i.isLt, hi⟩

/-- A one-cycle map is surjective. -/
theorem IsOneCycle.surjective {Q : Type} [Group Q] [Fintype Q] {f : Q → Q}
    (hf : IsOneCycle f) : Function.Surjective f := by
  intro q
  obtain ⟨s, -, rfl⟩ := hf.exists_iterate q
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card Q = c + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  refine ⟨f^[s + c] 1, ?_⟩
  rw [← Function.iterate_succ_apply' f (s + c) 1]
  change f^[s + (c + 1)] 1 = f^[s] 1
  rw [← hc, Function.iterate_add_apply, hf.close]

/-- **One-cycle law of a single odd coherent ladder** (`c = 2`). -/
theorem isOneCycle_single_ladder {Q : Type} [Group Q] [Fintype Q] (f f' : Q → Q)
    (hf : IsOneCycle f) (m : ℕ) (hm : 0 < m) (hodd : Odd m) (α : ℕ → ℕ) (hα : StrictMono α)
    (hαm : ∀ i, α (i + m) = α i + Fintype.card Q)
    (hoff : ∀ q, (∀ i, i < m → f^[α i] 1 ≠ q) → f' q = f q)
    (hsw : ∀ i, i < m → f' (f^[α i] 1) = f (f^[α (i + 1)] 1)) :
    IsOneCycle f' := by
  have hfs : Function.Surjective f := hf.surjective
  have hfi : Function.Injective f := Finite.injective_iff_surjective.2 hfs
  have hper : ∀ i, f^[α (i + m)] 1 = f^[α i] 1 := by
    intro i
    rw [hαm, Function.iterate_add_apply, hf.close]
  have hαm0 : α m = α 0 + Fintype.card Q := by simpa using hαm 0
  refine isOneCycle_of_return f f' hfs m 2 hm (Nat.coprime_two_left.2 hodd)
    (fun i => f^[α i] 1) hper hoff hsw ?_ ?_
  · intro q
    obtain ⟨s, hs, rfl⟩ := hf.exists_iterate q
    refine ⟨α 0 + (Fintype.card Q - s), 0, hm, ?_⟩
    rw [← Function.iterate_add_apply,
      show α 0 + (Fintype.card Q - s) + s = α 0 + Fintype.card Q by omega,
      Function.iterate_add_apply, hf.close]
  · intro i hi
    have hlt := hα (show i + 1 < i + 2 by omega)
    refine ⟨α (i + 2) - α (i + 1), by omega, ?_, ?_⟩
    · rw [← Function.iterate_add_apply]
      congr 1
      omega
    · intro e he1 he2 j hj
      by_cases hi2 : i + 2 ≤ m
      · rw [← Function.iterate_add_apply]
        exact window_ne f hfi 1 (Fintype.card Q) m α hf.inj hα hαm0 (t := i + 1) hi2
          (by omega) (by rw [show i + 1 + 1 = i + 2 by omega]; omega) hj
      · have h1 : α (i + 2) = α 1 + Fintype.card Q := by
          rw [show i + 2 = 1 + m by omega, hαm]
        have h2 : α (i + 1) = α 0 + Fintype.card Q := by
          rw [show i + 1 = 0 + m by omega, hαm]
        rw [show i + 1 = 0 + m by omega, hper 0, ← Function.iterate_add_apply]
        exact window_ne f hfi 1 (Fintype.card Q) m α hf.inj hα hαm0 (t := 0) (by omega)
          (by omega) (by rw [zero_add]; omega) hj

/-- **An odd coherent ladder on one Hamiltonian cycle of the quotient lifts.** -/
theorem hasHamiltonianCycle_of_odd_ladder {G Q : Type} [Group G] [Group Q] [Fintype G]
    [Fintype Q] [DecidableEq G] (φ : G →* Q) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime) (S : Set G)
    (ℓ ℓ' : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc₀ : IsOneCycle (succMap φ ℓ))
    (m : ℕ) (hm : 0 < m) (hodd : Odd m) (α : ℕ → ℕ) (hα : StrictMono α)
    (hαm : ∀ i, α (i + m) = α i + Fintype.card Q) (r : ℕ → G)
    (hrung : ∀ i, (succMap φ ℓ)^[α i] 1 * φ (r i) =
      (succMap φ ℓ)^[α (i + 1)] 1 * φ (ℓ ((succMap φ ℓ)^[α (i + 1)] 1)))
    (hℓw : ∀ i, i < m → ℓ' ((succMap φ ℓ)^[α i] 1) = r i)
    (hℓoff : ∀ q, (∀ i, i < m → (succMap φ ℓ)^[α i] 1 ≠ q) → ℓ' q = ℓ q)
    (hℓ' : ∀ q, ℓ' q ∈ S ∨ (ℓ' q)⁻¹ ∈ S)
    (hZ : walkProd (fun i => r i * (ℓ ((succMap φ ℓ)^[α (i + 1)] 1))⁻¹) m ≠ 1)
    (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  have hfs : Function.Surjective (succMap φ ℓ) := hcyc₀.surjective
  have hfi : Function.Injective (succMap φ ℓ) := Finite.injective_iff_surjective.2 hfs
  have hper : ∀ i, (succMap φ ℓ)^[α (i + m)] 1 = (succMap φ ℓ)^[α i] 1 := by
    intro i
    rw [hαm, Function.iterate_add_apply, hcyc₀.close]
  have hwinj : ∀ i j, i < m → j < m →
      (succMap φ ℓ)^[α i] 1 = (succMap φ ℓ)^[α j] 1 → i = j := by
    intro i j hi hj h
    have hαm0 : α m = α 0 + Fintype.card Q := by simpa using hαm 0
    have h0i := hα.monotone (Nat.zero_le i)
    have h0j := hα.monotone (Nat.zero_le j)
    have him := hα hi
    have hjm := hα hj
    exact hα.injective (pos_eq_of_window _ hfi 1 (Fintype.card Q) (α 0) (α i) (α j) hcyc₀.inj
      h0i (by omega) h0j (by omega) h)
  have hcyc : IsOneCycle (succMap φ ℓ') := by
    refine isOneCycle_single_ladder (succMap φ ℓ) (succMap φ ℓ') hcyc₀ m hm hodd α hα hαm ?_ ?_
    · intro q hq
      simp only [succMap]
      rw [hℓoff q hq]
    · intro i hi
      simp only [succMap] at hrung ⊢
      rw [hℓw i hi]
      exact hrung i
  exact hasHamiltonianCycle_of_ladder_pair φ hφ hker hp S (Function.surjInv hφ)
    (Function.surjInv_eq hφ) ℓ ℓ' hℓ hcyc₀ m (fun i => (succMap φ ℓ)^[α i] 1) r hper hwinj hrung
    hℓw hℓoff hℓ' hcyc hZ h3

end SingleLadder

end CayleyPGroupTimesTwo
