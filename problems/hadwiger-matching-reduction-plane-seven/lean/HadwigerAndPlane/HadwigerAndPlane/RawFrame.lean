import Mathlib

set_option autoImplicit false

/-!
# The raw frame law and its nonemptiness

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: subsection "Raw vertices" (Section 2), the raw frame law eq:raw-frame-law
and the explicit frame showing that the frame set is nonempty once `N ≥ 2(d + h)`. Definitions and
proofs are ours, from mathlib alone; the Lean code of the claim is not used.

* `IsRawFrame E P Q X Y`: eq:raw-frame-law at one component: `[P, X]` and `[Q, Y]` injective,
  `Pᵀ Q = E`, `Xᵀ Q = 0`, `Pᵀ Y = 0` (no condition on `Xᵀ Y`).
* `rawFrame_nonempty`: for every ring `F`, every `E` and `2(d + h) ≤ N` a raw frame exists: plus
  columns the first `d + h` unit vectors, minus columns carrying the Gram `blockdiag(E, 0)` on the
  first `d + h` coordinates plus distinct unit vectors at the coordinates `d + h + j`.

`rawFrame_nonempty` is the satisfiability witness of the frame law.
-/

namespace HadwigerAndPlane

open Matrix

section RawFrame

variable {F : Type*} [CommRing F] {d h N : ℕ}

/-- eq:raw-frame-law at one component (Section 2). -/
structure IsRawFrame (E : Matrix (Fin d) (Fin d) F) (P Q : Matrix (Fin N) (Fin d) F)
    (X Y : Matrix (Fin N) (Fin h) F) : Prop where
  plus_inj : Function.Injective fun uv : (Fin d → F) × (Fin h → F) => P *ᵥ uv.1 + X *ᵥ uv.2
  minus_inj : Function.Injective fun uv : (Fin d → F) × (Fin h → F) => Q *ᵥ uv.1 + Y *ᵥ uv.2
  gram : Pᵀ * Q = E
  chan_left : Xᵀ * Q = 0
  chan_right : Pᵀ * Y = 0

/-- Reading one coordinate through a unit-vector column. -/
theorem sum_unit_mul {n : ℕ} (m : ℕ) (hm : m < n) (f : Fin n → F) :
    ∑ i : Fin n, (if (i : ℕ) = m then (1 : F) else 0) * f i = f ⟨m, hm⟩ := by
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro i _ hi
    have : (i : ℕ) ≠ m := fun h' => hi (Fin.ext h')
    simp [this]
  · simp

/-- The raw frame set is nonempty once `2(d + h) ≤ N` (Section 2). -/
theorem rawFrame_nonempty (E : Matrix (Fin d) (Fin d) F) (hN : 2 * (d + h) ≤ N) :
    ∃ (P Q : Matrix (Fin N) (Fin d) F) (X Y : Matrix (Fin N) (Fin h) F), IsRawFrame E P Q X Y := by
  let P : Matrix (Fin N) (Fin d) F := fun i a => if (i : ℕ) = (a : ℕ) then 1 else 0
  let X : Matrix (Fin N) (Fin h) F := fun i b => if (i : ℕ) = d + b then 1 else 0
  let Q : Matrix (Fin N) (Fin d) F := fun i a =>
    (if hi : (i : ℕ) < d then E ⟨i, hi⟩ a else 0) + if (i : ℕ) = d + h + a then 1 else 0
  let Y : Matrix (Fin N) (Fin h) F := fun i b => if (i : ℕ) = 2 * d + h + b then 1 else 0
  -- coordinates read by the unit columns
  have hP : ∀ (u : Fin d → F) (i : Fin N), (P *ᵥ u) i =
      ∑ a : Fin d, (if (i : ℕ) = (a : ℕ) then 1 else 0) * u a :=
    fun _ _ => rfl
  have hX : ∀ (v : Fin h → F) (i : Fin N), (X *ᵥ v) i =
      ∑ b : Fin h, (if (i : ℕ) = d + b then 1 else 0) * v b := fun _ _ => rfl
  have hY : ∀ (v : Fin h → F) (i : Fin N), (Y *ᵥ v) i =
      ∑ b : Fin h, (if (i : ℕ) = 2 * d + h + b then 1 else 0) * v b := fun _ _ => rfl
  have hQ : ∀ (u : Fin d → F) (i : Fin N), (Q *ᵥ u) i =
      ∑ a : Fin d, ((if hi : (i : ℕ) < d then E ⟨i, hi⟩ a else 0) +
        if (i : ℕ) = d + h + a then 1 else 0) * u a := fun _ _ => rfl
  have zero_of : ∀ {n : ℕ} (c : Fin n → ℕ) (m : ℕ), (∀ j, c j ≠ m) → ∀ g : Fin n → F,
      ∑ j, (if m = c j then (1 : F) else 0) * g j = 0 := by
    intro n c m hc g
    exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm (hc j)]
  have one_of : ∀ {n : ℕ} (j₀ : Fin n) (c : Fin n → ℕ) (hc : Function.Injective c) (g : Fin n → F),
      ∑ j, (if c j₀ = c j then (1 : F) else 0) * g j = g j₀ := by
    intro n j₀ c hc g
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      have hne : c j₀ ≠ c j := fun h' => hj (hc h').symm
      simp [hne]
    · simp
  have injv : Function.Injective fun j : Fin d => (j : ℕ) := Fin.val_injective
  refine ⟨P, Q, X, Y, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨u, v⟩ ⟨u', v'⟩ huv
    have hrow := congrFun huv
    simp only [Pi.add_apply] at hrow
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · have := hrow ⟨a, by omega⟩
      simp only [hP, hX] at this
      rwa [one_of a (fun j => (j : ℕ)) injv, one_of a (fun j => (j : ℕ)) injv,
        zero_of (fun b => d + (b : ℕ)) a (fun b => by omega),
        zero_of (fun b => d + (b : ℕ)) a (fun b => by omega), add_zero, add_zero] at this
    · have := hrow ⟨d + b, by omega⟩
      simp only [hP, hX] at this
      rwa [zero_of (fun j => (j : ℕ)) (d + b) (fun j => by omega),
        zero_of (fun j => (j : ℕ)) (d + b) (fun j => by omega),
        one_of b (fun b => d + (b : ℕ)) (fun x y hxy => Fin.ext (by simpa using hxy)),
        one_of b (fun b => d + (b : ℕ)) (fun x y hxy => Fin.ext (by simpa using hxy)),
        zero_add, zero_add] at this
  · rintro ⟨u, v⟩ ⟨u', v'⟩ huv
    have hrow := congrFun huv
    simp only [Pi.add_apply] at hrow
    have hQrow : ∀ (m : ℕ) (hm : m < N), ¬ m < d → ∀ w : Fin d → F,
        (Q *ᵥ w) ⟨m, hm⟩ = ∑ a : Fin d, (if m = d + h + (a : ℕ) then 1 else 0) * w a := by
      intro m hm hmd w
      rw [hQ]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [hmd]
    have injQ : Function.Injective fun j : Fin d => d + h + (j : ℕ) :=
      fun x y hxy => Fin.ext (by simpa using hxy)
    have injY : Function.Injective fun j : Fin h => 2 * d + h + (j : ℕ) :=
      fun x y hxy => Fin.ext (by simpa using hxy)
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · have := hrow ⟨d + h + a, by omega⟩
      rw [hQrow _ _ (by omega), hQrow _ _ (by omega), hY, hY] at this
      simp only at this
      rwa [one_of a (fun j : Fin d => d + h + (j : ℕ)) injQ,
        one_of a (fun j : Fin d => d + h + (j : ℕ)) injQ,
        zero_of (fun b : Fin h => 2 * d + h + (b : ℕ)) (d + h + a) (fun b => by omega),
        zero_of (fun b : Fin h => 2 * d + h + (b : ℕ)) (d + h + a) (fun b => by omega),
        add_zero, add_zero] at this
    · have := hrow ⟨2 * d + h + b, by omega⟩
      rw [hQrow _ _ (by omega), hQrow _ _ (by omega), hY, hY] at this
      simp only at this
      rwa [zero_of (fun j : Fin d => d + h + (j : ℕ)) (2 * d + h + b) (fun j => by omega),
        zero_of (fun j : Fin d => d + h + (j : ℕ)) (2 * d + h + b) (fun j => by omega),
        one_of b (fun j : Fin h => 2 * d + h + (j : ℕ)) injY,
        one_of b (fun j : Fin h => 2 * d + h + (j : ℕ)) injY, zero_add, zero_add] at this
  · ext a a'
    change ∑ i : Fin N, (if (i : ℕ) = (a : ℕ) then (1 : F) else 0) * Q i a' = E a a'
    rw [sum_unit_mul (a : ℕ) (by omega) (fun i => Q i a')]
    have h1 : (a : ℕ) < d := a.2
    have h2 : (a : ℕ) ≠ d + h + a' := by omega
    simp [Q, h1, h2]
  · ext b a'
    change ∑ i : Fin N, (if (i : ℕ) = d + (b : ℕ) then (1 : F) else 0) * Q i a' = 0
    rw [sum_unit_mul (d + (b : ℕ)) (by omega) (fun i => Q i a')]
    have h1 : ¬ d + (b : ℕ) < d := by omega
    have h2 : d + (b : ℕ) ≠ d + h + a' := by omega
    simp [Q, h1, h2]
  · ext a b
    change ∑ i : Fin N, (if (i : ℕ) = (a : ℕ) then (1 : F) else 0) * Y i b = 0
    rw [sum_unit_mul (a : ℕ) (by omega) (fun i => Y i b)]
    have h2 : (a : ℕ) ≠ 2 * d + h + b := by omega
    simp [Y, h2]

end RawFrame

end HadwigerAndPlane
