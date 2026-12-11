import Mathlib

set_option autoImplicit false

/-!
# Cascades

A cascade of `L` layers reads a word of maps `Fin r → Fin r`; the states of a layer are vectors,
moved by linear maps; the map of layer `ℓ` at position `i` is determined by the letter at `i`
and by the states of the lower layers before `i`. Words are functions of all positions; only the
positions below the length are read.
-/

namespace SsmOneFamilyExplicit

/-- A map of `[r]`. -/
abbrev Letter (r : ℕ) : Type := Fin r → Fin r

/-- The composition of the letters at the positions `s, …, s + k - 1`. -/
def act {r : ℕ} (w : ℕ → Letter r) (s : ℕ) : ℕ → Letter r
  | 0 => id
  | k + 1 => w (s + k) ∘ act w s k

theorem act_add {r : ℕ} (w : ℕ → Letter r) (s k l : ℕ) :
    act w s (k + l) = act w (s + k) l ∘ act w s k := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← add_assoc, act, ih, act, add_assoc]; rfl

theorem act_congr {r : ℕ} {w w' : ℕ → Letter r} {s k : ℕ}
    (h : ∀ i, s ≤ i → i < s + k → w i = w' i) : act w s k = act w' s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [act, act, ih fun i h1 h2 => h i h1 (by omega), h (s + k) (by omega) (by omega)]

theorem act_id {r : ℕ} {w : ℕ → Letter r} {s k : ℕ} (h : ∀ i, s ≤ i → i < s + k → w i = id) :
    act w s k = id := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [act, ih fun i h1 h2 => h i h1 (by omega), h (s + k) (by omega) (by omega)]
    rfl

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The product of the maps at the positions `s, …, s + k - 1`. -/
def prod (f : ℕ → E →ₗ[ℝ] E) (s : ℕ) : ℕ → E →ₗ[ℝ] E
  | 0 => LinearMap.id
  | k + 1 => f (s + k) ∘ₗ prod f s k

theorem prod_add (f : ℕ → E →ₗ[ℝ] E) (s k l : ℕ) :
    prod f s (k + l) = prod f (s + k) l ∘ₗ prod f s k := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← add_assoc, prod, ih, prod, add_assoc]; rfl

theorem prod_congr {f f' : ℕ → E →ₗ[ℝ] E} {s k : ℕ} (h : ∀ i, s ≤ i → i < s + k → f i = f' i) :
    prod f s k = prod f' s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prod, prod, ih fun i h1 h2 => h i h1 (by omega), h (s + k) (by omega) (by omega)]

/-- The states `σ ℓ w i` before position `i` and the maps `m ℓ w i` at position `i` of a cascade
with `L` layers on words of length `K`. -/
structure IsCascade {r : ℕ} (L K : ℕ) (σ : ℕ → (ℕ → Letter r) → ℕ → E)
    (m : ℕ → (ℕ → Letter r) → ℕ → E →ₗ[ℝ] E) : Prop where
  init : ∀ ℓ < L, ∀ w w', σ ℓ w 0 = σ ℓ w' 0
  next : ∀ ℓ < L, ∀ w, ∀ i < K, σ ℓ w (i + 1) = m ℓ w i (σ ℓ w i)
  dep : ∀ ℓ < L, ∀ w w', ∀ i < K, w i = w' i → (∀ ℓ' < ℓ, σ ℓ' w i = σ ℓ' w' i) →
    m ℓ w i = m ℓ w' i

variable {r L K : ℕ} {σ : ℕ → (ℕ → Letter r) → ℕ → E} {m : ℕ → (ℕ → Letter r) → ℕ → E →ₗ[ℝ] E}

theorem IsCascade.state_add (C : IsCascade L K σ m) {ℓ : ℕ} (hℓ : ℓ < L) (w : ℕ → Letter r)
    (s k : ℕ) (hk : s + k ≤ K) : σ ℓ w (s + k) = prod (m ℓ w) s k (σ ℓ w s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← add_assoc, C.next ℓ hℓ w (s + k) (by omega), ih (by omega)]; rfl

/-- Two words with the same letters on an interval and the same entering states of the layers
below `n` have the same states of these layers on the interval. -/
theorem IsCascade.state_congr (C : IsCascade L K σ m) {w w' : ℕ → Letter r} {s k n : ℕ}
    (hn : n ≤ L) (hk : s + k ≤ K) (hw : ∀ i, s ≤ i → i < s + k → w i = w' i)
    (h : ∀ ℓ < n, σ ℓ w s = σ ℓ w' s) : ∀ j ≤ k, ∀ ℓ < n, σ ℓ w (s + j) = σ ℓ w' (s + j) := by
  intro j
  induction j with
  | zero => exact fun _ => h
  | succ j ih =>
    intro hj ℓ hℓ
    have ih' := ih (by omega)
    rw [← add_assoc, C.next ℓ (by omega) w _ (by omega), C.next ℓ (by omega) w' _ (by omega),
      ih' ℓ hℓ, C.dep ℓ (by omega) w w' (s + j) (by omega) (hw _ (by omega) (by omega))
        fun ℓ' h' => ih' ℓ' (by omega)]

theorem IsCascade.prod_congr (C : IsCascade L K σ m) {w w' : ℕ → Letter r} {s k ℓ : ℕ}
    (hℓ : ℓ < L) (hk : s + k ≤ K) (hw : ∀ i, s ≤ i → i < s + k → w i = w' i)
    (h : ∀ ℓ' < ℓ, σ ℓ' w s = σ ℓ' w' s) : prod (m ℓ w) s k = prod (m ℓ w') s k := by
  refine SsmOneFamilyExplicit.prod_congr fun i h1 h2 => ?_
  have := C.state_congr (n := ℓ) (by omega) hk hw h (i - s) (by omega)
  rw [show s + (i - s) = i by omega] at this
  exact C.dep ℓ hℓ w w' i (by omega) (hw i h1 h2) this

end

end SsmOneFamilyExplicit
