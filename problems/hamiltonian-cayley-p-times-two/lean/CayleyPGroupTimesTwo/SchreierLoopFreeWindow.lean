import CayleyPGroupTimesTwo.RemainderLift

set_option autoImplicit false

/-!
# The window law at a loop-free central level

At the bottom step of a central series
(`K = N ≤ Z(P)` of order `p`, `H = 1`) a word `t` of `p` passes is, pass by pass, a lift
of a Hamiltonian word of the quotient `Q = (P/N) × C2` with switch sets `U_j`. This module shows
that no such pass, and more generally no closed Hamiltonian window of the quotient, can occur in
a Hamiltonian word of `P × C2` when `(P, S)` has no central lift.

* `lf_walkProd_add`, `lf_walkProd_congr`, `lfWindow`, `lfWindow_walkProd`: the window word
  `t (a + j % m)` and its prefix products.
* **`lf_window_closed`**: `¬ LiftWordAt φ S` and a window of length `|Q|` of
  `t` whose image is a closed Hamiltonian walk of the quotient ⟹ the window's product is `1`.
* `lf_card_lt`: `|Q| < |G|` for a surjection with kernel of prime order.
* **`lf_not_dist_of_window`**, **`lf_hamWord_no_window`**: a word with distinct prefixes
  has no such window inside its range; a periodic Hamiltonian label word has none at any start.
* **`lf_passes_void`**, **`lf_not_window_of_not_centralLift`**: in `P × C2` with
  `¬ CentralLift P S` (a clause of `NoLiftRemainder`), the p-pass form is void for every
  choice of the switch sets, and no Hamiltonian word has a closed Hamiltonian window at any
  central kernel of prime order.

Uniform in the groups, the sets and the words; no enumeration.
-/

namespace CayleyPGroupTimesTwo

section Window

variable {G Q : Type} [Group G] [Group Q]

/-- Prefix products of a shifted word: `walkProd t (a + n) = walkProd t a * walkProd t' n` with
`t' j = t (a + j)`. -/
theorem lf_walkProd_add (t : ℕ → G) (a n : ℕ) :
    walkProd t (a + n) = walkProd t a * walkProd (fun j => t (a + j)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, walkProd_succ, ih, walkProd_succ, mul_assoc]

/-- Two words that agree below `n` have the same prefix product at `n`. -/
theorem lf_walkProd_congr (u v : ℕ → G) (n : ℕ) (h : ∀ j, j < n → u j = v j) :
    walkProd u n = walkProd v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walkProd_succ, walkProd_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

/-- The window word of length `m` at `a`, repeated: `j ↦ t (a + j % m)`. -/
def lfWindow (t : ℕ → G) (a m : ℕ) : ℕ → G := fun j => t (a + j % m)

/-- Prefix products of the window word inside one period. -/
theorem lfWindow_walkProd (t : ℕ → G) (a m i : ℕ) (hi : i ≤ m) :
    walkProd (lfWindow t a m) i = (walkProd t a)⁻¹ * walkProd t (a + i) := by
  rw [lf_walkProd_add t a i, inv_mul_cancel_left]
  apply lf_walkProd_congr
  intro j hj
  simp only [lfWindow]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- **The window law.** Without a lift word at `φ`, every window of length `|Q|` whose
image is a closed Hamiltonian walk of `Q` has product `1`. -/
theorem lf_window_closed [Fintype Q] (φ : G →* Q) (S : Set G) (hL : ¬ LiftWordAt φ S)
    (t : ℕ → G) (a : ℕ)
    (hS : ∀ j, j < Fintype.card Q → t (a + j) ∈ S ∨ (t (a + j))⁻¹ ∈ S)
    (hinj : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      φ (walkProd t (a + i)) = φ (walkProd t (a + j)) → i = j)
    (hcl : φ (walkProd t (a + Fintype.card Q)) = φ (walkProd t a)) :
    walkProd t (a + Fintype.card Q) = walkProd t a := by
  by_contra hne
  apply hL
  refine ⟨lfWindow t a (Fintype.card Q), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [lfWindow]
    rw [Nat.mod_eq_of_lt hi]
    exact hS i hi
  · intro i
    simp only [lfWindow, Nat.add_mod_right]
  · intro i j hi hj h
    rw [lfWindow_walkProd t a _ i hi.le, lfWindow_walkProd t a _ j hj.le, map_mul, map_mul] at h
    exact hinj i j hi hj (mul_left_cancel h)
  · rw [lfWindow_walkProd t a _ _ le_rfl, map_mul, hcl, map_inv, inv_mul_cancel]
  · rw [lfWindow_walkProd t a _ _ le_rfl]
    intro h
    rw [inv_mul_eq_one] at h
    exact hne h.symm

/-- `|Q| < |G|` for a surjection whose kernel has prime order. -/
theorem lf_card_lt [Fintype G] [Fintype Q] (φ : G →* Q) (hφ : Function.Surjective φ)
    (hp : (Nat.card φ.ker).Prime) : Fintype.card Q < Fintype.card G := by
  rw [card_eq_card_mul_card_ker φ hφ]
  have h2 := hp.two_le
  have h0 : 0 < Fintype.card Q := Fintype.card_pos
  nlinarith

/-- **Linear form.** A word whose prefixes below `N` are distinct has no closed Hamiltonian
window of the quotient ending below `N`, when `φ` has no lift word. -/
theorem lf_not_dist_of_window [Fintype Q] (φ : G →* Q) (S : Set G) (hL : ¬ LiftWordAt φ S)
    (t : ℕ → G) (N a : ℕ)
    (hdist : ∀ i j, i < N → j < N → walkProd t i = walkProd t j → i = j)
    (haN : a + Fintype.card Q < N)
    (hS : ∀ j, j < Fintype.card Q → t (a + j) ∈ S ∨ (t (a + j))⁻¹ ∈ S)
    (hinj : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      φ (walkProd t (a + i)) = φ (walkProd t (a + j)) → i = j)
    (hcl : φ (walkProd t (a + Fintype.card Q)) = φ (walkProd t a)) : False := by
  have h := lf_window_closed φ S hL t a hS hinj hcl
  have h0 : 0 < Fintype.card Q := Fintype.card_pos
  have := hdist _ _ haN (by omega) h
  omega

/-- **Cyclic form.** A `|G|`-periodic Hamiltonian label word has no closed Hamiltonian
window of the quotient at any start `a < |G|`, when `φ` has no lift word and `ker φ` has prime
order. -/
theorem lf_hamWord_no_window [Fintype G] [Fintype Q] (φ : G →* Q) (hφ : Function.Surjective φ)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (hL : ¬ LiftWordAt φ S) (t : ℕ → G)
    (ht : IsHamWord S t) (hper : ∀ i, t (i + Fintype.card G) = t i) (a : ℕ)
    (ha : a < Fintype.card G)
    (hS : ∀ j, j < Fintype.card Q → t (a + j) ∈ S ∨ (t (a + j))⁻¹ ∈ S)
    (hinj : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      φ (walkProd t (a + i)) = φ (walkProd t (a + j)) → i = j)
    (hcl : φ (walkProd t (a + Fintype.card Q)) = φ (walkProd t a)) : False := by
  have hmN := lf_card_lt φ hφ hp
  have hm0 : 0 < Fintype.card Q := Fintype.card_pos
  have h := lf_window_closed φ S hL t a hS hinj hcl
  by_cases hlt : a + Fintype.card Q < Fintype.card G
  · have := ht.inj _ _ hlt ha h
    omega
  · obtain ⟨b, hb⟩ : ∃ b, a + Fintype.card Q = Fintype.card G + b :=
      ⟨a + Fintype.card Q - Fintype.card G, by omega⟩
    have hwrap : walkProd t (Fintype.card G + b) = walkProd t b := by
      rw [walkProd_add_period t _ hper, ht.close, one_mul]
    rw [hb, hwrap] at h
    have := ht.inj _ _ (by omega) ha h
    omega

end Window

section Central

variable {P : Type} [Group P] [Fintype P]

/-- **The p-pass form is void without a central lift.** In `P × C2` with
`¬ CentralLift P S`, at a surjection `φ` with central kernel of prime order: a word whose first
`|Q|` letters lift a Hamiltonian word of `Q` (the first pass, for any switch set) never has
distinct prefixes below `|P × C2|`. -/
theorem lf_passes_void (S : Set (P × C2)) (hL : ¬ CentralLift P S) {Q : Type} [Group Q]
    [Fintype Q] (φ : P × C2 →* Q) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center (P × C2)) (hp : (Nat.card φ.ker).Prime) (t : ℕ → P × C2)
    (hdist : ∀ i j, i < Fintype.card (P × C2) → j < Fintype.card (P × C2) →
      walkProd t i = walkProd t j → i = j)
    (hS : ∀ j, j < Fintype.card Q → t j ∈ S ∨ (t j)⁻¹ ∈ S)
    (hinj : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      φ (walkProd t i) = φ (walkProd t j) → i = j)
    (hcl : φ (walkProd t (Fintype.card Q)) = 1) : False := by
  have hL' : ¬ LiftWordAt φ S := fun h => hL ⟨Q, inferInstance, inferInstance, φ, hφ, hker, hp, h⟩
  refine lf_not_dist_of_window φ S hL' t (Fintype.card (P × C2)) 0 hdist
    (by simpa using lf_card_lt φ hφ hp) (by simpa using hS) (by simpa using hinj) ?_
  simpa using hcl

/-- **No closed Hamiltonian window without a central lift.** Every `|P × C2|`-periodic Hamiltonian
label word of `mulCayley S`, read at any start, has no window of length `|Q|` lifting a
Hamiltonian word of `Q`, for every surjection with central kernel of prime order. -/
theorem lf_not_window_of_not_centralLift (S : Set (P × C2)) (hL : ¬ CentralLift P S)
    {Q : Type} [Group Q] [Fintype Q] (φ : P × C2 →* Q) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center (P × C2)) (hp : (Nat.card φ.ker).Prime) (t : ℕ → P × C2)
    (ht : IsHamWord S t) (hper : ∀ i, t (i + Fintype.card (P × C2)) = t i) (a : ℕ)
    (ha : a < Fintype.card (P × C2))
    (hS : ∀ j, j < Fintype.card Q → t (a + j) ∈ S ∨ (t (a + j))⁻¹ ∈ S)
    (hinj : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      φ (walkProd t (a + i)) = φ (walkProd t (a + j)) → i = j)
    (hcl : φ (walkProd t (a + Fintype.card Q)) = φ (walkProd t a)) : False :=
  lf_hamWord_no_window φ hφ hp S
    (fun h => hL ⟨Q, inferInstance, inferInstance, φ, hφ, hker, hp, h⟩) t ht hper a ha hS hinj hcl

end Central

end CayleyPGroupTimesTwo
