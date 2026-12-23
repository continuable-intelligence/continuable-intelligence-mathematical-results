import CayleyPGroupTimesTwo.Collision

set_option autoImplicit false

/-!
# The four configurations of `CollisionRemainder` are central lifts

Every configuration excluded by
`CollisionRemainder` (`CutSquareConfig`, `TwoCosetPlusConfig`, `ParallelLadderConfig`,
`CollisionConfig`) is consumed in the kernel only through the Factor Group Lemma over a central
kernel of prime order. This module states that common form and proves that each configuration
produces it.

* `LiftWordAt φ S`: a `|Q|`-periodic word with labels in `S ∪ S⁻¹`, injective image on one
  period, closing in `Q`, with period product `≠ 1` (the hypotheses of `factor_group_lemma`).
* `hasHamiltonianCycle_of_liftWordAt`, `liftWordAt_of_oneCycle` (a one-cycle labelling with
  voltage `≠ 1` is a lift word).
* **`liftWordAt_of_parallel_ladder`**, `CentralLift P S` (a lift word at some surjection of
  `P × C2` with central kernel of prime order), `hasHamiltonianCycle_of_centralLift`,
  **`centralLift_of_parallelLadderConfig`**.

Uniform in the groups, the sets and the words; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section Lift

variable {G Q : Type} [Group G] [Group Q]

/-- **A lift word at `φ`**: the hypotheses of `factor_group_lemma` with period product `≠ 1`. -/
def LiftWordAt [Fintype Q] (φ : G →* Q) (S : Set G) : Prop :=
  ∃ t : ℕ → G, (∀ i, i < Fintype.card Q → t i ∈ S ∨ (t i)⁻¹ ∈ S) ∧
    (∀ i, t (i + Fintype.card Q) = t i) ∧
    (∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      φ (walkProd t i) = φ (walkProd t j) → i = j) ∧
    φ (walkProd t (Fintype.card Q)) = 1 ∧ walkProd t (Fintype.card Q) ≠ 1

/-- A lift word over a kernel of prime order gives a Hamiltonian cycle (Factor Group Lemma). -/
theorem hasHamiltonianCycle_of_liftWordAt [Fintype G] [Fintype Q] [DecidableEq G] (φ : G →* Q)
    (hφ : Function.Surjective φ) (hp : (Nat.card φ.ker).Prime) (S : Set G)
    (h : LiftWordAt φ S) (h3 : 3 ≤ Fintype.card G) : HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨t, hS, hper, hinj, hclose, hne⟩ := h
  exact factor_group_lemma_hasHamiltonianCycle φ hφ S t hS hper hinj hclose
    (orderOf_eq_card_ker_of_ne_one φ hp hclose hne) h3

/-- A one-cycle labelling with voltage `≠ 1` gives a lift word (its orbit word from `1`). -/
theorem liftWordAt_of_oneCycle [Fintype Q] (φ : G →* Q) (hker : φ.ker ≤ Subgroup.center G)
    (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q) (ℓ : Q → G)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ))
    (hν : factorVolt φ s hs hker ℓ ≠ 1) : LiftWordAt φ S := by
  have himg : ∀ i, φ (walkProd (orbitWord φ ℓ 1) i) = (succMap φ ℓ)^[i] 1 := by
    intro i
    have h := map_walkProd_orbitWord φ ℓ 1 i
    rwa [one_mul] at h
  refine ⟨orbitWord φ ℓ 1, fun i _ => hℓ _, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [orbitWord]
    rw [Function.iterate_add_apply, hcyc.close]
  · intro i j hi hj hij
    rw [himg, himg] at hij
    exact hcyc.inj i j hi hj hij
  · rw [himg, hcyc.close]
  · rw [walkProd_orbitWord_of_oneCycle φ s hs hker ℓ hcyc]
    intro h
    exact hν (Subtype.ext h)

/-- **The parallel ladder ends in a lift word** (the proof of
`hasHamiltonianCycle_of_parallel_ladder` stopped before the Factor Group Lemma). -/
theorem liftWordAt_of_parallel_ladder [Fintype Q]
    (φ : G →* Q) (hker : φ.ker ≤ Subgroup.center G) (S : Set G) (s : Q → G)
    (hs : ∀ q, φ (s q) = q)
    (x y : Q) (u v : ℕ → G) (k : ℕ)
    (hinju : ∀ i j, i < k → j < k → wordVert φ x u i = wordVert φ x u j → i = j)
    (hinjv : ∀ i j, i < k → j < k → wordVert φ y v i = wordVert φ y v j → i = j)
    (hdisj : ∀ i j, i < k → j < k → wordVert φ x u i ≠ wordVert φ y v j)
    (hcu : φ (walkProd u k) = 1) (hcv : φ (walkProd v k) = 1)
    (hcard : k + k = Fintype.card Q)
    (n : ℕ) (hn : 1 ≤ n) (h3 : ¬ 3 ∣ n) (α β : ℕ → ℕ) (hα : StrictMono α) (hβ : StrictMono β)
    (hαn : ∀ j, α (j + n) = α j + k) (hβn : ∀ j, β (j + n) = β j + k)
    (ℓ ℓ' : Q → G) (hℓ : ℓ = labelOfTwo φ x y u v k k) (r : ℕ → G)
    (hrung : ∀ i, parW (succMap φ ℓ) x y α β i * φ (r i) =
      succMap φ ℓ (parW (succMap φ ℓ) x y α β (i + 1)))
    (hℓw : ∀ i, i < 2 * n → ℓ' (parW (succMap φ ℓ) x y α β i) = r i)
    (hℓoff : ∀ q, (∀ i, i < 2 * n → parW (succMap φ ℓ) x y α β i ≠ q) → ℓ' q = ℓ q)
    (hℓ' : ∀ q, ℓ' q ∈ S ∨ (ℓ' q)⁻¹ ∈ S)
    (hν : walkProd u k * walkProd v k *
      walkProd (fun i => r i * (ℓ (parW (succMap φ ℓ) x y α β (i + 1)))⁻¹) (2 * n) ≠ 1) :
    LiftWordAt φ S := by
  have hlu : ∀ i, i < k → ℓ (wordVert φ x u i) = u i := fun i hi => by
    rw [hℓ]; exact labelOfTwo_u φ x y u v k k hinju hi
  have hlv : ∀ j, j < k → ℓ (wordVert φ y v j) = v j := fun j hj => by
    rw [hℓ]; exact labelOfTwo_v φ x y u v k k hinjv hdisj hj
  have itu := iterate_succMap_of_label φ ℓ x u k hlu
  have itv := iterate_succMap_of_label φ ℓ y v k hlv
  set f := succMap φ ℓ with hf
  have hx : f^[k] x = x := by rw [itu k le_rfl, wordVert, hcu, mul_one]
  have hy : f^[k] y = y := by rw [itv k le_rfl, wordVert, hcv, mul_one]
  have hinjx : ∀ i j, i < k → j < k → f^[i] x = f^[j] x → i = j := fun i j hi hj h =>
    hinju i j hi hj (by rwa [itu i hi.le, itu j hj.le] at h)
  have hinjy : ∀ i j, i < k → j < k → f^[i] y = f^[j] y → i = j := fun i j hi hj h =>
    hinjv i j hi hj (by rwa [itv i hi.le, itv j hj.le] at h)
  have hdisjf : ∀ i j, i < k → j < k → f^[i] x ≠ f^[j] y := fun i j hi hj h =>
    hdisj i j hi hj (by rwa [itu i hi.le, itv j hj.le] at h)
  have hcover : ∀ q, (∃ i, f^[i] x = q) ∨ (∃ j, f^[j] y = q) := by
    intro q
    rcases cover_of_two φ x y u v k k hinju hinjv hdisj hcard q with ⟨i, hi, he⟩ | ⟨j, hj, he⟩
    · exact Or.inl ⟨i, by rw [itu i hi.le]; exact he⟩
    · exact Or.inr ⟨j, by rw [itv j hj.le]; exact he⟩
  have hk : 0 < k := by
    have h1 := hα (show 0 < n by omega)
    have h2 := hαn 0
    rw [zero_add] at h2
    omega
  have hfinj : Function.Injective f :=
    Finite.injective_iff_surjective.2 (surjective_of_two_cycles f x y k hk hx hy hcover)
  have hcyc : IsOneCycle (succMap φ ℓ') := by
    refine isOneCycle_parallel f (succMap φ ℓ') x y k n α β hx hy hinjx hinjy hdisjf hcover hn h3
      hα hβ hαn hβn (fun q hq => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · change q * φ (ℓ' q) = q * φ (ℓ q)
      rw [hℓoff q hq]
    · have h1 := hrung (2 * j)
      rw [parW_even, parW_odd] at h1
      have h2 := hℓw (2 * j) (by omega)
      rw [parW_even] at h2
      change f^[α j] x * φ (ℓ' (f^[α j] x)) = f (f^[β j] y)
      rw [h2, h1]
    · have h1 := hrung (2 * j + 1)
      rw [parW_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, parW_even] at h1
      have h2 := hℓw (2 * j + 1) (by omega)
      rw [parW_odd] at h2
      change f^[β j] y * φ (ℓ' (f^[β j] y)) = f (f^[α (j + 1)] x)
      rw [h2, h1]
  have hv := factorVolt_ladder φ s hs hker ℓ ℓ' (2 * n) (parW f x y α β) r
    (parW_per f x y k n α β hx hy hαn hβn)
    (parW_inj f hfinj x y k n α β hinjx hinjy (ne_of_disj f x y k hk hx hy hdisjf) hα hβ
      (by simpa using hαn 0) (by simpa using hβn 0)) hrung hℓw hℓoff
  refine liftWordAt_of_oneCycle φ hker S s hs ℓ' hℓ' hcyc ?_
  intro h1
  apply hν
  have hfv := factorVolt_labelOfTwo φ s hs hker x y u v k k hinju hinjv hdisj hcu hcv hcard
  rw [← hℓ] at hfv
  rw [← hfv, ← hv, h1]
  rfl

end Lift

/-- **A central lift of `(P, S)`**: a lift word at a surjection of `P × C2` whose kernel is central
of prime order. -/
def CentralLift (P : Type) [Group P] (S : Set (P × C2)) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (φ : P × C2 →* Q), Function.Surjective φ ∧
    φ.ker ≤ Subgroup.center (P × C2) ∧ (Nat.card φ.ker).Prime ∧ LiftWordAt φ S

/-- A central lift gives a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_centralLift {P : Type} [Group P] [Fintype P] [DecidableEq P]
    (S : Set (P × C2)) (h3 : 3 ≤ Fintype.card (P × C2)) (h : CentralLift P S) :
    HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨Q, _, _, φ, hφ, -, hp, hL⟩ := h
  exact hasHamiltonianCycle_of_liftWordAt φ hφ hp S hL h3

/-- **The parallel ladder class is a central lift.** -/
theorem centralLift_of_parallelLadderConfig {P : Type} [Group P] (S : Set (P × C2))
    (h : ParallelLadderConfig P S) : CentralLift P S := by
  obtain ⟨Q, _, _, φ, x, y, u, v, k, n, α, β, ℓ', r, hφ, hker, hp, hinju, hinjv, hdisj, hcu, hcv,
    hcard, hn, h3n, hα, hβ, hαn, hβn, hrung, hℓw, hℓoff, hℓ', hν⟩ := h
  exact ⟨Q, inferInstance, inferInstance, φ, hφ, hker, hp,
    liftWordAt_of_parallel_ladder φ hker S (Function.surjInv hφ) (Function.surjInv_eq hφ) x y u v
      k hinju hinjv hdisj hcu hcv hcard n hn h3n α β hα hβ hαn hβn _ ℓ' rfl r hrung hℓw hℓoff hℓ'
      hν⟩

end CayleyPGroupTimesTwo
