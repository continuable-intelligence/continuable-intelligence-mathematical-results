import CayleyPGroupTimesTwo.SameFibre
import CayleyPGroupTimesTwo.ExchangeReturn
import CayleyPGroupTimesTwo.VoltagePotential

set_option autoImplicit false

/-!
# The cross-fibre law at the level `N × 1`: the linear alternative and the fibre steps

Level `N × 1`, `φ = quotMap N`, `Q = (P / N) × C2`, a one-cycle labelling `ℓ` of `Q` with labels
in `S ∪ S⁻¹`, a second labelling `κ`, a permutation `T` of `Q` and a `T`-closed set `U`.

* **`centralLift_of_exchange_ne_one`**: a switch of `ℓ` along `U` that is one cycle and has
  `factorVolt ℓ · Π_U exchangeFactor ≠ 1` is a central lift.
* **`exchange_eq_one_of_not_centralLift`** (the linear alternative at `N × 1`, exchange form):
  without a central lift every one-cycle `ℓ` is flat and every one-cycle switch of it along a
  `T`-closed set has `Π_U exchangeFactor = 1`.
* **`eq_or_inv_of_fibre_step`** (`eq_inv_of_sameFibre` in the exchange frame): a step `w ↦ w'` of
  an exchange cycle inside one `K × 1`-fibre (`w⁻¹ w' ∈ φ(K × 1)`) has `κ w = ℓ w'` or
  `κ w = (ℓ w')⁻¹` with `ℓ w' ∈ K × ζ`: a fibre step is trivial or an inversion at an odd label
  of `K × ζ`.
* **`exchangeValue_of_two_fibres`**: the three-point rotation through two fibres (`A, C` in one
  fibre, `B` in another, `T: A ↦ B ↦ C ↦ A`, `ℓ C = ℓ A`, the step `C ↦ A` non-trivial) has the
  ladder value `κ A · (ℓ B)⁻¹ · κ B · (ℓ A)⁻³`, with `ℓ A ∈ K × ζ`.

Uniform in `p`, `P`, `N`, `K`, `S`, the labellings, `T` and `U`; no enumeration
of labels, points or cycles.
-/

namespace CayleyPGroupTimesTwo

open Subgroup
open scoped IsMulCommutative

section CrossFibre

variable {P : Type} [Group P]

/-- **A one-cycle switch with non-zero voltage is a central lift.** -/
theorem centralLift_of_exchange_ne_one {p : ℕ} (hp : p.Prime) (N : Subgroup P) [N.Normal]
    [Fintype (P ⧸ N)] [DecidableEq ((P ⧸ N) × C2)] (hNc : N ≤ Subgroup.center P)
    (hNp : Nat.card N = p) (S : Set (P × C2)) (s : (P ⧸ N) × C2 → P × C2)
    (hs : ∀ q, quotMap N (s q) = q) (ℓ κ : (P ⧸ N) × C2 → P × C2)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hκ : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S)
    (T : Equiv.Perm ((P ⧸ N) × C2)) (U : Finset ((P ⧸ N) × C2)) (hU : ∀ w ∈ U, T w ∈ U)
    (hcyc : IsOneCycle (succMap (quotMap N) (switchLabel U κ ℓ)))
    (hne : factorVolt (quotMap N) s hs (ker_quotMap_le_center N hNc) ℓ *
      ∏ w ∈ U, exchangeFactor (quotMap N) s hs (ker_quotMap_le_center N hNc) ℓ κ T w ≠ 1) :
    CentralLift P S := by
  refine ⟨(P ⧸ N) × C2, inferInstance, inferInstance, quotMap N, quotMap_surjective N,
    ker_quotMap_le_center N hNc, by rw [card_ker_quotMap, hNp]; exact hp, ?_⟩
  refine liftWordAt_of_oneCycle (quotMap N) (ker_quotMap_le_center N hNc) S s hs
    (switchLabel U κ ℓ) (fun q => ?_) hcyc ?_
  · unfold switchLabel
    split_ifs
    · exact hκ q
    · exact hℓ q
  · rw [factorVolt_switchLabel (quotMap N) s hs (ker_quotMap_le_center N hNc) ℓ κ T U hU]
    exact hne

/-- **The linear alternative at the level `N × 1`, exchange form.** Without a central lift every
one-cycle `ℓ` is flat, and every switch of `ℓ` along a `T`-closed set that stays one cycle has
exchange product `1`. -/
theorem exchange_eq_one_of_not_centralLift {p : ℕ} (hp : p.Prime) (N : Subgroup P) [N.Normal]
    [Fintype (P ⧸ N)] [DecidableEq ((P ⧸ N) × C2)] (hNc : N ≤ Subgroup.center P)
    (hNp : Nat.card N = p) (S : Set (P × C2)) (hL : ¬ CentralLift P S)
    (s : (P ⧸ N) × C2 → P × C2) (hs : ∀ q, quotMap N (s q) = q) (ℓ : (P ⧸ N) × C2 → P × C2)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc₀ : IsOneCycle (succMap (quotMap N) ℓ)) :
    factorVolt (quotMap N) s hs (ker_quotMap_le_center N hNc) ℓ = 1 ∧
      ∀ (κ : (P ⧸ N) × C2 → P × C2), (∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S) →
        ∀ (T : Equiv.Perm ((P ⧸ N) × C2)) (U : Finset ((P ⧸ N) × C2)), (∀ w ∈ U, T w ∈ U) →
          IsOneCycle (succMap (quotMap N) (switchLabel U κ ℓ)) →
            ∏ w ∈ U, exchangeFactor (quotMap N) s hs (ker_quotMap_le_center N hNc) ℓ κ T w = 1 := by
  have h1 : factorVolt (quotMap N) s hs (ker_quotMap_le_center N hNc) ℓ = 1 := by
    by_contra h
    apply hL
    refine ⟨(P ⧸ N) × C2, inferInstance, inferInstance, quotMap N, quotMap_surjective N,
      ker_quotMap_le_center N hNc, by rw [card_ker_quotMap, hNp]; exact hp, ?_⟩
    exact liftWordAt_of_oneCycle (quotMap N) (ker_quotMap_le_center N hNc) S s hs ℓ hℓ hcyc₀ h
  refine ⟨h1, fun κ hκ T U hU hcyc => ?_⟩
  by_contra h
  apply hL
  refine centralLift_of_exchange_ne_one hp N hNc hNp S s hs ℓ κ hℓ hκ T U hU hcyc ?_
  rw [h1, one_mul]
  exact h

/-- **Same fibre in the exchange frame.** A step `w ↦ w'` with `w φ(κ w) = w' φ(ℓ w')` inside one
`K × 1`-fibre is trivial (`κ w = ℓ w'`) or an inversion at an odd label of `K × ζ`. -/
theorem eq_or_inv_of_fibre_step {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [Finite P] (hP : IsPGroup p P)
    (N K : Subgroup P) [N.Normal] (hKn : K.Normal) (hNK : N ≤ K) (hK : K ≤ frattini P)
    (S : Set (P × C2)) (hS : Subgroup.closure S = ⊤)
    (hirr : ∀ x ∈ S, Subgroup.closure (S \ {x}) ≠ ⊤) (ℓ κ : (P ⧸ N) × C2 → P × C2)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hκ : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S)
    (w w' : (P ⧸ N) × C2) (hT : w * quotMap N (κ w) = w' * quotMap N (ℓ w'))
    (hfib : w⁻¹ * w' ∈ (K.prod ⊥).map (quotMap N)) :
    κ w = ℓ w' ∨ (κ w = (ℓ w')⁻¹ ∧ (ℓ w').1 ∈ K ∧ (ℓ w').2 = zeta) := by
  obtain ⟨z, hz, hzw⟩ := Subgroup.mem_map.1 hfib
  have hq : quotMap N (κ w) = quotMap N (z * ℓ w') := by
    rw [map_mul, hzw, mul_assoc, ← hT, ← mul_assoc, inv_mul_cancel, one_mul]
  have hker : (z * ℓ w')⁻¹ * κ w ∈ (quotMap N).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hq, inv_mul_cancel]
  have hkerK : (z * ℓ w')⁻¹ * κ w ∈ K.prod (⊥ : Subgroup C2) := by
    obtain ⟨h1, h2⟩ := (mem_ker_quotMap N _).1 hker
    exact Subgroup.mem_prod.2 ⟨hNK h1, by rw [h2]; exact Subgroup.one_mem _⟩
  have hLn : (K.prod (⊥ : Subgroup C2)).Normal := by
    have := hKn
    infer_instance
  have hconj : (ℓ w')⁻¹ * z * ℓ w' ∈ K.prod (⊥ : Subgroup C2) := by
    have h := hLn.conj_mem z hz (ℓ w')⁻¹
    rwa [inv_inv] at h
  have hxy : (ℓ w')⁻¹ * κ w ∈ K.prod (⊥ : Subgroup C2) := by
    have heq : (ℓ w')⁻¹ * κ w = ((ℓ w')⁻¹ * z * ℓ w') * ((z * ℓ w')⁻¹ * κ w) := by group
    rw [heq]
    exact Subgroup.mul_mem _ hconj hkerK
  by_cases he : ℓ w' = κ w
  · exact Or.inl he.symm
  · right
    exact eq_inv_of_sameFibre hp hp2 hP K hKn hK S hS hirr (ℓ w') (κ w) (hℓ w') (hκ w) he hxy

/-- **The three-point rotation through two fibres.** With `T: A ↦ B ↦ C ↦ A` of period three,
`ℓ C = ℓ A` and a non-trivial fibre step `C ↦ A`, the ladder value of the `T`-cycle is
`κ A · (ℓ B)⁻¹ · κ B · (ℓ A)⁻³` and `ℓ A ∈ K × ζ`. -/
theorem exchangeValue_of_two_fibres {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [Finite P]
    (hP : IsPGroup p P)
    (N K : Subgroup P) [N.Normal] (hKn : K.Normal) (hNK : N ≤ K) (hK : K ≤ frattini P)
    (S : Set (P × C2)) (hS : Subgroup.closure S = ⊤)
    (hirr : ∀ x ∈ S, Subgroup.closure (S \ {x}) ≠ ⊤) (ℓ κ : (P ⧸ N) × C2 → P × C2)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hκ : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S)
    (T : Equiv.Perm ((P ⧸ N) × C2)) (A B C : (P ⧸ N) × C2) (hTA : T A = B) (hTB : T B = C)
    (hTC : T C = A) (hper : Function.minimalPeriod T A = 3)
    (hTrel : C * quotMap N (κ C) = A * quotMap N (ℓ A))
    (hfib : C⁻¹ * A ∈ (K.prod ⊥).map (quotMap N)) (hCA : ℓ C = ℓ A) (hne : κ C ≠ ℓ A) :
    exchangeValue T κ ℓ A = κ A * (ℓ B)⁻¹ * κ B * ((ℓ A)⁻¹) ^ 3 ∧
      (ℓ A).1 ∈ K ∧ (ℓ A).2 = zeta := by
  rcases eq_or_inv_of_fibre_step hp hp2 hP N K hKn hNK hK S hS hirr ℓ κ hℓ hκ C A hTrel hfib with
    h | ⟨hinv, hK1, hz⟩
  · exact absurd h hne
  refine ⟨?_, hK1, hz⟩
  have h0 : (T ^ 0) A = A := by rw [pow_zero, Equiv.Perm.one_apply]
  have h1 : (T ^ 1) A = B := by rw [pow_one, hTA]
  have h2 : (T ^ 2) A = C := by rw [pow_two, Equiv.Perm.mul_apply, hTA, hTB]
  have h3 : (T ^ 3) A = A := by
    rw [pow_succ, Equiv.Perm.mul_apply, hTA, pow_two, Equiv.Perm.mul_apply, hTB, hTC]
  unfold exchangeValue
  rw [hper]
  simp only [walkProd_succ, walkProd_zero, one_mul, zero_add, Nat.reduceAdd, h0, h1, h2, h3, hCA,
    hinv]
  group

end CrossFibre

end CayleyPGroupTimesTwo
