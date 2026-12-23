import CayleyPGroupTimesTwo.ExchangeSet

set_option autoImplicit false

/-!
# The return-map law for switches along closed sets of exchange cycles

Setting of
`ExchangeSet.lean`: `f = succMap φ ℓ` one cycle, `T` the exchange permutation
(`x φ(κ x) = T x φ(ℓ (T x))`), `U` closed under `T`, `switchLabel U κ ℓ` equal to `κ` on `U`.

* **`isOneCycle_of_firstReturn`**: `f` surjective, `f'` equal to `f` off the switch vertices
  `u 0, …, u (m - 1)` (period `m`), `f' (u i) = f (v i)` with `v` onto the switch vertices, the
  first switch
  vertex after `v i` along `f` is `u (R i)`, and the orbit of `0` under `i ↦ R i % m` meets every
  index `< m`. Then `f'` is one cycle. It contains `isOneCycle_of_return` (`v i = u (i + 1)`,
  `R i = i + c`).
* **`isOneCycle_switchLabel_of_return`**: the case `v i = T (u i)` for a listing `u` of a
  `T`-closed `U`: the switch along `U` is one cycle when its return map on `U` (the first point
  of `U` after `T x` along `f`) is one cycle.
* **`hasHamiltonianCycle_of_return_set`**: with `Π_{x ∈ U} exchangeFactor x ≠ 1` the switch lifts to
  a Hamiltonian cycle of `mulCayley S` (`hasHamiltonianCycle_of_exchange_set`). No hypothesis on
  the lengths of the `T`-cycles in `U` or on their cyclic order beyond the return map.

Every statement is uniform in the set, the maps, `m` and the positions; no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeReturn

variable {Q : Type}

/-- **First-return law.** A switch of a surjective map at finitely many switch vertices is one cycle
when its return map on the switch vertices is one cycle. -/
theorem isOneCycle_of_firstReturn [Group Q] [Fintype Q] (f f' : Q → Q)
    (hfs : Function.Surjective f) (m : ℕ) (hm : 0 < m) (u v : ℕ → Q) (R : ℕ → ℕ)
    (hper : ∀ i, u (i + m) = u i)
    (hoff : ∀ q, (∀ i, i < m → u i ≠ q) → f' q = f q)
    (hsw : ∀ i, i < m → f' (u i) = f (v i))
    (hv : ∀ j, j < m → ∃ i, i < m ∧ v i = u j)
    (hreach : ∀ q, ∃ d i, i < m ∧ f^[d] q = u i)
    (hnext : ∀ i, i < m → ∃ d, 1 ≤ d ∧ f^[d] (v i) = u (R i) ∧
      ∀ e, 1 ≤ e → e < d → ∀ j, j < m → f^[e] (v i) ≠ u j)
    (hR : ∀ j, j < m → ∃ t, (fun i => R i % m)^[t] 0 = j) :
    IsOneCycle f' := by
  classical
  set W : Set Q := {q | ∃ i, i < m ∧ u i = q} with hW
  have hoffW : ∀ q, q ∉ W → f' q = f q := fun q hq =>
    hoff q (fun i hi huq => hq ⟨i, hi, huq⟩)
  have hmod : ∀ i, u i = u (i % m) := per_mod u m hper
  -- `f'` is surjective, hence injective
  have hsurj : Function.Surjective f' := by
    intro q
    obtain ⟨a, rfl⟩ := hfs q
    by_cases ha : a ∈ W
    · obtain ⟨j, hj, rfl⟩ := ha
      obtain ⟨i, hi, hvi⟩ := hv j hj
      exact ⟨u i, by rw [hsw i hi, hvi]⟩
    · exact ⟨a, hoffW a ha⟩
  have hinj : Function.Injective f' := Finite.injective_iff_surjective.2 hsurj
  have htrans : ∀ a b c', (∃ n, f'^[n] a = b) → (∃ n, f'^[n] b = c') → ∃ n, f'^[n] a = c' := by
    rintro a b c' ⟨n₁, rfl⟩ ⟨n₂, rfl⟩
    exact ⟨n₂ + n₁, Function.iterate_add_apply f' n₂ n₁ a⟩
  have hsymm : ∀ a b, (∃ n, f'^[n] a = b) → ∃ n, f'^[n] b = a := by
    rintro a b ⟨n, rfl⟩
    set p := Function.minimalPeriod f' a with hp
    have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts a)
    refine ⟨p * n - n, ?_⟩
    rw [← Function.iterate_add_apply, show p * n - n + n = p * n by
      have : n ≤ p * n := Nat.le_mul_of_pos_left n hpos
      omega]
    exact ((Function.isPeriodicPt_minimalPeriod f' a).mul_const n).eq
  -- one step of the return map
  set R' : ℕ → ℕ := fun i => R i % m with hR'
  have hstep : ∀ i, i < m → ∃ n, f'^[n] (u i) = u (R' i) := by
    intro i hi
    obtain ⟨d, hd1, hdu, hfree⟩ := hnext i hi
    refine ⟨d, ?_⟩
    rw [iterate_switch_arc f f' W hoffW (u i) (v i) (hsw i hi) d hd1
      (fun e he1 hed hmem => by
        obtain ⟨j, hj, hju⟩ := hmem
        exact hfree e he1 hed j hj hju.symm), hdu, hmod (R i)]
  have hlt : ∀ t, R'^[t] 0 < m := by
    intro t
    cases t with
    | zero => simpa using hm
    | succ t =>
      rw [Function.iterate_succ_apply']
      exact Nat.mod_lt _ hm
  have hsteps : ∀ t, ∃ n, f'^[n] (u 0) = u (R'^[t] 0) := by
    intro t
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      obtain ⟨n, hn⟩ := hstep _ (hlt t)
      refine htrans _ _ _ ih ⟨n, ?_⟩
      rw [hn, Function.iterate_succ_apply']
  have hall : ∀ j, j < m → ∃ n, f'^[n] (u 0) = u j := by
    intro j hj
    obtain ⟨t, ht⟩ := hR j hj
    obtain ⟨n, hn⟩ := hsteps t
    exact ⟨n, by rw [hn, ← ht]⟩
  have hrung : ∀ q, ∃ i, i < m ∧ ∃ n, f'^[n] q = u i := by
    intro q
    obtain ⟨d, i, hi, hd⟩ := hreach q
    obtain ⟨e, j, hj, hje⟩ :=
      exists_iterate_mem_of_agree f f' W hoffW q ⟨d, ⟨i, hi, hd.symm⟩⟩
    exact ⟨j, hj, e, hje.symm⟩
  refine isOneCycle_of_periodic_reach f' (hinj.mem_periodicPts 1) (fun q => ?_)
  obtain ⟨i, hi, hi1⟩ := hrung 1
  obtain ⟨j, hj, hjq⟩ := hrung q
  exact htrans _ _ _ hi1 (htrans _ _ _ (hsymm _ _ (hall i hi))
    (htrans _ _ _ (hall j hj) (hsymm _ _ hjq)))

variable {G : Type} [Group G] [Group Q]

open scoped IsMulCommutative

/-- **Return-map law for a switch along a `T`-closed set.** -/
theorem isOneCycle_switchLabel_of_return [Fintype Q] [DecidableEq Q] (φ : G →* Q)
    (ℓ κ : Q → G) (hcyc₀ : IsOneCycle (succMap φ ℓ)) (T : Equiv.Perm Q)
    (hT : ∀ x, x * φ (κ x) = T x * φ (ℓ (T x))) (U : Finset Q) (hU : ∀ x ∈ U, T x ∈ U)
    (m : ℕ) (hm : 0 < m) (u : ℕ → Q) (hper : ∀ i, u (i + m) = u i)
    (huU : ∀ i, i < m → u i ∈ U) (hUu : ∀ q ∈ U, ∃ i, i < m ∧ u i = q) (R : ℕ → ℕ)
    (hnext : ∀ i, i < m → ∃ d, 1 ≤ d ∧ (succMap φ ℓ)^[d] (T (u i)) = u (R i) ∧
      ∀ e, 1 ≤ e → e < d → ∀ j, j < m → (succMap φ ℓ)^[e] (T (u i)) ≠ u j)
    (hR : ∀ j, j < m → ∃ t, (fun i => R i % m)^[t] 0 = j) :
    IsOneCycle (succMap φ (switchLabel U κ ℓ)) := by
  have himg : U.image T = U :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hU)
      (Finset.card_image_of_injective U T.injective).ge
  refine isOneCycle_of_firstReturn (succMap φ ℓ) (succMap φ (switchLabel U κ ℓ))
    hcyc₀.surjective m hm u (fun i => T (u i)) R hper ?_ ?_ ?_ ?_ hnext hR
  · intro q hq
    have hqU : q ∉ U := fun hqU => by
      obtain ⟨i, hi, rfl⟩ := hUu q hqU
      exact hq i hi rfl
    simp only [succMap, switchLabel, hqU, if_false]
  · intro i hi
    simp only [succMap, switchLabel, huU i hi, if_true]
    exact hT (u i)
  · intro j hj
    have hj' : u j ∈ U.image T := by rw [himg]; exact huU j hj
    obtain ⟨x, hx, hxj⟩ := Finset.mem_image.1 hj'
    obtain ⟨i, hi, rfl⟩ := hUu x hx
    exact ⟨i, hi, hxj⟩
  · intro q
    obtain ⟨s, hs, rfl⟩ := hcyc₀.exists_iterate q
    obtain ⟨s₀, -, hs₀⟩ := hcyc₀.exists_iterate (u 0)
    refine ⟨Fintype.card Q - s + s₀, 0, hm, ?_⟩
    rw [← Function.iterate_add_apply,
      show Fintype.card Q - s + s₀ + s = s₀ + Fintype.card Q by omega,
      Function.iterate_add_apply, hcyc₀.close, hs₀]

/-- **A switch along a `T`-closed set with one-cycle return map and value `≠ 1` lifts.** -/
theorem hasHamiltonianCycle_of_return_set [Fintype G] [Fintype Q] [DecidableEq G]
    (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (ℓ κ : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hκ : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S)
    (hcyc₀ : IsOneCycle (succMap φ ℓ)) (T : Equiv.Perm Q)
    (hT : ∀ x, x * φ (κ x) = T x * φ (ℓ (T x))) (U : Finset Q) (hU : ∀ x ∈ U, T x ∈ U)
    (m : ℕ) (hm : 0 < m) (u : ℕ → Q) (hper : ∀ i, u (i + m) = u i)
    (huU : ∀ i, i < m → u i ∈ U) (hUu : ∀ q ∈ U, ∃ i, i < m ∧ u i = q) (R : ℕ → ℕ)
    (hnext : ∀ i, i < m → ∃ d, 1 ≤ d ∧ (succMap φ ℓ)^[d] (T (u i)) = u (R i) ∧
      ∀ e, 1 ≤ e → e < d → ∀ j, j < m → (succMap φ ℓ)^[e] (T (u i)) ≠ u j)
    (hR : ∀ j, j < m → ∃ t, (fun i => R i % m)^[t] 0 = j)
    (hZ : ∏ x ∈ U, exchangeFactor φ s hs hker ℓ κ T x ≠ 1) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  exact hasHamiltonianCycle_of_exchange_set φ hφ hker hp S s hs ℓ κ hℓ hκ hcyc₀ T U hU
    (isOneCycle_switchLabel_of_return φ ℓ κ hcyc₀ T hT U hU m hm u hper huU hUu R hnext hR) hZ h3

end ExchangeReturn

end CayleyPGroupTimesTwo
