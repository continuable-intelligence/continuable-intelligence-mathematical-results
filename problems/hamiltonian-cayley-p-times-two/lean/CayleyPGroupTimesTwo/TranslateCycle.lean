import CayleyPGroupTimesTwo.WreathC3
import CayleyPGroupTimesTwo.SmallCommutator

set_option autoImplicit false

/-!
# A `T`-cycle of any length and its translate: one-cycle switches and their holonomy

At a central level `N × 1` of prime order a switch of a one-cycle labelling along a `T`-cycle
`C` and its translate `z C` has holonomy `R_C²`, `R_C` the ladder value of `C`.

* **`isOneCycle_switchLabel_of_rungOrder`** (return law by the cycle): points `u_j = f^[a_j] 1` at
  increasing positions `a_0 < ... < a_{M-1} < |Q|` of a one-cycle `f = succMap φ ℓ`, and a
  permutation `T` acting on them by an index map `σ`; when `j ↦ σ j + 1 mod M` reaches every
  index from `0`, the switch along the points is one cycle.
* **`rotReturn_reach`**: `σ j = j + k mod M` with `k + 1` coprime to `M` reaches every index
  (`M = 4`, `k = 2` is the double swap); **`backReturn_reach`**: `k = M - 2`, the `T`-cycle run
  against `f` with its translate interleaved, return `i ↦ i + M - 1 mod M`, one cycle for every
  `M ≥ 2`.
* **`prod_exchangeFactor_translate`**: the exchange product over a `T`-cycle `C` and its
  translate `z C` (`T`, `κ`, `ℓ` commuting with `z` along `C`) is `R_C · R_C`.
* **`centralLift_of_translateCycle`**: at the level `N × 1` a one-cycle switch along `C ∪ z C`
  with `R_C ≠ 1` gives `CentralLift P S` (holonomy `R_C²`, `p` odd);
  **`centralLift_of_translateRungs`**: the same with the one-cycle switch from the return law.
* **`wreathC3_smallCommutator`**, **`wreathC3_allCayleyHamiltonian`**: the wreath product
  `W = C3 ≀ C3` (`WreathC3`) has `|W'| ≤ 3²` and `W'` of exponent `3`, so every connected Cayley
  graph on `W × C2` is Hamiltonian by `allCayleyHamiltonian_of_small_commutator`; `W` lies outside
  `NoLiftRemainderMin`.

Uniform in `p`, `P`, `N`, `S`, `M`, the labellings, `z` and the positions;
no enumeration of labels, points, cycles or groups.
-/

namespace CayleyPGroupTimesTwo

open Subgroup
open scoped IsMulCommutative

section TranslateCycle

variable {G Q : Type} [Group G] [Group Q]

/-- Positions increasing step by step on `[0, M)` are increasing. -/
theorem rungPos_lt_of_lt (M : ℕ) (a : ℕ → ℕ) (ha : ∀ i, i + 1 < M → a i < a (i + 1)) :
    ∀ i j, i < j → j < M → a i < a j := by
  intro i j hij hjM
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h; exact ha i hjM
    · exact (ih (by omega) (by omega)).trans (ha j hjM)

/-- **Return law by the cycle.** Points at increasing positions of a one-cycle, permuted by `T`
through the index map `σ`: when the return map `j ↦ σ j + 1 mod M` reaches every index from `0`,
the switch along the points is one cycle. -/
theorem isOneCycle_switchLabel_of_rungOrder [Fintype Q] [DecidableEq Q] (φ : G →* Q)
    (ℓ κ : Q → G) (hcyc₀ : IsOneCycle (succMap φ ℓ)) (M : ℕ) (hM : 0 < M) (a : ℕ → ℕ)
    (ha : ∀ i, i + 1 < M → a i < a (i + 1)) (haM : a (M - 1) < Fintype.card Q)
    (σ : ℕ → ℕ) (hσ : ∀ i, i < M → σ i < M) (T : Equiv.Perm Q)
    (hT : ∀ x, x * φ (κ x) = T x * φ (ℓ (T x)))
    (hTσ : ∀ i, i < M → T ((succMap φ ℓ)^[a i] 1) = (succMap φ ℓ)^[a (σ i)] 1)
    (hR : ∀ j, j < M → ∃ t, (fun i => (σ i + 1) % M)^[t] 0 = j) :
    IsOneCycle (succMap φ (switchLabel ((Finset.range M).image
      (fun i => (succMap φ ℓ)^[a i] 1)) κ ℓ)) := by
  set f := succMap φ ℓ with hf
  have hmono := rungPos_lt_of_lt M a ha
  have hle : ∀ i, i < M → a i ≤ a (M - 1) := by
    intro i hi
    by_cases h : i = M - 1
    · rw [h]
    · exact (hmono i (M - 1) (by omega) (by omega)).le
  have hge : ∀ i, i < M → a 0 ≤ a i := by
    intro i hi
    by_cases h : i = 0
    · rw [h]
    · exact (hmono 0 i (by omega) hi).le
  have hlt : ∀ i, i < M → a i < Fintype.card Q := fun i hi => (hle i hi).trans_lt haM
  set u : ℕ → Q := fun i => f^[a (i % M)] 1 with hu
  have hui : ∀ i, i < M → u i = f^[a i] 1 := by
    intro i hi
    simp only [hu, Nat.mod_eq_of_lt hi]
  have hne : ∀ k j, j < M → k % Fintype.card Q ≠ a j → f^[k] 1 ≠ u j := by
    intro k j hj h
    rw [hui j hj]
    exact iterate_ne_of_mod_ne hcyc₀ k (a j) (hlt j hj) h
  refine isOneCycle_switchLabel_of_return φ ℓ κ hcyc₀ T hT _ ?_ M hM u
    (fun i => ?_) (fun i hi => ?_) (fun q hq => ?_) (fun i => σ i + 1) (fun i hi => ?_) hR
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hi
    rw [hTσ i hi]
    exact Finset.mem_image.2 ⟨σ i, Finset.mem_range.2 (hσ i hi), rfl⟩
  · simp only [hu, Nat.add_mod_right]
  · rw [hui i hi]
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    rw [Finset.mem_range] at hi
    exact ⟨i, hi, hui i hi⟩
  · have hj := hσ i hi
    change ∃ d, 1 ≤ d ∧ f^[d] (T (u i)) = u (σ i + 1) ∧
      ∀ e, 1 ≤ e → e < d → ∀ j, j < M → f^[e] (T (u i)) ≠ u j
    rw [hui i hi, hTσ i hi]
    by_cases hlast : σ i + 1 < M
    · have h1 := hmono (σ i) (σ i + 1) (by omega) hlast
      have h2 := hlt (σ i + 1) hlast
      refine ⟨a (σ i + 1) - a (σ i), by omega, ?_, ?_⟩
      · rw [← Function.iterate_add_apply,
          show a (σ i + 1) - a (σ i) + a (σ i) = a (σ i + 1) by omega]
        exact (hui _ hlast).symm
      · intro e he1 he j hjM
        rw [← Function.iterate_add_apply]
        refine hne _ j hjM ?_
        rw [Nat.mod_eq_of_lt (by omega)]
        by_cases hjs : j ≤ σ i
        · have : a j ≤ a (σ i) := by
            rcases Nat.lt_or_eq_of_le hjs with h | h
            · exact (hmono j (σ i) h hj).le
            · rw [h]
          omega
        · have : a (σ i + 1) ≤ a j := by
            rcases Nat.lt_or_eq_of_le (show σ i + 1 ≤ j by omega) with h | h
            · exact (hmono _ j h hjM).le
            · rw [h]
          omega
    · have hs : σ i + 1 = M := by omega
      have hmax : ∀ j, j < M → a j ≤ a (σ i) := by
        intro j hjM
        rw [show σ i = M - 1 by omega]
        exact hle j hjM
      have h2 := hlt (σ i) hj
      have h0 := hlt 0 hM
      refine ⟨Fintype.card Q - a (σ i) + a 0, by omega, ?_, ?_⟩
      · have huM : u (σ i + 1) = f^[a 0] 1 := by
          simp only [hu, hs, Nat.mod_self]
        rw [huM, ← Function.iterate_add_apply, iterate_mod_card_of_isOneCycle hcyc₀,
          show Fintype.card Q - a (σ i) + a 0 + a (σ i) = a 0 + Fintype.card Q * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      · intro e he1 he j hjM
        rw [← Function.iterate_add_apply]
        refine hne _ j hjM ?_
        have hj1 := hmax j hjM
        have hj0 := hge j hjM
        by_cases hk : e + a (σ i) < Fintype.card Q
        · rw [Nat.mod_eq_of_lt hk]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **Rotation returns.** For `σ j = j + k mod M` with `k + 1` coprime to `M` the return map
`j ↦ σ j + 1 mod M` reaches every index from `0`. -/
theorem rotReturn_reach (M k : ℕ) (hk : Nat.Coprime (k + 1) M) :
    ∀ j, j < M → ∃ t, (fun i => ((i + k) % M + 1) % M)^[t] 0 = j := by
  have hit : ∀ t, (fun i => ((i + k) % M + 1) % M)^[t] 0 = (t * (k + 1)) % M := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      rw [Nat.mod_add_mod, add_assoc, Nat.mod_add_mod]
      congr 1
      ring
  intro j hj
  rcases Nat.lt_or_ge 1 M with h1 | h1
  · obtain ⟨v, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk h1
    refine ⟨v * j, ?_⟩
    rw [hit, show v * j * (k + 1) = (k + 1) * v * j by ring, Nat.mul_mod, hv.2, one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt hj]
  · refine ⟨0, ?_⟩
    rw [Function.iterate_zero_apply]
    omega

/-- **The backward return.** With `k = M - 2` (the `T`-cycle runs against the one-cycle, its
translate interleaved) the return map is `i ↦ i + M - 1 mod M` and reaches every index. -/
theorem backReturn_reach (M : ℕ) (hM : 2 ≤ M) :
    ∀ j, j < M → ∃ t, (fun i => ((i + (M - 2)) % M + 1) % M)^[t] 0 = j := by
  refine rotReturn_reach M (M - 2) ?_
  obtain ⟨r, rfl⟩ : ∃ r, M = r + 2 := ⟨M - 2, by omega⟩
  rw [show r + 2 - 2 + 1 = r + 1 by omega, show r + 2 = (r + 1) + 1 by omega]
  exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)

/-- **The holonomy of a `T`-cycle and its translate** is the square of the ladder value. -/
theorem prod_exchangeFactor_translate [Fintype Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (T : Equiv.Perm Q) (hT : ∀ w, w * φ (κ w) = T w * φ (ℓ (T w))) (z w : Q)
    (hTz : ∀ q, T.SameCycle q w → T (z * q) = z * T q)
    (hκz : ∀ q, T.SameCycle q w → κ (z * q) = κ q)
    (hℓz : ∀ q, T.SameCycle q w → ℓ (z * q) = ℓ q) (hzw : ¬ T.SameCycle (z * w) w) :
    ((∏ y ∈ Finset.univ.filter (fun y => T.SameCycle y w) ∪
        Finset.univ.filter (fun y => T.SameCycle y (z * w)),
        exchangeFactor φ s hs hker ℓ κ T y : Subgroup.center G) : G) =
      exchangeValue T κ ℓ w * exchangeValue T κ ℓ w := by
  have hsc : ∀ i : ℕ, T.SameCycle ((T ^ i) w) w :=
    fun i => Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl T w)
  have hpow : ∀ i : ℕ, (T ^ i) (z * w) = z * (T ^ i) w := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hTz _ (hsc i)]
  have hper : Function.minimalPeriod T (z * w) = Function.minimalPeriod T w := by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 (fun n => ?_)
    change T^[n] (z * w) = z * w ↔ T^[n] w = w
    rw [← Equiv.Perm.coe_pow, hpow, mul_right_inj]
  have hval : exchangeValue T κ ℓ (z * w) = exchangeValue T κ ℓ w := by
    unfold exchangeValue
    rw [hper]
    congr 1
    funext i
    rw [hpow, hpow, hκz _ (hsc i), hℓz _ (hsc (i + 1))]
  have hdisj : Disjoint (Finset.univ.filter (fun y => T.SameCycle y w))
      (Finset.univ.filter (fun y => T.SameCycle y (z * w))) := by
    rw [Finset.disjoint_filter]
    intro y _ h1 h2
    exact hzw (h2.symm.trans h1)
  rw [Finset.prod_union hdisj, Subgroup.coe_mul,
    prod_sameCycle_exchangeFactor φ s hs hker ℓ κ T hT w,
    prod_sameCycle_exchangeFactor φ s hs hker ℓ κ T hT (z * w), hval]

end TranslateCycle

section TranslateLift

variable {P : Type} [Group P]

/-- **Translate cycles lift.** At the level `N × 1`: a `T`-cycle `C` through `w` and its
translate `z C` (`T`, `κ`, `ℓ` commuting with `z` along `C`), a one-cycle switch along `C ∪ z C`
and a non-trivial ladder value `R_C` give a central lift (holonomy `R_C²`). -/
theorem centralLift_of_translateCycle {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : Subgroup P)
    [N.Normal] [Fintype (P ⧸ N)] [DecidableEq ((P ⧸ N) × C2)] (hNc : N ≤ Subgroup.center P)
    (hNp : Nat.card N = p) (S : Set (P × C2)) (ℓ κ : (P ⧸ N) × C2 → P × C2)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hκ : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S)
    (hcyc₀ : IsOneCycle (succMap (quotMap N) ℓ)) (T : Equiv.Perm ((P ⧸ N) × C2))
    (hT : ∀ x, x * quotMap N (κ x) = T x * quotMap N (ℓ (T x))) (z w : (P ⧸ N) × C2)
    (hTz : ∀ q, T.SameCycle q w → T (z * q) = z * T q)
    (hκz : ∀ q, T.SameCycle q w → κ (z * q) = κ q)
    (hℓz : ∀ q, T.SameCycle q w → ℓ (z * q) = ℓ q) (hzw : ¬ T.SameCycle (z * w) w)
    (hcyc : IsOneCycle (succMap (quotMap N) (switchLabel
      (Finset.univ.filter (fun y => T.SameCycle y w) ∪
        Finset.univ.filter (fun y => T.SameCycle y (z * w))) κ ℓ)))
    (hR : exchangeValue T κ ℓ w ≠ 1) : CentralLift P S := by
  have hker := ker_quotMap_le_center N hNc
  set s := Function.surjInv (quotMap_surjective N) with hsd
  have hs : ∀ q, quotMap N (s q) = q := Function.surjInv_eq (quotMap_surjective N)
  have hU : ∀ x ∈ Finset.univ.filter (fun y => T.SameCycle y w) ∪
      Finset.univ.filter (fun y => T.SameCycle y (z * w)),
      T x ∈ Finset.univ.filter (fun y => T.SameCycle y w) ∪
        Finset.univ.filter (fun y => T.SameCycle y (z * w)) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.imp (fun h => Equiv.Perm.sameCycle_apply_left.2 h)
      (fun h => Equiv.Perm.sameCycle_apply_left.2 h)
  have hval := prod_exchangeFactor_translate (quotMap N) s hs hker ℓ κ T hT z w hTz hκz hℓz hzw
  have hRk : exchangeValue T κ ℓ w ∈ (quotMap N).ker := by
    rw [← prod_sameCycle_exchangeFactor (quotMap N) s hs hker ℓ κ T hT w]
    have hmem := Subgroup.prod_mem ((quotMap N).ker.comap (Subgroup.center (P × C2)).subtype)
      (t := Finset.univ.filter (fun y => T.SameCycle y w))
      (f := fun y => exchangeFactor (quotMap N) s hs hker ℓ κ T y) (fun y _ => by
        rw [Subgroup.mem_comap, Subgroup.coe_subtype, MonoidHom.mem_ker,
          exchangeFactor_coe (quotMap N) s hs hker ℓ κ T hT, map_mul, map_mul, map_mul, map_inv,
          map_inv, hs, hs, hT y]
        group)
    exact hmem
  have hsq := mul_self_ne_one_of_card_eq_prime hp hp2 (quotMap N).ker
    (by rw [card_ker_quotMap, hNp]) hRk hR
  by_contra hL
  obtain ⟨-, halt⟩ := exchange_eq_one_of_not_centralLift hp N hNc hNp S hL s hs ℓ hℓ hcyc₀
  have h1 := halt κ hκ T _ hU hcyc
  rw [h1, Subgroup.coe_one] at hval
  exact hsq hval.symm

/-- **Translate cycles lift, ladder form.** The points of `C ∪ z C` at increasing positions of the
one-cycle, permuted by `T` through `σ` with a return map reaching every index. -/
theorem centralLift_of_translateRungs {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : Subgroup P)
    [N.Normal] [Fintype (P ⧸ N)] [DecidableEq ((P ⧸ N) × C2)] (hNc : N ≤ Subgroup.center P)
    (hNp : Nat.card N = p) (S : Set (P × C2)) (ℓ κ : (P ⧸ N) × C2 → P × C2)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hκ : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S)
    (hcyc₀ : IsOneCycle (succMap (quotMap N) ℓ)) (T : Equiv.Perm ((P ⧸ N) × C2))
    (hT : ∀ x, x * quotMap N (κ x) = T x * quotMap N (ℓ (T x))) (z w : (P ⧸ N) × C2)
    (hTz : ∀ q, T.SameCycle q w → T (z * q) = z * T q)
    (hκz : ∀ q, T.SameCycle q w → κ (z * q) = κ q)
    (hℓz : ∀ q, T.SameCycle q w → ℓ (z * q) = ℓ q) (hzw : ¬ T.SameCycle (z * w) w)
    (M : ℕ) (hM : 0 < M) (a : ℕ → ℕ) (ha : ∀ i, i + 1 < M → a i < a (i + 1))
    (haM : a (M - 1) < Fintype.card ((P ⧸ N) × C2)) (σ : ℕ → ℕ) (hσ : ∀ i, i < M → σ i < M)
    (hTσ : ∀ i, i < M → T ((succMap (quotMap N) ℓ)^[a i] 1) =
      (succMap (quotMap N) ℓ)^[a (σ i)] 1)
    (hRet : ∀ j, j < M → ∃ t, (fun i => (σ i + 1) % M)^[t] 0 = j)
    (hUC : (Finset.range M).image (fun i => (succMap (quotMap N) ℓ)^[a i] 1) =
      Finset.univ.filter (fun y => T.SameCycle y w) ∪
        Finset.univ.filter (fun y => T.SameCycle y (z * w)))
    (hR : exchangeValue T κ ℓ w ≠ 1) : CentralLift P S := by
  have hcyc := isOneCycle_switchLabel_of_rungOrder (quotMap N) ℓ κ hcyc₀ M hM a ha haM σ hσ T hT
    hTσ hRet
  rw [hUC] at hcyc
  exact centralLift_of_translateCycle hp hp2 N hNc hNp S ℓ κ hℓ hκ hcyc₀ T hT z w hTz hκz hℓz
    hzw hcyc hR

end TranslateLift

section WreathSmall

/-- The coordinates `(v₀, k)` of `C3 ≀ C3` as a homomorphism to an abelian group. -/
def wreathC3_top : WreathC3 →* Multiplicative (ZMod 3 × ZMod 3) where
  toFun x := Multiplicative.ofAdd (x.v0, x.k)
  map_one' := rfl
  map_mul' x y := by
    rw [WreathC3.mul_def]
    rfl

theorem wreathC3_mem_ker_top {x : WreathC3} (hx : x ∈ wreathC3_top.ker) : x.v0 = 0 ∧ x.k = 0 := by
  rw [MonoidHom.mem_ker] at hx
  have h : Multiplicative.ofAdd (x.v0, x.k) = 1 := hx
  rw [ofAdd_eq_one, Prod.mk_eq_zero] at h
  exact h

theorem wreathC3_card_ker_top : Nat.card wreathC3_top.ker ≤ 3 ^ 2 := by
  have hinj : Function.Injective
      (fun x : wreathC3_top.ker => ((x : WreathC3).v1, (x : WreathC3).v2)) := by
    intro x y hxy
    obtain ⟨hx0, hxk⟩ := wreathC3_mem_ker_top x.2
    obtain ⟨hy0, hyk⟩ := wreathC3_mem_ker_top y.2
    simp only [Prod.mk.injEq] at hxy
    exact Subtype.ext (WreathC3.ext (hx0.trans hy0.symm) hxy.1 hxy.2 (hxk.trans hyk.symm))
  calc Nat.card wreathC3_top.ker ≤ Nat.card (ZMod 3 × ZMod 3) :=
        Nat.card_le_card_of_injective _ hinj
    _ = 3 ^ 2 := by rw [Nat.card_prod, Nat.card_zmod]; norm_num

/-- **`C3 ≀ C3` has a small commutator subgroup**: `|W'| ≤ 3²` and `W'` has exponent `3`. -/
theorem wreathC3_smallCommutator :
    Nat.card (commutator WreathC3) ≤ 3 ^ 2 ∧ ∀ e ∈ commutator WreathC3, e ^ 3 = 1 := by
  have hle : commutator WreathC3 ≤ wreathC3_top.ker :=
    Abelianization.commutator_subset_ker wreathC3_top
  refine ⟨(Subgroup.card_le_of_le hle).trans wreathC3_card_ker_top, fun e he => ?_⟩
  obtain ⟨h0, hk⟩ := wreathC3_mem_ker_top (hle he)
  have he' : e = ⟨0, e.v1, e.v2, 0⟩ := WreathC3.ext h0 rfl rfl hk
  rw [he', WreathC3.pow_base, WreathC3.one_def]
  refine WreathC3.ext rfl ?_ ?_ rfl <;>
    simp only [Nat.cast_ofNat, WreathC3.three_eq_zero, zero_mul]

/-- **Every connected Cayley graph on `(C3 ≀ C3) × C2` is Hamiltonian**: `C3 ≀ C3` lies in the
class `|P'| ≤ p²`, `P'` of exponent `p`, outside `NoLiftRemainderMin`. -/
theorem wreathC3_allCayleyHamiltonian : AllCayleyHamiltonian (WreathC3 × C2) := by
  refine allCayleyHamiltonian_of_small_commutator Nat.prime_three (by norm_num) WreathC3
    wreathC3_isPGroup wreathC3_smallCommutator.1 wreathC3_smallCommutator.2 ?_
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, wreathC3_card]
  have : 0 < Fintype.card C2 := Fintype.card_pos
  nlinarith

end WreathSmall

end CayleyPGroupTimesTwo
