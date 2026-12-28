import RotaBinary.ReplacedRowChain
import RotaBinary.OffCoordinateMeetingTriple
import RotaBinary.AllOnesPairPlaced

/-!
# A row `uJ_s` with one vector exchanged, twice beside `(e, e, J - I)`

Let `R = uJ_s[k → v]` (`onesExchangeRow s k v`, that is `Function.update (allOnesRowAt s) k v`) be a
basis. Then `v s = 1` when `k = s` and `v s ≠ v k` when `k ≠ s`, and one of three cases holds
(`onesExchangeRow_cases`):

* `R` is the coordinate basis (`k = s`, `v = e_s`);
* `R` is a row `uJ_u` after an order (`v = J` when `k = s`; `v = e_k` or `v = e_s` when `k ≠ s`);
* the rows `(e, e, J - I, R)` form a chain at row `4`, whatever basis row `4` is.

**The chain law.** The chain of `(e, e, J - I, T)` with the forms `transvectionForm` holds the
replaced vector of `T = replaceAt 0 (e_0 + e_1)` in window `0` beside `e_3`, `e_4` and `J - e_0`, so
by the window-partner law every `replaceAt 0 v` with `v 0 = 1`, `v 1 + v 2 = 1`, `v 5 = v 2` keeps
the chain (`chainWitness_coord_replaceAt`); window `4` holds `e_1` beside `J - e_1` and window `5`
holds `e_3` beside `J - e_3`, so `e_1` or `e_3` may be replaced by `J` as well
(`chainWitness_coord_onesExchangeRow`). A permutation of the coordinates carries these three
representatives to every row of the third case: a vector with `v s = 1` and both values off `s`
has one `1` and two `0`, or two `1` and one `0`, off `s`; a vector with `v k = 1`, `v s = 0` and a
second `1` has two `1` off `{s, k}` (window `4`) or one `1` and two `0` (window `5`).

**Result** (`onesExchangePair_placed`): for all `s t k k' v v'` with both rows bases the frame
`(e, e, J - I, uJ_s[k → v], uJ_t[k' → v'])` is placed: by the chain at the other row when one row
is in the third case, outside the remainder of `R2' 5` when one row is the coordinate
basis, and by `allOnesRowAt_frame_placed` when both rows are rows `uJ_u`. A frame of this family in
the remainder after the chain law has both rows equal to rows `uJ_u` after an order
(`onesExchangePair_chainRemainderSix_allOnes`).

## decide sites

The window values of the fixed orders `transvectionChainOrder` (`single_order_zero_zero`,
`transvectionChainOrder_four_five`), closed statements in `ZMod 2`, inequalities of fixed indices
of `Fin 5` and `Fin 6`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- A value of `ZMod 2` other than `1` is `0` (decide site). -/
theorem zmodTwo_eq_zero_of_ne_one : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by
  decide

/-- Twice a value of `ZMod 2` is `0` (decide site). -/
theorem zmodTwo_add_self : ∀ a : ZMod 2, a + a = 0 := by
  decide

/-- Adding a value twice in `ZMod 2` gives the first summand back (decide site). -/
theorem zmodTwo_add_add_self : ∀ a b : ZMod 2, a + b + b = a := by
  decide

/-- The coordinate row `0` puts `e_3` into window `0` of the chain of `(e, e, J - I, T)` (decide
site). -/
theorem single_order_zero_zero :
    (fun t => (Pi.single t 1 : Fin 6 → ZMod 2)) (transvectionChainOrder 0 0) = Pi.single 3 1 := by
  funext d
  revert d
  decide

/-- Windows `4` and `5`: the transvection row puts `e_1` and `e_3` there, the complement row
`J - e_1` and `J - e_3` (decide site). -/
theorem transvectionChainOrder_four_five :
    transvectionChainOrder 3 4 = 1 ∧ transvectionChainOrder 2 4 = 1 ∧
      transvectionChainOrder 3 5 = 3 ∧ transvectionChainOrder 2 5 = 3 := by
  decide

/-- **Window-partner law with a coefficient**: a partner of the replaced vector in its window may
be added with any coefficient of `ZMod 2`. -/
theorem ChainWitness.add_replaceAt_smul {r0 r1 r2 B : Fin 6 → Fin 6 → ZMod 2}
    {Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)} {σ0 : Fin 5 → Equiv.Perm (Fin 6)} {s c0 : Fin 6}
    {v : Fin 6 → ZMod 2} (h : ChainWitness ![r0, r1, r2, replaceAt s v, B] 4 Φ σ0)
    (hs : σ0 3 c0 = s) {j' : Fin 5} (hj3 : j' ≠ 3) (hj4 : j' ≠ 4) {w : Fin 6 → ZMod 2}
    (hw : ![r0, r1, r2, replaceAt s v, B] j' (σ0 j' c0) = w) (a : ZMod 2) :
    ChainWitness ![r0, r1, r2, replaceAt s (v + a • w), B] 4 Φ σ0 := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with ha | ha
  · rw [ha, zero_smul, add_zero]
    exact h
  · rw [ha, one_smul]
    exact h.add_replaceAt hs hj3 hj4 hw

/-- **The coset of window `0`**: `(e, e, J - I, replaceAt 0 w, B)` keeps the chain of
`(e, e, J - I, T)` for `w = e_0 + e_1 + a e_3 + b e_4 + c (J - e_0)`. -/
theorem chainWitness_coord_replaceAt_coeff (B : Fin 6 → Fin 6 → ZMod 2) (a b c : ZMod 2) :
    ChainWitness ![fun t => Pi.single t 1, fun t => Pi.single t 1, complementBasis,
      replaceAt 0 (Pi.single 0 1 + Pi.single 1 1 + a • Pi.single 3 1 + b • Pi.single 4 1 +
        c • complementBasis 0), B] 4 transvectionForm transvectionChainOrder := by
  have h : ChainWitness ![fun t => Pi.single t 1, fun t => Pi.single t 1, complementBasis,
      replaceAt 0 (Pi.single 0 1 + Pi.single 1 1), B] 4 transvectionForm
      transvectionChainOrder := by
    have h0 := chainWitness_coordTransvectionFrame B
    rw [coordTransvectionFrame, ← transvectionAt_zero_one] at h0
    exact h0
  have h1 := h.add_replaceAt_smul transvectionChainOrder_three_zero (j' := 0) (by decide)
    (by decide) single_order_zero_zero a
  have h2 := h1.add_replaceAt_smul transvectionChainOrder_three_zero (j' := 1) (by decide)
    (by decide) single_window_zero b
  exact h2.add_replaceAt_smul transvectionChainOrder_three_zero (j' := 2) (by decide)
    (by decide) complementBasis_window_zero c

/-- A vector with `v 0 = 1`, `v 1 + v 2 = 1` and `v 5 = v 2` lies in the coset of window `0`. -/
theorem window_zero_decomposition {v : Fin 6 → ZMod 2} (h0 : v 0 = 1) (h12 : v 1 + v 2 = 1)
    (h5 : v 5 = v 2) :
    v = Pi.single 0 1 + Pi.single 1 1 + (v 3 + v 2) • Pi.single 3 1 +
      (v 4 + v 2) • Pi.single 4 1 + v 2 • complementBasis 0 := by
  have h1 : v 1 = 1 + v 2 := by
    rw [← h12]
    exact (zmodTwo_add_add_self _ _).symm
  funext x
  fin_cases x <;> simp [complementBasis, h0, h1, h5, zmodTwo_add_add_self]

/-- **The chain of window `0`** for every `v` with `v 0 = 1`, `v 1 + v 2 = 1`, `v 5 = v 2`. -/
theorem chainWitness_coord_replaceAt (B : Fin 6 → Fin 6 → ZMod 2) {v : Fin 6 → ZMod 2}
    (h0 : v 0 = 1) (h12 : v 1 + v 2 = 1) (h5 : v 5 = v 2) :
    ChainWitness ![fun t => Pi.single t 1, fun t => Pi.single t 1, complementBasis,
      replaceAt 0 v, B] 4 transvectionForm transvectionChainOrder := by
  rw [window_zero_decomposition h0 h12 h5]
  exact chainWitness_coord_replaceAt_coeff B _ _ _

/-- **A complement partner**: if window `c0` holds `e_q` of the replaced row beside `J - e_q`, the
row with `e_q` replaced by `J`, the row `uJ_q[0 → v]`, keeps the chain. -/
theorem chainWitness_coord_onesExchangeRow (B : Fin 6 → Fin 6 → ZMod 2) {q c0 : Fin 6}
    (hq : q ≠ 0) (h3 : transvectionChainOrder 3 c0 = q) (h2 : transvectionChainOrder 2 c0 = q)
    {v : Fin 6 → ZMod 2}
    (h : ChainWitness ![fun t => Pi.single t 1, fun t => Pi.single t 1, complementBasis,
      replaceAt 0 v, B] 4 transvectionForm transvectionChainOrder) :
    ChainWitness ![fun t => Pi.single t 1, fun t => Pi.single t 1, complementBasis,
      onesExchangeRow q 0 v, B] 4 transvectionForm transvectionChainOrder := by
  refine h.add_partner (j := 3) (j' := 2) (by decide) (by decide) (by decide) c0
    (fun i hi => ?_) (fun k hk => ?_) ?_
  · fin_cases i
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hi
    · rfl
  · rw [h3] at hk
    change onesExchangeRow q 0 v k = replaceAt 0 v k
    by_cases hk0 : k = 0
    · rw [hk0, onesExchangeRow, Function.update_self, replaceAt_self]
    · rw [onesExchangeRow, Function.update_of_ne hk0, allOnesRowAt_of_ne hk,
        replaceAt_of_ne v hk0]
  · change onesExchangeRow q 0 v (transvectionChainOrder 3 c0) =
      replaceAt 0 v (transvectionChainOrder 3 c0) + complementBasis (transvectionChainOrder 2 c0)
    rw [h3, h2, onesExchangeRow, Function.update_of_ne hq, replaceAt_of_ne v hq]
    exact allOnesRowAt_self_eq q

/-- The frame `(e, e, U, V, B)` as a vector of rows. -/
theorem twoWindowFrame_eq_vecCons (U V B : Fin 6 → Fin 6 → ZMod 2) :
    twoWindowFrame U V B = ![fun t => Pi.single t 1, fun t => Pi.single t 1, U, V, B] := by
  funext i
  fin_cases i <;> rfl

/-- The coordinate basis is fixed by every permutation of the coordinates. -/
theorem relabelRow_coordinateBasis (π : Equiv.Perm (Fin 6)) :
    relabelRow π (fun t => (Pi.single t 1 : Fin 6 → ZMod 2)) = fun t => Pi.single t 1 :=
  relabelRow_alphabetBasis π none

/-- **A row-`4` chain moves with the coordinates.** -/
theorem codimTwoChain_twoWindowFrame_relabel (π : Equiv.Perm (Fin 6))
    (V0 B0 V B : Fin 6 → Fin 6 → ZMod 2) (hV : V = relabelRow π V0)
    (h : CodimTwoChain (twoWindowFrame complementBasis V0 B0) 4) :
    CodimTwoChain (twoWindowFrame complementBasis V B) 4 := by
  refine codimTwoChain_of_relabelRow (twoWindowFrame complementBasis V0 B0)
    (twoWindowFrame complementBasis V B) 4 1 π (fun i hi => ?_) h
  fin_cases i
  · exact (relabelRow_coordinateBasis π).symm
  · exact (relabelRow_coordinateBasis π).symm
  · exact (relabelRow_complementBasis π).symm
  · exact hV
  · exact absurd rfl hi

/-- **A row-`4` chain survives an order of row `3`.** -/
theorem codimTwoChain_twoWindowFrame_reorder (ρ : Equiv.Perm (Fin 6))
    (V B : Fin 6 → Fin 6 → ZMod 2) (h : CodimTwoChain (twoWindowFrame complementBasis V B) 4) :
    CodimTwoChain (twoWindowFrame complementBasis (fun k => V (ρ k)) B) 4 := by
  have e : twoWindowFrame complementBasis (fun k => V (ρ k)) B =
      fun i k => twoWindowFrame complementBasis V B i (![1, 1, 1, ρ, 1] i k) := by
    funext i k
    fin_cases i <;> rfl
  rw [e]
  exact (codimTwoChain_reindex_iff _ 4 _).2 h

/-- **The replaced row, carried by `π`.** -/
theorem codimTwoChain_replaceAt_of_perm (π : Equiv.Perm (Fin 6)) {v : Fin 6 → ZMod 2}
    (h0 : v (π 0) = 1) (h12 : v (π 1) + v (π 2) = 1) (h5 : v (π 5) = v (π 2))
    (B : Fin 6 → Fin 6 → ZMod 2) :
    CodimTwoChain (twoWindowFrame complementBasis (replaceAt (π 0) v) B) 4 := by
  have hb : CodimTwoChain (twoWindowFrame complementBasis (replaceAt 0 fun x => v (π x)) B) 4 := by
    rw [twoWindowFrame_eq_vecCons]
    exact (chainWitness_coord_replaceAt B (v := fun x => v (π x)) h0 h12 h5).codimTwoChain
  refine codimTwoChain_twoWindowFrame_relabel π _ B _ B ?_ hb
  rw [relabelRow_replaceAt]
  congr 1
  funext x
  simp only [Equiv.apply_symm_apply]

/-- **The exchanged row with `J` at a complement partner, carried by `π`.** -/
theorem codimTwoChain_onesExchangeRow_of_perm (π : Equiv.Perm (Fin 6)) {q c0 : Fin 6}
    (hq : q ≠ 0) (h3 : transvectionChainOrder 3 c0 = q) (h2 : transvectionChainOrder 2 c0 = q)
    {v : Fin 6 → ZMod 2} (h0 : v (π 0) = 1) (h12 : v (π 1) + v (π 2) = 1)
    (h5 : v (π 5) = v (π 2)) (B : Fin 6 → Fin 6 → ZMod 2) :
    CodimTwoChain (twoWindowFrame complementBasis (onesExchangeRow (π q) (π 0) v) B) 4 := by
  have hb : CodimTwoChain
      (twoWindowFrame complementBasis (onesExchangeRow q 0 fun x => v (π x)) B) 4 := by
    rw [twoWindowFrame_eq_vecCons]
    exact (chainWitness_coord_onesExchangeRow B hq h3 h2
      (chainWitness_coord_replaceAt B (v := fun x => v (π x)) h0 h12 h5)).codimTwoChain
  refine codimTwoChain_twoWindowFrame_relabel π _ B _ B ?_ hb
  rw [relabelRow_onesExchangeRow]
  congr 1
  funext x
  simp only [Equiv.apply_symm_apply]

/-- Three points of `Fin 6` leave a fourth. -/
theorem exists_ne_three_fin_six (a b c : Fin 6) : ∃ m : Fin 6, m ≠ a ∧ m ≠ b ∧ m ≠ c := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, b, c} : Finset (Fin 6))) (t := univ)
    (lt_of_le_of_lt Finset.card_le_three (by simp))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  exact ⟨m, hm.1, hm.2.1, hm.2.2⟩

/-- Four points of `Fin 6` leave a fifth. -/
theorem exists_ne_four_fin_six (a b c d : Fin 6) :
    ∃ m : Fin 6, m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ d := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, b, c, d} : Finset (Fin 6))) (t := univ)
    (lt_of_le_of_lt Finset.card_le_four (by simp))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  exact ⟨m, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩

/-- **Every replaced row with both values off its place has a row-`4` chain.** -/
theorem codimTwoChain_replaceAt_of_mixed {s : Fin 6} {v : Fin 6 → ZMod 2} (hs : v s = 1)
    {i j : Fin 6} (hi : i ≠ s) (hvi : v i = 1) (hj : j ≠ s) (hvj : v j = 0)
    (B : Fin 6 → Fin 6 → ZMod 2) :
    CodimTwoChain (twoWindowFrame complementBasis (replaceAt s v) B) 4 := by
  have hij : i ≠ j := fun e => by
    rw [e, hvj] at hvi
    exact zero_ne_one hvi
  obtain ⟨m, hms, hmi, hmj⟩ := exists_ne_three_fin_six s i j
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v m) with hm | hm
  · obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 2, 5] ![s, i, j, m]
      (by decide) (vecFour_injective hi.symm hj.symm hms.symm hij hmi.symm hmj.symm)
    have hπ0 : π 0 = s := hπ 0
    have hπ1 : π 1 = i := hπ 1
    have hπ2 : π 2 = j := hπ 2
    have hπ5 : π 5 = m := hπ 3
    have h := codimTwoChain_replaceAt_of_perm π (v := v) (by rw [hπ0, hs])
      (by rw [hπ1, hπ2, hvi, hvj, add_zero]) (by rw [hπ5, hπ2, hm, hvj]) B
    rwa [hπ0] at h
  · obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 2, 5] ![s, j, i, m]
      (by decide) (vecFour_injective hj.symm hi.symm hms.symm hij.symm hmj.symm hmi.symm)
    have hπ0 : π 0 = s := hπ 0
    have hπ1 : π 1 = j := hπ 1
    have hπ2 : π 2 = i := hπ 2
    have hπ5 : π 5 = m := hπ 3
    have h := codimTwoChain_replaceAt_of_perm π (v := v) (by rw [hπ0, hs])
      (by rw [hπ1, hπ2, hvi, hvj, zero_add]) (by rw [hπ5, hπ2, hm, hvi]) B
    rwa [hπ0] at h

/-- **Every exchanged row `uJ_q[p → v]` with `v p = 1`, `v q = 0` and a second `1` has a row-`4`
chain**: two `1` off `{p, q}` use window `4`, one `1` and two `0` use window `5`. -/
theorem codimTwoChain_onesExchangeRow_of_mixed {p q : Fin 6} {v : Fin 6 → ZMod 2} (hqp : q ≠ p)
    (hp : v p = 1) (hq : v q = 0) {m : Fin 6} (hmp : m ≠ p) (hmq : m ≠ q) (hm : v m = 1)
    (B : Fin 6 → Fin 6 → ZMod 2) :
    CodimTwoChain (twoWindowFrame complementBasis (onesExchangeRow q p v) B) 4 := by
  obtain ⟨h34, h24, h35, h25⟩ := transvectionChainOrder_four_five
  have hwin : ∀ m2 : Fin 6, m2 ≠ p → m2 ≠ q → m2 ≠ m → v m2 = 1 →
      CodimTwoChain (twoWindowFrame complementBasis (onesExchangeRow q p v) B) 4 := by
    intro m2 hm2p hm2q hm2m hvm2
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 2, 5] ![p, q, m, m2]
      (by decide) (vecFour_injective hqp.symm hmp.symm hm2p.symm hmq.symm hm2q.symm hm2m.symm)
    have hπ0 : π 0 = p := hπ 0
    have hπ1 : π 1 = q := hπ 1
    have hπ2 : π 2 = m := hπ 2
    have hπ5 : π 5 = m2 := hπ 3
    have h := codimTwoChain_onesExchangeRow_of_perm π (by decide) h34 h24 (v := v)
      (by rw [hπ0, hp]) (by rw [hπ1, hπ2, hq, hm, zero_add]) (by rw [hπ5, hπ2, hm, hvm2]) B
    rwa [hπ1, hπ0] at h
  obtain ⟨m2, hm2p, hm2q, hm2m⟩ := exists_ne_three_fin_six p q m
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v m2) with hv2 | hv2
  · obtain ⟨m3, hm3p, hm3q, hm3m, hm3m2⟩ := exists_ne_four_fin_six p q m m2
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v m3) with hv3 | hv3
    · obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 2, 3, 5]
        ![p, m, m2, q, m3] (by decide)
        (vecFive_injective hmp.symm hm2p.symm hqp.symm hm3p.symm hm2m.symm hmq hm3m.symm
          hm2q hm3m2.symm hm3q.symm)
      have hπ0 : π 0 = p := hπ 0
      have hπ1 : π 1 = m := hπ 1
      have hπ2 : π 2 = m2 := hπ 2
      have hπ3 : π 3 = q := hπ 3
      have hπ5 : π 5 = m3 := hπ 4
      have h := codimTwoChain_onesExchangeRow_of_perm π (by decide) h35 h25 (v := v)
        (by rw [hπ0, hp]) (by rw [hπ1, hπ2, hm, hv2, add_zero]) (by rw [hπ5, hπ2, hv3, hv2]) B
      rwa [hπ3, hπ0] at h
    · exact hwin m3 hm3p hm3q hm3m hv3
  · exact hwin m2 hm2p hm2q hm2m hv2

/-- A functional that kills every vector of a family of six vectors of `𝔽₂⁶` and is not zero
makes the family dependent. -/
theorem not_linearIndependent_of_dot_eq_zero (R : Fin 6 → Fin 6 → ZMod 2) (f : Fin 6 → ZMod 2)
    (hf : f ≠ 0) (h : ∀ m, ∑ x, R m x * f x = 0) : ¬ LinearIndependent (ZMod 2) R := by
  intro hR
  have hdet := (linearIndependent_iff_det_ne_zero (Matrix.of R)).1 hR
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.1 ⟨f, hf, funext fun m => h m⟩)

/-- The functional `x ↦ x a + x b`. -/
theorem sum_mul_single_add_single (u : Fin 6 → ZMod 2) (a b : Fin 6) (f : Fin 6 → ZMod 2)
    (hf : f = Pi.single a 1 + Pi.single b 1) : ∑ x, u x * f x = u a + u b := by
  subst hf
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Basis condition at the place of `J`**: a basis `uJ_s[s → v]` has `v s = 1`. -/
theorem apply_self_of_linearIndependent_onesExchangeRow {s : Fin 6} {v : Fin 6 → ZMod 2}
    (h : LinearIndependent (ZMod 2) (onesExchangeRow s s v)) : v s = 1 := by
  by_contra hv
  have hv0 : v s = 0 := zmodTwo_eq_zero_of_ne_one _ hv
  refine not_linearIndependent_of_dot_eq_zero _ (Pi.single s 1) (fun e => ?_) (fun m => ?_) h
  · have h1 := congrFun e s
    simp at h1
  · simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    by_cases hms : m = s
    · rw [hms, onesExchangeRow, Function.update_self, hv0]
    · rw [onesExchangeRow, Function.update_of_ne hms, allOnesRowAt_of_ne hms,
        Pi.single_eq_of_ne (Ne.symm hms)]

/-- **Basis condition off the place of `J`**: a basis `uJ_s[k → v]` with `k ≠ s` has
`v s ≠ v k`. -/
theorem ne_of_linearIndependent_onesExchangeRow {s k : Fin 6} (hks : k ≠ s)
    {v : Fin 6 → ZMod 2} (h : LinearIndependent (ZMod 2) (onesExchangeRow s k v)) :
    v s ≠ v k := by
  intro hv
  refine not_linearIndependent_of_dot_eq_zero _ (Pi.single s 1 + Pi.single k 1) (fun e => ?_)
    (fun m => ?_) h
  · have h1 := congrFun e s
    simp [hks.symm] at h1
  · rw [sum_mul_single_add_single _ s k _ rfl]
    by_cases hmk : m = k
    · rw [hmk, onesExchangeRow, Function.update_self, hv]
      exact zmodTwo_add_self _
    · by_cases hms : m = s
      · rw [hms, onesExchangeRow, Function.update_of_ne hks.symm, allOnesRowAt_self]
        exact zmodTwo_add_self 1
      · rw [onesExchangeRow, Function.update_of_ne hmk, allOnesRowAt_of_ne hms,
          Pi.single_eq_of_ne (Ne.symm hms), Pi.single_eq_of_ne (Ne.symm hmk), add_zero]

/-- **The three cases at `k = s`.** -/
theorem onesExchangeRow_self_cases (s : Fin 6) (v : Fin 6 → ZMod 2)
    (hli : LinearIndependent (ZMod 2) (onesExchangeRow s s v)) :
    (∀ B, CodimTwoChain (twoWindowFrame complementBasis (onesExchangeRow s s v) B) 4) ∨
      (onesExchangeRow s s v = fun t => Pi.single t 1) ∨
      ∃ (u : Fin 6) (ρ : Equiv.Perm (Fin 6)),
        ∀ m, onesExchangeRow s s v (ρ m) = allOnesRowAt u m := by
  have hs := apply_self_of_linearIndependent_onesExchangeRow hli
  have hrep : onesExchangeRow s s v = replaceAt s v := by
    funext m
    by_cases hm : m = s
    · rw [hm, onesExchangeRow, Function.update_self, replaceAt_self]
    · rw [onesExchangeRow, Function.update_of_ne hm, allOnesRowAt_of_ne hm, replaceAt_of_ne v hm]
  by_cases he : v = Pi.single s 1
  · refine Or.inr (Or.inl ?_)
    rw [hrep, he]
    funext m
    by_cases hm : m = s
    · rw [hm, replaceAt_self]
    · rw [replaceAt_of_ne _ hm]
  by_cases hJ : v = fun _ => 1
  · refine Or.inr (Or.inr ⟨s, 1, fun m => ?_⟩)
    rw [Equiv.Perm.one_apply, onesExchangeRow, hJ]
    by_cases hm : m = s
    · rw [hm, Function.update_self, allOnesRowAt_self]
    · rw [Function.update_of_ne hm]
  refine Or.inl fun B => ?_
  obtain ⟨i, hi, hvi⟩ : ∃ i, i ≠ s ∧ v i = 1 := by
    by_contra hno
    apply he
    funext x
    by_cases hx : x = s
    · rw [hx, hs, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hx]
      exact zmodTwo_eq_zero_of_ne_one _ fun h1 => hno ⟨x, hx, h1⟩
  obtain ⟨j, hj, hvj⟩ : ∃ j, j ≠ s ∧ v j = 0 := by
    by_contra hno
    apply hJ
    funext x
    by_cases hx : x = s
    · rw [hx, hs]
    · exact zmod_two_eq_one_of_ne_zero _ fun h0 => hno ⟨x, hx, h0⟩
  rw [hrep]
  exact codimTwoChain_replaceAt_of_mixed hs hi hvi hj hvj B

/-- **The three cases of a row `uJ_s[k → v]`**: a row-`4` chain for every row `4`, the coordinate
basis, or a row `uJ_u` after an order. -/
theorem onesExchangeRow_cases (s k : Fin 6) (v : Fin 6 → ZMod 2)
    (hli : LinearIndependent (ZMod 2) (onesExchangeRow s k v)) :
    (∀ B, CodimTwoChain (twoWindowFrame complementBasis (onesExchangeRow s k v) B) 4) ∨
      (onesExchangeRow s k v = fun t => Pi.single t 1) ∨
      ∃ (u : Fin 6) (ρ : Equiv.Perm (Fin 6)),
        ∀ m, onesExchangeRow s k v (ρ m) = allOnesRowAt u m := by
  rcases eq_or_ne k s with rfl | hks
  · exact onesExchangeRow_self_cases _ _ hli
  have hne := ne_of_linearIndependent_onesExchangeRow hks hli
  by_cases hek : v = Pi.single k 1
  · refine Or.inr (Or.inr ⟨s, 1, fun m => ?_⟩)
    have e : onesExchangeRow s k v = allOnesRowAt s := by
      rw [onesExchangeRow, hek, ← allOnesRowAt_of_ne hks, Function.update_eq_self]
    rw [e, Equiv.Perm.one_apply]
  by_cases hes : v = Pi.single s 1
  · refine Or.inr (Or.inr ⟨k, Equiv.swap s k, fun m => ?_⟩)
    have e : onesExchangeRow k s v = allOnesRowAt k := by
      rw [onesExchangeRow, hes, ← allOnesRowAt_of_ne hks.symm, Function.update_eq_self]
    rw [onesExchangeRow_swap, e]
  refine Or.inl fun B => ?_
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v k) with hk | hk
  · have hs : v s = 1 := zmod_two_eq_one_of_ne_zero _ fun h0 => hne (h0.trans hk.symm)
    obtain ⟨m, hm, hvm⟩ : ∃ m, m ≠ s ∧ v m = 1 := by
      by_contra hno
      apply hes
      funext x
      by_cases hx : x = s
      · rw [hx, hs, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hx]
        exact zmodTwo_eq_zero_of_ne_one _ fun h1 => hno ⟨x, hx, h1⟩
    have hmk : m ≠ k := fun e => by
      rw [e, hk] at hvm
      exact zero_ne_one hvm
    have e : onesExchangeRow s k v = fun m => onesExchangeRow k s v (Equiv.swap k s m) :=
      funext fun m => (onesExchangeRow_swap k s v m).symm
    rw [e]
    exact codimTwoChain_twoWindowFrame_reorder _ _ _
      (codimTwoChain_onesExchangeRow_of_mixed hks hs hk hm hmk hvm B)
  · have hs : v s = 0 := zmodTwo_eq_zero_of_ne_one _ fun h1 => hne (h1.trans hk.symm)
    obtain ⟨m, hm, hvm⟩ : ∃ m, m ≠ k ∧ v m = 1 := by
      by_contra hno
      apply hek
      funext x
      by_cases hx : x = k
      · rw [hx, hk, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hx]
        exact zmodTwo_eq_zero_of_ne_one _ fun h1 => hno ⟨x, hx, h1⟩
    have hms : m ≠ s := fun e => by
      rw [e, hs] at hvm
      exact zero_ne_one hvm
    exact codimTwoChain_onesExchangeRow_of_mixed hks.symm hk hs hm hms hvm B

/-- The rows of `(e, e, J - I, V, W)` are bases when `V` and `W` are. -/
theorem linearIndependent_twoWindowFrame_rows {V W : Fin 6 → Fin 6 → ZMod 2}
    (hV : LinearIndependent (ZMod 2) V) (hW : LinearIndependent (ZMod 2) W) :
    ∀ i, LinearIndependent (ZMod 2) (twoWindowFrame complementBasis V W i) := by
  intro i
  fin_cases i
  · exact linearIndependent_alphabetBasis none
  · exact linearIndependent_alphabetBasis none
  · exact linearIndependent_complementBasis ⟨3, rfl⟩
  · exact hV
  · exact hW

/-- Exchanging the rows `3` and `4`. -/
theorem twoWindowFrame_swap_three_four (V W : Fin 6 → Fin 6 → ZMod 2) :
    (fun i => twoWindowFrame complementBasis W V (Equiv.swap (3 : Fin 5) 4 i)) =
      twoWindowFrame complementBasis V W := by
  funext i
  fin_cases i <;> rfl

/-- A row-`4` chain of `(e, e, J - I, W, -)` is a row-`3` chain of `(e, e, J - I, V, W)`. -/
theorem codimTwoChain_three_of_chain_four {V W : Fin 6 → Fin 6 → ZMod 2}
    (hc : ∀ B, CodimTwoChain (twoWindowFrame complementBasis W B) 4) :
    CodimTwoChain (twoWindowFrame complementBasis V W) 3 := by
  have h := (codimTwoChain_perm_rows_iff (twoWindowFrame complementBasis W V)
    (Equiv.swap 3 4) 3).2 (by rw [Equiv.swap_apply_left]; exact hc V)
  rwa [twoWindowFrame_swap_three_four] at h

theorem placed_twoWindowFrame_of_chain_three {V W : Fin 6 → Fin 6 → ZMod 2}
    (hc : ∀ B, CodimTwoChain (twoWindowFrame complementBasis V B) 4)
    (hW : LinearIndependent (ZMod 2) W) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (twoWindowFrame complementBasis V W) σ) :=
  exists_columnNormal_of_codimTwoChain _ 4 (hc W) (by rw [twoWindowFrame_four]; exact hW)

theorem placed_twoWindowFrame_of_chain_four {V W : Fin 6 → Fin 6 → ZMod 2}
    (hc : ∀ B, CodimTwoChain (twoWindowFrame complementBasis W B) 4)
    (hV : LinearIndependent (ZMod 2) V) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (twoWindowFrame complementBasis V W) σ) :=
  exists_columnNormal_of_codimTwoChain _ 3 (codimTwoChain_three_of_chain_four hc)
    (by rw [twoWindowFrame_three]; exact hV)

theorem placed_twoWindowFrame_of_single_three {V W : Fin 6 → Fin 6 → ZMod 2}
    (hV : LinearIndependent (ZMod 2) V) (hW : LinearIndependent (ZMod 2) W)
    (he : V = fun t => Pi.single t 1) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (twoWindowFrame complementBasis V W) σ) :=
  exists_columnNormal_of_not_remainderSix _ (linearIndependent_twoWindowFrame_rows hV hW)
    (not_remainderSix_twoWindowFrame_of_single_three complementBasis V W 1
      fun t => by rw [he]; rfl)

theorem placed_twoWindowFrame_of_single_four {V W : Fin 6 → Fin 6 → ZMod 2}
    (hV : LinearIndependent (ZMod 2) V) (hW : LinearIndependent (ZMod 2) W)
    (he : W = fun t => Pi.single t 1) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (twoWindowFrame complementBasis V W) σ) :=
  exists_columnNormal_of_not_remainderSix _ (linearIndependent_twoWindowFrame_rows hV hW)
    (not_remainderSix_twoWindowFrame_of_single complementBasis V W 1 fun t => by rw [he]; rfl)

theorem placed_twoWindowFrame_of_allOnes {V W : Fin 6 → Fin 6 → ZMod 2} {u u' : Fin 6}
    {ρ ρ' : Equiv.Perm (Fin 6)} (hV : ∀ m, V (ρ m) = allOnesRowAt u m)
    (hW : ∀ m, W (ρ' m) = allOnesRowAt u' m) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (twoWindowFrame complementBasis V W) σ) := by
  obtain ⟨σ, hσ⟩ := allOnesRowAt_frame_placed u u'
  have e : twoWindowFrame complementBasis (allOnesRowAt u) (allOnesRowAt u') =
      fun i k => twoWindowFrame complementBasis V W i (![1, 1, 1, ρ, ρ'] i k) := by
    funext i k
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact (hV k).symm
    · exact (hW k).symm
  rw [e, columnNormal_reorder] at hσ
  exact ⟨_, hσ⟩

/-- **Two rows `uJ_s` with one vector exchanged are placed**: for all `s t k k' v v'` with both
rows bases, the frame `(e, e, J - I, uJ_s[k → v], uJ_t[k' → v'])` has independent column
normals. -/
theorem onesExchangePair_placed (s t k k' : Fin 6) (v v' : Fin 6 → ZMod 2)
    (hV : LinearIndependent (ZMod 2) (Function.update (allOnesRowAt s) k v))
    (hW : LinearIndependent (ZMod 2) (Function.update (allOnesRowAt t) k' v')) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (twoWindowFrame complementBasis (Function.update (allOnesRowAt s) k v)
        (Function.update (allOnesRowAt t) k' v')) σ) := by
  change LinearIndependent (ZMod 2) (onesExchangeRow s k v) at hV
  change LinearIndependent (ZMod 2) (onesExchangeRow t k' v') at hW
  change ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
    (columnNormal (twoWindowFrame complementBasis (onesExchangeRow s k v)
      (onesExchangeRow t k' v')) σ)
  rcases onesExchangeRow_cases s k v hV with hc | he | ⟨u, ρ, hu⟩
  · exact placed_twoWindowFrame_of_chain_three hc hW
  · exact placed_twoWindowFrame_of_single_three hV hW he
  · rcases onesExchangeRow_cases t k' v' hW with hc' | he' | ⟨u', ρ', hu'⟩
    · exact placed_twoWindowFrame_of_chain_four hc' hV
    · exact placed_twoWindowFrame_of_single_four hV hW he'
    · exact placed_twoWindowFrame_of_allOnes hu hu'

/-- **The family in the remainder after the chain law**: a frame
`(e, e, J - I, uJ_s[k → v], uJ_t[k' → v'])` of the remainder after the chain law has both rows
equal to rows `uJ_u` after an order. -/
theorem onesExchangePair_chainRemainderSix_allOnes (s t k k' : Fin 6) (v v' : Fin 6 → ZMod 2)
    (hR : ChainRemainderSix
      (twoWindowFrame complementBasis (onesExchangeRow s k v) (onesExchangeRow t k' v'))) :
    (∃ (u : Fin 6) (ρ : Equiv.Perm (Fin 6)),
      ∀ m, onesExchangeRow s k v (ρ m) = allOnesRowAt u m) ∧
      ∃ (u : Fin 6) (ρ : Equiv.Perm (Fin 6)),
        ∀ m, onesExchangeRow t k' v' (ρ m) = allOnesRowAt u m := by
  have hV : LinearIndependent (ZMod 2) (onesExchangeRow s k v) := by
    have h := hR.1.1 3
    rwa [twoWindowFrame_three] at h
  have hW : LinearIndependent (ZMod 2) (onesExchangeRow t k' v') := by
    have h := hR.1.1 4
    rwa [twoWindowFrame_four] at h
  refine ⟨?_, ?_⟩
  · rcases onesExchangeRow_cases s k v hV with hc | he | h
    · exact absurd (hc _) (hR.2 4)
    · exact absurd hR.1 (not_remainderSix_twoWindowFrame_of_single_three complementBasis _ _ 1
        fun t => by rw [he]; rfl)
    · exact h
  · rcases onesExchangeRow_cases t k' v' hW with hc | he | h
    · exact absurd (codimTwoChain_three_of_chain_four hc) (hR.2 3)
    · exact absurd hR.1 (not_remainderSix_twoWindowFrame_of_single complementBasis _ _ 1
        fun t => by rw [he]; rfl)
    · exact h

end RotaBinary
