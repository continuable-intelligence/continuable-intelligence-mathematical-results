import RotaBinary.ChainRemainder
import RotaBinary.ColumnKernel
import RotaBinary.ComplementFrame

/-!
# Frames with all rows but two on the coordinate basis have no chain

Let all rows of a frame of `n` bases of `𝔽₂^(n+1)` other than `i0` and `i1` be the coordinate
basis in some order, and let every coordinate vanish on at most one vector of the row `i1`, as for
the complement basis `J - e_t`. Then the companions of `i0` admit no cyclic chain of
codimension two, for every `n ≥ 3` (`not_codimTwoChain_of_coordinate_rows`,
`not_codimTwoChain_coordinate_complement`).

In a chain the row `φ c` of `Φ` vanishes on the coordinate vectors of the columns `c - 1`
and `c`; these are `n - 2` distinct coordinates in each column, so the support `T` of
`φ c` has at most three elements, and at least two because of the row `i1`. If the weight
of `φ c` is odd, then `T` has three elements and is the complement of both columns, so the
forms `φ (c + 1)` and `φ (c - 1)` live on `T` with at least two points each. Counting the
pairs (row, column) whose coordinate lies in `T` gives `3 (n - 2)` by rows and at most
`3 (n + 1) - 10` by columns. Hence every row of `Φ` has even weight, `Φ` kills the
all-ones vector, and `Φ` is singular.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- **Coordinate rows exclude a chain.** If every row other than `i0` and `i1` is the
coordinate basis in some order and every coordinate vanishes on at most one vector of the row
`i1`, then there is no chain of codimension two at `i0`. -/
theorem not_codimTwoChain_of_coordinate_rows {n : ℕ} (hn : 3 ≤ n)
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 i1 : Fin n) (h10 : i1 ≠ i0)
    (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i, i ≠ i0 → i ≠ i1 → ∀ k, A i (π i k) = Pi.single k 1)
    (hH : ∀ d k k', A i1 k d = 0 → A i1 k' d = 0 → k = k') :
    ¬ CodimTwoChain A i0 := by
  classical
  rintro ⟨Φ, σ0, hΦ, hker, hind⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin n → Fin (n + 1) → Fin (n + 1),
      ∀ i a, ρ i a = ((σ0 i).trans (π i).symm) a :=
    ⟨fun i a => ((σ0 i).trans (π i).symm) a, fun _ _ => rfl⟩
  obtain ⟨Rs, hRs⟩ : ∃ Rs : Finset (Fin n), Rs = (univ.erase i0).erase i1 := ⟨_, rfl⟩
  have hmemRs : ∀ i, i ∈ Rs → i ≠ i0 ∧ i ≠ i1 := by
    intro i hi
    rw [hRs, mem_erase, mem_erase] at hi
    exact ⟨hi.2.1, hi.1⟩
  have hcardRs : Rs.card = n - 2 := by
    rw [hRs, card_erase_of_mem (mem_erase.2 ⟨h10, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  have hcol : ∀ c j : Fin (n + 1), (Φ *ᵥ Pi.single j 1) c = Φ c j := by
    intro c j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hrow : ∀ i ∈ Rs, ∀ a, A i (σ0 i a) = Pi.single (ρ i a) 1 := by
    intro i hi a
    rw [hρ, Equiv.trans_apply]
    have h := hA i (hmemRs i hi).1 (hmemRs i hi).2 ((π i).symm (σ0 i a))
    rwa [Equiv.apply_symm_apply] at h
  have hzero : ∀ i ∈ Rs, ∀ a, Φ a (ρ i a) = 0 ∧ Φ (a + 1) (ρ i a) = 0 := by
    intro i hi a
    have h := hker a i (hmemRs i hi).1
    rwa [hrow i hi a, hcol, hcol] at h
  have hinj : ∀ a, Set.InjOn (fun i => ρ i a) Rs := by
    intro a i hi i' hi' e
    have h1 : (⟨i, (hmemRs i hi).1⟩ : {i // i ≠ i0}) = ⟨i', (hmemRs i' hi').1⟩ := by
      apply (hind a).injective
      change A i (σ0 i a) = A i' (σ0 i' a)
      rw [hrow i hi a, hrow i' hi' a]
      exact congrArg (fun d => (Pi.single d (1 : ZMod 2) : Fin (n + 1) → ZMod 2)) e
    exact congrArg Subtype.val h1
  have h1 : (1 : Fin (n + 1)) ≠ 0 := by
    rw [Ne, Fin.one_eq_zero_iff]
    omega
  have h2 : (1 + 1 : Fin (n + 1)) ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n + 1),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 1)] at h'
    omega
  have h3 : (1 + 1 + 1 : Fin (n + 1)) ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_add, Fin.val_one', Fin.val_zero,
      Nat.mod_eq_of_lt (by omega : 1 < n + 1), Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 1),
      Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < n + 1)] at h'
    omega
  have hsupp : ∀ c, ∃ d d', d ≠ d' ∧ Φ c d ≠ 0 ∧ Φ c d' ≠ 0 := by
    intro c
    obtain ⟨d, hd⟩ : ∃ d, Φ c d ≠ 0 := by
      by_contra h
      exact hΦ (Matrix.det_eq_zero_of_row_eq_zero c fun j => not_not.1 fun hj => h ⟨j, hj⟩)
    by_contra hno
    have hform : ∀ v : Fin (n + 1) → ZMod 2, (Φ *ᵥ v) c = v d := by
      intro v
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single d (fun d' _ hd' => by
          rw [not_not.1 fun h' => hno ⟨d, d', Ne.symm hd', hd, h'⟩, zero_mul])
        (fun h => absurd (mem_univ d) h), zmod_two_eq_one_of_ne_zero _ hd, one_mul]
    have ha := (hker c i1 h10).1
    have hb := (hker (c - 1) i1 h10).2
    rw [sub_add_cancel] at hb
    rw [hform] at ha hb
    have hcc : c = c - 1 := (σ0 i1).injective (hH d _ _ ha hb)
    exact h1 (sub_eq_self.1 hcc.symm)
  have heven : ∀ c, ∑ d, Φ c d = 0 := by
    intro c
    by_contra hne
    obtain ⟨T, hT⟩ : ∃ T : Finset (Fin (n + 1)), T = univ.filter (fun d => Φ c d ≠ 0) :=
      ⟨_, rfl⟩
    have hmemT : ∀ d, d ∈ T ↔ Φ c d ≠ 0 := by
      intro d
      rw [hT, mem_filter]
      simp only [mem_univ, true_and]
    have hsumT : ∑ d, Φ c d = (T.card : ZMod 2) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, hT, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : Φ c d = 0
      · rw [if_neg (not_not.2 h), h]
      · rw [if_pos h, zmod_two_eq_one_of_ne_zero _ h]
    have hpar : (T.card : ZMod 2) ≠ 0 := by
      rw [← hsumT]
      exact hne
    have hT2 : 1 < T.card := by
      obtain ⟨d, d', hdd, hd, hd'⟩ := hsupp c
      exact one_lt_card.2 ⟨d, (hmemT d).2 hd, d', (hmemT d').2 hd', hdd⟩
    have hcover : ∀ a, (∀ i ∈ Rs, Φ c (ρ i a) = 0) →
        T.card ≤ 3 ∧ (T.card = 3 → ∀ d, d ∉ T → ∃ i ∈ Rs, ρ i a = d) := by
      intro a ha
      have hdisj : Disjoint (Rs.image fun i => ρ i a) T := by
        rw [disjoint_left]
        intro d hd hdT
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hd
        exact (hmemT _).1 hdT (ha i hi)
      have hcard : (Rs.image fun i => ρ i a).card = n - 2 := by
        rw [card_image_of_injOn (hinj a), hcardRs]
      have hu := card_union_of_disjoint hdisj
      have hle := card_le_univ ((Rs.image fun i => ρ i a) ∪ T)
      rw [Fintype.card_fin] at hle
      refine ⟨by omega, fun h3' d hd => ?_⟩
      have huniv : (Rs.image fun i => ρ i a) ∪ T = univ :=
        eq_univ_of_card _ (by rw [hu, hcard, h3', Fintype.card_fin]; omega)
      have hdu : d ∈ (Rs.image fun i => ρ i a) ∪ T := by
        rw [huniv]
        exact mem_univ d
      rcases mem_union.1 hdu with h | h
      · obtain ⟨i, hi, e⟩ := mem_image.1 h
        exact ⟨i, hi, e⟩
      · exact absurd h hd
    have hc0 : ∀ i ∈ Rs, Φ c (ρ i c) = 0 := fun i hi => (hzero i hi c).1
    have hc1 : ∀ i ∈ Rs, Φ c (ρ i (c - 1)) = 0 := by
      intro i hi
      have h := (hzero i hi (c - 1)).2
      rwa [sub_add_cancel] at h
    have hT3 : T.card = 3 := by
      have hle := (hcover c hc0).1
      rcases (by omega : T.card = 2 ∨ T.card = 3) with h | h
      · exfalso
        apply hpar
        rw [h]
        exact ZMod.natCast_self 2
      · exact h
    have hnext : ∀ d, Φ (c + 1) d ≠ 0 → d ∈ T := by
      intro d hd
      by_contra hdT
      obtain ⟨i, hi, rfl⟩ := (hcover c hc0).2 hT3 d hdT
      exact hd (hzero i hi c).2
    have hprev : ∀ d, Φ (c - 1) d ≠ 0 → d ∈ T := by
      intro d hd
      by_contra hdT
      obtain ⟨i, hi, rfl⟩ := (hcover (c - 1) hc1).2 hT3 d hdT
      exact hd (hzero i hi (c - 1)).1
    have hle3 : ∀ a, (Rs.filter fun i => ρ i a ∈ T).card ≤ 3 := by
      intro a
      rw [← hT3]
      exact card_le_card_of_injOn (fun i => ρ i a)
        (by intro i hi; exact (mem_filter.1 hi).2)
        (by intro i hi i' hi' e; exact hinj a (mem_filter.1 hi).1 (mem_filter.1 hi').1 e)
    have hzeroCol : ∀ a, (∀ i ∈ Rs, Φ c (ρ i a) = 0) →
        (Rs.filter fun i => ρ i a ∈ T).card = 0 := by
      intro a ha
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i hi hiT
      exact (hmemT _).1 hiT (ha i hi)
    have hone : ∀ a b, (∀ i ∈ Rs, Φ b (ρ i a) = 0) → (∀ d, Φ b d ≠ 0 → d ∈ T) →
        (Rs.filter fun i => ρ i a ∈ T).card ≤ 1 := by
      intro a b hza hsb
      obtain ⟨d, d', hdd, hd, hd'⟩ := hsupp b
      have hgt : 1 < (T.filter fun x => ¬ Φ b x = 0).card :=
        one_lt_card.2 ⟨d, mem_filter.2 ⟨hsb d hd, hd⟩, d', mem_filter.2 ⟨hsb d' hd', hd'⟩, hdd⟩
      have hsplit : (T.filter fun x => Φ b x = 0).card + (T.filter fun x => ¬ Φ b x = 0).card =
          T.card :=
        card_filter_add_card_filter_not _
      have hle : (Rs.filter fun i => ρ i a ∈ T).card ≤ (T.filter fun x => Φ b x = 0).card :=
        card_le_card_of_injOn (fun i => ρ i a)
          (by intro i hi; exact mem_filter.2 ⟨(mem_filter.1 hi).2, hza i (mem_filter.1 hi).1⟩)
          (by intro i hi i' hi' e; exact hinj a (mem_filter.1 hi).1 (mem_filter.1 hi').1 e)
      omega
    have hrowc : ∀ i, (univ.filter fun a => ρ i a ∈ T).card = 3 := by
      intro i
      rw [← hT3]
      have e : (univ.filter fun a => ρ i a ∈ T) = T.image ((σ0 i).trans (π i).symm).symm := by
        ext a
        simp only [mem_filter, mem_univ, true_and, mem_image, hρ]
        constructor
        · intro ha
          exact ⟨_, ha, Equiv.symm_apply_apply _ a⟩
        · rintro ⟨d, hd, rfl⟩
          rwa [Equiv.apply_symm_apply]
      rw [e, card_image_of_injective _ (Equiv.injective _)]
    have hdc : ∑ i ∈ Rs, (univ.filter fun a => ρ i a ∈ T).card =
        ∑ a, (Rs.filter fun i => ρ i a ∈ T).card := by
      simp only [card_filter]
      exact sum_comm
    have hsumL : ∑ a, (Rs.filter fun i => ρ i a ∈ T).card = (n - 2) * 3 := by
      rw [← hdc, sum_congr rfl fun i _ => hrowc i, sum_const, hcardRs, smul_eq_mul]
    have D01 : c ≠ c - 1 := fun e => h1 (sub_eq_self.1 e.symm)
    have D02 : c ≠ c + 1 := fun e => h1 (add_left_cancel ((add_zero c).trans e)).symm
    have D03 : c ≠ c - 1 - 1 := by
      intro e
      rw [sub_sub] at e
      exact h2 (sub_eq_self.1 e.symm)
    have D12 : c - 1 ≠ c + 1 := by
      intro e
      apply h2
      have e' : c + (1 + 1) = c + 0 := by
        rw [add_zero]
        calc c + (1 + 1) = c + 1 + 1 := by abel
          _ = c - 1 + 1 := by rw [e]
          _ = c := by abel
      exact add_left_cancel e'
    have D13 : c - 1 ≠ c - 1 - 1 := fun e => h1 (sub_eq_self.1 e.symm)
    have D23 : c + 1 ≠ c - 1 - 1 := by
      intro e
      apply h3
      have e' : c + (1 + 1 + 1) = c + 0 := by
        rw [add_zero]
        calc c + (1 + 1 + 1) = c + 1 + 1 + 1 := by abel
          _ = c - 1 - 1 + 1 + 1 := by rw [e]
          _ = c := by abel
      exact add_left_cancel e'
    have g0 := hzeroCol c hc0
    have g1 := hzeroCol (c - 1) hc1
    have g2 := hone (c + 1) (c + 1) (fun i hi => (hzero i hi (c + 1)).1) hnext
    have g3 : (Rs.filter fun i => ρ i (c - 1 - 1) ∈ T).card ≤ 1 := by
      refine hone (c - 1 - 1) (c - 1) (fun i hi => ?_) hprev
      have h := (hzero i hi (c - 1 - 1)).2
      rwa [sub_add_cancel] at h
    have hpt : ∀ a, (Rs.filter fun i => ρ i a ∈ T).card +
        ((if a = c then 3 else 0) + (if a = c - 1 then 3 else 0) + (if a = c + 1 then 2 else 0) +
          (if a = c - 1 - 1 then 2 else 0)) ≤ 3 := by
      intro a
      by_cases e0 : a = c
      · rw [e0, if_pos rfl, if_neg D01, if_neg D02, if_neg D03]
        omega
      by_cases e1 : a = c - 1
      · rw [e1, if_neg (Ne.symm D01), if_pos rfl, if_neg D12, if_neg D13]
        omega
      by_cases e2 : a = c + 1
      · rw [e2, if_neg (Ne.symm D02), if_neg (Ne.symm D12), if_pos rfl, if_neg D23]
        omega
      by_cases e3 : a = c - 1 - 1
      · rw [e3, if_neg (Ne.symm D03), if_neg (Ne.symm D13), if_neg (Ne.symm D23), if_pos rfl]
        omega
      rw [if_neg e0, if_neg e1, if_neg e2, if_neg e3]
      have := hle3 a
      omega
    have hsumH : ∑ a : Fin (n + 1), ((if a = c then 3 else 0) + (if a = c - 1 then 3 else 0) +
        (if a = c + 1 then 2 else 0) + (if a = c - 1 - 1 then 2 else 0) : ℕ) = 10 := by
      simp [Finset.sum_add_distrib]
    have htot := Finset.sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin (n + 1)))) => hpt a
    rw [Finset.sum_add_distrib, hsumL, hsumH, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at htot
    omega
  apply hΦ
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ => 1, fun h => by simpa using congrFun h 0, ?_⟩
  funext c
  simpa [Matrix.mulVec, dotProduct] using heven c

/-- **The coordinate frame with one complement row has no chain**: rows other than `i0` and
`i1` the coordinate basis, row `i1` the complement basis `J - e_t`, any row `i0`. -/
theorem not_codimTwoChain_coordinate_complement {n : ℕ} (hn : 3 ≤ n) (i0 i1 : Fin n)
    (h10 : i1 ≠ i0) (B : Fin (n + 1) → Fin (n + 1) → ZMod 2) :
    ¬ CodimTwoChain (fun i k => if i = i0 then B k else if i = i1 then complementBasis k
      else Pi.single k 1) i0 := by
  refine not_codimTwoChain_of_coordinate_rows hn _ i0 i1 h10 (fun _ => 1) ?_ ?_
  · intro i hi0 hi1 k
    simp only [hi0, hi1, if_false, Equiv.Perm.coe_one, id]
  · intro d k k' hk hk'
    simp only [h10, if_false, if_true] at hk hk'
    exact (eq_of_complementBasis_eq_zero hk).symm.trans (eq_of_complementBasis_eq_zero hk')

end RotaBinary
