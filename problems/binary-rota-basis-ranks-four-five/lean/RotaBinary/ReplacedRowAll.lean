import RotaBinary.ReplacedRowChain
import RotaBinary.AlphabetRepeatedLabels

/-!
# Every replaced coordinate row beside three alphabet rows

For a vector with `v s = 1` the support `S = {d ≠ s | v d = 1}` and the zero set
`Z = {d | v d = 0}` partition the coordinates other than `s`, so `|S| + |Z| = 5` and the vector
has one of six forms (`replacedVector_forms`): `e_s`, `e_s + e_t`, `e_s + e_t + e_u` (read from
`S`), `J + e_t + e_u`, `J + e_t`, `J` (read from `Z`). Two of them are alphabet vectors,
`e_s = unitOrOnes (some s)` and `J = unitOrOnes none`; then the frame is an alphabet frame whose
labels repeat at most twice, and it has no chain. The other four are the weights two to five,
each with a chain. So a frame `(J - I, B_(b 0), B_(b 1), B_(b 2), replaceAt s v)` with distinct
labels has a chain exactly when `v` is no alphabet vector
(`exists_codimTwoChain_replacedRowFrame_iff`), and it is placed for every `v` with `v s = 1`
(`replacedRowFrame_placed`).

## decide sites

The two values of `ZMod 2`, the sum `1 + 1` in `ZMod 2`, distinct positions of `Fin 3`.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- **Support-count law.** A vector with `v s = 1` is `e_s`, `J`, or one of `e_s + e_t`,
`e_s + e_t + e_u`, `J + e_t + e_u`, `J + e_t` with `s, t, u` distinct (decide sites: the two
values of `ZMod 2` and `1 + 1 = 0`). -/
theorem replacedVector_forms {s : Fin 6} {v : Fin 6 → ZMod 2} (hv : v s = 1) :
    v = unitOrOnes (some s) ∨ v = unitOrOnes none ∨
      (∃ t, s ≠ t ∧ v = Pi.single s 1 + Pi.single t 1) ∨
      (∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u ∧ v = Pi.single s 1 + Pi.single t 1 + Pi.single u 1) ∨
      (∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u ∧ v = (fun _ => 1) + Pi.single t 1 + Pi.single u 1) ∨
      (∃ t, s ≠ t ∧ v = (fun _ => 1) + Pi.single t 1) := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h10 : (1 : ZMod 2) + 1 = 0 := by decide
  let S : Finset (Fin 6) := univ.filter fun d => d ≠ s ∧ v d = 1
  let Z : Finset (Fin 6) := univ.filter fun d => v d = 0
  have hmS : ∀ d, d ∈ S ↔ d ≠ s ∧ v d = 1 := fun d => by simp [S]
  have hmZ : ∀ d, d ∈ Z ↔ v d = 0 := fun d => by simp [Z]
  have hcard : S.card + Z.card = 5 := by
    have hdisj : Disjoint S Z := by
      rw [Finset.disjoint_left]
      intro d hdS hdZ
      have h0 := (hmZ d).1 hdZ
      rw [((hmS d).1 hdS).2] at h0
      exact one_ne_zero h0
    have hunion : S ∪ Z = univ.erase s := by
      ext d
      rw [mem_union, hmS, hmZ, mem_erase]
      constructor
      · rintro (h | h)
        · exact ⟨h.1, mem_univ d⟩
        · refine ⟨fun hds => ?_, mem_univ d⟩
          rw [hds, hv] at h
          exact one_ne_zero h
      · rintro ⟨hds, -⟩
        rcases h01 (v d) with h | h
        · exact Or.inr h
        · exact Or.inl ⟨hds, h⟩
    rw [← card_union_of_disjoint hdisj, hunion, card_erase_of_mem (mem_univ s), card_univ,
      Fintype.card_fin]
  have hoffS : ∀ d, d ≠ s → d ∉ S → v d = 0 := by
    intro d hds hdS
    rcases h01 (v d) with h | h
    · exact h
    · exact absurd ((hmS d).2 ⟨hds, h⟩) hdS
  have hoffZ : ∀ d, d ∉ Z → v d = 1 := by
    intro d hdZ
    rcases h01 (v d) with h | h
    · exact absurd ((hmZ d).2 h) hdZ
    · exact h
  have hZs : ∀ t, t ∈ Z → s ≠ t := by
    intro t htZ e
    have h0 := (hmZ t).1 htZ
    rw [← e, hv] at h0
    exact one_ne_zero h0
  by_cases hS2 : S.card ≤ 2
  · rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h | h | h
    · left
      have hS0 := Finset.card_eq_zero.1 h
      funext d
      by_cases hds : d = s
      · rw [hds, hv]
        simp [unitOrOnes]
      · rw [hoffS d hds (by rw [hS0]; simp)]
        simp [unitOrOnes, hds]
    · right; right; left
      obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
      have htS := (hmS t).1 (by rw [ht]; exact mem_singleton_self t)
      refine ⟨t, Ne.symm htS.1, funext fun d => ?_⟩
      by_cases hds : d = s
      · rw [hds, hv]
        simp [Ne.symm htS.1]
      by_cases hdt : d = t
      · rw [hdt, htS.2]
        simp [htS.1]
      rw [hoffS d hds (by rw [ht, mem_singleton]; exact hdt)]
      simp [hds, hdt]
    · right; right; right; left
      obtain ⟨t, u, htu, ht⟩ := Finset.card_eq_two.1 h
      have htS := (hmS t).1 (by rw [ht]; simp)
      have huS := (hmS u).1 (by rw [ht]; simp)
      refine ⟨t, u, Ne.symm htS.1, Ne.symm huS.1, htu, funext fun d => ?_⟩
      by_cases hds : d = s
      · rw [hds, hv]
        simp [Ne.symm htS.1, Ne.symm huS.1]
      by_cases hdt : d = t
      · rw [hdt, htS.2]
        simp [htS.1, htu]
      by_cases hdu : d = u
      · rw [hdu, huS.2]
        simp [huS.1, Ne.symm htu]
      rw [hoffS d hds (by rw [ht, mem_insert, mem_singleton]; tauto)]
      simp [hds, hdt, hdu]
  · rcases (by omega : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2) with h | h | h
    · right; left
      have hZ0 := Finset.card_eq_zero.1 h
      funext d
      rw [hoffZ d (by rw [hZ0]; simp)]
      rfl
    · right; right; right; right; right
      obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
      have htZ : t ∈ Z := by rw [ht]; exact mem_singleton_self t
      refine ⟨t, hZs t htZ, funext fun d => ?_⟩
      by_cases hdt : d = t
      · rw [hdt, (hmZ t).1 htZ]
        simp only [Pi.add_apply, Pi.single_eq_same]
        exact h10.symm
      rw [hoffZ d (by rw [ht, mem_singleton]; exact hdt)]
      simp [hdt]
    · right; right; right; right; left
      obtain ⟨t, u, htu, ht⟩ := Finset.card_eq_two.1 h
      have htZ : t ∈ Z := by rw [ht]; simp
      have huZ : u ∈ Z := by rw [ht]; simp
      refine ⟨t, u, hZs t htZ, hZs u huZ, htu, funext fun d => ?_⟩
      by_cases hdt : d = t
      · rw [hdt, (hmZ t).1 htZ]
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne htu, add_zero]
        exact h10.symm
      by_cases hdu : d = u
      · rw [hdu, (hmZ u).1 huZ]
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm htu), add_zero]
        exact h10.symm
      rw [hoffZ d (by rw [ht, mem_insert, mem_singleton]; tauto)]
      simp [hdt, hdu]

/-- An alphabet vector with `1` at `s` is `J` or `e_s`. -/
theorem unitOrOnes_apply_eq_one {s : Fin 6} {o : Option (Fin 6)} (h : unitOrOnes o s = 1) :
    o = none ∨ o = some s := by
  rcases o with _ | k
  · exact Or.inl rfl
  · right
    by_contra hks
    have hsk : s ≠ k := fun e => hks (by rw [e])
    simp [unitOrOnes, hsk] at h

/-- **The frame of an alphabet vector is an alphabet frame**: `replaceAt s J = uJ_s` and
`replaceAt s e_s = e`. -/
theorem replacedRowFrame_unitOrOnes_eq (b : Fin 3 → Option (Fin 6)) {s : Fin 6}
    {o : Option (Fin 6)} (h : unitOrOnes o s = 1) :
    ∃ o', replacedRowFrame b s (unitOrOnes o) = alphabetFrame ![b 0, b 1, b 2, o'] := by
  rcases unitOrOnes_apply_eq_one h with rfl | rfl
  · refine ⟨some s, funext fun i => ?_⟩
    fin_cases i <;> rfl
  · refine ⟨none, funext fun i => ?_⟩
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · funext k
      change replaceAt s (Pi.single s 1) k = Pi.single k 1
      by_cases hk : k = s
      · rw [hk, replaceAt_self]
      · rw [replaceAt_of_ne _ hk]

/-- **One added label repeats at most twice** beside three distinct labels (decide sites: the
positions of `Fin 4`). -/
theorem card_label_four_le_two {b : Fin 3 → Option (Fin 6)} (hb : Function.Injective b)
    (o' o : Option (Fin 6)) :
    (univ.filter fun j : Fin 4 => (![b 0, b 1, b 2, o'] : Fin 4 → Option (Fin 6)) j = o).card
      ≤ 2 := by
  have key : ∀ j : Fin 4, (![b 0, b 1, b 2, o'] : Fin 4 → Option (Fin 6)) j = o →
      j = 3 ∨ ∃ m : Fin 3, j = Fin.castSucc m ∧ b m = o := by
    intro j hj
    fin_cases j
    · exact Or.inr ⟨0, rfl, hj⟩
    · exact Or.inr ⟨1, rfl, hj⟩
    · exact Or.inr ⟨2, rfl, hj⟩
    · exact Or.inl rfl
  by_cases hm : ∃ m : Fin 3, b m = o
  · obtain ⟨m, hm⟩ := hm
    calc _ ≤ ({Fin.castSucc m, 3} : Finset (Fin 4)).card := by
          apply card_le_card
          intro j hj
          rcases key j (mem_filter.1 hj).2 with rfl | ⟨m', rfl, hm'⟩
          · simp
          · rw [hb (hm'.trans hm.symm)]
            simp
      _ ≤ 2 := card_le_two
  · calc _ ≤ ({3} : Finset (Fin 4)).card := by
          apply card_le_card
          intro j hj
          rcases key j (mem_filter.1 hj).2 with rfl | ⟨m', rfl, hm'⟩
          · simp
          · exact absurd ⟨m', hm'⟩ hm
      _ ≤ 2 := by simp

/-- **The replaced row as an exact alternative**: for three distinct alphabet labels and `v s = 1`,
the frame `(J - I, B_(b 0), B_(b 1), B_(b 2), replaceAt s v)` has a chain at some row exactly when
`v` is no alphabet vector. -/
theorem exists_codimTwoChain_replacedRowFrame_iff (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s : Fin 6} {v : Fin 6 → ZMod 2} (hv : v s = 1) :
    (∃ i0, CodimTwoChain (replacedRowFrame b s v) i0) ↔ ∀ o, v ≠ unitOrOnes o := by
  constructor
  · rintro ⟨i0, hi0⟩ o rfl
    obtain ⟨o', e⟩ := replacedRowFrame_unitOrOnes_eq b hv
    rw [e] at hi0
    exact not_codimTwoChain_alphabetFrame _ (card_label_four_le_two hb o') i0 hi0
  · intro hv1
    rcases replacedVector_forms hv with h | h | ⟨t, hst, rfl⟩ | ⟨t, u, hst, hsu, htu, rfl⟩ |
      ⟨t, u, hst, hsu, htu, rfl⟩ | ⟨t, hst, rfl⟩
    · exact absurd h (hv1 _)
    · exact absurd h (hv1 _)
    · exact exists_codimTwoChain_transvectionAlphabetFrame b hb hst
    · exact exists_codimTwoChain_replacedRowFrame_three b hb hst hsu htu
    · exact exists_codimTwoChain_replacedRowFrame_four b hb hst hsu htu
    · exact exists_codimTwoChain_replacedRowFrame_five b hb hst

/-- **The whole class off the alphabet**: every frame `(J - I, B_1, B_2, B_3, replaceAt s v)`
with pairwise distinct `B_i` from `{e, uJ_0, ..., uJ_5}`, `v s = 1` and `v` no alphabet vector
lies in the remainder of `R2' 5`, has five pairwise distinct rows and a chain, lies
outside the remainder after the chain law, and is placed. -/
theorem replacedRowFrame_mem_remainder_placed (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s : Fin 6} {v : Fin 6 → ZMod 2} (hv : v s = 1)
    (hv1 : ∀ o, v ≠ unitOrOnes o) :
    RemainderSix (replacedRowFrame b s v) ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k', replacedRowFrame b s v i k ≠ replacedRowFrame b s v j k') ∧
      (∃ i0, CodimTwoChain (replacedRowFrame b s v) i0) ∧
      ¬ ChainRemainderSix (replacedRowFrame b s v) ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
        LinearIndependent (ZMod 2) (columnNormal (replacedRowFrame b s v) σ) :=
  replacedRowFrame_mem_remainder_placed_of_chain b hb hv hv1
    ((exists_codimTwoChain_replacedRowFrame_iff b hb hv).2 hv1)

/-- **Every replaced coordinate row beside three distinct alphabet rows is placed**: for every
`v` with `v s = 1` the frame `(J - I, B_(b 0), B_(b 1), B_(b 2), replaceAt s v)` has independent
column normals. -/
theorem replacedRowFrame_placed (b : Fin 3 → Option (Fin 6)) (hb : Function.Injective b)
    {s : Fin 6} {v : Fin 6 → ZMod 2} (hv : v s = 1) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (replacedRowFrame b s v) σ) := by
  by_cases hv1 : ∀ o, v ≠ unitOrOnes o
  · exact (replacedRowFrame_mem_remainder_placed b hb hv hv1).2.2.2.2
  · obtain ⟨o, ho⟩ := not_forall.1 hv1
    rw [not_not] at ho
    subst ho
    obtain ⟨o', e⟩ := replacedRowFrame_unitOrOnes_eq b hv
    rw [e]
    exact alphabetFrame_placed _

end RotaBinary
