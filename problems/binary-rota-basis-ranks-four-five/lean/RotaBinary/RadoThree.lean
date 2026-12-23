import Mathlib

/-!
# Rado's condition at rank three

An X-column of the light stratum at `N = 5` holds one vector of each row inside a hyperplane
through the occupied flat; once the entry of the pivot row is fixed, the other three entries must
complete it to a basis, a rainbow basis of three candidate sets in a space of dimension three.
Rado's theorem for three sets decides it: a rainbow basis exists iff every union of `j` of the
sets has rank at least `j`. The per-row count (Hall's condition) is the case `j = 1`.

* `linearIndependent_pair_of`, `linearIndependent_three_snoc`, `linearIndependent_three_cons`,
  `linearIndependent_three_mid`: two and three vectors, one new vector outside the span of the
  others.
* `rado_two`: two sets with nonzero vectors whose union is not on a line have an independent
  transversal.
* **`rado_three`**: three sets, each with a nonzero vector, every two not on a line, all three
  not in a plane, have an independent transversal (the span form of Rado's condition).
* **`rado_three_rank`** (sufficiency) and **`rado_three_rank_of`** (necessity): Rado's condition
  by ranks, `|J| ≤ finrank (span (⋃_{j ∈ J} Y_j))` for every nonempty `J ⊆ {0, 1, 2}`, holds iff
  an independent transversal exists.

Field-uniform linear algebra: a tool of the X-step, it does not tell `𝔽₂` from `𝔽₄`.

## decide sites

None. `fin_cases` only on an index `i : Fin 3` of a fixed three-term family.
-/

set_option autoImplicit false

namespace RotaBinary

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two vectors: `x ≠ 0` and `y` off the line of `x`. -/
theorem linearIndependent_pair_of {x y : V} (hx : x ≠ 0) (hy : y ∉ K ∙ x) :
    LinearIndependent K ![x, y] := by
  rw [LinearIndependent.pair_iff' hx]
  intro a ha
  exact hy (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)

/-- Three vectors, the last one off the span of the first two. -/
theorem linearIndependent_three_snoc {x y z : V} (hxy : LinearIndependent K ![x, y])
    (hz : z ∉ Submodule.span K {x, y}) : LinearIndependent K ![x, y, z] := by
  have h : (![x, y, z] : Fin 3 → V) = Fin.snoc (![x, y] : Fin 2 → V) z := by
    funext i
    fin_cases i <;> rfl
  rw [h, linearIndependent_finSnoc]
  refine ⟨hxy, ?_⟩
  rw [Set.pair_comm] at hz
  simpa [Matrix.range_cons, Set.singleton_union] using hz

/-- Three vectors, the first one off the span of the last two. -/
theorem linearIndependent_three_cons {x y z : V} (hyz : LinearIndependent K ![y, z])
    (hx : x ∉ Submodule.span K {y, z}) : LinearIndependent K ![x, y, z] := by
  have h : (![x, y, z] : Fin 3 → V) = Fin.cons x (![y, z] : Fin 2 → V) := rfl
  rw [h, linearIndependent_finCons]
  refine ⟨hyz, ?_⟩
  rw [Set.pair_comm] at hx
  simpa [Matrix.range_cons, Set.singleton_union] using hx

/-- Three vectors, the middle one off the span of the outer two. -/
theorem linearIndependent_three_mid {x y z : V} (hxz : LinearIndependent K ![x, z])
    (hy : y ∉ Submodule.span K {x, z}) : LinearIndependent K ![x, y, z] := by
  have h := (linearIndependent_three_cons hxz hy).comp (Equiv.swap (0 : Fin 3) 1)
    (Equiv.injective _)
  have e : (![y, x, z] : Fin 3 → V) ∘ Equiv.swap (0 : Fin 3) 1 = ![x, y, z] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  rwa [e] at h

/-- A vector off a subspace is off the span of two vectors of the subspace. -/
theorem not_mem_span_pair_of {W : Submodule K V} {x y v : V} (hx : x ∈ W) (hy : y ∈ W)
    (hv : v ∉ W) : v ∉ Submodule.span K {x, y} := fun h =>
  hv (Submodule.span_le.mpr (by simp [Set.insert_subset_iff, hx, hy]) h)

/-- On a line: a nonzero multiple spans back. -/
theorem mem_span_singleton_symm {x y : V} (hy : y ≠ 0) (h : y ∈ K ∙ x) : x ∈ K ∙ y := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hy (by rw [← hs, zero_smul])
  refine Submodule.mem_span_singleton.mpr ⟨s⁻¹, ?_⟩
  rw [← hs, smul_smul, inv_mul_cancel₀ hs0, one_smul]

/-- Rado's condition for two sets: an independent transversal. -/
theorem rado_two {A B : Set V} (hA : ∃ a ∈ A, a ≠ 0) (hB : ∃ b ∈ B, b ≠ 0)
    (hAB : ∀ u : V, ∃ v ∈ A ∪ B, v ∉ K ∙ u) :
    ∃ a ∈ A, ∃ b ∈ B, LinearIndependent K ![a, b] := by
  obtain ⟨a, ha, ha0⟩ := hA
  obtain ⟨b, hb, hb0⟩ := hB
  by_cases hba : b ∈ K ∙ a
  · obtain ⟨v, hv, hva⟩ := hAB a
    rcases hv with hvA | hvB
    · refine ⟨v, hvA, b, hb, linearIndependent_pair_of ?_ ?_⟩
      · rintro rfl
        exact hva (Submodule.zero_mem _)
      · intro hbv
        apply hva
        have hvb := mem_span_singleton_symm hb0 hbv
        exact (Submodule.span_singleton_le_iff_mem _ _).mpr hba hvb
    · exact ⟨a, ha, v, hvB, linearIndependent_pair_of ha0 hva⟩
  · exact ⟨a, ha, b, hb, linearIndependent_pair_of ha0 hba⟩

/-- **Rado's theorem for three sets, span form.** Each set holds a nonzero vector, no two sets lie
on one line, the three sets do not lie in one plane: an independent transversal exists. -/
theorem rado_three {A B C : Set V} (hA : ∃ a ∈ A, a ≠ 0) (hB : ∃ b ∈ B, b ≠ 0)
    (hC : ∃ c ∈ C, c ≠ 0) (hAB : ∀ u : V, ∃ v ∈ A ∪ B, v ∉ K ∙ u)
    (hAC : ∀ u : V, ∃ v ∈ A ∪ C, v ∉ K ∙ u) (hBC : ∀ u : V, ∃ v ∈ B ∪ C, v ∉ K ∙ u)
    (hABC : ∀ u w : V, ∃ v ∈ A ∪ B ∪ C, v ∉ Submodule.span K {u, w}) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, LinearIndependent K ![a, b, c] := by
  obtain ⟨a, ha, b, hb, hab⟩ := rado_two hA hB hAB
  set W := Submodule.span K {a, b} with hW
  have haW : a ∈ W := Submodule.subset_span (by simp)
  have hbW : b ∈ W := Submodule.subset_span (by simp)
  by_cases hCW : ∃ c ∈ C, c ∉ W
  · obtain ⟨c, hc, hcW⟩ := hCW
    exact ⟨a, ha, b, hb, c, hc, linearIndependent_three_snoc hab hcW⟩
  push Not at hCW
  obtain ⟨c0, hc0, hc00⟩ := hC
  have hc0W := hCW c0 hc0
  obtain ⟨v, hv, hvW⟩ := hABC a b
  have hvAB : v ∈ A ∨ v ∈ B := by
    rcases hv with (hvA | hvB) | hvC
    · exact Or.inl hvA
    · exact Or.inr hvB
    · exact absurd (hCW v hvC) hvW
  have ha0 : a ≠ 0 := hab.ne_zero 0
  have hb0 : b ≠ 0 := hab.ne_zero 1
  -- one of `a`, `b` is off the line of `c0`
  have hline : a ∉ K ∙ c0 ∨ b ∉ K ∙ c0 := by
    by_contra hcon
    push Not at hcon
    have hca := mem_span_singleton_symm ha0 hcon.1
    have hba : b ∈ K ∙ a := (Submodule.span_singleton_le_iff_mem _ _).mpr hca hcon.2
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hba
    exact (LinearIndependent.pair_iff' ha0).mp hab t ht
  have hpair : ∀ {x : V}, x ≠ 0 → x ∉ K ∙ c0 → LinearIndependent K ![x, c0] :=
    fun hx0 hx => linearIndependent_pair_of hx0 (fun h => hx (mem_span_singleton_symm hc00 h))
  rcases hvAB with hvA | hvB
  · -- a vector of `A` off `W`
    by_cases hBW : ∃ b' ∈ B, b' ∉ W
    · obtain ⟨b', hb', hb'W⟩ := hBW
      rcases hline with hac | hbc
      · exact ⟨a, ha, b', hb', c0, hc0,
          linearIndependent_three_mid (hpair ha0 hac) (not_mem_span_pair_of haW hc0W hb'W)⟩
      · exact ⟨v, hvA, b, hb, c0, hc0,
          linearIndependent_three_cons (hpair hb0 hbc) (not_mem_span_pair_of hbW hc0W hvW)⟩
    · push Not at hBW
      obtain ⟨b', hb', c', hc', hbc'⟩ := rado_two ⟨b, hb, hb0⟩ ⟨c0, hc0, hc00⟩ hBC
      exact ⟨v, hvA, b', hb', c', hc', linearIndependent_three_cons hbc'
        (not_mem_span_pair_of (hBW b' hb') (hCW c' hc') hvW)⟩
  · -- a vector of `B` off `W`
    by_cases hAW : ∃ a' ∈ A, a' ∉ W
    · obtain ⟨a', ha', ha'W⟩ := hAW
      rcases hline with hac | hbc
      · exact ⟨a, ha, v, hvB, c0, hc0,
          linearIndependent_three_mid (hpair ha0 hac) (not_mem_span_pair_of haW hc0W hvW)⟩
      · exact ⟨a', ha', b, hb, c0, hc0,
          linearIndependent_three_cons (hpair hb0 hbc) (not_mem_span_pair_of hbW hc0W ha'W)⟩
    · push Not at hAW
      obtain ⟨a', ha', c', hc', hac'⟩ := rado_two ⟨a, ha, ha0⟩ ⟨c0, hc0, hc00⟩ hAC
      exact ⟨a', ha', v, hvB, c', hc', linearIndependent_three_mid hac'
        (not_mem_span_pair_of (hAW a' ha') (hCW c' hc') hvW)⟩

section Rank

variable [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- Rank at least one: a nonzero vector. -/
theorem exists_ne_zero_of_one_le_finrank {S : Set V}
    (h : 1 ≤ Module.finrank K (Submodule.span K S)) : ∃ v ∈ S, v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  rw [Submodule.span_eq_bot.mpr hcon, finrank_bot] at h
  omega

omit [FiniteDimensional K V] in
/-- Rank at least two: not on one line. -/
theorem exists_not_mem_line_of_two_le_finrank {S : Set V}
    (h : 2 ≤ Module.finrank K (Submodule.span K S)) (u : V) : ∃ v ∈ S, v ∉ K ∙ u := by
  by_contra hcon
  push Not at hcon
  have h1 := Submodule.finrank_mono (Submodule.span_le.mpr hcon)
  have h2 := finrank_range_le_card (R := K) (![u] : Fin 1 → V)
  rw [Matrix.range_cons_empty, Fintype.card_fin] at h2
  exact absurd (h.trans (h1.trans h2)) (by norm_num)

/-- Rank at least three: not in one plane. -/
theorem exists_not_mem_plane_of_three_le_finrank {S : Set V}
    (h : 3 ≤ Module.finrank K (Submodule.span K S)) (u w : V) :
    ∃ v ∈ S, v ∉ Submodule.span K {u, w} := by
  by_contra hcon
  push Not at hcon
  have h1 := Submodule.finrank_mono (Submodule.span_le.mpr hcon)
  have h2 := finrank_range_le_card (R := K) (![u, w] : Fin 2 → V)
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at h2
  exact absurd (h.trans (h1.trans h2)) (by norm_num)

/-- **Rado's theorem for three sets, rank form** (sufficiency): if every union of `j` of the sets
has rank at least `j`, an independent transversal exists. -/
theorem rado_three_rank {A B C : Set V}
    (hA : 1 ≤ Module.finrank K (Submodule.span K A))
    (hB : 1 ≤ Module.finrank K (Submodule.span K B))
    (hC : 1 ≤ Module.finrank K (Submodule.span K C))
    (hAB : 2 ≤ Module.finrank K (Submodule.span K (A ∪ B)))
    (hAC : 2 ≤ Module.finrank K (Submodule.span K (A ∪ C)))
    (hBC : 2 ≤ Module.finrank K (Submodule.span K (B ∪ C)))
    (hABC : 3 ≤ Module.finrank K (Submodule.span K (A ∪ B ∪ C))) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, LinearIndependent K ![a, b, c] :=
  rado_three (exists_ne_zero_of_one_le_finrank hA) (exists_ne_zero_of_one_le_finrank hB)
    (exists_ne_zero_of_one_le_finrank hC) (exists_not_mem_line_of_two_le_finrank hAB)
    (exists_not_mem_line_of_two_le_finrank hAC) (exists_not_mem_line_of_two_le_finrank hBC)
    (exists_not_mem_plane_of_three_le_finrank hABC)

/-- Two independent vectors of `S`: rank at least two. -/
theorem two_le_finrank_of_pair {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : LinearIndependent K ![x, y]) : 2 ≤ Module.finrank K (Submodule.span K S) := by
  have h := finrank_span_eq_card hxy
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at h
  have h1 := Submodule.finrank_mono (R := K)
    (Submodule.span_mono (R := K) (show ({x, y} : Set V) ⊆ S by
      simp [Set.insert_subset_iff, hx, hy]))
  omega

/-- **Rado's condition is necessary** (rank form): an independent transversal gives every union of
`j` of the sets rank at least `j`. -/
theorem rado_three_rank_of {A B C : Set V} {a b c : V} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (hli : LinearIndependent K ![a, b, c]) :
    1 ≤ Module.finrank K (Submodule.span K A) ∧ 1 ≤ Module.finrank K (Submodule.span K B) ∧
    1 ≤ Module.finrank K (Submodule.span K C) ∧
    2 ≤ Module.finrank K (Submodule.span K (A ∪ B)) ∧
    2 ≤ Module.finrank K (Submodule.span K (A ∪ C)) ∧
    2 ≤ Module.finrank K (Submodule.span K (B ∪ C)) ∧
    3 ≤ Module.finrank K (Submodule.span K (A ∪ B ∪ C)) := by
  have one : ∀ {S : Set V} {x : V}, x ∈ S → x ≠ 0 → 1 ≤ Module.finrank K (Submodule.span K S) :=
    fun hx hx0 => by
      rw [← finrank_span_singleton (K := K) hx0]
      exact Submodule.finrank_mono (Submodule.span_mono (by simpa using hx))
  have hab : LinearIndependent K ![a, b] := by
    have e : (![a, b, c] : Fin 3 → V) ∘ Fin.castSucc = ![a, b] := by
      funext i
      fin_cases i <;> rfl
    rw [← e]
    exact hli.comp _ (Fin.castSucc_injective 2)
  have hbc : LinearIndependent K ![b, c] := by
    have e : (![a, b, c] : Fin 3 → V) ∘ Fin.succ = ![b, c] := by
      funext i
      fin_cases i <;> rfl
    rw [← e]
    exact hli.comp _ (Fin.succ_injective 2)
  have hac : LinearIndependent K ![a, c] := by
    have e : (![a, b, c] : Fin 3 → V) ∘ (Fin.succAbove 1) = ![a, c] := by
      funext i
      fin_cases i <;> rfl
    rw [← e]
    exact hli.comp _ (Fin.succAbove_right_injective)
  refine ⟨one ha (hli.ne_zero 0), one hb (hli.ne_zero 1), one hc (hli.ne_zero 2),
    two_le_finrank_of_pair (Or.inl ha) (Or.inr hb) hab,
    two_le_finrank_of_pair (Or.inl ha) (Or.inr hc) hac,
    two_le_finrank_of_pair (Or.inl hb) (Or.inr hc) hbc, ?_⟩
  have h := finrank_span_eq_card hli
  rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union,
    Fintype.card_fin] at h
  have h1 := Submodule.finrank_mono (R := K)
    (Submodule.span_mono (R := K) (show ({a, b, c} : Set V) ⊆ A ∪ B ∪ C by
      simp [Set.insert_subset_iff, ha, hb, hc]))
  omega

end Rank

end RotaBinary
