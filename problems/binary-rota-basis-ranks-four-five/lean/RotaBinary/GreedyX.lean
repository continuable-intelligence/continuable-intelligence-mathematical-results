import Mathlib

/-!
# The greedy X-choice: two independent X-columns with distinct spans, by a greedy rank count

At `N = n + 2` the argument `L_N` places `n + 1` rows, each a basis of a space
of dimension `n + 2`, and asks first for two X-columns: one entry of every row in column 0 (the
choice `x`), a different entry of every row in column 1 (the choice `w`), both columns linearly
independent and spanning different hyperplanes. Then `P = span x ⊓ span w` has codimension two
and the block law (`det_columnNormal_flat_general`) splits the normal matrix along `P`. The flat
`P` here is chosen by the X-step itself, not by an occupied flat of one row: the X-step is free;
what it leaves is a Y-law on a `P` that no row need place a basis of.

* `exists_not_mem_of_finrank_lt` (avoidance): a linearly independent family has, among any
  finite set of admitted indices larger than `finrank W`, a member off `W`.
* `exists_greedy_transversal` (greedy): if every subspace of finrank at most `i` misses an
  admitted vector of row `i`, the rows have an independent transversal.

Field-uniform linear algebra over any field: a tool of the X-step, it does not tell `𝔽₂` from
`𝔽₄`; the law that assembles it must.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Module Set

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Avoidance: among more admitted indices than `finrank W`, an independent family has a member
off `W`. -/
theorem exists_not_mem_of_finrank_lt [FiniteDimensional K V] {ι : Type*} {b : ι → V}
    (hb : LinearIndependent K b) (S : Finset ι) (W : Submodule K V)
    (hS : finrank K W < S.card) : ∃ k ∈ S, b k ∉ W := by
  by_contra hcon
  push Not at hcon
  have hli : LinearIndependent K (fun k : S => b k) := hb.comp _ Subtype.val_injective
  have hle : Submodule.span K (range fun k : S => b k) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hcon k k.2
  have h := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_coe] at h
  omega

/-- Greedy transversal: when every subspace of finrank at most `i` misses an admitted vector of
row `i`, the rows have an independent transversal. -/
theorem exists_greedy_transversal [FiniteDimensional K V] {κ : Type*} :
    ∀ {m : ℕ} (v : Fin m → κ → V) (S : Fin m → Set κ),
      (∀ (i : Fin m) (W : Submodule K V), finrank K W ≤ i → ∃ k ∈ S i, v i k ∉ W) →
      ∃ y : Fin m → κ, (∀ i, y i ∈ S i) ∧ LinearIndependent K (fun i => v i (y i))
  | 0, _, _, _ => ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  | m + 1, v, S, h => by
    obtain ⟨y, hyS, hy⟩ := exists_greedy_transversal (fun i : Fin m => v i.castSucc)
      (fun i => S i.castSucc) (fun i W hW => h i.castSucc W (by simpa using hW))
    obtain ⟨k, hkS, hk⟩ := h (Fin.last m)
      (Submodule.span K (range fun i : Fin m => v i.castSucc (y i)))
      (by rw [finrank_span_eq_card hy, Fintype.card_fin, Fin.val_last])
    have heq : (fun i => v i ((Fin.snoc y k : Fin (m + 1) → κ) i)) =
        Fin.snoc (fun i : Fin m => v i.castSucc (y i)) (v (Fin.last m) k) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp
    refine ⟨Fin.snoc y k, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using hkS
      | cast i => simpa using hyS i
    · rw [heq, linearIndependent_finSnoc]
      exact ⟨hy, hk⟩

/-- Two distinct hyperplanes of a space of dimension `n + 2` meet in dimension `n`. -/
theorem finrank_inf_of_ne [FiniteDimensional K V] {n : ℕ} (hV : finrank K V = n + 2)
    {H₀ H₁ : Submodule K V} (h₀ : finrank K H₀ = n + 1) (h₁ : finrank K H₁ = n + 1)
    (hne : H₀ ≠ H₁) : finrank K ↥(H₀ ⊓ H₁) = n := by
  have hlt : H₀ < H₀ ⊔ H₁ := by
    refine lt_of_le_of_ne le_sup_left fun heq => hne ?_
    have hle : H₁ ≤ H₀ := by
      rw [heq]
      exact le_sup_right
    exact (Submodule.eq_of_le_of_finrank_eq hle (h₁.trans h₀.symm)).symm
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_le (H₀ ⊔ H₁)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq H₀ H₁
  omega

/-- **The greedy X-choice.** `n + 1` rows of `n + 2` independent vectors each (bases when
`finrank V = n + 2`) have two choices of
one entry per row, different in every row, both independent, with different spans. -/
theorem greedyX [FiniteDimensional K V] {n : ℕ}
    (A : Fin (n + 1) → Fin (n + 2) → V) (hA : ∀ i, LinearIndependent K (A i)) :
    ∃ x w : Fin (n + 1) → Fin (n + 2), (∀ i, x i ≠ w i) ∧
      LinearIndependent K (fun i => A i (x i)) ∧ LinearIndependent K (fun i => A i (w i)) ∧
      Submodule.span K (range fun i => A i (x i)) ≠
        Submodule.span K (range fun i => A i (w i)) := by
  obtain ⟨x, -, hx⟩ := exists_greedy_transversal (K := K) A
    (fun _ => (univ : Set (Fin (n + 2)))) (fun i W hW => by
      obtain ⟨k, -, hk⟩ := exists_not_mem_of_finrank_lt (hA i) Finset.univ W (by
        rw [Finset.card_univ, Fintype.card_fin]
        have := i.isLt
        omega)
      exact ⟨k, mem_univ k, hk⟩)
  set H := Submodule.span K (range fun i => A i (x i)) with hHdef
  have hH : finrank K H = n + 1 := by
    rw [hHdef, finrank_span_eq_card hx, Fintype.card_fin]
  obtain ⟨w', hw'S, hw'⟩ := exists_greedy_transversal (K := K) (fun i : Fin n => A i.castSucc)
    (fun i => {k | k ≠ x i.castSucc}) (fun i W hW => by
      obtain ⟨k, hkS, hk⟩ := exists_not_mem_of_finrank_lt (hA i.castSucc)
        (Finset.univ.erase (x i.castSucc)) W (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have := i.isLt
          omega)
      exact ⟨k, Finset.ne_of_mem_erase hkS, hk⟩)
  set W' := Submodule.span K (range fun i : Fin n => A i.castSucc (w' i)) with hW'def
  have hlast : ∃ k, k ≠ x (Fin.last n) ∧ A (Fin.last n) k ∉ W' ∧
      (W' ≤ H → A (Fin.last n) k ∉ H) := by
    by_cases hWH : W' ≤ H
    · obtain ⟨k, -, hk⟩ := exists_not_mem_of_finrank_lt (hA (Fin.last n)) Finset.univ H (by
        rw [hH, Finset.card_univ, Fintype.card_fin]
        omega)
      refine ⟨k, ?_, fun h => hk (hWH h), fun _ => hk⟩
      rintro rfl
      exact hk (Submodule.subset_span ⟨Fin.last n, rfl⟩)
    · obtain ⟨k, hkS, hk⟩ := exists_not_mem_of_finrank_lt (hA (Fin.last n))
        (Finset.univ.erase (x (Fin.last n))) W' (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have : finrank K W' = n := by
            rw [hW'def, finrank_span_eq_card hw', Fintype.card_fin]
          omega)
      exact ⟨k, Finset.ne_of_mem_erase hkS, hk, fun h => absurd h hWH⟩
  obtain ⟨k, hkx, hkW, hkH⟩ := hlast
  have hw_eq : (fun i => A i ((Fin.snoc w' k : Fin (n + 1) → Fin (n + 2)) i)) =
      Fin.snoc (fun i : Fin n => A i.castSucc (w' i)) (A (Fin.last n) k) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  refine ⟨x, Fin.snoc w' k, fun i => ?_, hx, ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using hkx.symm
    | cast i =>
      have h : w' i ≠ x i.castSucc := hw'S i
      simpa using h.symm
  · rw [hw_eq, linearIndependent_finSnoc]
    exact ⟨hw', hkW⟩
  · rw [hw_eq]
    intro hEq
    have hsub : W' ≤ Submodule.span K (range (Fin.snoc (fun i : Fin n => A i.castSucc (w' i))
        (A (Fin.last n) k) : Fin (n + 1) → V)) := by
      rw [hW'def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.castSucc, by simp⟩
    have hkmem : A (Fin.last n) k ∈ Submodule.span K (range (Fin.snoc
        (fun i : Fin n => A i.castSucc (w' i)) (A (Fin.last n) k) : Fin (n + 1) → V)) :=
      Submodule.subset_span ⟨Fin.last n, by simp⟩
    rw [← hEq] at hsub hkmem
    exact hkH hsub hkmem

/-- **The greedy X-choice with the codimension of `P`.** The flat `P = span x ⊓ span w` has
finrank `n`. -/
theorem greedyX_codim [FiniteDimensional K V] {n : ℕ} (hV : finrank K V = n + 2)
    (A : Fin (n + 1) → Fin (n + 2) → V) (hA : ∀ i, LinearIndependent K (A i)) :
    ∃ x w : Fin (n + 1) → Fin (n + 2), (∀ i, x i ≠ w i) ∧
      LinearIndependent K (fun i => A i (x i)) ∧ LinearIndependent K (fun i => A i (w i)) ∧
      Submodule.span K (range fun i => A i (x i)) ≠
        Submodule.span K (range fun i => A i (w i)) ∧
      finrank K ↥(Submodule.span K (range fun i => A i (x i)) ⊓
        Submodule.span K (range fun i => A i (w i))) = n := by
  obtain ⟨x, w, hxw, hx, hw, hne⟩ := greedyX A hA
  refine ⟨x, w, hxw, hx, hw, hne, finrank_inf_of_ne hV ?_ ?_ hne⟩
  · rw [finrank_span_eq_card hx, Fintype.card_fin]
  · rw [finrank_span_eq_card hw, Fintype.card_fin]

/-- The greedy X-choice: rows of `Fin (n + 2) → K`. -/
theorem greedyX_fin {n : ℕ} (A : Fin (n + 1) → Fin (n + 2) → Fin (n + 2) → K)
    (hA : ∀ i, LinearIndependent K (A i)) :
    ∃ x w : Fin (n + 1) → Fin (n + 2), (∀ i, x i ≠ w i) ∧
      LinearIndependent K (fun i => A i (x i)) ∧ LinearIndependent K (fun i => A i (w i)) ∧
      Submodule.span K (range fun i => A i (x i)) ≠
        Submodule.span K (range fun i => A i (w i)) ∧
      finrank K ↥(Submodule.span K (range fun i => A i (x i)) ⊓
        Submodule.span K (range fun i => A i (w i))) = n :=
  greedyX_codim (by rw [Module.finrank_fin_fun]) A hA

end RotaBinary
