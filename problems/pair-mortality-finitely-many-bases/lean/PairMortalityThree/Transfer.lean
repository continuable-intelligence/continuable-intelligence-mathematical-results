import PairMortalityThree.Statement

/-!
# The transfer between the pair and its plane family

For square matrices `A` (size `n`) and a factorization `B = C * L` through `R^m`:

* `mortal_iff_list`, `mortal_range_iff`: `Mortal` as a nonempty list of members with product `0`,
  and for a family `k ↦ f k` as a nonempty list of indices.
* `sandwich`: `C * ∏ (L A^{kᵢ} C) * L = C L * ∏ (A^{kᵢ} C L)`.
* `word_form`: every word over `{A, B}` has product `A^a` or `A^a B ∏ (A^{kᵢ} B) A^b`.
* `mortal_pair_iff`: `{A, C L}` is mortal iff `{L A^k C : k ∈ ℕ}` is mortal. No hypothesis on `A`
  or on the factorization: a zero word `A^a B Q A^b = 0` gives the zero word
  `(L C)(L A^{a+b} C) P (L A^{a+b} C)(L C)` of the family (multiply by `B A^b` on the left and by
  `A^a B` on the right, then by `L` and `C`); a zero product `P` of the family gives the zero
  word `C P L = B ∏ (A^{kᵢ} B)` of the pair.

The rank-one case `m = 1` with a single `A` is Lemma 6 of Cassaigne–Halava–Harju–Nicolas
(arXiv:1404.0644v3), where the family consists of the scalars `L A^k C`.
-/

set_option autoImplicit false

namespace PairMortalityThree

open Matrix

section Words


variable {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R]

theorem mortal_iff_list (F : Set (Matrix n n R)) :
    Mortal F ↔ ∃ l : List (Matrix n n R), l ≠ [] ∧ (∀ x ∈ l, x ∈ F) ∧ l.prod = 0 := by
  constructor
  · rintro ⟨w, hw, h0⟩
    refine ⟨w.map Subtype.val, by rw [Ne, List.map_eq_nil_iff]; exact hw, ?_, h0⟩
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.2
  · rintro ⟨l, hl, hF, h0⟩
    refine ⟨l.pmap Subtype.mk hF, by simpa using hl, ?_⟩
    rw [List.map_pmap]
    simpa using h0

theorem mortal_range_iff (f : ℕ → Matrix n n R) :
    Mortal (Set.range f) ↔ ∃ ks : List ℕ, ks ≠ [] ∧ (ks.map f).prod = 0 := by
  constructor
  · rintro ⟨w, hw, h0⟩
    refine ⟨w.map fun x => Classical.choose x.2, by simpa using hw, ?_⟩
    have : (w.map fun x => Classical.choose x.2).map f = w.map Subtype.val := by
      rw [List.map_map]
      exact List.map_congr_left fun x _ => Classical.choose_spec x.2
    rw [this, h0]
  · rintro ⟨ks, hks, h0⟩
    exact (mortal_iff_list _).2 ⟨ks.map f, by simpa using hks,
      fun x hx => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; exact ⟨k, rfl⟩, h0⟩

/-- Products of the plane family, sandwiched by the factors, are products of the pair. -/
theorem sandwich (A : Matrix n n R) (C : Matrix n m R) (L : Matrix m n R) (ks : List ℕ) :
    C * (ks.map fun k => L * A ^ k * C).prod * L =
      C * L * (ks.map fun k => A ^ k * (C * L)).prod := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons]
    calc C * (L * A ^ k * C * (ks.map fun k => L * A ^ k * C).prod) * L
        = C * L * A ^ k * (C * (ks.map fun k => L * A ^ k * C).prod * L) := by
          simp only [Matrix.mul_assoc]
      _ = C * L * (A ^ k * (C * L) * (ks.map fun k => A ^ k * (C * L)).prod) := by
          rw [ih]; simp only [Matrix.mul_assoc]

/-- Normal form of a word over `{A, B}`. -/
theorem word_form (A B : Matrix n n R) (l : List (Matrix n n R)) (hl : ∀ x ∈ l, x = A ∨ x = B) :
    (∃ a : ℕ, l.prod = A ^ a) ∨
      ∃ (a b : ℕ) (ks : List ℕ), l.prod = A ^ a * B * (ks.map fun k => A ^ k * B).prod * A ^ b := by
  induction l with
  | nil => exact Or.inl ⟨0, by simp⟩
  | cons x l ih =>
    have ih := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
    rcases hl x List.mem_cons_self with rfl | rfl
    · rcases ih with ⟨a, h⟩ | ⟨a, b, ks, h⟩
      · exact Or.inl ⟨a + 1, by rw [List.prod_cons, h, pow_succ']⟩
      · exact Or.inr ⟨a + 1, b, ks, by
          rw [List.prod_cons, h, pow_succ']; simp only [Matrix.mul_assoc]⟩
    · rcases ih with ⟨a, h⟩ | ⟨a, b, ks, h⟩
      · exact Or.inr ⟨0, a, [], by rw [List.prod_cons, h]; simp⟩
      · exact Or.inr ⟨0, b, a :: ks, by
          rw [List.prod_cons, h]; simp only [List.map_cons, List.prod_cons, pow_zero,
            Matrix.one_mul, Matrix.mul_assoc]⟩

theorem words_of_list (A B : Matrix n n R) (ks : List ℕ) :
    ∃ l : List (Matrix n n R), (∀ x ∈ l, x = A ∨ x = B) ∧
      l.prod = (ks.map fun k => A ^ k * B).prod := by
  induction ks with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons k ks ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨List.replicate k A ++ B :: l, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact Or.inl (List.eq_of_mem_replicate h)
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inr h
        · exact hl x h
    · rw [List.prod_append, List.prod_replicate, List.prod_cons, hp, List.map_cons,
        List.prod_cons, Matrix.mul_assoc]

/-- The transfer: the pair `{A, C L}` is mortal iff the family `L A^k C` is mortal. -/
theorem mortal_pair_iff (A : Matrix n n R) (C : Matrix n m R) (L : Matrix m n R) :
    Mortal ({A, C * L} : Set (Matrix n n R)) ↔
      Mortal (Set.range fun k : ℕ => L * A ^ k * C) := by
  rw [mortal_iff_list, mortal_range_iff]
  constructor
  · rintro ⟨l, -, hF, h0⟩
    rcases word_form A (C * L) l (fun x hx => by simpa using hF x hx) with ⟨a, h⟩ | ⟨a, b, ks, h⟩
    · refine ⟨[a], by simp, ?_⟩
      rw [h] at h0
      simp [h0]
    · set s := b + a
      have hS := sandwich A C L (s :: ks ++ [s])
      have hz : C * ((s :: ks ++ [s]).map fun k => L * A ^ k * C).prod * L = 0 := by
        rw [hS]
        have : C * L * ((s :: ks ++ [s]).map fun k => A ^ k * (C * L)).prod =
            C * L * A ^ b * (A ^ a * (C * L) * (ks.map fun k => A ^ k * (C * L)).prod * A ^ b) *
              (A ^ a * (C * L)) := by
          simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
            List.prod_cons, List.prod_nil, Matrix.mul_one, s, pow_add, Matrix.mul_assoc]
        rw [this, ← h, h0]
        simp
      refine ⟨0 :: (s :: ks ++ [s]) ++ [0], by simp, ?_⟩
      have : ((0 :: (s :: ks ++ [s]) ++ [0]).map fun k => L * A ^ k * C).prod =
          L * (C * ((s :: ks ++ [s]).map fun k => L * A ^ k * C).prod * L) * C := by
        rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_zero,
          Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      rw [this, hz]
      simp
  · rintro ⟨ks, -, h0⟩
    obtain ⟨l, hl, hp⟩ := words_of_list A (C * L) ks
    refine ⟨C * L :: l, by simp, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · rcases hl x hx with rfl | rfl <;> simp
    · rw [List.prod_cons, hp, ← sandwich, h0]
      simp

end Words

end PairMortalityThree
