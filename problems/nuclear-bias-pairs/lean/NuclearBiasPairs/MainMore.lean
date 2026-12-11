import NuclearBiasPairs.ExampleTwo
import NuclearBiasPairs.Completion3
import NuclearBiasPairs.IndepTools
import NuclearBiasPairs.PlaneTwo

set_option autoImplicit false

/-!
# The main theorems
-/

namespace NuclearBiasPairs

open Matrix

variable {n m : ℕ}

/-! ## The number of measurements -/

theorem for_of_succ_measurements (h : NuclearConjectureFor n (m + 1)) :
    NuclearConjectureFor n m := fun A y hA =>
  conjectureAt_of_snoc (h _ _ fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact transpose_zero
    · rw [Fin.snoc_castSucc]
      exact hA i)

theorem for_of_succ_size (h : NuclearConjectureFor (n + 1) m) : NuclearConjectureFor n m :=
  fun A y hA => conjectureAt_of_emb (h _ y fun i => by
    rw [IsSymm, emb_transpose, (hA i).eq])

/-- The conjecture fails for at least two measurements in dimension at least three. -/
theorem not_for (hn : 3 ≤ n) (hm : 2 ≤ m) : ¬ NuclearConjectureFor n m := by
  induction n, hn using Nat.le_induction with
  | base =>
    induction m, hm using Nat.le_induction with
    | base => exact fun h => ExampleTwo.not_conjecture (h _ _ ExampleTwo.A_isSymm)
    | succ m _ ih => exact fun h => ih (for_of_succ_measurements h)
  | succ n _ ih => exact fun h => ih (for_of_succ_size h)

/-- The conjecture for at most one measurement. -/
theorem for_of_le_one (hm : m ≤ 1) : NuclearConjectureFor n m := by
  intro A y hA Xinit hX0 X Xinf Xhat h1 h2 h3 h4
  have h : BiasData A y Xinit X Xinf Xhat := ⟨hA, hX0, h1, h2, h3, h4⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · exact h.of_line (B := 0) (c := fun _ => 0) transpose_zero fun i => i.elim0
  · exact h.of_line (B := A 0) (c := fun _ => 1) (hA 0) fun i => by
      rw [Subsingleton.elim i 0, one_smul]

/-- The conjecture for matrices of size at most two. -/
theorem conjecture_of_le_two (hn : n ≤ 2) : NuclearConjecture n := by
  interval_cases n
  · exact conjecture_zero
  · exact conjecture_one
  · exact conjecture_two

/-- **The conjecture for `m` measurements of size `n` holds exactly when `n ≤ 2` or `m ≤ 1`.** -/
theorem measurement_main : MeasurementStatement := by
  intro n m
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    exact not_for (by omega) (by omega) h
  · rintro (hn | hm)
    · exact conjecture_of_le_two hn m
    · exact for_of_le_one hm

/-! ## Matrix completion -/

theorem emb_entryMatrix (a b : Fin n) :
    emb 0 (entryMatrix a b) = entryMatrix a.castSucc b.castSucc := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [emb_last_last]
      simp [entryMatrix, Fin.castSucc_ne_last]
    · rw [emb_last_castSucc]
      simp [entryMatrix, Fin.castSucc_ne_last]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [emb_castSucc_last]
      simp [entryMatrix, Fin.castSucc_ne_last]
    · rw [emb_castSucc]
      simp [entryMatrix, single_apply]

theorem completion_of_succ (h : CompletionConjecture (n + 1)) : CompletionConjecture n := by
  intro m pos hpos hle y
  refine conjectureAt_of_emb ?_
  simp only [emb_entryMatrix]
  exact h m (fun i => ((pos i).1.castSucc, (pos i).2.castSucc))
    (fun i j hij => hpos (Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst hij))
      (Fin.castSucc_injective n (congrArg Prod.snd hij))))
    (fun i => Fin.castSucc_le_castSucc_iff.2 (hle i)) y

theorem not_completion (hn : 3 ≤ n) : ¬ CompletionConjecture n := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro h
    exact Completion3.not_conjecture
      (h 3 Completion3.pos Completion3.pos_injective Completion3.pos_le Completion3.y)
  | succ n _ ih => exact fun h => ih (completion_of_succ h)

/-- **The conjecture for matrix completion in size `n` holds exactly when `n ≤ 2`.** -/
theorem completion_main : CompletionStatement := by
  intro n
  constructor
  · intro h
    by_contra hcon
    exact not_completion (by omega) h
  · exact fun hn m pos _ _ y => conjecture_of_le_two hn m _ y fun i => entryMatrix_isSymm _ _

end NuclearBiasPairs
