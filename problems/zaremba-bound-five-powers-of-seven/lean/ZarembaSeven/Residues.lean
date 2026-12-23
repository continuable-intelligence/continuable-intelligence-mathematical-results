import ZarembaSeven.Linkage

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! No congruence certificate for a negative answer: for every modulus `m ≥ 1` every residue
class modulo `m` is the denominator (and the numerator) of a word over the letters `{1, 2}`.
Mechanism: the matrix `A₁ = [[1, 1], [1, 0]]` has finite order modulo `m` (the units of the finite
ring of `2 × 2` matrices over `ZMod m` form a finite group), so `A₁⁻¹ ≡ A₁ ^ (N - 1)`, and
`A₂ A₁⁻¹ = [[1, 1], [0, 1]]`; the word `(2, 1^(N-1))^s 1` has the denominator `s + 1`. -/

/-- The continuant matrix of a word read modulo `m`. -/
def modMat (m : ℕ) (w : List ℕ) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
  !![((mat w).q : ZMod m), ((mat w).b : ZMod m); ((mat w).a : ZMod m), ((mat w).s : ZMod m)]

theorem modMat_append (m : ℕ) (u v : List ℕ) :
    modMat m (u ++ v) = modMat m u * modMat m v := by
  rw [modMat, modMat, modMat, mat_append, Matrix.mul_fin_two]
  simp only [mul]
  push_cast
  rfl

theorem modMat_one (m : ℕ) : modMat m [1] = !![1, 1; 1, 0] := by
  simp [modMat, mat]

theorem modMat_two (m : ℕ) : modMat m [2] = !![2, 1; 1, 0] := by
  simp [modMat, mat]

theorem modMat_nil (m : ℕ) : modMat m [] = 1 := by
  rw [modMat]
  simp only [mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem modMat_replicate (m : ℕ) (u : List ℕ) (n : ℕ) :
    modMat m (List.replicate n u).flatten = modMat m u ^ n := by
  induction n with
  | zero => simp [modMat_nil]
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_append, modMat_append, ih, pow_succ]
    simp

theorem modMat_ones (m : ℕ) (n : ℕ) :
    modMat m (List.replicate n 1) = (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod m)) ^ n := by
  induction n with
  | zero => simp [modMat_nil]
  | succ n ih =>
    rw [List.replicate_succ', modMat_append, ih, pow_succ, modMat_one]

/-- The shear `[[1, s], [0, 1]]` is the `s`-th power of `[[1, 1], [0, 1]]`. -/
theorem shear_pow (m s : ℕ) :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod m)) ^ s = !![1, (s : ZMod m); 0, 1] := by
  induction s with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ s ih =>
    rw [pow_succ, ih, Matrix.mul_fin_two]
    push_cast
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

/-- The residue lemma in the denominator form: for every `m ≥ 1` and every residue `t` modulo `m`
there is a word over `{1, 2}` whose denominator is `t` modulo `m`. -/
theorem den_residues_onto_den (m : ℕ) (hm : 1 ≤ m) (t : ZMod m) :
    ∃ w : List ℕ, (∀ x ∈ w, x ∈ [1, 2]) ∧ ((mat w).q : ZMod m) = t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set A : Matrix (Fin 2) (Fin 2) (ZMod (n + 1)) := !![1, 1; 1, 0] with hA
  set B : Matrix (Fin 2) (Fin 2) (ZMod (n + 1)) := !![0, 1; 1, -1] with hB
  have hAB : A * B = 1 := by
    rw [hA, hB, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hBA : B * A = 1 := by
    rw [hA, hB, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  let U : (Matrix (Fin 2) (Fin 2) (ZMod (n + 1)))ˣ := ⟨A, B, hAB, hBA⟩
  have hfin : IsOfFinOrder U := isOfFinOrder_of_finite U
  set N := orderOf U with hN
  have hN0 : 0 < N := hfin.orderOf_pos
  have hUN : U ^ N = 1 := pow_orderOf_eq_one U
  have hAN : A ^ (N - 1) = B := by
    have h1 : A ^ (N - 1) * A = 1 := by
      have := congrArg Units.val hUN
      rw [Units.val_pow_eq_pow_val, Units.val_one] at this
      rw [← pow_succ, Nat.sub_add_cancel hN0]
      exact this
    calc A ^ (N - 1) = A ^ (N - 1) * (A * B) := by rw [hAB, mul_one]
      _ = (A ^ (N - 1) * A) * B := by rw [_root_.mul_assoc]
      _ = B := by rw [h1, one_mul]
  set u : List ℕ := 2 :: List.replicate (N - 1) 1 with hu
  have hRu : modMat (n + 1) u = !![1, 1; 0, 1] := by
    rw [hu, show 2 :: List.replicate (N - 1) 1 = [2] ++ List.replicate (N - 1) 1 from rfl,
      modMat_append, modMat_ones, ← hA, hAN, modMat_two, hB, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    norm_num
  set s : ℕ := t.val + n with hs
  refine ⟨(List.replicate s u).flatten ++ [1], ?_, ?_⟩
  · intro x hx
    rw [List.mem_append, List.mem_flatten] at hx
    rcases hx with ⟨l, hl, hx⟩ | hx
    · rw [List.eq_of_mem_replicate hl, hu] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · rw [List.eq_of_mem_replicate hx]
        simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp [hx]
  · have hM := modMat_append (n + 1) (List.replicate s u).flatten [1]
    rw [modMat_replicate, hRu, shear_pow, modMat_one, Matrix.mul_fin_two] at hM
    have h00 := congrFun (congrFun hM 0) 0
    simp only [modMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h00
    rw [h00, hs]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have : ((n : ℕ) : ZMod (n + 1)) + 1 = 0 := by
      have h := ZMod.natCast_self (n + 1)
      push_cast at h
      exact h
    linear_combination this

/-- The residue lemma in the numerator form (`(mat w).a`, the numerator, i.e. the denominator of the
word without its first letter): for every `m ≥ 1` and every residue `t` modulo `m` there is a word
over `{1, 2}` whose numerator is `t` modulo `m`. -/
theorem den_residues_onto (m : ℕ) (hm : 1 ≤ m) (t : ZMod m) :
    ∃ w : List ℕ, (∀ x ∈ w, x ∈ [1, 2]) ∧ ((mat w).a : ZMod m) = t := by
  obtain ⟨w, hw, ht⟩ := den_residues_onto_den m hm t
  refine ⟨1 :: w, ?_, ht⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · simp
  · exact hw x hx

/-- No congruence certificate on the denominator excludes a power of seven: for every modulus
`m ≥ 1` and every `n` some word with letters one and two has a denominator `≡ 7 ^ n (mod m)`. -/
theorem no_congruence_certificate (m n : ℕ) (hm : 1 ≤ m) :
    ∃ w : List ℕ, (∀ x ∈ w, 1 ≤ x ∧ x ≤ 2) ∧ den w ≡ 7 ^ n [MOD m] := by
  obtain ⟨w, hw, ht⟩ := den_residues_onto_den m hm ((7 ^ n : ℕ) : ZMod m)
  refine ⟨w, fun x hx => ?_, ?_⟩
  · have := hw x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  · rw [← ZMod.natCast_eq_natCast_iff]
    rw [← ht, (mat_den w).1]
    push_cast
    rfl

end ZarembaSeven
