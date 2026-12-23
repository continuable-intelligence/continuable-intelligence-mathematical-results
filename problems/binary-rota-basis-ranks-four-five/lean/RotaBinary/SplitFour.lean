import RotaBinary.TwoEqualFour

/-!
# Property `R2` in dimension four on the stratum of a common adapted splitting

`r2'_three_of_split`: three labelled bases `A 0, A 1, A 2` of `𝔽₂⁴` admit a placement whose column
normals are linearly independent as soon as two of them are adapted to one splitting
`V = U ⊕ W` into planes (two vectors of each of the two bases in `U`, the other two in `W`). The
stratum of two equal bases (`r2'_three_of_eq`) is the special case of equal rows.

Certificate (uniform, no listing of frames or placements):

* coordinates are moved by an invertible `P` with `P U = span (e 0, e 1)`, `P W = span (e 2, e 3)`;
* `det_split_four`: the determinant of a basis with two vectors in `U` and two in `W` is the single
  Laplace term `d01 * d23` (`det_laplace_four`), so both minors are nonzero;
* `exists_split_match`: the two `U`-vectors of the first basis are matched with the two
  `U`-vectors of the second basis so that matched pairs span `U`, and the same in `W`, by the
  Binet-Cauchy identity `d01 a b * d01 a' b' - d01 a b' * d01 a' b = d01 a a' * d01 b b'`;
* columns `0, 1` then contain `U` and columns `2, 3` contain `W`; the third basis is ordered by the
  Laplace choice `exists_laplace_split` and the normal matrix is the block anti-diagonal matrix of
  `eqFrame_good` (`splitFrame_good`);
* `exists_columnNormal_of_perm_rows`: the conclusion does not depend on the order of the rows,
  so any two of the three bases may carry the splitting (`r2'_three_of_split_rows`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- A vector of the plane `U = span (e 0, e 1)` of `𝔽₂⁴`. -/
def InU (v : Fin 4 → ZMod 2) : Prop := v 2 = 0 ∧ v 3 = 0

/-- A vector of the plane `W = span (e 2, e 3)` of `𝔽₂⁴`. -/
def InW (v : Fin 4 → ZMod 2) : Prop := v 0 = 0 ∧ v 1 = 0

/-- The labelled basis `a`, read through `P` and reordered by `α`, has its first two vectors in `U`
and its last two in `W`. -/
def SplitAdapted (P : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a : Fin 4 → Fin 4 → ZMod 2)
    (α : Equiv.Perm (Fin 4)) : Prop :=
  InU (P *ᵥ a (α 0)) ∧ InU (P *ᵥ a (α 1)) ∧ InW (P *ᵥ a (α 2)) ∧ InW (P *ᵥ a (α 3))

/-- Two vectors vanishing on the coordinates `c, d` with a nonzero minor on `a, b`, and a third
vector with a nonzero coordinate `c` or `d`, are independent. -/
theorem li_pair_plane (a b c d : Fin 4) (p q r : Fin 4 → ZMod 2) (hpc : p c = 0) (hpd : p d = 0)
    (hqc : q c = 0) (hqd : q d = 0) (hpq : p a * q b - p b * q a ≠ 0) (hr : r c ≠ 0 ∨ r d ≠ 0) :
    LinearIndependent (ZMod 2) ![p, q, r] := by
  rw [Fintype.linearIndependent_iff]
  intro k hk
  have ea : k 0 * p a + k 1 * q a + k 2 * r a = 0 := by
    simpa [Fin.sum_univ_three] using congrFun hk a
  have eb : k 0 * p b + k 1 * q b + k 2 * r b = 0 := by
    simpa [Fin.sum_univ_three] using congrFun hk b
  have ec : k 2 * r c = 0 := by
    simpa [Fin.sum_univ_three, hpc, hqc] using congrFun hk c
  have ed : k 2 * r d = 0 := by
    simpa [Fin.sum_univ_three, hpd, hqd] using congrFun hk d
  have h2 : k 2 = 0 := by
    rcases hr with h | h
    · exact (mul_eq_zero.1 ec).resolve_right h
    · exact (mul_eq_zero.1 ed).resolve_right h
  rw [h2, zero_mul, add_zero] at ea eb
  have h0 : k 0 * (p a * q b - p b * q a) = 0 := by linear_combination q b * ea - q a * eb
  have h1 : k 1 * (p a * q b - p b * q a) = 0 := by linear_combination p a * eb - p b * ea
  have h0' := (mul_eq_zero.1 h0).resolve_right hpq
  have h1' := (mul_eq_zero.1 h1).resolve_right hpq
  intro i
  fin_cases i
  · exact h0'
  · exact h1'
  · exact h2

/-- A basis with two vectors in `U` and two in `W` has the single Laplace term as determinant. -/
theorem det_split_four (m : Fin 4 → Fin 4 → ZMod 2) (h0 : InU (m 0)) (h1 : InU (m 1))
    (h2 : InW (m 2)) (h3 : InW (m 3)) :
    (Matrix.of m).det = d01 (m 0) (m 1) * d23 (m 2) (m 3) := by
  rw [det_laplace_four]
  simp only [d01, d23, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  ring

/-- Binet-Cauchy for two pairs of vectors on the coordinates `0, 1`. -/
theorem d01_binet (a a' b b' : Fin 4 → ZMod 2) :
    d01 a b * d01 a' b' - d01 a b' * d01 a' b = d01 a a' * d01 b b' := by
  simp only [d01]
  ring

/-- Binet-Cauchy for two pairs of vectors on the coordinates `2, 3`. -/
theorem d23_binet (a a' b b' : Fin 4 → ZMod 2) :
    d23 a b * d23 a' b' - d23 a b' * d23 a' b = d23 a a' * d23 b b' := by
  simp only [d23]
  ring

/-- **Matching inside `U` and inside `W`.** Two bases of `𝔽₂⁴` adapted to `U ⊕ W` (in the order
`U, U, W, W`) are matched by a permutation `τ` of the second one preserving the two blocks so that
every matched pair spans its block. -/
theorem exists_split_match (a b : Fin 4 → Fin 4 → ZMod 2)
    (ha : d01 (a 0) (a 1) ≠ 0) (ha' : d23 (a 2) (a 3) ≠ 0)
    (hb : d01 (b 0) (b 1) ≠ 0) (hb' : d23 (b 2) (b 3) ≠ 0) :
    ∃ τ : Equiv.Perm (Fin 4), (τ 0 = 0 ∨ τ 0 = 1) ∧ (τ 1 = 0 ∨ τ 1 = 1) ∧
      (τ 2 = 2 ∨ τ 2 = 3) ∧ (τ 3 = 2 ∨ τ 3 = 3) ∧
      d01 (a 0) (b (τ 0)) ≠ 0 ∧ d01 (a 1) (b (τ 1)) ≠ 0 ∧
      d23 (a 2) (b (τ 2)) ≠ 0 ∧ d23 (a 3) (b (τ 3)) ≠ 0 := by
  have hU : d01 (a 0) (b 0) * d01 (a 1) (b 1) - d01 (a 0) (b 1) * d01 (a 1) (b 0) ≠ 0 := by
    rw [d01_binet]; exact mul_ne_zero ha hb
  have hW : d23 (a 2) (b 2) * d23 (a 3) (b 3) - d23 (a 2) (b 3) * d23 (a 3) (b 2) ≠ 0 := by
    rw [d23_binet]; exact mul_ne_zero ha' hb'
  have hU' : (d01 (a 0) (b 0) ≠ 0 ∧ d01 (a 1) (b 1) ≠ 0) ∨
      (d01 (a 0) (b 1) ≠ 0 ∧ d01 (a 1) (b 0) ≠ 0) := by
    by_contra h
    push Not at h
    apply hU
    by_cases h1 : d01 (a 0) (b 0) = 0
    · by_cases h2 : d01 (a 0) (b 1) = 0
      · rw [h1, h2]; ring
      · rw [h1, h.2 h2]; ring
    · rw [h.1 h1]
      by_cases h2 : d01 (a 0) (b 1) = 0
      · rw [h2]; ring
      · rw [h.2 h2]; ring
  have hW' : (d23 (a 2) (b 2) ≠ 0 ∧ d23 (a 3) (b 3) ≠ 0) ∨
      (d23 (a 2) (b 3) ≠ 0 ∧ d23 (a 3) (b 2) ≠ 0) := by
    by_contra h
    push Not at h
    apply hW
    by_cases h1 : d23 (a 2) (b 2) = 0
    · by_cases h2 : d23 (a 2) (b 3) = 0
      · rw [h1, h2]; ring
      · rw [h1, h.2 h2]; ring
    · rw [h.1 h1]
      by_cases h2 : d23 (a 2) (b 3) = 0
      · rw [h2]; ring
      · rw [h.2 h2]; ring
  rcases hU' with ⟨u0, u1⟩ | ⟨u0, u1⟩ <;> rcases hW' with ⟨w0, w1⟩ | ⟨w0, w1⟩
  · exact ⟨1, by simp, by simp, by simp, by simp, u0, u1, w0, w1⟩
  · exact ⟨Equiv.swap 2 3, by simp [Equiv.swap_apply_def], by simp [Equiv.swap_apply_def],
      by simp, by simp,
      by simpa [Equiv.swap_apply_def] using u0, by simpa [Equiv.swap_apply_def] using u1,
      by simpa [Equiv.swap_apply_def] using w0, by simpa [Equiv.swap_apply_def] using w1⟩
  · exact ⟨Equiv.swap 0 1, by simp, by simp,
      by simp [Equiv.swap_apply_def], by simp [Equiv.swap_apply_def],
      by simpa [Equiv.swap_apply_def] using u0, by simpa [Equiv.swap_apply_def] using u1,
      by simpa [Equiv.swap_apply_def] using w0, by simpa [Equiv.swap_apply_def] using w1⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by simp [Equiv.swap_apply_def],
      by simp [Equiv.swap_apply_def], by simp [Equiv.swap_apply_def],
      by simp [Equiv.swap_apply_def],
      by simpa [Equiv.swap_apply_def] using u0, by simpa [Equiv.swap_apply_def] using u1,
      by simpa [Equiv.swap_apply_def] using w0, by simpa [Equiv.swap_apply_def] using w1⟩

/-- **The split frame.** If rows `0, 1` place two vectors of `U` spanning `U` in each of the columns
`0, 1` and two vectors of `W` spanning `W` in each of the columns `2, 3`, and row `2` places two
vectors with independent `{2, 3}`-parts in columns `0, 1` and two vectors with independent
`{0, 1}`-parts in columns `2, 3`, the column normals are independent (the normal matrix is block
anti-diagonal, as in `eqFrame_good`). -/
theorem splitFrame_good (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (σ : Fin 3 → Equiv.Perm (Fin (3 + 1)))
    (hx0 : InU (A 0 (σ 0 0))) (hx1 : InU (A 0 (σ 0 1))) (hx2 : InW (A 0 (σ 0 2)))
    (hx3 : InW (A 0 (σ 0 3))) (hy0 : InU (A 1 (σ 1 0))) (hy1 : InU (A 1 (σ 1 1)))
    (hy2 : InW (A 1 (σ 1 2))) (hy3 : InW (A 1 (σ 1 3)))
    (h0 : d01 (A 0 (σ 0 0)) (A 1 (σ 1 0)) ≠ 0) (h1 : d01 (A 0 (σ 0 1)) (A 1 (σ 1 1)) ≠ 0)
    (h2 : d23 (A 0 (σ 0 2)) (A 1 (σ 1 2)) ≠ 0) (h3 : d23 (A 0 (σ 0 3)) (A 1 (σ 1 3)) ≠ 0)
    (hzA : d23 (A 2 (σ 2 0)) (A 2 (σ 2 1)) ≠ 0) (hzB : d01 (A 2 (σ 2 2)) (A 2 (σ 2 3)) ≠ 0) :
    LinearIndependent (ZMod 2) (columnNormal A σ) := by
  set x := A 2 (σ 2 0) with hx
  set y := A 2 (σ 2 1) with hy
  set z := A 2 (σ 2 2) with hz
  set w := A 2 (σ 2 3) with hw
  have hx' : x 2 ≠ 0 ∨ x 3 ≠ 0 := by
    by_contra h
    push Not at h
    exact hzA (by simp [d23, h.1, h.2])
  have hy' : y 2 ≠ 0 ∨ y 3 ≠ 0 := by
    by_contra h
    push Not at h
    exact hzA (by simp [d23, h.1, h.2])
  have hz'' : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hzB (by simp [d01, h.1, h.2])
  have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hzB (by simp [d01, h.1, h.2])
  have hcol : ∀ c, (fun i => A i (σ i c)) = ![A 0 (σ 0 c), A 1 (σ 1 c), A 2 (σ 2 c)] := by
    intro c
    funext i
    fin_cases i <;> rfl
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨fun c => ?_, !![0, 0, x 3, x 2; 0, 0, y 3, y 2; z 1, z 0, 0, 0; w 1, w 0, 0, 0], ?_,
    fun i c => ?_⟩
  · rw [hcol]
    fin_cases c
    · exact li_pair_plane 0 1 2 3 _ _ _ hx0.1 hx0.2 hy0.1 hy0.2 h0 hx'
    · exact li_pair_plane 0 1 2 3 _ _ _ hx1.1 hx1.2 hy1.1 hy1.2 h1 hy'
    · exact li_pair_plane 2 3 0 1 _ _ _ hx2.1 hx2.2 hy2.1 hy2.2 h2 hz''
    · exact li_pair_plane 2 3 0 1 _ _ _ hx3.1 hx3.2 hy3.1 hy3.2 h3 hw'
  · have hg : (!![0, 0, x 3, x 2; 0, 0, y 3, y 2; z 1, z 0, 0, 0; w 1, w 0, 0, 0] :
        Matrix (Fin 4) (Fin 4) (ZMod 2)).det = d23 x y * d01 z w := by
      rw [det_laplace_four]
      simp [d01, d23]
      ring
    rw [hg]
    exact mul_ne_zero hzA hzB
  · fin_cases i <;> fin_cases c <;>
      simp [mulVec, dotProduct, Fin.sum_univ_four, hx0.1, hx0.2, hx1.1, hx1.2, hx2.1, hx2.2,
        hx3.1, hx3.2, hy0.1, hy0.2, hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hx, hy, hz, hw] <;>
      ring_nf <;> reduce_mod_char

/-- **Property `R2` in dimension four on the stratum of a common adapted splitting.** If the first
two labelled bases of `𝔽₂⁴`, read in the coordinates of an invertible `P`, both have two vectors in
`U = span (e 0, e 1)` and two in `W = span (e 2, e 3)`, a placement with linearly independent
column normals exists. -/
theorem r2'_three_of_split (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (P : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hP : P.det ≠ 0) (α β : Equiv.Perm (Fin 4)) (hα : SplitAdapted P (A 0) α)
    (hβ : SplitAdapted P (A 1) β) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hmove : ∀ (i : Fin 3) (γ : Equiv.Perm (Fin 4)),
      (Matrix.of fun k => P *ᵥ A i (γ k)).det ≠ 0 := by
    intro i γ
    have h1 : (colMat fun k => P *ᵥ A i (γ k)).det ≠ 0 := by
      rw [colMat_mulVec_left (v := fun k => A i (γ k)), det_mul]
      exact mul_ne_zero hP (det_colMat_ne_zero ((hA i).comp γ γ.injective))
    rwa [colMat, ← det_transpose] at h1
  have ha := hmove 0 α
  rw [det_split_four _ hα.1 hα.2.1 hα.2.2.1 hα.2.2.2] at ha
  have hb := hmove 1 β
  rw [det_split_four _ hβ.1 hβ.2.1 hβ.2.2.1 hβ.2.2.2] at hb
  obtain ⟨τ, t0, t1, t2, t3, m0, m1, m2, m3⟩ :=
    exists_split_match (fun k => P *ᵥ A 0 (α k)) (fun k => P *ᵥ A 1 (β k))
      (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha)
      (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)
  have hbU : ∀ y : Fin 4, (y = 0 ∨ y = 1) → InU (P *ᵥ A 1 (β y)) := by
    rintro y (rfl | rfl)
    exacts [hβ.1, hβ.2.1]
  have hbW : ∀ y : Fin 4, (y = 2 ∨ y = 3) → InW (P *ᵥ A 1 (β y)) := by
    rintro y (rfl | rfl)
    exacts [hβ.2.2.1, hβ.2.2.2]
  have hm : (Matrix.of fun k => P *ᵥ A 2 k).det ≠ 0 := hmove 2 1
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_laplace_split (fun k => P *ᵥ A 2 k) hm
  refine ⟨![α, β * τ, ρ], linearIndependent_columnNormal_of_mulVec A _ P hP ?_⟩
  exact splitFrame_good _ _ hα.1 hα.2.1 hα.2.2.1 hα.2.2.2 (hbU _ t0) (hbU _ t1) (hbW _ t2)
    (hbW _ t3) m0 m1 m2 m3 hρ1 hρ2

/-- **Order of the rows.** The conclusion of `R2'` for a frame does not depend on the order of its
rows: a placement of the permuted frame, composed with the inverse permutation, places the frame
with the same columns. -/
theorem exists_columnNormal_of_perm_rows {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (π : Equiv.Perm (Fin n))
    (h : ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)),
      LinearIndependent (ZMod 2) (columnNormal (fun i => A (π i)) σ)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨σ, hσ⟩ := h
  rw [linearIndependent_columnNormal_iff_coord] at hσ
  obtain ⟨hind, g, hg, hz⟩ := hσ
  refine ⟨fun j => σ (π.symm j), ?_⟩
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨fun c => ?_, g, hg, fun j c => ?_⟩
  · have h1 := (linearIndependent_equiv π.symm).2 (hind c)
    convert h1 using 1
    funext j
    simp
  · simpa using hz (π.symm j) c

/-- The stratum for any two of the three rows, named by a permutation `π` of the rows. -/
theorem r2'_three_of_split_rows (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (π : Equiv.Perm (Fin 3))
    (P : Matrix (Fin 4) (Fin 4) (ZMod 2)) (hP : P.det ≠ 0) (α β : Equiv.Perm (Fin 4))
    (hα : SplitAdapted P (A (π 0)) α) (hβ : SplitAdapted P (A (π 1)) β) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  exists_columnNormal_of_perm_rows A π
    (r2'_three_of_split (fun i => A (π i)) (fun _ => hA _) P hP α β hα hβ)

/-- Satisfiability of the stratum hypotheses of `r2'_three_of_split`: the coordinate basis three
times, with `P = 1` and the identity orderings. -/
theorem split_witness :
    ∃ A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2,
      (∀ i, LinearIndependent (ZMod 2) (A i)) ∧ SplitAdapted 1 (A 0) 1 ∧
        SplitAdapted 1 (A 1) 1 := by
  refine ⟨fun _ k => Pi.single k 1, fun _ => ?_, ?_, ?_⟩
  · convert (Pi.basisFun (ZMod 2) (Fin (3 + 1))).linearIndependent using 1
    funext k
    simp
  · simp [SplitAdapted, InU, InW]
  · simp [SplitAdapted, InU, InW]

end RotaBinary
