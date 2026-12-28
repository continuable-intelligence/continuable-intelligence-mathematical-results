import RotaBinary.OneZeroBasis

/-!
# The class of bases without a vector with two zeros

A basis `u` of `𝔽₂⁵` in which every vector has at most one zero is `oneZeroBasis s` with its rows
reordered (`exists_oneZeroBasis_of_not_hasTwoZeros`): the complements `J + u i` are five distinct
vectors of weight at most one, and if every coordinate carried a zero, every column would have
exactly one zero and the five rows would sum to zero. A design survives a reordering of the rows
(`twoFreeAt_submatrix_left`), so a head of `v` against `oneZeroBasis s` at every `s`
(`HasVOrUHead`, in either orientation) gives a design for every such `u` and `v`, in both orders
(`twoFreeAt_of_hasVOrUHead`).

A bijection `σ` of the coordinates carries the head conditions from `(s, v)` to
`(σ⁻¹ s, v ∘ σ)` (`isVHead_submatrix`, `isUHead_submatrix`), so the heads at `s = 0` for every
nondegenerate `v` with a vector with two zeros give the heads at every `s`
(`hasVOrUHead_of_zero`) and a design for every pair in which `u` has no vector with two zeros
and `v` has one (`twoFreeAt_of_hasVOrUHead_zero`).

## decide sites

The two elements of `ZMod 2`, and the identities `1 + 1 = 0` and `5 • 1 + 1 = 0` in `ZMod 2`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- A design survives a reordering of the rows of the first basis. -/
theorem twoFreeAt_submatrix_left {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    (π : Equiv.Perm (Fin 5)) (h : TwoFreeAt u v) : TwoFreeAt (u.submatrix π id) v := by
  obtain ⟨S, f, f', g, hg, hgS, hgu, hgv, hS, hT, hcol⟩ := h
  have e : ∀ c, (u.submatrix π id) ((f.trans π.symm) c) = u (f c) := by
    intro c
    funext k
    simp
  refine ⟨S, f.trans π.symm, f', g, hg, hgS, fun c => ?_, hgv, hS, hT, fun c x y hxy => ?_⟩
  · rw [e]
    exact hgu c
  · refine hcol c x y fun k hk => ?_
    have hk' := hxy k hk
    rwa [e] at hk'

/-- **A basis without a vector with two zeros is `oneZeroBasis s` with its rows reordered.** -/
theorem exists_oneZeroBasis_of_not_hasTwoZeros {u : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    (hu : u.det ≠ 0) (h : ¬ HasTwoZeros u) :
    ∃ (s : Fin 5) (π : Equiv.Perm (Fin 5)), u = (oneZeroBasis s).submatrix π id := by
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have h1 : ∀ i k k', u i k = 0 → k ≠ k' → u i k' = 1 := by
    intro i k k' hk hkk'
    exact one _ fun hk' => h ⟨i, k, k', hkk', hk, hk'⟩
  have hrow : ∀ i j, u i = u j → i = j := by
    intro i j hij
    by_contra hne
    exact hu (Matrix.det_zero_of_row_eq hne hij)
  have hcol : ∃ s, ∀ i, u i s = 1 := by
    by_contra hc
    push Not at hc
    apply hu
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun _ => 1, fun h0 => one_ne_zero (congrFun h0 0), ?_⟩
    funext k
    obtain ⟨i0, hi0⟩ := hc k
    have hz0 : u i0 k = 0 := zmod_two_eq_zero_of_ne_one _ hi0
    have hrowk : ∀ i, u i k = 1 + if i = i0 then 1 else 0 := by
      intro i
      by_cases hi : i = i0
      · rw [if_pos hi, hi, hz0]
        decide
      · rw [if_neg hi, add_zero]
        by_contra hne
        have hz : u i k = 0 := zmod_two_eq_zero_of_ne_one _ hne
        apply hi
        apply hrow
        funext k'
        by_cases hk : k = k'
        · rw [← hk, hz, hz0]
        · rw [h1 i k k' hz hk, h1 i0 k k' hz0 hk]
    simp only [vecMul, dotProduct, one_mul, Pi.zero_apply]
    rw [Fintype.sum_congr _ _ hrowk, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i0), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  obtain ⟨s, hs⟩ := hcol
  let g : Fin 5 → Fin 5 := fun i => if hz : ∃ k, u i k = 0 then hz.choose else s
  have hg : ∀ i, u i = oneZeroBasis s (g i) := by
    intro i
    funext k
    by_cases hz : ∃ k, u i k = 0
    · have hgi : g i = hz.choose := dif_pos hz
      have hc0 : u i hz.choose = 0 := hz.choose_spec
      have hcs : hz.choose ≠ s := by
        intro e
        rw [e, hs i] at hc0
        exact one_ne_zero hc0
      rw [hgi, oneZeroBasis_apply]
      by_cases hk : hz.choose = k
      · rw [if_pos (And.intro hcs hk), ← hk]
        exact hc0
      · rw [if_neg fun h' => hk h'.2]
        exact h1 i _ k hc0 hk
    · have hgi : g i = s := dif_neg hz
      rw [hgi, oneZeroBasis_row_self]
      exact one _ fun h0 => hz ⟨k, h0⟩
  have hinj : Function.Injective g := fun i j hij => hrow i j (by rw [hg i, hg j, hij])
  refine ⟨s, Equiv.ofBijective g hinj.bijective_of_finite, ?_⟩
  ext i k
  rw [submatrix_apply]
  exact congrFun (hg i) k

/-- A head of `v` against `oneZeroBasis s` in one of the two orientations. -/
def HasVOrUHead (s : Fin 5) (v : Matrix (Fin 5) (Fin 5) (ZMod 2)) : Prop :=
  (∃ (ω : Equiv.Perm (Fin 5)) (b0 b1 b2 : Fin 5), IsVHead s v ω b0 b1 b2) ∨
    ∃ (ω : Equiv.Perm (Fin 5)) (a0 a1 : Fin 5), IsUHead s v ω a0 a1

/-- **A head of `v` at every `s` gives a design** with every basis without a vector with two
zeros, in both orders. -/
theorem twoFreeAt_of_hasVOrUHead {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)} (hu : u.det ≠ 0)
    (h2 : ¬ HasTwoZeros u) (hv : ∀ s, HasVOrUHead s v) : TwoFreeAt u v ∧ TwoFreeAt v u := by
  obtain ⟨s, π, rfl⟩ := exists_oneZeroBasis_of_not_hasTwoZeros hu h2
  have h : TwoFreeAt (oneZeroBasis s) v := by
    rcases hv s with ⟨ω, b0, b1, b2, hV⟩ | ⟨ω, a0, a1, hU⟩
    · exact (twoFreeAt_of_isVHead hV).1
    · exact (twoFreeAt_of_isUHead hU).1
  have h' := twoFreeAt_submatrix_left π h
  exact ⟨h', twoFreeAt_swap h'⟩

theorem headX_submatrix (u : Matrix (Fin 5) (Fin 5) (ZMod 2)) (σ ω : Equiv.Perm (Fin 5))
    (a0 a1 : Fin 5) : headX (u.submatrix id σ) (σ.symm * ω) a0 a1 = headX u ω a0 a1 := by
  ext i j
  simp [headX]

theorem headY_submatrix (v : Matrix (Fin 5) (Fin 5) (ZMod 2)) (σ ω : Equiv.Perm (Fin 5))
    (b0 b1 b2 : Fin 5) : headY (v.submatrix id σ) (σ.symm * ω) b0 b1 b2 = headY v ω b0 b1 b2 := by
  ext i j
  simp [headY]

/-- The conditions `IsVHead` move along a bijection of the coordinates. -/
theorem isVHead_submatrix {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω : Equiv.Perm (Fin 5)} {b0 b1 b2 : Fin 5} (σ : Equiv.Perm (Fin 5))
    (h : IsVHead s v ω b0 b1 b2) :
    IsVHead (σ.symm s) (v.submatrix id σ) (σ.symm * ω) b0 b1 b2 := by
  have e : ∀ i k, v.submatrix id σ i ((σ.symm * ω) k) = v i (ω k) := fun i k => by simp
  have es : ∀ k, (σ.symm * ω) k = σ.symm s ↔ ω k = s := fun k => by simp
  simpa only [IsVHead, e, es, ne_eq, headY_submatrix] using h

/-- The conditions `IsUHead` move along a bijection of the coordinates. -/
theorem isUHead_submatrix {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω : Equiv.Perm (Fin 5)} {a0 a1 : Fin 5} (σ : Equiv.Perm (Fin 5))
    (h : IsUHead s v ω a0 a1) : IsUHead (σ.symm s) (v.submatrix id σ) (σ.symm * ω) a0 a1 := by
  have e : ∀ i k, v.submatrix id σ i ((σ.symm * ω) k) = v i (ω k) := fun i k => by simp
  have es : ∀ k, σ.symm s = (σ.symm * ω) k ↔ s = ω k := fun k => by simp
  simpa only [IsUHead, e, es, ne_eq, headX_submatrix] using h

theorem hasVOrUHead_submatrix {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    (σ : Equiv.Perm (Fin 5)) (h : HasVOrUHead s v) :
    HasVOrUHead (σ.symm s) (v.submatrix id σ) := by
  rcases h with ⟨ω, b0, b1, b2, hV⟩ | ⟨ω, a0, a1, hU⟩
  · exact Or.inl ⟨σ.symm * ω, b0, b1, b2, isVHead_submatrix σ hV⟩
  · exact Or.inr ⟨σ.symm * ω, a0, a1, isUHead_submatrix σ hU⟩

/-- **The heads at `s = 0` give the heads at every `s`**, by the transposition `(0 s)` of the
coordinates. -/
theorem hasVOrUHead_of_zero
    (h0 : ∀ v : Matrix (Fin 5) (Fin 5) (ZMod 2), v.det ≠ 0 → HasTwoZeros v → HasVOrUHead 0 v)
    {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} (hv : v.det ≠ 0) (h2 : HasTwoZeros v) (s : Fin 5) :
    HasVOrUHead s v := by
  have hdet : (v.submatrix id (Equiv.swap 0 s)).det ≠ 0 := by
    rw [det_permute']
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 s)) with h | h <;> simp [h, hv]
  have htwo : HasTwoZeros (v.submatrix id (Equiv.swap 0 s)) := by
    obtain ⟨i, k, k', hk, hk1, hk2⟩ := h2
    exact ⟨i, Equiv.swap 0 s k, Equiv.swap 0 s k', (Equiv.swap 0 s).injective.ne hk,
      by simpa using hk1, by simpa using hk2⟩
  have hvv : (v.submatrix id (Equiv.swap 0 s)).submatrix id (Equiv.swap 0 s) = v := by
    ext i k
    simp
  have h := hasVOrUHead_submatrix (Equiv.swap 0 s) (h0 _ hdet htwo)
  rwa [Equiv.symm_swap, Equiv.swap_apply_left, hvv] at h

/-- **The heads at `s = 0` close every pair in which `u` has no vector with two zeros and `v`
has one**, in both orders. -/
theorem twoFreeAt_of_hasVOrUHead_zero
    (h0 : ∀ v : Matrix (Fin 5) (Fin 5) (ZMod 2), v.det ≠ 0 → HasTwoZeros v → HasVOrUHead 0 v)
    {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)} (hu : u.det ≠ 0) (hv : v.det ≠ 0)
    (h2u : ¬ HasTwoZeros u) (h2v : HasTwoZeros v) : TwoFreeAt u v ∧ TwoFreeAt v u :=
  twoFreeAt_of_hasVOrUHead hu h2u (hasVOrUHead_of_zero h0 hv h2v)

end RotaBinary
