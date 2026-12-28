import RotaBinary.WindowHead

/-!
# Orientation of window designs and heads

A window design does not depend on the order of the two bases: the windows of a column are
independent in either order and span the same plane (`windowAt_swap`). A design for two free
bases is a design for them in the other order (`twoFreeAt_swap`).

A head (`IsHead`) is the conjunction of the nine local conditions of the head law
`windowAt_of_head`. A head in either orientation gives a window design for the pair
(`exists_windowAt_of_isHead_or`) and so a design (`twoFreeAt_of_isHead_or`).

A vector with two zeros (`HasTwoZeros`) separates a pair from the class in which every vector has
at most one zero. On the pair `cutU, cutV` only one vector of `cutV` has two zeros, and the nine
head conditions hold (`cut_premise_isHead`). The basis `forcedV` (`J + e₁, J + e₂, J + e₃,
J + e₄, J + e₁ + e₄` as rows, `J` the all-ones vector) lies where the vector with two zeros is
forced into the first column of a head; the pair `cutU, forcedV` has a head at the same cyclic
order (`isHead_forced`).

## decide sites

On the fixed pairs: the zero patterns (`not_hasTwoZeros_cutU`, `hasTwoZeros_forcedV`), the
products with the left inverses (`forcedV_det`, `forced_headY`), and the seven local head
conditions (`isHead_cut`, `isHead_forced`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- A window design for two bases is a window design for them in the other order. -/
theorem windowAt_swap {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {ω f f' : Equiv.Perm (Fin 5)}
    (h : WindowAt u v ω f f') : WindowAt v u ω f' f := by
  obtain ⟨hind, hker⟩ := h
  refine ⟨fun c => LinearIndependent.pair_symm_iff.1 (hind c), fun z hz => hker z fun c => ?_⟩
  rw [Set.pair_comm]
  exact hz c

theorem windowAt_comm {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {ω f f' : Equiv.Perm (Fin 5)} :
    WindowAt u v ω f f' ↔ WindowAt v u ω f' f :=
  ⟨windowAt_swap, windowAt_swap⟩

/-- A design for two free bases is a design for them in the other order. -/
theorem twoFreeAt_swap {κ : Type} [Fintype κ] [DecidableEq κ] {u v : Matrix κ κ (ZMod 2)}
    (h : TwoFreeAt u v) : TwoFreeAt v u := by
  obtain ⟨S, f, f', g, hg, hgS, hgu, hgv, hS, hT, hcol⟩ := h
  refine ⟨S, f', f, g, hg, hgS, hgv, hgu, hS, hT, fun c x y hxy => ?_⟩
  obtain ⟨hy, hx⟩ := hcol c y x fun k hk => by
    rw [add_comm]
    exact hxy k hk
  exact ⟨hx, hy⟩

theorem twoFreeAt_comm {κ : Type} [Fintype κ] [DecidableEq κ] {u v : Matrix κ κ (ZMod 2)} :
    TwoFreeAt u v ↔ TwoFreeAt v u :=
  ⟨twoFreeAt_swap, twoFreeAt_swap⟩

/-- The nine local conditions of the head law `windowAt_of_head`: the vectors `u a0, v b0` of
column `0` vanish at `ω 2` with minor one on `ω 0, ω 1`; the vectors `u a1, v b1` of column
`1` have minor one on `ω 1, ω 2` and zero on `ω 2, ω 3`; `v b2` is `1` at `ω 2` and `0` at
`ω 3`; and `headX`, `headY` are invertible. -/
def IsHead (u v : Matrix (Fin 5) (Fin 5) (ZMod 2)) (ω : Equiv.Perm (Fin 5))
    (a0 a1 b0 b1 b2 : Fin 5) : Prop :=
  u a0 (ω 2) = 0 ∧ v b0 (ω 2) = 0 ∧
    u a0 (ω 0) * v b0 (ω 1) + u a0 (ω 1) * v b0 (ω 0) = 1 ∧
    u a1 (ω 1) * v b1 (ω 2) + u a1 (ω 2) * v b1 (ω 1) = 1 ∧
    u a1 (ω 2) * v b1 (ω 3) + u a1 (ω 3) * v b1 (ω 2) = 0 ∧
    v b2 (ω 2) = 1 ∧ v b2 (ω 3) = 0 ∧
    (headX u ω a0 a1).det ≠ 0 ∧ (headY v ω b0 b1 b2).det ≠ 0

theorem exists_windowAt_of_isHead {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω : Equiv.Perm (Fin 5)} {a0 a1 b0 b1 b2 : Fin 5} (h : IsHead u v ω a0 a1 b0 b1 b2) :
    ∃ f f' : Equiv.Perm (Fin 5), WindowAt u v ω f f' := by
  obtain ⟨hx0, hy0, h0, h1, ha, hy2, hy2', hX, hY⟩ := h
  exact windowAt_of_head hx0 hy0 h0 h1 ha hy2 hy2' hX hY

/-- A head in either orientation gives a window design for the pair. -/
theorem exists_windowAt_of_isHead_or {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω : Equiv.Perm (Fin 5)} {a0 a1 b0 b1 b2 : Fin 5}
    (h : IsHead u v ω a0 a1 b0 b1 b2 ∨ IsHead v u ω a0 a1 b0 b1 b2) :
    ∃ f f' : Equiv.Perm (Fin 5), WindowAt u v ω f f' := by
  rcases h with h | h
  · exact exists_windowAt_of_isHead h
  · obtain ⟨f, f', hw⟩ := exists_windowAt_of_isHead h
    exact ⟨f', f, windowAt_swap hw⟩

/-- A head in either orientation gives a design for the pair. -/
theorem twoFreeAt_of_isHead_or {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω : Equiv.Perm (Fin 5)} {a0 a1 b0 b1 b2 : Fin 5}
    (h : IsHead u v ω a0 a1 b0 b1 b2 ∨ IsHead v u ω a0 a1 b0 b1 b2) : TwoFreeAt u v := by
  obtain ⟨f, f', hw⟩ := exists_windowAt_of_isHead_or h
  exact twoFreeAt_of_windowAt hw

/-- Some vector of the basis has two zeros. -/
def HasTwoZeros (u : Matrix (Fin 5) (Fin 5) (ZMod 2)) : Prop :=
  ∃ i k k' : Fin 5, k ≠ k' ∧ u i k = 0 ∧ u i k' = 0

theorem hasTwoZeros_cutV : HasTwoZeros cutV :=
  ⟨4, 1, 4, by decide, cutV_two_zeros.1, cutV_two_zeros.2⟩

/-- Every vector of `cutU` has at most one zero. -/
theorem not_hasTwoZeros_cutU : ¬ HasTwoZeros cutU := by
  rintro ⟨i, k, k', hk, h1, h2⟩
  have hz : ∀ i k : Fin 5, cutU i k = 0 → k = i - 1 := by
    intro i k
    fin_cases i <;> fin_cases k <;> decide
  exact hk ((hz i k h1).trans (hz i k' h2).symm)

theorem isHead_cut : IsHead cutU cutV (Equiv.addRight 4) 2 1 4 0 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, cut_headX,
    cut_headY⟩

/-- The premise, met by one vector of one basis only, and the nine head conditions hold
together. -/
theorem cut_premise_isHead :
    cutU.det ≠ 0 ∧ cutV.det ≠ 0 ∧ ¬ HasTwoZeros cutU ∧ HasTwoZeros cutV ∧
      IsHead cutU cutV (Equiv.addRight 4) 2 1 4 0 2 :=
  ⟨cutU_det, cutV_det, not_hasTwoZeros_cutU, hasTwoZeros_cutV, isHead_cut⟩

/-- The basis `J + e₁, J + e₂, J + e₃, J + e₄, J + e₁ + e₄` of `𝔽₂⁵`, as rows. -/
def forcedV : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 0, 1, 1, 1; 1, 1, 0, 1, 1; 1, 1, 1, 0, 1; 1, 1, 1, 1, 0; 1, 0, 1, 1, 0]

theorem forcedV_det : forcedV.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := !![0, 1, 1, 0, 1; 0, 0, 0, 1, 1; 1, 1, 0, 1, 1;
    1, 0, 1, 1, 1; 1, 0, 0, 0, 1]) (by decide)

theorem hasTwoZeros_forcedV : HasTwoZeros forcedV :=
  ⟨4, 1, 4, by decide, by decide, by decide⟩

theorem forced_headY : (headY forcedV (Equiv.addRight 4) 4 3 1).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := !![1, 1, 1, 0, 1; 0, 0, 1, 0, 0; 0, 0, 1, 1, 1;
    0, 1, 0, 0, 0; 1, 0, 0, 0, 0]) (by decide)

/-- The pair `cutU, forcedV` has a head. -/
theorem isHead_forced : IsHead cutU forcedV (Equiv.addRight 4) 2 1 4 3 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, cut_headX,
    forced_headY⟩

theorem twoFreeAt_forced : TwoFreeAt cutU forcedV :=
  twoFreeAt_of_isHead_or (Or.inl isHead_forced)

end RotaBinary
