import RotaBinary.FullP

/-!
# The full-flat law with a short row, the form (A)

Rows 0, 1, 2 full (vectors `2, 3, 4` in a flat `P` of dimension three); the short row 3 has
`p = A 3 2`, `p' = A 3 3` in `P`, and its vector `u = A 3 4` has the class of `x = A 0 0`
(`u + x ∈ P`). The form (A) puts `u` beside `x` in an X-column. When the row
`s' = (A 3 0, A 3 1, p, p', u + x)` is a basis (the rank equality of the law (branch A)), the frame
`A'` with row `s'` is a the full-flat law frame, and a the full-flat law placement with `x` and
`u + x` in one column is a placement of `A` with the same column spans.

* `fullPXq_good_ctl`: the full-flat law (`fullP_good`) with control: the placement keeps the vector
  `π 0 0` of row 0 and the vector `π 3 4` of row 3 in column 0 (the Rota grid columns relabelled
  by a transposition);
* `fullPXq_shift`: the columns `(a, b, c, d + a)` and `(a, b, c, d)` have the same span, and the
  first independent gives the second independent;
* `fullPXq_transfer`: a good placement of `A'` with `x`, `u + x` in column 0 is good for `A`;
* `fullPXq_formA`: the form (A).

## decide sites

None. `fin_cases` only on one index of `Fin 4`, `Fin 3` or `Fin 2` (a family of constant
size), as in `fullP_good`.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- (FA) **the full-flat law with control** (the proof of `fullP_good` with the grid columns
relabelled). -/
theorem fullPXq_good_ctl (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hdim : finrank (ZMod 2) P = 3) (π : Fin 4 → Equiv.Perm (Fin 5))
    (hπ : ∀ i (k : Fin 3), A i (π i (Fin.natAdd 2 k)) ∈ P) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) ∧
      σ 0 0 = π 0 0 ∧ σ 3 0 = π 3 4 := by
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : Fin 4 → Fin 5 → Fin 5 → ZMod 2, A₁ = fun i k => A i (π i k) :=
    ⟨_, rfl⟩
  have hli₁ : ∀ i, LinearIndependent (ZMod 2) (A₁ i) := fun i => by
    rw [hA₁]
    exact (hA i).comp _ (π i).injective
  have hP₁ : ∀ i (k : Fin 3), A₁ i (Fin.natAdd 2 k) ∈ P := fun i k => by
    rw [hA₁]
    exact hπ i k
  have hnat : Function.Injective (Fin.natAdd 2 : Fin 3 → Fin 5) := fun a b h => Fin.ext (by
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd] at h'
    omega)
  -- (G) the Rota grid of the P-parts of rows 1-3
  obtain ⟨τ₀, hτ₀⟩ := fullP_rota_three P hdim (fun j k => A₁ j.succ (Fin.natAdd 2 k))
    (fun j k => hP₁ j.succ k) (fun j => (hli₁ j.succ).comp _ hnat)
  -- (control) the grid columns relabelled so that the short row's slot 4 lies in column 0
  set γ : Equiv.Perm (Fin 3) := Equiv.swap 0 ((τ₀ 2).symm 2) with hγ
  set τ : Fin 3 → Equiv.Perm (Fin 3) := fun i => γ.trans (τ₀ i) with hτdef
  have hτ : ∀ j, LinearIndependent (ZMod 2) fun i => A₁ i.succ (Fin.natAdd 2 (τ i j)) :=
    fun j => hτ₀ (γ j)
  have hτ20 : τ 2 0 = 2 := by
    change τ₀ 2 (Equiv.swap 0 ((τ₀ 2).symm 2) 0) = 2
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  -- (G) the matching of the P-part of row 0 with the third column q of the grid
  obtain ⟨ρ, hρli, hρmeet⟩ := fullP_r2_two P hdim
    ![fun k => A₁ 0 (Fin.natAdd 2 k), fun j => A₁ j.succ (Fin.natAdd 2 (τ j 2))]
    (fun i k => by
      fin_cases i
      · exact hP₁ 0 k
      · exact hP₁ k.succ (τ k 2))
    (fun i => by
      fin_cases i
      · exact (hli₁ 0).comp _ hnat
      · exact hτ 2)
  set δ : Equiv.Perm (Fin 3) := (ρ 1).symm.trans (ρ 0) with hδ
  have hpair : ∀ j, LinearIndependent (ZMod 2)
      ![A₁ 0 (Fin.natAdd 2 (δ j)), A₁ j.succ (Fin.natAdd 2 (τ j 2))] := by
    intro j
    have h := hρli ((ρ 1).symm j)
    have e : (fun i => ![fun k => A₁ 0 (Fin.natAdd 2 k),
        fun j => A₁ j.succ (Fin.natAdd 2 (τ j 2))] i (ρ i ((ρ 1).symm j))) =
        ![A₁ 0 (Fin.natAdd 2 (δ j)), A₁ j.succ (Fin.natAdd 2 (τ j 2))] := by
      funext i
      fin_cases i
      · rfl
      · change A₁ (ρ 1 ((ρ 1).symm j)).succ (Fin.natAdd 2 (τ (ρ 1 ((ρ 1).symm j)) 2)) =
          A₁ j.succ (Fin.natAdd 2 (τ j 2))
        rw [Equiv.apply_symm_apply]
    rwa [e] at h
  have hmeet : ∀ z, (∀ j, z ∈ span (ZMod 2)
      {A₁ 0 (Fin.natAdd 2 (δ j)), A₁ j.succ (Fin.natAdd 2 (τ j 2))}) → z = 0 := by
    intro z hz
    apply hρmeet z
    intro c
    have h := hz (ρ 1 c)
    have e : (fun i => ![fun k => A₁ 0 (Fin.natAdd 2 k),
        fun j => A₁ j.succ (Fin.natAdd 2 (τ j 2))] i (ρ i c)) =
        ![A₁ 0 (Fin.natAdd 2 (δ (ρ 1 c))), A₁ (ρ 1 c).succ (Fin.natAdd 2 (τ (ρ 1 c) 2))] := by
      funext i
      fin_cases i
      · change A₁ 0 (Fin.natAdd 2 (ρ 0 c)) = A₁ 0 (Fin.natAdd 2 (δ (ρ 1 c)))
        rw [hδ, Equiv.trans_apply, Equiv.symm_apply_apply]
      · rfl
    rw [e, Matrix.range_cons_cons_empty]
    exact h
  -- (C) the class law on rows 1-3
  obtain ⟨s, hs1, hs2, hs3⟩ := fullP_class_law
    (fun j k => P.mkQ (A₁ j.succ (Fin.castAdd 3 k)))
    (fun j => (fullP_row_classes P hdim _ (hli₁ j.succ) (hP₁ j.succ)).1)
    (fun j => (fullP_row_classes P hdim _ (hli₁ j.succ) (hP₁ j.succ)).2.1)
    (fun j => (fullP_row_classes P hdim _ (hli₁ j.succ) (hP₁ j.succ)).2.2)
    (fun j w => fullP_cov P _ (hli₁ j.succ) (hP₁ j.succ) w)
  -- the normalized frame
  let π' : Fin 4 → Equiv.Perm (Fin 5) := Fin.cases (fullP_lift 1 δ) fun j => fullP_lift (s j) (τ j)
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : Fin 4 → Fin 5 → Fin 5 → ZMod 2, A₂ = fun i k => A₁ i (π' i k) :=
    ⟨_, rfl⟩
  have hX : ∀ j (k : Fin 2), A₂ j.succ (Fin.castAdd 3 k) = A₁ j.succ (Fin.castAdd 3 (s j k)) := by
    intro j k
    rw [hA₂]
    exact congrArg (A₁ j.succ) (fullP_lift_castAdd (s j) (τ j) k)
  have hY : ∀ j (k : Fin 3), A₂ j.succ (Fin.natAdd 2 k) = A₁ j.succ (Fin.natAdd 2 (τ j k)) := by
    intro j k
    rw [hA₂]
    exact congrArg (A₁ j.succ) (fullP_lift_natAdd (s j) (τ j) k)
  have h0 : ∀ k : Fin 3, A₂ 0 (Fin.natAdd 2 k) = A₁ 0 (Fin.natAdd 2 (δ k)) := by
    intro k
    rw [hA₂]
    exact congrArg (A₁ 0) (fullP_lift_natAdd 1 δ k)
  have hli₂ : ∀ i, LinearIndependent (ZMod 2) (A₂ i) := fun i => by
    rw [hA₂]
    exact (hli₁ i).comp _ (π' i).injective
  have hP₂ : ∀ i (k : Fin 3), A₂ i (Fin.natAdd 2 k) ∈ P := by
    intro i k
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h0]
      exact hP₁ 0 _
    · rw [hY]
      exact hP₁ _ _
  have hcol : ∀ c : Fin 3, (fun j : Fin 3 => A₂ j.succ (Fin.natAdd 2 c)) =
      fun j => A₁ j.succ (Fin.natAdd 2 (τ j c)) := fun c => funext fun j => hY j c
  have hx : LinearIndependent (ZMod 2) ![A₂ 1 2, A₂ 2 2, A₂ 3 2] := by
    have e : ![A₂ 1 2, A₂ 2 2, A₂ 3 2] = fun j : Fin 3 => A₂ j.succ (Fin.natAdd 2 (0 : Fin 3)) := by
      funext j
      fin_cases j <;> rfl
    rw [e, hcol]
    exact hτ 0
  have hw : LinearIndependent (ZMod 2) ![A₂ 1 3, A₂ 2 3, A₂ 3 3] := by
    have e : ![A₂ 1 3, A₂ 2 3, A₂ 3 3] = fun j : Fin 3 => A₂ j.succ (Fin.natAdd 2 (1 : Fin 3)) := by
      funext j
      fin_cases j <;> rfl
    rw [e, hcol]
    exact hτ 1
  have hy : ∀ j : Fin 3, A₂ 0 (Fin.natAdd 2 j) = A₁ 0 (Fin.natAdd 2 (δ j)) ∧
      A₂ j.succ (Fin.natAdd 2 (2 : Fin 3)) = A₁ j.succ (Fin.natAdd 2 (τ j 2)) :=
    fun j => ⟨h0 j, hY j 2⟩
  have e02 : A₂ 0 2 = A₁ 0 (Fin.natAdd 2 (δ 0)) := (hy 0).1
  have e03 : A₂ 0 3 = A₁ 0 (Fin.natAdd 2 (δ 1)) := (hy 1).1
  have e04 : A₂ 0 4 = A₁ 0 (Fin.natAdd 2 (δ 2)) := (hy 2).1
  have e14 : A₂ 1 4 = A₁ 1 (Fin.natAdd 2 (τ 0 2)) := (hy 0).2
  have e24 : A₂ 2 4 = A₁ 2 (Fin.natAdd 2 (τ 1 2)) := (hy 1).2
  have e34 : A₂ 3 4 = A₁ 3 (Fin.natAdd 2 (τ 2 2)) := (hy 2).2
  have hc2 : A₂ 2 1 + A₂ 3 0 ∉ P := by
    apply fullP_add_not_mem
    rw [show A₂ 2 1 = A₁ 2 (Fin.castAdd 3 (s 1 1)) from hX 1 1,
      show A₂ 3 0 = A₁ 3 (Fin.castAdd 3 (s 2 0)) from hX 2 0]
    exact hs1
  have hc3 : A₂ 1 0 + A₂ 3 1 ∉ P := by
    apply fullP_add_not_mem
    rw [show A₂ 1 0 = A₁ 1 (Fin.castAdd 3 (s 0 0)) from hX 0 0,
      show A₂ 3 1 = A₁ 3 (Fin.castAdd 3 (s 2 1)) from hX 2 1]
    exact hs2
  have hc4 : A₂ 1 1 + A₂ 2 0 ∉ P := by
    apply fullP_add_not_mem
    rw [show A₂ 1 1 = A₁ 1 (Fin.castAdd 3 (s 0 1)) from hX 0 1,
      show A₂ 2 0 = A₁ 2 (Fin.castAdd 3 (s 1 0)) from hX 1 0]
    exact hs3
  have hgood := fullP_core A₂ P hdim hli₂ hP₂ hx hw
    (by rw [e02, e14]; exact hpair 0) (by rw [e03, e24]; exact hpair 1)
    (by rw [e04, e34]; exact hpair 2)
    (fun z h2 h3 h4 => by
      rw [e02, e14] at h2
      rw [e03, e24] at h3
      rw [e04, e34] at h4
      refine hmeet z fun j => ?_
      fin_cases j
      exacts [h2, h3, h4])
    hc2 hc3 hc4
  refine ⟨fun i => π i * π' i * fullP_sigma i, ?_, ?_, ?_⟩
  · subst hA₂
    subst hA₁
    exact hgood
  · change π 0 (fullP_lift 1 δ (Fin.castAdd 3 0)) = π 0 0
    rw [fullP_lift_castAdd]
    rfl
  · change π 3 (fullP_lift (s 2) (τ 2) (Fin.natAdd 2 (0 : Fin 3))) = π 3 4
    rw [fullP_lift_natAdd, hτ20]
    rfl

section Shift

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- (FA) Adding the first entry to the last one changes neither the span nor independence. -/
theorem fullPXq_shift {a b c d : V} (h : LinearIndependent (ZMod 2) ![a, b, c, d + a]) :
    LinearIndependent (ZMod 2) ![a, b, c, d] ∧
      span (ZMod 2) (Set.range ![a, b, c, d + a]) = span (ZMod 2) (Set.range ![a, b, c, d]) := by
  have m : ∀ k : Fin 4, ![a, b, c, d] k ∈ span (ZMod 2) (Set.range ![a, b, c, d]) :=
    fun k => subset_span ⟨k, rfl⟩
  have m' : ∀ k : Fin 4, ![a, b, c, d + a] k ∈ span (ZMod 2) (Set.range ![a, b, c, d + a]) :=
    fun k => subset_span ⟨k, rfl⟩
  refine ⟨?_, le_antisymm (span_le.2 (Set.range_subset_iff.2 fun k => ?_))
    (span_le.2 (Set.range_subset_iff.2 fun k => ?_))⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • a + g 1 • b + g 2 • c + g 3 • d = 0 := by
      simpa [Fin.sum_univ_four] using hg
    have key : (g 0 + g 3) • a + g 1 • b + g 2 • c + g 3 • (d + a) = 0 := by
      have r : (g 0 + g 3) • a + g 1 • b + g 2 • c + g 3 • (d + a) =
          g 0 • a + g 1 • b + g 2 • c + g 3 • d + (g 3 • a + g 3 • a) := by
        module
      rw [r, hg', fullP_add_self, add_zero]
    have h' := Fintype.linearIndependent_iff.1 h ![g 0 + g 3, g 1, g 2, g 3] (by
      simpa [Fin.sum_univ_four] using key)
    have h0 : g 0 + g 3 = 0 := h' 0
    have h1 : g 1 = 0 := h' 1
    have h2 : g 2 = 0 := h' 2
    have h3 : g 3 = 0 := h' 3
    rw [h3, add_zero] at h0
    fin_cases i
    exacts [h0, h1, h2, h3]
  · fin_cases k
    · exact m 0
    · exact m 1
    · exact m 2
    · exact add_mem (m 3) (m 0)
  · fin_cases k
    · exact m' 0
    · exact m' 1
    · exact m' 2
    · change d ∈ _
      have h := add_mem (m' 3) (m' 0)
      change d + a + a ∈ _ at h
      rwa [add_assoc, fullP_add_self, add_zero] at h

end Shift

/-- (FA) **Transfer.** A good placement of the frame with `A 3 4` replaced by `A 3 4 + A 0 0`, in
which column 0 holds `A 0 0` and the replaced vector, is good for the frame itself. -/
theorem fullPXq_transfer (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (σ : Fin 4 → Equiv.Perm (Fin 5))
    (h00 : σ 0 0 = 0) (h30 : σ 3 0 = 4)
    (hgood : LinearIndependent (ZMod 2)
      (columnNormal (fun i k => if i = 3 ∧ k = 4 then A 3 4 + A 0 0 else A i k) σ)) :
    LinearIndependent (ZMod 2) (columnNormal A σ) := by
  set A' : Fin 4 → Fin 5 → Fin 5 → ZMod 2 :=
    fun i k => if i = 3 ∧ k = 4 then A 3 4 + A 0 0 else A i k with hA'
  rw [linearIndependent_columnNormal_iff] at hgood ⊢
  obtain ⟨hli, hk⟩ := hgood
  have hc : ∀ c, c ≠ 0 → (fun i => A' i (σ i c)) = fun i => A i (σ i c) := by
    intro c hc
    funext i
    simp only [hA']
    rw [if_neg]
    rintro ⟨rfl, h⟩
    exact hc ((σ 3).injective (h.trans h30.symm))
  have e0 : (fun i => A i (σ i 0)) = ![A 0 0, A 1 (σ 1 0), A 2 (σ 2 0), A 3 4] := by
    funext i
    fin_cases i <;> simp [h00, h30]
  have e0' : (fun i => A' i (σ i 0)) = ![A 0 0, A 1 (σ 1 0), A 2 (σ 2 0), A 3 4 + A 0 0] := by
    funext i
    fin_cases i <;> simp [hA', h00, h30]
  have hs := fullPXq_shift (by rw [← e0']; exact hli 0)
  refine ⟨fun c => ?_, fun z hz => hk z fun c => ?_⟩
  · by_cases h : c = 0
    · subst h
      rw [e0]
      exact hs.1
    · rw [← hc c h]
      exact hli c
  · by_cases h : c = 0
    · subst h
      have hz0 := hz 0
      rw [e0, ← hs.2] at hz0
      rw [e0']
      exact hz0
    · rw [hc c h]
      exact hz c

/-- (FA) **Form (A).** -/
theorem fullPXq_formA (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hdim : finrank (ZMod 2) P = 3)
    (hP : ∀ (i : Fin 3) (k : Fin 3), A i.castSucc (Fin.natAdd 2 k) ∈ P)
    (h32 : A 3 2 ∈ P) (h33 : A 3 3 ∈ P) (hu : A 3 4 + A 0 0 ∈ P)
    (hs : LinearIndependent (ZMod 2) fun k => if k = 4 then A 3 4 + A 0 0 else A 3 k) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  set A' : Fin 4 → Fin 5 → Fin 5 → ZMod 2 :=
    fun i k => if i = 3 ∧ k = 4 then A 3 4 + A 0 0 else A i k with hA'
  have hrow : ∀ i : Fin 3, A' i.castSucc = A i.castSucc := by
    intro i
    funext k
    simp only [hA']
    rw [if_neg]
    rintro ⟨h, -⟩
    fin_cases i <;> simp at h
  have hrow3 : A' 3 = fun k => if k = 4 then A 3 4 + A 0 0 else A 3 k := by
    funext k
    simp [hA']
  have hA'li : ∀ i, LinearIndependent (ZMod 2) (A' i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change LinearIndependent (ZMod 2) (A' 3)
      rw [hrow3]
      exact hs
    · rw [hrow j]
      exact hA _
  have hπ : ∀ i (k : Fin 3), A' i ((1 : Equiv.Perm (Fin 5)) (Fin.natAdd 2 k)) ∈ P := by
    intro i k
    rw [Equiv.Perm.one_apply]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change A' 3 (Fin.natAdd 2 k) ∈ P
      rw [hrow3]
      fin_cases k
      · simpa using h32
      · simpa using h33
      · simpa using hu
    · rw [hrow j]
      exact hP j k
  obtain ⟨σ, hσ, h00, h30⟩ := fullPXq_good_ctl A' hA'li P hdim (fun _ => 1) hπ
  exact ⟨σ, fullPXq_transfer A σ h00 h30 hσ⟩

end RotaBinary
