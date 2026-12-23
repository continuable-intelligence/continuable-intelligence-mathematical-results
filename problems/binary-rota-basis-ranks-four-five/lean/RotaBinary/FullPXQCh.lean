import RotaBinary.FullPXQFormA
import RotaBinary.FullPXQFormB
import RotaBinary.FullPXQYcol
import RotaBinary.FullPXQReindex
import RotaBinary.FullPXFit

/-!
# The full-flat law with a short row, the choice law: tools and branch A

The normalized frame `N`: rows 0, 1, 2 with slots 2, 3, 4 in a flat `P` of dimension three, row 3
with `p = A 3 2`, `p' = A 3 3` in `P` and slots 0, 1, 4 off `P`. The first disjunct of the choice
law, the law (branch A), asks for a full row `i`, a slot `m` of it off `P` and a slot `k` of row 3
off `P` with `A 3 k + A i m ∈ P` and the row 3 with `A 3 k` replaced by that sum a basis.

* `fullPXq_upd`: over `𝔽₂`, when the replaced row is not a basis, `A 3 k + x` lies in the span
  of the other vectors of row 3 (the coordinate of `x` at `k` is one);
* `fullPXq_perm`: a permutation of `Fin 5` fixing 2, 3 with prescribed values at 0, 1;
* `fullPXq_indep2`: two distinct nonzero vectors over `𝔽₂` are independent;
* `fullPXq_zli`: a vector with a nonzero coordinate off `span (v 2, v 3)` completes `v 2, v 3`;
* `fullPXq_inv`: the frame `N` and the negation of (branch A) are kept by a permutation of slots
  0, 1 in rows 0-2 and of slots 0, 1, 4 in row 3;
* `fullPXq_leaf`: the form (B) (`fullPXq_formB`, `fullPXq_ycol3`) with row 3 read through a
  permutation fixing 2, 3;
* **`fullPXq_chA`**: branch A gives a good placement (`fullPXq_formA` after
  `fullPXq_reindex`).

## decide sites

Only inequalities of numerals of `Fin 4` and `Fin 5` (constant size). `fin_cases` on one
element of `ZMod 2`, `Fin 3`, `Fin 4` or `Fin 5`.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- The two values of `𝔽₂`. -/
theorem fullPXq_z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  exacts [Or.inl rfl, Or.inr rfl]

section Char2

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- Over `𝔽₂`, `x + y = 0` gives `x = y`. -/
theorem fullPXq_eq_of_add {x y : W} (h : x + y = 0) : x = y := by
  rw [← sub_eq_zero, sub_eq_add_neg, ZModModule.neg_eq_self]
  exact h

/-- Over `𝔽₂`, `x + y = w` gives `y = x + w`. -/
theorem fullPXq_solve {x y w : W} (h : x + y = w) : y = x + w := by
  rw [← h, ← add_assoc, ZModModule.add_self, zero_add]

/-- Two distinct nonzero vectors over `𝔽₂` are independent. -/
theorem fullPXq_indep2 {c d : W} (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ≠ d) {a b : ZMod 2}
    (h : a • c + b • d = 0) : a = 0 ∧ b = 0 := by
  rcases fullPXq_z2 a with rfl | rfl <;> rcases fullPXq_z2 b with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · rw [zero_smul, one_smul, zero_add] at h
    exact absurd h hd
  · rw [zero_smul, one_smul, add_zero] at h
    exact absurd h hc
  · rw [one_smul, one_smul] at h
    exact absurd (fullPXq_eq_of_add h) hcd

end Char2

/-- (U) Over `𝔽₂`, when the basis `v` with `v k` replaced by `v k + x` is not a basis,
`v k + x` is a combination of `v` with coefficient zero at `k`. -/
theorem fullPXq_upd {v : Fin 5 → Fin 5 → ZMod 2} (hv : LinearIndependent (ZMod 2) v) (k : Fin 5)
    (x : Fin 5 → ZMod 2) (h : ¬ LinearIndependent (ZMod 2) (Function.update v k (v k + x))) :
    ∃ g : Fin 5 → ZMod 2, g k = 0 ∧ v k + x = ∑ j, g j • v j := by
  have htop : span (ZMod 2) (Set.range v) = ⊤ := hv.span_eq_top_of_card_eq_finrank' (by simp)
  have hx : x ∈ span (ZMod 2) (Set.range v) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hx
  have hupd : ∀ j, Function.update v k (v k + x) j = v j + if j = k then x else 0 := by
    intro j
    by_cases hj : j = k
    · subst hj
      simp
    · rw [Function.update_of_ne hj, if_neg hj, add_zero]
  rcases fullPXq_z2 (μ k) with hk | hk
  · exfalso
    apply h
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h2 : ∑ j, g j • (if j = k then x else (0 : Fin 5 → ZMod 2)) = g k • x := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    have hsum : ∑ j, g j • Function.update v k (v k + x) j = ∑ j, (g j + g k * μ j) • v j := by
      simp_rw [hupd, smul_add]
      rw [Finset.sum_add_distrib, h2, ← hμ, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, add_smul]
    rw [hsum] at hg
    have hc := Fintype.linearIndependent_iff.1 hv _ hg
    have hgk : g k = 0 := by
      have := hc k
      rwa [hk, mul_zero, add_zero] at this
    intro i
    have := hc i
    rwa [hgk, zero_mul, add_zero] at this
  · refine ⟨Function.update μ k 0, by simp, ?_⟩
    have hs1 : ∑ j, μ j • v j = μ k • v k + ∑ j ∈ Finset.univ.erase k, μ j • v j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    have hs2 : ∑ j, Function.update μ k 0 j • v j = ∑ j ∈ Finset.univ.erase k, μ j • v j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self, zero_smul,
        zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hs2, ← hμ, hs1, hk, one_smul, ← add_assoc, ZModModule.add_self, zero_add]

/-- A permutation of `Fin 5` fixing 2, 3 with `ρ 0 = a`, `ρ 1 = b` (the transpositions
`swap 1 (swap 0 a b)` then `swap 0 a`). -/
theorem fullPXq_perm (a b : Fin 5) (hab : a ≠ b) (ha2 : a ≠ 2) (ha3 : a ≠ 3) (hb2 : b ≠ 2)
    (hb3 : b ≠ 3) : ∃ ρ : Equiv.Perm (Fin 5), ρ 0 = a ∧ ρ 1 = b ∧ ρ 2 = 2 ∧ ρ 3 = 3 := by
  have ht0 : Equiv.swap 0 a b ≠ 0 := by
    rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    exact hab.symm
  have ht2 : Equiv.swap 0 a b ≠ 2 := by
    rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm ha2)]
    exact hb2
  have ht3 : Equiv.swap 0 a b ≠ 3 := by
    rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm ha3)]
    exact hb3
  refine ⟨(Equiv.swap 1 (Equiv.swap 0 a b)).trans (Equiv.swap 0 a), ?_, ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm ht0),
      Equiv.swap_apply_left]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm ht2),
      Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm ha2)]
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm ht3),
      Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm ha3)]

/-- (Z-LI) A vector `z` with a nonzero coordinate at 0, 1 or 4 in the basis `v` completes
`v 2, v 3` to an independent triple. -/
theorem fullPXq_zli {v : Fin 5 → Fin 5 → ZMod 2} (hv : LinearIndependent (ZMod 2) v)
    {z : Fin 5 → ZMod 2} {γ0 γ1 γ4 α β : ZMod 2}
    (hz : z = γ0 • v 0 + γ1 • v 1 + γ4 • v 4 + α • v 2 + β • v 3)
    (hγ : γ0 ≠ 0 ∨ γ1 ≠ 0 ∨ γ4 ≠ 0) : LinearIndependent (ZMod 2) ![v 2, v 3, z] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg' : g 0 • v 2 + g 1 • v 3 + g 2 • z = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have key : (g 2 * γ0) • v 0 + (g 2 * γ1) • v 1 + (g 0 + g 2 * α) • v 2 +
      (g 1 + g 2 * β) • v 3 + (g 2 * γ4) • v 4 = 0 := by
    rw [← hg', hz]
    module
  have h := Fintype.linearIndependent_iff.1 hv
    ![g 2 * γ0, g 2 * γ1, g 0 + g 2 * α, g 1 + g 2 * β, g 2 * γ4]
    (by simpa [Fin.sum_univ_five] using key)
  have e0 : g 2 * γ0 = 0 := h 0
  have e1 : g 2 * γ1 = 0 := h 1
  have e2 : g 0 + g 2 * α = 0 := h 2
  have e3 : g 1 + g 2 * β = 0 := h 3
  have e4 : g 2 * γ4 = 0 := h 4
  have hg2 : g 2 = 0 := by
    rcases hγ with hγ | hγ | hγ
    · exact (mul_eq_zero.1 e0).resolve_right hγ
    · exact (mul_eq_zero.1 e1).resolve_right hγ
    · exact (mul_eq_zero.1 e4).resolve_right hγ
  rw [hg2, zero_mul, add_zero] at e2 e3
  fin_cases i
  exacts [e2, e3, hg2]

/-- The normalized frame `N` of the choice law. -/
def fullPXq_NormN (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) : Prop :=
  (∀ i, LinearIndependent (ZMod 2) (A i)) ∧ finrank (ZMod 2) P = 3 ∧
    (∀ (i : Fin 3) (k : Fin 3), A i.castSucc (Fin.natAdd 2 k) ∈ P) ∧
    A 3 2 ∈ P ∧ A 3 3 ∈ P ∧ A 3 0 ∉ P ∧ A 3 1 ∉ P ∧ A 3 4 ∉ P

/-- The first disjunct of the choice law (the law (branch A)). -/
def fullPXq_CHA (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) : Prop :=
  ∃ (i : Fin 3) (m : Fin 2) (k : Fin 5), (k = 0 ∨ k = 1 ∨ k = 4) ∧
    A 3 k + A i.castSucc (Fin.castAdd 3 m) ∈ P ∧
    LinearIndependent (ZMod 2)
      (Function.update (A 3) k (A 3 k + A i.castSucc (Fin.castAdd 3 m)))

/-- The negation of (branch A), read through (U). -/
theorem fullPXq_hN {A : Fin 4 → Fin 5 → Fin 5 → ZMod 2}
    {P : Submodule (ZMod 2) (Fin 5 → ZMod 2)} (hv : LinearIndependent (ZMod 2) (A 3))
    (hC : ¬ fullPXq_CHA A P) (i : Fin 3) (m : Fin 2) {k : Fin 5} (hk : k = 0 ∨ k = 1 ∨ k = 4)
    (hin : A 3 k + A i.castSucc (Fin.castAdd 3 m) ∈ P) :
    ∃ g : Fin 5 → ZMod 2, g k = 0 ∧ A 3 k + A i.castSucc (Fin.castAdd 3 m) = ∑ j, g j • A 3 j :=
  fullPXq_upd hv k _ fun hli => hC ⟨i, m, k, hk, hin, hli⟩

/-- A slot of `Fin 5` other than 2, 3 is 0, 1 or 4. -/
theorem fullPXq_off5 (s : Fin 5) (h2 : s ≠ 2) (h3 : s ≠ 3) : s = 0 ∨ s = 1 ∨ s = 4 := by
  fin_cases s <;> simp_all

/-- A permutation fixing the slots 2, 3, 4 sends the slots 0, 1 to the slots 0, 1. -/
theorem fullPXq_castAdd (τ : Equiv.Perm (Fin 5))
    (hτ : ∀ k : Fin 3, τ (Fin.natAdd 2 k) = Fin.natAdd 2 k)
    (m : Fin 2) : ∃ m' : Fin 2, τ (Fin.castAdd 3 m) = Fin.castAdd 3 m' := by
  have hne : ∀ k : Fin 3, τ (Fin.castAdd 3 m) ≠ Fin.natAdd 2 k := by
    intro k h
    rw [← hτ k] at h
    have := τ.injective h
    fin_cases m <;> fin_cases k <;> exact absurd this (by decide)
  obtain ⟨s, hs⟩ : ∃ s, τ (Fin.castAdd 3 m) = s := ⟨_, rfl⟩
  rw [hs] at hne ⊢
  fin_cases s
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact (hne 0 rfl).elim
  · exact (hne 1 rfl).elim
  · exact (hne 2 rfl).elim

/-- (INV) The frame `N` and the negation of (branch A) are kept by permutations of the slots that
fix the slots 2, 3, 4 of rows 0-2 and the slots 2, 3 of row 3. -/
theorem fullPXq_inv (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (π : Fin 4 → Equiv.Perm (Fin 5))
    (hπ : ∀ (i : Fin 3) (k : Fin 3), π i.castSucc (Fin.natAdd 2 k) = Fin.natAdd 2 k)
    (hπ2 : π 3 2 = 2) (hπ3 : π 3 3 = 3) (hN : fullPXq_NormN A P) (hC : ¬ fullPXq_CHA A P) :
    fullPXq_NormN (fun i k => A i (π i k)) P ∧ ¬ fullPXq_CHA (fun i k => A i (π i k)) P := by
  obtain ⟨hA, hdim, hP, h32, h33, h30, h31, h34⟩ := hN
  have hoff : ∀ k : Fin 5, (k = 0 ∨ k = 1 ∨ k = 4) → (π 3 k = 0 ∨ π 3 k = 1 ∨ π 3 k = 4) := by
    intro k hk
    refine fullPXq_off5 _ (fun h => ?_) (fun h => ?_)
    · rw [← hπ2] at h
      have := (π 3).injective h
      rcases hk with rfl | rfl | rfl <;> exact absurd this (by decide)
    · rw [← hπ3] at h
      have := (π 3).injective h
      rcases hk with rfl | rfl | rfl <;> exact absurd this (by decide)
  have hnot : ∀ k : Fin 5, (k = 0 ∨ k = 1 ∨ k = 4) → A 3 k ∉ P := by
    intro k hk
    rcases hk with rfl | rfl | rfl
    exacts [h30, h31, h34]
  refine ⟨⟨fun i => (hA i).comp _ (π i).injective, hdim, fun i k => ?_, ?_, ?_,
    hnot _ (hoff 0 (Or.inl rfl)), hnot _ (hoff 1 (Or.inr (Or.inl rfl))),
    hnot _ (hoff 4 (Or.inr (Or.inr rfl)))⟩, ?_⟩
  · change A i.castSucc (π i.castSucc (Fin.natAdd 2 k)) ∈ P
    rw [hπ i k]
    exact hP i k
  · change A 3 (π 3 2) ∈ P
    rw [hπ2]
    exact h32
  · change A 3 (π 3 3) ∈ P
    rw [hπ3]
    exact h33
  · rintro ⟨i, m, k, hk, hin, hli⟩
    obtain ⟨m', hm'⟩ := fullPXq_castAdd (π i.castSucc) (hπ i) m
    apply hC
    refine ⟨i, m', π 3 k, hoff k hk, ?_, ?_⟩
    · have : A 3 (π 3 k) + A i.castSucc (π i.castSucc (Fin.castAdd 3 m)) ∈ P := hin
      rwa [hm'] at this
    · have hli' : LinearIndependent (ZMod 2) (Function.update (fun k' => A 3 (π 3 k')) k
          (A 3 (π 3 k) + A i.castSucc (Fin.castAdd 3 m'))) := by
        have := hli
        simp only [hm'] at this
        exact this
      rw [show (fun k' => A 3 (π 3 k')) = A 3 ∘ (π 3) from rfl,
        ← Function.update_comp_eq_of_injective (A 3) (π 3).injective] at hli'
      exact (linearIndependent_equiv (π 3)).1 hli'

/-- The quotient by a flat of dimension three in `𝔽₂⁵` is a plane. -/
theorem fullPXq_finrankQ {P : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hdim : finrank (ZMod 2) P = 3) : finrank (ZMod 2) ((Fin 5 → ZMod 2) ⧸ P) = 2 := by
  have h := P.finrank_quotient_add_finrank
  rw [hdim, Module.finrank_fin_fun] at h
  omega

/-- (LEAF) The form (B) with row 3 read through a permutation `ρ` fixing 2, 3: the hypotheses
of `fullPXq_formB`, with `hC2` from `fullPXq_ycol3`, for the frame with row 3 replaced by
`A 3 ∘ ρ`. -/
theorem fullPXq_leaf (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hdim : finrank (ZMod 2) P = 3)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i))
    (hP : ∀ (i : Fin 3) (k : Fin 3), A i.castSucc (Fin.natAdd 2 k) ∈ P)
    (ρ : Equiv.Perm (Fin 5)) (hρ2 : ρ 2 = 2) (hρ3 : ρ 3 = 3) (h32 : A 3 2 ∈ P)
    (h33 : A 3 3 ∈ P) (h30 : A 3 (ρ 0) ∉ P) (h31 : A 3 (ρ 1) ∉ P)
    (z : Fin 5 → ZMod 2) (hz : z ∈ P) (hzL : LinearIndependent (ZMod 2) ![A 3 2, A 3 3, z])
    (a b : ZMod 2) (hrel : A 3 (ρ 4) = z + a • A 1 0 + b • A 2 0) (hy : A 1 0 ∉ P)
    (hy' : A 2 0 ∉ P) (hyy : A 1 0 + A 2 0 ∉ P) (hc3 : A 2 1 + A 3 (ρ 0) ∉ P)
    (hc4 : A 1 1 + A 3 (ρ 1) ∉ P) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  let π : Fin 4 → Equiv.Perm (Fin 5) := fun i => if i = 3 then ρ else 1
  have hπ3 : π 3 = ρ := if_pos rfl
  have hπ : ∀ i : Fin 3, π i.castSucc = 1 := fun i => if_neg (Fin.castSucc_lt_last i).ne
  have hπ1 : π 1 = 1 := if_neg (by decide)
  have hπ2 : π 2 = 1 := if_neg (by decide)
  apply fullPXq_reindex A (Equiv.refl _) π
  refine fullPXq_formB _ P hdim (fun i => (hA _).comp _ (π i).injective) (fun i k => ?_)
    ?_ ?_ ?_ ?_ z hz ?_ ?_ ?_ ?_
  · simpa [hπ i] using hP i k
  · simpa [hπ3, hρ2] using h32
  · simpa [hπ3, hρ3] using h33
  · simpa [hπ3] using h30
  · simpa [hπ3] using h31
  · simpa [hπ3, hρ2, hρ3] using hzL
  · intro e he hez
    simpa [hπ1, hπ2, hπ3] using fullPXq_ycol3 he hz hez hy hy' hyy hrel
  · simpa [hπ2, hπ3] using hc3
  · simpa [hπ1, hπ3] using hc4

/-- (Branch A) **The first branch of the choice law.** On the frame `N`, the law (branch A) gives a
good placement: rows 0 and `i` swapped, slots 0 and `m` swapped in that row, slots 4 and `k` swapped
in row 3, then `fullPXq_formA` and `fullPXq_reindex`. -/
theorem fullPXq_chA (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hN : fullPXq_NormN A P)
    (h : fullPXq_CHA A P) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨hA, hdim, hP, h32, h33, -, -, -⟩ := hN
  obtain ⟨i, m, k, hk, hin, hli⟩ := h
  have hk2 : k ≠ 2 := by rcases hk with rfl | rfl | rfl <;> decide
  have hk3 : k ≠ 3 := by rcases hk with rfl | rfl | rfl <;> decide
  have hi3 : i.castSucc ≠ 3 := (Fin.castSucc_lt_last i).ne
  let e : Equiv.Perm (Fin 4) := Equiv.swap 0 i.castSucc
  let π : Fin 4 → Equiv.Perm (Fin 5) := fun r =>
    if r = 0 then Equiv.swap 0 (Fin.castAdd 3 m) else if r = 3 then Equiv.swap 4 k else 1
  have hπ0 : π 0 = Equiv.swap 0 (Fin.castAdd 3 m) := if_pos rfl
  have hπ3 : π 3 = Equiv.swap 4 k := by
    change (if (3 : Fin 4) = 0 then _ else if (3 : Fin 4) = 3 then _ else _) = _
    rw [if_neg (by decide), if_pos rfl]
  have he3 : e 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) hi3.symm
  have he0 : e 0 = i.castSucc := Equiv.swap_apply_left _ _
  have hfix : ∀ (r : Fin 4) (kk : Fin 3), r ≠ 3 → π r (Fin.natAdd 2 kk) = Fin.natAdd 2 kk := by
    intro r kk hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [hπ0]
      refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (fun h => ?_)
      · have := congrArg Fin.val h
        simp at this
      · have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    · have h1 : π r = 1 := by
        simp only [π, if_neg hr0, if_neg hr]
      rw [h1]
      rfl
  have hP4 : ∀ (r : Fin 4) (kk : Fin 3), r ≠ 3 → A r (Fin.natAdd 2 kk) ∈ P := by
    intro r kk hr
    fin_cases r
    · exact hP 0 kk
    · exact hP 1 kk
    · exact hP 2 kk
    · exact absurd rfl hr
  apply fullPXq_reindex A e π
  have hs4 : Equiv.swap (4 : Fin 5) k 4 = k := Equiv.swap_apply_left _ _
  refine fullPXq_formA _ (fun r => (hA (e r)).comp _ (π r).injective) P hdim (fun r kk => ?_)
    ?_ ?_ ?_ ?_
  · have hr : e r.castSucc ≠ 3 := by
      rw [← he3]
      exact fun h => (Fin.castSucc_lt_last r).ne (e.injective h)
    change A (e r.castSucc) (π r.castSucc (Fin.natAdd 2 kk)) ∈ P
    rw [hfix _ kk (Fin.castSucc_lt_last r).ne]
    exact hP4 _ kk hr
  · change A (e 3) (π 3 2) ∈ P
    rw [he3, hπ3, Equiv.swap_apply_of_ne_of_ne (by decide) hk2.symm]
    exact h32
  · change A (e 3) (π 3 3) ∈ P
    rw [he3, hπ3, Equiv.swap_apply_of_ne_of_ne (by decide) hk3.symm]
    exact h33
  · change A (e 3) (π 3 4) + A (e 0) (π 0 0) ∈ P
    rw [he3, hπ3, hs4, he0, hπ0, Equiv.swap_apply_left]
    exact hin
  · have hfun : (fun k' : Fin 5 => if k' = 4 then A (e 3) (π 3 4) + A (e 0) (π 0 0)
        else A (e 3) (π 3 k')) =
          Function.update (A 3) k (A 3 k + A i.castSucc (Fin.castAdd 3 m)) ∘
            Equiv.swap 4 k := by
      funext k'
      rw [he3, hπ3, hs4, he0, hπ0, Equiv.swap_apply_left, Function.comp_apply]
      by_cases hk' : k' = 4
      · subst hk'
        rw [if_pos rfl, hs4, Function.update_self]
      · rw [if_neg hk', Function.update_of_ne]
        rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
        exact hk'
    change LinearIndependent (ZMod 2) fun k' : Fin 5 => if k' = 4 then
      A (e 3) (π 3 4) + A (e 0) (π 0 0) else A (e 3) (π 3 k')
    rw [hfun]
    exact hli.comp _ (Equiv.swap 4 k).injective

end RotaBinary
