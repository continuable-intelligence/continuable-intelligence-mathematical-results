import RotaBinary.FullPXQCoreB

/-!
# The full-flat law with a short row, the form (B) on a frame with its flat in place

Rows 0, 1, 2 full (vectors `2, 3, 4` in `P`), the short row 3 with `p = A 3 2`, `p' = A 3 3` in
`P`. Given `z ∈ P` with `p, p', z` a basis of `P` and a column-2 law for every `e` (the
Y-column `(e, A 1 0, A 2 0, A 3 4)` is independent with trace in `span {e, z}` as soon as `e, z`
are independent; `fullPXq_ycol3`), and distinct classes in the pairs `(A 2 1, A 3 0)`,
`(A 1 1, A 3 1)`:

* `fullPXq_formB`: the frame has a placement with independent column normals. The Rota grid
  of `(F_1, F_2, (p, p', z))` (`fullP_rota_three`, columns relabelled so that the short row's
  grid entries stay `p, p', z` in the columns 0, 1, 2) gives the X-parts and the third column
  `(t_1, t_2, z)`; `fullP_r2_two` on `(F_0, (z, t_1, t_2))` matches the vectors of row 0 in
  `P` with the three Y-columns; `fullPXq_coreB` concludes.

## decide sites

None. `fin_cases` only on one index of `Fin 4`, `Fin 3` or `Fin 2` (a family of constant
size).
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- (FB) **Form (B).** -/
theorem fullPXq_formB (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hdim : finrank (ZMod 2) P = 3)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i))
    (hP : ∀ (i : Fin 3) (k : Fin 3), A i.castSucc (Fin.natAdd 2 k) ∈ P)
    (h32 : A 3 2 ∈ P) (h33 : A 3 3 ∈ P) (h30 : A 3 0 ∉ P) (h31 : A 3 1 ∉ P)
    (z : Fin 5 → ZMod 2) (hz : z ∈ P) (hzL : LinearIndependent (ZMod 2) ![A 3 2, A 3 3, z])
    (hC2 : ∀ e ∈ P, LinearIndependent (ZMod 2) ![e, z] →
      LinearIndependent (ZMod 2) ![e, A 1 0, A 2 0, A 3 4] ∧
        ∀ w ∈ span (ZMod 2) (Set.range ![e, A 1 0, A 2 0, A 3 4]), w ∈ P →
          w ∈ span (ZMod 2) {e, z})
    (hc3 : A 2 1 + A 3 0 ∉ P) (hc4 : A 1 1 + A 3 1 ∉ P) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hnat : Function.Injective (Fin.natAdd 2 : Fin 3 → Fin 5) := fun a b h => Fin.ext (by
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd] at h'
    omega)
  -- the Rota grid of (F_1, F_2, (p, p', z))
  set B : Fin 3 → Fin 3 → Fin 5 → ZMod 2 :=
    ![fun k => A 1 (Fin.natAdd 2 k), fun k => A 2 (Fin.natAdd 2 k), ![A 3 2, A 3 3, z]] with hBdef
  have hB : ∀ i k, B i k ∈ P := by
    intro i k
    fin_cases i
    · exact hP 1 k
    · exact hP 2 k
    · fin_cases k
      exacts [h32, h33, hz]
  have hBli : ∀ i, LinearIndependent (ZMod 2) (B i) := by
    intro i
    fin_cases i
    · exact (hA 1).comp _ hnat
    · exact (hA 2).comp _ hnat
    · exact hzL
  obtain ⟨τ₀, hτ₀⟩ := fullP_rota_three P hdim B hB hBli
  set τ : Fin 3 → Equiv.Perm (Fin 3) := fun i => (τ₀ 2).symm.trans (τ₀ i) with hτdef
  have hτ : ∀ j, LinearIndependent (ZMod 2) fun i => B i (τ i j) :=
    fun j => hτ₀ ((τ₀ 2).symm j)
  have hτ2 : ∀ j, τ 2 j = j := fun j => Equiv.apply_symm_apply (τ₀ 2) j
  have hcolj : ∀ j, (fun i => B i (τ i j)) = ![A 1 (Fin.natAdd 2 (τ 0 j)),
      A 2 (Fin.natAdd 2 (τ 1 j)), ![A 3 2, A 3 3, z] j] := by
    intro j
    funext i
    fin_cases i
    · rfl
    · rfl
    · change ![A 3 2, A 3 3, z] (τ 2 j) = _
      rw [hτ2]
      rfl
  -- the matching of row 0 with (z, t_1, t_2)
  set t1 := A 1 (Fin.natAdd 2 (τ 0 2)) with ht1
  set t2 := A 2 (Fin.natAdd 2 (τ 1 2)) with ht2
  have hli3 : LinearIndependent (ZMod 2) ![t1, t2, z] := by
    have h := hτ 2
    rw [hcolj] at h
    exact h
  have hrot : LinearIndependent (ZMod 2) ![z, t1, t2] := by
    have h := hli3.comp _ (fullP_perm ![2, 0, 1] ![1, 2, 0] (fun k => by fin_cases k <;> rfl)
      (fun k => by fin_cases k <;> rfl)).injective
    have e : (![t1, t2, z] ∘ fullP_perm ![2, 0, 1] ![1, 2, 0] (fun k => by fin_cases k <;> rfl)
        (fun k => by fin_cases k <;> rfl)) = ![z, t1, t2] := by
      funext k
      fin_cases k <;> rfl
    rwa [e] at h
  obtain ⟨ρ, hρli, hρmeet⟩ := fullP_r2_two P hdim ![fun k => A 0 (Fin.natAdd 2 k), ![z, t1, t2]]
    (fun i k => by
      fin_cases i
      · exact hP 0 k
      · fin_cases k
        exacts [hz, hP 1 _, hP 2 _])
    (fun i => by
      fin_cases i
      · exact (hA 0).comp _ hnat
      · exact hrot)
  set δ : Equiv.Perm (Fin 3) := (ρ 1).symm.trans (ρ 0) with hδ
  have hpair : ∀ j, LinearIndependent (ZMod 2) ![A 0 (Fin.natAdd 2 (δ j)), ![z, t1, t2] j] := by
    intro j
    have h := hρli ((ρ 1).symm j)
    have e : (fun i => ![fun k => A 0 (Fin.natAdd 2 k), ![z, t1, t2]] i (ρ i ((ρ 1).symm j))) =
        ![A 0 (Fin.natAdd 2 (δ j)), ![z, t1, t2] j] := by
      funext i
      fin_cases i
      · rfl
      · change ![z, t1, t2] (ρ 1 ((ρ 1).symm j)) = ![z, t1, t2] j
        rw [Equiv.apply_symm_apply]
    rwa [e] at h
  have hmeet : ∀ w, (∀ j, w ∈ span (ZMod 2) {A 0 (Fin.natAdd 2 (δ j)), ![z, t1, t2] j}) →
      w = 0 := by
    intro w hw
    apply hρmeet w
    intro c
    have h := hw (ρ 1 c)
    have e : (fun i => ![fun k => A 0 (Fin.natAdd 2 k), ![z, t1, t2]] i (ρ i c)) =
        ![A 0 (Fin.natAdd 2 (δ (ρ 1 c))), ![z, t1, t2] (ρ 1 c)] := by
      funext i
      fin_cases i
      · change A 0 (Fin.natAdd 2 (ρ 0 c)) = A 0 (Fin.natAdd 2 (δ (ρ 1 c)))
        rw [hδ, Equiv.trans_apply, Equiv.symm_apply_apply]
      · rfl
    rw [e, Matrix.range_cons_cons_empty]
    exact h
  -- the normalized frame
  let π' : Fin 4 → Equiv.Perm (Fin 5) :=
    ![fullP_lift 1 δ, fullP_lift 1 (τ 0), fullP_lift 1 (τ 1), 1]
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : Fin 4 → Fin 5 → Fin 5 → ZMod 2, A₂ = fun i k => A i (π' i k) :=
    ⟨_, rfl⟩
  have eN0 : ∀ k : Fin 3, A₂ 0 (Fin.natAdd 2 k) = A 0 (Fin.natAdd 2 (δ k)) := fun k => by
    rw [hA₂]
    exact congrArg (A 0) (fullP_lift_natAdd 1 δ k)
  have eN1 : ∀ k : Fin 3, A₂ 1 (Fin.natAdd 2 k) = A 1 (Fin.natAdd 2 (τ 0 k)) := fun k => by
    rw [hA₂]
    exact congrArg (A 1) (fullP_lift_natAdd 1 (τ 0) k)
  have eN2 : ∀ k : Fin 3, A₂ 2 (Fin.natAdd 2 k) = A 2 (Fin.natAdd 2 (τ 1 k)) := fun k => by
    rw [hA₂]
    exact congrArg (A 2) (fullP_lift_natAdd 1 (τ 1) k)
  have eC : ∀ (i : Fin 3) (k : Fin 2), A₂ i.castSucc (Fin.castAdd 3 k) =
      A i.castSucc (Fin.castAdd 3 k) := by
    intro i k
    rw [hA₂]
    fin_cases i
    · exact congrArg (A 0) (fullP_lift_castAdd 1 δ k)
    · exact congrArg (A 1) (fullP_lift_castAdd 1 (τ 0) k)
    · exact congrArg (A 2) (fullP_lift_castAdd 1 (τ 1) k)
  have e3 : ∀ k, A₂ 3 k = A 3 k := fun k => by rw [hA₂]; rfl
  have hli₂ : ∀ i, LinearIndependent (ZMod 2) (A₂ i) := fun i => by
    rw [hA₂]
    exact (hA i).comp _ (π' i).injective
  have hP₂ : ∀ (i : Fin 3) (k : Fin 3), A₂ i.castSucc (Fin.natAdd 2 k) ∈ P := by
    intro i k
    fin_cases i
    · change A₂ 0 (Fin.natAdd 2 k) ∈ P
      rw [eN0]
      exact hP 0 _
    · change A₂ 1 (Fin.natAdd 2 k) ∈ P
      rw [eN1]
      exact hP 1 _
    · change A₂ 2 (Fin.natAdd 2 k) ∈ P
      rw [eN2]
      exact hP 2 _
  have e02 : A₂ 0 2 = A 0 (Fin.natAdd 2 (δ 0)) := eN0 0
  have e03 : A₂ 0 3 = A 0 (Fin.natAdd 2 (δ 1)) := eN0 1
  have e04 : A₂ 0 4 = A 0 (Fin.natAdd 2 (δ 2)) := eN0 2
  have e10 : A₂ 1 0 = A 1 0 := eC 1 0
  have e11 : A₂ 1 1 = A 1 1 := eC 1 1
  have e20 : A₂ 2 0 = A 2 0 := eC 2 0
  have e21 : A₂ 2 1 = A 2 1 := eC 2 1
  have e14 : A₂ 1 4 = t1 := eN1 2
  have e24 : A₂ 2 4 = t2 := eN2 2
  have hx : LinearIndependent (ZMod 2) ![A₂ 1 2, A₂ 2 2, A₂ 3 2] := by
    have h := hτ 0
    rw [hcolj] at h
    rw [show A₂ 1 2 = A 1 (Fin.natAdd 2 (τ 0 0)) from eN1 0,
      show A₂ 2 2 = A 2 (Fin.natAdd 2 (τ 1 0)) from eN2 0, e3]
    exact h
  have hw : LinearIndependent (ZMod 2) ![A₂ 1 3, A₂ 2 3, A₂ 3 3] := by
    have h := hτ 1
    rw [hcolj] at h
    rw [show A₂ 1 3 = A 1 (Fin.natAdd 2 (τ 0 1)) from eN1 1,
      show A₂ 2 3 = A 2 (Fin.natAdd 2 (τ 1 1)) from eN2 1, e3]
    exact h
  have he0 : A₂ 0 2 ∈ P := hP₂ 0 0
  have hp0 : LinearIndependent (ZMod 2) ![A₂ 0 2, z] := by
    rw [e02]
    exact hpair 0
  obtain ⟨h2li, h2tr⟩ := hC2 (A₂ 0 2) he0 hp0
  have hgood := fullPXq_coreB A₂ P hdim hli₂ hP₂ (by rw [e3]; exact h32) (by rw [e3]; exact h33)
    (by rw [e3]; exact h30) (by rw [e3]; exact h31) hx hw z
    (by rw [e10, e20, e3]; exact h2li)
    (by rw [e10, e20, e3]; exact h2tr)
    (by rw [e03, e14]; exact hpair 1) (by rw [e04, e24]; exact hpair 2)
    (fun w h2 h3 h4 => by
      rw [e02] at h2
      rw [e03, e14] at h3
      rw [e04, e24] at h4
      refine hmeet w fun j => ?_
      fin_cases j
      exacts [h2, h3, h4])
    (by rw [e21, e3]; exact hc3) (by rw [e11, e3]; exact hc4)
  refine ⟨fun i => π' i * fullPXq_sigmaB i, ?_⟩
  subst hA₂
  exact hgood

end RotaBinary
