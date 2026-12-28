import DepolarizingThreshold.SecondLevelLaw
import Mathlib.Data.Fin.Tuple.Sort

/-! The Reynolds law of the second level, for every number of uses `m`.

A Gram family `(ω, v)` of weights on the label strings has a Reynolds family over
`K × Equiv.Perm (Fin m)`: the weight of `(k, π)` is `ω k` and its vector is `ρ ↦ v k (ρ ∘ π)`.
Its weights are the sums over the permutations of the weights of the family
(`gramWeight_reynolds`), so they are invariant under the permutations of the sites
(`gramWeight_reynolds_comp`). The site weights `frameWeight`, the two parities and the transfer
`Σ_g Q g ∏_i gammaB (f i) (g i)` of an invariant `Q` are invariant as well. Since every string is a
monotone string precomposed with a permutation (`Tuple.sort`), the identity of the second-level law
is needed only on the monotone even-even strings (`schwarzTest_of_monotone`). A Gram family given by
columns `u_c` and a factor `K = M D Mᵀ` has the weights `Σ_(c, c') K c c' u_c(row f) u_c'(col f)`
(`gramWeight_factor`).
-/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

section Reynolds

variable {m : ℕ} {K : Type*} [Fintype K]

/-- The weights of the Reynolds family of a Gram family. -/
def reynoldsWeight (ω : K → ℝ) : K × Equiv.Perm (Fin m) → ℝ := fun p => ω p.1

/-- The vectors of the Reynolds family of a Gram family: each vector precomposed with each
permutation of the sites. -/
def reynoldsVec (v : K → (Fin m → Fin 6) → ℝ) :
    K × Equiv.Perm (Fin m) → (Fin m → Fin 6) → ℝ :=
  fun p ρ => v p.1 fun i => ρ (p.2 i)

omit [Fintype K] in
theorem reynoldsWeight_nonneg (ω : K → ℝ) (hω : ∀ k, 0 ≤ ω k) (p : K × Equiv.Perm (Fin m)) :
    0 ≤ reynoldsWeight ω p :=
  hω p.1

/-- The weights of the Reynolds family are the sums over the permutations of the sites. -/
theorem gramWeight_reynolds (ω : K → ℝ) (v : K → (Fin m → Fin 6) → ℝ) (f : Fin m → Fin 14) :
    gramWeight (reynoldsWeight ω) (reynoldsVec v) f =
      ∑ π : Equiv.Perm (Fin m), gramWeight ω v fun i => f (π i) := by
  simp only [gramWeight, reynoldsWeight, reynoldsVec]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- The weights of the Reynolds family are invariant under the permutations of the sites. -/
theorem gramWeight_reynolds_comp (ω : K → ℝ) (v : K → (Fin m → Fin 6) → ℝ) (f : Fin m → Fin 14)
    (σ : Equiv.Perm (Fin m)) :
    gramWeight (reynoldsWeight ω) (reynoldsVec v) (fun i => f (σ i)) =
      gramWeight (reynoldsWeight ω) (reynoldsVec v) f := by
  rw [gramWeight_reynolds, gramWeight_reynolds]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => rfl

end Reynolds

section Invariance

variable {m : ℕ}

/-- The site weights are invariant under the permutations of the sites. -/
theorem frameWeight_comp (f : Fin m → Fin 14) (σ : Equiv.Perm (Fin m)) :
    frameWeight (fun i => f (σ i)) = frameWeight f := by
  simp only [frameWeight]
  rw [Equiv.prod_comp σ (fun i => wOneP (f i)), Equiv.prod_comp σ (fun i => wTwoP (f i)),
    Equiv.prod_comp σ (fun i => wThreeP (f i))]

/-- A product over the sites is invariant under the permutations of the sites. -/
theorem prod_parity_comp (p : Fin 14 → ℤ) (f : Fin m → Fin 14) (σ : Equiv.Perm (Fin m)) :
    ∏ i, p (f (σ i)) = ∏ i, p (f i) :=
  Equiv.prod_comp σ fun i => p (f i)

/-- The transfer `Σ_g Q g ∏_i gammaB (f i) (g i)` of an invariant `Q` is invariant. -/
theorem gammaSum_comp (Q : (Fin m → Fin 14) → ℝ)
    (hQ : ∀ (σ : Equiv.Perm (Fin m)) (g : Fin m → Fin 14), Q (fun i => g (σ i)) = Q g)
    (f : Fin m → Fin 14) (σ : Equiv.Perm (Fin m)) :
    ∑ g : Fin m → Fin 14, Q g * ∏ i, (gammaB (f (σ i)) (g i) : ℝ) =
      ∑ g : Fin m → Fin 14, Q g * ∏ i, (gammaB (f i) (g i) : ℝ) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin 14))) _ _ fun g => ?_
  have hg : (Equiv.arrowCongr σ (Equiv.refl (Fin 14))) g = fun j => g (σ.symm j) := rfl
  rw [hg, hQ σ.symm g]
  congr 1
  rw [← Equiv.prod_comp σ (fun j => (gammaB (f j) (g (σ.symm j)) : ℝ))]
  simp only [Equiv.symm_apply_apply]

/-- The second-level law with the identity on the monotone strings only: Gram families `(ω₁, v₁)`
of frame P and `(ω₂, v₂)` of frame B with nonnegative weights, whose Reynolds families satisfy the
identity of `schwarzTest_of_secondLevel` at every monotone even-even string, give the Schwarz test
of `m` uses of `D_{47/200}`. -/
theorem schwarzTest_of_monotone {K₁ K₂ : Type*} [Fintype K₁] [Fintype K₂]
    (ω₁ : K₁ → ℝ) (v₁ : K₁ → (Fin m → Fin 6) → ℝ) (ω₂ : K₂ → ℝ) (v₂ : K₂ → (Fin m → Fin 6) → ℝ)
    (hω₁ : ∀ k, 0 ≤ ω₁ k) (hω₂ : ∀ k, 0 ≤ ω₂ k)
    (hid : ∀ f : Fin m → Fin 14, Monotone f → ∏ i, stateParity (rowState (f i)) = 1 →
      ∏ i, stateParity (colState (f i)) = 1 →
      (frameWeight f : ℝ) = gramWeight (reynoldsWeight ω₁) (reynoldsVec v₁) f +
        ∑ g : Fin m → Fin 14, gramWeight (reynoldsWeight ω₂) (reynoldsVec v₂) g *
          ∏ i, (gammaB (f i) (g i) : ℝ)) :
    SchwarzTest (krausPow (depolarizing (47 / 200)) m) := by
  refine schwarzTest_of_secondLevel (reynoldsWeight ω₁) (reynoldsVec v₁) (reynoldsWeight ω₂)
    (reynoldsVec v₂) (reynoldsWeight_nonneg ω₁ hω₁) (reynoldsWeight_nonneg ω₂ hω₂) ?_
  intro f h1 h2
  have hmono : Monotone fun i => f (Tuple.sort f i) := Tuple.monotone_sort f
  have e1 : ∏ i, stateParity (rowState (f (Tuple.sort f i))) = 1 := by
    rw [prod_parity_comp (fun l => stateParity (rowState l)) f (Tuple.sort f)]
    exact h1
  have e2 : ∏ i, stateParity (colState (f (Tuple.sort f i))) = 1 := by
    rw [prod_parity_comp (fun l => stateParity (colState l)) f (Tuple.sort f)]
    exact h2
  have h := hid (fun i => f (Tuple.sort f i)) hmono e1 e2
  rw [frameWeight_comp, gramWeight_reynolds_comp,
    gammaSum_comp _ (fun σ g => gramWeight_reynolds_comp ω₂ v₂ g σ)] at h
  exact h

end Invariance

section Factor

variable {m : ℕ}

/-- A Gram family given by columns `u_c` and a factor `M D Mᵀ`: its weights are
`Σ_(c, c') (Σ_k D k M c k M c' k) u_c(row f) u_c'(col f)`. -/
theorem gramWeight_factor {R C : Type*} [Fintype R] [Fintype C] (D : R → ℝ) (M : C → R → ℝ)
    (u : C → (Fin m → Fin 6) → ℝ) (f : Fin m → Fin 14) :
    gramWeight D (fun k ρ => ∑ c, M c k * u c ρ) f =
      ∑ c, ∑ c', (∑ k, D k * M c k * M c' k) *
        (u c (fun i => rowState (f i)) * u c' (fun i => colState (f i))) := by
  set x : Fin m → Fin 6 := fun i => rowState (f i)
  set y : Fin m → Fin 6 := fun i => colState (f i)
  have h1 : ∀ k, D k * ((∑ c, M c k * u c x) * (∑ c', M c' k * u c' y)) =
      ∑ c, ∑ c', D k * M c k * M c' k * (u c x * u c' y) := by
    intro k
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    ring
  calc gramWeight D (fun k ρ => ∑ c, M c k * u c ρ) f
      = ∑ k, ∑ c, ∑ c', D k * M c k * M c' k * (u c x * u c' y) :=
        Finset.sum_congr rfl fun k _ => h1 k
    _ = ∑ c, ∑ c', ∑ k, D k * M c k * M c' k * (u c x * u c' y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_mul]

end Factor

end DepolarizingThreshold
