import DepolarizingThreshold.LevelTwoCovariance
import DepolarizingThreshold.SecondLevelFrame
import DepolarizingThreshold.Depolarizing

/-! Site covariance of the product channel and the certificates of the depolarizing product.

The site product `sitePow` is multiplicative and preserves adjoints (`sitePow_mul`,
`sitePow_conjTranspose`, `sitePow_one`), so a family of site unitaries gives a unitary
(`sitePow_unitary`). If every site of a Kraus family `K` satisfies
`Φ(W_o X W_oᴴ) = W_i Φ(X) W_iᴴ`, then so does the product family `krausPow K m` with the site
products of the unitaries (`adjointMap_krausPow_conj`); the proof passes through the kernel identity
of one site (`heisKernel_conj`) and the exchange of a product with a double sum
(`sum_sum_prod`). The depolarizing channel is covariant under every unitary
(`adjointMap_depolarizing_conj`). Hence a certificate of the second level of
`krausPow (depolarizing p) m` is carried by any site unitaries `(W_1, ..., W_m)`, in particular by
one unitary on one site (`levelTwoCert_depolarizing_conj`), and its average over a finite group of
site unitaries is a certificate (`levelTwoCert_depolarizing_twirl`) invariant under the group
(`twirlP_sitePow_invariant`, `twirlB_sitePow_invariant`).

Tactic marks: none of `decide`, `fin_cases`.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section SiteCovariance

variable {m : ℕ}

theorem sitePow_mul {α β γ : Type*} [Fintype β] (A : Fin m → Matrix α β ℂ)
    (B : Fin m → Matrix β γ ℂ) :
    sitePow A * sitePow B = sitePow fun i => (A i * B i : Matrix α γ ℂ) := by
  ext s t
  simp only [sitePow, mul_apply, of_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib.symm

theorem sitePow_conjTranspose {α β : Type*} (A : Fin m → Matrix α β ℂ) :
    (sitePow A)ᴴ = sitePow fun i => ((A i)ᴴ : Matrix β α ℂ) := by
  ext s t
  simp only [sitePow, conjTranspose_apply, of_apply, star_prod]

theorem sitePow_one {α : Type*} [DecidableEq α] :
    sitePow (fun _ : Fin m => (1 : Matrix α α ℂ)) = 1 := by
  ext s t
  simp only [sitePow, of_apply, one_apply]
  by_cases h : s = t
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem sitePow_unitary {α : Type*} [Fintype α] [DecidableEq α] {W : Fin m → Matrix α α ℂ}
    (hW : ∀ i, (W i)ᴴ * W i = 1) : (sitePow W)ᴴ * sitePow W = 1 := by
  rw [sitePow_conjTranspose, sitePow_mul]
  simp only [hW]
  exact sitePow_one

/-- A product over sites of double sums is a double sum over strings of products. -/
theorem sum_sum_prod {γ δ : Type*} [Fintype γ] [Fintype δ] (f : Fin m → γ → δ → ℂ) :
    ∑ y : Fin m → γ, ∑ y' : Fin m → δ, ∏ i, f i (y i) (y' i) = ∏ i, ∑ c, ∑ d, f i c d := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_sum]

/-- The kernel identity of one covariant site. -/
theorem heisKernel_conj {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]
    {K : κ → Matrix β α ℂ} {Wi : Matrix α α ℂ} {Wo : Matrix β β ℂ}
    (hcov : ∀ X, adjointMap K (Wo * X * Woᴴ) = Wi * adjointMap K X * Wiᴴ) (u u' : β) (a b : α) :
    ∑ y, ∑ y', Wo y u * star (Wo y' u') * heisKernel K y y' a b =
      ∑ c, ∑ d, Wi a c * star (Wi b d) * heisKernel K u u' c d := by
  classical
  have h1 : ∀ y y', (Wo * Matrix.single u u' (1 : ℂ) * Woᴴ) y y' = Wo y u * star (Wo y' u') := by
    intro y y'
    simp [mul_apply, single_apply, conjTranspose_apply, ite_and, ite_mul]
  have h2 : ∀ c d, adjointMap K (Matrix.single u u' (1 : ℂ)) c d = heisKernel K u u' c d := by
    intro c d
    rw [adjointMap_apply]
    simp [single_apply, ite_and, ite_mul]
  have e := congrFun (congrFun (hcov (Matrix.single u u' 1)) a) b
  rw [adjointMap_apply] at e
  simp only [h1] at e
  rw [e]
  simp only [mul_apply, h2, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Site covariance of a product family. -/
theorem adjointMap_krausPow_conj {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]
    {K : κ → Matrix β α ℂ} (Wi : Fin m → Matrix α α ℂ)
    (Wo : Fin m → Matrix β β ℂ)
    (hcov : ∀ i X, adjointMap K (Wo i * X * (Wo i)ᴴ) = Wi i * adjointMap K X * (Wi i)ᴴ)
    (X : Matrix (Fin m → β) (Fin m → β) ℂ) :
    adjointMap (krausPow K m) (sitePow Wo * X * (sitePow Wo)ᴴ) =
      sitePow Wi * adjointMap (krausPow K m) X * (sitePow Wi)ᴴ := by
  ext a b
  have hsite : ∀ u u' : Fin m → β,
      ∑ y : Fin m → β, ∑ y' : Fin m → β, ∏ i, (Wo i (y i) (u i) * star (Wo i (y' i) (u' i)) *
        heisKernel K (y i) (y' i) (a i) (b i)) =
      ∑ c : Fin m → α, ∑ d : Fin m → α, ∏ i, (Wi i (a i) (c i) * star (Wi i (b i) (d i)) *
        heisKernel K (u i) (u' i) (c i) (d i)) := by
    intro u u'
    rw [sum_sum_prod (fun i y y' => Wo i y (u i) * star (Wo i y' (u' i)) *
        heisKernel K y y' (a i) (b i)),
      sum_sum_prod (fun i c d => Wi i (a i) c * star (Wi i (b i) d) *
        heisKernel K (u i) (u' i) c d)]
    exact Finset.prod_congr rfl fun i _ => heisKernel_conj (hcov i) (u i) (u' i) (a i) (b i)
  rw [adjointMap_krausPow_apply]
  calc _ = ∑ u : Fin m → β, ∑ u' : Fin m → β, X u u' *
        ∑ y : Fin m → β, ∑ y' : Fin m → β, ∏ i, (Wo i (y i) (u i) * star (Wo i (y' i) (u' i)) *
          heisKernel K (y i) (y' i) (a i) (b i)) := by
        simp only [mul_apply, sitePow, of_apply, conjTranspose_apply, star_prod, Finset.sum_mul,
          Finset.mul_sum, Finset.prod_mul_distrib]
        rw [sum_rev_four]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        ring
    _ = ∑ u : Fin m → β, ∑ u' : Fin m → β, X u u' *
        ∑ c : Fin m → α, ∑ d : Fin m → α, ∏ i, (Wi i (a i) (c i) * star (Wi i (b i) (d i)) *
          heisKernel K (u i) (u' i) (c i) (d i)) := by
        simp only [hsite]
    _ = _ := by
        symm
        simp only [mul_apply, sitePow, of_apply, conjTranspose_apply, star_prod,
          adjointMap_krausPow_apply, Finset.sum_mul, Finset.mul_sum, Finset.prod_mul_distrib]
        rw [sum_rev_four]
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        ring

/-- The depolarizing channel is covariant under every unitary. -/
theorem adjointMap_depolarizing_conj {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : Wᴴ * W = 1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap (depolarizing p) (W * X * Wᴴ) = W * adjointMap (depolarizing p) X * Wᴴ := by
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have htr : (W * X * Wᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  rw [adjointMap_depolarizing h0 h1, adjointMap_depolarizing h0 h1, htr]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW']

/-- Site unitaries carry a certificate of the depolarizing product to a certificate. -/
theorem levelTwoCert_depolarizing_conj {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {W : Fin m → Matrix (Fin 2) (Fin 2) ℂ} (hW : ∀ i, (W i)ᴴ * W i = 1)
    {P Q : Matrix ((Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2))
      ((Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2)) ℂ}
    (h : LevelTwoCert (krausPow (depolarizing p) m) P Q) :
    LevelTwoCert (krausPow (depolarizing p) m)
      ((secondAct (sitePow W) (sitePow W))ᴴ * P * secondAct (sitePow W) (sitePow W))
      ((secondActB (sitePow W) (sitePow W))ᴴ * Q * secondActB (sitePow W) (sitePow W)) :=
  levelTwoCert_conj (sitePow_unitary hW) (sitePow_unitary hW)
    (adjointMap_krausPow_conj W W fun i => adjointMap_depolarizing_conj h0 h1 (hW i)) h

variable {G : Type*} [Group G] [Fintype G]

/-- The average of a certificate of the depolarizing product over a finite group of site
unitaries is a certificate. -/
theorem levelTwoCert_depolarizing_twirl {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (ρ : G → Fin m → Matrix (Fin 2) (Fin 2) ℂ) (hρ : ∀ g i, (ρ g i)ᴴ * ρ g i = 1)
    {P Q : Matrix ((Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2))
      ((Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2)) ℂ}
    (h : LevelTwoCert (krausPow (depolarizing p) m) P Q) :
    LevelTwoCert (krausPow (depolarizing p) m)
      (twirlP (fun g => sitePow (ρ g)) (fun g => sitePow (ρ g)) P)
      (twirlB (fun g => sitePow (ρ g)) (fun g => sitePow (ρ g)) Q) :=
  levelTwoCert_twirl _ _ (fun g => sitePow_unitary (hρ g)) (fun g => sitePow_unitary (hρ g))
    (fun g => adjointMap_krausPow_conj (ρ g) (ρ g) fun i => adjointMap_depolarizing_conj h0 h1
      (hρ g i)) h

theorem twirlP_sitePow_invariant {α β : Type*} [Fintype α] [Fintype β]
    (ρ : G → Fin m → Matrix α α ℂ) (σ : G → Fin m → Matrix β β ℂ)
    (hρ : ∀ g h i, ρ (g * h) i = ρ g i * ρ h i) (hσ : ∀ g h i, σ (g * h) i = σ g i * σ h i)
    (P : Matrix ((Fin m → α) × (Fin m → α) × (Fin m → β) × (Fin m → β))
      ((Fin m → α) × (Fin m → α) × (Fin m → β) × (Fin m → β)) ℂ) (h : G) :
    (secondAct (sitePow (ρ h)) (sitePow (σ h)))ᴴ *
        twirlP (fun g => sitePow (ρ g)) (fun g => sitePow (σ g)) P *
        secondAct (sitePow (ρ h)) (sitePow (σ h)) =
      twirlP (fun g => sitePow (ρ g)) (fun g => sitePow (σ g)) P := by
  have hU : ∀ g h : G, sitePow (ρ (g * h)) = sitePow (ρ g) * sitePow (ρ h) := fun g h => by
    rw [sitePow_mul]
    exact congrArg sitePow (funext fun i => hρ g h i)
  have hV : ∀ g h : G, sitePow (σ (g * h)) = sitePow (σ g) * sitePow (σ h) := fun g h => by
    rw [sitePow_mul]
    exact congrArg sitePow (funext fun i => hσ g h i)
  exact twirlP_invariant (fun g => sitePow (ρ g)) (fun g => sitePow (σ g)) hU hV P h

theorem twirlB_sitePow_invariant {α β : Type*} [Fintype α] [Fintype β]
    (ρ : G → Fin m → Matrix α α ℂ) (σ : G → Fin m → Matrix β β ℂ)
    (hρ : ∀ g h i, ρ (g * h) i = ρ g i * ρ h i) (hσ : ∀ g h i, σ (g * h) i = σ g i * σ h i)
    (Q : Matrix ((Fin m → α) × (Fin m → α) × (Fin m → β) × (Fin m → β))
      ((Fin m → α) × (Fin m → α) × (Fin m → β) × (Fin m → β)) ℂ) (h : G) :
    (secondActB (sitePow (ρ h)) (sitePow (σ h)))ᴴ *
        twirlB (fun g => sitePow (ρ g)) (fun g => sitePow (σ g)) Q *
        secondActB (sitePow (ρ h)) (sitePow (σ h)) =
      twirlB (fun g => sitePow (ρ g)) (fun g => sitePow (σ g)) Q := by
  have hU : ∀ g h : G, sitePow (ρ (g * h)) = sitePow (ρ g) * sitePow (ρ h) := fun g h => by
    rw [sitePow_mul]
    exact congrArg sitePow (funext fun i => hρ g h i)
  have hV : ∀ g h : G, sitePow (σ (g * h)) = sitePow (σ g) * sitePow (σ h) := fun g h => by
    rw [sitePow_mul]
    exact congrArg sitePow (funext fun i => hσ g h i)
  exact twirlB_invariant (fun g => sitePow (ρ g)) (fun g => sitePow (σ g)) hU hV Q h

end SiteCovariance

end DepolarizingThreshold
