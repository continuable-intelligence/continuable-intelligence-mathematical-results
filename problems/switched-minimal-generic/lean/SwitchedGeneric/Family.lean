import SwitchedGeneric.Basic
import SwitchedGeneric.Rank

/-!
# The spaces of a switched system as analytic families in the dwell times
-/

set_option autoImplicit false

namespace SwitchedGeneric

open NormedSpace

section Powers

variable {n : ℕ} (a : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))

/-- A subspace that contains the first `n` terms of an orbit contains all terms. -/
theorem pow_mem_of_lt {L : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ}
    (h : ∀ j < n, (a ^ j) x ∈ L) (j : ℕ) : (a ^ j) x ∈ L := by
  have hp : ∀ (j : ℕ) (y : Fin n → ℝ), (a.toLinearMap ^ j) y = (a ^ j) y := by
    intro j
    induction j with
    | zero => intro y; simp
    | succ j ih =>
      intro y
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih]
      rfl
  rw [← hp, LinearMap.pow_eq_aeval_mod_charpoly]
  have hdeg : ((Polynomial.X ^ j : Polynomial ℝ) %ₘ a.toLinearMap.charpoly).degree <
      ((n : ℕ) : WithBot ℕ) := by
    have h1 := Polynomial.degree_modByMonic_lt (Polynomial.X ^ j : Polynomial ℝ)
      a.toLinearMap.charpoly_monic
    rwa [Polynomial.degree_eq_natDegree a.toLinearMap.charpoly_monic.ne_zero,
      LinearMap.charpoly_natDegree, Module.finrank_fin_fun] at h1
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, LinearMap.sum_apply]
  refine L.sum_mem fun i hi => ?_
  have hi' : i < n := by
    by_contra hcon
    exact Polynomial.mem_support_iff.1 hi (Polynomial.coeff_eq_zero_of_degree_lt
      (hdeg.trans_le (by exact_mod_cast not_lt.1 hcon)))
  rw [Module.End.mul_apply, Module.algebraMap_end_apply, hp]
  exact L.smul_mem _ (h i hi')

theorem reach_eq (V : Submodule ℝ (Fin n → ℝ)) :
    reach a V = ⨆ j < n, V.map (a ^ j).toLinearMap := by
  refine le_antisymm (reach_le.2 fun x hx j => ?_)
    (iSup₂_le fun j _ => le_iSup (fun j => V.map (a ^ j).toLinearMap) j)
  exact pow_mem_of_lt a (fun j hj =>
    (le_iSup₂ (f := fun j (_ : j < n) => V.map (a ^ j).toLinearMap) j hj) ⟨x, hx, rfl⟩) j

theorem unobs_eq (V : Submodule ℝ (Fin n → ℝ)) :
    unobs a V = ⨅ j < n, V.comap (a ^ j).toLinearMap := by
  refine le_antisymm (le_iInf₂ fun j _ => iInf_le (fun j => V.comap (a ^ j).toLinearMap) j)
    fun x hx => mem_unobs.2 fun j => pow_mem_of_lt a (fun j hj => ?_) j
  simp only [Submodule.mem_iInf] at hx
  exact hx j hj

variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]

theorem AnSub.reach {V : Ω → Submodule ℝ (Fin n → ℝ)} (hV : AnSub V) :
    AnSub fun x => reach a (V x) := by
  simp only [reach_eq]
  exact AnSub.sup_range (fun j => hV.map (AnLin.const _)) n

theorem AnSub.unobs {V : Ω → Submodule ℝ (Fin n → ℝ)} (hV : AnSub V) :
    AnSub fun x => unobs a (V x) := by
  simp only [unobs_eq]
  exact AnSub.inf_range (fun j => hV.comap (AnLin.const _)) n

theorem anLin_exp (τ : Ω →L[ℝ] ℝ) : AnLin fun x => (exp (τ x • a)).toLinearMap := by
  intro v i x
  let e : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin n → ℝ) v)
  have h1 : AnalyticAt ℝ (fun x => τ x • a) x := (τ.analyticAt x).smul analyticAt_const
  have h2 : AnalyticAt ℝ (fun x => exp (τ x • a)) x :=
    AnalyticAt.comp (g := exp) (exp_analytic (𝕂 := ℝ) _) h1
  exact AnalyticAt.comp (g := e) (e.analyticAt _) h2

end Powers

namespace Switched

variable {n : ℕ → ℕ} {p q : ℕ} (S : System n p q)
  {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] (T : ℕ → Ω →L[ℝ] ℝ)

theorem anSub_reachable (k : ℕ) : AnSub fun x => S.reachable (fun j => T j x) k := by
  induction k with
  | zero => exact AnSub.const _
  | succ k ih =>
    exact (AnSub.const _).sup ((ih.map (AnLin.const _)).map (anLin_exp _ (T (k + 1))))

theorem anSub_unobservable (i : ℕ) : ∀ k, AnSub fun x => S.unobservable (fun j => T j x) i k := by
  induction i with
  | zero => exact fun k => AnSub.const _
  | succ i ih =>
    exact fun k => (AnSub.const _).inf
      (((ih (k + 1)).comap (AnLin.const _)).comap (anLin_exp _ (T k)))

theorem anSub_entrySpace (k : ℕ) : AnSub fun x => S.entrySpace (fun j => T j x) k := by
  cases k with
  | zero => exact AnSub.const _
  | succ k => exact (S.anSub_reachable T k).map (AnLin.const _)

theorem anSub_exitSpace (m k : ℕ) : AnSub fun x => S.exitSpace (fun j => T j x) m k := by
  by_cases h : k < m
  · simp only [exitSpace, if_pos h]
    exact (S.anSub_unobservable T _ _).comap (AnLin.const _)
  · simp only [exitSpace, if_neg h]
    exact AnSub.const _

/-- The minimal dimension of every mode is generically constant. -/
theorem exists_generic_minDim (m k : ℕ) :
    ∃ g : ℕ, Generic fun x => S.minDim (fun j => T j x) m k = g := by
  have hZ := S.anSub_entrySpace T k
  have hN := S.anSub_exitSpace T m k
  have hP : AnSub fun x => S.extReach (fun j => T j x) k :=
    (AnSub.const _).sup (hZ.reach (S.A k))
  have hW : AnSub fun x => S.silent (fun j => T j x) m k := hN.unobs (S.A k)
  have hU : AnSub fun _ : Ω => S.localUnobs k := AnSub.const _
  have hR : AnSub fun _ : Ω => S.localReach k := AnSub.const _
  obtain ⟨g₁, h1⟩ := (hP.sup hU).finrank
  obtain ⟨g₂, h2⟩ := ((hR.inf hU).inf hW).finrank
  obtain ⟨g₃, h3⟩ := ((((hZ.sup hR).inf hU).map (anLin_exp (S.A k) (T k))).sup
    ((hR.inf hU).sup hN)).finrank
  obtain ⟨g₄, h4⟩ := ((hR.inf hU).sup hN).finrank
  refine ⟨g₁ - Module.finrank ℝ ↥(S.localReach k ⊔ S.localUnobs k) +
    (Module.finrank ℝ ↥(S.localReach k) - g₂) + (g₃ - g₄), (((h1.and h2).and h3).and h4).mono ?_⟩
  rintro x ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  rw [minDim, correction, h1, h2, h3, h4]

end Switched

end SwitchedGeneric
