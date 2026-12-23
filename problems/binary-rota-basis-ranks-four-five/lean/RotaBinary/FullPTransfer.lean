import RotaBinary.RankThree
import RotaBinary.ColumnKernel

/-!
# The full-flat law, the transfer to a flat of dimension three

The two rank-three results of this project, `vectorStatementAt_three` and `r2'_two`, are
stated for the coordinate space `Fin 3 → ZMod 2`; this module carries them to any subspace `P`
of finrank three of an `𝔽₂`-space, through an injective linear map `𝔽₂³ → V` whose range is `P`.

* `fullP_embed`: such a map exists (`Module.finBasisOfFinrankEq`).
* **`fullP_rota_three`**: three bases of `P` form a grid with independent columns (binary Rota at
  rank three, known from Chan 1995; here from `vectorStatementAt_three`).
* **`fullP_r2_two`**: two bases of `P` admit a placement into three columns whose pairs are
  independent and whose three spans meet in `0` (from `r2'_two` and
  `linearIndependent_columnNormal_iff`).

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- An injective linear map from `𝔽₂³` whose range contains a subspace of finrank three. -/
theorem fullP_embed (P : Submodule (ZMod 2) V) (hdim : finrank (ZMod 2) P = 3) :
    ∃ ψ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] V, Function.Injective ψ ∧ ∀ v ∈ P, ∃ u, ψ u = v := by
  have : Module.Finite (ZMod 2) P := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  let b := Module.finBasisOfFinrankEq (ZMod 2) P hdim
  refine ⟨P.subtype ∘ₗ b.equivFun.symm.toLinearMap, ?_, ?_⟩
  · intro u u' h
    exact b.equivFun.symm.injective (Subtype.val_injective h)
  · intro v hv
    exact ⟨b.equivFun ⟨v, hv⟩, by simp⟩

/-- **Binary Rota at rank three on a flat.** Three bases of a subspace `P` of finrank three form a
grid whose columns are independent. -/
theorem fullP_rota_three (P : Submodule (ZMod 2) V) (hdim : finrank (ZMod 2) P = 3)
    (B : Fin 3 → Fin 3 → V) (hB : ∀ i k, B i k ∈ P)
    (hli : ∀ i, LinearIndependent (ZMod 2) (B i)) :
    ∃ τ : Fin 3 → Equiv.Perm (Fin 3), ∀ j, LinearIndependent (ZMod 2) fun i => B i (τ i j) := by
  obtain ⟨ψ, hψ, hP⟩ := fullP_embed P hdim
  choose C hC using fun i k => hP (B i k) (hB i k)
  have hker : LinearMap.ker ψ = ⊥ := LinearMap.ker_eq_bot.2 hψ
  have hrow : ∀ i, LinearIndependent (ZMod 2) (C i) := fun i => by
    have h := hli i
    rwa [show B i = ψ ∘ C i from funext fun k => (hC i k).symm,
      LinearMap.linearIndependent_iff ψ hker] at h
  obtain ⟨τ, hτ⟩ := vectorStatementAt_three C hrow
  refine ⟨τ, fun j => ?_⟩
  rw [show (fun i => B i (τ i j)) = ψ ∘ fun i => C i (τ i j) from
    funext fun i => (hC i (τ i j)).symm, LinearMap.linearIndependent_iff ψ hker]
  exact hτ j

/-- **Property `R2` at rank three on a flat.** Two bases of a subspace `P` of finrank three admit a
placement into three columns whose pairs are independent and whose spans meet in `0`. -/
theorem fullP_r2_two (P : Submodule (ZMod 2) V) (hdim : finrank (ZMod 2) P = 3)
    (B : Fin 2 → Fin 3 → V) (hB : ∀ i k, B i k ∈ P)
    (hli : ∀ i, LinearIndependent (ZMod 2) (B i)) :
    ∃ ρ : Fin 2 → Equiv.Perm (Fin 3), (∀ c, LinearIndependent (ZMod 2) fun i => B i (ρ i c)) ∧
      ∀ z : V, (∀ c, z ∈ span (ZMod 2) (Set.range fun i => B i (ρ i c))) → z = 0 := by
  obtain ⟨ψ, hψ, hP⟩ := fullP_embed P hdim
  choose C hC using fun i k => hP (B i k) (hB i k)
  have hker : LinearMap.ker ψ = ⊥ := LinearMap.ker_eq_bot.2 hψ
  have hcomp : ∀ (σ : Fin 2 → Equiv.Perm (Fin 3)) c,
      (fun i => B i (σ i c)) = ψ ∘ fun i => C i (σ i c) :=
    fun σ c => funext fun i => (hC i (σ i c)).symm
  have hrow : ∀ i, LinearIndependent (ZMod 2) (C i) := fun i => by
    have h := hli i
    rwa [show B i = ψ ∘ C i from funext fun k => (hC i k).symm,
      LinearMap.linearIndependent_iff ψ hker] at h
  obtain ⟨ρ, hρ⟩ := r2'_two C hrow
  rw [linearIndependent_columnNormal_iff] at hρ
  refine ⟨ρ, fun c => ?_, fun z hz => ?_⟩
  · rw [hcomp ρ c, LinearMap.linearIndependent_iff ψ hker]
    exact hρ.1 c
  · have hy : ∀ c, ∃ y ∈ span (ZMod 2) (Set.range fun i => C i (ρ i c)), ψ y = z := by
      intro c
      have h := hz c
      rw [hcomp ρ c, Set.range_comp, Submodule.span_image] at h
      exact Submodule.mem_map.1 h
    choose y hyS hyz using hy
    have heq : ∀ c, y c = y 0 := fun c => hψ ((hyz c).trans (hyz 0).symm)
    have h0 : y 0 = 0 := hρ.2 (y 0) fun c => by
      rw [← heq c]
      exact hyS c
    rw [← hyz 0, h0, map_zero]

end RotaBinary
