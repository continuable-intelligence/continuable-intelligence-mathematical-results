import FivePointFuglede.Statement

set_option autoImplicit false

/-!
# The difference quotient of complex conjugation

A fact used in the remark "relation to [Al]" of the note: for `f(z) = conj z`, a closed nonempty set
`F` and a point `z₀ ∉ F`, the supremum over `z ∈ F` of `|f(z) - f(z₀)| / |z - z₀|` is `1`, so the
right-hand side `c + sup` of Aleksandrov's Lemma 7.4 is `c + 1`.
-/

open ComplexConjugate

namespace FivePointFuglede

/-- For a closed nonempty `F ⊆ ℂ` and `z₀ ∉ F`, the least upper bound of
`‖conj z - conj z₀‖ / ‖z - z₀‖` over `z ∈ F` is `1`, its `sSup` is `1`, and `c + sSup = c + 1`
for every real `c`. -/
theorem conj_quotient_sup (F : Set ℂ) (_hF : IsClosed F) (hne : F.Nonempty) (z₀ : ℂ)
    (hz₀ : z₀ ∉ F) :
    IsLUB ((fun z => ‖conj z - conj z₀‖ / ‖z - z₀‖) '' F) 1 ∧
      sSup ((fun z => ‖conj z - conj z₀‖ / ‖z - z₀‖) '' F) = 1 ∧
      ∀ c : ℝ, c + sSup ((fun z => ‖conj z - conj z₀‖ / ‖z - z₀‖) '' F) = c + 1 := by
  have himg : (fun z => ‖conj z - conj z₀‖ / ‖z - z₀‖) '' F = {1} := by
    rw [← hne.image_const (1 : ℝ)]
    refine Set.EqOn.image_eq fun z hz => ?_
    have hne' : z - z₀ ≠ 0 := sub_ne_zero.mpr fun h => hz₀ (h ▸ hz)
    rw [← map_sub, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne')]
  rw [himg, csSup_singleton]
  exact ⟨isLUB_singleton, rfl, fun _ => rfl⟩

/-- The hypotheses of `conj_quotient_sup` are satisfiable: `F = {0}`, `z₀ = 1`. -/
theorem conj_quotient_sup_witness :
    ∃ F : Set ℂ, ∃ _ : IsClosed F, ∃ _ : F.Nonempty, ∃ z₀ : ℂ, ∃ _ : z₀ ∉ F, ∃ _ : ℝ, True :=
  ⟨{0}, isClosed_singleton, Set.singleton_nonempty 0, 1, by simp, 0, trivial⟩

end FivePointFuglede
