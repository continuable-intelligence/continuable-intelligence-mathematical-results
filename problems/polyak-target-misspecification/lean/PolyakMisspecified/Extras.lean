import PolyakMisspecified.Main

set_option autoImplicit false

/-!
# Further facts stated in the note

The radius as a greatest value over the class, the limit of the distances, and the radius of the
best iterate.
-/

namespace PolyakMisspecified

open Filter

universe u

variable {E : Type u}

/-- `δ / s` is the largest upper limit of the distances, over the functions of the class, all starts
and all choices of subgradients. It does not depend on `G`. -/
theorem radius_isGreatest (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {s G δ : ℝ} (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) :
    IsGreatest {r : ℝ | ∃ (f : E → ℝ) (x : ℕ → E), SharpLipschitz s G f ∧ IsPolyakOrbit f δ x ∧
      r = limsup (fun k => distMin f (x k)) atTop} (δ / s) := by
  constructor
  · obtain ⟨f, hf, hm, -, -, hex, hall⟩ := main.2.1 E s G δ hs hG hδ
    obtain ⟨z, hz⟩ := exists_ne (0 : E)
    obtain ⟨x, -, ho, ha⟩ := hex z (by rw [hm]; exact hz)
    exact ⟨f, x, hf, ho, (hall x ho ha).2.symm⟩
  · rintro r ⟨f, x, hf, ho, rfl⟩
    exact (main.1 E s G δ hs hG hδ.le f x hf ho).2

/-- In part (b) the distances converge to `δ / s`, along every orbit that avoids the minimizer; so
their lower limit is `δ / s` as well. -/
theorem attained_tendsto (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {s G δ : ℝ} (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) :
    ∃ f : E → ℝ, SharpLipschitz s G f ∧ minimizers f = {0} ∧
      ∀ x : ℕ → E, IsPolyakOrbit f δ x → (∀ k, x k ∉ minimizers f) →
        Tendsto (fun k => distMin f (x k)) atTop (nhds (δ / s)) ∧
          liminf (fun k => distMin f (x k)) atTop = δ / s := by
  obtain ⟨f, hf, hm, -, -, -, hall⟩ := main.2.1 E s G δ hs hG hδ
  refine ⟨f, hf, hm, fun x ho ha => ?_⟩
  have h : Tendsto (fun k => distMin f (x k)) atTop (nhds (δ / s)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 2] with k hk using ((hall x ho ha).1 k hk).symm)
  exact ⟨h, h.liminf_eq⟩

/-- If some iterate comes within every `ε` of the value `f⋆ + δ`, the distances have infimum at most
`δ / s`. -/
theorem best_iterate [NormedAddCommGroup E] {f : E → ℝ} {s δ : ℝ} (hs : 0 < s) (hf : IsSharp s f)
    (x : ℕ → E) (h : ∀ ε > 0, ∃ n, f (x n) ≤ minValue f + δ + ε) :
    ⨅ k, distMin f (x k) ≤ δ / s := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn⟩ := h (s * ε) (by positivity)
  refine (ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact Metric.infDist_nonneg⟩ n).trans ?_
  have := hf (x n)
  rw [← sub_le_iff_le_add, le_div_iff₀ hs]
  linarith

end PolyakMisspecified
