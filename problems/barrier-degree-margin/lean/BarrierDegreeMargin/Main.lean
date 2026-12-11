import BarrierDegreeMargin.ClassForm
import BarrierDegreeMargin.Irrational
import BarrierDegreeMargin.Upper

set_option autoImplicit false

/-!
# The main theorems
-/

namespace BarrierDegreeMargin

open Real MvPolynomial

/-- Two-sided bound for the least degree of a polynomial certificate. -/
theorem main : Statement := by
  intro lam a hl hl1 ha ha1 hirr hL
  obtain ⟨Cu, hCu, hup⟩ := upper_bound hl hl1 ha ha1
  obtain ⟨κ, hκ, hκ1, ν, hdio⟩ := exists_diophantine hirr hL
  obtain ⟨Cl, hCl, hlow⟩ := log_margin_le hl ha ha1 hκ hκ1 hdio
  have h3 : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]; linarith [exp_one_lt_d9]
  have hLL : 0 < log (log 3) := log_pos h3
  refine ⟨min (1 / √(4 * Cl)) (1 / √(3 / log (log 3))), Cu, by positivity, hCu,
    fun δ hδ hδ3 => ⟨hup δ hδ hδ3, fun B hB => ?_⟩⟩
  obtain ⟨hd, hlog⟩ := hlow δ hδ B hB
  refine sqrt_le_of_log_le hCl (log_le_log (by norm_num) ?_) hd hlog
  rw [le_div_iff₀ hδ]
  linarith

/-- Finite-dimensional classes. -/
theorem main_class : StatementClass := fun _ _ hl ha ha1 =>
  ⟨fun V hV hc hinj => not_separates_of_finiteDimensional hl ha ha1 V hV hc hinj,
    fun _ hδ => span_separates ha hδ⟩

/-- Irrationality. -/
theorem main_irrational : StatementIrrational := by
  intro lam a hl ha ha1
  refine ⟨⟨fun hirr d => not_separates_of_irrational hl ha ha1 hirr d, fun h => ?_⟩,
    fun p q hp hq hpq δ hδ => rational_isBarrier ha hδ hp hq hpq⟩
  rintro ⟨r, hr⟩
  have hr0 : 0 < r := by
    have : (0 : ℝ) < (r : ℝ) := by rw [hr]; exact hl
    exact_mod_cast this
  have hnum : 0 < r.num := Rat.num_pos.2 hr0
  have hp : 0 < r.num.toNat := by omega
  have hpq : lam = (r.num.toNat : ℕ) / (r.den : ℕ) := by
    rw [← hr]
    have e : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [e]
    exact_mod_cast (Rat.num_div_den r).symm
  obtain ⟨δ₁, hδ₁, hn⟩ := h (max r.den r.num.toNat)
  refine hn (δ₁ / 2) (by linarith) (by linarith) _ ?_
    ((rational_isBarrier ha (by linarith : 0 < δ₁ / 2) hp r.den_pos hpq).separates hl.le)
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X_pow]; exact le_max_left _ _
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X_pow, zero_add]
    exact le_max_right _ _

end BarrierDegreeMargin
