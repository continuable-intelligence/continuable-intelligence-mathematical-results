import DualMeanValueTwo.Beta
import DualMeanValueTwo.FejerK

set_option autoImplicit false

/-!
# The reduction of `Statement` to the shifted key inequality

`two_factor`: a polynomial `f ∈ P_n` with exactly two distinct critical points `u ≠ v`
of multiplicities `k, m` has `k + m + 1 = n`, `u, v ≠ 0` and
`(f').comp(u X) = (1 - X)^k (1 - (u/v) X)^m`, `(f').comp(v X) = (1 - X)^m (1 - (v/u) X)^k`.
With `value_eq` (shift identity) and the scaling `t = v/u` the two normalized critical values
are `n f(u)/u = 1 + S_{k,m}(1 - 1/t)` and `n f(v)/v = 1 + S_{m,k}(1 - t)`; `statement_of_key`
reduces `Statement` to the key inequality for all `k, m ≥ 1`. The key inequality is symmetric
under `(k, m, v) ↦ (m, k, 1/v)` (`key_swap`), holds for `Re v ≥ 1` by the general Fejér step and,
for `Re v < 1`, follows from the crescent inequality (`key_of_crescent`); at `k = 1` there is no
crescent (`key_one`).
-/

namespace DualMeanValueTwo

open Polynomial Finset

/-- The key inequality for the multiplicities `(k, m)` at the ratio `v`. -/
def KeyAt (k m : ℕ) (v : ℂ) : Prop :=
  1 ≤ ‖1 + shiftedS k m (1 - v⁻¹)‖ ∨ 1 ≤ ‖1 + shiftedS m k (1 - v)‖

lemma comp_scale (c a b : ℂ) (k m : ℕ) (hb : b ≠ 0) (hc : c * ((-a) ^ k * (-b) ^ m) = 1) :
    (C c * ((X - C a) ^ k * (X - C b) ^ m)).comp (C a * X)
      = (1 - X) ^ k * (1 - C (a / b) * X) ^ m := by
  simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
  have e1 : C a * X - C a = C (-a) * (1 - X) := by rw [C_neg]; ring
  have e2 : C a * X - C b = C (-b) * (1 - C (a / b) * X) := by
    have h : -b * (a / b) = -a := by field_simp
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, h, C_neg, C_neg]; ring
  rw [e1, e2, mul_pow, mul_pow, ← C_pow, ← C_pow]
  have e3 : C c * (C ((-a) ^ k) * (1 - X) ^ k * (C ((-b) ^ m) * (1 - C (a / b) * X) ^ m))
      = C (c * ((-a) ^ k * (-b) ^ m)) * ((1 - X) ^ k * (1 - C (a / b) * X) ^ m) := by
    simp only [C_mul]; ring
  rw [e3, hc, C_1, one_mul]

/-- The factorization of the derivative. -/
theorem two_factor {n : ℕ} {f : ℂ[X]} (hf : InPn n f) (h2 : TwoCriticalValues f) :
    ∃ u v : ℂ, ∃ k m : ℕ, u ≠ v ∧ u ≠ 0 ∧ v ≠ 0 ∧ 1 ≤ k ∧ 1 ≤ m ∧ k + m + 1 = n ∧
      u ∈ (derivative f).roots ∧ v ∈ (derivative f).roots ∧
      k = (derivative f).roots.count u ∧ m = (derivative f).roots.count v ∧
      (derivative f).roots.toFinset = {u, v} ∧
      (derivative f).comp (C u * X) = (1 - X) ^ k * (1 - C (u / v) * X) ^ m ∧
      (derivative f).comp (C v * X) = (1 - X) ^ m * (1 - C (v / u) * X) ^ k := by
  obtain ⟨hdeg, _, h1⟩ := hf
  unfold TwoCriticalValues at h2
  obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp h2
  have hp0 : derivative f ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have hu : u ∈ (derivative f).roots := by rw [← Multiset.mem_toFinset, hS]; simp
  have hv : v ∈ (derivative f).roots := by rw [← Multiset.mem_toFinset, hS]; simp
  have hne0 : ∀ z ∈ (derivative f).roots, z ≠ 0 := by
    intro z hz h
    have := (mem_roots hp0).mp hz
    rw [h, IsRoot, h1] at this
    exact one_ne_zero this
  have hu0 := hne0 u hu
  have hv0 := hne0 v hv
  set k := (derivative f).roots.count u with hkdef
  set m := (derivative f).roots.count v with hmdef
  have hR : (derivative f).roots = k • {u} + m • {v} := by
    conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq (derivative f).roots]
    rw [hS, Finset.sum_pair huv]
  have hk : 1 ≤ k := Multiset.count_pos.mpr hu
  have hm : 1 ≤ m := Multiset.count_pos.mpr hv
  have hcardR := IsAlgClosed.card_roots_eq_natDegree (p := derivative f)
  have hcard : k + m + 1 = n := by
    rw [hR, natDegree_derivative, hdeg] at hcardR
    simp at hcardR
    omega
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcardR
  rw [hR] at hprod
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton, Multiset.prod_add,
    Multiset.prod_nsmul, Multiset.prod_singleton] at hprod
  set c := (derivative f).leadingCoeff
  have hc : c * ((-u) ^ k * (-v) ^ m) = 1 := by
    have := congrArg (eval 0) hprod
    rw [h1] at this
    simpa [eval_mul, eval_pow] using this
  refine ⟨u, v, k, m, huv, hu0, hv0, hk, hm, hcard, hu, hv, rfl, rfl, hS, ?_, ?_⟩
  · rw [← hprod]; exact comp_scale c u v k m hv0 hc
  · rw [← hprod, mul_comm ((X - C u) ^ k)]
    exact comp_scale c v u m k hu0 (by rw [mul_comm ((-v) ^ m)]; exact hc)

/-- The reduction on a class of multiplicity pairs: the key inequality for the pairs `(k, m)` with
`P k m` gives the conclusion of `Statement` for every `f` whose two multiplicities satisfy `P`. -/
theorem statement_of_key_on (P : ℕ → ℕ → Prop)
    (K : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → P k m → ∀ v : ℂ, v ≠ 0 → v ≠ 1 →
      1 ≤ ‖1 + shiftedS k m (1 - v⁻¹)‖ ∨ 1 ≤ ‖1 + shiftedS m k (1 - v)‖)
    (n : ℕ) (f : ℂ[X]) (hf : InPn n f) (h2 : TwoCriticalValues f)
    (hP : ∀ u v : ℂ, u ≠ v → (derivative f).roots.toFinset = {u, v} →
      P ((derivative f).roots.count u) ((derivative f).roots.count v)) :
    ∃ ζ ∈ (derivative f).roots, (1 : ℝ) / n ≤ ‖f.eval ζ / ζ‖ := by
  obtain ⟨u, v, k, m, huv, hu0, hv0, hk, hm, hn, hu, hv, hku, hmv, hS, hcu, hcv⟩ :=
    two_factor hf h2
  have hf0 := hf.2.1
  have Hu := value_eq f k m u (u / v) hu0 hf0 hcu
  have Hv := value_eq f m k v (v / u) hv0 hf0 hcv
  have ht0 : v / u ≠ 0 := div_ne_zero hv0 hu0
  have ht1 : v / u ≠ 1 := by
    intro h; apply huv; rw [div_eq_one_iff_eq hu0] at h; exact h.symm
  have hnpos : (0 : ℝ) < n := by rw [← hn]; positivity
  have key : ∀ x : ℂ, 1 ≤ ‖((k + m + 1 : ℕ) : ℂ) * x‖ → (1 : ℝ) / n ≤ ‖x‖ := by
    intro x hx
    rw [norm_mul, Complex.norm_natCast, hn] at hx
    rw [div_le_iff₀ hnpos]; linarith
  have hPkm : P k m := by rw [hku, hmv]; exact hP u v huv hS
  rcases K k m hk hm hPkm (v / u) ht0 ht1 with h | h
  · refine ⟨u, hu, key _ ?_⟩
    rw [Hu]; rwa [inv_div] at h
  · refine ⟨v, hv, key _ ?_⟩
    rw [show k + m + 1 = m + k + 1 by omega, Hv]; exact h

/-- The reduction: the key inequality for all `k, m ≥ 1` implies `Statement`. -/
theorem statement_of_key
    (K : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∀ v : ℂ, v ≠ 0 → v ≠ 1 →
      1 ≤ ‖1 + shiftedS k m (1 - v⁻¹)‖ ∨ 1 ≤ ‖1 + shiftedS m k (1 - v)‖) : Statement :=
  fun n _ f hf h2 => statement_of_key_on (fun _ _ => True)
    (fun k m hk hm _ => K k m hk hm) n f hf h2 (fun _ _ _ _ => trivial)

/-- The symmetry `(k, m, v) ↦ (m, k, 1/v)`. -/
theorem key_swap (k m : ℕ) (v : ℂ) (h : KeyAt m k v⁻¹) : KeyAt k m v := by
  unfold KeyAt at h ⊢
  rw [inv_inv] at h
  exact h.symm

/-- The general Fejér step settles `Re v ≥ 1`; the remaining case is the crescent. -/
theorem key_of_crescent (k m : ℕ) (hk : 1 ≤ k) (v : ℂ)
    (hcres : v.re < 1 → ‖1 + shiftedS m k (1 - v)‖ < 1 → 1 ≤ ‖1 + shiftedS k m (1 - v⁻¹)‖) :
    KeyAt k m v := by
  by_cases hre : 1 ≤ v.re
  · exact Or.inl (one_le_norm_of_one_le_re k hk m v hre)
  by_cases hq : 1 ≤ ‖1 + shiftedS m k (1 - v)‖
  · exact Or.inr hq
  exact Or.inl (hcres (not_le.mp hre) (not_le.mp hq))

lemma shiftedS_one_right (m : ℕ) (ζ : ℂ) : shiftedS m 1 ζ = ζ / ((m : ℂ) + 1) := by
  simp [shiftedS]
  ring

/-- The row `k = 1`, every `m`: `q = 1 + (1 - v)/(m + 1)` has `Re q > 1` when `Re v < 1`. -/
theorem key_one (m : ℕ) (v : ℂ) : KeyAt 1 m v := by
  refine key_of_crescent 1 m le_rfl v fun hre hq => ?_
  exfalso
  apply (not_le.mpr hq)
  apply one_le_norm_of_re_nonneg
  rw [shiftedS_one_right]
  have e : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
  exact div_nonneg (by linarith) (by positivity)

/-- The row `k = 2`, `m ≥ 4` (`key_two`). -/
theorem key_two' (m : ℕ) (hm : 4 ≤ m) (v : ℂ) : KeyAt 2 m v := key_two m hm v

end DualMeanValueTwo
