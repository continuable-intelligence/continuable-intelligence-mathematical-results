import ColumnTwoPencil.Taylor

set_option autoImplicit false

/-!
# Zeros near the critical points of `T_n`

`T_n` has a critical point `c_k` in each interval `(k + 1, k + 2)`, `k + 2 ≤ n` (Rolle), with
`T_n(c_k) ≠ 0`, and `T_n''(c_k) ≠ 0`: otherwise `T_n'` would have `n` roots counted with
multiplicity, above its degree `n − 1`. At `ε = 0` the map
`(x, y) ↦ (imQ T_n x y, ε Re T_n(x + iy) − 2xy)` has the zero `(c_k, 0)` with derivative matrix
`[[T_n''(c_k), 0], [0, −2c_k]]`; persistence gives a zero of the member near `(c_k, 0)` for every
small `ε`.
-/

open Polynomial ComplexConjugate Filter Topology

namespace ColumnTwoPencil

theorem natDegree_Tr (n : ℕ) : (Tr n).natDegree = n := by
  rw [Tr, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem eval_Tr_natCast_succ {n k : ℕ} (hk : k < n) : (Tr n).eval ((k : ℝ) + 1) = 0 := by
  rw [Tr, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp)

theorem eval_Tr_ne_zero_of_mem {n k : ℕ} {c : ℝ} (hc : c ∈ Set.Ioo ((k : ℝ) + 1) ((k : ℝ) + 2)) :
    (Tr n).eval c ≠ 0 := by
  rw [Tr, eval_prod, Finset.prod_ne_zero_iff]
  intro j _
  simp only [eval_sub, eval_X, eval_C]
  intro h
  have hcj : c = (j : ℝ) + 1 := by linarith
  have h1 : (k : ℝ) < j := by linarith [hc.1]
  have h2 : (j : ℝ) < k + 1 := by linarith [hc.2]
  have h1' : k < j := by exact_mod_cast h1
  have h2' : j < k + 1 := by exact_mod_cast h2
  omega

/-- Rolle: a critical point of `T_n` in `(k + 1, k + 2)`. -/
theorem exists_crit {n k : ℕ} (hk : k + 2 ≤ n) :
    ∃ c ∈ Set.Ioo ((k : ℝ) + 1) ((k : ℝ) + 2), (Tr n).derivative.eval c = 0 := by
  have hab : (k : ℝ) + 1 < (k : ℝ) + 2 := by linarith
  have h1 : (Tr n).eval ((k : ℝ) + 1) = 0 := eval_Tr_natCast_succ (by omega)
  have h2 : (Tr n).eval ((k : ℝ) + 2) = 0 := by
    have := eval_Tr_natCast_succ (n := n) (k := k + 1) (by omega)
    push_cast at this
    rw [show (k : ℝ) + 2 = (k : ℝ) + 1 + 1 by ring]
    exact this
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero hab (Tr n).continuous.continuousOn (h1.trans h2.symm)
  exact ⟨c, hc, by rwa [Polynomial.deriv] at hd⟩

/-- The chosen critical point in `(k + 1, k + 2)` (for `k + 2 ≤ n`; `0` otherwise). -/
noncomputable def crit (n k : ℕ) : ℝ :=
  if hk : k + 2 ≤ n then Classical.choose (exists_crit hk) else 0

theorem crit_mem {n k : ℕ} (hk : k + 2 ≤ n) :
    crit n k ∈ Set.Ioo ((k : ℝ) + 1) ((k : ℝ) + 2) := by
  rw [crit, dif_pos hk]
  exact (Classical.choose_spec (exists_crit hk)).1

theorem crit_root {n k : ℕ} (hk : k + 2 ≤ n) : (Tr n).derivative.eval (crit n k) = 0 := by
  rw [crit, dif_pos hk]
  exact (Classical.choose_spec (exists_crit hk)).2

theorem crit_strictMono {n a b : ℕ} (hb : b + 2 ≤ n) (hab : a < b) : crit n a < crit n b := by
  have ha := crit_mem (n := n) (k := a) (by omega)
  have hb' := crit_mem hb
  have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  linarith [ha.2, hb'.1]

theorem crit_injOn {n : ℕ} : Set.InjOn (crit n) (Finset.range (n - 1) : Set ℕ) := by
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (crit_strictMono (by omega) hab).ne
  · exact hab
  · exact absurd h (crit_strictMono (by omega) hab).ne'

/-- `T_n''(c_k) ≠ 0`: the critical points are simple roots of `T_n'`. -/
theorem crit_deriv2_ne_zero {n k : ℕ} (hk : k + 2 ≤ n) :
    (Tr n).derivative.derivative.eval (crit n k) ≠ 0 := by
  intro h2
  set D := (Tr n).derivative with hD
  have hn : 2 ≤ n := by omega
  have hD0 : D ≠ 0 := by
    intro h
    have := Polynomial.derivative_eq_zero.mp h
    rw [natDegree_Tr] at this
    omega
  set S := (Finset.range (n - 1)).image (crit n) with hS
  have hSc : S.card = n - 1 := by
    rw [hS, Finset.card_image_of_injOn crit_injOn, Finset.card_range]
  have hroot : ∀ j, j + 2 ≤ n → D.IsRoot (crit n j) := fun j hj => crit_root hj
  have hmemS : ∀ a ∈ S, D.IsRoot a := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact hroot j (by simp at hj; omega)
  have hkS : crit n k ∈ S := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  have hle : crit n k ::ₘ S.val ≤ D.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [count_roots, Multiset.count_cons, Multiset.count_eq_of_nodup S.nodup]
    by_cases haS : a ∈ S
    · rw [if_pos (Finset.mem_val.mpr haS)]
      by_cases hak : a = crit n k
      · subst hak
        rw [if_pos rfl]
        exact (one_lt_rootMultiplicity_iff_isRoot hD0).mpr ⟨hroot k hk, h2⟩
      · rw [if_neg hak]
        exact (rootMultiplicity_pos hD0).mpr (hmemS a haS)
    · rw [if_neg (fun h => haS (Finset.mem_val.mp h))]
      have hak : a ≠ crit n k := fun h => haS (h ▸ hkS)
      rw [if_neg hak]
      exact Nat.zero_le _
  have hcard := Multiset.card_le_card hle
  rw [Multiset.card_cons, Finset.card_val, hSc] at hcard
  have hdeg : Multiset.card D.roots ≤ n - 1 :=
    (card_roots' D).trans ((natDegree_derivative_le _).trans (by rw [natDegree_Tr]))
  omega

theorem eval_Tn_toC (n : ℕ) (p : ℝ × ℝ) :
    (Tn n).eval (toC p) =
      ((Tr n).map Complex.ofRealHom).eval ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  rw [Tn_eq_map]
  rfl

/-- The map of the critical family: `(imQ T_n x y, ε Re T_n(x + iy) − 2xy)`. -/
noncomputable def critMap (n : ℕ) (q : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (imQ (Tr n) q.2.1 q.2.2, q.1 * reT (Tr n) q.2.1 q.2.2 - 2 * q.2.1 * q.2.2)

theorem contDiff_critMap (n : ℕ) : ContDiff ℝ 1 (critMap n) := by
  have h1 := (contDiff_imQ (Tr n)).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
  have h2 := (contDiff_reT (Tr n)).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
  unfold critMap
  apply ContDiff.prodMk h1
  apply ContDiff.sub (contDiff_fst.mul h2)
  fun_prop

theorem toC_mem_zeroSet_of_critMap {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) {p : ℝ × ℝ}
    (h : critMap n (ε, p) = 0) :
    toC p ∈ HarmonicValenceTwo.zeroSet (C (ε : ℂ) * Tn n + qY) qY := by
  rw [mem_zeroSet_iff n hε, eval_Tn_toC, im_eval_map_ofReal, re_eval_map_ofReal, toC_re, toC_im]
  have h1 : imQ (Tr n) p.1 p.2 = 0 := congrArg Prod.fst h
  have h2 : ε * reT (Tr n) p.1 p.2 - 2 * p.1 * p.2 = 0 := congrArg Prod.snd h
  refine ⟨by rw [h1, mul_zero], by linarith⟩

/-- Persistence of the zero `(c, 0)` at a simple critical point `c ≠ 0` of `T_n`. -/
theorem crit_persist {n : ℕ} {c : ℝ} (hc0 : c ≠ 0) (hc : (Tr n).derivative.eval c = 0)
    (hc2 : (Tr n).derivative.derivative.eval c ≠ 0) :
    ∀ U ∈ 𝓝 (c, (0 : ℝ)), ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ p ∈ U, critMap n (ε, p) = 0 := by
  refine persist_of_hasDerivAt (contDiff_critMap n) ?_
    (fun v => ((Tr n).derivative.derivative.eval c * v.1, -2 * (c * v.2))) ?_ ?_
  · simp only [critMap, imQ_zero, hc, zero_mul, mul_zero, sub_zero]
    rfl
  · intro v
    have e : (fun s : ℝ => critMap n (0, (c, (0 : ℝ)) + s • v)) =
        fun s : ℝ => (imQ (Tr n) (c + s * v.1) (s * v.2), -(2 * (c + s * v.1) * (s * v.2))) := by
      funext s
      refine Prod.ext ?_ ?_ <;> simp [critMap]
    rw [e]
    apply HasDerivAt.prodMk (hasDerivAt_imQ_line (Tr n) c v)
    have h1 : HasDerivAt (fun s : ℝ => c + s * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add c
    have h3 : HasDerivAt (fun s : ℝ => s * v.2) v.2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const v.2
    refine ((h1.const_mul 2).fun_mul h3).fun_neg.congr_deriv ?_
    simp
    ring
  · rintro ⟨v1, v2⟩ hv
    have h1 : (Tr n).derivative.derivative.eval c * v1 = 0 := congrArg Prod.fst hv
    have h2 : -2 * (c * v2) = 0 := congrArg Prod.snd hv
    have hv1 : v1 = 0 := (mul_eq_zero.mp h1).resolve_left hc2
    have hv2 : v2 = 0 := by
      have : c * v2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hc0
    rw [hv1, hv2]
    rfl

end ColumnTwoPencil
