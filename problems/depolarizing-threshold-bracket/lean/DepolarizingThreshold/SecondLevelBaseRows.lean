import DepolarizingThreshold.SecondLevelBaseOrbit
import DepolarizingThreshold.SecondLevelSixRows

/-! The rows of the second-level law on `m` uses, keys for weights `w`.

The keys and weights of `gammaKeysW w L` are the keys of all label strings `g` with the products
`∏_i gammaB (L i) (g i)` summed by key (`wsum_gammaKeysW`); on the list of a label string the
parities, the key, the digits of the key and the site weight of the checker are those of the string
(`rowOkW_ofFn`).
-/

set_option autoImplicit false

open Finset

namespace DepolarizingThreshold

theorem wsum_foldlW (w : ℕ → ℕ) (φ : ℕ → ℝ) (S : List (ℕ × ℤ)) :
    ∀ (R : List (ℕ × ℤ)) (t : List (ℕ × ℤ)),
      wsum φ (R.foldl (fun t e => shiftAdd (w e.1) e.2 t S) t) =
        wsum φ t + (R.map fun e => (e.2 : ℝ) * wsum (fun k => φ (w e.1 + k)) S).sum
  | [], t => by simp
  | e :: R, t => by
    rw [List.foldl_cons, wsum_foldlW w φ S R, wsum_shiftAdd, List.map_cons, List.sum_cons]
    ring

/-- The keys of the transfer by `gammaB`: a weighted sum of `gammaKeysW w` is the sum over all
label strings of the weight at the key times the product of the entries of `gammaB`. -/
theorem wsum_gammaKeysW (w : ℕ → ℕ) : ∀ (n : ℕ) (f : Fin n → Fin 14) (φ : ℕ → ℝ),
    wsum φ (gammaKeysW w (List.ofFn fun i => (f i : ℕ))) =
      ∑ g : Fin n → Fin 14, φ (weightKey w g) * ∏ i, (gammaB (f i) (g i) : ℝ)
  | 0, f, φ => by simp [gammaKeysW, wsum, weightKey]
  | n + 1, f, φ => by
    rw [List.ofFn_succ, gammaKeysW, wsum_foldlW, wsum, List.map_nil, List.sum_nil, zero_add]
    simp only [wsum_gammaKeysW w n (fun i => f i.succ)]
    rw [sum_gammaRow (f 0) (fun e => ∑ g : Fin n → Fin 14, φ (w e + weightKey w g) *
      ∏ i, (gammaB (f i.succ) (g i) : ℝ))]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 14)
      (fun p => φ (weightKey w (Fin.cons p.1 p.2 : Fin (n + 1) → Fin 14)) *
        ∏ i, (gammaB (f i) ((Fin.cons p.1 p.2 : Fin (n + 1) → Fin 14) i) : ℝ)) _ (fun p => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [weightKey, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

theorem listKeyW_ofFn (w : ℕ → ℕ) {m : ℕ} (f : Fin m → Fin 14) :
    listKeyW w (List.ofFn fun i => (f i : ℕ)) = weightKey w f := by
  simp [listKeyW, weightKey, List.sum_ofFn]

/-- The checker at the list of an even-even label string of length `m` is the identity of the
second-level law times the common denominators. -/
theorem rowOkW_ofFn {w : ℕ → ℕ} {b m : ℕ} (dP dB : ℤ) (t : KeyTree) (f : Fin m → Fin 14)
    (h1 : ∏ i, stateParity (rowState (f i)) = 1) (h2 : ∏ i, stateParity (colState (f i)) = 1)
    (h : rowOkW w b dP dB t (List.ofFn fun i => (f i : ℕ)) = true) :
    ((10125000 ^ m : ℕ) : ℤ) * (baseStab b 14 (weightKey w f) : ℤ) * t.findP (weightKey w f) *
          dB +
        ((1250 ^ m : ℕ) : ℤ) * dP *
          ((gammaKeysW w (List.ofFn fun i => (f i : ℕ))).map fun p => t.findW p.1 * p.2).sum =
      (m.factorial : ℤ) * frameWeight f * dP * dB := by
  have hr : ((List.ofFn fun i => (f i : ℕ)).map rowParityN).prod = 1 := by
    simp [List.prod_ofFn, rowParityN_eq, h1]
  have hc : ((List.ofFn fun i => (f i : ℕ)).map colParityN).prod = 1 := by
    simp [List.prod_ofFn, colParityN_eq, h2]
  simp only [rowOkW, hr, hc, beq_self_eq_true, Bool.and_self, cond_true, beq_iff_eq,
    List.length_ofFn] at h
  rw [listKeyW_ofFn, frameW_ofFn] at h
  exact h

end DepolarizingThreshold
