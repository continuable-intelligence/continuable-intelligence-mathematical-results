import ConwayThrackle.GenPattern

set_option autoImplicit false

/-!
# Alternating end sums

Cut along an edge `r`. For a family `a : Fin n → E` of edges and an edge `f` independent of `r`, the
two copies `.left (a k)`, `.right (a k)` of the leg ends of `a k` are compared with one leg end of
`f` in the linear reading `prec` of the cyclic order of leg ends (Definition 2.4):

* against the left end of `f` the summand is `[a k <ᵣ f]` for every `k` (`alt_end_sum_left`; no
  hypothesis on `n` is needed, the right copy never precedes a left end);
* against the right end of `f` the summand is `2 - [a k <ᵣ f]` when `a k` and `f` are different and
  independent of `r`, so with the weights `(-1)^k` and `n` even the constant drops out
  (`alt_end_sum_right`).

With `α_A(f) := Σ_k (-1)^k [a k <ᵣ f]` the two sums are `α_A(f)` and `-α_A(f)`.
-/

namespace ConwayThrackle.Gen

variable {V E : Type} {G : DGraph V E}

/-- The weighted sum of the signs `(-1)^k` over `Fin n` vanishes for even `n`. -/
theorem sum_neg_one_pow_of_even {n : ℕ} (hn : Even n) :
    ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i) n, neg_one_geom_sum, if_pos hn]

/-- **Alternating end sum, left end**: against a left end of `f` the right copy of every leg end never
 precedes, the left copy precedes iff `a k <ᵣ f`. Holds for every `n`. -/
theorem alt_end_sum_left (P : Pattern G) (r f : E) {n : ℕ} (a : Fin n → E) :
    ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) *
        ((if prec P r (.left (a k)) (.left f) then 1 else 0) +
         (if prec P r (.right (a k)) (.left f) then 1 else 0)) =
      ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) * (if P.lt r (a k) f then 1 else 0) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : prec P r (.right (a k)) (.left f) = false := rfl
  have h1 : prec P r (.left (a k)) (.left f) = P.lt r (a k) f := rfl
  rw [h0, h1]
  simp

/-- One summand against a right end: `[.left a ≺ .right f] + [.right a ≺ .right f] = 2 - [a <ᵣ f]`
for different edges `a, f` independent of `r`. -/
theorem end_right_term (P : Pattern G) {r a f : E} (ha : G.Indep r a) (hf : G.Indep r f)
    (hne : a ≠ f) :
    ((if prec P r (.left a) (.right f) then 1 else 0) +
        (if prec P r (.right a) (.right f) then 1 else 0) : ℤ) =
      2 - (if P.lt r a f then 1 else 0) := by
  have hl : prec P r (.left a) (.right f) = true := rfl
  have hr : prec P r (.right a) (.right f) = P.lt r f a := rfl
  rw [hl, hr]
  rcases P.lt_total r a f ha hf hne with h | h
  · have h' : P.lt r f a = false := by
      cases h2 : P.lt r f a
      · rfl
      · have := P.lt_trans _ _ _ _ h h2
        rw [P.lt_irrefl] at this
        exact absurd this Bool.false_ne_true
    simp [h, h']
  · have h' : P.lt r a f = false := by
      cases h2 : P.lt r a f
      · rfl
      · have := P.lt_trans _ _ _ _ h h2
        rw [P.lt_irrefl] at this
        exact absurd this Bool.false_ne_true
    simp [h, h']

/-- **Alternating end sum, right end**: for even `n`, a family `a` of edges independent of `r` and an
 edge `f` independent of `r` and different from every `a k`, the alternating sum against the right
 end of `f` is `-α_A(f)`. -/
theorem alt_end_sum_right (P : Pattern G) (r f : E) {n : ℕ} (hn : Even n) (a : Fin n → E)
    (ha : ∀ k, G.Indep r (a k)) (hf : G.Indep r f) (hne : ∀ k, a k ≠ f) :
    ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) *
        ((if prec P r (.left (a k)) (.right f) then 1 else 0) +
         (if prec P r (.right (a k)) (.right f) then 1 else 0)) =
      - ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) * (if P.lt r (a k) f then 1 else 0) := by
  have h1 : ∀ k : Fin n, (-1 : ℤ) ^ (k : ℕ) *
        ((if prec P r (.left (a k)) (.right f) then 1 else 0) +
         (if prec P r (.right (a k)) (.right f) then 1 else 0)) =
      2 * (-1 : ℤ) ^ (k : ℕ) - (-1 : ℤ) ^ (k : ℕ) * (if P.lt r (a k) f then 1 else 0) := by
    intro k
    rw [end_right_term P (ha k) hf (hne k)]
    ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_neg_one_pow_of_even hn]
  ring

end ConwayThrackle.Gen
