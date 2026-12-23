import ConwayThrackle.GenAltSum
import ConwayThrackle.GenFour
import ConwayThrackle.GenRegime

set_option autoImplicit false

/-!
# The right-hand side of (K2) summed with the character of an even cycle

Cut along an edge `r`. The arc indicator in `ℤ` (`between_int`, the integer form of `between_bz`):
for pairwise different valid leg ends `X, P₁, P₂`, `[X ∈ (P₁, P₂)] = [P₁ ≺ X] - [P₂ ≺ X] + [P₂ ≺
P₁]`.

For a directed cycle `A` of even length `n ≥ 3` whose edges are all independent of `r`, the chord at
`a_k = A.v k` has the ends `P1_k = E(A_{k-1}, a_k)` (head leg) and `P2_k = E(A_k, a_k)` (tail leg).
With `α_A(f) := Σ_k (-1)^k [A_k <ᵣ f]` (`altRank`) and the side weight `sideAlt` of a leg end
(`α_A(f)` on the left end of `f`, `-α_A(f)` on the right end, `0` at a corner), for a vertex `w` off
`r` and edges `f₁, f₂` at `w` different from every `A_k` (`alt_rhs`): `Σ_k (-1)^k ([Q₁ ∈ (P1_k,
P2_k)] - [Q₂ ∈ (P1_k, P2_k)]) = -sideAlt(Q₁) + sideAlt(Q₂)`, `Qᵢ = E(fᵢ, w)`.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv nxt_val nxt_prv)

variable {V E : Type} {G : DGraph V E}

/-! ## The arc indicator in `ℤ` -/

/-- For different valid leg ends, `[X ≺ Y]` is the negation of `[Y ≺ X]`. -/
theorem prec_flip (P : Pattern G) (r : E) {X Y : LegEnd E} (hX : Valid G r X)
    (hY : Valid G r Y) (hXY : X ≠ Y) : prec P r X Y = !prec P r Y X := by
  rcases prec_total P r hX hY hXY with h | h
  · rw [h, prec_asymm P r h]; rfl
  · rw [h, prec_asymm P r h]; rfl

/-- **The arc indicator in `ℤ`** (the integer form of `between_bz`). For pairwise different
valid leg ends `X, P₁, P₂`: `[X ∈ (P₁, P₂)] = [P₁ ≺ X] - [P₂ ≺ X] + [P₂ ≺ P₁]`. -/
theorem between_int (P : Pattern G) (r : E) {X P₁ P₂ : LegEnd E} (hX : Valid G r X)
    (h₁ : Valid G r P₁) (h₂ : Valid G r P₂) (hX2 : X ≠ P₂) (h12 : P₁ ≠ P₂) :
    (if between P r X P₁ P₂ then 1 else 0 : ℤ) =
      (if prec P r P₁ X then 1 else 0) - (if prec P r P₂ X then 1 else 0)
        + (if prec P r P₂ P₁ then 1 else 0) := by
  unfold between
  rw [prec_flip P r hX h₂ hX2]
  cases h12' : prec P r P₁ P₂
  · have h21 : prec P r P₂ P₁ = true :=
      (prec_total P r h₁ h₂ h12).resolve_left (by rw [h12']; exact Bool.false_ne_true)
    have imp : prec P r P₁ X = true → prec P r P₂ X = true := fun ha => prec_trans P r h21 ha
    rw [h21]
    cases ha : prec P r P₁ X <;> cases hb : prec P r P₂ X
    · simp
    · simp
    · exact absurd (imp ha) (by rw [hb]; exact Bool.false_ne_true)
    · simp
  · have h21 : prec P r P₂ P₁ = false := prec_asymm P r h12'
    have imp : prec P r P₂ X = true → prec P r P₁ X = true := fun hb => prec_trans P r h12' hb
    rw [h21]
    cases ha : prec P r P₁ X <;> cases hb : prec P r P₂ X
    · simp
    · exact absurd (imp hb) (by rw [ha]; exact Bool.false_ne_true)
    · simp
    · simp

/-! ## The alternating rank and the side weight -/

/-- `α_A(f) = Σ_k (-1)^k [a k <ᵣ f]`: the alternating rank of `f` among the crossings of
the family `a` on `r`. -/
def altRank (P : Pattern G) (r : E) {n : ℕ} (a : Fin n → E) (f : E) : ℤ :=
  ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) * (if P.lt r (a k) f then 1 else 0)

/-- The side weight `s(Q) α_A(Q)` of a leg end: `α_A(f)` on the left end of `f`, `-α_A(f)` on the
right end, `0` at a corner. -/
def sideAlt (P : Pattern G) (r : E) {n : ℕ} (a : Fin n → E) : LegEnd E → ℤ
  | .left f => altRank P r a f
  | .right f => - altRank P r a f
  | .cornerY _ => 0
  | .cornerX _ => 0

/-- The two copies of every leg end of an even family, against one valid leg end `Q` whose
edge is not in the family: `Σ_k (-1)^k ([.left (a k) ≺ Q] + [.right (a k) ≺ Q]) = sideAlt(Q)`. -/
theorem alt_pair_sum (P : Pattern G) (r : E) {n : ℕ} (hn : Even n) (a : Fin n → E)
    (ha : ∀ k, G.Indep r (a k)) {Q : LegEnd E} (hQ : Valid G r Q) (hne : ∀ k, a k ≠ lab Q) :
    ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) *
        ((if prec P r (.left (a k)) Q then 1 else 0) +
         (if prec P r (.right (a k)) Q then 1 else 0)) = sideAlt P r a Q := by
  cases Q with
  | left f => exact alt_end_sum_left P r f a
  | right f => exact alt_end_sum_right P r f hn a ha hQ hne
  | cornerY f =>
    have h : ∀ k : Fin n, (-1 : ℤ) ^ (k : ℕ) *
        ((if prec P r (.left (a k)) (.cornerY f) then 1 else 0) +
         (if prec P r (.right (a k)) (.cornerY f) then 1 else 0)) = (-1 : ℤ) ^ (k : ℕ) := by
      intro k
      have h0 : prec P r (.left (a k)) (.cornerY f) = true := rfl
      have h1 : prec P r (.right (a k)) (.cornerY f) = false := rfl
      rw [h0, h1]; simp
    rw [Finset.sum_congr rfl fun k _ => h k, sum_neg_one_pow_of_even hn]
    rfl
  | cornerX f =>
    have h : ∀ k : Fin n, (-1 : ℤ) ^ (k : ℕ) *
        ((if prec P r (.left (a k)) (.cornerX f) then 1 else 0) +
         (if prec P r (.right (a k)) (.cornerX f) then 1 else 0)) = 2 * (-1 : ℤ) ^ (k : ℕ) := by
      intro k
      have h0 : prec P r (.left (a k)) (.cornerX f) = true := rfl
      have h1 : prec P r (.right (a k)) (.cornerX f) = true := rfl
      rw [h0, h1]; norm_num; ring
    rw [Finset.sum_congr rfl fun k _ => h k, ← Finset.mul_sum, sum_neg_one_pow_of_even hn]
    rfl

/-- The weight `(-1)^k` changes sign under the successor of `Fin n` when `n` is even. -/
theorem neg_one_pow_nxt {n : ℕ} (hn : Even n) (j : Fin n) :
    (-1 : ℤ) ^ ((nxt j : Fin n) : ℕ) = - (-1 : ℤ) ^ (j : ℕ) := by
  rw [nxt_val]
  split_ifs with h
  · have hj : (j : ℕ) = n - 1 := by omega
    have hn1 : 1 ≤ n := by omega
    rw [hj, pow_zero]
    obtain ⟨m, hm⟩ := hn
    have : n - 1 = 2 * m - 1 := by omega
    rw [this]
    have hm1 : 1 ≤ m := by omega
    have : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    rw [this, pow_succ, pow_mul]
    norm_num
  · rw [pow_succ]; ring

section Dec

variable [DecidableEq V] [DecidableEq E]

/-- `D(Q) = Σ_k (-1)^k ([P1_k ≺ Q] - [P2_k ≺ Q]) = -sideAlt(Q)` for the chords of an even directed
cycle independent of `r` and a valid leg end `Q` whose edge is not on the cycle. -/
theorem chord_prec_sum (P : Pattern G) {n : ℕ} (hn : Even n) (A : GCycle G n) (hA : Directed A)
    {r : E} (hAr : ∀ k, G.Indep r (A.a k)) {Q : LegEnd E} (hQ : Valid G r Q)
    (hne : ∀ k, A.a k ≠ lab Q) :
    ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) *
        ((if prec P r (legEnd P r (A.a (prv k)) (A.v k)) Q then 1 else 0) -
         (if prec P r (legEnd P r (A.a k) (A.v k)) Q then 1 else 0)) =
      - sideAlt P r A.a Q := by
  -- the head legs, re-indexed by the successor
  have hre : ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) *
        (if prec P r (legEnd P r (A.a (prv k)) (A.v k)) Q then 1 else 0) =
      - ∑ j : Fin n, (-1 : ℤ) ^ (j : ℕ) *
        (if prec P r (legEnd P r (A.a j) (A.v (nxt j))) Q then 1 else 0) := by
    rw [← (nxt_bijective (p := n)).sum_comp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [prv_nxt, neg_one_pow_nxt hn]
    ring
  -- the two legs of `A_j` are its two copies
  have hpair : ∀ j : Fin n,
      (if prec P r (legEnd P r (A.a j) (A.v (nxt j))) Q then 1 else 0 : ℤ) +
        (if prec P r (legEnd P r (A.a j) (A.v j)) Q then 1 else 0) =
      (if prec P r (.left (A.a j)) Q then 1 else 0) +
        (if prec P r (.right (A.a j)) Q then 1 else 0) := by
    intro j
    obtain ⟨ht, hh⟩ := hA j
    rcases legEnd_sides P (indep_comm.mp (hAr j)) (Or.inl ⟨ht.symm, hh.symm⟩) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; ring
    · rw [h1, h2]
  have htot := alt_pair_sum P r hn A.a hAr hQ hne
  have hsum : ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) *
        ((if prec P r (.left (A.a k)) Q then 1 else 0) +
         (if prec P r (.right (A.a k)) Q then 1 else 0)) =
      ∑ j : Fin n, (-1 : ℤ) ^ (j : ℕ) *
          (if prec P r (legEnd P r (A.a j) (A.v (nxt j))) Q then 1 else 0) +
        ∑ j : Fin n, (-1 : ℤ) ^ (j : ℕ) *
          (if prec P r (legEnd P r (A.a j) (A.v j)) Q then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hpair j]
    ring
  rw [Finset.sum_congr rfl fun k _ => mul_sub _ _ _, Finset.sum_sub_distrib, hre, ← htot, hsum]
  ring

theorem alt_rhs (P : Pattern G) {n : ℕ} (hn : Even n) (h3 : 3 ≤ n) (A : GCycle G n)
    (hA : Directed A) {r : E} (hAr : ∀ k, G.Indep r (A.a k)) {w : V} (hw : Off G r w)
    {f₁ f₂ : E} (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w) (hA₁ : ∀ k, A.a k ≠ f₁)
    (hA₂ : ∀ k, A.a k ≠ f₂) :
    ∑ k : Fin n, (-1 : ℤ) ^ (k : ℕ) *
        ((if between P r (legEnd P r f₁ w) (legEnd P r (A.a (prv k)) (A.v k))
            (legEnd P r (A.a k) (A.v k)) then 1 else 0) -
         (if between P r (legEnd P r f₂ w) (legEnd P r (A.a (prv k)) (A.v k))
            (legEnd P r (A.a k) (A.v k)) then 1 else 0)) =
      - sideAlt P r A.a (legEnd P r f₁ w) + sideAlt P r A.a (legEnd P r f₂ w) := by
  have hoff : ∀ k, Off G r (A.v k) := by
    intro k
    obtain ⟨ht, -⟩ := hA k
    obtain ⟨-, h1, -, h3', -⟩ := hAr k
    exact ⟨fun h => h1 (h.symm.trans ht.symm), fun h => h3' (h.symm.trans ht.symm)⟩
  have v1 : ∀ k, Valid G r (legEnd P r (A.a (prv k)) (A.v k)) :=
    fun k => legEnd_valid P (A.inc_prv k) (hoff k)
  have v2 : ∀ k, Valid G r (legEnd P r (A.a k) (A.v k)) :=
    fun k => legEnd_valid P (A.inc_v k) (hoff k)
  have n12 : ∀ k, legEnd P r (A.a (prv k)) (A.v k) ≠ legEnd P r (A.a k) (A.v k) :=
    fun k => legEnd_ne_lab P (A.a_prv_ne h3 k)
  have step : ∀ {f : E}, G.Incident f w → (∀ k, A.a k ≠ f) → ∀ k : Fin n,
      (if between P r (legEnd P r f w) (legEnd P r (A.a (prv k)) (A.v k))
          (legEnd P r (A.a k) (A.v k)) then 1 else 0 : ℤ) =
        (if prec P r (legEnd P r (A.a (prv k)) (A.v k)) (legEnd P r f w) then 1 else 0)
          - (if prec P r (legEnd P r (A.a k) (A.v k)) (legEnd P r f w) then 1 else 0)
          + (if prec P r (legEnd P r (A.a k) (A.v k)) (legEnd P r (A.a (prv k)) (A.v k))
              then 1 else 0) := by
    intro f hf hAf k
    exact between_int P r (legEnd_valid P hf hw) (v1 k) (v2 k)
      (legEnd_ne_lab P (Ne.symm (hAf k))) (n12 k)
  have lab₁ : ∀ k, A.a k ≠ lab (legEnd P r f₁ w) := by
    intro k; rw [lab_legEnd]; exact hA₁ k
  have lab₂ : ∀ k, A.a k ≠ lab (legEnd P r f₂ w) := by
    intro k; rw [lab_legEnd]; exact hA₂ k
  have D₁ := chord_prec_sum P hn A hA hAr (legEnd_valid P hf₁ hw) lab₁
  have D₂ := chord_prec_sum P hn A hA hAr (legEnd_valid P hf₂ hw) lab₂
  rw [← neg_neg (sideAlt P r A.a (legEnd P r f₂ w)), ← D₁, ← D₂, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [step hf₁ hA₁ k, step hf₂ hA₂ k]
  ring

end Dec

end ConwayThrackle.Gen
