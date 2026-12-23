import ConwayThrackle.RankParitySum

set_option autoImplicit false

/-!
# The integer lift of the double sum of (K2)

The rank-parity identity reads the double sum of (K2) over `z ∈ S`, `w ∈ S'` modulo 2
(`total_eq_zero`, `total_eq_edges`). Here the same double sum is kept in `ℤ`, with the signs.

Cut along `r = aᵢ`. At a vertex `z` of `Cₙ` the edges are `prv z` (entering `z`) and `z` (leaving
`z`), so every `ε` of (K2) is `+1` and the left-hand side of (K2) at `(r; z, w)` is the sum of the
four signed crossing terms `miZ` (`lhsZ`); its right-hand side is the difference of two arc
indicators (`rhsZ`).

* `total_eq_edges_int`: the double sum `totalZ` of the signed crossing terms over legs at `S` and
  `S'` equals `Σ_{e,f} [e ∥ f] sgn(e, f) · mSZ(e, f) · mTZ(f, e)`, where `mSZ(e, f)` is the number
  of legs of `e` at vertices of `S` met by `f` and `mTZ(f, e)` the number of legs of `f` at vertices
  of `S'` met by `e` (the integer form of `pairA`, with its sign);
* `totalZ_eq_lhs`: `totalZ = Σ_{z ∈ S, w ∈ S'} lhsZ(z, w)` (no condition on the pattern);
* `totalZ_eq_rhs` (under (K)): `totalZ = Σ_{z ∈ S, w ∈ S'} rhsZ(z, w)`;
* `edges_int_eq_rhs` (under (K)): the integer identity `Σ_{e,f} [e ∥ f] sgn(e, f) · mSZ(e, f) ·
  mTZ(f, e) = Σ_{z ∈ S, w ∈ S'} rhsZ(z, w)`, whose reduction modulo 2 is the identity behind
  `rankParity`; in `ℤ` the right-hand side keeps the orders `<ᵣ`.
-/

namespace ConwayThrackle.RankParity

variable {n : ℕ}

/-- The indicator of a proposition in `ℤ`. -/
def indZ (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

theorem indZ_pos {p : Prop} [Decidable p] (h : p) : indZ p = 1 := if_pos h

theorem indZ_neg {p : Prop} [Decidable p] (h : ¬ p) : indZ p = 0 := if_neg h

theorem indZ_and (p q : Prop) [Decidable p] [Decidable q] :
    indZ (p ∧ q) = indZ p * indZ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [indZ, hp, hq]

/-- The signed crossing indicator of a pair of legs: `sgn(e, f)` if `e, f` are independent, `f`
meets the leg of `e` at `z` and `e` meets the leg of `f` at `w`; `0` otherwise. -/
def miZ (P : Pattern n) (r e z f w : Fin n) : ℤ :=
  if Indep e f ∧ MeetsLeg P r e z f ∧ MeetsLeg P r f w e then P.sgn e f else 0

theorem term_one (P : Pattern n) (r z w e f : Fin n) : term P r z w e f 1 1 = miZ P r e z f w := by
  unfold term miZ
  simp

theorem miZ_eq (P : Pattern n) (r e z f w : Fin n) :
    miZ P r e z f w =
      indZ (Indep e f) * P.sgn e f * indZ (MeetsLeg P r e z f) * indZ (MeetsLeg P r f w e) := by
  unfold miZ indZ
  by_cases h1 : Indep e f <;> by_cases h2 : MeetsLeg P r e z f <;>
    by_cases h3 : MeetsLeg P r f w e <;> simp [h1, h2, h3]

/-- The double sum of the signed crossing terms over legs `(e, z)`, `z ∈ S`, and `(f, w)`,
`w ∈ S'`. -/
def totalZ (P : Pattern n) (i j : Fin n) : ℤ :=
  ∑ z : Fin n, ∑ w : Fin n, ∑ e : Fin n, ∑ f : Fin n,
    indZ (inS i j z ∧ Incident e z) * indZ (inT i j w ∧ Incident f w) * miZ P i e z f w

/-- The number of legs of `e` at vertices of `S` met by `f`. -/
def mSZ (P : Pattern n) (i j e f : Fin n) : ℤ :=
  ∑ z : Fin n, indZ (inS i j z ∧ Incident e z) * indZ (MeetsLeg P i e z f)

/-- The number of legs of `f` at vertices of `S'` met by `e`. -/
def mTZ (P : Pattern n) (i j f e : Fin n) : ℤ :=
  ∑ w : Fin n, indZ (inT i j w ∧ Incident f w) * indZ (MeetsLeg P i f w e)

theorem sum4_comm_int (X : Fin n → Fin n → Fin n → Fin n → ℤ) :
    ∑ z : Fin n, ∑ w : Fin n, ∑ e : Fin n, ∑ f : Fin n, X z w e f
      = ∑ e : Fin n, ∑ f : Fin n, ∑ z : Fin n, ∑ w : Fin n, X z w e f := by
  calc ∑ z : Fin n, ∑ w : Fin n, ∑ e : Fin n, ∑ f : Fin n, X z w e f
      = ∑ z : Fin n, ∑ e : Fin n, ∑ w : Fin n, ∑ f : Fin n, X z w e f :=
        Finset.sum_congr rfl (fun z _ => Finset.sum_comm)
    _ = ∑ e : Fin n, ∑ z : Fin n, ∑ w : Fin n, ∑ f : Fin n, X z w e f := Finset.sum_comm
    _ = ∑ e : Fin n, ∑ z : Fin n, ∑ f : Fin n, ∑ w : Fin n, X z w e f :=
        Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun z _ => Finset.sum_comm))
    _ = ∑ e : Fin n, ∑ f : Fin n, ∑ z : Fin n, ∑ w : Fin n, X z w e f :=
        Finset.sum_congr rfl (fun e _ => Finset.sum_comm)

/-- The signed crossing part for one pair of edges (the integer form of `pairA`). -/
theorem pairA_int (P : Pattern n) (i j e f : Fin n) :
    ∑ z : Fin n, ∑ w : Fin n,
      indZ (inS i j z ∧ Incident e z) * indZ (inT i j w ∧ Incident f w) * miZ P i e z f w
      = indZ (Indep e f) * P.sgn e f * mSZ P i j e f * mTZ P i j f e := by
  unfold mSZ mTZ
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [miZ_eq]
  ring

/-- **`total_eq_edges_int`**: the integer double sum over legs at `S` and `S'` is the sum over pairs of
 edges `Σ_{e,f} [e ∥ f] sgn(e, f) mSZ(e, f) mTZ(f, e)`. -/
theorem total_eq_edges_int (P : Pattern n) (i j : Fin n) :
    totalZ P i j =
      ∑ e : Fin n, ∑ f : Fin n, indZ (Indep e f) * P.sgn e f * mSZ P i j e f * mTZ P i j f e := by
  unfold totalZ
  rw [sum4_comm_int]
  exact Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => pairA_int P i j e f))

/-! ## The double sum as a sum of instances of (K2) -/

/-- The edges at `z` are `prv z` and `z` (integer form of `sum_at`). -/
theorem sum_at_int (hn : 2 ≤ n) (z : Fin n) (G : Fin n → ℤ) :
    ∑ e : Fin n, indZ (Incident e z) * G e = G (prv z) + G z := by
  have hne := prv_ne_self hn z
  have : ∀ e : Fin n, indZ (Incident e z) * G e
      = (if e = prv z then G e else 0) + (if e = z then G e else 0) := by
    intro e
    unfold indZ
    rw [if_congr (incident_iff e z) rfl rfl]
    by_cases h1 : e = z
    · subst h1
      simp [hne.symm]
    · by_cases h2 : e = prv z
      · subst h2
        simp [hne]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun e _ => this e), Finset.sum_add_distrib]
  simp

/-- The left-hand side of (K2) at `(r; z, w)` with the edges `prv z, z` at `z` and `prv w, w` at
`w` (all four `ε = +1`), in `ℤ`. -/
def lhsZ (P : Pattern n) (r z w : Fin n) : ℤ :=
  miZ P r (prv z) z (prv w) w + miZ P r (prv z) z w w + miZ P r z z (prv w) w + miZ P r z z w w

/-- The right-hand side of (K2) at `(r; z, w)`, same edges:
`[E(prv w, w) ∈ (E(prv z, z), E(z, z))] - [E(w, w) ∈ (E(prv z, z), E(z, z))]`. -/
def rhsZ (P : Pattern n) (r z w : Fin n) : ℤ :=
  (if between P r (legEnd P r (prv w) w) (legEnd P r (prv z) z) (legEnd P r z z) then 1 else 0)
    - (if between P r (legEnd P r w w) (legEnd P r (prv z) z) (legEnd P r z z) then 1 else 0)

/-- (K2) at `(r; z, w)` in the form `lhsZ = rhsZ`. -/
theorem lhsZ_eq_rhsZ (P : Pattern n) (hK : CondK P) (hn : 3 ≤ n) {r z w : Fin n} (hzw : z ≠ w)
    (hz1 : z ≠ tl r) (hz2 : z ≠ hd r) (hw1 : w ≠ tl r) (hw2 : w ≠ hd r) :
    lhsZ P r z w = rhsZ P r z w := by
  have hpz : Incident (prv z) z := Or.inr (nxt_prv z).symm
  have hpw : Incident (prv w) w := Or.inr (nxt_prv w).symm
  have h := hK r z w hzw hz1 hz2 hw1 hw2 (prv z) z (prv w) w (prv_ne_self (by omega) z) hpz
    (Or.inl rfl) (prv_ne_self (by omega) w) hpw (Or.inl rfl)
  have e1 : ∀ k : Fin n, epsIn (prv k) k = 1 := fun k => by
    unfold epsIn; exact if_pos (show hd (prv k) = k from nxt_prv k)
  have e2 : ∀ k : Fin n, epsOut k k = 1 := fun k => by
    unfold epsOut; exact if_pos (show tl k = k from rfl)
  rw [e1, e1, e2, e2, term_one, term_one, term_one, term_one] at h
  exact h

/-- The integer double sum is the sum of the left-hand sides of (K2) over `z ∈ S`, `w ∈ S'`
(no condition on the pattern). -/
theorem totalZ_eq_lhs (P : Pattern n) (hn : 2 ≤ n) (i j : Fin n) :
    totalZ P i j =
      ∑ z : Fin n, ∑ w : Fin n, indZ (inS i j z) * indZ (inT i j w) * lhsZ P i z w := by
  unfold totalZ
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro w _
  have : ∀ e f : Fin n,
      indZ (inS i j z ∧ Incident e z) * indZ (inT i j w ∧ Incident f w) * miZ P i e z f w
        = indZ (inS i j z) * indZ (inT i j w)
          * (indZ (Incident e z) * (indZ (Incident f w) * miZ P i e z f w)) := by
    intro e f
    rw [indZ_and, indZ_and]
    ring
  simp only [this, ← Finset.mul_sum]
  rw [sum_at_int hn z (fun e => ∑ f : Fin n, indZ (Incident f w) * miZ P i e z f w),
    sum_at_int hn w, sum_at_int hn w]
  unfold lhsZ
  ring

/-- Under (K), the integer double sum is the sum of the right-hand sides of (K2) over `z ∈ S`,
`w ∈ S'`. -/
theorem totalZ_eq_rhs (P : Pattern n) (hK : CondK P) (hn : 5 ≤ n) {i j : Fin n} (hij : i < j) :
    totalZ P i j =
      ∑ z : Fin n, ∑ w : Fin n, indZ (inS i j z) * indZ (inT i j w) * rhsZ P i z w := by
  have hy := hd_val_of_lt hij
  rw [totalZ_eq_lhs P (by omega)]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro w _
  by_cases hz : inS i j z
  · by_cases hw : inT i j w
    · unfold inS at hz
      unfold inT at hw
      have hzw : z ≠ w := fun h => by rw [h] at hz; omega
      have hz1 : z ≠ tl i := fun h => by rw [h] at hz; simp only [tl] at hz; omega
      have hz2 : z ≠ hd i := fun h => by rw [h] at hz; omega
      have hw1 : w ≠ tl i := fun h => by rw [h] at hw; simp only [tl] at hw; omega
      have hw2 : w ≠ hd i := fun h => by rw [h] at hw; omega
      rw [lhsZ_eq_rhsZ P hK (by omega) hzw hz1 hz2 hw1 hw2]
    · rw [indZ_neg hw, mul_zero, zero_mul, zero_mul]
  · rw [indZ_neg hz, zero_mul, zero_mul, zero_mul]

theorem edges_int_eq_rhs (P : Pattern n) (hK : CondK P) (hn : 5 ≤ n) {i j : Fin n} (hij : i < j) :
    ∑ e : Fin n, ∑ f : Fin n, indZ (Indep e f) * P.sgn e f * mSZ P i j e f * mTZ P i j f e
      = ∑ z : Fin n, ∑ w : Fin n, indZ (inS i j z) * indZ (inT i j w) * rhsZ P i z w := by
  rw [← total_eq_edges_int, totalZ_eq_rhs P hK hn hij]

end ConwayThrackle.RankParity
