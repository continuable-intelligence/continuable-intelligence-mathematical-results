import CayleyPGroupTimesTwo.RungUTurn

set_option autoImplicit false

/-!
# The snake path of a quotient along row labels

Let `N ≤ M` be normal subgroups of `P` and `F 0, …, F (α - 2)` a word of `P × ℤ₂` whose
prefix products have first coordinates in pairwise distinct cosets of `M` (a Hamiltonian path
of `P / M`). The snake word `rowSnakeWord R F β` reads row `q` with the label `R q`
(`β - 1` times) and then the junction label `F q`. When every `(R q).1` lies in `M` and its
powers `0, …, β - 1` lie in distinct cosets of `N`, the prefix products of the snake word have
first coordinates in pairwise distinct cosets of `N` for indices below `α β`
(`rowSnake_dist`): a Hamiltonian path of `P / N` when `|P| = α β |N|`. The entry of row `q`
lies in the coset of the `q`-th vertex of the path of `P / M` (`rowSnake_mem_coset`).

When the last two rows are read by mutually inverse labels, the junction between them is a
U-turn, and `hasHamiltonianCycle_of_uturn` (file `RungUTurn.lean`) gives
`hasHamiltonianCycle_of_snake_rows`: four crossing edges, at the entry `u` of the last row, at its
end
`u (R (α - 1)).1 ^ (β - 1)`, at the end of the row before it and at `1`.
`hasHamiltonianCycle_of_snake` is the case of one label `E` read backwards in every row but
the last. Uniform in `p`, `P`, `N`, `M`, `α`, `β` and the words; no `decide`, no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph
open scoped commutatorElement

/-- The snake word with rows of length `β`: inside row `q` the label `R q`, at the end of row
`q` the junction label `F q`. -/
def rowSnakeWord {G : Type} (R F : ℕ → G) (β k : ℕ) : G :=
  if k % β + 1 = β then F (k / β) else R (k / β)

theorem rowSnake_div_mod {β q r : ℕ} (hr : r < β) :
    (q * β + r) / β = q ∧ (q * β + r) % β = r := by
  have hβ : 0 < β := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right r q hβ, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem rowSnakeWord_row {G : Type} (R F : ℕ → G) {β q r : ℕ} (hr : r + 1 < β) :
    rowSnakeWord R F β (q * β + r) = R q := by
  obtain ⟨h1, h2⟩ := rowSnake_div_mod (q := q) (show r < β by omega)
  rw [rowSnakeWord, h1, h2, if_neg (by omega)]

theorem rowSnakeWord_join {G : Type} (R F : ℕ → G) {β : ℕ} (hβ : 1 ≤ β) (q : ℕ) :
    rowSnakeWord R F β (q * β + (β - 1)) = F q := by
  obtain ⟨h1, h2⟩ := rowSnake_div_mod (q := q) (show β - 1 < β by omega)
  rw [rowSnakeWord, h1, h2, if_pos (by omega)]

/-- Inside a row the prefix products advance by powers of the row label. -/
theorem rowSnake_walkProd_row {G : Type} [Monoid G] (R F : ℕ → G) {β : ℕ} (q : ℕ) :
    ∀ r, r + 1 ≤ β →
      walkProd (rowSnakeWord R F β) (q * β + r) =
        walkProd (rowSnakeWord R F β) (q * β) * R q ^ r := by
  intro r
  induction r with
  | zero => intro _; rw [Nat.add_zero, pow_zero, mul_one]
  | succ r ih =>
    intro hr
    rw [← Nat.add_assoc, walkProd_succ, ih (by omega), rowSnakeWord_row R F (by omega), pow_succ,
      mul_assoc]

/-- From the entry of row `q` to the entry of row `q + 1`. -/
theorem rowSnake_walkProd_next {G : Type} [Monoid G] (R F : ℕ → G) {β : ℕ} (hβ : 1 ≤ β) (q : ℕ) :
    walkProd (rowSnakeWord R F β) ((q + 1) * β) =
      walkProd (rowSnakeWord R F β) (q * β) * R q ^ (β - 1) * F q := by
  have h : (q + 1) * β = q * β + (β - 1) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
  rw [h, walkProd_succ, rowSnake_walkProd_row R F q (β - 1) (by omega), rowSnakeWord_join R F hβ]

/-- **The entry of row `q` lies over the `q`-th vertex of the path of `P / M`.** -/
theorem rowSnake_mem_coset {P : Type} [Group P] (M : Subgroup P) [hM : M.Normal]
    (R F : ℕ → P × C2) {β : ℕ} (hβ : 1 ≤ β) (hRM : ∀ q, (R q).1 ∈ M) (q : ℕ) :
    (walkProd (rowSnakeWord R F β) (q * β)).1 * ((walkProd F q).1)⁻¹ ∈ M := by
  have key : ∀ u A f w : P, u * A * f * (w * f)⁻¹ = (u * A * u⁻¹) * (u * w⁻¹) := by
    intros; group
  induction q with
  | zero => simp
  | succ q ih =>
    rw [rowSnake_walkProd_next R F hβ q, walkProd_succ]
    simp only [Prod.fst_mul, Prod.pow_fst]
    rw [key]
    exact M.mul_mem (hM.conj_mem _ (M.pow_mem (hRM q) _) _) ih

/-- **The snake word is a Hamiltonian path of `P / N`.** If the row labels lie in `M` and their
powers `0, …, β - 1` lie in distinct cosets of `N`, and the junction word is a path of `P / M`
with `α` vertices, then the prefix products of the snake word have first coordinates in pairwise
distinct cosets of `N` for indices below `α β`. -/
theorem rowSnake_dist {P : Type} [Group P] (N M : Subgroup P) [hN : N.Normal] [hM : M.Normal]
    (hNM : N ≤ M) (R F : ℕ → P × C2) {α β : ℕ} (hβ : 1 ≤ β) (hRM : ∀ q, (R q).1 ∈ M)
    (hR : ∀ q r r', r < β → r' < β → (R q).1 ^ r * ((R q).1 ^ r')⁻¹ ∈ N → r = r')
    (hF : ∀ i j, i < α → j < α → (walkProd F i).1 * ((walkProd F j).1)⁻¹ ∈ M → i = j)
    (k k' : ℕ) (hk : k < α * β) (hk' : k' < α * β)
    (hmem : (walkProd (rowSnakeWord R F β) k).1 * ((walkProd (rowSnakeWord R F β) k').1)⁻¹ ∈ N) :
    k = k' := by
  have hβ0 : 0 < β := by omega
  obtain ⟨q, r, rfl, hr, hq⟩ : ∃ q r, k = q * β + r ∧ r < β ∧ q < α :=
    ⟨k / β, k % β, (Nat.div_add_mod' k β).symm, Nat.mod_lt _ hβ0,
      (Nat.div_lt_iff_lt_mul hβ0).2 hk⟩
  obtain ⟨q', r', rfl, hr', hq'⟩ : ∃ q r, k' = q * β + r ∧ r < β ∧ q < α :=
    ⟨k' / β, k' % β, (Nat.div_add_mod' k' β).symm, Nat.mod_lt _ hβ0,
      (Nat.div_lt_iff_lt_mul hβ0).2 hk'⟩
  rw [rowSnake_walkProd_row R F q r (by omega), rowSnake_walkProd_row R F q' r' (by omega)] at hmem
  simp only [Prod.fst_mul, Prod.pow_fst] at hmem
  have hc := rowSnake_mem_coset M R F hβ hRM q
  have hc' := rowSnake_mem_coset M R F hβ hRM q'
  have key : ∀ u u' w w' A B : P, w * w'⁻¹ =
      (u * w⁻¹)⁻¹ * ((u * A) * (u' * B)⁻¹) * (u' * (B * A⁻¹) * u'⁻¹) * (u' * w'⁻¹) := by
    intros; group
  have hqq : q = q' := by
    apply hF q q' hq hq'
    rw [key (walkProd (rowSnakeWord R F β) (q * β)).1 (walkProd (rowSnakeWord R F β) (q' * β)).1 _ _
      ((R q).1 ^ r) ((R q').1 ^ r')]
    refine M.mul_mem (M.mul_mem (M.mul_mem (M.inv_mem hc) (hNM hmem))
      (hM.conj_mem _ ?_ _)) hc'
    exact M.mul_mem (M.pow_mem (hRM q') _) (M.inv_mem (M.pow_mem (hRM q) _))
  subst hqq
  have h2 : (R q).1 ^ r * ((R q).1 ^ r')⁻¹ ∈ N := by
    have h3 := hN.conj_mem _ hmem ((walkProd (rowSnakeWord R F β) (q * β)).1)⁻¹
    have key2 : ∀ u A B : P, u⁻¹ * (u * A * (u * B)⁻¹) * u⁻¹⁻¹ = A * B⁻¹ := by
      intros; group
    rwa [key2] at h3
  rw [hR q r r' hr hr' h2]

/-- **Lemma (snake path with a U-turn at the last junction).** Let `p` be an odd prime,
`P` a finite `p`-group, `N ≤ M` normal subgroups with `N` commutative and `P' ≤ N`, `x ∈ N`
with `(x, ζ) ∈ S`. Let the rows be read by labels `R q ∈ S ∪ S⁻¹` with `(R q).1 ∈ M` whose powers
`0, …, β - 1` lie in distinct cosets of `N` (`β ≥ 2`), the last two rows by mutually inverse
labels, and let the junction labels `F 0, …, F (α - 2) ∈ S ∪ S⁻¹` form a path of `P / M` through
`α ≥ 2` cosets, `|P| = α β |N|`. If for every `u` over the last vertex of the path of `P / M`
the element `x` and its conjugates by `u (R (α - 1)).1 ^ (β - 1)` and by `u` generate a subgroup
containing `N`, then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_snake_rows {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (N M : Subgroup P) [hNn : N.Normal] [hMn : M.Normal]
    (hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hxN : x ∈ N) (hNM : N ≤ M)
    (hP'N : commutator P ≤ N) (R F : ℕ → P × C2) {α β : ℕ} (hα : 2 ≤ α) (hβ : 2 ≤ β)
    (hcard : Nat.card P = (α * β) * Nat.card N)
    (hRS : ∀ q, R q ∈ S ∨ (R q)⁻¹ ∈ S) (hRM : ∀ q, (R q).1 ∈ M)
    (hR : ∀ q r r', r < β → r' < β → (R q).1 ^ r * ((R q).1 ^ r')⁻¹ ∈ N → r = r')
    (hturn : R (α - 1) = (R (α - 2))⁻¹)
    (hF : ∀ j, j + 1 < α → F j ∈ S ∨ (F j)⁻¹ ∈ S)
    (hFd : ∀ i j, i < α → j < α → (walkProd F i).1 * ((walkProd F j).1)⁻¹ ∈ M → i = j)
    (hgen : ∀ u : P, u * ((walkProd F (α - 1)).1)⁻¹ ∈ M →
      N ≤ Subgroup.closure {x,
        (u * (R (α - 1)).1 ^ (β - 1)) * x * (u * (R (α - 1)).1 ^ (β - 1))⁻¹, u * x * u⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨a, rfl⟩ : ∃ a, α = a + 2 := ⟨α - 2, by omega⟩
  have e1 : a + 2 - 1 = a + 1 := by omega
  have e2 : a + 2 - 2 = a := by omega
  rw [e1, e2] at hturn
  rw [e1] at hgen
  have hβ1 : 1 ≤ β := by omega
  have hm : (a + 1) * β = a * β + β := by ring
  have hn : (a + 2) * β = a * β + β + β := by ring
  have hcomm : ∀ A B : P × C2, (A * B * A⁻¹ * B⁻¹).1 ∈ N := by
    intro A B
    apply hP'N
    have h : (A * B * A⁻¹ * B⁻¹).1 = ⁅A.1, B.1⁆ := by
      simp only [Prod.fst_mul, Prod.fst_inv, commutatorElement_def]
    rw [h, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hlast : (a + 2) * β - 1 = (a + 1) * β + (β - 1) := by rw [hn, hm]; omega
  have hturn2 : a * β + (β - 2) + 2 = (a + 1) * β + 0 := by rw [hm]; omega
  refine hasHamiltonianCycle_of_uturn hp2 hP S x hx N hNn hNc hxN hcard (rowSnakeWord R F β)
    ?_ ?_ (i := a * β + (β - 2)) (by rw [hn]; omega) ?_ (hcomm _ _) ?_
  · intro j hj
    have hβ0 : 0 < β := by omega
    obtain ⟨q, r, rfl, hr⟩ : ∃ q r, j = q * β + r ∧ r < β :=
      ⟨j / β, j % β, (Nat.div_add_mod' j β).symm, Nat.mod_lt _ hβ0⟩
    by_cases hrr : r + 1 < β
    · rw [rowSnakeWord_row R F hrr]
      exact hRS q
    · have hr1 : r = β - 1 := by omega
      subst hr1
      rw [rowSnakeWord_join R F hβ1]
      apply hF
      have h1 : (q + 1) * β < (a + 2) * β := by
        have : (q + 1) * β = q * β + (β - 1) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
  · intro i j hi hj hmem
    exact rowSnake_dist N M hNM R F hβ1 hRM hR hFd i j hi hj hmem
  · rw [hturn2, rowSnakeWord_row R F (q := a + 1) (show 0 + 1 < β by omega),
      rowSnakeWord_row R F (q := a) (show β - 2 + 1 < β by omega), hturn]
  · have hu := rowSnake_mem_coset M R F hβ1 hRM (a + 1)
    refine (hgen _ hu).trans (Subgroup.closure_mono ?_)
    rw [hlast, hturn2, Nat.add_zero, rowSnake_walkProd_row R F (a + 1) (β - 1) (by omega)]
    simp only [Prod.fst_mul, Prod.pow_fst]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-- **Lemma for one label.** The snake of `hasHamiltonianCycle_of_snake_rows` whose rows
are read by `E⁻¹` except the last, read by `E`; the case values are taken at the entry `u` of
the last row and at its end `u E.1 ^ (β - 1)`. -/
theorem hasHamiltonianCycle_of_snake {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (N M : Subgroup P) [hNn : N.Normal] [hMn : M.Normal]
    (hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hxN : x ∈ N) (hNM : N ≤ M)
    (hP'N : commutator P ≤ N) (E : P × C2) (hE : E ∈ S ∨ E⁻¹ ∈ S) (hEM : E.1 ∈ M)
    (F : ℕ → P × C2) {α β : ℕ} (hα : 2 ≤ α) (hβ : 2 ≤ β)
    (hcard : Nat.card P = (α * β) * Nat.card N)
    (hR : ∀ r r', r < β → r' < β → E.1 ^ r * (E.1 ^ r')⁻¹ ∈ N → r = r')
    (hF : ∀ j, j + 1 < α → F j ∈ S ∨ (F j)⁻¹ ∈ S)
    (hFd : ∀ i j, i < α → j < α → (walkProd F i).1 * ((walkProd F j).1)⁻¹ ∈ M → i = j)
    (hgen : ∀ u : P, u * ((walkProd F (α - 1)).1)⁻¹ ∈ M →
      N ≤ Subgroup.closure {x, (u * E.1 ^ (β - 1)) * x * (u * E.1 ^ (β - 1))⁻¹,
        u * x * u⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  refine hasHamiltonianCycle_of_snake_rows hp2 hP S x hx N M hNc hxN hNM hP'N
    (fun q => if q + 1 = α then E else E⁻¹) F hα hβ hcard ?_ ?_ ?_ ?_ hF hFd ?_
  · intro q
    split_ifs
    · exact hE
    · rcases hE with h | h
      · exact Or.inr (by rwa [inv_inv])
      · exact Or.inl h
  · intro q
    split_ifs
    · exact hEM
    · rw [Prod.fst_inv]
      exact M.inv_mem hEM
  · intro q r r' hr hr' h
    split_ifs at h
    · exact hR r r' hr hr' h
    · rw [Prod.fst_inv, inv_pow, inv_pow, inv_inv] at h
      have hc : (E.1 ^ r)⁻¹ * E.1 ^ r' = E.1 ^ r' * (E.1 ^ r)⁻¹ :=
        ((Commute.refl E.1).pow_pow r r').inv_left.eq
      rw [hc] at h
      exact (hR r' r hr' hr h).symm
  · rw [if_pos (by omega), if_neg (by omega), inv_inv]
  · intro u hu
    rw [if_pos (show α - 1 + 1 = α by omega)]
    exact hgen u hu

end CayleyPGroupTimesTwo
