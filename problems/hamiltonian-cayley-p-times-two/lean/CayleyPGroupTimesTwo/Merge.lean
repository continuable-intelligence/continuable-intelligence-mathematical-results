import CayleyPGroupTimesTwo.SwitchedFactorGroup

set_option autoImplicit false

/-!
# The connected sum of two cycles of a quotient, with its voltage

Source (read, credited): E. Ghaderpour, D. W. Morris, arXiv:1111.6216v1, Definition 5.1 and
Lemma 5.2 ("connected sum": remove the oriented edges `g(s)` and `gsa(s⁻¹)`, insert
`g(a)` and `gsa(a⁻¹)`; for `N ⊂ Z(G)` the voltage is `(ΠC₁)(ΠC₂)[a, s]`). The source works in an
abelian quotient `G/N` and with the labels `s, s⁻¹, a, a⁻¹`. The form below is ours: the quotient
`Q` is any group (read through a homomorphism `φ : G →* Q`), the four labels of the square are
arbitrary, and only the image of the square relator is asked to be trivial.

Word form. Two closed words of `Q`: `u` of length `m` from the vertex `1`, and `v` of
length `n` from the vertex `X = φ (a (v 0)⁻¹)`; their vertex sets are disjoint. The square
`1 → φ (u 0) → … ` and `X → X φ (v 0) = φ a` is closed by the labels `a` (from `1` to `φ a`)
and `b` (from `X φ (v n) = X` back to `φ (u 0)`), i.e. `φ (a (v 0)⁻¹ b (u 0)⁻¹) = 1`.

* `mergeWord a b u v m n`: the label `a`, the labels `v 1, …, v (n - 1)`, the label `b`,
  the labels `u 1, …, u (m - 1)`, repeated with period `n + m`;
* `merge_walkProd_lo`, `merge_walkProd_hi`: its prefix products;
* `IsMerge`: the data of one connected sum;
* `IsMerge.mem`, `IsMerge.close`, `IsMerge.inj`: the merged word is a Hamiltonian cycle of
  `Q` read through `φ` when `|Q| = n + m`;
* `IsMerge.voltage`: its product in `G` is `a (v 0)⁻¹ (Π v) b (u 0)⁻¹ (Π u)`, and
  `IsMerge.voltage_central` (`ker φ` central): `(Π u)(Π v) c` with
  `c = a (v 0)⁻¹ b (u 0)⁻¹ ∈ ker φ` (Ghaderpour-Morris Lemma 5.2 in this generality);
* `walkProd_rot_of_central`: a rotation of a closed word with central product has the same
  product;
* `hasHamiltonianCycle_of_merge`: `ker φ` of prime order and voltage `≠ 1` ⟹ the Factor Group
  Lemma lifts the merged cycle to a Hamiltonian cycle of `mulCayley S` on `G`;
* `square_value_inv`: the squares `(a, s)` and `(a⁻¹, s)` have central values `c` and `c⁻¹`;
* `hasHamiltonianCycle_of_merge_pair` (the voltage switch law): two connected sums of cycles
  with the same voltage product `π = (Π u)(Π v)` whose squares have values `c` and `c⁻¹`,
  `c ≠ 1`, `|ker φ|` an odd prime: the two voltages `π c` and `π c⁻¹` are not both `1`
  (their quotient is `c²`), so one of the merged cycles lifts.

Every statement is uniform in the groups, the words and the lengths; no `decide`, no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- The connected sum of the closed words `u` (length `m`) and `v` (length `n`) along the
labels `a`, `b`: positions `0, …, n + m - 1` carry `a`, `v 1, …, v (n - 1)`, `b`,
`u 1, …, u (m - 1)`; the word has period `n + m`. -/
def mergeWord {M : Type} (a b : M) (u v : ℕ → M) (m n : ℕ) (i : ℕ) : M :=
  if i % (n + m) = 0 then a
  else if i % (n + m) < n then v (i % (n + m))
  else if i % (n + m) = n then b
  else u (i % (n + m) - n)

theorem mergeWord_periodic {M : Type} (a b : M) (u v : ℕ → M) (m n i : ℕ) :
    mergeWord a b u v m n (i + (n + m)) = mergeWord a b u v m n i := by
  unfold mergeWord
  rw [Nat.add_mod_right]

/-- The merged word on one period, by position. -/
theorem mergeWord_of_lt {M : Type} (a b : M) (u v : ℕ → M) {m n i : ℕ} (hi : i < n + m) :
    mergeWord a b u v m n i =
      if i = 0 then a else if i < n then v i else if i = n then b else u (i - n) := by
  unfold mergeWord
  rw [Nat.mod_eq_of_lt hi]

section Merge

variable {G : Type} [Group G]

/-- Prefix products of the merged word on the `v`-part: for `1 ≤ i ≤ n`,
`walkProd (mergeWord …) i = a (v 0)⁻¹ walkProd v i`. -/
theorem merge_walkProd_lo (a b : G) (u v : ℕ → G) {m n : ℕ} (hm : 1 ≤ m) :
    ∀ k, k + 1 ≤ n →
      walkProd (mergeWord a b u v m n) (k + 1) = a * (v 0)⁻¹ * walkProd v (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [walkProd_succ, walkProd_zero, one_mul, mergeWord_of_lt a b u v (by omega), if_pos rfl,
      walkProd_succ, walkProd_zero, one_mul, inv_mul_cancel_right]
  | succ k ih =>
    intro hk
    rw [walkProd_succ, ih (by omega), mergeWord_of_lt a b u v (by omega), if_neg (by omega),
      if_pos (by omega), walkProd_succ (s := v) (k + 1), mul_assoc]

/-- Prefix products of the merged word on the `u`-part: for `1 ≤ j ≤ m`,
`walkProd (mergeWord …) (n + j) = a (v 0)⁻¹ (walkProd v n) b (u 0)⁻¹ walkProd u j`. -/
theorem merge_walkProd_hi (a b : G) (u v : ℕ → G) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∀ k, k + 1 ≤ m →
      walkProd (mergeWord a b u v m n) (n + (k + 1)) =
        a * (v 0)⁻¹ * walkProd v n * b * (u 0)⁻¹ * walkProd u (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hlo := merge_walkProd_lo (n := n) a b u v hm (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hlo
    rw [show n + (0 + 1) = n + 1 by omega, walkProd_succ, hlo,
      mergeWord_of_lt a b u v (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
      walkProd_succ, walkProd_zero, one_mul, inv_mul_cancel_right]
  | succ k ih =>
    intro hk
    rw [show n + (k + 1 + 1) = n + (k + 1) + 1 by omega, walkProd_succ, ih (by omega),
      mergeWord_of_lt a b u v (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), show n + (k + 1) - n = k + 1 by omega,
      walkProd_succ (s := u) (k + 1), mul_assoc]

/-- The data of one connected sum of two closed words of `Q` along a square. -/
structure IsMerge {Q : Type} [Group Q] (φ : G →* Q) (S : Set G) (u v : ℕ → G) (m n : ℕ)
    (a b : G) : Prop where
  hm : 1 ≤ m
  hn : 1 ≤ n
  umem : ∀ i, i < m → u i ∈ S ∨ (u i)⁻¹ ∈ S
  vmem : ∀ i, i < n → v i ∈ S ∨ (v i)⁻¹ ∈ S
  amem : a ∈ S ∨ a⁻¹ ∈ S
  bmem : b ∈ S ∨ b⁻¹ ∈ S
  uclose : φ (walkProd u m) = 1
  vclose : φ (walkProd v n) = 1
  uinj : ∀ i j, i < m → j < m → φ (walkProd u i) = φ (walkProd u j) → i = j
  vinj : ∀ i j, i < n → j < n → φ (walkProd v i) = φ (walkProd v j) → i = j
  disj : ∀ i j, i < m → j < n → φ (walkProd u i) ≠ φ (a * (v 0)⁻¹ * walkProd v j)
  sq : φ (a * (v 0)⁻¹ * b * (u 0)⁻¹) = 1

namespace IsMerge

variable {Q : Type} [Group Q] {φ : G →* Q} {S : Set G} {u v : ℕ → G} {m n : ℕ} {a b : G}

/-- The labels of the merged word lie in `S ∪ S⁻¹`. -/
theorem mem (h : IsMerge φ S u v m n a b) :
    ∀ i, i < n + m → mergeWord a b u v m n i ∈ S ∨ (mergeWord a b u v m n i)⁻¹ ∈ S := by
  intro i hi
  rw [mergeWord_of_lt a b u v hi]
  split_ifs with h0 h1 h2
  · exact h.amem
  · exact h.vmem i h1
  · exact h.bmem
  · exact h.umem _ (by omega)

/-- The product of the merged word in `G`. -/
theorem voltage (h : IsMerge φ S u v m n a b) :
    walkProd (mergeWord a b u v m n) (n + m) =
      a * (v 0)⁻¹ * walkProd v n * b * (u 0)⁻¹ * walkProd u m := by
  have := merge_walkProd_hi a b u v h.hm h.hn (m - 1) (by have := h.hm; omega)
  rwa [show m - 1 + 1 = m by have := h.hm; omega] at this

/-- The images of the prefix products of the merged word: the vertices of `v` translated by
`X = φ (a (v 0)⁻¹)` at positions `1, …, n`, the vertices of `u` at positions `n + j`. -/
theorem image_lo (h : IsMerge φ S u v m n a b) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    φ (walkProd (mergeWord a b u v m n) i) = φ (a * (v 0)⁻¹ * walkProd v (i % n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [merge_walkProd_lo a b u v h.hm k h2, map_mul, map_mul φ (a * (v 0)⁻¹)]
  congr 1
  rcases Nat.lt_or_ge (k + 1) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [show k + 1 = n by omega, Nat.mod_self, h.vclose, walkProd_zero, map_one]

theorem image_hi (h : IsMerge φ S u v m n a b) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ m) :
    φ (walkProd (mergeWord a b u v m n) (n + j)) = φ (walkProd u j) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [merge_walkProd_hi a b u v h.hm h.hn k h2]
  have hsq := h.sq
  simp only [map_mul, map_inv] at hsq ⊢
  rw [h.vclose, mul_one]
  rw [show φ a * (φ (v 0))⁻¹ * φ b * (φ (u 0))⁻¹ * φ (walkProd u (k + 1)) =
      (φ a * (φ (v 0))⁻¹ * φ b * (φ (u 0))⁻¹) * φ (walkProd u (k + 1)) by group, hsq, one_mul]

/-- The merged word closes in `Q`. -/
theorem close (h : IsMerge φ S u v m n a b) :
    φ (walkProd (mergeWord a b u v m n) (n + m)) = 1 := by
  rw [h.image_hi h.hm le_rfl, h.uclose]

/-- The vertex of position `i < n + m` of the merged word, as a vertex of `u` or of `v`. -/
theorem image_cases (h : IsMerge φ S u v m n a b) {i : ℕ} (hi : i < n + m) :
    (i = 0 ∧ φ (walkProd (mergeWord a b u v m n) i) = φ (walkProd u 0)) ∨
    (1 ≤ i ∧ i ≤ n ∧
      φ (walkProd (mergeWord a b u v m n) i) = φ (a * (v 0)⁻¹ * walkProd v (i % n))) ∨
    (n < i ∧ φ (walkProd (mergeWord a b u v m n) i) = φ (walkProd u (i - n))) := by
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · exact Or.inl ⟨h0, by rw [h0, walkProd_zero, walkProd_zero]⟩
  · rcases Nat.lt_or_ge n i with hlt | hge
    · refine Or.inr (Or.inr ⟨hlt, ?_⟩)
      have := h.image_hi (j := i - n) (by omega) (by omega)
      rwa [show n + (i - n) = i by omega] at this
    · exact Or.inr (Or.inl ⟨hpos, hge, h.image_lo hpos hge⟩)

/-- The merged word visits each vertex of `Q` at most once on one period. -/
theorem inj (h : IsMerge φ S u v m n a b) :
    ∀ i j, i < n + m → j < n + m →
      φ (walkProd (mergeWord a b u v m n) i) = φ (walkProd (mergeWord a b u v m n) j) →
        i = j := by
  have hn0 : 0 < n := h.hn
  have hm0 : 0 < m := h.hm
  -- the three kinds of positions, written as vertices of `u` (index `< m`) or of `v`
  have key : ∀ i j, i < n + m → j < n + m →
      φ (walkProd (mergeWord a b u v m n) i) = φ (walkProd (mergeWord a b u v m n) j) →
        i = j := by
    intro i j hi hj hij
    rcases h.image_cases hi with ⟨hi0, ei⟩ | ⟨hi1, hi2, ei⟩ | ⟨hi1, ei⟩ <;>
    rcases h.image_cases hj with ⟨hj0, ej⟩ | ⟨hj1, hj2, ej⟩ | ⟨hj1, ej⟩
    · omega
    · exact absurd (ei.symm.trans (hij.trans ej))
        (h.disj 0 (j % n) hm0 (Nat.mod_lt _ hn0))
    · have := h.uinj 0 (j - n) hm0 (by omega) (ei.symm.trans (hij.trans ej)); omega
    · exact absurd (ej.symm.trans (hij.symm.trans ei))
        (h.disj 0 (i % n) hm0 (Nat.mod_lt _ hn0))
    · have e := ei.symm.trans (hij.trans ej)
      simp only [map_mul] at e
      have := h.vinj _ _ (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) (mul_left_cancel e)
      rcases Nat.lt_or_ge i n with hi3 | hi3 <;> rcases Nat.lt_or_ge j n with hj3 | hj3
      · rwa [Nat.mod_eq_of_lt hi3, Nat.mod_eq_of_lt hj3] at this
      · rw [Nat.mod_eq_of_lt hi3, show j = n by omega, Nat.mod_self] at this; omega
      · rw [Nat.mod_eq_of_lt hj3, show i = n by omega, Nat.mod_self] at this; omega
      · omega
    · exact absurd (ej.symm.trans (hij.symm.trans ei))
        (h.disj (j - n) (i % n) (by omega) (Nat.mod_lt _ hn0))
    · have := h.uinj (i - n) 0 (by omega) hm0 (ei.symm.trans (hij.trans ej)); omega
    · exact absurd (ei.symm.trans (hij.trans ej))
        (h.disj (i - n) (j % n) (by omega) (Nat.mod_lt _ hn0))
    · have := h.uinj (i - n) (j - n) (by omega) (by omega) (ei.symm.trans (hij.trans ej))
      omega
  exact key

/-- **Connected-sum voltage (Ghaderpour-Morris Lemma 5.2, nonabelian quotient).** With
`ker φ` central, the product of the merged word is `(Π u)(Π v) c`, `c = a (v 0)⁻¹ b (u 0)⁻¹`. -/
theorem voltage_central (h : IsMerge φ S u v m n a b) (hker : φ.ker ≤ Subgroup.center G) :
    walkProd (mergeWord a b u v m n) (n + m) =
      walkProd u m * walkProd v n * (a * (v 0)⁻¹ * b * (u 0)⁻¹) := by
  have hv : walkProd v n ∈ Subgroup.center G := hker (by rw [MonoidHom.mem_ker]; exact h.vclose)
  have hu : walkProd u m ∈ Subgroup.center G := hker (by rw [MonoidHom.mem_ker]; exact h.uclose)
  have hc : a * (v 0)⁻¹ * b * (u 0)⁻¹ ∈ Subgroup.center G :=
    hker (by rw [MonoidHom.mem_ker]; exact h.sq)
  rw [h.voltage]
  have e1 : a * (v 0)⁻¹ * walkProd v n * b * (u 0)⁻¹ * walkProd u m =
      walkProd v n * (a * (v 0)⁻¹ * b * (u 0)⁻¹) * walkProd u m := by
    rw [show a * (v 0)⁻¹ * walkProd v n = walkProd v n * (a * (v 0)⁻¹) from
      (Subgroup.mem_center_iff.1 hv _)]
    group
  rw [e1, Subgroup.mem_center_iff.1 hu]
  simp only [mul_assoc]

end IsMerge

/-- A rotation of a closed `n`-periodic word with central product has the same product. -/
theorem walkProd_rot_of_central (t : ℕ → G) {n : ℕ} (htper : ∀ j, t (j + n) = t j)
    (hc : walkProd t n ∈ Subgroup.center G) (s : ℕ) :
    walkProd (fun j => t (s + j)) n = walkProd t n := by
  have h1 := walkProd_shift t s n
  have h2 := walkProd_add_period t n htper s
  rw [add_comm s n, h2, ← Subgroup.mem_center_iff.1 hc (walkProd t s)] at h1
  exact (mul_left_cancel h1).symm

/-- An element of a kernel of prime order is `1` or has order `|ker φ|`. -/
theorem orderOf_eq_card_ker_of_ne_one {Q : Type} [Group Q] (φ : G →* Q)
    (hp : (Nat.card φ.ker).Prime) {w : G} (hw : φ w = 1) (hw1 : w ≠ 1) :
    orderOf w = Nat.card φ.ker := by
  have : Fact (Nat.card φ.ker).Prime := ⟨hp⟩
  refine orderOf_eq_prime ?_ hw1
  have hwk : w ∈ φ.ker := hw
  have := pow_card_eq_one' (G := φ.ker) (x := ⟨w, hwk⟩)
  exact congrArg Subtype.val this

/-- **A connected sum with voltage `≠ 1` lifts.** `|Q| = n + m`, `ker φ` of prime order, the
merged word of `IsMerge` has product `≠ 1`: the Factor Group Lemma gives a Hamiltonian cycle of
`mulCayley S` on `G`. -/
theorem hasHamiltonianCycle_of_merge {Q : Type} [Group Q] [Fintype G] [Fintype Q]
    [DecidableEq G] {φ : G →* Q} (hφ : Function.Surjective φ) {S : Set G} {u v : ℕ → G}
    {m n : ℕ} {a b : G} (h : IsMerge φ S u v m n a b) (hcard : Fintype.card Q = n + m)
    (hp : (Nat.card φ.ker).Prime)
    (hW : walkProd (mergeWord a b u v m n) (n + m) ≠ 1) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  refine factor_group_lemma_hasHamiltonianCycle φ hφ S (mergeWord a b u v m n) ?_ ?_ ?_ ?_ ?_ h3
  · rw [hcard]; exact h.mem
  · rw [hcard]; exact mergeWord_periodic a b u v m n
  · rw [hcard]; exact h.inj
  · rw [hcard]; exact h.close
  · rw [hcard]; exact orderOf_eq_card_ker_of_ne_one φ hp h.close hW

/-- **Voltage switch law.** Two connected sums in `Q = G/ker φ` with the
same product `(Π u)(Π v)` of the merged cycles and square values `c` and `c⁻¹`, `c ≠ 1`,
`ker φ` central of odd prime order: their voltages `π c` and `π c⁻¹` differ by `c²≠ 1`, so one
of them is `≠ 1` and lifts to a Hamiltonian cycle of `mulCayley S` on `G`. -/
theorem hasHamiltonianCycle_of_merge_pair {Q : Type} [Group Q] [Fintype G] [Fintype Q]
    [DecidableEq G] {φ : G →* Q} (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime)
    (hp2 : Nat.card φ.ker ≠ 2) {S : Set G}
    {u v u' v' : ℕ → G} {m n m' n' : ℕ} {a b a' b' : G}
    (h : IsMerge φ S u v m n a b) (h' : IsMerge φ S u' v' m' n' a' b')
    (hcard : Fintype.card Q = n + m) (hcard' : Fintype.card Q = n' + m')
    (hπ : walkProd u' m' * walkProd v' n' = walkProd u m * walkProd v n)
    (hc : a' * (v' 0)⁻¹ * b' * (u' 0)⁻¹ = (a * (v 0)⁻¹ * b * (u 0)⁻¹)⁻¹)
    (hc1 : a * (v 0)⁻¹ * b * (u 0)⁻¹ ≠ 1) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  set c := a * (v 0)⁻¹ * b * (u 0)⁻¹ with hcdef
  set π := walkProd u m * walkProd v n with hπdef
  by_cases hW : walkProd (mergeWord a b u v m n) (n + m) = 1
  · refine hasHamiltonianCycle_of_merge hφ h' hcard' hp ?_ h3
    rw [h'.voltage_central hker, hπ, hc]
    rw [h.voltage_central hker] at hW
    intro hW'
    -- `π c = 1` and `π c⁻¹ = 1` give `c² = 1`, impossible in a kernel of odd prime order
    have hπc : π = c⁻¹ := eq_inv_of_mul_eq_one_left hW
    rw [hπc] at hW'
    have hc2 : c ^ 2 = 1 := by rw [pow_two, ← inv_eq_one, mul_inv_rev]; exact hW'
    have hord := orderOf_eq_card_ker_of_ne_one φ hp h.sq hc1
    have hdvd : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one hc2
    rw [hord] at hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd)
  · exact hasHamiltonianCycle_of_merge hφ h hcard hp hW h3

/-- The two square values of Ghaderpour-Morris (labels `a, s` and `a⁻¹, s`): with
`c = a s a⁻¹ s⁻¹` central, `a⁻¹ s a s⁻¹ = c⁻¹`. These are the values `c` and `c⁻¹` asked by
`hasHamiltonianCycle_of_merge_pair` (`u 0 = u' 0 = s`, `v 0 = v' 0 = s⁻¹`, `b = a⁻¹`,
`a' = a⁻¹`, `b' = a`). -/
theorem square_value_inv {a s : G} (hc : a * s * a⁻¹ * s⁻¹ ∈ Subgroup.center G) :
    a⁻¹ * s * a * s⁻¹ = (a * s * a⁻¹ * s⁻¹)⁻¹ := by
  have hci : (a * s * a⁻¹ * s⁻¹)⁻¹ ∈ Subgroup.center G := Subgroup.inv_mem _ hc
  have e : a⁻¹ * s * a * s⁻¹ = a⁻¹ * ((a * s * a⁻¹ * s⁻¹)⁻¹ * a) := by group
  rw [e, ← Subgroup.mem_center_iff.1 hci a, ← mul_assoc, inv_mul_cancel, one_mul]

end Merge

end CayleyPGroupTimesTwo
