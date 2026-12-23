import CayleyPGroupTimesTwo.FiberSnake

set_option autoImplicit false

/-!
# The alternating snake: a one-dimensional fiber snake

Let `a = (x, ζ)` and `b = (y, 1)` be labels of `G = P × ℤ₂` and `X = ⟨(x, 1)⟩`. In the Schreier
graph of the right cosets of `X`, `b` runs along orbits, and `a` jumps between orbits. The
*alternating snake* is the word `(b^(L-1) a b^-(L-1) a)^K`: in block `t` it runs `L - 1` steps of
`b` from row `0` to row `-1`, jumps with `a`, runs back `L - 1` steps of `b⁻¹` to row `0`, and
jumps with `a` (the doubled step at row `0`). With `y^(L-1) x = x c y^(L-1)` and `c x = x c` its
prefix products are, in closed form (`altSnake_walkProd`),

* `(x^(2t) c^t y^r, 1)` at position `r < L` of block `t`,
* `(x^(2t+1) c^(t+1) y^(2L-1-r), ζ)` at position `L ≤ r < 2L`.

`hasHamiltonianCycle_of_alt_snake`: if the cosets `X c^i y^r` (`r < L`) are distinct for distinct
`(i mod K, r)`, `c^K ∈ ⟨x⟩` and `|P| = K L |⟨x⟩|`, the snake is a Hamiltonian path of the Schreier
graph ending at `X (1, ζ)`, and `hasHamiltonianCycle_of_odd_path` gives a Hamiltonian cycle of
`mulCayley S`. Uniform in `p`, `K`, `L`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- The letter of the alternating snake at position `j`: `a` at positions `L - 1` and `2 L - 1` of
each block of length `2 L`, `b` before `L - 1`, `b⁻¹` after `L - 1`. -/
def altSnakeWord {M : Type} [Group M] (a b : M) (L j : ℕ) : M :=
  if j % (2 * L) = L - 1 ∨ j % (2 * L) = 2 * L - 1 then a
  else if j % (2 * L) < L then b else b⁻¹

/-- The closed form of the vertex at position `j` of the alternating snake. -/
def altSnakeVertex {P : Type} [Group P] (x y c : P) (L j : ℕ) : P × C2 :=
  if j % (2 * L) < L then
    (x ^ (2 * (j / (2 * L))) * c ^ (j / (2 * L)) * y ^ (j % (2 * L)), 1)
  else (x ^ (2 * (j / (2 * L)) + 1) * c ^ (j / (2 * L) + 1) * y ^ (2 * L - 1 - j % (2 * L)),
    zeta)

/-- **The vertices of the alternating snake in closed form.** -/
theorem altSnake_walkProd {P : Type} [Group P] (x y c : P) {L : ℕ} (hL : 1 ≤ L)
    (hcx : Commute c x) (hyx : y ^ (L - 1) * x = x * c * y ^ (L - 1)) (j : ℕ) :
    walkProd (altSnakeWord ((x, zeta) : P × C2) (y, 1) L) j = altSnakeVertex x y c L j := by
  have h0 : 0 < 2 * L := by omega
  have hck : ∀ k : ℕ, c ^ k * x = x * c ^ k := fun k => (hcx.pow_left k).eq
  induction j with
  | zero =>
    simp [altSnakeVertex, show 0 < L by omega]
    rfl
  | succ j ih =>
    rw [walkProd_succ, ih]
    set t := j / (2 * L) with ht
    set r := j % (2 * L) with hr
    have hr2 : r < 2 * L := Nat.mod_lt _ h0
    have hjtr : r + 2 * L * t = j := Nat.mod_add_div j (2 * L)
    by_cases hlast : r = 2 * L - 1
    · have hnext : (j + 1) / (2 * L) = t + 1 ∧ (j + 1) % (2 * L) = 0 :=
        (Nat.div_mod_unique h0).2 ⟨by rw [mul_add, mul_one, zero_add, ← hjtr, hlast]; omega,
          h0⟩
      have hlet : altSnakeWord ((x, zeta) : P × C2) (y, 1) L j = (x, zeta) := by
        rw [altSnakeWord, ← hr, if_pos (Or.inr hlast)]
      rw [hlet, altSnakeVertex, altSnakeVertex, ← hr, ← ht, if_neg (by omega), hnext.1,
        hnext.2, if_pos (by omega), hlast]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_mul, Nat.sub_self, pow_zero, mul_one]
        rw [mul_assoc, hck, ← mul_assoc, ← pow_succ, show 2 * t + 1 + 1 = 2 * (t + 1) by ring]
      · exact zeta_mul_zeta
    · have hnext : (j + 1) / (2 * L) = t ∧ (j + 1) % (2 * L) = r + 1 :=
        (Nat.div_mod_unique h0).2 ⟨by omega, by omega⟩
      by_cases hturn : r = L - 1
      · have hlet : altSnakeWord ((x, zeta) : P × C2) (y, 1) L j = (x, zeta) := by
          rw [altSnakeWord, ← hr, if_pos (Or.inl hturn)]
        rw [hlet, altSnakeVertex, altSnakeVertex, ← hr, ← ht, if_pos (by omega), hnext.1,
          hnext.2, if_neg (by omega), hturn, show 2 * L - 1 - (L - 1 + 1) = L - 1 by omega]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_mul]
          rw [mul_assoc, hyx, ← mul_assoc, ← mul_assoc, mul_assoc (x ^ (2 * t)), hck,
            ← mul_assoc, ← pow_succ, mul_assoc (x ^ (2 * t + 1)), ← pow_succ]
        · simp
      · by_cases hlow : r < L
        · have hlet : altSnakeWord ((x, zeta) : P × C2) (y, 1) L j = (y, 1) := by
            rw [altSnakeWord, ← hr, if_neg (by omega), if_pos hlow]
          rw [hlet, altSnakeVertex, altSnakeVertex, ← hr, ← ht, if_pos hlow, hnext.1,
            hnext.2, if_pos (by omega)]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_mul]
            rw [mul_assoc, ← pow_succ]
          · simp
        · have hlet : altSnakeWord ((x, zeta) : P × C2) (y, 1) L j = ((y, 1) : P × C2)⁻¹ := by
            rw [altSnakeWord, ← hr, if_neg (by omega), if_neg hlow]
          rw [hlet, altSnakeVertex, altSnakeVertex, ← hr, ← ht, if_neg hlow, hnext.1,
            hnext.2, if_neg (by omega)]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_mul, Prod.fst_inv]
            obtain ⟨k, hk⟩ : ∃ k, 2 * L - 1 - r = k + 1 := ⟨2 * L - 1 - r - 1, by omega⟩
            rw [hk, show 2 * L - 1 - (r + 1) = k by omega, pow_succ y k, ← mul_assoc,
              mul_inv_cancel_right]
          · simp

/-- Membership in `⟨(x, 1)⟩`. -/
theorem mem_zpowers_pair_iff {P : Type} [Group P] (x : P) (g : P × C2) :
    g ∈ Subgroup.zpowers ((x, 1) : P × C2) ↔ g.1 ∈ Subgroup.zpowers x ∧ g.2 = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k, by simp⟩, by simp⟩
  · rintro ⟨⟨k, hk⟩, h2⟩
    refine ⟨k, Prod.ext ?_ ?_⟩
    · simpa using hk
    · simp [h2]

/-- **The alternating snake.** Let `p` be an odd prime, `P` a finite `p`-group, `(x, ζ) ∈ S`,
`(y, 1) ∈ S ∪ S⁻¹`, `K, L ≥ 1`, `c ∈ P` with `c x = x c` and `y^(L-1) x = x c y^(L-1)`, `c^K ∈ ⟨x⟩`,
`|P| = K L |⟨x⟩|`, and suppose that `c^i y^r (c^i' y^r')⁻¹ ∈ ⟨x⟩` with `r, r' < L` forces
`i ≡ i' (mod K)` and `r = r'`. Then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_alt_snake {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x y c : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hy : ((y, 1) : P × C2) ∈ S ∨ ((y, 1) : P × C2)⁻¹ ∈ S)
    (h3 : 3 ≤ Fintype.card (P × C2)) {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hcx : Commute c x) (hyx : y ^ (L - 1) * x = x * c * y ^ (L - 1))
    (hcK : c ^ K ∈ Subgroup.zpowers x)
    (hinj : ∀ i i' r r' : ℕ, r < L → r' < L →
      c ^ i * y ^ r * (c ^ i' * y ^ r')⁻¹ ∈ Subgroup.zpowers x → i % K = i' % K ∧ r = r')
    (hcard : Nat.card P = K * L * Nat.card (Subgroup.zpowers x)) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  set m := 2 * L * K with hmdef
  have h0 : 0 < 2 * L := by omega
  have hm : 2 ≤ m := by
    rw [hmdef]
    nlinarith
  set w := altSnakeWord ((x, zeta) : P × C2) (y, 1) L with hwdef
  have hW : ∀ j, walkProd w j = altSnakeVertex x y c L j := altSnake_walkProd x y c hL hcx hyx
  -- the index of `X`
  have hcardX : Fintype.card (P × C2) =
      m * Nat.card (Subgroup.zpowers ((x, 1) : P × C2)) := by
    rw [Nat.card_zpowers, Prod.orderOf, orderOf_one, Nat.lcm_one_right, ← Nat.card_zpowers,
      Fintype.card_prod, ← Nat.card_eq_fintype_card, hcard]
    have h2 : Fintype.card C2 = 2 := rfl
    rw [h2, hmdef]
    ring
  -- stripping powers of `x`
  have hstrip : ∀ (k k' : ℕ) (A B : P), x ^ k * A * (x ^ k' * B)⁻¹ ∈ Subgroup.zpowers x →
      A * B⁻¹ ∈ Subgroup.zpowers x := by
    intro k k' A B h
    have heq : A * B⁻¹ = (x ^ k)⁻¹ * (x ^ k * A * (x ^ k' * B)⁻¹) * x ^ k' := by group
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers
      x k)) h) (Subgroup.npow_mem_zpowers x k')
  have hdecomp : ∀ i, i < m → i / (2 * L) < K := fun i hi =>
    (Nat.div_lt_iff_lt_mul h0).2 (by rw [mul_comm]; exact hi)
  refine hasHamiltonianCycle_of_odd_path hp2 hP S x hx h3 hm hcardX w ?_ ?_ ?_
  · intro j _
    rw [hwdef, altSnakeWord]
    split_ifs
    · exact Or.inl hx
    · exact hy
    · rw [inv_inv]
      exact hy.symm
  · intro i j hi hj hij
    rw [hW, hW, mem_zpowers_pair_iff] at hij
    have hti := hdecomp i hi
    have htj := hdecomp j hj
    have hri := Nat.mod_lt i h0
    have hrj := Nat.mod_lt j h0
    have hi' := Nat.mod_add_div i (2 * L)
    have hj' := Nat.mod_add_div j (2 * L)
    unfold altSnakeVertex at hij
    split_ifs at hij with h1 h2 h2
    · obtain ⟨hmem, -⟩ := hij
      obtain ⟨hK', hr'⟩ := hinj _ _ _ _ h1 h2 (hstrip (2 * (i / (2 * L))) (2 * (j / (2 * L)))
        (c ^ (i / (2 * L)) * y ^ (i % (2 * L))) (c ^ (j / (2 * L)) * y ^ (j % (2 * L)))
        (by simpa [mul_assoc] using hmem))
      rw [Nat.mod_eq_of_lt hti, Nat.mod_eq_of_lt htj] at hK'
      rw [← hi', ← hj', hK', hr']
    · exact absurd (by simpa using hij.2) zeta_ne_one
    · exact absurd (by simpa using hij.2) zeta_ne_one
    · obtain ⟨hmem, -⟩ := hij
      obtain ⟨hK', hr'⟩ := hinj (i / (2 * L) + 1) (j / (2 * L) + 1) (2 * L - 1 - i % (2 * L))
        (2 * L - 1 - j % (2 * L)) (by omega) (by omega)
        (hstrip (2 * (i / (2 * L)) + 1) (2 * (j / (2 * L)) + 1)
          (c ^ (i / (2 * L) + 1) * y ^ (2 * L - 1 - i % (2 * L)))
          (c ^ (j / (2 * L) + 1) * y ^ (2 * L - 1 - j % (2 * L)))
          (by simpa [mul_assoc] using hmem))
      have htt : i / (2 * L) = j / (2 * L) := by
        have e := (Nat.ModEq.add_right_cancel' 1 hK')
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hti, Nat.mod_eq_of_lt htj] at e
      rw [← hi', ← hj', htt, show i % (2 * L) = j % (2 * L) by omega]
  · -- the last vertex lies in `X (1, ζ)`
    have hlast : (m - 1) / (2 * L) = K - 1 ∧ (m - 1) % (2 * L) = 2 * L - 1 := by
      refine (Nat.div_mod_unique h0).2 ⟨?_, by omega⟩
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      rw [hmdef, Nat.add_sub_cancel, mul_add, mul_one]
      omega
    rw [hW, altSnakeVertex, hlast.1, hlast.2, if_neg (by omega), mem_zpowers_pair_iff]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.fst_inv, inv_one, mul_one, Nat.sub_self, pow_zero]
      rw [Nat.sub_add_cancel hK]
      exact Subgroup.mul_mem _ (Subgroup.npow_mem_zpowers x _) hcK
    · simp only [Prod.snd_mul, Prod.snd_inv]
      exact mul_inv_cancel zeta

end CayleyPGroupTimesTwo
