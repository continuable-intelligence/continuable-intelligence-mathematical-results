import CayleyPGroupTimesTwo.SnakeTwoLabels

set_option autoImplicit false

/-!
# The block snake: the fiber snake without coordinates, rows of any length

`blockSnakeWord a η L` is the word whose block `t` (length `2 L`) is
`η_t^(L-1) a η_t^-(L-1) a`, with an arbitrary even letter `(η_t, 1)` per block. With
`η_t^(L-1) x = x δ_t η_t^(L-1)` and `G_(t+1) = G_t x δ_t x`, `G_0 = 1`, its prefix products are, in
closed form (`blockSnake_walkProd`), `(G_t η_t^r, 1)` at position `r < L` of block `t` and
`(G_t x δ_t η_t^(2L-1-r), ζ)` at position `L ≤ r < 2L`. `hasHamiltonianCycle_of_block_snake`: if
these `2 L T` vertices lie in distinct right cosets of `X = ⟨(x, 1)⟩`, `G_T ∈ ⟨x⟩` and
`|P| = T L |⟨x⟩|`, then `mulCayley S` has a Hamiltonian cycle.

 with `y^n ∈ ⟨x⟩`: `T = p²` blocks,
`L = n`; block `t` runs `y` (shift `c = x⁻¹ y⁻¹ x y` at the turn) when `t ≢ -1 (mod p)` and `y⁻¹`
(shift `c' = x⁻¹ y x y⁻¹`) when `t ≡ -1 (mod p)`; `G_t = x^(2t) c^t e^⌊t/p⌋` with
`e = c' c⁻¹ ∉ ⟨c⟩`. The rows of length `n` include `n = p`; no coordinate map is needed.
`hasHamiltonianCycle_of_two_labels_rung` collects the two-label case of the case
`P' ≅ C_p × C_p` in class three. Uniform in `p`, `P`, `n`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

open scoped commutatorElement

/-! ### The block snake -/

/-- The letter at position `j` of the block snake: `a` at the two turns of block `t = j / (2L)`,
`η_t` before the first turn, `η_t⁻¹` after it. -/
def blockSnakeWord {M : Type} [Group M] (a : M) (η : ℕ → M) (L j : ℕ) : M :=
  if j % (2 * L) = L - 1 ∨ j % (2 * L) = 2 * L - 1 then a
  else if j % (2 * L) < L then η (j / (2 * L)) else (η (j / (2 * L)))⁻¹

/-- The closed form of the vertex at position `j` of the block snake. -/
def blockSnakeVertex {P : Type} [Group P] (x : P) (G η δ : ℕ → P) (L j : ℕ) : P × C2 :=
  if j % (2 * L) < L then (G (j / (2 * L)) * η (j / (2 * L)) ^ (j % (2 * L)), 1)
  else (G (j / (2 * L)) * x * δ (j / (2 * L)) * η (j / (2 * L)) ^ (2 * L - 1 - j % (2 * L)),
    zeta)

/-- **The vertices of the block snake in closed form.** -/
theorem blockSnake_walkProd {P : Type} [Group P] (x : P) (G η δ : ℕ → P) {L : ℕ} (hL : 1 ≤ L)
    (hG0 : G 0 = 1) (hG : ∀ t, G (t + 1) = G t * x * δ t * x)
    (hηx : ∀ t, η t ^ (L - 1) * x = x * δ t * η t ^ (L - 1)) (j : ℕ) :
    walkProd (blockSnakeWord ((x, zeta) : P × C2) (fun t => ((η t, 1) : P × C2)) L) j =
      blockSnakeVertex x G η δ L j := by
  have h0 : 0 < 2 * L := by omega
  induction j with
  | zero =>
    simp [blockSnakeVertex, show 0 < L by omega, hG0]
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
      have hlet : blockSnakeWord ((x, zeta) : P × C2) (fun t => ((η t, 1) : P × C2)) L j =
          (x, zeta) := by
        rw [blockSnakeWord, ← hr, if_pos (Or.inr hlast)]
      rw [hlet, blockSnakeVertex, blockSnakeVertex, ← hr, ← ht, if_neg (by omega), hnext.1,
        hnext.2, if_pos (by omega), hlast]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_mul, Nat.sub_self, pow_zero, mul_one]
        rw [hG]
      · exact zeta_mul_zeta
    · have hnext : (j + 1) / (2 * L) = t ∧ (j + 1) % (2 * L) = r + 1 :=
        (Nat.div_mod_unique h0).2 ⟨by omega, by omega⟩
      by_cases hturn : r = L - 1
      · have hlet : blockSnakeWord ((x, zeta) : P × C2) (fun t => ((η t, 1) : P × C2)) L j =
            (x, zeta) := by
          rw [blockSnakeWord, ← hr, if_pos (Or.inl hturn)]
        rw [hlet, blockSnakeVertex, blockSnakeVertex, ← hr, ← ht, if_pos (by omega), hnext.1,
          hnext.2, if_neg (by omega), hturn, show 2 * L - 1 - (L - 1 + 1) = L - 1 by omega]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_mul]
          rw [mul_assoc, hηx, ← mul_assoc, ← mul_assoc]
        · simp
      · by_cases hlow : r < L
        · have hlet : blockSnakeWord ((x, zeta) : P × C2) (fun t => ((η t, 1) : P × C2)) L j =
              ((η t, 1) : P × C2) := by
            rw [blockSnakeWord, ← hr, ← ht, if_neg (by omega), if_pos hlow]
          rw [hlet, blockSnakeVertex, blockSnakeVertex, ← hr, ← ht, if_pos hlow, hnext.1,
            hnext.2, if_pos (by omega)]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_mul]
            rw [mul_assoc, ← pow_succ]
          · simp
        · have hlet : blockSnakeWord ((x, zeta) : P × C2) (fun t => ((η t, 1) : P × C2)) L j =
              ((η t, 1) : P × C2)⁻¹ := by
            rw [blockSnakeWord, ← hr, ← ht, if_neg (by omega), if_neg hlow]
          rw [hlet, blockSnakeVertex, blockSnakeVertex, ← hr, ← ht, if_neg hlow, hnext.1,
            hnext.2, if_neg (by omega)]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_mul, Prod.fst_inv]
            obtain ⟨k, hk⟩ : ∃ k, 2 * L - 1 - r = k + 1 := ⟨2 * L - 1 - r - 1, by omega⟩
            rw [hk, show 2 * L - 1 - (r + 1) = k by omega, pow_succ (η t) k, ← mul_assoc,
              mul_inv_cancel_right]
          · simp

/-- **The block snake.** Let `p` be an odd prime, `P` a finite `p`-group, `(x, ζ) ∈ S`,
`(η_t, 1) ∈ S ∪ S⁻¹` for every `t`, `T, L ≥ 1`, `G_0 = 1`, `G_(t+1) = G_t x δ_t x`,
`η_t^(L-1) x = x δ_t η_t^(L-1)`, `G_T ∈ ⟨x⟩`, `|P| = T L |⟨x⟩|`, and suppose that the cosets
`⟨x⟩ G_t η_t^r` (`t < T`, `r < L`) are distinct, and so are the cosets `⟨x⟩ G_t x δ_t η_t^r`.
Then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_block_snake {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (G η δ : ℕ → P) {T L : ℕ} (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hx : ((x, zeta) : P × C2) ∈ S)
    (hη : ∀ t, ((η t, 1) : P × C2) ∈ S ∨ ((η t, 1) : P × C2)⁻¹ ∈ S)
    (h3 : 3 ≤ Fintype.card (P × C2))
    (hG0 : G 0 = 1) (hG : ∀ t, G (t + 1) = G t * x * δ t * x)
    (hηx : ∀ t, η t ^ (L - 1) * x = x * δ t * η t ^ (L - 1))
    (hinj1 : ∀ t t' r r' : ℕ, t < T → t' < T → r < L → r' < L →
      G t * η t ^ r * (G t' * η t' ^ r')⁻¹ ∈ Subgroup.zpowers x → t = t' ∧ r = r')
    (hinj2 : ∀ t t' r r' : ℕ, t < T → t' < T → r < L → r' < L →
      G t * x * δ t * η t ^ r * (G t' * x * δ t' * η t' ^ r')⁻¹ ∈ Subgroup.zpowers x →
        t = t' ∧ r = r')
    (hend : G T ∈ Subgroup.zpowers x)
    (hcard : Nat.card P = T * L * Nat.card (Subgroup.zpowers x)) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  set m := 2 * L * T with hmdef
  have h0 : 0 < 2 * L := by omega
  have hm : 2 ≤ m := by
    rw [hmdef]
    nlinarith
  set w := blockSnakeWord ((x, zeta) : P × C2) (fun t => ((η t, 1) : P × C2)) L with hwdef
  have hW : ∀ j, walkProd w j = blockSnakeVertex x G η δ L j :=
    blockSnake_walkProd x G η δ hL hG0 hG hηx
  have hcardX : Fintype.card (P × C2) =
      m * Nat.card (Subgroup.zpowers ((x, 1) : P × C2)) := by
    rw [Nat.card_zpowers, Prod.orderOf, orderOf_one, Nat.lcm_one_right, ← Nat.card_zpowers,
      Fintype.card_prod, ← Nat.card_eq_fintype_card, hcard]
    have h2 : Fintype.card C2 = 2 := rfl
    rw [h2, hmdef]
    ring
  have hdecomp : ∀ i, i < m → i / (2 * L) < T := fun i hi =>
    (Nat.div_lt_iff_lt_mul h0).2 (by rw [mul_comm]; exact hi)
  refine hasHamiltonianCycle_of_odd_path hp2 hP S x hx h3 hm hcardX w ?_ ?_ ?_
  · intro j _
    rw [hwdef, blockSnakeWord]
    split_ifs
    · exact Or.inl hx
    · exact hη _
    · rw [inv_inv]
      exact (hη _).symm
  · intro i j hi hj hij
    rw [hW, hW, mem_zpowers_pair_iff] at hij
    have hti := hdecomp i hi
    have htj := hdecomp j hj
    have hri := Nat.mod_lt i h0
    have hrj := Nat.mod_lt j h0
    have hi' := Nat.mod_add_div i (2 * L)
    have hj' := Nat.mod_add_div j (2 * L)
    unfold blockSnakeVertex at hij
    split_ifs at hij with h1 h2 h2
    · obtain ⟨hmem, -⟩ := hij
      obtain ⟨ht, hr⟩ := hinj1 _ _ _ _ hti htj h1 h2 (by simpa using hmem)
      rw [← hi', ← hj', ht, hr]
    · exact absurd (by simpa using hij.2) zeta_ne_one
    · exact absurd (by simpa using hij.2) zeta_ne_one
    · obtain ⟨hmem, -⟩ := hij
      obtain ⟨ht, hr⟩ := hinj2 _ _ (2 * L - 1 - i % (2 * L)) (2 * L - 1 - j % (2 * L)) hti htj
        (by omega) (by omega) (by simpa using hmem)
      rw [← hi', ← hj', ht, show i % (2 * L) = j % (2 * L) by omega]
  · have hlast : (m - 1) / (2 * L) = T - 1 ∧ (m - 1) % (2 * L) = 2 * L - 1 := by
      refine (Nat.div_mod_unique h0).2 ⟨?_, by omega⟩
      obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
      rw [hmdef, Nat.add_sub_cancel, mul_add, mul_one]
      omega
    rw [hW, blockSnakeVertex, hlast.1, hlast.2, if_neg (by omega), mem_zpowers_pair_iff]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.fst_inv, inv_one, mul_one, Nat.sub_self, pow_zero]
      obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have heq : G T' * x * δ T' = G (T' + 1) * x⁻¹ := by rw [hG]; group
      rw [heq]
      exact Subgroup.mul_mem _ hend (Subgroup.inv_mem _ (Subgroup.mem_zpowers x))
    · simp only [Prod.snd_mul, Prod.snd_inv]
      exact mul_inv_cancel zeta

/-! ### Group facts -/

/-- Conjugation by `z` with `z^L ∈ ⟨x⟩`: `z^(L-1) x = x (x⁻¹ z⁻¹ x z) z^(L-1)`. -/
theorem pow_pred_mul_eq_of_mem_zpowers {P : Type} [Group P] {x z : P} {L : ℕ} (hL : 1 ≤ L)
    (hzL : z ^ L ∈ Subgroup.zpowers x) :
    z ^ (L - 1) * x = x * (x⁻¹ * z⁻¹ * x * z) * z ^ (L - 1) := by
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 hzL
  have hw : Commute (z ^ L) x := by
    rw [← hl]
    exact (Commute.refl x).zpow_left l
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  calc z ^ L' * x = z⁻¹ * (z ^ (L' + 1) * x) := by group
    _ = z⁻¹ * (x * z ^ (L' + 1)) := by rw [hw.eq]
    _ = x * (x⁻¹ * z⁻¹ * x * z) * z ^ L' := by group

/-- The order of `⟨x⟩ A` for `⟨x⟩ ∩ A = 1`, `A` normal of order `p²`. -/
theorem card_zpowers_sup_of_disjoint {P : Type} [Group P] {A : Subgroup P} [A.Normal] {x : P}
    {p : ℕ} (hcardA : Nat.card A = p ^ 2) (hdisj : ∀ g ∈ Subgroup.zpowers x, g ∈ A → g = 1) :
    Nat.card (Subgroup.zpowers x ⊔ A : Subgroup P) = p ^ 2 * Nat.card (Subgroup.zpowers x) := by
  have h1 := Subgroup.relIndex_mul_relIndex (H := (⊥ : Subgroup P)) (K := A)
    (L := Subgroup.zpowers x ⊔ A) bot_le le_sup_right
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, Subgroup.relIndex_sup_right,
    ← Subgroup.inf_relIndex_right, hcardA] at h1
  have hbot : A ⊓ Subgroup.zpowers x = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    exact (Subgroup.mem_bot).2 (hdisj g (Subgroup.mem_inf.1 hg).2 (Subgroup.mem_inf.1 hg).1)
  rw [hbot, Subgroup.relIndex_bot_left] at h1
  exact h1.symm

/-- **Two cyclic subgroups of order `p`.** If `e^p = 1` and `e ∉ ⟨c⟩`, then `⟨e⟩ ∩ ⟨c⟩ = 1`. -/
theorem eq_one_of_mem_zpowers_inter {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    {c e g : P} (hep : e ^ p = 1) (hec : e ∉ Subgroup.zpowers c)
    (hge : g ∈ Subgroup.zpowers e) (hgc : g ∈ Subgroup.zpowers c) : g = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hg1
  have hgp : g ^ p = 1 := by
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hge
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hep, one_zpow]
  have hord : orderOf g = p := orderOf_eq_prime hgp hg1
  have heq : Subgroup.zpowers g = Subgroup.zpowers e :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hge) (by
      rw [Nat.card_zpowers, Nat.card_zpowers, hord]
      exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hep))
  apply hec
  have he : e ∈ Subgroup.zpowers g := heq ▸ Subgroup.mem_zpowers e
  exact Subgroup.zpowers_le.2 hgc he

/-- **Rows of a fiber.** Let `A` be centralized by `x` with `⟨x⟩ ∩ A = 1`, `n ∣ d` whenever
`y^d ∈ ⟨x⟩ A`, and `y^n ∈ ⟨x⟩`. For `D, D' ∈ A`, `D y^ρ (D' y^ρ')⁻¹ ∈ ⟨x⟩` forces
`ρ ≡ ρ' (mod n)` and `D = D'`. -/
theorem rows_eq_of_mem_zpowers {P : Type} [Group P] {A : Subgroup P} {x y : P} {n : ℕ}
    (hAx : ∀ g ∈ A, Commute g x) (hdisj : ∀ g ∈ Subgroup.zpowers x, g ∈ A → g = 1)
    (hn : ∀ d : ℕ, y ^ d ∈ Subgroup.zpowers x ⊔ A → n ∣ d) (hyn : y ^ n ∈ Subgroup.zpowers x)
    {D D' : P} (hD : D ∈ A) (hD' : D' ∈ A) {ρ ρ' : ℕ}
    (h : D * y ^ ρ * (D' * y ^ ρ')⁻¹ ∈ Subgroup.zpowers x) : ρ % n = ρ' % n ∧ D = D' := by
  -- one side
  have key : ∀ (D D' : P), D ∈ A → D' ∈ A → ∀ ρ ρ' : ℕ, ρ' ≤ ρ →
      D * y ^ ρ * (D' * y ^ ρ')⁻¹ ∈ Subgroup.zpowers x → ρ % n = ρ' % n ∧ D = D' := by
    intro D D' hD hD' ρ ρ' hle h
    have hzd : y ^ ρ * (y ^ ρ')⁻¹ = y ^ (ρ - ρ') := (pow_sub y hle).symm
    have h' : D * y ^ (ρ - ρ') * D'⁻¹ ∈ Subgroup.zpowers x := by
      rw [← hzd]
      have heq : D * (y ^ ρ * (y ^ ρ')⁻¹) * D'⁻¹ = D * y ^ ρ * (D' * y ^ ρ')⁻¹ := by group
      rw [heq]
      exact h
    have hM : y ^ (ρ - ρ') ∈ Subgroup.zpowers x ⊔ A := by
      have heq : y ^ (ρ - ρ') = D⁻¹ * (D * y ^ (ρ - ρ') * D'⁻¹) * D' := by group
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_right (A.inv_mem hD))
        (Subgroup.mem_sup_left h')) (Subgroup.mem_sup_right hD')
    obtain ⟨q, hq⟩ := hn _ hM
    have hyq : y ^ (ρ - ρ') ∈ Subgroup.zpowers x := by
      rw [hq, pow_mul]
      exact Subgroup.pow_mem _ hyn q
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hyq
    have hDc : Commute D (y ^ (ρ - ρ')) := by
      rw [← hk]
      exact (hAx D hD).zpow_right k
    have hDD : D * D'⁻¹ = 1 := by
      apply hdisj _ _ (A.mul_mem hD (A.inv_mem hD'))
      have heq : D * D'⁻¹ = (y ^ (ρ - ρ'))⁻¹ * (D * y ^ (ρ - ρ') * D'⁻¹) := by
        rw [hDc.eq]; group
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hyq) h'
    refine ⟨?_, mul_inv_eq_one.1 hDD⟩
    exact ((Nat.modEq_iff_dvd' hle).2 ⟨q, hq⟩).symm
  rcases le_total ρ' ρ with hle | hle
  · exact key D D' hD hD' ρ ρ' hle h
  · have h' : D' * y ^ ρ' * (D * y ^ ρ)⁻¹ ∈ Subgroup.zpowers x := by
      have heq : D' * y ^ ρ' * (D * y ^ ρ)⁻¹ = (D * y ^ ρ * (D' * y ^ ρ')⁻¹)⁻¹ := by group
      rw [heq]
      exact Subgroup.inv_mem _ h
    obtain ⟨h1, h2⟩ := key D' D hD' hD ρ' ρ hle h'
    exact ⟨h1.symm, h2.symm⟩

/-- Stripping powers of `x`: `a B (a' B')⁻¹ ∈ ⟨x⟩` with `a, a' ∈ ⟨x⟩` gives `B B'⁻¹ ∈ ⟨x⟩`. -/
theorem mul_inv_mem_of_strip {P : Type} [Group P] {x a a' B B' : P}
    (ha : a ∈ Subgroup.zpowers x) (ha' : a' ∈ Subgroup.zpowers x)
    (h : a * B * (a' * B')⁻¹ ∈ Subgroup.zpowers x) : B * B'⁻¹ ∈ Subgroup.zpowers x := by
  have heq : B * B'⁻¹ = a⁻¹ * (a * B * (a' * B')⁻¹) * a' := by group
  rw [heq]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) h) ha'

/-- The block index from `c^s e^⌊s/p⌋`: for `c, e` of order `p` with `⟨e⟩ ∩ ⟨c⟩ = 1`,
`c^s e^⌊s/p⌋ = c^s' e^⌊s'/p⌋` forces `s ≡ s' (mod p²)`. -/
theorem mod_sq_eq_of_pow_mul_pow_eq {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    {c e : P} (hcp : c ^ p = 1) (hc1 : c ≠ 1) (hep : e ^ p = 1) (he1 : e ≠ 1)
    (hec : e ∉ Subgroup.zpowers c) {s s' : ℕ}
    (h : c ^ s * e ^ (s / p) = c ^ s' * e ^ (s' / p)) : s % (p * p) = s' % (p * p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hg : e ^ (s / p) * (e ^ (s' / p))⁻¹ = 1 := by
    apply eq_one_of_mem_zpowers_inter hp hep hec
    · exact Subgroup.mul_mem _ (Subgroup.npow_mem_zpowers e _)
        (Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers e _))
    · have heq : e ^ (s / p) * (e ^ (s' / p))⁻¹ = (c ^ s)⁻¹ * c ^ s' := by
        calc e ^ (s / p) * (e ^ (s' / p))⁻¹
            = (c ^ s)⁻¹ * (c ^ s * e ^ (s / p)) * (e ^ (s' / p))⁻¹ := by group
          _ = (c ^ s)⁻¹ * c ^ s' := by rw [h]; group
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers c _))
        (Subgroup.npow_mem_zpowers c _)
  have he : e ^ (s / p) = e ^ (s' / p) := mul_inv_eq_one.1 hg
  have hc : c ^ s = c ^ s' := by
    rw [he] at h
    exact mul_right_cancel h
  rw [pow_eq_pow_iff_modEq, orderOf_eq_prime hep he1] at he
  rw [pow_eq_pow_iff_modEq, orderOf_eq_prime hcp hc1] at hc
  exact mod_sq_eq_of hc he

/-- Two block indices `t, t' < p²` with `t + 1 ≡ t' + 1 (mod p²)` are equal. -/
theorem eq_of_succ_mod_sq {p t t' : ℕ} (ht : t < p * p) (ht' : t' < p * p)
    (h : (t + 1) % (p * p) = (t' + 1) % (p * p)) : t = t' := by
  rcases Nat.lt_or_ge (t + 1) (p * p) with h1 | h1 <;>
    rcases Nat.lt_or_ge (t' + 1) (p * p) with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    omega
  · have e : t' + 1 = p * p := by omega
    rw [Nat.mod_eq_of_lt h1, e, Nat.mod_self] at h
    omega
  · have e : t + 1 = p * p := by omega
    rw [Nat.mod_eq_of_lt h2, e, Nat.mod_self] at h
    omega
  · omega

/-- Rows of a reversed block: `(n - r) ≡ (n - r') (mod n)` with `r, r' < n` gives `r = r'`. -/
theorem eq_of_sub_mod_eq {n r r' : ℕ} (hr : r < n) (hr' : r' < n)
    (h : (n - r) % n = (n - r') % n) : r = r' := by
  have h1 : (n - r + (r + r')) % n = (n - r' + (r + r')) % n := Nat.ModEq.add_right _ h
  rw [show n - r + (r + r') = r' + n by omega, show n - r' + (r + r') = r + n by omega,
    Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h1
  exact h1.symm

/-- **The conjugate of `c` leaves `⟨c⟩`.** In of the case (`|P'| = p²`, `P'` of exponent
`p`, not central, `P = ⟨x, y⟩`, `x ∈ C_P(P')`), `c = x⁻¹ y⁻¹ x y` satisfies `y c y⁻¹ ∉ ⟨c⟩`. -/
theorem conj_not_mem_zpowers {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (hcard : Nat.card (commutator P) = p ^ 2)
    (hexp : ∀ e ∈ commutator P, e ^ p = 1) (hnc : ¬ commutator P ≤ Subgroup.center P)
    {x y : P} (hgen : Subgroup.closure {x, y} = ⊤)
    (hxC : x ∈ Subgroup.centralizer (commutator P : Set P)) :
    y * (x⁻¹ * y⁻¹ * x * y) * y⁻¹ ∉ Subgroup.zpowers (x⁻¹ * y⁻¹ * x * y) := by
  intro hmem
  obtain ⟨hγc, -, -⟩ := gamma_three_central hp hP hcard hnc
  set c := x⁻¹ * y⁻¹ * x * y with hcdef
  have hcA : c ∈ commutator P := by
    have heq : c = ⁅x⁻¹, y⁻¹⁆ := by rw [commutatorElement_def, hcdef]; group
    rw [heq, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hcen : y * c * y⁻¹ * c⁻¹ ∈ Subgroup.center P := by
    apply hγc
    have heq : y * c * y⁻¹ * c⁻¹ = ⁅c, y⁆⁻¹ := by rw [commutatorElement_def]; group
    rw [heq]
    exact Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator hcA (Subgroup.mem_top _))
  have hyc : Commute y c := commute_of_conj_mem_zpowers hp (hexp c hcA) hcen hmem
  apply not_mem_center_of_card_commutator hp hcard hgen (hexp c hcA)
  rw [Subgroup.mem_center_iff]
  intro g
  have hcen' : Subgroup.centralizer ({c} : Set P) = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le, Set.insert_subset_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, SetLike.mem_coe,
      Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · rw [Set.mem_singleton_iff.1 hh]
      exact (Subgroup.mem_centralizer_iff.1 hxC c hcA)
    · rw [Set.mem_singleton_iff.1 hh]
      exact hyc.symm.eq
  have hg : g ∈ Subgroup.centralizer ({c} : Set P) := hcen' ▸ Subgroup.mem_top g
  exact (Subgroup.mem_centralizer_iff.1 hg c rfl).symm

/-- The shift of block `t`: `c^(t+1) e^⌊(t+1)/p⌋ = c^t e^⌊t/p⌋ δ_t` with `e = c' c⁻¹`,
`δ_t = c'` for `t ≡ -1 (mod p)` and `δ_t = c` otherwise (`c, c'` commuting). -/
theorem blockShift_succ {P : Type} [Group P] {c c' : P} (hcc' : Commute c' c) {p t : ℕ}
    (hp0 : 0 < p) :
    c ^ (t + 1) * (c' * c⁻¹) ^ ((t + 1) / p) =
      c ^ t * (c' * c⁻¹) ^ (t / p) * (if t % p = p - 1 then c' else c) := by
  have hecomm : Commute (c' * c⁻¹) c := hcc'.mul_left (Commute.refl c).inv_left
  have hts := Nat.mod_add_div t p
  have hlt := Nat.mod_lt t hp0
  by_cases hlast : t % p = p - 1
  · have hdiv : (t + 1) / p = t / p + 1 :=
      ((Nat.div_mod_unique hp0).2
        (show 0 + p * (t / p + 1) = t + 1 ∧ 0 < p from ⟨by rw [mul_add, mul_one]; omega, hp0⟩)).1
    rw [if_pos hlast, hdiv, pow_succ, pow_succ]
    have h1 : Commute c ((c' * c⁻¹) ^ (t / p)) := (hecomm.pow_left _).symm
    calc c ^ t * c * ((c' * c⁻¹) ^ (t / p) * (c' * c⁻¹))
        = c ^ t * (c * (c' * c⁻¹) ^ (t / p)) * (c' * c⁻¹) := by group
      _ = c ^ t * ((c' * c⁻¹) ^ (t / p) * c) * (c' * c⁻¹) := by rw [h1.eq]
      _ = c ^ t * (c' * c⁻¹) ^ (t / p) * (c * c' * c⁻¹) := by group
      _ = c ^ t * (c' * c⁻¹) ^ (t / p) * c' := by rw [hcc'.symm.eq]; group
  · have hdiv : (t + 1) / p = t / p :=
      ((Nat.div_mod_unique hp0).2
        (show (t % p + 1) + p * (t / p) = t + 1 ∧ t % p + 1 < p from ⟨by omega, by omega⟩)).1
    rw [if_neg hlast, hdiv, pow_succ, mul_assoc, mul_assoc, ((hecomm.pow_left _).eq)]

/-! ### Lemmas -/

/-- **Lemma: two labels with `y^d ∈ ⟨x⟩` whenever `y^d ∈ ⟨x⟩ P'`.** Let `p` be
an odd prime and `P` a finite `p`-group with `|P'| = p²`, `P'` of exponent `p` and not central. Let
`S` contain an odd label `(x, ζ)` and an even label `(y, 1)` with `P = ⟨x, y⟩`, `x ∈ C_P(P')`,
`γ₃ = ⁅P', P⁆ ⊄ ⟨x⟩`, and every power of `y` in `⟨x⟩ P'` in `⟨x⟩`. Then `mulCayley S` has a
Hamiltonian cycle (the block snake with `p²` blocks and rows of length `n = |P: ⟨x⟩ P'|`). -/
theorem hasHamiltonianCycle_of_two_labels_fiber {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (hexp : ∀ e ∈ commutator P, e ^ p = 1)
    (hnc : ¬ commutator P ≤ Subgroup.center P)
    (S : Set (P × C2)) (x y : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hy : ((y, 1) : P × C2) ∈ S)
    (hgen : Subgroup.closure {x, y} = ⊤)
    (hxC : x ∈ Subgroup.centralizer (commutator P : Set P))
    (hγx : ¬ ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.zpowers x)
    (hd : ∀ d : ℕ, y ^ d ∈ Subgroup.zpowers x ⊔ commutator P → y ^ d ∈ Subgroup.zpowers x) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hγc, -, -⟩ := gamma_three_central hp hP hcard hnc
  set A := commutator P with hAdef
  set M := Subgroup.zpowers x ⊔ A with hMdef
  have hMn : M.Normal := normal_of_commutator_le le_sup_right
  have hAx : ∀ g ∈ A, Commute g x := fun g hg => Subgroup.mem_centralizer_iff.1 hxC g hg
  have hdisj : ∀ g ∈ Subgroup.zpowers x, g ∈ A → g = 1 := fun g hgx hgA =>
    eq_one_of_mem_zpowers_of_mem_commutator hp hP hcard hexp hnc hgen hxC hγx hgx hgA
  have hcomm : ∀ a b : P, ⁅a, b⁆ ∈ A := fun a b => by
    rw [hAdef, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  -- `c = x⁻¹ y⁻¹ x y`, `c' = x⁻¹ y x y⁻¹ = (y c y⁻¹)⁻¹`, `e = c' c⁻¹`
  set c := x⁻¹ * y⁻¹ * x * y with hcdef
  set c' := x⁻¹ * y⁻¹⁻¹ * x * y⁻¹ with hc'def
  have hcA : c ∈ A := by
    have heq : c = ⁅x⁻¹, y⁻¹⁆ := by rw [commutatorElement_def, hcdef]; group
    rw [heq]
    exact hcomm _ _
  have hc'eq : c' = (y * c * y⁻¹)⁻¹ := by rw [hc'def, hcdef]; group
  have hc'A : c' ∈ A := by
    rw [hc'eq]
    exact A.inv_mem ((inferInstance : A.Normal).conj_mem c hcA y)
  have hcZ : c ∉ Subgroup.center P :=
    not_mem_center_of_card_commutator hp hcard hgen (hexp c hcA)
  have hc1 : c ≠ 1 := fun h => hcZ (h ▸ Subgroup.one_mem _)
  have hconj := conj_not_mem_zpowers hp hP hcard hexp hnc hgen hxC
  have hc'c : c' ∉ Subgroup.zpowers c := by
    intro h
    apply hconj
    rw [← inv_inv (y * c * y⁻¹), ← hc'eq]
    exact Subgroup.inv_mem _ h
  -- `c` and `c'` commute (`y c y⁻¹ c⁻¹` is central)
  have hcc' : Commute c' c := by
    have hw : y * c * y⁻¹ * c⁻¹ ∈ Subgroup.center P := by
      apply hγc
      have heq : y * c * y⁻¹ * c⁻¹ = ⁅c, y⁆⁻¹ := by rw [commutatorElement_def]; group
      rw [heq]
      exact Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator hcA (Subgroup.mem_top _))
    have h1 : Commute (y * c * y⁻¹) c := by
      have heq : y * c * y⁻¹ = (y * c * y⁻¹ * c⁻¹) * c := by group
      rw [heq]
      have hwc : Commute (y * c * y⁻¹ * c⁻¹) c := (Subgroup.mem_center_iff.1 hw c).symm
      exact hwc.mul_left (Commute.refl c)
    rw [hc'eq]
    exact h1.inv_left
  set e := c' * c⁻¹ with hedef
  have heA : e ∈ A := A.mul_mem hc'A (A.inv_mem hcA)
  have hec : e ∉ Subgroup.zpowers c := by
    intro h
    apply hc'c
    have heq : c' = e * c := by rw [hedef]; group
    rw [heq]
    exact Subgroup.mul_mem _ h (Subgroup.mem_zpowers c)
  have he1 : e ≠ 1 := fun h => hec (h ▸ Subgroup.one_mem _)
  have hecomm : Commute e c := hcc'.mul_left (Commute.refl c).inv_left
  have hcp : c ^ p = 1 := hexp c hcA
  have hep : e ^ p = 1 := hexp e heA
  -- the quotient `P / M`
  set q : P →* P ⧸ M := QuotientGroup.mk' M with hqdef
  have hxM : x ∈ M := Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
  have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).2 hxM
  have hzp : ∀ r : P ⧸ M, r ∈ Subgroup.zpowers (q y) := by
    intro r
    have h1 : Subgroup.map q (Subgroup.closure {x, y}) = ⊤ := by
      rw [hgen]
      exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)
    rw [MonoidHom.map_closure, Set.image_pair, hqx, Subgroup.closure_insert_one] at h1
    rw [Subgroup.zpowers_eq_closure, h1]
    exact Subgroup.mem_top r
  set n := orderOf (q y) with hndef
  have hcardQ : Nat.card (P ⧸ M) = n := (orderOf_eq_card_of_forall_mem_zpowers hzp).symm
  have hcardP : Nat.card P = n * Nat.card M := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup M, hcardQ]
  have hn1 : 1 ≤ n := orderOf_pos (q y)
  have hny : ∀ d : ℕ, y ^ d ∈ M → n ∣ d := by
    intro d hdM
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hdM
  have hynM : y ^ n ∈ M := by
    apply (QuotientGroup.eq_one_iff _).1
    change q (y ^ n) = 1
    rw [map_pow, hndef, pow_orderOf_eq_one]
  have hyn : y ^ n ∈ Subgroup.zpowers x := hd n hynM
  have hyn' : y⁻¹ ^ n ∈ Subgroup.zpowers x := by
    rw [inv_pow]
    exact Subgroup.inv_mem _ hyn
  have hDy : ∀ D ∈ A, Commute D (y ^ n) := by
    intro D hD
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hyn
    rw [← hk]
    exact (hAx D hD).zpow_right k
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    have h1 := Subgroup.card_le_card_group (commutator P)
    rw [hcard, Nat.card_eq_fintype_card] at h1
    rw [Fintype.card_prod, show Fintype.card C2 = 2 from rfl]
    have h2 := hp.two_le
    nlinarith
  -- the blocks
  set η : ℕ → P := fun t => if t % p = p - 1 then y⁻¹ else y with hηdef
  set δ : ℕ → P := fun t => if t % p = p - 1 then c' else c with hδdef
  set D : ℕ → P := fun s => c ^ s * e ^ (s / p) with hDdef
  set G : ℕ → P := fun t => x ^ (2 * t) * D t with hGdef
  have hDA : ∀ s, D s ∈ A := fun s => A.mul_mem (A.pow_mem hcA s) (A.pow_mem heA _)
  have hDx : ∀ s, Commute (D s) x := fun s => hAx _ (hDA s)
  have hδA : ∀ t, δ t ∈ A := by
    intro t
    simp only [hδdef]
    split_ifs
    · exact hc'A
    · exact hcA
  have hDsucc : ∀ t, D (t + 1) = D t * δ t := fun t => blockShift_succ hcc' hp.pos
  have hG0 : G 0 = 1 := by simp [hGdef, hDdef]
  have hG : ∀ t, G (t + 1) = G t * x * δ t * x := by
    intro t
    have hδx : Commute (δ t) x := hAx _ (hδA t)
    simp only [hGdef]
    rw [hDsucc]
    calc x ^ (2 * (t + 1)) * (D t * δ t) = x ^ (2 * t) * x * x * D t * δ t := by group
      _ = x ^ (2 * t) * x * (x * D t) * δ t := by group
      _ = x ^ (2 * t) * x * (D t * x) * δ t := by rw [(hDx t).eq]
      _ = x ^ (2 * t) * (x * D t) * (x * δ t) := by group
      _ = x ^ (2 * t) * (D t * x) * (δ t * x) := by rw [(hDx t).eq, hδx.eq]
      _ = x ^ (2 * t) * D t * x * δ t * x := by group
  have hηx : ∀ t, η t ^ (n - 1) * x = x * δ t * η t ^ (n - 1) := by
    intro t
    simp only [hηdef, hδdef]
    split_ifs
    · exact pow_pred_mul_eq_of_mem_zpowers hn1 hyn'
    · exact pow_pred_mul_eq_of_mem_zpowers hn1 hyn
  have hη : ∀ t, ((η t, 1) : P × C2) ∈ S ∨ ((η t, 1) : P × C2)⁻¹ ∈ S := by
    intro t
    simp only [hηdef]
    split_ifs
    · exact Or.inr (by simpa using hy)
    · exact Or.inl hy
  -- rows: `D η_t^r = w (D y^ρ)` with `w ∈ ⟨x⟩`
  have hrow : ∀ t r, r < n → ∀ E ∈ A, ∃ w ∈ Subgroup.zpowers x,
      E * η t ^ r = w * (E * y ^ (if t % p = p - 1 then n - r else r)) := by
    intro t r hr E hE
    simp only [hηdef]
    split_ifs
    · refine ⟨(y ^ n)⁻¹, Subgroup.inv_mem _ hyn, ?_⟩
      have hsub : y ^ (n - r) = y ^ n * (y ^ r)⁻¹ := pow_sub y hr.le
      rw [hsub, inv_pow]
      calc E * (y ^ r)⁻¹ = (y ^ n)⁻¹ * (y ^ n * E) * (y ^ r)⁻¹ := by group
        _ = (y ^ n)⁻¹ * (E * (y ^ n * (y ^ r)⁻¹)) := by rw [← (hDy E hE).eq]; group
    · exact ⟨1, Subgroup.one_mem _, by rw [one_mul]⟩
  have hrowinj : ∀ t t' r r' : ℕ, r < n → r' < n → ∀ E ∈ A, ∀ E' ∈ A, ∀ a a' : P,
      a ∈ Subgroup.zpowers x → a' ∈ Subgroup.zpowers x →
      a * (E * η t ^ r) * (a' * (E' * η t' ^ r'))⁻¹ ∈ Subgroup.zpowers x →
      E = E' ∧ (if t % p = p - 1 then n - r else r) % n =
        (if t' % p = p - 1 then n - r' else r') % n := by
    intro t t' r r' hr hr' E hE E' hE' a a' ha ha' h
    obtain ⟨w, hw, hEw⟩ := hrow t r hr E hE
    obtain ⟨w', hw', hEw'⟩ := hrow t' r' hr' E' hE'
    rw [hEw, hEw'] at h
    have h2 : a * w * (E * y ^ (if t % p = p - 1 then n - r else r)) *
        (a' * w' * (E' * y ^ (if t' % p = p - 1 then n - r' else r')))⁻¹ ∈
          Subgroup.zpowers x := by
      simpa only [mul_assoc] using h
    have h' := mul_inv_mem_of_strip (Subgroup.mul_mem _ ha hw) (Subgroup.mul_mem _ ha' hw') h2
    obtain ⟨h1, h2⟩ := rows_eq_of_mem_zpowers hAx hdisj hny hyn hE hE' h'
    exact ⟨h2, h1⟩
  have hrr : ∀ t r r' : ℕ, r < n → r' < n →
      (if t % p = p - 1 then n - r else r) % n = (if t % p = p - 1 then n - r' else r') % n →
      r = r' := by
    intro t r r' hr hr' h
    split_ifs at h
    · exact eq_of_sub_mod_eq hr hr' h
    · rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h
  have hDinj : ∀ s s' : ℕ, D s = D s' → s % (p * p) = s' % (p * p) := fun s s' h =>
    mod_sq_eq_of_pow_mul_pow_eq hp hcp hc1 hep he1 hec h
  have hinj1 : ∀ t t' r r' : ℕ, t < p * p → t' < p * p → r < n → r' < n →
      G t * η t ^ r * (G t' * η t' ^ r')⁻¹ ∈ Subgroup.zpowers x → t = t' ∧ r = r' := by
    intro t t' r r' ht ht' hr hr' h
    have h' : x ^ (2 * t) * (D t * η t ^ r) * (x ^ (2 * t') * (D t' * η t' ^ r'))⁻¹ ∈
        Subgroup.zpowers x := by
      simp only [hGdef] at h
      simpa only [mul_assoc] using h
    obtain ⟨hDD, hρ⟩ := hrowinj t t' r r' hr hr' _ (hDA t) _ (hDA t')
      _ _ (Subgroup.npow_mem_zpowers x _) (Subgroup.npow_mem_zpowers x _) h'
    have htt : t = t' := by
      have := hDinj t t' hDD
      rwa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at this
    subst htt
    exact ⟨rfl, hrr t r r' hr hr' hρ⟩
  have hshift : ∀ t, G t * x * δ t = x ^ (2 * t + 2) * x⁻¹ * D (t + 1) := by
    intro t
    have h1 : G t * x * δ t = G (t + 1) * x⁻¹ := by rw [hG]; group
    rw [h1]
    simp only [hGdef]
    calc x ^ (2 * (t + 1)) * D (t + 1) * x⁻¹ = x ^ (2 * (t + 1)) * (D (t + 1) * x⁻¹) := by group
      _ = x ^ (2 * (t + 1)) * (x⁻¹ * D (t + 1)) := by rw [((hDx (t + 1)).inv_right).eq]
      _ = x ^ (2 * t + 2) * x⁻¹ * D (t + 1) := by group
  have hinj2 : ∀ t t' r r' : ℕ, t < p * p → t' < p * p → r < n → r' < n →
      G t * x * δ t * η t ^ r * (G t' * x * δ t' * η t' ^ r')⁻¹ ∈ Subgroup.zpowers x →
        t = t' ∧ r = r' := by
    intro t t' r r' ht ht' hr hr' h
    rw [hshift, hshift] at h
    have h' : x ^ (2 * t + 2) * x⁻¹ * (D (t + 1) * η t ^ r) *
        (x ^ (2 * t' + 2) * x⁻¹ * (D (t' + 1) * η t' ^ r'))⁻¹ ∈ Subgroup.zpowers x := by
      simpa only [mul_assoc] using h
    obtain ⟨hDD, hρ⟩ := hrowinj t t' r r' hr hr' _ (hDA (t + 1)) _ (hDA (t' + 1)) _ _
      (Subgroup.mul_mem _ (Subgroup.npow_mem_zpowers x _)
        (Subgroup.inv_mem _ (Subgroup.mem_zpowers x)))
      (Subgroup.mul_mem _ (Subgroup.npow_mem_zpowers x _)
        (Subgroup.inv_mem _ (Subgroup.mem_zpowers x))) h'
    have htt : t = t' := eq_of_succ_mod_sq ht ht' (hDinj _ _ hDD)
    subst htt
    exact ⟨rfl, hrr t r r' hr hr' hρ⟩
  have hend : G (p * p) ∈ Subgroup.zpowers x := by
    simp only [hGdef, hDdef]
    rw [Nat.mul_div_cancel_left _ hp.pos, hep, mul_one, pow_mul c, hcp, one_pow, mul_one]
    exact Subgroup.npow_mem_zpowers x _
  have hcard' : Nat.card P = p * p * n * Nat.card (Subgroup.zpowers x) := by
    rw [hcardP, hMdef, card_zpowers_sup_of_disjoint hcard hdisj]
    ring
  have hT : 1 ≤ p * p := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp.ne_zero hp.ne_zero)
  exact hasHamiltonianCycle_of_block_snake hp2 hP S x G η δ hT hn1 hx hη h3 hG0 hG hηx hinj1
    hinj2 hend hcard'

/-! ### The two-label case of the case -/

/-- **Two labels at the case `P' ≅ C_p × C_p`, class three.** Let `p` be
an odd prime and `P` a finite `p`-group with `|P'| = p²`, `P'` of exponent `p` and not central. If
`S` contains an odd label `(x, ζ)` and an even label `(y, 1)` with `P = ⟨x, y⟩`, then
`mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_two_labels_rung {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (hexp : ∀ e ∈ commutator P, e ^ p = 1)
    (hnc : ¬ commutator P ≤ Subgroup.center P)
    (S : Set (P × C2)) (x y : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hy : ((y, 1) : P × C2) ∈ S)
    (hgen : Subgroup.closure {x, y} = ⊤) :
    HasHamiltonianCycle (mulCayley S) := by
  by_cases hxγ : x ∉ Subgroup.centralizer (commutator P : Set P) ∨
      ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.zpowers x
  · exact hasHamiltonianCycle_of_two_labels hp hp2 hP hcard hnc S x y hx hy hgen hxγ
  push Not at hxγ
  obtain ⟨hxC, hγx⟩ := hxγ
  by_cases hd : ∃ d : ℕ, y ^ d ∈ Subgroup.zpowers x ⊔ commutator P ∧
      y ^ d ∉ Subgroup.zpowers x
  · exact hasHamiltonianCycle_of_two_labels_snake hp hp2 hP hcard hexp hnc S x y hx hy hgen
      hxC hγx hd
  push Not at hd
  exact hasHamiltonianCycle_of_two_labels_fiber hp hp2 hP hcard hexp hnc S x y hx hy hgen hxC
    hγx hd

end CayleyPGroupTimesTwo
