import CayleyPGroupTimesTwo.SchreierLoopRun

set_option autoImplicit false

/-!
# Central levels: the walk law of the cover step at a level central over its kernel

A level `H ≤ K ≤ P` is *central* when `K` is normal in `P` and `[P, K] ≤ H`
(`K / H` central in `P / H`); every level of a central series of `P` refined to steps of index
`p` is central. Let `θ: P → ZMod p` be additive on `K` with zeros `H` in `K`.

* `centralLevel_theta_conj`: `θ (g k g⁻¹) = θ k` for `k ∈ K` (since `g k g⁻¹ k⁻¹ ∈ H`).
* `centralLevel_loop_iff`: a label `l` is a loop of nonzero value at the
  base vertex `g` (`g l g⁻¹ ∈ K × 1`, `θ ≠ 0`) iff `l ∈ K × 1` with `θ l.1 ≠ 0`, a condition
  free of `g`. So at a central level either every base vertex carries a loop of nonzero value or
  none does: a level with both kinds of vertex (a mixed level) is never central.
* `centralLevelLoop`, `sum_alternating_zero`, `even_of_two_mul_card_eq`: the loop labels
  `(y, 1)` at even and `(y, 1)⁻¹` at odd base positions; their values `± θ y` sum to `0` over
  the `m = 2 |P| / |K|` base vertices, `m` even since `|K|` is a power of the odd prime `p`.
* `hasHamiltonianCycle_of_central_level`: at a central level with an even label
  `(y, 1) ∈ S`, `y ∈ K`, `y ∉ H`, the full-run word of over any base word that is distinct
  modulo `K × 1` and closes in `H × 1` gives a Hamiltonian cycle; no voltage condition on the base
  word and no sign choice.

Uniform in the group, the level, the base word and `p`; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section Level

variable {P : Type} [Group P] {p : ℕ}

/-- At a central level, `θ` is invariant under conjugation on `K`. -/
theorem centralLevel_theta_conj (H K : Subgroup P) (hHK : H ≤ K) (θ : P → ZMod p)
    (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b) (hker : ∀ k ∈ K, k ∈ H ↔ θ k = 0)
    (hcent : ∀ g k : P, k ∈ K → g * k * g⁻¹ * k⁻¹ ∈ H) (g : P) {k : P} (hk : k ∈ K) :
    θ (g * k * g⁻¹) = θ k := by
  have hc := hcent g k hk
  have h0 : θ (g * k * g⁻¹ * k⁻¹) = 0 := (hker _ (hHK hc)).1 hc
  have hX : g * k * g⁻¹ = g * k * g⁻¹ * k⁻¹ * k := by group
  rw [hX, hθ _ (hHK hc) _ hk, h0, zero_add]

/-- The first coordinate of a conjugate in `P × C2`. -/
theorem prodConj_fst (g l : P × C2) : (g * l * g⁻¹).1 = g.1 * l.1 * g.1⁻¹ := by
  simp

/-- The second coordinate of a conjugate in `P × C2` (`C2` is commutative). -/
theorem prodConj_snd (g l : P × C2) : (g * l * g⁻¹).2 = l.2 := by
  simp only [Prod.snd_mul, Prod.snd_inv]
  rw [mul_comm g.2 l.2, mul_assoc, mul_inv_cancel, mul_one]

/-- **The dichotomy.** At a central level a label is a loop of nonzero value at the base
vertex `g` iff it is one at the base vertex `1`. -/
theorem centralLevel_loop_iff (H K : Subgroup P) (hHK : H ≤ K) (θ : P → ZMod p)
    (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b) (hker : ∀ k ∈ K, k ∈ H ↔ θ k = 0)
    (hKn : ∀ g k : P, k ∈ K → g * k * g⁻¹ ∈ K)
    (hcent : ∀ g k : P, k ∈ K → g * k * g⁻¹ * k⁻¹ ∈ H) (g l : P × C2) :
    ((g * l * g⁻¹).1 ∈ K ∧ (g * l * g⁻¹).2 = 1 ∧ θ (g * l * g⁻¹).1 ≠ 0) ↔
      (l.1 ∈ K ∧ l.2 = 1 ∧ θ l.1 ≠ 0) := by
  rw [prodConj_fst, prodConj_snd]
  constructor
  · rintro ⟨hK, h2, hθ'⟩
    have hl : l.1 ∈ K := by
      have h := hKn g.1⁻¹ _ hK
      have hX : g.1⁻¹ * (g.1 * l.1 * g.1⁻¹) * g.1⁻¹⁻¹ = l.1 := by group
      rwa [hX] at h
    refine ⟨hl, h2, ?_⟩
    rwa [centralLevel_theta_conj H K hHK θ hθ hker hcent g.1 hl] at hθ'
  · rintro ⟨hl, h2, hθ'⟩
    refine ⟨hKn g.1 _ hl, h2, ?_⟩
    rwa [centralLevel_theta_conj H K hHK θ hθ hker hcent g.1 hl]

/-- The alternating loop labels: `(y, 1)` at even and `(y, 1)⁻¹` at odd base positions. -/
def centralLevelLoop (y : P) (r : ℕ) : P × C2 :=
  if Even r then ((y, 1) : P × C2) else ((y, 1) : P × C2)⁻¹

theorem centralLevelLoop_spec (K : Subgroup P) (θ : P → ZMod p)
    (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b) {y : P} (hyK : y ∈ K) (r : ℕ) :
    (centralLevelLoop y r).1 ∈ K ∧ (centralLevelLoop y r).2 = 1 ∧
      θ (centralLevelLoop y r).1 = if Even r then θ y else -θ y := by
  unfold centralLevelLoop
  split_ifs with h
  · exact ⟨hyK, rfl, rfl⟩
  · have h1 := theta_sub K θ hθ K.one_mem hyK
    rw [one_mul, theta_one K θ hθ, zero_sub] at h1
    refine ⟨by simpa using K.inv_mem hyK, by simp, ?_⟩
    simpa using h1

/-- Alternating values sum to `0` over an even range. -/
theorem sum_alternating_zero (a : ZMod p) (n : ℕ) :
    ∑ r ∈ Finset.range (2 * n), (if Even r then a else -a) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Even (2 * n) := even_two_mul n
    have h2 : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one n)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, if_pos h1, if_neg h2]
    ring

end Level

/-- The number `m` of base vertices at a level `K` of a `p`-group, `2 |P| = m |K|`, is even. -/
theorem even_of_two_mul_card_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type} [Group P]
    [Finite P] (hP : IsPGroup p P) (K : Subgroup P) {m : ℕ}
    (hcardK : 2 * Nat.card P = m * Nat.card K) : Even m := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hP.to_subgroup K)
  have hodd : Odd (Nat.card K) := by
    rw [hn]
    exact ((Fact.out : p.Prime).odd_of_ne_two hp2).pow
  have hdvd : 2 ∣ m * Nat.card K := ⟨Nat.card P, hcardK.symm⟩
  exact even_iff_two_dvd.mpr ((Nat.coprime_two_left.mpr hodd).dvd_of_dvd_mul_right hdvd)

/-- **The cover step at a full-loop central level.** Let `p` be an odd prime, `P` a finite
`p`-group, `(x, ζ) ∈ S`, `H ≤ K ≤ P` with `|K| = p |H|`, `2 |P| = m |K|`, `K` normal in `P` and
`[P, K] ≤ H`, `θ: P → ZMod p` additive on `K` with zeros `H` in `K`, and `(y, 1) ∈ S` with
`y ∈ K`, `y ∉ H`. For every base word `s` whose prefixes `r < m` lie in distinct right cosets of
`K × 1` and whose product lies in `H × 1`, if the reach condition holds for the
loop-run word with the alternating labels `centralLevelLoop y`, then `mulCayley S` has a
Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_central_level {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (H K : Subgroup P) (hHK : H ≤ K)
    (θ : P → ZMod p) (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b)
    (hker : ∀ k ∈ K, k ∈ H ↔ θ k = 0)
    (hKn : ∀ g k : P, k ∈ K → g * k * g⁻¹ ∈ K)
    (hcent : ∀ g k : P, k ∈ K → g * k * g⁻¹ * k⁻¹ ∈ H)
    (y : P) (hy : ((y, 1) : P × C2) ∈ S) (hyK : y ∈ K) (hyH : y ∉ H)
    (h3 : 3 ≤ 2 * Nat.card P) {m : ℕ} (hm0 : 0 < m)
    (hcardK : 2 * Nat.card P = m * Nat.card K) (hcardHK : Nat.card K = p * Nat.card H)
    (s : ℕ → P × C2)
    (hdistK : ∀ i j, i < m → j < m → (walkProd s i * (walkProd s j)⁻¹).1 ∈ K →
      (walkProd s i * (walkProd s j)⁻¹).2 = 1 → i = j)
    (hwH1 : (walkProd s m).1 ∈ H) (hwH2 : (walkProd s m).2 = 1)
    (hs : ∀ r, r < m → s r ∈ S ∨ (s r)⁻¹ ∈ S)
    (hgen : H ≤ Subgroup.closure
      {y' | y' = (walkProd (loopRunWord s (centralLevelLoop y) p) (p * m)).1 ∨ ∃ i, i < p * m ∧
        (loopRunWord s (centralLevelLoop y) p i = ((x, zeta) : P × C2) ∨
          loopRunWord s (centralLevelLoop y) p i = ((x, zeta) : P × C2)⁻¹) ∧
          (walkProd (loopRunWord s (centralLevelLoop y) p) i).1 * x *
            ((walkProd (loopRunWord s (centralLevelLoop y) p) i).1)⁻¹ ∈ H ∧
          y' = (walkProd (loopRunWord s (centralLevelLoop y) p) i).1 * x *
            ((walkProd (loopRunWord s (centralLevelLoop y) p) i).1)⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  have hθy : θ y ≠ 0 := fun h => hyH ((hker y hyK).2 h)
  have hval : ∀ r, θ (walkProd s r * centralLevelLoop y r * (walkProd s r)⁻¹).1 =
      if Even r then θ y else -θ y := by
    intro r
    obtain ⟨hl1, -, hl3⟩ := centralLevelLoop_spec K θ hθ hyK r
    rw [prodConj_fst, centralLevel_theta_conj H K hHK θ hθ hker hcent _ hl1, hl3]
  refine hasHamiltonianCycle_of_loop_runs hp2 hP S x hx H K hHK θ hθ hker h3 hm0 hcardK hcardHK
    s (centralLevelLoop y) hdistK hwH1 hwH2 hs ?_ ?_ ?_ ?_ hgen
  · intro r _
    unfold centralLevelLoop
    split_ifs
    · exact Or.inl hy
    · exact Or.inr (by rw [inv_inv]; exact hy)
  · intro r _
    obtain ⟨hl1, hl2, -⟩ := centralLevelLoop_spec K θ hθ hyK r
    rw [prodConj_fst, prodConj_snd]
    exact ⟨hKn _ _ hl1, hl2⟩
  · intro r _
    rw [hval r]
    split_ifs
    · exact hθy
    · exact neg_ne_zero.mpr hθy
  · obtain ⟨n, hn⟩ := even_of_two_mul_card_eq hp2 hP K hcardK
    rw [show m = 2 * n by omega, Finset.sum_congr rfl (fun r _ => hval r)]
    exact sum_alternating_zero (θ y) n

end CayleyPGroupTimesTwo
