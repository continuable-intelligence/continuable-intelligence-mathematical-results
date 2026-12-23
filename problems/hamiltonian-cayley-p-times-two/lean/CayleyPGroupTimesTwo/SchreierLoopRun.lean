import CayleyPGroupTimesTwo.SchreierFibre
import Mathlib.Combinatorics.Additive.CauchyDavenport

set_option autoImplicit false

/-!
# Loop runs: the full-run law of the cover step

A level `H ≤ K` is read through a function `θ: M → ZMod p`, additive on `K`, whose
zeros in `K` are exactly `H`. Let `s` be a base word with prefixes `g_r = walkProd s r` (`r < m`)
in distinct right cosets of `K`, and `l_r` a loop label at the base vertex `r`:
`u_r = g_r * l_r * g_r⁻¹ ∈ K` with value `δ_r = θ u_r ≠ 0`. The one-pass word
`loopRunWord s l p` runs on block `r` through `l_r^(p - 1)` and then `s_r`.

* `loopRun_potential`, `loopRun_pot`: the potential of the prefix `p q + i` over its base vertex
  `q` is `V_q * u_q ^ i` with `θ V_q = (p - 1) Σ_(r < q) δ_r`.
* `loopRun_dist`: the prefixes below `p m` lie in distinct right cosets of `H` (the runs
  `θ V_q + i δ_q`, `i < p`, fill `ZMod p` on every fibre; through `schreier_fibre_dist_iff`).
* `loopRun_close`: if `walkProd s m ∈ H` and `Σ_(r < m) δ_r = 0`, the word closes in `H`.
* `exists_signs_sum_zero`: for `p` odd and `m ≥ p - 1` nonzero values
  `δ_r` some choice of signs has sum `0` (Cauchy–Davenport, `ZMod.cauchy_davenport`); replacing
  `l_r` by `l_r⁻¹` flips `δ_r`, so the closing condition is met by a theorem, not by a trial.
* `hasHamiltonianCycle_of_loop_runs`: the same in `G = P × ℤ₂` composed.

Uniform in the group, the level, the words and `p`; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph Pointwise

/-- The one-pass loop-run word: on block `r` (positions `p r, …, p r + p - 1`) the letters
`l r` (`p - 1` times) and then `s r`. -/
def loopRunWord {M : Type} [Group M] (s l : ℕ → M) (p : ℕ) (a : ℕ) : M :=
  if a % p < p - 1 then l (a / p) else s (a / p)

theorem divMod_block {p : ℕ} (hp : 0 < p) (q i : ℕ) (hi : i < p) :
    (p * q + i) / p = q ∧ (p * q + i) % p = i := by
  constructor
  · rw [add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

section Theta

variable {M : Type} [Group M] {p : ℕ}

theorem theta_one (K : Subgroup M) (θ : M → ZMod p)
    (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b) : θ 1 = 0 := by
  have h := hθ 1 K.one_mem 1 K.one_mem
  rw [mul_one] at h
  linear_combination -h

theorem theta_sub (K : Subgroup M) (θ : M → ZMod p)
    (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b) {x y : M} (hx : x ∈ K) (hy : y ∈ K) :
    θ (x * y⁻¹) = θ x - θ y := by
  have h := hθ (x * y⁻¹) (K.mul_mem hx (K.inv_mem hy)) y hy
  rw [inv_mul_cancel_right] at h
  linear_combination -h

theorem theta_pow (K : Subgroup M) (θ : M → ZMod p)
    (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b) {k : M} (hk : k ∈ K) :
    ∀ n : ℕ, k ^ n ∈ K ∧ θ (k ^ n) = (n : ZMod p) * θ k := by
  intro n
  induction n with
  | zero => simp [K.one_mem, theta_one K θ hθ]
  | succ n ih =>
    refine ⟨K.pow_mem hk _, ?_⟩
    rw [pow_succ, hθ _ ih.1 _ hk, ih.2]
    push_cast
    ring

end Theta

section LoopRun

variable {M : Type} [Group M]

theorem walkProd_loopRun_block {p : ℕ} (hp : 0 < p) (s l : ℕ → M) (q : ℕ) :
    ∀ i, i ≤ p - 1 → walkProd (loopRunWord s l p) (p * q + i) =
      walkProd (loopRunWord s l p) (p * q) * l q ^ i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    obtain ⟨hd, hm⟩ := divMod_block hp q i (by omega)
    have ht : loopRunWord s l p (p * q + i) = l q := by
      simp only [loopRunWord]
      rw [hm, hd, if_pos (by omega)]
    rw [← add_assoc, walkProd_succ, ih (by omega), ht, pow_succ, mul_assoc]

theorem walkProd_loopRun_succ {p : ℕ} (hp : 0 < p) (s l : ℕ → M) (q : ℕ) :
    walkProd (loopRunWord s l p) (p * (q + 1)) =
      walkProd (loopRunWord s l p) (p * q) * l q ^ (p - 1) * s q := by
  have he : p * (q + 1) = p * q + (p - 1) + 1 := by
    rw [mul_add, mul_one]
    generalize p * q = N
    omega
  obtain ⟨hd, hm⟩ := divMod_block hp q (p - 1) (by omega)
  have ht : loopRunWord s l p (p * q + (p - 1)) = s q := by
    simp only [loopRunWord]
    rw [hm, hd, if_neg (lt_irrefl _)]
  rw [he, walkProd_succ, walkProd_loopRun_block hp s l q (p - 1) le_rfl, ht]

variable {p : ℕ} (H K : Subgroup M) (θ : M → ZMod p)

/-- The potential at the start of block `q`: `V_q = walkProd t (p q) * g_q⁻¹ ∈ K` with
`θ V_q = (p - 1) Σ_(r < q) δ_r`. -/
theorem loopRun_potential (hp : 0 < p) (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b)
    (s l : ℕ → M) {m : ℕ} (hu : ∀ r, r < m → walkProd s r * l r * (walkProd s r)⁻¹ ∈ K) :
    ∀ q, q ≤ m → walkProd (loopRunWord s l p) (p * q) * (walkProd s q)⁻¹ ∈ K ∧
      θ (walkProd (loopRunWord s l p) (p * q) * (walkProd s q)⁻¹) =
        ((p - 1 : ℕ) : ZMod p) *
          ∑ r ∈ Finset.range q, θ (walkProd s r * l r * (walkProd s r)⁻¹) := by
  intro q
  induction q with
  | zero => intro _; simp [K.one_mem, theta_one K θ hθ]
  | succ q ih =>
    intro hq
    obtain ⟨hVK, hVθ⟩ := ih (by omega)
    have huq := hu q (by omega)
    obtain ⟨hUK, hUθ⟩ := theta_pow K θ hθ huq (p - 1)
    have hX : walkProd (loopRunWord s l p) (p * (q + 1)) * (walkProd s (q + 1))⁻¹ =
        walkProd (loopRunWord s l p) (p * q) * (walkProd s q)⁻¹ *
          (walkProd s q * l q * (walkProd s q)⁻¹) ^ (p - 1) := by
      rw [walkProd_loopRun_succ hp, walkProd_succ s q, conj_pow]
      group
    rw [hX]
    refine ⟨K.mul_mem hVK hUK, ?_⟩
    rw [hθ _ hVK _ hUK, hVθ, hUθ, Finset.sum_range_succ]
    ring

/-- The potential of every prefix below `p m` over its base vertex `a / p`. -/
theorem loopRun_pot (hp : 0 < p) (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b)
    (s l : ℕ → M) {m : ℕ} (hu : ∀ r, r < m → walkProd s r * l r * (walkProd s r)⁻¹ ∈ K) :
    ∀ a, a < p * m → walkProd (loopRunWord s l p) a * (walkProd s (a / p))⁻¹ ∈ K ∧
      θ (walkProd (loopRunWord s l p) a * (walkProd s (a / p))⁻¹) =
        ((p - 1 : ℕ) : ZMod p) *
            ∑ r ∈ Finset.range (a / p), θ (walkProd s r * l r * (walkProd s r)⁻¹) +
          ((a % p : ℕ) : ZMod p) * θ (walkProd s (a / p) * l (a / p) * (walkProd s (a / p))⁻¹) := by
  intro a ha
  have hq : a / p < m := (Nat.div_lt_iff_lt_mul hp).2 (by rw [mul_comm]; exact ha)
  have hi : a % p ≤ p - 1 := by
    have := Nat.mod_lt a hp
    omega
  have hdec : p * (a / p) + a % p = a := Nat.div_add_mod a p
  obtain ⟨q, hq'⟩ : ∃ q, q = a / p := ⟨_, rfl⟩
  obtain ⟨i, hi'⟩ : ∃ i, i = a % p := ⟨_, rfl⟩
  rw [← hq', ← hi'] at hdec ⊢
  rw [← hq'] at hq
  rw [← hi'] at hi
  obtain ⟨hVK, hVθ⟩ := loopRun_potential K θ hp hθ s l hu q hq.le
  obtain ⟨hUK, hUθ⟩ := theta_pow K θ hθ (hu q hq) i
  have key := walkProd_loopRun_block hp s l q i hi
  rw [hdec] at key
  have hX : walkProd (loopRunWord s l p) a * (walkProd s q)⁻¹ =
      walkProd (loopRunWord s l p) (p * q) * (walkProd s q)⁻¹ *
        (walkProd s q * l q * (walkProd s q)⁻¹) ^ i := by
    rw [key, conj_pow]
    group
  rw [hX]
  refine ⟨K.mul_mem hVK hUK, ?_⟩
  rw [hθ _ hVK _ hUK, hVθ, hUθ]

/-- With every loop value `δ_r ≠ 0` (`p` prime), the prefixes of the one-pass loop-run
word below `p m` lie in distinct right cosets of `H`. -/
theorem loopRun_dist [Fact p.Prime] (hHK : H ≤ K)
    (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b) (hker : ∀ k ∈ K, k ∈ H ↔ θ k = 0)
    (s l : ℕ → M) {m : ℕ}
    (hdistK : ∀ i j, i < m → j < m → walkProd s i * (walkProd s j)⁻¹ ∈ K → i = j)
    (hu : ∀ r, r < m → walkProd s r * l r * (walkProd s r)⁻¹ ∈ K)
    (hδ : ∀ r, r < m → θ (walkProd s r * l r * (walkProd s r)⁻¹) ≠ 0) :
    ∀ a b, a < p * m → b < p * m →
      walkProd (loopRunWord s l p) a * (walkProd (loopRunWord s l p) b)⁻¹ ∈ H → a = b := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hρ : ∀ a, a < p * m → a / p < m := fun a ha =>
    (Nat.div_lt_iff_lt_mul hp).2 (by rw [mul_comm]; exact ha)
  have hpot := loopRun_pot K θ hp hθ s l hu
  refine (schreier_fibre_dist_iff H K hHK (walkProd s) (fun a => a / p) (loopRunWord s l p)
    hdistK hρ (fun a ha => (hpot a ha).1)).2 ?_
  intro a b ha hb hr hab
  have hr' : a / p = b / p := hr
  have hab' : walkProd (loopRunWord s l p) a * (walkProd s (a / p))⁻¹ *
      (walkProd (loopRunWord s l p) b * (walkProd s (b / p))⁻¹)⁻¹ ∈ H := hab
  have hθ0 := (hker _ (K.mul_mem (hpot a ha).1 (K.inv_mem (hpot b hb).1))).1 hab'
  rw [theta_sub K θ hθ (hpot a ha).1 (hpot b hb).1, (hpot a ha).2, (hpot b hb).2, hr'] at hθ0
  have hmul : (((a % p : ℕ) : ZMod p) - ((b % p : ℕ) : ZMod p)) *
      θ (walkProd s (b / p) * l (b / p) * (walkProd s (b / p))⁻¹) = 0 := by
    linear_combination hθ0
  have hc : ((a % p : ℕ) : ZMod p) = ((b % p : ℕ) : ZMod p) := by
    rcases mul_eq_zero.1 hmul with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (hδ _ (hρ b hb))
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_mod] at hc
  calc a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
    _ = p * (b / p) + b % p := by rw [hr', hc]
    _ = b := Nat.div_add_mod b p

/-- If the base word closes in `H` and the loop values sum to `0`, the one-pass loop-run
word closes in `H`. -/
theorem loopRun_close (hp : 0 < p) (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b)
    (hker : ∀ k ∈ K, k ∈ H ↔ θ k = 0) (s l : ℕ → M) {m : ℕ}
    (hu : ∀ r, r < m → walkProd s r * l r * (walkProd s r)⁻¹ ∈ K) (hw : walkProd s m ∈ H)
    (hsum : ∑ r ∈ Finset.range m, θ (walkProd s r * l r * (walkProd s r)⁻¹) = 0) :
    walkProd (loopRunWord s l p) (p * m) ∈ H := by
  obtain ⟨hVK, hVθ⟩ := loopRun_potential K θ hp hθ s l hu m le_rfl
  have hV : walkProd (loopRunWord s l p) (p * m) * (walkProd s m)⁻¹ ∈ H :=
    (hker _ hVK).2 (by rw [hVθ, hsum, mul_zero])
  have hX : walkProd (loopRunWord s l p) (p * m) =
      walkProd (loopRunWord s l p) (p * m) * (walkProd s m)⁻¹ * walkProd s m := by
    group
  rw [hX]
  exact H.mul_mem hV hw

end LoopRun

section Signs

variable {p : ℕ}

/-- The signed sums `Σ_(r < k) ±δ_r` as a finite set. -/
def signSums (δ : ℕ → ZMod p) : ℕ → Finset (ZMod p)
  | 0 => {0}
  | k + 1 => signSums δ k + {δ k, -δ k}

theorem exists_signs_of_mem_signSums (δ : ℕ → ZMod p) :
    ∀ k z, z ∈ signSums δ k →
      ∃ ε : ℕ → Bool, ∑ r ∈ Finset.range k, (if ε r then δ r else -δ r) = z := by
  intro k
  induction k with
  | zero =>
    intro z hz
    simp only [signSums, Finset.mem_singleton] at hz
    exact ⟨fun _ => true, by simp [hz]⟩
  | succ k ih =>
    intro z hz
    simp only [signSums] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hz
    obtain ⟨ε, hε⟩ := ih x hx
    have hsame : ∀ b : Bool, ∑ r ∈ Finset.range k,
        (if (fun r => if r = k then b else ε r) r then δ r else -δ r) =
        ∑ r ∈ Finset.range k, (if ε r then δ r else -δ r) := by
      intro b
      refine Finset.sum_congr rfl fun r hr => ?_
      have : r ≠ k := (Finset.mem_range.1 hr).ne
      simp [this]
    rcases Finset.mem_insert.1 hy with h | h
    · refine ⟨fun r => if r = k then true else ε r, ?_⟩
      rw [Finset.sum_range_succ, hsame, hε, h]
      simp
    · rw [Finset.mem_singleton] at h
      refine ⟨fun r => if r = k then false else ε r, ?_⟩
      rw [Finset.sum_range_succ, hsame, hε, h]
      simp

theorem card_signSums [Fact p.Prime] (hp2 : p ≠ 2) (δ : ℕ → ZMod p) {m : ℕ}
    (hδ : ∀ r, r < m → δ r ≠ 0) :
    ∀ k, k ≤ m → min p (k + 1) ≤ (signSums δ k).card := by
  have hp : p.Prime := Fact.out
  intro k
  induction k with
  | zero =>
    intro _
    simp only [signSums, Finset.card_singleton]
    omega
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hne : (signSums δ k).Nonempty := by
      rw [← Finset.card_pos]
      have := hp.pos
      omega
    have hδk := hδ k (by omega)
    have hneg : δ k ≠ -δ k := by
      intro h
      have h2 : (2 : ZMod p) * δ k = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2 with h' | h'
      · have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h'
        rw [ZMod.natCast_eq_zero_iff] at this
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
        exact hp2 this
      · exact hδk h'
    have hcard2 : ({δ k, -δ k} : Finset (ZMod p)).card = 2 := Finset.card_pair hneg
    have hcd := ZMod.cauchy_davenport hp hne
      (Finset.insert_nonempty (δ k) ({-δ k} : Finset (ZMod p)))
    rw [hcard2] at hcd
    simp only [signSums]
    omega

/-- **The sign law.** For an odd prime `p` and `m ≥ p - 1` nonzero values `δ_r`, some
choice of signs has sum `0` (Cauchy–Davenport). -/
theorem exists_signs_sum_zero [Fact p.Prime] (hp2 : p ≠ 2) (δ : ℕ → ZMod p) {m : ℕ}
    (hδ : ∀ r, r < m → δ r ≠ 0) (hm : p - 1 ≤ m) :
    ∃ ε : ℕ → Bool, ∑ r ∈ Finset.range m, (if ε r then δ r else -δ r) = 0 := by
  have hc := card_signSums hp2 δ hδ m le_rfl
  have hle : (signSums δ m).card ≤ p := by
    have := Finset.card_le_univ (signSums δ m)
    rwa [ZMod.card] at this
  have huniv : signSums δ m = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card]
    omega
  exact exists_signs_of_mem_signSums δ m 0 (by rw [huniv]; exact Finset.mem_univ _)

end Signs

/-- **The full-run cover step.** Let `p` be an odd prime, `P` a finite `p`-group,
`(x, ζ) ∈ S`, `H ≤ K ≤ P` with `|K| = p |H|` and `2 |P| = m |K|`, `θ: P → ZMod p` additive on `K`
with zeros `H` in `K`, `s` a base word whose prefixes `r < m` lie in distinct right cosets of
`K × 1` and whose product lies in `H × 1`, and `l r` labels with `g_r * l r * g_r⁻¹ ∈ K × 1` of
nonzero value and value sum `0`. If the reach condition holds for the one-pass
loop-run word at the level `H`, then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_loop_runs {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (H K : Subgroup P) (hHK : H ≤ K)
    (θ : P → ZMod p) (hθ : ∀ a ∈ K, ∀ b ∈ K, θ (a * b) = θ a + θ b)
    (hker : ∀ k ∈ K, k ∈ H ↔ θ k = 0)
    (h3 : 3 ≤ 2 * Nat.card P) {m : ℕ} (hm0 : 0 < m)
    (hcardK : 2 * Nat.card P = m * Nat.card K) (hcardHK : Nat.card K = p * Nat.card H)
    (s l : ℕ → P × C2)
    (hdistK : ∀ i j, i < m → j < m → (walkProd s i * (walkProd s j)⁻¹).1 ∈ K →
      (walkProd s i * (walkProd s j)⁻¹).2 = 1 → i = j)
    (hwH1 : (walkProd s m).1 ∈ H) (hwH2 : (walkProd s m).2 = 1)
    (hs : ∀ r, r < m → s r ∈ S ∨ (s r)⁻¹ ∈ S) (hl : ∀ r, r < m → l r ∈ S ∨ (l r)⁻¹ ∈ S)
    (hu : ∀ r, r < m → (walkProd s r * l r * (walkProd s r)⁻¹).1 ∈ K ∧
      (walkProd s r * l r * (walkProd s r)⁻¹).2 = 1)
    (hδ : ∀ r, r < m → θ (walkProd s r * l r * (walkProd s r)⁻¹).1 ≠ 0)
    (hsum : ∑ r ∈ Finset.range m, θ (walkProd s r * l r * (walkProd s r)⁻¹).1 = 0)
    (hgen : H ≤ Subgroup.closure
      {y | y = (walkProd (loopRunWord s l p) (p * m)).1 ∨ ∃ i, i < p * m ∧
        (loopRunWord s l p i = ((x, zeta) : P × C2) ∨
          loopRunWord s l p i = ((x, zeta) : P × C2)⁻¹) ∧
          (walkProd (loopRunWord s l p) i).1 * x * ((walkProd (loopRunWord s l p) i).1)⁻¹ ∈ H ∧
          y = (walkProd (loopRunWord s l p) i).1 * x *
            ((walkProd (loopRunWord s l p) i).1)⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hmemH : ∀ y : P × C2, y ∈ H.prod (⊥ : Subgroup C2) ↔ y.1 ∈ H ∧ y.2 = 1 := by
    intro y
    rw [Subgroup.mem_prod, Subgroup.mem_bot]
  have hmemK : ∀ y : P × C2, y ∈ K.prod (⊥ : Subgroup C2) ↔ y.1 ∈ K ∧ y.2 = 1 := by
    intro y
    rw [Subgroup.mem_prod, Subgroup.mem_bot]
  have hHK' : H.prod (⊥ : Subgroup C2) ≤ K.prod ⊥ := fun y hy =>
    (hmemK y).2 ⟨hHK ((hmemH y).1 hy).1, ((hmemH y).1 hy).2⟩
  have hθ' : ∀ a ∈ K.prod (⊥ : Subgroup C2), ∀ b ∈ K.prod (⊥ : Subgroup C2),
      θ (a * b).1 = θ a.1 + θ b.1 := fun a ha b hb =>
    hθ a.1 ((hmemK a).1 ha).1 b.1 ((hmemK b).1 hb).1
  have hker' : ∀ k ∈ K.prod (⊥ : Subgroup C2), k ∈ H.prod (⊥ : Subgroup C2) ↔ θ k.1 = 0 := by
    intro k hk
    rw [hmemH, ← hker k.1 ((hmemK k).1 hk).1]
    exact ⟨fun h => h.1, fun h => ⟨h, ((hmemK k).1 hk).2⟩⟩
  have hu' : ∀ r, r < m → walkProd s r * l r * (walkProd s r)⁻¹ ∈ K.prod (⊥ : Subgroup C2) :=
    fun r hr => (hmemK _).2 (hu r hr)
  have hdist := loopRun_dist (H.prod ⊥) (K.prod ⊥) (fun y => θ y.1) hHK' hθ' hker' s l
    (fun i j hi hj h => hdistK i j hi hj ((hmemK _).1 h).1 ((hmemK _).1 h).2) hu' hδ
  have hclose := loopRun_close (H.prod ⊥) (K.prod ⊥) (fun y => θ y.1) hp hθ' hker' s l hu'
    ((hmemH _).2 ⟨hwH1, hwH2⟩) hsum
  have ht : ∀ j, j < p * m → loopRunWord s l p j ∈ S ∨ (loopRunWord s l p j)⁻¹ ∈ S := by
    intro j hj
    have hq : j / p < m := (Nat.div_lt_iff_lt_mul hp).2 (by rw [mul_comm]; exact hj)
    unfold loopRunWord
    split_ifs
    · exact hl _ hq
    · exact hs _ hq
  refine hasHamiltonianCycle_of_schreier_word hp2 hP S x hx H h3 (Nat.mul_pos hp hm0) ?_
    (loopRunWord s l p) ht
    (fun i j hi hj h1 h2 => hdist i j hi hj ((hmemH _).2 ⟨h1, h2⟩))
    ((hmemH _).1 hclose).1 ((hmemH _).1 hclose).2 hgen
  rw [hcardK, hcardHK]
  ring

end CayleyPGroupTimesTwo
