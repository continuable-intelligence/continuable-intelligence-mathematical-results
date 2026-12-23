import CayleyPGroupTimesTwo.DoubleBand

set_option autoImplicit false

/-!
# The double band with a mixed parity class

`hasHamiltonianCycle_of_double_band` needs a profile `h` with two conditions on the per-period
moves of its bands, `ψ (w · WL (2k)) ≠ 1` and `ψ (w · WU (2k)) ≠ 1`. This file removes the two
conditions: the profile is `1` except at one or two blocks, and the heights there are chosen by
a written rule among at most three candidates, of which at most two are excluded.

With `γ j = c⁻¹ (t j)⁻¹ c (t j)` (`twist c t j`, central of exponent `p`) and the odd positions
`2 i + 1` (`i < k`) of the cycle of `K` (the parity class of the last position `2k - 1`):

* `hasHamiltonianCycle_of_double_band_bumps`: the profile `h = 1 + a₀ [block i₀ + 1] +
  a₁ [block i₁ + 1]` (`i₀ ≠ i₁`), with `WL (2k) = γ (2 i₀ + 1) ^ a₀ · γ (2 i₁ + 1) ^ a₁` and
  `WU (2k) = U₁ · WL (2k)` (`U₁` the upper move of the profile `1`).
* `hasHamiltonianCycle_of_mixed_single`: `R ≥ 4` and one odd position `2 i₀ + 1` with
  `ψ (γ (2 i₀ + 1)) ≠ 1`; the candidates are `a₀ ∈ {0, 1, 2}` (`ψ γ` has order `p ≥ 3`).
* `hasHamiltonianCycle_of_mixed_pair`: `R ≥ 3` and two odd positions with
  `ψ (γ (2 i₀ + 1)) ≠ 1`, `ψ (γ (2 i₁ + 1)) ≠ 1`; the candidates are `(a₀, a₁)` in
  `{(0,0), (1,0), (1,1)}` or, when `ψ (γ₀ γ₁) = 1`, in `{(0,0), (1,0), (0,1)}`.

Consequence: the residual of the double band is exactly the case in which, for
every rotation of the cycle of `K` whose last twist is nontrivial, every twist of the parity class
of the last position lies in `ker ψ = ⟨γ_last⟩` (`R ≥ 4`), or all but at most one of them do
(`R = 3`). The choice among three candidates is a pigeonhole argument
(`exists_good_of_three`), not a search; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section Products

variable {G : Type} [Group G]

/-- The twist of the label `t j` by the layer label `c`: `c⁻¹ (t j)⁻¹ c (t j)`. -/
def twist (c : G) (t : ℕ → G) (j : ℕ) : G := c⁻¹ * (t j)⁻¹ * c * t j

/-- Exchange of two middle factors that commute. -/
theorem mul_mul_mul_comm_of_eq {a b x y : G} (h : b * x = x * b) :
    a * b * (x * y) = a * x * (b * y) := by
  rw [mul_assoc, ← mul_assoc b x y, h, mul_assoc, ← mul_assoc a x]

/-- Products of powers of central elements split over a sum of exponents. -/
theorem walkProd_pow_add {γ : ℕ → G} (hγ : ∀ j g, g * γ j = γ j * g) (e f : ℕ → ℕ) (n : ℕ) :
    walkProd (fun j => γ j ^ (e j + f j)) n =
      walkProd (fun j => γ j ^ e j) n * walkProd (fun j => γ j ^ f j) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hB : ∀ g : G, g * γ n ^ e n = γ n ^ e n * g := fun g =>
      ((show Commute g (γ n) from hγ n g).pow_right (e n)).eq
    rw [walkProd_succ, walkProd_succ, walkProd_succ, ih]
    simp only [pow_add]
    exact mul_mul_mul_comm_of_eq (hB _)

/-- A product of powers whose exponents vanish outside one position `j₀ < n`. -/
theorem walkProd_pow_single (γ : ℕ → G) (e : ℕ → ℕ) {j₀ n : ℕ} (hj : j₀ < n)
    (he : ∀ j, j < n → j ≠ j₀ → e j = 0) :
    walkProd (fun j => γ j ^ e j) n = γ j₀ ^ e j₀ := by
  have key : ∀ m, m ≤ n →
      walkProd (fun j => γ j ^ e j) m = if j₀ < m then γ j₀ ^ e j₀ else 1 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      simp only [walkProd_succ]
      rw [ih (by omega)]
      by_cases hmj : m = j₀
      · subst hmj
        simp
      · rw [he m (by omega) hmj, pow_zero, mul_one]
        by_cases h1 : j₀ < m
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
  rw [key n le_rfl, if_pos hj]

/-- **Pigeonhole for two exclusions.** Among three elements with pairwise distinct values, one
`m` has `X m ≠ 1` and `Y m ≠ 1` (each condition excludes at most one candidate). -/
theorem exists_good_of_three {M : Type} [Group M] (X Y m₀ m₁ m₂ : M) (h01 : m₀ ≠ m₁)
    (h02 : m₀ ≠ m₂) (h12 : m₁ ≠ m₂) :
    (X * m₀ ≠ 1 ∧ Y * m₀ ≠ 1) ∨ (X * m₁ ≠ 1 ∧ Y * m₁ ≠ 1) ∨ (X * m₂ ≠ 1 ∧ Y * m₂ ≠ 1) := by
  have key : ∀ Z a b : M, Z * a = 1 → Z * b = 1 → a = b := fun Z a b ha hb =>
    mul_left_cancel (ha.trans hb.symm)
  by_cases x0 : X * m₀ = 1
  · have x1 : X * m₁ ≠ 1 := fun h => h01 (key X _ _ x0 h)
    have x2 : X * m₂ ≠ 1 := fun h => h02 (key X _ _ x0 h)
    by_cases y1 : Y * m₁ = 1
    · have y2 : Y * m₂ ≠ 1 := fun h => h12 (key Y _ _ y1 h)
      exact Or.inr (Or.inr ⟨x2, y2⟩)
    · exact Or.inr (Or.inl ⟨x1, y1⟩)
  · by_cases y0 : Y * m₀ = 1
    · by_cases x1 : X * m₁ = 1
      · have x2 : X * m₂ ≠ 1 := fun h => h12 (key X _ _ x1 h)
        have y2 : Y * m₂ ≠ 1 := fun h => h02 (key Y _ _ y0 h)
        exact Or.inr (Or.inr ⟨x2, y2⟩)
      · have y1 : Y * m₁ ≠ 1 := fun h => h01 (key Y _ _ y0 h)
        exact Or.inr (Or.inl ⟨x1, y1⟩)
    · exact Or.inl ⟨x0, y0⟩

/-- An element `g ≠ 1` with `g ^ p = 1`, `p` an odd prime, has `g ^ 2 ≠ 1`. -/
theorem sq_ne_one_of_pow_prime {M : Type} [Monoid M] {g : M} {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hg : g ≠ 1) (hgp : g ^ p = 1) : g ^ 2 ≠ 1 := by
  intro h2
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hgp)
  rw [Nat.Coprime.gcd_eq_one hcop] at hd
  exact hg (orderOf_eq_one_iff.1 (Nat.dvd_one.1 hd))

end Products

section Group

variable {G : Type} [Group G]

/-- Twists of labels that commute with `c` modulo `ker (θ ∘ ψ)` lie in that kernel. -/
theorem twist_mem_ker {G₁ Q : Type} [Group G₁] [Group Q] (ψ : G →* G₁) (θ : G₁ →* Q) {c : G}
    {t : ℕ → G} (hcomm : ∀ j, θ (ψ c) * θ (ψ (t j)) = θ (ψ (t j)) * θ (ψ c)) (m : ℕ) :
    θ (ψ (twist c t m)) = 1 := by
  simp only [twist, map_mul, map_inv]
  calc (θ (ψ c))⁻¹ * (θ (ψ (t m)))⁻¹ * θ (ψ c) * θ (ψ (t m))
      = (θ (ψ c))⁻¹ * ((θ (ψ (t m)))⁻¹ * (θ (ψ c) * θ (ψ (t m)))) := by
        simp only [mul_assoc]
    _ = 1 := by rw [hcomm m, inv_mul_cancel_left, inv_mul_cancel]

/-- `(i + 1) mod k` for `i < k`. -/
theorem succ_mod_of_lt {i k : ℕ} (hi : i < k) :
    (i + 1) % k = if i + 1 = k then 0 else i + 1 := by
  split_ifs with h1
  · rw [h1, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- `i ↦ (i + 1) mod k` is injective on `[0, k)`. -/
theorem succ_mod_inj {i i' k : ℕ} (hi : i < k) (hi' : i' < k) :
    (i + 1) % k = (i' + 1) % k ↔ i = i' := by
  rw [succ_mod_of_lt hi, succ_mod_of_lt hi']
  by_cases h1 : i + 1 = k <;> by_cases h2 : i' + 1 = k
  · rw [if_pos h1, if_pos h2]; omega
  · rw [if_pos h1, if_neg h2]; omega
  · rw [if_neg h1, if_pos h2]; omega
  · rw [if_neg h1, if_neg h2]; omega

/-- **The double band with two bumps.** The hypotheses of `hasHamiltonianCycle_of_double_band`
without the profile; the profile is `1` except at the blocks `i₀ + 1`, `i₁ + 1` (mod `k`), of
heights `1 + a₀`, `1 + a₁`. The two conditions on the moves of the bands read
`ψ (w · γ₀ ^ a₀ γ₁ ^ a₁) ≠ 1` and `ψ (w · U₁ · γ₀ ^ a₀ γ₁ ^ a₁) ≠ 1`, with
`γ₀ = twist c t (2 i₀ + 1)`, `γ₁ = twist c t (2 i₁ + 1)` and `U₁` the upper move of the
profile `1`. -/
theorem hasHamiltonianCycle_of_double_band_bumps {G₁ Q : Type} [Group G₁] [Group Q] [Fintype G]
    [DecidableEq G] [Fintype G₁] (ψ : G →* G₁) (hψ : Function.Surjective ψ) {p : ℕ}
    (hp : p.Prime) (hcardker : Nat.card ψ.ker = p) (θ : G₁ →* Q)
    (hcen : ∀ x, θ (ψ x) = 1 → ∀ g : G, g * x = x * g)
    (hexp : ∀ x, θ (ψ x) = 1 → x ^ p = 1)
    (S : Set G) {c : G} (hc : c ∈ S) (K : Subgroup Q) {k R : ℕ} (hk : 1 ≤ k)
    (t : ℕ → G) (ht : ∀ j, t j ∈ S ∨ (t j)⁻¹ ∈ S) (htper : ∀ j, t (j + 2 * k) = t j)
    (htK : ∀ j, θ (ψ (t j)) ∈ K)
    (hcomm : ∀ j, θ (ψ c) * θ (ψ (t j)) = θ (ψ (t j)) * θ (ψ c))
    (htclose : θ (ψ (walkProd t (2 * k))) = 1)
    (htinj : ∀ j j', j < 2 * k → j' < 2 * k →
      θ (ψ (walkProd t j)) = θ (ψ (walkProd t j')) → j = j')
    (hcK : ∀ e, 0 < e → e < R → θ (ψ c) ^ e ∉ K)
    (hcard : Fintype.card G₁ = 2 * (k * p) * R)
    (hlast : ψ (twist c t (2 * k - 1)) = 1) (hlast1 : twist c t (2 * k - 1) ≠ 1)
    {i₀ i₁ a₀ a₁ : ℕ} (hi₀ : i₀ < k) (hi₁ : i₁ < k) (hne : i₀ ≠ i₁)
    (ha₀ : 1 + a₀ < R) (ha₁ : 1 + a₁ < R)
    (hX : ψ (walkProd t (2 * k) *
      (twist c t (2 * i₀ + 1) ^ a₀ * twist c t (2 * i₁ + 1) ^ a₁)) ≠ 1)
    (hY : ψ (walkProd t (2 * k) *
      (walkProd (fun j => twist c t j ^ bandHi (fun _ => 1) R j) (2 * k) *
        (twist c t (2 * i₀ + 1) ^ a₀ * twist c t (2 * i₁ + 1) ^ a₁))) ≠ 1)
    (h3 : 3 ≤ Fintype.card G) : HasHamiltonianCycle (mulCayley S) := by
  have hγc : ∀ m g, g * twist c t m = twist c t m * g := fun m =>
    hcen _ (twist_mem_ker ψ θ hcomm m)
  -- the profile
  set h : ℕ → ℕ := fun i => 1 + (if i % k = (i₀ + 1) % k then a₀ else 0) +
      (if i % k = (i₁ + 1) % k then a₁ else 0) with hhdef
  have hhper : ∀ i, h (i + k) = h i := fun i => by
    simp only [hhdef, Nat.add_mod_right]
  have hh : ∀ i, 1 ≤ h i ∧ h i < R := by
    intro i
    refine ⟨by simp only [hhdef]; omega, ?_⟩
    simp only [hhdef]
    by_cases h0 : i % k = (i₀ + 1) % k
    · have h1 : ¬ i % k = (i₁ + 1) % k := fun h1 =>
        hne ((succ_mod_inj hi₀ hi₁).1 (h0.symm.trans h1))
      rw [if_pos h0, if_neg h1]
      omega
    · rw [if_neg h0]
      split_ifs <;> omega
  -- the exponents of the bands
  have hlo : ∀ j, j < 2 * k → bandLo h j =
      (if j = 2 * i₀ + 1 then a₀ else 0) + (if j = 2 * i₁ + 1 then a₁ else 0) := by
    intro j hj
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [bandLo_even]
      split_ifs <;> omega
    · rw [bandLo_odd]
      have hi : i < k := by omega
      have c0 := succ_mod_inj hi hi₀
      have c1 := succ_mod_inj hi hi₁
      simp only [hhdef]
      by_cases d0 : i = i₀ <;> by_cases d1 : i = i₁
      · exact absurd (d0.symm.trans d1) hne
      · rw [if_pos (c0.2 d0), if_neg (fun h => d1 (c1.1 h)),
          if_pos (show 2 * i + 1 = 2 * i₀ + 1 by omega),
          if_neg (show ¬ (2 * i + 1 = 2 * i₁ + 1) by omega)]
        omega
      · rw [if_neg (fun h => d0 (c0.1 h)), if_pos (c1.2 d1),
          if_neg (show ¬ (2 * i + 1 = 2 * i₀ + 1) by omega),
          if_pos (show 2 * i + 1 = 2 * i₁ + 1 by omega)]
        omega
      · rw [if_neg (fun h => d0 (c0.1 h)), if_neg (fun h => d1 (c1.1 h)),
          if_neg (show ¬ (2 * i + 1 = 2 * i₀ + 1) by omega),
          if_neg (show ¬ (2 * i + 1 = 2 * i₁ + 1) by omega)]
  have hhi : ∀ j, bandHi h R j = bandHi (fun _ => 1) R j + bandLo h j := by
    intro j
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · simp only [bandHi_even, bandLo_even, add_zero]
    · simp only [bandHi_odd, bandLo_odd]
      have := (hh (i + 1)).1
      omega
  have hWL0 : walkProd (fun j => twist c t j ^ bandLo h j) (2 * k) =
      walkProd (fun j => twist c t j ^
        ((if j = 2 * i₀ + 1 then a₀ else 0) + (if j = 2 * i₁ + 1 then a₁ else 0))) (2 * k) :=
    walkProd_congr (fun j hj => by simp only [hlo j hj])
  have hWL : walkProd (fun j => twist c t j ^ bandLo h j) (2 * k) =
      twist c t (2 * i₀ + 1) ^ a₀ * twist c t (2 * i₁ + 1) ^ a₁ := by
    rw [hWL0, walkProd_pow_add hγc (fun j => if j = 2 * i₀ + 1 then a₀ else 0)
        (fun j => if j = 2 * i₁ + 1 then a₁ else 0),
      walkProd_pow_single (twist c t) (fun j => if j = 2 * i₀ + 1 then a₀ else 0)
        (show 2 * i₀ + 1 < 2 * k by omega) (fun j _ hj => if_neg hj),
      walkProd_pow_single (twist c t) (fun j => if j = 2 * i₁ + 1 then a₁ else 0)
        (show 2 * i₁ + 1 < 2 * k by omega) (fun j _ hj => if_neg hj)]
    simp
  have hWU0 : walkProd (fun j => twist c t j ^ bandHi h R j) (2 * k) =
      walkProd (fun j => twist c t j ^ (bandHi (fun _ => 1) R j + bandLo h j)) (2 * k) :=
    walkProd_congr (fun j _ => by simp only [hhi j])
  have hWU : walkProd (fun j => twist c t j ^ bandHi h R j) (2 * k) =
      walkProd (fun j => twist c t j ^ bandHi (fun _ => 1) R j) (2 * k) *
        (twist c t (2 * i₀ + 1) ^ a₀ * twist c t (2 * i₁ + 1) ^ a₁) := by
    rw [hWU0, walkProd_pow_add hγc (fun j => bandHi (fun _ => 1) R j) (fun j => bandLo h j),
      hWL]
  refine hasHamiltonianCycle_of_double_band ψ hψ hp hcardker θ hcen hexp S hc K hk t ht htper htK
    hcomm htclose htinj hcK hcard h hhper hh hlast hlast1 ?_ ?_ h3
  · change ψ (walkProd t (2 * k) * walkProd (fun j => twist c t j ^ bandLo h j) (2 * k)) ≠ 1
    rw [hWL]
    exact hX
  · change ψ (walkProd t (2 * k) * walkProd (fun j => twist c t j ^ bandHi h R j) (2 * k)) ≠ 1
    rw [hWU]
    exact hY

/-- **Double band with one mixed position (`R ≥ 4`).** The hypotheses of
`hasHamiltonianCycle_of_double_band` without the profile and its two conditions, `p` odd,
`R ≥ 4`, and one odd position `2 i₀ + 1 < 2k` whose twist is not in `ker ψ`. Then `mulCayley S`
has a Hamiltonian cycle: the block `i₀ + 1` gets the height `1 + a₀`, `a₀ ∈ {0, 1, 2}`, chosen by
`exists_good_of_three`. -/
theorem hasHamiltonianCycle_of_mixed_single {G₁ Q : Type} [Group G₁] [Group Q] [Fintype G]
    [DecidableEq G] [Fintype G₁] (ψ : G →* G₁) (hψ : Function.Surjective ψ) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcardker : Nat.card ψ.ker = p) (θ : G₁ →* Q)
    (hcen : ∀ x, θ (ψ x) = 1 → ∀ g : G, g * x = x * g)
    (hexp : ∀ x, θ (ψ x) = 1 → x ^ p = 1)
    (S : Set G) {c : G} (hc : c ∈ S) (K : Subgroup Q) {k R : ℕ} (hk : 1 ≤ k)
    (t : ℕ → G) (ht : ∀ j, t j ∈ S ∨ (t j)⁻¹ ∈ S) (htper : ∀ j, t (j + 2 * k) = t j)
    (htK : ∀ j, θ (ψ (t j)) ∈ K)
    (hcomm : ∀ j, θ (ψ c) * θ (ψ (t j)) = θ (ψ (t j)) * θ (ψ c))
    (htclose : θ (ψ (walkProd t (2 * k))) = 1)
    (htinj : ∀ j j', j < 2 * k → j' < 2 * k →
      θ (ψ (walkProd t j)) = θ (ψ (walkProd t j')) → j = j')
    (hcK : ∀ e, 0 < e → e < R → θ (ψ c) ^ e ∉ K)
    (hcard : Fintype.card G₁ = 2 * (k * p) * R) (hR : 4 ≤ R)
    (hlast : ψ (twist c t (2 * k - 1)) = 1) (hlast1 : twist c t (2 * k - 1) ≠ 1)
    {i₀ : ℕ} (hi₀ : i₀ < k) (hg : ψ (twist c t (2 * i₀ + 1)) ≠ 1)
    (h3 : 3 ≤ Fintype.card G) : HasHamiltonianCycle (mulCayley S) := by
  have hi₀' : i₀ + 1 < k := by
    by_contra hcon
    have he : 2 * i₀ + 1 = 2 * k - 1 := by omega
    exact hg (by rw [he]; exact hlast)
  set γ₀ := twist c t (2 * i₀ + 1) with hγ₀
  set γ₁ := twist c t (2 * (k - 1) + 1) with hγ₁
  set w := walkProd t (2 * k) with hw
  set U := walkProd (fun j => twist c t j ^ bandHi (fun _ => 1) R j) (2 * k) with hU
  have hγp : γ₀ ^ p = 1 := hexp _ (twist_mem_ker ψ θ hcomm (2 * i₀ + 1))
  have hgp : ψ γ₀ ^ p = 1 := by rw [← map_pow, hγp, map_one]
  have hsq : ψ γ₀ ^ 2 ≠ 1 := sq_ne_one_of_pow_prime hp hp2 hg hgp
  have core : ∀ a₀, a₀ ≤ 2 → ψ w * ψ (γ₀ ^ a₀) ≠ 1 → ψ (w * U) * ψ (γ₀ ^ a₀) ≠ 1 →
      HasHamiltonianCycle (mulCayley S) := by
    intro a₀ ha hX hY
    refine hasHamiltonianCycle_of_double_band_bumps ψ hψ hp hcardker θ hcen hexp S hc K hk t ht
      htper htK hcomm htclose htinj hcK hcard hlast hlast1 (i₀ := i₀) (i₁ := k - 1) (a₀ := a₀)
      (a₁ := 0) hi₀ (by omega) (by omega) (by omega) (by omega) ?_ ?_ h3
    · rw [pow_zero, mul_one, map_mul]
      exact hX
    · rw [pow_zero, mul_one, ← mul_assoc w U, map_mul]
      exact hY
  have d01 : ψ (γ₀ ^ 0) ≠ ψ (γ₀ ^ 1) := by
    rw [pow_zero, pow_one, map_one]
    exact fun h => hg h.symm
  have d02 : ψ (γ₀ ^ 0) ≠ ψ (γ₀ ^ 2) := by
    rw [pow_zero, map_one, map_pow]
    exact fun h => hsq h.symm
  have d12 : ψ (γ₀ ^ 1) ≠ ψ (γ₀ ^ 2) := by
    rw [pow_one, map_pow, pow_two]
    intro h
    exact hg (mul_left_cancel ((mul_one (ψ γ₀)).trans h)).symm
  rcases exists_good_of_three (ψ w) (ψ (w * U)) _ _ _ d01 d02 d12 with
    ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact core 0 (by omega) hX hY
  · exact core 1 (by omega) hX hY
  · exact core 2 le_rfl hX hY

/-- **Double band with two mixed positions (`R ≥ 3`).** The hypotheses of
`hasHamiltonianCycle_of_double_band` without the profile and its two conditions, `p` odd,
`R ≥ 3`, and two distinct odd positions `2 i₀ + 1`, `2 i₁ + 1 < 2k` whose twists are not in
`ker ψ`. Then `mulCayley S` has a Hamiltonian cycle (heights `1 + a₀`, `1 + a₁`,
`a₀, a₁ ∈ {0, 1}`, chosen by `exists_good_of_three`). -/
theorem hasHamiltonianCycle_of_mixed_pair {G₁ Q : Type} [Group G₁] [Group Q] [Fintype G]
    [DecidableEq G] [Fintype G₁] (ψ : G →* G₁) (hψ : Function.Surjective ψ) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcardker : Nat.card ψ.ker = p) (θ : G₁ →* Q)
    (hcen : ∀ x, θ (ψ x) = 1 → ∀ g : G, g * x = x * g)
    (hexp : ∀ x, θ (ψ x) = 1 → x ^ p = 1)
    (S : Set G) {c : G} (hc : c ∈ S) (K : Subgroup Q) {k R : ℕ} (hk : 1 ≤ k)
    (t : ℕ → G) (ht : ∀ j, t j ∈ S ∨ (t j)⁻¹ ∈ S) (htper : ∀ j, t (j + 2 * k) = t j)
    (htK : ∀ j, θ (ψ (t j)) ∈ K)
    (hcomm : ∀ j, θ (ψ c) * θ (ψ (t j)) = θ (ψ (t j)) * θ (ψ c))
    (htclose : θ (ψ (walkProd t (2 * k))) = 1)
    (htinj : ∀ j j', j < 2 * k → j' < 2 * k →
      θ (ψ (walkProd t j)) = θ (ψ (walkProd t j')) → j = j')
    (hcK : ∀ e, 0 < e → e < R → θ (ψ c) ^ e ∉ K)
    (hcard : Fintype.card G₁ = 2 * (k * p) * R) (hR : 3 ≤ R)
    (hlast : ψ (twist c t (2 * k - 1)) = 1) (hlast1 : twist c t (2 * k - 1) ≠ 1)
    {i₀ i₁ : ℕ} (hi₀ : i₀ < k) (hi₁ : i₁ < k) (hne : i₀ ≠ i₁)
    (hg₀ : ψ (twist c t (2 * i₀ + 1)) ≠ 1) (hg₁ : ψ (twist c t (2 * i₁ + 1)) ≠ 1)
    (h3 : 3 ≤ Fintype.card G) : HasHamiltonianCycle (mulCayley S) := by
  set γ₀ := twist c t (2 * i₀ + 1) with hγ₀
  set γ₁ := twist c t (2 * i₁ + 1) with hγ₁
  set w := walkProd t (2 * k) with hw
  set U := walkProd (fun j => twist c t j ^ bandHi (fun _ => 1) R j) (2 * k) with hU
  have hγp : γ₀ ^ p = 1 := hexp _ (twist_mem_ker ψ θ hcomm (2 * i₀ + 1))
  have hgp : ψ γ₀ ^ p = 1 := by rw [← map_pow, hγp, map_one]
  have hsq : ψ γ₀ ^ 2 ≠ 1 := sq_ne_one_of_pow_prime hp hp2 hg₀ hgp
  have core : ∀ a₀ a₁, a₀ ≤ 1 → a₁ ≤ 1 → ψ w * ψ (γ₀ ^ a₀ * γ₁ ^ a₁) ≠ 1 →
      ψ (w * U) * ψ (γ₀ ^ a₀ * γ₁ ^ a₁) ≠ 1 → HasHamiltonianCycle (mulCayley S) := by
    intro a₀ a₁ ha₀ ha₁ hX hY
    refine hasHamiltonianCycle_of_double_band_bumps ψ hψ hp hcardker θ hcen hexp S hc K hk t ht
      htper htK hcomm htclose htinj hcK hcard hlast hlast1 (a₀ := a₀) (a₁ := a₁) hi₀ hi₁ hne
      (by omega) (by omega) ?_ ?_ h3
    · rw [map_mul]
      exact hX
    · rw [← mul_assoc w U, map_mul]
      exact hY
  have e00 : γ₀ ^ 0 * γ₁ ^ 0 = 1 := by rw [pow_zero, pow_zero, mul_one]
  have e10 : γ₀ ^ 1 * γ₁ ^ 0 = γ₀ := by rw [pow_one, pow_zero, mul_one]
  have e01 : γ₀ ^ 0 * γ₁ ^ 1 = γ₁ := by rw [pow_one, pow_zero, one_mul]
  have e11 : γ₀ ^ 1 * γ₁ ^ 1 = γ₀ * γ₁ := by rw [pow_one, pow_one]
  by_cases hs : ψ (γ₀ * γ₁) = 1
  · have d01 : ψ (γ₀ ^ 0 * γ₁ ^ 0) ≠ ψ (γ₀ ^ 1 * γ₁ ^ 0) := by
      rw [e00, e10, map_one]
      exact fun h => hg₀ h.symm
    have d02 : ψ (γ₀ ^ 0 * γ₁ ^ 0) ≠ ψ (γ₀ ^ 0 * γ₁ ^ 1) := by
      rw [e00, e01, map_one]
      exact fun h => hg₁ h.symm
    have d12 : ψ (γ₀ ^ 1 * γ₁ ^ 0) ≠ ψ (γ₀ ^ 0 * γ₁ ^ 1) := by
      rw [e10, e01]
      intro h
      apply hsq
      rw [pow_two]
      nth_rewrite 2 [h]
      rw [← map_mul]
      exact hs
    rcases exists_good_of_three (ψ w) (ψ (w * U)) _ _ _ d01 d02 d12 with
      ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩
    · exact core 0 0 (by omega) (by omega) hX hY
    · exact core 1 0 le_rfl (by omega) hX hY
    · exact core 0 1 (by omega) le_rfl hX hY
  · have d01 : ψ (γ₀ ^ 0 * γ₁ ^ 0) ≠ ψ (γ₀ ^ 1 * γ₁ ^ 0) := by
      rw [e00, e10, map_one]
      exact fun h => hg₀ h.symm
    have d02 : ψ (γ₀ ^ 0 * γ₁ ^ 0) ≠ ψ (γ₀ ^ 1 * γ₁ ^ 1) := by
      rw [e00, e11, map_one]
      exact fun h => hs h.symm
    have d12 : ψ (γ₀ ^ 1 * γ₁ ^ 0) ≠ ψ (γ₀ ^ 1 * γ₁ ^ 1) := by
      rw [e10, e11, map_mul]
      intro h
      exact hg₁ (mul_left_cancel ((mul_one (ψ γ₀)).trans h)).symm
    rcases exists_good_of_three (ψ w) (ψ (w * U)) _ _ _ d01 d02 d12 with
      ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩
    · exact core 0 0 (by omega) (by omega) hX hY
    · exact core 1 0 le_rfl (by omega) hX hY
    · exact core 1 1 le_rfl le_rfl hX hY

end Group

end CayleyPGroupTimesTwo
