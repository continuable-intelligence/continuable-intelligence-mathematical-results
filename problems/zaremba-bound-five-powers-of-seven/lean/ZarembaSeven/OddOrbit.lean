import ZarembaSeven.Sanity

set_option autoImplicit false

namespace ZarembaSeven

/-! One odd tower for `OddTower`.

The statement `OddTower` asks for infinitely many odd exponents `c` with
`IsZaremba 5 (7 ^ c)`. The level law `R (t + 1) = 7 R t ^ 2` of a carried fold system
(`carried_levels`) started at `R 0 = 7 ^ c₀` runs through the exponents
`c_t = 2 ^ t (c₀ + 1) - 1`, which are odd for `t ≥ 1` and exceed every bound.

* `oddOrb_levels_pow`: the levels of the tower are `R t = 7 ^ (2 ^ t (c₀ + 1) - 1)`.
* `oddOrb_exp_odd`, `oddOrb_exp_gt`: the tower exponents are odd for `t ≥ 1` and
  `N < c_(N + 1)`.
* `OddOrbTower`, `oddOrb_oddTower_of_tower`: five-Zaremba powers along one tower give
  `OddTower`; the subject `OddOrbTower c₀` is the orbit law, not a premise of any theorem here.
* `oddOrb_tower_base`: the first two members of the tower at `c₀ = 1` (`7`, `7 ^ 3`), fixed
  instances.

Decide sites: none (no `decide`, `native_decide`, `interval_cases` or `fin_cases`). -/

/-- The levels of the one tower: `R 0 = 7 ^ c₀` and `R (t + 1) = 7 R t ^ 2` give
`R t = 7 ^ (2 ^ t (c₀ + 1) - 1)`. -/
theorem oddOrb_levels_pow (c₀ : ℕ) (R : ℕ → ℤ) (h0 : R 0 = 7 ^ c₀)
    (hs : ∀ t, R (t + 1) = 7 * R t ^ 2) : ∀ t, R t = 7 ^ (2 ^ t * (c₀ + 1) - 1) := by
  intro t
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have hpos : 1 ≤ 2 ^ t * (c₀ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have e : 2 ^ (t + 1) * (c₀ + 1) - 1 = 1 + 2 * (2 ^ t * (c₀ + 1) - 1) := by
      rw [pow_succ]
      have : 2 ^ t * 2 * (c₀ + 1) = 2 * (2 ^ t * (c₀ + 1)) := by ring
      omega
    rw [hs t, ih, e, pow_add, pow_one, ← pow_mul, mul_comm (2 ^ t * (c₀ + 1) - 1) 2]

/-- The tower exponents `2 ^ t (c₀ + 1) - 1` are odd for `t ≥ 1`. -/
theorem oddOrb_exp_odd (c₀ t : ℕ) (ht : 1 ≤ t) : Odd (2 ^ t * (c₀ + 1) - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  refine ⟨2 ^ s * (c₀ + 1) - 1, ?_⟩
  have hpos : 1 ≤ 2 ^ s * (c₀ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have : 2 ^ (s + 1) * (c₀ + 1) = 2 * (2 ^ s * (c₀ + 1)) := by ring
  omega

/-- The tower exponents exceed every bound: `N < 2 ^ (N + 1) (c₀ + 1) - 1`. -/
theorem oddOrb_exp_gt (c₀ N : ℕ) : N < 2 ^ (N + 1) * (c₀ + 1) - 1 := by
  have h1 : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * (c₀ + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- The orbit law in its arithmetic form: every power of seven along the one
tower started at `7 ^ c₀` is five-Zaremba. -/
def OddOrbTower (c₀ : ℕ) : Prop := ∀ t : ℕ, IsZaremba 5 (7 ^ (2 ^ t * (c₀ + 1) - 1))

/-- One tower gives `OddTower`: if every power of seven along the tower started at
`7 ^ c₀` is five-Zaremba, then infinitely many odd exponents are (`OddTower`). -/
theorem oddOrb_oddTower_of_tower (c₀ : ℕ) (h : OddOrbTower c₀) : OddTower := fun N =>
  ⟨2 ^ (N + 1) * (c₀ + 1) - 1, oddOrb_exp_odd c₀ (N + 1) (by omega), oddOrb_exp_gt c₀ N,
    h (N + 1)⟩

/-- The first two members of the tower at `c₀ = 1`: `7 ^ 1` and `7 ^ 3` (fixed instances;
not evidence for `OddOrbTower 1`). -/
theorem oddOrb_tower_base :
    IsZaremba 5 (7 ^ (2 ^ 0 * (1 + 1) - 1)) ∧ IsZaremba 5 (7 ^ (2 ^ 1 * (1 + 1) - 1)) :=
  ⟨by simpa using isZaremba_seven_one, by simpa using isZaremba_seven_three⟩

end ZarembaSeven
