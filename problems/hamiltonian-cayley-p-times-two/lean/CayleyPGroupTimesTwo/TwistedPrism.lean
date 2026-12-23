import CayleyPGroupTimesTwo.PrismComm

set_option autoImplicit false

/-!
# The twisted prism

Setting: `φ = θ ∘ ψ: G → G₁ → Q` with `ker φ` central of exponent `p`,
`ψ: G → G₁ = G / N₁` with `|ker ψ| = p` (a line `N₁ < N₂`).
In `Q` a Hamiltonian cycle `t` of a subgroup `K` of order `2k` commutes with `θ (ψ c)`, and `c`
has `r + 2` layers over `K`. A periodic lift of one prism of `Q` cannot cross the noncyclic kernel
`N₂`: its product lies in `N₂`, of exponent `p`.

Here the prism is taken in `G₁`, not in `Q`: its columns are the cycle of `K` traversed `p` times
(`2kp` columns), its rows the `r + 2` layers of `c`. In `G₁` the column steps do not commute with
`c`; the twist `γ j = c⁻¹ (t j)⁻¹ c (t j)` (central in `G`) enters the vertices. The vertex of the
grid point `(col, row)` is `ψ (x col * c ^ row * Φ col)` on the rows `≥ 1` and `ψ (x col)` on the
row `0`, with `x col = walkProd t col` and `Φ col = ∏_{j < col} γ j ^ altE r j`. Writing
`col = q · 2k + ρ`, the vertex is `ψ (x ρ * c ^ row * Φ ρ) · ψ (w U) ^ q` (rows `≥ 1`) and
`ψ (x ρ) · ψ w ^ q` (row `0`), where `w = walkProd t (2k)` is the voltage of the cycle of `K` and
`U = Φ (2k)` the twist of one period. So the vertex bookkeeping of the lift reduces to two
conditions, `ψ w ≠ 1` and `ψ (w U) ≠ 1`. The voltage of the whole prism is
`Φ (2kp - 1) = γ (2k - 1)⁻¹`: it closes in `G₁` when `γ (2k - 1) ∈ ker ψ`, and the Factor Group
Lemma over `ker ψ` (order `p`) closes it in `G` when `γ (2k - 1) ≠ 1`.

* `snake_row_zero`: before the return phase the snake meets the row `0` only in the column `0`.
* `prism_return`: the prefix products of the return phase (the computation inside `prism_prod`).
* `hasHamiltonianCycle_of_twisted_prism`: the statement above.

Uniform in `p`, `k`, `r`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section TwistedPrism

variable {G : Type} [Group G]

/-- Before the return phase the snake meets the row `0` only in the column `0`. -/
theorem snake_row_zero {r k n : ℕ} (hk : 1 ≤ k) (hn : n < snakeT3 r k + (r + 2))
    (h0 : (snakeCoord r k n).2 = 0) : (snakeCoord r k n).1 = 0 := by
  have htot := snake_total (r := r) hk
  rcases snake_cases (r := r) (k := k) (t := n) (by omega) hk with
    h | ⟨q, ρ, hq, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩ | ⟨h1, _⟩
  · rw [snakeCoord_p1 h]
  · exfalso
    rw [snakeCoord_blk hq hρ, snakeBlock] at h0
    split_ifs at h0 <;> simp only at h0 <;> omega
  · exfalso
    rw [snakeCoord_p3 hρ] at h0
    split_ifs at h0
    omega
  · omega

section Voltage

variable {t γ : ℕ → G} {c : G} (hγ : ∀ j g, g * γ j = γ j * g)
  (hct : ∀ j, c * t j = t j * c * γ j)
include hγ hct

/-- The return phase of the prism: the prefix product after `a` steps back along the row `0` is
`walkProd t (2k - 1 - a) * ∏_{j < 2k - 1} γ j ^ altE r j`. -/
theorem prism_return {r k : ℕ} (hk : 1 ≤ k) : ∀ a, a ≤ 2 * k - 1 →
    walkProd (prismWord t c r k) (snakeT3 r k + (r + 2) + a) =
      walkProd t (2 * k - 1 - a) * walkProd (fun j => γ j ^ altE r j) (2 * k - 1) := by
  have htot := snake_total (r := r) hk
  have hcen : ∀ j g, g * γ j ^ altE r j = γ j ^ altE r j * g := fun j g =>
    ((show Commute g (γ j) from hγ j g).pow_right _).eq
  set T := snakeT3 r k + (r + 2) with hT
  have hstart := prism_potential hγ hct (r := r) hk T le_rfl
  rw [snakeCoord_p4 le_rfl, show 2 * k - 1 - (T - snakeT3 r k - (r + 2)) = 2 * k - 1 by omega,
    pow_zero, mul_one] at hstart
  intro a
  induction a with
  | zero => intro _; simpa using hstart
  | succ a ih =>
    intro ha
    rw [← add_assoc, walkProd_succ, ih (by omega), prismWord_of_lt t c (by omega),
      snakeCoord_p4 (by omega), snakeCoord_p4 (by omega),
      prismLabel_left t c (by simp only; omega)]
    rw [show 2 * k - 1 - (T + a + 1 - snakeT3 r k - (r + 2)) = 2 * k - 1 - (a + 1) by omega,
      show 2 * k - 1 - a = (2 * k - 1 - (a + 1)) + 1 by omega, walkProd_succ,
      mul_assoc (walkProd t _ * t _), ← walkProd_central hcen _ (t _)⁻¹]
    simp only [mul_assoc, mul_inv_cancel_left]

end Voltage

/-- **The twisted prism.** See the module docstring. `ψ : G → G₁` onto with `|ker ψ| = p`,
`θ : G₁ → Q`, `ker (θ ∘ ψ)` central of exponent `p`; `t` a `2k`-periodic word with labels in
`S^{±1}` whose image is a Hamiltonian cycle of `K ≤ Q` commuting with `θ (ψ c)`, `c ∈ S` with
`θ (ψ c) ^ e ∉ K` for `0 < e < r + 2`, `|G₁| = 2kp (r + 2)`; the twist of the last column step
`γ (2k - 1) = c⁻¹ t⁻¹ c t` lies in `ker ψ` and is `≠ 1`; `ψ w ≠ 1` and `ψ (w U) ≠ 1` for the
voltage `w` of the cycle of `K` and the twist `U` of one period. Then `mulCayley S` is
Hamiltonian. -/
theorem hasHamiltonianCycle_of_twisted_prism {G₁ Q : Type} [Group G₁] [Group Q] [Fintype G]
    [DecidableEq G] [Fintype G₁] (ψ : G →* G₁) (hψ : Function.Surjective ψ) {p : ℕ}
    (hp : p.Prime) (hcardker : Nat.card ψ.ker = p) (θ : G₁ →* Q)
    (hcen : ∀ x, θ (ψ x) = 1 → ∀ g : G, g * x = x * g)
    (hexp : ∀ x, θ (ψ x) = 1 → x ^ p = 1)
    (S : Set G) {c : G} (hc : c ∈ S) (K : Subgroup Q) {k r : ℕ} (hk : 1 ≤ k)
    (t : ℕ → G) (ht : ∀ j, t j ∈ S ∨ (t j)⁻¹ ∈ S) (htper : ∀ j, t (j + 2 * k) = t j)
    (htK : ∀ j, θ (ψ (t j)) ∈ K)
    (hcomm : ∀ j, θ (ψ c) * θ (ψ (t j)) = θ (ψ (t j)) * θ (ψ c))
    (htclose : θ (ψ (walkProd t (2 * k))) = 1)
    (htinj : ∀ j j', j < 2 * k → j' < 2 * k →
      θ (ψ (walkProd t j)) = θ (ψ (walkProd t j')) → j = j')
    (hcK : ∀ e, 0 < e → e < r + 2 → θ (ψ c) ^ e ∉ K)
    (hcard : Fintype.card G₁ = 2 * (k * p) * (r + 2))
    (hlast : ψ (c⁻¹ * (t (2 * k - 1))⁻¹ * c * t (2 * k - 1)) = 1)
    (hlast1 : c⁻¹ * (t (2 * k - 1))⁻¹ * c * t (2 * k - 1) ≠ 1)
    (hw : ψ (walkProd t (2 * k)) ≠ 1)
    (hwU : ψ (walkProd t (2 * k) *
      walkProd (fun j => (c⁻¹ * (t j)⁻¹ * c * t j) ^ altE r j) (2 * k)) ≠ 1)
    (h3 : 3 ≤ Fintype.card G) : HasHamiltonianCycle (mulCayley S) := by
  classical
  have := Fact.mk hp
  have hkp : 1 ≤ k * p := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) hp.ne_zero)
  have hp1 : 1 ≤ p := hp.one_lt.le
  -- the twists, opaque
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℕ → G, γ = fun m => c⁻¹ * (t m)⁻¹ * c * t m := ⟨_, rfl⟩
  have hγker : ∀ m, θ (ψ (γ m)) = 1 := by
    intro m
    rw [hγdef]
    change θ (ψ (c⁻¹ * (t m)⁻¹ * c * t m)) = 1
    simp only [map_mul, map_inv]
    calc (θ (ψ c))⁻¹ * (θ (ψ (t m)))⁻¹ * θ (ψ c) * θ (ψ (t m))
        = (θ (ψ c))⁻¹ * ((θ (ψ (t m)))⁻¹ * (θ (ψ c) * θ (ψ (t m)))) := by
          simp only [mul_assoc]
      _ = 1 := by rw [hcomm m, inv_mul_cancel_left, inv_mul_cancel]
  have hγc : ∀ m g, g * γ m = γ m * g := fun m => hcen _ (hγker m)
  have hct : ∀ m, c * t m = t m * c * γ m := fun m => by
    rw [hγdef]
    change c * t m = t m * c * (c⁻¹ * (t m)⁻¹ * c * t m)
    group
  have hγper : ∀ j, γ (j + 2 * k) = γ j := fun j => by rw [hγdef]; simp only [htper]
  have hEper : ∀ j, altE r (j + 2 * k) = altE r j := fun j => by
    unfold altE; rw [show (j + 2 * k) % 2 = j % 2 by omega]
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℕ → G, Γ = fun j => γ j ^ altE r j := ⟨_, rfl⟩
  have hΓper : ∀ j, Γ (j + 2 * k) = Γ j := fun j => by rw [hΓdef]; simp only [hγper, hEper]
  have hΓker : ∀ j, θ (ψ (Γ j)) = 1 := fun j => by
    rw [hΓdef]; simp only [map_pow, hγker, one_pow]
  have hΓc : ∀ j g, g * Γ j = Γ j * g := fun j => hcen _ (hΓker j)
  -- the voltage `w` of the cycle of `K` and the twist `U` of one period
  obtain ⟨w, hwdef⟩ : ∃ w, w = walkProd t (2 * k) := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U, U = walkProd Γ (2 * k) := ⟨_, rfl⟩
  rw [← hwdef] at htclose hw
  have hwU' : ψ (w * U) ≠ 1 := by
    rw [hwdef, hUdef, hΓdef, hγdef]; exact hwU
  have hlast' : ψ (γ (2 * k - 1)) = 1 := by rw [hγdef]; exact hlast
  have hlast1' : γ (2 * k - 1) ≠ 1 := by rw [hγdef]; exact hlast1
  have hUker : θ (ψ U) = 1 := by
    rw [hUdef]
    exact MonoidHom.mem_ker.1 (walkProd_mem (H := (θ.comp ψ).ker)
      (fun j => MonoidHom.mem_ker.2 (hΓker j)) (2 * k))
  have hwc : ∀ g, g * w = w * g := hcen _ htclose
  have hUc : ∀ g, g * U = U * g := hcen _ hUker
  have hwt : ∀ q ρ, walkProd t (q * (2 * k) + ρ) = w ^ q * walkProd t ρ := fun q ρ => by
    rw [hwdef]; exact walkProd_mul_add t (2 * k) htper q ρ
  have hΦ : ∀ q ρ, walkProd Γ (q * (2 * k) + ρ) = U ^ q * walkProd Γ ρ := fun q ρ => by
    rw [hUdef]; exact walkProd_mul_add Γ (2 * k) hΓper q ρ
  -- orders in `G₁`
  have hordw : orderOf (ψ w) = p :=
    orderOf_eq_prime (by rw [← map_pow, hexp w htclose, map_one]) hw
  have hwUker : θ (ψ (w * U)) = 1 := by rw [map_mul, map_mul, htclose, hUker, one_mul]
  have hordwU : orderOf (ψ (w * U)) = p :=
    orderOf_eq_prime (by rw [← map_pow, hexp _ hwUker, map_one]) hwU'
  -- the voltage of the whole prism
  have hV : walkProd Γ (2 * (k * p) - 1) = (γ (2 * k - 1))⁻¹ := by
    have h1 : walkProd Γ (2 * (k * p)) = 1 := by
      rw [show 2 * (k * p) = p * (2 * k) + 0 by ring, hΦ, walkProd_zero, mul_one,
        hexp U hUker]
    have h2 : walkProd Γ (2 * (k * p)) =
        walkProd Γ (2 * (k * p) - 1) * Γ (2 * (k * p) - 1) := by
      rw [← walkProd_succ, Nat.sub_add_cancel (by omega)]
    have h4 : Γ (2 * (k * p) - 1) = γ (2 * k - 1) := by
      have := periodic_add_mul Γ (2 * k) hΓper (2 * k - 1) (p - 1)
      have he : 2 * k - 1 + (p - 1) * (2 * k) = 2 * (k * p) - 1 := by
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        rw [show p' + 1 - 1 = p' by omega, show 2 * (k * (p' + 1)) = p' * (2 * k) + 2 * k by ring]
        generalize p' * (2 * k) = X
        omega
      rw [he] at this
      rw [this, hΓdef]
      change γ (2 * k - 1) ^ altE r (2 * k - 1) = γ (2 * k - 1)
      unfold altE
      rw [if_neg (by omega), pow_one]
    rw [h2, h4] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hVord : orderOf (walkProd Γ (2 * (k * p) - 1)) = p := by
    rw [hV, orderOf_inv]
    exact orderOf_eq_prime (hexp _ (hγker _)) hlast1'
  have hVψ : ψ (walkProd Γ (2 * (k * p) - 1)) = 1 := by rw [hV, map_inv, hlast', inv_one]
  have hprod := prism_prod (t := t) (γ := γ) (c := c) hγc hct (r := r) hkp
  rw [← hΓdef] at hprod
  -- the image of the grid in `Q`
  have hprefK : ∀ n, θ (ψ (walkProd t n)) ∈ K := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [walkProd_succ, map_mul, map_mul]; exact K.mul_mem ih (htK n)
  have hQmod : ∀ n, θ (ψ (walkProd t n)) = θ (ψ (walkProd t (n % (2 * k)))) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod' n (2 * k)]
    rw [hwt, map_mul, map_mul, map_pow, map_pow, htclose, one_pow, one_mul]
  have hrow : ∀ a a' e e', e < r + 2 → e' < r + 2 →
      θ (ψ (walkProd t a)) * θ (ψ c) ^ e = θ (ψ (walkProd t a')) * θ (ψ c) ^ e' → e = e' := by
    have key : ∀ a a' e e', e' ≤ e → e < r + 2 →
        θ (ψ (walkProd t a)) * θ (ψ c) ^ e = θ (ψ (walkProd t a')) * θ (ψ c) ^ e' →
          e = e' := by
      intro a a' e e' hle he h
      by_contra hne
      apply hcK (e - e') (by omega) (by omega)
      have h4 : θ (ψ (walkProd t a)) * θ (ψ c) ^ (e - e') * θ (ψ c) ^ e' =
          θ (ψ (walkProd t a')) * θ (ψ c) ^ e' := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, h]
      rw [← inv_mul_cancel_left (θ (ψ (walkProd t a))) (θ (ψ c) ^ (e - e')), mul_right_cancel h4]
      exact K.mul_mem (K.inv_mem (hprefK _)) (hprefK _)
    intro a a' e e' he he' h
    rcases le_total e' e with hle | hle
    · exact key a a' e e' hle he h
    · exact (key a' a e' e hle he' h.symm).symm
  -- the image of the prism in `G₁`
  have htot := snake_total (r := r) hkp
  have himg : ∀ n, n < 2 * (k * p) * (r + 2) →
      ψ (walkProd (prismWord t c r (k * p)) n) =
        ψ (walkProd t (snakeCoord r (k * p) n).1) * ψ c ^ (snakeCoord r (k * p) n).2 *
          (if (snakeCoord r (k * p) n).2 = 0 then 1
            else ψ (walkProd Γ (snakeCoord r (k * p) n).1)) := by
    intro n hn
    by_cases hT : n < snakeT3 r (k * p) + (r + 2)
    · have hpot := prism_potential hγc hct (r := r) hkp n hT.le
      rw [← hΓdef] at hpot
      rw [hpot, map_mul, map_mul, map_pow]
      split_ifs with h0
      · simp only [snake_row_zero hkp hT h0, walkProd_zero, map_one]
      · rfl
    · obtain ⟨a, rfl⟩ : ∃ a, n = snakeT3 r (k * p) + (r + 2) + a :=
        ⟨n - (snakeT3 r (k * p) + (r + 2)), by omega⟩
      have hret := prism_return hγc hct (r := r) hkp a (by omega)
      rw [← hΓdef] at hret
      rw [hret, snakeCoord_p4 (by omega)]
      dsimp only
      rw [if_pos rfl, pow_zero, mul_one, mul_one, map_mul, hVψ, mul_one,
        show snakeT3 r (k * p) + (r + 2) + a - snakeT3 r (k * p) - (r + 2) = a by omega]
  -- the image of a grid point after splitting its column
  have hsplit : ∀ q ρ e, walkProd t (q * (2 * k) + ρ) * c ^ e * walkProd Γ (q * (2 * k) + ρ) =
      walkProd t ρ * c ^ e * walkProd Γ ρ * (w * U) ^ q := by
    intro q ρ e
    have hwq : ∀ g, g * w ^ q = w ^ q * g := fun g =>
      ((show Commute g w from hwc g).pow_right q).eq
    have hUq : ∀ g, g * U ^ q = U ^ q * g := fun g =>
      ((show Commute g U from hUc g).pow_right q).eq
    rw [hwt, hΦ, (show Commute w U from (hUc w)).mul_pow]
    simp only [mul_assoc]
    rw [← hwq (walkProd t ρ * (c ^ e * (U ^ q * walkProd Γ ρ)))]
    rw [← hUq (walkProd Γ ρ)]
    simp only [mul_assoc]
    rw [hwq (U ^ q)]
  have key : ∀ a1 b1 a2 b2 : ℕ, a1 < 2 * (k * p) → b1 < r + 2 → a2 < 2 * (k * p) →
      b2 < r + 2 →
      θ (ψ (walkProd t a1)) * θ (ψ c) ^ b1 = θ (ψ (walkProd t a2)) * θ (ψ c) ^ b2 →
      ψ (walkProd t a1) * ψ c ^ b1 * (if b1 = 0 then 1 else ψ (walkProd Γ a1)) =
        ψ (walkProd t a2) * ψ c ^ b2 * (if b2 = 0 then 1 else ψ (walkProd Γ a2)) →
      a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hQ h
    have hb : b1 = b2 := hrow a1 a2 b1 b2 hb1 hb2 hQ
    subst hb
    refine ⟨?_, rfl⟩
    have hQ' := mul_right_cancel hQ
    obtain ⟨q1, ρ1, hρ1, rfl⟩ : ∃ q ρ, ρ < 2 * k ∧ a1 = q * (2 * k) + ρ :=
      ⟨a1 / (2 * k), a1 % (2 * k), Nat.mod_lt _ (by omega), (Nat.div_add_mod' a1 (2 * k)).symm⟩
    obtain ⟨q2, ρ2, hρ2, rfl⟩ : ∃ q ρ, ρ < 2 * k ∧ a2 = q * (2 * k) + ρ :=
      ⟨a2 / (2 * k), a2 % (2 * k), Nat.mod_lt _ (by omega), (Nat.div_add_mod' a2 (2 * k)).symm⟩
    -- the residues agree, through `Q`
    rw [hwt, hwt, map_mul ψ (w ^ q1), map_mul ψ (w ^ q2), map_mul θ, map_mul θ, map_pow ψ w q1,
      map_pow ψ w q2, map_pow θ, map_pow θ, htclose, one_pow, one_pow, one_mul, one_mul] at hQ'
    have hρ : ρ1 = ρ2 := htinj ρ1 ρ2 hρ1 hρ2 hQ'
    subst hρ
    have hq1 : q1 < p := Nat.lt_of_mul_lt_mul_right (a := 2 * k)
      (by rw [show p * (2 * k) = 2 * (k * p) by ring]
          exact lt_of_le_of_lt (Nat.le_add_right _ _) ha1)
    have hq2 : q2 < p := Nat.lt_of_mul_lt_mul_right (a := 2 * k)
      (by rw [show p * (2 * k) = 2 * (k * p) by ring]
          exact lt_of_le_of_lt (Nat.le_add_right _ _) ha2)
    -- the quotients agree, through `G₁`
    have hqq : q1 = q2 := by
      by_cases h0 : b1 = 0
      · subst h0
        rw [if_pos rfl, if_pos rfl] at h
        simp only [pow_zero, mul_one] at h
        rw [hwt, hwt, map_mul ψ (w ^ q1), map_mul ψ (w ^ q2), map_pow ψ w q1,
          map_pow ψ w q2] at h
        have h5 := (pow_inj_mod).1 (mul_right_cancel h)
        rwa [hordw, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at h5
      · rw [if_neg h0, if_neg h0, ← map_pow, ← map_mul ψ (walkProd t (q1 * (2 * k) + ρ1)),
          ← map_mul ψ (walkProd t (q2 * (2 * k) + ρ1)),
          ← map_mul ψ _ (walkProd Γ (q1 * (2 * k) + ρ1)),
          ← map_mul ψ _ (walkProd Γ (q2 * (2 * k) + ρ1)), hsplit, hsplit,
          map_mul ψ _ ((w * U) ^ q1), map_mul ψ _ ((w * U) ^ q2), map_pow ψ (w * U) q1,
          map_pow ψ (w * U) q2] at h
        have h5 := (pow_inj_mod).1 (mul_left_cancel h)
        rwa [hordwU, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at h5
    rw [hqq]
  have hinj : ∀ n1 n2, n1 < 2 * (k * p) * (r + 2) → n2 < 2 * (k * p) * (r + 2) →
      ψ (walkProd (prismWord t c r (k * p)) n1) = ψ (walkProd (prismWord t c r (k * p)) n2) →
        n1 = n2 := by
    intro n1 n2 hn1 hn2 h
    have e1 := prism_image_comm (θ.comp ψ) t c hcomm hkp n1 hn1.le
    have e2 := prism_image_comm (θ.comp ψ) t c hcomm hkp n2 hn2.le
    simp only [MonoidHom.comp_apply] at e1 e2
    have hQ := congrArg θ h
    rw [e1, e2] at hQ
    rw [himg n1 hn1, himg n2 hn2] at h
    obtain ⟨a1lt, b1lt⟩ := snakeCoord_lt (r := r) hkp hn1
    obtain ⟨a2lt, b2lt⟩ := snakeCoord_lt (r := r) hkp hn2
    obtain ⟨ha, hb⟩ := key _ _ _ _ a1lt b1lt a2lt b2lt hQ h
    rw [← snakeIndex_coord (r := r) (k := k * p) hkp hn1,
      ← snakeIndex_coord (r := r) (k := k * p) hkp hn2, Prod.ext ha hb]
  refine factor_group_lemma_hasHamiltonianCycle ψ hψ S (prismWord t c r (k * p))
    (fun n _ => prismWord_mem S ht hc r (k * p) n)
    (fun n => by rw [hcard]; exact prismWord_periodic _ _ r (k * p) n) ?_ ?_ ?_ h3
  · intro n1 n2 hn1 hn2 h
    rw [hcard] at hn1 hn2
    exact hinj n1 n2 hn1 hn2 h
  · rw [hcard, hprod, hVψ]
  · rw [hcard, hprod, hVord, hcardker]

end TwistedPrism

end CayleyPGroupTimesTwo
