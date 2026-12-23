import CayleyPGroupTimesTwo.SnakeAt

set_option autoImplicit false

/-!
# A label whose value lies outside `γ₃`

Setting of the case: `p` an odd prime, `P` a finite `p`-group with `|P'| = p²` and
`P'` not central, so `γ₃ = ⁅P', P⁆` is central of order `p` (`gamma_three_central`), an odd
label `(x, ζ) ∈ S` with `x ∈ C_P(P')`, and the values `c_g = ⁅g, x⁆ ∈ P'`.

* `mul_commutatorElement_ne`: a label `e` with `c_e ∉ γ₃` does not commute with `c_e`. (If it
  did, `e` would centralize `⟨c_e⟩ γ₃ = P'`, and then `f c_e f⁻¹ = ⁅f e f⁻¹, f x f⁻¹⁆ = c_e` for
  all `f`: `c_e` central, against `not_mem_center_of_not_mem_gamma`.) In particular (`e ∈ C_P(P')`,
  `c_e ∉ γ₃`) is empty.
* `commutator_le_closure_sign`: if `c_e ∉ γ₃` and `c_h ∉ γ₃`, then `c_h` and `c_(h e⁻¹)`
  generate `P'`, or `c_h` and `c_(h e)` do. (Otherwise `h c_e h⁻¹` and `h c_(e⁻¹) h⁻¹` lie in
  `⟨c_h⟩` of order `p`, their product `⁅c_e, e⁻¹⁆` lies in `⟨c_h⟩ ∩ γ₃ = 1`, and `e` commutes
  with `c_e`.)
* `commPreimage`, `commutatorElement_mem_of_two`: `{g : c_g ∈ γ₃}` is a subgroup; if it
  contains `h`, `e^(β-1) e^(β-1) h` and `e^β` with `β` odd, it contains `e`.
* `hasHamiltonianCycle_of_snake_rows_exact`: the snake of `hasHamiltonianCycle_of_snake_rows`
  with the case values taken at the actual entry and end of the last row (not at every element of
  the last coset of `P / M`; when the label does not centralize `P'`, the values on a coset of
  `M` sweep an affine line of `P'` and the coset form cannot close).
* `hasHamiltonianCycle_of_snake_offcentral`: a label `E ∈ S` with
  `⁅E.1, x⁆ ∉ γ₃` and `⟨E.1⟩ N ≠ P` (`N` the normal closure of `{x} ∪ P'`) gives a Hamiltonian
  cycle. Rows along a path of `P / ⟨E.1⟩ N`: row `0` read by `E^τ`, the last two rows by `E^σ`,
  `E^(-σ)`, the others by `E`. The end of the last row has value `c_h` (`h = s f`, `s` the
  entry of row `α - 2`, `f` the last junction label), its entry `c_(h e^(-σ))`; changing `τ`
  multiplies `h` by `e^(2β-2)` on the left, so one `τ` gives `c_h ∉ γ₃`, and then one `σ` gives
  two values generating `P'`.

Uniform in `p` and `P`; no `decide`, no enumeration: the two binary choices `τ`, `σ` are made
by the two lemmas above, not by trial.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph
open scoped commutatorElement

/-- **At the case, a value outside `γ₃` does not commute with its label.** -/
theorem mul_commutatorElement_ne {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (hcard : Nat.card (commutator P) = p ^ 2)
    (hnc : ¬ commutator P ≤ Subgroup.center P) {x : P}
    (hxC : x ∈ Subgroup.centralizer (commutator P : Set P)) {e : P}
    (heW : ⁅e, x⁆ ∉ ⁅commutator P, (⊤ : Subgroup P)⁆) : e * ⁅e, x⁆ ≠ ⁅e, x⁆ * e := by
  intro hea
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hWZ, hWP', hWcard⟩ := gamma_three_central hp hP hcard hnc
  set W := ⁅commutator P, (⊤ : Subgroup P)⁆ with hWdef
  have hcP' : ∀ g h : P, ⁅g, h⁆ ∈ commutator P := by
    intro g h
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
  have hPc : ∀ u ∈ commutator P, ∀ v ∈ commutator P, u * v = v * u := by
    intro u hu v hv
    have h := (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard).is_comm.comm
      (⟨u, hu⟩ : commutator P) ⟨v, hv⟩
    exact congrArg Subtype.val h
  have hxC' : ∀ c ∈ commutator P, c * x = x * c := fun c hc =>
    Subgroup.mem_centralizer_iff.1 hxC c hc
  set a := ⁅e, x⁆ with hadef
  -- `e` centralizes `P' = ⟨a⟩ γ₃`
  set J := Subgroup.zpowers a ⊔ W with hJdef
  have hJle : J ≤ commutator P := sup_le ((Subgroup.zpowers_le).2 (hcP' e x)) hWP'
  have hJC : J ≤ Subgroup.centralizer ({e} : Set P) := by
    refine sup_le ((Subgroup.zpowers_le).2 ?_) (hWZ.trans (Subgroup.center_le_centralizer _))
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    rw [hg]
    exact hea
  have hJeq : J = commutator P := by
    rcases card_eq_one_or_prime_or_eq hp hJle hcard with h1 | h1 | h1
    · exfalso
      have h := Subgroup.card_dvd_of_le (le_sup_right : W ≤ J)
      rw [h1, hWcard, Nat.dvd_one] at h
      exact hp.one_lt.ne' h
    · exfalso
      have h := Subgroup.eq_of_le_of_card_ge (le_sup_right : W ≤ J) (by rw [h1, hWcard])
      apply heW
      rw [h]
      exact (le_sup_left : Subgroup.zpowers a ≤ J) (Subgroup.mem_zpowers a)
    · exact h1
  have heC : ∀ c ∈ commutator P, e * c = c * e := by
    intro c hc
    rw [← hJeq] at hc
    exact Subgroup.mem_centralizer_iff.1 (hJC hc) e (Set.mem_singleton e)
  -- `a` is central
  have haZ : a ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]
    intro f
    obtain ⟨n, hndef⟩ : ∃ n, n = e⁻¹ * (f * e * f⁻¹) := ⟨_, rfl⟩
    obtain ⟨m, hmdef⟩ : ∃ m, m = x⁻¹ * (f * x * f⁻¹) := ⟨_, rfl⟩
    have hnP : n ∈ commutator P := by
      have h : n = ⁅e⁻¹, f⁆ := by rw [hndef, commutatorElement_def]; group
      rw [h]
      exact hcP' _ _
    have hmP : m ∈ commutator P := by
      have h : m = ⁅x⁻¹, f⁆ := by rw [hmdef, commutatorElement_def]; group
      rw [h]
      exact hcP' _ _
    have hnx : n * x = x * n := hxC' n hnP
    have hme : m * e⁻¹ = e⁻¹ * m := by
      have h := heC m hmP
      calc m * e⁻¹ = e⁻¹ * (e * m) * e⁻¹ := by group
        _ = e⁻¹ * (m * e) * e⁻¹ := by rw [h]
        _ = e⁻¹ * m := by group
    have hmn : m * n⁻¹ = n⁻¹ * m := by
      have h := hPc m hmP n hnP
      calc m * n⁻¹ = n⁻¹ * (n * m) * n⁻¹ := by group
        _ = n⁻¹ * (m * n) * n⁻¹ := by rw [h]
        _ = n⁻¹ * m := by group
    have he' : f * e * f⁻¹ = e * n := by rw [hndef]; group
    have hx' : f * x * f⁻¹ = x * m := by rw [hmdef]; group
    have key : f * a * f⁻¹ = a := by
      calc f * a * f⁻¹
          = (f * e * f⁻¹) * (f * x * f⁻¹) * (f * e * f⁻¹)⁻¹ * (f * x * f⁻¹)⁻¹ := by
            rw [hadef, commutatorElement_def]; group
        _ = e * (n * x) * (m * n⁻¹) * e⁻¹ * m⁻¹ * x⁻¹ := by rw [he', hx']; group
        _ = e * (x * n) * (n⁻¹ * m) * e⁻¹ * m⁻¹ * x⁻¹ := by rw [hnx, hmn]
        _ = e * x * (m * e⁻¹) * m⁻¹ * x⁻¹ := by group
        _ = e * x * (e⁻¹ * m) * m⁻¹ * x⁻¹ := by rw [hme]
        _ = a := by rw [hadef, commutatorElement_def]; group
    calc f * a = f * a * f⁻¹ * f := by group
      _ = a * f := by rw [key]
  exact not_mem_center_of_not_mem_gamma hp hP hcard hnc (hcP' e x) heW haZ

/-- **One of the two signs reaches `P'`.** At the case, if `⁅e, x⁆ ∉ γ₃` and `⁅h, x⁆ ∉ γ₃`, then
`⁅h, x⁆` and `⁅h e⁻¹, x⁆` generate a subgroup containing `P'`, or `⁅h, x⁆` and `⁅h e, x⁆` do. -/
theorem commutator_le_closure_sign {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (hcard : Nat.card (commutator P) = p ^ 2)
    (hnc : ¬ commutator P ≤ Subgroup.center P) {x : P}
    (hxC : x ∈ Subgroup.centralizer (commutator P : Set P)) {e h : P}
    (heW : ⁅e, x⁆ ∉ ⁅commutator P, (⊤ : Subgroup P)⁆)
    (hhW : ⁅h, x⁆ ∉ ⁅commutator P, (⊤ : Subgroup P)⁆) :
    commutator P ≤ Subgroup.closure {⁅h, x⁆, ⁅h * e⁻¹, x⁆} ∨
      commutator P ≤ Subgroup.closure {⁅h, x⁆, ⁅h * e, x⁆} := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hWZ, -, -⟩ := gamma_three_central hp hP hcard hnc
  have hcP' : ∀ g k : P, ⁅g, k⁆ ∈ commutator P := by
    intro g k
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top k)
  by_contra hne
  obtain ⟨hne1, hne2⟩ := not_or.1 hne
  have hc1 : ⁅h, x⁆ ≠ 1 := fun h1 => hhW (h1 ▸ Subgroup.one_mem _)
  -- a value that does not reach `P'` together with `c = ⁅h, x⁆` lies in `⟨c⟩`, of order `p`
  have hval : ∀ g : P, ¬ commutator P ≤ Subgroup.closure {⁅h, x⁆, ⁅g, x⁆} →
      ⁅g, x⁆ ∈ Subgroup.zpowers ⁅h, x⁆ ∧ Nat.card (Subgroup.zpowers ⁅h, x⁆) = p := by
    intro g hg
    have hcH : ⁅h, x⁆ ∈ Subgroup.closure ({⁅h, x⁆, ⁅g, x⁆} : Set P) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hgH : ⁅g, x⁆ ∈ Subgroup.closure ({⁅h, x⁆, ⁅g, x⁆} : Set P) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hHle : Subgroup.closure ({⁅h, x⁆, ⁅g, x⁆} : Set P) ≤ commutator P := by
      rw [Subgroup.closure_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz <;> rw [hz] <;> exact hcP' _ _
    rcases card_eq_one_or_prime_or_eq hp hHle hcard with h1 | h1 | h1
    · exfalso
      rw [Subgroup.card_eq_one] at h1
      rw [h1] at hcH
      exact hc1 (Subgroup.mem_bot.1 hcH)
    · have hz := zpowers_eq_of_card_prime hp h1 hcH hc1
      refine ⟨by rw [hz]; exact hgH, by rw [hz]; exact h1⟩
    · exact absurd h1.ge hg
  obtain ⟨hv1, hZp⟩ := hval _ hne1
  obtain ⟨hv2, -⟩ := hval _ hne2
  have hu : h * ⁅e, x⁆ * h⁻¹ ∈ Subgroup.zpowers ⁅h, x⁆ := by
    have e1 : h * ⁅e, x⁆ * h⁻¹ = ⁅h * e, x⁆ * ⁅h, x⁆⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [e1]
    exact Subgroup.mul_mem _ hv2 (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
  have hv : h * (e⁻¹ * ⁅e, x⁆⁻¹ * e) * h⁻¹ ∈ Subgroup.zpowers ⁅h, x⁆ := by
    have e1 : h * (e⁻¹ * ⁅e, x⁆⁻¹ * e) * h⁻¹ = ⁅h * e⁻¹, x⁆ * ⁅h, x⁆⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [e1]
    exact Subgroup.mul_mem _ hv1 (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
  have hd : ⁅⁅e, x⁆, e⁻¹⁆ ∈ ⁅commutator P, (⊤ : Subgroup P)⁆ :=
    Subgroup.commutator_mem_commutator (hcP' e x) (Subgroup.mem_top _)
  have hdZ : ⁅⁅e, x⁆, e⁻¹⁆ ∈ Subgroup.zpowers ⁅h, x⁆ := by
    have e1 : ⁅⁅e, x⁆, e⁻¹⁆ = h * ⁅⁅e, x⁆, e⁻¹⁆ * h⁻¹ := by
      rw [Subgroup.mem_center_iff.1 (hWZ hd) h]
      group
    have e2 : h * ⁅⁅e, x⁆, e⁻¹⁆ * h⁻¹ =
        (h * ⁅e, x⁆ * h⁻¹) * (h * (e⁻¹ * ⁅e, x⁆⁻¹ * e) * h⁻¹) := by
      rw [commutatorElement_def ⁅e, x⁆ e⁻¹]
      group
    rw [e1, e2]
    exact Subgroup.mul_mem _ hu hv
  have hd1 : ⁅⁅e, x⁆, e⁻¹⁆ = 1 := by
    by_contra hd1
    have hz := zpowers_eq_of_card_prime hp hZp hdZ hd1
    apply hhW
    have hcd : ⁅h, x⁆ ∈ Subgroup.zpowers ⁅⁅e, x⁆, e⁻¹⁆ := by
      rw [hz]
      exact Subgroup.mem_zpowers _
    exact (Subgroup.zpowers_le.2 hd) hcd
  have hea : e * ⁅e, x⁆ = ⁅e, x⁆ * e := by
    have h2 := commutatorElement_eq_one_iff_mul_comm.1 hd1
    calc e * ⁅e, x⁆ = e * (⁅e, x⁆ * e⁻¹) * e := by group
      _ = e * (e⁻¹ * ⁅e, x⁆) * e := by rw [h2]
      _ = ⁅e, x⁆ * e := by group
  exact mul_commutatorElement_ne hp hP hcard hnc hxC heW hea

/-- The elements `g` with `⁅g, x⁆ ∈ W`, for a normal subgroup `W`, form a subgroup. -/
def commPreimage {P : Type} [Group P] (x : P) (W : Subgroup P) [hW : W.Normal] : Subgroup P where
  carrier := {g | ⁅g, x⁆ ∈ W}
  one_mem' := by
    change ⁅(1 : P), x⁆ ∈ W
    rw [commutatorElement_one_left]
    exact W.one_mem
  mul_mem' := by
    intro a b ha hb
    change ⁅a, x⁆ ∈ W at ha
    change ⁅b, x⁆ ∈ W at hb
    change ⁅a * b, x⁆ ∈ W
    have e : ⁅a * b, x⁆ = (a * ⁅b, x⁆ * a⁻¹) * ⁅a, x⁆ := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact W.mul_mem (hW.conj_mem _ hb a) ha
  inv_mem' := by
    intro a ha
    change ⁅a, x⁆ ∈ W at ha
    change ⁅a⁻¹, x⁆ ∈ W
    have e : ⁅a⁻¹, x⁆ = a⁻¹ * ⁅a, x⁆⁻¹ * a⁻¹⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact hW.conj_mem _ (W.inv_mem ha) a⁻¹

/-- **The sign of the first row.** If `⁅g, x⁆ ∈ W` (`W` normal) for `g = h`,
`g = e^(β-1) e^(β-1) h` and `g = e^β` with `β` odd, then `⁅e, x⁆ ∈ W`. -/
theorem commutatorElement_mem_of_two {P : Type} [Group P] {x : P} {W : Subgroup P} [W.Normal]
    {e h : P} {β : ℕ} (hβ : Odd β) (heβ : ⁅e ^ β, x⁆ ∈ W) (hh : ⁅h, x⁆ ∈ W)
    (hD : ⁅e ^ (β - 1) * e ^ (β - 1) * h, x⁆ ∈ W) : ⁅e, x⁆ ∈ W := by
  have hK : ∀ g, g ∈ commPreimage x W ↔ ⁅g, x⁆ ∈ W := fun g => Iff.rfl
  have hD' : e ^ (β - 1) * e ^ (β - 1) ∈ commPreimage x W := by
    have h1 := Subgroup.mul_mem _ ((hK _).2 hD) (Subgroup.inv_mem _ ((hK _).2 hh))
    rwa [mul_inv_cancel_right] at h1
  obtain ⟨k, rfl⟩ := hβ
  have he2 : e ^ 2 ∈ commPreimage x W := by
    have h1 := Subgroup.mul_mem _ (Subgroup.mul_mem _ ((hK _).2 heβ) ((hK _).2 heβ))
      (Subgroup.inv_mem _ hD')
    have e1 : e ^ (2 * k + 1) * e ^ (2 * k + 1) *
        (e ^ (2 * k + 1 - 1) * e ^ (2 * k + 1 - 1))⁻¹ = e ^ 2 := by
      rw [Nat.add_sub_cancel]
      group
    rwa [e1] at h1
  have h3 := Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ he2 k)) ((hK _).2 heβ)
  have e2 : ((e ^ 2) ^ k)⁻¹ * e ^ (2 * k + 1) = e := by group
  rw [e2] at h3
  exact (hK e).1 h3

/-- Two row labellings that agree on the rows below `q` give the same entry of row `q`. -/
theorem rowSnake_walkProd_eq_of_eq {G : Type} [Monoid G] {R R' : ℕ → G} (F : ℕ → G) {β : ℕ}
    (hβ : 1 ≤ β) : ∀ q, (∀ j, j < q → R j = R' j) →
      walkProd (rowSnakeWord R F β) (q * β) = walkProd (rowSnakeWord R' F β) (q * β) := by
  intro q
  induction q with
  | zero => intro _; simp
  | succ q ih =>
    intro h
    rw [rowSnake_walkProd_next R F hβ q, rowSnake_walkProd_next R' F hβ q,
      ih (fun j hj => h j (by omega)), h q (by omega)]

/-- Two row labellings that differ only in row `0`: from row `1` on, the entries differ by the
left factor `R 0 ^ (β - 1) (R' 0 ^ (β - 1))⁻¹`. -/
theorem rowSnake_walkProd_first {G : Type} [Group G] {R R' : ℕ → G} (F : ℕ → G) {β : ℕ}
    (hβ : 1 ≤ β) (hRR : ∀ j, 1 ≤ j → R j = R' j) :
    ∀ q, 1 ≤ q → walkProd (rowSnakeWord R F β) (q * β) =
      R 0 ^ (β - 1) * (R' 0 ^ (β - 1))⁻¹ * walkProd (rowSnakeWord R' F β) (q * β) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    have h1 := rowSnake_walkProd_next R F hβ 0
    have h2 := rowSnake_walkProd_next R' F hβ 0
    rw [Nat.zero_add] at h1 h2
    rw [h1, h2, Nat.zero_mul, walkProd_zero, walkProd_zero]
    group
  | succ q hq ih =>
    rw [rowSnake_walkProd_next R F hβ q, rowSnake_walkProd_next R' F hβ q, ih, hRR q hq]
    group

/-- **Snake with the case values at the actual last row.** The hypotheses of
`hasHamiltonianCycle_of_snake_rows`, with the reach condition only at the entry `s` of the last
row of the snake word and at its end `s (R (α - 1)).1 ^ (β - 1)`. -/
theorem hasHamiltonianCycle_of_snake_rows_exact {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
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
    (hgen : N ≤ Subgroup.closure {x,
        ((walkProd (rowSnakeWord R F β) ((α - 1) * β)).1 * (R (α - 1)).1 ^ (β - 1)) * x *
          ((walkProd (rowSnakeWord R F β) ((α - 1) * β)).1 * (R (α - 1)).1 ^ (β - 1))⁻¹,
        (walkProd (rowSnakeWord R F β) ((α - 1) * β)).1 * x *
          ((walkProd (rowSnakeWord R F β) ((α - 1) * β)).1)⁻¹}) :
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
  · refine hgen.trans (Subgroup.closure_mono ?_)
    rw [hlast, hturn2, Nat.add_zero, rowSnake_walkProd_row R F (a + 1) (β - 1) (by omega)]
    simp only [Prod.fst_mul, Prod.pow_fst]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-- The row labels of the snake: row `0` read by `E0`, rows `α - 2` and `α - 1` by
`E1` and `E1⁻¹` (the U-turn), every other row by `E`. -/
def offRow {G : Type} [Inv G] (α : ℕ) (E E0 E1 : G) (q : ℕ) : G :=
  if q = 0 then E0 else if q + 2 = α then E1 else if q + 1 = α then E1⁻¹ else E

theorem offRow_turn {G : Type} [Inv G] {α : ℕ} (E E0 E1 : G) (hα : 3 ≤ α) :
    offRow α E E0 E1 (α - 2) = E1 := by
  unfold offRow
  rw [if_neg (by omega), if_pos (by omega)]

theorem offRow_last {G : Type} [Inv G] {α : ℕ} (E E0 E1 : G) (hα : 3 ≤ α) :
    offRow α E E0 E1 (α - 1) = E1⁻¹ := by
  unfold offRow
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem offRow_head {G : Type} [Inv G] {α q : ℕ} (E E0 E1 E1' : G) (hq : q + 2 < α) :
    offRow α E E0 E1 q = offRow α E E0 E1' q := by
  have h1 : ¬ q + 2 = α := by omega
  have h2 : ¬ q + 1 = α := by omega
  simp [offRow, h1, h2]

theorem offRow_tail {G : Type} [Inv G] {α q : ℕ} (E E0 E0' E1 : G) (hq : 1 ≤ q) :
    offRow α E E0 E1 q = offRow α E E0' E1 q := by
  have h0 : q ≠ 0 := by omega
  simp [offRow, h0]

theorem offRow_mem {G : Type} [InvolutiveInv G] {α : ℕ} {E E0 E1 : G} (h0 : E0 = E ∨ E0 = E⁻¹)
    (h1 : E1 = E ∨ E1 = E⁻¹) (q : ℕ) :
    offRow α E E0 E1 q = E ∨ offRow α E E0 E1 q = E⁻¹ := by
  unfold offRow
  split_ifs
  · exact h0
  · exact h1
  · rcases h1 with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, inv_inv])
  · exact Or.inl rfl

/-- **The off-central snake.** Let `p` be an odd prime and `P` a finite `p`-group with
`|P'| = p²` and `P'` not central, `S` connected, `(x, ζ) ∈ S` with `x ∈ C_P(P')`. If some
label `E ∈ S` has `⁅E.1, x⁆ ∉ γ₃` and `⟨E.1⟩ N ≠ P` for the normal closure `N` of `{x} ∪ P'`,
then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_snake_offcentral {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (hnc : ¬ commutator P ≤ Subgroup.center P)
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S)
    (hxC : x ∈ Subgroup.centralizer (commutator P : Set P))
    (E : P × C2) (hE : E ∈ S) (hEW : ⁅E.1, x⁆ ∉ ⁅commutator P, (⊤ : Subgroup P)⁆)
    (hMtop : Subgroup.zpowers E.1 ⊔
      Subgroup.normalClosure (insert x (commutator P : Set P)) ≠ ⊤) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set W := ⁅commutator P, (⊤ : Subgroup P)⁆ with hWdef
  have hcP' : ∀ g h : P, ⁅g, h⁆ ∈ commutator P := by
    intro g h
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
  have hPc : ∀ a ∈ commutator P, ∀ b ∈ commutator P, a * b = b * a := by
    intro a ha b hb
    have h := (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard).is_comm.comm
      (⟨a, ha⟩ : commutator P) ⟨b, hb⟩
    exact congrArg Subtype.val h
  have hxC' : ∀ c ∈ commutator P, c * x = x * c := fun c hc =>
    Subgroup.mem_centralizer_iff.1 hxC c hc
  -- `N`: the normal closure of `x` and `P'`
  set N := Subgroup.normalClosure (insert x (commutator P : Set P)) with hNdef
  have hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := normalClosure_insert_comm x hxC' hPc
  have hxN : x ∈ N := Subgroup.subset_normalClosure (Set.mem_insert _ _)
  have hP'N : commutator P ≤ N := fun c hc =>
    Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ hc)
  have hNle : ∀ H : Subgroup P, x ∈ H → commutator P ≤ H → N ≤ H := by
    intro H hxH hP'H
    refine (Subgroup.closure_le H).2 ?_
    intro a ha
    obtain ⟨b, hb, hba⟩ := Group.mem_conjugatesOfSet_iff.1 ha
    obtain ⟨c, rfl⟩ := isConj_iff.1 hba
    have heq : c * b * c⁻¹ = ⁅c, b⁆ * b := by rw [commutatorElement_def]; group
    rw [SetLike.mem_coe, heq]
    have hbH : b ∈ H := by
      rcases hb with hb | hb
      · rw [hb]
        exact hxH
      · exact hP'H hb
    exact H.mul_mem (hP'H (hcP' c b)) hbH
  -- the values vanish on `N`
  have hNx : ∀ n ∈ N, ⁅n, x⁆ = 1 := by
    have hle : N ≤ Subgroup.centralizer ({x} : Set P) := by
      refine hNle _ ?_ ?_
      · rw [Subgroup.mem_centralizer_iff]
        intro g hg
        rw [Set.mem_singleton_iff] at hg
        rw [hg]
      · intro c hc
        rw [Subgroup.mem_centralizer_iff]
        intro g hg
        rw [Set.mem_singleton_iff] at hg
        rw [hg]
        exact (hxC' c hc).symm
    intro n hn
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_centralizer_iff.1 (hle hn) x (Set.mem_singleton x)).symm
  have hcomm_mul : ∀ u v : P, ⁅u * v, x⁆ = u * ⁅v, x⁆ * u⁻¹ * ⁅u, x⁆ := by
    intro u v
    simp only [commutatorElement_def]
    group
  have hcN : ∀ g n : P, n ∈ N → ⁅g * n, x⁆ = ⁅g, x⁆ := by
    intro g n hn
    rw [hcomm_mul, hNx n hn]
    group
  have hcm : ∀ (C : Subgroup P) (g : P), x ∈ C → g * x * g⁻¹ ∈ C → ⁅g, x⁆ ∈ C := by
    intro C g hxC hgC
    rw [commutatorElement_def]
    exact C.mul_mem hgC (C.inv_mem hxC)
  have heN : E.1 ∉ N := fun h => hEW (by rw [hNx _ h]; exact W.one_mem)
  -- `β`: the order of `e` modulo `N`, a power of `p`
  obtain ⟨a, ha⟩ : ∃ a : P ⧸ N, a = (E.1 : P ⧸ N) := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℕ, β = orderOf a := ⟨_, rfl⟩
  have hQ : IsPGroup p (P ⧸ N) := hP.to_quotient N
  obtain ⟨kβ, hkβ⟩ := (IsPGroup.iff_orderOf.1 hQ) a
  rw [← hβdef] at hkβ
  have hβ1 : β ≠ 1 := by
    intro h
    apply heN
    rw [← QuotientGroup.eq_one_iff, ← ha]
    exact orderOf_eq_one_iff.1 (hβdef ▸ h)
  have hβpos : 0 < β := hβdef ▸ orderOf_pos a
  have hpβ : p ∣ β := by
    have hk0 : kβ ≠ 0 := by
      rintro rfl
      exact hβ1 (by rw [hkβ, pow_zero])
    rw [hkβ]
    exact dvd_pow_self p hk0
  have hβ2 : 2 ≤ β := by
    have := Nat.le_of_dvd hβpos hpβ
    have := hp.two_le
    omega
  have hβ1' : 1 ≤ β := by omega
  have hβodd : Odd β := by
    rw [hkβ]
    exact (hp.odd_of_ne_two hp2).pow
  have heβ : E.1 ^ β ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← ha, hβdef]
    exact pow_orderOf_eq_one a
  have hR : ∀ r r', r < β → r' < β → E.1 ^ r * (E.1 ^ r')⁻¹ ∈ N → r = r' := by
    intro r r' hr hr' h
    have h1 : a ^ r = a ^ r' := by
      have h0 := (QuotientGroup.eq_one_iff (E.1 ^ r * (E.1 ^ r')⁻¹)).2 h
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, QuotientGroup.mk_pow,
        mul_inv_eq_one, ← ha] at h0
      exact h0
    have h2 : r % β = r' % β := by
      rw [hβdef]
      exact pow_eq_pow_iff_modEq.1 h1
    rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h2
  -- `M = ⟨e⟩ N`
  set M := (Subgroup.zpowers a).comap (QuotientGroup.mk' N) with hMdef
  have hmemM : ∀ g : P, g ∈ M ↔ (g : P ⧸ N) ∈ Subgroup.zpowers a := by
    intro g
    rw [hMdef, Subgroup.mem_comap, QuotientGroup.mk'_apply]
  have hNM : N ≤ M := by
    intro g hg
    rw [hmemM, (QuotientGroup.eq_one_iff g).2 hg]
    exact (Subgroup.zpowers a).one_mem
  have heM : E.1 ∈ M := by
    rw [hmemM, ← ha]
    exact Subgroup.mem_zpowers a
  have hMn : M.Normal := by
    constructor
    intro m hm g
    have heq : g * m * g⁻¹ = ⁅g, m⁆ * m := by rw [commutatorElement_def]; group
    rw [heq]
    exact M.mul_mem (hNM (hP'N (hcP' g m))) hm
  have hMle : M ≤ Subgroup.zpowers E.1 ⊔ N := by
    intro m hm
    rw [hmemM] at hm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hm
    have h1 : (E.1 ^ k)⁻¹ * m ∈ N := by
      rw [← QuotientGroup.eq, QuotientGroup.mk_zpow, ← ha]
      exact hk
    have h2 : m = E.1 ^ k * ((E.1 ^ k)⁻¹ * m) := by group
    rw [h2]
    exact Subgroup.mul_mem _
      ((le_sup_left : Subgroup.zpowers E.1 ≤ _) (Subgroup.zpow_mem_zpowers E.1 k))
      ((le_sup_right : N ≤ _) h1)
  have hMt : M ≠ ⊤ := fun h => hMtop (eq_top_iff.2 (h ▸ hMle))
  -- a path of `P / M`
  set Es : Set P := Prod.fst '' S with hEsdef
  have hEs : Subgroup.closure Es ⊔ M = ⊤ := by
    rw [(connected_iff_closure_eq_top Es).1 (connected_fst S hconn), top_sup_eq]
  obtain ⟨α, hα, hcardα, y, hy, hdist, -⟩ := exists_path_of_quotient hp2 hP M M le_rfl hMt Es hEs
  have hlift : ∀ j, ∃ τ : P × C2, j + 1 < α → (τ ∈ S ∨ τ⁻¹ ∈ S) ∧ τ.1 = y j := by
    intro j
    by_cases hj : j + 1 < α
    · rcases hy j hj with h | h
      · obtain ⟨σ, hσ, hσ1⟩ := h
        exact ⟨σ, fun _ => ⟨Or.inl hσ, hσ1⟩⟩
      · obtain ⟨σ, hσ, hσ1⟩ := h
        refine ⟨σ⁻¹, fun _ => ⟨Or.inr (by rwa [inv_inv]), ?_⟩⟩
        rw [Prod.fst_inv, hσ1, inv_inv]
    · exact ⟨1, fun h => absurd h hj⟩
  choose t ht using hlift
  have hfst : ∀ i, i ≤ α - 1 → (walkProd t i).1 = walkProd y i := by
    intro i hi
    have h := map_walkProd (MonoidHom.fst P C2) t i
    rw [MonoidHom.coe_fst] at h
    rw [h]
    exact walkProd_congr (fun j hj => (ht j (by omega)).2)
  have hcardP : Nat.card P = (α * β) * Nat.card N := by
    have i1 : M.index = (Subgroup.zpowers a).index :=
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)
    have i2 : (Subgroup.zpowers a).index * β = Nat.card (P ⧸ N) := by
      rw [hβdef, ← Nat.card_zpowers]
      exact Subgroup.index_mul_card _
    have i3 : N.index * Nat.card N = Nat.card P := Subgroup.index_mul_card N
    have i4 : M.index * Nat.card M = Nat.card P := Subgroup.index_mul_card M
    have hMpos : 0 < Nat.card M := Nat.card_pos
    have hαM : α = M.index := Nat.eq_of_mul_eq_mul_right hMpos (by rw [← hcardα, i4])
    calc Nat.card P = N.index * Nat.card N := i3.symm
      _ = ((Subgroup.zpowers a).index * β) * Nat.card N := by rw [i2]; rfl
      _ = (α * β) * Nat.card N := by rw [hαM, i1]
  -- `α ≥ 3`: `α` divides `|P|`, a power of the odd prime `p`
  have hα3 : 3 ≤ α := by
    by_contra h3
    have h2 : α = 2 := by omega
    obtain ⟨n, hn⟩ := hP.exists_card_eq
    have hdvd : 2 ∣ p ^ n := by
      rw [← hn, hcardα, h2]
      exact dvd_mul_right 2 _
    have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2p).symm
  -- rows labelled by `E` or `E⁻¹`
  have hrows : ∀ R : ℕ → P × C2, (∀ q, R q = E ∨ R q = E⁻¹) →
      (∀ q, R q ∈ S ∨ (R q)⁻¹ ∈ S) ∧ (∀ q, (R q).1 ∈ M) ∧
      (∀ q r r', r < β → r' < β → (R q).1 ^ r * ((R q).1 ^ r')⁻¹ ∈ N → r = r') := by
    intro R hR'
    refine ⟨fun q => ?_, fun q => ?_, fun q r r' hr hr' h => ?_⟩
    · rcases hR' q with h | h
      · rw [h]
        exact Or.inl hE
      · rw [h, inv_inv]
        exact Or.inr hE
    · rcases hR' q with h | h
      · rw [h]
        exact heM
      · rw [h, Prod.fst_inv]
        exact M.inv_mem heM
    · rcases hR' q with h' | h'
      · rw [h'] at h
        exact hR r r' hr hr' h
      · rw [h', Prod.fst_inv, inv_pow, inv_pow, inv_inv] at h
        have hc : (E.1 ^ r)⁻¹ * E.1 ^ r' = E.1 ^ r' * (E.1 ^ r)⁻¹ :=
          ((Commute.refl E.1).pow_pow r r').inv_left.eq
        rw [hc] at h
        exact (hR r' r hr' hr h).symm
  -- the two values of the last row, up to `N`
  set f : P := (t (α - 2)).1 with hfdef
  have hvals : ∀ E1 : P × C2, (E1 = E ∨ E1 = E⁻¹) → ∀ g : P,
      ⁅g * E1.1 ^ (β - 1) * f, x⁆ = ⁅g * f * E1.1⁻¹, x⁆ ∧
        ⁅g * E1.1 ^ (β - 1) * f * E1.1⁻¹ ^ (β - 1), x⁆ = ⁅g * f, x⁆ := by
    intro E1 h1 g
    have h1β : E1.1 ^ β ∈ N := by
      rcases h1 with h | h
      · rw [h]
        exact heβ
      · rw [h, Prod.fst_inv, inv_pow]
        exact N.inv_mem heβ
    obtain ⟨b, hb⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
    have hb1 : β - 1 = b := by omega
    rw [hb1]
    rw [hb] at h1β
    constructor
    · have e1 : g * E1.1 ^ b * f = (g * f * E1.1⁻¹) *
          (E1.1 ^ (b + 1) * ⁅(E1.1 ^ b)⁻¹, f⁻¹⁆) := by
        rw [pow_succ', commutatorElement_def]
        group
      rw [e1, hcN _ _ (N.mul_mem h1β (hP'N (hcP' _ _)))]
    · have e1 : g * E1.1 ^ b * f * E1.1⁻¹ ^ b = (g * f) * ⁅f⁻¹, E1.1 ^ b⁆ := by
        rw [inv_pow, commutatorElement_def]
        group
      rw [e1, hcN _ _ (hP'N (hcP' _ _))]
  -- the entry of row `α - 2` does not depend on the U-turn label
  have hsqE1 : ∀ E0 E1 : P × C2, walkProd (rowSnakeWord (offRow α E E0 E1) t β) ((α - 2) * β) =
      walkProd (rowSnakeWord (offRow α E E0 E) t β) ((α - 2) * β) :=
    fun E0 E1 => rowSnake_walkProd_eq_of_eq t hβ1' (α - 2)
      (fun j hj => offRow_head E E0 E1 E (by omega))
  -- changing the first row multiplies the entry of row `α - 2` by `e^(2β-2)`
  have hsqE0 : (walkProd (rowSnakeWord (offRow α E E E) t β) ((α - 2) * β)).1 =
      E.1 ^ (β - 1) * E.1 ^ (β - 1) *
        (walkProd (rowSnakeWord (offRow α E E⁻¹ E) t β) ((α - 2) * β)).1 := by
    have h := congrArg Prod.fst (rowSnake_walkProd_first (R := offRow α E E E)
      (R' := offRow α E E⁻¹ E) t hβ1' (fun j hj => offRow_tail E E E⁻¹ E hj) (α - 2)
      (by omega))
    have h0 : offRow α E E E 0 = E := if_pos rfl
    have h0' : offRow α E E⁻¹ E 0 = E⁻¹ := if_pos rfl
    rw [h0, h0'] at h
    simp only [Prod.fst_mul, Prod.pow_fst, inv_pow, inv_inv] at h
    exact h
  -- the sign of the first row: the end value leaves `γ₃`
  obtain ⟨E0, h0E, hhW⟩ : ∃ E0 : P × C2, (E0 = E ∨ E0 = E⁻¹) ∧
      ⁅(walkProd (rowSnakeWord (offRow α E E0 E) t β) ((α - 2) * β)).1 * f, x⁆ ∉ W := by
    by_contra hall
    push Not at hall
    apply hEW
    refine commutatorElement_mem_of_two hβodd (by rw [hNx _ heβ]; exact W.one_mem)
      (hall E⁻¹ (Or.inr rfl)) ?_
    rw [← mul_assoc, ← hsqE0]
    exact hall E (Or.inl rfl)
  set hh : P := (walkProd (rowSnakeWord (offRow α E E0 E) t β) ((α - 2) * β)).1 * f with hhdef
  -- the sign of the U-turn: the two values of the last row generate `P'`
  obtain ⟨E1, h1E, hreach⟩ : ∃ E1 : P × C2, (E1 = E ∨ E1 = E⁻¹) ∧
      commutator P ≤ Subgroup.closure {⁅hh, x⁆, ⁅hh * E1.1⁻¹, x⁆} := by
    rcases commutator_le_closure_sign hp hP hcard hnc hxC hEW hhW with h1 | h1
    · exact ⟨E, Or.inl rfl, h1⟩
    · refine ⟨E⁻¹, Or.inr rfl, ?_⟩
      rw [Prod.fst_inv, inv_inv]
      exact h1
  obtain ⟨hRS, hRM, hRR⟩ := hrows (offRow α E E0 E1) (offRow_mem h0E h1E)
  refine hasHamiltonianCycle_of_snake_rows_exact hp2 hP S x hx N M hNc hxN hNM hP'N
    (offRow α E E0 E1) t (by omega) hβ2 hcardP hRS hRM hRR
    (by rw [offRow_last E E0 E1 hα3, offRow_turn E E0 E1 hα3]) (fun j hj => (ht j hj).1) ?_ ?_
  · intro i j hi hj hmem
    rw [hfst i (by omega), hfst j (by omega)] at hmem
    exact hdist i j hi hj hmem
  · have hnext := rowSnake_walkProd_next (offRow α E E0 E1) t hβ1' (α - 2)
    rw [show α - 2 + 1 = α - 1 by omega, offRow_turn E E0 E1 hα3, hsqE1 E0 E1] at hnext
    rw [hnext, offRow_last E E0 E1 hα3]
    simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_inv]
    refine hNle _ (Subgroup.subset_closure (Set.mem_insert _ _)) (hreach.trans ?_)
    rw [Subgroup.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · rw [hhdef, ← (hvals E1 h1E _).2]
      exact hcm _ _ (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · rw [hhdef, ← (hvals E1 h1E _).1]
      exact hcm _ _ (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _))))

end CayleyPGroupTimesTwo
