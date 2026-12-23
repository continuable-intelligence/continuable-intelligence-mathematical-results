import CayleyPGroupTimesTwo.EmptyCp2
import CayleyPGroupTimesTwo.FrattiniCentral
import CayleyPGroupTimesTwo.CommutatorSnake

set_option autoImplicit false

/-!
# A noncyclic normal subgroup carries the stratum data `C_p × C_p`

For an odd prime `p`, a finite `p`-group `P` and a noncyclic normal subgroup `M ⊴ P` there are
`N ≤ K ≤ M` with `N` central of order `p`, `|K| = p ^ 2`, `⁅K, P⁆ ⊆ N` and `K` of exponent `p`.

* **`mul_pow_choose_of_central`**: with `y x = x y c`, `c` central,
  `(x y) ^ n = x ^ n y ^ n c ^ (n choose 2)`; for `n = p` odd prime and `c ^ p = 1` the `p`-th
  power is multiplicative (`mul_pow_prime_of_central`).
* **`exists_le_center_card_eq_prime`**: a nontrivial normal subgroup contains a central subgroup
  of order `p` (descent along `⁅A, P⁆ < A`, `commutator_top_ne`);
  **`le_center_of_card_eq_prime`**.
* **`exists_normal_card_eq_sq`**: a normal subgroup of order at least `p ^ 2` contains a normal
  subgroup of order `p ^ 2` (descent along `⁅A, P⁆`; every subgroup between `⁅A, P⁆` and `A` is
  normal).
* **`omegaOne`**: `{x ∈ X | x ^ p = 1}` is a subgroup when the commutators of `X` lie in a central
  subgroup of exponent `p`; `|Ω X| · |X ^ p| = |X|` (`card_omegaOne_mul`).
* **`exists_normal_elementary_of_not_isCyclic`**: the classical theorem (Gorenstein 5.4.10(ii),
  Berkovich 1.4): by strong induction on `|P|`, through `P / N` for a central `N ≤ M` of order
  `p`; if `M / N` is noncyclic the preimage `E` of a normal `C_p × C_p` of `M / N` has class `≤ 2`
  and order `p ^ 3`, so `Ω E` has order `≥ p ^ 2`; if `M / N` is cyclic, `M = ⟨g⟩ N` with
  `N ∩ ⟨g⟩ = 1` and `Ω M ⊋ N`.
* **`exists_stratum_of_normal_card_sq`** (a normal subgroup of order `p ^ 2` carries the stratum
  data), **`exists_stratum_of_not_isCyclic`**, **`forall_exists_stratum`** (the same with its
  quantifier prefix), **`stratumCp2_of_not_isCyclic`** (`ec2_StratumCp2` for every noncyclic
  `P`), **`exists_stratum_le_commutator`** (`K ≤ P' ≤ Φ(P)`).

Every statement is uniform in `p`, the group and the subgroup; the only
choices are extremal (a central subgroup of order `p`, a subgroup of order `p ^ 2` between two
given ones); no enumeration of groups, subgroups or elements.
-/

namespace CayleyPGroupTimesTwo

open Subgroup
open scoped commutatorElement

section ElementaryNormal

variable {P : Type} [Group P]

/-- **Class-two power formula.** With `y x = x y c` and `c` central,
`(x y) ^ n = x ^ n y ^ n c ^ (n choose 2)`. -/
theorem mul_pow_choose_of_central {x y c : P} (hcen : ∀ g : P, g * c = c * g)
    (hyx : y * x = x * y * c) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * c ^ n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy : y ^ n * x = x * y ^ n * c ^ n := by
      have h := pow_mul_pow_comm_central (a := y) (b := x) (d := c) hcen hyx n 1
      simpa only [pow_one, one_mul] using h
    have hc : ∀ (k : ℕ) (g : P), g * c ^ k = c ^ k * g := fun k g =>
      ((show Commute g c from hcen g).pow_right k).eq
    rw [pow_succ (x * y) n, ih, Nat.choose_succ_succ', Nat.choose_one_right, pow_succ x n,
      pow_succ y n, pow_add c]
    calc x ^ n * y ^ n * c ^ n.choose 2 * (x * y)
        = x ^ n * (y ^ n * x) * y * c ^ n.choose 2 := by
          rw [mul_assoc (x ^ n * y ^ n), ← hc (n.choose 2) (x * y)]
          simp only [mul_assoc]
      _ = x ^ n * x * y ^ n * (c ^ n * y) * c ^ n.choose 2 := by
          rw [hy]; simp only [mul_assoc]
      _ = x ^ n * x * (y ^ n * y) * (c ^ n * c ^ n.choose 2) := by
          rw [← hc n y]; simp only [mul_assoc]

/-- **The `p`-th power is multiplicative in class two**, `p` an odd prime, `c ^ p = 1`. -/
theorem mul_pow_prime_of_central {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x y c : P}
    (hcen : ∀ g : P, g * c = c * g) (hcp : c ^ p = 1) (hyx : y * x = x * y * c) :
    (x * y) ^ p = x ^ p * y ^ p := by
  have h2p : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  obtain ⟨k, hk⟩ := hp.dvd_choose_self two_ne_zero h2p
  rw [mul_pow_choose_of_central hcen hyx p, hk, pow_mul, hcp, one_pow, mul_one]

/-- An element of a subgroup of order `p` has `p`-th power `1`. -/
theorem pow_eq_one_of_mem_of_card_eq {p : ℕ} {N : Subgroup P} (hN : Nat.card N = p) {n : P}
    (hn : n ∈ N) : n ^ p = 1 := by
  have h := pow_card_eq_one' (G := N) (x := ⟨n, hn⟩)
  rw [hN] at h
  have h' := congrArg Subtype.val h
  simpa using h'

/-- A subgroup contained in the center is normal. -/
theorem normal_of_le_center' {N : Subgroup P} (hN : N ≤ center P) : N.Normal :=
  ⟨fun n hn g => by
    have h := mem_center_iff.1 (hN hn) g
    rw [h, mul_inv_cancel_right]
    exact hn⟩

/-- **A nontrivial normal subgroup of a finite `p`-group contains a central subgroup of order `p`.**
Descent along `⁅A, P⁆ < A` (`commutator_top_ne`) to a normal subgroup with `⁅A, P⁆ = 1`. -/
theorem exists_le_center_card_eq_prime {p : ℕ} (hp : p.Prime) [Finite P] (hP : IsPGroup p P)
    (A : Subgroup P) (hAn : A.Normal) (hA : A ≠ ⊥) :
    ∃ N : Subgroup P, N ≤ A ∧ N ≤ center P ∧ Nat.card N = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.card A = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    have := hAn
    by_cases hB : ⁅A, (⊤ : Subgroup P)⁆ = ⊥
    · have hAc : A ≤ center P := le_center_of_commutator_top_eq_bot hB
      have hpA : p ^ 1 ≤ Nat.card A := by
        rcases (hP.to_subgroup A).card_eq_or_dvd with h1 | hd
        · exact absurd (Subgroup.eq_bot_of_card_eq A h1) hA
        · rw [pow_one]; exact Nat.le_of_dvd Nat.card_pos hd
      obtain ⟨N, hNA, hN⟩ := Sylow.exists_subgroup_le_card_pow_prime_of_le_card hp hP hpA
      exact ⟨N, hNA, hNA.trans hAc, by rw [hN, pow_one]⟩
    · have hle : ⁅A, (⊤ : Subgroup P)⁆ ≤ A := Subgroup.commutator_le_left _ _
      have hne : ⁅A, (⊤ : Subgroup P)⁆ ≠ A := commutator_top_ne hp hP A hA
      have hlt : Nat.card (⁅A, (⊤ : Subgroup P)⁆ : Subgroup P) < n := by
        rw [← hn]
        refine lt_of_le_of_ne (Subgroup.card_le_of_le hle) (fun h => hne ?_)
        exact Subgroup.eq_of_le_of_card_ge hle h.ge
      obtain ⟨N, h1, h2, h3⟩ := ih _ hlt ⁅A, (⊤ : Subgroup P)⁆ inferInstance hB rfl
      exact ⟨N, h1.trans hle, h2, h3⟩

/-- **A normal subgroup of order `p` of a finite `p`-group is central.** -/
theorem le_center_of_card_eq_prime {p : ℕ} (hp : p.Prime) [Finite P] (hP : IsPGroup p P)
    (A : Subgroup P) (hAn : A.Normal) (hcard : Nat.card A = p) : A ≤ center P := by
  have hA : A ≠ ⊥ := by
    rintro rfl
    rw [Subgroup.card_bot] at hcard
    exact hp.one_lt.ne hcard
  obtain ⟨N, hNA, hNc, hN⟩ := exists_le_center_card_eq_prime hp hP A hAn hA
  have hEq : N = A := Subgroup.eq_of_le_of_card_ge hNA (by rw [hN, hcard])
  exact hEq ▸ hNc

/-- **A normal subgroup of order at least `p ^ 2` contains a normal subgroup of order `p ^ 2`.**
Descent along `⁅A, P⁆`: once `|⁅A, P⁆| < p ^ 2`, any subgroup of order `p ^ 2` between `⁅A, P⁆` and
`A` is normal. -/
theorem exists_normal_card_eq_sq {p : ℕ} (hp : p.Prime) [Finite P] (hP : IsPGroup p P)
    (A : Subgroup P) (hAn : A.Normal) (hA : p ^ 2 ≤ Nat.card A) :
    ∃ F : Subgroup P, F ≤ A ∧ F.Normal ∧ Nat.card F = p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.card A = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    have := hAn
    have hle : ⁅A, (⊤ : Subgroup P)⁆ ≤ A := Subgroup.commutator_le_left _ _
    have hAbot : A ≠ ⊥ := by
      rintro rfl
      rw [Subgroup.card_bot] at hA
      have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
      omega
    by_cases hB : p ^ 2 ≤ Nat.card (⁅A, (⊤ : Subgroup P)⁆ : Subgroup P)
    · have hne : ⁅A, (⊤ : Subgroup P)⁆ ≠ A := commutator_top_ne hp hP A hAbot
      have hlt : Nat.card (⁅A, (⊤ : Subgroup P)⁆ : Subgroup P) < n := by
        rw [← hn]
        refine lt_of_le_of_ne (Subgroup.card_le_of_le hle) (fun h => hne ?_)
        exact Subgroup.eq_of_le_of_card_ge hle h.ge
      obtain ⟨F, h1, h2, h3⟩ := ih _ hlt ⁅A, (⊤ : Subgroup P)⁆ inferInstance hB rfl
      exact ⟨F, h1.trans hle, h2, h3⟩
    · replace hB := not_le.1 hB
      set B := ⁅A, (⊤ : Subgroup P)⁆ with hBdef
      obtain ⟨j, hj⟩ := (hP.to_subgroup B).exists_card_eq
      have hj2 : j ≤ 2 := by
        by_contra h
        replace h := not_le.1 h
        have : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos h.le
        omega
      obtain ⟨k, hk⟩ := (hP.to_subgroup A).exists_card_eq
      have hk2 : 2 ≤ k := by
        by_contra h
        replace h := not_le.1 h
        have : p ^ k < p ^ 2 := Nat.pow_lt_pow_right hp.one_lt h
        omega
      have hdvd : p ^ 2 ∣ Nat.card A := by rw [hk]; exact pow_dvd_pow p hk2
      have hH : Nat.card (B.subgroupOf A) = p ^ j := by
        rw [← hj]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
      obtain ⟨K, hK, hBK⟩ := Sylow.exists_subgroup_card_pow_prime_le p hdvd (B.subgroupOf A) hH hj2
      refine ⟨K.map A.subtype, Subgroup.map_subtype_le K, ⟨fun c hc g => ?_⟩, ?_⟩
      · have hcA : c ∈ A := Subgroup.map_subtype_le K hc
        have hcomm : ⁅c, g⁆ ∈ B := Subgroup.commutator_mem_commutator hcA (Subgroup.mem_top g)
        have hcK : ⁅c, g⁆ ∈ K.map A.subtype := by
          refine ⟨⟨⁅c, g⁆, hle hcomm⟩, hBK ?_, rfl⟩
          exact Subgroup.mem_subgroupOf.2 hcomm
        have heq : g * c * g⁻¹ = ⁅c, g⁆⁻¹ * c := by rw [commutatorElement_def]; group
        rw [heq]
        exact (K.map A.subtype).mul_mem ((K.map A.subtype).inv_mem hcK) hc
      · rw [← hK]
        exact Subgroup.card_map_of_injective A.subtype_injective

/-- **`Ω X`**: the elements of `X` of order dividing `p`, a subgroup when the commutators of `X` lie
in a central subgroup of exponent `p` and `p` is an odd prime. -/
def omegaOne {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (X N : Subgroup P) (hN : N ≤ center P)
    (hNp : ∀ n ∈ N, n ^ p = 1) (hX : ∀ x ∈ X, ∀ y ∈ X, (x * y)⁻¹ * (y * x) ∈ N) : Subgroup P where
  carrier := {x | x ∈ X ∧ x ^ p = 1}
  mul_mem' := by
    rintro x y ⟨hx, hxp⟩ ⟨hy, hyp⟩
    refine ⟨X.mul_mem hx hy, ?_⟩
    have hc := hX x hx y hy
    rw [mul_pow_prime_of_central hp hp2 (c := (x * y)⁻¹ * (y * x))
      (fun g => mem_center_iff.1 (hN hc) g)
      (hNp _ hc) (mul_inv_cancel_left (x * y) (y * x)).symm, hxp, hyp, one_mul]
  one_mem' := ⟨X.one_mem, one_pow p⟩
  inv_mem' := by
    rintro x ⟨hx, hxp⟩
    exact ⟨X.inv_mem hx, by rw [inv_pow, hxp, inv_one]⟩

theorem mem_omegaOne {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (X N : Subgroup P) (hN : N ≤ center P)
    (hNp : ∀ n ∈ N, n ^ p = 1) (hX : ∀ x ∈ X, ∀ y ∈ X, (x * y)⁻¹ * (y * x) ∈ N) (z : P) :
    z ∈ omegaOne hp hp2 X N hN hNp hX ↔ z ∈ X ∧ z ^ p = 1 := Iff.rfl

/-- `Ω X` is normal when `X` is. -/
theorem omegaOne_normal {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (X N : Subgroup P)
    (hN : N ≤ center P) (hNp : ∀ n ∈ N, n ^ p = 1)
    (hX : ∀ x ∈ X, ∀ y ∈ X, (x * y)⁻¹ * (y * x) ∈ N) (hXn : X.Normal) :
    (omegaOne hp hp2 X N hN hNp hX).Normal :=
  ⟨fun z hz g => by
    rw [mem_omegaOne] at hz ⊢
    exact ⟨hXn.conj_mem z hz.1 g, by rw [conj_pow, hz.2, mul_one, mul_inv_cancel]⟩⟩

/-- The `p`-th power map of `X` as a homomorphism. -/
def powPrimeHom {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (X N : Subgroup P) (hN : N ≤ center P)
    (hNp : ∀ n ∈ N, n ^ p = 1) (hX : ∀ x ∈ X, ∀ y ∈ X, (x * y)⁻¹ * (y * x) ∈ N) : X →* P where
  toFun x := (x : P) ^ p
  map_one' := by simp
  map_mul' x y := by
    have hc := hX x x.2 y y.2
    exact mul_pow_prime_of_central hp hp2 (c := ((x : P) * y)⁻¹ * (y * x))
      (fun g => mem_center_iff.1 (hN hc) g) (hNp _ hc) (mul_inv_cancel_left _ _).symm

/-- **Order of `Ω X`**: `|Ω X| · |X ^ p| = |X|`. -/
theorem card_omegaOne_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (X N : Subgroup P)
    (hN : N ≤ center P) (hNp : ∀ n ∈ N, n ^ p = 1)
    (hX : ∀ x ∈ X, ∀ y ∈ X, (x * y)⁻¹ * (y * x) ∈ N) :
    Nat.card (omegaOne hp hp2 X N hN hNp hX) * Nat.card (powPrimeHom hp hp2 X N hN hNp hX).range =
      Nat.card X := by
  have hmap : omegaOne hp hp2 X N hN hNp hX =
      (powPrimeHom hp hp2 X N hN hNp hX).ker.map X.subtype := by
    ext z
    rw [mem_omegaOne, Subgroup.mem_map]
    constructor
    · rintro ⟨hz, hzp⟩
      exact ⟨⟨z, hz⟩, hzp, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
  rw [hmap, Subgroup.card_map_of_injective X.subtype_injective, ← Subgroup.index_ker,
    Subgroup.card_mul_index]

/-- Two elements whose images commute in `P / N` have their commutator in `N`. -/
theorem inv_mul_mem_of_mk_commute (N : Subgroup P) [N.Normal] {x y : P}
    (h : (x : P ⧸ N) * (y : P ⧸ N) = (y : P ⧸ N) * (x : P ⧸ N)) : (x * y)⁻¹ * (y * x) ∈ N := by
  apply QuotientGroup.eq.1
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
  exact h

/-- In a finite `p`-group, a subgroup strictly above a subgroup of order `p` has order at least
`p ^ 2`. -/
theorem sq_le_card_of_card_eq_prime {p : ℕ} (hp : p.Prime) [Finite P] (hP : IsPGroup p P)
    {N W : Subgroup P}
    (hNW : N ≤ W) (hN : Nat.card N = p) (hne : N ≠ W) : p ^ 2 ≤ Nat.card W := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hP.to_subgroup W).exists_card_eq
  have hdvd : p ∣ p ^ k := by rw [← hk, ← hN]; exact Subgroup.card_dvd_of_le hNW
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero] at hdvd
      exact absurd (Nat.le_of_dvd one_pos hdvd) (by have := hp.one_lt; omega)
    · exact h0
  have hk1' : k ≠ 1 := by
    rintro rfl
    exact hne (Subgroup.eq_of_le_of_card_ge hNW (by rw [hk, hN, pow_one]))
  rw [hk]
  exact Nat.pow_le_pow_right hp.pos (by omega)

/-- **The classical theorem** (Gorenstein, Finite Groups, 5.4.10(ii); Berkovich, Groups of Prime
Power Order 1, Lemma 1.4): for `p` an odd prime, a noncyclic normal subgroup of a finite `p`-group
contains a normal subgroup of order `p ^ 2` and exponent `p`. -/
theorem exists_normal_elementary_of_not_isCyclic {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ (n : ℕ) (P : Type) [Group P] [Finite P], IsPGroup p P → Nat.card P = n →
      ∀ M : Subgroup P, M.Normal → ¬ IsCyclic M →
        ∃ F : Subgroup P, F ≤ M ∧ F.Normal ∧ Nat.card F = p ^ 2 ∧ ∀ x ∈ F, x ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P _ _ hP hn M hM hnc
  have hMp : ¬ Nat.card M ∣ p := fun h => hnc (isCyclic_of_card_dvd_prime h)
  have hMbot : M ≠ ⊥ := by
    rintro rfl
    exact hMp (by rw [Subgroup.card_bot]; exact one_dvd p)
  obtain ⟨N, hNM, hNc, hNcard⟩ := exists_le_center_card_eq_prime hp hP M hM hMbot
  have hNn : N.Normal := normal_of_le_center' hNc
  have hNp : ∀ x ∈ N, x ^ p = 1 := fun x hx => pow_eq_one_of_mem_of_card_eq hNcard hx
  set π := QuotientGroup.mk' N with hπ
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective N
  set Mb := M.map π with hMb
  have hMbn : Mb.Normal := hM.map π hπs
  have hcardP : Nat.card P = Nat.card (P ⧸ N) * p := by
    rw [← hNcard]; exact Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have hmemM : ∀ x : P, π x ∈ Mb → x ∈ M := by
    intro x hx
    have h : x ∈ Mb.comap π := hx
    rw [hMb, Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hNM] at h
    exact h
  by_cases hcyc : IsCyclic Mb
  · have hcommM : ∀ x ∈ M, ∀ y ∈ M, (x * y)⁻¹ * (y * x) ∈ N := by
      intro x hx y hy
      apply inv_mul_mem_of_mk_commute N
      have h := (isMulCommutative_iff.1 (inferInstance : IsMulCommutative Mb))
        ⟨π x, Subgroup.mem_map_of_mem π hx⟩ ⟨π y, Subgroup.mem_map_of_mem π hy⟩
      have h' := congrArg Subtype.val h
      simpa [hπ] using h'
    set W := omegaOne hp hp2 M N hNc hNp hcommM with hW
    have hWn : W.Normal := omegaOne_normal hp hp2 M N hNc hNp hcommM hM
    have hNW : N ≤ W := fun x hx => ⟨hNM hx, hNp x hx⟩
    obtain ⟨gb, hgb⟩ := IsCyclic.exists_generator (α := Mb)
    obtain ⟨g, hgM, hgπ⟩ := Subgroup.mem_map.1 gb.2
    set H := Subgroup.zpowers g with hH
    have hHM : H ≤ M := (Subgroup.zpowers_le).2 hgM
    have hMH : M ≤ H ⊔ N := by
      intro x hx
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgb ⟨π x, Subgroup.mem_map_of_mem π hx⟩)
      have hk' := congrArg Subtype.val hk
      simp only [Subgroup.coe_zpow] at hk'
      rw [← hgπ, ← map_zpow] at hk'
      have hmem : (g ^ k)⁻¹ * x ∈ N := by
        rw [← QuotientGroup.ker_mk' N]
        rw [MonoidHom.mem_ker, map_mul, map_inv, ← hπ, hk', inv_mul_cancel]
      have hx' : x = g ^ k * ((g ^ k)⁻¹ * x) := (mul_inv_cancel_left _ _).symm
      rw [hx']
      exact Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers g k) hmem
    have hNH : ¬ N ≤ H := by
      intro h
      have hMeq : M = H := le_antisymm (hMH.trans (sup_le le_rfl h)) hHM
      rw [hMeq] at hnc
      exact hnc inferInstance
    have hHN : H ⊓ N = ⊥ := by
      have hdvd : Nat.card (H ⊓ N : Subgroup P) ∣ p := by
        have h := Subgroup.card_dvd_of_le (inf_le_right : H ⊓ N ≤ N)
        rwa [hNcard] at h
      rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
      · exact Subgroup.eq_bot_of_card_eq _ h1
      · exfalso
        have hEq : H ⊓ N = N := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h1, hNcard])
        exact hNH (hEq ▸ inf_le_left)
    have hHbot : H ≠ ⊥ := by
      intro h
      apply hMp
      have hMN : M ≤ N := by rw [h, bot_sup_eq] at hMH; exact hMH
      have h := Subgroup.card_dvd_of_le hMN
      rwa [hNcard] at h
    have hpH : p ^ 1 ≤ Nat.card H := by
      rcases (hP.to_subgroup H).card_eq_or_dvd with h1 | hd
      · exact absurd (Subgroup.eq_bot_of_card_eq H h1) hHbot
      · rw [pow_one]; exact Nat.le_of_dvd Nat.card_pos hd
    obtain ⟨Hp, hHpH, hHp⟩ := Sylow.exists_subgroup_le_card_pow_prime_of_le_card hp hP hpH
    rw [pow_one] at hHp
    have hHpW : Hp ≤ W := fun x hx => ⟨hHM (hHpH hx), pow_eq_one_of_mem_of_card_eq hHp hx⟩
    have hne : N ≠ W := by
      intro h
      have hHpN : Hp ≤ H ⊓ N := le_inf hHpH (h ▸ hHpW)
      rw [hHN, le_bot_iff] at hHpN
      rw [hHpN, Subgroup.card_bot] at hHp
      exact hp.one_lt.ne hHp
    obtain ⟨F, hFW, hFn, hF⟩ :=
      exists_normal_card_eq_sq hp hP W hWn (sq_le_card_of_card_eq_prime hp hP hNW hNcard hne)
    exact ⟨F, fun x hx => (hFW hx).1, hFn, hF, fun x hx => (hFW hx).2⟩
  · have hlt : Nat.card (P ⧸ N) < n := by
      rw [← hn, hcardP]
      exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
    obtain ⟨Fb, hFbM, hFbn, hFb, hFbp⟩ :=
      ih _ hlt (P ⧸ N) (hP.to_quotient N) rfl Mb hMbn hcyc
    set E := Fb.comap π with hE
    have hEn : E.Normal := hFbn.comap π
    have hEM : E ≤ M := fun x hx => hmemM x (hFbM hx)
    have hEcard : Nat.card E = p ^ 3 := by
      have h1 := Subgroup.card_mul_index E
      have h2 := Subgroup.card_mul_index Fb
      rw [hE, Subgroup.index_comap_of_surjective Fb hπs] at h1
      rw [← hE] at h1
      rw [hcardP, ← h2, hFb] at h1
      have hidx : Fb.index ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h2
        exact (Nat.card_pos (α := P ⧸ N)).ne' h2.symm
      have : Nat.card E * Fb.index = p ^ 3 * Fb.index := by rw [h1]; ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hidx) this
    have hFbcomm := isMulCommutative_iff.1
      (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (G := Fb) hFb)
    have hcommE : ∀ x ∈ E, ∀ y ∈ E, (x * y)⁻¹ * (y * x) ∈ N := by
      intro x hx y hy
      apply inv_mul_mem_of_mk_commute N
      have h := congrArg Subtype.val (hFbcomm ⟨π x, hx⟩ ⟨π y, hy⟩)
      simpa [hπ] using h
    have hpowE : ∀ x ∈ E, x ^ p ∈ N := by
      intro x hx
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_pow, ← hπ]
      exact hFbp (π x) hx
    set W := omegaOne hp hp2 E N hNc hNp hcommE with hW
    have hWn : W.Normal := omegaOne_normal hp hp2 E N hNc hNp hcommE hEn
    have hrange : (powPrimeHom hp hp2 E N hNc hNp hcommE).range ≤ N := by
      rintro _ ⟨x, rfl⟩
      exact hpowE x x.2
    have hr : Nat.card (powPrimeHom hp hp2 E N hNc hNp hcommE).range ≤ p :=
      Nat.le_of_dvd hp.pos (by have h := Subgroup.card_dvd_of_le hrange; rwa [hNcard] at h)
    have hmul := card_omegaOne_mul hp hp2 E N hNc hNp hcommE
    rw [hEcard] at hmul
    have hWcard : p ^ 2 ≤ Nat.card W := by
      have h3 : p ^ 2 * p ≤ Nat.card W * p := by
        calc p ^ 2 * p = p ^ 3 := by ring
          _ = Nat.card W * Nat.card (powPrimeHom hp hp2 E N hNc hNp hcommE).range := hmul.symm
          _ ≤ Nat.card W * p := Nat.mul_le_mul_left _ hr
      exact Nat.le_of_mul_le_mul_right h3 hp.pos
    obtain ⟨F, hFW, hFn, hF⟩ := exists_normal_card_eq_sq hp hP W hWn hWcard
    exact ⟨F, fun x hx => hEM (hFW hx).1, hFn, hF, fun x hx => (hFW hx).2⟩

/-- A normal subgroup `F` of order `p ^ 2` carries the stratum data
with `K = F`: `N = ⁅F, P⁆` when it has order `p`, any subgroup of order `p` of `F` when `F` is
central. -/
theorem exists_stratum_of_normal_card_sq {p : ℕ} (hp : p.Prime) [Finite P] (hP : IsPGroup p P)
    (F : Subgroup P) (hFn : F.Normal) (hF : Nat.card F = p ^ 2) :
    ∃ N : Subgroup P, N ≤ center P ∧ Nat.card N = p ∧ N ≤ F ∧ ∀ k ∈ F, ∀ g : P, ⁅k, g⁆ ∈ N := by
  have : Fact p.Prime := ⟨hp⟩
  have := hFn
  set B := ⁅F, (⊤ : Subgroup P)⁆ with hB
  have hle : B ≤ F := Subgroup.commutator_le_left _ _
  have hFbot : F ≠ ⊥ := by
    rintro rfl
    rw [Subgroup.card_bot] at hF
    have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
    omega
  have hne : B ≠ F := commutator_top_ne hp hP F hFbot
  have hdvd : Nat.card B ∣ p ^ 2 := by
    have h := Subgroup.card_dvd_of_le hle
    rwa [hF] at h
  obtain ⟨i, hi2, hi⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hmem : ∀ k ∈ F, ∀ g : P, ⁅k, g⁆ ∈ B := fun k hk g =>
    Subgroup.commutator_mem_commutator hk (Subgroup.mem_top g)
  rcases Nat.lt_or_ge i 1 with h0 | h1
  · have hi0 : i = 0 := by omega
    rw [hi0, pow_zero] at hi
    have hBbot : B = ⊥ := Subgroup.eq_bot_of_card_eq B hi
    have hFc : F ≤ center P := le_center_of_commutator_top_eq_bot hBbot
    obtain ⟨N, hNF, hN⟩ := Sylow.exists_subgroup_le_card_pow_prime_of_le_card (n := 1) hp hP
      (H := F) (by rw [hF]; exact Nat.pow_le_pow_right hp.pos (by norm_num))
    refine ⟨N, hNF.trans hFc, by rw [hN, pow_one], hNF, fun k hk g => ?_⟩
    have h := hmem k hk g
    rw [hBbot, Subgroup.mem_bot] at h
    rw [h]
    exact N.one_mem
  · have hi1 : i = 1 := by
      rcases Nat.lt_or_ge i 2 with h | h
      · omega
      · exfalso
        have hi2' : i = 2 := by omega
        rw [hi2'] at hi
        exact hne (Subgroup.eq_of_le_of_card_ge hle (by rw [hi, hF]))
    rw [hi1, pow_one] at hi
    exact ⟨B, le_center_of_card_eq_prime hp hP B inferInstance hi, hi, hle, hmem⟩

/-- **Stratum.** For `p` an odd prime and `M` a noncyclic normal
subgroup of a finite `p`-group `P` there are `N ≤ K ≤ M`, `N` central of order `p`, `|K| = p ^ 2`,
`⁅K, P⁆ ⊆ N`, `K` of exponent `p`. -/
theorem exists_stratum_of_not_isCyclic {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [Finite P]
    (hP : IsPGroup p P)
    (M : Subgroup P) (hM : M.Normal) (hnc : ¬ IsCyclic M) :
    ∃ N K : Subgroup P, N ≤ Subgroup.center P ∧ Nat.card N = p ∧ N ≤ K ∧ K ≤ M ∧
      Nat.card K = p ^ 2 ∧ (∀ k ∈ K, ∀ g : P, ⁅k, g⁆ ∈ N) ∧ ∀ k ∈ K, k ^ p = 1 := by
  obtain ⟨F, hFM, hFn, hF, hFp⟩ :=
    exists_normal_elementary_of_not_isCyclic hp hp2 _ P hP rfl M hM hnc
  obtain ⟨N, hNc, hN, hNF, hcomm⟩ := exists_stratum_of_normal_card_sq hp hP F hFn hF
  exact ⟨N, F, hNc, hN, hNF, hFM, hF, hcomm, hFp⟩

/-- `exists_stratum_of_not_isCyclic` with its quantifier prefix. -/
theorem forall_exists_stratum : ∀ p, p.Prime → p ≠ 2 → ∀ (P : Type) [Group P] [Finite P],
    IsPGroup p P → ∀ M : Subgroup P, M.Normal → ¬ IsCyclic M →
      ∃ N K : Subgroup P, N ≤ Subgroup.center P ∧ Nat.card N = p ∧ N ≤ K ∧ K ≤ M ∧
        Nat.card K = p ^ 2 ∧ (∀ k ∈ K, ∀ g : P, ⁅k, g⁆ ∈ N) ∧ ∀ k ∈ K, k ^ p = 1 :=
  fun _ hp hp2 _ _ _ hP M hM hnc => exists_stratum_of_not_isCyclic hp hp2 hP M hM hnc

/-- **The case `M = ⊤`**: every noncyclic finite `p`-group, `p` odd, has the stratum data
`ec2_StratumCp2`. -/
theorem stratumCp2_of_not_isCyclic {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [Finite P]
    (hP : IsPGroup p P) (hnc : ¬ IsCyclic P) : ec2_StratumCp2 p P := by
  have htop : ¬ IsCyclic (⊤ : Subgroup P) := by
    intro h
    exact hnc (isCyclic_of_surjective (Subgroup.topEquiv (G := P)).toMonoidHom
      (Subgroup.topEquiv (G := P)).surjective)
  obtain ⟨N, K, hNc, hN, hNK, -, hK, hcomm, hKp⟩ :=
    exists_stratum_of_not_isCyclic hp hp2 hP ⊤ inferInstance htop
  exact ⟨N, K, hNc, hN, hNK, hK, hcomm, hKp⟩

/-- **The case `M = P'`**: with `P'` noncyclic the stratum lies in `P' ≤ Φ(P)`. -/
theorem exists_stratum_le_commutator {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [Finite P]
    (hP : IsPGroup p P) (hnc : ¬ IsCyclic (commutator P)) :
    ∃ N K : Subgroup P, N ≤ Subgroup.center P ∧ Nat.card N = p ∧ N ≤ K ∧ K ≤ commutator P ∧
      K ≤ frattini P ∧ Nat.card K = p ^ 2 ∧ (∀ k ∈ K, ∀ g : P, ⁅k, g⁆ ∈ N) ∧
        ∀ k ∈ K, k ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, K, hNc, hN, hNK, hKM, hK, hcomm, hKp⟩ :=
    exists_stratum_of_not_isCyclic hp hp2 hP (commutator P) inferInstance hnc
  exact ⟨N, K, hNc, hN, hNK, hKM, hKM.trans (BurnsideBasis.commutator_le_frattini hP), hK, hcomm,
    hKp⟩

end ElementaryNormal

end CayleyPGroupTimesTwo
