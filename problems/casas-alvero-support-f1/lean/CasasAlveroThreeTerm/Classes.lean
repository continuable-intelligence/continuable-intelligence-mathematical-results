import CasasAlveroThreeTerm.Cover

set_option autoImplicit false

/-!
# Structural classes of `BinomialCover`

`CoverAt d m₁ m₂ m₃` is the certificate disjunction of `BinomialCover` at one tuple, and
`not_hasCA_of_coverAt` turns it into the failure of the Casas-Alvero property for every polynomial
of the stratum with that support. Three laws on binomial coefficients carry the certificates:

* `prime_dvd_choose_of_pow_dvd` (VAL): `p^a ∣ n` and `p^a ∤ m` give `p ∣ C(n, m)`;
* `choose_sub_choose_div_pow` (Lucas for multiples): `p^a ∣ n`, `p^a ∣ m` give
  `C(n, m) ≡ C(n / p^a, m / p^a) (mod p)`;
* `prime_dvd_choose_of_mod_lt` (Lucas, lowest digit): `n % p < m % p` gives `p ∣ C(n, m)`.

Classes: A (a prime-power part of `d` divides no index: P' with `g = p`), U (exactly one index is
divisible by the part, and its unitary residue is not `1` mod `p`: P', R13 or R23), D (low-digit
places at an arbitrary prime: P', R23, R13). `binomialCover_of_residual` reduces `BinomialCover`
to the tuples outside class U (class A is the case `J = ∅` of `UnitaryCertificate`).
-/

namespace CasasAlveroThreeTerm

open Polynomial

variable {K : Type} [Field K]

/-- The certificate disjunction of `BinomialCover` at the tuple `(d, m₁, m₂, m₃)`. -/
def CoverAt (d m₁ m₂ m₃ : ℕ) : Prop :=
  (∃ g : ℤ, g ∣ (d.choose (d - m₁) : ℤ) ∧ g ∣ (d.choose (d - m₂) : ℤ) ∧
      ¬ g ∣ (d.choose (d - m₃) : ℤ) - 1) ∨
  (∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (d.choose (d - m₂) : ℤ) ∧
      (p : ℤ) ∣ ((d - m₁).choose (d - m₂) : ℤ) * (d.choose (d - m₁) : ℤ) ∧
      (p : ℤ) ∣ (d.choose (d - m₃) : ℤ) ∧
      (p : ℤ) ∣ ((d - m₁).choose (d - m₃) : ℤ) * (d.choose (d - m₁) : ℤ) ∧
      ¬ (p : ℤ) ∣ (d.choose (d - m₁) : ℤ) - 1) ∨
  (∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (d.choose (d - m₁) : ℤ) ∧
      (p : ℤ) ∣ (d.choose (d - m₃) : ℤ) ∧ (p : ℤ) ∣ ((d - m₂).choose (d - m₃) : ℤ) ∧
      ¬ (p : ℤ) ∣ (d.choose (d - m₂) : ℤ) - 1)

/-- `BinomialCover` is `CoverAt` at every tuple of the stratum. -/
theorem binomialCover_iff :
    BinomialCover ↔ ∀ d m₁ m₂ m₃ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ < m₃ → m₃ ≤ d - 1 →
      CoverAt d m₁ m₂ m₃ :=
  Iff.rfl

/-- A certificate at one tuple excludes the Casas-Alvero property for that support. -/
theorem not_hasCA_of_coverAt [CharZero K] {d m₁ m₂ m₃ : ℕ} {a b c : K} (h1 : 2 ≤ m₁)
    (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : CoverAt d m₁ m₂ m₃) : ¬ HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c) := by
  rcases h with ⟨g, hg1, hg2, hg3⟩ | ⟨p, hp, h2, h12', h3', h13, hc'⟩ |
      ⟨p, hp, h1', h3', h23', hc'⟩
  · exact not_hasCA_of_dvd h1 h12 h23 h3 ha hb hc hg1 hg2 hg3
  · exact not_hasCA_of_residue₂₃ h1 h12 h23 h3 ha hb hc hp h2 h12' h3' h13 hc'
  · exact not_hasCA_of_residue₁₃ h1 h12 h23 h3 ha hb hc hp h1' h3' h23' hc'

/-! ### Three laws on binomial coefficients -/

/-- **(VAL)** `p^a ∣ n` and `p^a ∤ m` give `p ∣ C(n, m)`: from `n C(n-1, m-1) = C(n, m) m`,
`p^a ∣ C(n, m) m`, and `p ∤ C(n, m)` would give `p^a ∣ m`. -/
lemma prime_dvd_choose_of_pow_dvd {p a n m : ℕ} (hp : p.Prime) (hn : p ^ a ∣ n)
    (hm : ¬ p ^ a ∣ m) : p ∣ n.choose m := by
  by_contra h
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact absurd (h0 ▸ dvd_zero _) hm
    · exact ⟨m - 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    exact h (by simp)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have key := Nat.add_one_mul_choose_eq n' m'
  have hcop : Nat.Coprime (p ^ a) ((n' + 1).choose (m' + 1)) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  apply hm
  have hdiv : p ^ a ∣ (n' + 1).choose (m' + 1) * (m' + 1) := key ▸ dvd_mul_of_dvd_left hn _
  exact hcop.dvd_of_dvd_mul_left hdiv

/-- **(Lucas for multiples)** `p^a ∣ n`, `p^a ∣ m` give `C(n, m) ≡ C(n / p^a, m / p^a) (mod p)`. -/
lemma choose_sub_choose_div_pow {p a n m : ℕ} (hp : p.Prime) (hn : p ^ a ∣ n) (hm : p ^ a ∣ m) :
    (p : ℤ) ∣ (n.choose m : ℤ) - ((n / p ^ a).choose (m / p ^ a) : ℤ) := by
  have := Fact.mk hp
  obtain ⟨u, rfl⟩ := hn
  obtain ⟨w, rfl⟩ := hm
  have hpa : 0 < p ^ a := pow_pos hp.pos a
  rw [Nat.mul_div_cancel_left u hpa, Nat.mul_div_cancel_left w hpa]
  exact (Choose.choose_pow_mul_pow_mul_modEq_choose (p := p) (k := a) (a := u) (b := w)).symm.dvd

/-- **(Lucas, lowest digit)** `n % p < m % p` gives `p ∣ C(n, m)`. -/
lemma prime_dvd_choose_of_mod_lt {p n m : ℕ} (hp : p.Prime) (h : n % p < m % p) :
    p ∣ n.choose m := by
  have := Fact.mk hp
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := m) (p := p)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at hL
  exact Nat.modEq_zero_iff_dvd.1 hL

/-! ### Small arithmetic of the certificates -/

lemma not_dvd_sub_one_of_dvd {p : ℕ} (hp : p.Prime) {x : ℤ} (h : (p : ℤ) ∣ x) :
    ¬ (p : ℤ) ∣ x - 1 := fun h' => by
  have h1 := dvd_sub h h'
  rw [sub_sub_cancel] at h1
  exact hp.not_dvd_one (by exact_mod_cast h1)

lemma not_dvd_sub_one_of_dvd_sub {p : ℤ} {x y : ℤ} (h : p ∣ x - y) (hy : ¬ p ∣ y - 1) :
    ¬ p ∣ x - 1 := fun h' => hy (by
  have h1 := dvd_sub h' h
  rwa [sub_sub_sub_cancel_left] at h1)

lemma choose_sub_eq {d m : ℕ} (hm : m ≤ d) : (d.choose (d - m) : ℤ) = (d.choose m : ℤ) := by
  rw [Nat.choose_symm hm]

lemma choose_sub_sub_eq {d i j : ℕ} (hij : i ≤ j) (hj : j ≤ d) :
    ((d - i).choose (d - j) : ℤ) = ((d - i).choose (j - i) : ℤ) := by
  rw [Nat.choose_symm_of_eq_add (by omega : d - i = (d - j) + (j - i))]

lemma pow_dvd_sub {p a x y : ℕ} (hx : p ^ a ∣ x) (hy : p ^ a ∣ y) : p ^ a ∣ x - y :=
  Nat.dvd_sub hx hy

lemma not_pow_dvd_sub {q x y : ℕ} (hyx : y ≤ x) (hy : q ∣ y) (hx : ¬ q ∣ x) : ¬ q ∣ x - y :=
  fun h => hx (by
    have := dvd_add h hy
    rwa [Nat.sub_add_cancel hyx] at this)

lemma not_pow_dvd_sub' {q x y : ℕ} (hyx : y ≤ x) (hy : ¬ q ∣ y) (hx : q ∣ x) : ¬ q ∣ x - y :=
  fun h => hy (by
    have := Nat.dvd_sub hx h
    rwa [Nat.sub_sub_self hyx] at this)

/-! ### Class A: a prime-power part of `d` divides no index -/

/-- **Class A.** A prime power `p^a ∣ d` dividing none of `m₁, m₂, m₃` gives P' with `g = p`. -/
theorem coverAt_of_primePow {d m₁ m₂ m₃ p a : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) (hp : p.Prime) (hd : p ^ a ∣ d) (n₁ : ¬ p ^ a ∣ m₁) (n₂ : ¬ p ^ a ∣ m₂)
    (n₃ : ¬ p ^ a ∣ m₃) : CoverAt d m₁ m₂ m₃ := by
  have hv : ∀ m, m ≤ d → ¬ p ^ a ∣ m → (p : ℤ) ∣ (d.choose (d - m) : ℤ) := fun m hm hn => by
    rw [choose_sub_eq hm]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_pow_dvd hp hd hn)
  exact Or.inl ⟨p, hv m₁ (by omega) n₁, hv m₂ (by omega) n₂,
    not_dvd_sub_one_of_dvd hp (hv m₃ (by omega) n₃)⟩

/-- Prime-power degrees lie in class A (`a = k`). -/
theorem coverAt_of_eq_pow {d m₁ m₂ m₃ p k : ℕ} (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) (hp : p.Prime) (hd : d = p ^ k) : CoverAt d m₁ m₂ m₃ := by
  have hn : ∀ m, 0 < m → m < d → ¬ p ^ k ∣ m := fun m h0 hm h =>
    absurd (Nat.le_of_dvd h0 h) (by omega)
  exact coverAt_of_primePow h12 h23 h3 hp (hd ▸ dvd_refl _) (hn m₁ (by omega) (by omega))
    (hn m₂ (by omega) (by omega)) (hn m₃ (by omega) (by omega))

/-! ### Class U: exactly one index carries the prime-power part -/

/-- **Class U, index 3 (P').** `p^a ∣ d`, `p^a ∤ m₁, m₂`, `p^a ∣ m₃` and
`C(d / p^a, m₃ / p^a) ≢ 1 (mod p)`. -/
theorem coverAt_of_unitary₃ {d m₁ m₂ m₃ p a : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) (hp : p.Prime) (hd : p ^ a ∣ d) (n₁ : ¬ p ^ a ∣ m₁) (n₂ : ¬ p ^ a ∣ m₂)
    (d₃ : p ^ a ∣ m₃) (hr : ¬ (p : ℤ) ∣ ((d / p ^ a).choose (m₃ / p ^ a) : ℤ) - 1) :
    CoverAt d m₁ m₂ m₃ := by
  have hv : ∀ m, m ≤ d → ¬ p ^ a ∣ m → (p : ℤ) ∣ (d.choose (d - m) : ℤ) := fun m hm hn => by
    rw [choose_sub_eq hm]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_pow_dvd hp hd hn)
  refine Or.inl ⟨p, hv m₁ (by omega) n₁, hv m₂ (by omega) n₂, ?_⟩
  rw [choose_sub_eq (by omega)]
  exact not_dvd_sub_one_of_dvd_sub (choose_sub_choose_div_pow hp hd d₃) hr

/-- **Class U, index 2 (R13).** `p^a ∣ d`, `p^a ∤ m₁, m₃`, `p^a ∣ m₂` and
`C(d / p^a, m₂ / p^a) ≢ 1 (mod p)`. -/
theorem coverAt_of_unitary₂ {d m₁ m₂ m₃ p a : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) (hp : p.Prime) (hd : p ^ a ∣ d) (n₁ : ¬ p ^ a ∣ m₁) (d₂ : p ^ a ∣ m₂)
    (n₃ : ¬ p ^ a ∣ m₃) (hr : ¬ (p : ℤ) ∣ ((d / p ^ a).choose (m₂ / p ^ a) : ℤ) - 1) :
    CoverAt d m₁ m₂ m₃ := by
  have hv : ∀ m, m ≤ d → ¬ p ^ a ∣ m → (p : ℤ) ∣ (d.choose (d - m) : ℤ) := fun m hm hn => by
    rw [choose_sub_eq hm]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_pow_dvd hp hd hn)
  refine Or.inr (Or.inr ⟨p, hp, hv m₁ (by omega) n₁, hv m₃ (by omega) n₃, ?_, ?_⟩)
  · rw [choose_sub_sub_eq h23.le (by omega)]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_pow_dvd hp (pow_dvd_sub hd d₂)
      (not_pow_dvd_sub h23.le d₂ n₃))
  · rw [choose_sub_eq (by omega)]
    exact not_dvd_sub_one_of_dvd_sub (choose_sub_choose_div_pow hp hd d₂) hr

/-- **Class U, index 1 (R23).** `p^a ∣ d`, `p^a ∤ m₂, m₃`, `p^a ∣ m₁` and
`C(d / p^a, m₁ / p^a) ≢ 1 (mod p)`. -/
theorem coverAt_of_unitary₁ {d m₁ m₂ m₃ p a : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) (hp : p.Prime) (hd : p ^ a ∣ d) (d₁ : p ^ a ∣ m₁) (n₂ : ¬ p ^ a ∣ m₂)
    (n₃ : ¬ p ^ a ∣ m₃) (hr : ¬ (p : ℤ) ∣ ((d / p ^ a).choose (m₁ / p ^ a) : ℤ) - 1) :
    CoverAt d m₁ m₂ m₃ := by
  have hv : ∀ m, m ≤ d → ¬ p ^ a ∣ m → (p : ℤ) ∣ (d.choose (d - m) : ℤ) := fun m hm hn => by
    rw [choose_sub_eq hm]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_pow_dvd hp hd hn)
  have hd₁ : p ^ a ∣ d - m₁ := pow_dvd_sub hd d₁
  refine Or.inr (Or.inl ⟨p, hp, hv m₂ (by omega) n₂, ?_, hv m₃ (by omega) n₃, ?_, ?_⟩)
  · rw [choose_sub_sub_eq h12.le (by omega)]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_pow_dvd hp hd₁
      (not_pow_dvd_sub h12.le d₁ n₂))) _
  · rw [choose_sub_sub_eq (h12.trans h23).le (by omega)]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_pow_dvd hp hd₁
      (not_pow_dvd_sub (h12.trans h23).le d₁ n₃))) _
  · rw [choose_sub_eq (by omega)]
    exact not_dvd_sub_one_of_dvd_sub (choose_sub_choose_div_pow hp hd d₁) hr

/-! ### Class D: low-digit places at an arbitrary prime -/

/-- **Class D, P'.** `d % p < m₁ % p`, `d % p < m₂ % p` and `C(d, m₃) ≢ 1 (mod p)`. Contains the
window place of `StrongPrime.lean` (`p ≤ d < 2p`, `d % p = d - p`). -/
theorem coverAt_of_digit {d m₁ m₂ m₃ p : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1)
    (hp : p.Prime) (e₁ : d % p < m₁ % p) (e₂ : d % p < m₂ % p)
    (hr : ¬ (p : ℤ) ∣ (d.choose m₃ : ℤ) - 1) : CoverAt d m₁ m₂ m₃ := by
  refine Or.inl ⟨p, ?_, ?_, ?_⟩
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_mod_lt hp e₁)
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_mod_lt hp e₂)
  · rwa [choose_sub_eq (by omega)]

/-- **Class D, R23.** `d % p < m₂ % p, m₃ % p`, `(d - m₁) % p < (m₂ - m₁) % p, (m₃ - m₁) % p` and
`C(d, m₁) ≢ 1 (mod p)`. -/
theorem coverAt_of_digit₂₃ {d m₁ m₂ m₃ p : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1)
    (hp : p.Prime) (e₂ : d % p < m₂ % p) (e₃ : d % p < m₃ % p)
    (e₁₂ : (d - m₁) % p < (m₂ - m₁) % p) (e₁₃ : (d - m₁) % p < (m₃ - m₁) % p)
    (hr : ¬ (p : ℤ) ∣ (d.choose m₁ : ℤ) - 1) : CoverAt d m₁ m₂ m₃ := by
  refine Or.inr (Or.inl ⟨p, hp, ?_, ?_, ?_, ?_, ?_⟩)
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_mod_lt hp e₂)
  · rw [choose_sub_sub_eq h12.le (by omega)]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_mod_lt hp e₁₂)) _
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_mod_lt hp e₃)
  · rw [choose_sub_sub_eq (h12.trans h23).le (by omega)]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_mod_lt hp e₁₃)) _
  · rwa [choose_sub_eq (by omega)]

/-- **Class D, R13.** `d % p < m₁ % p, m₃ % p`, `(d - m₂) % p < (m₃ - m₂) % p` and
`C(d, m₂) ≢ 1 (mod p)`. -/
theorem coverAt_of_digit₁₃ {d m₁ m₂ m₃ p : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1)
    (hp : p.Prime) (e₁ : d % p < m₁ % p) (e₃ : d % p < m₃ % p)
    (e₂₃ : (d - m₂) % p < (m₃ - m₂) % p) (hr : ¬ (p : ℤ) ∣ (d.choose m₂ : ℤ) - 1) :
    CoverAt d m₁ m₂ m₃ := by
  refine Or.inr (Or.inr ⟨p, hp, ?_, ?_, ?_, ?_⟩)
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_mod_lt hp e₁)
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_mod_lt hp e₃)
  · rw [choose_sub_sub_eq h23.le (by omega)]
    exact Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_mod_lt hp e₂₃)
  · rwa [choose_sub_eq (by omega)]

/-! ### The pass-5 families lie in class U -/

lemma residue_two_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ ((Nat.choose 2 1 : ℕ) : ℤ) - 1 := by
  norm_num
  exact_mod_cast hp.not_dvd_one

/-- **Family F1** `(2q, 2, q, 2q - 1)`, `q = p^e ≥ 3`: class U, index 2 (R13 at `p`, residue
`C(2, 1) = 2`). -/
theorem coverAt_family₁ {p e : ℕ} (hp : p.Prime) (hq : 3 ≤ p ^ e) :
    CoverAt (2 * p ^ e) 2 (p ^ e) (2 * p ^ e - 1) := by
  set q := p ^ e with hqdef
  have n₁ : ¬ q ∣ 2 := fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
  have n₃ : ¬ q ∣ 2 * q - 1 := fun h => by
    have h1 := Nat.dvd_sub (dvd_mul_left q 2) h
    rw [show 2 * q - (2 * q - 1) = 1 by omega] at h1
    exact absurd (Nat.le_of_dvd (by norm_num) h1) (by omega)
  refine coverAt_of_unitary₂ (by omega) (by omega) le_rfl hp (dvd_mul_left q 2) n₁ dvd_rfl n₃ ?_
  rw [Nat.mul_div_cancel _ (by omega : 0 < q), Nat.div_self (by omega : 0 < q)]
  exact residue_two_one hp

/-- **Family F2** `(2q, q, 2q - 2, 2q - 1)`, `q = p^e ≥ 3`: class U, index 1 (R23 at `p`, residue
`C(2, 1) = 2`). -/
theorem coverAt_family₂ {p e : ℕ} (hp : p.Prime) (hq : 3 ≤ p ^ e) :
    CoverAt (2 * p ^ e) (p ^ e) (2 * p ^ e - 2) (2 * p ^ e - 1) := by
  set q := p ^ e with hqdef
  have n₂ : ¬ q ∣ 2 * q - 2 := fun h => by
    have h1 := Nat.dvd_sub (dvd_mul_left q 2) h
    rw [show 2 * q - (2 * q - 2) = 2 by omega] at h1
    exact absurd (Nat.le_of_dvd (by norm_num) h1) (by omega)
  have n₃ : ¬ q ∣ 2 * q - 1 := fun h => by
    have h1 := Nat.dvd_sub (dvd_mul_left q 2) h
    rw [show 2 * q - (2 * q - 1) = 1 by omega] at h1
    exact absurd (Nat.le_of_dvd (by norm_num) h1) (by omega)
  refine coverAt_of_unitary₁ (by omega) (by omega) le_rfl hp (dvd_mul_left q 2) dvd_rfl n₂ n₃ ?_
  rw [Nat.mul_div_cancel _ (by omega : 0 < q), Nat.div_self (by omega : 0 < q)]
  exact residue_two_one hp

/-! ### Certificates by class and the residual reduction -/

/-- Class A or class U at some prime power `p^a ∣ d`. -/
def UnitaryCertificate (d m₁ m₂ m₃ : ℕ) : Prop :=
  ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d ∧
    ((¬ p ^ a ∣ m₁ ∧ ¬ p ^ a ∣ m₂ ∧ ¬ p ^ a ∣ m₃) ∨
     (p ^ a ∣ m₁ ∧ ¬ p ^ a ∣ m₂ ∧ ¬ p ^ a ∣ m₃ ∧
        ¬ (p : ℤ) ∣ ((d / p ^ a).choose (m₁ / p ^ a) : ℤ) - 1) ∨
     (¬ p ^ a ∣ m₁ ∧ p ^ a ∣ m₂ ∧ ¬ p ^ a ∣ m₃ ∧
        ¬ (p : ℤ) ∣ ((d / p ^ a).choose (m₂ / p ^ a) : ℤ) - 1) ∨
     (¬ p ^ a ∣ m₁ ∧ ¬ p ^ a ∣ m₂ ∧ p ^ a ∣ m₃ ∧
        ¬ (p : ℤ) ∣ ((d / p ^ a).choose (m₃ / p ^ a) : ℤ) - 1))

/-- Class D at some prime. -/
def DigitCertificate (d m₁ m₂ m₃ : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧
    ((d % p < m₁ % p ∧ d % p < m₂ % p ∧ ¬ (p : ℤ) ∣ (d.choose m₃ : ℤ) - 1) ∨
     (d % p < m₂ % p ∧ d % p < m₃ % p ∧ (d - m₁) % p < (m₂ - m₁) % p ∧
        (d - m₁) % p < (m₃ - m₁) % p ∧ ¬ (p : ℤ) ∣ (d.choose m₁ : ℤ) - 1) ∨
     (d % p < m₁ % p ∧ d % p < m₃ % p ∧ (d - m₂) % p < (m₃ - m₂) % p ∧
        ¬ (p : ℤ) ∣ (d.choose m₂ : ℤ) - 1))

theorem coverAt_of_unitaryCertificate {d m₁ m₂ m₃ : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) (h : UnitaryCertificate d m₁ m₂ m₃) : CoverAt d m₁ m₂ m₃ := by
  obtain ⟨p, a, hp, hd, hA | ⟨d₁, n₂, n₃, hr⟩ | ⟨n₁, d₂, n₃, hr⟩ | ⟨n₁, n₂, d₃, hr⟩⟩ := h
  · exact coverAt_of_primePow h12 h23 h3 hp hd hA.1 hA.2.1 hA.2.2
  · exact coverAt_of_unitary₁ h12 h23 h3 hp hd d₁ n₂ n₃ hr
  · exact coverAt_of_unitary₂ h12 h23 h3 hp hd n₁ d₂ n₃ hr
  · exact coverAt_of_unitary₃ h12 h23 h3 hp hd n₁ n₂ d₃ hr

theorem coverAt_of_digitCertificate {d m₁ m₂ m₃ : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) (h : DigitCertificate d m₁ m₂ m₃) : CoverAt d m₁ m₂ m₃ := by
  obtain ⟨p, hp, ⟨e₁, e₂, hr⟩ | ⟨e₂, e₃, e₁₂, e₁₃, hr⟩ | ⟨e₁, e₃, e₂₃, hr⟩⟩ := h
  · exact coverAt_of_digit h12 h23 h3 hp e₁ e₂ hr
  · exact coverAt_of_digit₂₃ h12 h23 h3 hp e₂ e₃ e₁₂ e₁₃ hr
  · exact coverAt_of_digit₁₃ h12 h23 h3 hp e₁ e₃ e₂₃ hr

/-- **Residual reduction.** `BinomialCover` follows from `CoverAt` on the tuples without a
unitary certificate (outside classes A and U). The hypothesis is the subject of the implication. -/
theorem binomialCover_of_residual
    (h : ∀ d m₁ m₂ m₃ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ < m₃ → m₃ ≤ d - 1 →
      ¬ UnitaryCertificate d m₁ m₂ m₃ → CoverAt d m₁ m₂ m₃) : BinomialCover := by
  intro d m₁ m₂ m₃ h1 h12 h23 h3
  by_cases hU : UnitaryCertificate d m₁ m₂ m₃
  · exact coverAt_of_unitaryCertificate h12 h23 h3 hU
  · exact h d m₁ m₂ m₃ h1 h12 h23 h3 hU

/-- **Digit form of the residual reduction.** A digit certificate on every tuple outside classes
A and U gives `Statement`. The hypothesis is the subject of the implication. -/
theorem statement_of_digit_residual
    (h : ∀ d m₁ m₂ m₃ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ < m₃ → m₃ ≤ d - 1 →
      ¬ UnitaryCertificate d m₁ m₂ m₃ → DigitCertificate d m₁ m₂ m₃) : Statement :=
  statement_of_binomialCover (binomialCover_of_residual fun d m₁ m₂ m₃ h1 h12 h23 h3 hU =>
    coverAt_of_digitCertificate h12 h23 h3 (h d m₁ m₂ m₃ h1 h12 h23 h3 hU))

/-- Stratum form of classes A and U: no Casas-Alvero polynomial with such a support. -/
theorem not_hasCA_of_unitaryCertificate [CharZero K] {d m₁ m₂ m₃ : ℕ} {a b c : K}
    (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : UnitaryCertificate d m₁ m₂ m₃) :
    ¬ HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c) :=
  not_hasCA_of_coverAt h1 h12 h23 h3 ha hb hc (coverAt_of_unitaryCertificate h12 h23 h3 h)

/-- Stratum form in prime-power degrees (class A); the conjecture is known in these degrees, so
this is a check. -/
theorem not_hasCA_of_eq_pow [CharZero K] {d m₁ m₂ m₃ p k : ℕ} {a b c : K} (h1 : 2 ≤ m₁)
    (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : p.Prime) (hd : d = p ^ k) : ¬ HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c) :=
  not_hasCA_of_coverAt h1 h12 h23 h3 ha hb hc (coverAt_of_eq_pow h1 h12 h23 h3 hp hd)

end CasasAlveroThreeTerm
