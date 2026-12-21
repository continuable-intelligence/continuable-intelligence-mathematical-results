import CasasAlveroThreeTerm.SecondApprox

set_option autoImplicit false

/-!
# The line `m₃ = d - 1`: LAST at its edges, and `BinomialCover'` from two prime statements

On the line `m₃ = d - 1` the place P' needs a divisor of `G = gcd(C(d,m₁), C(d,m₂))` outside
`d - 1` (`coverAt_of_last`). LAST describes the triples with `G ∣ d - 1`. Its two edges are laws:
for `m₁ = 2` the index divisor `d / gcd(d, m₂)`, which divides `C(d, m₂)`, is coprime to
`C(d, 2)` and divides `2 C(d, 2) = d (d - 1)`, so it is `2`, and `(d, m₂) = (2q, q)` with `q`
odd (`last_two`); `m₂ = d - 2` is the mirror (`last_two'`). The remaining core is `LastCore`
(`3 ≤ m₁ < m₂ ≤ d - 3`). `binomialCover'_of_commonPrime_last` assembles `BinomialCover'` from the
common-prime statement off the line (`CommonPrimeOffLine`) and LAST; both are the subject of the
implication, not premises of a main theorem.
-/

namespace CasasAlveroThreeTerm

/-- **Index divisor.** `d / gcd(d, m)` divides `C(d, m)` (from `m C(d, m) = d C(d-1, m-1)`). -/
lemma div_gcd_dvd_choose {d m : ℕ} (hd : 0 < d) (hm : 0 < m) : d / Nat.gcd d m ∣ d.choose m := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq n k
  have hg : 0 < Nat.gcd (n + 1) (k + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hcop := Nat.coprime_div_gcd_div_gcd (m := n + 1) (n := k + 1) hg
  apply hcop.dvd_of_dvd_mul_right
  have e1 : (n + 1) / Nat.gcd (n + 1) (k + 1) * Nat.gcd (n + 1) (k + 1) = n + 1 :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have e2 : (k + 1) / Nat.gcd (n + 1) (k + 1) * Nat.gcd (n + 1) (k + 1) = k + 1 :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  refine ⟨n.choose k, Nat.eq_of_mul_eq_mul_right hg ?_⟩
  calc (n + 1).choose (k + 1) * ((k + 1) / Nat.gcd (n + 1) (k + 1)) * Nat.gcd (n + 1) (k + 1)
      = (n + 1).choose (k + 1) * (k + 1) := by rw [mul_assoc, e2]
    _ = (n + 1) * n.choose k := h.symm
    _ = (n + 1) / Nat.gcd (n + 1) (k + 1) * n.choose k * Nat.gcd (n + 1) (k + 1) := by
      rw [mul_right_comm, e1]

/-- **LAST at `m₁ = 2`.** `2 < m ≤ d - 2` and `gcd(C(d,2), C(d,m)) ∣ d - 1` force `d = 2q`,
`q` odd, `m = q`. -/
theorem last_two {d m : ℕ} (h2 : 2 < m) (hm : m ≤ d - 2)
    (hG : Nat.gcd (d.choose 2) (d.choose m) ∣ d - 1) : ∃ q, Odd q ∧ d = 2 * q ∧ m = q := by
  have hd : 0 < d := by omega
  have he_d : d / Nat.gcd d m ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m)
  have he_c : d / Nat.gcd d m ∣ d.choose m := div_gcd_dvd_choose hd (by omega)
  have ht1 : Nat.gcd (d / Nat.gcd d m) (d.choose 2) ∣ d - 1 :=
    (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans he_c)).trans hG
  have ht2 : Nat.gcd (d / Nat.gcd d m) (d.choose 2) ∣ d := (Nat.gcd_dvd_left _ _).trans he_d
  have hcop : Nat.Coprime (d / Nat.gcd d m) (d.choose 2) := by
    have h1 := Nat.dvd_sub ht2 ht1
    rw [show d - (d - 1) = 1 by omega] at h1
    exact Nat.eq_one_of_dvd_one h1
  have he2 : d / Nat.gcd d m ∣ 2 := by
    have : d / Nat.gcd d m ∣ d.choose 2 * 2 := by
      rw [mul_comm, two_mul_choose_two]
      exact dvd_mul_of_dvd_left he_d _
    exact hcop.dvd_of_dvd_mul_left this
  have hge : Nat.gcd d m * (d / Nat.gcd d m) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right d m
  rcases (Nat.dvd_prime Nat.prime_two).1 he2 with h | h
  · rw [h, mul_one] at hge
    rw [hge] at ht
    have : d ≤ m := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, mul_zero] at ht
        omega
      · rw [ht]
        exact Nat.le_mul_of_pos_right d h0
    omega
  · rw [h] at hge
    set q := Nat.gcd d m with hq
    have ht2' : t < 2 := by
      by_contra hc
      have : q * 2 ≤ q * t := Nat.mul_le_mul_left _ (by omega)
      omega
    have ht0 : t ≠ 0 := by
      rintro rfl
      omega
    have ht1' : t = 1 := by omega
    rw [ht1', mul_one] at ht
    refine ⟨q, ?_, by omega, ht⟩
    by_contra hodd
    have hev : 2 ∣ q := by
      rcases Nat.even_or_odd q with he | ho
      · exact he.two_dvd
      · exact absurd ho hodd
    have hd2 : d = 2 * q := by omega
    have hc2 : 2 ∣ d.choose 2 := by
      rw [hd2, choose_two_mul_two]
      exact dvd_mul_of_dvd_left hev _
    have hcm : 2 ∣ d.choose m := by
      rw [hd2, ht, ← Nat.centralBinom_eq_two_mul_choose]
      exact Nat.two_dvd_centralBinom_of_one_le (by omega)
    have := (Nat.dvd_gcd hc2 hcm).trans hG
    obtain ⟨s, hs⟩ := this
    omega

/-- **LAST at `m₂ = d - 2`** (mirror of `last_two`). -/
theorem last_two' {d m : ℕ} (h2 : 2 ≤ m) (hm : m < d - 2)
    (hG : Nat.gcd (d.choose m) (d.choose (d - 2)) ∣ d - 1) : ∃ q, Odd q ∧ d = 2 * q ∧ m = q := by
  have e1 : d.choose (d - 2) = d.choose 2 := Nat.choose_symm (by omega)
  have e2 : d.choose m = d.choose (d - m) := (Nat.choose_symm (by omega)).symm
  rw [e1, e2, Nat.gcd_comm] at hG
  obtain ⟨q, hq, hd, hdm⟩ := last_two (m := d - m) (by omega) (by omega) hG
  exact ⟨q, hq, hd, by omega⟩

/-- **LAST-core**: off the two edges, `gcd(C(d,m₁), C(d,m₂))` never divides `d - 1`. -/
def LastCore : Prop :=
  ∀ d m₁ m₂ : ℕ, 3 ≤ m₁ → m₁ < m₂ → m₂ ≤ d - 3 → ¬ Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d - 1

/-- **LAST**: `gcd(C(d,m₁), C(d,m₂)) ∣ d - 1` only on the shapes `F1`, `F2` with `q` odd. -/
def LastStatement : Prop :=
  ∀ d m₁ m₂ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ ≤ d - 2 → Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d - 1 →
    ∃ q, Odd q ∧ d = 2 * q ∧ ((m₁ = 2 ∧ m₂ = q) ∨ (m₁ = q ∧ m₂ = 2 * q - 2))

/-- LAST reduces to its core: the edges `m₁ = 2` and `m₂ = d - 2` are `last_two`, `last_two'`. -/
theorem last_of_lastCore (h : LastCore) : LastStatement := by
  intro d m₁ m₂ h1 h12 h2 hG
  by_cases e1 : m₁ = 2
  · subst e1
    obtain ⟨q, hq, hd, hm⟩ := last_two (by omega) h2 hG
    exact ⟨q, hq, hd, Or.inl ⟨rfl, hm⟩⟩
  by_cases e2 : m₂ = d - 2
  · rw [e2] at hG
    obtain ⟨q, hq, hd, hm⟩ := last_two' h1 (by omega) hG
    exact ⟨q, hq, hd, Or.inr ⟨hm, by omega⟩⟩
  exact absurd hG (h d m₁ m₂ (by omega) h12 (by omega))

/-- A prime of `d` above `m` divides `C(d, m)` (`0 < m < p`). -/
lemma prime_dvd_choose_of_dvd_of_lt {p d m : ℕ} (hp : p.Prime) (hpd : p ∣ d) (h0 : 0 < m)
    (hm : m < p) : p ∣ d.choose m :=
  prime_dvd_choose_of_mod_lt hp (by rw [Nat.mod_eq_zero_of_dvd hpd, Nat.mod_eq_of_lt hm]; exact h0)

/-- **A class of LAST-core: a large prime of `d`.** A prime `p ∣ d` above `min(m₁, d - m₁)` and
above `min(m₂, d - m₂)` divides `G` and not `d - 1`. -/
theorem not_gcd_dvd_of_prime_dvd {d m₁ m₂ p : ℕ} (hp : p.Prime) (hpd : p ∣ d) (h1 : 0 < m₁)
    (h1' : m₁ < d) (h2 : 0 < m₂) (h2' : m₂ < d) (hp1 : m₁ < p ∨ d - m₁ < p)
    (hp2 : m₂ < p ∨ d - m₂ < p) : ¬ Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d - 1 := by
  have key : ∀ m, 0 < m → m < d → (m < p ∨ d - m < p) → p ∣ d.choose m := fun m h0 hmd hmp => by
    rcases hmp with h | h
    · exact prime_dvd_choose_of_dvd_of_lt hp hpd h0 h
    · rw [← Nat.choose_symm hmd.le]
      exact prime_dvd_choose_of_dvd_of_lt hp hpd (by omega) h
  intro hG
  have h1d := (Nat.dvd_gcd (key m₁ h1 h1' hp1) (key m₂ h2 h2' hp2)).trans hG
  have := Nat.dvd_sub hpd h1d
  rw [show d - (d - 1) = 1 by omega] at this
  exact hp.not_dvd_one this

/-- **A class of LAST-core: a prime-power part of `d` dividing neither index** (class A of the
line). `p^a ∣ d`, `p^a ∤ m₁`, `p^a ∤ m₂` put `p` into `G` and into `d`. -/
theorem not_gcd_dvd_of_primePow {d m₁ m₂ p a : ℕ} (hp : p.Prime) (hd0 : 0 < d) (hd : p ^ a ∣ d)
    (n₁ : ¬ p ^ a ∣ m₁) (n₂ : ¬ p ^ a ∣ m₂) :
    ¬ Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d - 1 := by
  intro hG
  have ha : a ≠ 0 := by
    rintro rfl
    exact n₁ (by simp)
  have hpd : p ∣ d := (dvd_pow_self p ha).trans hd
  have h1d := (Nat.dvd_gcd (prime_dvd_choose_of_pow_dvd hp hd n₁)
    (prime_dvd_choose_of_pow_dvd hp hd n₂)).trans hG
  have := Nat.dvd_sub hpd h1d
  rw [show d - (d - 1) = 1 by omega] at this
  exact hp.not_dvd_one this

/-- **A class of LAST-core: size** (Erdős-Szekeres bound `C(d,m₁) ≤ C(m₂,m₁) G`).
`C(m₂,m₁) (d - 1) < C(d,m₁)` gives `G > d - 1`. -/
theorem not_gcd_dvd_of_size {d m₁ m₂ : ℕ} (hd : 2 ≤ d) (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ d)
    (h : m₂.choose m₁ * (d - 1) < d.choose m₁) :
    ¬ Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d - 1 := by
  intro hG
  have hle := Nat.le_of_dvd (by omega) hG
  have hES := choose_le_mul_gcd h12 h2
  have := Nat.mul_le_mul_left (m₂.choose m₁) hle
  omega

/-- **H-CP**: off the line `m₃ = d - 1` and without a unitary certificate, the three binomials
`C(d,m₁)`, `C(d,m₂)`, `C(d,m₃)` have a common prime. -/
def CommonPrimeOffLine : Prop :=
  ∀ d m₁ m₂ m₃ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ < m₃ → m₃ ≤ d - 2 → ¬ UnitaryCertificate d m₁ m₂ m₃ →
    ∃ p : ℕ, p.Prime ∧ p ∣ d.choose m₁ ∧ p ∣ d.choose m₂ ∧ p ∣ d.choose m₃

/-- **`BinomialCover'` from H-CP and LAST.** -/
theorem binomialCover'_of_commonPrime_last (hH : CommonPrimeOffLine) (hL : LastStatement) :
    BinomialCover' := by
  intro d m₁ m₂ m₃ h1 h12 h23 h3 hF₁ hF₂
  by_cases hU : UnitaryCertificate d m₁ m₂ m₃
  · exact coverAt_of_unitaryCertificate h12 h23 h3 hU
  by_cases h3' : m₃ ≤ d - 2
  · obtain ⟨p, hp, e₁, e₂, e₃⟩ := hH d m₁ m₂ m₃ h1 h12 h23 h3' hU
    exact coverAt_of_common_prime h12 h23 h3 hp e₁ e₂ e₃
  obtain rfl : m₃ = d - 1 := by omega
  by_cases hG : Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d - 1
  · obtain ⟨q, hq, rfl, ⟨rfl, hm₂⟩ | ⟨hm₁, hm₂⟩⟩ := hL d m₁ m₂ h1 h12 (by omega) hG
    · have hq3 : 3 ≤ q := by omega
      rw [hm₂]
      refine (coverAt_family₁_iff hq3 hq).2 ?_
      by_contra hno
      push Not at hno
      exact hF₁ ⟨q, ⟨hq, hq3, hno⟩, rfl, rfl, hm₂, rfl⟩
    · have hq3 : 3 ≤ q := by omega
      rw [hm₁, hm₂]
      refine (coverAt_family₂_iff hq3 hq).2 ?_
      by_contra hno
      push Not at hno
      exact hF₂ ⟨q, ⟨hq, hq3, hno⟩, rfl, hm₁, hm₂, rfl⟩
  · exact coverAt_of_last h12 (by omega) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hG

/-- **Reduction.** `Statement` follows from H-CP, LAST-core and NF-SS. -/
theorem statement_of_commonPrime_lastCore (hH : CommonPrimeOffLine) (hL : LastCore)
    (h₁ : ∀ q : ℕ, StrongSilentF q → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      ¬ NormalForm K (2 * q) 2 q (2 * q - 1))
    (h₂ : ∀ q : ℕ, StrongSilentF q → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      ¬ NormalForm K (2 * q) q (2 * q - 2) (2 * q - 1)) : Statement :=
  statement_of_binomialCover'' (binomialCover'_of_commonPrime_last hH (last_of_lastCore hL)) h₁ h₂

end CasasAlveroThreeTerm
