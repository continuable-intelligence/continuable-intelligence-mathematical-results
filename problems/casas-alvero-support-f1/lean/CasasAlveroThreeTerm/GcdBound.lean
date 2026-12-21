import CasasAlveroThreeTerm.Classes

set_option autoImplicit false

/-!
# The gcd-size place and the large-prime place

Two certificate classes of `CoverAt` that need no prime-power part of `d`.

* **gcd-size place.** With `G = gcd(C(d,m₁), C(d,m₂))`, the identity
  `C(d,m₂) C(m₂,m₁) = C(d,m₁) C(d-m₁, m₂-m₁)` gives `C(d,m₁) ∣ C(m₂,m₁) G`, hence
  `C(d,m₁) ≤ C(m₂,m₁) G` (`choose_le_mul_gcd`). If P' fails for `g = G`, i.e. `G ∣ C(d,m₃) - 1`,
  then `G` is prime to `C(d,m₃)`, and the identities `C(d,m₃) C(m₃,m_k) = C(d,m_k) C(d-m_k, m₃-m_k)`
  give `G ∣ C(m₃,m₁)` and `G ∣ C(m₃,m₂)` (`gcd_dvd_of_dvd_sub_one`). So P' holds for `g = G`
  whenever `C(m₂,m₁) · gcd(C(m₃,m₁), C(m₃,m₂), C(d,m₃) - 1) < C(d,m₁)` (`coverAt_of_gcd_bound`).
* **large-prime place.** A prime `p > m₃` with `d mod p < m₁` (equivalently, a prime `p > m₃`
  dividing `C(d,m₁)`, `mod_lt_of_dvd_choose`) divides `C(d,m₁)`, `C(d,m₂)` and `C(d,m₃)` (Lucas,
  lowest digit), so P' holds with `g = p` (`coverAt_of_large_prime`).
-/

namespace CasasAlveroThreeTerm

/-- `C(d,m₁) ≤ C(m₂,m₁) · gcd(C(d,m₁), C(d,m₂))` for `m₁ ≤ m₂ ≤ d` (Erdős-Szekeres type bound). -/
lemma choose_le_mul_gcd {d m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ d) :
    d.choose m₁ ≤ m₂.choose m₁ * Nat.gcd (d.choose m₁) (d.choose m₂) := by
  have hid := Nat.choose_mul (n := d) (k := m₂) (s := m₁) h12
  have h1 : d.choose m₁ ∣ d.choose m₂ * m₂.choose m₁ := hid ▸ dvd_mul_right _ _
  have h2' : d.choose m₁ ∣ d.choose m₁ * m₂.choose m₁ := dvd_mul_right _ _
  have h3 : d.choose m₁ ∣ Nat.gcd (d.choose m₁) (d.choose m₂) * m₂.choose m₁ := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd h2' h1
  have hpos : 0 < Nat.gcd (d.choose m₁) (d.choose m₂) * m₂.choose m₁ :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega)))
      (Nat.choose_pos h12)
  rw [mul_comm]
  exact Nat.le_of_dvd hpos h3

/-- If `G ∣ C(d,m₃) - 1` for a divisor `G` of `C(d,m)`, `m ≤ m₃`, `1 ≤ C(d,m₃)`, then
`G ∣ C(m₃, m)` (`G` is prime to `C(d,m₃)` and `C(d,m) ∣ C(d,m₃) C(m₃,m)`). -/
lemma dvd_choose_of_dvd_sub_one {d m m₃ G : ℕ} (hm : m ≤ m₃) (hG : G ∣ d.choose m)
    (h1 : 1 ≤ d.choose m₃) (hs : G ∣ d.choose m₃ - 1) : G ∣ m₃.choose m := by
  have hid := Nat.choose_mul (n := d) (k := m₃) (s := m) hm
  have hcop : Nat.Coprime G (d.choose m₃) := by
    have hc : Nat.Coprime (d.choose m₃ - 1) (d.choose m₃) := by
      have h := (Nat.coprime_self_add_right (m := d.choose m₃ - 1) (n := 1)).2
        (Nat.coprime_one_right _)
      rwa [Nat.sub_add_cancel h1] at h
    exact Nat.Coprime.coprime_dvd_left hs hc
  have : G ∣ d.choose m₃ * m₃.choose m := hid ▸ dvd_mul_of_dvd_left hG _
  exact hcop.dvd_of_dvd_mul_left this

/-- P'-failure for `g = gcd(C(d,m₁), C(d,m₂))` forces `g ∣ gcd(C(m₃,m₁), C(m₃,m₂), C(d,m₃) - 1)`. -/
lemma gcd_dvd_of_dvd_sub_one {d m₁ m₂ m₃ : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d)
    (hs : Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d.choose m₃ - 1) :
    Nat.gcd (d.choose m₁) (d.choose m₂) ∣
      Nat.gcd (Nat.gcd (m₃.choose m₁) (m₃.choose m₂)) (d.choose m₃ - 1) := by
  have h1 : 1 ≤ d.choose m₃ := Nat.choose_pos h3
  refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) hs
  · exact dvd_choose_of_dvd_sub_one (by omega) (Nat.gcd_dvd_left _ _) h1 hs
  · exact dvd_choose_of_dvd_sub_one (by omega) (Nat.gcd_dvd_right _ _) h1 hs

/-- **gcd-size place.** `C(m₂,m₁) · gcd(C(m₃,m₁), C(m₃,m₂), C(d,m₃) - 1) < C(d,m₁)` gives P' with
`g = gcd(C(d,m₁), C(d,m₂))`. -/
theorem coverAt_of_gcd_bound {d m₁ m₂ m₃ : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1)
    (hb : m₂.choose m₁ * Nat.gcd (Nat.gcd (m₃.choose m₁) (m₃.choose m₂)) (d.choose m₃ - 1) <
      d.choose m₁) : CoverAt d m₁ m₂ m₃ := by
  set G := Nat.gcd (d.choose m₁) (d.choose m₂) with hG
  have hnot : ¬ G ∣ d.choose m₃ - 1 := fun hs => by
    have hdvd := gcd_dvd_of_dvd_sub_one h12 h23 (by omega) hs
    have hHpos : 0 < Nat.gcd (Nat.gcd (m₃.choose m₁) (m₃.choose m₂)) (d.choose m₃ - 1) :=
      Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega)))
    have hle := Nat.le_of_dvd hHpos hdvd
    have hlow := choose_le_mul_gcd (d := d) h12.le (by omega : m₂ ≤ d)
    have hmul := Nat.mul_le_mul_left (m₂.choose m₁) hle
    omega
  have h1 : 1 ≤ d.choose m₃ := Nat.choose_pos (by omega)
  refine Or.inl ⟨(G : ℤ), ?_, ?_, ?_⟩
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
  · rw [choose_sub_eq (by omega)]
    have hc : (d.choose m₃ : ℤ) - 1 = ((d.choose m₃ - 1 : ℕ) : ℤ) := by
      push_cast [h1]
      ring
    rw [hc]
    exact fun h => hnot (Int.natCast_dvd_natCast.1 h)

/-- A prime `p > m` dividing `C(d, m)` has `d mod p < m` (Lucas; `C(a, m)` with `m ≤ a < p` is
prime to `p`). -/
lemma mod_lt_of_dvd_choose {d m p : ℕ} (hp : p.Prime) (hlt : m < p) (hdvd : p ∣ d.choose m) :
    d % p < m := by
  have := Fact.mk hp
  by_contra hge'
  have hge : m ≤ d % p := Nat.le_of_not_lt hge'
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := d) (k := m) (p := p)
  rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.choose_zero_right, mul_one] at hL
  have hdvd' : p ∣ (d % p).choose m :=
    Nat.modEq_zero_iff_dvd.1 (hL.symm.trans (Nat.modEq_zero_iff_dvd.2 hdvd))
  have hfac := Nat.choose_mul_factorial_mul_factorial hge
  have : p ∣ (d % p).factorial := by
    rw [← hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd' _) _
  have := (hp.dvd_factorial).1 this
  have := Nat.mod_lt d hp.pos
  omega

/-- **Large-prime place.** A prime `p > m₃` with `d mod p < m₁` gives P' with `g = p` (it divides
`C(d,m₁)`, `C(d,m₂)` and `C(d,m₃)`). -/
theorem coverAt_of_large_prime {d m₁ m₂ m₃ p : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) (hp : p.Prime) (hlt : m₃ < p) (hmod : d % p < m₁) :
    CoverAt d m₁ m₂ m₃ := by
  have e₁ : d % p < m₁ % p := by rwa [Nat.mod_eq_of_lt (show m₁ < p by omega)]
  have e₂ : d % p < m₂ % p := by rw [Nat.mod_eq_of_lt (show m₂ < p by omega)]; omega
  have e₃ : d % p < m₃ % p := by rw [Nat.mod_eq_of_lt (show m₃ < p from hlt)]; omega
  refine coverAt_of_digit h12 h23 h3 hp e₁ e₂ ?_
  exact not_dvd_sub_one_of_dvd hp (Int.natCast_dvd_natCast.2 (prime_dvd_choose_of_mod_lt hp e₃))

/-- Divisor form of the large-prime place: a prime `p > m₃` dividing `C(d, m₁)`. -/
theorem coverAt_of_large_prime_dvd {d m₁ m₂ m₃ p : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) (hp : p.Prime) (hlt : m₃ < p) (hdvd : p ∣ d.choose m₁) :
    CoverAt d m₁ m₂ m₃ :=
  coverAt_of_large_prime h12 h23 h3 hp hlt (mod_lt_of_dvd_choose hp (by omega) hdvd)

end CasasAlveroThreeTerm
