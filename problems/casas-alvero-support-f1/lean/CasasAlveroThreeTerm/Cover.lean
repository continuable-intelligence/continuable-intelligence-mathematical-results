import CasasAlveroThreeTerm.ResiduePlaces

set_option autoImplicit false

/-!
# The stratum reduced to a statement on binomial coefficients

`BinomialCover` says that every tuple `2 ≤ m₁ < m₂ < m₃ ≤ d - 1` carries a certificate of one of
the three divisibility places of the normal form: P' (`not_hasCA_of_dvd`), the residue place
(2, 3) or the residue place (1, 3) (`ResiduePlaces.lean`). It mentions no polynomial and no field;
`statement_of_binomialCover` derives `Statement` from it. `BinomialCover` is the subject of the
implication, not a premise of a main theorem.
-/

namespace CasasAlveroThreeTerm

/-- Every tuple of the stratum carries a certificate of one of the three divisibility places
(binomials written `C(·, d - m)` as in `NormalForm`). -/
def BinomialCover : Prop :=
  ∀ d m₁ m₂ m₃ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ < m₃ → m₃ ≤ d - 1 →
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

/-- **Reduction of the stratum to binomial coefficients.** -/
theorem statement_of_binomialCover (h : BinomialCover) : Statement := by
  intro K _ _ _ d m₁ m₂ m₃ a b c h1 h12 h23 h3 ha hb hc
  rcases h d m₁ m₂ m₃ h1 h12 h23 h3 with ⟨g, hg1, hg2, hg3⟩ | ⟨p, hp, h2, h12', h3', h13, hc'⟩ |
      ⟨p, hp, h1', h3', h23', hc'⟩
  · exact not_hasCA_of_dvd h1 h12 h23 h3 ha hb hc hg1 hg2 hg3
  · exact not_hasCA_of_residue₂₃ h1 h12 h23 h3 ha hb hc hp h2 h12' h3' h13 hc'
  · exact not_hasCA_of_residue₁₃ h1 h12 h23 h3 ha hb hc hp h1' h3' h23' hc'

end CasasAlveroThreeTerm
