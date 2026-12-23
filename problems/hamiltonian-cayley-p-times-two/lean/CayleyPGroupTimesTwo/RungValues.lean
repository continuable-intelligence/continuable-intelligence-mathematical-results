import CayleyPGroupTimesTwo.ClassThree

set_option autoImplicit false

/-!
# The values `⁅g, x⁆` span `P'` at the case (step (V)

At the case `|P'| = p²` with `P'` not central (class three), `γ₃ = ⁅P', P⁆` is central of order `p`
(`gamma_three_central`, file `ClassThree.lean`). For `x ∈ P` the case values are the commutators
`c_g = ⁅g, x⁆`. This file shows that as soon as one value lies outside `γ₃`, the values generate
all of `P'`:

* `card_eq_one_or_prime_or_eq`: a subgroup of a subgroup `K` of order `p²` has order `1` or `p`, or
  equals `K`;
* `not_mem_center_of_not_mem_gamma`: an element of `P'` outside `γ₃` is not central (else
  `γ₃ ⊔ ⟨c⟩ = P'` would be central);
* `closure_commutatorElement_eq`: the span `V` of the values is normal
  (`g c_k g⁻¹ = c_(g k) c_g⁻¹`); a non-central value `c` and `g` with `⁅g, c⁆ ≠ 1` give the
  central element `⁅g, c⁆ ∈ V`; if `V ≠ P'`, then `|V| = p` and `V = ⟨⁅g, c⁆⟩` would be
  central, which `c ∈ V` forbids;
* `closure_commutatorElement_eq_of_rung`: the same under the hypotheses of the case
  (`|P'| = p²`, `P'` not central, some `⁅h, x⁆ ∉ γ₃`).

Uniform in `p` and `P`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open scoped commutatorElement

/-- A subgroup `H` of a subgroup `K` of order `p²` has order `1` or `p`, or equals `K`. -/
theorem card_eq_one_or_prime_or_eq {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    {H K : Subgroup P} (hHK : H ≤ K) (hK : Nat.card K = p ^ 2) :
    Nat.card H = 1 ∨ Nat.card H = p ∨ H = K := by
  have hdvd : Nat.card H ∣ p ^ 2 := hK ▸ Subgroup.card_dvd_of_le hHK
  obtain ⟨k, hk, hkH⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  interval_cases k
  · exact Or.inl (by simpa using hkH)
  · exact Or.inr (Or.inl (by simpa using hkH))
  · exact Or.inr (Or.inr (Subgroup.eq_of_le_of_card_ge hHK (by rw [hK, hkH])))

/-- At the case, an element of `P'` outside `γ₃ = ⁅P', P⁆` is not central. -/
theorem not_mem_center_of_not_mem_gamma {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (hcard : Nat.card (commutator P) = p ^ 2)
    (hnc : ¬ commutator P ≤ Subgroup.center P) {c : P} (hcP : c ∈ commutator P)
    (hcW : c ∉ ⁅commutator P, (⊤ : Subgroup P)⁆) : c ∉ Subgroup.center P := by
  intro hcZ
  obtain ⟨hγZ, hγle, hγcard⟩ := gamma_three_central hp hP hcard hnc
  set γ : Subgroup P := ⁅commutator P, (⊤ : Subgroup P)⁆ with hγdef
  set W : Subgroup P := γ ⊔ Subgroup.zpowers c with hWdef
  have hWle : W ≤ commutator P := sup_le hγle ((Subgroup.zpowers_le).2 hcP)
  have hWZ : W ≤ Subgroup.center P := sup_le hγZ ((Subgroup.zpowers_le).2 hcZ)
  have hγW : γ ≤ W := le_sup_left
  have hcWm : c ∈ W := (le_sup_right : Subgroup.zpowers c ≤ W) (Subgroup.mem_zpowers c)
  rcases card_eq_one_or_prime_or_eq hp hWle hcard with h1 | h1 | h1
  · have h := Subgroup.card_dvd_of_le hγW
    rw [h1, hγcard, Nat.dvd_one] at h
    exact hp.one_lt.ne' h
  · have h := Subgroup.eq_of_le_of_card_ge hγW (by rw [h1, hγcard])
    exact hcW (h ▸ hcWm)
  · exact hnc (h1 ▸ hWZ)

/-- **Step (V).** If `|P'| = p²`, `γ₃ = ⁅P', P⁆` is central and some value `⁅h, x⁆` is not
central, then the values `⁅g, x⁆`, `g ∈ P`, generate `P'`. -/
theorem closure_commutatorElement_eq {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hcard : Nat.card (commutator P) = p ^ 2)
    (hγZ : ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.center P) (x h : P)
    (hh : ⁅h, x⁆ ∉ Subgroup.center P) :
    Subgroup.closure (Set.range fun g : P => ⁅g, x⁆) = commutator P := by
  set V : Subgroup P := Subgroup.closure (Set.range fun g : P => ⁅g, x⁆) with hVdef
  have hval : ∀ k : P, ⁅k, x⁆ ∈ V := fun k => Subgroup.subset_closure ⟨k, rfl⟩
  have hmemP : ∀ a b : P, ⁅a, b⁆ ∈ commutator P := fun a b =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have hVle : V ≤ commutator P :=
    (Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun g => hmemP g x)
  have hconj : ∀ g k : P, g * ⁅k, x⁆ * g⁻¹ ∈ V := by
    intro g k
    have e : g * ⁅k, x⁆ * g⁻¹ = ⁅g * k, x⁆ * ⁅g, x⁆⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact V.mul_mem (hval _) (V.inv_mem (hval _))
  set c : P := ⁅h, x⁆ with hcdef
  obtain ⟨g, hg⟩ : ∃ g : P, g * c ≠ c * g := by
    by_contra hall
    push Not at hall
    exact hh (Subgroup.mem_center_iff.2 hall)
  set d : P := ⁅g, c⁆ with hddef
  have hdV : d ∈ V := by
    have e : d = (g * c * g⁻¹) * c⁻¹ := by rw [hddef, commutatorElement_def]
    rw [e]
    exact V.mul_mem (hconj g h) (V.inv_mem (hval h))
  have hd1 : d ≠ 1 := fun h1 => hg (commutatorElement_eq_one_iff_mul_comm.1 (hddef ▸ h1))
  have hdZ : d ∈ Subgroup.center P := by
    have h1 : ⁅c, g⁆ ∈ ⁅commutator P, (⊤ : Subgroup P)⁆ :=
      Subgroup.commutator_mem_commutator (hmemP h x) (Subgroup.mem_top g)
    have h2 := (Subgroup.center P).inv_mem (hγZ h1)
    rwa [commutatorElement_inv] at h2
  have hcne : c ∉ (⊥ : Subgroup P) := by
    intro h0
    rw [Subgroup.mem_bot] at h0
    exact hh (h0 ▸ (Subgroup.center P).one_mem)
  rcases card_eq_one_or_prime_or_eq hp hVle hcard with h1 | h1 | h1
  · rw [Subgroup.card_eq_one] at h1
    exact absurd (h1 ▸ hval h) hcne
  · have hdle : Subgroup.zpowers d ≤ V := (Subgroup.zpowers_le).2 hdV
    have hdvd : Nat.card (Subgroup.zpowers d) ∣ p := h1 ▸ Subgroup.card_dvd_of_le hdle
    have hne1 : Nat.card (Subgroup.zpowers d) ≠ 1 := by
      rw [Ne, Subgroup.card_eq_one, Subgroup.zpowers_eq_bot]
      exact hd1
    have hdp : Nat.card (Subgroup.zpowers d) = p :=
      ((Nat.Prime.eq_one_or_self_of_dvd hp _ hdvd).resolve_left hne1)
    have heq : Subgroup.zpowers d = V :=
      Subgroup.eq_of_le_of_card_ge hdle (by rw [h1, hdp])
    have hcd : c ∈ Subgroup.zpowers d := heq ▸ hval h
    exact absurd (((Subgroup.zpowers_le).2 hdZ) hcd) hh
  · exact h1

/-- **Step (V), case form.** If `|P'| = p²`, `P'` is not central and some value `⁅h, x⁆` lies
outside `γ₃ = ⁅P', P⁆`, then the values `⁅g, x⁆`, `g ∈ P`, generate `P'`. -/
theorem closure_commutatorElement_eq_of_rung {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Finite P] (hP : IsPGroup p P) (hcard : Nat.card (commutator P) = p ^ 2)
    (hnc : ¬ commutator P ≤ Subgroup.center P) (x : P)
    (hxW : ∃ h : P, ⁅h, x⁆ ∉ ⁅commutator P, (⊤ : Subgroup P)⁆) :
    Subgroup.closure (Set.range fun g : P => ⁅g, x⁆) = commutator P := by
  obtain ⟨h, hh⟩ := hxW
  have hhP : ⁅h, x⁆ ∈ commutator P :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top h) (Subgroup.mem_top x)
  exact closure_commutatorElement_eq hp hcard (gamma_three_central hp hP hcard hnc).1 x h
    (not_mem_center_of_not_mem_gamma hp hP hcard hnc hhP hh)

end CayleyPGroupTimesTwo
