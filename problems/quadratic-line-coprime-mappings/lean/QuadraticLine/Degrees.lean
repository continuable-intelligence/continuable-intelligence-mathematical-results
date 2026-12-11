import QuadraticLine.Moments

/-!
# The distribution of degrees on one side
-/

set_option autoImplicit false

namespace QuadraticLine

open Finset

/-- The sum of the reciprocals of the large marked primes. -/
noncomputable def recip (z L : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : ℝ := by
  classical exact ∑ p ∈ bigPrimes z L, if Marked R p x then 1 / (p : ℝ) else 0

/-- The number of the large marked primes. -/
noncomputable def omega (z L : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : ℕ := by
  classical exact #{p ∈ bigPrimes z L | Marked R p x}

/-- The sifted density of the primes in `[lo, z)`. -/
noncomputable def rho (lo z : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : ℝ := by
  classical exact ∏ p ∈ bigPrimes lo z, (if Marked R p x then 1 - 1 / (p : ℝ) else 1)

/-- The reciprocal power of the sifted density. -/
noncomputable def weight (k lo z : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : ℝ := by
  classical exact ∏ p ∈ bigPrimes lo z, (if Marked R p x then 1 + gain k p else 1)

theorem recip_nonneg (z L : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : 0 ≤ recip z L R x :=
  sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem one_le_weight (k lo z : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : 1 ≤ weight k lo z R x := by
  classical
  unfold weight
  have : ∏ _p ∈ bigPrimes lo z, (1 : ℝ) ≤
      ∏ p ∈ bigPrimes lo z, (if Marked R p x then 1 + gain k p else 1) := by
    refine prod_le_prod (fun _ _ => zero_le_one) fun p hp => ?_
    split_ifs
    · linarith [gain_nonneg k (three_le_big hp)]
    · exact le_rfl
  simpa using this

theorem one_sub_inv_pos {p : ℕ} (hp : 3 ≤ p) : 0 < 1 - 1 / (p : ℝ) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

theorem rho_pos (lo z : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) : 0 < rho lo z R x := by
  classical
  unfold rho
  refine prod_pos fun p hp => ?_
  split_ifs
  · exact one_sub_inv_pos (three_le_big hp)
  · exact one_pos

theorem weight_mul_rho (k lo z : ℕ) (R : ℕ → Finset ℤ) (x : ℤ) :
    weight k lo z R x * rho lo z R x ^ k = 1 := by
  classical
  unfold weight rho
  rw [← prod_pow, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  split_ifs
  · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast three_le_big hp
    have h4 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h5 : (p : ℝ) ≠ 0 := by linarith
    unfold gain
    rw [add_sub_cancel, ← mul_pow]
    have : (p : ℝ) / (p - 1) * (1 - 1 / p) = 1 := by field_simp
    rw [this, one_pow]
  · simp

open Classical in
theorem moment_weight {k lo z N m : ℕ} (hm : 0 < m) (r : ℤ) (R : ℕ → Finset ℤ)
    (hR : ∀ p, #(R p) ≤ 2) (hco : ∀ p, p.Prime → lo ≤ p → p ≠ 2 → Nat.Coprime p m) {E : ℝ}
    (hE : ∏ p ∈ bigPrimes lo z, fac k p ≤ E)
    (hk : ∀ p, 3 ≤ p → lo ≤ p → 1 + 2 * gain k p ≤ 16) :
    ∑ x ∈ Ico (0 : ℤ) N with x ≡ r [ZMOD m], weight k lo z R x ≤ N / m * E + 16 ^ z := by
  have h := moment_prod N m hm r R hR (bigPrimes lo z) (fun p hp => by
    obtain ⟨⟨-, h1, h2⟩, h3⟩ := mem_bigPrimes.1 hp
    exact ⟨h1, hco p h1 h3 h2⟩) (gain k) (fun p hp => gain_nonneg k (three_le_big hp))
  have h2 := prod_gain_le hk z
  calc _ ≤ _ := h
    _ ≤ N / m * E + 16 ^ z := by
      gcongr
      exact hE

theorem dvd_iff_class {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (e y : ℤ) :
    (p : ℤ) ∣ e + 2 * y ↔ y ≡ e * (p / 2 : ℕ) [ZMOD p] := by
  have hodd : p = 2 * (p / 2) + 1 := by
    rcases hp.eq_two_or_odd with h4 | h4
    · exact absurd h4 h2
    · omega
  have hz : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hodd
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨((p / 2 : ℕ) : ℤ) * w - y, by linear_combination ((p / 2 : ℕ) : ℤ) * hw + y * hz⟩
  · rintro ⟨w, hw⟩
    exact ⟨e - 2 * w, by linear_combination -2 * hw - e * hz⟩

open Classical in
/-- Lower bound for the degree of one vertex. -/
theorem degree_bound (N z L : ℕ) (R : ℕ → Finset ℤ) (x e : ℤ) :
    N * rho 3 z R x * (1 - recip z L R x) - 2 ^ z * (1 + omega z L R x)
        ≤ #{y ∈ Ico (0 : ℤ) N | ∀ p ∈ oddPrimes L, Marked R p x → ¬ (p : ℤ) ∣ e + 2 * y} := by
  set T : Finset ℕ := {p ∈ bigPrimes 3 z | Marked R p x} with hT
  set U : Finset ℕ := {p ∈ bigPrimes z L | Marked R p x} with hU
  set ρ : ℝ := rho 3 z R x with hρdef
  have hρ : ρ = ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
    rw [hT, prod_filter]
    rfl
  set s : ℕ → ℤ := fun p => e * (p / 2 : ℕ) with hs
  have hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := fun p hp => (mem_bigPrimes.1 (mem_filter.1 hp).1).1.2
  have hUp : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := fun p hp => (mem_bigPrimes.1 (mem_filter.1 hp).1).1.2
  have hρ0 : 0 < ρ := rho_pos 3 z R x
  have hTz : #T ≤ z := by
    calc #T ≤ #(range z) := card_le_card ((filter_subset _ _).trans
            ((filter_subset _ _).trans (filter_subset _ _)))
      _ = z := card_range z
  have hpow : (2 : ℝ) ^ #T ≤ 2 ^ z := pow_le_pow_right₀ (by norm_num) hTz
  set F : Finset ℤ := {y ∈ Ico (0 : ℤ) N | ∀ p ∈ T, ¬ y ≡ s p [ZMOD p]} with hF
  have hFlow : (N : ℝ) * ρ - 2 ^ z ≤ #F := by
    have h := sieve N s T (fun p hp => (hTp p hp).1) 1 0 one_pos
      (fun p _ => Nat.coprime_one_right p)
    have h' : |(#F : ℝ) - N * ρ| ≤ 2 ^ #T := by
      simpa [Int.modEq_one, hF, hρ] using h
    linarith [(abs_le.1 h').1]
  have hFp : ∀ p ∈ U, (#{y ∈ F | y ≡ s p [ZMOD p]} : ℝ) ≤ N * ρ * (1 / (p : ℝ)) + 2 ^ z := by
    intro p hp
    have h := sieve N s T (fun p hp => (hTp p hp).1) p (s p) (hUp p hp).1.pos (fun q hq => by
      refine (Nat.coprime_primes (hTp q hq).1 (hUp p hp).1).2 ?_
      have h1 := (mem_bigPrimes.1 (mem_filter.1 hq).1).1.1
      have h2 := (mem_bigPrimes.1 (mem_filter.1 hp).1).2
      omega)
    have e1 : ({y ∈ Ico (0 : ℤ) N | y ≡ s p [ZMOD p] ∧ ∀ q ∈ T, ¬ y ≡ s q [ZMOD q]} :
        Finset ℤ) = {y ∈ F | y ≡ s p [ZMOD p]} := by
      ext y
      simp only [hF, mem_filter]
      tauto
    rw [e1] at h
    rw [← hρ] at h
    have h2 := (abs_le.1 h).2
    have e2 : (N : ℝ) / p * ρ = N * ρ * (1 / (p : ℝ)) := by ring
    linarith
  set D : Finset ℤ :=
    {y ∈ Ico (0 : ℤ) N | ∀ p ∈ oddPrimes L, Marked R p x → ¬ (p : ℤ) ∣ e + 2 * y} with hD
  have hsub : F ⊆ D ∪ U.biUnion fun p => {y ∈ F | y ≡ s p [ZMOD p]} := by
    intro y hy
    by_cases hyU : ∃ p ∈ U, y ≡ s p [ZMOD p]
    · obtain ⟨p, hp, hyp⟩ := hyU
      exact mem_union_right _ (mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hy, hyp⟩⟩)
    · push Not at hyU
      refine mem_union_left _ (mem_filter.2 ⟨(mem_filter.1 hy).1, fun p hp hm hdvd => ?_⟩)
      have hp' := mem_oddPrimes.1 hp
      rw [dvd_iff_class hp'.2.1 hp'.2.2] at hdvd
      by_cases hpz : p < z
      · exact (mem_filter.1 hy).2 p
          (mem_filter.2 ⟨mem_bigPrimes.2
            ⟨⟨hpz, hp'.2⟩, three_le hp'.2.1 hp'.2.2⟩, hm⟩) hdvd
      · exact hyU p (mem_filter.2 ⟨mem_bigPrimes.2 ⟨hp', not_lt.1 hpz⟩, hm⟩) hdvd
  have hcard : (#F : ℝ) ≤ #D + ∑ p ∈ U, (#{y ∈ F | y ≡ s p [ZMOD p]} : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hsum : ∑ p ∈ U, (#{y ∈ F | y ≡ s p [ZMOD p]} : ℝ)
      ≤ N * ρ * recip z L R x + 2 ^ z * omega z L R x := by
    refine (sum_le_sum hFp).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hU, sum_filter,
      mul_comm (#_ : ℝ)]
    rfl
  nlinarith

end QuadraticLine
