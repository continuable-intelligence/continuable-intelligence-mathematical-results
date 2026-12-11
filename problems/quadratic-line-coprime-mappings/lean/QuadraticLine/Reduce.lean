import QuadraticLine.Statement
import QuadraticLine.Sieve
import QuadraticLine.Product

/-!
# Reduction to divisibility in the integers
-/

set_option autoImplicit false

namespace QuadraticLine

open Finset

variable {a b : ℤ}

/-- The norm of `α_k`. -/
def Q (α₀ δ : QuadraticAlgebra ℤ a b) (k : ℤ) : ℤ := (pt α₀ δ k).norm

theorem pt_re (α₀ δ : QuadraticAlgebra ℤ a b) (k : ℤ) :
    (pt α₀ δ k).re = α₀.re + δ.re * k := by
  simp [pt]

theorem pt_im (α₀ δ : QuadraticAlgebra ℤ a b) (k : ℤ) :
    (pt α₀ δ k).im = α₀.im + δ.im * k := by
  simp [pt]

/-- The trace of `α₀` times the conjugate of `δ`. -/
def tr (α₀ δ : QuadraticAlgebra ℤ a b) : ℤ :=
  2 * (α₀.re * δ.re) + b * (α₀.re * δ.im + α₀.im * δ.re) - 2 * a * (α₀.im * δ.im)

theorem Q_eq (α₀ δ : QuadraticAlgebra ℤ a b) (k : ℤ) :
    Q α₀ δ k = δ.norm * k ^ 2 + tr α₀ δ * k + α₀.norm := by
  rw [Q, QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def, pt_re,
    pt_im, tr]
  ring

/-- A difference of indices coprime to the norm gives coprime elements. -/
theorem coprime_of_diff {α₀ δ : QuadraticAlgebra ℤ a b} (h : IsCoprime α₀ δ) {i j : ℤ}
    (hij : IsCoprime (j - i) (Q α₀ δ i)) : IsCoprime (pt α₀ δ i) (pt α₀ δ j) := by
  obtain ⟨u, v, huv⟩ := hij
  have h1 : IsCoprime (pt α₀ δ i) δ := by
    unfold pt
    exact IsCoprime.add_mul_left_left h _
  have h2 : IsCoprime (pt α₀ δ i) ((j - i : ℤ) : QuadraticAlgebra ℤ a b) := by
    refine ⟨(v : QuadraticAlgebra ℤ a b) * star (pt α₀ δ i), (u : QuadraticAlgebra ℤ a b), ?_⟩
    have hn : ((Q α₀ δ i : ℤ) : QuadraticAlgebra ℤ a b) = pt α₀ δ i * star (pt α₀ δ i) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      simp [Q]
    have huv' : (u : QuadraticAlgebra ℤ a b) * ((j - i : ℤ) : QuadraticAlgebra ℤ a b)
        + (v : QuadraticAlgebra ℤ a b) * ((Q α₀ δ i : ℤ) : QuadraticAlgebra ℤ a b) = 1 := by
      exact_mod_cast congrArg (fun n : ℤ => (n : QuadraticAlgebra ℤ a b)) huv
    rw [hn] at huv'
    linear_combination huv'
  have h3 : pt α₀ δ j = δ * ((j - i : ℤ) : QuadraticAlgebra ℤ a b) + pt α₀ δ i * 1 := by
    unfold pt
    push_cast
    ring
  rw [h3]
  exact IsCoprime.add_mul_left_right (h1.mul_right h2) _

theorem dvd_of_dvd_direction {δ : QuadraticAlgebra ℤ a b} (hδ : IsCoprime δ.re δ.im) {p m : ℤ}
    (h1 : p ∣ δ.re * m) (h2 : p ∣ δ.im * m) : p ∣ m := by
  obtain ⟨u, v, huv⟩ := hδ
  have : m = u * (δ.re * m) + v * (δ.im * m) := by linear_combination -m * huv
  rw [this]
  exact dvd_add (h1.mul_left _) (h2.mul_left _)

/-- A prime modulo which the discriminant is not a square divides a norm only trivially. -/
theorem dvd_coords {p : ℕ} (hp : p.Prime) (hD : ¬ IsSquare ((b ^ 2 + 4 * a : ℤ) : ZMod p))
    {z : QuadraticAlgebra ℤ a b} (h : (p : ℤ) ∣ z.norm) : (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  have : Fact p.Prime := ⟨hp⟩
  rw [QuadraticAlgebra.norm_def] at h
  have hb : (p : ℤ) ∣ z.im := by
    by_contra hb
    have hb0 : (z.im : ZMod p) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h)
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
    push_cast at h0
    apply hD
    refine ⟨(2 * z.re + b * z.im) / z.im, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hb0 hb0)]
    push_cast
    linear_combination -4 * h0
  refine ⟨?_, hb⟩
  have h2 : (p : ℤ) ∣ z.re ^ 2 := by
    have h1 := dvd_sub h (hb.mul_right (b * z.re - a * z.im))
    have e : z.re * z.re + b * z.re * z.im - a * z.im * z.im - z.im * (b * z.re - a * z.im)
        = z.re ^ 2 := by ring
    rwa [e] at h1
  exact (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow h2

/-- An inert prime not dividing the determinant divides no norm of the line. -/
theorem not_dvd_Q {α₀ δ : QuadraticAlgebra ℤ a b} {p : ℕ} (hp : p.Prime)
    (hD : ¬ IsSquare ((b ^ 2 + 4 * a : ℤ) : ZMod p)) (hΔ : ¬ (p : ℤ) ∣ lineDet α₀ δ) (k : ℤ) :
    ¬ (p : ℤ) ∣ Q α₀ δ k := by
  intro h
  obtain ⟨h1, h2⟩ := dvd_coords hp hD h
  rw [pt_re] at h1
  rw [pt_im] at h2
  apply hΔ
  have : lineDet α₀ δ = (α₀.re + δ.re * k) * δ.im - (α₀.im + δ.im * k) * δ.re := by
    unfold lineDet
    ring
  rw [this]
  exact dvd_sub (h1.mul_right _) (h2.mul_right _)

/-- The norm polynomial of a primitive line does not vanish modulo an odd prime. -/
theorem not_all_dvd {α₀ δ : QuadraticAlgebra ℤ a b} (h : IsCoprime α₀ δ) {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (hA : (p : ℤ) ∣ δ.norm) (hT : (p : ℤ) ∣ tr α₀ δ) (hC : (p : ℤ) ∣ α₀.norm) :
    False := by
  have hpi := Nat.prime_iff_prime_int.1 hp
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro h4
    have h5 : p ∣ 2 := by exact_mod_cast h4
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h5)
  have hy : (p : ℤ) ∣ (b ^ 2 + 4 * a) * lineDet α₀ δ := by
    have e : (b ^ 2 + 4 * a) * lineDet α₀ δ * lineDet α₀ δ
        = tr α₀ δ * tr α₀ δ - 4 * δ.norm * α₀.norm := by
      rw [QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def]
      unfold lineDet tr
      ring
    have h1 : (p : ℤ) ∣ (b ^ 2 + 4 * a) * lineDet α₀ δ * lineDet α₀ δ := by
      rw [e]
      exact dvd_sub (hT.mul_right _) ((hA.mul_left 4).mul_right _)
    rcases hpi.dvd_or_dvd h1 with h3 | h3
    · exact h3
    · exact h3.mul_left _
  set τ : ℤ := 2 * a * lineDet α₀ δ
    - b * (α₀.re * δ.re + b * (α₀.im * δ.re) - a * (α₀.im * δ.im)) with hτ
  have hτp : (p : ℤ) ∣ τ := by
    have h1 : (p : ℤ) ∣ 2 * τ := by
      have e : 2 * τ = (b ^ 2 + 4 * a) * lineDet α₀ δ - b * tr α₀ δ := by
        rw [hτ]
        unfold lineDet tr
        ring
      rw [e]
      exact dvd_sub hy (hT.mul_left _)
    exact (hpi.dvd_or_dvd h1).resolve_left hp2
  obtain ⟨u, v, huv⟩ := h
  have hre := congrArg QuadraticAlgebra.re huv
  have him := congrArg QuadraticAlgebra.im huv
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hre him
  have key : (1 : ℤ) = u.norm * α₀.norm + v.norm * δ.norm
      + (u.re * (v.re + b * v.im) - a * u.im * v.im) * tr α₀ δ
      - (u.im * v.re - u.re * v.im) * τ := by
    have e1 : (1 : ℤ) = (u.re * α₀.re + a * u.im * α₀.im + (v.re * δ.re + a * v.im * δ.im)) ^ 2
        + b * (u.re * α₀.re + a * u.im * α₀.im + (v.re * δ.re + a * v.im * δ.im))
          * (u.re * α₀.im + u.im * α₀.re + b * u.im * α₀.im
            + (v.re * δ.im + v.im * δ.re + b * v.im * δ.im))
        - a * (u.re * α₀.im + u.im * α₀.re + b * u.im * α₀.im
            + (v.re * δ.im + v.im * δ.re + b * v.im * δ.im)) ^ 2 := by
      rw [hre, him]
      ring
    rw [e1, hτ]
    simp only [QuadraticAlgebra.norm_def]
    unfold lineDet tr
    ring
  have h1p : (p : ℤ) ∣ 1 := by
    rw [key]
    exact dvd_sub (dvd_add (dvd_add (hC.mul_left _) (hA.mul_left _)) (hT.mul_left _))
      (hτp.mul_left _)
  exact hpi.not_dvd_one h1p

/-- The indices `k` with `p ∣ N(α_k)` lie in at most two classes modulo an odd prime `p`. -/
theorem exists_classes {α₀ δ : QuadraticAlgebra ℤ a b} (h : IsCoprime α₀ δ) {p : ℕ}
    (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ R : Finset ℤ, #R ≤ 2 ∧ ∀ k : ℤ, (p : ℤ) ∣ Q α₀ δ k → ∃ r ∈ R, k ≡ r [ZMOD p] := by
  classical
  have hpi := Nat.prime_iff_prime_int.1 hp
  by_cases hex : ∃ k₁ : ℤ, (p : ℤ) ∣ Q α₀ δ k₁
  swap
  · exact ⟨∅, by simp, fun k hk => absurd ⟨k, hk⟩ hex⟩
  obtain ⟨k₁, hk₁⟩ := hex
  by_cases hex2 : ∃ k₂ : ℤ, (p : ℤ) ∣ Q α₀ δ k₂ ∧ ¬ k₂ ≡ k₁ [ZMOD p]
  swap
  · push Not at hex2
    exact ⟨{k₁}, by simp, fun k hk => ⟨k₁, mem_singleton_self _, hex2 k hk⟩⟩
  obtain ⟨k₂, hk₂, hne⟩ := hex2
  refine ⟨{k₁, k₂}, card_le_two, fun k hk => ?_⟩
  by_cases hk1 : k ≡ k₁ [ZMOD p]
  · exact ⟨k₁, by simp, hk1⟩
  refine ⟨k₂, by simp, ?_⟩
  set A := δ.norm with hA
  set T := tr α₀ δ with hT
  have hdiff : ∀ l : ℤ, (p : ℤ) ∣ Q α₀ δ l → ¬ l ≡ k₁ [ZMOD p] →
      (p : ℤ) ∣ A * (l + k₁) + T := by
    intro l hl hlk
    have e : Q α₀ δ l - Q α₀ δ k₁ = (l - k₁) * (A * (l + k₁) + T) := by
      rw [Q_eq, Q_eq, hA, hT]
      ring
    have hd := dvd_sub hl hk₁
    rw [e] at hd
    rcases hpi.dvd_or_dvd hd with h4 | h4
    · exact absurd ((Int.modEq_iff_dvd.2 h4).symm) hlk
    · exact h4
  have d1 := hdiff k hk hk1
  have d2 := hdiff k₂ hk₂ hne
  have d3 : (p : ℤ) ∣ A * (k - k₂) := by
    have := dvd_sub d1 d2
    rwa [show A * (k + k₁) + T - (A * (k₂ + k₁) + T) = A * (k - k₂) by ring] at this
  rcases hpi.dvd_or_dvd d3 with h4 | h4
  · exfalso
    have h5 : (p : ℤ) ∣ T := by
      have := dvd_sub d1 (h4.mul_right (k + k₁))
      rwa [add_sub_cancel_left] at this
    have h6 : (p : ℤ) ∣ α₀.norm := by
      have h7 := hk₁
      rw [Q_eq] at h7
      have h8 := dvd_sub h7 (dvd_add (h4.mul_right (k₁ ^ 2)) (h5.mul_right k₁))
      rwa [add_sub_cancel_left] at h8
    exact not_all_dvd h hp h2 h4 h5 h6
  · exact (Int.modEq_iff_dvd.2 h4).symm

/-- Marked classes for the progression `i₀ + 2 x`. -/
theorem exists_marked {α₀ δ : QuadraticAlgebra ℤ a b} (h : IsCoprime α₀ δ) (i₀ : ℤ) :
    ∃ R : ℕ → Finset ℤ, (∀ p, #(R p) ≤ 2) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ x : ℤ, (p : ℤ) ∣ Q α₀ δ (i₀ + 2 * x) → Marked R p x := by
  classical
  have key : ∀ p : ℕ, ∃ R : Finset ℤ, #R ≤ 2 ∧ (p.Prime → p ≠ 2 → ∀ x : ℤ,
      (p : ℤ) ∣ Q α₀ δ (i₀ + 2 * x) → ∃ r ∈ R, x ≡ r [ZMOD p]) := by
    intro p
    by_cases hp : p.Prime ∧ p ≠ 2
    swap
    · exact ⟨∅, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
    obtain ⟨R, hR, hk⟩ := exists_classes h hp.1 hp.2
    refine ⟨R.image fun r => (r - i₀) * ((p / 2 : ℕ) + 1), card_image_le.trans hR,
      fun _ _ x hx => ?_⟩
    obtain ⟨r, hr, hxr⟩ := hk _ hx
    refine ⟨_, mem_image_of_mem _ hr, ?_⟩
    have hodd : p = 2 * (p / 2) + 1 := by
      rcases hp.1.eq_two_or_odd with h4 | h4
      · exact absurd h4 hp.2
      · omega
    obtain ⟨w, hw⟩ := (Int.modEq_iff_dvd.1 hxr)
    rw [Int.modEq_iff_dvd]
    have hz : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hodd
    refine ⟨w * ((p / 2 : ℕ) + 1) + x, ?_⟩
    linear_combination (((p / 2 : ℕ) : ℤ) + 1) * hw - x * hz
  choose R hR using key
  exact ⟨R, fun p => (hR p).1, fun p hp h2 x hx => (hR p).2 hp h2 x hx⟩

/-- Integers all of whose primes are inert for the discriminant `D` and do not divide `d`. -/
def IsInert (D d : ℤ) (s : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ s → ¬ IsSquare ((D : ℤ) : ZMod p) ∧ ¬ (p : ℤ) ∣ d

theorem IsInert.mul {D d : ℤ} {s t : ℕ} (hs : IsInert D d s) (ht : IsInert D d t) :
    IsInert D d (s * t) := fun p hp h => (hp.dvd_mul.1 h).elim (hs p hp) (ht p hp)

theorem IsInert.pow {D d : ℤ} {s : ℕ} (hs : IsInert D d s) (n : ℕ) : IsInert D d (s ^ n) :=
  fun p hp h => hs p hp (hp.dvd_of_dvd_pow h)

theorem isInert_prime {D d : ℤ} {q : ℕ} (hq : q.Prime) (hD : ¬ IsSquare ((D : ℤ) : ZMod q))
    (hd : ¬ (q : ℤ) ∣ d) : IsInert D d q := fun p hp h => by
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).1 h
  exact ⟨hD, hd⟩

theorem IsInert.odd {D d : ℤ} {s : ℕ} (hs : IsInert D d s) : s % 2 = 1 := by
  by_contra h
  have h2 : 2 ∣ s := by omega
  have hall : ∀ x : ZMod 2, IsSquare x := by decide
  exact (hs 2 Nat.prime_two h2).1 (hall _)

theorem IsInert.coprime {α₀ δ : QuadraticAlgebra ℤ a b} {s : ℕ}
    (hs : IsInert (b ^ 2 + 4 * a) (lineDet α₀ δ) s) (i : ℤ) : IsCoprime (s : ℤ) (Q α₀ δ i) := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  refine Nat.coprime_of_dvd fun p hp hps hpQ => ?_
  obtain ⟨h3, hD⟩ := hs p hp hps
  exact not_dvd_Q hp h3 hD i (Int.natCast_dvd.2 hpQ)

/-- Shifting an index by an integer of inert primes gives a coprime pair. -/
theorem IsInert.shift {α₀ δ : QuadraticAlgebra ℤ a b} (h : IsCoprime α₀ δ) {s : ℕ}
    (hs : IsInert (b ^ 2 + 4 * a) (lineDet α₀ δ) s) {i j : ℤ} (hij : j - i = s) :
    IsCoprime (pt α₀ δ i) (pt α₀ δ j) :=
  coprime_of_diff h (hij ▸ hs.coprime i)

end QuadraticLine
