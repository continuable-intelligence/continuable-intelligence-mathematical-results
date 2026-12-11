import OddCoeffLehmer.Statement
import OddCoeffLehmer.Resultant

set_option autoImplicit false

/-!
Proposition 6 of the note: an auxiliary polynomial `F` with unimodular roots,
a bound `B` on the closed unit disc, the reciprocal symmetry `F(z) = z ^ (deg F) F(1/z)` and the
congruence `F(x ^ (2N)) ≡ 2 ^ w H (mod f)` give `log M(f) ≥ c · n/(n+1)` for every `f` with odd
coefficients and no cyclotomic factor, whenever `2 c deg F ≤ w log 2 - log B` and `c ≤ log 2`.
Irreducible factors of `f` sharing a root with `F(x ^ (2N))` are handled by Kronecker's theorem in
mathlib's Mahler-measure form (`cyclotomic_dvd_of_mahlerMeasure_eq_one`).
-/

open Polynomial Real

namespace OddCoeffLehmer

/-- Growth of `F(z ^ k)` from a bound on the closed unit disc and the reciprocal symmetry. -/
theorem expand_growth (F : ℤ[X]) (B : ℝ) (k : ℕ)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(F.map (Int.castRingHom ℂ)).eval z‖ ≤ B)
    (hpal : ∀ z : ℂ, z ≠ 0 → (F.map (Int.castRingHom ℂ)).eval z =
      z ^ F.natDegree * (F.map (Int.castRingHom ℂ)).eval z⁻¹) (z : ℂ) :
    ‖((expand ℤ k F).map (Int.castRingHom ℂ)).eval z‖ ≤
      B * max 1 ‖z‖ ^ (expand ℤ k F).natDegree := by
  rw [map_expand, expand_eval, natDegree_expand]
  rcases le_or_gt ‖z‖ 1 with h | h
  · rw [max_eq_left h, one_pow, mul_one]
    exact hdisc _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h)
  · have hz0 : z ≠ 0 := by rintro rfl; simp at h; linarith
    have hzk : z ^ k ≠ 0 := pow_ne_zero _ hz0
    have hinv : ‖(z ^ k)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_pow]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h.le)
    rw [hpal _ hzk, norm_mul, max_eq_right h.le]
    calc ‖(z ^ k) ^ F.natDegree‖ * ‖(F.map (Int.castRingHom ℂ)).eval (z ^ k)⁻¹‖
        ≤ ‖(z ^ k) ^ F.natDegree‖ * B := mul_le_mul_of_nonneg_left (hdisc _ hinv) (norm_nonneg _)
      _ = B * ‖z‖ ^ (F.natDegree * k) := by rw [norm_pow, norm_pow, ← pow_mul]; ring

theorem logMahler_nonneg {g : ℤ[X]} (hg : g ≠ 0) : 0 ≤ logMahler g := by
  unfold logMahler
  rw [logMahlerMeasure_eq_log_MahlerMeasure]
  exact log_nonneg (one_le_mahlerMeasure_of_ne_zero hg)

theorem logMahler_mul {g h : ℤ[X]} (hg : g ≠ 0) (hh : h ≠ 0) :
    logMahler (g * h) = logMahler g + logMahler h := by
  unfold logMahler
  rw [Polynomial.map_mul, logMahlerMeasure_mul_eq_add_logMahlerMeasure]
  exact mul_ne_zero ((Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hg)
    ((Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hh)

/-- Proposition 6: the lower bound from an auxiliary polynomial. -/
theorem logMahler_ge_of_aux (F : ℤ[X]) (w : ℕ) (B c : ℝ) (hFdeg : 0 < F.natDegree) (hB : 0 < B)
    (hroots : ∀ z : ℂ, (F.map (Int.castRingHom ℂ)).eval z = 0 → ‖z‖ = 1)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(F.map (Int.castRingHom ℂ)).eval z‖ ≤ B)
    (hpal : ∀ z : ℂ, z ≠ 0 → (F.map (Int.castRingHom ℂ)).eval z =
      z ^ F.natDegree * (F.map (Int.castRingHom ℂ)).eval z⁻¹)
    (hcong : ∀ f : ℤ[X], OddCoeffs f →
      ∃ H : ℤ[X], f ∣ expand ℤ (2 * (f.natDegree + 1)) F - C (2 ^ w) * H)
    (hc : c * (2 * F.natDegree) ≤ w * log 2 - log B) (hc2 : c ≤ log 2) :
    ∀ f : ℤ[X], OddCoeffs f → NoCyclotomicFactor f →
      c * ((f.natDegree : ℝ) / ((f.natDegree : ℝ) + 1)) ≤ logMahler f := by
  intro f hodd hcyc
  set N := f.natDegree + 1 with hN
  obtain ⟨H, hH⟩ := hcong f hodd
  set G := expand ℤ (2 * N) F with hGdef
  have hf0 : f ≠ 0 := by
    intro h
    have h0 := hodd 0 (Nat.zero_le _)
    rw [h, coeff_zero] at h0
    simp [Int.odd_iff] at h0
  have hlcf : Odd f.leadingCoeff := hodd _ le_rfl
  have hGgrowth := expand_growth F B (2 * N) hdisc hpal
  have hGdeg : G.natDegree = F.natDegree * (2 * N) := natDegree_expand _ _
  have hfac : ∀ p : ℤ[X], Irreducible p → p ∣ f → c * p.natDegree ≤ N * logMahler p := by
    intro p hp hpf
    have hp0 : p ≠ 0 := hp.ne_zero
    have hpN : (p.natDegree : ℝ) ≤ N := by
      have := natDegree_le_of_dvd hpf hf0
      exact_mod_cast (by omega : p.natDegree ≤ f.natDegree + 1)
    have hlogM : logMahler p = log (p.map (Int.castRingHom ℂ)).mahlerMeasure :=
      logMahlerMeasure_eq_log_MahlerMeasure
    have hlog0 := logMahler_nonneg hp0
    by_cases hd : p.natDegree = 0
    · rw [hd, Nat.cast_zero, mul_zero]
      positivity
    have hlcp : Odd p.leadingCoeff := by
      obtain ⟨q, hq⟩ := hpf
      rw [hq, leadingCoeff_mul] at hlcf
      exact (Int.odd_mul.mp hlcf).1
    by_cases hres : resultant p G = 0
    · -- the case `Res(p, G) = 0`: `p` divides `F(x ^ (2N))`, so its roots are unimodular
      have hprim := hp.isPrimitive hd
      have hirrQ := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hp
      have hinjQ := (Int.castRingHom ℚ).injective_int
      have hresQ : resultant (p.map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ)) = 0 := by
        rw [natDegree_map_eq_of_injective hinjQ, natDegree_map_eq_of_injective hinjQ,
          resultant_map_map, hres, map_zero]
      have hncop := (resultant_eq_zero_iff.mp hresQ).2
      have hdvdQ : p.map (Int.castRingHom ℚ) ∣ G.map (Int.castRingHom ℚ) := by
        by_contra h
        exact hncop ((hirrQ.coprime_iff_not_dvd).mpr h)
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
        RingHom.ext_int _ _
      have hdvdC : p.map (Int.castRingHom ℂ) ∣ G.map (Int.castRingHom ℂ) := by
        have := Polynomial.map_dvd (algebraMap ℚ ℂ) hdvdQ
        rwa [Polynomial.map_map, Polynomial.map_map, hcomp] at this
      have hunimod : ∀ α ∈ (p.map (Int.castRingHom ℂ)).roots, ‖α‖ = 1 := by
        intro α hα
        have hpα : (p.map (Int.castRingHom ℂ)).eval α = 0 := (mem_roots'.mp hα).2
        obtain ⟨q, hq⟩ := hdvdC
        have hG0 : (G.map (Int.castRingHom ℂ)).eval α = 0 := by rw [hq, eval_mul, hpα, zero_mul]
        rw [hGdef, map_expand, expand_eval] at hG0
        have := hroots _ hG0
        rw [norm_pow] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
      have hM : (p.map (Int.castRingHom ℂ)).mahlerMeasure = |(p.leadingCoeff : ℝ)| := by
        rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
          leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int,
          Multiset.map_congr rfl (fun α hα => by rw [hunimod α hα, max_self]),
          Multiset.map_const', Multiset.prod_replicate, one_pow, mul_one, eq_intCast,
          Complex.norm_intCast]
      have hlc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
      by_cases h1 : |p.leadingCoeff| = 1
      · exfalso
        have hM1 : (p.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
          rw [hM, ← Int.cast_abs, h1, Int.cast_one]
        have hX : ¬ X ∣ p := by
          intro hX
          obtain ⟨q, hq⟩ := hX
          have h0 : (p.map (Int.castRingHom ℂ)).eval 0 = 0 := by rw [hq]; simp
          have hmem : (0 : ℂ) ∈ (p.map (Int.castRingHom ℂ)).roots :=
            mem_roots'.mpr ⟨(Polynomial.map_ne_zero_iff
              (Int.castRingHom ℂ).injective_int).mpr hp0, h0⟩
          have := hunimod 0 hmem
          simp at this
        have hdeg0 : p.degree ≠ 0 := fun h => hd (natDegree_eq_of_degree_eq_some h)
        obtain ⟨k, hk, hdvdk⟩ := cyclotomic_dvd_of_mahlerMeasure_eq_one hM1 hX hdeg0
        exact hcyc k hk (dvd_trans hdvdk hpf)
      · have h2 : (2 : ℝ) ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
          rw [hM, ← Int.cast_abs]
          have : 2 ≤ |p.leadingCoeff| := by
            have := Int.one_le_abs hlc0
            omega
          exact_mod_cast this
        have hlog2 : log 2 ≤ logMahler p := by rw [hlogM]; exact log_le_log (by norm_num) h2
        rcases le_or_gt c 0 with hc0 | hc0
        · calc c * p.natDegree ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 (Nat.cast_nonneg _)
            _ ≤ N * logMahler p := by positivity
        · calc c * p.natDegree ≤ c * N := mul_le_mul_of_nonneg_left hpN hc0.le
            _ ≤ log 2 * N := mul_le_mul_of_nonneg_right hc2 (by positivity)
            _ ≤ logMahler p * N := mul_le_mul_of_nonneg_right hlog2 (by positivity)
            _ = N * logMahler p := mul_comm _ _
    · -- Lemma 4(a) and Lemma 4(b)
      have hdvd2 := two_pow_dvd_resultant p G H w hlcp (dvd_trans hpf hH)
      have hle : (((2 : ℤ) ^ (w * p.natDegree) : ℤ) : ℝ) ≤ |((resultant p G : ℤ) : ℝ)| := by
        have := Int.le_of_dvd (abs_pos.mpr hres) ((dvd_abs _ _).mpr hdvd2)
        rw [← Int.cast_abs]
        exact_mod_cast this
      have hup := norm_resultant_le p G B hGgrowth
      set M := (p.map (Int.castRingHom ℂ)).mahlerMeasure
      have hMpos : 0 < M := mahlerMeasure_pos_of_ne_zero
        ((Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hp0)
      have h2 : (2 : ℝ) ^ (w * p.natDegree) ≤ B ^ p.natDegree * M ^ G.natDegree := by
        push_cast at hle
        linarith
      have hl := log_le_log (by positivity) h2
      rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow, hGdeg] at hl
      push_cast at hl
      rw [hlogM]
      have hd0 : (0 : ℝ) ≤ p.natDegree := Nat.cast_nonneg _
      have hFpos : (0 : ℝ) < 2 * F.natDegree := by positivity
      have h3 : (2 * F.natDegree : ℝ) * (c * p.natDegree) ≤
          (2 * F.natDegree) * (N * log M) := by
        nlinarith [mul_le_mul_of_nonneg_right hc hd0]
      exact le_of_mul_le_mul_left h3 hFpos
  have hall : ∀ g : ℤ[X], g ∣ f → c * g.natDegree ≤ N * logMahler g := by
    intro g
    induction g using WfDvdMonoid.induction_on_irreducible with
    | zero => intro h; exact absurd (zero_dvd_iff.mp h) hf0
    | unit u hu =>
      intro _
      rw [natDegree_eq_zero_of_isUnit hu, Nat.cast_zero, mul_zero]
      have := logMahler_nonneg hu.ne_zero
      positivity
    | mul a i ha hi ih =>
      intro h
      have hif : i ∣ f := dvd_trans (dvd_mul_right i a) h
      have haf : a ∣ f := dvd_trans (dvd_mul_left a i) h
      rw [natDegree_mul hi.ne_zero ha, logMahler_mul hi.ne_zero ha]
      push_cast
      linarith [hfac i hi hif, ih haf]
  have hmain := hall f dvd_rfl
  have hNpos : (0 : ℝ) < (f.natDegree : ℝ) + 1 := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hNpos]
  have : ((N : ℕ) : ℝ) = (f.natDegree : ℝ) + 1 := by rw [hN]; push_cast; ring
  rw [this] at hmain
  linarith

end OddCoeffLehmer
