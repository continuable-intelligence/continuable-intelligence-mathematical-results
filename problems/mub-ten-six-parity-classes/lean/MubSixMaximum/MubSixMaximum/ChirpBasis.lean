import MubSixMaximum.Sanity

set_option autoImplicit false

/-!
# Three mutually unbiased bases of `ℂ^6`

The chirp basis `C = diag(g) F_6`, `g(k) = e^{πi k²/6}`, so that
`C k b = e^{πi (k² + 2 b k)/6} / √6`. Together with the standard basis and the Fourier basis it
gives three pairwise mutually unbiased bases of `ℂ^6` (`three_mem`), part (A) of `Statement`
("N(6) ≥ 3").

* `ee t = e^{πi t/6}` is `12`-periodic (`ee_periodic`), unimodular (`norm_ee`), and
  `star (ee t) = ee (-t)`.
* `sum_shift`: a `6`-periodic function has the same sum over `l + a`, `l < 6`, for every `a : ℤ`
  (the sum is moved by the translation `l ↦ l + c` of `Fin 6`, `c = a mod 6`).
* `gauss_sq6`: `|∑_{k<6} e^{πi (k² + 2 s k)/6}|² = 6` for every `s : ℤ`. Proof (the law of the
  chirp triple, valid for every even order): expand the square, substitute `k = t + l` in the
  inner sum (`sum_shift`; `n ↦ e^{πi (n² + 2 s n)/6}` has period `6`, since
  `(n + 6)² + 2s(n + 6) = n² + 2sn + 12(n + 3 + s)`), and the remaining sum over `l` of
  `e^{2πi t l/6}` is `6 δ_{t0}` (`geom_fourier`). No Gauss sum is evaluated and no case is
  checked.

The same law as in the module `MubTenMaximum.ChirpBasis` of the project for dimension ten in this
package, at order `6`: the text there with `10 ↦ 6`, `20 ↦ 12`, `5 ↦ 3` and the namespace renamed;
nothing is imported from that project.
-/

namespace MubSixMaximum

open Matrix Complex

/-- `ee t = e^{πi t/6}`. -/
noncomputable def ee (t : ℤ) : ℂ := Complex.exp (((Real.pi * t / 6 : ℝ) : ℂ) * Complex.I)

theorem ee_add (a b : ℤ) : ee (a + b) = ee a * ee b := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ee_zero : ee 0 = 1 := by simp [ee]

theorem ee_periodic (t m : ℤ) : ee (t + 12 * m) = ee t := by
  rw [ee_add]
  have h : ee (12 * m) = 1 := by
    unfold ee
    rw [show (((Real.pi * ((12 * m : ℤ) : ℝ) / 6 : ℝ)) : ℂ) * Complex.I =
      (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h, mul_one]

theorem norm_ee (t : ℤ) : ‖ee t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem star_ee (t : ℤ) : star (ee t) = ee (-t) := by
  unfold ee
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem sqrt_six_mul_self : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem fourier_six_eq (j k : Fin 6) :
    fourier 6 j k = ee (2 * (j.val : ℤ) * k.val) / (Real.sqrt 6 : ℂ) := by
  rw [fourier_eq]
  congr 1
  unfold zeta ee
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `∑_{l<6} e^{2πi t l/6} = 6 δ_{t0}`. -/
theorem sum_ee_two_mul (t : Fin 6) :
    ∑ l : Fin 6, ee (2 * (t.val : ℤ) * l.val) = if t = 0 then 6 else 0 := by
  have e : ∀ l : Fin 6, ee (2 * (t.val : ℤ) * l.val) =
      (zeta 6 ^ (t.val + (6 - 1) * (0 : Fin 6).val)) ^ l.val := by
    intro l
    simp only [Fin.val_zero, mul_zero, add_zero]
    unfold zeta ee
    rw [← pow_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl fun l _ => e l, geom_fourier (by norm_num)]
  norm_num

/-- Sums over `Fin 6` of a `6`-periodic function on `ℤ` are invariant under translation. -/
theorem sum_shift (f : ℤ → ℂ) (hf : ∀ n, f (n + 6) = f n) (a : ℤ) :
    ∑ l : Fin 6, f (l.val + a) = ∑ l : Fin 6, f l.val := by
  have hp : Function.Periodic f 6 := hf
  have hlt : (a % 6).toNat < 6 := by omega
  rw [← Equiv.sum_comp (Equiv.addRight (⟨(a % 6).toNat, hlt⟩ : Fin 6))
    (fun l : Fin 6 => f l.val)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Equiv.coe_addRight]
  have hv := Fin.val_add l ⟨(a % 6).toNat, hlt⟩
  have key : (l.val : ℤ) + a =
      ((l + ⟨(a % 6).toNat, hlt⟩ : Fin 6).val : ℤ) + ((l.val + a) / 6) * 6 := by
    have hcv : (⟨(a % 6).toNat, hlt⟩ : Fin 6).val = (a % 6).toNat := rfl
    rw [hv, hcv]
    omega
  rw [key]
  exact hp.int_mul _ _

/-- The quadratic Gauss sum of order `6`: `|∑_{k<6} e^{πi (k² + 2 s k)/6}|² = 6` (the identity
behind `three_mem`). -/
theorem gauss_sq6 (s : ℤ) :
    ‖∑ k : Fin 6, ee ((k.val : ℤ) ^ 2 + 2 * s * k.val)‖ ^ 2 = 6 := by
  have inner : ∀ l : Fin 6,
      ∑ k : Fin 6, ee ((k.val : ℤ) ^ 2 + 2 * s * k.val) *
          star (ee ((l.val : ℤ) ^ 2 + 2 * s * l.val)) =
        ∑ t : Fin 6, ee ((t.val : ℤ) ^ 2 + 2 * s * t.val) * ee (2 * (t.val : ℤ) * l.val) := by
    intro l
    set c : ℤ := (l.val : ℤ) ^ 2 + 2 * s * l.val with hc
    have hf : ∀ n : ℤ, ee ((n + 6) ^ 2 + 2 * s * (n + 6) - c) = ee (n ^ 2 + 2 * s * n - c) :=
      fun n => by
        rw [show (n + 6) ^ 2 + 2 * s * (n + 6) - c = (n ^ 2 + 2 * s * n - c) + 12 * (n + 3 + s)
          by ring, ee_periodic]
    have h := sum_shift (fun n : ℤ => ee (n ^ 2 + 2 * s * n - c)) hf (l.val : ℤ)
    calc _ = ∑ k : Fin 6, ee ((k.val : ℤ) ^ 2 + 2 * s * k.val - c) :=
          Finset.sum_congr rfl fun k _ => by rw [star_ee, ← ee_add, sub_eq_add_neg]
      _ = ∑ t : Fin 6, ee (((t.val : ℤ) + l.val) ^ 2 + 2 * s * ((t.val : ℤ) + l.val) - c) :=
          h.symm
      _ = _ := Finset.sum_congr rfl fun t _ => by rw [← ee_add, hc]; congr 1; ring
  have key : (∑ k : Fin 6, ee ((k.val : ℤ) ^ 2 + 2 * s * k.val)) *
      star (∑ k : Fin 6, ee ((k.val : ℤ) ^ 2 + 2 * s * k.val)) = 6 := by
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun l _ => inner l, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_ee_two_mul]
    simp [mul_ite, ee_zero]
  rw [Complex.star_def, Complex.mul_conj'] at key
  exact_mod_cast key

/-- The chirp basis: `C = diag(e^{πi k²/6}) F_6`. -/
noncomputable def chirpBasis : Matrix (Fin 6) (Fin 6) ℂ :=
  diagonal (fun k : Fin 6 => ee ((k.val : ℤ) ^ 2)) * fourier 6

theorem chirpBasis_apply (k b : Fin 6) :
    chirpBasis k b = ee ((k.val : ℤ) ^ 2 + 2 * b.val * k.val) / (Real.sqrt 6 : ℂ) := by
  rw [chirpBasis, diagonal_mul, fourier_six_eq, ← mul_div_assoc, ← ee_add]
  congr 2
  ring

theorem diag_ee_mem :
    diagonal (fun k : Fin 6 => ee ((k.val : ℤ) ^ 2)) ∈ unitaryGroup (Fin 6) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext k
  change ee _ * star (ee _) = 1
  rw [star_ee, ← ee_add, add_neg_cancel, ee_zero]

theorem chirpBasis_mem_unitaryGroup : chirpBasis ∈ unitaryGroup (Fin 6) ℂ :=
  Submonoid.mul_mem _ diag_ee_mem (fourier_mem_unitaryGroup (by norm_num))

theorem unbiased_one_chirpBasis : Unbiased (1 : Matrix (Fin 6) (Fin 6) ℂ) chirpBasis := by
  intro i j
  have h := unbiased_one_fourier 6 i j
  rw [conjTranspose_one, one_mul] at h ⊢
  rw [chirpBasis, diagonal_mul, norm_mul, norm_ee, one_mul, h]

theorem unbiased_fourier_chirpBasis : Unbiased (fourier 6) chirpBasis := by
  intro j b
  have e : ((fourier 6).conjTranspose * chirpBasis) j b =
      (∑ k : Fin 6, ee ((k.val : ℤ) ^ 2 + 2 * ((b.val : ℤ) - j.val) * k.val)) / 6 := by
    rw [mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, fourier_six_eq, chirpBasis_apply, star_div₀, star_ee,
      Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, ← ee_add, sqrt_six_mul_self]
    congr 2
    ring
  rw [e, norm_div, div_pow, gauss_sq6]
  norm_num

/-- Three mutually unbiased bases of `ℂ^6` (part (A), the lower half of
`Statement`). -/
theorem three_mem : 3 ∈ mubSizes 6 := by
  refine ⟨![1, fourier 6, chirpBasis], fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact Submonoid.one_mem _
    · exact fourier_mem_unitaryGroup (by norm_num)
    · exact chirpBasis_mem_unitaryGroup
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact unbiased_one_fourier 6
    · exact unbiased_one_chirpBasis
    · exact unbiased_symm (unbiased_one_fourier 6)
    · exact absurd rfl hij
    · exact unbiased_fourier_chirpBasis
    · exact unbiased_symm unbiased_one_chirpBasis
    · exact unbiased_symm unbiased_fourier_chirpBasis
    · exact absurd rfl hij

end MubSixMaximum
