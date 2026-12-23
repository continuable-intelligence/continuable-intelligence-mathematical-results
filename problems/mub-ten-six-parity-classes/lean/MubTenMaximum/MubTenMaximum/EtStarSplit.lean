import MubTenMaximum.EtBalance

set_option autoImplicit false

/-!
# The star-split exclusion

Let `C = paley9` (`C² = 9`, eigenvalues `±3`). A unimodular vector `u` is *star-split* at a star `S`
of kind `λ` (`StarSplit`) when `u = s + o` with `C s = λ s` supported on `S` and `C o = -λ o`
supported off `S`. The ten stars (five of kind `3`, five of kind `-3`) are the fixed table
`starData`.

* `eq_zero_of_cert` (general): `A w = 0`, `w = 0` off the range of an injective `T`, and an integer
  certificate `adj · A[R, T] = d · 1` with `d ≠ 0` give `w = 0`.
* `cube_root` (general): `|β₁| = |β₂| = 1`, `|a β₁ + b β₂| = 1`, `a, b = ±1` give
  `β₂ = a b γ β₁` with `γ ∈ {ρ, -1 - ρ}`, `ρ = e^{2πi/3}`.
* `eis_inner`, `normSq_eis` (general): `⟨X + ρY, X' + ρY'⟩ = I₁ + ρ I₂` for integer vectors, with
  `I₁ = X·X' + Y·Y' - Y·X'`, `I₂ = X·Y' - Y·X'`, and `|m + ρ n|² = m² - m n + n²`.
* `starSplit_classify`: a star-split vector is `α sv_S + β (X_e + ρ Y_e)` with `|α| = |β| = 1` and
  one of two integer completions `e`.
* `starSplit_not_orth` (the star-split exclusion): two star-split vectors of one kind (stars `i`,
  `j`, equal or not) are never orthogonal, since orthogonality forces `⟨sv_i, sv_j⟩² = N(I₁, I₂)`.
* `starSplit_columns_card`: a unitary matrix of order 10 has at most two star-split columns (at most
  one of each kind).
* `starSplit_witness`: the mixed circle vector `mixVec 1` of `EtMixed` is star-split at the star
  `{0, 1, 2, 3}` (a check, not used in any proof; the hypothesis `StarSplit` is satisfiable).

The data of `starData` are a fixed table of integer vectors computed in exact arithmetic on fixed
objects; every property used is checked in the kernel.

Decide sites (all on the one fixed certificate `starData`): `starData_valid` (eigen equations,
supports, coverage, rank certificates of the ten stars), `starData_lam` (one eigenvalue per kind),
`starData_table` (the norm table `⟨sv_i, sv_j⟩² ≠ N(I₁, I₂)`, 200 entries of the fixed table),
`starSplit_witness` (entries of the star `S` of `starData 0 0`). One further `decide` on a
literal: `(1 : Fin 2) ≠ 0` in `starSplit_classify`.
-/

namespace MubTenMaximum

open Matrix Complex ComplexConjugate

/-! ## General laws -/

/-- The certificate law: `A w = 0`, `w = 0` off the range of an injective `T`, and
`adj · A[R, T] = d · 1` with `d ≠ 0` give `w = 0`. -/
theorem eq_zero_of_cert {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (T R : Fin k → Fin n)
    (hT : Function.Injective T) (ad : Fin k → Fin k → ℤ) (d : ℤ) (hd : d ≠ 0)
    (hc : ∀ q q', ∑ r, ad q r * A (R r) (T q') = if q = q' then d else 0)
    {w : Fin n → ℂ} (hw : ∀ j, ∑ x, (A j x : ℂ) * w x = 0)
    (hs : ∀ x, (∀ q, T q ≠ x) → w x = 0) : w = 0 := by
  have hsum : ∀ j, ∑ x, (A j x : ℂ) * w x = ∑ q, (A j (T q) : ℂ) * w (T q) := by
    intro j
    have hmap : ∑ q, (A j (T q) : ℂ) * w (T q) =
        ∑ x ∈ Finset.univ.map ⟨T, hT⟩, (A j x : ℂ) * w x := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hx' : ∀ q, T q ≠ x := fun q hq => hx (Finset.mem_map.2 ⟨q, Finset.mem_univ _, hq⟩)
    rw [hs x hx', mul_zero]
  have hq : ∀ q, (d : ℂ) * w (T q) = 0 := by
    intro q
    calc (d : ℂ) * w (T q) = ∑ q', ((if q = q' then d else 0 : ℤ) : ℂ) * w (T q') := by
          simp
      _ = ∑ q', ∑ r, (ad q r : ℂ) * ((A (R r) (T q') : ℂ) * w (T q')) := by
          refine Finset.sum_congr rfl fun q' _ => ?_
          rw [← hc q q']
          push_cast
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r, (ad q r : ℂ) * ∑ q', (A (R r) (T q') : ℂ) * w (T q') := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      _ = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [← hsum, hw, mul_zero]
  funext x
  by_cases hx : ∃ q, T q = x
  · obtain ⟨q, rfl⟩ := hx
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    exact (mul_eq_zero.1 (hq q)).resolve_left hd'
  · exact hs x fun q hq => hx ⟨q, hq⟩

/-- The cube-root law: `|β₁| = |β₂| = 1`, `|a β₁ + b β₂| = 1`, `a² = b² = 1` give `β₂ = a b ρ β₁`
or `β₂ = a b (-1 - ρ) β₁`. -/
theorem cube_root {β₁ β₂ : ℂ} {a b : ℤ} (ha : a * a = 1) (hb : b * b = 1) (h₁ : ‖β₁‖ = 1)
    (h₂ : ‖β₂‖ = 1) (h : ‖(a : ℂ) * β₁ + (b : ℂ) * β₂‖ = 1) :
    β₂ = ((a * b : ℤ) : ℂ) * rho3 * β₁ ∨ β₂ = ((a * b : ℤ) : ℂ) * (-1 - rho3) * β₁ := by
  have n1 : normSq β₁ = 1 := by rw [normSq_eq_norm_sq, h₁, one_pow]
  have n2 : normSq β₂ = 1 := by rw [normSq_eq_norm_sq, h₂, one_pow]
  have n3 : normSq ((a : ℂ) * β₁ + (b : ℂ) * β₂) = 1 := by rw [normSq_eq_norm_sq, h, one_pow]
  have hab : ((a * b : ℤ) : ℂ) * ((a * b : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, show a * b * (a * b) = (a * a) * (b * b) by ring, ha, hb]
    simp
  have haa : (a : ℂ) * (a : ℂ) = 1 := by rw [← Int.cast_mul, ha]; simp
  have hbb : (b : ℂ) * (b : ℂ) = 1 := by rw [← Int.cast_mul, hb]; simp
  have hc1 : β₁ * conj β₁ = 1 := by rw [mul_conj, n1]; simp
  set γ := ((a * b : ℤ) : ℂ) * β₂ * conj β₁ with hγ
  have hβ : β₂ = ((a * b : ℤ) : ℂ) * γ * β₁ := by
    rw [hγ]
    calc β₂ = (((a * b : ℤ) : ℂ) * ((a * b : ℤ) : ℂ)) * β₂ * (β₁ * conj β₁) := by
          rw [hab, hc1]; ring
      _ = _ := by ring
  have hγn : normSq γ = 1 := by
    rw [hγ, map_mul, map_mul, normSq_conj, n1, n2]
    have : normSq ((a * b : ℤ) : ℂ) = 1 := by
      rw [normSq_eq_norm_sq]
      have h0 : ‖((a * b : ℤ) : ℂ)‖ ^ 2 = ‖((a * b : ℤ) : ℂ) * ((a * b : ℤ) : ℂ)‖ := by
        rw [norm_mul, sq]
      rw [h0, hab, norm_one]
    rw [this]
    ring
  have h1γ : normSq (1 + γ) = 1 := by
    have e : (a : ℂ) * β₁ + (b : ℂ) * β₂ = (a : ℂ) * β₁ * (1 + γ) := by
      rw [hγ]
      push_cast
      linear_combination (-(b : ℂ) * β₂ * (β₁ * conj β₁)) * haa - (b : ℂ) * β₂ * hc1
    have ha1 : normSq (a : ℂ) = 1 := by
      have : normSq ((a : ℂ) * (a : ℂ)) = 1 := by rw [haa, map_one]
      rw [map_mul] at this
      nlinarith [normSq_nonneg (a : ℂ)]
    rw [e, map_mul, map_mul, ha1, n1] at n3
    linarith
  rw [normSq_apply] at hγn h1γ
  simp only [add_re, add_im, one_re, one_im] at h1γ
  have hre : γ.re = -1 / 2 := by nlinarith
  have him : (γ.im - Real.sqrt 3 / 2) * (γ.im + Real.sqrt 3 / 2) = 0 := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rcases mul_eq_zero.1 him with h | h
  · left
    have : γ = rho3 := Complex.ext (by rw [hre]; simp [rho3]) (by simp [rho3]; linarith)
    rw [hβ, this]
  · right
    have : γ = -1 - rho3 := Complex.ext (by rw [hre]; simp [rho3]; norm_num)
      (by simp [rho3]; linarith)
    rw [hβ, this]

/-- Complex conjugation on `ρ`. -/
theorem conj_rho3 : conj rho3 = -1 - rho3 :=
  Complex.ext (by simp [rho3]; norm_num) (by simp [rho3])

/-- `ρ² = -1 - ρ`. -/
theorem rho3_mul_self : rho3 * rho3 = -1 - rho3 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [rho3, mul_re, sub_re, neg_re, one_re]
    nlinarith
  · simp only [rho3, mul_im, sub_im, neg_im, one_im]
    ring

/-- The Eisenstein norm `|m + ρ n|² = m² - m n + n²`. -/
theorem normSq_eis (m n : ℤ) :
    normSq ((m : ℂ) + rho3 * n) = ((m * m - m * n + n * n : ℤ) : ℝ) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [normSq_apply]
  simp only [rho3, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im]
  push_cast
  linear_combination ((n : ℝ) ^ 2 / 4) * h3

/-- The integer dot product. -/
def idot (u v : Fin 10 → ℤ) : ℤ := ∑ x, u x * v x

/-- The vector `X + ρ Y` of two integer vectors. -/
noncomputable def eisVec (X Y : Fin 10 → ℤ) : Fin 10 → ℂ := fun x => (X x : ℂ) + rho3 * Y x

/-- `⟨X + ρY, X' + ρY'⟩ = I₁ + ρ I₂`. -/
theorem eis_inner (X Y X' Y' : Fin 10 → ℤ) :
    star (eisVec X Y) ⬝ᵥ eisVec X' Y' =
      ((idot X X' + idot Y Y' - idot Y X' : ℤ) : ℂ) + rho3 * ((idot X Y' - idot Y X' : ℤ) : ℂ) := by
  have pt : ∀ x, star (eisVec X Y) x * eisVec X' Y' x =
      ((X x * X' x + Y x * Y' x - Y x * X' x : ℤ) : ℂ) +
        rho3 * ((X x * Y' x - Y x * X' x : ℤ) : ℂ) := by
    intro x
    simp only [eisVec, Pi.star_apply, Complex.star_def, map_add, map_mul, map_intCast, conj_rho3]
    push_cast
    linear_combination (-(Y x : ℂ) * Y' x) * rho3_mul_self
  simp only [dotProduct, pt, Finset.sum_add_distrib, ← Finset.mul_sum, idot]
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-! ## The ten stars -/

/-- The certificate data of one star: the kind `lam`, the star `S`, its own eigenvector `sv`
(`sv x0 = 1`), the reduced basis `b1`, `b2` of `ker (C + lam)` off `S` (identity at `x1`, `x2`),
a coordinate `x3` where both are `±1`, and the rank certificates `adS · A[Rs, Ts] = dS · 1` for
`A = C - lam` and `adO · A[Ro, To] = dO · 1` for `A = C + lam`. -/
structure StarData where
  lam : ℤ
  S : Fin 10 → Bool
  sv : Fin 10 → ℤ
  x0 : Fin 10
  b1 : Fin 10 → ℤ
  b2 : Fin 10 → ℤ
  x1 : Fin 10
  x2 : Fin 10
  x3 : Fin 10
  Ts : Fin 3 → Fin 10
  Rs : Fin 3 → Fin 10
  adS : Fin 3 → Fin 3 → ℤ
  dS : ℤ
  To : Fin 4 → Fin 10
  Ro : Fin 4 → Fin 10
  adO : Fin 4 → Fin 4 → ℤ
  dO : ℤ

/-- The shifted matrix `C - l`. -/
def shiftM (l : ℤ) : Matrix (Fin 10) (Fin 10) ℤ := fun j x => paley9 j x - if j = x then l else 0

/-- Validity of the data of one star (checked on the fixed table by `decide`). -/
abbrev StarData.Valid (D : StarData) : Prop :=
  D.lam ≠ 0 ∧
  (∀ j, ∑ x, shiftM D.lam j x * D.sv x = 0) ∧
  (∀ j, ∑ x, shiftM (-D.lam) j x * D.b1 x = 0) ∧
  (∀ j, ∑ x, shiftM (-D.lam) j x * D.b2 x = 0) ∧
  (∀ x, D.S x = false → D.sv x = 0) ∧ D.sv D.x0 = 1 ∧ D.S D.x0 = true ∧
  (∀ x, D.S x = true → D.b1 x = 0 ∧ D.b2 x = 0) ∧
  D.S D.x1 = false ∧ D.S D.x2 = false ∧ D.S D.x3 = false ∧
  D.b1 D.x1 = 1 ∧ D.b1 D.x2 = 0 ∧ D.b2 D.x1 = 0 ∧ D.b2 D.x2 = 1 ∧
  D.b1 D.x3 * D.b1 D.x3 = 1 ∧ D.b2 D.x3 * D.b2 D.x3 = 1 ∧
  (∀ x, D.S x = true → x = D.x0 ∨ ∃ q, D.Ts q = x) ∧
  (∀ x, D.S x = false → x = D.x1 ∨ x = D.x2 ∨ ∃ q, D.To q = x) ∧
  (∀ q q', D.Ts q = D.Ts q' → q = q') ∧ (∀ q q', D.To q = D.To q' → q = q') ∧
  D.dS ≠ 0 ∧ D.dO ≠ 0 ∧
  (∀ q q', ∑ r, D.adS q r * shiftM D.lam (D.Rs r) (D.Ts q') = if q = q' then D.dS else 0) ∧
  (∀ q q', ∑ r, D.adO q r * shiftM (-D.lam) (D.Ro r) (D.To q') = if q = q' then D.dO else 0)

/-- A unimodular vector split at the star of `D`: `u = s + o`, `C s = lam s` on `S`,
`C o = -lam o` off `S`. -/
def StarSplit (D : StarData) (u : Fin 10 → ℂ) : Prop :=
  (∀ x, ‖u x‖ = 1) ∧ ∃ s o : Fin 10 → ℂ, u = s + o ∧
    confC paley9 *ᵥ s = ((D.lam : ℝ) : ℂ) • s ∧
    confC paley9 *ᵥ o = (((-D.lam : ℤ) : ℝ) : ℂ) • o ∧
    (∀ x, D.S x = false → s x = 0) ∧ (∀ x, D.S x = true → o x = 0)

theorem shift_of_eigen {l : ℤ} {w : Fin 10 → ℂ} (h : confC paley9 *ᵥ w = ((l : ℝ) : ℂ) • w)
    (j : Fin 10) : ∑ x, (shiftM l j x : ℂ) * w x = 0 := by
  have hj := congrFun h j
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, confC, map_apply,
    Int.coe_castRingHom] at hj
  simp only [shiftM, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, apply_ite (Int.cast (R := ℂ)),
    Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hj]
  push_cast
  ring

theorem eigen_of_shift {l : ℤ} {v : Fin 10 → ℤ} (h : ∀ j, ∑ x, shiftM l j x * v x = 0) :
    confC paley9 *ᵥ (fun x => (v x : ℂ)) = ((l : ℝ) : ℂ) • (fun x => (v x : ℂ)) := by
  rw [confC_mulVec_cast]
  funext j
  have hj := h j
  simp only [shiftM, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at hj
  have e : (paley9 *ᵥ v) j = l * v j := by
    simp only [mulVec, dotProduct]
    linarith
  rw [e, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The own eigenvector of a star over `ℂ`. -/
def svC (D : StarData) : Fin 10 → ℂ := fun x => (D.sv x : ℂ)

/-- The two integer completions `X_e`, `Y_e` (`c = b1 x3 · b2 x3`): `e = 0`: `X = b1`, `Y = c b2`;
`e = 1`: `X = b1 - c b2`, `Y = -c b2`. -/
def compX (D : StarData) (e : Fin 2) : Fin 10 → ℤ := fun x =>
  if e = 0 then D.b1 x else D.b1 x - D.b1 D.x3 * D.b2 D.x3 * D.b2 x

def compY (D : StarData) (e : Fin 2) : Fin 10 → ℤ := fun x =>
  if e = 0 then D.b1 D.x3 * D.b2 D.x3 * D.b2 x else -(D.b1 D.x3 * D.b2 D.x3 * D.b2 x)

/-- The `S`-part of a star-split vector is a multiple of `sv`. -/
theorem s_classify {D : StarData} (hD : D.Valid) {s : Fin 10 → ℂ}
    (hs : confC paley9 *ᵥ s = ((D.lam : ℝ) : ℂ) • s) (hsupp : ∀ x, D.S x = false → s x = 0) :
    s = s D.x0 • svC D := by
  obtain ⟨-, hsv, -, -, hsvS, hsv0, hS0, -, -, -, -, -, -, -, -, -, -, hcovS, -, hTs, -, hdS, -,
    hcS, -⟩ := hD
  have hsvC : confC paley9 *ᵥ svC D = ((D.lam : ℝ) : ℂ) • svC D := eigen_of_shift hsv
  have hw : confC paley9 *ᵥ (s - s D.x0 • svC D) = ((D.lam : ℝ) : ℂ) • (s - s D.x0 • svC D) := by
    rw [mulVec_sub, mulVec_smul, hs, hsvC, smul_sub, smul_comm]
  have h0 := eq_zero_of_cert (shiftM D.lam) D.Ts D.Rs (fun q q' h => hTs q q' h) D.adS D.dS hdS
    hcS (shift_of_eigen hw) (by
      intro x hx
      by_cases hSx : D.S x = true
      · rcases hcovS x hSx with rfl | ⟨q, hq⟩
        · simp [svC, hsv0]
        · exact absurd hq (hx q)
      · have hSx' : D.S x = false := by simpa using hSx
        simp [svC, hsupp x hSx', hsvS x hSx'])
  exact sub_eq_zero.1 h0

/-- The off-`S` part of a star-split vector is `o x1 · b1 + o x2 · b2`. -/
theorem o_classify {D : StarData} (hD : D.Valid) {o : Fin 10 → ℂ}
    (ho : confC paley9 *ᵥ o = (((-D.lam : ℤ) : ℝ) : ℂ) • o) (hsupp : ∀ x, D.S x = true → o x = 0) :
    o = o D.x1 • (fun x => (D.b1 x : ℂ)) + o D.x2 • (fun x => (D.b2 x : ℂ)) := by
  obtain ⟨-, -, hb1, hb2, -, -, -, hbS, -, -, -, h11, h12, h21, h22, -, -, -, hcovO, -, hTo, -,
    hdO, -, hcO⟩ := hD
  have e1 := eigen_of_shift hb1
  have e2 := eigen_of_shift hb2
  set w := o - (o D.x1 • (fun x => (D.b1 x : ℂ)) + o D.x2 • (fun x => (D.b2 x : ℂ))) with hwdef
  have hw : confC paley9 *ᵥ w = (((-D.lam : ℤ) : ℝ) : ℂ) • w := by
    rw [hwdef, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, ho, e1, e2, smul_sub, smul_add,
      smul_comm (o D.x1), smul_comm (o D.x2)]
  have h0 := eq_zero_of_cert (shiftM (-D.lam)) D.To D.Ro (fun q q' h => hTo q q' h) D.adO D.dO
    hdO hcO (shift_of_eigen hw) (by
      intro x hx
      by_cases hSx : D.S x = true
      · obtain ⟨h1, h2⟩ := hbS x hSx
        simp [hwdef, hsupp x hSx, h1, h2]
      · have hSx' : D.S x = false := by simpa using hSx
        rcases hcovO x hSx' with rfl | rfl | ⟨q, hq⟩
        · simp [hwdef, h11, h21]
        · simp [hwdef, h12, h22]
        · exact absurd hq (hx q))
  exact sub_eq_zero.1 h0

/-- Classification of a star-split vector: `u = α sv + β (X_e + ρ Y_e)`, `|α| = |β| = 1`. -/
theorem starSplit_classify {D : StarData} (hD : D.Valid) {u : Fin 10 → ℂ} (hu : StarSplit D u) :
    ∃ s o : Fin 10 → ℂ, u = s + o ∧ confC paley9 *ᵥ s = ((D.lam : ℝ) : ℂ) • s ∧
      confC paley9 *ᵥ o = (((-D.lam : ℤ) : ℝ) : ℂ) • o ∧
      ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ∃ e : Fin 2,
        s = α • svC D ∧ o = β • eisVec (compX D e) (compY D e) := by
  obtain ⟨hunit, s, o, rfl, hs, ho, hsS, hoS⟩ := hu
  have hsc := s_classify hD hs hsS
  have hoc := o_classify hD ho hoS
  obtain ⟨-, -, -, -, -, -, hS0, -, hx1, hx2, hx3, -, -, -, -, hc1, hc2, -⟩ := hD
  have nα : ‖s D.x0‖ = 1 := by
    have := hunit D.x0
    rwa [Pi.add_apply, hoS _ hS0, add_zero] at this
  have nβ₁ : ‖o D.x1‖ = 1 := by
    have := hunit D.x1
    rwa [Pi.add_apply, hsS _ hx1, zero_add] at this
  have nβ₂ : ‖o D.x2‖ = 1 := by
    have := hunit D.x2
    rwa [Pi.add_apply, hsS _ hx2, zero_add] at this
  have n3 : ‖(D.b1 D.x3 : ℂ) * o D.x1 + (D.b2 D.x3 : ℂ) * o D.x2‖ = 1 := by
    have := hunit D.x3
    rw [Pi.add_apply, hsS _ hx3, zero_add, hoc] at this
    simpa [mul_comm] using this
  refine ⟨s, o, rfl, hs, ho, s D.x0, o D.x1, nα, nβ₁, ?_⟩
  rcases cube_root hc1 hc2 nβ₁ nβ₂ n3 with h | h
  · refine ⟨0, hsc, ?_⟩
    conv_lhs => rw [hoc]
    rw [h]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eisVec, compX, compY, if_true]
    push_cast
    ring
  · refine ⟨1, hsc, ?_⟩
    conv_lhs => rw [hoc]
    rw [h]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eisVec, compX, compY,
      show (1 : Fin 2) ≠ 0 by decide, if_false]
    push_cast
    ring

/-- The Eisenstein form `N(m, n) = m² - m n + n²`. -/
def eisN (m n : ℤ) : ℤ := m * m - m * n + n * n

/-- `I₁` of two completions. -/
def eisI1 (D D' : StarData) (e f : Fin 2) : ℤ :=
  idot (compX D e) (compX D' f) + idot (compY D e) (compY D' f) - idot (compY D e) (compX D' f)

/-- `I₂` of two completions. -/
def eisI2 (D D' : StarData) (e f : Fin 2) : ℤ :=
  idot (compX D e) (compY D' f) - idot (compY D e) (compX D' f)

theorem dot_smul_smul (α β : ℂ) (v w : Fin 10 → ℂ) :
    star (α • v) ⬝ᵥ (β • w) = conj α * β * (star v ⬝ᵥ w) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def]
  ring

theorem svC_inner (D D' : StarData) : star (svC D) ⬝ᵥ svC D' = ((idot D.sv D'.sv : ℤ) : ℂ) := by
  simp [svC, dotProduct, idot]

theorem normSq_unit_mul {α β z : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    normSq (conj α * β * z) = normSq z := by
  rw [map_mul, map_mul, normSq_conj, normSq_eq_norm_sq α, normSq_eq_norm_sq β, hα, hβ]
  ring

/-- The star-split exclusion for two data of one kind. -/
theorem starSplit_not_orth_of {D D' : StarData} (hD : D.Valid) (hD' : D'.Valid)
    (hlam : D.lam = D'.lam)
    (htab : ∀ e f, idot D.sv D'.sv ^ 2 ≠ eisN (eisI1 D D' e f) (eisI2 D D' e f))
    {u u' : Fin 10 → ℂ} (hu : StarSplit D u) (hu' : StarSplit D' u') : star u ⬝ᵥ u' ≠ 0 := by
  have hl0 : D.lam ≠ 0 := hD.1
  obtain ⟨s, o, rfl, hs, ho, α, β, hα, hβ, e, rfl, rfl⟩ := starSplit_classify hD hu
  obtain ⟨s', o', rfl, hs', ho', α', β', hα', hβ', f, rfl, rfl⟩ := starSplit_classify hD' hu'
  rw [← hlam] at hs' ho'
  have hne : (D.lam : ℝ) ≠ ((-D.lam : ℤ) : ℝ) := by
    push_cast
    intro h
    exact hl0 (by exact_mod_cast (show (D.lam : ℝ) = 0 by linarith))
  have c1 := eigen_orth paley9_isConference hne hs ho'
  have c2 := eigen_orth paley9_isConference hne.symm ho hs'
  intro h
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, c1, c2, add_zero, zero_add,
    dot_smul_smul, dot_smul_smul, svC_inner, eis_inner] at h
  have hn := congrArg normSq (eq_neg_of_add_eq_zero_left h)
  rw [normSq_neg, normSq_unit_mul hα hα', normSq_unit_mul hβ hβ', normSq_eis, normSq_intCast] at hn
  apply htab e f
  rw [eisN, eisI1, eisI2]
  have : ((idot D.sv D'.sv : ℤ) : ℝ) * ((idot D.sv D'.sv : ℤ) : ℝ) =
      ((eisN (eisI1 D D' e f) (eisI2 D D' e f) : ℤ) : ℝ) := by
    rw [hn]
    simp [eisN, eisI1, eisI2]
  rw [sq]
  exact_mod_cast this

/-- The ten stars of the circle law (kind `0`: `lam = 3`, stars of `v₊`; kind `1`: `lam = -3`,
stars of `v₋`); the one fixed certificate of this module. -/
def starData : Fin 2 → Fin 5 → StarData :=
  ![![
    { lam := 3
      S := ![true, true, true, true, false, false, false, false, false, false]
      sv := ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
      x0 := 0
      b1 := ![0, 0, 0, 0, 1, -1, 0, -1, 1, 0]
      b2 := ![0, 0, 0, 0, 1, 0, -1, -1, 0, 1]
      x1 := 8
      x2 := 9
      x3 := 4
      Ts := ![1, 2, 3]
      Rs := ![0, 1, 2]
      adS := ![![4, -4, 0], ![4, 0, -4], ![8, 4, 4]]
      dS := 16
      To := ![4, 5, 6, 7]
      Ro := ![0, 1, 2, 4]
      adO := ![![4, 0, 0, -4], ![-4, 0, -4, 0], ![0, 4, 4, 0], ![-8, -4, 0, 4]]
      dO := -8 },
    { lam := 3
      S := ![false, false, false, true, true, true, false, false, false, true]
      sv := ![0, 0, 0, 1, -1, -1, 0, 0, 0, 1]
      x0 := 3
      b1 := ![-1, 0, 1, 0, 0, 0, 1, 1, 0, 0]
      b2 := ![-1, 1, 0, 0, 0, 0, 1, 0, 1, 0]
      x1 := 7
      x2 := 8
      x3 := 0
      Ts := ![4, 5, 9]
      Rs := ![0, 1, 2]
      adS := ![![2, 2, 0], ![2, 0, 2], ![0, -2, -2]]
      dS := 4
      To := ![0, 1, 2, 6]
      Ro := ![0, 1, 2, 3]
      adO := ![![12, 0, 0, -12], ![-4, 8, -4, 8], ![-4, -4, 8, 8], ![-4, -4, -4, 20]]
      dO := 24 },
    { lam := 3
      S := ![false, false, true, false, true, false, true, false, true, false]
      sv := ![0, 0, 1, 0, -1, 0, -1, 0, 1, 0]
      x0 := 2
      b1 := ![-1, 0, 0, 1, 0, 1, 0, 1, 0, 0]
      b2 := ![-1, 1, 0, 0, 0, 1, 0, 0, 0, 1]
      x1 := 7
      x2 := 9
      x3 := 0
      Ts := ![4, 6, 8]
      Rs := ![0, 1, 2]
      adS := ![![-2, -2, 0], ![0, 2, 2], ![-2, 0, -2]]
      dS := -4
      To := ![0, 1, 3, 5]
      Ro := ![0, 1, 2, 3]
      adO := ![![-12, 0, 12, 0], ![4, -8, -8, 4], ![4, 4, -8, -8], ![4, 4, -20, 4]]
      dO := -24 },
    { lam := 3
      S := ![false, true, false, false, false, true, true, true, false, false]
      sv := ![0, 1, 0, 0, 0, -1, -1, 1, 0, 0]
      x0 := 1
      b1 := ![-1, 0, 0, 1, 1, 0, 0, 0, 1, 0]
      b2 := ![-1, 0, 1, 0, 1, 0, 0, 0, 0, 1]
      x1 := 8
      x2 := 9
      x3 := 0
      Ts := ![5, 6, 7]
      Rs := ![0, 1, 2]
      adS := ![![2, 0, 2], ![0, -2, -2], ![2, 2, 0]]
      dS := 4
      To := ![0, 2, 3, 4]
      Ro := ![0, 1, 2, 3]
      adO := ![![12, -12, 0, 0], ![-4, 8, 8, -4], ![-4, 8, -4, 8], ![-4, 20, -4, -4]]
      dO := 24 },
    { lam := 3
      S := ![true, false, false, false, false, false, false, true, true, true]
      sv := ![1, 0, 0, 0, 0, 0, 0, 1, 1, 1]
      x0 := 0
      b1 := ![0, 1, -1, 0, -1, 1, 0, 0, 0, 0]
      b2 := ![0, 1, 0, -1, -1, 0, 1, 0, 0, 0]
      x1 := 5
      x2 := 6
      x3 := 1
      Ts := ![7, 8, 9]
      Rs := ![0, 1, 2]
      adS := ![![2, 2, 0], ![2, 0, 2], ![0, -2, -2]]
      dS := 4
      To := ![1, 2, 3, 4]
      Ro := ![0, 1, 2, 3]
      adO := ![![12, -12, 0, 0], ![-8, 4, -8, 4], ![-8, 4, 4, -8], ![-20, 4, 4, 4]]
      dO := -24 }],
  ![
    { lam := -3
      S := ![false, false, false, false, false, true, true, false, true, true]
      sv := ![0, 0, 0, 0, 0, 1, -1, 0, -1, 1]
      x0 := 5
      b1 := ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
      b2 := ![1, 1, 0, 0, 1, 0, 0, 1, 0, 0]
      x1 := 3
      x2 := 7
      x3 := 0
      Ts := ![6, 8, 9]
      Rs := ![0, 2, 4]
      adS := ![![-2, 0, -2], ![-2, -2, 0], ![0, 2, 2]]
      dS := -4
      To := ![0, 1, 2, 4]
      Ro := ![0, 1, 2, 4]
      adO := ![![-20, -12, -8, -8], ![-12, -20, -8, -8], ![-8, -8, -16, 0], ![-8, -8, 0, -16]]
      dO := 32 },
    { lam := -3
      S := ![false, true, false, true, false, false, false, true, false, true]
      sv := ![0, 1, 0, -1, 0, 0, 0, -1, 0, 1]
      x0 := 1
      b1 := ![1, 0, 0, 0, 1, 1, 1, 0, 0, 0]
      b2 := ![1, 0, 1, 0, 0, 1, 0, 0, 1, 0]
      x1 := 6
      x2 := 8
      x3 := 0
      Ts := ![3, 7, 9]
      Rs := ![0, 1, 2]
      adS := ![![-2, 0, -2], ![0, -2, 2], ![-2, 2, 0]]
      dS := -4
      To := ![0, 2, 4, 5]
      Ro := ![0, 1, 2, 4]
      adO := ![![-4, -12, -4, -4], ![-4, -8, 0, -4], ![-4, -8, -4, 0], ![-12, -20, -8, -8]]
      dO := -8 },
    { lam := -3
      S := ![true, false, true, false, false, false, true, true, false, false]
      sv := ![1, 0, -1, 0, 0, 0, -1, -1, 0, 0]
      x0 := 0
      b1 := ![0, -1, 0, -1, 0, 1, 0, 0, 1, 0]
      b2 := ![0, 0, 0, 1, -1, -1, 0, 0, 0, 1]
      x1 := 8
      x2 := 9
      x3 := 3
      Ts := ![2, 6, 7]
      Rs := ![0, 1, 2]
      adS := ![![2, 0, 2], ![4, -4, 0], ![2, 4, -2]]
      dS := 8
      To := ![1, 3, 4, 5]
      Ro := ![0, 1, 2, 4]
      adO := ![![4, 4, -4, 4], ![4, 0, -8, 4], ![-4, 0, 4, 0], ![-12, -4, 8, -8]]
      dO := -8 },
    { lam := -3
      S := ![true, false, false, true, true, false, false, false, true, false]
      sv := ![1, 0, 0, -1, -1, 0, 0, 0, -1, 0]
      x0 := 0
      b1 := ![0, 1, 0, 0, 0, -1, -1, 1, 0, 0]
      b2 := ![0, -1, -1, 0, 0, 0, 1, 0, 0, 1]
      x1 := 7
      x2 := 9
      x3 := 1
      Ts := ![3, 4, 8]
      Rs := ![0, 1, 2]
      adS := ![![0, -2, -2], ![-2, 0, 2], ![-2, 2, 0]]
      dS := -4
      To := ![1, 2, 5, 6]
      Ro := ![0, 1, 2, 4]
      adO := ![![0, -4, 0, -4], ![4, 0, 0, -4], ![8, 4, 4, 0], ![-4, 0, -4, 8]]
      dO := 8 },
    { lam := -3
      S := ![false, true, true, false, true, true, false, false, false, false]
      sv := ![0, 1, -1, 0, -1, 1, 0, 0, 0, 0]
      x0 := 1
      b1 := ![0, 0, 0, -1, 0, 0, -1, 1, 1, 0]
      b2 := ![1, 0, 0, 1, 0, 0, 1, 0, 0, 1]
      x1 := 8
      x2 := 9
      x3 := 3
      Ts := ![2, 4, 5]
      Rs := ![0, 1, 2]
      adS := ![![0, -2, -2], ![-4, -2, 2], ![-4, 4, 0]]
      dS := -8
      To := ![0, 3, 6, 7]
      Ro := ![0, 1, 2, 4]
      adO := ![![0, 0, -4, -4], ![-4, 0, -8, -4], ![-4, 4, -8, -8], ![0, -4, 4, 0]]
      dO := -8 }]]

/-- Decide site 1 (the fixed certificate `starData`): validity of the ten stars. -/
theorem starData_valid : ∀ κ i, (starData κ i).Valid := by decide

/-- Decide site 2 (the fixed certificate `starData`): one eigenvalue per kind. -/
theorem starData_lam : ∀ κ i j, (starData κ i).lam = (starData κ j).lam := by decide

/-- Decide site 3 (the fixed certificate `starData`): the norm table, 200 entries. -/
theorem starData_table : ∀ κ i j e f, idot (starData κ i).sv (starData κ j).sv ^ 2 ≠
    eisN (eisI1 (starData κ i) (starData κ j) e f) (eisI2 (starData κ i) (starData κ j) e f) := by
  decide

/-! ## The star-split exclusion -/

/-- **The star-split exclusion.** Two star-split vectors of one kind (stars `i`, `j` of kind `κ`,
equal or not) are never orthogonal. -/
theorem starSplit_not_orth (κ : Fin 2) (i j : Fin 5) {u u' : Fin 10 → ℂ}
    (hu : StarSplit (starData κ i) u) (hu' : StarSplit (starData κ j) u') : star u ⬝ᵥ u' ≠ 0 :=
  starSplit_not_orth_of (starData_valid κ i) (starData_valid κ j) (starData_lam κ i j)
    (starData_table κ i j) hu hu'

/-- Two distinct columns of a unitary matrix are never star-split of one kind. -/
theorem starSplit_columns_not_orth {H : Matrix (Fin 10) (Fin 10) ℂ}
    (hH : H ∈ unitaryGroup (Fin 10) ℂ) {k l : Fin 10} (hkl : k ≠ l) (κ : Fin 2) (i j : Fin 5) :
    ¬ (StarSplit (starData κ i) (fun x => H x k) ∧ StarSplit (starData κ j) (fun x => H x l)) := by
  rintro ⟨h1, h2⟩
  apply starSplit_not_orth κ i j h1 h2
  have e := congrFun (congrFun ((mem_unitaryGroup_iff').1 hH) k) l
  rw [mul_apply, one_apply_ne hkl] at e
  simpa [dotProduct, Matrix.star_apply] using e

open scoped Classical in
/-- **At most two star-split columns**: a unitary matrix of order 10 has at most one star-split
column of each kind. -/
theorem starSplit_columns_card {H : Matrix (Fin 10) (Fin 10) ℂ}
    (hH : H ∈ unitaryGroup (Fin 10) ℂ) :
    (Finset.univ.filter fun k => ∃ κ i, StarSplit (starData κ i) (fun x => H x k)).card ≤ 2 := by
  set s := Finset.univ.filter fun k => ∃ κ i, StarSplit (starData κ i) (fun x => H x k)
  let f : Fin 10 → Fin 2 := fun k =>
    if h : ∃ κ i, StarSplit (starData κ i) (fun x => H x k) then h.choose else 0
  have hf : ∀ k ∈ s, ∃ i, StarSplit (starData (f k) i) (fun x => H x k) := by
    intro k hk
    have hk' : ∃ κ i, StarSplit (starData κ i) (fun x => H x k) := (Finset.mem_filter.1 hk).2
    simp only [f, dif_pos hk']
    exact hk'.choose_spec
  calc s.card ≤ (Finset.univ : Finset (Fin 2)).card := by
        refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro k hk l hl hfl
        by_contra hkl
        obtain ⟨i, hi⟩ := hf k (Finset.mem_coe.1 hk)
        obtain ⟨j, hj⟩ := hf l (Finset.mem_coe.1 hl)
        rw [hfl] at hi
        exact starSplit_columns_not_orth hH hkl (f l) i j ⟨hi, hj⟩
    _ = 2 := by simp

/-- A check, not used in any proof: the hypothesis `StarSplit` holds at
the mixed circle vector `mixVec 1 = 1_{0123} + (m1 + ρ m2)` and the star `{0, 1, 2, 3}`. -/
theorem starSplit_witness : StarSplit (starData 0 0) (mixVec 1) := by
  have hl : (starData 0 0).lam = 3 := rfl
  refine ⟨mixVec_norm norm_one, mixP, (1 : ℂ) • mixM, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hl]
    push_cast
    simpa using paley9_mixP
  · rw [hl]
    have h := paley9_smul_mixM 1
    push_cast at h ⊢
    exact h
  · intro x hx
    fin_cases x <;> first | exact absurd hx (by decide) | simp [mixP, circBPlus]
  · intro x hx
    fin_cases x <;> first | exact absurd hx (by decide) | simp [mixM, mixM1, mixM2]

end MubTenMaximum
