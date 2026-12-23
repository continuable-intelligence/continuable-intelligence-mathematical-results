import MubTenMaximum.TwoAdicParity

set_option autoImplicit false

/-!
# The parity law at a ramified place and the pair law at an inert place

The dimension `d = 2 m`, `m` odd, enters through `v₂(d) = 1`; a number field `K` holding the
scaled entries reads it at its places above `2`.

* `parity_no_three` (the ramified parity law, local form): over any commutative ring `R` with an
  involution, a ring map `ψ : R → 𝔽₂[ε]/(ε²)` invariant under it and a cancellable `π` with
  `ψ π = ε`, there are no three matrices with entries of `fst ψ = 1`, Gram `E_y E_yᴴ = π π* k`
  (`fst ψ k = 1`) and cross Grams `π Y` with entries of `Y` of `fst ψ = 1`. When `2` is ramified in
  `K / K⁺` with `e = 2`, `f = 1` at a place `P` fixed by conjugation, `ψ` is
  `O_P → O_P / P² ≅ 𝔽₂[ε]/(ε²)` and `π` a uniformizer; `ℤ[i]` (`gaussPar`) and `ℤ[√-2]` (`psi2`) are
  such.
* `emb`: the embedding `ℤ[√d₀] → ℂ`, `√d₀ ↦ r`, `r² = d₀`, `conj r = -r`, and the passage of scaled
  unitaries to matrices over `ℤ[√d₀]` (`entry_norm_emb`, `cross_norm_emb`, `gram_emb`,
  `common_denominator_emb`, `descent_emb`, `embRational_of_embEntries`).
* `no_three_sqrtNegTwo`: for `d = 2 m`, `m` odd, three unitaries unbiased to the standard basis with
  every entry of `√d Hᵢ` in `ℚ(√-2)` are never pairwise mutually unbiased; `U10_sqrtNegTwo` is
  `m = 5`, `U10` on this class.
* `ne_mul_star_of_odd_valuation` (the law "e odd"): for a valuation `v` invariant under the
  involution, `v c` odd forces `X X* ≠ c` for every `X`.
* `no_pair_sqrtNegThree`: for `d = 2 m`, `m` odd, two matrices with every entry of `√d H` in
  `ℚ(√-3)` are never mutually unbiased (`2` is inert in `ℚ(√-3)`, `e = 1`, `v₂(d) = 1`: the law
  "e odd" at `2`, proved here by the 2-adic descent on `x² + 3 y² = d n²` in coordinates);
  `no_pair_sqrtNegThree_ten` is `d = 10`. Butson matrices over the sixth roots of unity lie in
  this class.

The same text as the module `MubSixMaximum.RamifiedParity` of the project for dimension six in
this package, with the namespace renamed and the instances at `d = 10` in place of `d = 6`;
nothing is imported from that project. No `decide`.
-/

namespace MubTenMaximum

open Matrix

/-! ### The ramified parity law, local form -/

/-- No three bases of the ramified parity type. -/
theorem parity_no_three {R : Type*} [CommRing R] [StarRing R]
    (ψ : R →+* DualNumber (ZMod 2)) (hψ : ∀ r, ψ (star r) = ψ r) (π k : R)
    (hπ : ψ π = DualNumber.eps) (hπ0 : IsLeftRegular π) (hk : (ψ k).fst = 1) {n : ℕ}
    (Ex Ey Ez Y1 Y2 Y3 : Matrix (Fin n) (Fin n) R)
    (hEx : ∀ a b, (ψ (Ex a b)).fst = 1) (hEy : ∀ a b, (ψ (Ey a b)).fst = 1)
    (hEz : ∀ a b, (ψ (Ez a b)).fst = 1) (hY1 : ∀ a b, (ψ (Y1 a b)).fst = 1)
    (hY2 : ∀ a b, (ψ (Y2 a b)).fst = 1) (hY3 : ∀ a b, (ψ (Y3 a b)).fst = 1)
    (hy : Ey * Eyᴴ = (π * star π * k) • (1 : Matrix (Fin n) (Fin n) R))
    (h1 : Exᴴ * Ey = π • Y1) (h2 : Eyᴴ * Ez = π • Y2) (h3 : Exᴴ * Ez = π • Y3) (a : Fin n) :
    False := by
  set κ : R := star π * k with hκdef
  have hκ : ψ κ = DualNumber.eps := by
    rw [hκdef, map_mul, hψ, hπ]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]
    · rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, hk, zero_mul, zero_add,
        one_mul]
  have hc : π * star π * k = π * κ := by
    rw [hκdef]
    ring
  have h1' : π • (Ey * Y2) = π • (κ • Ez) := by
    rw [smul_smul, ← hc, ← Matrix.mul_smul, ← h2, ← Matrix.mul_assoc, hy, Matrix.smul_mul,
      Matrix.one_mul]
  have h2' : π • (Y1 * Eyᴴ) = π • (κ • Exᴴ) := by
    rw [smul_smul, ← hc, ← Matrix.smul_mul, ← h1, Matrix.mul_assoc, hy, Matrix.mul_smul,
      Matrix.mul_one]
  have g1 : Ey * Y2 = κ • Ez := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun h1' i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this ⊢
    exact hπ0 this
  have g2 : Y1 * Eyᴴ = κ • Exᴴ := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun h2' i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this ⊢
    exact hπ0 this
  have hW := parity_two_step ψ hψ Ex Ey Ez Y1 Y2 κ hκ hEx hEy hEz hY1 hY2 g1 g2 a a
  have e3 : (π * κ) • (Exᴴ * Ez) = (π * π) • (Y1 * Y2) := by
    calc (π * κ) • (Exᴴ * Ez)
        = Exᴴ * ((π * κ) • 1) * Ez := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = Exᴴ * Ey * (Eyᴴ * Ez) := by
          rw [← hc, ← hy]
          simp only [Matrix.mul_assoc]
      _ = (π • Y1) * (π • Y2) := by rw [h1, h2]
      _ = (π * π) • (Y1 * Y2) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h3] at e3
  have e4 := congrFun (congrFun e3 a) a
  simp only [Matrix.smul_apply, smul_eq_mul] at e4
  have e5 : π * π * (κ * Y3 a a) = π * π * (Y1 * Y2) a a := by linear_combination e4
  have e6 : κ * Y3 a a = (Y1 * Y2) a a := (hπ0.mul hπ0) e5
  have e7 : (ψ (κ * Y3 a a)).snd = (ψ ((Y1 * Y2) a a)).snd := by rw [e6]
  rw [hW, TrivSqZeroExt.snd_zero, map_mul, hκ, DualNumber.snd_mul, DualNumber.fst_eps,
    DualNumber.snd_eps, hY3, zero_mul, zero_add, one_mul] at e7
  exact one_ne_zero e7

/-! ### The embedding of `ℤ[√d₀]` into `ℂ` and the bridge -/

/-- The embedding `ℤ[√d₀] → ℂ`, `√d₀ ↦ r`. -/
def emb {d0 : ℤ} {r : ℂ} (hr : r * r = d0) : Zsqrtd d0 →+* ℂ := Zsqrtd.lift ⟨r, hr⟩

theorem emb_apply {d0 : ℤ} {r : ℂ} (hr : r * r = d0) (z : Zsqrtd d0) :
    emb hr z = z.re + z.im * r := by
  simp [emb]

theorem emb_star {d0 : ℤ} {r : ℂ} (hr : r * r = d0) (hc : starRingEnd ℂ r = -r)
    (z : Zsqrtd d0) : emb hr (star z) = starRingEnd ℂ (emb hr z) := by
  rw [emb_apply, emb_apply, Zsqrtd.re_star, Zsqrtd.im_star, map_add, map_mul, hc, map_intCast,
    map_intCast]
  push_cast
  ring

theorem normSq_emb {d0 : ℤ} {r : ℂ} (hr : r * r = d0) (hc : starRingEnd ℂ r = -r)
    (z : Zsqrtd d0) : ((z.norm : ℤ) : ℝ) = Complex.normSq (emb hr z) := by
  have h : emb hr z * starRingEnd ℂ (emb hr z) = ((z.norm : ℤ) : ℂ) := by
    rw [← emb_star hr hc, ← map_mul, ← Zsqrtd.norm_eq_mul_conj, map_intCast]
  rw [Complex.mul_conj] at h
  exact_mod_cast h.symm

theorem emb_injective {d0 : ℤ} {r : ℂ} (hr : r * r = d0) (hc : starRingEnd ℂ r = -r)
    (hd0 : d0 < 0) : Function.Injective (emb hr) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h := normSq_emb hr hc z
  rw [hz, map_zero] at h
  exact (Zsqrtd.norm_eq_zero_iff hd0 z).1 (by exact_mod_cast h)

/-- Every entry of `√d H` lies in `ℚ(r)`: it is `emb z / q` with `z ∈ ℤ[√d₀]`, `q` positive. -/
def EmbEntries {d0 : ℤ} {r : ℂ} (hr : r * r = d0) {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) :
    Prop :=
  ∀ a b, ∃ z : Zsqrtd d0, ∃ q : ℕ, 0 < q ∧ (q : ℂ) * ((Real.sqrt d : ℂ) * H a b) = emb hr z

/-- The entries of `H` lie in `ℚ(r)` up to `1 / √d`, with an odd common denominator. -/
def EmbRational {d0 : ℤ} {r : ℂ} (hr : r * r = d0) {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) :
    Prop :=
  ∃ L : ℕ, Odd L ∧ ∃ E : Matrix (Fin d) (Fin d) (Zsqrtd d0),
    ∀ a b, emb hr (E a b) = (((L : ℝ) * Real.sqrt d : ℝ) : ℂ) * H a b

theorem common_denominator_emb {d0 : ℤ} {r : ℂ} (hr : r * r = d0) {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (h : EmbEntries hr H) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ E : Matrix (Fin d) (Fin d) (Zsqrtd d0),
      ∀ a b, emb hr (E a b) = (((Q : ℝ) * Real.sqrt d : ℝ) : ℂ) * H a b := by
  choose z q hq hz using h
  refine ⟨∏ p : Fin d × Fin d, q p.1 p.2, Finset.prod_pos fun p _ => hq p.1 p.2,
    Matrix.of fun a b => z a b * (((∏ p : Fin d × Fin d, q p.1 p.2) / q a b : ℕ) : Zsqrtd d0),
    fun a b => ?_⟩
  have hdvd : q a b ∣ ∏ p : Fin d × Fin d, q p.1 p.2 :=
    Finset.dvd_prod_of_mem (fun p : Fin d × Fin d => q p.1 p.2) (Finset.mem_univ (a, b))
  obtain ⟨c, hc⟩ := hdvd
  rw [Matrix.of_apply, hc, Nat.mul_div_cancel_left c (hq a b), map_mul, ← hz a b, map_natCast]
  push_cast
  ring

theorem entry_norm_emb {d0 : ℤ} {r : ℂ} (hr : r * r = d0) (hc : starRingEnd ℂ r = -r)
    {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ} {L : ℕ}
    {E : Matrix (Fin d) (Fin d) (Zsqrtd d0)}
    (hE : ∀ a b, emb hr (E a b) = (((L : ℝ) * Real.sqrt d : ℝ) : ℂ) * H a b)
    (o : Unbiased 1 H) (a b : Fin d) : (E a b).norm = (L : ℤ) ^ 2 := by
  have h1 := o a b
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h1
  have h2 := normSq_emb hr hc (E a b)
  rw [hE, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, h1,
    scale_mul_self] at h2
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_assoc, mul_inv_cancel₀ hd', mul_one] at h2
  exact_mod_cast h2

theorem cross_emb {d0 : ℤ} {r : ℂ} (hr : r * r = d0) (hc : starRingEnd ℂ r = -r) {d : ℕ}
    {H₁ H₂ : Matrix (Fin d) (Fin d) ℂ} {L₁ L₂ : ℕ} {E₁ E₂ : Matrix (Fin d) (Fin d) (Zsqrtd d0)}
    (hE₁ : ∀ a b, emb hr (E₁ a b) = (((L₁ : ℝ) * Real.sqrt d : ℝ) : ℂ) * H₁ a b)
    (hE₂ : ∀ a b, emb hr (E₂ a b) = (((L₂ : ℝ) * Real.sqrt d : ℝ) : ℂ) * H₂ a b) (a b : Fin d) :
    emb hr ((E₁ᴴ * E₂) a b) = (((L₁ : ℝ) * Real.sqrt d : ℝ) : ℂ) *
      (((L₂ : ℝ) * Real.sqrt d : ℝ) : ℂ) * (H₁ᴴ * H₂) a b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [emb_star hr hc, hE₁, hE₂, map_mul, Complex.conj_ofReal, starRingEnd_apply]
  ring

theorem cross_norm_emb {d0 : ℤ} {r : ℂ} (hr : r * r = d0) (hc : starRingEnd ℂ r = -r) {d : ℕ}
    (hd : 0 < d) {H₁ H₂ : Matrix (Fin d) (Fin d) ℂ} {L₁ L₂ : ℕ}
    {E₁ E₂ : Matrix (Fin d) (Fin d) (Zsqrtd d0)}
    (hE₁ : ∀ a b, emb hr (E₁ a b) = (((L₁ : ℝ) * Real.sqrt d : ℝ) : ℂ) * H₁ a b)
    (hE₂ : ∀ a b, emb hr (E₂ a b) = (((L₂ : ℝ) * Real.sqrt d : ℝ) : ℂ) * H₂ a b)
    (hb : Unbiased H₁ H₂) (a b : Fin d) :
    ((E₁ᴴ * E₂) a b).norm = (L₁ : ℤ) ^ 2 * (L₂ : ℤ) ^ 2 * d := by
  have h2 := normSq_emb hr hc ((E₁ᴴ * E₂) a b)
  rw [cross_emb hr hc hE₁ hE₂, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hb a b, scale_mul_self,
    scale_mul_self] at h2
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : (L₁ : ℝ) ^ 2 * d * ((L₂ : ℝ) ^ 2 * d) * (d : ℝ)⁻¹ = (L₁ : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * d := by
    field_simp
  rw [e] at h2
  exact_mod_cast h2

theorem gram_emb {d0 : ℤ} {r : ℂ} (hr : r * r = d0) (hc : starRingEnd ℂ r = -r)
    (hd0 : d0 < 0) {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (u : H ∈ unitaryGroup (Fin d) ℂ)
    {L : ℕ} {E : Matrix (Fin d) (Fin d) (Zsqrtd d0)}
    (hE : ∀ a b, emb hr (E a b) = (((L : ℝ) * Real.sqrt d : ℝ) : ℂ) * H a b) :
    E * Eᴴ = (((L : ℤ) ^ 2 * d : ℤ) : Zsqrtd d0) • (1 : Matrix (Fin d) (Fin d) (Zsqrtd d0)) := by
  have hH : H * Hᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 u
  have hs : (((L : ℝ) * Real.sqrt d : ℝ) : ℂ) * (((L : ℝ) * Real.sqrt d : ℝ) : ℂ) =
      (L : ℂ) ^ 2 * d := by
    have := scale_mul_self L d
    exact_mod_cast this
  refine Matrix.ext fun i j => emb_injective hr hc hd0 ?_
  have hij := congrFun (congrFun hH i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hij
  have key : ∑ x, emb hr (E i x) * emb hr (star (E j x)) =
      ((L : ℂ) ^ 2 * d) * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    rw [← hij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [emb_star hr hc, hE, hE, map_mul, Complex.conj_ofReal, starRingEnd_apply]
    linear_combination (H i x * star (H j x)) * hs
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, map_mul]
  rw [key]
  by_cases hij' : i = j
  · simp [hij', Matrix.one_apply]
  · simp [hij']

/-- Descent at `2`: an even common denominator halves when every element of norm `4 t` is
divisible by `2` (`hhalf`). -/
theorem descent_emb {d0 : ℤ} {r : ℂ} (hr : r * r = d0) (hc : starRingEnd ℂ r = -r) {d : ℕ}
    (hd : 0 < d) (hhalf : ∀ z : Zsqrtd d0, ∀ t : ℤ, z.norm = 4 * t → (2 : Zsqrtd d0) ∣ z)
    {H : Matrix (Fin d) (Fin d) ℂ} (o : Unbiased 1 H) :
    ∀ Q : ℕ, 0 < Q → ∀ E : Matrix (Fin d) (Fin d) (Zsqrtd d0),
      (∀ a b, emb hr (E a b) = (((Q : ℝ) * Real.sqrt d : ℝ) : ℂ) * H a b) →
        EmbRational hr H := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
    intro hQ E hE
    rcases Nat.even_or_odd Q with ⟨Q', hQ'⟩ | hodd
    · have hdiv : ∀ a b, (2 : Zsqrtd d0) ∣ E a b := by
        intro a b
        have hn := entry_norm_emb hr hc hd hE o a b
        rw [hQ'] at hn
        exact hhalf (E a b) ((Q' : ℤ) ^ 2) (by rw [hn]; push_cast; ring)
      choose E' hE' using hdiv
      refine ih Q' (by omega) (by omega) (Matrix.of E') fun a b => ?_
      have h1 := hE a b
      rw [hE' a b, hQ'] at h1
      simp only [map_mul, map_ofNat] at h1
      rw [Matrix.of_apply]
      push_cast at h1 ⊢
      linear_combination h1 / 2
    · exact ⟨Q, hodd, E, hE⟩

theorem embRational_of_embEntries {d0 : ℤ} {r : ℂ} (hr : r * r = d0)
    (hc : starRingEnd ℂ r = -r) {d : ℕ} (hd : 0 < d)
    (hhalf : ∀ z : Zsqrtd d0, ∀ t : ℤ, z.norm = 4 * t → (2 : Zsqrtd d0) ∣ z)
    {H : Matrix (Fin d) (Fin d) ℂ} (o : Unbiased 1 H) (h : EmbEntries hr H) :
    EmbRational hr H := by
  obtain ⟨Q, hQ, E, hE⟩ := common_denominator_emb hr h
  exact descent_emb hr hc hd hhalf o Q hQ E hE

/-! ### `ℚ(√-2)`: `2` ramified, `e = 2`, `f = 1` -/

/-- `√-2 ↦ i √2`. -/
noncomputable def r2 : ℂ := Complex.I * (Real.sqrt 2 : ℂ)

theorem r2_mul_self : r2 * r2 = ((-2 : ℤ) : ℂ) := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [r2]
  push_cast
  linear_combination (Complex.I * Complex.I) * h + 2 * Complex.I_mul_I

theorem conj_r2 : starRingEnd ℂ r2 = -r2 := by
  rw [r2, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem eps_mul_eps_negTwo :
    (DualNumber.eps : DualNumber (ZMod 2)) * DualNumber.eps = ((-2 : ℤ) : DualNumber (ZMod 2)) := by
  rw [DualNumber.eps_mul_eps]
  have h : ((-2 : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) 2).2 ⟨-1, by norm_num⟩
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_zero, TrivSqZeroExt.fst_intCast, h]
  · rw [TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_intCast]

/-- The parity character `ℤ[√-2] → 𝔽₂[ε]/(ε²)`, `a + b √-2 ↦ a + b ε`. -/
def psi2 : Zsqrtd (-2) →+* DualNumber (ZMod 2) :=
  Zsqrtd.lift ⟨DualNumber.eps, eps_mul_eps_negTwo⟩

theorem psi2_apply (z : Zsqrtd (-2)) :
    psi2 z = ((z.re : ℤ) : DualNumber (ZMod 2)) +
      ((z.im : ℤ) : DualNumber (ZMod 2)) * DualNumber.eps := by
  simp [psi2]

theorem psi2_fst (z : Zsqrtd (-2)) : (psi2 z).fst = ((z.re : ℤ) : ZMod 2) := by
  rw [psi2_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_intCast,
    TrivSqZeroExt.fst_intCast, DualNumber.fst_eps, mul_zero, add_zero]

theorem psi2_snd (z : Zsqrtd (-2)) : (psi2 z).snd = ((z.im : ℤ) : ZMod 2) := by
  rw [psi2_apply, TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.snd_intCast,
    TrivSqZeroExt.snd_intCast, TrivSqZeroExt.fst_intCast, DualNumber.snd_eps,
    DualNumber.fst_eps]
  ring

theorem psi2_star (z : Zsqrtd (-2)) : psi2 (star z) = psi2 z := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [psi2_fst, psi2_fst, Zsqrtd.re_star]
  · rw [psi2_snd, psi2_snd, Zsqrtd.im_star]
    push_cast
    exact ZMod.neg_eq_self_mod_two _

/-- `√-2`, the prime of `ℤ[√-2]` above `2`. -/
def pi2 : Zsqrtd (-2) := ⟨0, 1⟩

theorem psi2_pi2 : psi2 pi2 = DualNumber.eps := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [psi2_fst, DualNumber.fst_eps]
    simp [pi2]
  · rw [psi2_snd, DualNumber.snd_eps]
    simp [pi2]

theorem pi2_ne_zero : pi2 ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.im h
  simp [pi2] at this

theorem pi2_isLeftRegular : IsLeftRegular pi2 := by
  intro x y h
  have hinj := emb_injective r2_mul_self conj_r2 (by norm_num)
  apply hinj
  have h' := congrArg (emb r2_mul_self) h
  simp only [map_mul] at h'
  exact mul_left_cancel₀ ((map_ne_zero_iff _ hinj).2 pi2_ne_zero) h'

theorem pi2_mul_star : pi2 * star pi2 = 2 := by
  ext
  · simp [pi2]
  · simp [pi2]

theorem norm_negTwo (z : Zsqrtd (-2)) : z.norm = z.re * z.re + 2 * (z.im * z.im) := by
  rw [Zsqrtd.norm_def]
  ring

theorem odd_re_of_norm_odd {x y : ℤ} (h : Odd (x * x + 2 * (y * y))) : Odd x := by
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | hx
  · exfalso
    obtain ⟨c, hc⟩ := h
    have h' : 2 * (2 * (a * a) + y * y - c) = 1 := by linear_combination hc
    generalize 2 * (a * a) + y * y - c = A at h'
    omega
  · exact hx

theorem even_odd_of_norm {x y j : ℤ} (h : x * x + 2 * (y * y) = 2 * j) (hj : Odd j) :
    Even x ∧ Odd y := by
  obtain ⟨c, rfl⟩ := hj
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · refine ⟨⟨a, rfl⟩, ?_⟩
    rcases Int.even_or_odd y with ⟨b, rfl⟩ | hy
    · exfalso
      have h' : 4 * (a * a + 2 * (b * b) - c) = 2 := by linear_combination h
      generalize a * a + 2 * (b * b) - c = A at h'
      omega
    · exact hy
  · exfalso
    have h' : 2 * (2 * (a * a + a) + y * y - 2 * c) = 1 := by linear_combination h
    generalize 2 * (a * a + a) + y * y - 2 * c = A at h'
    omega

theorem even_even_of_norm_negTwo {x y t : ℤ} (h : x * x + 2 * (y * y) = 4 * t) :
    Even x ∧ Even y := by
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · refine ⟨⟨a, rfl⟩, ?_⟩
    rcases Int.even_or_odd y with hy | ⟨b, rfl⟩
    · exact hy
    · exfalso
      have h' : 4 * (a * a + 2 * (b * b + b) - t) = -2 := by linear_combination h
      generalize a * a + 2 * (b * b + b) - t = A at h'
      omega
  · exfalso
    have h' : 2 * (2 * (a * a + a) + y * y - 2 * t) = -1 := by linear_combination h
    generalize 2 * (a * a + a) + y * y - 2 * t = A at h'
    omega

theorem two_dvd_of_norm_negTwo (z : Zsqrtd (-2)) (t : ℤ) (h : z.norm = 4 * t) :
    (2 : Zsqrtd (-2)) ∣ z := by
  rw [norm_negTwo] at h
  have he := even_even_of_norm_negTwo h
  have h2 := (Zsqrtd.intCast_dvd 2 z).2 ⟨even_iff_two_dvd.mp he.1, even_iff_two_dvd.mp he.2⟩
  exact_mod_cast h2

theorem psi2_fst_of_norm_odd {z : Zsqrtd (-2)} (h : Odd z.norm) : (psi2 z).fst = 1 := by
  rw [psi2_fst]
  apply intCast_zmod_two_of_odd
  apply odd_re_of_norm_odd (y := z.im)
  rwa [norm_negTwo] at h

/-- An element of norm `2 j`, `j` odd, is `√-2` times an element of odd real part. -/
theorem exists_half_negTwo {X : Zsqrtd (-2)} {j : ℤ} (h : X.norm = 2 * j) (hj : Odd j) :
    ∃ Y : Zsqrtd (-2), pi2 * Y = X ∧ (psi2 Y).fst = 1 := by
  rw [norm_negTwo] at h
  obtain ⟨⟨s, hs⟩, ht⟩ := even_odd_of_norm h hj
  refine ⟨⟨X.im, -s⟩, ?_, ?_⟩
  · ext
    · simp only [pi2, Zsqrtd.re_mul]
      omega
    · simp only [pi2, Zsqrtd.im_mul]
      omega
  · rw [psi2_fst]
    exact intCast_zmod_two_of_odd ht

/-- The `ℚ(√-2)`-class of `U_d`, `d = 2 m`, `m` odd. -/
theorem no_three_sqrtNegTwo {m : ℕ} (hm : Odd m)
    (H₁ H₂ H₃ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (u₂ : H₂ ∈ unitaryGroup (Fin (2 * m)) ℂ)
    (o₁ : Unbiased 1 H₁) (o₂ : Unbiased 1 H₂) (o₃ : Unbiased 1 H₃)
    (q₁ : EmbEntries r2_mul_self H₁) (q₂ : EmbEntries r2_mul_self H₂)
    (q₃ : EmbEntries r2_mul_self H₃) :
    ¬ (Unbiased H₁ H₂ ∧ Unbiased H₁ H₃ ∧ Unbiased H₂ H₃) := by
  rintro ⟨b12, b13, b23⟩
  have hd : 0 < 2 * m := by
    have := hm.pos
    omega
  have hd0 : (-2 : ℤ) < 0 := by norm_num
  obtain ⟨L₁, hL₁, E₁, hE₁⟩ :=
    embRational_of_embEntries r2_mul_self conj_r2 hd two_dvd_of_norm_negTwo o₁ q₁
  obtain ⟨L₂, hL₂, E₂, hE₂⟩ :=
    embRational_of_embEntries r2_mul_self conj_r2 hd two_dvd_of_norm_negTwo o₂ q₂
  obtain ⟨L₃, hL₃, E₃, hE₃⟩ :=
    embRational_of_embEntries r2_mul_self conj_r2 hd two_dvd_of_norm_negTwo o₃ q₃
  have oL : ∀ L : ℕ, Odd L → Odd ((L : ℤ) ^ 2) := fun L hL => (Int.odd_coe_nat L |>.2 hL).pow
  have om : Odd (m : ℤ) := Int.odd_coe_nat m |>.2 hm
  have fst_of : ∀ {L : ℕ} {E : Matrix (Fin (2 * m)) (Fin (2 * m)) (Zsqrtd (-2))}
      {H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}, Odd L →
      (∀ a b, emb r2_mul_self (E a b) = (((L : ℝ) * Real.sqrt (2 * m : ℕ) : ℝ) : ℂ) * H a b) →
      Unbiased 1 H → ∀ a b, (psi2 (E a b)).fst = 1 := by
    intro L E H hL hE o a b
    apply psi2_fst_of_norm_odd
    rw [entry_norm_emb r2_mul_self conj_r2 hd hE o a b]
    exact oL L hL
  have cross_of : ∀ {L L' : ℕ} {E E' : Matrix (Fin (2 * m)) (Fin (2 * m)) (Zsqrtd (-2))}
      {H H' : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}, Odd L → Odd L' →
      (∀ a b, emb r2_mul_self (E a b) = (((L : ℝ) * Real.sqrt (2 * m : ℕ) : ℝ) : ℂ) * H a b) →
      (∀ a b, emb r2_mul_self (E' a b) =
        (((L' : ℝ) * Real.sqrt (2 * m : ℕ) : ℝ) : ℂ) * H' a b) →
      Unbiased H H' → ∃ Y : Matrix (Fin (2 * m)) (Fin (2 * m)) (Zsqrtd (-2)),
        Eᴴ * E' = pi2 • Y ∧ ∀ a b, (psi2 (Y a b)).fst = 1 := by
    intro L L' E E' H H' hL hL' hE hE' hb
    have hx : ∀ a b, ∃ Y : Zsqrtd (-2), pi2 * Y = (Eᴴ * E') a b ∧ (psi2 Y).fst = 1 := by
      intro a b
      refine exists_half_negTwo (j := (L : ℤ) ^ 2 * (L' : ℤ) ^ 2 * m) ?_
        (((oL L hL).mul (oL L' hL')).mul om)
      rw [cross_norm_emb r2_mul_self conj_r2 hd hE hE' hb a b]
      push_cast
      ring
    choose Y hY hYf using hx
    refine ⟨Matrix.of Y, Matrix.ext fun a b => ?_, hYf⟩
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hY]
  obtain ⟨Y1, h1, hY1⟩ := cross_of hL₁ hL₂ hE₁ hE₂ b12
  obtain ⟨Y2, h2, hY2⟩ := cross_of hL₂ hL₃ hE₂ hE₃ b23
  obtain ⟨Y3, h3, hY3⟩ := cross_of hL₁ hL₃ hE₁ hE₃ b13
  have hy : E₂ * E₂ᴴ = (pi2 * star pi2 * (((L₂ : ℤ) ^ 2 * m : ℤ) : Zsqrtd (-2))) •
      (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) (Zsqrtd (-2))) := by
    rw [gram_emb r2_mul_self conj_r2 hd0 u₂ hE₂, pi2_mul_star]
    congr 1
    push_cast
    ring
  have hk : (psi2 (((L₂ : ℤ) ^ 2 * m : ℤ) : Zsqrtd (-2))).fst = 1 := by
    rw [map_intCast, TrivSqZeroExt.fst_intCast]
    exact intCast_zmod_two_of_odd ((oL L₂ hL₂).mul om)
  exact parity_no_three psi2 psi2_star pi2 _ psi2_pi2 pi2_isLeftRegular hk E₁ E₂ E₃ Y1 Y2 Y3
    (fst_of hL₁ hE₁ o₁) (fst_of hL₂ hE₂ o₂) (fst_of hL₃ hE₃ o₃) hY1 hY2 hY3 hy h1 h2 h3 ⟨0, hd⟩

/-- The instance `m = 5`: `U10` on the `ℚ(√-2)`-class (all hypotheses of `U10` plus
`EmbEntries r2_mul_self Hᵢ`). -/
theorem U10_sqrtNegTwo (H₁ H₂ H₃ : Matrix (Fin 10) (Fin 10) ℂ)
    (_u₁ : H₁ ∈ unitaryGroup (Fin 10) ℂ) (u₂ : H₂ ∈ unitaryGroup (Fin 10) ℂ)
    (_u₃ : H₃ ∈ unitaryGroup (Fin 10) ℂ) (o₁ : Unbiased 1 H₁) (o₂ : Unbiased 1 H₂)
    (o₃ : Unbiased 1 H₃) (q₁ : EmbEntries r2_mul_self H₁) (q₂ : EmbEntries r2_mul_self H₂)
    (q₃ : EmbEntries r2_mul_self H₃) : ¬ (Unbiased H₁ H₂ ∧ Unbiased H₁ H₃ ∧ Unbiased H₂ H₃) :=
  no_three_sqrtNegTwo (m := 5) ⟨2, rfl⟩ H₁ H₂ H₃ u₂ o₁ o₂ o₃ q₁ q₂ q₃

/-! ### The law "e odd" and the inert place of `ℚ(√-3)` -/

/-- The law "e odd": for a valuation invariant under the involution, an element of odd value is
never of the form `X X*`. -/
theorem ne_mul_star_of_odd_valuation {R : Type*} [CommRing R] [StarRing R]
    (v : AddValuation R ℕ∞) (hv : ∀ x, v (star x) = v x) {c : R} {e : ℕ} (he : Odd e)
    (hc : v c = e) (X : R) : X * star X ≠ c := by
  intro hX
  have h := congrArg v hX
  rw [AddValuation.map_mul, hv, hc] at h
  cases hX' : v X with
  | top =>
    rw [hX'] at h
    simp at h
  | coe t =>
    rw [hX'] at h
    have h' : t + t = e := by exact_mod_cast h
    obtain ⟨s, rfl⟩ := he
    omega

/-- `√-3 ↦ i √3`. -/
noncomputable def s3 : ℂ := Complex.I * (Real.sqrt 3 : ℂ)

theorem s3_mul_self : s3 * s3 = -3 := by
  have h : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [s3]
  linear_combination (Complex.I * Complex.I) * h + 3 * Complex.I_mul_I

theorem conj_s3 : starRingEnd ℂ s3 = -s3 := by
  rw [s3, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- `w ∈ ℚ(√-3)`. -/
def InQ3 (w : ℂ) : Prop := ∃ x y : ℚ, w = x + y * s3

theorem inQ3_add {v w : ℂ} (hv : InQ3 v) (hw : InQ3 w) : InQ3 (v + w) := by
  obtain ⟨x, y, rfl⟩ := hv
  obtain ⟨x', y', rfl⟩ := hw
  exact ⟨x + x', y + y', by push_cast; ring⟩

theorem inQ3_mul {v w : ℂ} (hv : InQ3 v) (hw : InQ3 w) : InQ3 (v * w) := by
  obtain ⟨x, y, rfl⟩ := hv
  obtain ⟨x', y', rfl⟩ := hw
  refine ⟨x * x' - 3 * (y * y'), x * y' + y * x', ?_⟩
  push_cast
  linear_combination ((y : ℂ) * y') * s3_mul_self

theorem inQ3_conj {w : ℂ} (hw : InQ3 w) : InQ3 (starRingEnd ℂ w) := by
  obtain ⟨x, y, rfl⟩ := hw
  refine ⟨x, -y, ?_⟩
  rw [map_add, map_mul, map_ratCast, map_ratCast, conj_s3]
  push_cast
  ring

theorem normSq_of_inQ3 (x y : ℚ) :
    (Complex.normSq ((x : ℂ) + y * s3) : ℂ) = ((x ^ 2 + 3 * y ^ 2 : ℚ) : ℂ) := by
  rw [← Complex.mul_conj, map_add, map_mul, map_ratCast, map_ratCast, conj_s3]
  push_cast
  linear_combination (-(y : ℂ) ^ 2) * s3_mul_self

/-- The 2-adic descent: `x² + 3 y² = 2 m n²`, `m` odd, has no solution with `n > 0`. -/
theorem no_int_norm_three {m : ℕ} (hm : Odd m) :
    ∀ N : ℕ, 0 < N → ∀ X Y : ℤ, X ^ 2 + 3 * Y ^ 2 ≠ 2 * m * (N : ℤ) ^ 2 := by
  obtain ⟨s, rfl⟩ := hm
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN X Y h
    push_cast at h
    rcases Int.even_or_odd X with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases Int.even_or_odd Y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rcases Nat.even_or_odd N with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · refine ih c (by omega) (by omega) a b ?_
        push_cast at h ⊢
        have h4 : 4 * (a ^ 2 + 3 * b ^ 2) = 4 * (2 * (2 * (s : ℤ) + 1) * (c : ℤ) ^ 2) := by
          linear_combination h
        exact mul_left_cancel₀ (by norm_num) h4
      · exfalso
        push_cast at h
        have h' : 4 * (a ^ 2 + 3 * b ^ 2 - (2 * s + 1) * (2 * c ^ 2 + 2 * c) - s) = 2 := by
          linear_combination h
        generalize a ^ 2 + 3 * b ^ 2 - (2 * s + 1) * (2 * c ^ 2 + 2 * c) - s = A at h'
        omega
    · exfalso
      have h' : 2 * (2 * a ^ 2 + 6 * b ^ 2 + 6 * b + 1 - (2 * s + 1) * N ^ 2) = -1 := by
        linear_combination h
      generalize 2 * a ^ 2 + 6 * b ^ 2 + 6 * b + 1 - (2 * s + 1) * N ^ 2 = A at h'
      omega
    · exfalso
      have h' : 2 * (2 * a ^ 2 + 2 * a + 6 * b ^ 2 - (2 * s + 1) * N ^ 2) = -1 := by
        linear_combination h
      generalize 2 * a ^ 2 + 2 * a + 6 * b ^ 2 - (2 * s + 1) * N ^ 2 = A at h'
      omega
    · obtain ⟨p, hp⟩ := Int.even_mul_succ_self a
      obtain ⟨q, hq⟩ := Int.even_mul_succ_self b
      rcases Nat.even_or_odd N with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exfalso
        push_cast at h
        have h' : 8 * (p + 3 * q - (2 * s + 1) * c ^ 2) = -4 := by
          linear_combination h - 4 * hp - 12 * hq
        generalize p + 3 * q - (2 * s + 1) * c ^ 2 = A at h'
        omega
      · exfalso
        push_cast at h
        have h' : 4 * (a ^ 2 + a + 3 * b ^ 2 + 3 * b + 1 - (2 * s + 1) * (2 * c ^ 2 + 2 * c) -
            s) = 2 := by
          linear_combination h
        generalize a ^ 2 + a + 3 * b ^ 2 + 3 * b + 1 - (2 * s + 1) * (2 * c ^ 2 + 2 * c) - s = A
          at h'
        omega

theorem no_rat_norm_three {m : ℕ} (hm : Odd m) (x y : ℚ) : x ^ 2 + 3 * y ^ 2 ≠ 2 * m := by
  intro h
  have ex : (x.num : ℚ) = x * x.den := by
    have h0 := Rat.num_div_den x
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    rwa [div_eq_iff hd] at h0
  have ey : (y.num : ℚ) = y * y.den := by
    have h0 := Rat.num_div_den y
    have hd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    rwa [div_eq_iff hd] at h0
  have key : ((((x.num * y.den) ^ 2 + 3 * (y.num * x.den) ^ 2 : ℤ)) : ℚ) =
      ((2 * m * ((x.den * y.den : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [ex, ey]
    linear_combination ((x.den : ℚ) * y.den) ^ 2 * h
  exact no_int_norm_three hm _ (Nat.mul_pos x.den_pos y.den_pos) _ _ (by exact_mod_cast key)

/-- Every entry of `√d H` lies in `ℚ(√-3)`. -/
def Q3Entries {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ a b, InQ3 ((Real.sqrt d : ℂ) * H a b)

/-- The pair law at the inert place: for `d = 2 m`, `m` odd, no two matrices with entries of
`√d H` in `ℚ(√-3)` are mutually unbiased. -/
theorem no_pair_sqrtNegThree {m : ℕ} (hm : Odd m)
    (H₁ H₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (q₁ : Q3Entries H₁) (q₂ : Q3Entries H₂) :
    ¬ Unbiased H₁ H₂ := by
  intro hb
  have hd : 0 < 2 * m := by
    have := hm.pos
    omega
  set i : Fin (2 * m) := ⟨0, hd⟩
  set w : ℂ := ∑ c, starRingEnd ℂ ((Real.sqrt (2 * m : ℕ) : ℂ) * H₁ c i) *
    ((Real.sqrt (2 * m : ℕ) : ℂ) * H₂ c i) with hw
  have hin : InQ3 w := Finset.sum_induction _ InQ3 (fun _ _ hu hv => inQ3_add hu hv)
    ⟨0, 0, by simp⟩ fun c _ => inQ3_mul (inQ3_conj (q₁ c i)) (q₂ c i)
  have hs : (Real.sqrt (2 * m : ℕ) : ℂ) * (Real.sqrt (2 * m : ℕ) : ℂ) = ((2 * m : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hw' : w = ((2 * m : ℕ) : ℂ) * (H₁ᴴ * H₂) i i := by
    rw [hw, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, Complex.conj_ofReal, Matrix.conjTranspose_apply, starRingEnd_apply]
    linear_combination (star (H₁ c i) * H₂ c i) * hs
  have hd' : ((2 * m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn : Complex.normSq w = 2 * m := by
    rw [hw', Complex.normSq_mul, Complex.normSq_eq_norm_sq ((H₁ᴴ * H₂) i i), hb i i,
      ← Complex.ofReal_natCast, Complex.normSq_ofReal, mul_assoc, mul_inv_cancel₀ hd', mul_one]
    norm_num
  obtain ⟨x, y, hxy⟩ := hin
  have h3 : ((x ^ 2 + 3 * y ^ 2 : ℚ) : ℂ) = ((2 * m : ℚ) : ℂ) := by
    rw [← normSq_of_inQ3 x y, ← hxy, hn]
    norm_num
  exact no_rat_norm_three hm x y (by exact_mod_cast h3)

/-- `d = 10`: no two matrices with entries of `√10 H` in `ℚ(√-3)` are mutually unbiased. -/
theorem no_pair_sqrtNegThree_ten (H₁ H₂ : Matrix (Fin 10) (Fin 10) ℂ) (q₁ : Q3Entries H₁)
    (q₂ : Q3Entries H₂) : ¬ Unbiased H₁ H₂ :=
  no_pair_sqrtNegThree (m := 5) ⟨2, rfl⟩ H₁ H₂ q₁ q₂

end MubTenMaximum
