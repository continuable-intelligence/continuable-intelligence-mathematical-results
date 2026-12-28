import ZarembaSeven.LayerTwoGap

set_option autoImplicit false

namespace ZarembaSeven

open Finset Mat

attribute [local instance] fact_prime_seven_level

/-! Translations along the fibres of the reduction, and a rate below one on every layer.

The action of a product of matrices is the composite of the actions (`mobP_mul`), so a function
with one value at all images of every point is invariant under the quotient of two loop maps
(`invariant_quotient`).

The binomial lift `(1 + 7 ^ (i + 1) p) ^ 7 = 1 + 7 ^ (i + 2) (p + 7 c)` (`lift_seven_step`) gives
`(1 + 7 p) ^ (7 ^ i) = 1 + 7 ^ (i + 1) (p + 7 d)` in every commutative ring
(`pow_seven_pow_lift`), and through the polynomial ring the same identity for the endomorphisms
of `(ℤ / 7 ^ (a + 1)) ^ 2`. The quotient `g` of the first returns `[1, 4, 1, 2, 3, 2]` and
`[1, 5, 4, 3]` has `g ^ 8 = 1 + 7 A` (`mpow_ellipticQuotient`) with `A` congruent modulo `7` to
`Y = [[2, 6], [5, 5]]` (`ellipticTangent_residue`), and `Y` has no eigenvector over `F_7`
(`ellipticResidue_aniso`). So `g ^ (8 · 7 ^ (a - 1) · c)` acts on `(ℤ / 7 ^ (a + 1)) ^ 2` as
`1 + c 7 ^ a A` (`iterate_ellipticQuotient`); since `w` and `Y w` span `F_7 ^ 2`, the powers
of `g` carry every point to every point of its fibre under the reduction (`fibre_reach`).

Hence a function with one value at all images of every point is constant on every fibre
(`fibre_const_of_invariant`) and, with sum zero on every fibre, zero
(`eq_zero_of_fibre_const`). By the defect identity every nonzero function of sum zero on
every fibre loses norm under the walk of the first returns (`fibre_walk_sq_lt`), and by
compactness of the unit sphere of these functions every layer has a rate below one at the steps
one and two (`exists_fibreGap_one`, `exists_fibreGap_two`), and so has every level
(`exists_zeroSumGap_two`). -/

section Composite

/-- The adjugate of a matrix. -/
def adjM (M : Mat) : Mat := ⟨M.s, -M.b, -M.a, M.q⟩

theorem det_adjM (M : Mat) : det (adjM M) = det M := by
  simp only [det, adjM]
  ring

theorem mul_adjM (M : Mat) : mul M (adjM M) = ⟨det M, 0, 0, det M⟩ := by
  ext <;> simp only [Mat.mul, adjM, det] <;> ring

theorem matVec_mul {N : ℕ} (X Y : Mat) (v : ZMod N × ZMod N) :
    matVec (mul X Y) v = matVec X (matVec Y v) := by
  refine Prod.ext ?_ ?_ <;> simp only [matVec, Mat.mul] <;> push_cast <;> ring

/-- The action of a product is the composite of the actions. -/
theorem mobP_mul (a : ℕ) (ha : 1 ≤ a) (X Y : Mat) (hY : ((det Y : ℤ) : ZMod 7) ≠ 0)
    (x : PLine a) : mobP a (mul X Y) x = mobP a X (mobP a Y x) := by
  have hp := isPrim_matVec a ha Y hY _ (isPrim_repP a ha x)
  obtain ⟨c, hc, e⟩ := repP_lineP a ha _ hp
  change lineP a (matVec (mul X Y) (repP a x)) =
    lineP a (matVec X (repP a (lineP a (matVec Y (repP a x)))))
  rw [e, matVec_smul, lineP_smul a ha c hc, matVec_mul]

/-- A scalar matrix with a unit entry acts as the identity. -/
theorem mobP_scalar (a : ℕ) (ha : 1 ≤ a) (d : ℤ) (hd : ((d : ℤ) : ZMod 7) ≠ 0) (x : PLine a) :
    mobP a ⟨d, 0, 0, d⟩ x = x := by
  have hd' : redSeven a ((d : ℤ) : ZMod (7 ^ a)) ≠ 0 := by
    rw [redSeven_intCast a ha]
    exact hd
  have e : matVec (⟨d, 0, 0, d⟩ : Mat) (repP a x) =
      (((d : ℤ) : ZMod (7 ^ a)) * (repP a x).1, ((d : ℤ) : ZMod (7 ^ a)) * (repP a x).2) := by
    refine Prod.ext ?_ ?_ <;> simp only [matVec] <;> push_cast <;> ring
  unfold mobP
  rw [e, lineP_smul a ha _ hd', lineP_repP a ha]

/-- A function with one value at all images of every point is invariant under the quotient of
two loop maps. -/
theorem invariant_quotient (a : ℕ) (ha : 1 ≤ a) (Λ : List (List ℕ)) (l₀ l₁ : List ℕ)
    (h₀ : l₀ ∈ Λ) (h₁ : l₁ ∈ Λ) (F : PLine a → ℝ)
    (hinv : ∀ x, ∀ σ ∈ loopMapsP a Λ, ∀ τ ∈ loopMapsP a Λ, F (σ x) = F (τ x)) (y : PLine a) :
    F (mobP a (mul (mat l₁) (adjM (mat l₀))) y) = F y := by
  have hd := det_mat_seven l₀
  have hadj : ((det (adjM (mat l₀)) : ℤ) : ZMod 7) ≠ 0 := by
    rw [det_adjM]
    exact hd
  have e0 : mobP a (mat l₀) (mobP a (adjM (mat l₀)) y) = y := by
    rw [← mobP_mul a ha _ _ hadj, mul_adjM, mobP_scalar a ha _ hd]
  have hσ : mobP a (mat l₀) ∈ loopMapsP a Λ := List.mem_map.mpr ⟨l₀, h₀, rfl⟩
  have hτ : mobP a (mat l₁) ∈ loopMapsP a Λ := List.mem_map.mpr ⟨l₁, h₁, rfl⟩
  have h := hinv (mobP a (adjM (mat l₀)) y) _ hτ _ hσ
  rw [e0] at h
  rw [mobP_mul a ha _ _ hadj]
  exact h

/-- The iterates of the action on the line of a vector with a unit coordinate. -/
theorem iterate_mobP_lineP (a : ℕ) (ha : 1 ≤ a) (M : Mat) (hM : ((det M : ℤ) : ZMod 7) ≠ 0)
    (m : ℕ) (v : ZMod (7 ^ a) × ZMod (7 ^ a)) (hv : IsPrim a v) :
    (mobP a M)^[m] (lineP a v) = lineP a ((matVec M)^[m] v) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← lineP_matVec a ha M v hv,
      ih _ (isPrim_matVec a ha M hM v hv)]

end Composite

section Lifting

/-- The correction term of the binomial lift. -/
def sevenLiftTerm {S : Type*} [CommRing S] (i : ℕ) (p : S) : S :=
  3 * 7 ^ i * p ^ 2 + 5 * 7 ^ (2 * i + 1) * p ^ 3 + 5 * 7 ^ (3 * i + 2) * p ^ 4 +
    3 * 7 ^ (4 * i + 3) * p ^ 5 + 7 ^ (5 * i + 4) * p ^ 6 + 7 ^ (6 * i + 4) * p ^ 7

/-- One step of the binomial lift. -/
theorem lift_seven_step {S : Type*} [CommRing S] (p : S) (i : ℕ) :
    (1 + 7 ^ (i + 1) * p) ^ 7 = 1 + 7 ^ (i + 2) * (p + 7 * sevenLiftTerm i p) := by
  unfold sevenLiftTerm
  ring

/-- The `7 ^ i`-th power of `1 + 7 p` is `1 + 7 ^ (i + 1) (p + 7 d)`. -/
theorem pow_seven_pow_lift {S : Type*} [CommRing S] (p : S) (i : ℕ) :
    ∃ d : S, (1 + 7 * p) ^ (7 ^ i) = 1 + 7 ^ (i + 1) * (p + 7 * d) := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + sevenLiftTerm i (p + 7 * d), ?_⟩
    rw [pow_succ 7 i, pow_mul, hd, lift_seven_step]
    ring

/-- The linear map of a matrix on `(ℤ / N) ^ 2`. -/
def linM (N : ℕ) (M : Mat) : Module.End (ZMod N) (ZMod N × ZMod N) where
  toFun := matVec M
  map_add' v w := by
    refine Prod.ext ?_ ?_ <;> simp only [matVec, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c v := by
    refine Prod.ext ?_ ?_ <;>
      simp only [matVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

theorem linM_apply (N : ℕ) (M : Mat) (v : ZMod N × ZMod N) : linM N M v = matVec M v := rfl

theorem linM_mul (N : ℕ) (X Y : Mat) : linM N (mul X Y) = linM N X * linM N Y :=
  LinearMap.ext fun v => matVec_mul X Y v

/-- The powers of a matrix. -/
def mpow (X : Mat) : ℕ → Mat
  | 0 => ⟨1, 0, 0, 1⟩
  | n + 1 => mul X (mpow X n)

theorem linM_mpow (N : ℕ) (X : Mat) (n : ℕ) : linM N (mpow X n) = linM N X ^ n := by
  induction n with
  | zero =>
    refine LinearMap.ext fun v => ?_
    rw [pow_zero, Module.End.one_apply, linM_apply]
    refine Prod.ext ?_ ?_ <;> simp [mpow, matVec]
  | succ n ih => rw [mpow, linM_mul, ih, pow_succ']

/-- The quotient of the first returns `[1, 4, 1, 2, 3, 2]` and `[1, 5, 4, 3]`. -/
def ellipticQuotient : Mat := mul (mat [1, 4, 1, 2, 3, 2]) (adjM (mat [1, 5, 4, 3]))

/-- The matrix `A` with `g ^ 8 = 1 + 7 A`. -/
def ellipticTangent : Mat :=
  ⟨96574998816, -115208950032, 79667589888, -95039290656⟩

/-- The residue `Y` of `A` modulo `7`. -/
def ellipticResidue : Mat := ⟨2, 6, 5, 5⟩

/-- Checked by `decide` on this one matrix. -/
theorem det_ellipticQuotient : det ellipticQuotient = 1 := by decide +kernel

/-- `g ^ 8 = 1 + 7 A`, checked by `decide` on this one matrix. -/
theorem mpow_ellipticQuotient : mpow ellipticQuotient 8 =
    ⟨1 + 7 * ellipticTangent.q, 7 * ellipticTangent.b, 7 * ellipticTangent.a,
      1 + 7 * ellipticTangent.s⟩ := by
  ext <;> decide +kernel

/-- `A` is congruent to `Y` modulo `7`, checked by `decide` on these two matrices. -/
theorem ellipticTangent_residue :
    ((ellipticTangent.q : ℤ) : ZMod 7) = ((ellipticResidue.q : ℤ) : ZMod 7) ∧
    ((ellipticTangent.b : ℤ) : ZMod 7) = ((ellipticResidue.b : ℤ) : ZMod 7) ∧
    ((ellipticTangent.a : ℤ) : ZMod 7) = ((ellipticResidue.a : ℤ) : ZMod 7) ∧
    ((ellipticTangent.s : ℤ) : ZMod 7) = ((ellipticResidue.s : ℤ) : ZMod 7) := by
  decide +kernel

/-- `Y` has no eigenvector over `F_7`, checked by `decide` on this one matrix. -/
theorem ellipticResidue_aniso : ∀ v : ZMod 7 × ZMod 7, v ≠ 0 →
    v.1 * (matVec ellipticResidue v).2 - v.2 * (matVec ellipticResidue v).1 ≠ 0 := by
  decide +kernel

/-- The two words are first returns, checked by `decide` on this one list. -/
theorem mem_firstReturnsSix_pair :
    [1, 5, 4, 3] ∈ firstReturnsSix ∧ [1, 4, 1, 2, 3, 2] ∈ firstReturnsSix := by
  decide +kernel

theorem seven_pow_succ_zero (a : ℕ) : (7 : ZMod (7 ^ (a + 1))) ^ (a + 1) = 0 := by
  exact_mod_cast ZMod.natCast_self (7 ^ (a + 1))

theorem seven_pow_sq_zero (a : ℕ) (ha : 1 ≤ a) : (7 : ZMod (7 ^ (a + 1))) ^ a * 7 ^ a = 0 := by
  have e : (7 : ZMod (7 ^ (a + 1))) ^ a * 7 ^ a = 7 ^ (a + 1) * 7 ^ (a - 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [e, seven_pow_succ_zero, zero_mul]

theorem end_natCast_apply (N n : ℕ) (x : ZMod N × ZMod N) :
    ((n : ℕ) : Module.End (ZMod N) (ZMod N × ZMod N)) x =
      ((n : ZMod N) * x.1, (n : ZMod N) * x.2) := by
  rw [Module.End.natCast_apply, nsmul_eq_mul]
  rfl

theorem end_seven_pow_apply (N k : ℕ) (x : ZMod N × ZMod N) :
    ((7 : Module.End (ZMod N) (ZMod N × ZMod N)) ^ k) x =
      ((7 : ZMod N) ^ k * x.1, (7 : ZMod N) ^ k * x.2) := by
  have e : (7 : Module.End (ZMod N) (ZMod N × ZMod N)) ^ k =
      ((7 ^ k : ℕ) : Module.End (ZMod N) (ZMod N × ZMod N)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [e, end_natCast_apply, Nat.cast_pow, Nat.cast_ofNat]

theorem end_seven_apply (N : ℕ) (x : ZMod N × ZMod N) :
    (7 : Module.End (ZMod N) (ZMod N × ZMod N)) x = ((7 : ZMod N) * x.1, (7 : ZMod N) * x.2) := by
  have h := end_seven_pow_apply N 1 x
  rw [pow_one, pow_one] at h
  exact h

/-- The power `g ^ (8 · 7 ^ (a - 1))` acts on `(ℤ / 7 ^ (a + 1)) ^ 2` as `1 + 7 ^ a A`. -/
theorem layer_ellipticQuotient (a : ℕ) (ha : 1 ≤ a)
    (v : ZMod (7 ^ (a + 1)) × ZMod (7 ^ (a + 1))) :
    (matVec ellipticQuotient)^[8 * 7 ^ (a - 1)] v =
      (v.1 + 7 ^ a * (matVec ellipticTangent v).1, v.2 + 7 ^ a * (matVec ellipticTangent v).2) := by
  have h8 : linM (7 ^ (a + 1)) ellipticQuotient ^ 8 =
      1 + 7 * linM (7 ^ (a + 1)) ellipticTangent := by
    rw [← linM_mpow, mpow_ellipticQuotient]
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply, end_seven_apply,
      linM_apply, linM_apply]
    refine Prod.ext ?_ ?_ <;> simp only [matVec, Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  have h0 : (7 : Module.End (ZMod (7 ^ (a + 1))) (ZMod (7 ^ (a + 1)) × ZMod (7 ^ (a + 1)))) ^
      (a + 1) = 0 := by
    refine LinearMap.ext fun w => ?_
    rw [end_seven_pow_apply, seven_pow_succ_zero, zero_mul, zero_mul, LinearMap.zero_apply]
    try rfl
  have hpow : linM (7 ^ (a + 1)) ellipticQuotient ^ (8 * 7 ^ (a - 1)) =
      1 + 7 ^ a * linM (7 ^ (a + 1)) ellipticTangent := by
    rw [pow_mul, h8]
    obtain ⟨d, hd⟩ := pow_seven_pow_lift (Polynomial.X : Polynomial ℤ) (a - 1)
    have hm := congrArg (Polynomial.aeval (linM (7 ^ (a + 1)) ellipticTangent)) hd
    simp only [map_pow, map_add, map_one, map_mul, Polynomial.aeval_X, map_ofNat] at hm
    rw [hm, show a - 1 + 1 = a by omega, mul_add, ← _root_.mul_assoc, ← pow_succ, h0, zero_mul,
      add_zero]
  have hv := Module.End.pow_apply (linM (7 ^ (a + 1)) ellipticQuotient) (8 * 7 ^ (a - 1)) v
  rw [hpow] at hv
  change (⇑(linM (7 ^ (a + 1)) ellipticQuotient))^[8 * 7 ^ (a - 1)] v = _
  rw [← hv, LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply,
    end_seven_pow_apply, linM_apply]
  try rfl

/-- The power `g ^ (8 · 7 ^ (a - 1) · c)` acts on `(ℤ / 7 ^ (a + 1)) ^ 2` as `1 + c 7 ^ a A`. -/
theorem iterate_ellipticQuotient (a : ℕ) (ha : 1 ≤ a) (c : ℕ)
    (w : ZMod (7 ^ (a + 1)) × ZMod (7 ^ (a + 1))) :
    (matVec ellipticQuotient)^[8 * 7 ^ (a - 1) * c] w =
      (w.1 + 7 ^ a * (c : ZMod (7 ^ (a + 1))) * (matVec ellipticTangent w).1,
        w.2 + 7 ^ a * (c : ZMod (7 ^ (a + 1))) * (matVec ellipticTangent w).2) := by
  rw [Function.iterate_mul]
  have h2 := seven_pow_sq_zero a ha
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Function.iterate_succ_apply', ih, layer_ellipticQuotient a ha]
    refine Prod.ext ?_ ?_ <;> simp only [matVec] <;> push_cast
    · linear_combination ((c : ZMod (7 ^ (a + 1))) *
        ((ellipticTangent.q : ZMod (7 ^ (a + 1))) *
            ((ellipticTangent.q : ZMod (7 ^ (a + 1))) * w.1 +
              (ellipticTangent.b : ZMod (7 ^ (a + 1))) * w.2) +
          (ellipticTangent.b : ZMod (7 ^ (a + 1))) *
            ((ellipticTangent.a : ZMod (7 ^ (a + 1))) * w.1 +
              (ellipticTangent.s : ZMod (7 ^ (a + 1))) * w.2))) * h2
    · linear_combination ((c : ZMod (7 ^ (a + 1))) *
        ((ellipticTangent.a : ZMod (7 ^ (a + 1))) *
            ((ellipticTangent.q : ZMod (7 ^ (a + 1))) * w.1 +
              (ellipticTangent.b : ZMod (7 ^ (a + 1))) * w.2) +
          (ellipticTangent.s : ZMod (7 ^ (a + 1))) *
            ((ellipticTangent.a : ZMod (7 ^ (a + 1))) * w.1 +
              (ellipticTangent.s : ZMod (7 ^ (a + 1))) * w.2))) * h2

end Lifting

section Fibres

theorem det_ellipticQuotient_seven : ((det ellipticQuotient : ℤ) : ZMod 7) ≠ 0 := by
  rw [det_ellipticQuotient, Int.cast_one]
  exact one_ne_zero

/-- A function with one value at all images of every point is invariant under every power of the
quotient. -/
theorem invariant_ellipticQuotient (a : ℕ) (ha : 1 ≤ a) (F : PLine a → ℝ)
    (hinv : ∀ x, ∀ σ ∈ loopMapsP a firstReturnsSix, ∀ τ ∈ loopMapsP a firstReturnsSix,
      F (σ x) = F (τ x)) (m : ℕ) (y : PLine a) :
    F ((mobP a ellipticQuotient)^[m] y) = F y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (invariant_quotient a ha firstReturnsSix [1, 5, 4, 3] [1, 4, 1, 2, 3, 2]
      mem_firstReturnsSix_pair.1 mem_firstReturnsSix_pair.2 F hinv _).trans ih

theorem redSeven_add (a : ℕ) (ha : 1 ≤ a) (z w : ZMod (7 ^ a)) :
    redSeven a (z + w) = redSeven a z + redSeven a w := by
  simp only [redSeven_eq a ha, map_add]

theorem redSeven_matVec_fst (a : ℕ) (ha : 1 ≤ a) (M : Mat) (v : ZMod (7 ^ a) × ZMod (7 ^ a)) :
    redSeven a (matVec M v).1 = (matVec M (redSeven a v.1, redSeven a v.2)).1 := by
  simp only [redSeven_eq a ha, matVec, map_add, map_mul, map_intCast]

theorem redSeven_matVec_snd (a : ℕ) (ha : 1 ≤ a) (M : Mat) (v : ZMod (7 ^ a) × ZMod (7 ^ a)) :
    redSeven a (matVec M v).2 = (matVec M (redSeven a v.1, redSeven a v.2)).2 := by
  simp only [redSeven_eq a ha, matVec, map_add, map_mul, map_intCast]

theorem matVec_tangent_residue (v : ZMod 7 × ZMod 7) :
    matVec ellipticTangent v = matVec ellipticResidue v := by
  obtain ⟨h1, h2, h3, h4⟩ := ellipticTangent_residue
  simp only [matVec, h1, h2, h3, h4]

/-- The kernel of the reduction `ℤ / 7 ^ (a + 1) → ℤ / 7 ^ a` is `7 ^ a (ℤ / 7 ^ (a + 1))`. -/
theorem ker_redZ (a : ℕ) (z : ZMod (7 ^ (a + 1))) (hz : redZ a z = 0) :
    ∃ k : ZMod (7 ^ (a + 1)), z = 7 ^ a * k := by
  rw [redZ, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨k, hk⟩ := hz
  refine ⟨(k : ZMod (7 ^ (a + 1))), ?_⟩
  rw [← ZMod.natCast_zmod_val z, hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Two elements with one residue modulo `7` have one product with `7 ^ a`. -/
theorem seven_pow_mul_eq (a : ℕ) (z z' : ZMod (7 ^ (a + 1)))
    (h : redSeven (a + 1) z = redSeven (a + 1) z') : 7 ^ a * z = 7 ^ a * z' := by
  have h0 : redSeven (a + 1) (z - z') = 0 := by
    have e := redSeven_add (a + 1) (by omega) (z - z') z'
    rw [sub_add_cancel, h] at e
    linear_combination -e
  unfold redSeven at h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have e : z - z' = 7 * (k : ZMod (7 ^ (a + 1))) := by
    rw [← ZMod.natCast_zmod_val (z - z'), hk, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination (7 : ZMod (7 ^ (a + 1))) ^ a * e +
    (k : ZMod (7 ^ (a + 1))) * seven_pow_succ_zero a

theorem exists_lift_unit (a : ℕ) (ha : 1 ≤ a) (c : ZMod (7 ^ a)) (hc : redSeven a c ≠ 0) :
    ∃ u : ZMod (7 ^ (a + 1)), redZ a u = c ∧ redSeven (a + 1) u ≠ 0 := by
  have e1 : redZ a ((c.val : ℕ) : ZMod (7 ^ (a + 1))) = c := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨_, e1, ?_⟩
  rw [← redSeven_redZ a ha, e1]
  exact hc

/-- Two points of one fibre of the reduction are the lines of `W` and `W + 7 ^ a U`. -/
theorem fibre_point (a : ℕ) (ha : 1 ≤ a) (x x' : PLine (a + 1)) (h : redP a x = redP a x') :
    ∃ W U : ZMod (7 ^ (a + 1)) × ZMod (7 ^ (a + 1)), IsPrim (a + 1) W ∧
      lineP (a + 1) W = x ∧ lineP (a + 1) (W.1 + 7 ^ a * U.1, W.2 + 7 ^ a * U.2) = x' := by
  have ha1 : 1 ≤ a + 1 := by omega
  obtain ⟨c₁, hc₁, e₁⟩ := repP_lineP a ha (redV a (repP (a + 1) x))
    (isPrim_redV a ha _ (isPrim_repP (a + 1) ha1 x))
  obtain ⟨c₂, hc₂, e₂⟩ := repP_lineP a ha (redV a (repP (a + 1) x'))
    (isPrim_redV a ha _ (isPrim_repP (a + 1) ha1 x'))
  have e : (c₁ * (redV a (repP (a + 1) x)).1, c₁ * (redV a (repP (a + 1) x)).2) =
      (c₂ * (redV a (repP (a + 1) x')).1, c₂ * (redV a (repP (a + 1) x')).2) := by
    rw [← e₁, ← e₂]
    exact congrArg (repP a) h
  simp only [redV, Prod.mk.injEq] at e
  obtain ⟨ea, eb⟩ := e
  obtain ⟨u₁, hr₁, hu₁⟩ := exists_lift_unit a ha c₁ hc₁
  obtain ⟨u₂, hr₂, hu₂⟩ := exists_lift_unit a ha c₂ hc₂
  have h1 : redZ a (u₁ * (repP (a + 1) x).1 - u₂ * (repP (a + 1) x').1) = 0 := by
    rw [map_sub, map_mul, map_mul, hr₁, hr₂, ea, sub_self]
  have h2 : redZ a (u₁ * (repP (a + 1) x).2 - u₂ * (repP (a + 1) x').2) = 0 := by
    rw [map_sub, map_mul, map_mul, hr₁, hr₂, eb, sub_self]
  obtain ⟨k₁, hk₁⟩ := ker_redZ a _ h1
  obtain ⟨k₂, hk₂⟩ := ker_redZ a _ h2
  refine ⟨(u₁ * (repP (a + 1) x).1, u₁ * (repP (a + 1) x).2), (-k₁, -k₂), ?_, ?_, ?_⟩
  · unfold IsPrim
    simp only [redSeven_mul (a + 1) ha1]
    rcases isPrim_repP (a + 1) ha1 x with hp | hp
    · exact Or.inl (mul_ne_zero hu₁ hp)
    · exact Or.inr (mul_ne_zero hu₁ hp)
  · rw [lineP_smul (a + 1) ha1 u₁ hu₁, lineP_repP (a + 1) ha1]
  · have e3 : (u₁ * (repP (a + 1) x).1 + 7 ^ a * -k₁, u₁ * (repP (a + 1) x).2 + 7 ^ a * -k₂) =
        (u₂ * (repP (a + 1) x').1, u₂ * (repP (a + 1) x').2) := by
      refine Prod.ext ?_ ?_
      · linear_combination hk₁
      · linear_combination hk₂
    change lineP (a + 1) (u₁ * (repP (a + 1) x).1 + 7 ^ a * -k₁,
      u₁ * (repP (a + 1) x).2 + 7 ^ a * -k₂) = x'
    rw [e3, lineP_smul (a + 1) ha1 u₂ hu₂, lineP_repP (a + 1) ha1]

/-- Cramer's rule on `F_7 ^ 2`. -/
theorem cramer_two (v1 v2 p q u1 u2 : ZMod 7) (hD : v1 * q - v2 * p ≠ 0) :
    ∃ e c : ZMod 7, e * v1 + c * p = u1 ∧ e * v2 + c * q = u2 := by
  refine ⟨(u1 * q - u2 * p) / (v1 * q - v2 * p), (v1 * u2 - v2 * u1) / (v1 * q - v2 * p), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
    ring

/-- The powers of the quotient carry every point to every point of its fibre under the
reduction. -/
theorem fibre_reach (a : ℕ) (ha : 1 ≤ a) (x x' : PLine (a + 1)) (h : redP a x = redP a x') :
    ∃ m : ℕ, (mobP (a + 1) ellipticQuotient)^[m] x = x' := by
  obtain ⟨W, U, hW, hx, hx'⟩ := fibre_point a ha x x' h
  have ha1 : 1 ≤ a + 1 := by omega
  have hWb : (redSeven (a + 1) W.1, redSeven (a + 1) W.2) ≠ 0 := by
    intro h0
    rcases hW with hp | hp
    · exact hp (congrArg Prod.fst h0)
    · exact hp (congrArg Prod.snd h0)
  obtain ⟨e, c, he1, he2⟩ := cramer_two (redSeven (a + 1) W.1) (redSeven (a + 1) W.2)
    (matVec ellipticResidue (redSeven (a + 1) W.1, redSeven (a + 1) W.2)).1
    (matVec ellipticResidue (redSeven (a + 1) W.1, redSeven (a + 1) W.2)).2
    (redSeven (a + 1) U.1) (redSeven (a + 1) U.2) (ellipticResidue_aniso _ hWb)
  have he' : redSeven (a + 1) ((e.val : ℕ) : ZMod (7 ^ (a + 1))) = e := by
    rw [redSeven_natCast (a + 1) ha1, ZMod.natCast_zmod_val]
  have hc' : redSeven (a + 1) ((c.val : ℕ) : ZMod (7 ^ (a + 1))) = c := by
    rw [redSeven_natCast (a + 1) ha1, ZMod.natCast_zmod_val]
  have hA := matVec_tangent_residue (redSeven (a + 1) W.1, redSeven (a + 1) W.2)
  have k1 : (7 : ZMod (7 ^ (a + 1))) ^ a * (((e.val : ℕ) : ZMod (7 ^ (a + 1))) * W.1 +
      ((c.val : ℕ) : ZMod (7 ^ (a + 1))) * (matVec ellipticTangent W).1) = 7 ^ a * U.1 := by
    refine seven_pow_mul_eq a _ _ ?_
    rw [redSeven_add (a + 1) ha1, redSeven_mul (a + 1) ha1, redSeven_mul (a + 1) ha1, he', hc',
      redSeven_matVec_fst (a + 1) ha1, hA]
    exact he1
  have k2 : (7 : ZMod (7 ^ (a + 1))) ^ a * (((e.val : ℕ) : ZMod (7 ^ (a + 1))) * W.2 +
      ((c.val : ℕ) : ZMod (7 ^ (a + 1))) * (matVec ellipticTangent W).2) = 7 ^ a * U.2 := by
    refine seven_pow_mul_eq a _ _ ?_
    rw [redSeven_add (a + 1) ha1, redSeven_mul (a + 1) ha1, redSeven_mul (a + 1) ha1, he', hc',
      redSeven_matVec_snd (a + 1) ha1, hA]
    exact he2
  have hs : redSeven (a + 1) (1 + 7 ^ a * ((e.val : ℕ) : ZMod (7 ^ (a + 1)))) ≠ 0 := by
    have h7 : (7 : ZMod 7) = 0 := by decide
    rw [redSeven_eq (a + 1) ha1, map_add, map_one, map_mul, map_pow, map_ofNat, h7,
      zero_pow (by omega : a ≠ 0), zero_mul, add_zero]
    exact one_ne_zero
  have h2 := seven_pow_sq_zero a ha
  refine ⟨8 * 7 ^ (a - 1) * c.val, ?_⟩
  rw [← hx, iterate_mobP_lineP (a + 1) ha1 ellipticQuotient det_ellipticQuotient_seven _ W hW,
    iterate_ellipticQuotient a ha c.val W, ← hx']
  refine (lineP_smul (a + 1) ha1 _ hs _).symm.trans ?_
  congr 1
  refine Prod.ext ?_ ?_
  · linear_combination k1 + (((e.val : ℕ) : ZMod (7 ^ (a + 1))) *
      ((c.val : ℕ) : ZMod (7 ^ (a + 1))) * (matVec ellipticTangent W).1) * h2
  · linear_combination k2 + (((e.val : ℕ) : ZMod (7 ^ (a + 1))) *
      ((c.val : ℕ) : ZMod (7 ^ (a + 1))) * (matVec ellipticTangent W).2) * h2

/-- A function with one value at all images of every point is constant on every fibre of the
reduction. -/
theorem fibre_const_of_invariant (a : ℕ) (ha : 1 ≤ a) (F : PLine (a + 1) → ℝ)
    (hinv : ∀ x, ∀ σ ∈ loopMapsP (a + 1) firstReturnsSix,
      ∀ τ ∈ loopMapsP (a + 1) firstReturnsSix, F (σ x) = F (τ x))
    (x x' : PLine (a + 1)) (h : redP a x = redP a x') : F x = F x' := by
  obtain ⟨m, hm⟩ := fibre_reach a ha x x' h
  rw [← hm, invariant_ellipticQuotient (a + 1) (by omega) F hinv m x]

/-- A function constant on every fibre with sum zero on every fibre is zero. -/
theorem eq_zero_of_fibre_const (a : ℕ) (ha : 1 ≤ a) (F : PLine (a + 1) → ℝ)
    (hF : FibreZero (redP a) F) (hc : ∀ x x', redP a x = redP a x' → F x = F x')
    (x₀ : PLine (a + 1)) : F x₀ = 0 := by
  have h := hF (redP a x₀)
  have e : fibreSum (redP a) F (redP a x₀) =
      F x₀ * ∑ x, (if redP a x = redP a x₀ then (1 : ℝ) else 0) := by
    rw [fibreSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : redP a x = redP a x₀
    · rw [if_pos hx, if_pos hx, hc x x₀ hx, mul_one]
    · rw [if_neg hx, if_neg hx, mul_zero]
  have hs : ∑ x : PLine (a + 1), (if redP a x = redP a x₀ then (1 : ℝ) else 0) = 7 := by
    have h7 := sum_redP a ha (fun y => if y = redP a x₀ then (1 : ℝ) else 0)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one] at h7
    exact h7
  rw [e, hs] at h
  linarith

/-- Every nonzero function of sum zero on every fibre loses norm under the walk of the first
returns. -/
theorem fibre_walk_sq_lt (a : ℕ) (ha : 1 ≤ a) (F : PLine (a + 1) → ℝ)
    (hF : FibreZero (redP a) F) (hne : ∃ x, F x ≠ 0) :
    ∑ x, walk (loopMapsP (a + 1) firstReturnsSix) F x ^ 2 <
      (firstReturnsSix.length : ℝ) ^ 2 * ∑ x, F x ^ 2 := by
  have hlen : ((loopMapsP (a + 1) firstReturnsSix).length : ℝ) =
      (firstReturnsSix.length : ℝ) := by
    simp only [loopMapsP, List.length_map]
  have hσ := loopMapsP_injective (a + 1) (by omega) firstReturnsSix
  rw [← hlen]
  refine lt_of_le_of_ne (sum_walk_sq_le _ hσ F) fun heq => ?_
  have hinv := invariant_of_sum_walk_sq_eq _ hσ F heq
  obtain ⟨x₀, hx₀⟩ := hne
  exact hx₀ (eq_zero_of_fibre_const a ha F hF (fibre_const_of_invariant a ha F hinv) x₀)

end Fibres

section Rate

theorem continuous_walk {X : Type} (σs : List (X → X)) :
    Continuous (walk σs : (X → ℝ) → X → ℝ) := by
  refine continuous_pi fun x => ?_
  induction σs with
  | nil =>
    simp only [walk, List.map_nil, List.sum_nil]
    exact continuous_const
  | cons σ σs ih =>
    simp only [walk, List.map_cons, List.sum_cons] at ih ⊢
    exact (continuous_apply (σ x)).add ih

theorem walk_smul {X : Type} (σs : List (X → X)) (c : ℝ) (F : X → ℝ) :
    walk σs (c • F) = c • walk σs F := by
  funext x
  simp only [walk, Pi.smul_apply, smul_eq_mul]
  induction σs with
  | nil => simp
  | cons σ σs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem continuous_fibreSum {X Y : Type} [Fintype X] [DecidableEq Y] (r : X → Y) (y : Y) :
    Continuous fun F : X → ℝ => fibreSum r F y := by
  unfold fibreSum
  refine continuous_finsetSum _ fun x _ => ?_
  by_cases h : r x = y
  · simp only [h, if_true]
    exact continuous_apply x
  · simp only [h, if_false]
    exact continuous_const

theorem isClosed_fibreZero {X Y : Type} [Fintype X] [DecidableEq Y] (r : X → Y) :
    IsClosed {F : X → ℝ | FibreZero r F} := by
  change IsClosed {F : X → ℝ | ∀ y, fibreSum r F y = 0}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun y => isClosed_eq (continuous_fibreSum r y) continuous_const

theorem fibreZero_smul {X Y : Type} [Fintype X] [DecidableEq Y] (r : X → Y) (c : ℝ)
    (F : X → ℝ) (hF : FibreZero r F) : FibreZero r (c • F) := by
  intro y
  have h := hF y
  unfold fibreSum at h ⊢
  have e : ∀ x, (if r x = y then (c • F) x else 0) = c * (if r x = y then F x else 0) := by
    intro x
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.mul_sum, h, mul_zero]

/-- A strict bound on the nonzero points of a closed cone of `ℝ ^ ι` is a bound with a rate
below one: the maximum of the quotient on the unit sphere of the cone is attained. -/
theorem exists_rate_of_strict {ι : Type*} [Fintype ι] (P : (ι → ℝ) → Prop)
    (hP : IsClosed {F | P F}) (hPs : ∀ (c : ℝ) F, P F → P (c • F))
    (T : (ι → ℝ) → (ι → ℝ)) (hT : Continuous T) (hTs : ∀ (c : ℝ) F, T (c • F) = c • T F)
    (K : ℝ) (hK : 0 < K) (hlt : ∀ F, P F → F ≠ 0 → ∑ i, T F i ^ 2 < K * ∑ i, F i ^ 2) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ F, P F → ∑ i, T F i ^ 2 ≤ θ * K * ∑ i, F i ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S : Set (ι → ℝ), S = {F | P F} ∩ {F | ∑ i, F i ^ 2 = 1} := ⟨_, rfl⟩
  have hSc : IsCompact S := by
    have hbox : IsCompact (Set.univ.pi fun _ : ι => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    · rw [hS]
      exact hP.inter (isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
        continuous_const)
    · intro F hF
      rw [hS] at hF
      have h2 : ∑ i, F i ^ 2 = 1 := hF.2
      rw [Set.mem_univ_pi]
      intro i
      have h1 : F i ^ 2 ≤ 1 := by
        rw [← h2]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (F j)) (Finset.mem_univ i)
      exact Set.mem_Icc.mpr (abs_le.mp ((sq_le_one_iff_abs_le_one (F i)).mp h1))
  have hQc : Continuous fun F : ι → ℝ => ∑ i, T F i ^ 2 :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hT).pow 2
  have hT0 : T 0 = 0 := by
    have h := hTs 0 0
    rwa [zero_smul, zero_smul] at h
  have hnorm : ∀ F, P F → F ≠ 0 → ∃ G ∈ S, ∑ i, T F i ^ 2 = (∑ i, F i ^ 2) * ∑ i, T G i ^ 2 := by
    intro F hF hF0
    obtain ⟨j, hj⟩ : ∃ j, F j ≠ 0 := by
      by_contra hcon
      exact hF0 (funext fun i => Classical.byContradiction fun hi => hcon ⟨i, hi⟩)
    have hn : 0 < ∑ i, F i ^ 2 :=
      lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun i _ => sq_nonneg (F i))
        (Finset.mem_univ j))
    obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = ∑ i, F i ^ 2 :=
      ⟨Real.sqrt _, Real.sqrt_pos.mpr hn, Real.sq_sqrt hn.le⟩
    have e1 : ∑ i, (s⁻¹ • F) i ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hs2]
      field_simp
    refine ⟨s⁻¹ • F, ?_, ?_⟩
    · rw [hS]
      exact ⟨hPs _ F hF, e1⟩
    · rw [hTs]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hs2]
      field_simp
  have hzero : ∀ F : ι → ℝ, F = 0 → ∀ θ : ℝ, ∑ i, T F i ^ 2 ≤ θ * K * ∑ i, F i ^ 2 := by
    intro F hF0 θ
    rw [hF0, hT0]
    simp
  rcases Set.eq_empty_or_nonempty S with hSe | hSn
  · refine ⟨0, le_refl 0, one_pos, fun F hF => ?_⟩
    by_cases hF0 : F = 0
    · exact hzero F hF0 0
    · obtain ⟨G, hG, -⟩ := hnorm F hF hF0
      rw [hSe] at hG
      simp at hG
  · obtain ⟨F₀, hF₀, hmax⟩ := hSc.exists_isMaxOn hSn hQc.continuousOn
    have hF₀' : P F₀ ∧ ∑ i, F₀ i ^ 2 = 1 := by
      rw [hS] at hF₀
      exact hF₀
    have hF₀0 : F₀ ≠ 0 := by
      intro h0
      have h1 := hF₀'.2
      rw [h0] at h1
      simp at h1
    have hlt₀ := hlt F₀ hF₀'.1 hF₀0
    rw [hF₀'.2, mul_one] at hlt₀
    refine ⟨(∑ i, T F₀ i ^ 2) / K, div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hK.le,
      (div_lt_one hK).mpr hlt₀, fun F hF => ?_⟩
    by_cases hF0 : F = 0
    · exact hzero F hF0 _
    · obtain ⟨G, hG, hGe⟩ := hnorm F hF hF0
      have hle : ∑ i, T G i ^ 2 ≤ ∑ i, T F₀ i ^ 2 := isMaxOn_iff.mp hmax G hG
      have hn : 0 ≤ ∑ i, F i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (F i)
      rw [hGe, div_mul_cancel₀ _ hK.ne']
      nlinarith [mul_le_mul_of_nonneg_left hle hn]

/-- Every layer has a rate below one at the step one. -/
theorem exists_fibreGap_one (a : ℕ) (ha : 1 ≤ a) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ FibreGap firstReturnsSix 1 θ a := by
  have hK : (0 : ℝ) < (firstReturnsSix.length : ℝ) ^ 2 := by
    rw [firstReturnsSix_length]
    norm_num
  obtain ⟨θ, h0, h1, h⟩ := exists_rate_of_strict (FibreZero (redP a)) (isClosed_fibreZero _)
    (fun c F hF => fibreZero_smul _ c F hF) (walk (loopMapsP (a + 1) firstReturnsSix))
    (continuous_walk _) (fun c F => walk_smul _ c F) _ hK
    (fun F hF hF0 => fibre_walk_sq_lt a ha F hF (by
      by_contra hcon
      exact hF0 (funext fun i => Classical.byContradiction fun hi => hcon ⟨i, hi⟩)))
  refine ⟨θ, h0, h1, fun F hF => ?_⟩
  simp only [Function.iterate_one, pow_one]
  exact h F hF

/-- Every layer has a rate below one at the step two. -/
theorem exists_fibreGap_two (a : ℕ) (ha : 1 ≤ a) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ FibreGap firstReturnsSix 2 θ a := by
  obtain ⟨θ, h0, h1, h⟩ := exists_fibreGap_one a ha
  refine ⟨θ ^ 2, sq_nonneg θ, by nlinarith, fun F hF => ?_⟩
  have hW : FibreZero (redP a) (walk (loopMapsP (a + 1) firstReturnsSix) F) :=
    fibreZero_walk (redP a) firstReturnsSix (fun l => mobP (a + 1) (mat l))
      (fun l => mobP a (mat l)) (fun l => mobP_mat_injective (a + 1) (by omega) l)
      (fun l => mobP_mat_injective a ha l) (fun l x => redP_mobP_mat a ha l x) F hF
  have h1F := h F hF
  have h2F := h _ hW
  simp only [Function.iterate_one, pow_one] at h1F h2F
  have hK : (0 : ℝ) ≤ (firstReturnsSix.length : ℝ) ^ 2 := by positivity
  calc ∑ x, (walk (loopMapsP (a + 1) firstReturnsSix))^[2] F x ^ 2
        = ∑ x, walk (loopMapsP (a + 1) firstReturnsSix)
            (walk (loopMapsP (a + 1) firstReturnsSix) F) x ^ 2 := rfl
    _ ≤ θ * (firstReturnsSix.length : ℝ) ^ 2 *
          ∑ x, walk (loopMapsP (a + 1) firstReturnsSix) F x ^ 2 := h2F
    _ ≤ θ * (firstReturnsSix.length : ℝ) ^ 2 *
          (θ * (firstReturnsSix.length : ℝ) ^ 2 * ∑ x, F x ^ 2) :=
        mul_le_mul_of_nonneg_left h1F (mul_nonneg h0 hK)
    _ = θ ^ 2 * (((firstReturnsSix.length : ℝ)) ^ 2) ^ 2 * ∑ x, F x ^ 2 := by ring

/-- Every level has a rate below one at the step two. -/
theorem exists_zeroSumGap_two (a : ℕ) (ha : 1 ≤ a) :
    ∃ θ : ℝ, θ < 1 ∧ ZeroSumGap firstReturnsSix 2 θ a := by
  induction a, ha using Nat.le_induction with
  | base => exact ⟨886 / 1296, by norm_num, zeroSumGap_two_one⟩
  | succ a ha ih =>
    obtain ⟨θ₀, h₀, g₀⟩ := ih
    obtain ⟨θ₁, -, h₁, g₁⟩ := exists_fibreGap_two a ha
    exact ⟨max θ₀ θ₁, max_lt h₀ h₁, zeroSumGap_succ _ _ _ a ha
      (zeroSumGap_mono g₀ (le_max_left _ _)) (fibreGap_mono g₁ (le_max_right _ _))⟩

end Rate

end ZarembaSeven
