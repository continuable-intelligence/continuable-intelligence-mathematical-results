import ZarembaSeven.FibreTranslation

set_option autoImplicit false

namespace ZarembaSeven

open Finset Mat

attribute [local instance] fact_prime_seven_level

/-! Two quotients of the first returns and the defect of the walk.

Every loop map is the map of a quotient after the map of the loop `[1, 5, 4, 3]`
(`mobP_mat_quotient`). So the defect identity of the walk, read at the term of this loop, bounds
the displacements of a function under the quotients `g = mat [1, 4, 1, 2, 3, 2] adj (mat l₀)` and
`h = mat [1, 4, 1, 2, 1, 2] adj (mat l₀)` on every level, without any condition on the function
(`pair_defect`). A displacement bound under `g` and `h` on the functions of sum zero on every
fibre (`PairGap`) is a rate on the layer (`fibreGap_of_pairGap`), and one such bound for all
layers is a rate below one uniform in the layer (`uniform_fibreGap_of_pairGap`).

The residue of `g` modulo `7` is `[[2, 5], [3, 1]]`, with no eigenvector over `F_7`
(`quotientResidue_aniso`), so `g` has no fixed point on `P¹(ℤ / 7 ^ a)` for every `a ≥ 1`
(`mobP_ellipticQuotient_ne`) and moves every fibre of the reduction
(`redP_mobP_ellipticQuotient_ne`). A function whose support meets its image under `g` nowhere,
for instance a function supported in one fibre, loses at least one part in `36 ^ 2` of its
square norm under the walk on every level (`walk_sq_le_of_disjoint`,
`disjoint_of_fibre_support`).

The traces `tr g = -18`, `tr h = -2` and `tr (g h g⁻¹ h⁻¹) = 258` (`quotient_traces`) record
that `g` is hyperbolic, `h` parabolic and that they have no common fixed point. -/

section Quotients

/-- The quotient of the first returns `[1, 4, 1, 2, 1, 2]` and `[1, 5, 4, 3]`. -/
def parabolicQuotient : Mat := mul (mat [1, 4, 1, 2, 1, 2]) (adjM (mat [1, 5, 4, 3]))

theorem adjM_mul (M : Mat) : mul (adjM M) M = ⟨det M, 0, 0, det M⟩ := by
  ext <;> simp only [Mat.mul, adjM, det] <;> ring

/-- The map of a loop is the map of its quotient by a second loop after the map of the second
loop. -/
theorem mobP_mat_quotient (a : ℕ) (ha : 1 ≤ a) (l₀ l₁ : List ℕ) (x : PLine a) :
    mobP a (mat l₁) x = mobP a (mul (mat l₁) (adjM (mat l₀))) (mobP a (mat l₀) x) := by
  have hd := det_mat_seven l₀
  have hadj : ((det (adjM (mat l₀)) : ℤ) : ZMod 7) ≠ 0 := by
    rw [det_adjM]
    exact hd
  rw [mobP_mul a ha _ _ hadj, ← mobP_mul a ha _ _ hd, adjM_mul, mobP_scalar a ha _ hd]

/-- The residue of `g` modulo `7`. -/
def ellipticQuotientResidue : Mat := ⟨2, 5, 3, 1⟩

/-- `g` is congruent to `[[2, 5], [3, 1]]` modulo `7`, checked by `decide` on these two
matrices. -/
theorem ellipticQuotient_residue :
    ((ellipticQuotient.q : ℤ) : ZMod 7) = ((ellipticQuotientResidue.q : ℤ) : ZMod 7) ∧
    ((ellipticQuotient.b : ℤ) : ZMod 7) = ((ellipticQuotientResidue.b : ℤ) : ZMod 7) ∧
    ((ellipticQuotient.a : ℤ) : ZMod 7) = ((ellipticQuotientResidue.a : ℤ) : ZMod 7) ∧
    ((ellipticQuotient.s : ℤ) : ZMod 7) = ((ellipticQuotientResidue.s : ℤ) : ZMod 7) := by
  decide +kernel

theorem matVec_quotient_residue (v : ZMod 7 × ZMod 7) :
    matVec ellipticQuotient v = matVec ellipticQuotientResidue v := by
  obtain ⟨h1, h2, h3, h4⟩ := ellipticQuotient_residue
  simp only [matVec, h1, h2, h3, h4]

/-- `[[2, 5], [3, 1]]` has no eigenvector over `F_7`, checked by `decide` on this one
matrix. -/
theorem quotientResidue_aniso : ∀ v : ZMod 7 × ZMod 7, v ≠ 0 →
    v.1 * (matVec ellipticQuotientResidue v).2 -
      v.2 * (matVec ellipticQuotientResidue v).1 ≠ 0 := by
  decide +kernel

/-- `g` has no fixed point on `P¹(ℤ / 7 ^ a)`. -/
theorem mobP_ellipticQuotient_ne (a : ℕ) (ha : 1 ≤ a) (x : PLine a) :
    mobP a ellipticQuotient x ≠ x := by
  intro hfix
  have hwp : IsPrim a (repP a x) := isPrim_repP a ha x
  have hgp : IsPrim a (matVec ellipticQuotient (repP a x)) :=
    isPrim_matVec a ha _ det_ellipticQuotient_seven _ hwp
  obtain ⟨c, hc, e₁⟩ := repP_lineP a ha _ hgp
  have e : repP a (lineP a (matVec ellipticQuotient (repP a x))) = repP a x :=
    congrArg (repP a) hfix
  rw [e₁] at e
  have h1 : redSeven a c * (matVec ellipticQuotientResidue
      (redSeven a (repP a x).1, redSeven a (repP a x).2)).1 = redSeven a (repP a x).1 := by
    have e' := congrArg (fun p => redSeven a p.1) e
    simp only at e'
    rw [redSeven_mul a ha, redSeven_matVec_fst a ha, matVec_quotient_residue] at e'
    exact e'
  have h2 : redSeven a c * (matVec ellipticQuotientResidue
      (redSeven a (repP a x).1, redSeven a (repP a x).2)).2 = redSeven a (repP a x).2 := by
    have e' := congrArg (fun p => redSeven a p.2) e
    simp only at e'
    rw [redSeven_mul a ha, redSeven_matVec_snd a ha, matVec_quotient_residue] at e'
    exact e'
  have hne : (redSeven a (repP a x).1, redSeven a (repP a x).2) ≠ 0 := by
    intro h0
    rcases hwp with hp | hp
    · exact hp (congrArg Prod.fst h0)
    · exact hp (congrArg Prod.snd h0)
  have hA := quotientResidue_aniso _ hne
  set w₁ := redSeven a (repP a x).1
  set w₂ := redSeven a (repP a x).2
  have key : redSeven a c * (w₁ * (matVec ellipticQuotientResidue (w₁, w₂)).2 -
      w₂ * (matVec ellipticQuotientResidue (w₁, w₂)).1) = 0 := by
    linear_combination w₁ * h2 - w₂ * h1
  rcases mul_eq_zero.mp key with h | h
  · exact hc h
  · exact hA h

/-- `g` moves every fibre of the reduction of `P¹(ℤ / 7 ^ (a + 1))` to `P¹(ℤ / 7 ^ a)`. -/
theorem redP_mobP_ellipticQuotient_ne (a : ℕ) (ha : 1 ≤ a) (x : PLine (a + 1)) :
    redP a (mobP (a + 1) ellipticQuotient x) ≠ redP a x := by
  rw [redP_mobP a ha _ det_ellipticQuotient_seven x]
  exact mobP_ellipticQuotient_ne a ha (redP a x)

/-- `det h = 1`, checked by `decide` on this one matrix. -/
theorem det_parabolicQuotient : det parabolicQuotient = 1 := by decide +kernel

/-- The traces of `g`, of `h` and of `g h g⁻¹ h⁻¹`, checked by `decide` on these fixed
matrices. -/
theorem quotient_traces :
    ellipticQuotient.q + ellipticQuotient.s = -18 ∧
    parabolicQuotient.q + parabolicQuotient.s = -2 ∧
    (mul (mul ellipticQuotient parabolicQuotient)
        (mul (adjM ellipticQuotient) (adjM parabolicQuotient))).q +
      (mul (mul ellipticQuotient parabolicQuotient)
        (mul (adjM ellipticQuotient) (adjM parabolicQuotient))).s = 258 := by
  decide +kernel

end Quotients

section Defect

/-- The sum over the images of an injective self-map of a finite type is the sum. -/
theorem sum_comp_of_injective {X : Type} [Fintype X] (σ : X → X) (hσ : Function.Injective σ)
    (G : X → ℝ) : ∑ x, G (σ x) = ∑ x, G x :=
  Fintype.sum_bijective σ hσ.bijective_of_finite _ _ fun _ => rfl

/-- The two loops of `g` and `h` stand in this order in the first returns, checked by `decide`
on this one list. -/
theorem sublist_firstReturnsSix_pair :
    List.Sublist [[1, 4, 1, 2, 1, 2], [1, 4, 1, 2, 3, 2]] firstReturnsSix := by
  decide +kernel

/-- The defect of the walk of the first returns bounds the displacements under `g` and `h`. -/
theorem pair_defect (a : ℕ) (ha : 1 ≤ a) (F : PLine a → ℝ) :
    ∑ x, (F (mobP a ellipticQuotient x) - F x) ^ 2 +
        ∑ x, (F (mobP a parabolicQuotient x) - F x) ^ 2 ≤
      2 * ((firstReturnsSix.length : ℝ) ^ 2 * ∑ x, F x ^ 2 -
        ∑ x, walk (loopMapsP a firstReturnsSix) F x ^ 2) := by
  have hσ := loopMapsP_injective a ha firstReturnsSix
  have hD := walk_sq_defect (loopMapsP a firstReturnsSix) hσ F
  have hlen : ((loopMapsP a firstReturnsSix).length : ℝ) = (firstReturnsSix.length : ℝ) := by
    simp only [loopMapsP, List.length_map]
  rw [hlen] at hD
  rw [← hD]
  have hσ₀ : Function.Injective (mobP a (mat [1, 5, 4, 3])) := mobP_mat_injective a ha _
  have hin : mobP a (mat [1, 5, 4, 3]) ∈ loopMapsP a firstReturnsSix :=
    List.mem_map.mpr ⟨_, mem_firstReturnsSix_pair.1, rfl⟩
  have hsub : List.Sublist [mobP a (mat [1, 4, 1, 2, 1, 2]), mobP a (mat [1, 4, 1, 2, 3, 2])]
      (loopMapsP a firstReturnsSix) :=
    sublist_firstReturnsSix_pair.map (fun l => mobP a (mat l))
  have hpt : ∀ x, (F (mobP a (mat [1, 5, 4, 3]) x) - F (mobP a (mat [1, 4, 1, 2, 3, 2]) x)) ^ 2 +
      (F (mobP a (mat [1, 5, 4, 3]) x) - F (mobP a (mat [1, 4, 1, 2, 1, 2]) x)) ^ 2 ≤
      ((loopMapsP a firstReturnsSix).map fun σ =>
        ((loopMapsP a firstReturnsSix).map fun τ => (F (σ x) - F (τ x)) ^ 2).sum).sum := by
    intro x
    have hnn : ∀ σ : PLine a → PLine a, ∀ b ∈ (loopMapsP a firstReturnsSix).map
        (fun τ => (F (σ x) - F (τ x)) ^ 2), 0 ≤ b := by
      intro σ b hb
      obtain ⟨τ, -, rfl⟩ := List.mem_map.mp hb
      exact sq_nonneg _
    calc (F (mobP a (mat [1, 5, 4, 3]) x) - F (mobP a (mat [1, 4, 1, 2, 3, 2]) x)) ^ 2 +
          (F (mobP a (mat [1, 5, 4, 3]) x) - F (mobP a (mat [1, 4, 1, 2, 1, 2]) x)) ^ 2
          = ([mobP a (mat [1, 4, 1, 2, 1, 2]), mobP a (mat [1, 4, 1, 2, 3, 2])].map
              fun τ => (F (mobP a (mat [1, 5, 4, 3]) x) - F (τ x)) ^ 2).sum := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            ring
      _ ≤ ((loopMapsP a firstReturnsSix).map
              fun τ => (F (mobP a (mat [1, 5, 4, 3]) x) - F (τ x)) ^ 2).sum :=
          (hsub.map _).sum_le_sum (hnn _)
      _ ≤ _ := by
          refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨_, hin, rfl⟩)
          intro b hb
          obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hb
          exact List.sum_nonneg (hnn σ)
  have eg : ∑ x, (F (mobP a (mat [1, 5, 4, 3]) x) - F (mobP a (mat [1, 4, 1, 2, 3, 2]) x)) ^ 2 =
      ∑ x, (F (mobP a ellipticQuotient x) - F x) ^ 2 := by
    rw [← sum_comp_of_injective _ hσ₀ (fun y => (F (mobP a ellipticQuotient y) - F y) ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mobP_mat_quotient a ha [1, 5, 4, 3] [1, 4, 1, 2, 3, 2] x]
    unfold ellipticQuotient
    ring
  have eh : ∑ x, (F (mobP a (mat [1, 5, 4, 3]) x) - F (mobP a (mat [1, 4, 1, 2, 1, 2]) x)) ^ 2 =
      ∑ x, (F (mobP a parabolicQuotient x) - F x) ^ 2 := by
    rw [← sum_comp_of_injective _ hσ₀ (fun y => (F (mobP a parabolicQuotient y) - F y) ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mobP_mat_quotient a ha [1, 5, 4, 3] [1, 4, 1, 2, 1, 2] x]
    unfold parabolicQuotient
    ring
  rw [← eg, ← eh, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => hpt x

/-- The displacements under `g` and `h` of every function of sum zero on every fibre of the
reduction of `P¹(ℤ / 7 ^ (a + 1))` are at least `4 ε` times its square norm. -/
def PairGap (ε : ℝ) (a : ℕ) : Prop :=
  ∀ F : PLine (a + 1) → ℝ, FibreZero (redP a) F →
    4 * ε * ∑ x, F x ^ 2 ≤ ∑ x, (F (mobP (a + 1) ellipticQuotient x) - F x) ^ 2 +
      ∑ x, (F (mobP (a + 1) parabolicQuotient x) - F x) ^ 2

theorem pairGap_mono {ε ε' : ℝ} {a : ℕ} (h : PairGap ε a) (hle : ε' ≤ ε) : PairGap ε' a :=
  fun F hF => le_trans (mul_le_mul_of_nonneg_right (by linarith)
    (Finset.sum_nonneg fun x _ => sq_nonneg (F x))) (h F hF)

/-- A displacement bound under the two quotients is a rate on the layer. -/
theorem fibreGap_of_pairGap (a : ℕ) (ha : 1 ≤ a) (ε : ℝ) (h : PairGap ε a) :
    FibreGap firstReturnsSix 1 (1 - ε / 648) a := by
  intro F hF
  have hp := pair_defect (a + 1) (by omega) F
  have hq := h F hF
  simp only [firstReturnsSix_length, Nat.cast_ofNat] at hp ⊢
  simp only [Function.iterate_one, pow_one]
  linarith

/-- A rate at the step one gives its square at the step two. -/
theorem fibreGap_two_of_one (a : ℕ) (ha : 1 ≤ a) (θ : ℝ) (h0 : 0 ≤ θ)
    (h : FibreGap firstReturnsSix 1 θ a) : FibreGap firstReturnsSix 2 (θ ^ 2) a := by
  intro F hF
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

/-- One displacement bound under the two quotients for all layers `a ≥ 2` is a rate below one at
the step two uniform in the layer. -/
theorem uniform_fibreGap_of_pairGap (ε : ℝ) (hε : 0 < ε) (h : ∀ a, 2 ≤ a → PairGap ε a) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ a, 2 ≤ a → FibreGap firstReturnsSix 2 θ a := by
  have h0 : 0 < min ε 1 := lt_min hε one_pos
  have h1 : min ε 1 ≤ 1 := min_le_right _ _
  refine ⟨(1 - min ε 1 / 648) ^ 2, sq_nonneg _, by nlinarith, fun a ha => ?_⟩
  exact fibreGap_two_of_one a (by omega) _ (by linarith)
    (fibreGap_of_pairGap a (by omega) _ (pairGap_mono (h a ha) (min_le_left _ _)))

/-- A function whose support meets its image under `g` nowhere loses at least one part in
`36 ^ 2` of its square norm under the walk of the first returns, on every level. -/
theorem walk_sq_le_of_disjoint (a : ℕ) (ha : 1 ≤ a) (F : PLine a → ℝ)
    (hF : ∀ y, F y * F (mobP a ellipticQuotient y) = 0) :
    ∑ x, walk (loopMapsP a firstReturnsSix) F x ^ 2 ≤
      ((firstReturnsSix.length : ℝ) ^ 2 - 1) * ∑ x, F x ^ 2 := by
  have hp := pair_defect a ha F
  have e1 : ∑ x, F (mobP a ellipticQuotient x) ^ 2 = ∑ x, F x ^ 2 :=
    sum_comp_of_injective _ (mobP_injective a ha _ det_ellipticQuotient_seven) (fun y => F y ^ 2)
  have e2 : ∀ x, (F (mobP a ellipticQuotient x) - F x) ^ 2 =
      F (mobP a ellipticQuotient x) ^ 2 + F x ^ 2 := by
    intro x
    linear_combination (-2 : ℝ) * hF x
  have hg : ∑ x, (F (mobP a ellipticQuotient x) - F x) ^ 2 = 2 * ∑ x, F x ^ 2 := by
    rw [Finset.sum_congr rfl fun x _ => e2 x, Finset.sum_add_distrib, e1]
    ring
  have hh : 0 ≤ ∑ x, (F (mobP a parabolicQuotient x) - F x) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  linarith

/-- A function supported in one fibre of the reduction meets its image under `g` nowhere. -/
theorem disjoint_of_fibre_support (a : ℕ) (ha : 1 ≤ a) (F : PLine (a + 1) → ℝ) (y₀ : PLine a)
    (hS : ∀ x, F x ≠ 0 → redP a x = y₀) (y : PLine (a + 1)) :
    F y * F (mobP (a + 1) ellipticQuotient y) = 0 := by
  by_contra hne
  rcases mul_ne_zero_iff.mp hne with ⟨h1, h2⟩
  exact redP_mobP_ellipticQuotient_ne a ha y ((hS _ h2).trans (hS _ h1).symm)

end Defect

end ZarembaSeven
