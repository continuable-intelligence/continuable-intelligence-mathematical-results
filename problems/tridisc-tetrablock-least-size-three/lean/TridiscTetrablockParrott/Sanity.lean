import TridiscTetrablockParrott.Statement

/-!
# Checks of the statement (tetrablock checks adapted from `tetrablock-parrott-four-by-four`)

The symmetrized tridisc.
* `Γ₃` is the closure of `G₃` (`closure_symmetrizedTridisc`) and is compact; it contains the
  origin and the analytic discs `(0, 0, λ)`, `(0, λ, 0)` and `π₃(λ, λ, λ)`; on `Γ₃`,
  `|s₁| ≤ 3`, `|s₂| ≤ 3`, `|s₃| ≤ 1`, and `(4, 0, 0) ∉ Γ₃`; the slice `s₃ = 0` is the embedded
  closed symmetrized bidisc (S. Pal, arXiv:1712.05707v3, Lemma 5.7).
* `(3, 3, 1) = π₃(1, 1, 1)` lies in `bΓ₃`, and the constant triple `(3, 3, 1)` on `ℂ` has a normal
  `bΓ₃`-dilation (itself): the fourth clause of `IsFailureWitness` refutes a satisfiable predicate.
* The Parrott triple commutes for every `A`, so the commuting clause holds for the explicit
  matrices (`tridiscMatrices_commute`); for `A = 0` the triple is spectral, completely spectral
  and dilates, so `A = 0` is no witness (`not_isFailureWitness_parrottTriple_zero`), and the
  explicit matrices are not `0` (`tridiscMatrices_ne_zero`).

The tetrablock.
* The tetrablock contains the origin, the embedded bidisc `(λu, λv, uvλ²)` and the disc
  `(0, 0, λ)`; its first two coordinates have modulus `< 1`; `(1, 0, 0)` is not in it.
* The zero triple of `m × m` matrices, for every `m`, has `Ē` as a spectral set and as a
  complete spectral set and dilates to itself, so it satisfies neither the condition of
  `tetrablockFailureSizes` (`not_failure_matrixTriple_zero`) nor the five clauses
  (`not_isFailureWitness_tetrablock_zero`): the refuted complete spectral clause is satisfiable at
  every size, in particular at the size `3` of the row shape `ℂ¹ ⊕ ℂ²` (`card_rowShape`).
* The sizes with a five-clause witness on `Ē` (`tetrablockWitnessSizes`) lie in
  `tetrablockFailureSizes` (`tetrablockWitnessSizes_subset`).
* `3 ∈ S₀` gives `¬ IsLeast S₀ 4` (`not_isLeast_four_of_three_mem`). But `¬ IsLeast S 4` holds
  for any set `S` without `4`, which is why the first conjunct is stated.

Both halves.
* The two hypotheses inside `IsRationalSpectralSet` (no zero of the denominator on the set, an
  upper bound `C`) are satisfiable on `Γ₃` and on `Ē` (`denominator_one_tridisc`,
  `bound_zero_tridisc`, `denominator_one_tetrablock`, `bound_zero_tetrablock`).

The zero-triple lemmas on `Ē` are stated for matrices of every size.
-/

set_option autoImplicit false

open Set
open scoped InnerProductSpace

namespace TridiscTetrablockParrott

universe u v w

/-! ## The domain: the symmetrized tridisc -/

theorem continuous_symmetrize : Continuous symmetrize := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [symmetrize] <;> fun_prop

theorem closedPolydisc_eq :
    {z : Fin 3 → ℂ | ∀ i, ‖z i‖ ≤ 1} = Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1 := by
  ext z
  simp [Set.mem_pi]

theorem openPolydisc_eq :
    {z : Fin 3 → ℂ | ∀ i, ‖z i‖ < 1} = Set.univ.pi fun _ => Metric.ball (0 : ℂ) 1 := by
  ext z
  simp [Set.mem_pi]

/-- `Γ₃` is compact. -/
theorem isCompact_closedSymmetrizedTridisc : IsCompact closedSymmetrizedTridisc := by
  unfold closedSymmetrizedTridisc
  rw [closedPolydisc_eq]
  exact (isCompact_univ_pi fun _ => isCompact_closedBall 0 1).image continuous_symmetrize

/-- `Γ₃` is the closure of `G₃`. -/
theorem closure_symmetrizedTridisc : closure symmetrizedTridisc = closedSymmetrizedTridisc := by
  apply Subset.antisymm
  · refine closure_minimal ?_ isCompact_closedSymmetrizedTridisc.isClosed
    exact image_mono fun z hz i => (hz i).le
  · unfold closedSymmetrizedTridisc symmetrizedTridisc
    rw [closedPolydisc_eq, openPolydisc_eq]
    have h : (Set.univ.pi fun _ : Fin 3 => Metric.closedBall (0 : ℂ) 1) =
        closure (Set.univ.pi fun _ : Fin 3 => Metric.ball (0 : ℂ) 1) := by
      rw [closure_pi_set]
      simp [closure_ball (0 : ℂ) one_ne_zero]
    rw [h]
    exact image_closure_subset_closure_image continuous_symmetrize

theorem zero_mem_symmetrizedTridisc : (0 : Fin 3 → ℂ) ∈ symmetrizedTridisc :=
  ⟨0, fun i => by simp, by funext i; fin_cases i <;> simp [symmetrize]⟩

theorem zero_mem_closedSymmetrizedTridisc : (0 : Fin 3 → ℂ) ∈ closedSymmetrizedTridisc :=
  ⟨0, fun i => by simp, by funext i; fin_cases i <;> simp [symmetrize]⟩

/-- The disc `λ ↦ π₃(λ, λ, λ) = (3λ, 3λ², λ³)`. -/
theorem diagonal_mem {l : ℂ} (hl : ‖l‖ ≤ 1) :
    ![3 * l, 3 * l ^ 2, l ^ 3] ∈ closedSymmetrizedTridisc := by
  refine ⟨fun _ => l, fun _ => hl, ?_⟩
  funext i
  fin_cases i <;> simp [symmetrize] <;> ring

/-- The disc `λ ↦ (0, λ, 0) = π₃(0, c, -c)`, `c² = -λ`. -/
theorem second_axis_mem {l : ℂ} (hl : ‖l‖ ≤ 1) : ![0, l, 0] ∈ closedSymmetrizedTridisc := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (-l)
  have hcn : ‖c‖ ≤ 1 := by
    have h2 : ‖c‖ ^ 2 ≤ 1 := by
      rw [sq, ← norm_mul, ← hc, norm_neg]
      exact hl
    exact (pow_le_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).mp h2
  refine ⟨![0, c, -c], fun i => ?_, ?_⟩
  · fin_cases i <;> simp [hcn]
  · funext i
    fin_cases i <;> simp [symmetrize]
    linear_combination hc

/-- The disc `λ ↦ (0, 0, λ) = π₃(c, cω, cω²)`, `c³ = λ`, `ω² + ω + 1 = 0`. -/
theorem third_axis_mem {l : ℂ} (hl : ‖l‖ ≤ 1) : ![0, 0, l] ∈ closedSymmetrizedTridisc := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq l (by norm_num : 0 < 3)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (-3 : ℂ)
  set ω : ℂ := (-1 + s) / 2 with hω
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    rw [hω]
    linear_combination (1 / 4 : ℂ) * hs.symm
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω2
  have hωn : ‖ω‖ = 1 := by
    have h := congrArg norm hω3
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (by norm_num)).mp h
  have hcn : ‖c‖ ≤ 1 := by
    have h3 : ‖c‖ ^ 3 ≤ 1 := by rw [← norm_pow, hc]; exact hl
    exact (pow_le_one_iff_of_nonneg (norm_nonneg c) (by norm_num)).mp h3
  refine ⟨![c, c * ω, c * ω ^ 2], fun i => ?_, ?_⟩
  · fin_cases i <;> simp [norm_pow, hωn, hcn]
  · funext i
    fin_cases i <;> simp [symmetrize]
    · linear_combination c * hω2
    · linear_combination c ^ 2 * hω2 + c ^ 2 * hω3
    · linear_combination c ^ 3 * hω3 + hc

/-- Coordinate bounds on `Γ₃`. -/
theorem norm_le_of_mem {x : Fin 3 → ℂ} (hx : x ∈ closedSymmetrizedTridisc) :
    ‖x 0‖ ≤ 3 ∧ ‖x 1‖ ≤ 3 ∧ ‖x 2‖ ≤ 1 := by
  obtain ⟨z, hz, rfl⟩ := hx
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  refine ⟨?_, ?_, ?_⟩
  · calc ‖symmetrize z 0‖ ≤ ‖z 0‖ + ‖z 1‖ + ‖z 2‖ := by
          simp only [symmetrize, Matrix.cons_val_zero]; exact norm_add₃_le
      _ ≤ 3 := by linarith
  · have hp : ∀ a b : Fin 3, ‖z a * z b‖ ≤ 1 := fun a b => by
      rw [norm_mul]; exact mul_le_one₀ (hz a) (norm_nonneg _) (hz b)
    calc ‖symmetrize z 1‖ ≤ ‖z 0 * z 1‖ + ‖z 1 * z 2‖ + ‖z 2 * z 0‖ := by
          simp only [symmetrize, Matrix.cons_val_one, Matrix.cons_val_zero]; exact norm_add₃_le
      _ ≤ 3 := by linarith [hp 0 1, hp 1 2, hp 2 0]
  · simp only [symmetrize, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ h0 (norm_nonneg _) h1) (norm_nonneg _) h2

theorem four_zero_zero_not_mem : (![4, 0, 0] : Fin 3 → ℂ) ∉ closedSymmetrizedTridisc := by
  intro h
  have := (norm_le_of_mem h).1
  norm_num at this

/-- The slice `s₃ = 0` of `Γ₃` is the closed symmetrized bidisc (S. Pal, arXiv:1712.05707v3,
Lemma 5.7). -/
theorem mem_slice_iff (a b : ℂ) :
    ![a, b, 0] ∈ closedSymmetrizedTridisc ↔
      ∃ u v : ℂ, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ a = u + v ∧ b = u * v := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    have e0 : z 0 + z 1 + z 2 = a := by simpa [symmetrize] using congrFun hzx 0
    have e1 : z 0 * z 1 + z 1 * z 2 + z 2 * z 0 = b := by simpa [symmetrize] using congrFun hzx 1
    have e2 : z 0 * z 1 * z 2 = 0 := by simpa [symmetrize] using congrFun hzx 2
    rcases mul_eq_zero.mp e2 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨z 1, z 2, hz 1, hz 2, by rw [← e0, h0]; ring, by rw [← e1, h0]; ring⟩
      · exact ⟨z 0, z 2, hz 0, hz 2, by rw [← e0, h1]; ring, by rw [← e1, h1]; ring⟩
    · exact ⟨z 0, z 1, hz 0, hz 1, by rw [← e0, h2]; ring, by rw [← e1, h2]; ring⟩
  · rintro ⟨u, v, hu, hv, rfl, rfl⟩
    refine ⟨![u, v, 0], fun i => ?_, ?_⟩
    · fin_cases i <;> simp [hu, hv]
    · funext i
      fin_cases i <;> simp [symmetrize]

/-! ## A point of the distinguished boundary -/

theorem symmetrize_one : symmetrize (fun _ => 1) = ![3, 3, 1] := by
  funext i
  fin_cases i <;> simp [symmetrize] <;> norm_num

/-- If `|z₁ + z₂ + z₃ + 3| ≥ 6` for `z` in the closed unit polydisc, then `z = (1, 1, 1)`. -/
theorem eq_one_of_six_le {z : Fin 3 → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (h : 6 ≤ ‖z 0 + z 1 + z 2 + 3‖) : ∀ i, z i = 1 := by
  have hr : ∀ i, (z i).re ^ 2 + (z i).im ^ 2 ≤ 1 := fun i => by
    have h2 : ‖z i‖ ^ 2 ≤ 1 := by nlinarith [hz i, norm_nonneg (z i)]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    nlinarith
  have h6 : (6 : ℝ) ^ 2 ≤ ‖z 0 + z 1 + z 2 + 3‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h6
  simp only [Complex.add_re, Complex.add_im] at h6
  norm_num at h6
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  have hsum : 3 ≤ (z 0).re + (z 1).re + (z 2).re := by
    nlinarith [sq_nonneg ((z 0).re - (z 1).re), sq_nonneg ((z 1).re - (z 2).re),
      sq_nonneg ((z 0).re - (z 2).re), sq_nonneg ((z 0).im - (z 1).im),
      sq_nonneg ((z 1).im - (z 2).im), sq_nonneg ((z 0).im - (z 2).im)]
  have hle : ∀ i, (z i).re ≤ 1 := fun i => by nlinarith [hr i, sq_nonneg ((z i).im)]
  intro i
  have hre : (z i).re = 1 := by
    fin_cases i <;> simp <;> linarith [hle 0, hle 1, hle 2]
  have him : (z i).im = 0 := by nlinarith [hr i, sq_nonneg ((z i).im)]
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- `(3, 3, 1) = π₃(1, 1, 1)` lies in the distinguished boundary of `G₃`: every closed boundary
contains it, since `s₁ + 3` attains its maximum modulus `6` on `Γ₃` only there. -/
theorem peak_mem_distinguishedBoundary :
    (![3, 3, 1] : Fin 3 → ℂ) ∈ distinguishedBoundary symmetrizedTridisc := by
  rw [distinguishedBoundary, Set.mem_sInter]
  rintro B ⟨-, hBsub, hB⟩
  have hdiff : Differentiable ℂ (fun x : Fin 3 → ℂ => x 0 + 3) := by fun_prop
  obtain ⟨z, hzB, hmax⟩ := hB (fun x => x 0 + 3) hdiff.diffContOnCl
  have hone : (![3, 3, 1] : Fin 3 → ℂ) ∈ closure symmetrizedTridisc := by
    rw [closure_symmetrizedTridisc, ← symmetrize_one]
    exact ⟨_, fun _ => by simp, rfl⟩
  have h6 := hmax _ hone
  have hz : z ∈ closedSymmetrizedTridisc := closure_symmetrizedTridisc ▸ hBsub hzB
  obtain ⟨w, hw, rfl⟩ := hz
  have h6' : 6 ≤ ‖w 0 + w 1 + w 2 + 3‖ := by
    have e : (![3, 3, 1] : Fin 3 → ℂ) 0 + 3 = 6 := by norm_num
    rw [e] at h6
    simpa [symmetrize] using h6
  have hw1 : w = fun _ => 1 := funext (eq_one_of_six_le hw h6')
  rw [hw1, symmetrize_one] at hzB
  exact hzB

section Scalar

variable {d : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The joint spectrum of a scalar tuple `(c₁ I, …, c_d I)` lies in `{c}`. -/
theorem jointSpectrum_const_subset (c : Fin d → ℂ) :
    jointSpectrum (fun i => c i • (1 : H →L[ℂ] H)) ⊆ {c} := by
  intro l hl
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ c i := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  have hi' : c i - l i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  apply hl (Pi.single i ((c i - l i)⁻¹ • (1 : H →L[ℂ] H)))
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp only [Pi.single_eq_same]
  rw [← sub_smul, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hi', one_smul]

end Scalar

/-- The constant triple `(3, 3, 1)` on `ℂ` has a normal `bΓ₃`-dilation (itself): the predicate
refuted by the fourth clause of `Statement` is satisfiable. -/
theorem hasNormalDilation_peak :
    HasNormalDilation.{0, 0} (distinguishedBoundary symmetrizedTridisc)
      (fun i => (![3, 3, 1] : Fin 3 → ℂ) i • (1 : ℂ →L[ℂ] ℂ)) := by
  set c : Fin 3 → ℂ := ![3, 3, 1]
  have hN : IsNormalTupleIn (distinguishedBoundary symmetrizedTridisc)
      (fun i => c i • (1 : ℂ →L[ℂ] ℂ)) := by
    refine ⟨fun i j => ((Commute.one_left (1 : ℂ →L[ℂ] ℂ)).smul_left _).smul_right _,
      fun i => ⟨?_⟩, (jointSpectrum_const_subset c).trans
        (singleton_subset_iff.mpr peak_mem_distinguishedBoundary)⟩
    rw [star_smul, star_one]
    exact ((Commute.one_left (1 : ℂ →L[ℂ] ℂ)).smul_left _).smul_right _
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, LinearIsometry.id, _, hN, fun α => ?_⟩
  rw [LinearIsometry.id_toContinuousLinearMap, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-! ## The domain: the tetrablock -/

theorem zero_mem_tetrablock : (0 : Fin 3 → ℂ) ∈ tetrablock := by
  intro z w _ _
  simp

/-- The embedded bidisc of `[MR]`, Proposition 2.1:
`1 - uλz - vλw + uvλ²zw = (1 - uλz)(1 - vλw)`. -/
theorem bidisc_mem_tetrablock {l u v : ℂ} (hl : ‖l‖ < 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ![u * l, v * l, u * v * l ^ 2] ∈ tetrablock := by
  intro z w hz hw
  have hfac : 1 - ![u * l, v * l, u * v * l ^ 2] 0 * z - ![u * l, v * l, u * v * l ^ 2] 1 * w +
      ![u * l, v * l, u * v * l ^ 2] 2 * z * w = (1 - u * l * z) * (1 - v * l * w) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [hfac]
  have h1 : ∀ a b c : ℂ, ‖a‖ ≤ 1 → ‖b‖ < 1 → ‖c‖ ≤ 1 → 1 - a * b * c ≠ 0 := by
    intro a b c ha hb hc h
    have : a * b * c = 1 := by linear_combination -h
    have hn : ‖a * b * c‖ < 1 := by
      rw [norm_mul, norm_mul]
      calc ‖a‖ * ‖b‖ * ‖c‖ ≤ 1 * ‖b‖ * 1 := by gcongr
        _ < 1 := by simpa using hb
    rw [this, norm_one] at hn
    exact lt_irrefl _ hn
  exact mul_ne_zero (h1 u l z hu hl hz) (h1 v l w hv hl hw)

/-- The disc `(0, 0, λ)` of `[MR]`, Proposition 2.1. -/
theorem third_axis_mem_tetrablock {l : ℂ} (hl : ‖l‖ < 1) : ![0, 0, l] ∈ tetrablock := by
  intro z w hz hw h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, sub_zero] at h
  have : l * z * w = -1 := by linear_combination h
  have hn : ‖l * z * w‖ < 1 := by
    rw [norm_mul, norm_mul]
    calc ‖l‖ * ‖z‖ * ‖w‖ ≤ ‖l‖ * 1 * 1 := by gcongr
      _ < 1 := by simpa using hl
  rw [this, norm_neg, norm_one] at hn
  exact lt_irrefl _ hn

/-- The first coordinate of a point of the tetrablock has modulus `< 1` (take `z = 1 / x₁`,
`w = 0`). -/
theorem norm_fst_lt_one {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) : ‖x 0‖ < 1 := by
  by_contra h
  push Not at h
  have h0 : x 0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos h)
  apply hx (x 0)⁻¹ 0 (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h) (by simp)
  field_simp
  ring

/-- The second coordinate of a point of the tetrablock has modulus `< 1`. -/
theorem norm_snd_lt_one {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) : ‖x 1‖ < 1 := by
  by_contra h
  push Not at h
  have h0 : x 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos h)
  apply hx 0 (x 1)⁻¹ (by simp) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h)
  field_simp
  ring

/-- `(1, 0, 0)` is not in the tetrablock. -/
theorem not_mem_tetrablock_one_zero_zero : (![1, 0, 0] : Fin 3 → ℂ) ∉ tetrablock := by
  intro h
  have h1 := norm_fst_lt_one h
  simp at h1

/-! ## The shape of the Parrott triple -/

/-- All products of two members of the Parrott triple vanish. -/
theorem parrottTriple_mul (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 3) :
    parrottTriple A i * parrottTriple A j = 0 := by
  simp only [parrottTriple, ← map_mul, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, Matrix.fromBlocks_zero, map_zero]

/-- The Parrott triple commutes, for every `A`. -/
theorem parrottTriple_commute (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 3) :
    Commute (parrottTriple A i) (parrottTriple A j) := by
  rw [Commute, SemiconjBy, parrottTriple_mul, parrottTriple_mul]

theorem parrottTriple_zero : parrottTriple 0 = 0 := by
  funext j
  simp [parrottTriple, Matrix.fromBlocks_zero]

/-! ## The polynomial calculus of the zero tuple -/

section ZeroTuple

variable {d : ℕ} {A : Type u} [Ring A] [Algebra ℂ A]

omit [Algebra ℂ A] in
theorem monomialAt_zero_tuple (α : Fin d → ℕ) :
    monomialAt (0 : Fin d → A) α = if α = 0 then 1 else 0 := by
  unfold monomialAt
  split_ifs with h
  · subst h
    exact List.prod_eq_one (by simp)
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by simp [zero_pow hi]⟩)

/-- `p(0, …, 0) = p(0) · 1`. -/
theorem polyEval_zero_tuple (p : MvPolynomial (Fin d) ℂ) :
    polyEval (0 : Fin d → A) p = algebraMap ℂ A (MvPolynomial.eval 0 p) := by
  unfold polyEval
  simp only [monomialAt_zero_tuple, smul_ite, smul_zero]
  have hcoe : ∀ α : Fin d →₀ ℕ, ((α : Fin d → ℕ) = 0) ↔ α = 0 := fun α => by
    rw [← Finsupp.coe_zero, DFunLike.coe_fn_eq]
  simp only [hcoe]
  rw [Finset.sum_ite_eq' p.support (0 : Fin d →₀ ℕ) (fun α => p.coeff α • (1 : A))]
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, Algebra.algebraMap_eq_smul_one]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, zero_smul]

end ZeroTuple

/-! ## The clauses are satisfiable, resp. not vacuous, inside the shape -/

/-- The spectral clause holds for `A = 0`: `Γ₃` is a spectral set for the zero triple on
`ℂ² ⊕ ℂ²`. -/
theorem isRationalSpectralSet_parrottTriple_zero :
    IsRationalSpectralSet (closedSymmetrizedTridisc) (parrottTriple 0) := by
  rw [parrottTriple_zero]
  intro p q hq
  have h0 : (0 : Fin 3 → ℂ) ∈ closedSymmetrizedTridisc := zero_mem_closedSymmetrizedTridisc
  have hq0 : MvPolynomial.eval 0 q ≠ 0 := hq 0 h0
  set E := EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)
  have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)) :=
    (isUnit_iff_ne_zero.mpr hq0).map (algebraMap ℂ (E →L[ℂ] E))
  have hinv : Ring.inverse (algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)) =
      algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)⁻¹ := by
    calc Ring.inverse (algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q))
        = Ring.inverse (algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)) *
            (algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q) *
              algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ hq0, map_one, mul_one]
      _ = algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)⁻¹ := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  refine ⟨by rw [polyEval_zero_tuple]; exact hu, fun C hC => ?_⟩
  rw [polyEval_zero_tuple, polyEval_zero_tuple, hinv, ← map_mul, norm_algebraMap', ← div_eq_mul_inv]
  exact hC 0 h0

section Zero

variable {d : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The joint spectrum of the zero tuple lies in `{0}`. -/
theorem jointSpectrum_zero_subset : jointSpectrum (0 : Fin d → (H →L[ℂ] H)) ⊆ {0} := by
  intro l hl
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  apply hl (Pi.single i (-(l i)⁻¹ • (1 : H →L[ℂ] H)))
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp only [Pi.zero_apply, zero_sub, Pi.single_eq_same]
  rw [neg_mul, smul_mul_smul_comm, mul_one, mul_neg, mul_inv_cancel₀ hi, neg_smul, one_smul,
    neg_neg]

/-- A normal dilation is a dilation to the restriction of a normal tuple (the restriction to the
whole space). -/
theorem HasNormalDilation.hasDilationIn {X : Set (Fin d → ℂ)} {T : Fin d → (H →L[ℂ] H)}
    (h : HasNormalDilation.{u, v} X T) : HasDilationIn.{u, v, v} X T := by
  obtain ⟨K, i1, i2, i3, j, N, hN, hd⟩ := h
  exact ⟨K, i1, i2, i3, j, N, ⟨K, i1, i2, i3, LinearIsometry.id, N, hN, fun i x => rfl⟩, hd⟩

end Zero

/-- For `A = 0` the Parrott triple is the zero triple, which dilates to itself, a commuting normal
triple with joint spectrum `⊆ {0} ⊆ Γ₃`: `A = 0` is no witness of `Statement`, and the last clause
of `Statement` has content inside the shape. -/
theorem hasDilationIn_parrottTriple_zero :
    HasDilationIn.{0, 0, 0} (closedSymmetrizedTridisc) (parrottTriple 0) := by
  rw [parrottTriple_zero]
  set E := EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)
  have hN : IsNormalTupleIn (closedSymmetrizedTridisc) (0 : Fin 3 → (E →L[ℂ] E)) :=
    ⟨fun i j => Commute.zero_left _, fun i => by
      simp only [Pi.zero_apply]; exact IsStarNormal.zero,
      jointSpectrum_zero_subset.trans (singleton_subset_iff.mpr
        (zero_mem_closedSymmetrizedTridisc))⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, LinearIsometry.id, 0,
    ⟨E, inferInstance, inferInstance, inferInstance, LinearIsometry.id, 0, hN, fun i x => rfl⟩,
    fun α => ?_⟩
  rw [LinearIsometry.id_toContinuousLinearMap, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-! ## The complete spectral clause for `A = 0` -/

/-- `‖[c_ij I]‖ ≤ ‖[c_ij]‖` on `Hᵏ` for `H = ℂ^ι`: in each coordinate of `ℂ^ι` the block operator
acts as the scalar matrix. -/
theorem norm_blockOp_scalar_le {ι : Type} [Fintype ι] {k : ℕ} (c : Matrix (Fin k) (Fin k) ℂ)
    {C : ℝ} (hC0 : 0 ≤ C) (hc : ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) c‖ ≤ C) :
    ‖blockOp (H := EuclideanSpace ℂ ι)
      (fun i j => algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (c i j))‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  set B := blockOp (H := EuclideanSpace ℂ ι)
      (fun i j => algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (c i j))
  have happ : ∀ i s, ((B v).ofLp i).ofLp s = ∑ j, c i j * (v.ofLp j).ofLp s := by
    intro i s
    simp [B, blockOp, Algebra.algebraMap_eq_smul_one]
  set w : ι → EuclideanSpace ℂ (Fin k) := fun s => WithLp.toLp 2 fun j => (v.ofLp j).ofLp s
  have hw : ∀ s, ∑ i, ‖∑ j, c i j * (v.ofLp j).ofLp s‖ ^ 2 ≤
      C ^ 2 * ∑ j, ‖(v.ofLp j).ofLp s‖ ^ 2 := by
    intro s
    have h1 := (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) c).le_opNorm (w s)
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
    simpa [w, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct] using h3
  calc ‖B v‖ ^ 2 = ∑ i, ∑ s, ‖∑ j, c i j * (v.ofLp j).ofLp s‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [EuclideanSpace.norm_sq_eq]
        simp only [happ]
    _ = ∑ s, ∑ i, ‖∑ j, c i j * (v.ofLp j).ofLp s‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ s, C ^ 2 * ∑ j, ‖(v.ofLp j).ofLp s‖ ^ 2 := Finset.sum_le_sum fun s _ => hw s
    _ = C ^ 2 * ‖v‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, PiLp.norm_sq_eq_of_L2]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [EuclideanSpace.norm_sq_eq]

/-- At the zero triple a quotient `p(0) q(0)⁻¹` is the scalar `p(0) / q(0)`. -/
theorem polyEval_zero_mul_inverse {d : ℕ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (p q : MvPolynomial (Fin d) ℂ)
    (hq0 : MvPolynomial.eval 0 q ≠ 0) :
    polyEval (0 : Fin d → (H →L[ℂ] H)) p * Ring.inverse (polyEval 0 q) =
      algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 p / MvPolynomial.eval 0 q) := by
  rw [polyEval_zero_tuple, polyEval_zero_tuple]
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)) :=
    (isUnit_iff_ne_zero.mpr hq0).map (algebraMap ℂ (H →L[ℂ] H))
  have hinv : Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)) =
      algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)⁻¹ := by
    calc Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q))
        = Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)) *
            (algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q) *
              algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ hq0, map_one, mul_one]
      _ = algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)⁻¹ := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  rw [hinv, ← map_mul, ← div_eq_mul_inv]

/-- The complete spectral clause holds for `A = 0`: `Γ₃` is a complete spectral set for the zero
triple on `ℂ² ⊕ ℂ²`. So `A = 0` is no witness of `Statement`, and the third clause has
content inside the shape. -/
theorem isCompleteRationalSpectralSet_parrottTriple_zero :
    IsCompleteRationalSpectralSet (closedSymmetrizedTridisc) (parrottTriple 0) := by
  rw [parrottTriple_zero]
  intro k p q hq
  have h0 : (0 : Fin 3 → ℂ) ∈ closedSymmetrizedTridisc := zero_mem_closedSymmetrizedTridisc
  set E := EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)
  refine ⟨fun i j => ?_, fun C hC => ?_⟩
  · rw [polyEval_zero_tuple]
    exact (isUnit_iff_ne_zero.mpr (hq i j 0 h0)).map (algebraMap ℂ (E →L[ℂ] E))
  · have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0)
    have hblk : (fun i j => polyEval (0 : Fin 3 → (E →L[ℂ] E)) (p i j) *
        Ring.inverse (polyEval (0 : Fin 3 → (E →L[ℂ] E)) (q i j))) =
        fun i j => algebraMap ℂ (E →L[ℂ] E)
          (MvPolynomial.eval 0 (p i j) / MvPolynomial.eval 0 (q i j)) := by
      funext i j
      exact polyEval_zero_mul_inverse (p i j) (q i j) (hq i j 0 h0)
    rw [hblk]
    exact norm_blockOp_scalar_le
      (Matrix.of fun i j => MvPolynomial.eval 0 (p i j) / MvPolynomial.eval 0 (q i j)) hC0
      (hC 0 h0)


/-! ## The explicit triple -/

/-- The explicit triple commutes. -/
theorem tridiscMatrices_commute (i j : Fin 3) :
    Commute (parrottTriple tridiscMatrices i) (parrottTriple tridiscMatrices j) :=
  parrottTriple_commute tridiscMatrices i j

/-- The explicit matrices are not the degenerate choice `A = 0`. -/
theorem tridiscMatrices_ne_zero : tridiscMatrices ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun (congrFun h 0) 0) 0
  simp [tridiscMatrices] at h00

/-- `A = 0` fails `IsFailureWitness` because `Γ₃` is a complete spectral set for the zero triple. -/
theorem not_isFailureWitness_parrottTriple_zero :
    ¬ IsFailureWitness.{0, v, w} closedSymmetrizedTridisc
      (distinguishedBoundary symmetrizedTridisc) (parrottTriple 0) :=
  fun h => h.2.2.1 isCompleteRationalSpectralSet_parrottTriple_zero

/-! ## The tetrablock: the zero triple of `m × m` matrices on the tetrablock -/

section TetrablockZero

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The triple of zero matrices acts as the zero triple. -/
theorem toEuclideanCLM_zero_triple :
    (fun j => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((0 : Fin 3 → Matrix ι ι ℂ) j)) = 0 := by
  funext j
  simp

/-- The closed tetrablock is a spectral set for the zero triple of `m × m` matrices. -/
theorem isRationalSpectralSet_tetrablock_zero :
    IsRationalSpectralSet (closure tetrablock)
      (fun j => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((0 : Fin 3 → Matrix ι ι ℂ) j)) := by
  rw [toEuclideanCLM_zero_triple]
  intro p q hq
  have h0 : (0 : Fin 3 → ℂ) ∈ closure tetrablock := subset_closure zero_mem_tetrablock
  have hq0 : MvPolynomial.eval 0 q ≠ 0 := hq 0 h0
  set E := EuclideanSpace ℂ ι
  refine ⟨by rw [polyEval_zero_tuple]; exact (isUnit_iff_ne_zero.mpr hq0).map _, fun C hC => ?_⟩
  rw [polyEval_zero_mul_inverse p q hq0, Algebra.algebraMap_eq_smul_one]
  calc ‖(MvPolynomial.eval 0 p / MvPolynomial.eval 0 q) • (1 : E →L[ℂ] E)‖
      ≤ ‖MvPolynomial.eval 0 p / MvPolynomial.eval 0 q‖ * ‖(1 : E →L[ℂ] E)‖ := norm_smul_le _ _
    _ ≤ ‖MvPolynomial.eval 0 p / MvPolynomial.eval 0 q‖ * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hC 0 h0

/-- The closed tetrablock is a complete spectral set for the zero triple of `m × m` matrices. -/
theorem isCompleteRationalSpectralSet_tetrablock_zero :
    IsCompleteRationalSpectralSet (closure tetrablock)
      (fun j => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((0 : Fin 3 → Matrix ι ι ℂ) j)) := by
  rw [toEuclideanCLM_zero_triple]
  intro k p q hq
  have h0 : (0 : Fin 3 → ℂ) ∈ closure tetrablock := subset_closure zero_mem_tetrablock
  set E := EuclideanSpace ℂ ι
  refine ⟨fun i j => ?_, fun C hC => ?_⟩
  · rw [polyEval_zero_tuple]
    exact (isUnit_iff_ne_zero.mpr (hq i j 0 h0)).map (algebraMap ℂ (E →L[ℂ] E))
  · have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0)
    have hblk : (fun i j => polyEval (0 : Fin 3 → (E →L[ℂ] E)) (p i j) *
        Ring.inverse (polyEval (0 : Fin 3 → (E →L[ℂ] E)) (q i j))) =
        fun i j => algebraMap ℂ (E →L[ℂ] E)
          (MvPolynomial.eval 0 (p i j) / MvPolynomial.eval 0 (q i j)) := by
      funext i j
      exact polyEval_zero_mul_inverse (p i j) (q i j) (hq i j 0 h0)
    rw [hblk]
    exact norm_blockOp_scalar_le
      (Matrix.of fun i j => MvPolynomial.eval 0 (p i j) / MvPolynomial.eval 0 (q i j)) hC0
      (hC 0 h0)

/-- The zero triple of `m × m` matrices dilates to itself, a commuting normal triple with joint
spectrum `⊆ {0} ⊆ Ē`. -/
theorem hasDilationIn_tetrablock_zero :
    HasDilationIn.{0, 0, 0} (closure tetrablock)
      (fun j => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((0 : Fin 3 → Matrix ι ι ℂ) j)) := by
  rw [toEuclideanCLM_zero_triple]
  set E := EuclideanSpace ℂ ι
  have hN : IsNormalTupleIn (closure tetrablock) (0 : Fin 3 → (E →L[ℂ] E)) :=
    ⟨fun i j => Commute.zero_left _, fun i => by
      simp only [Pi.zero_apply]; exact IsStarNormal.zero,
      jointSpectrum_zero_subset.trans (singleton_subset_iff.mpr
        (subset_closure zero_mem_tetrablock))⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, LinearIsometry.id, 0,
    ⟨E, inferInstance, inferInstance, inferInstance, LinearIsometry.id, 0, hN, fun i x => rfl⟩,
    fun α => ?_⟩
  rw [LinearIsometry.id_toContinuousLinearMap, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- The zero triple of `m × m` matrices is no witness of a failure on `Ē`. -/
theorem not_isFailureWitness_tetrablock_zero :
    ¬ IsFailureWitness.{0, v, w} (closure tetrablock) (distinguishedBoundary tetrablock)
      (fun j => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((0 : Fin 3 → Matrix ι ι ℂ) j)) :=
  fun h => h.2.2.1 isCompleteRationalSpectralSet_tetrablock_zero

end TetrablockZero

/-- The row shape `ℂ¹ ⊕ ℂ²` has size `3`. -/
theorem card_rowShape : Fintype.card (Fin 1 ⊕ Fin 2) = 3 := by simp

/-- The zero triple of `m × m` matrices does not satisfy the condition of
`tetrablockFailureSizes`. -/
theorem not_failure_matrixTriple_zero {ι : Type} [Fintype ι] [DecidableEq ι] :
    ¬ ((∀ i j, Commute (matrixTriple (0 : Fin 3 → Matrix ι ι ℂ) i)
        (matrixTriple (0 : Fin 3 → Matrix ι ι ℂ) j)) ∧
      IsRationalSpectralSet (closure tetrablock) (matrixTriple (0 : Fin 3 → Matrix ι ι ℂ)) ∧
      ¬ IsCompleteRationalSpectralSet (closure tetrablock)
        (matrixTriple (0 : Fin 3 → Matrix ι ι ℂ))) :=
  fun h => h.2.2 isCompleteRationalSpectralSet_tetrablock_zero

/-! ## The tetrablock: the five-clause sizes -/

/-- The matrix sizes with a five-clause witness of the failure on `Ē` (`IsFailureWitness`, with
`bE` the distinguished boundary of the tetrablock). -/
def tetrablockWitnessSizes : Set ℕ :=
  {m | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Fintype.card ι = m ∧
    ∃ M : Fin 3 → Matrix ι ι ℂ,
      IsFailureWitness.{0, v, w} (closure tetrablock) (distinguishedBoundary tetrablock)
        (matrixTriple M)}

/-- A five-clause witness is a failure in the sense of `tetrablockFailureSizes`. -/
theorem tetrablockWitnessSizes_subset :
    tetrablockWitnessSizes.{v, w} ⊆ tetrablockFailureSizes := by
  rintro m ⟨ι, i1, i2, hm, M, hc, hs, hnc, -, -⟩
  exact ⟨ι, i1, i2, hm, M, hc, hs, hnc⟩

/-! ## The tetrablock: `4` is not the least size -/

/-- A member `m < n` of `S` shows that `n` is not the least element of `S`. -/
theorem not_isLeast_of_mem_of_lt {S : Set ℕ} {m n : ℕ} (hm : m ∈ S) (hlt : m < n) :
    ¬ IsLeast S n :=
  fun h => absurd (h.2 hm) (not_le.mpr hlt)

/-- `4` is not the least element of `S₀` once `3 ∈ S₀`. -/
theorem not_isLeast_four_of_three_mem (h : 3 ∈ tetrablockFailureSizes) :
    ¬ IsLeast tetrablockFailureSizes 4 :=
  not_isLeast_of_mem_of_lt h (by norm_num)

/-! ## The hypotheses inside `IsRationalSpectralSet` are satisfiable -/

/-- The denominator `q = 1` has no zero on `Γ₃`. -/
theorem denominator_one_tridisc : ∀ z ∈ closedSymmetrizedTridisc,
    MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ) ≠ 0 := fun z _ => by simp

/-- `C = 0` bounds `|0 / 1|` on `Γ₃`. -/
theorem bound_zero_tridisc : ∀ z ∈ closedSymmetrizedTridisc,
    ‖MvPolynomial.eval z (0 : MvPolynomial (Fin 3) ℂ) /
      MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ)‖ ≤ 0 := fun z _ => by simp

/-- The denominator `q = 1` has no zero on the closed tetrablock. -/
theorem denominator_one_tetrablock : ∀ z ∈ closure tetrablock,
    MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ) ≠ 0 := fun z _ => by simp

/-- `C = 0` bounds `|0 / 1|` on the closed tetrablock. -/
theorem bound_zero_tetrablock : ∀ z ∈ closure tetrablock,
    ‖MvPolynomial.eval z (0 : MvPolynomial (Fin 3) ℂ) /
      MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ)‖ ≤ 0 := fun z _ => by simp

end TridiscTetrablockParrott
