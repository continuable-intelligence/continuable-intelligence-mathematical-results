import Mathlib
import HadwigerAndPlane.MixerPair
import HadwigerAndPlane.MixerGeometric

set_option autoImplicit false

/-!
# Uniform mixing forms, part (ii): the bridge to the parity matrices and the instance

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: "For two distinct labels and any two flavors, every nonzero parity of the
indexed `L_j^{ef}, R_j^{ef}` evaluations between the two point inputs, allowing each matrix in
either order or both, and optionally either or both orders of `E`, has bilinear-part rank at least
`n/5`. [...] The same rank bound holds for the three parities consisting of `E` alone, its reverse
alone, or their sum" (Section 5; the count of parities 389-390). Definitions and proofs are ours,
from mathlib alone; the Lean code of the claim is not used.

* `liftDir_bil_eq_zero_of_rows`: the `β` block of `Q` vanishes when the `β` rows of `Q` vanish.
* `liftDir_bil_single`: the `β` block of a matrix unit.
* `etaGram_sharpBlock`: `etaGram` has no `#` rows or columns (Section 2).
* `sharp_bil_eSharp`: the `# × #` block of `E^#` between `v(s, ·)` and `v(s', ·)` is
  `A_{s,s'} = ∑_ρ (s_ρ + s'_ρ) M_ρ` (eq:E-sharp, Section 2); `sharpA_comm`.
* `parityMat` (the ordered `L, R` evaluations plus `[eb.1] E` of flavor `pr` and `[eb.2] Eᵀ` of
  flavor `pr'`), `parBlock` (`Z` if some `L, R` evaluation occurs, `#` otherwise).
* `pairChi_eq_parity`: `pairChi i (ω, M) = halfBlock ((D_s^β)ᵀ parityMat (D_{s'}^β))`.
* `card_pairIdx`: `|PairIdx g b J| = 2^(2b) 2^(4 J |ℰ|² + 2)` (Section 5).
* `generic_mixers_pair`: lem:generic-mixers (i) and (ii) as one instance of
  `generic_mixers_geometric` with `Ω' = Fin b → Matrix (Fin n) (Fin n) (ZMod 2)`, `c' = 0`, the
  nonempty family `pairChi` of all parities of two distinct labels, `G' = |PairIdx g b J|`.
* `generic_mixers_pair_hyps_witness` (regression guard, not evidence).

No `decide`, `fin_cases` or `omega` in this module.
-/

namespace HadwigerAndPlane

open Matrix

section MixerPairParity

variable {g n b j : ℕ} [NeZero g]

/-- The `β` block `(liftDir w β)ᵀ Q D'` vanishes when the `β` rows of `Q` vanish. -/
theorem liftDir_bil_eq_zero_of_rows (w : SelMono b j → ZMod 2) (β : Block g)
    (Q : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (D' : Matrix (Coord g n b j) (Fin n) (ZMod 2))
    (hQ : ∀ (u : SelMono b j) (i : Fin n) (c : Coord g n b j), Q (u, some (β, i)) c = 0) :
    ((liftDir w β : Matrix (Coord g n b j) (Fin n) (ZMod 2))ᵀ * Q * D' :
      Matrix (Fin n) (Fin n) (ZMod 2)) = 0 := by
  have h : ((liftDir w β : Matrix (Coord g n b j) (Fin n) (ZMod 2))ᵀ * Q :
      Matrix (Fin n) (Coord g n b j) (ZMod 2)) = 0 := by
    ext i c
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    obtain ⟨u, o⟩ := x
    simp only [transpose_apply, liftDir, of_apply]
    split_ifs with ho
    · subst ho
      rw [hQ, mul_zero]
    · rw [zero_mul]
  rw [h, Matrix.zero_mul]

/-- The `β` block of the matrix unit `single a c r`. -/
theorem liftDir_bil_single (w w' : SelMono b j → ZMod 2) (β : Block g) (a c : Coord g n b j)
    (r : ZMod 2) :
    ((liftDir w β : Matrix (Coord g n b j) (Fin n) (ZMod 2))ᵀ * single a c r *
      (liftDir w' β : Matrix (Coord g n b j) (Fin n) (ZMod 2)) :
        Matrix (Fin n) (Fin n) (ZMod 2)) = Matrix.of fun i i' =>
      (if a.2 = some (β, i) then w a.1 else 0) * r *
        (if c.2 = some (β, i') then w' c.1 else 0) := by
  ext i i'
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [liftDir]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · intro y _ hy
    rw [Matrix.mul_apply]
    simp [Ne.symm hy]
  · simp

/-- `etaGram` has no `#` rows or columns (Section 2). -/
theorem etaGram_sharpBlock {r₀ : ℕ} (pr : Fin r₀ → Fin n × Fin n) (u : SelMono b j) (i : Fin n)
    (c : Coord g n b j) :
    etaGram j pr (u, some (Sum.inr 1, i)) c = 0 ∧ etaGram j pr c (u, some (Sum.inr 1, i)) = 0 := by
  constructor <;>
  simp [etaGram, Matrix.sum_apply, Matrix.add_apply, Matrix.single]

/-- `A_{s', s} = A_{s, s'}`. -/
theorem sharpA_comm (s s' : Fin b → ZMod 2) (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2)) :
    sharpA s' s Ms = sharpA s s' Ms := by
  simp only [sharpA, LinearMap.coe_mk, AddHom.coe_mk, add_comm]

/-- eq:E-sharp on the `# × #` block (Section 2): `(D_s^#)ᵀ E^# D_{s'}^# = A_{s,s'}`. -/
theorem sharp_bil_eSharp (hj : 1 ≤ j) (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2))
    (s s' : Fin b → ZMod 2) :
    ((blockDir s (Sum.inr 1) : Matrix (Coord g n b j) (Fin n) (ZMod 2))ᵀ * eSharp (g := g) hj Ms *
      (blockDir s' (Sum.inr 1) : Matrix (Coord g n b j) (Fin n) (ZMod 2)) :
        Matrix (Fin n) (Fin n) (ZMod 2)) = sharpA s s' Ms := by
  ext k k'
  simp only [eSharp, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_add, Matrix.add_mul, blockDir,
    liftDir_bil_single, Matrix.sum_apply, Matrix.add_apply, of_apply, sharpC]
  simp only [sharpA, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp [selEval_mono1, selEval_sel0, Finset.sum_add_distrib, mul_add, mul_comm]

/-- The parity matrix: the ordered `L, R` evaluations, `[eb.1] E` of flavor `pr`, and
`[eb.2] Eᵀ` of flavor `pr'`. -/
def parityMat (hj : 1 ≤ j) {r₀ r₁ : ℕ} (pr : Fin r₀ → Fin n × Fin n)
    (pr' : Fin r₁ → Fin n × Fin n) {J : ℕ} (T : MatIdx g J → Bool × Bool) (eb : Bool × Bool)
    (ω : MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) :=
  ordLin T ω + (if eb.1 then eGram hj pr Ms else 0) + (if eb.2 then (eGram hj pr' Ms)ᵀ else 0)

/-- The block read by a parity: `Z` when some `L, R` evaluation occurs, `#` otherwise. -/
def parBlock {J : ℕ} (T : MatIdx g J → Bool × Bool) : Block g := by
  classical
  exact if ∃ k, T k ≠ (false, false) then Sum.inr 2 else Sum.inr 1

/-- The read-off `pairChi` of a parity is the half block of the `β` block of its parity matrix,
`β = Z` when some `L, R` evaluation occurs (`E` has no `Z` rows or columns, `eGram_zBlock`) and
`β = #` otherwise (`etaGram` has no `#` entries; the `#` block of `E^#` is `A_{s,s'}`, and the
reverse order of `E` gives `A_{s,s'}ᵀ`). Every flavor pair `pr, pr'`. -/
theorem pairChi_eq_parity (hj : 1 ≤ j) {r₀ r₁ : ℕ} (pr : Fin r₀ → Fin n × Fin n)
    (pr' : Fin r₁ → Fin n × Fin n) {J : ℕ} (i : PairIdx g b J)
    (ω : MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2)) :
    pairChi i (ω, Ms) = halfBlock
      ((blockDir i.1 (parBlock i.2.2.1) : Matrix (Coord g n b j) (Fin n) (ZMod 2))ᵀ *
        parityMat hj pr pr' i.2.2.1 i.2.2.2 ω Ms *
        (blockDir i.2.1 (parBlock i.2.2.1) : Matrix (Coord g n b j) (Fin n) (ZMod 2))) := by
  obtain ⟨s, s', T, eb⟩ := i
  dsimp only
  by_cases hT : ∃ k, T k ≠ (false, false)
  · have hE : ∀ (Q : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)),
        (∀ (u : SelMono b j) (i : Fin n) (c : Coord g n b j), Q (u, some (Sum.inr 2, i)) c = 0) →
        ((blockDir s (Sum.inr 2) : Matrix (Coord g n b j) (Fin n) (ZMod 2))ᵀ * Q *
          (blockDir s' (Sum.inr 2) : Matrix (Coord g n b j) (Fin n) (ZMod 2)) :
            Matrix (Fin n) (Fin n) (ZMod 2)) = 0 :=
      fun Q hQ => liftDir_bil_eq_zero_of_rows _ _ Q _ hQ
    have h1 := hE (eGram hj pr Ms) fun u i c => (eGram_zBlock hj pr Ms u i c).1
    have h2 := hE (eGram hj pr' Ms)ᵀ fun u i c => (eGram_zBlock hj pr' Ms u i c).2
    rw [pairChi, if_pos hT, parBlock, if_pos hT, parityMat]
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, bilBlock, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mul_add, Matrix.add_mul]
    congr 1
    obtain ⟨_ | _, _ | _⟩ := eb <;> simp [h1, h2]
  · have hT' : ∀ k, T k = (false, false) := fun k => by
      by_contra h
      exact hT ⟨k, h⟩
    have hE : ∀ (Q : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)),
        (∀ (u : SelMono b j) (i : Fin n) (c : Coord g n b j), Q (u, some (Sum.inr 1, i)) c = 0) →
        ((blockDir s (Sum.inr 1) : Matrix (Coord g n b j) (Fin n) (ZMod 2))ᵀ * Q *
          (blockDir s' (Sum.inr 1) : Matrix (Coord g n b j) (Fin n) (ZMod 2)) :
            Matrix (Fin n) (Fin n) (ZMod 2)) = 0 :=
      fun Q hQ => liftDir_bil_eq_zero_of_rows _ _ Q _ hQ
    have h1 := hE (etaGram j pr) fun u i c => (etaGram_sharpBlock pr u i c).1
    have h2 := hE (etaGram j pr')ᵀ fun u i c => (etaGram_sharpBlock pr' u i c).2
    have h3 := sharp_bil_eSharp (g := g) hj Ms s s'
    have h4 : ((blockDir s (Sum.inr 1) : Matrix (Coord g n b j) (Fin n) (ZMod 2))ᵀ *
        (eSharp (g := g) hj Ms)ᵀ *
        (blockDir s' (Sum.inr 1) : Matrix (Coord g n b j) (Fin n) (ZMod 2)) :
          Matrix (Fin n) (Fin n) (ZMod 2)) = (sharpA s s' Ms)ᵀ := by
      rw [← sharpA_comm, ← sharp_bil_eSharp (g := g) hj Ms s' s]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [pairChi, if_neg hT, parBlock, if_neg hT, parityMat, ordLin_zero T hT']
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, eOrdLin, LinearMap.coe_mk,
      AddHom.coe_mk]
    congr 1
    obtain ⟨_ | _, _ | _⟩ := eb <;>
      simp [eGram, transpose_add, Matrix.mul_add, Matrix.add_mul, h1, h2, h3, h4]

/-- `card (PairIdx g b J) = 2^(2b) · 2^(4 J |ℰ|² + 2)` (Section 5). -/
theorem card_pairIdx (J : ℕ) :
    Nat.card (PairIdx g b J) =
      2 ^ (2 * b) * 2 ^ (4 * J * Fintype.card (Component g) ^ 2 + 2) := by
  simp only [PairIdx, MatIdx, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod]
  rw [show (2 : ℕ) * 2 = 2 ^ 2 by norm_num]
  simp only [← pow_mul, ← pow_add]
  congr 1
  ring

/-- Lem:generic-mixers (i) and (ii) (Section 5): an instance of `generic_mixers_geometric` with the
matrices `M_ρ` of `E` as the extra space, `c' = 0`, the family `pairChi` over all parities of two
distinct labels, and `G' = 2^(2b) 2^(4 J |ℰ|² + 2)`. -/
theorem generic_mixers_pair (hg : Odd g) (hg2 : 2 ≤ g) (hj : 1 ≤ j) {J K s : ℕ}
    (hA : 2 * Fintype.card (SelMono b j) * K * (g ^ 2 + 3) < s + 1)
    (hn : mixerN0 2 (2 * Fintype.card (SelMono b j) * K * (g ^ 2 + 3)) s
      (max (4 * J * Fintype.card (Component g) * K) (s + 1)) (2 * J * K ^ 2) 0
      ((K + 1) ^ Fintype.card (Component g) * 2 ^ (2 * Fintype.card (SelMono b j) * K) * g *
        2 ^ b) (2 ^ (2 * b) * 2 ^ (4 * J * Fintype.card (Component g) ^ 2 + 2)) ≤ n) :
    ∃ ω : (MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) ×
        (Fin b → Matrix (Fin n) (Fin n) (ZMod 2)),
      (∀ x : cutProfileSpace g n b j, x ≠ 0 → ∑ e, (x.1 e).rank ≤ K →
        ∀ (l : ZMod g) (s' : Fin b → ZMod 2) {r₀ : ℕ} (pr : Fin r₀ → Fin n × Fin n)
          {z₀ : BaseCoord g n → ZMod 2} (hz : AdmissibleAt l z₀),
          2 * (J - s) ≤ (polarMatrix (atomQuad hg pr (omL ω.1) (omR ω.1) x l s' hz)).rank) ∧
      ∀ i : PairIdx g b J, i.1 ≠ i.2.1 →
        ((∃ k, i.2.2.1 k ≠ (false, false)) ∨ i.2.2.2 ≠ (false, false)) →
        ∀ {r₀ r₁ : ℕ} (pr : Fin r₀ → Fin n × Fin n) (pr' : Fin r₁ → Fin n × Fin n),
          (n + 4) / 5 - 1 < (halfBlock
            ((blockDir i.1 (parBlock i.2.2.1) : Matrix (Coord g n b j) (Fin n) (ZMod 2))ᵀ *
              parityMat hj pr pr' i.2.2.1 i.2.2.2 ω.1 ω.2 *
              (blockDir i.2.1 (parBlock i.2.2.1) :
                Matrix (Coord g n b j) (Fin n) (ZMod 2)))).rank := by
  classical
  have : Fintype (PairIdx g b J) := Fintype.ofFinite _
  let I' : Finset (PairIdx g b J) := Finset.univ.filter fun i =>
    i.1 ≠ i.2.1 ∧ ((∃ k, i.2.2.1 k ≠ (false, false)) ∨ i.2.2.2 ≠ (false, false))
  have hχ : ∀ i ∈ I', n / 2 * (n / 2) ≤
      0 + Module.finrank (ZMod 2) (LinearMap.range (pairChi (n := n) (j := j) i)) :=
    fun i hi => pairChi_codim hj i (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2
  have hI' : I'.card ≤ 2 ^ (2 * b) * 2 ^ (4 * J * Fintype.card (Component g) ^ 2 + 2) :=
    (Finset.card_filter_le _ _).trans
      (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_pairIdx])
  obtain ⟨ω, h1, h2⟩ := generic_mixers_geometric hg hg2 I' (fun i => pairChi i) hχ hI' hA hn
  refine ⟨ω, h1, fun i hs hT r₀ r₁ pr pr' => ?_⟩
  have h := h2 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, hT⟩)
  rwa [← pairChi_eq_parity hj pr pr' i ω.1 ω.2]

omit [NeZero g] in
/-- Satisfiability of the hypotheses of `generic_mixers_pair` (regression guard, not evidence):
`g = 3`, `j = 1`, the rate condition at the source's `s₀` (as in
`generic_mixers_geometric_hyps_witness`), and a parity of the nonempty part-(ii) family:
on `b = 1` the labels `0 ≠ 1` with the parity `E` alone. The threshold `hn` holds at
`n = mixerN0 …` itself. -/
theorem generic_mixers_pair_hyps_witness (p K : ℕ) :
    Odd 3 ∧ 2 ≤ 3 ∧ 1 ≤ 1 ∧
      2 * p * K * (3 ^ 2 + 3) < 4 * (10 * (K + 1) * p * (3 ^ 2 + 5)) + 1 ∧
      ∃ i : PairIdx 3 1 0, i.1 ≠ i.2.1 ∧
        ((∃ k, i.2.2.1 k ≠ (false, false)) ∨ i.2.2.2 ≠ (false, false)) :=
  ⟨⟨1, rfl⟩, by norm_num, le_rfl, profile_rate_lt p K 3,
    ⟨(fun _ => 0, fun _ => 1, fun _ => (false, false), (true, false)),
      fun h => zero_ne_one (congrFun h 0), Or.inr (by simp)⟩⟩

end MixerPairParity

end HadwigerAndPlane
