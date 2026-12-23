import Mathlib
import HadwigerAndPlane.CutGram
import HadwigerAndPlane.MixerGeometric

set_option autoImplicit false

/-!
# Uniform mixing forms, part (ii): the pair read-off

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: "For two distinct labels and any two flavors, every nonzero parity of the
indexed `L_j^{ef}, R_j^{ef}` evaluations between the two point inputs, allowing each matrix in
either order or both, and optionally either or both orders of `E`, has bilinear-part rank at least
`n/5`. [...] The same rank bound holds for the three parities consisting of `E` alone, its reverse
alone, or their sum" (Section 5; proof 364-395). Definitions and proofs are ours, from mathlib
alone; the Lean code of the claim is not used.

* `liftDir w β`, `blockDir s β` (`D_s^β`, the `β` directions of `v(s, ·)`; `zDir s = blockDir s Z`),
  with the law `liftDir_transpose_mul`: `(liftDir w β)ᵀ liftDir w' β = (∑_u w_u w'_u) 1`.
* `selW hj ρ t = 1_{ρ} + t 1_∅` and `selW_block`: `(liftDir (selW hj ρ t) Z)ᵀ D_s^Z = (s_ρ + t) 1`.
* `block_solve`: from `Pᵀ D = 1`, `P'ᵀ D' = 1`, `P'ᵀ D = 0`, the matrix `L₀ = P Y P'ᵀ` has
  `Dᵀ L₀ D' = Y` and `Dᵀ L₀ᵀ D' = 0` (the two orders of one matrix are read independently).
* `halfBlock` (rows `i`, columns `n/2 + i`), `extHalf` (extension by zero), `halfBlock_extHalf`,
  `halfBlock_extHalf_transpose` (disjoint row and column indices, Section 5).
* `ordLin T` (the ordered evaluations `∑_k ([T_k.1] ω_k + [T_k.2] ω_kᵀ)`; the reverse order
  `v(s')ᵀ Q v(s) = v(s)ᵀ Qᵀ v(s')`), `eOrdLin eb` (the orders of `E`), `sharpA s s'`
  (`A_{s,s'} = ∑_ρ (s_ρ + s'_ρ) M_ρ`, Section 5), `PairIdx`, and `pairChi`: the `Z × Z` half block
  of the ordered evaluations when some `L, R` evaluation occurs, the half block of
  `[eb.1] A_{s,s'} + [eb.2] A_{s,s'}ᵀ` otherwise.
* `readoff_pair_surjective`: `1 ≤ j`, `s ≠ s'`, a nonzero parity `⇒` `pairChi` is surjective.
* `pairChi_codim`: the slot `hχ` of `generic_mixers_geometric` with `c' = 0`.
* `readoff_pair_surjective_hyps_witness`: `j = 1`, two distinct labels on `Fin 1`, the parity
  `E` alone (regression guard, not evidence).

One `decide` (in `exists_add_eq_one`, on the fixed statement `∀ a c : ZMod 2, a ≠ c → a + c = 1`
over the four pairs of `ZMod 2`); no `fin_cases` or `omega` in this module.
-/

namespace HadwigerAndPlane

open Matrix

section MixerPair

variable {g n b j : ℕ} [NeZero g]

/-- Columns `i` carrying selector weights `w` on the coordinates `(u, β_i)` of one block `β`. -/
def liftDir (w : SelMono b j → ZMod 2) (β : Block g) : Matrix (Coord g n b j) (Fin n) (ZMod 2) :=
  Matrix.of fun c i => if c.2 = some (β, i) then w c.1 else 0

/-- `D_s^β`: the `β` directions of `v(s, ·)`; column `i` is `p_s` on the coordinates `(u, β_i)`. -/
def blockDir (s : Fin b → ZMod 2) (β : Block g) : Matrix (Coord g n b j) (Fin n) (ZMod 2) :=
  liftDir (selEval s) β

omit [NeZero g] in
theorem zDir_eq_blockDir (s : Fin b → ZMod 2) :
    (zDir s : Matrix (Coord g n b j) (Fin n) (ZMod 2)) = blockDir s (Sum.inr 2) := rfl

/-- The law `(liftDir w β)ᵀ liftDir w' β = (∑_u w_u w'_u) 1`. -/
theorem liftDir_transpose_mul (w w' : SelMono b j → ZMod 2) (β : Block g) :
    (liftDir (n := n) w β)ᵀ * liftDir (n := n) w' β =
      (∑ u, w u * w' u) • (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  ext i i'
  have h : ∀ u : SelMono b j, ∑ o : Option (BaseCoord g n),
      (if o = some (β, i) then w u else 0) * (if o = some (β, i') then w' u else 0) =
        if i = i' then w u * w' u else 0 := by
    intro u
    rw [Finset.sum_eq_single (some (β, i))]
    · by_cases hii : i = i' <;> simp [hii]
    · intro o _ ho
      simp [ho]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, liftDir, Matrix.of_apply, h, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hii : i = i' <;> simp [hii]

/-- Selector weights `1_{ρ} + t · 1_∅`. -/
def selW (hj : 1 ≤ j) (ρ : Fin b) (t : ZMod 2) : SelMono b j → ZMod 2 :=
  Pi.single (mono1 hj ρ) 1 + t • Pi.single sel0 1

theorem selW_dot (hj : 1 ≤ j) (ρ : Fin b) (t : ZMod 2) (s : Fin b → ZMod 2) :
    ∑ u, selW hj ρ t u * selEval s u = s ρ + t := by
  simp [selW, Pi.single_apply, add_mul, Finset.sum_add_distrib, selEval_mono1, selEval_sel0]

theorem selW_block (hj : 1 ≤ j) (ρ : Fin b) (t : ZMod 2) (s : Fin b → ZMod 2) :
    (liftDir (selW hj ρ t) (Sum.inr 2) : Matrix (Coord g n b j) (Fin n) (ZMod 2))ᵀ *
        (blockDir s (Sum.inr 2) : Matrix (Coord g n b j) (Fin n) (ZMod 2)) =
      (s ρ + t) • (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  rw [blockDir, liftDir_transpose_mul, selW_dot]

omit [NeZero g] in
/-- With `Pᵀ D = 1`, `P'ᵀ D' = 1`, `P'ᵀ D = 0`, the matrix `L₀ = P Y P'ᵀ` has `Dᵀ L₀ D' = Y` and
`Dᵀ L₀ᵀ D' = 0`. -/
theorem block_solve {α m : Type*} [Fintype α] [Fintype m] [DecidableEq m]
    (D D' P P' : Matrix α m (ZMod 2)) (Y : Matrix m m (ZMod 2)) (h1 : Pᵀ * D = 1)
    (h3 : P'ᵀ * D' = 1) (h4 : P'ᵀ * D = 0) :
    Dᵀ * (P * Y * P'ᵀ) * D' = Y ∧ Dᵀ * (P * Y * P'ᵀ)ᵀ * D' = 0 := by
  constructor
  · calc Dᵀ * (P * Y * P'ᵀ) * D' = (Pᵀ * D)ᵀ * Y * (P'ᵀ * D') := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Y := by rw [h1, h3, transpose_one, Matrix.one_mul, Matrix.mul_one]
  · calc Dᵀ * (P * Y * P'ᵀ)ᵀ * D' = (P'ᵀ * D)ᵀ * Yᵀ * (Pᵀ * D') := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 0 := by rw [h4, transpose_zero, Matrix.zero_mul, Matrix.zero_mul]

/-- The bilinear block `Q ↦ Dᵀ Q D'`. -/
def bilBlock (D D' : Matrix (Coord g n b j) (Fin n) (ZMod 2)) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) →ₗ[ZMod 2]
      Matrix (Fin n) (Fin n) (ZMod 2) where
  toFun Q := Dᵀ * Q * D'
  map_add' Q Q' := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r Q := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Row `i` of the half block. -/
def halfRow (n : ℕ) (i : Fin (n / 2)) : Fin n := ⟨i, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩

/-- Column `n/2 + i` of the half block. -/
def halfCol (n : ℕ) (i : Fin (n / 2)) : Fin n :=
  ⟨n / 2 + i, (Nat.add_lt_add_left i.2 (n / 2)).trans_le
    (by rw [← mul_two]; exact Nat.div_mul_le_self n 2)⟩

theorem halfRow_injective (n : ℕ) : Function.Injective (halfRow n) := fun _ _ h =>
  Fin.ext (by simpa [halfRow] using congrArg Fin.val h)

theorem halfCol_injective (n : ℕ) : Function.Injective (halfCol n) := fun _ _ h =>
  Fin.ext (by simpa [halfCol] using congrArg Fin.val h)

theorem halfRow_ne_halfCol (n : ℕ) (i i' : Fin (n / 2)) : halfRow n i ≠ halfCol n i' := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [halfRow, halfCol] at h1
  exact absurd i.2 (by rw [h1]; exact Nat.not_lt.2 (Nat.le_add_right _ _))

/-- The `⌊n/2⌋` square block with disjoint row and column indices (Section 5). -/
def halfBlock :
    Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin (n / 2)) (Fin (n / 2)) (ZMod 2) where
  toFun Y := Y.submatrix (halfRow n) (halfCol n)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem halfBlock_apply (Y : Matrix (Fin n) (Fin n) (ZMod 2)) (i i' : Fin (n / 2)) :
    halfBlock Y i i' = Y (halfRow n i) (halfCol n i') := rfl

/-- The extension of a half-block matrix by zero. -/
noncomputable def extHalf (Y₀ : Matrix (Fin (n / 2)) (Fin (n / 2)) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun a a' =>
    Function.extend (halfRow n) (fun i => Function.extend (halfCol n) (Y₀ i) 0 a') 0 a

theorem halfBlock_extHalf (Y₀ : Matrix (Fin (n / 2)) (Fin (n / 2)) (ZMod 2)) :
    halfBlock (extHalf Y₀) = Y₀ := by
  ext i i'
  rw [halfBlock_apply, extHalf, of_apply, (halfRow_injective n).extend_apply,
    (halfCol_injective n).extend_apply]

theorem halfBlock_extHalf_transpose (Y₀ : Matrix (Fin (n / 2)) (Fin (n / 2)) (ZMod 2)) :
    halfBlock (extHalf Y₀)ᵀ = 0 := by
  ext i i'
  rw [halfBlock_apply, transpose_apply, extHalf, of_apply,
    Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => halfRow_ne_halfCol n k i' hk]
  rfl

/-- The ordered evaluations of a parity: `∑_k ([T_k.1] ω_k + [T_k.2] ω_kᵀ)`; the reverse order
`v(s')ᵀ Q v(s)` is `v(s)ᵀ Qᵀ v(s')`. -/
def ordLin {J : ℕ} (T : MatIdx g J → Bool × Bool) :
    (MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) →ₗ[ZMod 2]
      Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) where
  toFun ω := ∑ k, ((if (T k).1 then ω k else 0) + (if (T k).2 then (ω k)ᵀ else 0))
  map_add' ω ω' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    generalize T k = t
    obtain ⟨_ | _, _ | _⟩ := t <;> simp [transpose_add, add_add_add_comm]
  map_smul' r ω := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    generalize T k = t
    obtain ⟨_ | _, _ | _⟩ := t <;> simp [transpose_smul]

theorem ordLin_single {J : ℕ} (T : MatIdx g J → Bool × Bool) (k₀ : MatIdx g J)
    (L : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    ordLin T (Pi.single k₀ L) = (if (T k₀).1 then L else 0) + (if (T k₀).2 then Lᵀ else 0) := by
  simp only [ordLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ordLin_zero {J : ℕ} (T : MatIdx g J → Bool × Bool)
    (hT : ∀ k, T k = (false, false))
    (ω : MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) : ordLin T ω = 0 := by
  simp [ordLin, hT]

/-- The orders of `E`: `[eb.1] A + [eb.2] Aᵀ`. -/
def eOrdLin (eb : Bool × Bool) :
    Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) where
  toFun A := (if eb.1 then A else 0) + (if eb.2 then Aᵀ else 0)
  map_add' A A' := by
    obtain ⟨_ | _, _ | _⟩ := eb <;> simp [transpose_add, add_add_add_comm]
  map_smul' r A := by
    obtain ⟨_ | _, _ | _⟩ := eb <;> simp [transpose_smul]

/-- `A_{s,s'} = ∑_ρ (s_ρ + s'_ρ) M_ρ` (Section 5). -/
def sharpA (s s' : Fin b → ZMod 2) :
    (Fin b → Matrix (Fin n) (Fin n) (ZMod 2)) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) where
  toFun Ms := ∑ ρ, (s ρ + s' ρ) • Ms ρ
  map_add' Ms Ms' := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' r Ms := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ρ _ => smul_comm _ _ _

/-- The index of one parity: two labels, the orders of each `L, R` matrix, the orders of `E`. -/
abbrev PairIdx (g b J : ℕ) :=
  (Fin b → ZMod 2) × (Fin b → ZMod 2) × (MatIdx g J → Bool × Bool) × (Bool × Bool)

/-- The part-(ii) read-off of one parity on the half block: the `Z × Z` block of the ordered
evaluations when some `L, R` evaluation occurs, the `# × #` block of `E` otherwise. -/
def pairChi {J : ℕ} (i : PairIdx g b J) :
    ((MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) ×
      (Fin b → Matrix (Fin n) (Fin n) (ZMod 2))) →ₗ[ZMod 2]
      Matrix (Fin (n / 2)) (Fin (n / 2)) (ZMod 2) :=
  if ∃ k, i.2.2.1 k ≠ (false, false) then
    halfBlock ∘ₗ bilBlock (blockDir i.1 (Sum.inr 2)) (blockDir i.2.1 (Sum.inr 2)) ∘ₗ
      ordLin i.2.2.1 ∘ₗ LinearMap.fst _ _ _
  else halfBlock ∘ₗ eOrdLin i.2.2.2 ∘ₗ sharpA i.1 i.2.1 ∘ₗ LinearMap.snd _ _ _

/-- Distinct labels differ at a selector bit: `s_ρ + s'_ρ = 1`. -/
theorem exists_add_eq_one {s s' : Fin b → ZMod 2} (hs : s ≠ s') : ∃ ρ, s ρ + s' ρ = 1 := by
  obtain ⟨ρ, hρ⟩ := Function.ne_iff.1 hs
  have key : ∀ a c : ZMod 2, a ≠ c → a + c = 1 := by decide
  exact ⟨ρ, key _ _ hρ⟩

/-- (Section 5): for distinct labels every nonzero parity reads off the half block surjectively. -/
theorem readoff_pair_surjective (hj : 1 ≤ j) {J : ℕ} (i : PairIdx g b J)
    (hs : i.1 ≠ i.2.1) (hT : (∃ k, i.2.2.1 k ≠ (false, false)) ∨ i.2.2.2 ≠ (false, false)) :
    Function.Surjective (pairChi (n := n) (j := j) i) := by
  obtain ⟨s, s', T, eb⟩ := i
  dsimp only at hs hT
  obtain ⟨ρ, hρ⟩ := exists_add_eq_one hs
  intro Y₀
  by_cases hT0 : ∃ k, T k ≠ (false, false)
  · obtain ⟨k₀, hk₀⟩ := hT0
    have h1 := selW_block (g := g) (n := n) hj ρ (s' ρ) s
    rw [hρ, one_smul] at h1
    have h3 := selW_block (g := g) (n := n) hj ρ (s ρ) s'
    rw [add_comm, hρ, one_smul] at h3
    have h4 := selW_block (g := g) (n := n) hj ρ (s ρ) s
    rw [CharTwo.add_self_eq_zero, zero_smul] at h4
    obtain ⟨hL, hLT⟩ := block_solve _ _ _ _ (extHalf Y₀) h1 h3 h4
    generalize liftDir (g := g) (n := n) (selW hj ρ (s' ρ)) (Sum.inr 2) * extHalf Y₀ *
      (liftDir (g := g) (n := n) (selW hj ρ (s ρ)) (Sum.inr 2))ᵀ = L₀ at hL hLT
    refine ⟨(Pi.single k₀ (if (T k₀).1 then L₀ else L₀ᵀ), 0), ?_⟩
    rw [pairChi, if_pos ⟨k₀, hk₀⟩]
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, ordLin_single, bilBlock,
      LinearMap.coe_mk, AddHom.coe_mk]
    generalize T k₀ = t at hk₀
    obtain ⟨_ | _, _ | _⟩ := t
    · exact absurd rfl hk₀
    · simp only [Bool.false_eq_true, if_false, if_true, transpose_transpose, zero_add]
      rw [hL]
      exact halfBlock_extHalf Y₀
    · simp only [Bool.false_eq_true, if_false, if_true, add_zero]
      rw [hL]
      exact halfBlock_extHalf Y₀
    · simp only [if_true, Matrix.add_mul, Matrix.mul_add]
      rw [hL, hLT, add_zero]
      exact halfBlock_extHalf Y₀
  · have hT' : ∀ k, T k = (false, false) := by
      intro k
      by_contra h
      exact hT0 ⟨k, h⟩
    have heb : eb ≠ (false, false) := hT.resolve_left hT0
    refine ⟨(0, Pi.single ρ (if eb.1 then (extHalf Y₀) else (extHalf Y₀)ᵀ)), ?_⟩
    rw [pairChi, if_neg hT0]
    have hA : sharpA s s' (Pi.single ρ (if eb.1 then extHalf Y₀ else (extHalf Y₀)ᵀ)) =
        if eb.1 then extHalf Y₀ else (extHalf Y₀)ᵀ := by
      simp only [sharpA, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ρ]
      · rw [Pi.single_eq_same, hρ, one_smul]
      · intro ρ' _ hρ'
        rw [Pi.single_eq_of_ne hρ', smul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, hA, eOrdLin, LinearMap.coe_mk,
      AddHom.coe_mk]
    obtain ⟨_ | _, _ | _⟩ := eb
    · exact absurd rfl heb
    · simp only [Bool.false_eq_true, if_false, if_true, zero_add, transpose_transpose]
      exact halfBlock_extHalf Y₀
    · simp only [Bool.false_eq_true, if_false, if_true, add_zero]
      exact halfBlock_extHalf Y₀
    · simp only [if_true, map_add]
      rw [halfBlock_extHalf, halfBlock_extHalf_transpose, add_zero]

/-- The slot `hχ` of `generic_mixers_geometric` with `c' = 0`: the read-off of every nonzero parity
of two distinct labels has full rank `⌊n/2⌋²`. -/
theorem pairChi_codim (hj : 1 ≤ j) {J : ℕ} (i : PairIdx g b J)
    (hs : i.1 ≠ i.2.1) (hT : (∃ k, i.2.2.1 k ≠ (false, false)) ∨ i.2.2.2 ≠ (false, false)) :
    n / 2 * (n / 2) ≤
      0 + Module.finrank (ZMod 2) (LinearMap.range (pairChi (n := n) (j := j) i)) := by
  rw [LinearMap.range_eq_top.2 (readoff_pair_surjective hj i hs hT), finrank_top,
    Module.finrank_matrix]
  simp

omit [NeZero g] in
/-- Satisfiability of the hypotheses of `readoff_pair_surjective` (regression guard, not evidence):
`j = 1`, two distinct labels on `Fin 1`, and the parity of `E` alone. -/
theorem readoff_pair_surjective_hyps_witness :
    1 ≤ 1 ∧ (fun _ : Fin 1 => (0 : ZMod 2)) ≠ (fun _ => 1) ∧
      ((true, false) : Bool × Bool) ≠ (false, false) :=
  ⟨le_rfl, fun h => zero_ne_one (congrFun h 0), by simp⟩

end MixerPair

end HadwigerAndPlane
