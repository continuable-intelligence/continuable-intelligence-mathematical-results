import Mathlib
import HadwigerAndPlane.MixerCount

set_option autoImplicit false

/-!
# Uniform mixing forms with a row count per index

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the geometric read-off of a tag-`l` atom has at most `m₀ = 4 J (g - 1) K`
formal variables (Section 5), one count per index. Definitions and proofs are ours, from mathlib
alone; the Lean code of the claim is not used.

`generic_mixers_large_n` takes one row count `m₀` for every index. Padding a read-off with zero
rows would break its codimension hypothesis, so the missing rows are filled by fresh uniform rows
of a shared padding matrix `ξ`:

* `topIncl`, `botIncl`: the inclusions of the first `a` and of the last `m₀ - a` rows, with
  `topIncl_transpose_mul_self`, `botIncl_transpose_mul_self`, `topIncl_transpose_mul_botIncl`.
* `padRead`: `(ω, ξ) ↦ top * φ ω + bot * botᵀ * ξ`; `finrank_range_padRead` (the codimension is
  kept), `rank_padRead_le` (the rank grows by at most `m₀ - a`), `padRead_conj` (the padded
  form `top * P * topᵀ` reads the same quadratic part).
* `generic_mixers_rows`: `generic_mixers_large_n` with `m i ≤ m₀` rows at index `i`.
* `generic_mixers_rows_hyps_witness`: the hypotheses hold at one fixed instance with `m i = 1 < 2
  = m₀` (regression guard, not evidence).
-/

namespace HadwigerAndPlane

open Matrix

section MixerRows

variable {K : Type*} [Field K]

/-- The inclusion of the first `a` rows among `m₀` rows. -/
def topIncl (K : Type*) [Field K] (m₀ a : ℕ) : Matrix (Fin m₀) (Fin a) K :=
  Matrix.of fun r k => if (r : ℕ) = k then 1 else 0

/-- The inclusion of the last `m₀ - a` rows among `m₀` rows. -/
def botIncl (K : Type*) [Field K] (m₀ a : ℕ) : Matrix (Fin m₀) (Fin (m₀ - a)) K :=
  Matrix.of fun r k => if (r : ℕ) = a + k then 1 else 0

/-- A sum over `Fin m₀` of a term supported at the row with value `j < m₀`. -/
theorem sum_fin_ite_val_eq {m₀ j : ℕ} (hj : j < m₀) (f : Fin m₀ → K) :
    (∑ r : Fin m₀, if (r : ℕ) = j then f r else 0) = f ⟨j, hj⟩ := by
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem topIncl_transpose_mul_self {m₀ a : ℕ} (h : a ≤ m₀) :
    (topIncl K m₀ a)ᵀ * topIncl K m₀ a = 1 := by
  ext k k'
  simp only [mul_apply, transpose_apply, topIncl, of_apply, ite_mul, one_mul, zero_mul]
  rw [sum_fin_ite_val_eq (K := K) (by omega : (k : ℕ) < m₀), one_apply]
  simp only [Fin.val_inj]

theorem botIncl_transpose_mul_self {m₀ a : ℕ} :
    (botIncl K m₀ a)ᵀ * botIncl K m₀ a = 1 := by
  ext k k'
  simp only [mul_apply, transpose_apply, botIncl, of_apply, ite_mul, one_mul, zero_mul]
  rw [sum_fin_ite_val_eq (K := K) (by omega : a + (k : ℕ) < m₀), one_apply]
  simp only [Nat.add_left_cancel_iff, Fin.val_inj]

theorem topIncl_transpose_mul_botIncl {m₀ a : ℕ} (h : a ≤ m₀) :
    (topIncl K m₀ a)ᵀ * botIncl K m₀ a = 0 := by
  ext k k'
  simp only [mul_apply, transpose_apply, topIncl, botIncl, of_apply, ite_mul, one_mul,
    zero_mul]
  rw [sum_fin_ite_val_eq (K := K) (by omega : (k : ℕ) < m₀), Matrix.zero_apply, if_neg]
  change ¬ ((k : ℕ) = a + (k' : ℕ))
  have := k.isLt
  omega

/-- Subadditivity of the rank. -/
theorem rank_add_le_add {m n : ℕ} (M N : Matrix (Fin m) (Fin n) K) :
    (M + N).rank ≤ M.rank + N.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

variable {Ω : Type*} [AddCommGroup Ω] [Module K Ω]

/-- The padded read-off: the first `a` rows read `φ ω`, the last `m₀ - a` rows read the
padding matrix `ξ`. -/
def padRead (m₀ : ℕ) {a n : ℕ} (φ : Ω →ₗ[K] Matrix (Fin a) (Fin n) K) :
    Ω × Matrix (Fin m₀) (Fin n) K →ₗ[K] Matrix (Fin m₀) (Fin n) K where
  toFun p := topIncl K m₀ a * φ p.1 + botIncl K m₀ a * (botIncl K m₀ a)ᵀ * p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Matrix.mul_add]
    abel
  map_smul' t p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Matrix.mul_smul, smul_add,
      RingHom.id_apply]

theorem padRead_apply (m₀ : ℕ) {a n : ℕ} (φ : Ω →ₗ[K] Matrix (Fin a) (Fin n) K)
    (p : Ω × Matrix (Fin m₀) (Fin n) K) :
    padRead m₀ φ p = topIncl K m₀ a * φ p.1 + botIncl K m₀ a * (botIncl K m₀ a)ᵀ * p.2 := rfl

theorem topIncl_transpose_mul_padRead {m₀ a n : ℕ} (h : a ≤ m₀)
    (φ : Ω →ₗ[K] Matrix (Fin a) (Fin n) K) (p : Ω × Matrix (Fin m₀) (Fin n) K) :
    (topIncl K m₀ a)ᵀ * padRead m₀ φ p = φ p.1 := by
  rw [padRead_apply, Matrix.mul_add, ← Matrix.mul_assoc, topIncl_transpose_mul_self h,
    Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, topIncl_transpose_mul_botIncl h,
    Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- The padded form reads the same quadratic part: `φ'ᵀ (top P topᵀ) φ' = φᵀ P φ`. -/
theorem padRead_conj {m₀ a n : ℕ} (h : a ≤ m₀) (φ : Ω →ₗ[K] Matrix (Fin a) (Fin n) K)
    (P : Matrix (Fin a) (Fin a) K) (p : Ω × Matrix (Fin m₀) (Fin n) K) :
    (padRead m₀ φ p)ᵀ * (topIncl K m₀ a * P * (topIncl K m₀ a)ᵀ) * padRead m₀ φ p =
      (φ p.1)ᵀ * P * φ p.1 := by
  rw [← topIncl_transpose_mul_padRead h φ p, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- The padded form has rank at least that of `P`. -/
theorem rank_le_rank_pad {m₀ a : ℕ} (h : a ≤ m₀) (P : Matrix (Fin a) (Fin a) K) :
    P.rank ≤ (topIncl K m₀ a * P * (topIncl K m₀ a)ᵀ).rank := by
  have hP : P = (topIncl K m₀ a)ᵀ * (topIncl K m₀ a * P * (topIncl K m₀ a)ᵀ) * topIncl K m₀ a := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, topIncl_transpose_mul_self h, Matrix.one_mul,
      Matrix.mul_assoc, topIncl_transpose_mul_self h, Matrix.mul_one]
  calc P.rank = ((topIncl K m₀ a)ᵀ * (topIncl K m₀ a * P * (topIncl K m₀ a)ᵀ) *
        topIncl K m₀ a).rank := by rw [← hP]
    _ ≤ ((topIncl K m₀ a)ᵀ * (topIncl K m₀ a * P * (topIncl K m₀ a)ᵀ)).rank :=
        Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_mul_le_right _ _

/-- The rank of the padded read-off grows by at most the number `m₀ - a` of padding rows. -/
theorem rank_padRead_le {m₀ a n : ℕ} (φ : Ω →ₗ[K] Matrix (Fin a) (Fin n) K)
    (p : Ω × Matrix (Fin m₀) (Fin n) K) :
    (padRead m₀ φ p).rank ≤ (φ p.1).rank + (m₀ - a) := by
  rw [padRead_apply]
  refine (rank_add_le_add _ _).trans (Nat.add_le_add (Matrix.rank_mul_le_right _ _) ?_)
  calc (botIncl K m₀ a * (botIncl K m₀ a)ᵀ * p.2).rank
      ≤ (botIncl K m₀ a * (botIncl K m₀ a)ᵀ).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (botIncl K m₀ a).rank := Matrix.rank_mul_le_left _ _
    _ ≤ m₀ - a := Matrix.rank_le_width _

/-- The codimension is kept: the range of the padded read-off contains the range of `φ` on the
first rows and all of the last `m₀ - a` rows. -/
theorem finrank_range_padRead {m₀ a n : ℕ} (h : a ≤ m₀)
    (φ : Ω →ₗ[K] Matrix (Fin a) (Fin n) K) :
    Module.finrank K (LinearMap.range φ) + (m₀ - a) * n ≤
      Module.finrank K (LinearMap.range (padRead m₀ φ)) := by
  let j : LinearMap.range φ × Matrix (Fin (m₀ - a)) (Fin n) K →ₗ[K]
      Matrix (Fin m₀) (Fin n) K :=
    { toFun := fun y => topIncl K m₀ a * (y.1 : Matrix (Fin a) (Fin n) K) + botIncl K m₀ a * y.2
      map_add' := fun y z => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Matrix.mul_add]
        abel
      map_smul' := fun t y => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Matrix.mul_smul, smul_add,
          RingHom.id_apply] }
  have hj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hy' : topIncl K m₀ a * (y.1 : Matrix (Fin a) (Fin n) K) + botIncl K m₀ a * y.2 = 0 := hy
    have h1 := congrArg (fun M => (topIncl K m₀ a)ᵀ * M) hy'
    have h2 := congrArg (fun M => (botIncl K m₀ a)ᵀ * M) hy'
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, topIncl_transpose_mul_self h,
      topIncl_transpose_mul_botIncl h, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.mul_zero] at h1
    have hbt : (botIncl K m₀ a)ᵀ * topIncl K m₀ a = 0 := by
      rw [← Matrix.transpose_transpose (topIncl K m₀ a), ← Matrix.transpose_mul,
        topIncl_transpose_mul_botIncl h, Matrix.transpose_zero]
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hbt, botIncl_transpose_mul_self,
      Matrix.one_mul, Matrix.zero_mul, zero_add, Matrix.mul_zero] at h2
    exact Prod.ext (Subtype.ext h1) h2
  have hrange : LinearMap.range j ≤ LinearMap.range (padRead m₀ φ) := by
    rintro _ ⟨⟨⟨_, ω, rfl⟩, η⟩, rfl⟩
    refine ⟨(ω, botIncl K m₀ a * η), ?_⟩
    change topIncl K m₀ a * φ ω + botIncl K m₀ a * (botIncl K m₀ a)ᵀ * (botIncl K m₀ a * η) =
      topIncl K m₀ a * φ ω + botIncl K m₀ a * η
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (botIncl K m₀ a)ᵀ, botIncl_transpose_mul_self,
      Matrix.one_mul]
  calc Module.finrank K (LinearMap.range φ) + (m₀ - a) * n
      = Module.finrank K (LinearMap.range φ × Matrix (Fin (m₀ - a)) (Fin n) K) := by
        rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
          Module.finrank_self, mul_one]
    _ = Module.finrank K (LinearMap.range j) := (LinearMap.finrank_range_of_inj hj).symm
    _ ≤ _ := Submodule.finrank_mono hrange

/-- For every `n ≥ mixerN0 …`, read-offs of codimension at most `c` (part (i), `m i × n`) and `c'`
(part (ii), blocks of side `n / 2`), at most `|K| ^ (A n) G` and `G'` of them, one choice `ω` gives
corank at most `s` and polar rank kept up to `2 s` in part (i), and rank above `⌈n / 5⌉ - 1` in part
(ii). -/
theorem generic_mixers_rows [Fintype K] {ι ι' : Type*} [Finite Ω] {A m₀ n s c c' G G' : ℕ}
    (m : ι → ℕ) (I : Finset ι) (I' : Finset ι')
    (φ : (i : ι) → Ω →ₗ[K] Matrix (Fin (m i)) (Fin n) K)
    (P : (i : ι) → Matrix (Fin (m i)) (Fin (m i)) K)
    (χ : ι' → Ω →ₗ[K] Matrix (Fin (n / 2)) (Fin (n / 2)) K)
    (hmI : ∀ i ∈ I, m i ≤ m₀)
    (hφ : ∀ i ∈ I, m i * n ≤ c + Module.finrank K (LinearMap.range (φ i)))
    (hχ : ∀ i ∈ I', n / 2 * (n / 2) ≤ c' + Module.finrank K (LinearMap.range (χ i)))
    (hA : A < s + 1) (hm : s + 1 ≤ m₀)
    (hI : I.card ≤ Fintype.card K ^ (A * n) * G) (hI' : I'.card ≤ G')
    (hn : mixerN0 (Fintype.card K) A s m₀ c c' G G' ≤ n) :
    ∃ ω : Ω, (∀ i ∈ I, m i - (φ i ω).rank ≤ s ∧
        (P i).rank ≤ ((φ i ω)ᵀ * P i * φ i ω).rank + 2 * s) ∧
      ∀ i ∈ I', (n + 4) / 5 - 1 < (χ i ω).rank := by
  obtain ⟨p, h1, h2⟩ := generic_mixers_large_n (Ω := Ω × Matrix (Fin m₀) (Fin n) K) (A := A)
    (s := s) (G := G) (G' := G') I I' (fun i => padRead m₀ (φ i))
    (fun i => topIncl K m₀ (m i) * P i * (topIncl K m₀ (m i))ᵀ)
    (fun i => (χ i).comp (LinearMap.fst K Ω (Matrix (Fin m₀) (Fin n) K)))
    (fun i hi => by
      have h0 := hφ i hi
      have h3 := finrank_range_padRead (hmI i hi) (φ i)
      have h4 : m₀ * n = m i * n + (m₀ - m i) * n := by
        rw [← add_mul, Nat.add_sub_cancel' (hmI i hi)]
      omega)
    (fun i hi => by
      rw [LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.2 LinearMap.fst_surjective)]
      exact hχ i hi)
    hA hm hI hI' hn
  refine ⟨p.1, fun i hi => ?_, fun i hi => h2 i hi⟩
  obtain ⟨hs, hP⟩ := h1 i hi
  have hr := rank_padRead_le (m₀ := m₀) (φ i) p
  have hmi := hmI i hi
  refine ⟨by omega, ?_⟩
  rw [padRead_conj hmi] at hP
  exact (rank_le_rank_pad hmi (P i)).trans hP

/-- Satisfiability of the hypotheses of `generic_mixers_rows` at one fixed instance (regression
guard, not evidence), with fewer rows than `m₀`: `K = ZMod 2`, `n = 4`,
`Ω = K^(1 × 4) × K^(2 × 2)`, `φ = fst`, `χ = snd`, one index in each part, `m i = 1 < 2 = m₀`,
`A = s = c = c' = 0`, `G = G' = 1`. -/
theorem generic_mixers_rows_hyps_witness :
    (1 ≤ 2) ∧
    (1 * 4 ≤ 0 + Module.finrank (ZMod 2) (LinearMap.range
        (LinearMap.fst (ZMod 2) (Matrix (Fin 1) (Fin 4) (ZMod 2))
          (Matrix (Fin (4 / 2)) (Fin (4 / 2)) (ZMod 2))))) ∧
    (4 / 2 * (4 / 2) ≤ 0 + Module.finrank (ZMod 2) (LinearMap.range
        (LinearMap.snd (ZMod 2) (Matrix (Fin 1) (Fin 4) (ZMod 2))
          (Matrix (Fin (4 / 2)) (Fin (4 / 2)) (ZMod 2))))) ∧
    0 < 0 + 1 ∧ 0 + 1 ≤ 2 ∧
    (Finset.univ : Finset Unit).card ≤ Fintype.card (ZMod 2) ^ (0 * 4) * 1 ∧
    (Finset.univ : Finset Unit).card ≤ 1 ∧
    mixerN0 (Fintype.card (ZMod 2)) 0 0 2 0 0 1 1 ≤ 4 := by
  refine ⟨by norm_num, ?_, ?_, Nat.one_pos, by norm_num, by simp, by simp, ?_⟩
  · rw [LinearMap.range_eq_top.2 LinearMap.fst_surjective, finrank_top, Module.finrank_matrix]
    simp
  · rw [LinearMap.range_eq_top.2 LinearMap.snd_surjective, finrank_top, Module.finrank_matrix]
    simp
  · simp [mixerN0, ZMod.card, Nat.log_one_right]

end MixerRows

end HadwigerAndPlane
