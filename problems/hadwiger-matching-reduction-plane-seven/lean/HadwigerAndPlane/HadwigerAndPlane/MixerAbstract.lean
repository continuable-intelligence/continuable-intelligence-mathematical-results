import Mathlib
import HadwigerAndPlane.MixerRankCount

set_option autoImplicit false

/-!
# The abstract skeleton of the uniform mixing forms

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the proof of Lemma lem:generic-mixers (Section 5). Definitions and proofs
are ours, from mathlib alone; the Lean code of the claim is not used.

* `card_matrix_fin`, `card_mul_eq_zero_le`, `exists_rank_eq_mul_eq_zero`: counting tools.
* `card_corank_ge_le`: at most `|K| ^ (m (s + 1)) |K| ^ ((m - s - 1) n)` matrices of size `m × n`
  have corank at least `s + 1` ("choose `s + 1` independent row relations and require all their `n`
  evaluations to vanish").
* `card_preimage_mul_le`: a linear read-off `φ` of a finite space `Ω` lands in `B` on at most
  `|Ω| |B| / |range φ|` points (the domination of the read-off's law by `|K| ^ codim` times the
  uniform law, as an exact fibre count).
* `finrank_ker_comp_le`, `rank_add_rank_le_rank_mul_add` (Sylvester's rank inequality) and
  `rank_le_rank_conj_add`: `rank P ≤ rank (Ψᵀ P Ψ) + 2 (m - rank Ψ)`.
* `exists_good_of_card_bad_lt`: the union bound as a count.
* `generic_mixers_abstract`: the uniform-row counting core under lem:generic-mixers (one uniform
  choice, linear read-offs of bounded codimension, the union bound over parts (i) and (ii) at
  once), with `generic_mixers_hyps_witness` (its hypotheses hold at one fixed instance;
  regression guard).
* `sym_rank_factor`: a symmetric matrix of rank `r` is `Z H Zᵀ` with `rank Z = r` and `H`
  nonsingular symmetric.
-/

namespace HadwigerAndPlane

open Matrix

section MixerAbstract

/-- The number of `a × b` matrices over a finite field is `|K| ^ (a b)`. -/
theorem card_matrix_fin {K : Type*} [Fintype K] (a b : ℕ) :
    Fintype.card (Matrix (Fin a) (Fin b) K) = Fintype.card K ^ (a * b) := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card (Fin a → Fin b → K) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin a),
    Nat.card_eq_fintype_card (α := Fin b), Nat.card_eq_fintype_card (α := K),
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm b a]

variable {K : Type*} [Field K]

/-- A matrix `Y` of rank `k` with `m` columns annihilates at most `|K| ^ ((m - k) n)` matrices
`M` of size `m × n` from the left. -/
theorem card_mul_eq_zero_le [Fintype K] [DecidableEq K] {k m : ℕ} (n : ℕ)
    (Y : Matrix (Fin k) (Fin m) K) :
    (Finset.univ.filter (fun M : Matrix (Fin m) (Fin n) K => Y * M = 0)).card ≤
      Fintype.card K ^ ((m - Y.rank) * n) := by
  classical
  set W := LinearMap.ker Y.mulVecLin with hW
  have hfr : Module.finrank K W = m - Y.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [Module.finrank_fin_fun, ← hW] at h
    rw [Matrix.rank]
    omega
  let g : Matrix (Fin m) (Fin n) K → (Fin n → W) := fun M j =>
    if h : (fun i => M i j) ∈ W then ⟨_, h⟩ else 0
  have hcol : ∀ M : Matrix (Fin m) (Fin n) K, Y * M = 0 → ∀ j, (fun i => M i j) ∈ W := by
    intro M hM j
    rw [hW, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    have := congrFun (congrFun hM i) j
    rw [Matrix.mul_apply] at this
    simpa [Matrix.mulVec, dotProduct] using this
  calc (Finset.univ.filter (fun M : Matrix (Fin m) (Fin n) K => Y * M = 0)).card
      ≤ (Finset.univ : Finset (Fin n → W)).card := by
        refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
        intro M hM M' hM' hg
        have hM0 := (Finset.mem_filter.1 hM).2
        have hM0' := (Finset.mem_filter.1 hM').2
        ext i j
        have := congrArg Subtype.val (congrFun hg j)
        simp only [g, dif_pos (hcol M hM0 j), dif_pos (hcol M' hM0' j)] at this
        exact congrFun this i
    _ = Fintype.card K ^ ((m - Y.rank) * n) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Module.card_eq_pow_finrank (K := K), hfr, ← pow_mul]

/-- Row relations: when `k ≤ m - rank M`, some `k × m` matrix of rank `k` annihilates `M` from the
left (`k` independent row relations of `M`). -/
theorem exists_rank_eq_mul_eq_zero {m n k : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (hk : k ≤ m - M.rank) : ∃ Y : Matrix (Fin k) (Fin m) K, Y.rank = k ∧ Y * M = 0 := by
  have hfr : k ≤ Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) := by
    have h := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at h
    have hr : Module.finrank K (LinearMap.range Mᵀ.mulVecLin) = M.rank := by
      rw [← Matrix.rank, Matrix.rank_transpose]
    omega
  let b := Module.finBasis K (LinearMap.ker Mᵀ.mulVecLin)
  refine ⟨Matrix.of fun i => (b (Fin.castLE hfr i) : Fin m → K), ?_, ?_⟩
  · have hli : LinearIndependent K
        ((LinearMap.ker Mᵀ.mulVecLin).subtype ∘ (b ∘ Fin.castLE hfr)) :=
      (b.linearIndependent.comp _ (Fin.castLE_injective hfr)).map' _
        (Submodule.ker_subtype _)
    have := LinearIndependent.rank_matrix
      (M := Matrix.of fun i => (b (Fin.castLE hfr i) : Fin m → K)) hli
    rw [this, Fintype.card_fin]
  · ext i j
    have h := (b (Fin.castLE hfr i)).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
    have hj := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
    rw [Matrix.mul_apply, Matrix.zero_apply, ← hj]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- (Section 5): over a finite field at most `|K| ^ (m (s + 1)) |K| ^ ((m - s - 1) n)` matrices of
size `m × n` have corank at least `s + 1`. -/
theorem card_corank_ge_le [Fintype K] (m n s : ℕ) :
    (Finset.univ.filter (fun M : Matrix (Fin m) (Fin n) K => s + 1 ≤ m - M.rank)).card ≤
      Fintype.card K ^ (m * (s + 1)) * Fintype.card K ^ ((m - (s + 1)) * n) := by
  classical
  calc (Finset.univ.filter (fun M : Matrix (Fin m) (Fin n) K => s + 1 ≤ m - M.rank)).card
      ≤ ((Finset.univ.filter (fun Y : Matrix (Fin (s + 1)) (Fin m) K => Y.rank = s + 1)).biUnion
          (fun Y => Finset.univ.filter (fun M : Matrix (Fin m) (Fin n) K => Y * M = 0))).card := by
        apply Finset.card_le_card
        intro M hM
        obtain ⟨Y, hY, hYM⟩ := exists_rank_eq_mul_eq_zero M (Finset.mem_filter.1 hM).2
        exact Finset.mem_biUnion.2 ⟨Y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hY⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hYM⟩⟩
    _ ≤ ∑ Y ∈ Finset.univ.filter (fun Y : Matrix (Fin (s + 1)) (Fin m) K => Y.rank = s + 1),
          (Finset.univ.filter (fun M : Matrix (Fin m) (Fin n) K => Y * M = 0)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _Y ∈ Finset.univ.filter (fun Y : Matrix (Fin (s + 1)) (Fin m) K => Y.rank = s + 1),
          Fintype.card K ^ ((m - (s + 1)) * n) := by
        apply Finset.sum_le_sum
        intro Y hY
        have h := card_mul_eq_zero_le n Y
        rwa [(Finset.mem_filter.1 hY).2] at h
    _ ≤ (Finset.univ : Finset (Matrix (Fin (s + 1)) (Fin m) K)).card *
          Fintype.card K ^ ((m - (s + 1)) * n) := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ = Fintype.card K ^ (m * (s + 1)) * Fintype.card K ^ ((m - (s + 1)) * n) := by
        rw [Finset.card_univ, card_matrix_fin, mul_comm (s + 1) m]

/-- (Section 5, the domination by `2 ^ (r_e r_f)` as an exact fibre count): a linear read-off `φ` of
a finite space `Ω` takes values in `B` on at most `|Ω| |B| / |range φ|` points. -/
theorem card_preimage_mul_le [Fintype K] {Ω W : Type*} [AddCommGroup Ω] [Module K Ω] [Fintype Ω]
    [AddCommGroup W] [Module K W] [DecidableEq W] (φ : Ω →ₗ[K] W) (B : Finset W) :
    (Finset.univ.filter (fun ω => φ ω ∈ B)).card *
        Fintype.card K ^ Module.finrank K (LinearMap.range φ) ≤
      Fintype.card K ^ Module.finrank K Ω * B.card := by
  classical
  have hfib : ∀ b ∈ B,
      ((Finset.univ.filter (fun ω => φ ω ∈ B)).filter (fun ω => φ ω = b)).card ≤
      Fintype.card K ^ Module.finrank K (LinearMap.ker φ) := by
    intro b _
    rw [← Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker φ)]
    by_cases hne : ∃ ω₀, φ ω₀ = b
    · obtain ⟨ω₀, hω₀⟩ := hne
      calc ((Finset.univ.filter (fun ω => φ ω ∈ B)).filter (fun ω => φ ω = b)).card
          ≤ (Finset.image (fun k : LinearMap.ker φ => ω₀ + (k : Ω)) Finset.univ).card := by
            apply Finset.card_le_card
            intro ω hω
            have h := (Finset.mem_filter.1 hω).2
            refine Finset.mem_image.2 ⟨⟨ω - ω₀, ?_⟩, Finset.mem_univ _, by simp⟩
            rw [LinearMap.mem_ker, map_sub, h, hω₀, sub_self]
        _ ≤ (Finset.univ : Finset (LinearMap.ker φ)).card := Finset.card_image_le
        _ = Fintype.card (LinearMap.ker φ) := Finset.card_univ
    · have : ((Finset.univ.filter (fun ω => φ ω ∈ B)).filter (fun ω => φ ω = b)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro ω hω
        exact hne ⟨ω, (Finset.mem_filter.1 hω).2⟩
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
  have hsum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter (fun ω => φ ω ∈ B))
    (t := B) (f := φ) (fun ω hω => (Finset.mem_filter.1 hω).2)
  have hle : (Finset.univ.filter (fun ω => φ ω ∈ B)).card ≤
      B.card * Fintype.card K ^ Module.finrank K (LinearMap.ker φ) := by
    rw [hsum]
    calc _ ≤ ∑ _b ∈ B, Fintype.card K ^ Module.finrank K (LinearMap.ker φ) :=
          Finset.sum_le_sum hfib
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  calc (Finset.univ.filter (fun ω => φ ω ∈ B)).card *
        Fintype.card K ^ Module.finrank K (LinearMap.range φ)
      ≤ B.card * Fintype.card K ^ Module.finrank K (LinearMap.ker φ) *
          Fintype.card K ^ Module.finrank K (LinearMap.range φ) := Nat.mul_le_mul_right _ hle
    _ = Fintype.card K ^ Module.finrank K Ω * B.card := by
        rw [← hrn, pow_add]
        ring

/-- The kernel of a composite is at most the sum of the kernels (finite dimension). -/
theorem finrank_ker_comp_le {U V W : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (g : U →ₗ[K] V) :
    Module.finrank K (LinearMap.ker (f ∘ₗ g)) ≤
      Module.finrank K (LinearMap.ker f) + Module.finrank K (LinearMap.ker g) := by
  let g' : LinearMap.ker (f ∘ₗ g) →ₗ[K] LinearMap.ker f :=
    g.restrict (fun x hx => by simpa [LinearMap.mem_ker] using hx)
  have hrn := LinearMap.finrank_range_add_finrank_ker g'
  have h1 : Module.finrank K (LinearMap.range g') ≤ Module.finrank K (LinearMap.ker f) :=
    Submodule.finrank_le _
  have h2 : Module.finrank K (LinearMap.ker g') ≤ Module.finrank K (LinearMap.ker g) := by
    rw [(Submodule.equivMapOfInjective _ (Submodule.injective_subtype
      (LinearMap.ker (f ∘ₗ g))) (LinearMap.ker g')).finrank_eq]
    apply Submodule.finrank_mono
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    have hy' : g' y = 0 := hy
    have := congrArg Subtype.val hy'
    simpa [g', LinearMap.mem_ker] using this
  omega

/-- Sylvester's rank inequality: `rank A + rank B ≤ rank (A B) + k` for `A` of size `a × k` and
`B` of size `k × n`. -/
theorem rank_add_rank_le_rank_mul_add {a k n : ℕ} (A : Matrix (Fin a) (Fin k) K)
    (B : Matrix (Fin k) (Fin n) K) : A.rank + B.rank ≤ (A * B).rank + k := by
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hAB := LinearMap.finrank_range_add_finrank_ker (A * B).mulVecLin
  have hk := finrank_ker_comp_le A.mulVecLin B.mulVecLin
  rw [Matrix.mulVecLin_mul] at hAB
  rw [Module.finrank_fin_fun] at hA hB hAB
  simp only [Matrix.rank]
  rw [Matrix.mulVecLin_mul]
  omega

/-- (Section 5): restricting a bilinear form `P` on `K ^ m` to the image of `Ψ` (corank
`m - rank Ψ`) loses at most twice the corank: `rank P ≤ rank (Ψᵀ P Ψ) + 2 (m - rank Ψ)`. -/
theorem rank_le_rank_conj_add {m n : ℕ} (Ψ : Matrix (Fin m) (Fin n) K)
    (P : Matrix (Fin m) (Fin m) K) : P.rank ≤ (Ψᵀ * P * Ψ).rank + 2 * (m - Ψ.rank) := by
  have h1 := rank_add_rank_le_rank_mul_add P Ψ
  have h2 := rank_add_rank_le_rank_mul_add Ψᵀ (P * Ψ)
  rw [Matrix.rank_transpose, ← Matrix.mul_assoc] at h2
  have h3 := Matrix.rank_le_height Ψ
  omega

/-- (Section 5, the union bound as a count): when the bad sets have total size below `|α|`, some
point avoids all of them. -/
theorem exists_good_of_card_bad_lt {α ι : Type*} [Fintype α] (I : Finset ι)
    (bad : ι → Finset α) (h : ∑ i ∈ I, (bad i).card < Fintype.card α) :
    ∃ a : α, ∀ i ∈ I, a ∉ bad i := by
  classical
  have hlt : (I.biUnion bad).card < (Finset.univ : Finset α).card :=
    lt_of_le_of_lt Finset.card_biUnion_le (by rwa [Finset.card_univ])
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨a, fun i hi hai => ha (Finset.mem_biUnion.2 ⟨i, hi, hai⟩)⟩

/-- One read-off of part (i): the choices whose read-off has corank at least `s + 1`, counted
against `|K| ^ (m₀ n)`. -/
theorem card_bad_corank_mul_le [Fintype K] {Ω : Type*} [AddCommGroup Ω] [Module K Ω] [Fintype Ω]
    {m₀ n s c : ℕ} (φ : Ω →ₗ[K] Matrix (Fin m₀) (Fin n) K)
    (hφ : m₀ * n ≤ c + Module.finrank K (LinearMap.range φ)) :
    (Finset.univ.filter (fun ω => s + 1 ≤ m₀ - (φ ω).rank)).card *
        Fintype.card K ^ (m₀ * n) ≤
      Fintype.card K ^ Module.finrank K Ω *
        (Fintype.card K ^ c *
          (Fintype.card K ^ (m₀ * (s + 1)) * Fintype.card K ^ ((m₀ - (s + 1)) * n))) := by
  classical
  have hq : 0 < Fintype.card K := Fintype.card_pos
  set B := Finset.univ.filter (fun M : Matrix (Fin m₀) (Fin n) K => s + 1 ≤ m₀ - M.rank)
  have h6 := card_preimage_mul_le φ B
  have h5 : B.card ≤ _ := card_corank_ge_le (K := K) m₀ n s
  have hfil : Finset.univ.filter (fun ω => s + 1 ≤ m₀ - (φ ω).rank) =
      Finset.univ.filter (fun ω => φ ω ∈ B) := by
    ext ω
    simp [B]
  rw [hfil]
  have hpow : Fintype.card K ^ (m₀ * n) ≤
      Fintype.card K ^ c * Fintype.card K ^ Module.finrank K (LinearMap.range φ) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hq hφ
  calc (Finset.univ.filter (fun ω => φ ω ∈ B)).card * Fintype.card K ^ (m₀ * n)
      ≤ (Finset.univ.filter (fun ω => φ ω ∈ B)).card *
          (Fintype.card K ^ c * Fintype.card K ^ Module.finrank K (LinearMap.range φ)) :=
        Nat.mul_le_mul_left _ hpow
    _ = Fintype.card K ^ c * ((Finset.univ.filter (fun ω => φ ω ∈ B)).card *
          Fintype.card K ^ Module.finrank K (LinearMap.range φ)) := by ring
    _ ≤ Fintype.card K ^ c * (Fintype.card K ^ Module.finrank K Ω * B.card) :=
        Nat.mul_le_mul_left _ h6
    _ ≤ Fintype.card K ^ c * (Fintype.card K ^ Module.finrank K Ω *
          (Fintype.card K ^ (m₀ * (s + 1)) * Fintype.card K ^ ((m₀ - (s + 1)) * n))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
    _ = _ := by ring

/-- One read-off of part (ii): the choices whose read-off has rank at most `r`, counted against
`|K| ^ (d₁ d₂)`. -/
theorem card_bad_rank_mul_le [Fintype K] {Ω : Type*} [AddCommGroup Ω] [Module K Ω] [Fintype Ω]
    {d₁ d₂ r c : ℕ} (χ : Ω →ₗ[K] Matrix (Fin d₁) (Fin d₂) K)
    (hχ : d₁ * d₂ ≤ c + Module.finrank K (LinearMap.range χ)) :
    (Finset.univ.filter (fun ω => (χ ω).rank ≤ r)).card * Fintype.card K ^ (d₁ * d₂) ≤
      Fintype.card K ^ Module.finrank K Ω *
        (Fintype.card K ^ c * Fintype.card K ^ ((d₁ + d₂) * r)) := by
  classical
  have hq : 0 < Fintype.card K := Fintype.card_pos
  set B := Finset.univ.filter (fun M : Matrix (Fin d₁) (Fin d₂) K => M.rank ≤ r)
  have h6 := card_preimage_mul_le χ B
  have h2 : B.card ≤ _ := card_rank_le_le (K := K) d₁ d₂ r
  have hfil : Finset.univ.filter (fun ω => (χ ω).rank ≤ r) =
      Finset.univ.filter (fun ω => χ ω ∈ B) := by
    ext ω
    simp [B]
  rw [hfil]
  have hpow : Fintype.card K ^ (d₁ * d₂) ≤
      Fintype.card K ^ c * Fintype.card K ^ Module.finrank K (LinearMap.range χ) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hq hχ
  calc (Finset.univ.filter (fun ω => χ ω ∈ B)).card * Fintype.card K ^ (d₁ * d₂)
      ≤ (Finset.univ.filter (fun ω => χ ω ∈ B)).card *
          (Fintype.card K ^ c * Fintype.card K ^ Module.finrank K (LinearMap.range χ)) :=
        Nat.mul_le_mul_left _ hpow
    _ = Fintype.card K ^ c * ((Finset.univ.filter (fun ω => χ ω ∈ B)).card *
          Fintype.card K ^ Module.finrank K (LinearMap.range χ)) := by ring
    _ ≤ Fintype.card K ^ c * (Fintype.card K ^ Module.finrank K Ω * B.card) :=
        Nat.mul_le_mul_left _ h6
    _ ≤ Fintype.card K ^ c * (Fintype.card K ^ Module.finrank K Ω *
          Fintype.card K ^ ((d₁ + d₂) * r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = _ := by ring

/-- The uniform-row counting core under Lemma lem:generic-mixers (Section 5): a uniform choice `ω`
of a finite space with linear read-offs `φ i` (part (i): an `m₀ × n` list of linear forms) and `χ i`
(part (ii): a `d₁ × d₂` block), whose ranges have codimension at most `c` and `c'`. When the counted
bad mass is below one (`hcount`, cross-multiplied), one `ω` gives at once: every read-off of part
(i) has corank at most `s`, so every form `P i` keeps rank `rank (P i) - 2 s` on its image, and
every read-off of part (ii) has rank above `r`. -/
theorem generic_mixers_abstract [Fintype K] {Ω ι ι' : Type*} [AddCommGroup Ω] [Module K Ω]
    [Finite Ω] {m₀ n d₁ d₂ s r c c' : ℕ} (I : Finset ι) (I' : Finset ι')
    (φ : ι → Ω →ₗ[K] Matrix (Fin m₀) (Fin n) K) (P : ι → Matrix (Fin m₀) (Fin m₀) K)
    (χ : ι' → Ω →ₗ[K] Matrix (Fin d₁) (Fin d₂) K)
    (hφ : ∀ i ∈ I, m₀ * n ≤ c + Module.finrank K (LinearMap.range (φ i)))
    (hχ : ∀ i ∈ I', d₁ * d₂ ≤ c' + Module.finrank K (LinearMap.range (χ i)))
    (hcount : I.card * (Fintype.card K ^ c *
        (Fintype.card K ^ (m₀ * (s + 1)) * Fintype.card K ^ ((m₀ - (s + 1)) * n))) *
          Fintype.card K ^ (d₁ * d₂) +
        I'.card * (Fintype.card K ^ c' * Fintype.card K ^ ((d₁ + d₂) * r)) *
          Fintype.card K ^ (m₀ * n) <
      Fintype.card K ^ (m₀ * n) * Fintype.card K ^ (d₁ * d₂)) :
    ∃ ω : Ω, (∀ i ∈ I, m₀ - (φ i ω).rank ≤ s ∧
        (P i).rank ≤ ((φ i ω)ᵀ * P i * φ i ω).rank + 2 * s) ∧
      ∀ i ∈ I', r < (χ i ω).rank := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  set q := Fintype.card K with hqdef
  have hq : 0 < q := Fintype.card_pos
  set T₁ := q ^ c * (q ^ (m₀ * (s + 1)) * q ^ ((m₀ - (s + 1)) * n))
  set T₂ := q ^ c' * q ^ ((d₁ + d₂) * r)
  set X := q ^ (m₀ * n)
  set Y := q ^ (d₁ * d₂)
  set E := q ^ Module.finrank K Ω
  let bad₁ : ι → Finset Ω := fun i => Finset.univ.filter (fun ω => s + 1 ≤ m₀ - (φ i ω).rank)
  let bad₂ : ι' → Finset Ω := fun i => Finset.univ.filter (fun ω => (χ i ω).rank ≤ r)
  have h₁ : (∑ i ∈ I, (bad₁ i).card) * X ≤ I.card * (E * T₁) := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ I, (bad₁ i).card * X ≤ ∑ _i ∈ I, E * T₁ :=
          Finset.sum_le_sum fun i hi => card_bad_corank_mul_le (φ i) (hφ i hi)
      _ = I.card * (E * T₁) := by rw [Finset.sum_const, smul_eq_mul]
  have h₂ : (∑ i ∈ I', (bad₂ i).card) * Y ≤ I'.card * (E * T₂) := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ I', (bad₂ i).card * Y ≤ ∑ _i ∈ I', E * T₂ :=
          Finset.sum_le_sum fun i hi => card_bad_rank_mul_le (χ i) (hχ i hi)
      _ = I'.card * (E * T₂) := by rw [Finset.sum_const, smul_eq_mul]
  have hE : 0 < E := pow_pos hq _
  have hXY : 0 < X * Y := Nat.mul_pos (pow_pos hq _) (pow_pos hq _)
  have key : ∑ x ∈ I.disjSum I', (Sum.elim bad₁ bad₂ x).card < Fintype.card Ω := by
    rw [Finset.sum_disjSum, Module.card_eq_pow_finrank (K := K) (V := Ω)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    apply Nat.lt_of_mul_lt_mul_right (a := X * Y)
    calc ((∑ i ∈ I, (bad₁ i).card) + ∑ i ∈ I', (bad₂ i).card) * (X * Y)
        = (∑ i ∈ I, (bad₁ i).card) * X * Y + (∑ i ∈ I', (bad₂ i).card) * Y * X := by ring
      _ ≤ I.card * (E * T₁) * Y + I'.card * (E * T₂) * X :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.mul_le_mul_right _ h₂)
      _ = E * (I.card * T₁ * Y + I'.card * T₂ * X) := by ring
      _ < E * (X * Y) := (Nat.mul_lt_mul_left hE).2 hcount
  obtain ⟨ω, hω⟩ := exists_good_of_card_bad_lt (I.disjSum I') (Sum.elim bad₁ bad₂) key
  refine ⟨ω, fun i hi => ?_, fun i hi => ?_⟩
  · have h := hω (Sum.inl i) (Finset.inl_mem_disjSum.2 hi)
    simp only [Sum.elim_inl, bad₁, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h
    have hs : m₀ - (φ i ω).rank ≤ s := by omega
    exact ⟨hs, le_trans (rank_le_rank_conj_add (φ i ω) (P i)) (by omega)⟩
  · have h := hω (Sum.inr i) (Finset.inr_mem_disjSum.2 hi)
    simpa only [Sum.elim_inr, bad₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using h

/-- Satisfiability of the hypotheses of `generic_mixers_abstract` at one fixed instance (regression
guard, not evidence): `K = ZMod 2`, `Ω = K^(1 × 3) × K^(1 × 1)`, `φ = fst`, `χ = snd`, one index
in each part, `m₀ = 1`, `n = 3`, `d₁ = d₂ = 1`, `s = r = c = c' = 0`: `4 + 8 < 16`. -/
theorem generic_mixers_hyps_witness :
    (1 * 3 ≤ 0 + Module.finrank (ZMod 2) (LinearMap.range
        (LinearMap.fst (ZMod 2) (Matrix (Fin 1) (Fin 3) (ZMod 2))
          (Matrix (Fin 1) (Fin 1) (ZMod 2))))) ∧
    (1 * 1 ≤ 0 + Module.finrank (ZMod 2) (LinearMap.range
        (LinearMap.snd (ZMod 2) (Matrix (Fin 1) (Fin 3) (ZMod 2))
          (Matrix (Fin 1) (Fin 1) (ZMod 2))))) ∧
    (Finset.univ : Finset Unit).card * (Fintype.card (ZMod 2) ^ 0 *
        (Fintype.card (ZMod 2) ^ (1 * (0 + 1)) * Fintype.card (ZMod 2) ^ ((1 - (0 + 1)) * 3))) *
          Fintype.card (ZMod 2) ^ (1 * 1) +
        (Finset.univ : Finset Unit).card * (Fintype.card (ZMod 2) ^ 0 *
          Fintype.card (ZMod 2) ^ ((1 + 1) * 0)) * Fintype.card (ZMod 2) ^ (1 * 3) <
      Fintype.card (ZMod 2) ^ (1 * 3) * Fintype.card (ZMod 2) ^ (1 * 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.range_eq_top.2 LinearMap.fst_surjective, finrank_top, Module.finrank_matrix]
    simp
  · rw [LinearMap.range_eq_top.2 LinearMap.snd_surjective, finrank_top, Module.finrank_matrix]
    simp
  · simp [ZMod.card]

/-- (Section 5): a symmetric matrix of rank `r` is `Z H Zᵀ` with `Z` of rank `r` (independent
columns) and `H` a nonsingular symmetric `r × r` matrix (any field; no condition on the diagonal).
-/
theorem sym_rank_factor {d r : ℕ} (M : Matrix (Fin d) (Fin d) K) (hM : Mᵀ = M)
    (hr : M.rank = r) :
    ∃ (Z : Matrix (Fin d) (Fin r) K) (H : Matrix (Fin r) (Fin r) K),
      Z.rank = r ∧ Hᵀ = H ∧ IsUnit H.det ∧ M = Z * H * Zᵀ := by
  obtain ⟨Z, C, hZC⟩ := exists_mul_eq_of_rank_le M hr.le
  have hZr : Z.rank = r := by
    have h1 : M.rank ≤ Z.rank := hZC ▸ Matrix.rank_mul_le_left Z C
    have h2 := Matrix.rank_le_width Z
    omega
  have hker : LinearMap.ker Z.mulVecLin = ⊥ := by
    have h := LinearMap.finrank_range_add_finrank_ker Z.mulVecLin
    rw [Module.finrank_fin_fun] at h
    have h' : Module.finrank K (LinearMap.range Z.mulVecLin) = r := hZr
    exact Submodule.finrank_eq_zero.1 (by omega)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Z.mulVecLin hker
  set L := LinearMap.toMatrix' g with hL
  have hLZ : L * Z = 1 := by
    rw [hL, ← LinearMap.toMatrix'_toLin' Z, ← LinearMap.toMatrix'_comp, Matrix.toLin'_apply', hg,
      LinearMap.toMatrix'_id]
  have hproj : Z * L * M = M := by
    rw [hZC, ← Matrix.mul_assoc, Matrix.mul_assoc Z L Z, hLZ, Matrix.mul_one]
  have hproj' : M * Lᵀ * Zᵀ = M := by
    have := congrArg Matrix.transpose hproj
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hM, ← Matrix.mul_assoc] at this
  have hfac : M = Z * (L * M * Lᵀ) * Zᵀ := by
    calc M = M * Lᵀ * Zᵀ := hproj'.symm
      _ = Z * L * M * Lᵀ * Zᵀ := by rw [hproj]
      _ = Z * (L * M * Lᵀ) * Zᵀ := by simp only [Matrix.mul_assoc]
  refine ⟨Z, L * M * Lᵀ, hZr, ?_, ?_, hfac⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM,
      Matrix.mul_assoc]
  · have hHr : (L * M * Lᵀ).rank = r := by
      have h1 : M.rank ≤ (L * M * Lᵀ).rank := by
        calc M.rank = (Z * (L * M * Lᵀ) * Zᵀ).rank := congrArg Matrix.rank hfac
          _ ≤ (Z * (L * M * Lᵀ)).rank := Matrix.rank_mul_le_left _ _
          _ ≤ (L * M * Lᵀ).rank := Matrix.rank_mul_le_right _ _
      have h2 := Matrix.rank_le_width (L * M * Lᵀ)
      omega
    have htop : LinearMap.range (L * M * Lᵀ).mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      exact hHr
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
    intro v
    obtain ⟨w, hw⟩ := LinearMap.range_eq_top.1 htop v
    exact ⟨w, hw⟩

/-- Satisfiability of the hypotheses of `sym_rank_factor` (regression guard): the zero matrix is
symmetric of rank `0`; every symmetric matrix satisfies them with `r` its rank. -/
theorem sym_rank_factor_hyps_witness {d : ℕ} :
    (0 : Matrix (Fin d) (Fin d) K)ᵀ = 0 ∧ (0 : Matrix (Fin d) (Fin d) K).rank = 0 :=
  ⟨Matrix.transpose_zero, Matrix.rank_zero⟩

end MixerAbstract

end HadwigerAndPlane
