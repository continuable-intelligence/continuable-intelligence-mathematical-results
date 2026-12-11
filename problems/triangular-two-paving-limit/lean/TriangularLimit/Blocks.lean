import TriangularLimit.Exist
import TriangularLimit.Statement

set_option autoImplicit false

/-!
# Three unitary blocks

The matrix is the direct sum of three copies of a unitary matrix `u` of order `m`, which map the
coordinates `x t p` to the coordinates `y t l`, `t = 0, 1, 2`. The last coordinates of the first and
of the second block are among the first coordinates of later blocks.
-/

namespace TriangularLimit

open Finset Matrix
open scoped Matrix.Norms.L2Operator

section General

variable {n m : ℕ}

theorem sum_comp_injective {α : Type} [Fintype α] {M : Type} [AddCommMonoid M] {f : α → Fin n}
    (hf : Function.Injective f) (g : Fin n → M) : ∑ a, g (f a) = ∑ j ∈ univ.image f, g j :=
  (sum_image fun _ _ _ _ h => hf h).symm

/-- The matrix with the blocks `u` from the coordinates `x t` to the coordinates `y t`. -/
noncomputable def blockMat (u : Matrix (Fin m) (Fin m) ℂ)
    (x y : Fin 3 × Fin m → Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ∑ t : Fin 3, ∑ l : Fin m, ∑ p : Fin m,
    if i = y (t, l) ∧ j = x (t, p) then u l p else 0

variable {u : Matrix (Fin m) (Fin m) ℂ} {x y : Fin 3 × Fin m → Fin n}

theorem blockMat_apply (hx : Function.Injective x) (hy : Function.Injective y) (t s : Fin 3)
    (l p : Fin m) : blockMat u x y (y (t, l)) (x (s, p)) = if t = s then u l p else 0 := by
  rw [blockMat, of_apply, sum_eq_single t]
  · rw [sum_eq_single l]
    · by_cases hts : t = s
      · subst hts
        rw [if_pos rfl, sum_eq_single p]
        · rw [if_pos ⟨rfl, rfl⟩]
        · intro q _ hq
          rw [if_neg]
          rintro ⟨-, h⟩
          exact hq (congrArg Prod.snd (hx h)).symm
        · exact fun h => absurd (mem_univ _) h
      · rw [if_neg hts]
        refine sum_eq_zero fun q _ => if_neg ?_
        rintro ⟨-, h⟩
        exact hts (congrArg Prod.fst (hx h)).symm
    · intro k _ hk
      refine sum_eq_zero fun q _ => if_neg ?_
      rintro ⟨h, -⟩
      exact hk (congrArg Prod.snd (hy h)).symm
    · exact fun h => absurd (mem_univ _) h
  · intro r _ hr
    refine sum_eq_zero fun k _ => sum_eq_zero fun q _ => if_neg ?_
    rintro ⟨h, -⟩
    exact hr (congrArg Prod.fst (hy h)).symm
  · exact fun h => absurd (mem_univ _) h

theorem blockMat_eq_zero {i j : Fin n} (h : ∀ t l p, ¬ (i = y (t, l) ∧ j = x (t, p))) :
    blockMat u x y i j = 0 := by
  rw [blockMat, of_apply]
  exact sum_eq_zero fun t _ => sum_eq_zero fun l _ => sum_eq_zero fun p _ => if_neg (h t l p)

/-- The blocks of a vector. -/
noncomputable def blockOf (x : Fin 3 × Fin m → Fin n) (v : Sp n) (t : Fin 3) : Sp m :=
  WithLp.toLp 2 fun p => v (x (t, p))

theorem blockMat_mulVec (hx : Function.Injective x) (hy : Function.Injective y)
    (v : Sp n) (t : Fin 3) (l : Fin m) :
    (toEuclideanCLM (𝕜 := ℂ) (blockMat u x y) v) (y (t, l)) = op u (blockOf x v t) l := by
  change ∑ j, blockMat u x y (y (t, l)) j * v j = ∑ p, u l p * v (x (t, p))
  have h1 : ∑ j, blockMat u x y (y (t, l)) j * v j =
      ∑ a : Fin 3 × Fin m, blockMat u x y (y (t, l)) (x a) * v (x a) := by
    rw [sum_comp_injective hx fun j => blockMat u x y (y (t, l)) j * v j]
    refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
    rw [blockMat_eq_zero, zero_mul]
    rintro s k p ⟨-, rfl⟩
    exact hj (mem_image.2 ⟨(s, p), mem_univ _, rfl⟩)
  rw [h1, Fintype.sum_prod_type, sum_eq_single t]
  · exact sum_congr rfl fun p _ => by rw [blockMat_apply hx hy, if_pos rfl]
  · intro s _ hs
    exact sum_eq_zero fun p _ => by rw [blockMat_apply hx hy, if_neg hs.symm, zero_mul]
  · exact fun h => absurd (mem_univ _) h

theorem blockMat_mulVec_of_notMem (v : Sp n) {i : Fin n} (hi : ∀ a, i ≠ y a) :
    (toEuclideanCLM (𝕜 := ℂ) (blockMat u x y) v) i = 0 := by
  change ∑ j, blockMat u x y i j * v j = 0
  refine sum_eq_zero fun j _ => ?_
  rw [blockMat_eq_zero, zero_mul]
  rintro t l p ⟨h, -⟩
  exact hi _ h

theorem sum_blocks_le (hx : Function.Injective x) (v : Sp n) :
    ∑ t, ‖blockOf x v t‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h1 : ∑ t, ‖blockOf x v t‖ ^ 2 = ∑ a : Fin 3 × Fin m, ‖v (x a)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun t _ => EuclideanSpace.norm_sq_eq _
  rw [h1, EuclideanSpace.norm_sq_eq, sum_comp_injective hx fun j => ‖v j‖ ^ 2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity

theorem norm_blockMat_le (hu : uᴴ * u = 1) (hx : Function.Injective x)
    (hy : Function.Injective y) : ‖blockMat u x y‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∑ i, ‖(toEuclideanCLM (𝕜 := ℂ) (blockMat u x y) v) i‖ ^ 2 =
      ∑ a : Fin 3 × Fin m, ‖(toEuclideanCLM (𝕜 := ℂ) (blockMat u x y) v) (y a)‖ ^ 2 := by
    rw [sum_comp_injective hy fun i => ‖(toEuclideanCLM (𝕜 := ℂ) (blockMat u x y) v) i‖ ^ 2]
    refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
    rw [blockMat_mulVec_of_notMem v fun a h => hi (mem_image.2 ⟨a, mem_univ _, h.symm⟩),
      norm_zero, zero_pow two_ne_zero]
  rw [h1, Fintype.sum_prod_type]
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) (sum_blocks_le hx v)
  rw [← norm_op hu (blockOf x v t), EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun l _ => by rw [blockMat_mulVec hx hy]

/-- A vector of a block as a vector of the whole space. -/
noncomputable def spread (x : Fin 3 × Fin m → Fin n) (t : Fin 3) (w : Sp m) : Sp n :=
  ∑ p, w p • EuclideanSpace.single (x (t, p)) (1 : ℂ)

theorem spread_apply (hx : Function.Injective x) (t : Fin 3) (w : Sp m) (p : Fin m) :
    spread x t w (x (t, p)) = w p := by
  rw [spread, WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single p]
  · simp
  · intro q _ hq
    have : x (t, p) ≠ x (t, q) := fun h => hq (congrArg Prod.snd (hx h)).symm
    simp [this]
  · exact fun h => absurd (mem_univ _) h

theorem spread_eq_zero {t : Fin 3} {w : Sp m} {i : Fin n} (h : ∀ p, i = x (t, p) → w p = 0) :
    spread x t w i = 0 := by
  rw [spread, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_eq_zero fun p _ => ?_
  by_cases hi : i = x (t, p)
  · simp [h p hi]
  · simp [hi]

theorem norm_spread (hx : Function.Injective x) (t : Fin 3) (w : Sp m) : ‖spread x t w‖ = ‖w‖ := by
  have h : ‖spread x t w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hinj : Function.Injective fun p => x (t, p) := fun p q hpq =>
      congrArg Prod.snd (hx hpq)
    have h1 : ∑ p, ‖w p‖ ^ 2 = ∑ p, ‖spread x t w (x (t, p))‖ ^ 2 :=
      sum_congr rfl fun p _ => by rw [spread_apply hx]
    rw [h1, sum_comp_injective hinj fun i => ‖spread x t w i‖ ^ 2]
    refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
    rw [spread_eq_zero fun p hp => absurd (mem_image.2 ⟨p, mem_univ _, hp.symm⟩) hi, norm_zero,
      zero_pow two_ne_zero]
  nlinarith [norm_nonneg (spread x t w), norm_nonneg w, sq_nonneg (‖spread x t w‖ - ‖w‖)]

theorem blockOf_spread (hx : Function.Injective x) (t : Fin 3) (w : Sp m) :
    blockOf x (spread x t w) t = w := by
  ext p
  exact spread_apply hx t w p

/-- A lower bound for a compression: a vector `w` supported in `P` with `u w` nearly supported in
`Q`. -/
theorem le_norm_compress (hx : Function.Injective x) (hy : Function.Injective y) (t : Fin 3)
    {S : Finset (Fin n)} {P Q : Finset (Fin m)} (hP : ∀ p, p ∈ P → x (t, p) ∈ S)
    (hQ : ∀ l, l ∈ Q → y (t, l) ∈ S) {w : Sp m} (hw : ∀ p, p ∉ P → w p = 0) {c : ℝ}
    (hw0 : w ≠ 0) (hc : c * ‖w‖ ≤ ‖restr Q (op u w)‖) : c ≤ ‖compress (blockMat u x y) S‖ := by
  set v := spread x t w with hv
  set a := toEuclideanCLM (𝕜 := ℂ) (blockMat u x y) with ha
  set v' : EuclideanSpace ℂ S := WithLp.toLp 2 fun i => v i with hv'
  have hsupp : ∀ i, i ∉ S → v i = 0 := fun i hi =>
    spread_eq_zero fun p hp => hw p fun hpP => hi (hp ▸ hP p hpP)
  have hsum : ∀ f : Fin n → ℝ, (∀ i, i ∉ S → f i = 0) → ∑ i, f i = ∑ i : S, f i := fun f hf => by
    rw [← sum_add_sum_compl S f, sum_eq_zero (s := Sᶜ) fun i hi => hf i (mem_compl.1 hi),
      add_zero, ← sum_coe_sort S f]
  have hvn : ‖v'‖ = ‖w‖ := by
    have h1 : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        hsum (fun i => ‖v i‖ ^ 2) fun i hi => by
          rw [hsupp i hi, norm_zero, zero_pow two_ne_zero]]
    have h2 : ‖v‖ = ‖w‖ := norm_spread hx t w
    rw [h2] at h1
    nlinarith [norm_nonneg v', norm_nonneg w, sq_nonneg (‖v'‖ - ‖w‖)]
  have hblock : ∀ i : S, (toEuclideanCLM (𝕜 := ℂ) (compress (blockMat u x y) S) v') i = a v i :=
    fun i => by
      change ∑ j : S, blockMat u x y i j * v j = ∑ j, blockMat u x y i j * v j
      rw [← sum_add_sum_compl S, sum_eq_zero (s := Sᶜ) fun j hj => by
        rw [hsupp j (mem_compl.1 hj), mul_zero], add_zero, ← sum_coe_sort S]
  have hval : ∀ l, a v (y (t, l)) = op u w l := fun l => by
    rw [ha, blockMat_mulVec hx hy, hv, blockOf_spread hx]
  have hle : ‖restr Q (op u w)‖ ^ 2 ≤
      ‖toEuclideanCLM (𝕜 := ℂ) (compress (blockMat u x y) S) v'‖ ^ 2 := by
    rw [norm_restr_sq, EuclideanSpace.norm_sq_eq]
    have hinj : Function.Injective fun l => y (t, l) := fun p q hpq =>
      congrArg Prod.snd (hy hpq)
    have h1 : ∑ l ∈ Q, ‖op u w l‖ ^ 2 = ∑ i ∈ Q.image fun l => y (t, l), ‖a v i‖ ^ 2 := by
      rw [sum_image fun _ _ _ _ h => hinj h]
      exact sum_congr rfl fun l _ => by rw [← hval]
    have h2 : ∑ i : S, ‖(toEuclideanCLM (𝕜 := ℂ) (compress (blockMat u x y) S) v') i‖ ^ 2 =
        ∑ i ∈ S, ‖a v i‖ ^ 2 := by
      rw [← sum_coe_sort S]
      exact sum_congr rfl fun i _ => by rw [hblock]
    rw [h1, h2]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => by positivity
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hi
    exact hQ l hl
  have hle' : ‖restr Q (op u w)‖ ≤
      ‖toEuclideanCLM (𝕜 := ℂ) (compress (blockMat u x y) S) v'‖ :=
    le_of_sq_le_sq hle (norm_nonneg _)
  have hop := (toEuclideanCLM (𝕜 := ℂ) (compress (blockMat u x y) S)).le_opNorm v'
  rw [l2_opNorm_toEuclideanCLM, hvn] at hop
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  exact le_of_mul_le_mul_right ((hc.trans hle').trans hop) hwpos

/-- If `|P| + |Q| > m`, some nonzero vector is supported in `P` and its image in `Q`. -/
theorem exists_vector (hu : uᴴ * u = 1) {P Q : Finset (Fin m)} (h : m < P.card + Q.card) :
    ∃ w : Sp m, w ≠ 0 ∧ (∀ p, p ∉ P → w p = 0) ∧ ‖restr Q (op u w)‖ = ‖w‖ := by
  let f : coordSub P →ₗ[ℂ] coordSub Qᶜ :=
    LinearMap.codRestrict (coordSub Qᶜ) ((restr Qᶜ ∘ₗ (op u : Sp m →ₗ[ℂ] Sp m)) ∘ₗ
      (coordSub P).subtype) fun x => restr_mem Qᶜ _
  have hdim : Module.finrank ℂ (coordSub Qᶜ) < Module.finrank ℂ (coordSub P) := by
    rw [finrank_coordSub, finrank_coordSub, card_compl, Fintype.card_fin]
    have : Q.card ≤ m := by simpa using card_le_univ Q
    omega
  obtain ⟨w, hwk, hw0⟩ := (LinearMap.ker f).ne_bot_iff.1 (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  have hw : restr Qᶜ (op u (w : Sp m)) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hwk)
  refine ⟨w, fun h0 => hw0 (Subtype.ext h0), w.2, ?_⟩
  have h1 := norm_restr_add Q (op u (w : Sp m))
  rw [hw, norm_zero, norm_op hu] at h1
  nlinarith [norm_nonneg (restr Q (op u (w : Sp m))), norm_nonneg (w : Sp m),
    sq_nonneg (‖restr Q (op u (w : Sp m))‖ - ‖(w : Sp m)‖)]

/-- The dichotomy for one block. -/
theorem block_dichotomy (hu : uᴴ * u = 1) (hx : Function.Injective x) (hy : Function.Injective y)
    {δ : ℝ} (hgood : ∀ P R : Finset (Fin m), P.card = R.card → 1 ≤ P.card →
      P.card < m → ¬ Good δ P R u) (t : Fin 3) (S : Finset (Fin n)) :
    √(1 - δ ^ 2) ≤ max ‖compress (blockMat u x y) S‖ ‖compress (blockMat u x y) Sᶜ‖ ∨
      ((∀ p, x (t, p) ∈ S) ∧ ∀ l, y (t, l) ∉ S) ∨ ((∀ p, x (t, p) ∉ S) ∧ ∀ l, y (t, l) ∈ S) := by
  set P : Finset (Fin m) := univ.filter fun p => x (t, p) ∈ S with hP
  set Q : Finset (Fin m) := univ.filter fun l => y (t, l) ∈ S with hQ
  have hPS : ∀ p, p ∈ P → x (t, p) ∈ S := fun p hp => (mem_filter.1 hp).2
  have hQS : ∀ l, l ∈ Q → y (t, l) ∈ S := fun l hl => (mem_filter.1 hl).2
  have hPS' : ∀ p, p ∈ Pᶜ → x (t, p) ∈ Sᶜ := fun p hp => by
    rw [mem_compl] at hp ⊢
    exact fun h => hp (mem_filter.2 ⟨mem_univ _, h⟩)
  have hQS' : ∀ l, l ∈ Qᶜ → y (t, l) ∈ Sᶜ := fun l hl => by
    rw [mem_compl] at hl ⊢
    exact fun h => hl (mem_filter.2 ⟨mem_univ _, h⟩)
  have hPm : P.card ≤ m := by simpa using card_le_univ P
  have hQm : Q.card ≤ m := by simpa using card_le_univ Q
  have hsq : √(1 - δ ^ 2) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    nlinarith
  rcases lt_trichotomy m (P.card + Q.card) with h | h | h
  · obtain ⟨w, hw0, hw, hwn⟩ := exists_vector hu h
    refine Or.inl (hsq.trans (le_max_of_le_left ?_))
    exact le_norm_compress hx hy t hPS hQS hw hw0 (by rw [one_mul, hwn])
  · by_cases h1 : 1 ≤ P.card ∧ P.card < m
    · -- balanced, not constant
      have hcard : P.card = Qᶜ.card := by
        rw [card_compl, Fintype.card_fin]; omega
      have hng := hgood P Qᶜ hcard h1.1 h1.2
      rw [Good] at hng
      push Not at hng
      obtain ⟨w, hw, hlt⟩ := hng
      have hw0 : w ≠ 0 := fun h0 => by
        rw [h0] at hlt
        simp at hlt
      refine Or.inl (le_max_of_le_left (le_norm_compress hx hy t hPS hQS hw hw0 ?_))
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have h2 := norm_restr_add Q (op u w)
      rw [norm_op hu] at h2
      have h3 : ‖restr Qᶜ (op u w)‖ ^ 2 ≤ (δ * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
      rw [mul_pow] at h3
      rw [mul_pow]
      rcases le_or_gt 0 (1 - δ ^ 2) with h4 | h4
      · rw [Real.sq_sqrt h4]
        nlinarith
      · rw [Real.sqrt_eq_zero_of_nonpos h4.le, zero_pow two_ne_zero, zero_mul]
        positivity
    · -- constant
      right
      by_cases h2 : P.card = m
      · left
        have hPu : P = univ := by
          rw [← card_eq_iff_eq_univ, Fintype.card_fin]; exact h2
        have hQe : Q = ∅ := by
          rw [← card_eq_zero]; omega
        refine ⟨fun p => hPS p (hPu ▸ mem_univ p), fun l hl => ?_⟩
        have : l ∈ Q := mem_filter.2 ⟨mem_univ _, hl⟩
        rw [hQe] at this
        exact notMem_empty _ this
      · right
        have hPe : P = ∅ := by
          rw [← card_eq_zero]; omega
        have hQu : Q = univ := by
          rw [← card_eq_iff_eq_univ, Fintype.card_fin]
          rw [hPe, card_empty] at h
          omega
        refine ⟨fun p hp => ?_, fun l => hQS l (hQu ▸ mem_univ l)⟩
        have : p ∈ P := mem_filter.2 ⟨mem_univ _, hp⟩
        rw [hPe] at this
        exact notMem_empty _ this
  · have h' : m < Pᶜ.card + Qᶜ.card := by
      rw [card_compl, card_compl, Fintype.card_fin]; omega
    obtain ⟨w, hw0, hw, hwn⟩ := exists_vector hu h'
    refine Or.inl (hsq.trans (le_max_of_le_right ?_))
    exact le_norm_compress hx hy t hPS' hQS' hw hw0 (by rw [one_mul, hwn])

/-- Three blocks in a triangle. -/
theorem le_max_compress (hu : uᴴ * u = 1) {x y : Fin 3 × Fin m → Fin n} (hx : Function.Injective x)
    (hy : Function.Injective y) {δ : ℝ}
    (hgood : ∀ P R : Finset (Fin m), P.card = R.card → 1 ≤ P.card → P.card < m → ¬ Good δ P R u)
    {p₁ p₂ p₃ l₁ l₂ l₃ : Fin m} (h₁ : y (0, l₁) = x (1, p₁)) (h₂ : y (0, l₂) = x (2, p₂))
    (h₃ : y (1, l₃) = x (2, p₃)) (S : Finset (Fin n)) :
    √(1 - δ ^ 2) ≤ max ‖compress (blockMat u x y) S‖ ‖compress (blockMat u x y) Sᶜ‖ := by
  by_contra hcon
  have h := fun t => (block_dichotomy hu hx hy hgood t S).resolve_left hcon
  rcases h 0 with ⟨-, a0⟩ | ⟨-, a0⟩
  · rcases h 1 with ⟨b, -⟩ | ⟨b, b'⟩
    · exact a0 l₁ (h₁ ▸ b p₁)
    · rcases h 2 with ⟨c, -⟩ | ⟨c, -⟩
      · exact a0 l₂ (h₂ ▸ c p₂)
      · exact c p₃ (h₃ ▸ b' l₃)
  · rcases h 1 with ⟨b, b'⟩ | ⟨b, -⟩
    · rcases h 2 with ⟨c, -⟩ | ⟨c, -⟩
      · exact b' l₃ (h₃ ▸ c p₃)
      · exact c p₂ (h₂ ▸ a0 l₂)
    · exact b p₁ (h₁ ▸ a0 l₁)

end General

end TriangularLimit
