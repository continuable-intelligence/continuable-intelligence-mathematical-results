import Mathlib

/-! # Projections with a prescribed diagonal

Numbers in `[0, 1]` with an integer sum are the diagonal of an orthogonal projection: induction on
the number of entries in `(0, 1)`, each step one rotation of two coordinates. -/

namespace IsoholonomicMixed

open Matrix Finset

section Rotation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rotation of the coordinates `i` and `j`, by rows. -/
def rot (i j : ι) (c s : ℝ) : Matrix ι ι ℝ := Matrix.of fun k =>
  if k = i then c • Pi.single i 1 + s • Pi.single j 1
  else if k = j then -s • Pi.single i 1 + c • Pi.single j 1 else Pi.single k 1

omit [DecidableEq ι] in
theorem conj_apply (O R : Matrix ι ι ℝ) (k l : ι) : (O * R * Oᵀ) k l = O k ⬝ᵥ (R *ᵥ O l) := by
  rw [Matrix.mul_assoc]
  rfl

omit [Fintype ι] in
theorem rot_row_i (i j : ι) (c s : ℝ) :
    rot i j c s i = c • Pi.single i 1 + s • Pi.single j 1 := if_pos rfl

omit [Fintype ι] in
theorem rot_row_j {i j : ι} (hij : i ≠ j) (c s : ℝ) :
    rot i j c s j = -s • Pi.single i 1 + c • Pi.single j 1 :=
  (if_neg hij.symm).trans (if_pos rfl)

omit [Fintype ι] in
theorem rot_row_k {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) (c s : ℝ) :
    rot i j c s k = Pi.single k 1 := (if_neg hi).trans (if_neg hj)

theorem rot_mul_transpose {i j : ι} (hij : i ≠ j) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    rot i j c s * (rot i j c s)ᵀ = 1 := by
  have e : ∀ k l, (rot i j c s * (rot i j c s)ᵀ) k l = rot i j c s k ⬝ᵥ rot i j c s l :=
    fun _ _ => rfl
  ext k l
  rw [e]
  by_cases hk : k = i
  · subst hk
    by_cases hl : l = k
    · subst hl
      simp [rot_row_i, hij, hij.symm]
      nlinarith
    · by_cases hl' : l = j
      · subst hl'
        simp [rot_row_i, rot_row_j hij, hij, hij.symm]
        ring
      · simp [rot_row_i, rot_row_k hl hl', hl, hl', Ne.symm hl]
  · by_cases hk' : k = j
    · subst hk'
      by_cases hl : l = i
      · subst hl
        simp [rot_row_i, rot_row_j hij, hij, hij.symm]
        ring
      · by_cases hl' : l = k
        · subst hl'
          simp [rot_row_j hij, hij, hij.symm]
          nlinarith
        · simp [rot_row_j hij, rot_row_k hl hl', hl, hl', Ne.symm hl']
    · by_cases hl : l = i
      · subst hl
        simp [rot_row_i, rot_row_k hk hk', hk, hk']
      · by_cases hl' : l = j
        · subst hl'
          simp [rot_row_j hij, rot_row_k hk hk', hk, hk']
        · simp [rot_row_k hk hk', rot_row_k hl hl', Matrix.one_apply, Pi.single_apply, eq_comm]

theorem rot_transpose_mul {i j : ι} (hij : i ≠ j) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    (rot i j c s)ᵀ * rot i j c s = 1 :=
  mul_eq_one_comm.1 (rot_mul_transpose hij h)

variable (R : Matrix ι ι ℝ)

theorem rot_diag_i (i j : ι) (hR : Rᵀ = R) (c s : ℝ) :
    (rot i j c s * R * (rot i j c s)ᵀ) i i =
      c ^ 2 * R i i + s ^ 2 * R j j + 2 * c * s * R i j := by
  have h : R j i = R i j := congrFun (congrFun hR i) j
  rw [conj_apply]
  simp [rot_row_i, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, h]
  ring

theorem rot_diag_j {i j : ι} (hij : i ≠ j) (hR : Rᵀ = R) (c s : ℝ) :
    (rot i j c s * R * (rot i j c s)ᵀ) j j =
      s ^ 2 * R i i + c ^ 2 * R j j - 2 * c * s * R i j := by
  have h : R j i = R i j := congrFun (congrFun hR i) j
  rw [conj_apply]
  simp [rot_row_j hij, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, h, mulVec_neg]
  ring

theorem rot_diag_k {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) (c s : ℝ) :
    (rot i j c s * R * (rot i j c s)ᵀ) k k = R k k := by
  rw [conj_apply]
  simp [rot_row_k hi hj]

end Rotation

theorem carpenter_aux {ι : Type*} [Fintype ι] (k : ℕ) :
    ∀ d : ι → ℝ, (∀ i, 0 ≤ d i) → (∀ i, d i ≤ 1) → (∃ z : ℤ, ∑ i, d i = z) →
      (univ.filter fun i => 0 < d i ∧ d i < 1).card = k →
      ∃ R : Matrix ι ι ℝ, Rᵀ = R ∧ R * R = R ∧ ∀ i, R i i = d i := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro d h0 h1 hz hk
  by_cases hfrac : ∃ i, 0 < d i ∧ d i < 1
  · obtain ⟨i, hi0, hi1⟩ := hfrac
    -- a second fractional entry
    obtain ⟨j, hji, hj0, hj1⟩ : ∃ j, j ≠ i ∧ 0 < d j ∧ d j < 1 := by
      by_contra hno
      push Not at hno
      have hint : ∀ j, ∃ w : ℤ, j ≠ i → d j = w := by
        intro j
        rcases (h0 j).eq_or_lt with h | h
        · exact ⟨0, fun _ => by rw [← h]; simp⟩
        · refine ⟨1, fun hj => ?_⟩
          have := hno j hj h
          rw [le_antisymm (h1 j) this]; simp
      choose w hw using hint
      obtain ⟨z, hz⟩ := hz
      rw [← add_sum_erase univ d (mem_univ i),
        sum_congr rfl fun j hj => hw j (ne_of_mem_erase hj), ← Int.cast_sum] at hz
      have hdi : d i = ((z - ∑ j ∈ univ.erase i, w j : ℤ) : ℝ) := by push_cast at hz ⊢; linarith
      rw [hdi] at hi0 hi1
      have e0 : 0 < z - ∑ j ∈ univ.erase i, w j := by exact_mod_cast hi0
      have e1 : z - ∑ j ∈ univ.erase i, w j < 1 := by exact_mod_cast hi1
      omega
    obtain ⟨a, b, hab, ha1, hb0, hba, hor⟩ : ∃ a b : ℝ, a + b = d i + d j ∧ a ≤ 1 ∧ 0 ≤ b ∧
        (b ≤ d i ∧ d i ≤ a) ∧ (b = 0 ∨ a = 1) := by
      rcases le_total (d i + d j) 1 with h | h
      · exact ⟨d i + d j, 0, by ring, h, le_rfl, ⟨hi0.le, by linarith⟩, Or.inl rfl⟩
      · exact ⟨1, d i + d j - 1, by ring, le_rfl, by linarith, ⟨by linarith, hi1.le⟩, Or.inr rfl⟩
    set d' : ι → ℝ := Function.update (Function.update d i a) j b with hd'
    have di : d' i = a := by simp [hd', hji.symm]
    have dj : d' j = b := by simp [hd']
    have dk : ∀ x, x ≠ i → x ≠ j → d' x = d x := fun x hx hy => by simp [hd', hx, hy]
    have hsum : ∑ x, d' x = ∑ x, d x := by
      have e : ∀ f : ι → ℝ, ∑ x, f x = f i + (f j + ∑ x ∈ (univ.erase i).erase j, f x) := by
        intro f
        rw [add_sum_erase _ f (mem_erase.2 ⟨hji, mem_univ j⟩), add_sum_erase univ f (mem_univ i)]
      rw [e d', e d, di, dj, sum_congr rfl fun x hx =>
        dk x (ne_of_mem_erase (mem_of_mem_erase hx)) (ne_of_mem_erase hx)]
      linarith
    have hlt : (univ.filter fun x => 0 < d' x ∧ d' x < 1).card < k := by
      rw [← hk]
      refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
      · rw [mem_filter] at hx ⊢
        refine ⟨mem_univ x, ?_⟩
        by_cases hxi : x = i
        · rw [hxi]; exact ⟨hi0, hi1⟩
        · by_cases hxj : x = j
          · rw [hxj]; exact ⟨hj0, hj1⟩
          · rw [← dk x hxi hxj]; exact hx.2
      · rcases hor with h | h
        · have hm := hsub (mem_filter.2 ⟨mem_univ j, hj0, hj1⟩)
          rw [mem_filter, dj, h] at hm
          exact lt_irrefl _ hm.2.1
        · have hm := hsub (mem_filter.2 ⟨mem_univ i, hi0, hi1⟩)
          rw [mem_filter, di, h] at hm
          exact lt_irrefl _ hm.2.2
    have h0' : ∀ x, 0 ≤ d' x := by
      intro x
      by_cases hxj : x = j
      · rw [hxj, dj]; exact hb0
      · by_cases hxi : x = i
        · rw [hxi, di]; linarith [hba.2]
        · rw [dk x hxi hxj]; exact h0 x
    have h1' : ∀ x, d' x ≤ 1 := by
      intro x
      by_cases hxj : x = j
      · rw [hxj, dj]; linarith [hba.1]
      · by_cases hxi : x = i
        · rw [hxi, di]; exact ha1
        · rw [dk x hxi hxj]; exact h1 x
    obtain ⟨R, hRt, hRR, hRd⟩ := ih _ hlt d' h0' h1' (by rw [hsum]; exact hz) rfl
    set φ : ℝ → ℝ := fun θ => Real.cos θ ^ 2 * R i i + Real.sin θ ^ 2 * R j j +
      2 * Real.cos θ * Real.sin θ * R i j with hφ
    have hcont : Continuous φ := by rw [hφ]; fun_prop
    obtain ⟨θ, -, hθ⟩ : d i ∈ φ '' Set.Icc 0 (Real.pi / 2) := by
      refine intermediate_value_Icc' (by positivity) hcont.continuousOn ⟨?_, ?_⟩
      · have e : φ (Real.pi / 2) = b := by simp [hφ, hRd, dj]
        rw [e]; exact hba.1
      · have e : φ 0 = a := by simp [hφ, hRd, di]
        rw [e]; exact hba.2
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    set O := rot i j (Real.cos θ) (Real.sin θ)
    have hOO : Oᵀ * O = 1 := rot_transpose_mul hji.symm hcs
    refine ⟨O * R * Oᵀ, ?_, ?_, fun x => ?_⟩
    · rw [transpose_mul, transpose_mul, transpose_transpose, hRt, Matrix.mul_assoc]
    · calc O * R * Oᵀ * (O * R * Oᵀ) = O * (R * (Oᵀ * O) * R) * Oᵀ := by
            simp only [Matrix.mul_assoc]
        _ = O * R * Oᵀ := by rw [hOO, Matrix.mul_one, hRR]
    · have hi' := rot_diag_i R i j hRt (Real.cos θ) (Real.sin θ)
      have hj' := rot_diag_j R hji.symm hRt (Real.cos θ) (Real.sin θ)
      have hθ' : Real.cos θ ^ 2 * R i i + Real.sin θ ^ 2 * R j j +
        2 * Real.cos θ * Real.sin θ * R i j = d i := hθ
      by_cases hxi : x = i
      · rw [hxi]; exact hi'.trans hθ'
      · by_cases hxj : x = j
        · rw [hxj]
          refine hj'.trans ?_
          have hi2 : R i i = a := (hRd i).trans di
          have hj2 : R j j = b := (hRd j).trans dj
          have e : (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (R i i + R j j) = d i + d j := by
            rw [hcs, hi2, hj2, one_mul, hab]
          linarith
        · exact (rot_diag_k R hxi hxj _ _).trans ((hRd x).trans (dk x hxi hxj))
  · push Not at hfrac
    refine ⟨diagonal d, diagonal_transpose d, ?_, fun i => diagonal_apply_eq d i⟩
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rcases (h0 i).eq_or_lt with h | h
    · rw [← h]; ring
    · rw [le_antisymm (h1 i) (hfrac i h)]; ring

/-- Numbers in `[0, 1]` with an integer sum are the diagonal of an orthogonal projection. -/
theorem carpenter {ι : Type*} [Fintype ι] (d : ι → ℝ) (h0 : ∀ i, 0 ≤ d i)
    (h1 : ∀ i, d i ≤ 1) (hz : ∃ z : ℤ, ∑ i, d i = z) :
    ∃ R : Matrix ι ι ℂ, Rᴴ = R ∧ R * R = R ∧ ∀ i, R i i = d i := by
  obtain ⟨R, hRt, hRR, hRd⟩ := carpenter_aux _ d h0 h1 hz rfl
  refine ⟨R.map Complex.ofReal, ?_, ?_, fun i => ?_⟩
  · conv_rhs => rw [← hRt]
    ext i j
    simp
  · have := Matrix.map_mul (L := R) (M := R) (f := Complex.ofRealHom)
    rw [hRR] at this
    exact this.symm
  · simp [hRd]

/-- A projection vanishes on the rows where its diagonal vanishes. -/
theorem projection_apply_eq_zero {ι : Type*} [Fintype ι] {R : Matrix ι ι ℂ} (hR : Rᴴ = R)
    (hRR : R * R = R) {i : ι} (hi : R i i = 0) (j : ι) : R i j = 0 := by
  have h : ∑ k, (Complex.normSq (R i k) : ℂ) = 0 := by
    rw [← hi]
    conv_rhs => rw [← hRR, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    have e : R k i = star (R i k) := (congrFun (congrFun hR k) i).symm
    rw [e, Complex.star_def, Complex.mul_conj]
  have h' : ∑ k, Complex.normSq (R i k) = 0 := by exact_mod_cast h
  exact Complex.normSq_eq_zero.1
    ((sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).1 h' j (mem_univ j))

/-- An orthonormal family of columns extends by `h` further columns when there is room. -/
theorem exists_extension {N : ℕ} {X H : Type*} [Fintype X] [DecidableEq X] [Fintype H]
    [DecidableEq H] (E : Matrix (Fin N) X ℂ) (hE : Eᴴ * E = 1)
    (hc : Fintype.card X + Fintype.card H ≤ N) :
    ∃ K : Matrix (Fin N) H ℂ, Kᴴ * K = 1 ∧ Eᴴ * K = 0 := by
  classical
  let Z := X ⊕ Fin (N - Fintype.card X)
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = Fintype.card Z := by
    simp only [Z, finrank_euclideanSpace, Fintype.card_fin, Fintype.card_sum]
    omega
  let v : Z → EuclideanSpace ℂ (Fin N) :=
    Sum.elim (fun x => WithLp.toLp 2 (fun r => E r x)) (fun _ => 0)
  have hin : ∀ x y, inner ℂ (v (Sum.inl x)) (v (Sum.inl y)) = (1 : Matrix X X ℂ) x y := by
    intro x y
    rw [← hE]
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, mul_comm]
  have hv : Orthonormal ℂ ((Set.range (Sum.inl : X → Z)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    simp only [Set.domRestrict_apply, hin, Matrix.one_apply]
    by_cases h : x = y <;> simp [h, Subtype.ext_iff]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  have hbE : ∀ x r, b (Sum.inl x) r = E r x := by
    intro x r
    rw [hb (Sum.inl x) ⟨x, rfl⟩]
    rfl
  obtain ⟨e⟩ : Nonempty (H ↪ Fin (N - Fintype.card X)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  have hbb : ∀ z w, ∑ r, star (b z r) * b w r = if z = w then (1 : ℂ) else 0 := by
    intro z w
    rw [← b.inner_eq_ite]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  refine ⟨Matrix.of fun r h => b (Sum.inr (e h)) r, ?_, ?_⟩
  · ext h h'
    have := hbb (Sum.inr (e h)) (Sum.inr (e h'))
    have e' : (Sum.inr (e h) : Z) = Sum.inr (e h') ↔ h = h' :=
      Sum.inr_injective.eq_iff.trans e.injective.eq_iff
    simp only [e'] at this
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · ext x h
    have := hbb (Sum.inl x) (Sum.inr (e h))
    simpa [Matrix.mul_apply, hbE] using this

/-- A projection with a prescribed diagonal compression, blockwise over groups of columns; a group
with a noninteger sum uses one further dimension. -/
theorem exists_grouped_projection {N : ℕ} {X G : Type*} [Fintype X] [DecidableEq X] [Finite G]
    [DecidableEq G] (E : Matrix (Fin N) X ℂ) (hE : Eᴴ * E = 1) (q : X → ℝ) (h0 : ∀ x, 0 ≤ q x)
    (h1 : ∀ x, q x ≤ 1) (γ : X → G) (H : Finset G)
    (hH : ∀ g, g ∉ H → ∃ z : ℤ, ∑ x, (if γ x = g then q x else 0) = z)
    (hc : Fintype.card X + H.card ≤ N) :
    ∃ R : Matrix (Fin N) (Fin N) ℂ, Rᴴ = R ∧ R * R = R ∧
      (∀ x, (Eᴴ * R * E) x x = q x) ∧ ∀ x y, γ x ≠ γ y → (Eᴴ * R * E) x y = 0 := by
  have := Fintype.ofFinite G
  obtain ⟨K, hK, hEK⟩ := exists_extension (H := H) E hE (by rwa [Fintype.card_coe])
  let s : G → ℝ := fun g => ∑ x, (if γ x = g then q x else 0)
  let D : G → X ⊕ H → ℝ := fun g => Sum.elim (fun x => if γ x = g then q x else 0)
    (fun h => if (h : G) = g then ⌈s g⌉ - s g else 0)
  have hD : ∀ g, ∃ R : Matrix (X ⊕ H) (X ⊕ H) ℂ, Rᴴ = R ∧ R * R = R ∧ ∀ u, R u u = D g u := by
    intro g
    refine carpenter (D g) ?_ ?_ ?_
    · rintro (x | h)
      · simp only [D, Sum.elim_inl]; split_ifs <;> [exact h0 x; exact le_rfl]
      · simp only [D, Sum.elim_inr]
        split_ifs <;> [exact sub_nonneg.2 (Int.le_ceil _); exact le_rfl]
    · rintro (x | h)
      · simp only [D, Sum.elim_inl]; split_ifs <;> [exact h1 x; exact zero_le_one]
      · simp only [D, Sum.elim_inr]
        split_ifs <;> [(have := Int.ceil_lt_add_one (s g); linarith); exact zero_le_one]
    · rw [Fintype.sum_sum_type]
      simp only [D, Sum.elim_inl, Sum.elim_inr]
      by_cases hg : g ∈ H
      · refine ⟨⌈s g⌉, ?_⟩
        have e : ∑ h : H, (if (h : G) = g then ((⌈s g⌉ : ℝ) - s g) else 0) = ⌈s g⌉ - s g := by
          rw [sum_eq_single ⟨g, hg⟩ (fun h _ hne => if_neg fun e => hne (Subtype.ext e))
            (fun h => absurd (mem_univ _) h)]
          simp
        rw [e]
        simp only [s]; ring
      · obtain ⟨z, hz⟩ := hH g hg
        refine ⟨z, ?_⟩
        have e : ∑ h : H, (if (h : G) = g then ((⌈s g⌉ : ℝ) - s g) else 0) = 0 :=
          sum_eq_zero fun h _ => if_neg fun (e : (h : G) = g) => hg (e ▸ h.2)
        rw [e, hz, add_zero]
  choose P hPh hPP hPd using hD
  have hsupp : ∀ g u v, D g u = 0 → P g u v = 0 := fun g u v h =>
    projection_apply_eq_zero (hPh g) (hPP g) (by rw [hPd, h]; simp) v
  have hsupp' : ∀ g u v, D g v = 0 → P g u v = 0 := fun g u v h => by
    have e : P g u v = star (P g v u) := (congrFun (congrFun (hPh g) u) v).symm
    rw [e, hsupp g v u h, star_zero]
  have hdisj : ∀ g g' u, g ≠ g' → D g u = 0 ∨ D g' u = 0 := by
    rintro g g' (x | h) hne
    · simp only [D, Sum.elim_inl]
      by_cases hx : γ x = g
      · exact Or.inr (if_neg fun e => hne (hx.symm.trans e))
      · exact Or.inl (if_neg hx)
    · simp only [D, Sum.elim_inr]
      by_cases hx : (h : G) = g
      · exact Or.inr (if_neg fun e => hne (hx.symm.trans e))
      · exact Or.inl (if_neg hx)
  have hPQ : ∀ g g', g ≠ g' → P g * P g' = 0 := by
    intro g g' hne
    ext u v
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun w _ => ?_
    rcases hdisj g g' w hne with h | h
    · rw [hsupp' g u w h, zero_mul]
    · rw [hsupp g' w v h, mul_zero]
  let Q : Matrix (X ⊕ H) (X ⊕ H) ℂ := ∑ g, P g
  have hQh : Qᴴ = Q := by
    simp only [Q]
    rw [conjTranspose_sum]
    exact sum_congr rfl fun g _ => hPh g
  have hQQ : Q * Q = Q := by
    simp only [Q]
    rw [Matrix.sum_mul]
    refine sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_sum, sum_eq_single g (fun g' _ hne => hPQ g g' hne.symm)
      (fun h => absurd (mem_univ _) h), hPP]
  let W : Matrix (Fin N) (X ⊕ H) ℂ := fromCols E K
  have hKE : Kᴴ * E = 0 := by
    have := congrArg conjTranspose hEK
    simpa [conjTranspose_mul] using this
  have hWW : Wᴴ * W = 1 := by
    simp only [W]
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, hE, hK, hEK, hKE,
      fromBlocks_one]
  have hEW : Eᴴ * W = fromCols 1 0 := by
    simp only [W]
    rw [mul_fromCols, hE, hEK]
  have hWE : Wᴴ * E = fromRows 1 0 := by
    simp only [W]
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, hE, hKE]
  have hcomp : ∀ x y, (Eᴴ * (W * Q * Wᴴ) * E) x y = Q (Sum.inl x) (Sum.inl y) := by
    intro x y
    have e : Eᴴ * (W * Q * Wᴴ) * E = (Eᴴ * W) * Q * (Wᴴ * E) := by simp only [Matrix.mul_assoc]
    rw [e, hEW, hWE, ← fromBlocks_toBlocks Q, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]
    rfl
  refine ⟨W * Q * Wᴴ, ?_, ?_, fun x => ?_, fun x y hxy => ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hQh, Matrix.mul_assoc]
  · calc W * Q * Wᴴ * (W * Q * Wᴴ) = W * (Q * (Wᴴ * W) * Q) * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * Q * Wᴴ := by rw [hWW, Matrix.mul_one, hQQ]
  · rw [hcomp]
    simp only [Q, Matrix.sum_apply, hPd, D, Sum.elim_inl]
    rw [sum_eq_single (γ x) (fun g _ hne => by rw [if_neg hne.symm]; simp)
      (fun h => absurd (mem_univ _) h), if_pos rfl]
  · rw [hcomp]
    simp only [Q, Matrix.sum_apply]
    refine sum_eq_zero fun g _ => ?_
    by_cases hx : γ x = g
    · exact hsupp' g _ _ (if_neg fun e => hxy (hx.trans e.symm))
    · exact hsupp g _ _ (if_neg hx)

end IsoholonomicMixed
