import RotaBinary.BlockSumArrangement

/-!
# Designs for `k` free rows and their block sums

A frame of `n` bases of `𝔽₂^(n+1)` in which every row but `k` is one basis, in any orders, is read
in the coordinates of that basis. A design for the `k` free bases `u j` (`KFreeAt`) is a set `S c`
of `N - 1 - k` coordinates for every column `c` (`N = n + 1`), each coordinate lying in `N - 1 - k`
of these sets, orders `f j` of the bases `u j`, and an invertible matrix `g` of column normals with
`g c t = 0` on `S c`, `g c` orthogonal to every `u j (f j c)`, and the vectors `u j (f j c)`
independent off `S c`.

* `kFree_sum`: designs glue along a block sum of coordinates; the Laplace partition over `𝔽₂`
  (`exists_laplace_partition`) is applied to each free basis separately, and the block-diagonal
  `g` serves both blocks.
* `kFree_of_r2'`, `r2'_of_kFree`: at order `k + 1` the sets `S c` are empty, and a design for
  every `k` bases is `R2' k` itself; with the sums, `R2' k` gives designs at every multiple of
  `k + 1` (`kFree_of_r2'_dvd`).
* `succ_le_card_of_kFree`: a design for `k` free rows on a nonempty block has order at least
  `k + 1` (the frame of `k` coordinate bases), so a sum of two nonempty blocks has order at least
  `2 (k + 1)` (`two_mul_succ_le_card_sum`), while `R2' n` is the design for `n` free rows at
  order `n + 1`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- A design for `k` free bases `u j` of `𝔽₂^κ` over the coordinate background. -/
def KFreeAt {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ} (u : Fin k → Matrix κ κ (ZMod 2)) :
    Prop :=
  ∃ (S : κ → Finset κ) (f : Fin k → Equiv.Perm κ) (g : Matrix κ κ (ZMod 2)),
    g.det ≠ 0 ∧ (∀ c, ∀ t ∈ S c, g c t = 0) ∧ (∀ j c, (g *ᵥ u j (f j c)) c = 0) ∧
      (∀ c, (S c).card + (k + 1) = Fintype.card κ) ∧
      (∀ t, (Finset.univ.filter fun c => t ∈ S c).card + (k + 1) = Fintype.card κ) ∧
      ∀ c (x : Fin k → ZMod 2), (∀ t, t ∉ S c → ∑ j, x j * u j (f j c) t = 0) → x = 0

/-- Every `k` bases of `𝔽₂^κ` have a design. -/
def KFree (k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ u : Fin k → Matrix κ κ (ZMod 2), (∀ j, (u j).det ≠ 0) → KFreeAt u

/-- Designs move along a bijection of the coordinates. -/
theorem kFree_of_equiv {k : ℕ} {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (h : KFree k κ) (e : κ ≃ κ') : KFree k κ' := by
  intro u hu
  obtain ⟨S, f, g, hg, hgS, hgu, hS, hT, hcol⟩ :=
    h (fun j => (u j).submatrix e e) fun j => by rw [det_submatrix_equiv_self]; exact hu j
  have hcard : Fintype.card κ' = Fintype.card κ := (Fintype.card_congr e).symm
  have hmem : ∀ c' t', t' ∈ (S (e.symm c')).map e.toEmbedding ↔ e.symm t' ∈ S (e.symm c') :=
    fun _ _ => Finset.mem_map_equiv
  refine ⟨fun c' => (S (e.symm c')).map e.toEmbedding, fun j => e.permCongr (f j),
    g.submatrix e.symm e.symm, by rwa [det_submatrix_equiv_self], ?_, ?_, ?_, ?_, ?_⟩
  · intro c' t' ht
    rw [hmem] at ht
    exact hgS _ _ ht
  · intro j c'
    have hw : (u j (e.permCongr (f j) c') ∘ e.symm.symm) =
        ((u j).submatrix e e) (f j (e.symm c')) := by
      funext t
      simp [Equiv.permCongr_apply]
    rw [submatrix_mulVec_equiv, Function.comp_apply, hw]
    exact hgu j _
  · intro c'
    rw [Finset.card_map, hcard]
    exact hS _
  · intro t'
    have hfil : (Finset.univ.filter fun c' => t' ∈ (S (e.symm c')).map e.toEmbedding) =
        (Finset.univ.filter fun c => e.symm t' ∈ S c).map e.toEmbedding := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [hfil, Finset.card_map, hcard]
    exact hT _
  · intro c' x hx
    refine hcol (e.symm c') x fun t ht => ?_
    have h2 := hx (e t) (by rw [hmem, Equiv.symm_apply_apply]; exact ht)
    simpa [Equiv.permCongr_apply] using h2

/-- **Block sums of designs.** Each free basis is split by its own Laplace partition. -/
theorem kFree_sum {k : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hα : KFree k α) (hβ : KFree k β) : KFree k (α ⊕ β) := by
  intro u hu
  choose τ hτ1 hτ2 using fun j =>
    exists_laplace_partition (u j)ᵀ (by rw [det_transpose]; exact hu j)
  have h1 : ∀ j, (Matrix.of fun a a' => u j (τ j (Sum.inl a)) (Sum.inl a') :
      Matrix α α (ZMod 2)).det ≠ 0 := by
    intro j
    rw [← det_transpose]
    exact hτ1 j
  have h2 : ∀ j, (Matrix.of fun b b' => u j (τ j (Sum.inr b)) (Sum.inr b') :
      Matrix β β (ZMod 2)).det ≠ 0 := by
    intro j
    rw [← det_transpose]
    exact hτ2 j
  obtain ⟨S1, f1, g1, hg1, hgS1, hgu1, hS1, hT1, hcol1⟩ :=
    hα (fun j => Matrix.of fun a a' => u j (τ j (Sum.inl a)) (Sum.inl a')) h1
  obtain ⟨S2, f2, g2, hg2, hgS2, hgu2, hS2, hT2, hcol2⟩ :=
    hβ (fun j => Matrix.of fun b b' => u j (τ j (Sum.inr b)) (Sum.inr b')) h2
  refine ⟨Sum.elim (fun a => (S1 a).disjSum Finset.univ) (fun b => Finset.univ.disjSum (S2 b)),
    fun j => τ j * Equiv.Perm.sumCongr (f1 j) (f2 j), Matrix.fromBlocks g1 0 0 g2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_fromBlocks_zero₂₁]
    exact mul_ne_zero hg1 hg2
  · rintro (a | b) (a' | b') hk
    · simp only [Sum.elim_inl, Finset.inl_mem_disjSum] at hk
      rw [fromBlocks_apply₁₁]
      exact hgS1 a a' hk
    · simp
    · simp
    · simp only [Sum.elim_inr, Finset.inr_mem_disjSum] at hk
      rw [fromBlocks_apply₂₂]
      exact hgS2 b b' hk
  · intro j
    rintro (a | b)
    · rw [fromBlocks_mulVec]
      simp only [Sum.elim_inl, zero_mulVec, add_zero]
      exact hgu1 j a
    · rw [fromBlocks_mulVec]
      simp only [Sum.elim_inr, zero_mulVec, zero_add]
      exact hgu2 j b
  · rintro (a | b)
    · have h := hS1 a
      simp only [Sum.elim_inl, Finset.card_disjSum, Finset.card_univ, Fintype.card_sum]
      omega
    · have h := hS2 b
      simp only [Sum.elim_inr, Finset.card_disjSum, Finset.card_univ, Fintype.card_sum]
      omega
  · rintro (a' | b')
    · have h := hT1 a'
      rw [Finset.card_filter] at h ⊢
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.inl_mem_disjSum, Finset.mem_univ,
        ↓reduceIte, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_sum]
      omega
    · have h := hT2 b'
      rw [Finset.card_filter] at h ⊢
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.inr_mem_disjSum, Finset.mem_univ,
        ↓reduceIte, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_sum]
      omega
  · rintro (a | b) x hx
    · exact hcol1 a x fun a' ha' => hx (Sum.inl a') (by simpa using ha')
    · exact hcol2 b x fun b' hb' => hx (Sum.inr b') (by simpa using hb')

/-- Designs of orders `a` and `b` give designs of order `a + b`. -/
theorem kFree_add {k a b : ℕ} (ha : KFree k (Fin a)) (hb : KFree k (Fin b)) :
    KFree k (Fin (a + b)) :=
  kFree_of_equiv (kFree_sum ha hb) finSumFinEquiv

/-- **Designs of order `k + 1` from `R2' k`**: the sets `S c` are empty. -/
theorem kFree_of_r2' {k : ℕ} (h : R2' k) : KFree k (Fin (k + 1)) := by
  intro u hu
  obtain ⟨σ, hσ⟩ := h u fun j => (linearIndependent_iff_det_ne_zero (u j)).2 (hu j)
  obtain ⟨hli, g, hg, hgA⟩ := (linearIndependent_columnNormal_iff_coord u σ).1 hσ
  refine ⟨fun _ => ∅, σ, g, hg, fun _ _ ht => absurd ht (Finset.notMem_empty _), hgA,
    fun _ => by simp, fun _ => by simp, fun c x hx => funext fun j => ?_⟩
  have hw := Fintype.linearIndependent_iff.1 (hli c) x (by
    funext t
    have h0 := hx t (Finset.notMem_empty t)
    simpa [Finset.sum_apply] using h0)
  exact hw j

/-- **`R2' n` from designs of order `n + 1`**: a design for `n` free rows is a placement. -/
theorem r2'_of_kFree {n : ℕ} (h : KFree n (Fin (n + 1))) : R2' n := by
  intro A hA
  obtain ⟨S, f, g, hg, -, hgu, -, -, hcol⟩ :=
    h A fun i => (linearIndependent_iff_det_ne_zero (A i)).1 (hA i)
  refine ⟨f, (linearIndependent_columnNormal_iff_coord A f).2 ⟨fun c => ?_, g, hg, hgu⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have h0 := hcol c w fun t _ => by
    have h1 := congrFun hw t
    rw [Finset.sum_apply] at h1
    simpa using h1
  exact fun i => congrFun h0 i

/-- `R2' n` is the design for `n` free rows at order `n + 1`. -/
theorem r2'_iff_kFree {n : ℕ} : R2' n ↔ KFree n (Fin (n + 1)) :=
  ⟨kFree_of_r2', r2'_of_kFree⟩

/-- Designs of order `N` repeat along every multiple of `N`. -/
theorem kFree_mul {k N : ℕ} (h : KFree k (Fin N)) : ∀ m : ℕ, KFree k (Fin ((m + 1) * N))
  | 0 => kFree_of_equiv h (finCongr (by ring))
  | m + 1 => kFree_of_equiv (kFree_add (kFree_mul h m) h) (finCongr (by ring))

/-- **The ladder**: `R2' k` gives designs for `k` free rows at every positive multiple of
`k + 1`. -/
theorem kFree_of_r2'_dvd {k N : ℕ} (h : R2' k) (hN : (k + 1) ∣ N) (h0 : 0 < N) :
    KFree k (Fin N) := by
  obtain ⟨m, rfl⟩ := hN
  cases m with
  | zero => simp at h0
  | succ m => exact kFree_of_equiv (kFree_mul (kFree_of_r2' h) m) (finCongr (by ring))

/-- **The order bound.** A design for `k` free rows on a nonempty block has order at least
`k + 1`: the frame of `k` coordinate bases already asks `#S c + k + 1 = N`. -/
theorem succ_le_card_of_kFree {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (h : KFree k κ) : k + 1 ≤ Fintype.card κ := by
  obtain ⟨S, -, -, -, -, -, hS, -, -⟩ := h (fun _ => 1) fun _ => by simp
  have h1 := hS (Classical.arbitrary κ)
  omega

/-- No design for `k` free rows exists at an order `N` with `1 ≤ N ≤ k`. -/
theorem not_kFree_of_le {k N : ℕ} (hN : 1 ≤ N) (hNk : N ≤ k) : ¬ KFree k (Fin N) := by
  intro h
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h1 := succ_le_card_of_kFree h
  rw [Fintype.card_fin] at h1
  omega

/-- **Where the block sums stop.** A sum of two nonempty blocks carrying designs for `k` free
rows has order at least `2 (k + 1)`. -/
theorem two_mul_succ_le_card_sum {k : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β] (hα : KFree k α) (hβ : KFree k β) :
    2 * (k + 1) ≤ Fintype.card (α ⊕ β) := by
  have h1 := succ_le_card_of_kFree hα
  have h2 := succ_le_card_of_kFree hβ
  rw [Fintype.card_sum]
  omega

end RotaBinary
