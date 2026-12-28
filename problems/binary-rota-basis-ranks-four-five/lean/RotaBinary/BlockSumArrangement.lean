import RotaBinary.LaplacePartition
import RotaBinary.RegularDecomposition
import RotaBinary.EsLaw

/-!
# Two free rows by block sums

A frame of `n` bases of `𝔽₂^(n+1)` in which every row but two is one basis `b`, in any orders,
has a placement with independent column normals for every `n ≥ 2` with `n ≠ 4`
(`exists_columnNormal_of_rows_eq_but_two`).

In the coordinates of `b` the background rows are the coordinate vectors. A design for the two free
rows `u, v` (`TwoFreeAt`) is a set `S c` of `N - 3` coordinates for every column `c`
(`N = n + 1`), each coordinate lying in `N - 3` of these sets, orders `f, f'` of `u, v`, and an
invertible matrix `g` of column normals with `g c k = 0` on `S c`, `g c` orthogonal to
`u (f c)` and to `v (f' c)`, and `u (f c), v (f' c)` independent off `S c`. A regular relation
is a union of permutations (`exists_perms_of_regular`), so the background rows are placed on the
sets `S c`, and the coordinate criterion turns the design into independent column normals.

Designs glue along a block sum of coordinates (`twoFree_sum`): the Laplace partition over `𝔽₂`
(`exists_laplace_partition`) splits each free basis into two blocks, each block carries its own
design, and the block-diagonal `g` serves both. The designs of order `3` and `4` come from the
rank-two and rank-three cases (`r2'_two`, `r2'_three`), and `6 = 3 + 3`, `7 = 3 + 4`,
`8 = 4 + 4`, `N = 3 + (N - 3)` for `N ≥ 9` give every order `N ≥ 3` with `N ≠ 5`
(`twoFree_of_card`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- A design for two free bases `u, v` of `𝔽₂^κ` over the coordinate background. -/
def TwoFreeAt {κ : Type} [Fintype κ] [DecidableEq κ] (u v : Matrix κ κ (ZMod 2)) : Prop :=
  ∃ (S : κ → Finset κ) (f f' : Equiv.Perm κ) (g : Matrix κ κ (ZMod 2)),
    g.det ≠ 0 ∧ (∀ c, ∀ k ∈ S c, g c k = 0) ∧ (∀ c, (g *ᵥ u (f c)) c = 0) ∧
      (∀ c, (g *ᵥ v (f' c)) c = 0) ∧ (∀ c, (S c).card + 3 = Fintype.card κ) ∧
      (∀ k, (Finset.univ.filter fun c => k ∈ S c).card + 3 = Fintype.card κ) ∧
      ∀ c (x y : ZMod 2), (∀ k, k ∉ S c → x * u (f c) k + y * v (f' c) k = 0) →
        x = 0 ∧ y = 0

/-- Every pair of bases of `𝔽₂^κ` has a design. -/
def TwoFree (κ : Type) [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ u v : Matrix κ κ (ZMod 2), u.det ≠ 0 → v.det ≠ 0 → TwoFreeAt u v

/-- Designs move along a bijection of the coordinates. -/
theorem twoFree_of_equiv {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (h : TwoFree κ) (e : κ ≃ κ') : TwoFree κ' := by
  intro u v hu hv
  obtain ⟨S, f, f', g, hg, hgS, hgu, hgv, hS, hT, hcol⟩ :=
    h (u.submatrix e e) (v.submatrix e e) (by rwa [det_submatrix_equiv_self])
      (by rwa [det_submatrix_equiv_self])
  have hcard : Fintype.card κ' = Fintype.card κ := (Fintype.card_congr e).symm
  have hmem : ∀ c' k', k' ∈ (S (e.symm c')).map e.toEmbedding ↔ e.symm k' ∈ S (e.symm c') :=
    fun _ _ => Finset.mem_map_equiv
  refine ⟨fun c' => (S (e.symm c')).map e.toEmbedding, e.permCongr f, e.permCongr f',
    g.submatrix e.symm e.symm, by rwa [det_submatrix_equiv_self], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c' k' hk
    rw [hmem] at hk
    exact hgS _ _ hk
  · intro c'
    have hw : (u (e.permCongr f c') ∘ e.symm.symm) = (u.submatrix e e) (f (e.symm c')) := by
      funext k
      simp [Equiv.permCongr_apply]
    rw [submatrix_mulVec_equiv, Function.comp_apply, hw]
    exact hgu _
  · intro c'
    have hw : (v (e.permCongr f' c') ∘ e.symm.symm) = (v.submatrix e e) (f' (e.symm c')) := by
      funext k
      simp [Equiv.permCongr_apply]
    rw [submatrix_mulVec_equiv, Function.comp_apply, hw]
    exact hgv _
  · intro c'
    rw [Finset.card_map, hcard]
    exact hS _
  · intro k'
    have hfil : (Finset.univ.filter fun c' => k' ∈ (S (e.symm c')).map e.toEmbedding) =
        (Finset.univ.filter fun c => e.symm k' ∈ S c).map e.toEmbedding := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [hfil, Finset.card_map, hcard]
    exact hT _
  · intro c' x y hxy
    refine hcol (e.symm c') x y fun k hk => ?_
    have h2 := hxy (e k) (by rw [hmem, Equiv.symm_apply_apply]; exact hk)
    simpa [Equiv.permCongr_apply] using h2

/-- **Block sums of designs.** -/
theorem twoFree_sum {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hα : TwoFree α) (hβ : TwoFree β) : TwoFree (α ⊕ β) := by
  intro u v hu hv
  obtain ⟨τ, hτ1, hτ2⟩ := exists_laplace_partition uᵀ (by rwa [det_transpose])
  obtain ⟨τ', hτ1', hτ2'⟩ := exists_laplace_partition vᵀ (by rwa [det_transpose])
  have h1 :
      (Matrix.of fun a a' => u (τ (Sum.inl a)) (Sum.inl a') : Matrix α α (ZMod 2)).det ≠ 0 := by
    rw [← det_transpose]; exact hτ1
  have h2 :
      (Matrix.of fun b b' => u (τ (Sum.inr b)) (Sum.inr b') : Matrix β β (ZMod 2)).det ≠ 0 := by
    rw [← det_transpose]; exact hτ2
  have h1' :
      (Matrix.of fun a a' => v (τ' (Sum.inl a)) (Sum.inl a') : Matrix α α (ZMod 2)).det ≠ 0 := by
    rw [← det_transpose]; exact hτ1'
  have h2' :
      (Matrix.of fun b b' => v (τ' (Sum.inr b)) (Sum.inr b') : Matrix β β (ZMod 2)).det ≠ 0 := by
    rw [← det_transpose]; exact hτ2'
  obtain ⟨S1, f1, f1', g1, hg1, hgS1, hgu1, hgv1, hS1, hT1, hcol1⟩ := hα _ _ h1 h1'
  obtain ⟨S2, f2, f2', g2, hg2, hgS2, hgu2, hgv2, hS2, hT2, hcol2⟩ := hβ _ _ h2 h2'
  refine ⟨Sum.elim (fun a => (S1 a).disjSum Finset.univ) (fun b => Finset.univ.disjSum (S2 b)),
    τ * Equiv.Perm.sumCongr f1 f2, τ' * Equiv.Perm.sumCongr f1' f2', Matrix.fromBlocks g1 0 0 g2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · rintro (a | b)
    · rw [fromBlocks_mulVec]
      simp only [Sum.elim_inl, zero_mulVec, add_zero]
      exact hgu1 a
    · rw [fromBlocks_mulVec]
      simp only [Sum.elim_inr, zero_mulVec, zero_add]
      exact hgu2 b
  · rintro (a | b)
    · rw [fromBlocks_mulVec]
      simp only [Sum.elim_inl, zero_mulVec, add_zero]
      exact hgv1 a
    · rw [fromBlocks_mulVec]
      simp only [Sum.elim_inr, zero_mulVec, zero_add]
      exact hgv2 b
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
  · rintro (a | b) x y hxy
    · exact hcol1 a x y fun a' ha' => hxy (Sum.inl a') (by simpa using ha')
    · exact hcol2 b x y fun b' hb' => hxy (Sum.inr b') (by simpa using hb')

/-- Designs of order three, from the rank-two case. -/
theorem twoFree_three : TwoFree (Fin 3) := by
  intro u v hu hv
  let A : Fin 2 → Fin (2 + 1) → Fin (2 + 1) → ZMod 2 := ![u, v]
  have hA : ∀ i, LinearIndependent (ZMod 2) (A i) :=
    Fin.forall_fin_two.2 ⟨(linearIndependent_iff_det_ne_zero u).2 hu,
      (linearIndependent_iff_det_ne_zero v).2 hv⟩
  obtain ⟨σ, hσ⟩ := r2'_two A hA
  obtain ⟨hli, g, hg, hgA⟩ := (linearIndependent_columnNormal_iff_coord A σ).1 hσ
  refine ⟨fun _ => ∅, σ 0, σ 1, g, hg, fun _ _ hk => absurd hk (Finset.notMem_empty _),
    fun c => hgA 0 c, fun c => hgA 1 c, fun _ => by simp, fun _ => by simp, ?_⟩
  intro c x y hxy
  have hw := Fintype.linearIndependent_iff.1 (hli c) ![x, y] (by
    funext k
    have hk : (∑ i, ![x, y] i • A i (σ i c)) k = x * u (σ 0 c) k + y * v (σ 1 c) k := by
      rw [Finset.sum_apply, Fin.sum_univ_two]
      rfl
    rw [hk]
    exact hxy k (Finset.notMem_empty k))
  exact ⟨hw 0, hw 1⟩

/-- Designs of order four, from the rank-three case with the coordinate basis as one row. -/
theorem twoFree_four : TwoFree (Fin 4) := by
  intro u v hu hv
  let A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2 := ![fun k => Pi.single k 1, u, v]
  have hA : ∀ i, LinearIndependent (ZMod 2) (A i) :=
    Fin.forall_fin_succ.2 ⟨Pi.linearIndependent_single_one (Fin 4) (ZMod 2),
      Fin.forall_fin_two.2 ⟨(linearIndependent_iff_det_ne_zero u).2 hu,
        (linearIndependent_iff_det_ne_zero v).2 hv⟩⟩
  obtain ⟨σ, hσ⟩ := r2'_three A hA
  obtain ⟨hli, g, hg, hgA⟩ := (linearIndependent_columnNormal_iff_coord A σ).1 hσ
  have hg0 : ∀ c, g c (σ 0 c) = 0 := by
    intro c
    have h := hgA 0 c
    have he : g *ᵥ A 0 (σ 0 c) = g *ᵥ Pi.single (σ 0 c) 1 := rfl
    rw [he, mulVec_single_one] at h
    exact h
  refine ⟨fun c => {σ 0 c}, σ 1, σ 2, g, hg, fun c k hk => ?_, fun c => hgA 1 c,
    fun c => hgA 2 c, fun _ => by simp, fun k => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hk
    rw [hk]
    exact hg0 c
  · have hfil : (Finset.univ.filter fun c => k ∈ ({σ 0 c} : Finset (Fin 4))) =
        {(σ 0).symm k} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro rfl
        simp
    rw [hfil, Finset.card_singleton]
    simp
  · intro c x y hxy
    have hw := Fintype.linearIndependent_iff.1 (hli c)
      ![x * u (σ 1 c) (σ 0 c) + y * v (σ 2 c) (σ 0 c), x, y] (by
        funext k
        have hk : (∑ i, ![x * u (σ 1 c) (σ 0 c) + y * v (σ 2 c) (σ 0 c), x, y] i •
            A i (σ i c)) k = (x * u (σ 1 c) (σ 0 c) + y * v (σ 2 c) (σ 0 c)) *
              (Pi.single (σ 0 c) 1 : Fin (3 + 1) → ZMod 2) k + x * u (σ 1 c) k +
                y * v (σ 2 c) k := by
          rw [Finset.sum_apply, Fin.sum_univ_three]
          rfl
        rw [hk, Pi.zero_apply]
        by_cases hk0 : k = σ 0 c
        · rw [hk0, Pi.single_eq_same, mul_one, add_assoc]
          exact CharTwo.add_self_eq_zero _
        · rw [Pi.single_eq_of_ne hk0, mul_zero, zero_add]
          exact hxy k (by simpa using hk0))
    exact ⟨hw 1, hw 2⟩

/-- **Designs of every order `N ≥ 3` with `N ≠ 5`.** -/
theorem twoFree_of_card (N : ℕ) : 3 ≤ N → N ≠ 5 →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = N → TwoFree κ := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro h3 h5 κ _ _ hκ
    rcases (show N = 3 ∨ N = 4 ∨ N = 8 ∨ (6 ≤ N ∧ N ≠ 8) by omega) with h | h | h | ⟨h6, h8⟩
    · exact twoFree_of_equiv twoFree_three
        (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hκ, h]))
    · exact twoFree_of_equiv twoFree_four
        (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hκ, h]))
    · exact twoFree_of_equiv (twoFree_sum twoFree_four twoFree_four)
        (Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, hκ, h]))
    · have hrest : TwoFree (Fin (N - 3)) :=
        ih (N - 3) (by omega) (by omega) (by omega) (Fin (N - 3)) (Fintype.card_fin _)
      exact twoFree_of_equiv (twoFree_sum twoFree_three hrest)
        (Fintype.equivOfCardEq (by
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hκ]
          omega))

/-- Two free rows over the coordinate background. -/
theorem exists_columnNormal_of_single_but_two {n : ℕ} (hn : 2 ≤ n) (h4 : n ≠ 4)
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 i1 : Fin n) (h10 : i1 ≠ i0)
    (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i, i ≠ i0 → i ≠ i1 → ∀ k, A i (π i k) = Pi.single k 1)
    (hA0 : LinearIndependent (ZMod 2) (A i0)) (hA1 : LinearIndependent (ZMod 2) (A i1)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hTF := twoFree_of_card (n + 1) (by omega) (by omega) (Fin (n + 1)) (Fintype.card_fin _)
  obtain ⟨S, f, f', g, hg, hgS, hgu, hgv, hS, hT, hcol⟩ :=
    hTF (A i0) (A i1) ((linearIndependent_iff_det_ne_zero (A i0)).1 hA0)
      ((linearIndependent_iff_det_ne_zero (A i1)).1 hA1)
  have hSd : ∀ c, (S c).card = n - 2 := fun c => by
    have h := hS c
    rw [Fintype.card_fin] at h
    omega
  have hTd : ∀ k, (Finset.univ.filter fun c => k ∈ S c).card = n - 2 := fun k => by
    have h := hT k
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨ρ, hρS, hρi⟩ := exists_perms_of_regular (n - 2) S hSd hTd
  have hB : Fintype.card {i : Fin n // i ≠ i0 ∧ i ≠ i1} = n - 2 := by
    rw [Fintype.card_subtype]
    have hfil : (Finset.univ.filter fun i : Fin n => i ≠ i0 ∧ i ≠ i1) =
        ({i0, i1} : Finset (Fin n))ᶜ := by
      ext i
      simp
    rw [hfil, Finset.card_compl, Fintype.card_fin, Finset.card_pair h10.symm]
  let r : {i : Fin n // i ≠ i0 ∧ i ≠ i1} ≃ Fin (n - 2) := Fintype.equivFinOfCardEq hB
  let σ : Fin n → Equiv.Perm (Fin (n + 1)) := fun i =>
    if h0 : i = i0 then f else if h1 : i = i1 then f' else π i * ρ (r ⟨i, h0, h1⟩)
  have hσ0 : σ i0 = f := by simp [σ]
  have hσ1 : σ i1 = f' := by simp [σ, h10]
  have hAB : ∀ i (h0 : i ≠ i0) (h1 : i ≠ i1) c,
      A i (σ i c) = Pi.single (ρ (r ⟨i, h0, h1⟩) c) 1 := by
    intro i h0 h1 c
    have hσB : σ i = π i * ρ (r ⟨i, h0, h1⟩) := by simp [σ, h0, h1]
    rw [hσB, Equiv.Perm.mul_apply, hA i h0 h1]
  refine ⟨σ, (linearIndependent_columnNormal_iff_coord A σ).2 ⟨fun c => ?_, g, hg, fun i c => ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro w hw
    have hcoord : ∀ k, ∑ i, w i * A i (σ i c) k = 0 := fun k => by
      have h := congrFun hw k
      rw [Finset.sum_apply] at h
      simpa using h
    have hbg : ∀ i (h0 : i ≠ i0) (h1 : i ≠ i1) k, k ∉ S c → A i (σ i c) k = 0 := by
      intro i h0 h1 k hk
      rw [hAB i h0 h1 c, Pi.single_eq_of_ne]
      intro hkk
      exact hk (by rw [hkk]; exact hρS _ c)
    have hxy : w i0 = 0 ∧ w i1 = 0 := hcol c (w i0) (w i1) fun k hk => by
      have h := hcoord k
      rw [Finset.sum_eq_add i0 i1 h10.symm
        (fun i _ hi => by rw [hbg i hi.1 hi.2 k hk, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)
        (fun h => absurd (Finset.mem_univ _) h),
        hσ0, hσ1] at h
      exact h
    intro i
    by_cases h0 : i = i0
    · rw [h0]
      exact hxy.1
    by_cases h1 : i = i1
    · rw [h1]
      exact hxy.2
    have h := hcoord (ρ (r ⟨i, h0, h1⟩) c)
    rw [Finset.sum_eq_single i] at h
    · rw [hAB i h0 h1 c, Pi.single_eq_same, mul_one] at h
      exact h
    · intro j _ hji
      by_cases hj0 : j = i0
      · rw [hj0, hxy.1, zero_mul]
      by_cases hj1 : j = i1
      · rw [hj1, hxy.2, zero_mul]
      rw [hAB j hj0 hj1 c, Pi.single_eq_of_ne, mul_zero]
      intro heq
      exact hji (congrArg Subtype.val (r.injective (hρi c heq))).symm
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · by_cases h0 : i = i0
    · rw [h0, hσ0]
      exact hgu c
    by_cases h1 : i = i1
    · rw [h1, hσ1]
      exact hgv c
    rw [hAB i h0 h1 c, mulVec_single_one]
    exact hgS c _ (hρS _ c)

/-- **Two free rows.** If every row `i ∉ {i0, i1}` of `A` is the basis `b` in the order `π i` and
rows `i0, i1` are any bases, some placement has independent column normals, for every `n ≥ 2`
with `n ≠ 4`. -/
theorem exists_columnNormal_of_rows_eq_but_two {n : ℕ} (hn : 2 ≤ n) (h4 : n ≠ 4)
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 i1 : Fin n) (h10 : i1 ≠ i0)
    (b : Fin (n + 1) → Fin (n + 1) → ZMod 2) (hb : LinearIndependent (ZMod 2) b)
    (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i, i ≠ i0 → i ≠ i1 → ∀ k, A i (π i k) = b k)
    (hA0 : LinearIndependent (ZMod 2) (A i0)) (hA1 : LinearIndependent (ZMod 2) (A i1)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hunit : IsUnit (colMat b).det := isUnit_iff_ne_zero.2 (det_colMat_ne_zero hb)
  have hcoord : ∀ k, (colMat b)⁻¹ *ᵥ b k = Pi.single k 1 := fun k => by
    rw [← colMat_mulVec_single b k, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec]
  have hP : ((colMat b)⁻¹).det ≠ 0 := (Matrix.isUnit_nonsing_inv_det _ hunit).ne_zero
  have hker : LinearMap.ker (Matrix.mulVecLin (colMat b)⁻¹) = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  have hmap : ∀ i, LinearIndependent (ZMod 2) (A i) →
      LinearIndependent (ZMod 2) (fun k => (colMat b)⁻¹ *ᵥ A i k) := by
    intro i hi
    have h0 := hi.map' (Matrix.mulVecLin (colMat b)⁻¹) hker
    have e : (⇑(Matrix.mulVecLin (colMat b)⁻¹) ∘ A i) = fun k => (colMat b)⁻¹ *ᵥ A i k :=
      funext fun k => by rw [Function.comp_apply, Matrix.mulVecLin_apply]
    rw [e] at h0
    exact h0
  obtain ⟨σ, hσ⟩ := exists_columnNormal_of_single_but_two hn h4
    (fun i k => (colMat b)⁻¹ *ᵥ A i k) i0 i1 h10 π (fun i hi0 hi1 k => by
      show (colMat b)⁻¹ *ᵥ A i (π i k) = Pi.single k 1
      rw [hA i hi0 hi1 k, hcoord]) (hmap i0 hA0) (hmap i1 hA1)
  exact ⟨σ, linearIndependent_columnNormal_of_mulVec A σ (colMat b)⁻¹ hP hσ⟩

end RotaBinary
