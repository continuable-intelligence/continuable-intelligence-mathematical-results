import PartitionPolytope.Merge
import PartitionPolytope.Representatives

/-!
# Two layers in three exchanges, three layers in four
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Equiv Equiv.Perm Finset

variable {α β ι : Type*} [Fintype α] [DecidableEq α] {p : α → β}

/-- The representatives of one layer. -/
def repSet {π : ι → Perm α} (r : Cyc π → α) (i : ι) : Set α := {x | ∃ C : Cyc π, C.1 = i ∧ r C = x}

theorem isTransversal_repSet {π : ι → Perm α} {r : Cyc π → α} (hr : IsSDR p π r) (i : ι) :
    IsTransversal (π i) (repSet r i) := by
  refine ⟨?_, fun y hy => ?_, ?_⟩
  · rintro x ⟨C, rfl, rfl⟩
    exact C.moved (hr.1 C)
  · obtain ⟨C, rfl, hC⟩ := Cyc.exists_mem hy
    refine ⟨r C, ⟨C, rfl, rfl⟩, ?_⟩
    have h1 : C.2.1 = (π C.1).cycleOf y := cycle_is_cycleOf hC C.2.2
    have h2 := hr.1 C
    rw [h1] at h2
    exact (mem_support_cycleOf_iff.1 h2).1.symm
  · rintro x ⟨C, rfl, rfl⟩ x' ⟨C', hC', rfl⟩ hs
    have h1 : C.2.1 = (π C.1).cycleOf (r C) := cycle_is_cycleOf (hr.1 C) C.2.2
    have h2 : r C' ∈ C.2.1.support := by
      rw [h1]
      exact mem_support_cycleOf_iff.2 ⟨hs, Perm.mem_support.2 (C.moved (hr.1 C))⟩
    rw [Cyc.eq_of_mem hC'.symm h2 (hr.1 C')]

theorem injOn_repSet {π : ι → Perm α} {r : Cyc π → α} (hr : IsSDR p π r) :
    Set.InjOn p {x | ∃ C, r C = x} := by
  rintro x ⟨C, rfl⟩ x' ⟨C', rfl⟩ h
  rw [hr.2 h]

theorem repSet_subset {π : ι → Perm α} (r : Cyc π → α) (i : ι) :
    repSet r i ⊆ {x | ∃ C, r C = x} := by
  rintro x ⟨C, -, hC⟩
  exact ⟨C, hC⟩

omit [Fintype α] [DecidableEq α] in
theorem balanced_mul {σ τ : Perm α} (hσ : Balanced p σ) (hτ : Balanced p τ)
    (h : ∀ y z, σ y ≠ y → τ z ≠ z → p y ≠ p z) : Balanced p (σ * τ) := by
  have hm : ∀ y, (σ * τ) y ≠ y → σ y ≠ y ∨ τ y ≠ y := by
    intro y hy
    by_contra hcon
    push Not at hcon
    exact hy (by rw [Perm.mul_apply, hcon.2, hcon.1])
  intro y hy z hz hyz
  rcases hm y hy with hy | hy <;> rcases hm z hz with hz | hz
  · exact hσ hy hz hyz
  · exact absurd hyz (h y z hy hz)
  · exact absurd hyz.symm (h z y hz hy)
  · exact hτ hy hz hyz

theorem not_meets {π : ι → Perm α} {i j : ι}
    (h : ¬ ∃ C D : Cyc π, C.1 = i ∧ D.1 = j ∧ Meets p C D) :
    ∀ y z, π i y ≠ y → π j z ≠ z → p y ≠ p z := by
  intro y z hy hz hyz
  obtain ⟨C, hC, hyC⟩ := Cyc.exists_mem hy
  obtain ⟨D, hD, hzD⟩ := Cyc.exists_mem hz
  exact h ⟨C, D, hC, hD, y, hyC, z, hzD, hyz⟩

/-- Two layers take three exchanges (Lemma 3.1 of the source). -/
theorem reach_two_layers {π : Fin 2 → Perm α} (hb : ∀ i, Balanced p (π i))
    (hd : (π 0).Disjoint (π 1)) :
    Reach p 3 (π 1 * π 0) := by
  by_cases h : ∃ C D : Cyc π, C.1 = 0 ∧ D.1 = 1 ∧ Meets p C D
  · obtain ⟨C, D, hC, hD, hm⟩ := h
    obtain ⟨r₀, hr₀⟩ := exists_isSDR (p := p) (k := 2) (by decide) (by simp) hb
      fun C => C.isCycle.two_le_card_support
    obtain ⟨r, hr, -, B, -, hl⟩ := hr₀.exists_link (F := D) (G := C)
      (by rintro rfl; rw [hC] at hD; exact absurd hD (by decide)) hm hb
    have hBD := hl.layer_ne hb hr
    have hB : B.1 = 0 := by omega
    obtain ⟨y, hy, hp, hF⟩ := hl
    refine reach_two_linked (hb 0) (hb 1) hd (isTransversal_repSet hr 0)
      (isTransversal_repSet hr 1)
      ((injOn_repSet hr).mono (Set.union_subset (repSet_subset r 0) (repSet_subset r 1)))
      ⟨B, hB, rfl⟩ (y₂ := y) ⟨D, hD, ?_⟩ hp
    rw [← hF, D.apply_eq hy, hD]
  · have hbal := balanced_mul (hb 0) (hb 1) (not_meets h)
    rw [hd.commute.eq] at hbal
    exact (reach_one_layer hbal).mono (by decide)

omit [Fintype α] [DecidableEq α] in
/-- The product of three layers does not depend on the order. -/
theorem prod_eq {π : Fin 3 → Perm α} (hd : ∀ i j, i ≠ j → (π i).Disjoint (π j))
    {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    π k * (π j * π i) = π 2 * (π 1 * π 0) := by
  have key : ∀ {i j k : Fin 3}, i ≠ j → k ≠ i → k ≠ j → ∀ y,
      (∀ l, π l y ≠ y → (π k * (π j * π i)) y = π l y) ∧
      ((∀ l, π l y = y) → (π k * (π j * π i)) y = y) := by
    intro i j k hij hki hkj y
    refine ⟨fun l hl => ?_, fun h => by rw [Perm.mul_apply, Perm.mul_apply, h, h, h]⟩
    have hfix : ∀ l', l' ≠ l → π l' y = y ∧ π l' (π l y) = π l y := fun l' hl' =>
      ⟨(hd l' l hl' y).resolve_right hl,
        (hd l' l hl' (π l y)).resolve_right fun h => hl ((π l).injective h)⟩
    have hcover : l = i ∨ l = j ∨ l = k := by omega
    rcases hcover with rfl | rfl | rfl
    · rw [Perm.mul_apply, Perm.mul_apply, (hfix j hij.symm).2, (hfix k hki).2]
    · rw [Perm.mul_apply, Perm.mul_apply, (hfix i hij).1, (hfix k hkj).2]
    · rw [Perm.mul_apply, Perm.mul_apply, (hfix i hki.symm).1, (hfix j hkj.symm).1]
  ext y
  by_cases h : ∃ l, π l y ≠ y
  · obtain ⟨l, hl⟩ := h
    rw [(key hij hki hkj y).1 l hl,
      (key (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) y).1 l hl]
  · push Not at h
    rw [(key hij hki hkj y).2 h,
      (key (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) y).2 h]

private theorem reach_of_tree {π : Fin 3 → Perm α} (hb : ∀ i, Balanced p (π i))
    (hd : ∀ i j, i ≠ j → (π i).Disjoint (π j)) (ht : Tree p π) :
    Reach p 4 (π 2 * (π 1 * π 0)) := by
  obtain ⟨r, hr, C, D, B, F, hl, hl', hFC, hFD⟩ := ht
  have hCD := hl.layer_ne hb hr
  have hBF := hl'.layer_ne hb hr
  obtain ⟨y, hy, hp, hF⟩ := hl
  obtain ⟨y', hy', hp', hF'⟩ := hl'
  rw [← prod_eq hd hCD hFC hFD]
  have hB : B.1 = C.1 ∨ B.1 = D.1 := by omega
  refine reach_three_linked (hb _) (hb _) (hb _) (hd _ _ hCD) (hd _ _ hFC.symm)
    (hd _ _ hFD.symm) (isTransversal_repSet hr _) (isTransversal_repSet hr _)
    (isTransversal_repSet hr _)
    ((injOn_repSet hr).mono (Set.union_subset (Set.union_subset (repSet_subset r _)
      (repSet_subset r _)) (repSet_subset r _)))
    ⟨C, rfl, rfl⟩ (y₂ := y) ⟨D, rfl, ?_⟩ hp (x := r B) (y₃ := y') ?_ ⟨F, rfl, ?_⟩ hp'
  · rw [← hF, D.apply_eq hy]
  · exact hB.imp (fun h => ⟨B, h, rfl⟩) fun h => ⟨B, h, rfl⟩
  · rw [← hF', F.apply_eq hy']

private theorem moved_rest {π : Fin 3 → Perm α} (D : Cyc π) {y : α}
    (hy : (D.2.1⁻¹ * π D.1) y ≠ y) : π D.1 y ≠ y ∧ y ∉ D.2.1.support := by
  refine ⟨fun h => hy ?_, fun h => hy ?_⟩
  · rw [Perm.mul_apply, h, inv_eq_iff_eq]
    by_contra hc
    exact D.moved (Perm.mem_support.2 (Ne.symm hc)) h
  · rw [Perm.mul_apply, ← D.apply_eq h]
    exact D.2.1.symm_apply_apply y

private theorem reach_of_triple {π : Fin 3 → Perm α} (hb : ∀ i, Balanced p (π i))
    (hd : ∀ i j, i ≠ j → (π i).Disjoint (π j)) {C D F : Cyc π} (hCD : C.1 ≠ D.1)
    (hFC : F.1 ≠ C.1) (hFD : F.1 ≠ D.1)
    (h : ∀ G H : Cyc π, G.1 ≠ H.1 → Meets p G H → G = C ∨ G = D ∨ G = F) :
    Reach p 4 (π 2 * (π 1 * π 0)) := by
  have hdis : ∀ (E : Cyc π) i, E.1 ≠ i → E.2.1.Disjoint (π i) := by
    intro E i hE y
    by_cases hy : y ∈ E.2.1.support
    · exact Or.inr ((hd _ _ hE y).resolve_left (E.moved hy))
    · exact Or.inl (Perm.notMem_support.1 hy)
  have hcb : ∀ E : Cyc π, Balanced p E.2.1 := fun E =>
    (hb E.1).mono fun y hy => E.moved (Perm.mem_support.2 hy)
  set A := π C.1 * ((D.2.1⁻¹ * π D.1) * (F.2.1⁻¹ * π F.1)) with hA
  have hcyc : ∀ y, A y ≠ y → ∃ G : Cyc π, y ∈ G.2.1.support ∧ G ≠ D ∧ G ≠ F := by
    intro y hy
    by_cases h1 : (F.2.1⁻¹ * π F.1) y = y
    · by_cases h2 : (D.2.1⁻¹ * π D.1) y = y
      · by_cases h3 : π C.1 y = y
        · exact absurd (by rw [hA, Perm.mul_apply, Perm.mul_apply, h1, h2, h3]) hy
        · obtain ⟨G, hG, hyG⟩ := Cyc.exists_mem h3
          exact ⟨G, hyG, fun hc => hCD (hG.symm.trans (hc ▸ rfl)),
            fun hc => hFC ((hc ▸ rfl : F.1 = G.1).trans hG)⟩
      · obtain ⟨h3, h4⟩ := moved_rest D h2
        obtain ⟨G, hG, hyG⟩ := Cyc.exists_mem h3
        exact ⟨G, hyG, fun hc => h4 (hc ▸ hyG), fun hc => hFD ((hc ▸ rfl : F.1 = G.1).trans hG)⟩
    · obtain ⟨h3, h4⟩ := moved_rest F h1
      obtain ⟨G, hG, hyG⟩ := Cyc.exists_mem h3
      exact ⟨G, hyG, fun hc => hFD (hG.symm.trans (hc ▸ rfl)), fun hc => h4 (hc ▸ hyG)⟩
  have hAb : Balanced p A := by
    intro y hy z hz hyz
    obtain ⟨G, hyG, hGD, hGF⟩ := hcyc y hy
    obtain ⟨H, hzH, hHD, hHF⟩ := hcyc z hz
    by_cases hGH : G.1 = H.1
    · exact (Cyc.eq_of_meet hb hGH hyG hzH hyz).2
    · have hm : Meets p G H := ⟨y, hyG, z, hzH, hyz⟩
      have h1 : G = C := (h G H hGH hm).resolve_right fun h' => h'.elim hGD hGF
      have h2 : H = C := (h H G (Ne.symm hGH) hm.symm).resolve_right fun h' => h'.elim hHD hHF
      exact absurd (by rw [h1, h2]) hGH
  have r := ((reach_one_layer hAb).mul (Or.inr D.isCycle) (hcb D)).mul (Or.inr F.isCycle) (hcb F)
  refine r.congr ?_
  have hprod : F.2.1 * (D.2.1 * A) = π 2 * (π 1 * π 0) := by
    have c1 : D.2.1 * π C.1 = π C.1 * D.2.1 := (hdis D C.1 hCD.symm).commute.eq
    have c2 : F.2.1 * π C.1 = π C.1 * F.2.1 := (hdis F C.1 hFC).commute.eq
    have c3 : F.2.1 * π D.1 = π D.1 * F.2.1 := (hdis F D.1 hFD).commute.eq
    rw [← prod_eq hd hFD hFC.symm hCD]
    calc F.2.1 * (D.2.1 * A)
        = F.2.1 * ((D.2.1 * π C.1) * (D.2.1⁻¹ * π D.1) * (F.2.1⁻¹ * π F.1)) := by
          rw [hA]; group
      _ = (F.2.1 * π C.1) * (π D.1 * (F.2.1⁻¹ * π F.1)) := by rw [c1]; group
      _ = π C.1 * ((F.2.1 * π D.1) * (F.2.1⁻¹ * π F.1)) := by rw [c2]; group
      _ = π C.1 * (π D.1 * π F.1) := by rw [c3]; group
  rw [hprod]

omit [Fintype α] [DecidableEq α] in
theorem sameCycle_mul_iff {σ τ : Perm α} (hd : σ.Disjoint τ) {y z : α} (hy : σ y ≠ y) :
    (σ * τ).SameCycle y z ↔ σ.SameCycle y z := by
  have h : ∀ i : ℤ, ((σ * τ) ^ i) y = (σ ^ i) y := fun i => by
    rw [hd.commute.mul_zpow, Perm.mul_apply,
      zpow_apply_eq_self_of_apply_eq_self ((hd y).resolve_left hy)]
  simp only [SameCycle, h]

omit [Fintype α] [DecidableEq α] in
theorem IsTransversal.mul {σ τ : Perm α} {X Y : Set α} (hX : IsTransversal σ X)
    (hY : IsTransversal τ Y) (hd : σ.Disjoint τ) : IsTransversal (σ * τ) (X ∪ Y) := by
  have hc : σ * τ = τ * σ := hd.commute.eq
  have hσ : ∀ y, σ y ≠ y → (σ * τ) y = σ y := fun y hy => by
    rw [Perm.mul_apply, (hd y).resolve_left hy]
  have hτ : ∀ y, τ y ≠ y → (σ * τ) y = τ y := fun y hy => by
    rw [hc, Perm.mul_apply, (hd y).resolve_right hy]
  have hsσ : ∀ {y z}, σ y ≠ y → ((σ * τ).SameCycle y z ↔ σ.SameCycle y z) :=
    fun hy => sameCycle_mul_iff hd hy
  have hsτ : ∀ {y z}, τ y ≠ y → ((σ * τ).SameCycle y z ↔ τ.SameCycle y z) := fun hy => by
    rw [hc]
    exact sameCycle_mul_iff hd.symm hy
  have hcross : ∀ {y z}, σ y ≠ y → τ z ≠ z → ¬ (σ * τ).SameCycle y z := by
    intro y z hy hz h
    have h1 : σ.SameCycle y z := (hsσ hy).1 h
    exact hy (h1.apply_eq_self_iff.2 ((hd z).resolve_right hz))
  refine ⟨?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact fun h => hX.1 hx ((hσ x (hX.1 hx)).symm.trans h)
    · exact fun h => hY.1 hx ((hτ x (hY.1 hx)).symm.trans h)
  · intro y hy
    by_cases h1 : σ y = y
    · have h2 : τ y ≠ y := fun h => hy (by rw [Perm.mul_apply, h, h1])
      obtain ⟨x, hx, hxy⟩ := hY.2.1 y h2
      exact ⟨x, Or.inr hx, (hsτ (hY.1 hx)).2 hxy⟩
    · obtain ⟨x, hx, hxy⟩ := hX.2.1 y h1
      exact ⟨x, Or.inl hx, (hsσ (hX.1 hx)).2 hxy⟩
  · rintro x (hx | hx) x' (hx' | hx') h
    · exact hX.2.2 x hx x' hx' ((hsσ (hX.1 hx)).1 h)
    · exact absurd h (hcross (hX.1 hx) (hY.1 hx'))
    · exact absurd h.symm (hcross (hX.1 hx') (hY.1 hx))
    · exact hY.2.2 x hx x' hx' ((hsτ (hY.1 hx)).1 h)

/-- Three layers whose nontrivial cycles have representatives in distinct clusters take four
exchanges. -/
theorem reach_of_representatives {π : Fin 3 → Perm α} (hb : ∀ i, Balanced p (π i))
    (hd : ∀ i j, i ≠ j → (π i).Disjoint (π j)) (hsdr : ∃ r, IsSDR p π r) :
    Reach p 4 (π 2 * (π 1 * π 0)) := by
  obtain ⟨r₀, hr₀⟩ := hsdr
  by_cases ht : Tree p π
  · exact reach_of_tree hb hd ht
  by_cases hmeet : ∀ i j, i ≠ j → ∃ C D : Cyc π, C.1 = i ∧ D.1 = j ∧ Meets p C D
  · obtain ⟨C, D, F, hCD, hFC, hFD, h⟩ := exists_triple hb hr₀ ht hmeet
    exact reach_of_triple hb hd hCD hFC hFD h
  push Not at hmeet
  obtain ⟨i, j, hij, hm⟩ := hmeet
  have hthird : ∀ a b : Fin 3, a ≠ b → ∃ k, k ≠ a ∧ k ≠ b := by decide
  obtain ⟨k, hki, hkj⟩ := hthird i j hij
  have hbij : Balanced p (π j * π i) := by
    rw [(hd j i hij.symm).commute.eq]
    exact balanced_mul (hb i) (hb j) (not_meets fun ⟨C, D, h1, h2, h3⟩ => hm C D h1 h2 h3)
  have hdk : (π j * π i).Disjoint (π k) := (hd j k hkj.symm).mul_left (hd i k hki.symm)
  rw [← prod_eq hd hij hki hkj]
  by_cases hF : ∃ G F : Cyc π, G.1 ≠ k ∧ F.1 = k ∧ Meets p G F
  · obtain ⟨G, F, hG, hFk, hGF⟩ := hF
    obtain ⟨r, hr, -, B, -, hl⟩ := hr₀.exists_link (F := F) (G := G)
      (by rintro rfl; exact hG hFk) hGF hb
    have hBF := hl.layer_ne hb hr
    have hB : B.1 = j ∨ B.1 = i := by omega
    obtain ⟨y, hy, hp, hFy⟩ := hl
    refine (reach_two_linked hbij (hb k) hdk
      ((isTransversal_repSet hr j).mul (isTransversal_repSet hr i) (hd j i hij.symm))
      (isTransversal_repSet hr k)
      ((injOn_repSet hr).mono (Set.union_subset (Set.union_subset (repSet_subset r _)
        (repSet_subset r _)) (repSet_subset r _)))
      (x₁ := r B) ?_ (y₂ := y) ⟨F, hFk, ?_⟩ hp).mono (by decide)
    · exact hB.imp (fun h => ⟨B, h, rfl⟩) fun h => ⟨B, h, rfl⟩
    · rw [← hFy, F.apply_eq hy, hFk]
  · have hbal : Balanced p (π k * (π j * π i)) := by
      refine balanced_mul (hb k) hbij fun y z hy hz hyz => ?_
      obtain ⟨F, hFk, hyF⟩ := Cyc.exists_mem hy
      have hz' : ∃ G : Cyc π, G.1 ≠ k ∧ z ∈ G.2.1.support := by
        by_cases h1 : π i z = z
        · have h2 : π j z ≠ z := fun h => hz (by rw [Perm.mul_apply, h1, h])
          obtain ⟨G, hG, hzG⟩ := Cyc.exists_mem h2
          exact ⟨G, fun h => hkj (h.symm.trans hG), hzG⟩
        · obtain ⟨G, hG, hzG⟩ := Cyc.exists_mem h1
          exact ⟨G, fun h => hki (h.symm.trans hG), hzG⟩
      obtain ⟨G, hG, hzG⟩ := hz'
      exact hF ⟨G, F, hG, hFk, z, hzG, y, hyF, hyz.symm⟩
    exact (reach_one_layer hbal).mono (by decide)

/-- Three layers without cycles of length two take four exchanges (Merge Lemma). -/
theorem reach_three_layers {π : Fin 3 → Perm α} (hb : ∀ i, Balanced p (π i))
    (hd : ∀ i j, i ≠ j → (π i).Disjoint (π j)) (hlen : ∀ i y, π i y ≠ y → π i (π i y) ≠ y) :
    Reach p 4 (π 2 * (π 1 * π 0)) :=
  reach_of_representatives hb hd
    (exists_isSDR (k := 3) (by decide) (by simp) hb (three_le_card hlen))

end PartitionPolytope
