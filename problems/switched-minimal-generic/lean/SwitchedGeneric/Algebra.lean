import SwitchedGeneric.Basic

/-!
# Linear algebra: projections, selections and a dimension count
-/

set_option autoImplicit false

namespace SwitchedGeneric

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A complement of a subspace inside a larger subspace. -/
theorem exists_rel_compl {A B : Submodule ℝ E} (h : A ≤ B) :
    ∃ A', A ⊔ A' = B ∧ Disjoint A A' := by
  obtain ⟨C, hC⟩ := A.exists_isCompl
  refine ⟨C ⊓ B, ?_, hC.disjoint.mono_right inf_le_left⟩
  rw [← sup_inf_assoc_of_le C h, hC.sup_eq_top, top_inf_eq]

/-- A projection that is the identity on one subspace and zero on a disjoint one. -/
theorem exists_proj {A B : Submodule ℝ E} (h : Disjoint A B) :
    ∃ p : E →ₗ[ℝ] E, (∀ x, p x ∈ A) ∧ (∀ x ∈ A, p x = x) ∧ ∀ x ∈ B, p x = 0 := by
  obtain ⟨C, hC, hCc⟩ := h.symm.exists_isCompl
  refine ⟨A.projection C hCc.symm, fun x => Submodule.projection_apply_mem _ x,
    fun x hx => Submodule.projection_apply_of_mem_left _ hx, fun x hx => ?_⟩
  exact (Submodule.projection_apply_eq_zero_iff _).2 (hC hx)

/-- A linear choice of the summand in `A` of the elements of `A + B`. -/
theorem exists_split (A B : Submodule ℝ E) :
    ∃ p : E →ₗ[ℝ] E, (∀ x, p x ∈ A) ∧ ∀ x ∈ A ⊔ B, x - p x ∈ B := by
  obtain ⟨A', hA', hd⟩ := exists_rel_compl (inf_le_left : A ⊓ B ≤ A)
  have hle : A' ≤ A := hA' ▸ le_sup_right
  have hdB : Disjoint A' B := by
    rw [Submodule.disjoint_def]
    intro x hx hxB
    exact (Submodule.disjoint_def.1 hd) x ⟨hle hx, hxB⟩ hx
  obtain ⟨p, hp, hp1, hp0⟩ := exists_proj hdB
  refine ⟨p, fun x => hle (hp x), fun x hx => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [← hA'] at hy
  obtain ⟨i, hi, d, hd', rfl⟩ := Submodule.mem_sup.1 hy
  have : i + d + z - p (i + d + z) = i + z := by
    simp only [map_add, hp1 d hd', hp0 i hi.2, hp0 z hz]
    abel
  rw [this]
  exact B.add_mem hi.2 hz

/-- A linear map defined on `Z` factors through another one modulo a subspace, if it does so on
the kernel. -/
theorem exists_factor {Z L : Submodule ℝ E} (f h : E →ₗ[ℝ] E)
    (hk : ∀ z ∈ Z, h z = 0 → f z ∈ L) : ∃ v : E →ₗ[ℝ] E, ∀ z ∈ Z, f z - v (h z) ∈ L := by
  let g : Z →ₗ[ℝ] E := h ∘ₗ Z.subtype
  obtain ⟨σ, hσ⟩ := g.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict g)
  obtain ⟨σ', hσ'⟩ := σ.exists_extend
  refine ⟨f ∘ₗ Z.subtype ∘ₗ σ', fun z hz => ?_⟩
  set w := σ' (h z) with hw
  have hgw : g w = h z := by
    have h1 : σ' (h z) = σ (g.rangeRestrict ⟨z, hz⟩) :=
      LinearMap.congr_fun hσ' (g.rangeRestrict ⟨z, hz⟩)
    have h2 : g.rangeRestrict (σ (g.rangeRestrict ⟨z, hz⟩)) = g.rangeRestrict ⟨z, hz⟩ :=
      LinearMap.congr_fun hσ _
    rw [hw, h1]
    exact congrArg Subtype.val h2
  have := hk (z - w) (Z.sub_mem hz w.2) (by
    rw [map_sub, sub_eq_zero]
    exact hgw.symm)
  rw [map_sub] at this
  exact this

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem finrank_rel_compl {A A' B : Submodule ℝ E} (h : A ⊔ A' = B) (hd : Disjoint A A') :
    Module.finrank ℝ A' + Module.finrank ℝ A = Module.finrank ℝ B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A A'
  rw [hd.eq_bot, finrank_bot, h] at this
  omega

/-- The dimension of a sum, through the quotient by one of the summands. -/
theorem finrank_sup (A B : Submodule ℝ E) : Module.finrank ℝ ↥(A ⊔ B) =
    Module.finrank ℝ ↥(A.map B.mkQ) + Module.finrank ℝ B := by
  let f : ↥(A ⊔ B) →ₗ[ℝ] E ⧸ B := B.mkQ ∘ₗ (A ⊔ B).subtype
  have hf : LinearMap.range f = A.map B.mkQ := by
    simp only [f, LinearMap.range_comp, Submodule.range_subtype, Submodule.map_sup]
    rw [sup_eq_left]
    rintro _ ⟨x, hx, rfl⟩
    rw [(Submodule.mkQ_apply B x).trans ((Submodule.Quotient.mk_eq_zero B).2 hx)]
    exact zero_mem _
  have hk : LinearMap.ker f = B.comap (A ⊔ B).subtype := by
    simp only [f, LinearMap.ker_comp, Submodule.ker_mkQ]
  have h1 := f.finrank_range_add_finrank_ker
  rw [hf, hk, (Submodule.comapSubtypeEquivOfLe (le_sup_right : B ≤ A ⊔ B)).finrank_eq] at h1
  exact h1.symm

/-- The dimension count behind the lower bound. If the elements of a subspace `G` of `E × F` have
the property `y ∈ N' → x ∈ N`, then the first projection of `G` is no larger modulo `N` than the
second one modulo `N'`. -/
theorem finrank_count {G : Submodule ℝ (E × F)} {N : Submodule ℝ E} {N' : Submodule ℝ F}
    (h : ∀ x y, (x, y) ∈ G → y ∈ N' → x ∈ N) :
    Module.finrank ℝ ↥(G.map (LinearMap.fst ℝ E F) ⊔ N) + Module.finrank ℝ N' ≤
      Module.finrank ℝ N + Module.finrank ℝ ↥(G.map (LinearMap.snd ℝ E F) ⊔ N') := by
  have h1 := finrank_sup (G.map (LinearMap.fst ℝ E F)) N
  have h2 := finrank_sup (G.map (LinearMap.snd ℝ E F)) N'
  let f : G →ₗ[ℝ] E ⧸ N := N.mkQ ∘ₗ LinearMap.fst ℝ E F ∘ₗ G.subtype
  let g : G →ₗ[ℝ] F ⧸ N' := N'.mkQ ∘ₗ LinearMap.snd ℝ E F ∘ₗ G.subtype
  have hf : LinearMap.range f = (G.map (LinearMap.fst ℝ E F)).map N.mkQ := by
    simp only [f, LinearMap.range_comp, Submodule.range_subtype]
  have hg : LinearMap.range g = (G.map (LinearMap.snd ℝ E F)).map N'.mkQ := by
    simp only [g, LinearMap.range_comp, Submodule.range_subtype]
  have hk : LinearMap.ker g ≤ LinearMap.ker f := by
    rintro ⟨⟨x, y⟩, hxy⟩ hz
    have hy : y ∈ N' := (Submodule.Quotient.mk_eq_zero N').1 hz
    exact (Submodule.Quotient.mk_eq_zero N).2 (h x y hxy hy)
  have h3 := f.finrank_range_add_finrank_ker
  have h4 := g.finrank_range_add_finrank_ker
  have h5 := Submodule.finrank_mono hk
  rw [hf] at h3
  rw [hg] at h4
  omega

/-- The coordinates of the reduced block: `R = K ⊕ K'`, `P = (R + P ∩ U) ⊕ L'`, and the projections
onto `K'` and `L'` along a complement that meets `P` in a subspace of `U`. -/
theorem exists_coords {P R U K : Submodule ℝ E} (hRP : R ≤ P) (hK : K ≤ R ⊓ U) :
    ∃ (K' L' : Submodule ℝ E) (pa pc : E →ₗ[ℝ] E), K' ≤ R ∧ L' ≤ P ∧
      (∀ x, pa x ∈ K') ∧ (∀ x, pc x ∈ L') ∧
      (∀ x ∈ K', pa x = x) ∧ (∀ x ∈ L', pa x = 0) ∧ (∀ x ∈ K, pa x = 0) ∧
      (∀ x ∈ L', pc x = x) ∧ (∀ x ∈ R, pc x = 0) ∧ (∀ x ∈ R, x - pa x ∈ K) ∧
      (∀ x ∈ P, x - (pa x + pc x) ∈ U) ∧ (∀ x ∈ P, pc x = 0 → x ∈ R ⊔ U) ∧
      Module.finrank ℝ K' + Module.finrank ℝ K = Module.finrank ℝ R ∧
      Module.finrank ℝ L' + Module.finrank ℝ ↥(R ⊔ U) = Module.finrank ℝ ↥(P ⊔ U) := by
  obtain ⟨K', hK', hKd⟩ := exists_rel_compl (hK.trans inf_le_left)
  obtain ⟨U', hU', hUd⟩ := exists_rel_compl
    (inf_le_inf_right U hRP : R ⊓ U ≤ P ⊓ U)
  obtain ⟨L', hL', hLd⟩ := exists_rel_compl (sup_le hRP inf_le_left : R ⊔ P ⊓ U ≤ P)
  have hKR : K ≤ R := hK.trans inf_le_left
  have hK'R : K' ≤ R := hK' ▸ le_sup_right
  have hU'PU : U' ≤ P ⊓ U := hU' ▸ le_sup_right
  have hL'P : L' ≤ P := hL' ▸ le_sup_right
  have hd1 : Disjoint K' (K ⊔ (U' ⊔ L')) := by
    rw [Submodule.disjoint_def]
    intro x hx hx2
    obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.1 hx2
    obtain ⟨u, hu, l, hl, rfl⟩ := Submodule.mem_sup.1 hy
    have hl0 : l = 0 := by
      refine (Submodule.disjoint_def.1 hLd) l ?_ hl
      have : l = (k + (u + l)) - k - u := by abel
      rw [this]
      exact sub_mem (sub_mem (Submodule.mem_sup_left (hK'R hx)) (Submodule.mem_sup_left (hKR hk)))
        (Submodule.mem_sup_right (hU'PU hu))
    subst hl0
    have hu0 : u = 0 := by
      refine (Submodule.disjoint_def.1 hUd) u ⟨?_, (hU'PU hu).2⟩ hu
      have : u = (k + (u + 0)) - k := by abel
      rw [this]
      exact sub_mem (hK'R hx) (hKR hk)
    subst hu0
    simp only [add_zero] at hx ⊢
    exact (Submodule.disjoint_def.1 hKd) k hk hx
  obtain ⟨pa, ha, ha1, ha0⟩ := exists_proj hd1
  obtain ⟨pc, hc, hc1, hc0⟩ := exists_proj hLd.symm
  have hdecR : ∀ x ∈ R, ∃ k ∈ K, ∃ κ ∈ K', x = k + κ := fun x hx => by
    rw [← hK'] at hx
    obtain ⟨k, hk, κ, hκ, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨k, hk, κ, hκ, rfl⟩
  have hdec : ∀ x ∈ P, ∃ k ∈ K, ∃ κ ∈ K', ∃ u ∈ U', ∃ l ∈ L', x = k + κ + u + l := fun x hx => by
    rw [← hL'] at hx
    obtain ⟨y, hy, l, hl, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨r, hr, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
    rw [← hU'] at hv
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨k, hk, κ, hκ, h⟩ := hdecR (r + w) (add_mem hr hw.1)
    exact ⟨k, hk, κ, hκ, u, hu, l, hl, by rw [← h]; abel⟩
  have hR0 : ∀ x ∈ R, pc x = 0 := fun x hx => hc0 x (Submodule.mem_sup_left hx)
  have hKa : ∀ x ∈ K, pa x = 0 := fun x hx => ha0 x (Submodule.mem_sup_left hx)
  have hUa : ∀ x ∈ U', pa x = 0 := fun x hx =>
    ha0 x (Submodule.mem_sup_right (Submodule.mem_sup_left hx))
  have hLa : ∀ x ∈ L', pa x = 0 := fun x hx =>
    ha0 x (Submodule.mem_sup_right (Submodule.mem_sup_right hx))
  have hUc : ∀ x ∈ U', pc x = 0 := fun x hx => hc0 x (Submodule.mem_sup_right (hU'PU hx))
  refine ⟨K', L', pa, pc, hK'R, hL'P, ha, hc, ha1, hLa, hKa, hc1, hR0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, κ, hκ, rfl⟩ := hdecR x hx
    rw [map_add, hKa k hk, ha1 κ hκ]
    simpa using hk
  · intro x hx
    obtain ⟨k, hk, κ, hκ, u, hu, l, hl, rfl⟩ := hdec x hx
    simp only [map_add, hKa k hk, ha1 κ hκ, hUa u hu, hLa l hl, hR0 k (hKR hk), hR0 κ (hK'R hκ),
      hUc u hu, hc1 l hl]
    have : k + κ + u + l - (0 + κ + 0 + 0 + (0 + 0 + 0 + l)) = k + u := by abel
    rw [this]
    exact add_mem (hK hk).2 (hU'PU hu).2
  · intro x hx h0
    obtain ⟨k, hk, κ, hκ, u, hu, l, hl, rfl⟩ := hdec x hx
    simp only [map_add, hR0 k (hKR hk), hR0 κ (hK'R hκ), hUc u hu, hc1 l hl, zero_add] at h0
    rw [h0, add_zero]
    exact add_mem (Submodule.mem_sup_left (add_mem (hKR hk) (hK'R hκ)))
      (Submodule.mem_sup_right (hU'PU hu).2)
  · exact finrank_rel_compl hK' hKd
  · have e1 := finrank_rel_compl hL' hLd
    have e2 := Submodule.finrank_sup_add_finrank_inf_eq R (P ⊓ U)
    have e3 := Submodule.finrank_sup_add_finrank_inf_eq R U
    have e4 := Submodule.finrank_sup_add_finrank_inf_eq P U
    rw [← inf_assoc, inf_eq_left.2 hRP] at e2
    omega

end SwitchedGeneric
