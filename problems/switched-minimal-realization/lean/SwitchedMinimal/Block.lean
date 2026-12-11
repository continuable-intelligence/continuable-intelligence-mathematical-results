import SwitchedMinimal.Algebra

/-!
# The reduced block of one mode

The mode maps an initial value `z ∈ Z` and an input to the output and to the class modulo `N'` of
the state at the end. The block below does the same with the least number of states.
-/

set_option autoImplicit false

namespace SwitchedMinimal

open NormedSpace

variable {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem exp_fixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {a : F →L[ℝ] F} {x : F} (hx : a x = 0) (t : ℝ) : exp (t • a) x = x := by
  have h := exp_mem_rel (a := a) (a' := (0 : F →L[ℝ] F)) (x := x) (y := x)
    (Γ := LinearMap.eqLocus (LinearMap.fst ℝ F F) (LinearMap.snd ℝ F F) ⊓
      LinearMap.ker (a.toLinearMap ∘ₗ LinearMap.fst ℝ F F))
    (by
      rintro x y ⟨-, h2⟩
      have h3 : a x = 0 := h2
      simp [h3])
    t ⟨rfl, hx⟩
  have h1 : exp (t • a) x = exp (t • (0 : F →L[ℝ] F)) x := h.1
  rw [h1]
  simp

/-- The reduced block. -/
theorem exists_block (a : E →L[ℝ] E) (b : V →L[ℝ] E) (c : E →L[ℝ] Y) (τ : ℝ)
    (Z N' R U W P : Submodule ℝ E) (hR : R = reach a (LinearMap.range b.toLinearMap))
    (hU : U = unobs a (LinearMap.ker c.toLinearMap)) (hW : W = unobs a N') (hP : P = R ⊔ reach a Z)
    (n : ℕ) (hn : n = (Module.finrank ℝ ↥(P ⊔ U) - Module.finrank ℝ ↥(R ⊔ U))
      + (Module.finrank ℝ ↥R - Module.finrank ℝ ↥(R ⊓ U ⊓ W))
      + (Module.finrank ℝ ↥(((Z ⊔ R) ⊓ U).map (exp (τ • a)).toLinearMap ⊔ (R ⊓ U ⊔ N'))
        - Module.finrank ℝ ↥(R ⊓ U ⊔ N'))) :
    ∃ (a' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b' : V →L[ℝ] (Fin n → ℝ)) (c' : (Fin n → ℝ) →L[ℝ] Y)
      (Zh : E →L[ℝ] (Fin n → ℝ)) (Th : (Fin n → ℝ) →L[ℝ] E)
      (Γ₁ Γ₂ : Submodule ℝ (E × (Fin n → ℝ))),
      (∀ x y, (x, y) ∈ Γ₁ → (a x, a' y) ∈ Γ₁) ∧ (∀ w, (b w, b' w) ∈ Γ₁) ∧
      (∀ x y, (x, y) ∈ Γ₁ → c x = c' y ∧ Th y - x ∈ N') ∧
      (∀ x y, (x, y) ∈ Γ₂ → (a x, a' y) ∈ Γ₂) ∧ (∀ z ∈ Z, (z, Zh z) ∈ Γ₂) ∧
      (∀ x y, (x, y) ∈ Γ₂ → c x = c' y) ∧
      ∀ z ∈ Z, Th (exp (τ • a') (Zh z)) - exp (τ • a) z ∈ N' := by
  -- invariance of the subspaces
  have iR : ∀ x ∈ R, a x ∈ R := by rw [hR]; exact fun x hx => reach_invariant hx
  have iU : ∀ x ∈ U, a x ∈ U := by rw [hU]; exact fun x hx => unobs_invariant hx
  have iW : ∀ x ∈ W, a x ∈ W := by rw [hW]; exact fun x hx => unobs_invariant hx
  have iP : ∀ x ∈ P, a x ∈ P := by
    rw [hP]
    intro x hx
    obtain ⟨r, hr, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (iR r hr)) (Submodule.mem_sup_right (reach_invariant hy))
  have hUc : ∀ x ∈ U, c x = 0 := fun x hx => by
    rw [hU] at hx
    exact unobs_le _ _ hx
  have hbR : ∀ w, b w ∈ R := fun w => by
    rw [hR]
    exact le_reach _ _ ⟨w, rfl⟩
  have hRP : R ≤ P := hP ▸ le_sup_left
  have hZP : Z ≤ P := hP ▸ (le_reach a Z).trans le_sup_right
  have hWN : W ≤ N' := hW ▸ unobs_le _ _
  obtain ⟨K', L', pa, pc, hK'R, hL'P, ha, hc, ha1, haL, haK, hc1, hcR, hRK, hPU, hPc, dK, dL⟩ :=
    exists_coords (P := P) (R := R) (U := U) (K := R ⊓ U ⊓ W) hRP inf_le_left
  have hKU : R ⊓ U ⊓ W ≤ U := inf_le_left.trans inf_le_right
  have hKN : R ⊓ U ⊓ W ≤ N' := inf_le_right.trans hWN
  have iK : ∀ x ∈ R ⊓ U ⊓ W, a x ∈ R ⊓ U ⊓ W := fun x hx =>
    ⟨⟨iR x hx.1.1, iU x hx.1.2⟩, iW x hx.2⟩
  have hcK' : ∀ x ∈ K', pc x = 0 := fun x hx => hcR x (hK'R hx)
  -- the extra states
  set D : Submodule ℝ E := R ⊓ U ⊔ N' with hD
  set T : Submodule ℝ E := ((Z ⊔ R) ⊓ U).map (exp (τ • a)).toLinearMap ⊔ D with hT
  obtain ⟨Sx, hSx, hSd⟩ := exists_rel_compl (A := D) (B := T) le_sup_right
  have dS := finrank_rel_compl hSx hSd
  -- coordinates of the new state space
  have hdim : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (K' × L' × Sx) := by
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_prod]
    rw [hn]
    omega
  let φ : (Fin n → ℝ) ≃ₗ[ℝ] (K' × L' × Sx) := LinearEquiv.ofFinrankEq _ _ hdim
  let qa : E →ₗ[ℝ] K' := pa.codRestrict K' ha
  let qc : E →ₗ[ℝ] L' := pc.codRestrict L' hc
  let i1 : (Fin n → ℝ) →ₗ[ℝ] E := K'.subtype ∘ₗ LinearMap.fst ℝ K' (L' × Sx) ∘ₗ φ.toLinearMap
  let i2 : (Fin n → ℝ) →ₗ[ℝ] E :=
    L'.subtype ∘ₗ LinearMap.fst ℝ L' Sx ∘ₗ LinearMap.snd ℝ K' (L' × Sx) ∘ₗ φ.toLinearMap
  let i3 : (Fin n → ℝ) →ₗ[ℝ] E :=
    Sx.subtype ∘ₗ LinearMap.snd ℝ L' Sx ∘ₗ LinearMap.snd ℝ K' (L' × Sx) ∘ₗ φ.toLinearMap
  have i1K : ∀ y, i1 y ∈ K' := fun y => (φ y).1.2
  have i2L : ∀ y, i2 y ∈ L' := fun y => (φ y).2.1.2
  -- the state with given coordinates
  let st : E →ₗ[ℝ] (Fin n → ℝ) := φ.symm.toLinearMap ∘ₗ LinearMap.prod qa (LinearMap.prod qc 0)
  have st1 : ∀ x, i1 (st x) = pa x := fun x => by simp [st, i1, qa]
  have st2 : ∀ x, i2 (st x) = pc x := fun x => by simp [st, i2, qc]
  have st3 : ∀ x, i3 (st x) = 0 := fun x => by simp [st, i3]
  let a' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := st ∘ₗ a.toLinearMap ∘ₗ (i1 + i2)
  have a'1 : ∀ y, i1 (a' y) = pa (a (i1 y + i2 y)) := fun y => st1 _
  have a'2 : ∀ y, i2 (a' y) = pc (a (i1 y + i2 y)) := fun y => st2 _
  have a'3 : ∀ y, i3 (a' y) = 0 := fun y => st3 _
  let aL : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap a'
  have aL1 : ∀ y, i1 (aL y) = pa (a (i1 y + i2 y)) := a'1
  have aL2 : ∀ y, i2 (aL y) = pc (a (i1 y + i2 y)) := a'2
  have aL3 : ∀ y, i3 (aL y) = 0 := a'3
  -- the relation of the forced responses
  let Γ₁ : Submodule ℝ (E × (Fin n → ℝ)) :=
    { carrier := {z | z.1 ∈ R ∧ i1 z.2 = pa z.1 ∧ i2 z.2 = 0 ∧ i3 z.2 = 0}
      add_mem' := by
        rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
        refine ⟨add_mem h1 h1', ?_, ?_, ?_⟩
        · simp only [Prod.mk_add_mk, map_add] at *
          rw [h2, h2']
        · simp only [Prod.mk_add_mk, map_add] at *
          rw [h3, h3', add_zero]
        · simp only [Prod.mk_add_mk, map_add] at *
          rw [h4, h4', add_zero]
      zero_mem' := by simp
      smul_mem' := by
        rintro r ⟨x, y⟩ ⟨h1, h2, h3, h4⟩
        refine ⟨R.smul_mem r h1, ?_, ?_, ?_⟩
        · simp only [Prod.smul_mk, map_smul] at *
          rw [h2]
        · simp only [Prod.smul_mk, map_smul] at *
          rw [h3, smul_zero]
        · simp only [Prod.smul_mk, map_smul] at *
          rw [h4, smul_zero] }
  let Γ₂ : Submodule ℝ (E × (Fin n → ℝ)) :=
    { carrier := {z | z.1 ∈ P ∧ z.1 - (i1 z.2 + i2 z.2) ∈ U}
      add_mem' := by
        rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
        refine ⟨add_mem h1 h1', ?_⟩
        have := add_mem h2 h2'
        simp only [Prod.mk_add_mk, map_add] at *
        convert this using 1
        abel
      zero_mem' := by simp
      smul_mem' := by
        rintro r ⟨x, y⟩ ⟨h1, h2⟩
        refine ⟨P.smul_mem r h1, ?_⟩
        have := U.smul_mem r h2
        simp only [Prod.smul_mk, map_smul] at *
        rwa [smul_sub, smul_add] at this }
  have hΓ₁ : ∀ x y, (x, y) ∈ Γ₁ → (a x, aL y) ∈ Γ₁ := by
    rintro x y ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hpx : pa x ∈ R := hK'R (ha x)
    refine ⟨iR x h1, ?_, ?_, aL3 y⟩
    · dsimp only
      rw [aL1, h2, h3, add_zero]
      have := haK _ (iK _ (hRK x h1))
      rw [map_sub, map_sub, sub_eq_zero] at this
      exact this.symm
    · dsimp only
      rw [aL2, h2, h3, add_zero]
      exact hcR _ (iR _ hpx)
  have hΓ₂ : ∀ x y, (x, y) ∈ Γ₂ → (a x, aL y) ∈ Γ₂ := by
    rintro x y ⟨h1, h2⟩
    dsimp only at h1 h2
    refine ⟨iP x h1, ?_⟩
    dsimp only
    rw [aL1, aL2]
    have hy : i1 y + i2 y ∈ P := add_mem (hRP (hK'R (i1K y))) (hL'P (i2L y))
    have e1 := iU _ h2
    have e2 := hPU _ (iP _ hy)
    have := add_mem e1 e2
    rw [map_sub] at this
    convert this using 1
    abel
  -- the exit condition
  let f : E →ₗ[ℝ] E := (exp (τ • a)).toLinearMap - i1 ∘ₗ (exp (τ • aL)).toLinearMap ∘ₗ st
  let h : E →ₗ[ℝ] E := i2 ∘ₗ (exp (τ • aL)).toLinearMap ∘ₗ st
  have hf : ∀ z, f z = exp (τ • a) z - i1 (exp (τ • aL) (st z)) := fun z => rfl
  have hh : ∀ z, h z = i2 (exp (τ • aL) (st z)) := fun z => rfl
  have hst₂ : ∀ z ∈ P, (z, st z) ∈ Γ₂ := fun z hz => ⟨hz, by
    dsimp only
    rw [st1, st2]
    exact hPU z hz⟩
  have hfT : ∀ z ∈ Z, h z = 0 → f z ∈ T := by
    intro z hz h0
    have hm := (exp_mem_rel hΓ₂ τ (hst₂ z (hZP hz))).2
    dsimp only at hm
    rw [← hh, h0, add_zero, ← hf] at hm
    have hi : i1 (exp (τ • aL) (st z)) ∈ R := hK'R (i1K _)
    have hez : exp (τ • a) z ∈ R ⊔ U := by
      have : exp (τ • a) z = i1 (exp (τ • aL) (st z)) + f z := by rw [hf]; abel
      rw [this]
      exact add_mem (Submodule.mem_sup_left hi) (Submodule.mem_sup_right hm)
    have iRU : ∀ x ∈ R ⊔ U, a x ∈ R ⊔ U := by
      intro x hx
      obtain ⟨r, hr, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact add_mem (Submodule.mem_sup_left (iR r hr)) (Submodule.mem_sup_right (iU u hu))
    rw [exp_mem_iff iRU] at hez
    obtain ⟨r, hr, u, hu, hru⟩ := Submodule.mem_sup.1 hez
    have huZ : u ∈ (Z ⊔ R) ⊓ U := by
      refine ⟨?_, hu⟩
      have : u = z - r := by rw [← hru]; abel
      rw [this]
      exact sub_mem (Submodule.mem_sup_left hz) (Submodule.mem_sup_right hr)
    have hsp : f z = exp (τ • a) u + (exp (τ • a) r - i1 (exp (τ • aL) (st z))) := by
      rw [hf, ← hru, map_add]
      abel
    have hrest : exp (τ • a) r - i1 (exp (τ • aL) (st z)) ∈ R ⊓ U := by
      refine ⟨sub_mem (exp_mem iR τ hr) hi, ?_⟩
      have : exp (τ • a) r - i1 (exp (τ • aL) (st z)) = f z - exp (τ • a) u := by
        rw [hsp]; abel
      rw [this]
      exact sub_mem hm (exp_mem iU τ hu)
    rw [hsp]
    exact add_mem (Submodule.mem_sup_left ⟨u, huZ, rfl⟩)
      (Submodule.mem_sup_right (Submodule.mem_sup_left hrest))
  obtain ⟨v, hv⟩ := exists_factor f h hfT
  obtain ⟨pS, hpS, hpS'⟩ := exists_split Sx D
  obtain ⟨pY, hpY, hpY'⟩ := exists_split (R ⊓ U) N'
  let g : E →ₗ[ℝ] E := f - v ∘ₗ h
  let yy : E →ₗ[ℝ] E := (exp ((-τ) • a)).toLinearMap ∘ₗ pY ∘ₗ (LinearMap.id - pS) ∘ₗ g
  have hyy : ∀ z, exp (τ • a) (yy z) = pY (g z - pS (g z)) := fun z => exp_exp_neg a τ _
  have hyU : ∀ z, yy z ∈ R ⊓ U := fun z => exp_mem
    (V := R ⊓ U) (fun x hx => ⟨iR x hx.1, iU x hx.2⟩) (-τ) (hpY _)
  let ss : E →ₗ[ℝ] (Fin n → ℝ) := φ.symm.toLinearMap ∘ₗ
    LinearMap.prod 0 (LinearMap.prod 0 (pS.codRestrict Sx hpS))
  have ss1 : ∀ x, i1 (ss x) = 0 := fun x => by simp [ss, i1]
  have ss2 : ∀ x, i2 (ss x) = 0 := fun x => by simp [ss, i2]
  have ss3 : ∀ x, i3 (ss x) = pS x := fun x => by simp [ss, i3]
  have ssa : ∀ x, aL (ss x) = 0 := fun x => by
    change st (a (i1 (ss x) + i2 (ss x))) = 0
    rw [ss1, ss2, add_zero, map_zero, map_zero]
  let sy : E →ₗ[ℝ] (Fin n → ℝ) := st ∘ₗ yy
  let Zh : E →ₗ[ℝ] (Fin n → ℝ) := st + sy + ss ∘ₗ g
  let Th : (Fin n → ℝ) →ₗ[ℝ] E := i1 + v ∘ₗ i2 + i3
  have hst₁ : ∀ x ∈ R, (x, st x) ∈ Γ₁ := fun x hx => ⟨hx, st1 x, by
    dsimp only
    rw [st2, hcR x hx], st3 x⟩
  have hTh : ∀ x y, (x, y) ∈ Γ₁ → Th y - x ∈ N' := by
    rintro x y ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have : Th y = pa x := by
      change i1 y + v (i2 y) + i3 y = pa x
      rw [h2, h3, h4, map_zero, add_zero, add_zero]
    rw [this, ← neg_sub]
    exact neg_mem (hKN (hRK x h1))
  refine ⟨aL, (LinearMap.toContinuousLinearMap st).comp b, LinearMap.toContinuousLinearMap
    (c.toLinearMap ∘ₗ (i1 + i2)), LinearMap.toContinuousLinearMap Zh,
    LinearMap.toContinuousLinearMap Th, Γ₁, Γ₂, hΓ₁, fun w => hst₁ _ (hbR w), ?_, hΓ₂, ?_, ?_, ?_⟩
  · intro x y hxy
    refine ⟨?_, hTh x y hxy⟩
    obtain ⟨h1, h2, h3, -⟩ := hxy
    dsimp only at h1 h2 h3
    change c x = c (i1 y + i2 y)
    rw [h2, h3, add_zero, ← sub_eq_zero, ← map_sub]
    exact hUc _ (hKU (hRK x h1))
  · intro z hz
    refine ⟨hZP hz, ?_⟩
    change z - (i1 (st z + sy z + ss (g z)) + i2 (st z + sy z + ss (g z))) ∈ U
    have hs : i1 (st z + sy z + ss (g z)) + i2 (st z + sy z + ss (g z)) =
        pa z + pc z + pa (yy z) := by
      simp only [map_add, ss1, ss2, st1, st2, add_zero, sy, LinearMap.comp_apply,
        hcR _ (hyU z).1]
      abel
    have hpy : pa (yy z) ∈ U := by
      have := sub_mem (hyU z).2 (hKU (hRK _ (hyU z).1))
      rwa [sub_sub_cancel] at this
    rw [hs, ← sub_sub]
    exact sub_mem (hPU z (hZP hz)) hpy
  · rintro x y ⟨h1, h2⟩
    dsimp only at h1 h2
    change c x = c (i1 y + i2 y)
    rw [← sub_eq_zero, ← map_sub]
    exact hUc _ h2
  · intro z hz
    change Th (exp (τ • aL) (st z + st (yy z) + ss (g z))) - exp (τ • a) z ∈ N'
    rw [map_add, map_add, exp_fixed (ssa _)]
    have e1 : Th (exp (τ • aL) (st z)) = i1 (exp (τ • aL) (st z)) + v (h z) := by
      have h3 : i3 (exp (τ • aL) (st z)) = 0 := by
        have := exp_mem (a := aL) (V := LinearMap.ker i3) (fun x _ => aL3 x) τ
          (x := st z) (st3 z)
        exact this
      change i1 _ + v (i2 _) + i3 _ = _
      rw [h3, add_zero, hh]
    have e2 : Th (ss (g z)) = pS (g z) := by
      change i1 _ + v (i2 _) + i3 _ = _
      rw [ss1, ss2, ss3, map_zero, add_zero, zero_add]
    have e3 := hTh _ _ (exp_mem_rel hΓ₁ τ (hst₁ _ (hyU z).1))
    have e4 : g z - pS (g z) - pY (g z - pS (g z)) ∈ N' :=
      hpY' _ (hpS' _ (by
        rw [sup_comm, hSx]
        exact hv z hz))
    have hg : g z = exp (τ • a) z - i1 (exp (τ • aL) (st z)) - v (h z) := rfl
    have e5 := sub_mem e3 e4
    rw [hyy] at e5
    rw [map_add, map_add, e1, e2]
    convert e5 using 1
    rw [hg]
    abel

end SwitchedMinimal
