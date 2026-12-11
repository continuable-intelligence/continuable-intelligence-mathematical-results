import G1AbsStability.CertN5.All
import G1AbsStability.CertN5.Checks
import G1AbsStability.Upper

set_option autoImplicit false

/-!
# `RobustlyStable (107/50)` and the main theorem

The certificate N = 5, κ = 107/50 (`CertN5/Data.lean`, `CertN5/Cones*.lean`) meets the hypotheses
of `robustlyStable_of_cert9` with `Q = Π`, `X`, `ε = 10^-7`, and the set `S5` of the 360
representatives:

* `hS_cert` (strict LMI (7)): the kernel check `lmiOK_true` of `-L - ε I` in the coordinates
  `e11`, read back through `mulF_tmul` and `lmi7_map` to the real matrix of `dForm_zero_eq_vform`;
* `hX_cert` (`X ⪰ 0`): the kernel check `xOK_true`;
* `hcert5` (condition (9) for every `σ ∈ S5`): the kernel checks `allCones_ok`, with
  `K_σ = (kQ (permList σ)).map cast` (`kQ_perm`; the list `l = (σ(0), …, σ(5))` gives `σ⁻¹` by
  positions, `permList_idxOf`);
* `hSpair5` (every sign pair is met): `cover_ok` (720 distinct permutation lists among the
  representatives and their partners) and `6! = 720` (`permList_mem_cover`).

`main : Statement` is `statement_of_lower` applied to `robustlyStable_107_50`.
-/

namespace G1AbsStability.CertN5

open Matrix ExactPsd

/-! ### Reading computed products back -/

/-- `Aᵀ X A` computed by `mulF` in reindexed coordinates is the matrix product. -/
theorem mulF_tmul {α β : Type*} [Fintype α] {m n : ℕ} (eα : Fin m ≃ α)
    (eβ : Fin n ≃ β) (A : Matrix α β ℚ) (X : Matrix α α ℚ) (AF : Fin m → Fin n → ℚ)
    (XF : Fin m → Fin m → ℚ) (hA : ∀ a i, AF a i = A (eα a) (eβ i))
    (hX : ∀ a b, XF a b = X (eα a) (eα b)) (i j : Fin n) :
    mulF (fun a b => AF b a) (mulF XF AF) i j = (Aᵀ * X * A) (eβ i) (eβ j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, ← eα.sum_comp, mulF_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mulF_apply, Matrix.mul_apply, ← eα.sum_comp, transpose_apply, hA]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by rw [hX, hA]

theorem map_tmul {α β : Type*} [Fintype α] (A : Matrix α β ℚ) (X : Matrix α α ℚ) :
    (Aᵀ * X * A).map (Rat.cast : ℚ → ℝ) =
      (A.map (Rat.cast : ℚ → ℝ))ᵀ * X.map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ) := by
  ext x y
  simp [Matrix.mul_apply]

theorem piF_eq (a b : Fin 10) : piF a b = piQ (e5 a) (e5 b) := by simp [piQ]

theorem xF_eq (a b : Fin 10) : xF a b = xQ (e10 a) (e10 b) := by simp [xQ]

/-! ### The matrices of (7) over `ℚ` and over `ℝ` -/

theorem rowX_cast (M : ℕ) (κ : ℚ) (c : VIdx M) :
    ((rowX M κ c : ℚ) : ℝ) = rowX M (κ : ℝ) c := by
  simp only [rowX, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

theorem single_cast {ι : Type*} [DecidableEq ι] (i c : ι) (x : ℚ) :
    (((Pi.single i x : ι → ℚ) c : ℚ) : ℝ) = (Pi.single i (x : ℝ) : ι → ℝ) c := by
  simp only [Pi.single_apply]
  split_ifs <;> simp

theorem omegaM_cast (M : ℕ) (κ : ℚ) (r : Fin (M + 1) ⊕ Fin (M + 1)) (c : VIdx M) :
    ((omegaM M κ r c : ℚ) : ℝ) = omegaM M (κ : ℝ) r c := by
  simp only [omegaM, Matrix.of_apply]
  rcases r with i | i <;> refine Fin.cases ?_ (fun j => ?_) i
  · simp only [omegaRow, Fin.cases_zero, rowX_cast]
  · simp only [omegaRow, Fin.cases_succ, single_cast, Rat.cast_one]
  · simp only [omegaRow, Fin.cases_zero, rowY, single_cast, Rat.cast_one]
  · simp only [omegaRow, Fin.cases_succ, single_cast, Rat.cast_one]

theorem phiM_cast (M : ℕ) (κ : ℚ) (r : SIdx M) (c : VIdx M) :
    ((phiM M κ r c : ℚ) : ℝ) = phiM M (κ : ℝ) r c := by
  rcases r with a | i | i
  · simp only [phiM, Matrix.of_apply, phiRow]
    fin_cases a
    · simp only [rowS, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.add_apply,
        Rat.cast_add, single_cast]
      push_cast
      ring
    · simp only [rowS, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        single_cast, Rat.cast_one]
  · have := omegaM_cast M κ (Sum.inl i.castSucc) c
    simp only [omegaM, Matrix.of_apply] at this
    simp only [phiM, Matrix.of_apply, phiRow, this]
  · have := omegaM_cast M κ (Sum.inr i.castSucc) c
    simp only [omegaM, Matrix.of_apply] at this
    simp only [phiM, Matrix.of_apply, phiRow, this]

theorem i0M_cast (M : ℕ) (r : SIdx M) (c : VIdx M) :
    ((i0M M r c : ℚ) : ℝ) = i0M M r c := by
  simp only [i0M, Matrix.of_apply, single_cast, Rat.cast_one]

theorem lmi7_map (M : ℕ) (κ : ℚ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℚ)
    (X : Matrix (SIdx M) (SIdx M) ℚ) :
    (lmi7 M κ Q X).map (Rat.cast : ℚ → ℝ) =
      lmi7 M (κ : ℝ) (Q.map (Rat.cast : ℚ → ℝ)) (X.map (Rat.cast : ℚ → ℝ)) := by
  have hp : (phiM M κ).map (Rat.cast : ℚ → ℝ) = phiM M (κ : ℝ) := by
    ext r c
    exact phiM_cast M κ r c
  have ho : (omegaM M κ).map (Rat.cast : ℚ → ℝ) = omegaM M (κ : ℝ) := by
    ext r c
    exact omegaM_cast M κ r c
  have hi : (i0M M : Matrix (SIdx M) (VIdx M) ℚ).map (Rat.cast : ℚ → ℝ) = i0M M := by
    ext r c
    exact i0M_cast M r c
  rw [lmi7, lmi7, Matrix.map_add _ Rat.cast_add, Matrix.map_sub _ Rat.cast_sub, map_tmul,
    map_tmul, map_tmul, hp, ho, hi]

/-! ### The real certificate -/

/-- `Π` over `ℝ`. -/
noncomputable def Qr : Matrix (Fin (4 + 1) ⊕ Fin (4 + 1)) (Fin (4 + 1) ⊕ Fin (4 + 1)) ℝ :=
  piQ.map (Rat.cast : ℚ → ℝ)

/-- `X` over `ℝ`. -/
noncomputable def Xr : Matrix (SIdx 4) (SIdx 4) ℝ := xQ.map (Rat.cast : ℚ → ℝ)

/-- `-L - ε I` over `ℚ`. -/
def lmiQ : Matrix (VIdx 4) (VIdx 4) ℚ := -lmi7 4 kappaQ piQ xQ - epsQ • 1

theorem lmiQ_map :
    lmiQ.map (Rat.cast : ℚ → ℝ) =
      -lmi7 4 (107 / 50 : ℝ) Qr Xr - (1 / 10000000 : ℝ) • (1 : Matrix (VIdx 4) (VIdx 4) ℝ) := by
  have h := lmi7_map 4 kappaQ piQ xQ
  have hk : ((kappaQ : ℚ) : ℝ) = 107 / 50 := by norm_num [kappaQ]
  rw [hk] at h
  ext x y
  have hxy := congrFun (congrFun h x) y
  simp only [Matrix.map_apply] at hxy
  simp only [lmiQ, Qr, Xr, Matrix.map_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast
  rw [hxy]
  split_ifs <;> simp [epsQ]

theorem lmiF_eq (i j : Fin 11) : lmiF i j = lmiQ (e11 i) (e11 j) := by
  simp only [lmiF, lmiQ, lmi7, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [mulF_tmul e10 e11 (phiM 4 kappaQ) xQ phiF xF (fun _ _ => rfl) xF_eq,
    mulF_tmul e10 e11 (i0M 4) xQ i0F xF (fun _ _ => rfl) xF_eq,
    mulF_tmul e5 e11 (omegaM 4 kappaQ) piQ omegaF piF (fun _ _ => rfl) piF_eq]
  congr 1
  by_cases h : i = j
  · simp [h]
  · simp [h, e11.injective.ne h]

/-- The strict LMI (7) as a form (hypothesis `hS` of `robustlyStable_of_cert`). -/
theorem hS_cert : ∀ s ξx ξy w,
    dForm (107 / 50 : ℝ) Qr Xr s ξx ξy w 0 ≤
      -(1 / 10000000 : ℝ) * (stateVec s ξx ξy ⬝ᵥ stateVec s ξx ξy + w ^ 2) := by
  apply hS_of_vform
  intro v
  rw [← lmiQ_map]
  exact vform_nonneg_of_check e11 lmiQ lmiF lmiF_eq lmiOK_true v

/-- `X ⪰ 0`. -/
theorem hX_cert : ∀ v, 0 ≤ vform Xr v :=
  fun v => vform_nonneg_of_check e10 xQ xF xF_eq xOK_true v

/-! ### The cones -/

/-- The list `(σ(0), …, σ(5))`. -/
def permList (σ : Equiv.Perm (Fin 6)) : List ℕ := List.ofFn fun k => (σ k : ℕ)

theorem permList_nodup (σ : Equiv.Perm (Fin 6)) : (permList σ).Nodup :=
  List.nodup_ofFn.mpr fun _ _ h => σ.injective (Fin.ext h)

theorem permList_idxOf (σ : Equiv.Perm (Fin 6)) (j : Fin 6) :
    (permList σ).idxOf (j : ℕ) = (σ.symm j : ℕ) := by
  have hlen : (σ.symm j : ℕ) < (permList σ).length := by
    simp only [permList, List.length_ofFn]
    exact (σ.symm j).isLt
  have hget : (permList σ)[(σ.symm j : ℕ)] = (j : ℕ) := by
    simp only [permList, List.getElem_ofFn, Fin.eta, Equiv.apply_symm_apply]
  rw [← hget]
  exact (permList_nodup σ).idxOf_getElem _ hlen

theorem lmatQ_perm (σ : Equiv.Perm (Fin 6)) :
    (lmatQ (permList σ)).map (Rat.cast : ℚ → ℝ) = Lmat σ := by
  ext i k
  have h5 := permList_idxOf σ (Fin.last 5)
  have hi := permList_idxOf σ i.castSucc
  simp only [Fin.val_last, Fin.val_castSucc] at h5 hi
  simp only [Matrix.map_apply, lmatQ, Lmat, h5, hi]
  split_ifs <;> simp

theorem kQ_perm (σ : Equiv.Perm (Fin 6)) :
    (kQ (permList σ)).map (Rat.cast : ℚ → ℝ) = Kmat σ := by
  rw [kQ, Kmat, Matrix.fromBlocks_map, lmatQ_perm]
  simp

theorem pcF_eq (l nn : List ℕ) (i j : Fin 10) :
    pcF l nn i j = ((kQ l)ᵀ * piQ * kQ l - nnQ nn) (e5 i) (e5 j) := by
  rw [pcF, Matrix.sub_apply,
    mulF_tmul e5 e5 (kQ l) piQ (fun a b => kQ l (e5 a) (e5 b)) piF (fun _ _ => rfl) piF_eq]
  simp [nnQ]

theorem nnQ_nonneg (nn : List ℕ) (a b : Fin 5 ⊕ Fin 5) :
    (0 : ℝ) ≤ (nnQ nn).map (Rat.cast : ℚ → ℝ) a b := by
  simp only [Matrix.map_apply, nnQ, nnF, Rat.mkRat_eq_div]
  split_ifs <;> positivity

/-- The 360 representatives. -/
def S5 : Set (Equiv.Perm (Fin 6)) := {σ | permList σ ∈ allCones.map Prod.fst}

/-- Condition (9) for every representative. -/
theorem hcert5 : ∀ σ ∈ S5, ∃ P Nn : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ,
    (Kmat σ)ᵀ * Qr * Kmat σ = P + Nn ∧ (∀ w, 0 ≤ w ⬝ᵥ P *ᵥ w) ∧ ∀ a b, 0 ≤ Nn a b := by
  intro σ hσ
  obtain ⟨⟨l, nn⟩, hc, hl⟩ := List.mem_map.mp hσ
  simp only at hl
  subst hl
  have hok : coneOK (permList σ, nn) = true := List.all_eq_true.mp allCones_ok _ hc
  refine ⟨((kQ (permList σ))ᵀ * piQ * kQ (permList σ) - nnQ nn).map (Rat.cast : ℚ → ℝ),
    (nnQ nn).map (Rat.cast : ℚ → ℝ), ?_, ?_, nnQ_nonneg nn⟩
  · rw [Matrix.map_sub _ Rat.cast_sub, map_tmul, kQ_perm, sub_add_cancel]
    rfl
  · exact vform_nonneg_of_check e5 _ (pcF (permList σ) nn) (pcF_eq (permList σ) nn) hok

/-! ### Every sign pair is met -/

theorem permList_partner (σ : Equiv.Perm (Fin 6)) :
    permList (partner σ) = (permList σ).reverse := by
  apply List.ext_getElem (by simp only [permList, List.length_ofFn, List.length_reverse])
  intro n h1 h2
  simp only [permList, List.length_ofFn] at h1
  rw [List.getElem_reverse]
  simp only [permList, List.getElem_ofFn, partner_apply, List.length_ofFn]
  congr 2
  ext
  simp only [Fin.val_rev]
  omega

theorem exists_of_isPerm (l : List ℕ) (hl : l.isPerm [0, 1, 2, 3, 4, 5] = true) :
    ∃ σ : Equiv.Perm (Fin 6), permList σ = l := by
  have hp : l.Perm [0, 1, 2, 3, 4, 5] := List.isPerm_iff.mp hl
  have hlen : l.length = 6 := hp.length_eq
  have hnd : l.Nodup := hp.nodup_iff.mpr (by decide)
  have hlt : ∀ x ∈ l, x < 6 := fun x hx => by
    have := hp.mem_iff.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  let f : Fin 6 → Fin 6 := fun k => ⟨l[k.val]'(by omega), hlt _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have : l[a.val]'(by omega) = l[b.val]'(by omega) := congrArg Fin.val hab
    exact Fin.ext ((hnd.getElem_inj_iff).mp this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  apply List.ext_getElem (by simp only [permList, List.length_ofFn, hlen])
  intro n h1 h2
  simp only [permList, List.getElem_ofFn, Equiv.ofBijective_apply, f]

theorem permList_injective : Function.Injective permList := by
  intro σ τ h
  ext k
  have := congrFun (List.ofFn_injective h) k
  exact this

theorem permList_mem_cover (σ : Equiv.Perm (Fin 6)) : permList σ ∈ sigmaCover := by
  classical
  have hcov := cover_ok
  have hA : ((Finset.univ : Finset (Equiv.Perm (Fin 6))).image permList).card = 720 := by
    rw [Finset.card_image_of_injective _ permList_injective, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    decide
  have hB : sigmaCover.toFinset.card = 720 := by
    rw [List.toFinset_card_of_nodup hcov.1.1, hcov.2]
  have hBA : sigmaCover.toFinset ⊆ (Finset.univ : Finset (Equiv.Perm (Fin 6))).image permList := by
    intro l hl
    obtain ⟨τ, hτ⟩ := exists_of_isPerm l (hcov.1.2 l (List.mem_toFinset.mp hl))
    exact Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, hτ⟩
  have hEq := Finset.eq_of_subset_of_card_le hBA (by rw [hA, hB])
  have hmem : permList σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 6))).image permList :=
    Finset.mem_image_of_mem _ (Finset.mem_univ σ)
  rw [← hEq] at hmem
  exact List.mem_toFinset.mp hmem

/-- Every pair `{σ, σ'}` meets `S5`. -/
theorem hSpair5 : ∀ σ, σ ∈ S5 ∨ partner σ ∈ S5 := by
  intro σ
  rcases List.mem_append.mp (permList_mem_cover σ) with h | h
  · exact Or.inl h
  · right
    obtain ⟨l, hl, hrev⟩ := List.mem_map.mp h
    change permList (partner σ) ∈ allCones.map Prod.fst
    rw [permList_partner, ← hrev, List.reverse_reverse]
    exact hl

/-- **L3.** The loop of `G₁` is robustly stable at `κ = 107/50`. -/
theorem robustlyStable_107_50 : RobustlyStable (107 / 50) :=
  robustlyStable_of_cert9 (M := 4) (by norm_num) Qr Xr (ε := 1 / 10000000) (by norm_num)
    hS_cert hX_cert S5 hSpair5 hcert5

end G1AbsStability.CertN5

namespace G1AbsStability

/-- **Main theorem.** Robust stability for every `κ ≤ 107/50`, a free oscillation and no robust
stability for every `κ ≥ 73/34`; hence `107/50 ≤ κ_abs(G₁) ≤ 73/34`. -/
theorem main : Statement := statement_of_lower CertN5.robustlyStable_107_50

/-- The hypotheses of `Statement` have models: `κ = 107/50` with the member `φ(x) = x` and the
zero signals (well-posedness part), and `κ = 73/34` for the instability part. -/
theorem statement_witness :
    (∃ κ : ℝ, ∃ (_ : κ ≤ 107 / 50), ∃ φ : ℝ → ℝ, ∃ (_ : SlopeRestricted κ φ),
      (∃ _ _ : ℕ → ℝ, True) ∧
        ∃ N : ℕ, ∃ u₁ u₂ e₁ e₂ u₁' u₂' e₁' e₂' : ℕ → ℝ, ∃ (_ : Loop φ u₁ u₂ e₁ e₂),
          ∃ (_ : Loop φ u₁' u₂' e₁' e₂'), ∃ (_ : ∀ t ≤ N, u₁ t = u₁' t ∧ u₂ t = u₂' t), True) ∧
      ∃ κ : ℝ, ∃ (_ : 73 / 34 ≤ κ), True := by
  have hφ : SlopeRestricted (107 / 50) (fun x => 1 * x) :=
    slopeRestricted_linear (107 / 50) 1 (by norm_num) (by norm_num)
  have hl : Loop (fun x => 1 * x) 0 0 0 0 := loop_zero _ (by simp)
  exact ⟨⟨107 / 50, le_rfl, fun x => 1 * x, hφ, ⟨0, 0, trivial⟩,
    0, 0, 0, 0, 0, 0, 0, 0, 0, hl, hl, fun _ _ => ⟨rfl, rfl⟩, trivial⟩, 73 / 34, le_rfl, trivial⟩

end G1AbsStability
