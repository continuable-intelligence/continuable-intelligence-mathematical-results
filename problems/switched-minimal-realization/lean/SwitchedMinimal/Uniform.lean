import SwitchedMinimal.Lower

/-!
# One realization for all dwell times of a box
-/

set_option autoImplicit false

namespace SwitchedMinimal

open MeasureTheory Set NormedSpace

namespace Switched

variable {X X' : ℕ → Type*} {V Y : Type*}
  [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)] [∀ k, FiniteDimensional ℝ (X k)]
  [∀ k, NormedAddCommGroup (X' k)] [∀ k, NormedSpace ℝ (X' k)] [∀ k, FiniteDimensional ℝ (X' k)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (S : Switched X V Y) (S' : Switched X' V Y)

section Invariance

omit [∀ k, FiniteDimensional ℝ (X k)]

theorem extendedReach_invariant (k : ℕ) {x : X k} (hx : x ∈ S.extendedReach k) :
    S.A k x ∈ S.extendedReach k := by
  cases k with
  | zero => exact reach_invariant hx
  | succ k =>
    obtain ⟨r, hr, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (reach_invariant hr) (reach_invariant hy)

theorem localReach_le_extendedReach (k : ℕ) : S.localReach k ≤ S.extendedReach k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_sup_left

theorem map_mem_extendedReach (k : ℕ) {x : X k} (hx : x ∈ S.extendedReach k) :
    S.J k x ∈ S.extendedReach (k + 1) :=
  Submodule.mem_sup_right (le_reach _ _ ⟨x, hx, rfl⟩)

theorem restrictedUnobs_invariant (i k : ℕ) {x : X k} (hx : x ∈ S.restrictedUnobs i k) :
    S.A k x ∈ S.restrictedUnobs i k := by
  cases i with
  | zero => exact unobs_invariant hx
  | succ i => exact ⟨unobs_invariant hx.1, unobs_invariant hx.2⟩

theorem restrictedUnobs_le (i k : ℕ) : S.restrictedUnobs i k ≤ S.localUnobs k := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact inf_le_left

theorem unobservable_congr {τ τ' : ℕ → ℝ} : ∀ {i k : ℕ}, (∀ j, k ≤ j → τ j = τ' j) →
    S.unobservable τ i k = S.unobservable τ' i k
  | 0, _, _ => rfl
  | i + 1, k, h => by
    rw [unobservable, unobservable, h k le_rfl,
      unobservable_congr (i := i) (k := k + 1) fun j hj => h j (by omega)]

theorem exitSpace_update (τ : ℕ → ℝ) (m k : ℕ) (σ : ℝ) :
    S.exitSpace (Function.update τ k σ) m k = S.exitSpace τ m k := by
  rw [exitSpace, exitSpace]
  split_ifs with h
  · rw [S.unobservable_congr fun j hj => Function.update_of_ne (by omega) _ _]
  · rfl

end Invariance

section Box

variable {S} {m : ℕ} {t₀ : ℝ} {α β : ℕ → ℝ}

omit [∀ k, FiniteDimensional ℝ (X k)] in
theorem update_mem_box {τ : ℕ → ℝ} (hτ : ∀ k ≤ m, τ k ∈ Ioo (α k) (β k)) {i : ℕ} {σ : ℝ}
    (hσ : σ ∈ Ioo (α i) (β i)) : ∀ k ≤ m, Function.update τ i σ k ∈ Ioo (α k) (β k) := by
  intro k hk
  rcases eq_or_ne k i with rfl | h
  · simpa using hσ
  · rw [Function.update_of_ne h]
    exact hτ k hk

/-- A system with zero output for all dwell times of a box: the extended reachable spaces. -/
theorem extendedReach_le_of_zero (hbox : ∀ k ≤ m, 0 ≤ α k ∧ α k < β k)
    (h : ∀ s : ℕ → ℝ, s 0 = t₀ → (∀ k ≤ m, dwell s k ∈ Ioo (α k) (β k)) →
      ∀ u : ℝ → V, LocallyIntegrable u → ∀ k ≤ m, ∀ t ∈ Ico (s k) (s (k + 1)),
        S.output s u k t = 0) :
    ∀ k ≤ m, ∀ τ : ℕ → ℝ, (∀ k ≤ m, τ k ∈ Ioo (α k) (β k)) →
      S.extendedReach k ≤ S.localUnobs k ∧ S.extendedReach k ≤ S.exitSpace τ m k := by
  have hzero : ∀ k ≤ m, ∀ τ : ℕ → ℝ, (∀ k ≤ m, τ k ∈ Ioo (α k) (β k)) →
      S.localReach k ≤ S.localUnobs k ∧ S.localReach k ≤ S.exitSpace τ m k := by
    intro k hk τ hτ
    let s : ℕ → ℝ := fun k => t₀ + ∑ i ∈ Finset.range k, τ i
    have hd : dwell s = τ := by
      funext k
      simp [dwell, s, Finset.sum_range_succ]
    have hs : ∀ k ≤ m, s k < s (k + 1) := fun k hk => by
      have : 0 < dwell s k := by
        rw [hd]
        exact (hbox k hk).1.trans_lt (hτ k hk).1
      rw [dwell] at this
      linarith
    have := zero_output hs (h s (by simp [s]) (by rwa [hd])) hk
    rwa [hd] at this
  intro k
  induction k with
  | zero => exact hzero 0
  | succ k ih =>
    intro hk τ hτ
    have hJ : ∀ τ : ℕ → ℝ, (∀ k ≤ m, τ k ∈ Ioo (α k) (β k)) → ∀ x ∈ S.extendedReach k,
        S.J k x ∈ S.localUnobs (k + 1) ∧
          exp (τ (k + 1) • S.A (k + 1)) (S.J k x) ∈ S.exitSpace τ m (k + 1) := by
      intro τ hτ x hx
      have := (ih (by omega) τ hτ).2 hx
      rw [exitSpace_of_lt S _ (by omega), Submodule.mem_comap, mem_unobservable S _ hk] at this
      exact this
    refine ⟨sup_le (hzero _ hk τ hτ).1 (reach_le_of_invariant ?_ fun x hx => unobs_invariant hx),
      sup_le (hzero _ hk τ hτ).2 ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hJ τ hτ x hx).1
    · refine reach_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      refine pow_mem_of_exp_mem (hbox (k + 1) hk).2 fun σ hσ => ?_
      have := (hJ _ (update_mem_box hτ hσ) x hx).2
      rw [exitSpace_update, Function.update_self] at this
      exact this

/-- The states that are unobservable for all dwell times of a box. -/
theorem mem_restrictedUnobs (hbox : ∀ k ≤ m, 0 ≤ α k ∧ α k < β k) (i : ℕ) :
    ∀ k, k + i = m → ∀ x, (∀ τ : ℕ → ℝ, (∀ k ≤ m, τ k ∈ Ioo (α k) (β k)) →
      x ∈ S.unobservable τ i k) → x ∈ S.restrictedUnobs i k := by
  have hmid : ∀ k ≤ m, (α k + β k) / 2 ∈ Ioo (α k) (β k) := fun k hk => by
    have := (hbox k hk).2
    constructor <;> linarith
  induction i with
  | zero => exact fun k _ x h => h (fun k => (α k + β k) / 2) hmid
  | succ i ih =>
    intro k hk x h
    refine ⟨(h (fun k => (α k + β k) / 2) hmid).1, mem_unobs.2 fun j => ?_⟩
    refine ih (k + 1) (by omega) _ fun τ hτ => ?_
    refine pow_mem_of_exp_mem (a := S.A k)
      (V := (S.unobservable τ i (k + 1)).comap (S.J k).toLinearMap) (hbox k (by omega)).2
      (fun σ hσ => ?_) j
    have := (h _ (update_mem_box hτ hσ)).2
    rw [Function.update_self, S.unobservable_congr (τ' := τ) (i := i) (k := k + 1) fun j hj =>
      Function.update_of_ne (by omega) _ _] at this
    exact this

end Box

/-! ### The lower bound -/

omit [∀ k, FiniteDimensional ℝ (X k)] [∀ k, FiniteDimensional ℝ (X' k)] in
theorem map_fst_extendedReach (k : ℕ) :
    ((S.diff S').extendedReach k).map (LinearMap.fst ℝ (X k) (X' k)) = S.extendedReach k := by
  induction k with
  | zero => exact map_fst_localReach S S' 0
  | succ k ih =>
    have h := map_reach (a := (S.diff S').A (k + 1)) (b := S.A (k + 1))
      (ContinuousLinearMap.fst ℝ (X (k + 1)) (X' (k + 1))) (fun _ => rfl)
      (((S.diff S').extendedReach k).map ((S.diff S').J k).toLinearMap)
    rw [extendedReach, extendedReach, Submodule.map_sup, map_fst_localReach, ← ih,
      ← Submodule.map_comp]
    refine congrArg _ (h.trans ?_)
    rw [← Submodule.map_comp]
    rfl

variable {S S'} in
omit [∀ k, FiniteDimensional ℝ (X k)] [∀ k, FiniteDimensional ℝ (X' k)] in
theorem mem_restrictedUnobs_iff : ∀ {i k : ℕ} {x : X k} {y : X' k},
    (x, y) ∈ (S.diff S').restrictedUnobs i k →
      (x ∈ S.restrictedUnobs i k ↔ y ∈ S'.restrictedUnobs i k)
  | 0, _, _, _, h => mem_localUnobs_iff h
  | i + 1, k, x, y, h => by
    refine and_congr (mem_localUnobs_iff h.1) ?_
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_unobs, mem_unobs]
    refine forall_congr' fun j => ?_
    have hj := mem_unobs.1 h.2 j
    rw [diff_pow] at hj
    exact mem_restrictedUnobs_iff (x := S.J k ((S.A k ^ j) x)) (y := S'.J k ((S'.A k ^ j) y)) hj

/-- The lower bound for a realization that serves a box of dwell times. -/
theorem uniformDim_le {m : ℕ} {t₀ : ℝ} {α β : ℕ → ℝ} (hbox : ∀ k ≤ m, 0 ≤ α k ∧ α k < β k)
    (h : ∀ s : ℕ → ℝ, s 0 = t₀ → (∀ k ≤ m, dwell s k ∈ Ioo (α k) (β k)) → SameIO m s S S')
    {k : ℕ} (hk : k ≤ m) : S.uniformDim m k ≤ Module.finrank ℝ (X' k) := by
  have hz := extendedReach_le_of_zero (S := S.diff S') hbox
    fun s hs0 hs => diff_output S S' (h s hs0 hs)
  have hle : (S.diff S').extendedReach k ≤ (S.diff S').restrictedUnobs (m - k) k := by
    intro x hx
    refine mem_restrictedUnobs (S := S.diff S') hbox (m - k) k (by omega) x fun τ hτ => ?_
    rw [mem_unobservable _ _ hk]
    exact ⟨(hz k hk τ hτ).1 hx, (hz k hk τ hτ).2
      (exp_mem (fun x hx => extendedReach_invariant _ k hx) _ hx)⟩
  have hc := finrank_count (G := (S.diff S').extendedReach k)
    (N := S.extendedReach k ⊓ S.restrictedUnobs (m - k) k) (N' := ⊥) (by
      intro x y hxy hy
      have hy0 : y = 0 := hy
      subst hy0
      refine ⟨?_, (mem_restrictedUnobs_iff (hle hxy)).2 (zero_mem _)⟩
      rw [← map_fst_extendedReach S S']
      exact ⟨_, hxy, rfl⟩)
  rw [map_fst_extendedReach, sup_bot_eq, finrank_bot, sup_eq_left.2
    (inf_le_left : S.extendedReach k ⊓ S.restrictedUnobs (m - k) k ≤ S.extendedReach k)] at hc
  have := Submodule.finrank_le
    (((S.diff S').extendedReach k).map (LinearMap.snd ℝ (X k) (X' k)))
  rw [uniformDim]
  omega

/-! ### The reduction of Hossain and Trenn -/

theorem exists_uniform_realization (m : ℕ) :
    ∃ S'' : Switched (fun k => Fin (S.uniformDim m k) → ℝ) V Y, ∀ s : ℕ → ℝ,
      SameIO m s S S'' := by
  -- coordinates on a complement of `R ∩ U` in `R`
  have hq : ∀ k, ∃ (q : X k →ₗ[ℝ] (Fin (S.uniformDim m k) → ℝ))
      (σ : (Fin (S.uniformDim m k) → ℝ) →ₗ[ℝ] X k),
      (∀ x ∈ S.extendedReach k ⊓ S.restrictedUnobs (m - k) k, q x = 0) ∧
      ∀ x ∈ S.extendedReach k,
        x - σ (q x) ∈ S.extendedReach k ⊓ S.restrictedUnobs (m - k) k := by
    intro k
    obtain ⟨N', hN', hd⟩ := exists_rel_compl
      (inf_le_left : S.extendedReach k ⊓ S.restrictedUnobs (m - k) k ≤ S.extendedReach k)
    have hdim := finrank_rel_compl hN' hd
    obtain ⟨p, hp, hp1, hp0⟩ := exists_proj hd.symm
    have he : Module.finrank ℝ N' = Module.finrank ℝ (Fin (S.uniformDim m k) → ℝ) := by
      rw [Module.finrank_fin_fun, uniformDim]
      omega
    let φ := LinearEquiv.ofFinrankEq _ _ he
    refine ⟨φ.toLinearMap ∘ₗ p.codRestrict N' hp, N'.subtype ∘ₗ φ.symm.toLinearMap, ?_, ?_⟩
    · intro x hx
      have : p.codRestrict N' hp x = 0 := Subtype.ext (hp0 x hx)
      rw [LinearMap.comp_apply, this, map_zero]
    · intro x hx
      rw [← hN'] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        Submodule.subtype_apply, LinearMap.codRestrict_apply, map_add, hp0 y hy, hp1 z hz]
      simpa using hy
  choose q σ hq0 hqσ using hq
  let S'' : Switched (fun k => Fin (S.uniformDim m k) → ℝ) V Y :=
    { A := fun k => LinearMap.toContinuousLinearMap (q k ∘ₗ (S.A k).toLinearMap ∘ₗ σ k)
      B := fun k => (LinearMap.toContinuousLinearMap (q k)).comp (S.B k)
      C := fun k => (S.C k).comp (LinearMap.toContinuousLinearMap (σ k))
      J := fun k => LinearMap.toContinuousLinearMap (q (k + 1) ∘ₗ (S.J k).toLinearMap ∘ₗ σ k) }
  refine ⟨S'', fun s => ?_⟩
  refine sameIO_of_rel S S'' (m := m) (Γ := fun k =>
    (S.extendedReach k).comap (LinearMap.fst ℝ _ _) ⊓ LinearMap.graph (q k)) ?_ ?_ ?_ ?_ s
  · rintro k hk x y ⟨hx, hy⟩
    have hy' : y = q k x := hy
    subst hy'
    refine ⟨S.extendedReach_invariant k hx, ?_⟩
    change q k (S.A k (σ k (q k x))) = q k (S.A k x)
    have hN := hqσ k x hx
    have := hq0 k _ ⟨S.extendedReach_invariant k hN.1, S.restrictedUnobs_invariant _ k hN.2⟩
    rw [map_sub, map_sub, sub_eq_zero] at this
    exact this.symm
  · intro k hk w
    exact ⟨S.localReach_le_extendedReach k (le_reach _ _ ⟨w, rfl⟩), rfl⟩
  · rintro k hk x y ⟨hx, hy⟩
    have hy' : y = q k x := hy
    subst hy'
    refine ⟨S.map_mem_extendedReach k hx, ?_⟩
    change q (k + 1) (S.J k (σ k (q k x))) = q (k + 1) (S.J k x)
    have hN := hqσ k x hx
    have hU : S.J k (x - σ k (q k x)) ∈ S.restrictedUnobs (m - (k + 1)) (k + 1) := by
      have := hN.2
      rw [show m - k = (m - (k + 1)) + 1 by omega] at this
      exact unobs_le (S.A k) ((S.restrictedUnobs (m - (k + 1)) (k + 1)).comap
        (S.J k).toLinearMap) this.2
    have := hq0 (k + 1) _ ⟨S.map_mem_extendedReach k hN.1, hU⟩
    rw [map_sub, map_sub, sub_eq_zero] at this
    exact this.symm
  · rintro k hk x y ⟨hx, hy⟩
    have hy' : y = q k x := hy
    subst hy'
    change S.C k x = S.C k (σ k (q k x))
    have := unobs_le _ _ (S.restrictedUnobs_le _ k (hqσ k x hx).2)
    have h0 : S.C k (x - σ k (q k x)) = 0 := this
    rwa [map_sub, sub_eq_zero] at h0

end Switched

end SwitchedMinimal
