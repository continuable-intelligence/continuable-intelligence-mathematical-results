import SwitchedMinimal.Basic

/-!
# Trajectories: relations between two systems, and systems with zero output
-/

set_option autoImplicit false

namespace SwitchedMinimal

open MeasureTheory Set NormedSpace

/-- If the forced responses of all inputs on `(α, t]` lie in a subspace, so does the reachable
space. -/
theorem reach_le_of_integral_mem {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {a : E →L[ℝ] E}
    {b : V →L[ℝ] E} {α t : ℝ} (hαt : α < t) {L : Submodule ℝ E}
    (h : ∀ u : ℝ → V, LocallyIntegrable u → (∀ r, r ∉ Ioc α t → u r = 0) →
      ∫ r in α..t, exp ((t - r) • a) (b (u r)) ∈ L) :
    reach a (LinearMap.range b.toLinearMap) ≤ L := by
  intro x hx
  by_contra hxL
  obtain ⟨ℓ', hℓx, hℓL⟩ := Submodule.exists_le_ker_of_notMem hxL
  let ℓ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ'
  refine hℓx ?_
  have hker : reach a (LinearMap.range b.toLinearMap) ≤ LinearMap.ker ℓ' := by
    refine reach_le.2 ?_
    rintro _ ⟨w, rfl⟩
    refine pow_mem_of_exp_mem (a := a) (V := LinearMap.ker ℓ') (sub_pos.2 hαt) ?_
    let g : ℝ → ℝ := fun r => ℓ (exp ((t - r) • a) (b w))
    have hg : Continuous g := ℓ.continuous.comp
      (((continuous_exp_smul a).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const)
    let u : ℝ → V := (Ioc α t).indicator fun r => g r • w
    have hu : LocallyIntegrable u :=
      ((hg.smul continuous_const).locallyIntegrable).indicator measurableSet_Ioc
    have hm := h u hu fun r hr => indicator_of_notMem hr _
    have hz : ℓ (∫ r in α..t, exp ((t - r) • a) (b (u r))) = 0 := hℓL hm
    rw [map_integral a b hu] at hz
    have hcongr : ∫ r in α..t, ℓ (exp ((t - r) • a) (b (u r))) = ∫ r in α..t, g r * g r := by
      rw [intervalIntegral.integral_of_le hαt.le, intervalIntegral.integral_of_le hαt.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have : u r = g r • w := indicator_of_mem hr _
      simp only [this, map_smul, smul_eq_mul, g]
    rw [hcongr] at hz
    have hg0 : ∀ r ∈ Icc α t, g r = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨r, hr, hr0⟩ := hne
      have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (f := fun _ => (0 : ℝ)) (g := fun r => g r * g r) hαt continuousOn_const
        (hg.mul hg).continuousOn (fun r _ => mul_self_nonneg _) ⟨r, hr, mul_self_pos.2 hr0⟩
      rw [hz] at this
      simp at this
    intro σ hσ
    have := hg0 (t - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    simp only [g, sub_sub_cancel] at this
    exact this
  exact hker hx

namespace Switched

variable {X X' : ℕ → Type*} {V Y : Type*}
  [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)] [∀ k, FiniteDimensional ℝ (X k)]
  [∀ k, NormedAddCommGroup (X' k)] [∀ k, NormedSpace ℝ (X' k)] [∀ k, FiniteDimensional ℝ (X' k)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (S : Switched X V Y) (S' : Switched X' V Y)

/-! ### Relations between two systems -/

theorem flow_rel {k : ℕ} {Γ : Submodule ℝ (X k × X' k)}
    (hA : ∀ x y, (x, y) ∈ Γ → (S.A k x, S'.A k y) ∈ Γ) (hB : ∀ w, (S.B k w, S'.B k w) ∈ Γ)
    {u : ℝ → V} (hu : LocallyIntegrable u) (α t : ℝ) {x : X k} {y : X' k} (hxy : (x, y) ∈ Γ) :
    (S.flow k α t x u, S'.flow k α t y u) ∈ Γ :=
  Γ.add_mem (exp_mem_rel hA (t - α) hxy) (integral_mem_rel hA hB hu α t t)

theorem entry_rel {m : ℕ} {Γ : ∀ k, Submodule ℝ (X k × X' k)}
    (hA : ∀ k ≤ m, ∀ x y, (x, y) ∈ Γ k → (S.A k x, S'.A k y) ∈ Γ k)
    (hB : ∀ k ≤ m, ∀ w, (S.B k w, S'.B k w) ∈ Γ k)
    (hJ : ∀ k < m, ∀ x y, (x, y) ∈ Γ k → (S.J k x, S'.J k y) ∈ Γ (k + 1))
    (s : ℕ → ℝ) {u : ℝ → V} (hu : LocallyIntegrable u) :
    ∀ k ≤ m, (S.entry s u k, S'.entry s u k) ∈ Γ k
  | 0, _ => (Γ 0).zero_mem
  | k + 1, hk => hJ k (by omega) _ _ (flow_rel S S' (hA k (by omega)) (hB k (by omega)) hu _ _
      (entry_rel hA hB hJ s hu k (by omega)))

/-- A simulation relation gives the same input-output behaviour, for every signal. -/
theorem sameIO_of_rel {m : ℕ} {Γ : ∀ k, Submodule ℝ (X k × X' k)}
    (hA : ∀ k ≤ m, ∀ x y, (x, y) ∈ Γ k → (S.A k x, S'.A k y) ∈ Γ k)
    (hB : ∀ k ≤ m, ∀ w, (S.B k w, S'.B k w) ∈ Γ k)
    (hJ : ∀ k < m, ∀ x y, (x, y) ∈ Γ k → (S.J k x, S'.J k y) ∈ Γ (k + 1))
    (hC : ∀ k ≤ m, ∀ x y, (x, y) ∈ Γ k → S.C k x = S'.C k y)
    (s : ℕ → ℝ) : SameIO m s S S' := fun _ hu k hk t _ =>
  hC k hk _ _ (flow_rel S S' (hA k hk) (hB k hk) hu (s k) t (entry_rel S S' hA hB hJ s hu k hk))

/-! ### The unobservable spaces -/

omit [∀ k, FiniteDimensional ℝ (X k)] in
theorem mem_unobservable (τ : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) (x : X k) :
    x ∈ S.unobservable τ (m - k) k ↔
      x ∈ S.localUnobs k ∧ exp (τ k • S.A k) x ∈ S.exitSpace τ m k := by
  rcases hk.lt_or_eq with h | rfl
  · have e : m - k = (m - (k + 1)) + 1 := by omega
    rw [e, exitSpace, if_pos h]
    rfl
  · simp [exitSpace, unobservable]

omit [∀ k, FiniteDimensional ℝ (X k)] in
theorem exitSpace_of_lt (τ : ℕ → ℝ) {m k : ℕ} (hk : k < m) :
    S.exitSpace τ m k = (S.unobservable τ (m - (k + 1)) (k + 1)).comap (S.J k).toLinearMap :=
  if_pos hk

/-! ### Inputs with a support in one mode -/

omit [∀ k, FiniteDimensional ℝ (X k)] in
theorem entry_eq_zero {s : ℕ → ℝ} {u : ℝ → V} :
    ∀ {k : ℕ}, (∀ j < k, s j ≤ s (j + 1)) → (∀ r ≤ s k, u r = 0) → S.entry s u k = 0
  | 0, _, _ => rfl
  | k + 1, hs, hu => by
    have hk : S.entry s u k = 0 := entry_eq_zero (fun j hj => hs j (hj.trans k.lt_succ_self))
      fun r hr => hu r (hr.trans (hs k k.lt_succ_self))
    have h0 : ∫ r in s k..s (k + 1), exp ((s (k + 1) - r) • S.A k) (S.B k (u r)) = 0 := by
      rw [intervalIntegral.integral_of_le (hs k k.lt_succ_self)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      rw [hu r hr.2, map_zero, map_zero]
    simp [entry, flow, hk, h0]

omit [∀ k, FiniteDimensional ℝ (X k)] in
theorem flow_of_zero {k : ℕ} {α t : ℝ} (hαt : α ≤ t) (x : X k) {u : ℝ → V}
    (hu : ∀ r ∈ Ioc α t, u r = 0) : S.flow k α t x u = exp ((t - α) • S.A k) x := by
  have h0 : ∫ r in α..t, exp ((t - r) • S.A k) (S.B k (u r)) = 0 := by
    rw [intervalIntegral.integral_of_le hαt]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    rw [hu r hr, map_zero, map_zero]
  rw [flow, h0, add_zero]

section ZeroOutput

variable {S} {m : ℕ} {s : ℕ → ℝ}

theorem flow_mem_exitSpace (hs : ∀ k ≤ m, s k < s (k + 1))
    (h : ∀ u : ℝ → V, LocallyIntegrable u → ∀ k ≤ m, ∀ t ∈ Ico (s k) (s (k + 1)),
      S.output s u k t = 0) {u : ℝ → V} (hu : LocallyIntegrable u) (i : ℕ) :
    ∀ k, k + i = m → (∀ r, s (k + 1) < r → u r = 0) →
      S.flow k (s k) (s (k + 1)) (S.entry s u k) u ∈ S.exitSpace (dwell s) m k := by
  induction i with
  | zero =>
    intro k hk _
    rw [exitSpace, if_neg (by omega)]
    trivial
  | succ i ih =>
    intro k hk hur
    have hk1 : k + 1 ≤ m := by omega
    have hlt := hs (k + 1) hk1
    rw [exitSpace_of_lt S _ (by omega), Submodule.mem_comap, mem_unobservable S _ hk1]
    have hfl : ∀ t ∈ Icc (s (k + 1)) (s (k + 1 + 1)),
        S.flow (k + 1) (s (k + 1)) t (S.entry s u (k + 1)) u =
          exp ((t - s (k + 1)) • S.A (k + 1)) (S.entry s u (k + 1)) := fun t ht =>
      S.flow_of_zero ht.1 _ fun r hr => hur r hr.1
    constructor
    · refine mem_unobs.2 ?_
      refine pow_mem_of_exp_mem (sub_pos.2 hlt) fun σ hσ => ?_
      have ho := h u hu (k + 1) hk1 (s (k + 1) + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      rw [output, hfl _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, add_sub_cancel_left] at ho
      exact ho
    · have := ih (k + 1) (by omega) fun r hr => hur r (hlt.trans hr)
      rw [hfl _ ⟨hlt.le, le_rfl⟩] at this
      exact this

/-- A system with zero output: the reachable states of every mode are unobservable. -/
theorem zero_output (hs : ∀ k ≤ m, s k < s (k + 1))
    (h : ∀ u : ℝ → V, LocallyIntegrable u → ∀ k ≤ m, ∀ t ∈ Ico (s k) (s (k + 1)),
      S.output s u k t = 0) {k : ℕ} (hk : k ≤ m) :
    S.localReach k ≤ S.localUnobs k ∧ S.localReach k ≤ S.exitSpace (dwell s) m k := by
  have hs' : ∀ j < k, s j ≤ s (j + 1) := fun j hj => (hs j (hj.le.trans hk)).le
  have hlt := hs k hk
  constructor
  · refine le_unobs_of_invariant ?_ fun x hx => reach_invariant hx
    have hmid : s k < (s k + s (k + 1)) / 2 := by linarith
    refine reach_le_of_integral_mem hmid fun u hu hu0 => ?_
    have he : S.entry s u k = 0 := S.entry_eq_zero hs' fun r hr => hu0 r fun hr' =>
      absurd hr'.1 (not_lt.2 hr)
    have := h u hu k hk ((s k + s (k + 1)) / 2) ⟨hmid.le, by linarith⟩
    rw [output, he, flow, map_zero, zero_add] at this
    exact this
  · refine reach_le_of_integral_mem hlt fun u hu hu0 => ?_
    have he : S.entry s u k = 0 := S.entry_eq_zero hs' fun r hr => hu0 r fun hr' =>
      absurd hr'.1 (not_lt.2 hr)
    have := flow_mem_exitSpace hs h hu (m - k) k (by omega) fun r hr => hu0 r fun hr' =>
      absurd hr'.2 (not_le.2 hr)
    rw [he, flow, map_zero, zero_add] at this
    exact this

theorem entrySpace_le (hs : ∀ k ≤ m, s k < s (k + 1))
    (h : ∀ u : ℝ → V, LocallyIntegrable u → ∀ k ≤ m, ∀ t ∈ Ico (s k) (s (k + 1)),
      S.output s u k t = 0) :
    ∀ k ≤ m, S.reachable (dwell s) k ≤ S.exitSpace (dwell s) m k ∧
      S.entrySpace (dwell s) k ≤ S.unobservable (dwell s) (m - k) k := by
  intro k
  induction k with
  | zero => exact fun hk => ⟨(zero_output hs h hk).2, bot_le⟩
  | succ k ih =>
    intro hk
    have hZ : S.entrySpace (dwell s) (k + 1) ≤ S.unobservable (dwell s) (m - (k + 1)) (k + 1) := by
      have := (ih (by omega)).1
      rw [exitSpace_of_lt S _ (by omega)] at this
      exact Submodule.map_le_iff_le_comap.2 this
    refine ⟨sup_le (zero_output hs h hk).2 ?_, hZ⟩
    rw [Submodule.map_le_iff_le_comap]
    exact fun x hx => ((mem_unobservable S _ hk x).1 (hZ hx)).2

end ZeroOutput

/-! ### Maps between systems and the difference of two systems -/

section Maps

variable {S S'} {f : ∀ k, X k →L[ℝ] X' k}

omit [∀ k, FiniteDimensional ℝ (X k)] [∀ k, FiniteDimensional ℝ (X' k)] in
theorem map_localReach (hA : ∀ k x, f k (S.A k x) = S'.A k (f k x))
    (hB : ∀ k w, f k (S.B k w) = S'.B k w) (k : ℕ) :
    (S.localReach k).map (f k).toLinearMap = S'.localReach k := by
  rw [localReach, localReach, map_reach _ (hA k)]
  congr 1
  rw [← LinearMap.range_comp]
  congr 1
  ext w
  exact hB k w

theorem map_exp (hA : ∀ k x, f k (S.A k x) = S'.A k (f k x)) (k : ℕ) (t : ℝ) (x : X k) :
    f k (exp (t • S.A k) x) = exp (t • S'.A k) (f k x) := by
  have := exp_mem_rel (a := S.A k) (a' := S'.A k)
    (Γ := LinearMap.graph (f k).toLinearMap) (x := x) (y := f k x) (by
      rintro x y h
      have h' : y = f k x := h
      change S'.A k y = f k (S.A k x)
      rw [h', hA]) t rfl
  exact Eq.symm this

theorem map_reachable (hA : ∀ k x, f k (S.A k x) = S'.A k (f k x))
    (hB : ∀ k w, f k (S.B k w) = S'.B k w) (hJ : ∀ k x, f (k + 1) (S.J k x) = S'.J k (f k x))
    (τ : ℕ → ℝ) (k : ℕ) :
    (S.reachable τ k).map (f k).toLinearMap = S'.reachable τ k ∧
    (S.entrySpace τ k).map (f k).toLinearMap = S'.entrySpace τ k := by
  induction k with
  | zero => exact ⟨map_localReach hA hB 0, Submodule.map_bot _⟩
  | succ k ih =>
    have hZ : (S.entrySpace τ (k + 1)).map (f (k + 1)).toLinearMap = S'.entrySpace τ (k + 1) := by
      rw [entrySpace, entrySpace, ← ih.1, ← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
      ext x
      exact hJ k x
    refine ⟨?_, hZ⟩
    change (S.localReach (k + 1) ⊔ (S.entrySpace τ (k + 1)).map _).map _ =
      S'.localReach (k + 1) ⊔ (S'.entrySpace τ (k + 1)).map _
    rw [Submodule.map_sup, map_localReach hA hB, ← hZ, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 2
    ext x
    exact map_exp hA (k + 1) _ x

end Maps

/-- The difference of two systems: the pair of states, the difference of the outputs. -/
def diff : Switched (fun k => X k × X' k) V Y where
  A k := (S.A k).prodMap (S'.A k)
  B k := (S.B k).prod (S'.B k)
  C k := (S.C k).comp (ContinuousLinearMap.fst ℝ (X k) (X' k)) -
    (S'.C k).comp (ContinuousLinearMap.snd ℝ (X k) (X' k))
  J k := (S.J k).prodMap (S'.J k)

theorem diff_flow (k : ℕ) (α t : ℝ) (x : X k) (y : X' k) {u : ℝ → V} (hu : LocallyIntegrable u) :
    (S.diff S').flow k α t (x, y) u = (S.flow k α t x u, S'.flow k α t y u) := by
  have h1 := flow_rel (S.diff S') S (k := k)
    (Γ := LinearMap.graph (LinearMap.fst ℝ (X k) (X' k)))
    (fun z x h => by
      have h' : x = z.1 := h
      subst h'
      rfl) (fun w => rfl) hu α t (x := (x, y)) (y := x) rfl
  have h2 := flow_rel (S.diff S') S' (k := k)
    (Γ := LinearMap.graph (LinearMap.snd ℝ (X k) (X' k)))
    (fun z x h => by
      have h' : x = z.2 := h
      subst h'
      rfl) (fun w => rfl) hu α t (x := (x, y)) (y := y) rfl
  exact Prod.ext (Eq.symm h1) (Eq.symm h2)

theorem diff_entry (s : ℕ → ℝ) {u : ℝ → V} (hu : LocallyIntegrable u) :
    ∀ k, (S.diff S').entry s u k = (S.entry s u k, S'.entry s u k)
  | 0 => rfl
  | k + 1 => by
    rw [entry, diff_entry s hu k, diff_flow S S' _ _ _ _ _ hu]
    rfl

theorem diff_output {m : ℕ} {s : ℕ → ℝ} (h : SameIO m s S S') (u : ℝ → V)
    (hu : LocallyIntegrable u) (k : ℕ) (hk : k ≤ m) (t : ℝ) (ht : t ∈ Ico (s k) (s (k + 1))) :
    (S.diff S').output s u k t = 0 := by
  rw [output, diff_entry S S' s hu, diff_flow S S' _ _ _ _ _ hu]
  exact sub_eq_zero.2 (h u hu k hk t ht)

end Switched

end SwitchedMinimal
