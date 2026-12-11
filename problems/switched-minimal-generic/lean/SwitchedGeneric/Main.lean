import SwitchedGeneric.Upper
import SwitchedGeneric.Uniform
import SwitchedGeneric.Family

/-!
# The dichotomy
-/

set_option autoImplicit false

namespace SwitchedGeneric

open MeasureTheory

namespace Switched

section Congr

variable {X : ℕ → Type*} {V Y : Type*}
  [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)] [∀ k, FiniteDimensional ℝ (X k)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (S : Switched X V Y)

omit [∀ k, FiniteDimensional ℝ (X k)] in
theorem reachable_congr {τ τ' : ℕ → ℝ} : ∀ {k : ℕ}, (∀ j, 1 ≤ j → j ≤ k → τ j = τ' j) →
    S.reachable τ k = S.reachable τ' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [reachable, reachable, h (k + 1) (by omega) le_rfl,
      reachable_congr fun j h1 hj => h j h1 (by omega)]

omit [∀ k, FiniteDimensional ℝ (X k)] in
theorem unobservable_congr_lt {τ τ' : ℕ → ℝ} : ∀ {i k : ℕ},
    (∀ j, k ≤ j → j < k + i → τ j = τ' j) → S.unobservable τ i k = S.unobservable τ' i k
  | 0, _, _ => rfl
  | i + 1, k, h => by
    rw [unobservable, unobservable, h k le_rfl (by omega),
      unobservable_congr_lt (i := i) (k := k + 1) fun j h1 hj => h j (by omega) (by omega)]

omit [∀ k, FiniteDimensional ℝ (X k)] in
theorem entrySpace_congr {τ τ' : ℕ → ℝ} {m k : ℕ} (hk : k ≤ m)
    (h : ∀ j, 1 ≤ j → j < m → τ j = τ' j) : S.entrySpace τ k = S.entrySpace τ' k := by
  cases k with
  | zero => rfl
  | succ k => rw [entrySpace, entrySpace, S.reachable_congr fun j h1 hj => h j h1 (by omega)]

omit [∀ k, FiniteDimensional ℝ (X k)] in
theorem exitSpace_congr {τ τ' : ℕ → ℝ} {m k : ℕ} (h : ∀ j, 1 ≤ j → j < m → τ j = τ' j) :
    S.exitSpace τ m k = S.exitSpace τ' m k := by
  rw [exitSpace, exitSpace]
  split_ifs with hk
  · rw [S.unobservable_congr_lt fun j h1 hj => h j (by omega) (by omega)]
  · rfl

/-- The first mode, for any signal. -/
theorem minDim_first (τ : ℕ → ℝ) (m : ℕ) : S.minDim τ m 0 = Module.finrank ℝ ↥(S.localReach 0) -
    Module.finrank ℝ ↥(S.localReach 0 ⊓ S.localUnobs 0 ⊓ S.silent τ m 0) := by
  have hr : reach (S.A 0) ⊥ = ⊥ := by
    rw [eq_bot_iff]
    refine reach_le.2 fun x hx j => ?_
    rw [(Submodule.mem_bot ℝ).1 hx, map_zero]
    exact zero_mem _
  have hZ : S.entrySpace τ 0 = ⊥ := rfl
  have hle : (S.localReach 0 ⊓ S.localUnobs 0).map
      (NormedSpace.exp (τ 0 • S.A 0)).toLinearMap ≤ S.localReach 0 ⊓ S.localUnobs 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact exp_mem (V := S.localReach 0 ⊓ S.localUnobs 0)
      (fun y hy => ⟨reach_invariant hy.1, unobs_invariant hy.2⟩) _ hx
  rw [minDim, correction, extReach, hZ, hr, sup_bot_eq, bot_sup_eq,
    sup_eq_right.2 (hle.trans le_sup_left)]
  omega

/-- The last mode, for any signal. -/
theorem minDim_last (τ : ℕ → ℝ) (m : ℕ) : S.minDim τ m m = Module.finrank ℝ ↥(S.extReach τ m) -
    Module.finrank ℝ ↥(S.extReach τ m ⊓ S.localUnobs m) := by
  have hN : S.exitSpace τ m m = ⊤ := if_neg (lt_irrefl m)
  have hW : S.silent τ m m = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => mem_unobs.2 fun j => by simp [hN]
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (S.extReach τ m) (S.localUnobs m)
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq (S.localReach m) (S.localUnobs m)
  have e3 := Submodule.finrank_mono (sup_le_sup_right
    (show S.localReach m ≤ S.extReach τ m from le_sup_left) (S.localUnobs m))
  have e4 := Submodule.finrank_mono
    (inf_le_left : S.localReach m ⊓ S.localUnobs m ≤ S.localReach m)
  have e5 := Submodule.finrank_mono
    (inf_le_right : S.extReach τ m ⊓ S.localUnobs m ≤ S.localUnobs m)
  have e6 := Submodule.finrank_mono
    (inf_le_left : S.extReach τ m ⊓ S.localUnobs m ≤ S.extReach τ m)
  rw [minDim, correction, hW, hN, inf_top_eq, sup_top_eq, sup_top_eq]
  omega

/-- The minimal dimensions depend on the dwell times of the modes `1, ..., m - 1` only. -/
theorem minDim_congr {τ τ' : ℕ → ℝ} {m k : ℕ} (hk : k ≤ m)
    (h : ∀ j, 1 ≤ j → j < m → τ j = τ' j) : S.minDim τ m k = S.minDim τ' m k := by
  have hZ := S.entrySpace_congr hk h
  have hN := S.exitSpace_congr (k := k) h
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [minDim_first, minDim_first, silent, silent, hN]
  rcases hk.eq_or_lt with rfl | hlt
  · rw [minDim_last, minDim_last, extReach, extReach, hZ]
  rw [minDim, minDim, correction, correction, extReach, extReach, silent, silent, hZ, hN,
    h k h0 hlt]

end Congr

end Switched

section Profile

variable {p q : ℕ} {n : ℕ → ℕ}

/-- The dimensions of the minimal realizations for one signal. -/
theorem isMinimalProfile_iff {m : ℕ} {s : ℕ → ℝ} (hs : ∀ k ≤ m, s k < s (k + 1))
    (S : System n p q) (d : ℕ → ℕ) :
    IsMinimalProfile m s S d ↔ ∀ k ≤ m, S.minDim (dwell s) m k = d k := by
  have hlow : ∀ (n' : ℕ → ℕ) (S' : System n' p q), SameIO m s S S' →
      ∀ k ≤ m, S.minDim (dwell s) m k ≤ n' k := fun n' S' h k hk => by
    simpa using S.minDim_le S' hs h hk
  have hr : ∀ {i : ℕ}, i ∈ Finset.range (m + 1) → i ≤ m := fun hi =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  obtain ⟨S₀, h₀⟩ := S.exists_realization m s
  constructor
  · rintro ⟨⟨n', S', h, hd⟩, hmin⟩ k hk
    have hle : ∀ i ∈ Finset.range (m + 1), S.minDim (dwell s) m i ≤ d i := fun i hi => by
      rw [← hd i (hr hi)]
      exact hlow n' S' h i (hr hi)
    exact (Finset.sum_eq_sum_iff_of_le hle).1
      (le_antisymm (Finset.sum_le_sum hle) (hmin _ S₀ h₀)) k
      (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))
  · intro hd
    refine ⟨⟨_, S₀, h₀, hd⟩, fun n' S' h => Finset.sum_le_sum fun i hi => ?_⟩
    rw [← hd i (hr hi)]
    exact hlow n' S' h i (hr hi)

theorem minDim_le_uniformDim {m : ℕ} {s : ℕ → ℝ} (hs : ∀ k ≤ m, s k < s (k + 1))
    (S : System n p q) {k : ℕ} (hk : k ≤ m) : S.minDim (dwell s) m k ≤ S.uniformDim m k := by
  obtain ⟨S', h⟩ := S.exists_uniform_realization m
  simpa using S.minDim_le S' hs (h s) hk

/-- The dwell times of the modes `1, ..., m - 1` as functionals of the switching times. -/
noncomputable def switchCoord (m j : ℕ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  if h : 1 ≤ j ∧ j < m then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ⟨j, h.2⟩ -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ⟨j - 1, by omega⟩
  else 0

/-- The minimal dimensions are constant outside the zero set of a nonzero analytic function of the
switching times. -/
theorem exists_generic_profile (m : ℕ) (S : System n p q) :
    ∃ (g : ℕ → ℕ) (f : (Fin m → ℝ) → ℝ), (∀ σ, AnalyticAt ℝ f σ) ∧ (∃ σ, f σ ≠ 0) ∧
      ∀ s : ℕ → ℝ, f (fun j => s (j + 1)) ≠ 0 → ∀ k ≤ m, S.minDim (dwell s) m k = g k := by
  choose g hg using fun k => S.exists_generic_minDim (switchCoord m) m k
  obtain ⟨f, hf, h0, hP⟩ := Generic.forall_finset (Finset.range (m + 1)) fun k _ => hg k
  refine ⟨g, f, hf, h0, fun s hs k hk => ?_⟩
  rw [← hP _ hs k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))]
  refine S.minDim_congr hk fun j h1 hj => ?_
  rw [switchCoord, dif_pos ⟨h1, hj⟩, dwell]
  change _ = s (j + 1) - s (j - 1 + 1)
  rw [Nat.sub_add_cancel h1]

/-- The switching times after the initial time `0` as functions of the dwell times. -/
noncomputable def timesOfDwell (m : ℕ) (j : ℕ) : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ Finset.range (j + 1), if h : i < m + 1 then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) ⟨i, h⟩ else 0

theorem HasDwell.timesOfDwell_eq {m : ℕ} {s : ℕ → ℝ} {τ : Fin (m + 1) → ℝ} (h : HasDwell s τ)
    {j : ℕ} (hj : j < m) : timesOfDwell m j τ = s (j + 1) - s 0 := by
  rw [timesOfDwell, sum_apply, ← Finset.sum_range_sub]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m + 1 := by
    have := Finset.mem_range.1 hi
    omega
  rw [dif_pos hi']
  exact (h ⟨i, hi'⟩).symm

/-- A property that holds whenever an analytic function of the switching times does not vanish holds
for almost all signals, if it does not depend on the initial time. -/
theorem almostAllSignals_of_analytic {m : ℕ} {P : (ℕ → ℝ) → Prop} {f : (Fin m → ℝ) → ℝ}
    (hf : ∀ σ, AnalyticAt ℝ f σ) (h0 : ∃ σ, f σ ≠ 0)
    (hP : ∀ s : ℕ → ℝ, (∀ k ≤ m, s k < s (k + 1)) → ∀ c : ℝ,
      f (fun j => s (j + 1) - c) ≠ 0 → P s) : AlmostAllSignals m P := by
  constructor
  · have hL : ∀ τ, AnalyticAt ℝ (fun (τ : Fin (m + 1) → ℝ) (j : Fin m) => timesOfDwell m j τ) τ :=
      fun τ => analyticAt_pi_iff.2 fun j => (timesOfDwell m j).analyticAt τ
    have hgen : Generic fun τ : Fin (m + 1) → ℝ => f (fun j => timesOfDwell m j τ) ≠ 0 := by
      refine ⟨fun τ => f (fun j => timesOfDwell m j τ),
        fun τ => AnalyticAt.comp (g := f) (hf _) (hL τ), ?_, fun τ hτ => hτ⟩
      obtain ⟨σ, hσ⟩ := h0
      let s : ℕ → ℝ := fun k => if h : 1 ≤ k ∧ k ≤ m then σ ⟨k - 1, by omega⟩ else 0
      refine ⟨fun k => dwell s k, ?_⟩
      have hs : (fun j : Fin m => timesOfDwell m j fun k => dwell s k) = σ := by
        funext j
        rw [HasDwell.timesOfDwell_eq (s := s) (fun _ => rfl) j.2]
        have hj : 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ m := by omega
        simp only [s, dif_pos hj, Nat.add_sub_cancel, Fin.eta]
        simp
      change f (fun j : Fin m => timesOfDwell m j fun k => dwell s k) ≠ 0
      rwa [hs]
    filter_upwards [hgen.ae] with τ hτ s hs hlt
    refine hP s hlt (s 0) ?_
    have : (fun j : Fin m => s (j + 1) - s 0) = fun j : Fin m => timesOfDwell m j τ :=
      funext fun j => (hs.timesOfDwell_eq j.2).symm
    rwa [this]
  · intro t₀ t₁
    filter_upwards [Generic.ae ⟨f, hf, h0, fun _ h => h⟩] with σ hσ s hs hlt
    refine hP s hlt 0 ?_
    have : (fun j : Fin m => s (j + 1) - 0) = σ := funext fun j => by rw [sub_zero, hs.2.1 j]
    rwa [this]

end Profile

theorem main : Statement := by
  intro p q m n S
  obtain ⟨g, f, hf, h0, hg⟩ := exists_generic_profile m S
  have hall : ∀ P : (ℕ → ℝ) → Prop, (∀ s : ℕ → ℝ, (∀ k ≤ m, s k < s (k + 1)) →
      (∀ k ≤ m, S.minDim (dwell s) m k = g k) → P s) → AlmostAllSignals m P := by
    intro P hP
    refine almostAllSignals_of_analytic hf h0 fun s hs c hc => hP s hs fun k hk => ?_
    have hd : dwell (fun j => s j - c) = dwell s := by
      funext j
      simp [dwell]
    rw [← hg (fun j => s j - c) hc k hk, hd]
  refine ⟨⟨g, hall _ fun s hs h => ⟨h, (isMinimalProfile_iff hs S g).2 h⟩⟩, ?_⟩
  by_cases hgu : ∀ k ≤ m, g k = S.uniformDim m k
  · refine Or.inl (hall _ fun s hs h => ?_)
    have he : ∀ k ≤ m, S.minDim (dwell s) m k = S.uniformDim m k := fun k hk =>
      (h k hk).trans (hgu k hk)
    exact ⟨he, (isMinimalProfile_iff hs S _).2 he⟩
  · push Not at hgu
    obtain ⟨k, hk, hne⟩ := hgu
    refine Or.inr (hall _ fun s hs h => ?_)
    have hlt : S.minDim (dwell s) m k < S.uniformDim m k :=
      lt_of_le_of_ne (minDim_le_uniformDim hs S hk) (h k hk ▸ hne)
    exact ⟨⟨k, hk, hlt⟩, fun hmin => hlt.ne ((isMinimalProfile_iff hs S _).1 hmin k hk)⟩

end SwitchedGeneric
