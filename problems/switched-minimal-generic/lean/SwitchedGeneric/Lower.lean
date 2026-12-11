import SwitchedGeneric.Algebra
import SwitchedGeneric.Dynamics

/-!
# The lower bound for a fixed signal
-/

set_option autoImplicit false

namespace SwitchedGeneric

open MeasureTheory Set NormedSpace

namespace Switched

variable {X X' : ℕ → Type*} {V Y : Type*}
  [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)] [∀ k, FiniteDimensional ℝ (X k)]
  [∀ k, NormedAddCommGroup (X' k)] [∀ k, NormedSpace ℝ (X' k)] [∀ k, FiniteDimensional ℝ (X' k)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (S : Switched X V Y) (S' : Switched X' V Y)

/-! ### Unobservable pairs -/

section Pairs

omit [∀ k, FiniteDimensional ℝ (X k)] [∀ k, FiniteDimensional ℝ (X' k)] in
theorem diff_pow (k j : ℕ) (x : X k) (y : X' k) :
    ((S.diff S').A k ^ j) (x, y) = ((S.A k ^ j) x, (S'.A k ^ j) y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, ih]
    rfl

theorem diff_exp (k : ℕ) (t : ℝ) (x : X k) (y : X' k) :
    exp (t • (S.diff S').A k) (x, y) = (exp (t • S.A k) x, exp (t • S'.A k) y) :=
  Prod.ext
    (map_exp (S := S.diff S') (S' := S) (f := fun k => ContinuousLinearMap.fst ℝ (X k) (X' k))
      (fun _ _ => rfl) k t (x, y))
    (map_exp (S := S.diff S') (S' := S') (f := fun k => ContinuousLinearMap.snd ℝ (X k) (X' k))
      (fun _ _ => rfl) k t (x, y))

variable {S S'}

omit [∀ k, FiniteDimensional ℝ (X k)] [∀ k, FiniteDimensional ℝ (X' k)] in
theorem mem_localUnobs_iff {k : ℕ} {x : X k} {y : X' k}
    (h : (x, y) ∈ (S.diff S').localUnobs k) : x ∈ S.localUnobs k ↔ y ∈ S'.localUnobs k := by
  have hj : ∀ j : ℕ, S.C k ((S.A k ^ j) x) = S'.C k ((S'.A k ^ j) y) := fun j => by
    have := mem_unobs.1 h j
    rw [diff_pow] at this
    exact sub_eq_zero.1 this
  rw [localUnobs, localUnobs, mem_unobs, mem_unobs]
  refine forall_congr' fun j => ?_
  change S.C k _ = 0 ↔ S'.C k _ = 0
  rw [hj]

theorem mem_unobservable_iff {τ : ℕ → ℝ} : ∀ {i k : ℕ} {x : X k} {y : X' k},
    (x, y) ∈ (S.diff S').unobservable τ i k →
      (x ∈ S.unobservable τ i k ↔ y ∈ S'.unobservable τ i k)
  | 0, _, _, _, h => mem_localUnobs_iff h
  | i + 1, k, x, y, h => by
    have h1 := mem_localUnobs_iff h.1
    have h2 : (exp (τ k • (S.diff S').A k) (x, y)) ∈
      ((S.diff S').unobservable τ i (k + 1)).comap ((S.diff S').J k).toLinearMap := h.2
    rw [diff_exp] at h2
    have h3 := mem_unobservable_iff (i := i) (x := S.J k (exp (τ k • S.A k) x))
      (y := S'.J k (exp (τ k • S'.A k) y)) h2
    exact and_congr h1 h3

theorem mem_exitSpace_iff {τ : ℕ → ℝ} {m k : ℕ} {x : X k} {y : X' k}
    (h : (x, y) ∈ (S.diff S').exitSpace τ m k) :
    x ∈ S.exitSpace τ m k ↔ y ∈ S'.exitSpace τ m k := by
  by_cases hk : k < m
  · rw [exitSpace_of_lt _ _ hk] at h ⊢
    rw [exitSpace_of_lt _ _ hk]
    exact mem_unobservable_iff (x := S.J k x) (y := S'.J k y) h
  · simp [exitSpace, hk]

variable (S S')

omit [∀ k, FiniteDimensional ℝ (X k)] [∀ k, FiniteDimensional ℝ (X' k)] in
theorem map_fst_localReach (k : ℕ) :
    ((S.diff S').localReach k).map (LinearMap.fst ℝ (X k) (X' k)) = S.localReach k :=
  map_localReach (S := S.diff S') (S' := S)
    (f := fun k => ContinuousLinearMap.fst ℝ (X k) (X' k)) (fun _ _ => rfl) (fun _ _ => rfl) k

omit [∀ k, FiniteDimensional ℝ (X k)] [∀ k, FiniteDimensional ℝ (X' k)] in
theorem map_snd_localReach (k : ℕ) :
    ((S.diff S').localReach k).map (LinearMap.snd ℝ (X k) (X' k)) = S'.localReach k :=
  map_localReach (S := S.diff S') (S' := S')
    (f := fun k => ContinuousLinearMap.snd ℝ (X k) (X' k)) (fun _ _ => rfl) (fun _ _ => rfl) k

theorem map_fst_entrySpace (τ : ℕ → ℝ) (k : ℕ) :
    ((S.diff S').entrySpace τ k).map (LinearMap.fst ℝ (X k) (X' k)) = S.entrySpace τ k :=
  (map_reachable (S := S.diff S') (S' := S)
    (f := fun k => ContinuousLinearMap.fst ℝ (X k) (X' k)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) τ k).2

theorem map_fst_extReach (τ : ℕ → ℝ) (k : ℕ) :
    ((S.diff S').extReach τ k).map (LinearMap.fst ℝ (X k) (X' k)) = S.extReach τ k := by
  have h := map_reach (a := (S.diff S').A k) (b := S.A k) (ContinuousLinearMap.fst ℝ (X k) (X' k))
    (fun _ => rfl) ((S.diff S').entrySpace τ k)
  rw [extReach, extReach, Submodule.map_sup, map_fst_localReach, ← map_fst_entrySpace S S' τ k]
  exact congrArg _ h

end Pairs

/-- The lower bound, from the inclusions for the difference of two systems. -/
theorem minDim_le_of_diff (τ : ℕ → ℝ) (m k : ℕ)
    (h1 : (S.diff S').localReach k ≤ (S.diff S').localUnobs k)
    (h2 : (S.diff S').localReach k ≤ (S.diff S').exitSpace τ m k)
    (h3 : (S.diff S').entrySpace τ k ≤ (S.diff S').localUnobs k)
    (h4 : ∀ z ∈ (S.diff S').entrySpace τ k,
      exp (τ k • (S.diff S').A k) z ∈ (S.diff S').exitSpace τ m k) :
    S.minDim τ m k ≤ Module.finrank ℝ (X' k) := by
  set Re := (S.diff S').localReach k with hRe
  set Ze := (S.diff S').entrySpace τ k with hZe
  set Pe := (S.diff S').extReach τ k with hPe
  have hRi : ∀ z ∈ Re, (S.diff S').A k z ∈ Re := fun z hz => reach_invariant hz
  have hPU : Pe ≤ (S.diff S').localUnobs k :=
    sup_le h1 (reach_le_of_invariant h3 fun z hz => unobs_invariant hz)
  have hRP : Re ≤ Pe := le_sup_left
  have liftR : ∀ y ∈ S'.localReach k, ∃ r, (r, y) ∈ Re := fun y hy => by
    rw [← map_snd_localReach S S'] at hy
    obtain ⟨⟨r, y'⟩, hr, rfl⟩ := hy
    exact ⟨r, hr⟩
  have hRfst : ∀ r y, (r, y) ∈ Re → r ∈ S.localReach k := fun r y h => by
    rw [← map_fst_localReach S S']
    exact ⟨_, h, rfl⟩
  have hRW : ∀ x y, (x, y) ∈ Re → (x ∈ S.silent τ m k ↔ y ∈ S'.silent τ m k) := by
    intro x y hxy
    rw [silent, silent, mem_unobs, mem_unobs]
    refine forall_congr' fun j => mem_exitSpace_iff ?_
    rw [← diff_pow]
    exact h2 (pow_mem_of_invariant hRi j _ hxy)
  -- (b)
  have cb := finrank_count (G := Pe) (N := S.localReach k ⊔ S.localUnobs k)
    (N' := S'.localReach k ⊔ S'.localUnobs k) (by
      intro x y hxy hy
      obtain ⟨r', hr', u', hu', rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨r, hr⟩ := liftR r' hr'
      have hm : (x - r, u') ∈ (S.diff S').localUnobs k := by
        have := hPU (Pe.sub_mem hxy (hRP hr))
        simpa using this
      have hxr := (mem_localUnobs_iff hm).2 hu'
      have : x = r + (x - r) := by abel
      rw [this]
      exact add_mem (Submodule.mem_sup_left (hRfst _ _ hr)) (Submodule.mem_sup_right hxr))
  have cb2 := Submodule.finrank_le (Pe.map (LinearMap.snd ℝ (X k) (X' k)) ⊔
    (S'.localReach k ⊔ S'.localUnobs k))
  rw [map_fst_extReach] at cb
  have eb : S.extReach τ k ⊔ (S.localReach k ⊔ S.localUnobs k) =
      S.extReach τ k ⊔ S.localUnobs k := by
    rw [← sup_assoc, sup_eq_left.2 (show S.localReach k ≤ S.extReach τ k from le_sup_left)]
  rw [eb] at cb
  -- (c)
  have cc := finrank_count (G := Re) (N := S.localReach k ⊓ S.localUnobs k ⊓ S.silent τ m k)
    (N' := ⊥) (by
      intro x y hxy hy
      have hy0 : y = 0 := hy
      subst hy0
      exact ⟨⟨hRfst _ _ hxy, (mem_localUnobs_iff (h1 hxy)).2 (zero_mem _)⟩,
        (hRW _ _ hxy).2 (zero_mem _)⟩)
  rw [map_fst_localReach, map_snd_localReach, sup_bot_eq, finrank_bot,
    sup_eq_left.2 (inf_le_left.trans inf_le_left :
      S.localReach k ⊓ S.localUnobs k ⊓ S.silent τ m k ≤ S.localReach k)] at cc
  -- (d)
  have cd := finrank_count
    (G := ((Ze ⊔ Re) ⊓ (S.localUnobs k).comap (LinearMap.fst ℝ (X k) (X' k))).map
      (exp (τ k • (S.diff S').A k)).toLinearMap)
    (N := S.localReach k ⊓ S.localUnobs k ⊔ S.exitSpace τ m k)
    (N' := S'.localReach k ⊓ S'.localUnobs k) (by
      rintro x y ⟨⟨ν, ν'⟩, ⟨hν, hνU⟩, hxy⟩ hy
      change exp (τ k • (S.diff S').A k) (ν, ν') = (x, y) at hxy
      have hexit : (x, y) ∈ (S.diff S').exitSpace τ m k := by
        rw [← hxy]
        obtain ⟨z, hz, r, hr, hzr⟩ := Submodule.mem_sup.1 hν
        rw [← hzr, map_add]
        exact add_mem (h4 z hz) (h2 (exp_mem hRi _ hr))
      obtain ⟨r, hr⟩ := liftR y hy.1
      have hrU : r ∈ S.localUnobs k := (mem_localUnobs_iff (h1 hr)).2 hy.2
      have hm : (x - r, (0 : X' k)) ∈ (S.diff S').exitSpace τ m k := by
        have := sub_mem hexit (h2 hr)
        simpa using this
      have hxr := (mem_exitSpace_iff hm).2 (zero_mem _)
      have : x = r + (x - r) := by abel
      rw [this]
      exact add_mem (Submodule.mem_sup_left ⟨hRfst _ _ hr, hrU⟩) (Submodule.mem_sup_right hxr))
  have ed1 : ((S.entrySpace τ k ⊔ S.localReach k) ⊓ S.localUnobs k).map
        (exp (τ k • S.A k)).toLinearMap ≤
      (((Ze ⊔ Re) ⊓ (S.localUnobs k).comap (LinearMap.fst ℝ (X k) (X' k))).map
        (exp (τ k • (S.diff S').A k)).toLinearMap).map (LinearMap.fst ℝ (X k) (X' k)) := by
    rintro _ ⟨ν, ⟨hν, hνU⟩, rfl⟩
    rw [← map_fst_entrySpace S S', ← map_fst_localReach S S', ← Submodule.map_sup] at hν
    obtain ⟨⟨ν, ν'⟩, hνe, rfl⟩ := hν
    refine ⟨_, ⟨(ν, ν'), ⟨hνe, hνU⟩, rfl⟩, ?_⟩
    change (exp (τ k • (S.diff S').A k) (ν, ν')).1 = _
    rw [diff_exp]
    rfl
  have ed4 := Submodule.finrank_mono (sup_le_sup_right ed1
    (S.localReach k ⊓ S.localUnobs k ⊔ S.exitSpace τ m k))
  have ed2 : (((Ze ⊔ Re) ⊓ (S.localUnobs k).comap (LinearMap.fst ℝ (X k) (X' k))).map
      (exp (τ k • (S.diff S').A k)).toLinearMap).map (LinearMap.snd ℝ (X k) (X' k)) ⊔
      S'.localReach k ⊓ S'.localUnobs k ≤ S'.localUnobs k := by
    refine sup_le ?_ inf_le_right
    rintro _ ⟨_, ⟨⟨ν, ν'⟩, ⟨hν, hνU⟩, rfl⟩, rfl⟩
    have hνe : (ν, ν') ∈ (S.diff S').localUnobs k := (sup_le h3 h1) hν
    have hν' := (mem_localUnobs_iff hνe).1 hνU
    change (exp (τ k • (S.diff S').A k) (ν, ν')).2 ∈ _
    rw [diff_exp]
    exact exp_mem (fun x hx => unobs_invariant hx) _ hν'
  have ed3 := Submodule.finrank_mono ed2
  -- the sum
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (S'.localReach k) (S'.localUnobs k)
  have e2 := Submodule.finrank_mono (sup_le_sup_right
    (show S.localReach k ≤ S.extReach τ k from le_sup_left) (S.localUnobs k))
  have e3 := Submodule.finrank_mono
    (inf_le_right : S'.localReach k ⊓ S'.localUnobs k ≤ S'.localUnobs k)
  rw [minDim, correction]
  omega

/-- The lower bound for a fixed signal. -/
theorem minDim_le {m : ℕ} {s : ℕ → ℝ} (hs : ∀ k ≤ m, s k < s (k + 1)) (h : SameIO m s S S')
    {k : ℕ} (hk : k ≤ m) : S.minDim (dwell s) m k ≤ Module.finrank ℝ (X' k) := by
  have h0 := diff_output S S' h
  have hR := zero_output hs h0 hk
  have hZ := (entrySpace_le hs h0 k hk).2
  exact minDim_le_of_diff S S' _ m k hR.1 hR.2
    (fun z hz => ((mem_unobservable _ _ hk z).1 (hZ hz)).1)
    (fun z hz => ((mem_unobservable _ _ hk z).1 (hZ hz)).2)

end Switched

end SwitchedGeneric
