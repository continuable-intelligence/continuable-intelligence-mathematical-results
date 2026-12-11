import ExactUnbalanceSeven.Statement

/-! # The lower bound (Theorem 5 of the source) -/

set_option autoImplicit false

namespace ExactUnbalanceSeven

open Matrix

variable {n : ℕ}

/-- The monomial of a set of variables. -/
def mono (S : Finset (Fin n)) (x : Input n) : ℂ := ∏ i ∈ S, if x i then 1 else 0

/-- Functions of degree at most `t`. -/
def degLE (n t : ℕ) : Submodule ℂ (Input n → ℂ) :=
  Submodule.span ℂ {g | ∃ S : Finset (Fin n), S.card ≤ t ∧ g = mono S}

theorem degLE_mono {t t' : ℕ} (h : t ≤ t') : degLE n t ≤ degLE n t' :=
  Submodule.span_mono fun _ ⟨S, hS, hg⟩ => ⟨S, hS.trans h, hg⟩

theorem const_mem (t : ℕ) (c : ℂ) : (fun _ : Input n => c) ∈ degLE n t := by
  have h : (fun _ : Input n => c) = c • mono ∅ := by
    funext x
    simp [mono]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp, rfl⟩)

theorem mul_bit_mem {t : ℕ} (i : Fin n) {g : Input n → ℂ} (hg : g ∈ degLE n t) :
    (fun x => (if x i then 1 else 0) * g x) ∈ degLE n (t + 1) := by
  refine Submodule.span_induction
    (p := fun g _ => (fun x : Input n => (if x i then 1 else 0) * g x) ∈ degLE n (t + 1))
    ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨S, hS, rfl⟩
    refine Submodule.subset_span ⟨insert i S, (Finset.card_insert_le i S).trans (by omega), ?_⟩
    funext x
    by_cases hi : i ∈ S
    · rw [Finset.insert_eq_of_mem hi]
      by_cases hx : x i
      · simp [hx]
      · have : mono S x = 0 := Finset.prod_eq_zero hi (by simp [hx])
        rw [this, mul_zero]
    · simp [mono, Finset.prod_insert hi]
  · simpa using const_mem (n := n) (t + 1) 0
  · intro a b _ _ ha hb
    have := Submodule.add_mem _ ha hb
    convert this using 1
    funext x
    simp [mul_add]
  · intro c a _ ha
    have := Submodule.smul_mem _ c ha
    convert this using 1
    funext x
    simp [mul_left_comm]

theorem mul_phase_mem {t : ℕ} (i : Option (Fin n)) {g : Input n → ℂ} (hg : g ∈ degLE n t) :
    (fun x => phase x i * g x) ∈ degLE n (t + 1) := by
  cases i with
  | none => simpa [phase] using degLE_mono (Nat.le_succ t) hg
  | some i =>
    have h1 := degLE_mono (Nat.le_succ t) hg
    have h2 := Submodule.smul_mem _ (2 : ℂ) (mul_bit_mem i hg)
    have h3 := Submodule.sub_mem _ h1 h2
    convert h3 using 1
    funext x
    simp only [phase, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split <;> ring

theorem finalState_mem {W : Type} [Fintype W] [DecidableEq W]
    (U : ℕ → Matrix (Option (Fin n) × W) (Option (Fin n) × W) ℂ) (start : Option (Fin n) × W)
    (t : ℕ) : ∀ p, (fun x => finalState U start x t p) ∈ degLE n t := by
  induction t with
  | zero =>
    intro p
    exact const_mem 0 _
  | succ t ih =>
    intro p
    have h : (fun x => finalState U start x (t + 1) p) =
        ∑ q, U (t + 1) p q • fun x => phase x q.1 * finalState U start x t q := by
      funext x
      rw [finalState, Finset.sum_apply]
      rfl
    rw [h]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (mul_phase_mem q.1 (ih q))

theorem phase_ne_zero (x : Input n) (i : Option (Fin n)) : phase x i ≠ 0 := by
  cases i with
  | none => simp [phase]
  | some i =>
    simp only [phase]
    split <;> norm_num

theorem finalState_ne_zero {W : Type} [Fintype W] [DecidableEq W]
    {U : ℕ → Matrix (Option (Fin n) × W) (Option (Fin n) × W) ℂ} (start : Option (Fin n) × W)
    (hU : ∀ t, U t ∈ unitaryGroup (Option (Fin n) × W) ℂ) (x : Input n) (t : ℕ) :
    finalState U start x t ≠ 0 := by
  have hinv : ∀ t v, U t *ᵥ v = 0 → v = 0 := by
    intro t v hv
    have := congrArg (fun u => star (U t) *ᵥ u) hv
    simpa [Matrix.mulVec_mulVec, mem_unitaryGroup_iff'.1 (hU t)] using this
  induction t with
  | zero =>
    intro h
    have := congrFun (hinv 0 _ h) start
    simp at this
  | succ t ih =>
    intro h
    have h1 := hinv (t + 1) _ h
    refine ih (funext fun p => ?_)
    have h2 := congrFun h1 p
    exact (mul_eq_zero.1 h2).resolve_left (phase_ne_zero x p.1)

/-- The alternating sum that kills functions of low degree. -/
theorem alternating (d : ℕ) {s : Finset (Fin n)} {a b : Fin n} (ha : a ∉ insert b s) (hb : b ∉ s)
    (φ : Finset (Fin n) → ℂ)
    (hφa : ∀ B, a ∉ B → φ (insert a B) = φ B) (hφb : ∀ B, b ∉ B → φ (insert b B) = φ B) :
    ∑ B ∈ (insert a (insert b s)).powerset, (-1 : ℂ) ^ B.card * ((B.card : ℂ) - d) * φ B = 0 := by
  rw [Finset.sum_powerset_insert ha, Finset.sum_powerset_insert hb, Finset.sum_powerset_insert hb,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun B hB => ?_
  have hBs := Finset.mem_powerset.1 hB
  have hbB : b ∉ B := fun h => hb (hBs h)
  have haB : a ∉ B := fun h => ha (Finset.mem_insert_of_mem (hBs h))
  have haB' : a ∉ insert b B := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact ha (h ▸ Finset.mem_insert_self b s)
    · exact haB h
  rw [hφa B haB, hφa _ haB', hφb B hbB, Finset.card_insert_of_notMem haB',
    Finset.card_insert_of_notMem hbB, Finset.card_insert_of_notMem haB]
  push_cast
  ring

/-- The general lower bound argument. Inputs `z B` are indexed by subsets `B` of a set `C` of
variables; every monomial of degree less than `|C| - 1` does not see two of the variables. -/
theorem lower_bound {d : ℕ} (hd : 0 < d) {f : Input n → Bool} {T : ℕ} (hT : ComputesExactly f T)
    (C : Finset (Fin n))
    (z : Finset (Fin n) → Input n) (hf0 : f (z ∅) = true)
    (hf : ∀ B ⊆ C, B ≠ ∅ → B.card ≠ d → f (z B) = false)
    (hz : ∀ S : Finset (Fin n), ∀ i, i ∉ S → ∀ B, i ∉ B → mono S (z (insert i B)) = mono S (z B)) :
    C.card - 1 ≤ T := by
  by_contra hlt
  obtain ⟨W, _, _, U, start, out, hU, hout⟩ := hT
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (finalState_ne_zero start hU (z ∅) T)
  have hp' : finalState U start (z ∅) T p ≠ 0 := hp
  have hoT : out p = true := (hout _ _ hp').trans hf0
  let Λ : (Input n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∑ B ∈ C.powerset, (-1 : ℂ) ^ B.card * ((B.card : ℂ) - d) * g (z B)
      map_add' := fun g g' => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun B _ => by rw [Pi.add_apply]; ring
      map_smul' := fun c g => by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by rw [Pi.smul_apply, smul_eq_mul]; ring }
  have hkill : degLE n T ≤ LinearMap.ker Λ := by
    rw [degLE, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    change ∑ B ∈ C.powerset, (-1 : ℂ) ^ B.card * ((B.card : ℂ) - d) * mono S (z B) = 0
    have hcard : 1 < (C \ S).card := by
      have := Finset.le_card_sdiff S C
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    rw [Finset.mem_sdiff] at ha hb
    have hC : C = insert a (insert b ((C.erase a).erase b)) := by
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hb.1⟩), Finset.insert_erase ha.1]
    rw [hC]
    refine alternating d ?_ ?_ (fun B => mono S (z B)) (hz S a ha.2) (hz S b hb.2)
    · intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hab h
      · simp at h
    · simp
  have hmem := hkill (finalState_mem U start T p)
  have hsum : ∑ B ∈ C.powerset, (-1 : ℂ) ^ B.card * ((B.card : ℂ) - d) *
      finalState U start (z B) T p = 0 := hmem
  rw [Finset.sum_eq_single ∅] at hsum
  · rcases mul_eq_zero.1 hsum with h | h
    · rw [Finset.card_empty, pow_zero, one_mul, Nat.cast_zero, zero_sub, neg_eq_zero] at h
      exact absurd h (Nat.cast_ne_zero.2 (by omega))
    · exact hp' h
  · intro B hB hB0
    have hBC := Finset.mem_powerset.1 hB
    by_cases h4 : B.card = d
    · rw [h4]
      ring
    · have hfB := hf B hBC hB0 h4
      have : finalState U start (z B) T p = 0 := by
        by_contra h
        have := hout _ _ h
        rw [hoT, hfB] at this
        exact absurd this (by decide)
      rw [this, mul_zero]
  · intro h
    exact absurd (Finset.empty_mem_powerset C) h

theorem weight_indicator (S : Finset (Fin n)) : weight (fun i => decide (i ∈ S)) = S.card := by
  unfold weight
  congr 1
  ext i
  simp

/-- The lower bound `n - k - 1`. -/
theorem lower_left {d k T : ℕ} (hd : 0 < d) (hk : k + d ≤ n)
    (hT : ComputesExactly (exactFn n k (k + d)) T) :
    n - k - 1 ≤ T := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := k) (by simp; omega)
  have hC : Aᶜ.card = n - k := by rw [Finset.card_compl, hA, Fintype.card_fin]
  have hw : ∀ B ⊆ Aᶜ, weight (fun i => decide (i ∈ A ∪ B)) = k + B.card := by
    intro B hB
    rw [weight_indicator, Finset.card_union_of_disjoint, hA]
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_compl.1 (hB hi')) hi
  have := lower_bound hd hT Aᶜ (fun B i => decide (i ∈ A ∪ B)) (by
      have := hw ∅ (Finset.empty_subset _)
      unfold exactFn
      rw [this]
      simp) (by
      intro B hB hB0 h4
      unfold exactFn
      rw [hw B hB]
      have : B.card ≠ 0 := fun h => hB0 (Finset.card_eq_zero.1 h)
      rw [decide_eq_false_iff_not]
      omega) (by
      intro S i hi B _
      refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ i := fun h => hi (h ▸ hj)
      simp [this])
  rwa [hC] at this

/-- The lower bound `k + d - 1`. -/
theorem lower_right {d k T : ℕ} (hd : 0 < d) (hk : k + d ≤ n)
    (hT : ComputesExactly (exactFn n k (k + d)) T) :
    k + d - 1 ≤ T := by
  obtain ⟨L, -, hL⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := k + d) (by simp; omega)
  have hw : ∀ B ⊆ L, weight (fun i => decide (i ∈ L \ B)) = k + d - B.card := by
    intro B hB
    rw [weight_indicator, Finset.card_sdiff_of_subset hB, hL]
  have := lower_bound hd hT L (fun B i => decide (i ∈ L \ B)) (by
      have := hw ∅ (Finset.empty_subset _)
      unfold exactFn
      rw [this]
      simp) (by
      intro B hB hB0 h4
      unfold exactFn
      rw [hw B hB]
      have h1 : B.card ≠ 0 := fun h => hB0 (Finset.card_eq_zero.1 h)
      have h2 : B.card ≤ k + d := hL ▸ Finset.card_le_card hB
      rw [decide_eq_false_iff_not]
      omega) (by
      intro S i hi B _
      refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ i := fun h => hi (h ▸ hj)
      simp [this])
  omega

end ExactUnbalanceSeven
