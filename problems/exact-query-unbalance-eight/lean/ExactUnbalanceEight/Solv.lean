import ExactUnbalanceEight.Statement

/-! # Gram kernels and solvable kernels -/

set_option autoImplicit false

namespace ExactUnbalanceEight

variable {X ι : Type} [Fintype ι]

/-- A kernel that is the Gram kernel of finitely many real coordinates. -/
def IsGram (K : X → X → ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (v : X → W → ℝ), ∀ x y, K x y = ∑ w, v x w * v y w

theorem isGram_zero : IsGram (fun _ _ : X => (0 : ℝ)) :=
  ⟨Empty, inferInstance, fun _ w => w.elim, fun _ _ => by simp⟩

theorem isGram_rank_one (u : X → ℝ) : IsGram fun x y => u x * u y :=
  ⟨Unit, inferInstance, fun x _ => u x, fun x y => by simp⟩

theorem IsGram.add {K L : X → X → ℝ} (hK : IsGram K) (hL : IsGram L) :
    IsGram fun x y => K x y + L x y := by
  obtain ⟨V, _, v, hv⟩ := hK
  obtain ⟨W, _, w, hw⟩ := hL
  refine ⟨V ⊕ W, inferInstance, fun x => Sum.elim (v x) (w x), fun x y => ?_⟩
  simp [Fintype.sum_sum_type, hv, hw]

theorem IsGram.congr {K : X → X → ℝ} (hK : IsGram K) (h : X → ℝ) :
    IsGram fun x y => h x * h y * K x y := by
  obtain ⟨V, _, v, hv⟩ := hK
  refine ⟨V, inferInstance, fun x i => h x * v x i, fun x y => ?_⟩
  beta_reduce
  rw [hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem IsGram.smul {K : X → X → ℝ} (hK : IsGram K) {c : ℝ} (hc : 0 ≤ c) :
    IsGram fun x y => c * K x y := by
  have := hK.congr fun _ => Real.sqrt c
  simpa [Real.mul_self_sqrt hc] using this

theorem isGram_sum {α : Type*} (s : Finset α) (K : α → X → X → ℝ)
    (h : ∀ a ∈ s, IsGram (K a)) : IsGram fun x y => ∑ a ∈ s, K a x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGram_zero
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using h1

/-- The sign of an index of the query register. -/
def sgn (χ : X → ι → ℝ) (x : X) : Option ι → ℝ
  | none => 1
  | some i => χ x i

/-- `Solv χ f T K`: from a state with the Gram kernel `K` the function `f` can be decided with `T`
queries. -/
def Solv (χ : X → ι → ℝ) (f : X → Bool) : ℕ → (X → X → ℝ) → Prop
  | 0, K => IsGram K ∧ ∀ x y, f x ≠ f y → K x y = 0
  | T + 1, K => ∃ M : Option ι → X → X → ℝ, (∀ i, IsGram (M i)) ∧
      (∀ x y, K x y = ∑ i, M i x y) ∧
        Solv χ f T fun x y => ∑ i, sgn χ x i * sgn χ y i * M i x y

variable {χ : X → ι → ℝ} {f : X → Bool}

theorem Solv.isGram : ∀ {T : ℕ} {K : X → X → ℝ}, Solv χ f T K → IsGram K
  | 0, _, h => h.1
  | _ + 1, K, ⟨M, hM, hK, _⟩ => by
    have := isGram_sum Finset.univ M fun i _ => hM i
    rwa [show K = fun x y => ∑ i, M i x y from funext fun x => funext fun y => hK x y]

theorem Solv.of_eq {T : ℕ} {K L : X → X → ℝ} (h : Solv χ f T K) (hKL : ∀ x y, L x y = K x y) :
    Solv χ f T L := by
  rwa [show L = K from funext fun x => funext fun y => hKL x y]

theorem Solv.add : ∀ {T : ℕ} {K L : X → X → ℝ}, Solv χ f T K → Solv χ f T L →
    Solv χ f T fun x y => K x y + L x y
  | 0, K, L, hK, hL => ⟨hK.1.add hL.1, fun x y hxy => by
      change K x y + L x y = 0
      rw [hK.2 x y hxy, hL.2 x y hxy, add_zero]⟩
  | T + 1, K, L, ⟨M, hM, hK, hT⟩, ⟨N, hN, hL, hT'⟩ => by
    refine ⟨fun i x y => M i x y + N i x y, fun i => (hM i).add (hN i), fun x y => ?_, ?_⟩
    · beta_reduce
      rw [hK, hL, Finset.sum_add_distrib]
    · refine (hT.add hT').of_eq fun x y => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem Solv.congr : ∀ {T : ℕ} {K : X → X → ℝ}, Solv χ f T K → ∀ h : X → ℝ,
    Solv χ f T fun x y => h x * h y * K x y
  | 0, K, hK, h => ⟨hK.1.congr h, fun x y hxy => by
      change h x * h y * K x y = 0
      rw [hK.2 x y hxy, mul_zero]⟩
  | T + 1, K, ⟨M, hM, hK, hT⟩, h => by
    refine ⟨fun i x y => h x * h y * M i x y, fun i => (hM i).congr h, fun x y => ?_, ?_⟩
    · beta_reduce
      rw [hK, Finset.mul_sum]
    · refine (hT.congr h).of_eq fun x y => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem Solv.smul {T : ℕ} {K : X → X → ℝ} (hK : Solv χ f T K) {c : ℝ} (hc : 0 ≤ c) :
    Solv χ f T fun x y => c * K x y :=
  (hK.congr fun _ => Real.sqrt c).of_eq fun x y => by rw [Real.mul_self_sqrt hc]

/-- A query of the index `0` changes nothing. -/
theorem Solv.succ {T : ℕ} {K : X → X → ℝ} (hK : Solv χ f T K) : Solv χ f (T + 1) K := by
  refine ⟨fun i x y => if i = none then K x y else 0, fun i => ?_, fun x y => ?_, ?_⟩
  · by_cases hi : i = none
    · simpa [hi] using hK.isGram
    · simpa [hi] using isGram_zero
  · simp
  · refine hK.of_eq fun x y => ?_
    rw [Fintype.sum_option]
    simp [sgn]

theorem Solv.mono {T T' : ℕ} (h : T ≤ T') {K : X → X → ℝ} (hK : Solv χ f T K) :
    Solv χ f T' K := by
  induction T', h using Nat.le_induction with
  | base => exact hK
  | succ T' _ ih => exact ih.succ

theorem solv_zero (T : ℕ) : Solv χ f T fun _ _ => 0 :=
  Solv.mono (Nat.zero_le T) (T := 0) ⟨isGram_zero, fun _ _ _ => rfl⟩

theorem solv_sum {α : Type*} (s : Finset α) (T : ℕ) (K : α → X → X → ℝ)
    (h : ∀ a ∈ s, Solv χ f T (K a)) : Solv χ f T fun x y => ∑ a ∈ s, K a x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using solv_zero T
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using h1

/-- Change of the set of variables: variables that are constant are folded into the index `0`. -/
theorem Solv.fold {κ : Type} [Fintype κ] {χ' : X → κ → ℝ} (π : Option ι → Option κ)
    (hπ : ∀ x y i, sgn χ x i * sgn χ y i = sgn χ' x (π i) * sgn χ' y (π i)) :
    ∀ {T : ℕ} {K : X → X → ℝ}, Solv χ f T K → Solv χ' f T K
  | 0, _, hK => hK
  | T + 1, K, ⟨M, hM, hK, hT⟩ => by
    classical
    refine ⟨fun j x y => ∑ i ∈ Finset.univ.filter (fun i => π i = j), M i x y,
      fun j => isGram_sum _ _ fun i _ => hM i, fun x y => ?_, ?_⟩
    · rw [hK, ← Finset.sum_fiberwise Finset.univ π]
    · refine (hT.fold π hπ).of_eq fun x y => ?_
      rw [← Finset.sum_fiberwise Finset.univ π]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hπ, (Finset.mem_filter.1 hi).2]

end ExactUnbalanceEight
