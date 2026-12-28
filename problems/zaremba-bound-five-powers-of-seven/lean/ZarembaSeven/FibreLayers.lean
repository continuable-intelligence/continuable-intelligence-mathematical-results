import ZarembaSeven.ProjectiveReduction

set_option autoImplicit false

namespace ZarembaSeven

open Finset

/-! Lifts and new functions under the reduction, and the level law at every level from the layers.

The square of the sum of a list is its length times the sum of the squares minus half the sum of
the squared differences of all ordered pairs (`list_pair_sq`); so the walk of `r` injective maps
multiplies the `ℓ²` norm by at most `r` (`sum_walk_sq_le`).

For a map `r : X → Y` of finite sets and maps `σ i` on `X`, `τ i` on `Y` with
`r (σ i x) = τ i (r x)`, the walk takes the lift `g ∘ r` to the lift of the walk of `g`
(`walk_iterate_comp`) and keeps the functions of sum zero on every fibre (`fibreZero_iterate`);
the two kinds are orthogonal (`sum_mul_fibreZero`). When every fibre has `c` points
(`UniformFibre`), every function is the lift of its fibre means plus a function of sum zero on every
fibre, and the squares add (`sq_sum_split`): a bound on the functions of sum zero below and a bound
on the functions of sum zero on every fibre give the same bound on the functions of sum zero above
(`layer_bound`).

For the loop maps on `P¹(ℤ / 7 ^ a)` with the reduction (`redP_mobP_mat`, `sum_redP`) this gives:
the bound at level one and on every layer gives the bound at every level (`zeroSumGap_of_fibreGap`),
the twisted sum over the loop words at every level (`twisted_sum_sq_of_gap`) and the count of loop
words with `7 ^ a ∣ den` with one rate for all levels (`cusp_count_of_gap`). -/

section Lists

theorem list_sum_quad (l : List ℝ) (α β γ : ℝ) :
    (l.map fun t => α * t ^ 2 + β * t + γ).sum =
      α * (l.map fun t => t ^ 2).sum + β * l.sum + γ * l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

/-- The sum of the squared differences of all ordered pairs of a list. -/
theorem list_pair_sq (l : List ℝ) :
    (l.map fun s => (l.map fun t => (s - t) ^ 2).sum).sum =
      2 * l.length * (l.map fun t => t ^ 2).sum - 2 * l.sum ^ 2 := by
  have inner : ∀ s, (l.map fun t => (s - t) ^ 2).sum =
      (l.length : ℝ) * s ^ 2 + (-2 * l.sum) * s + (l.map fun t => t ^ 2).sum := by
    intro s
    have e : (fun t => (s - t) ^ 2) = fun t => 1 * t ^ 2 + (-2 * s) * t + s ^ 2 := by
      funext t
      ring
    rw [e, list_sum_quad]
    ring
  simp only [inner]
  rw [list_sum_quad]
  ring

/-- The square of the sum of a list is at most its length times the sum of the squares. -/
theorem list_sum_sq_le (l : List ℝ) : l.sum ^ 2 ≤ l.length * (l.map fun t => t ^ 2).sum := by
  have h := list_pair_sq l
  have h0 : 0 ≤ (l.map fun s => (l.map fun t => (s - t) ^ 2).sum).sum :=
    List.sum_nonneg fun z hz => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hz
      exact List.sum_nonneg fun w hw => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hw
        positivity
  linarith

end Lists

section Walk

theorem walk_iterate_add {X : Type} (σs : List (X → X)) (F G : X → ℝ) (n : ℕ) :
    (walk σs)^[n] (fun x => F x + G x) = fun x => (walk σs)^[n] F x + (walk σs)^[n] G x := by
  funext x
  simp only [walk_iterate, List.sum_map_add]

/-- The walk of `r` injective maps multiplies the `ℓ²` norm by at most `r`. -/
theorem sum_walk_sq_le {X : Type} [Fintype X] (σs : List (X → X))
    (hσ : ∀ σ ∈ σs, Function.Injective σ)
    (F : X → ℝ) : ∑ x, walk σs F x ^ 2 ≤ (σs.length : ℝ) ^ 2 * ∑ x, F x ^ 2 := by
  have h1 : ∀ x, walk σs F x ^ 2 ≤ σs.length * walk σs (fun y => F y ^ 2) x := by
    intro x
    have h := list_sum_sq_le (σs.map fun σ => F (σ x))
    simp only [List.length_map, List.map_map, Function.comp_def] at h
    exact h
  calc ∑ x, walk σs F x ^ 2 ≤ ∑ x, (σs.length : ℝ) * walk σs (fun y => F y ^ 2) x :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = (σs.length : ℝ) ^ 2 * ∑ x, F x ^ 2 := by
        rw [← Finset.mul_sum, walk_sum σs hσ]
        ring

theorem sum_walk_iterate_sq_le {X : Type} [Fintype X] (σs : List (X → X))
    (hσ : ∀ σ ∈ σs, Function.Injective σ)
    (F : X → ℝ) (n : ℕ) :
    ∑ x, (walk σs)^[n] F x ^ 2 ≤ ((σs.length : ℝ) ^ n) ^ 2 * ∑ x, F x ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc ∑ x, walk σs ((walk σs)^[n] F) x ^ 2
        ≤ (σs.length : ℝ) ^ 2 * ∑ x, (walk σs)^[n] F x ^ 2 := sum_walk_sq_le σs hσ _
      _ ≤ (σs.length : ℝ) ^ 2 * (((σs.length : ℝ) ^ n) ^ 2 * ∑ x, F x ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((σs.length : ℝ) ^ (n + 1)) ^ 2 * ∑ x, F x ^ 2 := by ring

end Walk

section Fibres

/-- The sum of `F` over the fibre of `y`. -/
def fibreSum {X Y : Type} [Fintype X] [DecidableEq Y] (r : X → Y) (F : X → ℝ)
    (y : Y) : ℝ := ∑ x, if r x = y then F x else 0

/-- `F` has sum zero on every fibre of `r`. -/
def FibreZero {X Y : Type} [Fintype X] [DecidableEq Y] (r : X → Y)
    (F : X → ℝ) : Prop := ∀ y, fibreSum r F y = 0

/-- Every fibre of `r` has `c` points, in the form of sums. -/
def UniformFibre {X Y : Type} [Fintype X] [Fintype Y] (r : X → Y)
    (c : ℝ) : Prop := ∀ H : Y → ℝ, ∑ x, H (r x) = c * ∑ y, H y

theorem sum_fibreSum {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (r : X → Y)
    (F : X → ℝ) : ∑ y, fibreSum r F y = ∑ x, F x := by
  unfold fibreSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

theorem fibreSum_sub {X Y : Type} [Fintype X] [DecidableEq Y] (r : X → Y) (F G : X → ℝ) (y : Y) :
    fibreSum r (fun x => F x - G x) y = fibreSum r F y - fibreSum r G y := by
  unfold fibreSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem fibreSum_add {X Y : Type} [Fintype X] [DecidableEq Y] (r : X → Y) (F G : X → ℝ) (y : Y) :
    fibreSum r (fun x => F x + G x) y = fibreSum r F y + fibreSum r G y := by
  unfold fibreSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

/-- An equivariant bijection carries the fibre of `y` onto the fibre of `τ y`. -/
theorem fibreSum_comp {X Y : Type} [Fintype X] [DecidableEq Y] (r : X → Y) (σ : X → X)
    (hσ : Function.Injective σ) (τ : Y → Y)
    (hτ : Function.Injective τ) (h : ∀ x, r (σ x) = τ (r x)) (F : X → ℝ) (y : Y) :
    fibreSum r (fun x => F (σ x)) y = fibreSum r F (τ y) := by
  unfold fibreSum
  refine Fintype.sum_bijective σ (Finite.injective_iff_bijective.mp hσ) _ _ fun x => ?_
  simp only [h x, hτ.eq_iff]

theorem fibreSum_walk {X Y ι : Type} [Fintype X] [DecidableEq Y] (r : X → Y) (Λ : List ι)
    (σ : ι → X → X) (F : X → ℝ) (y : Y) :
    fibreSum r (walk (Λ.map σ) F) y = (Λ.map fun i => fibreSum r (fun x => F (σ i x)) y).sum := by
  induction Λ with
  | nil => simp [fibreSum, walk]
  | cons i Λ ih =>
    have e : walk ((i :: Λ).map σ) F = fun x => F (σ i x) + walk (Λ.map σ) F x := by
      funext x
      simp only [walk, List.map_cons, List.sum_cons]
    rw [e, fibreSum_add, ih, List.map_cons, List.sum_cons]

/-- The walk of equivariant bijections keeps the functions of sum zero on every fibre. -/
theorem fibreZero_walk {X Y ι : Type} [Fintype X] [DecidableEq Y] (r : X → Y) (Λ : List ι)
    (σ : ι → X → X) (τ : ι → Y → Y)
    (hσ : ∀ i, Function.Injective (σ i)) (hτ : ∀ i, Function.Injective (τ i))
    (h : ∀ i x, r (σ i x) = τ i (r x)) (F : X → ℝ) (hF : FibreZero r F) :
    FibreZero r (walk (Λ.map σ) F) := by
  intro y
  rw [fibreSum_walk]
  have e : ∀ i, fibreSum r (fun x => F (σ i x)) y = 0 := fun i => by
    rw [fibreSum_comp r (σ i) (hσ i) (τ i) (hτ i) (h i)]
    exact hF _
  simp [e]

theorem fibreZero_iterate {X Y ι : Type} [Fintype X] [DecidableEq Y] (r : X → Y) (Λ : List ι)
    (σ : ι → X → X) (τ : ι → Y → Y)
    (hσ : ∀ i, Function.Injective (σ i)) (hτ : ∀ i, Function.Injective (τ i))
    (h : ∀ i x, r (σ i x) = τ i (r x)) (F : X → ℝ) (hF : FibreZero r F) (n : ℕ) :
    FibreZero r ((walk (Λ.map σ))^[n] F) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fibreZero_walk r Λ σ τ hσ hτ h _ ih

/-- The walk takes a lift to the lift of the walk below. -/
theorem walk_comp {X Y ι : Type} (r : X → Y) (Λ : List ι) (σ : ι → X → X) (τ : ι → Y → Y)
    (h : ∀ i x, r (σ i x) = τ i (r x)) (g : Y → ℝ) :
    walk (Λ.map σ) (fun x => g (r x)) = fun x => walk (Λ.map τ) g (r x) := by
  funext x
  simp only [walk, List.map_map, Function.comp_def, h]

theorem walk_iterate_comp {X Y ι : Type} (r : X → Y) (Λ : List ι) (σ : ι → X → X) (τ : ι → Y → Y)
    (h : ∀ i x, r (σ i x) = τ i (r x)) (n : ℕ) (g : Y → ℝ) :
    (walk (Λ.map σ))^[n] (fun x => g (r x)) = fun x => (walk (Λ.map τ))^[n] g (r x) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [walk_comp r Λ σ τ h, ih]

/-- A lift is orthogonal to every function of sum zero on every fibre. -/
theorem sum_mul_fibreZero {X Y : Type} [Fintype X] [Finite Y] [DecidableEq Y] (r : X → Y)
    (g : Y → ℝ) (F : X → ℝ) (hF : FibreZero r F) :
    ∑ x, g (r x) * F x = 0 := by
  have : Fintype Y := Fintype.ofFinite Y
  have e : ∑ x, g (r x) * F x = ∑ y, g y * fibreSum r F y := by
    unfold fibreSum
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  rw [e]
  exact Finset.sum_eq_zero fun y _ => by rw [hF y, mul_zero]

theorem fibreSum_comp_r {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (r : X → Y) (c : ℝ)
    (hc : UniformFibre r c) (h : Y → ℝ) (y : Y) :
    fibreSum r (fun x => h (r x)) y = c * h y := by
  have e : ∑ x, (if r x = y then h (r x) else 0) = c * ∑ y', (if y' = y then h y' else 0) :=
    hc fun y' => if y' = y then h y' else 0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  exact e

/-- The function minus the lift of its fibre means has sum zero on every fibre. -/
theorem fibreZero_sub_mean {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (r : X → Y) (c : ℝ)
    (hc0 : c ≠ 0) (hc : UniformFibre r c)
    (F : X → ℝ) : FibreZero r (fun x => F x - fibreSum r F (r x) / c) := by
  intro y
  have e : fibreSum r (fun x => fibreSum r F (r x) / c) y = c * (fibreSum r F y / c) :=
    fibreSum_comp_r r c hc (fun y' => fibreSum r F y' / c) y
  have hcc : c * (fibreSum r F y / c) = fibreSum r F y := by field_simp
  rw [fibreSum_sub, e, hcc, sub_self]

/-- A lift plus a function of sum zero on every fibre: the squares add. -/
theorem sq_sum_split {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (r : X → Y) (c : ℝ)
    (hc : UniformFibre r c) (h : Y → ℝ) (G : X → ℝ)
    (hG : FibreZero r G) :
    ∑ x, (h (r x) + G x) ^ 2 = c * ∑ y, h y ^ 2 + ∑ x, G x ^ 2 := by
  have e : ∀ x, (h (r x) + G x) ^ 2 = h (r x) ^ 2 + 2 * (h (r x) * G x) + G x ^ 2 :=
    fun x => by ring
  have h2 : ∑ x, h (r x) ^ 2 = c * ∑ y, h y ^ 2 := hc fun y => h y ^ 2
  have h3 : ∑ x, h (r x) * G x = 0 := sum_mul_fibreZero r h G hG
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h2, h3]
  ring

/-- A bound on the functions of sum zero below and on the functions of sum zero on every fibre
gives the same bound on the functions of sum zero above. -/
theorem layer_bound {X Y ι : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (r : X → Y) (c : ℝ)
    (hc0 : 0 < c) (hc : UniformFibre r c) (Λ : List ι)
    (σ : ι → X → X) (τ : ι → Y → Y) (hσ : ∀ i, Function.Injective (σ i))
    (hτ : ∀ i, Function.Injective (τ i)) (h : ∀ i x, r (σ i x) = τ i (r x)) (L : ℕ) (B : ℝ)
    (hbase : ∀ g : Y → ℝ, ∑ y, g y = 0 →
      ∑ y, (walk (Λ.map τ))^[L] g y ^ 2 ≤ B * ∑ y, g y ^ 2)
    (hnew : ∀ F : X → ℝ, FibreZero r F →
      ∑ x, (walk (Λ.map σ))^[L] F x ^ 2 ≤ B * ∑ x, F x ^ 2)
    (F : X → ℝ) (hF : ∑ x, F x = 0) :
    ∑ x, (walk (Λ.map σ))^[L] F x ^ 2 ≤ B * ∑ x, F x ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : Y → ℝ, g = fun y => fibreSum r F y / c := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G : X → ℝ, G = fun x => F x - g (r x) := ⟨_, rfl⟩
  have hG : FibreZero r G := by
    rw [hGd, hg]
    exact fibreZero_sub_mean r c hc0.ne' hc F
  have hg0 : ∑ y, g y = 0 := by
    simp only [hg]
    rw [← Finset.sum_div, sum_fibreSum, hF, zero_div]
  have hFd : F = fun x => g (r x) + G x := by
    funext x
    simp only [hGd]
    ring
  have hW : (walk (Λ.map σ))^[L] F =
      fun x => (walk (Λ.map τ))^[L] g (r x) + (walk (Λ.map σ))^[L] G x := by
    rw [hFd, walk_iterate_add, walk_iterate_comp r Λ σ τ h]
  have hGL := fibreZero_iterate r Λ σ τ hσ hτ h G hG L
  have hsplit := sq_sum_split r c hc ((walk (Λ.map τ))^[L] g) _ hGL
  have hFF : ∑ x, F x ^ 2 = c * ∑ y, g y ^ 2 + ∑ x, G x ^ 2 := by
    rw [← sq_sum_split r c hc g G hG, hFd]
  have hb := hbase g hg0
  have hn := hnew G hG
  simp only [hW]
  rw [hsplit, hFF]
  calc c * ∑ y, (walk (Λ.map τ))^[L] g y ^ 2 + ∑ x, (walk (Λ.map σ))^[L] G x ^ 2
      ≤ c * (B * ∑ y, g y ^ 2) + B * ∑ x, G x ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hb hc0.le) hn
    _ = B * (c * ∑ y, g y ^ 2 + ∑ x, G x ^ 2) := by ring

end Fibres

/-! ### The layers of the loop maps -/

/-- The square of the `ℓ²` norm of the `L`-th power of the walk of the loop list on
`P¹(ℤ / 7 ^ a)` is at most `θ r ^ (2 L)` times that of every function of sum zero. -/
def ZeroSumGap (Λ : List (List ℕ)) (L : ℕ) (θ : ℝ) (a : ℕ) : Prop :=
  ∀ F : PLine a → ℝ, ∑ x, F x = 0 →
    ∑ x, (walk (loopMapsP a Λ))^[L] F x ^ 2 ≤ θ * ((Λ.length : ℝ) ^ L) ^ 2 * ∑ x, F x ^ 2

/-- The same bound on the functions of sum zero on every fibre of the reduction of
`P¹(ℤ / 7 ^ (a + 1))` to `P¹(ℤ / 7 ^ a)`. -/
def FibreGap (Λ : List (List ℕ)) (L : ℕ) (θ : ℝ) (a : ℕ) : Prop :=
  ∀ F : PLine (a + 1) → ℝ, FibreZero (redP a) F →
    ∑ x, (walk (loopMapsP (a + 1) Λ))^[L] F x ^ 2 ≤ θ * ((Λ.length : ℝ) ^ L) ^ 2 * ∑ x, F x ^ 2

theorem zeroSumGap_succ (Λ : List (List ℕ)) (L : ℕ) (θ : ℝ) (a : ℕ) (ha : 1 ≤ a)
    (h0 : ZeroSumGap Λ L θ a) (h1 : FibreGap Λ L θ a) : ZeroSumGap Λ L θ (a + 1) := fun F hF =>
  layer_bound (redP a) 7 (by norm_num) (sum_redP a ha) Λ (fun l => mobP (a + 1) (mat l))
    (fun l => mobP a (mat l)) (fun l => mobP_mat_injective (a + 1) (by omega) l)
    (fun l => mobP_mat_injective a ha l) (fun l x => redP_mobP_mat a ha l x) L _ h0 h1 F hF

/-- The bound at level one and on every layer gives the bound at every level. -/
theorem zeroSumGap_of_fibreGap (Λ : List (List ℕ)) (L : ℕ) (θ : ℝ) (h1 : ZeroSumGap Λ L θ 1)
    (hnew : ∀ a, 1 ≤ a → FibreGap Λ L θ a) : ∀ a, 1 ≤ a → ZeroSumGap Λ L θ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => exact h1
  | succ a ha ih => exact zeroSumGap_succ Λ L θ a ha ih (hnew a ha)

theorem zeroSumGap_iterate (Λ : List (List ℕ)) (L : ℕ) (θ : ℝ) (a : ℕ) (ha : 1 ≤ a)
    (hθ : 0 ≤ θ) (hg : ZeroSumGap Λ L θ a) (k : ℕ) (F : PLine a → ℝ) (hF : ∑ x, F x = 0) :
    ∑ x, (walk (loopMapsP a Λ))^[L * k] F x ^ 2 ≤
      (θ * ((Λ.length : ℝ) ^ L) ^ 2) ^ k * ∑ x, F x ^ 2 := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply]
    have h0 := walk_iterate_sum_zero (loopMapsP a Λ) (loopMapsP_injective a ha Λ) F hF L
    have hp : 0 ≤ (θ * ((Λ.length : ℝ) ^ L) ^ 2) ^ k := pow_nonneg (by positivity) k
    calc ∑ x, (walk (loopMapsP a Λ))^[L * k] ((walk (loopMapsP a Λ))^[L] F) x ^ 2
        ≤ (θ * ((Λ.length : ℝ) ^ L) ^ 2) ^ k * ∑ x, (walk (loopMapsP a Λ))^[L] F x ^ 2 :=
          ih _ h0
      _ ≤ (θ * ((Λ.length : ℝ) ^ L) ^ 2) ^ k * (θ * ((Λ.length : ℝ) ^ L) ^ 2 * ∑ x, F x ^ 2) :=
          mul_le_mul_of_nonneg_left (hg F hF) hp
      _ = (θ * ((Λ.length : ℝ) ^ L) ^ 2) ^ (k + 1) * ∑ x, F x ^ 2 := by ring

/-- Under the bound at level `a` with the step `L`, the square of the twisted sum over the
`r ^ n` loop words of a function of sum zero on `P¹(ℤ / 7 ^ a)` is at most
`θ ^ (n / L) r ^ (2 n)` times the square of its `ℓ²` norm. -/
theorem twisted_sum_sq_of_gap (Λ : List (List ℕ)) (L : ℕ) (θ : ℝ) (a : ℕ) (ha : 1 ≤ a)
    (hθ : 0 ≤ θ) (hg : ZeroSumGap Λ L θ a) (n : ℕ) (f : PLine a → ℝ) (hf : ∑ y, f y = 0) :
    ((loopWords Λ n).map fun w => f (lineP a (colMod (7 ^ a) w))).sum ^ 2 ≤
      θ ^ (n / L) * ((Λ.length : ℝ) ^ n) ^ 2 * ∑ y, f y ^ 2 := by
  rw [twisted_loop_sum_level a ha]
  have hn : n % L + L * (n / L) = n := Nat.mod_add_div n L
  have hlen : (loopMapsP a Λ).length = Λ.length := by simp [loopMapsP]
  have h1 : (walk (loopMapsP a Λ))^[n] f (Sum.inr 0) =
      (walk (loopMapsP a Λ))^[n % L] ((walk (loopMapsP a Λ))^[L * (n / L)] f) (Sum.inr 0) := by
    rw [← Function.iterate_add_apply, hn]
  rw [h1]
  have h2 : (walk (loopMapsP a Λ))^[n % L] ((walk (loopMapsP a Λ))^[L * (n / L)] f)
        (Sum.inr 0) ^ 2 ≤
      ∑ x, (walk (loopMapsP a Λ))^[n % L] ((walk (loopMapsP a Λ))^[L * (n / L)] f) x ^ 2 :=
    Finset.single_le_sum (f := fun x => (walk (loopMapsP a Λ))^[n % L]
      ((walk (loopMapsP a Λ))^[L * (n / L)] f) x ^ 2) (fun x _ => sq_nonneg _) (mem_univ _)
  have h3 := sum_walk_iterate_sq_le (loopMapsP a Λ) (loopMapsP_injective a ha Λ)
    ((walk (loopMapsP a Λ))^[L * (n / L)] f) (n % L)
  have h4 := zeroSumGap_iterate Λ L θ a ha hθ hg (n / L) f hf
  rw [hlen] at h3
  calc _ ≤ _ := h2
    _ ≤ _ := h3
    _ ≤ ((Λ.length : ℝ) ^ (n % L)) ^ 2 *
          ((θ * ((Λ.length : ℝ) ^ L) ^ 2) ^ (n / L) * ∑ x, f x ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = θ ^ (n / L) * ((Λ.length : ℝ) ^ (n % L + L * (n / L))) ^ 2 * ∑ y, f y ^ 2 := by
        ring
    _ = θ ^ (n / L) * ((Λ.length : ℝ) ^ n) ^ 2 * ∑ y, f y ^ 2 := by rw [hn]

/-- Under the bound at level `a` with the step `L`, at least
`r ^ n / (8 · 7 ^ (a - 1)) - r ^ n √(θ ^ (n / L))` loop words have `7 ^ a ∣ den`. -/
theorem cusp_count_of_gap (Λ : List (List ℕ)) (L : ℕ) (θ : ℝ) (a : ℕ) (ha : 1 ≤ a)
    (hθ : 0 ≤ θ) (hg : ZeroSumGap Λ L θ a) (n : ℕ) :
    (Λ.length : ℝ) ^ n / (8 * 7 ^ (a - 1)) - (Λ.length : ℝ) ^ n * Real.sqrt (θ ^ (n / L)) ≤
      (((loopWords Λ n).filter fun w => decide (7 ^ a ∣ den w)).length : ℝ) := by
  set N : ℝ := 8 * 7 ^ (a - 1) with hN
  have hN0 : 0 < N := by positivity
  set F : PLine a → ℝ := fun y => (if y = Sum.inl 0 then 1 else 0) - 1 / N with hFdef
  have hcard : (Fintype.card (PLine a) : ℝ) = N := by
    rw [card_PLine a ha, hN]
    push_cast
    ring
  have hF : ∑ y, F y = 0 := by
    simp only [hFdef, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true,
      Finset.sum_const, card_univ, nsmul_eq_mul, hcard]
    rw [mul_one_div_cancel hN0.ne', sub_self]
  have hv : F (Sum.inl 0) = 1 - 1 / N := by simp [hFdef]
  have hF2 : ∑ y, F y ^ 2 ≤ 1 := by
    have e : ∀ y, F y ^ 2 = (if y = Sum.inl 0 then F y else 0) - (1 / N) * F y := by
      intro y
      simp only [hFdef]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_sub_distrib, ← Finset.mul_sum, hF,
      mul_zero, sub_zero, Finset.sum_ite_eq', if_pos (mem_univ _), hv]
    have : 0 < 1 / N := one_div_pos.mpr hN0
    linarith
  have h := twisted_sum_sq_of_gap Λ L θ a ha hθ hg n F hF
  have hs : ((loopWords Λ n).map fun w => F (lineP a (colMod (7 ^ a) w))).sum =
      (((loopWords Λ n).filter fun w => decide (7 ^ a ∣ den w)).length : ℝ) -
        (Λ.length : ℝ) ^ n / N := by
    have e1 : ((loopWords Λ n).map fun w => F (lineP a (colMod (7 ^ a) w))) =
        ((loopWords Λ n).map fun w => (if 7 ^ a ∣ den w then (1 : ℝ) else 0) - 1 / N) := by
      refine List.map_congr_left fun w _ => ?_
      simp only [hFdef, lineP_colMod_eq_zero_iff a ha]
    rw [e1, list_sum_map_sub, sum_map_ite_eq_length_filter]
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, loopWords_length]
    push_cast
    ring
  rw [hs] at h
  have hθn : 0 ≤ θ ^ (n / L) := pow_nonneg hθ _
  have h' : ((((loopWords Λ n).filter fun w => decide (7 ^ a ∣ den w)).length : ℝ) -
      (Λ.length : ℝ) ^ n / N) ^ 2 ≤ ((Λ.length : ℝ) ^ n * Real.sqrt (θ ^ (n / L))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hθn]
    calc _ ≤ _ := h
      _ ≤ θ ^ (n / L) * ((Λ.length : ℝ) ^ n) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hF2 (mul_nonneg hθn (by positivity))
      _ = ((Λ.length : ℝ) ^ n) ^ 2 * θ ^ (n / L) := by ring
  have hb : 0 ≤ (Λ.length : ℝ) ^ n * Real.sqrt (θ ^ (n / L)) := by positivity
  have := (abs_le_of_sq_le_sq' h' hb).1
  linarith

end ZarembaSeven
