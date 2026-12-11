import PointwiseNoise.Exact

set_option autoImplicit false

/-!
# Data without multipliers

Explicit data for every number `m` of inputs and all noise bounds `1 ≤ ε < 25/16`.
-/

namespace PointwiseNoise

open Matrix

variable {m T : ℕ}

/-- The multipliers for a noise bound are multipliers for every smaller noise bound. -/
theorem HasMultipliers.mono {D : Data m T} {ε ε' : ℝ} (hε : ε ≤ ε') (h : HasMultipliers D ε') :
    HasMultipliers D ε := by
  rw [hasMultipliers_iff] at h ⊢
  obtain ⟨P, K, α, β, hP, hα, hβ, hq⟩ := h
  refine ⟨P, K, α, β, hP, hα, hβ, fun a b c => le_trans ?_ (hq a b c)⟩
  refine add_le_add le_rfl (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hα t))
  have := mul_le_mul_of_nonneg_right hε (sq_nonneg a)
  linarith

/-- The bounds of the last two samples keep the closed loop without feedback stable. -/
theorem stable_of_bounds {A ε : ℝ} (hε : ε < 25 / 16) (h0 : (-1 / 2 - A) ^ 2 ≤ ε)
    (h1 : (-3 / 4 + A / 2) ^ 2 ≤ ε) : 0 < 1 - A * 1 * A := by
  have h2 := abs_lt.1 ((sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 4)).1
    (show |(-1 / 2 - A)| ^ 2 < (5 / 4) ^ 2 by rw [sq_abs]; linarith))
  have h3 := abs_lt.1 ((sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 4)).1
    (show |(-3 / 4 + A / 2)| ^ 2 < (5 / 4) ^ 2 by rw [sq_abs]; linarith))
  nlinarith [h2.1, h2.2, h3.1, h3.2]

/-! ### Two samples -/

/-- Two samples: `x = 1, -1/2, -3/4` and `u = 0, 0`. -/
noncomputable def dataTwo (m : ℕ) : Data m 2 where
  x := ![1, -1 / 2, -3 / 4]
  u := ![0, 0]

theorem compatible_two (m : ℕ) {ε : ℝ} (hε : 1 ≤ ε) : Compatible (dataTwo m) ε 0 0 := by
  refine ⟨![-1 / 2, -3 / 4], fun t => ?_, fun t => ?_⟩
  · fin_cases t <;> simp <;> linarith
  · fin_cases t <;> simp [dataTwo]

theorem informative_two (m : ℕ) {ε : ℝ} (hε : ε < 25 / 16) : Informative (dataTwo m) ε := by
  refine ⟨1, 0, one_pos, fun A B h => ?_⟩
  obtain ⟨w, hw, hx⟩ := h
  have h0 := hx 0
  have h1 := hx 1
  simp [dataTwo] at h0 h1
  rw [dotProduct_zero, add_zero]
  refine stable_of_bounds hε ?_ ?_
  · rw [show -1 / 2 - A = w 0 by linarith]; exact hw 0
  · rw [show -3 / 4 + A / 2 = w 1 by linarith]; exact hw 1

theorem not_hasMultipliers_two (m : ℕ) {ε : ℝ} (hε : 1 ≤ ε) : ¬ HasMultipliers (dataTwo m) ε := by
  intro h
  have h := h.mono hε
  rw [hasMultipliers_iff] at h
  obtain ⟨P, K, α, β, hP, hα, hβ, hq⟩ := h
  have hres0 : ∀ a b : ℝ, residual (dataTwo m) 0 a b 0 = -1 / 2 * a - b := by
    intro a b; simp [residual, dataTwo]
  have hres1 : ∀ a b : ℝ, residual (dataTwo m) 1 a b 0 = -3 / 4 * a + b / 2 := by
    intro a b; simp [residual, dataTwo]; ring
  have hq' : ∀ a b : ℝ, β * a ^ 2 + (α 0 * (1 * a ^ 2 - (-1 / 2 * a - b) ^ 2) +
      α 1 * (1 * a ^ 2 - (-3 / 4 * a + b / 2) ^ 2)) ≤ P * a ^ 2 - P * b ^ 2 := by
    intro a b
    have h := hq a b 0
    rw [Fin.sum_univ_two, hres0, hres1] at h
    simpa using h
  have h1 := hq' 1 (1 / 2)
  have h2 := hq' 1 (-1 / 2)
  have h3 := hq' 0 1
  nlinarith [hα 0, hα 1]

/-! ### `m + 2` samples -/

/-- The states `(-1/4)^m, …, -1/4, 1, -1/2, -3/4`. -/
noncomputable def fullX (m : ℕ) (j : Fin (m + 3)) : ℝ :=
  if (j : ℕ) ≤ m then (-1 / 4) ^ (m - j) else if (j : ℕ) = m + 1 then -1 / 2 else -3 / 4

/-- The data with `m + 2` samples: the input of the sample `t < m` is the unit vector `e_t`, the
last two inputs vanish. -/
noncomputable def dataFull (m : ℕ) : Data m (m + 2) where
  x := fullX m
  u := fun t j => if (t : ℕ) = j then 1 else 0

theorem fullX_le {m j : ℕ} (hj : j < m + 3) (h : j ≤ m) : fullX m ⟨j, hj⟩ = (-1 / 4) ^ (m - j) := by
  simp [fullX, h]

theorem fullX_mid (m : ℕ) (hj : m < m + 3) : fullX m ⟨m, hj⟩ = 1 := by simp [fullX]

theorem fullX_succ (m : ℕ) (hj : m + 1 < m + 3) : fullX m ⟨m + 1, hj⟩ = -1 / 2 := by
  simp [fullX]

theorem fullX_last (m : ℕ) (hj : m + 2 < m + 3) : fullX m ⟨m + 2, hj⟩ = -3 / 4 := by
  simp [fullX]

/-- Consecutive states of the first part. -/
theorem fullX_step {m : ℕ} (j : Fin m) :
    fullX m ⟨j, by omega⟩ = -1 / 4 * fullX m ⟨j + 1, by omega⟩ := by
  rw [fullX_le _ (by omega), fullX_le _ (by omega), show m - (j : ℕ) = m - (j + 1) + 1 by omega,
    pow_succ]
  ring

theorem abs_fullX_le (m : ℕ) (j : Fin (m + 3)) : fullX m j ^ 2 ≤ 1 := by
  unfold fullX
  split_ifs
  · rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · norm_num
  · norm_num

theorem dataFull_u_lt {m : ℕ} (j : Fin m) (c : Fin m → ℝ) :
    (dataFull m).u ⟨j, by omega⟩ ⬝ᵥ c = c j := by
  simp [dataFull, dotProduct, Fin.val_inj, Finset.sum_ite_eq]

theorem dataFull_u_ge {m t : ℕ} (ht : t < m + 2) (h : m ≤ t) : (dataFull m).u ⟨t, ht⟩ = 0 := by
  funext j
  have : t ≠ j := by omega
  simp [dataFull, this]

theorem sum_full {m : ℕ} (f : Fin (m + 2) → ℝ) :
    ∑ t, f t = ∑ j : Fin m, f ⟨j, by omega⟩ + f ⟨m, by omega⟩ + f ⟨m + 1, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

theorem residual_full_lt {m : ℕ} (j : Fin m) (a b : ℝ) (c : Fin m → ℝ) :
    residual (dataFull m) ⟨j, by omega⟩ a b c =
      fullX m ⟨j + 1, by omega⟩ * a - fullX m ⟨j, by omega⟩ * b - c j := by
  rw [residual, dataFull_u_lt]
  rfl

theorem residual_full_mid (m : ℕ) (a b : ℝ) (c : Fin m → ℝ) :
    residual (dataFull m) ⟨m, by omega⟩ a b c = -1 / 2 * a - b := by
  rw [residual, dataFull_u_ge _ le_rfl, zero_dotProduct]
  change fullX m ⟨m + 1, _⟩ * a - fullX m ⟨m, _⟩ * b - 0 = _
  rw [fullX_succ, fullX_mid]
  ring

theorem residual_full_last (m : ℕ) (a b : ℝ) (c : Fin m → ℝ) :
    residual (dataFull m) ⟨m + 1, by omega⟩ a b c = -3 / 4 * a + b / 2 := by
  rw [residual, dataFull_u_ge _ (by omega), zero_dotProduct]
  change fullX m ⟨m + 2, _⟩ * a - fullX m ⟨m + 1, _⟩ * b - 0 = _
  rw [fullX_last, fullX_succ]
  ring

/-- A system is compatible when all residuals are small, and conversely. -/
theorem compatible_iff (D : Data m T) (ε A : ℝ) (B : Fin m → ℝ) :
    Compatible D ε A B ↔ ∀ t, residual D t 1 A B ^ 2 ≤ ε := by
  constructor
  · rintro ⟨w, hw, hx⟩ t
    have : residual D t 1 A B = w t := by
      rw [residual, hx t, dotProduct_comm (D.u t) B]; ring
    rw [this]; exact hw t
  · intro h
    refine ⟨fun t => residual D t 1 A B, h, fun t => ?_⟩
    change D.x t.succ = A * D.x t.castSucc + B ⬝ᵥ D.u t + residual D t 1 A B
    rw [residual, dotProduct_comm (D.u t) B]
    ring

theorem compatible_full (m : ℕ) {ε : ℝ} (hε : 1 ≤ ε) : Compatible (dataFull m) ε 0 0 := by
  rw [compatible_iff]
  intro t
  have : residual (dataFull m) t 1 0 0 = fullX m t.succ := by
    rw [residual, dotProduct_zero]
    change fullX m t.succ * 1 - _ * 0 - 0 = _
    ring
  rw [this]
  exact (abs_fullX_le m _).trans hε

theorem informative_full (m : ℕ) {ε : ℝ} (hε : ε < 25 / 16) : Informative (dataFull m) ε := by
  refine ⟨1, 0, one_pos, fun A B h => ?_⟩
  rw [compatible_iff] at h
  have h0 := h ⟨m, by omega⟩
  have h1 := h ⟨m + 1, by omega⟩
  rw [residual_full_mid] at h0
  rw [residual_full_last] at h1
  rw [dotProduct_zero, add_zero]
  refine stable_of_bounds hε ?_ ?_
  · rw [mul_one] at h0; exact h0
  · rw [mul_one] at h1; exact h1

theorem not_hasMultipliers_full (m : ℕ) {ε : ℝ} (hε : 1 ≤ ε) :
    ¬ HasMultipliers (dataFull m) ε := by
  intro h
  have h := h.mono hε
  rw [hasMultipliers_iff] at h
  obtain ⟨P, K, α, β, hP, hα, hβ, hq⟩ := h
  set s : ℝ := ∑ j : Fin m, K j * fullX m ⟨j + 1, by omega⟩ with hs
  set k : ℝ := ∑ j : Fin m, K j with hk
  set A₀ : ℝ := ∑ j : Fin m, α ⟨j, by omega⟩ with hA₀
  set α₁ : ℝ := α ⟨m, by omega⟩ with hα₁
  set α₂ : ℝ := α ⟨m + 1, by omega⟩ with hα₂
  have hA₀0 : 0 ≤ A₀ := Finset.sum_nonneg fun _ _ => hα _
  have hq' : ∀ a b r : ℝ, β * a ^ 2 + (A₀ * (1 * a ^ 2 - r ^ 2) +
      α₁ * (1 * a ^ 2 - (-1 / 2 * a - b) ^ 2) + α₂ * (1 * a ^ 2 - (-3 / 4 * a + b / 2) ^ 2)) ≤
        P * a ^ 2 - P * (b * (1 + s / 4) + s * a - k * r) ^ 2 := by
    intro a b r
    have h := hq a b fun j => fullX m ⟨j + 1, by omega⟩ * a - fullX m ⟨j, by omega⟩ * b - r
    rw [sum_full, residual_full_mid, residual_full_last] at h
    have e1 : ∑ j : Fin m, α ⟨j, by omega⟩ * (1 * a ^ 2 - residual (dataFull m) ⟨j, by omega⟩ a b
        (fun j => fullX m ⟨j + 1, by omega⟩ * a - fullX m ⟨j, by omega⟩ * b - r) ^ 2) =
        A₀ * (1 * a ^ 2 - r ^ 2) := by
      rw [hA₀, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [residual_full_lt]
      ring
    have e2 : b + K ⬝ᵥ (fun j => fullX m ⟨j + 1, by omega⟩ * a - fullX m ⟨j, by omega⟩ * b - r) =
        b * (1 + s / 4) + s * a - k * r := by
      have e3 : K ⬝ᵥ (fun j => fullX m ⟨j + 1, by omega⟩ * a - fullX m ⟨j, by omega⟩ * b - r) =
          s * a + s / 4 * b - k * r := by
        rw [dotProduct, hs, hk, Finset.sum_mul, Finset.sum_mul, Finset.sum_div, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [fullX_step j]
        ring
      rw [e3]; ring
    rw [e1, e2] at h
    exact h
  have h1 := hq' 1 (1 / 2) 1
  have h2 := hq' 1 (1 / 2) (-1)
  have h3 := hq' 1 (-1 / 2) 1
  have h4 := hq' 1 (-1 / 2) (-1)
  have h5 := hq' 0 1 0
  have hs2 : 0 ≤ P * s ^ 2 := by positivity
  have hk2 : 0 ≤ P * k ^ 2 := by positivity
  nlinarith [hα ⟨m, by omega⟩, hα ⟨m + 1, by omega⟩]

theorem span_full (m : ℕ) : Submodule.span ℝ (Set.range (regressor (dataFull m))) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨b, c, rfl⟩ := exists_pair z
  have hmem : ∀ t, regressor (dataFull m) t ∈
      Submodule.span ℝ (Set.range (regressor (dataFull m))) := fun t =>
    Submodule.subset_span ⟨t, rfl⟩
  have e : pair b c = (∑ j : Fin m, c j • regressor (dataFull m) ⟨j, by omega⟩) +
      (b - ∑ j : Fin m, c j * fullX m ⟨j, by omega⟩) • regressor (dataFull m) ⟨m, by omega⟩ := by
    funext i
    rw [Pi.add_apply, Finset.sum_apply]
    rcases i with i | i
    · have h1 : regressor (dataFull m) ⟨m, by omega⟩ (Sum.inl i) = 1 := fullX_mid m _
      have h2 : ∀ j : Fin m, regressor (dataFull m) ⟨j, by omega⟩ (Sum.inl i) =
          fullX m ⟨j, by omega⟩ := fun j => rfl
      simp only [Pi.smul_apply, h1, h2, smul_eq_mul]
      change b = _
      ring
    · have h1 : regressor (dataFull m) ⟨m, by omega⟩ (Sum.inr i) = 0 :=
        congrFun (dataFull_u_ge (m := m) (by omega) le_rfl) i
      have h2 : ∀ j : Fin m, regressor (dataFull m) ⟨j, by omega⟩ (Sum.inr i) =
          if j = i then 1 else 0 := fun j => by
        change (if (j : ℕ) = i then (1 : ℝ) else 0) = _
        simp [Fin.val_inj]
      simp only [Pi.smul_apply, h1, h2, smul_eq_mul, mul_zero, add_zero]
      change c i = _
      simp
  rw [e]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem _))
    (Submodule.smul_mem _ _ (hmem _))

/-- Informative data without multipliers, for every number of inputs. -/
theorem gap_main : GapStatement := fun m =>
  ⟨⟨dataTwo m, fun _ h1 h2 => ⟨⟨0, 0, compatible_two m h1⟩, informative_two m h2,
    not_hasMultipliers_two m h1⟩⟩,
    dataFull m, span_full m, fun _ h1 h2 => ⟨⟨0, 0, compatible_full m h1⟩, informative_full m h2,
      not_hasMultipliers_full m h1⟩⟩

/-- For scalar states the multipliers are necessary and sufficient when the columns are independent,
and for one sample. -/
theorem main : Statement := by
  refine ⟨fun m T D ε hε hD => ⟨hasMultipliers_of_informative hε hD,
    informative_of_hasMultipliers⟩, fun m D ε hcomp => ⟨fun h => ?_,
    informative_of_hasMultipliers⟩⟩
  obtain ⟨A₀, B₀, w, hw, hx⟩ := hcomp
  have hε : 0 ≤ ε := (sq_nonneg _).trans (hw 0)
  by_cases h0 : regressor D 0 = 0
  · exfalso
    obtain ⟨P, K, hP, hK⟩ := h
    have hx0 : D.x 0 = 0 := congrFun h0 (Sum.inl 0)
    have hu0 : D.u 0 = 0 := funext fun j => congrFun h0 (Sum.inr j)
    have hc : Compatible D ε 1 0 := by
      refine ⟨w, hw, fun t => ?_⟩
      have := hx t
      rw [Subsingleton.elim t 0] at this ⊢
      rw [hu0, dotProduct_zero, show (Fin.castSucc (0 : Fin 1)) = 0 from rfl, hx0] at this ⊢
      linarith
    have := hK 1 0 hc
    rw [zero_dotProduct] at this
    linarith
  · refine hasMultipliers_of_informative hε ?_ h
    rw [linearIndependent_unique_iff]
    exact h0

end PointwiseNoise
