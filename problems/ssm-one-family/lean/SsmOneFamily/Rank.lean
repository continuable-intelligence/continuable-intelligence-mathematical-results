import SsmOneFamily.Cascade

set_option autoImplicit false

/-!
# Ranks along a word

`RankBound μ D₀ R s k`: every word on the interval whose composition has at least `D₀` values
has a product of rank at least `R`. If the interval is long, some subinterval consists of `n`
chunks with the same minimal rank `R` for `D₀` values, the rank `R` persisting for `D₀ - 1`
values.
-/

namespace SsmOneFamily

open Module

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}

/-- The product of the maps `μ i (w i)` on an interval. -/
def mul (μ : ℕ → Letter r → E →ₗ[ℝ] E) (w : ℕ → Letter r) : ℕ → ℕ → E →ₗ[ℝ] E :=
  prod fun i => μ i (w i)

/-- The number of values of the composition of a word on an interval. -/
def size (w : ℕ → Letter r) (s k : ℕ) : ℕ := (Finset.univ.image (act w s k)).card

/-- The rank of a linear map. -/
noncomputable def rk (f : E →ₗ[ℝ] E) : ℕ := finrank ℝ (LinearMap.range f)

/-- Words with at least `D₀` values have rank at least `R`. -/
def RankBound (μ : ℕ → Letter r → E →ₗ[ℝ] E) (D₀ R s k : ℕ) : Prop :=
  ∀ w : ℕ → Letter r, D₀ ≤ size w s k → R ≤ rk (mul μ w s k)

variable [FiniteDimensional ℝ E] (μ : ℕ → Letter r → E →ₗ[ℝ] E)

theorem rk_comp_le_left (f g : E →ₗ[ℝ] E) : rk (f ∘ₗ g) ≤ rk f := by
  unfold rk
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range g f)

theorem rk_comp_le_right (f g : E →ₗ[ℝ] E) : rk (f ∘ₗ g) ≤ rk g := by
  unfold rk
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le f _

theorem rk_le (f : E →ₗ[ℝ] E) : rk f ≤ finrank ℝ E := Submodule.finrank_le _

theorem RankBound.sub {μ : ℕ → Letter r → E →ₗ[ℝ] E} {D₀ R s k s' k' : ℕ}
    (h : RankBound μ D₀ R s k) (h1 : s ≤ s') (h2 : s' + k' ≤ s + k) : RankBound μ D₀ R s' k' := by
  intro w hw
  let w' : ℕ → Letter r := fun i => if s' ≤ i ∧ i < s' + k' then w i else id
  obtain ⟨a, rfl⟩ : ∃ a, s' = s + a := ⟨s' - s, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = a + k' + b := ⟨k - a - k', by omega⟩
  have e1 : act w' (s + a) k' = act w (s + a) k' := act_congr fun i h3 h4 => by
    simp only [w', if_pos (And.intro h3 h4)]
  have e2 : act w' s (a + k' + b) = act w (s + a) k' := by
    rw [act_add, act_add, e1, act_id (s := s) (k := a), act_id (s := s + (a + k'))]
    · rfl
    · intro i h3 h4
      simp only [w']
      rw [if_neg (by omega)]
    · intro i h3 h4
      simp only [w']
      rw [if_neg (by omega)]
  have e3 : mul μ w' (s + a) k' = mul μ w (s + a) k' := prod_congr fun i h3 h4 => by
    simp only [w', if_pos (And.intro h3 h4)]
  have h5 := h w' (by unfold size at hw ⊢; rwa [e2])
  have h6 : mul μ w' s (a + k' + b) =
      mul μ w' (s + (a + k')) b ∘ₗ (mul μ w' (s + a) k' ∘ₗ mul μ w' s a) := by
    unfold mul
    rw [prod_add, prod_add]
  rw [h6, e3] at h5
  exact h5.trans ((rk_comp_le_right _ _).trans (rk_comp_le_left _ _))

/-- The structure found inside a long interval: `n` chunks of length `ℓ`, each followed by a free
position, starting at `s`. -/
structure Chunks (μ : ℕ → Letter r → E →ₗ[ℝ] E) (n q R s ℓ : ℕ) : Prop where
  bound : RankBound μ (q - 1) R s (n * (ℓ + 1))
  chunk : ∀ k < n, ∃ w, q ≤ size w (s + k * (ℓ + 1)) ℓ ∧ rk (mul μ w (s + k * (ℓ + 1)) ℓ) ≤ R

/-- A sufficient length. -/
def chunkLength (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => n * (chunkLength n j + 1)

theorem exists_chunks (n : ℕ) : ∀ (j R s k : ℕ), chunkLength n j ≤ k →
    RankBound μ (r - j) R s k → finrank ℝ E < R + j →
    ∃ j' < j, ∃ R' s' ℓ, s ≤ s' ∧ s' + n * (ℓ + 1) ≤ s + k ∧ Chunks μ n (r - j') R' s' ℓ
  | 0, R, s, k, _, hR, hj => by
    exfalso
    have h1 : size (fun _ => id : ℕ → Letter r) s k = r := by
      unfold size
      rw [act_id fun _ _ _ => rfl, Finset.image_id, Finset.card_univ, Fintype.card_fin]
    have h2 := hR (fun _ => id) (by omega)
    have h3 := rk_le (mul μ (fun _ => id) s k)
    omega
  | j + 1, R, s, k, hk, hR, hj => by
    rw [chunkLength] at hk
    by_cases hc : ∀ i < n, ∃ w, r - j ≤ size w (s + i * (chunkLength n j + 1)) (chunkLength n j) ∧
        rk (mul μ w (s + i * (chunkLength n j + 1)) (chunkLength n j)) ≤ R
    · refine ⟨j, by omega, R, s, chunkLength n j, le_rfl, by omega, ⟨?_, hc⟩⟩
      rw [Nat.sub_sub]
      exact hR.sub le_rfl (by omega)
    · push Not at hc
      obtain ⟨i, hi, hw⟩ := hc
      have h4 := Nat.mul_le_mul (show i + 1 ≤ n by omega) (le_refl (chunkLength n j + 1))
      rw [add_mul, one_mul] at h4
      obtain ⟨j', h5, R', s', ℓ, h6, h7, h8⟩ := exists_chunks n j (R + 1)
        (s + i * (chunkLength n j + 1)) (chunkLength n j) le_rfl (fun w h => hw w h) (by omega)
      exact ⟨j', by omega, R', s', ℓ, by omega, by omega, h8⟩

/-- If a product is not of smaller rank than its first factor, the second is injective on the
range of the first. -/
theorem injOn_of_rk {f g : E →ₗ[ℝ] E} (h : rk f ≤ rk (g ∘ₗ f)) {v v' : E}
    (hv : v ∈ LinearMap.range f) (hv' : v' ∈ LinearMap.range f) (hg : g v = g v') : v = v' := by
  have h1 : LinearMap.range (g ∘ₗ f) = LinearMap.range (g.domRestrict (LinearMap.range f)) := by
    ext x
    simp [LinearMap.mem_range]
  have h2 := LinearMap.finrank_range_add_finrank_ker (g.domRestrict (LinearMap.range f))
  unfold rk at h
  rw [h1] at h
  have h3 : finrank ℝ (LinearMap.ker (g.domRestrict (LinearMap.range f))) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h3
  have h4 := LinearMap.ker_eq_bot.mp h3
  exact congrArg Subtype.val (@h4 ⟨v, hv⟩ ⟨v', hv'⟩ hg)

end

end SsmOneFamily
