import CrossRank.Frame
import CrossRank.Subspace
import CrossRank.Eval

/-! # Gram columns of the moment matrix -/

set_option autoImplicit false

namespace CrossRank

open Matrix Module
open scoped ComplexOrder

variable {q k : ℕ}

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem lineSum_split {a : ℕ → Matrix (Fin q) (Fin q) ℂ} {c : Fin q → E}
    {X Z : Fin k → Fin q → E} {R : Submodule ℂ E} {ρ : Fin q → R}
    (hρ : ∀ p, c p = along c X p + (along c Z p + ρ p))
    (hc' : ∀ j p r, inner ℂ (X j p) (c r) = a (j.1 + 1) p r)
    (hX : ∀ i j p r, inner ℂ (X i p) (X j r) = a (i.1 + 1 + (j.1 + 1)) p r)
    {f : Fin k × Fin q → ℂ} (hf : shifted k a *ᵥ f = 0) :
    ∃ z ∈ axis Z, lineSum c X f = z + (headMap ρ f : E) := by
  refine ⟨∑ p, head f p • along c Z p, Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (along_mem c Z p), ?_⟩
  have e : lineSum c X f = lineSum (fun p => along c X p + (along c Z p + ρ p)) X f :=
    congrArg (fun u => lineSum u X f) (funext hρ)
  rw [e, lineSum_add, lineSum_along hc' hX hf, zero_add]
  simp only [smul_add, Finset.sum_add_distrib]
  congr 1
  exact headMap_coe LinearMap.id ρ f

theorem lineSum_mem_iff {a : ℕ → Matrix (Fin q) (Fin q) ℂ} {c : Fin q → E}
    {X Z : Fin k → Fin q → E} {R : Submodule ℂ E} {ρ : Fin q → R}
    (hRZ : ∀ x ∈ axis Z, ∀ y ∈ R, inner ℂ x y = 0)
    (hρ : ∀ p, c p = along c X p + (along c Z p + ρ p))
    (hc' : ∀ j p r, inner ℂ (X j p) (c r) = a (j.1 + 1) p r)
    (hX : ∀ i j p r, inner ℂ (X i p) (X j r) = a (i.1 + 1 + (j.1 + 1)) p r)
    {f : Fin k × Fin q → ℂ} (hf : shifted k a *ᵥ f = 0) :
    lineSum c X f ∈ axis Z ↔ headMap ρ f = 0 := by
  obtain ⟨z, hz, e⟩ := lineSum_split hρ hc' hX hf
  rw [e]
  constructor
  · intro h
    have h1 := (Submodule.add_mem_iff_right _ hz).1 h
    exact Subtype.ext (inner_self_eq_zero.1 (hRZ _ h1 _ (headMap ρ f).2))
  · intro h
    rw [h, Submodule.coe_zero, add_zero]
    exact hz

theorem inner_lineSum_lineSum {a b : ℕ → Matrix (Fin q) (Fin q) ℂ} {c : Fin q → E}
    {X Z : Fin k → Fin q → E} {R : Submodule ℂ E} {ρ : Fin q → R}
    (hXZ : ∀ i p j r, inner ℂ (X i p) (Z j r) = 0)
    (hRX : ∀ x ∈ axis X, ∀ y ∈ R, inner ℂ x y = 0)
    (hRZ : ∀ x ∈ axis Z, ∀ y ∈ R, inner ℂ x y = 0)
    (hρ : ∀ p, c p = along c X p + (along c Z p + ρ p))
    (hρ' : ∀ p, c p = along c Z p + (along c X p + ρ p))
    (hc : ∀ j p r, inner ℂ (X j p) (c r) = a (j.1 + 1) p r)
    (hX : ∀ i j p r, inner ℂ (X i p) (X j r) = a (i.1 + 1 + (j.1 + 1)) p r)
    (hd : ∀ j p r, inner ℂ (Z j p) (c r) = b (j.1 + 1) p r)
    (hZ : ∀ i j p r, inner ℂ (Z i p) (Z j r) = b (i.1 + 1 + (j.1 + 1)) p r)
    {f g : Fin k × Fin q → ℂ} (hf : shifted k a *ᵥ f = 0) (hg : shifted k b *ᵥ g = 0) :
    inner ℂ (lineSum c X f) (lineSum c Z g) = inner ℂ (headMap ρ f) (headMap ρ g) := by
  obtain ⟨z, hz, e⟩ := lineSum_split hρ hc hX hf
  obtain ⟨x, hx, e'⟩ := lineSum_split hρ' hd hZ hg
  rw [e, e', inner_add_left, inner_add_right, inner_add_right, hRZ z hz _ (headMap ρ g).2,
    ← inner_conj_symm z x, axis_orthogonal hXZ hx hz, ← inner_conj_symm _ x,
    hRX x hx _ (headMap ρ f).2, Submodule.coe_inner]
  simp

end Space

/-! ### Dictionary -/

/-- A vector polynomial in `x` without constant term. -/
def onlyX (g : Fin k × Fin q → ℂ) : Mon k × Fin q → ℂ
  | (Sum.inl _, _) => 0
  | (Sum.inr (Sum.inl i), p) => g (i, p)
  | (Sum.inr (Sum.inr _), _) => 0

/-- A vector polynomial in `y` without constant term. -/
def onlyY (g : Fin k × Fin q → ℂ) : Mon k × Fin q → ℂ
  | (Sum.inl _, _) => 0
  | (Sum.inr (Sum.inl _), _) => 0
  | (Sum.inr (Sum.inr i), p) => g (i, p)

theorem eq_onlyX {w : Mon k × Fin q → ℂ} (h0 : ∀ p, w (Sum.inl (), p) = 0)
    (h1 : ∀ i p, w (Sum.inr (Sum.inr i), p) = 0) :
    w = onlyX fun s => w (Sum.inr (Sum.inl s.1), s.2) := by
  funext ⟨s, p⟩
  rcases s with _ | i | i
  · exact h0 p
  · rfl
  · exact h1 i p

theorem eq_onlyY {w : Mon k × Fin q → ℂ} (h0 : ∀ p, w (Sum.inl (), p) = 0)
    (h1 : ∀ i p, w (Sum.inr (Sum.inl i), p) = 0) :
    w = onlyY fun s => w (Sum.inr (Sum.inr s.1), s.2) := by
  funext ⟨s, p⟩
  rcases s with _ | i | i
  · exact h0 p
  · exact h1 i p
  · rfl

theorem topX (g v : Fin k × Fin q → ℂ) (i : Fin k) (p : Fin q) (hi : i.1 + 1 = k) :
    (polyX g + onlyY v) (Sum.inr (Sum.inl i), p) = 0 := by
  rw [Pi.add_apply]
  simp only [polyX, onlyY]
  rw [dif_neg (by omega), add_zero]

theorem topY (g v : Fin k × Fin q → ℂ) (i : Fin k) (p : Fin q) (hi : i.1 + 1 = k) :
    (polyY g + onlyX v) (Sum.inr (Sum.inr i), p) = 0 := by
  rw [Pi.add_apply]
  simp only [polyY, onlyX]
  rw [dif_neg (by omega), add_zero]

theorem mulX_poly (g v : Fin k × Fin q → ℂ) : mulX (polyX g + onlyY v) = onlyX g := by
  funext ⟨s, p⟩
  rcases s with _ | i | i
  · rfl
  · simp only [mulX, onlyX, Pi.add_apply, polyX, onlyY, add_zero]
    by_cases h : 0 < i.1
    · rw [dif_pos h, dif_pos (by omega)]
      congr 2
      exact Fin.ext (by simp only; omega)
    · rw [dif_neg h, dif_pos (by omega)]
      congr 2
      exact Fin.ext (by simp only; omega)
  · rfl

theorem mulY_poly (g v : Fin k × Fin q → ℂ) : mulY (polyY g + onlyX v) = onlyY g := by
  funext ⟨s, p⟩
  rcases s with _ | i | i
  · rfl
  · rfl
  · simp only [mulY, onlyX, Pi.add_apply, polyY, onlyY, add_zero]
    by_cases h : 0 < i.1
    · rw [dif_pos h, dif_pos (by omega)]
      congr 2
      exact Fin.ext (by simp only; omega)
    · rw [dif_neg h, dif_pos (by omega)]
      congr 2
      exact Fin.ext (by simp only; omega)

theorem poly_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (c : Fin q → E)
    (X : Fin k → Fin q → E) (g : Fin k × Fin q → ℂ) :
    ∑ p, (if h : 0 < k then g (⟨0, h⟩, p) else 0) • c p +
      ∑ i : Fin k, ∑ p, (if h : i.1 + 1 < k then g (⟨i.1 + 1, h⟩, p) else 0) • X i p =
        lineSum c X g := by
  rw [lineSum]
  cases k with
  | zero => simp
  | succ k' =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := k')
      (f := fun j => ∑ p, g (j, p) • lineCol c X j.1 p)]
    have e0 : ∑ p, (if h : (Fin.last k').1 + 1 < k' + 1 then
        g (⟨(Fin.last k').1 + 1, h⟩, p) else 0) • X (Fin.last k') p = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [dif_neg (by simp), zero_smul]
    rw [e0, add_zero]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun p _ => ?_)
    rw [dif_pos (show i.castSucc.1 + 1 < k' + 1 by simp)]
    rw [Fin.val_succ, lineCol_succ c X (show i.1 < k' + 1 by omega)]
    rfl

section Columns

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}

/-- The columns of `1`. -/
abbrev colOne (col : Mon k × Fin q → E) (p : Fin q) : E := col (Sum.inl (), p)

/-- The columns of `x, …, x^k`. -/
abbrev colX (col : Mon k × Fin q → E) (i : Fin k) (p : Fin q) : E := col (Sum.inr (Sum.inl i), p)

/-- The columns of `y, …, y^k`. -/
abbrev colY (col : Mon k × Fin q → E) (i : Fin k) (p : Fin q) : E := col (Sum.inr (Sum.inr i), p)

/-- The combination of all columns. -/
noncomputable abbrev comb (col : Mon k × Fin q → E) : (Mon k × Fin q → ℂ) →ₗ[ℂ] E :=
  Fintype.linearCombination ℂ col

theorem comb_apply (col : Mon k × Fin q → E) (f : Mon k × Fin q → ℂ) :
    comb col f = ∑ p, f (Sum.inl (), p) • colOne col p +
      (∑ i : Fin k, ∑ p, f (Sum.inr (Sum.inl i), p) • colX col i p +
        ∑ i : Fin k, ∑ p, f (Sum.inr (Sum.inr i), p) • colY col i p) := by
  rw [Fintype.linearCombination_apply, sum_mon]

theorem comb_polyX (col : Mon k × Fin q → E) (g : Fin k × Fin q → ℂ) :
    comb col (polyX g) = lineSum (colOne col) (colX col) g := by
  rw [comb_apply]
  have e : ∑ i : Fin k, ∑ p, polyX g (Sum.inr (Sum.inr i), p) • colY col i p = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => zero_smul _ _
  rw [e, add_zero]
  exact poly_sum _ _ _

theorem comb_polyY (col : Mon k × Fin q → E) (g : Fin k × Fin q → ℂ) :
    comb col (polyY g) = lineSum (colOne col) (colY col) g := by
  rw [comb_apply]
  have e : ∑ i : Fin k, ∑ p, polyY g (Sum.inr (Sum.inl i), p) • colX col i p = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => zero_smul _ _
  rw [e, zero_add]
  exact poly_sum _ _ _

theorem comb_onlyX (col : Mon k × Fin q → E) (g : Fin k × Fin q → ℂ) :
    comb col (onlyX g) = high (colX col) g := by
  rw [comb_apply, high_apply]
  simp [onlyX]

theorem comb_onlyY (col : Mon k × Fin q → E) (g : Fin k × Fin q → ℂ) :
    comb col (onlyY g) = high (colY col) g := by
  rw [comb_apply, high_apply]
  simp [onlyY]

variable {col : Mon k × Fin q → E}

theorem inner_col (hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s')
    (s : Mon k × Fin q) (f : Mon k × Fin q → ℂ) :
    inner ℂ (col s) (comb col f) = (momentMatrix k S₀ a b *ᵥ f) s := by
  rw [Fintype.linearCombination_apply, inner_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [inner_smul_right, hcol, mul_comm]

theorem inner_comb (hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s')
    (f g : Mon k × Fin q → ℂ) :
    inner ℂ (comb col f) (comb col g) = star f ⬝ᵥ (momentMatrix k S₀ a b *ᵥ g) := by
  rw [Fintype.linearCombination_apply ℂ col f, sum_inner]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [inner_smul_left, inner_col hcol]
  rfl

theorem comb_eq_zero (hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s')
    (f : Mon k × Fin q → ℂ) : comb col f = 0 ↔ momentMatrix k S₀ a b *ᵥ f = 0 := by
  constructor
  · intro h
    funext s
    rw [← inner_col hcol, h, inner_zero_right]
    rfl
  · intro h
    have h1 := inner_comb hcol f f
    rw [h, dotProduct_zero] at h1
    exact inner_self_eq_zero.1 h1

theorem high_of_recursiveX
    (hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s')
    (hr : RecursiveX k S₀ a b) {g : Fin k × Fin q → ℂ}
    (hg : lineSum (colOne col) (colX col) g ∈ axis (colY col)) : high (colX col) g = 0 := by
  rw [← range_high] at hg
  obtain ⟨v, hv⟩ := hg
  have h1 : comb col (polyX g + onlyY (-v)) = 0 := by
    rw [map_add, comb_polyX, comb_onlyY, map_neg, hv, add_neg_cancel]
  have h2 := hr _ ((comb_eq_zero hcol _).1 h1) (topX g _)
  rwa [mulX_poly, ← comb_eq_zero hcol, comb_onlyX] at h2

theorem high_of_recursiveY
    (hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s')
    (hr : RecursiveY k S₀ a b) {g : Fin k × Fin q → ℂ}
    (hg : lineSum (colOne col) (colY col) g ∈ axis (colX col)) : high (colY col) g = 0 := by
  rw [← range_high] at hg
  obtain ⟨v, hv⟩ := hg
  have h1 : comb col (polyY g + onlyX (-v)) = 0 := by
    rw [map_add, comb_polyY, comb_onlyX, map_neg, hv, add_neg_cancel]
  have h2 := hr _ ((comb_eq_zero hcol _).1 h1) (topY g _)
  rwa [mulY_poly, ← comb_eq_zero hcol, comb_onlyY] at h2

theorem mem_nullX (hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s')
    (g : Fin k × Fin q → ℂ) : g ∈ nullX k S₀ a b ↔
      g ∈ kerShifted k a ∧ lineSum (colOne col) (colX col) g ∈ axis (colY col) := by
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨w, h0, h1, h⟩
    rw [← comb_eq_zero hcol, map_add, comb_polyX, eq_onlyY h0 h1, comb_onlyY] at h
    rw [eq_neg_of_add_eq_zero_left h, ← range_high]
    exact Submodule.neg_mem _ ⟨_, rfl⟩
  · rw [← range_high] at h
    obtain ⟨v, hv⟩ := h
    refine ⟨onlyY (-v), fun _ => rfl, fun _ _ => rfl, ?_⟩
    rw [← comb_eq_zero hcol, map_add, comb_polyX, comb_onlyY, map_neg, hv, add_neg_cancel]

theorem mem_nullY (hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s')
    (g : Fin k × Fin q → ℂ) : g ∈ nullY k S₀ a b ↔
      g ∈ kerShifted k b ∧ lineSum (colOne col) (colY col) g ∈ axis (colX col) := by
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨w, h0, h1, h⟩
    rw [← comb_eq_zero hcol, map_add, comb_polyY, eq_onlyX h0 h1, comb_onlyX] at h
    rw [eq_neg_of_add_eq_zero_left h, ← range_high]
    exact Submodule.neg_mem _ ⟨_, rfl⟩
  · rw [← range_high] at h
    obtain ⟨v, hv⟩ := h
    refine ⟨onlyX (-v), fun _ => rfl, fun _ _ => rfl, ?_⟩
    rw [← comb_eq_zero hcol, map_add, comb_polyY, comb_onlyX, map_neg, hv, add_neg_cancel]

end Columns

theorem exists_gram {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hM : (momentMatrix k S₀ a b).PosSemidef) :
    ∃ col : Mon k × Fin q → EuclideanSpace ℂ (Mon k × Fin q),
      ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s' := by
  obtain ⟨N, hN⟩ := exists_factor hM
  refine ⟨fun s => WithLp.toLp 2 fun i => N i s, fun s s' => ?_⟩
  rw [hN, PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

end CrossRank
