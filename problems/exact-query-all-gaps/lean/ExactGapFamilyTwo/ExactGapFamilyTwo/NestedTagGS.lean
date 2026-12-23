import ExactGapFamilyTwo.NestedTag

/-!
# `GS(d)` from a tagged certificate

The tags are the configurations of the relative signs of `p, q`: `0 ↦ (1, 1)`, `1 ↦ (1, -1)`,
`2 ↦ (-1, 1)`. A tagged chain from the start `a + s s'` whose last kernel vanishes between
`x_p + x_q + s = d - 2` and its negation gives `BaseGSAll d` (`baseGSAll_of_tagCert`), through the
relative model (`Solv.of_rel`) and a congruence by `x_r` (`Solv.congr`). The certificate (the weight
`a` and the steps) is the subject of the implication.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

/-- The relative sign of `p` in each configuration. -/
def cp3 (θ : Fin 3) : ℝ := if θ = 2 then -1 else 1

/-- The relative sign of `q` in each configuration. -/
def cq3 (θ : Fin 3) : ℝ := if θ = 1 then -1 else 1

/-- The configuration of the signs of `p, q`. -/
noncomputable def tag3 {X ι : Type} (χ : X → ι → ℝ) (p q : ι) (x : X) : Fin 3 :=
  if χ x p = 1 then (if χ x q = 1 then 0 else 1) else 2

/-- The start `a + s s'`. -/
def startT (a : ℝ) : TFun (Fin 3) := fun _ _ s s' => a + s * s'

/-- The accepting values of `GS(d)`. -/
def accGS (d : ℕ) (θ : Fin 3) (s : ℝ) : Prop := cp3 θ + cq3 θ + s = (d : ℝ) - 2

theorem sA_relSign {X ι : Type} (χ : X → ι → ℝ) (r : ι) (C : Finset ι) (x : X) :
    sA (relSign χ r) C x = χ x r * sA χ C x := by
  simp only [sA, relSign, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **`GS(d)` from a tagged certificate.** -/
theorem baseGSAll_of_tagCert (d : ℕ) (a : ℝ) (ha : 0 ≤ a) (sts : List (TStep (Fin 3)))
    (hlen : sts.length = d - 2) (hV : ∀ st ∈ sts, st.Valid)
    (hC : ChainOK d cp3 cq3 [startT a] sts)
    (hE : EndOK d (accGS d) (finalS d cp3 cq3 [startT a] sts)) : BaseGSAll d := by
  intro X ι _ χ f hχ C p q r g hcard _ _ _ _ _ _ hprom hf
  classical
  refine ⟨a, ha, ?_⟩
  have hχ' := hχ.rel r
  have hτ : ∀ x, g x ≠ 0 → relSign χ r x p = cp3 (tag3 (relSign χ r) p q x) ∧
      relSign χ r x q = cq3 (tag3 (relSign χ r) p q x) := by
    intro x hx
    have h1 : relSign χ r x p = 1 ∨ relSign χ r x q = 1 := by
      rcases hprom x hx with h | h
      · left; simp only [relSign, h]; exact hχ.sq x r
      · right; simp only [relSign, h]; exact hχ.sq x r
    rcases hχ' x p with hp1 | hp1 <;> rcases hχ' x q with hq1 | hq1
    · norm_num [tag3, hp1, hq1, cp3, cq3, Fin.ext_iff]
    · norm_num [tag3, hp1, hq1, cp3, cq3, Fin.ext_iff]
    · norm_num [tag3, hp1, hq1, cp3, cq3, Fin.ext_iff]
    · rw [hp1, hq1] at h1
      norm_num at h1
  have hf' : ∀ x, g x ≠ 0 → (f x = true ↔
      accGS d (tag3 (relSign χ r) p q x) (sA (relSign χ r) C x)) := by
    intro x hx
    rw [hf x hx, accGS, ← (hτ x hx).1, ← (hτ x hx).2, sA_relSign]
    simp only [relSign]
    constructor <;> intro h <;> linarith
  have hK : ∀ x y, KerT (relSign χ r) (tag3 (relSign χ r) p q) [startT a] C x y =
      a + sA (relSign χ r) C x * sA (relSign χ r) C y := fun x y => by simp [KerT, startT]
  have hG : IsGram fun x y => g x * g y *
      KerT (relSign χ r) (tag3 (relSign χ r) p q) [startT a] C x y := by
    have h0 := ((isGram_rank_one fun _ : X => Real.sqrt a).add
      (isGram_rank_one (sA (relSign χ r) C))).congr g
    simpa only [hK, Real.mul_self_sqrt ha] using h0
  have key := solv_tagChain hχ' (tag3 (relSign χ r) p q) cp3 cq3 (accGS d) C p q g hτ hf' sts
    [startT a] hV hG (hcard ▸ hC) (hcard ▸ hE)
  rw [hlen] at key
  refine ((Solv.of_rel hχ r key).congr fun x => χ x r * χ x r ^ (d - 2)).of_eq fun x y => ?_
  have hρ : (χ x r * χ y r) * (χ x r * χ y r) = 1 := by
    have h1 := hχ.sq x r
    have h2 := hχ.sq y r
    calc (χ x r * χ y r) * (χ x r * χ y r) = (χ x r * χ x r) * (χ y r * χ y r) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hT : (χ x r * χ y r) ^ (d - 2) * (χ x r * χ y r) ^ (d - 2) = 1 := by
    rw [← mul_pow, hρ, one_pow]
  rw [hK, sA_relSign, sA_relSign]
  linear_combination (-(g x * g y * (a * (χ x r * χ y r) +
    sA χ C x * sA χ C y * (χ x r * χ y r) ^ 2))) * hT -
      (g x * g y * sA χ C x * sA χ C y) * hρ

end ExactGapFamilyTwo
