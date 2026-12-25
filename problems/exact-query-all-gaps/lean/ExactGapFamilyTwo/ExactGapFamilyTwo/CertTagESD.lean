import ExactGapFamilyTwo.CertTag
import ExactGapFamilyTwo.ESplit

/-!
# Tagged certificates of the degree-two subjects `ESD_k(m)`

`ESD_k(m)` (`ESplit.lean`, `BaseESDAll k m a`) is decided in the tagged level calculus
(`NestedTag.lean`) exactly as `GS(d)` (`NestedTagGS.lean`, `CertTag.lean`), with three changes: the
start is the degree-two kernel `(a + s s') (α + (1 - α) / m ^ 2 · s s')` at level `0`, the accepting
values are `x_p + x_q + s = m + 2 - 2 k`, and the chain has `m - k - 1` queries. A tagged chain
gives `BaseESDAll k m a` (`baseESDAll_of_tagCert`), and so do three Boolean checks on rational data
(`baseESDAll_of_dataCert`). The certificate (the weights `a`, `α` and the steps) is the subject of
the implication; its satisfiability witnesses are the fixed certificates of the data modules.

Main results: `baseESDAll_of_tagCert`, `endOK_of_endQE`, `baseESDAll_of_dataCert`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

/-- The start `(a + s s') (α + (1 - α) / m ^ 2 · s s')` of `ESD_k(m)`. -/
noncomputable def startE (m : ℕ) (a α : ℝ) : TFun (Fin 3) := fun _ _ s s' =>
  (a + s * s') * (α + (1 - α) / (m : ℝ) ^ 2 * (s * s'))

/-- The accepting values of `ESD_k(m)`. -/
def accE3 (k m : ℕ) (θ : Fin 3) (s : ℝ) : Prop := cp3 θ + cq3 θ + s = (m : ℝ) + 2 - 2 * (k : ℝ)

/-- **`ESD_k(m)` from a tagged certificate.** -/
theorem baseESDAll_of_tagCert (k m : ℕ) (a α : ℝ) (ha : 0 ≤ a) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (sts : List (TStep (Fin 3))) (hlen : sts.length = m - k - 1) (hV : ∀ st ∈ sts, st.Valid)
    (hC : ChainOK m cp3 cq3 [startE m a α] sts)
    (hE : EndOK m (accE3 k m) (finalS m cp3 cq3 [startE m a α] sts)) : BaseESDAll k m a := by
  intro X ι _ χ f hχ C p q r g hcard _ _ _ _ _ _ hprom hf
  classical
  refine ⟨α, 1 - α, hα0, by linarith, by ring, ?_⟩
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
      accE3 k m (tag3 (relSign χ r) p q x) (sA (relSign χ r) C x)) := by
    intro x hx
    rw [hf x hx, accE3, ← (hτ x hx).1, ← (hτ x hx).2, sA_relSign]
    simp only [relSign]
    constructor <;> intro h <;> linarith
  have hc0 : 0 ≤ (1 - α) / (m : ℝ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have hK : ∀ x y, KerT (relSign χ r) (tag3 (relSign χ r) p q) [startE m a α] C x y =
      (a + sA (relSign χ r) C x * sA (relSign χ r) C y) *
        (α + (1 - α) / (m : ℝ) ^ 2 * (sA (relSign χ r) C x * sA (relSign χ r) C y)) :=
    fun x y => by simp [KerT, startE]
  have hG : IsGram fun x y => g x * g y *
      KerT (relSign χ r) (tag3 (relSign χ r) p q) [startE m a α] C x y := by
    have h0 := ((((isGram_rank_one fun _ : X => (1 : ℝ)).smul (mul_nonneg ha hα0)).add
      ((isGram_rank_one (sA (relSign χ r) C)).smul (add_nonneg (mul_nonneg ha hc0) hα0))).add
      ((isGram_rank_one fun x => sA (relSign χ r) C x ^ 2).smul hc0)).congr g
    convert h0 using 1
    funext x y
    rw [hK]
    ring
  have key := solv_tagChain hχ' (tag3 (relSign χ r) p q) cp3 cq3 (accE3 k m) C p q g hτ hf' sts
    [startE m a α] hV hG (hcard ▸ hC) (hcard ▸ hE)
  rw [hlen] at key
  refine ((Solv.of_rel hχ r key).congr fun x => χ x r ^ (m - k - 1)).of_eq fun x y => ?_
  have hρ : (χ x r * χ y r) * (χ x r * χ y r) = 1 := by
    have h1 := hχ.sq x r
    have h2 := hχ.sq y r
    calc (χ x r * χ y r) * (χ x r * χ y r) = (χ x r * χ x r) * (χ y r * χ y r) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hT : (χ x r * χ y r) ^ (m - k - 1) * (χ x r * χ y r) ^ (m - k - 1) = 1 := by
    rw [← mul_pow, hρ, one_pow]
  rw [hK, sA_relSign, sA_relSign]
  linear_combination (g x * g y * (a * α - (1 - α) / (m : ℝ) ^ 2 * (sA χ C x * sA χ C y) ^ 2)) *
      hρ - (g x * g y * ((a + χ x r * sA χ C x * (χ y r * sA χ C y)) *
        (α + (1 - α) / (m : ℝ) ^ 2 * (χ x r * sA χ C x * (χ y r * sA χ C y))))) * hT

/-! ### Rational mirrors -/

/-- The rational start of `ESD_k(m)`. -/
def startQE (m : ℕ) (a α : ℚ) : QFun := fun _ _ s s' =>
  (a + s * s') * (α + (1 - α) / (m : ℚ) ^ 2 * (s * s'))

/-- The rational accepting values of `ESD_k(m)`. -/
def accQE (k m : ℕ) (θ : Fin 3) (s : ℚ) : Bool :=
  cpQ θ + cqQ θ + s == (m : ℚ) + 2 - 2 * (k : ℚ)

theorem accE3_cast (k m : ℕ) (θ : Fin 3) (q : ℚ) :
    accE3 k m θ (q : ℝ) ↔ accQE k m θ q = true := by
  rw [accE3, accQE, beq_iff_eq, cp3_cast, cq3_cast, ← Rat.cast_inj (α := ℝ)]
  push_cast
  rfl

/-- The end check of `ESD_k(m)`. -/
def endQE (k n J : ℕ) (Ps : List QFun) : Bool :=
  decide (Ps.length ≤ J) && ptsAll n J fun j θ θ' s s' =>
    accQE k n θ s == accQE k n θ' s' || Ps.getD j qzero θ θ' s s' == 0

theorem endOK_of_endQE {k n J : ℕ} {Ps : List (TFun (Fin 3))} {Ps' : List QFun}
    (hP : List.Forall₂ RF Ps Ps') (h : endQE k n J Ps' = true) : EndOK n (accE3 k n) Ps := by
  simp only [endQE, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, h⟩ := h
  intro j θ θ' s s' hs hs' hne
  by_cases hj : j < J
  · obtain ⟨i, hi, rfl⟩ := adm_cast hs
    obtain ⟨i', hi', rfl⟩ := adm_cast hs'
    have e := ptsAll_spec h hj θ θ' hi hi'
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at e
    rcases e with e | e
    · exact absurd (by rw [accE3_cast, accE3_cast, e]) hne
    · rw [rf_getD hP j θ θ', e, Rat.cast_zero]
  · have l1 := hP.length_eq
    rw [List.getD_eq_default _ _ (by omega)]
    rfl

/-- **`ESD_k(m)` from a checked rational certificate**: three Boolean checks on the data. -/
theorem baseESDAll_of_dataCert (k m J : ℕ) (a α : ℚ) (ha : 0 ≤ a) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (Ds : List DStep) (hlen : Ds.length = m - k - 1) (hV : Ds.all validQ = true)
    (hC : chainQ m J [startQE m a α] Ds = true)
    (hE : endQE k m J (finalQ m [startQE m a α] Ds) = true) : BaseESDAll k m (a : ℝ) := by
  have hS : List.Forall₂ RF [startE m (a : ℝ) (α : ℝ)] [startQE m a α] :=
    List.Forall₂.cons (fun _ _ s s' => by simp only [startE, startQE]; push_cast; ring)
      List.Forall₂.nil
  refine baseESDAll_of_tagCert k m a α (by exact_mod_cast ha) (by exact_mod_cast hα0)
    (by exact_mod_cast hα1) (Ds.map (DStep.toT m)) (by rw [List.length_map, hlen]) ?_
    (chainOK_of_chainQ m J Ds hS hC) (endOK_of_endQE (rf_final m Ds hS) hE)
  intro st hst
  obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hst
  exact valid_of_validQ m D (List.all_eq_true.1 hV D hD)

/-! ### The end check split by level and by tags -/

/-- The test of `endQE` at one point. -/
def endPE (k n : ℕ) (Ps : List QFun) (j : ℕ) (θ θ' : Fin 3) (s s' : ℚ) : Bool :=
  accQE k n θ s == accQE k n θ' s' || Ps.getD j qzero θ θ' s s' == 0

/-- **`endQE` from the length and the levels.** -/
theorem endQE_of_levels {k n J : ℕ} {Ps : List QFun} (hl : decide (Ps.length ≤ J) = true)
    (h : (List.range' 0 J).all (ptsLev n (endPE k n Ps)) = true) : endQE k n J Ps = true := by
  unfold endQE
  rw [hl, Bool.true_and]
  exact ptsAll_of_levels h

end ExactGapFamilyTwo
