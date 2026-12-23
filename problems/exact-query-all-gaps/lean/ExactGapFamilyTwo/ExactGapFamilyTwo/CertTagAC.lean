import ExactGapFamilyTwo.CertTagESD
import ExactGapFamilyTwo.BaseAC5

/-!
# The row `AC(m)` in the tagged level calculus, and the two-level step

`AC(m)` (`PqLast.lean`, `BaseACAll m a`) decides the test `fC` (every sign of `C` equals the
reference sign) with `m - 2` queries from the degree-two kernel
`(a + s s') (α + (1 - α) / m ^ 2 · s s')`. Relative to the reference `r`, the reference itself is a
variable of constant sign `1`; with the constant tag and `p = q = r` the tagged level calculus of
`NestedTag.lean` decides `AC(m)` exactly as it decides `ESD_k(m)` (`CertTagESD.lean`): a chain of
`m - 2` tagged queries from the start `startE m a α` whose last levels vanish between the accepting
value `s = m` and every other admissible value gives `BaseACAll m a` (`baseACAll_of_tagCert`).
Unlike the pattern certificates of `CertAC.lean` (`2 ^ m` patterns), the level functions may be
closed forms in `m`, so this is the form a certificate uniform in `m` takes.

The two-level step: a level-0 queried
term `(c, u, v)` on `n` variables carries the level-0 amplitude `B = n u + s v` and the level-1
amplitude `V = v` (`preT_single`); the query exchanges `u` and `v` and acts on `(B, V)` by the
reflection `Mq(s) = (1 / n) [[s, n ^ 2 - s ^ 2], [1, -s]]` (`mq_swap`), an involution
(`mq_invol`) that keeps `B ^ 2 + (n ^ 2 - s ^ 2) V ^ 2` (`mq_norm`).

Main results: `baseACAll_of_tagCert`, `baseACAll_two_four` (satisfiability witness of its
hypotheses), `esd0_one_of_tagAC`, `preT_single`, `mq_swap`, `mq_invol`, `mq_norm`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

/-- The accepting value of `AC(m)`: the sum of the signs of `C` relative to the reference is `m`. -/
def accAC (m : ℕ) (_ : Fin 3) (s : ℝ) : Prop := s = (m : ℝ)

/-- **`AC(m)` from a tagged certificate.** -/
theorem baseACAll_of_tagCert (m : ℕ) (a α : ℝ) (ha : 0 ≤ a) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (sts : List (TStep (Fin 3))) (hlen : sts.length = m - 2) (hV : ∀ st ∈ sts, st.Valid)
    (hC : ChainOK m cp3 cq3 [startE m a α] sts)
    (hE : EndOK m (accAC m) (finalS m cp3 cq3 [startE m a α] sts)) : BaseACAll m a := by
  intro X ι _ χ hχ C r g hcard _
  classical
  refine ⟨α, 1 - α, hα0, by linarith, by ring, ?_⟩
  have hχ' := hχ.rel r
  let τ : X → Fin 3 := fun _ => 0
  have hτ : ∀ x, g x ≠ 0 → relSign χ r x r = cp3 (τ x) ∧ relSign χ r x r = cq3 (τ x) := by
    intro x _
    rw [relSign_self hχ r x]
    exact ⟨by simp [τ, cp3], by simp [τ, cq3]⟩
  have hf' : ∀ x, g x ≠ 0 → (fC χ C r m x = true ↔ accAC m (τ x) (sA (relSign χ r) C x)) := by
    intro x _
    rw [accAC, sA_relSign]
    simp only [fC, decide_eq_true_iff]
  have hc0 : 0 ≤ (1 - α) / (m : ℝ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have hK : ∀ x y, KerT (relSign χ r) τ [startE m a α] C x y =
      (a + sA (relSign χ r) C x * sA (relSign χ r) C y) *
        (α + (1 - α) / (m : ℝ) ^ 2 * (sA (relSign χ r) C x * sA (relSign χ r) C y)) :=
    fun x y => by simp [KerT, startE]
  have hG : IsGram fun x y => g x * g y * KerT (relSign χ r) τ [startE m a α] C x y := by
    have h0 := ((((isGram_rank_one fun _ : X => (1 : ℝ)).smul (mul_nonneg ha hα0)).add
      ((isGram_rank_one (sA (relSign χ r) C)).smul (add_nonneg (mul_nonneg ha hc0) hα0))).add
      ((isGram_rank_one fun x => sA (relSign χ r) C x ^ 2).smul hc0)).congr g
    convert h0 using 1
    funext x y
    rw [hK]
    ring
  have key := solv_tagChain hχ' τ cp3 cq3 (accAC m) C r r g hτ hf' sts [startE m a α] hV hG
    (hcard ▸ hC) (hcard ▸ hE)
  rw [hlen] at key
  refine ((Solv.of_rel hχ r key).congr fun x => χ x r ^ (m - 2)).of_eq fun x y => ?_
  have hρ : (χ x r * χ y r) * (χ x r * χ y r) = 1 := by
    have h1 := hχ.sq x r
    have h2 := hχ.sq y r
    calc (χ x r * χ y r) * (χ x r * χ y r) = (χ x r * χ x r) * (χ y r * χ y r) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hT : (χ x r * χ y r) ^ (m - 2) * (χ x r * χ y r) ^ (m - 2) = 1 := by
    rw [← mul_pow, hρ, one_pow]
  rw [hK, sA_relSign, sA_relSign]
  linear_combination (g x * g y * (a * α - (1 - α) / (m : ℝ) ^ 2 * (sA χ C x * sA χ C y) ^ 2)) *
      hρ - (g x * g y * ((a + χ x r * sA χ C x * (χ y r * sA χ C y)) *
        (α + (1 - α) / (m : ℝ) ^ 2 * (χ x r * sA χ C x * (χ y r * sA χ C y))))) * hT

/-- **Satisfiability witness of the hypotheses of `baseACAll_of_tagCert`** (a regression guard on
one fixed instance, not evidence): `m = 2`, `a = 4`, `α = 0`, no query; the start
`(4 + s s') s s' / 4` vanishes at `(2, 0)` and `(2, -2)`. The case split runs over the three
admissible sums of the fixed instance. -/
theorem baseACAll_two_four : BaseACAll 2 4 := by
  refine baseACAll_of_tagCert 2 4 0 (by norm_num) le_rfl (by norm_num) [] rfl
    (fun _ h => by simp at h) trivial ?_
  intro j θ θ' s s' hs hs' hne
  rcases j with _ | j
  · obtain ⟨k, hk, rfl⟩ := hs
    obtain ⟨k', hk', rfl⟩ := hs'
    norm_num at hk hk'
    simp only [finalS, List.getD_cons_zero, startE]
    interval_cases k <;> interval_cases k' <;> (try norm_num [accAC] at hne) <;> norm_num
  · simp [finalS, tzero]

/-- **`ESD0_1` from tagged certificates of `AC(m)`, `m ≥ 6`**. -/
theorem esd0_one_of_tagAC (h : ∀ m, 6 ≤ m → ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
      ∃ sts : List (TStep (Fin 3)), sts.length = m - 2 ∧ (∀ st ∈ sts, st.Valid) ∧
        ChainOK m cp3 cq3 [startE m 1 α] sts ∧
          EndOK m (accAC m) (finalS m cp3 cq3 [startE m 1 α] sts)) :
    ∀ m, 3 ≤ m → BaseESDAll 0 m 1 :=
  esd0_one_of_ACsix fun m hm => by
    obtain ⟨α, h0, h1, sts, hl, hV, hC, hE⟩ := h m hm
    exact baseACAll_of_tagCert m 1 α zero_le_one h0 h1 sts hl hV hC hE

/-! ### The two-level step -/

variable {Θ : Type}

/-- One queried level: the levels of the state are `κ + (1 / n) Σ c B B'` and `(1 / n) Σ c V V'`,
with `B = n u + s v`, `V = v`. -/
theorem preT_single (n : ℕ) (κ : TFun Θ) (W : TLevel Θ) :
    preT n κ [W] = [fun θ θ' s s' => κ θ θ' s s' + 1 / (n : ℝ) * (W.map fun a =>
      a.1 * (n * a.2.1 θ s + s * a.2.2 θ s) * (n * a.2.1 θ' s' + s' * a.2.2 θ' s')).sum,
      fun θ θ' s s' => 1 / (n : ℝ) * (W.map fun a => a.1 * a.2.2 θ s * a.2.2 θ' s').sum] := rfl

/-- The reflection `Mq(s) = (1 / n) [[s, n ^ 2 - s ^ 2], [1, -s]]` on the pair `(B, V)`. -/
noncomputable def mq (n s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((s * p.1 + (n ^ 2 - s ^ 2) * p.2) / n, (p.1 - s * p.2) / n)

/-- **The query acts on a level-0 term by `Mq(s)`**: `(n u + s v, v) ↦ (n v + s u, u)`. -/
theorem mq_swap {n : ℝ} (hn : n ≠ 0) (s u v : ℝ) :
    mq n s (n * u + s * v, v) = (n * v + s * u, u) := by
  simp only [mq, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

/-- `Mq(s)` is an involution. -/
theorem mq_invol {n : ℝ} (hn : n ≠ 0) (s : ℝ) (p : ℝ × ℝ) : mq n s (mq n s p) = p := by
  obtain ⟨b, v⟩ := p
  simp only [mq, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

/-- `Mq(s)` keeps the form `B ^ 2 + (n ^ 2 - s ^ 2) V ^ 2` (a reflection with `cos θ = s / n`). -/
theorem mq_norm {n : ℝ} (hn : n ≠ 0) (s : ℝ) (p : ℝ × ℝ) :
    (mq n s p).1 ^ 2 + (n ^ 2 - s ^ 2) * (mq n s p).2 ^ 2 =
      p.1 ^ 2 + (n ^ 2 - s ^ 2) * p.2 ^ 2 := by
  obtain ⟨b, v⟩ := p
  simp only [mq]
  field_simp
  ring

end ExactGapFamilyTwo
