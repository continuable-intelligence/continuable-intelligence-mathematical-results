import ExactGapFamilyTwo.Cert
import ExactGapFamilyTwo.ESplit

/-!
# Certificates of the degree-two subjects `ESD_k(m)` on sign patterns

`Cert.lean` checks a chain of weighted rank-one tables over the patterns of `pats m` that starts
from the constant kernel `1`. The subject `ESD_k(m)` (`ESplit.lean`) starts from the degree-two
kernel `(a + s s') (α + (1 - α) / m ^ 2 · s s')` of the sums `s` of the signs of `C` relative to
the reference. Here the start check compares the first state with that kernel on all pairs of
patterns, and a checked certificate gives `ESD_k(m)` in every model of signs.

* `sCq`, `k0E`: the sum of the `C` entries of a pattern, the start kernel on patterns.
* `startKOK`: the start check against a kernel `k0`.
* `solv_of_certK`: a checked certificate decides `f` from the kernel `h x h y k0(π x, π y)`.
* `baseESDAll_of_cert`: three checks give `BaseESDAll k m a`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Cert

/-- The sum of the `C` entries of the pattern `u` (its entries after `p` and `q`). -/
def sCq (m u : ℕ) : ℚ := ((((pats m).getD u []).drop 2).sum : ℤ)

/-- The start kernel of `ESD_k(m)` on the patterns `u`, `v`. -/
def k0E (m : ℕ) (a α : ℚ) (u v : ℕ) : ℚ :=
  (a + sCq m u * sCq m v) * (α + (1 - α) / (m : ℚ) ^ 2 * (sCq m u * sCq m v))

/-- The start: the state of the first step is the kernel `k0` on all pairs of patterns. -/
def startKOK (P : ℕ) (k0 : ℕ → ℕ → ℚ) (S : List Block) : Bool :=
  allPairs P fun a b => stateQ S a b == k0 a b

variable {X ι : Type}

/-- **A checked certificate decides `f` from the kernel `h x h y k0(π x, π y)`.** -/
theorem solv_of_certK [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} (h : X → ℝ) (π : X → ℕ)
    (sig : ℕ → ℕ → ℚ) (e : ℕ → Option ι) (n P : ℕ) (acc : ℕ → Bool) (k0 : ℕ → ℕ → ℚ)
    (hπ : ∀ x, h x ≠ 0 → π x < P)
    (hs : ∀ x, h x ≠ 0 → ∀ j < n, sgn χ x (e j) = (sig (π x) j : ℝ))
    (hf : ∀ x, h x ≠ 0 → f x = acc (π x)) (S : List Block) (rest : List (List Block))
    (hc : chainOK sig n P acc (S :: rest) = true) (h0 : startKOK P k0 S = true)
    (hnn : nonnegOK (S :: rest) = true) :
    Solv χ f (rest.length + 1) fun x y => h x * h y * (k0 (π x) (π y) : ℝ) := by
  refine (solv_chain h π sig e n P acc hπ hs hf rest S hc (nonnegOK_spec hnn)).of_eq fun x y => ?_
  rw [Kst_eq]
  by_cases hx : h x = 0
  · simp [hx]
  by_cases hy : h y = 0
  · simp [hy]
  have h1 := allPairs_spec h0 (hπ x hx) (hπ y hy)
  simp only [beq_iff_eq] at h1
  rw [h1]

/-- The sum of the `C` entries of the pattern of an input is the sum of its signs on `C`. -/
theorem sCq_pidx {χ : X → ι → ℝ} (hχ : IsSign χ) {p q : ι} {C : Finset ι} {m : ℕ}
    (hm : C.toList.length = m) {x : X} (hpq : χ x p = 1 ∨ χ x q = 1) :
    (sCq m (pidx m χ p q C.toList x) : ℝ) = sA χ C x := by
  have hd : ((pats m).getD (pidx m χ p q C.toList x) []).drop 2 = C.toList.map (sz χ x) := by
    rw [getD_pidx hχ hm hpq]
    simp [sv]
  unfold sCq
  rw [hd, Rat.cast_intCast, Int.cast_list_sum, List.map_map, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun i _ => sz_cast hχ x i

theorem sA_relSign (χ : X → ι → ℝ) (r : ι) (C : Finset ι) (x : X) :
    sA (relSign χ r) C x = χ x r * sA χ C x := by
  simp only [sA, relSign, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **A checked certificate of `ESD_k(m)` gives `ESD_k(m)` in every model of signs.** -/
theorem baseESDAll_of_cert {k m : ℕ} (a α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (Ss : List (List Block)) (hT : Ss.length = m - k - 1)
    (hc : chainOK (sigE m) (m + 3) (pats m).length (accE m k) Ss = true)
    (h0 : startKOK (pats m).length (k0E m a α) (Ss.headD []) = true) (hnn : nonnegOK Ss = true) :
    BaseESDAll k m (a : ℝ) := by
  cases Ss with
  | nil => simp [chainOK] at hc
  | cons S rest =>
  intro X ι _ χ f hχ C p q r g hC _ _ _ _ _ _ hprom hacc
  classical
  have hα0' : (0 : ℝ) ≤ α := by exact_mod_cast hα0
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  refine ⟨α, 1 - α, hα0', by linarith, by ring, ?_⟩
  have hχr : IsSign (relSign χ r) := hχ.rel r
  have hm : C.toList.length = m := by rw [Finset.length_toList, hC]
  let h : X → ℝ := fun x => g x * χ x r ^ (rest.length + 1)
  have hg : ∀ x, h x ≠ 0 → g x ≠ 0 := fun x hx => left_ne_zero_of_mul hx
  have hprom' : ∀ x, h x ≠ 0 → relSign χ r x p = 1 ∨ relSign χ r x q = 1 := by
    intro x hx
    rcases hprom x (hg x hx) with h1 | h1
    · exact Or.inl (by simp only [relSign, h1]; exact hχ.sq x r)
    · exact Or.inr (by simp only [relSign, h1]; exact hχ.sq x r)
  have key := solv_of_certK (χ := relSign χ r) (f := f) h (pidx m (relSign χ r) p q C.toList)
    (sigE m) (eidx p q C.toList) (m + 3) (pats m).length (accE m k) (k0E m a α)
    (fun x hx => List.idxOf_lt_length_of_mem (sv_mem hχr hm (hprom' x hx)))
    (fun x hx => sgn_eidx hχr hm (hprom' x hx))
    (fun x hx => acc_pidx hχr hm (hprom' x hx) (by
      rw [hacc x (hg x hx)]
      have e : relSign χ r x p + relSign χ r x q + sA (relSign χ r) C x =
          χ x r * (χ x p + χ x q + sA χ C x) := by
        simp only [relSign, sA, ← Finset.sum_mul]
        ring
      rw [e]))
    S rest hc h0 hnn
  have h1 := Solv.of_rel hχ r key
  rw [← hT]
  refine h1.of_eq fun x y => ?_
  have e1 := hχ.sq x r
  have e2 := hχ.sq y r
  have hgg : (χ x r * χ y r) ^ ((rest.length + 1)) * (h x * h y) = g x * g y := by
    calc (χ x r * χ y r) ^ ((rest.length + 1)) * (h x * h y) =
          g x * g y * ((χ x r * χ x r) ^ (rest.length + 1) *
            (χ y r * χ y r) ^ (rest.length + 1)) := by
          simp only [h]
          ring
      _ = g x * g y := by rw [e1, e2]; simp
  rw [show (χ x r * χ y r) ^ ((rest.length + 1)) *
      (h x * h y * (k0E m a α (pidx m (relSign χ r) p q C.toList x)
        (pidx m (relSign χ r) p q C.toList y) : ℝ)) =
      g x * g y * (k0E m a α (pidx m (relSign χ r) p q C.toList x)
        (pidx m (relSign χ r) p q C.toList y) : ℝ) by rw [← hgg]; ring]
  by_cases gx : g x = 0
  · simp [gx]
  by_cases gy : g y = 0
  · simp [gy]
  have hx : h x ≠ 0 := mul_ne_zero gx (pow_ne_zero _ (by intro h0; rw [h0] at e1; simp at e1))
  have hy : h y ≠ 0 := mul_ne_zero gy (pow_ne_zero _ (by intro h0; rw [h0] at e2; simp at e2))
  have sx := sCq_pidx hχr hm (hprom' x hx)
  have sy := sCq_pidx hχr hm (hprom' y hy)
  rw [sA_relSign] at sx sy
  simp only [k0E]
  push_cast
  rw [sx, sy]
  have hρ : (χ x r * χ y r) * (χ x r * χ y r) = 1 := by
    calc (χ x r * χ y r) * (χ x r * χ y r) = (χ x r * χ x r) * (χ y r * χ y r) := by ring
      _ = 1 := by rw [e1, e2, one_mul]
  linear_combination g x * g y * ((a : ℝ) * α - (1 - (α : ℝ)) / (m : ℝ) ^ 2 *
    (sA χ C x * sA χ C y) ^ 2) * hρ

end ExactGapFamilyTwo.Cert
