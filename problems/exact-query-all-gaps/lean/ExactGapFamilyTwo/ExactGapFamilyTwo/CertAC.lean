import ExactGapFamilyTwo.CertESD
import ExactGapFamilyTwo.PqLast

/-!
# Certificates of the row `k = 0` on the variables of `C` alone (`AC(m)`)

`AC(m)` (`PqLast.lean`) decides the test `fC` (every sign of `C` equals the reference sign)
with `m - 2` queries from the degree-two kernel `(a + s s') (α + (1 - α) / m ^ 2 · s s')` of the
sums `s` of the signs of `C` relative to the reference. Relative to the reference, an input is read
through its pattern of signs on `C` (all `2 ^ m` sign lists, `allSigns m`, with no promise), and
a certificate is a chain of weighted rank-one tables over these patterns (`Cert.lean`), checked by
`chainOK`, `startKOK` and `nonnegOK`.

* `sigC`, `accC`, `sCc`, `k0C`: the signs, the accepting pattern, the sum, the start kernel.
* `pidxC`, `eidxC`: the pattern of an input and the queried variables (`0` the reference).
* `baseACAll_of_cert`: three checks give `BaseACAll m a`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Cert

/-- The sign of the index `j` on the pattern `u` of `C` (`0` the reference, `1 + l` = `c_l`). -/
def sigC (m : ℕ) (u j : ℕ) : ℚ := if j = 0 then 1 else (((allSigns m).getD u []).getD (j - 1) 0 : ℤ)

/-- The accepting pattern of `AC(m)`: every sign of `C` equals the reference sign. -/
def accC (m : ℕ) (u : ℕ) : Bool := ((allSigns m).getD u []).sum == (m : ℤ)

/-- The sum of the pattern `u` of `C`. -/
def sCc (m u : ℕ) : ℚ := (((allSigns m).getD u []).sum : ℤ)

/-- The start kernel of `AC(m)` on the patterns `u`, `v`. -/
def k0C (m : ℕ) (a α : ℚ) (u v : ℕ) : ℚ :=
  (a + sCc m u * sCc m v) * (α + (1 - α) / (m : ℚ) ^ 2 * (sCc m u * sCc m v))

variable {X ι : Type}

/-- The index of the pattern of signs of an input on the list `cl`. -/
noncomputable def pidxC (m : ℕ) (χ : X → ι → ℝ) (cl : List ι) (x : X) : ℕ :=
  (allSigns m).idxOf (cl.map (sz χ x))

theorem svC_mem (χ : X → ι → ℝ) {cl : List ι} {m : ℕ} (hm : cl.length = m) (x : X) :
    cl.map (sz χ x) ∈ allSigns m := by
  have h1 := mem_allSigns (cl.map (sz χ x)) fun z hz => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hz
    exact sz_sign χ x i
  rwa [List.length_map, hm] at h1

theorem getD_pidxC (χ : X → ι → ℝ) {cl : List ι} {m : ℕ} (hm : cl.length = m) (x : X) :
    (allSigns m).getD (pidxC m χ cl x) [] = cl.map (sz χ x) := by
  have hmem := svC_mem χ hm x
  unfold pidxC
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]

/-- The index map of `AC(m)`: `0` the reference, `1 + l` = `c_l`. -/
def eidxC (cl : List ι) : ℕ → Option ι
  | 0 => none
  | j + 1 => cl[j]?

theorem sgn_eidxC {χ : X → ι → ℝ} (hχ : IsSign χ) {cl : List ι} {m : ℕ} (hm : cl.length = m)
    (x : X) : ∀ j < m + 1, sgn χ x (eidxC cl j) = (sigC m (pidxC m χ cl x) j : ℝ) := by
  have hget := getD_pidxC χ hm x
  intro j hj
  match j, hj with
  | 0, _ => simp [eidxC, sgn, sigC]
  | l + 1, hl =>
    have hl' : l < cl.length := by omega
    unfold sigC
    rw [if_neg (by omega), hget]
    simp [eidxC, sgn, List.getElem?_eq_getElem hl', sz_cast hχ]

/-- The sum of the pattern of an input is the sum of its signs on `C`. -/
theorem sCc_pidxC {χ : X → ι → ℝ} (hχ : IsSign χ) {C : Finset ι} {m : ℕ}
    (hm : C.toList.length = m) (x : X) : (sCc m (pidxC m χ C.toList x) : ℝ) = sA χ C x := by
  unfold sCc
  rw [getD_pidxC χ hm x, Rat.cast_intCast, Int.cast_list_sum, List.map_map,
    Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun i _ => sz_cast hχ x i

theorem acc_pidxC {χ : X → ι → ℝ} (hχ : IsSign χ) {C : Finset ι} {m : ℕ}
    (hm : C.toList.length = m) (x : X) {f : X → Bool} (hfx : f x = true ↔ sA χ C x = (m : ℝ)) :
    f x = accC m (pidxC m χ C.toList x) := by
  have hsum : ((((allSigns m).getD (pidxC m χ C.toList x) []).sum : ℤ) : ℝ) = sA χ C x := by
    have h1 := sCc_pidxC hχ hm x
    unfold sCc at h1
    rwa [Rat.cast_intCast] at h1
  rw [Bool.eq_iff_iff, hfx, accC, beq_iff_eq, ← hsum]
  constructor <;> intro h <;> exact_mod_cast h

/-- **A checked certificate of `AC(m)` gives `AC(m)` in every model of signs.** -/
theorem baseACAll_of_cert {m : ℕ} (a α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (Ss : List (List Block)) (hT : Ss.length = m - 2)
    (hc : chainOK (sigC m) (m + 1) (allSigns m).length (accC m) Ss = true)
    (h0 : startKOK (allSigns m).length (k0C m a α) (Ss.headD []) = true)
    (hnn : nonnegOK Ss = true) : BaseACAll m (a : ℝ) := by
  cases Ss with
  | nil => simp [chainOK] at hc
  | cons S rest =>
  intro X ι _ χ hχ C r g hC _
  classical
  have hα0' : (0 : ℝ) ≤ α := by exact_mod_cast hα0
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  refine ⟨α, 1 - α, hα0', by linarith, by ring, ?_⟩
  have hχr : IsSign (relSign χ r) := hχ.rel r
  have hm : C.toList.length = m := by rw [Finset.length_toList, hC]
  let h : X → ℝ := fun x => g x * χ x r ^ (rest.length + 1)
  have key := solv_of_certK (χ := relSign χ r) (f := fC χ C r m) h
    (pidxC m (relSign χ r) C.toList) (sigC m) (eidxC C.toList) (m + 1) (allSigns m).length
    (accC m) (k0C m a α)
    (fun x _ => List.idxOf_lt_length_of_mem (svC_mem (relSign χ r) hm x))
    (fun x _ => sgn_eidxC hχr hm x)
    (fun x _ => acc_pidxC hχr hm x (by
      rw [sA_relSign]
      simp only [fC, decide_eq_true_iff]))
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
      (h x * h y * (k0C m a α (pidxC m (relSign χ r) C.toList x)
        (pidxC m (relSign χ r) C.toList y) : ℝ)) =
      g x * g y * (k0C m a α (pidxC m (relSign χ r) C.toList x)
        (pidxC m (relSign χ r) C.toList y) : ℝ) by rw [← hgg]; ring]
  have sx := sCc_pidxC hχr hm x
  have sy := sCc_pidxC hχr hm y
  rw [sA_relSign] at sx sy
  simp only [k0C]
  push_cast
  rw [sx, sy]
  have hρ : (χ x r * χ y r) * (χ x r * χ y r) = 1 := by
    calc (χ x r * χ y r) * (χ x r * χ y r) = (χ x r * χ x r) * (χ y r * χ y r) := by ring
      _ = 1 := by rw [e1, e2, one_mul]
  linear_combination g x * g y * ((a : ℝ) * α - (1 - (α : ℝ)) / (m : ℝ) ^ 2 *
    (sA χ C x * sA χ C y) ^ 2) * hρ

end ExactGapFamilyTwo.Cert
