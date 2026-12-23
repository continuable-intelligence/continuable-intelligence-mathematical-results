import DepolarizingThreshold.SoftHadamard
import DepolarizingThreshold.ConcatExact

/-! Soft concatenation with two flags. One level is the bit-flip code of three qubits after the
Hadamard exchange, decoded with the flags of its three inputs by one fixed table; on flagged Pauli
laws it is an exact cubic map with nonnegative coefficients. Its monotonicity on the nonnegative
orthant carries a fixed outward-rounded table of eight levels at `p = 8/100` into the box where
the hard levels contract, which gives the positive capacity of `D_{8/100}`. -/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

/-- A flagged Pauli law: the weights of `I, X, Y, Z` with flag `0` and with flag `1`. -/
structure FlagLaw where
  i0 : ℝ
  x0 : ℝ
  y0 : ℝ
  z0 : ℝ
  i1 : ℝ
  x1 : ℝ
  y1 : ℝ
  z1 : ℝ

/-- The weight of the flag `f`. -/
def softW (v : FlagLaw) (f : Fin 2) : ℝ :=
  if f = 0 then v.i0 + v.x0 + v.y0 + v.z0 else v.i1 + v.x1 + v.y1 + v.z1

/-- The weighted eigenvalue of `X` in the block of the flag `f`. -/
def softX (v : FlagLaw) (f : Fin 2) : ℝ :=
  if f = 0 then v.i0 + v.x0 - v.y0 - v.z0 else v.i1 + v.x1 - v.y1 - v.z1

/-- The weighted eigenvalue of `Y` in the block of the flag `f`. -/
def softY (v : FlagLaw) (f : Fin 2) : ℝ :=
  if f = 0 then v.i0 - v.x0 + v.y0 - v.z0 else v.i1 - v.x1 + v.y1 - v.z1

/-- The weighted eigenvalue of `Z` in the block of the flag `f`. -/
def softZ (v : FlagLaw) (f : Fin 2) : ℝ :=
  if f = 0 then v.i0 - v.x0 - v.y0 + v.z0 else v.i1 - v.x1 - v.y1 + v.z1

/-- The flag block of a flagged Pauli law. -/
noncomputable def softKer (v : FlagLaw) (f : Fin 2) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  weightedPauliKer (softW v f) (softX v f) (softY v f) (softZ v f)

/-- The fixed decision table: correct the complement of `x_s` exactly when `s ≠ 0`, the flag of
the flipped site is `0` and both other flags are `1`. -/
def softT (f : Fin 3 → Fin 2) (s : Fin 4) : Fin 2 :=
  if s ≠ 0 ∧ f 0 + bitFlipPattern s 0 = 1 ∧ f 1 + bitFlipPattern s 1 = 1 ∧
      f 2 + bitFlipPattern s 2 = 1 then 1 else 0

/-- The output flag: `1` exactly when the syndrome is nonzero. -/
def softG (_f : Fin 3 → Fin 2) (s : Fin 4) : Fin 2 :=
  if s = 0 then 0 else 1

/-- The two-flag soft level in probability coordinates (exact polynomials, all coefficients
nonnegative). -/
noncomputable def softLevel (v : FlagLaw) : FlagLaw where
  i0 :=
    3 * v.i1 * v.x1 ^ 2 + 3 * v.i0 * v.x1 ^ 2 + 6 * v.x0 * v.i1 * v.x1 + 6 * v.i0 * v.x0 * v.x1
      + v.i1 ^ 3 + 3 * v.i0 * v.i1 ^ 2 + 3 * v.x0 ^ 2 * v.i1 + 3 * v.i0 ^ 2 * v.i1
      + 3 * v.i0 * v.x0 ^ 2 + v.i0 ^ 3
  x0 :=
    v.z1 ^ 3 + 3 * v.z0 * v.z1 ^ 2 + 3 * v.y1 ^ 2 * v.z1 + 6 * v.y0 * v.y1 * v.z1
      + 3 * v.z0 ^ 2 * v.z1 + 3 * v.y0 ^ 2 * v.z1 + 3 * v.z0 * v.y1 ^ 2 + 6 * v.y0 * v.z0 * v.y1
      + v.z0 ^ 3 + 3 * v.y0 ^ 2 * v.z0
  y0 :=
    3 * v.y1 * v.z1 ^ 2 + 3 * v.y0 * v.z1 ^ 2 + 6 * v.z0 * v.y1 * v.z1 + 6 * v.y0 * v.z0 * v.z1
      + v.y1 ^ 3 + 3 * v.y0 * v.y1 ^ 2 + 3 * v.z0 ^ 2 * v.y1 + 3 * v.y0 ^ 2 * v.y1
      + 3 * v.y0 * v.z0 ^ 2 + v.y0 ^ 3
  z0 :=
    v.x1 ^ 3 + 3 * v.x0 * v.x1 ^ 2 + 3 * v.i1 ^ 2 * v.x1 + 6 * v.i0 * v.i1 * v.x1
      + 3 * v.x0 ^ 2 * v.x1 + 3 * v.i0 ^ 2 * v.x1 + 3 * v.x0 * v.i1 ^ 2 + 6 * v.i0 * v.x0 * v.i1
      + v.x0 ^ 3 + 3 * v.i0 ^ 2 * v.x0
  i1 :=
    3 * v.i0 * v.z1 ^ 2 + 6 * v.x0 * v.y1 * v.z1 + 3 * v.x1 ^ 2 * v.z1 + 6 * v.x0 * v.x1 * v.z1
      + 3 * v.i1 ^ 2 * v.z1 + 6 * v.i0 * v.i1 * v.z1 + 3 * v.x0 ^ 2 * v.z1 + 3 * v.i0 ^ 2 * v.z1
      + 3 * v.i0 * v.y1 ^ 2 + 6 * v.i1 * v.x1 * v.y1 + 6 * v.i0 * v.x1 * v.y1
      + 6 * v.x0 * v.i1 * v.y1 + 6 * v.i0 * v.x0 * v.y1 + 6 * v.x0 * v.z0 * v.x1
      + 6 * v.i0 * v.y0 * v.x1 + 6 * v.i0 * v.z0 * v.i1 + 6 * v.x0 * v.y0 * v.i1
      + 3 * v.x0 ^ 2 * v.z0 + 3 * v.i0 ^ 2 * v.z0 + 6 * v.i0 * v.x0 * v.y0
  x1 :=
    3 * v.i1 * v.z1 ^ 2 + 6 * v.x1 * v.y1 * v.z1 + 6 * v.y0 * v.x1 * v.z1 + 6 * v.z0 * v.i1 * v.z1
      + 6 * v.i0 * v.z0 * v.z1 + 6 * v.x0 * v.y0 * v.z1 + 3 * v.i1 * v.y1 ^ 2
      + 6 * v.z0 * v.x1 * v.y1 + 6 * v.y0 * v.i1 * v.y1 + 6 * v.x0 * v.z0 * v.y1
      + 6 * v.i0 * v.y0 * v.y1 + 3 * v.z0 * v.x1 ^ 2 + 6 * v.y0 * v.i1 * v.x1
      + 6 * v.y0 * v.z0 * v.x1 + 3 * v.z0 * v.i1 ^ 2 + 3 * v.z0 ^ 2 * v.i1 + 3 * v.y0 ^ 2 * v.i1
      + 3 * v.i0 * v.z0 ^ 2 + 6 * v.x0 * v.y0 * v.z0 + 3 * v.i0 * v.y0 ^ 2
  y1 :=
    3 * v.x1 * v.z1 ^ 2 + 6 * v.i1 * v.y1 * v.z1 + 6 * v.z0 * v.x1 * v.z1 + 6 * v.y0 * v.i1 * v.z1
      + 6 * v.x0 * v.z0 * v.z1 + 6 * v.i0 * v.y0 * v.z1 + 3 * v.x1 * v.y1 ^ 2
      + 6 * v.y0 * v.x1 * v.y1 + 6 * v.z0 * v.i1 * v.y1 + 6 * v.i0 * v.z0 * v.y1
      + 6 * v.x0 * v.y0 * v.y1 + 3 * v.y0 * v.x1 ^ 2 + 6 * v.z0 * v.i1 * v.x1 + 3 * v.z0 ^ 2 * v.x1
      + 3 * v.y0 ^ 2 * v.x1 + 3 * v.y0 * v.i1 ^ 2 + 6 * v.y0 * v.z0 * v.i1 + 3 * v.x0 * v.z0 ^ 2
      + 6 * v.i0 * v.y0 * v.z0 + 3 * v.x0 * v.y0 ^ 2
  z1 :=
    3 * v.x0 * v.z1 ^ 2 + 6 * v.i0 * v.y1 * v.z1 + 6 * v.i1 * v.x1 * v.z1 + 6 * v.i0 * v.x1 * v.z1
      + 6 * v.x0 * v.i1 * v.z1 + 6 * v.i0 * v.x0 * v.z1 + 3 * v.x0 * v.y1 ^ 2 + 3 * v.x1 ^ 2 * v.y1
      + 6 * v.x0 * v.x1 * v.y1 + 3 * v.i1 ^ 2 * v.y1 + 6 * v.i0 * v.i1 * v.y1 + 3 * v.x0 ^ 2 * v.y1
      + 3 * v.i0 ^ 2 * v.y1 + 6 * v.i0 * v.z0 * v.x1 + 6 * v.x0 * v.y0 * v.x1
      + 6 * v.x0 * v.z0 * v.i1 + 6 * v.i0 * v.y0 * v.i1 + 6 * v.i0 * v.x0 * v.z0
      + 3 * v.x0 ^ 2 * v.y0 + 3 * v.i0 ^ 2 * v.y0
/-- A sum over the strings of three letters as a triple sum. -/
theorem sum_fun_three {α : Type*} [Fintype α] (φ : (Fin 3 → α) → ℂ) :
    ∑ f, φ f = ∑ a, ∑ b, ∑ c, φ ![a, b, c] := by
  let e : (Fin 3 → α) ≃ α × α × α :=
    { toFun := fun f => (f 0, f 1, f 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }
  rw [Fintype.sum_equiv e φ (fun p => φ ![p.1, p.2.1, p.2.2]) (fun f => by
    congr 1; funext i; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type]

set_option maxHeartbeats 400000 in
-- The default 200000 heartbeats time out on the 32 fixed cases; 400000 suffice (measured).
/-- The kernel of one soft level over three uses of a flagged Pauli channel of law
`v` is the flagged Pauli kernel of law `softLevel v` (exact identity, one fixed decision table). -/
theorem heisKernel_softLevel {ν : Type*} [Fintype ν] {K : ν → Matrix (Fin 2 × Fin 2) (Fin 2) ℂ}
    {v : FlagLaw}
    (hK : ∀ f b b' a a', heisKernel K (b, f) (b', f) a a' = softKer v f b b' a a')
    (h b b' a a' : Fin 2) :
    heisKernel (comp (softBitFlipDecoder softT softG)
      (comp (krausPow (comp (flagHadamardKraus (Fin 2)) (comp K hadamardKraus)) 3)
        bitFlipEncoder)) (b, h) (b', h) a a' =
      softKer (softLevel v) h b b' a a' := by
  have hH := heisKernel_flagHadamardConj (K := K) (t := softW v) (x := softX v) (y := softY v)
    (z := softZ v) hK
  rw [heisKernel_softBitFlip]
  simp only [hH]
  rw [Fintype.sum_prod_type, sum_fun_three]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, Fin.prod_univ_three]
  fin_cases h <;> fin_cases b <;> fin_cases b' <;> fin_cases a <;> fin_cases a' <;>
    simp [softT, softG, bitFlipPattern, weightedPauliKer, softKer, softW, softX, softY, softZ,
      softLevel] <;>
    ring


/-! ### Monotonicity on the nonnegative orthant -/

/-- The componentwise order of flagged laws. -/
def FlagLaw.Le (v w : FlagLaw) : Prop :=
  v.i0 ≤ w.i0 ∧ v.x0 ≤ w.x0 ∧ v.y0 ≤ w.y0 ∧ v.z0 ≤ w.z0 ∧
    v.i1 ≤ w.i1 ∧ v.x1 ≤ w.x1 ∧ v.y1 ≤ w.y1 ∧ v.z1 ≤ w.z1

/-- All eight weights are nonnegative. -/
def FlagLaw.Nonneg (v : FlagLaw) : Prop :=
  0 ≤ v.i0 ∧ 0 ≤ v.x0 ∧ 0 ≤ v.y0 ∧ 0 ≤ v.z0 ∧ 0 ≤ v.i1 ∧ 0 ≤ v.x1 ∧ 0 ≤ v.y1 ∧ 0 ≤ v.z1

/-- The total weight. -/
def FlagLaw.total (v : FlagLaw) : ℝ :=
  v.i0 + v.x0 + v.y0 + v.z0 + v.i1 + v.x1 + v.y1 + v.z1

theorem FlagLaw.le_refl (v : FlagLaw) : v.Le v :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem FlagLaw.Le.trans {u v w : FlagLaw} (h1 : u.Le v) (h2 : v.Le w) : u.Le w := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨a0.trans b0, a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5,
    a6.trans b6, a7.trans b7⟩

set_option maxHeartbeats 400000 in
-- The default 200000 heartbeats time out on the eight cubics; 400000 suffice (measured).
/-- The soft level is monotone on the nonnegative orthant (nonnegative coefficients). -/
theorem softLevel_le {v w : FlagLaw} (hv : v.Nonneg) (h : v.Le w) :
    (softLevel v).Le (softLevel w) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hv
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := h
  have c0 := a0.trans b0
  have c1 := a1.trans b1
  have c2 := a2.trans b2
  have c3 := a3.trans b3
  have c4 := a4.trans b4
  have c5 := a5.trans b5
  have c6 := a6.trans b6
  have c7 := a7.trans b7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [softLevel] <;> gcongr

/-- The soft level keeps the weights nonnegative. -/
theorem softLevel_nonneg {v : FlagLaw} (hv : v.Nonneg) : (softLevel v).Nonneg := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [softLevel] <;> positivity

/-- The total weight is cubed by one level. -/
theorem softLevel_total (v : FlagLaw) : (softLevel v).total = v.total ^ 3 := by
  simp only [FlagLaw.total, softLevel]
  ring

theorem softLevel_step {v w w' : FlagLaw} (hv : v.Nonneg) (hle : v.Le w)
    (ht : (softLevel w).Le w') : (softLevel v).Nonneg ∧ (softLevel v).Le w' :=
  ⟨softLevel_nonneg hv, (softLevel_le hv hle).trans ht⟩

/-! ### The flagged codes -/

/-- The flag embedding: one Kraus operator `|b, 0⟩⟨b|`. -/
def flagEmb : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  fun _ => of fun o a => if o = (a, 0) then 1 else 0

theorem flagEmb_isTracePreserving : IsTracePreserving flagEmb := by
  rw [IsTracePreserving]
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [flagEmb, Matrix.sum_apply, mul_apply]

theorem heisKernel_flagEmb {μ : Type*} [Fintype μ] (K : μ → Matrix (Fin 2) (Fin 2) ℂ)
    (f b b' a a' : Fin 2) :
    heisKernel (comp flagEmb K) (b, f) (b', f) a a' =
      if f = 0 then heisKernel K b b' a a' else 0 := by
  have hm : ∀ (j : Fin 1) (k : μ) (c g d : Fin 2),
      (flagEmb j * K k) (c, g) d = if g = 0 then K k c d else 0 := by
    intro j k c g d
    by_cases hg : g = 0 <;> simp [flagEmb, mul_apply, hg]
  by_cases hf : f = 0 <;> simp [heisKernel, comp, Fintype.sum_prod_type, hm, hf]

/-- A flagged code over `N` whose flag-diagonal kernel blocks are those of the law `v`. -/
def SoftCode {κ : Type*} [Fintype κ] (N : κ → Matrix (Fin 2) (Fin 2) ℂ) (v : FlagLaw) : Prop :=
  ∃ χ : Fin 2 × Fin 2 → Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℂ, CodeKerOutput N χ ∧
    ∀ f b b' a a', χ (b, f) (b', f) a a' = softKer v f b b' a a'

/-- One soft level as a nesting step: the soft bit-flip code over three uses of the flagged
code. -/
theorem softCode_level {κ : Type*} [Fintype κ] {N : κ → Matrix (Fin 2) (Fin 2) ℂ} {v : FlagLaw}
    (h : SoftCode N v) : SoftCode N (softLevel v) := by
  obtain ⟨χ, ⟨m, r, s, E, D, hE, hD, hχ⟩, hv⟩ := h
  have hN := codeKerOutput_nest ⟨m, r, s, E, D, hE, hD, hχ⟩
    (Ec := comp (krausPow hadamardKraus 3) bitFlipEncoder)
    (Dc := comp (softBitFlipDecoder softT softG) (krausPow (flagHadamardKraus (Fin 2)) 3))
    (isTracePreserving_comp (isTracePreserving_krausPow hadamardKraus_isTracePreserving 3)
      bitFlipEncoder_isTracePreserving)
    (isTracePreserving_comp (softBitFlipDecoder_isTracePreserving softT softG)
      (isTracePreserving_krausPow (flagHadamardKraus_isTracePreserving (Fin 2)) 3)) hχ
  refine ⟨_, hN, fun f b b' a a' => ?_⟩
  have hK : ∀ f b b' a a', heisKernel (comp D (comp (krausPow N m) E)) (b, f) (b', f) a a' =
      softKer v f b b' a a' := fun f b b' a a' => by rw [hχ]; exact hv f b b' a a'
  have hmap : ∀ X, adjointMap (comp (comp (softBitFlipDecoder softT softG)
        (krausPow (flagHadamardKraus (Fin 2)) 3))
      (comp (krausPow (comp D (comp (krausPow N m) E)) 3)
        (comp (krausPow hadamardKraus 3) bitFlipEncoder))) X =
      adjointMap (comp (softBitFlipDecoder softT softG)
        (comp (krausPow (comp (flagHadamardKraus (Fin 2))
          (comp (comp D (comp (krausPow N m) E)) hadamardKraus)) 3) bitFlipEncoder)) X := by
    intro X
    simp only [adjointMap_comp]
    rw [adjointMap_krausPow_comp (flagHadamardKraus (Fin 2))
        (comp (comp D (comp (krausPow N m) E)) hadamardKraus),
      adjointMap_krausPow_comp (comp D (comp (krausPow N m) E)) hadamardKraus]
  rw [heisKernel_eq_of_adjointMap hmap]
  exact heisKernel_softLevel hK f b b' a a'

/-- A code over `N` with flag `0` on its output: block `0` is the kernel of `N`, block `1` is
`0`. -/
theorem softCode_start {κ : Type*} [Fintype κ] {N : κ → Matrix (Fin 2) (Fin 2) ℂ} {v : FlagLaw}
    (hN : ∀ b b' a a', heisKernel N b b' a a' = softKer v 0 b b' a a')
    (h1 : ∀ b b' a a', softKer v 1 b b' a a' = 0) : SoftCode N v := by
  obtain ⟨m, r, s, E, D, hE, hD, hχ⟩ := codeKer_self N
  refine ⟨_, ⟨m, r, _, E, finKraus (comp flagEmb D), hE,
    isTracePreserving_finKraus (isTracePreserving_comp flagEmb_isTracePreserving hD), rfl⟩, ?_⟩
  intro f b b' a a'
  have hmap : ∀ X, adjointMap (comp (finKraus (comp flagEmb D)) (comp (krausPow N m) E)) X =
      adjointMap (comp flagEmb (comp D (comp (krausPow N m) E))) X := by
    intro X
    simp only [adjointMap_comp, adjointMap_finKraus]
  rw [heisKernel_eq_of_adjointMap hmap, heisKernel_flagEmb, hχ]
  fin_cases f
  · simp [hN]
  · simp [h1]

theorem softCode_iter {κ : Type*} [Fintype κ] {N : κ → Matrix (Fin 2) (Fin 2) ℂ} {v : FlagLaw}
    (h : SoftCode N v) (k : ℕ) : SoftCode N (softLevel^[k] v) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact softCode_level ih

theorem weightedPauliKer_add (t x y z t' x' y' z' : ℝ) (b b' a a' : Fin 2) :
    weightedPauliKer t x y z b b' a a' + weightedPauliKer t' x' y' z' b b' a a' =
      weightedPauliKer (t + t') (x + x') (y + y') (z + z') b b' a a' := by
  unfold weightedPauliKer
  split_ifs <;> push_cast <;> ring

/-- The flag drop of a flagged code of total weight `1` is a qubit code with a Pauli kernel. -/
theorem codeKer_of_softCode {κ : Type*} [Fintype κ] {N : κ → Matrix (Fin 2) (Fin 2) ℂ}
    {v : FlagLaw} (h : SoftCode N v) (ht : v.total = 1) :
    CodeKer N (pauliKer (softX v 0 + softX v 1) (softY v 0 + softY v 1)
      (softZ v 0 + softZ v 1)) := by
  obtain ⟨χ, hc, hv⟩ := h
  have hw : softW v 0 + softW v 1 = 1 := by
    simp only [softW, FlagLaw.total] at ht ⊢
    norm_num
    linarith
  have e : pauliKer (softX v 0 + softX v 1) (softY v 0 + softY v 1) (softZ v 0 + softZ v 1) =
      fun b b' a a' => ∑ f, χ (b, f) (b', f) a a' := by
    funext b b' a a'
    rw [Fin.sum_univ_two, hv, hv]
    simp only [softKer]
    rw [weightedPauliKer_add, hw]
    rfl
  rw [e]
  exact codeKer_of_codeKerOutput_flag hc

/-- The hard levels iterated over any qubit code with a Pauli kernel. -/
theorem codeKer_concatLevel_iter {κ : Type*} [Fintype κ] {N : κ → Matrix (Fin 2) (Fin 2) ℂ}
    {u : ℝ × ℝ × ℝ} (h : CodeKer N (pauliKer u.1 u.2.1 u.2.2)) (k : ℕ) :
    CodeKer N (pauliKer (concatLevel^[k] u).1 (concatLevel^[k] u).2.1 (concatLevel^[k] u).2.2) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact codeKer_concatLevel ih

/-! ### The fixed table at `p = 8/100` -/

/-- The depolarizing law at `p = 8/100` with flag `0`. -/
noncomputable def softStart : FlagLaw := ⟨92 / 100, 2 / 75, 2 / 75, 2 / 75, 0, 0, 0, 0⟩

theorem softStart_nonneg : softStart.Nonneg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [softStart]

theorem softCode_softStart : SoftCode (depolarizing (8 / 100)) softStart := by
  refine softCode_start (fun b b' a a' => ?_) (fun b b' a a' => ?_)
  · rw [heisKernel_depolarizing_eq_pauliKer (by norm_num) (by norm_num)]
    fin_cases b <;> fin_cases b' <;> fin_cases a <;> fin_cases a' <;>
      norm_num [pauliKer, weightedPauliKer, softKer, softW, softX, softY, softZ, softStart]
  · simp [softKer, softW, softX, softY, softZ, softStart, weightedPauliKer]

/-- Row 1 of the fixed outward-rounded upper table (denominator `10^6`). -/
theorem softTable_0 :
    (softLevel softStart).Le
      ⟨780651 / 1000000, 19 / 250000, 19 / 250000, 67731 / 1000000, 14339 / 200000, 101 / 25000,
        101 / 25000, 14339 / 200000⟩ := by
  norm_num [softLevel, softStart, FlagLaw.Le]

/-- Row 2 of the fixed outward-rounded upper table (denominator `10^6`). -/
theorem softTable_1 :
    (softLevel
      ⟨780651 / 1000000, 19 / 250000, 19 / 250000, 67731 / 1000000, 14339 / 200000, 101 / 25000,
        101 / 25000, 14339 / 200000⟩).Le
      ⟨154817 / 250000, 1359 / 500000, 241 / 1000000, 8971 / 1000000, 314999 / 1000000,
        38737 / 1000000, 1937 / 1000000, 2629 / 200000⟩ := by
  norm_num [softLevel, softStart, FlagLaw.Le]

/-- Row 3 of the fixed outward-rounded upper table (denominator `10^6`). -/
theorem softTable_2 :
    (softLevel
      ⟨154817 / 250000, 1359 / 500000, 241 / 1000000, 8971 / 1000000, 314999 / 1000000,
        38737 / 1000000, 1937 / 1000000, 2629 / 200000⟩).Le
      ⟨820297 / 1000000, 3 / 250000, 1 / 250000, 6789 / 62500, 56133 / 1000000, 3797 / 1000000,
        483 / 500000, 10221 / 1000000⟩ := by
  norm_num [softLevel, softStart, FlagLaw.Le]

/-- Row 4 of the fixed outward-rounded upper table (denominator `10^6`). -/
theorem softTable_3 :
    (softLevel
      ⟨820297 / 1000000, 3 / 250000, 1 / 250000, 6789 / 62500, 56133 / 1000000, 3797 / 1000000,
        483 / 500000, 10221 / 1000000⟩).Le
      ⟨2693 / 4000, 1679 / 1000000, 21 / 500000, 4389 / 500000, 136559 / 500000, 18957 / 500000,
        429 / 500000, 2263 / 500000⟩ := by
  norm_num [softLevel, softStart, FlagLaw.Le]

/-- Row 5 of the fixed outward-rounded upper table (denominator `10^6`). -/
theorem softTable_4 :
    (softLevel
      ⟨2693 / 4000, 1679 / 1000000, 21 / 500000, 4389 / 500000, 136559 / 500000, 18957 / 500000,
        429 / 500000, 2263 / 500000⟩).Le
      ⟨85203 / 100000, 3 / 1000000, 1 / 1000000, 106443 / 1000000, 34049 / 1000000, 247 / 100000,
        629 / 1000000, 39 / 8000⟩ := by
  norm_num [softLevel, softStart, FlagLaw.Le]

/-- Row 6 of the fixed outward-rounded upper table (denominator `10^6`). -/
theorem softTable_5 :
    (softLevel
      ⟨85203 / 100000, 3 / 1000000, 1 / 1000000, 106443 / 1000000, 34049 / 1000000, 247 / 100000,
        629 / 1000000, 39 / 8000⟩).Le
      ⟨695709 / 1000000, 69 / 50000, 3 / 125000, 233 / 40000, 2619 / 10000, 33253 / 1000000,
        503 / 1000000, 291 / 100000⟩ := by
  norm_num [softLevel, softStart, FlagLaw.Le]

/-- Row 7 of the fixed outward-rounded upper table (denominator `10^6`). -/
theorem softTable_6 :
    (softLevel
      ⟨695709 / 1000000, 69 / 50000, 3 / 125000, 233 / 40000, 2619 / 10000, 33253 / 1000000,
        503 / 1000000, 291 / 100000⟩).Le
      ⟨220397 / 250000, 1 / 1000000, 1 / 1000000, 95319 / 1000000, 11483 / 500000, 711 / 500000,
        169 / 500000, 2887 / 1000000⟩ := by
  norm_num [softLevel, softStart, FlagLaw.Le]

/-- Row 8 of the fixed outward-rounded upper table (denominator `10^6`). -/
theorem softTable_7 :
    (softLevel
      ⟨220397 / 250000, 1 / 1000000, 1 / 1000000, 95319 / 1000000, 11483 / 500000, 711 / 500000,
        169 / 500000, 2887 / 1000000⟩).Le
      ⟨23129 / 31250, 237 / 250000, 1 / 100000, 3493 / 1000000, 30117 / 125000, 13151 / 500000,
        59 / 250000, 789 / 500000⟩ := by
  norm_num [softLevel, softStart, FlagLaw.Le]

theorem softTable_eight :
    (softLevel^[8] softStart).Nonneg ∧ (softLevel^[8] softStart).Le
      ⟨23129 / 31250, 237 / 250000, 1 / 100000, 3493 / 1000000, 30117 / 125000, 13151 / 500000,
        59 / 250000, 789 / 500000⟩ := by
  have s0 := softLevel_step softStart_nonneg (FlagLaw.le_refl _) softTable_0
  have s1 := softLevel_step s0.1 s0.2 softTable_1
  have s2 := softLevel_step s1.1 s1.2 softTable_2
  have s3 := softLevel_step s2.1 s2.2 softTable_3
  have s4 := softLevel_step s3.1 s3.2 softTable_4
  have s5 := softLevel_step s4.1 s4.2 softTable_5
  have s6 := softLevel_step s5.1 s5.2 softTable_6
  have s7 := softLevel_step s6.1 s6.2 softTable_7
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using s7

theorem softTotal_iter (k : ℕ) : (softLevel^[k] softStart).total = 1 := by
  induction k with
  | zero => norm_num [FlagLaw.total, softStart]
  | succ k ih =>
    rw [Function.iterate_succ_apply', softLevel_total, ih]
    norm_num

/-- The Pauli eigenvalues of the flag drop after eight soft levels at `p = 8/100`. -/
noncomputable def softDrop : ℝ × ℝ × ℝ :=
  (softX (softLevel^[8] softStart) 0 + softX (softLevel^[8] softStart) 1,
    softY (softLevel^[8] softStart) 0 + softY (softLevel^[8] softStart) 1,
    softZ (softLevel^[8] softStart) 0 + softZ (softLevel^[8] softStart) 1)

/-- After eight soft levels at `p = 8/100` the flag drop lies in the box of `δ = 1/15`. -/
theorem inBox_soft_eight : InBox (1 / 15) softDrop := by
  unfold softDrop
  obtain ⟨⟨n0, n1, n2, n3, n4, n5, n6, n7⟩, ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩⟩ := softTable_eight
  have ht := softTotal_iter 8
  generalize softLevel^[8] softStart = w at *
  simp only [FlagLaw.total] at ht
  dsimp only at l0 l1 l2 l3 l4 l5 l6 l7
  have e1 : softX w 0 = w.i0 + w.x0 - w.y0 - w.z0 := by simp [softX]
  have e2 : softX w 1 = w.i1 + w.x1 - w.y1 - w.z1 := by simp [softX]
  have e3 : softY w 0 = w.i0 - w.x0 + w.y0 - w.z0 := by simp [softY]
  have e4 : softY w 1 = w.i1 - w.x1 + w.y1 - w.z1 := by simp [softY]
  have e5 : softZ w 0 = w.i0 - w.x0 - w.y0 + w.z0 := by simp [softZ]
  have e6 : softZ w 1 = w.i1 - w.x1 - w.y1 + w.z1 := by simp [softZ]
  simp only [InBox, e1, e2, e3, e4, e5, e6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The capacity of `D_{8/100}` is positive: eight soft levels with two flags, then the hard
levels. -/
theorem positiveCapacity_eight_hundredths : PositiveCapacity (8 / 100) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (9 / 10 : ℝ) < 1)
  have hc : CodeKer (depolarizing (8 / 100)) (pauliKer softDrop.1 softDrop.2.1 softDrop.2.2) :=
    codeKer_of_softCode (softCode_iter softCode_softStart 8) (softTotal_iter 8)
  obtain ⟨m, r, s, E, D, hE, hD, hχ⟩ := codeKer_concatLevel_iter hc (2 * k)
  refine ⟨m, r, s, E, D, hE, hD, ?_⟩
  rw [entanglementFidelity_of_pauliKer hχ]
  have hb := inBox_iter_of_inBox (by norm_num) le_rfl inBox_soft_eight k
  obtain ⟨hx0, -, hy0, -, hz0, -⟩ := hb
  have hp : 0 ≤ (9 / 10 : ℝ) ^ k := by positivity
  linarith

/-- The capacity is positive for every `p ∈ [0, 8/100]`, above the hard-decision threshold of the
same concatenation. -/
theorem positiveCapacity_of_le_eight_hundredths {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 8 / 100) :
    PositiveCapacity p :=
  positiveCapacity_anti h0 h1 (by norm_num) positiveCapacity_eight_hundredths

end DepolarizingThreshold
