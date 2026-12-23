import MubTenMaximum.Reduction
import MubTenMaximum.Clifford

set_option autoImplicit false

/-!
# The central trace of three anticommuting involutions

This module proves the laws from mathlib and from the `Clifford` module.

* `four_dvd_of_anticomm3_trace`: three pairwise anticommuting matrices with square `1` in
  `Matrix (Fin d) (Fin d) ℂ` whose product `s₀ s₁ s₂` has trace zero force `4 ∣ d`. With
  `T = s₀ s₁` and `A = i T` (an involution commuting with `s₂`), `Q = ¼ (1 + A)(1 + s₂)` is
  idempotent with trace `d / 4`: the traces of `T` and `s₂` vanish as both anticommute with
  `s₀`, and the trace of `T s₂` vanishes by hypothesis. `four_dvd_of_anticomm_sq` is the case
  where a fourth involution anticommutes with `T s₂`.
* `anticomm3_trace_witness`: a check, not used in any proof: the hypotheses of
  `four_dvd_of_anticomm3_trace` hold for `X ⊗ 1`, `Z ⊗ 1`, `XZ ⊗ XZ` on `ℂ^4`.
* `KRel`, `KPrime`: relations (a), (b) on four involutions `s_x = B_x diag(ε_x) B_xᴴ`:
  (a) `s₀, s₁, s₂` pairwise anticommute, (b) `s₃` anticommutes with `s₀ s₁ s₂`; `KPrime d` asks for
  balanced signs with (a) and (b) on every quadruple `1, H₁, H₂, H₃` of mutually unbiased bases.
* When `4 ∤ d` (in particular `d = 2 m`, `m` odd) (a) and (b) are jointly false for every four
  involutions (`not_kRel_of_sq`), hence for every four unitaries and sign vectors
  (`not_kRel_signInv`, `not_kRel_of_odd`): `four_dvd_of_anticomm3_trace` gives
  `tr (s₀ s₁ s₂) ≠ 0`, while (b) gives `tr (s₀ s₁ s₂) = 0` by `trace_eq_zero_of_anticomm`.
  Consequence `kPrime_ten_iff_U10`: `KPrime 10 ↔ U10`; the relation `KPrime 10` carries the whole
  content of `U10`, it does not reduce it.
* `kRel_witness`: a check, not used in any proof: (a) and (b) are jointly satisfiable at `d = 4`
  by `X ⊗ 1`, `Z ⊗ 1`, `XZ ⊗ XZ`, `1 ⊗ X`, so the negation is not vacuous.

Decide sites: none; this module has no decide.
-/

namespace MubTenMaximum

open Matrix

/-- Three pairwise anticommuting involutions on `ℂ^d` with
`trace (s₀ s₁ s₂) = 0` force `4 ∣ d`. -/
theorem four_dvd_of_anticomm3_trace {d : ℕ} (s : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (hsq : ∀ i, s i * s i = 1) (hanti : ∀ i j, i ≠ j → s i * s j = -(s j * s i))
    (h012 : (s 0 * s 1 * s 2).trace = 0) : 4 ∣ d := by
  have a10 := hanti 1 0 (by simp)
  have a20 := hanti 2 0 (by simp [Fin.ext_iff])
  have a21 := hanti 2 1 (by simp [Fin.ext_iff])
  have a01 := hanti 0 1 (by simp)
  have a02 := hanti 0 2 (by simp [Fin.ext_iff])
  set T := s 0 * s 1 with hTdef
  have hTT : T * T = -1 :=
    calc T * T = s 0 * ((s 1 * s 0) * s 1) := by simp only [T, mul_assoc]
      _ = -1 := by rw [a10, neg_mul, mul_assoc, hsq 1, mul_one, mul_neg, hsq 0]
  have hT0 : s 0 * T = -(T * s 0) := mul_anti_of_comm_anti rfl a01
  have hT2 : s 2 * T = T * s 2 := mul_comm_of_anti_anti a20 a21
  have trT : T.trace = 0 := trace_eq_zero_of_anticomm (hsq 0) hT0
  have tr2 : (s 2).trace = 0 := trace_eq_zero_of_anticomm (hsq 0) a02
  set A : Matrix (Fin d) (Fin d) ℂ := Complex.I • T with hAdef
  have hAA : A * A = 1 := by
    rw [hAdef, smul_mul_smul_comm, hTT, Complex.I_mul_I, smul_neg, neg_smul, one_smul, neg_neg]
  have hA2 : A * s 2 = s 2 * A := by
    rw [hAdef, smul_mul_assoc, mul_smul_comm, hT2]
  set E : Matrix (Fin d) (Fin d) ℂ := 1 + A with hEdef
  set F : Matrix (Fin d) (Fin d) ℂ := 1 + s 2 with hFdef
  have hEE : E * E = (2 : ℂ) • E := by
    rw [hEdef, add_mul, mul_add, mul_add, hAA, one_mul, mul_one, one_mul]
    module
  have hFF : F * F = (2 : ℂ) • F := by
    rw [hFdef, add_mul, mul_add, mul_add, hsq 2, one_mul, mul_one, one_mul]
    module
  have hFE : F * E = E * F := by
    rw [hEdef, hFdef, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hA2]
    simp only [one_mul, mul_one]
    abel
  set Q : Matrix (Fin d) (Fin d) ℂ := (4 : ℂ)⁻¹ • (E * F) with hQdef
  have hQ : IsIdempotentElem Q := by
    have hEF : E * F * (E * F) = (4 : ℂ) • (E * F) :=
      calc E * F * (E * F) = E * (F * E) * F := by simp only [mul_assoc]
        _ = E * E * (F * F) := by rw [hFE]; simp only [mul_assoc]
        _ = (4 : ℂ) • (E * F) := by
          rw [hEE, hFF, smul_mul_smul_comm]; norm_num
    change Q * Q = Q
    rw [hQdef, smul_mul_smul_comm, hEF, smul_smul]
    norm_num
  have htrQ : Q.trace = (d : ℂ) / 4 := by
    have hexp : E * F = 1 + s 2 + Complex.I • T + Complex.I • (T * s 2) := by
      rw [hEdef, hFdef, hAdef, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
        smul_mul_assoc]
      abel
    rw [hQdef, trace_smul, hexp, trace_add, trace_add, trace_add, trace_smul, trace_smul, trT,
      tr2, h012, trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring
  obtain ⟨r, hr⟩ := trace_idempotent_eq_nat hQ
  have hdr : (d : ℂ) = ((4 * r : ℕ) : ℂ) := by
    push_cast
    linear_combination 4 * (htrQ.symm.trans hr)
  exact ⟨r, by exact_mod_cast hdr⟩

/-- `X ⊗ 1` on `ℂ^4` (index `2 a + b` for `(a, b)`). -/
def pauliX1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- `Z ⊗ 1` on `ℂ^4`. -/
def pauliZ1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- `XZ ⊗ XZ` on `ℂ^4`, with `XZ = !![0, -1; 1, 0]`. -/
def pauliWW : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

/-- The triple `X ⊗ 1`, `Z ⊗ 1`, `XZ ⊗ XZ`. -/
def pauliTriple : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ := ![pauliX1, pauliZ1, pauliWW]

/-- A check, not used in any proof: the hypotheses of
`four_dvd_of_anticomm3_trace` are satisfiable, at `d = 4` by `X ⊗ 1`, `Z ⊗ 1`, `XZ ⊗ XZ`. -/
theorem anticomm3_trace_witness :
    ∃ s : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ, (∀ i, s i * s i = 1) ∧
      (∀ i j, i ≠ j → s i * s j = -(s j * s i)) ∧ (s 0 * s 1 * s 2).trace = 0 := by
  refine ⟨pauliTriple, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [pauliTriple, pauliX1, pauliZ1, pauliWW, mul_apply, Fin.sum_univ_four]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> ext a b <;> fin_cases a <;>
      fin_cases b <;> simp [pauliTriple, pauliX1, pauliZ1, pauliWW, mul_apply, Fin.sum_univ_four]
  · simp [pauliTriple, pauliX1, pauliZ1, pauliWW, trace, Fin.sum_univ_four]

/-- A balanced sign vector: entries `±1` with sum zero. -/
def BalancedSigns {n : ℕ} (e : Fin n → ℂ) : Prop :=
  (∀ a, e a = 1 ∨ e a = -1) ∧ ∑ a, e a = 0

/-- The involution `B diag(e) Bᴴ` of a basis `B` (columns the basis vectors) and a sign vector. -/
noncomputable def signInv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (e : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  B * diagonal e * Bᴴ

/-- Relations (a) and (b) on four matrices:
(a) `s₀, s₁, s₂` pairwise anticommute; (b) `s₃` anticommutes with `s₀ s₁ s₂`. -/
def KRel {n : ℕ} (s : Fin 4 → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ x y : Fin 3, x ≠ y → s x.castSucc * s y.castSucc = -(s y.castSucc * s x.castSucc)) ∧
    s 3 * (s 0 * s 1 * s 2) = -(s 0 * s 1 * s 2 * s 3)

/-- `KPrime d`: every quadruple `1, H₁, H₂, H₃` of mutually unbiased
bases of `ℂ^d` carries balanced signs `ε₀, …, ε₃` whose involutions satisfy (a) and (b). -/
def KPrime (d : ℕ) : Prop :=
  ∀ H₁ H₂ H₃ : Matrix (Fin d) (Fin d) ℂ,
    H₁ ∈ unitaryGroup (Fin d) ℂ → H₂ ∈ unitaryGroup (Fin d) ℂ → H₃ ∈ unitaryGroup (Fin d) ℂ →
    Unbiased 1 H₁ → Unbiased 1 H₂ → Unbiased 1 H₃ →
    Unbiased H₁ H₂ → Unbiased H₁ H₃ → Unbiased H₂ H₃ →
    ∃ e : Fin 4 → Fin d → ℂ, (∀ x, BalancedSigns (e x)) ∧
      KRel (fun x => signInv (![1, H₁, H₂, H₃] x) (e x))

/-- `B diag(e) Bᴴ` is an involution for a unitary `B` and signs `e a = ±1`. -/
theorem signInv_mul_self {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ unitaryGroup (Fin n) ℂ)
    {e : Fin n → ℂ} (he : ∀ a, e a = 1 ∨ e a = -1) : signInv B e * signInv B e = 1 := by
  have h1 : Bᴴ * B = 1 := by
    have := (mem_unitaryGroup_iff' (A := B)).1 hB
    rwa [star_eq_conjTranspose] at this
  have h2 : B * Bᴴ = 1 := by
    have := (mem_unitaryGroup_iff (A := B)).1 hB
    rwa [star_eq_conjTranspose] at this
  have hdd : diagonal e * diagonal e = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rcases he a with h | h <;> simp [h]
  calc signInv B e * signInv B e = B * (diagonal e * (Bᴴ * B) * diagonal e) * Bᴴ := by
        simp only [signInv, mul_assoc]
    _ = 1 := by rw [h1, mul_one, hdd, mul_one, h2]

/-- Trace step: three pairwise anticommuting involutions on `ℂ^d` with `4 ∤ d` have
`trace (s₀ s₁ s₂) ≠ 0`. -/
theorem trace_ne_zero_of_anticomm3 {d : ℕ} (hd : ¬ 4 ∣ d) (s : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (hsq : ∀ i, s i * s i = 1) (hanti : ∀ i j, i ≠ j → s i * s j = -(s j * s i)) :
    (s 0 * s 1 * s 2).trace ≠ 0 :=
  fun h => hd (four_dvd_of_anticomm3_trace s hsq hanti h)

/-- Fourth step: when `4 ∤ d`, no involution anticommutes with the product `s₀ s₁ s₂` of
three pairwise anticommuting involutions on `ℂ^d`. -/
theorem not_anticomm_fourth {d : ℕ} (hd : ¬ 4 ∣ d) (s : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (hsq : ∀ i, s i * s i = 1) (hanti : ∀ i j, i ≠ j → s i * s j = -(s j * s i))
    {S : Matrix (Fin d) (Fin d) ℂ} (hS : S * S = 1) :
    S * (s 0 * s 1 * s 2) ≠ -(s 0 * s 1 * s 2 * S) :=
  fun h => trace_ne_zero_of_anticomm3 hd s hsq hanti (trace_eq_zero_of_anticomm hS h)

/-- When `4 ∤ d`, relations (a) and (b) are jointly
false for every four involutions on `ℂ^d`. -/
theorem not_kRel_of_sq {d : ℕ} (hd : ¬ 4 ∣ d) (s : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hsq : ∀ x, s x * s x = 1) : ¬ KRel s := by
  rintro ⟨ha, hb⟩
  exact not_anticomm_fourth hd (fun x : Fin 3 => s x.castSucc) (fun x => hsq _) ha (hsq 3) hb

/-- In the form of `KPrime`: when `4 ∤ d`, for every four unitaries `B_x` and sign
vectors `ε_x` (no unbiasedness and no balance used), the involutions `B_x diag(ε_x) B_xᴴ` do not
satisfy (a) and (b) together. -/
theorem not_kRel_signInv {d : ℕ} (hd : ¬ 4 ∣ d) (B : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hB : ∀ x, B x ∈ unitaryGroup (Fin d) ℂ) (e : Fin 4 → Fin d → ℂ)
    (he : ∀ x a, e x a = 1 ∨ e x a = -1) : ¬ KRel (fun x => signInv (B x) (e x)) :=
  not_kRel_of_sq hd _ (fun x => signInv_mul_self (hB x) (he x))

/-- For `d = 2 m` with `m` odd, (a) and (b) are jointly false on
every four bases of `ℂ^(2m)` (in particular on every quadruple of mutually unbiased bases). -/
theorem not_kRel_of_odd {m : ℕ} (hm : Odd m) (B : Fin 4 → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hB : ∀ x, B x ∈ unitaryGroup (Fin (2 * m)) ℂ) (e : Fin 4 → Fin (2 * m) → ℂ)
    (he : ∀ x a, e x a = 1 ∨ e x a = -1) : ¬ KRel (fun x => signInv (B x) (e x)) := by
  obtain ⟨k, rfl⟩ := hm
  exact not_kRel_signInv (by omega) B hB e he

/-- Consequence: `KPrime 10` is equivalent to `U10`; it locates the
contradiction and transfers no logical strength. -/
theorem kPrime_ten_iff_U10 : KPrime 10 ↔ U10 := by
  constructor
  · intro hK H₁ H₂ H₃ m1 m2 m3 u1 u2 u3 ho
    obtain ⟨e, he, hrel⟩ := hK H₁ H₂ H₃ m1 m2 m3 u1 u2 u3 ho.1 ho.2.1 ho.2.2
    refine not_kRel_signInv (by omega) ![1, H₁, H₂, H₃] ?_ e (fun x => (he x).1) hrel
    intro x
    fin_cases x <;> simp [m1, m2, m3]
  · intro hU H₁ H₂ H₃ m1 m2 m3 u1 u2 u3 o12 o13 o23
    exact absurd ⟨o12, o13, o23⟩ (hU H₁ H₂ H₃ m1 m2 m3 u1 u2 u3)

/-- A check, not used in any proof: the hypotheses of
`not_kRel_signInv` are satisfiable at `d = 10` (`B_x = 1`, `ε_x = 1`). -/
theorem not_kRel_signInv_hyps_witness :
    ¬ 4 ∣ 10 ∧ ∃ (B : Fin 4 → Matrix (Fin 10) (Fin 10) ℂ) (e : Fin 4 → Fin 10 → ℂ),
      (∀ x, B x ∈ unitaryGroup (Fin 10) ℂ) ∧ ∀ x a, e x a = 1 ∨ e x a = -1 :=
  ⟨by omega, fun _ => 1, fun _ _ => 1, fun _ => Submonoid.one_mem _, fun _ _ => Or.inl rfl⟩

/-- `1 ⊗ X` on `ℂ^4`. -/
def pauliIX : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- A check, not used in any proof: relations (a) and (b) are jointly
satisfiable by four involutions at `d = 4`, so `not_kRel_of_sq` is not vacuous: `X ⊗ 1`, `Z ⊗ 1`,
`XZ ⊗ XZ` pairwise anticommute and `1 ⊗ X` anticommutes with their product `-(1 ⊗ XZ)`. -/
theorem kRel_witness :
    ∃ s : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, (∀ x, s x * s x = 1) ∧ KRel s := by
  refine ⟨![pauliX1, pauliZ1, pauliWW, pauliIX], ?_, ?_, ?_⟩
  · intro x
    fin_cases x <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [pauliX1, pauliZ1, pauliWW, pauliIX, mul_apply, Fin.sum_univ_four]
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> (try exact absurd rfl hxy) <;> ext a b <;> fin_cases a <;>
      fin_cases b <;> simp [pauliX1, pauliZ1, pauliWW, mul_apply, Fin.sum_univ_four]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauliX1, pauliZ1, pauliWW, pauliIX, mul_apply, Fin.sum_univ_four]

end MubTenMaximum
