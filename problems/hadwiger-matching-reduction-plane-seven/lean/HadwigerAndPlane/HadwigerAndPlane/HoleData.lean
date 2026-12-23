import Mathlib
import HadwigerAndPlane.RawSupersat
import HadwigerAndPlane.MixerPairParity
import HadwigerAndPlane.FramePlus
import HadwigerAndPlane.RawFrame

set_option autoImplicit false

/-!
# The hole data of the construction

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the linear data of def:hole built in Section 2 (eq:early-constants 98-102,
eq:parameter-order 109-111, eq:cut-profile-space 163-168, eq:cut-functionals 205-213, eq:T-zero
219-222, eq:T-one 223-232, the Gram matrix `E` 242-250, raw vertices 258-289, eq:raw-embedding
291-300). Definitions and proofs are ours, from mathlib alone; the Lean code of the claim is not
used.

* `coordFin`, `gramFin`: the coordinates of `ℬ` numbered by `Fin d`, `d = dim ℬ`, and `E` in
  them.
* `RawVertex`: a raw frame (eq:raw-frame-law) at every component; the raw vertex space
  `Ω_n`.
* `holeT` (`T = T⁰ + T¹` with the mixers `L, R` of `ω`), `holeT_isSymm`; `holeU`, `holeu`
  (eq:raw-embedding);
  `mixerOmega`: the matrices of `generic_mixers_pair`, chosen once.
* `rawVertex_nonempty`: `Ω_n` is nonempty under the paper's condition `2 (d + h) ≤ N`.
* `hcount_holeData`: the count condition of `exists_cm_lt_of_rawSupersatAt` at the paper's
  constants `M = 2 ^ 1000`, `D = 4 C₀ g = 4000 g`, `m = 2 ^ (C₀ g N)` holds for every `n` with
  `2 (d + h) ≤ N` and `0 < g N` (through `hcount_of_params`, `w = 2 K + 1`,
  `K = |ℰ| 2 N (d + h)`).
* `holeData_hyps_witness`: the hypotheses `2 (d + h) ≤ N` and `0 < g N` hold at
  `N = 2 (d + h)` (regression guard, not evidence).

No `decide` and no `fin_cases`. `omega` is used eight times, each on a linear fact over atoms
(no case split over a family): seven times in `hcount_holeData` (`1 ≤ 1000 G`, `0 < 100 G`,
`2 K + 1 ≤ 2 · 2^(3G) + 2^(3G)`, `2 · 2^(3G) + 2^(3G) ≤ 2^(3G) · 2^2`,
`1 + c ≤ 2 · 2^(101G+12)`, `w (1 + c) + 1 ≤ 2 · 2^(104G+15)`, `104 G + 23 < 1000 G`, all with
`1 ≤ G` or the powers as atoms) and once in `holeSparseFamily_of_rawSupersat`
(`3 ≤ 1000 (g N)` from `1 ≤ g N`).

Used by: `exists_cm_lt_of_rawSupersatAt`, `HoleSparseFamily`, `counterexampleFamily_of_sparse` and
the first conjunct of `Statement`.
-/

namespace HadwigerAndPlane

open Matrix Module

section HoleData

variable {g n b j : ℕ} [NeZero g]

/-- The coordinates of `ℬ` numbered by `Fin d`, `d = dim ℬ`. -/
noncomputable def coordFin (g n b j : ℕ) [NeZero g] :
    Coord g n b j ≃ Fin (Fintype.card (Coord g n b j)) :=
  Fintype.equivFin _

/-- The self-frame Gram matrix `E` (Section 2) in the numbered coordinates. -/
noncomputable def gramFin (hj : 1 ≤ j) {r₀ : ℕ} (pr : Fin r₀ → Fin n × Fin n)
    (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin (Fintype.card (Coord g n b j))) (Fin (Fintype.card (Coord g n b j))) (ZMod 2) :=
  Matrix.reindex (coordFin g n b j) (coordFin g n b j) (eGram hj pr Ms)

/-- Raw vertices (Section 2): at every component a raw frame `(P, X), (Q, Y)` with Gram `E`
(eq:raw-frame-law). -/
abbrev RawVertex (g : ℕ) (d h N : ℕ) (E : Matrix (Fin d) (Fin d) (ZMod 2)) :=
  Component g → {z : PlusFrame (ZMod 2) d h N × PlusFrame (ZMod 2) d h N // IsRawPair E z}

/-- The raw vertex space is finite; its counting instance. -/
noncomputable instance rawVertexFintype {d h N : ℕ} (E : Matrix (Fin d) (Fin d) (ZMod 2)) :
    Fintype (RawVertex g d h N E) :=
  Fintype.ofFinite _

omit [NeZero g] in
/-- `Ω_n` is nonempty once `2 (d + h) ≤ N` (Section 2). -/
theorem rawVertex_nonempty {d h N : ℕ} (E : Matrix (Fin d) (Fin d) (ZMod 2))
    (hN : 2 * (d + h) ≤ N) : Nonempty (RawVertex g d h N E) := by
  obtain ⟨P, Q, X, Y, hf⟩ := rawFrame_nonempty E hN
  exact ⟨fun _ => ⟨((P, X), (Q, Y)), hf⟩⟩

/-- At most `2 ^ (|ℰ| 2 N (d + h))` raw vertices (Section 2). -/
theorem card_rawVertex_le {d h N : ℕ} (E : Matrix (Fin d) (Fin d) (ZMod 2)) :
    Fintype.card (RawVertex g d h N E) ≤
      2 ^ (Fintype.card (Component g) * (2 * (N * d + N * h))) := by
  have hinj : Function.Injective fun (o : RawVertex g d h N E) (e : Component g) => (o e).1 :=
    fun o o' hoo => funext fun e => Subtype.ext (congrFun hoo e)
  rw [← Nat.card_eq_fintype_card]
  refine (Nat.card_le_card_of_injective _ hinj).trans (le_of_eq ?_)
  have hM : ∀ a c : ℕ, Nat.card (Matrix (Fin a) (Fin c) (ZMod 2)) = 2 ^ (a * c) := by
    intro a c
    change Nat.card (Fin a → Fin c → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, ← pow_mul,
      mul_comm]
  rw [Nat.card_fun, Nat.card_prod, Nat.card_prod, hM, hM, ← pow_add, ← pow_add, ← pow_mul,
    Nat.card_eq_fintype_card]
  congr 1
  ring

/-- The form `T = T⁰ + T¹` (eq:T-zero, eq:T-one) with the mixers `L, R` of `ω`. -/
noncomputable def holeT (hg : Odd g) {r₀ : ℕ} (pr : Fin r₀ → Fin n × Fin n) {J : ℕ}
    (ω : MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    LinearMap.BilinForm (ZMod 2) (cutProfileSpace g n b j) :=
  cutT hg pr (omL ω) (omR ω)

/-- `T` is symmetric (Section 2). -/
theorem holeT_isSymm (hg : Odd g) {r₀ : ℕ} (pr : Fin r₀ → Fin n × Fin n) {J : ℕ}
    (ω : MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    (holeT hg pr ω).IsSymm := by
  refine ⟨fun x y => ?_⟩
  simp only [holeT, cutT, LinearMap.add_apply, LinearMap.compl₁₂_apply, Submodule.subtype_apply,
    cutT1, LinearMap.flip_apply]
  rw [cutT0_symm, add_comm (cutB1 (omL ω) (omR ω) x.1 y.1)]

/-- `U_o x = (P_{o,e} x_e Q_{o,e}ᵀ)_e` (eq:raw-embedding, Section 2). -/
noncomputable def holeU {h N : ℕ} {E : Matrix (Fin (Fintype.card (Coord g n b j)))
    (Fin (Fintype.card (Coord g n b j))) (ZMod 2)}
    (o : RawVertex g (Fintype.card (Coord g n b j)) h N E) :
    cutProfileSpace g n b j →ₗ[ZMod 2] (Component g → Matrix (Fin N) (Fin N) (ZMod 2)) where
  toFun x e := (o e).1.1.1 *
    Matrix.reindexLinearEquiv (ZMod 2) (ZMod 2) (coordFin g n b j) (coordFin g n b j) (x.1 e) *
    ((o e).1.2.1)ᵀ
  map_add' x y := by
    funext e
    simp only [Submodule.coe_add, Pi.add_apply, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r x := by
    funext e
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply]

/-- `u_o(ξ) = ∑_e ⟨Y_{o,e} X_{o,e}ᵀ, ξ_e⟩` (eq:raw-embedding, Section 2). -/
noncomputable def holeu {d h N : ℕ} {E : Matrix (Fin d) (Fin d) (ZMod 2)}
    (o : RawVertex g d h N E) : Dual (ZMod 2) (Component g → Matrix (Fin N) (Fin N) (ZMod 2)) :=
  ∑ e, frobL ((o e).1.2.2 * ((o e).1.1.2)ᵀ) ∘ₗ LinearMap.proj e

/-- The matrices of `generic_mixers_pair`, chosen once (Section 2: "the matrices used below are
chosen to satisfy lem:generic-mixers, before any unit law is considered"). -/
noncomputable def mixerOmega (hg : Odd g) (hg2 : 2 ≤ g) (hj : 1 ≤ j) {J K s : ℕ}
    (hA : 2 * Fintype.card (SelMono b j) * K * (g ^ 2 + 3) < s + 1)
    (hn : mixerN0 2 (2 * Fintype.card (SelMono b j) * K * (g ^ 2 + 3)) s
      (max (4 * J * Fintype.card (Component g) * K) (s + 1)) (2 * J * K ^ 2) 0
      ((K + 1) ^ Fintype.card (Component g) * 2 ^ (2 * Fintype.card (SelMono b j) * K) * g *
        2 ^ b) (2 ^ (2 * b) * 2 ^ (4 * J * Fintype.card (Component g) ^ 2 + 2)) ≤ n) :
    (MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) ×
      (Fin b → Matrix (Fin n) (Fin n) (ZMod 2)) :=
  Classical.choose (generic_mixers_pair hg hg2 hj hA hn)

open Real in
/-- The count condition of `exists_cm_lt_of_rawSupersatAt` on the raw vertex space at the paper's
constants `A = M = 2 ^ 1000`, `B = 2 ^ (D N)`, `D = 4 C₀ g = 4000 g`, `ε = 2 ^ (-100 g N)`,
`m = 2 ^ (C₀ g N)` (eq:early-constants, eq:parameter-order), for every `n` with `2 (d + h) ≤ N`
(Section 2) and `0 < g N`: `hcount_of_params` with `w = 2 K + 1`, `K = |ℰ| 2 N (d + h)`, the
fingerprint length `L ≤ 1 + D N 2 ^ (100 g N)` (`-log (1 - ε) ≥ ε`, `log 2 ≤ 1`) and
`100 (w L + 1) ≤ 2 ^ (104 G + 23) < 2 ^ (1000 G)`, `G = g N`. Seven `omega` calls on linear facts
(listed in the module header). -/
theorem hcount_holeData {d h N : ℕ} (E : Matrix (Fin d) (Fin d) (ZMod 2))
    (hN : 2 * (d + h) ≤ N) (hgN : 0 < g * N) {m : ℕ} (hm : m = 2 ^ (1000 * g * N)) :
    ((Finset.univ.filter fun F : Finset (RawVertex g d h N E × RawVertex g d h N E) =>
        F.card ≤ 1 + ⌈log ((2 : ℝ) ^ ((4000 * g : ℝ) * N)) /
          (-log (1 - (2 : ℝ) ^ (-(100 * g * N : ℝ))))⌉₊).card : ℝ) *
        ((m.choose ⌈(m : ℚ) / 200⌉₊ : ℝ) / ((2 : ℝ) ^ 1000) ^ ⌈(m : ℚ) / 200⌉₊ +
          (m : ℝ) ^ (2 * ⌈(m : ℚ) / 200⌉₊) / ((2 : ℝ) ^ ((4000 * g : ℝ) * N)) ^
            ⌈(m : ℚ) / 200⌉₊) < 1 := by
  subst hm
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hgN
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hgN
  set G := g * N with hGdef
  have hG : 1 ≤ G := hgN
  have e1 : 1000 * g * N = 1000 * G := by rw [hGdef]; ring
  have e4 : (4000 * g : ℝ) * N = ((4000 * G : ℕ) : ℝ) := by rw [hGdef]; push_cast; ring
  have e100 : (100 * g * N : ℝ) = ((100 * G : ℕ) : ℝ) := by rw [hGdef]; push_cast; ring
  rw [e1, e4, e100]
  set K := Fintype.card (Component g) * (2 * (N * d + N * h)) with hK
  refine hcount_of_params (w := 2 * K + 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    ?_ ?_ ?_ ?_
  · rw [Real.rpow_natCast]
    push_cast
    rw [← pow_mul]
    exact le_of_eq (by ring_nf)
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (1000 * G) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hc := card_rawVertex_le (g := g) (h := h) (N := N) E
    calc Fintype.card (RawVertex g d h N E) ^ 2 + 1 ≤ (2 ^ K) ^ 2 + 2 ^ (2 * K) :=
          add_le_add (Nat.pow_le_pow_left hc 2) Nat.one_le_two_pow
      _ = 2 ^ (2 * K + 1) := by rw [← pow_mul]; ring
  · -- the fingerprint length
    have hceil : ⌈log ((2 : ℝ) ^ ((4000 * G : ℕ) : ℝ)) /
        (-log (1 - (2 : ℝ) ^ (-((100 * G : ℕ) : ℝ))))⌉₊ ≤ 4000 * G * 2 ^ (100 * G) := by
      apply Nat.ceil_le.2
      set y : ℝ := ((100 * G : ℕ) : ℝ) with hy
      have hy0 : 0 < y := by rw [hy]; exact_mod_cast (by omega : 0 < 100 * G)
      have hε0 : 0 < (2 : ℝ) ^ (-y) := Real.rpow_pos_of_pos two_pos _
      have hε1 : (2 : ℝ) ^ (-y) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
      have hlog : (2 : ℝ) ^ (-y) ≤ -log (1 - (2 : ℝ) ^ (-y)) := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - (2 : ℝ) ^ (-y))
        linarith
      have hinv : ((2 : ℝ) ^ (-y))⁻¹ = (2 : ℝ) ^ (100 * G) := by
        rw [Real.rpow_neg (by norm_num), inv_inv, hy, Real.rpow_natCast]
      have hl2 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
      have hl20 : 0 ≤ log 2 := (Real.log_pos one_lt_two).le
      rw [Real.log_rpow two_pos]
      have hnum : (0 : ℝ) ≤ ((4000 * G : ℕ) : ℝ) * log 2 := by positivity
      calc ((4000 * G : ℕ) : ℝ) * log 2 / -log (1 - (2 : ℝ) ^ (-y))
          ≤ ((4000 * G : ℕ) : ℝ) * log 2 / (2 : ℝ) ^ (-y) :=
            div_le_div_of_nonneg_left hnum hε0 hlog
        _ = ((4000 * G : ℕ) : ℝ) * log 2 * (2 : ℝ) ^ (100 * G) := by rw [div_eq_mul_inv, hinv]
        _ ≤ ((4000 * G : ℕ) : ℝ) * 1 * (2 : ℝ) ^ (100 * G) := by gcongr
        _ = ((4000 * G * 2 ^ (100 * G) : ℕ) : ℝ) := by push_cast; ring
    generalize ⌈log ((2 : ℝ) ^ ((4000 * G : ℕ) : ℝ)) /
        (-log (1 - (2 : ℝ) ^ (-((100 * G : ℕ) : ℝ))))⌉₊ = c at hceil ⊢
    -- the size of the raw vertex space
    have hG2 : G < 2 ^ G := Nat.lt_two_pow_self
    have hNG : N ≤ G := by rw [hGdef]; exact Nat.le_mul_of_pos_left N hg0
    have hgG : g ≤ G := by rw [hGdef]; exact Nat.le_mul_of_pos_right g hN0
    have hE : Fintype.card (Component g) ≤ 2 ^ G := by
      calc Fintype.card (Component g) ≤ Fintype.card (Finset (ZMod g)) :=
            Fintype.card_subtype_le _
        _ = 2 ^ g := by rw [Fintype.card_finset, ZMod.card]
        _ ≤ 2 ^ G := Nat.pow_le_pow_right (by norm_num) hgG
    have hNN : 2 * (N * d + N * h) ≤ 2 ^ G * 2 ^ G := by
      calc 2 * (N * d + N * h) = N * (2 * (d + h)) := by ring
        _ ≤ N * N := Nat.mul_le_mul_left N hN
        _ ≤ 2 ^ G * 2 ^ G := Nat.mul_le_mul (hNG.trans hG2.le) (hNG.trans hG2.le)
    have hKle : K ≤ 2 ^ (3 * G) := by
      calc K ≤ 2 ^ G * (2 ^ G * 2 ^ G) := Nat.mul_le_mul hE hNN
        _ = 2 ^ (3 * G) := by ring
    have hw : 2 * K + 1 ≤ 2 ^ (3 * G + 2) := by
      have : 1 ≤ 2 ^ (3 * G) := Nat.one_le_two_pow
      calc 2 * K + 1 ≤ 2 * 2 ^ (3 * G) + 2 ^ (3 * G) := by omega
        _ ≤ 2 ^ (3 * G + 2) := by rw [pow_add]; omega
    have hc' : 1 + c ≤ 2 ^ (101 * G + 13) := by
      have h4000 : 4000 * G ≤ 2 ^ 12 * 2 ^ G := Nat.mul_le_mul (by norm_num) hG2.le
      have hc1 : c ≤ 2 ^ (101 * G + 12) := by
        calc c ≤ 4000 * G * 2 ^ (100 * G) := hceil
          _ ≤ 2 ^ 12 * 2 ^ G * 2 ^ (100 * G) := Nat.mul_le_mul_right _ h4000
          _ = 2 ^ (101 * G + 12) := by ring
      have : 1 ≤ 2 ^ (101 * G + 12) := Nat.one_le_two_pow
      calc 1 + c ≤ 2 ^ (101 * G + 12) + 2 ^ (101 * G + 12) := by omega
        _ = 2 ^ (101 * G + 13) := by ring
    have hprod : (2 * K + 1) * (1 + c) ≤ 2 ^ (104 * G + 15) := by
      calc (2 * K + 1) * (1 + c) ≤ 2 ^ (3 * G + 2) * 2 ^ (101 * G + 13) := Nat.mul_le_mul hw hc'
        _ = 2 ^ (104 * G + 15) := by rw [← pow_add]; ring_nf
    have h1 : 1 ≤ 2 ^ (104 * G + 15) := Nat.one_le_two_pow
    calc 100 * ((2 * K + 1) * (1 + c) + 1) ≤ 2 ^ 7 * (2 ^ (104 * G + 15) + 2 ^ (104 * G + 15)) :=
          Nat.mul_le_mul (by norm_num) (by omega)
      _ = 2 ^ (104 * G + 23) := by ring
      _ < 2 ^ (1000 * G) := Nat.pow_lt_pow_right (by norm_num) (by omega)

variable (g) in
/-- The raw vertex space of the construction at one `n`: raw frames with Gram `E` built
from the testers `pr` and the matrices `M_ρ`. -/
abbrev HoleOmega (hj : 1 ≤ j) {r₀ : ℕ} (pr : Fin r₀ → Fin n × Fin n)
    (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2)) (h N : ℕ) :=
  RawVertex g (Fintype.card (Coord g n b j)) h N (gramFin hj pr Ms)

/-- Raw supersaturation at one `n` on the hole data of the construction (mixer matrices `ω`)
gives a list of `m = 2 ^ (1000 g N)` raw vertices whose position graph has `cm < m / 100`. -/
theorem exists_cm_lt_of_rawSupersat_holeData (hg : Odd g) (hj : 1 ≤ j) {r₀ : ℕ}
    (pr : Fin r₀ → Fin n × Fin n) {J : ℕ}
    (ω : (MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) ×
      (Fin b → Matrix (Fin n) (Fin n) (ZMod 2))) {h N : ℕ}
    (hN : 2 * (Fintype.card (Coord g n b j) + h) ≤ N) (hgN : 0 < g * N)
    (hraw : rawSupersatAt (cutATot j pr) (holeT hg pr ω.1)
      (fun o : HoleOmega g hj pr ω.2 h N => holeU o)
      (fun o : HoleOmega g hj pr ω.2 h N => holeu o)
      (fun _ : HoleOmega g hj pr ω.2 h N =>
        1 / (Fintype.card (HoleOmega g hj pr ω.2 h N) : ℝ)) (2 ^ 1000) (4000 * g) g N) :
    ∃ o : Fin (2 ^ (1000 * g * N)) → HoleOmega g hj pr ω.2 h N,
      (connectedMatchingNumber (holeGraph (cutATot j pr) (holeT hg pr ω.1)
        (fun o : HoleOmega g hj pr ω.2 h N => holeU o)
      (fun o : HoleOmega g hj pr ω.2 h N => holeu o) o) : ℚ) <
        ((2 ^ (1000 * g * N) : ℕ) : ℚ) / 100 := by
  have := rawVertex_nonempty (g := g) (gramFin hj pr ω.2) hN
  have hm : 2 ≤ 2 ^ (1000 * g * N) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (1000 * g * N) := Nat.pow_le_pow_right (by norm_num) (by
          rw [mul_assoc]; exact Nat.one_le_iff_ne_zero.2 (by positivity))
  exact exists_cm_lt_of_rawSupersatAt (by positivity) (by positivity) hgN hraw hm
    (hcount_holeData _ hN hgN rfl)

end HoleData

section Assembly

variable {g b j : ℕ} [NeZero g]

theorem holeSparseFamily_of_rawSupersat (hg : Odd g) (hj : 1 ≤ j) {r₀ J h : ℕ}
    (pr : ∀ n : ℕ, Fin r₀ → Fin n × Fin n)
    (ω : ∀ n : ℕ, (MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) ×
      (Fin b → Matrix (Fin n) (Fin n) (ZMod 2))) (N : ℕ → ℕ)
    (H : ∀ M : ℕ, ∃ n : ℕ, M ≤ 2 ^ (1000 * g * N n) ∧
      2 * (Fintype.card (Coord g n b j) + h) ≤ N n ∧ 0 < g * N n ∧
      rawSupersatAt (cutATot j (pr n)) (holeT hg (pr n) (ω n).1)
        (fun o : HoleOmega g hj (pr n) (ω n).2 h (N n) => holeU o)
        (fun o : HoleOmega g hj (pr n) (ω n).2 h (N n) => holeu o)
        (fun _ : HoleOmega g hj (pr n) (ω n).2 h (N n) =>
          1 / (Fintype.card (HoleOmega g hj (pr n) (ω n).2 h (N n)) : ℝ)) (2 ^ 1000)
        (4000 * g) g (N n)) :
    HoleSparseFamily := by
  intro M
  obtain ⟨n, hM, hN, hgN, hraw⟩ := H M
  obtain ⟨o, ho⟩ := exists_cm_lt_of_rawSupersat_holeData hg hj (pr n) (ω n) hN hgN hraw
  refine ⟨2 ^ (1000 * g * N n), max_le hM ?_, _, _, _, _, _, _, _, _, _, _, _, o,
    holeT_isSymm hg (pr n) (ω n).1, ho⟩
  calc 5 ≤ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ (1000 * g * N n) := Nat.pow_le_pow_right (by norm_num) (by
        rw [mul_assoc]; have : 1 ≤ g * N n := hgN; omega)

end Assembly

/-- Satisfiability of the hypotheses `2 (d + h) ≤ N` and `0 < g N` of `hcount_holeData`
and `exists_cm_lt_of_rawSupersat_holeData` (regression guard, not evidence): at `g = 1` and
`N = 2 (d + h) + 2` for every `d, h`; the hypotheses of `mixerOmega` are those of
`generic_mixers_pair`, witnessed by `generic_mixers_pair_hyps_witness`. -/
theorem holeData_hyps_witness (d h : ℕ) :
    2 * (d + h) ≤ 2 * (d + h) + 2 ∧ 0 < 1 * (2 * (d + h) + 2) :=
  ⟨Nat.le_add_right _ _, by positivity⟩

end HadwigerAndPlane
