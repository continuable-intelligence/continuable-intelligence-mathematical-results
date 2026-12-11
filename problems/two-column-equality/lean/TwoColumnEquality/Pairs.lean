import TwoColumnEquality.Sanity
import SeidelVolumeSampling.Equality

/-!
# The trace error of two columns near the identity

`K = I + ε B + ε² diag(e)` with `B` symmetric with zero diagonal, `B_{ab} = u_{ab}` for `a < b`, and
`e_a = -∑_j B_{aj}² + c_a`. For `a ≠ b` with `D = det K_{\{a,b\}} ≠ 0`,
`error_{\{a,b\}}(K) = (n - 2) + ε² g_{ab}`, where `g_{ab} = (∑_{j ∉ \{a,b\}} T_{abj}) / D` is a
rational function of `(ε, u)` (`error_KK`); at `ε = 0`, `g_{ab} = ∑_j e_j - c_a - c_b + 2 B_{ab}²`
(`gg_zero`).
-/

set_option autoImplicit false

namespace TwoColumnEquality

open Matrix Finset

variable {n : ℕ}

/-- The ordered pairs `a < b`. -/
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The symmetric matrix with zero diagonal and the entries `u` above the diagonal. -/
def ent (u : Pair n → ℝ) (x y : Fin n) : ℝ :=
  if h : x < y then u ⟨(x, y), h⟩ else if h' : y < x then u ⟨(y, x), h'⟩ else 0

theorem ent_comm (u : Pair n → ℝ) (x y : Fin n) : ent u x y = ent u y x := by
  unfold ent
  by_cases h : x < y
  · rw [dif_pos h, dif_neg (lt_asymm h), dif_pos h]
  · by_cases h' : y < x
    · rw [dif_neg h, dif_pos h', dif_pos h']
    · rw [dif_neg h, dif_neg h', dif_neg h', dif_neg h]

theorem ent_self (u : Pair n → ℝ) (x : Fin n) : ent u x x = 0 := by
  simp [ent]

theorem ent_pair (u : Pair n → ℝ) (p : Pair n) : ent u p.1.1 p.1.2 = u p := by
  simp [ent, p.2]

/-- The diagonal correction `e_a = -∑_j B_{aj}² + c_a`. -/
def ee (c : Fin n → ℝ) (u : Pair n → ℝ) (a : Fin n) : ℝ :=
  -∑ j, ent u a j ^ 2 + c a

/-- The matrix `B`. -/
def Bm (u : Pair n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (ent u)

/-- `M = B + ε diag(e)`. -/
def MM (c : Fin n → ℝ) (ε : ℝ) (u : Pair n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Bm u + ε • diagonal (ee c u)

/-- `K = I + ε M = I + ε B + ε² diag(e)`. -/
def KK (c : Fin n → ℝ) (ε : ℝ) (u : Pair n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + ε • MM c ε u

variable (c : Fin n → ℝ) (ε : ℝ) (u : Pair n → ℝ)

theorem Bm_isSymm : (Bm u).IsSymm := by
  ext i j
  simp [Bm, ent_comm u j i]

theorem MM_isSymm : (MM c ε u).IsSymm := by
  unfold MM
  exact (Bm_isSymm u).add ((isSymm_diagonal _).smul ε)

theorem KK_self (a : Fin n) : KK c ε u a a = 1 + ε ^ 2 * ee c u a := by
  simp [KK, MM, Bm, ent_self]
  ring

theorem KK_ne {a b : Fin n} (h : a ≠ b) : KK c ε u a b = ε * ent u a b := by
  simp [KK, MM, Bm, h]

/-- `det K_{\{a,b\}}`. -/
def DD (a b : Fin n) : ℝ :=
  (1 + ε ^ 2 * ee c u a) * (1 + ε ^ 2 * ee c u b) - ε ^ 2 * ent u a b ^ 2

/-- `(det K_{\{a,b,j\}} - det K_{\{a,b\}}) / ε²`. -/
def TT (a b j : Fin n) : ℝ :=
  ee c u j * DD c ε u a b + 2 * ε * (ent u a b * ent u a j * ent u b j) -
    ent u a j ^ 2 * (1 + ε ^ 2 * ee c u b) - ent u b j ^ 2 * (1 + ε ^ 2 * ee c u a)

/-- `g_{ab}`: `error_{\{a,b\}} = (n - 2) + ε² g_{ab}`. -/
noncomputable def gg (a b : Fin n) : ℝ :=
  (∑ j ∈ ({a, b} : Finset (Fin n))ᶜ, TT c ε u a b j) / DD c ε u a b

theorem DD_comm (a b : Fin n) : DD c ε u a b = DD c ε u b a := by
  rw [DD, DD, ent_comm u a b]
  ring

theorem TT_comm (a b j : Fin n) : TT c ε u a b j = TT c ε u b a j := by
  rw [TT, TT, DD_comm c ε u a b, ent_comm u a b]
  ring

theorem gg_comm (a b : Fin n) : gg c ε u a b = gg c ε u b a := by
  rw [gg, gg, Finset.pair_comm, DD_comm c ε u a b]
  simp only [TT_comm c ε u a b]

theorem det_block_triple (L : Matrix (Fin n) (Fin n) ℝ) {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    (SeidelVolumeSampling.block L {i, j, k}).det =
      L i i * L j j * L k k - L i i * L j k * L k j - L i j * L j i * L k k +
        L i j * L j k * L k i + L i k * L j i * L k j - L i k * L j j * L k i := by
  let g : Fin 3 → ({i, j, k} : Finset (Fin n)) :=
    ![⟨i, by simp⟩, ⟨j, by simp⟩, ⟨k, by simp⟩]
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b <;> simp_all [g]
    · rintro ⟨x, hx⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← det_submatrix_equiv_self (Equiv.ofBijective g hg), det_fin_three]
  rfl

/-- The trace error of two columns of `K = I + ε B + ε² diag(e)`. -/
theorem error_KK {a b : Fin n} (hab : a ≠ b) (hD : DD c ε u a b ≠ 0) :
    error (KK c ε u) {a, b} = ((n - 2 : ℕ) : ℝ) + ε ^ 2 * gg c ε u a b := by
  have hblock : (SeidelVolumeSampling.block (KK c ε u) {a, b}).det = DD c ε u a b := by
    rw [SeidelVolumeSampling.det_block_pair _ hab, KK_self, KK_self, KK_ne c ε u hab,
      KK_ne c ε u hab.symm, ent_comm u b a, DD]
    ring
  have h := SeidelVolumeSampling.det_mul_error (K := KK c ε u) (I := {a, b})
    (by rw [hblock]; exact hD)
  rw [hblock] at h
  have h3 : ∀ j ∈ ({a, b} : Finset (Fin n))ᶜ,
      (SeidelVolumeSampling.block (KK c ε u) (insert j {a, b})).det =
        DD c ε u a b + ε ^ 2 * TT c ε u a b j := by
    intro j hj
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hj
    rw [det_block_triple _ hj.1 hj.2 hab]
    simp only [KK_self, KK_ne c ε u hj.1, KK_ne c ε u hj.2, KK_ne c ε u hab,
      KK_ne c ε u (Ne.symm hj.1), KK_ne c ε u (Ne.symm hj.2), KK_ne c ε u hab.symm]
    rw [ent_comm u j a, ent_comm u j b, ent_comm u b a, TT, DD]
    ring
  rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    card_compl, card_pair hab, Fintype.card_fin, nsmul_eq_mul] at h
  rw [error_eq_source, gg]
  field_simp
  linarith

theorem DD_zero (a b : Fin n) : DD c 0 u a b = 1 := by
  simp [DD]

/-- At `ε = 0`: `g_{ab} = ∑_j e_j - c_a - c_b + 2 B_{ab}²`. -/
theorem gg_zero {a b : Fin n} (hab : a ≠ b) :
    gg c 0 u a b = (∑ j, ee c u j) - c a - c b + 2 * ent u a b ^ 2 := by
  rw [gg, DD_zero, div_one]
  have hs := Finset.sum_compl_add_sum ({a, b} : Finset (Fin n)) (TT c 0 u a b)
  rw [sum_pair hab] at hs
  have hT : ∀ j, TT c 0 u a b j = ee c u j - ent u a j ^ 2 - ent u b j ^ 2 := by
    intro j
    simp only [TT, DD_zero]
    ring
  have ha : ∑ j, ent u a j ^ 2 = c a - ee c u a := by simp [ee]
  have hb : ∑ j, ent u b j ^ 2 = c b - ee c u b := by simp [ee]
  have hfull : ∑ j, (ee c u j - ent u a j ^ 2 - ent u b j ^ 2) =
      ∑ j, ee c u j - (c a - ee c u a) - (c b - ee c u b) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ha, hb]
  simp only [hT] at hs ⊢
  rw [hfull, ent_self, ent_self, ent_comm u b a] at hs
  linarith

section Smooth

variable {m : WithTop ℕ∞}

theorem contDiff_ent (x y : Fin n) :
    ContDiff ℝ m (fun z : ℝ × (Pair n → ℝ) => ent z.2 x y) := by
  suffices h : ContDiff ℝ m (fun u : Pair n → ℝ => ent u x y) from h.comp contDiff_snd
  unfold ent
  by_cases h : x < y
  · simp only [dif_pos h]
    exact contDiff_apply ℝ ℝ _
  · by_cases h' : y < x
    · simp only [dif_neg h, dif_pos h']
      exact contDiff_apply ℝ ℝ _
    · simp only [dif_neg h, dif_neg h']
      exact contDiff_const

theorem contDiff_ee (a : Fin n) :
    ContDiff ℝ m (fun z : ℝ × (Pair n → ℝ) => ee c z.2 a) := by
  unfold ee
  exact ((ContDiff.sum fun j _ => (contDiff_ent a j).pow 2).neg).add contDiff_const

theorem contDiff_DD (a b : Fin n) :
    ContDiff ℝ m (fun z : ℝ × (Pair n → ℝ) => DD c z.1 z.2 a b) := by
  have h1 := contDiff_ee (m := m) c a
  have h2 := contDiff_ee (m := m) c b
  have h3 := contDiff_ent (n := n) (m := m) a b
  unfold DD
  fun_prop

theorem contDiff_TT (a b j : Fin n) :
    ContDiff ℝ m (fun z : ℝ × (Pair n → ℝ) => TT c z.1 z.2 a b j) := by
  have h1 := contDiff_ee (m := m) c a
  have h2 := contDiff_ee (m := m) c b
  have h3 := contDiff_ee (m := m) c j
  have h4 := contDiff_ent (n := n) (m := m) a b
  have h5 := contDiff_ent (n := n) (m := m) a j
  have h6 := contDiff_ent (n := n) (m := m) b j
  have h7 := contDiff_DD (m := m) c a b
  unfold TT
  fun_prop

theorem contDiffAt_gg (a b : Fin n) {z : ℝ × (Pair n → ℝ)} (hz : DD c z.1 z.2 a b ≠ 0) :
    ContDiffAt ℝ m (fun z : ℝ × (Pair n → ℝ) => gg c z.1 z.2 a b) z := by
  unfold gg
  exact (ContDiff.sum fun j _ => contDiff_TT c a b j).contDiffAt.div
    (contDiff_DD c a b).contDiffAt hz

end Smooth

end TwoColumnEquality
