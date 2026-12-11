import TwoColumnEquality.Base
import SeidelVolumeSampling.Main

/-!
# The theorem: bases for even and odd `n`

Even `n`: the alternating threshold Seidel matrix (simple spectrum, `threshold_spectrum`), `c = 0`.
Odd `n = m + 1`: the last vertex is joined to the others with the weight `γ`, the threshold Seidel
matrix of the even order `m` sits on the others, and `c_last = 2 γ² - 2`. At `γ = 0` the matrix is
`T ⊕ (0)`, whose spectrum is simple because `det T` is odd (`det_threshold_ne_zero`); the Krylov
determinant keeps it simple for small `γ ≠ 0`.
-/

set_option autoImplicit false

namespace TwoColumnEquality

open Matrix Finset Filter Topology
open SeidelVolumeSampling (entry entry_comm entry_self sgn sgn_cases threshold threshold_apply
  enlarge)

/-- The determinant of an alternating threshold Seidel matrix of even order is odd. -/
theorem det_threshold_ne_zero (p : ℕ) : (threshold (2 * p + 2)).det ≠ 0 := by
  set m := 2 * p + 2 with hm
  let Tz : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun i j => if (i : ℕ) = j then 0 else (-1) ^ (max (i : ℕ) j)
  have hcast : (Int.castRingHom ℝ).mapMatrix Tz = threshold m := by
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, Tz, of_apply, threshold_apply, entry, sgn]
    split_ifs <;> simp
  have hneg : (-1 : ZMod 2) = 1 := by decide
  have h2 : (Int.castRingHom (ZMod 2)).mapMatrix Tz =
      1 + replicateCol (Fin 1) (fun _ : Fin m => (1 : ZMod 2)) *
        replicateRow (Fin 1) (fun _ : Fin m => (1 : ZMod 2)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, Tz, of_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, replicateCol_apply, replicateRow_apply, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    by_cases h : i = j
    · rw [if_pos (congrArg Fin.val h), if_pos h, map_zero]
      decide
    · rw [if_neg (fun h' => h (Fin.ext h')), if_neg h]
      simp [hneg]
  have hdet2 : (Int.castRingHom (ZMod 2)) Tz.det = 1 := by
    rw [RingHom.map_det, h2]
    refine (det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) _ _).trans ?_
    simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have : ((m : ℕ) : ZMod 2) = 0 := by
      rw [hm, ZMod.natCast_eq_zero_iff]
      exact ⟨p + 1, by ring⟩
    rw [this, add_zero]
  have hTz : Tz.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hdet2
    exact absurd hdet2 (by decide)
  rw [← hcast, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hTz

/-- The base of even order: the entries of the threshold Seidel matrix. -/
noncomputable def evenBase (n : ℕ) : Pair n → ℝ := fun q => entry q.1.1 q.1.2

theorem entry_sq {i j : ℕ} (h : i ≠ j) : entry i j ^ 2 = 1 := by
  rw [entry, if_neg h]
  rcases sgn_cases (max i j) with h' | h' <;> rw [h'] <;> norm_num

theorem Bm_evenBase (n : ℕ) : Bm (evenBase n) = threshold n := by
  ext i j
  simp only [Bm, of_apply, ent, evenBase, threshold_apply]
  split_ifs with h h'
  · rfl
  · exact entry_comm _ _
  · have : i = j := le_antisymm (not_lt.mp h') (not_lt.mp h)
    rw [this, entry_self]

theorem even_case (p : ℕ) (hp : 1 ≤ p) : ∃ lam : Fin (2 * p + 2) → ℝ, (∀ i, 0 < lam i) ∧
    Function.Injective lam ∧ x 2 lam = y 2 lam := by
  obtain ⟨V, hV, mu, hmu, hinj⟩ := SeidelVolumeSampling.threshold_spectrum p
  have hne : ∀ q : Pair (2 * p + 2), (q.1.1 : ℕ) ≠ q.1.2 := fun q h => (ne_of_lt q.2) (Fin.ext h)
  refine exists_of_base (by omega) 0 (evenBase _) (fun q h => ?_) 2 (fun q => ?_) hV hinj
    (hmu.trans (Bm_evenBase _).symm)
  · have := entry_sq (hne q)
    rw [show entry q.1.1 q.1.2 = evenBase _ q from rfl, h] at this
    norm_num at this
  · rw [show evenBase _ q = entry q.1.1 q.1.2 from rfl, entry_sq (hne q)]
    simp

section Odd

variable {m : ℕ}

/-- The base of odd order `m + 1`: the weight `γ` at the last vertex. -/
noncomputable def oddBase (m : ℕ) (γ : ℝ) : Pair (m + 1) → ℝ :=
  fun q => if q.1.2 = Fin.last m then γ else entry q.1.1 q.1.2

/-- The numbers `c` of the odd base. -/
noncomputable def oddC (m : ℕ) (γ : ℝ) : Fin (m + 1) → ℝ :=
  fun a => if a = Fin.last m then 2 * γ ^ 2 - 2 else 0

theorem ent_oddBase_cast (γ : ℝ) (i j : Fin m) :
    ent (oddBase m γ) i.castSucc j.castSucc = entry i j := by
  simp only [ent, oddBase, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last, if_false,
    Fin.val_castSucc]
  split_ifs with h h'
  · rfl
  · exact entry_comm _ _
  · have : i = j := le_antisymm (not_lt.mp h') (not_lt.mp h)
    rw [this, entry_self]

theorem ent_oddBase_last (γ : ℝ) (i : Fin m) : ent (oddBase m γ) i.castSucc (Fin.last m) = γ := by
  simp [ent, oddBase, Fin.castSucc_lt_last]

theorem ent_oddBase_last' (γ : ℝ) (i : Fin m) : ent (oddBase m γ) (Fin.last m) i.castSucc = γ := by
  rw [ent_comm, ent_oddBase_last]

theorem Bm_oddBase_zero : Bm (oddBase m 0) = enlarge (threshold m) 0 0 := by
  ext i j
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => simp [Bm, ent_self]
    | cast j => simp [Bm, ent_oddBase_last']
  | cast i => induction j using Fin.lastCases with
    | last => simp [Bm, ent_oddBase_last]
    | cast j => simp [Bm, ent_oddBase_cast, threshold_apply]

theorem continuous_Bm_oddBase : Continuous fun γ : ℝ => Bm (oddBase m γ) := by
  have hu : Continuous fun γ : ℝ => oddBase m γ := by
    refine continuous_pi fun q => ?_
    simp only [oddBase]
    split_ifs
    · exact continuous_id
    · exact continuous_const
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Bm, of_apply]
  exact (contDiff_ent (m := 0) i j).continuous.comp
    (f := fun γ : ℝ => ((0 : ℝ), oddBase m γ)) (continuous_const.prodMk hu)

/-- `T ⊕ (0)` has a simple spectrum. -/
theorem simple_enlarge (p : ℕ) : ∃ W ∈ orthogonalGroup (Fin (2 * p + 2 + 1)) ℝ,
    ∃ nu : Fin (2 * p + 2 + 1) → ℝ,
      SeidelVolumeSampling.conj W nu = enlarge (threshold (2 * p + 2)) 0 0 ∧
        Function.Injective nu := by
  obtain ⟨V, hV, mu, hmu, -⟩ := SeidelVolumeSampling.threshold_spectrum p
  let T := threshold (2 * p + 2)
  have hdet := det_threshold_ne_zero p
  have hne : ∀ i, mu i ≠ 0 - 0 := by
    intro i hi
    rw [sub_self] at hi
    have h := SeidelVolumeSampling.conj_mulVec_row hV mu i
    rw [hi, zero_smul, hmu] at h
    exact SeidelVolumeSampling.row_ne_zero hV i (eq_zero_of_mulVec_eq_zero hdet h)
  obtain ⟨W, hW, nu, hnu⟩ := SeidelVolumeSampling.exists_conj
    (SeidelVolumeSampling.enlarge_isSymm T 0 0 (SeidelVolumeSampling.isSeidel_threshold _).1)
  have hsplit : ∀ (θ : ℝ) (v : Fin (2 * p + 2 + 1) → ℝ),
      SeidelVolumeSampling.conj W nu *ᵥ v = θ • v →
      (0 - θ) * v (Fin.last _) = 0 ∧
        (T *ᵥ fun j => v j.castSucc) = (θ - 0) • fun j => v j.castSucc := by
    intro θ v hv
    rw [hnu] at hv
    constructor
    · have := congrFun hv (Fin.last _)
      rw [SeidelVolumeSampling.enlarge_mulVec_last, Pi.smul_apply, smul_eq_mul] at this
      linarith
    · ext i
      have := congrFun hv i.castSucc
      rw [SeidelVolumeSampling.enlarge_mulVec_castSucc, Pi.smul_apply, smul_eq_mul] at this
      rw [Pi.smul_apply, smul_eq_mul]
      linarith
  have hzero : ∀ v : Fin (2 * p + 2 + 1) → ℝ, (fun j : Fin (2 * p + 2) => v j.castSucc) = 0 →
      v (Fin.last _) = 0 → v = 0 := by
    intro v h1 h2
    ext i
    induction i using Fin.lastCases with
    | last => exact h2
    | cast i => exact congrFun h1 i
  refine ⟨W, hW, nu, hnu, SeidelVolumeSampling.injective_of_coordinate hW fun θ => ?_⟩
  by_cases hθ : θ = 0
  · refine ⟨Fin.last _, fun v hv hl => hzero v ?_ hl⟩
    have := (hsplit θ v hv).2
    rw [hθ, show T = SeidelVolumeSampling.conj V mu from hmu.symm] at this
    exact SeidelVolumeSampling.eq_zero_of_not_mem hV hne this
  · obtain ⟨r, hr⟩ := SeidelVolumeSampling.threshold_coordinate (p := p) (θ - 0)
    refine ⟨r.castSucc, fun v hv hl => ?_⟩
    obtain ⟨h1, h2⟩ := hsplit θ v hv
    exact hzero v (hr _ h2 hl)
      ((mul_eq_zero.mp h1).resolve_left (by rw [zero_sub]; exact neg_ne_zero.mpr hθ))

theorem odd_case (p : ℕ) : ∃ lam : Fin (2 * p + 2 + 1) → ℝ, (∀ i, 0 < lam i) ∧
    Function.Injective lam ∧ x 2 lam = y 2 lam := by
  obtain ⟨W1, hW1, nu, hnu, hinj⟩ := simple_enlarge p
  set v : Fin (2 * p + 2 + 1) → ℝ := W1ᵀ *ᵥ fun _ => 1
  have hc : Continuous fun γ : ℝ => (krylov (Bm (oddBase (2 * p + 2) γ)) v).det :=
    (continuous_det_krylov v).comp continuous_Bm_oddBase
  have h0 : (krylov (Bm (oddBase (2 * p + 2) 0)) v).det ≠ 0 := by
    rw [Bm_oddBase_zero, ← hnu]
    exact krylov_ne_zero hW1 hinj
  obtain ⟨γ, hγ, hγ0⟩ := exists_ne_zero_of_mem_nhds (hc.continuousAt.eventually_ne h0)
  obtain ⟨W0, hW0, mu0, hmu0⟩ := SeidelVolumeSampling.exists_conj (Bm_isSymm (oddBase _ γ))
  have hinj0 : Function.Injective mu0 := injective_of_krylov hW0 (v := v) (by rw [hmu0]; exact hγ)
  have hne : ∀ q : Pair (2 * p + 2 + 1), (q.1.1 : ℕ) ≠ q.1.2 :=
    fun q h => (ne_of_lt q.2) (Fin.ext h)
  have hlast : ∀ q : Pair (2 * p + 2 + 1), q.1.1 ≠ Fin.last _ := fun q h =>
    absurd (h ▸ q.2) (not_lt.mpr (Fin.le_last _))
  refine exists_of_base (by omega) (oddC _ γ) (oddBase _ γ) (fun q => ?_) 2 (fun q => ?_) hW0
    hinj0 hmu0
  · simp only [oddBase]
    split_ifs
    · exact hγ0
    · intro h
      have := entry_sq (hne q)
      rw [h] at this
      norm_num at this
  · simp only [oddBase, oddC, hlast q, if_false]
    split_ifs with h
    · ring
    · rw [entry_sq (hne q)]
      ring

end Odd

/-- For every `n ≥ 5` there are `n` distinct positive numbers with `x_2 = y_2`. -/
theorem main : Statement := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have := even_case p (by omega)
    rwa [show 2 * p + 2 = p + 1 + (p + 1) by ring] at this
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have := odd_case p
    rwa [show 2 * p + 2 + 1 = 2 * (p + 1) + 1 by ring] at this

end TwoColumnEquality
