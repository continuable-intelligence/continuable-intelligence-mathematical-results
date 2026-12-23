import Mathlib
import HadwigerAndPlane.MixerPolarForm
import HadwigerAndPlane.CutForms

set_option autoImplicit false

/-!
# The polar form of `T(x, 𝔞_l(s, z))` on the free `Z` bits

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: for a tag-`l` atom one indexed matrix contributes through the forward forms
`Z_eᵀ L v` and the reverse forms `vᵀ L Z_f`, each pair a bilinear product with middle matrix `H_e`
or `H_f`, and `T⁰` has no `Z` variables (Section 5). Definitions and proofs are ours, from mathlib
alone; the Lean code of the claim is not used. The field is `ZMod 2`.

* `withZ z₀ ζ` (the `Z` block replaced by `ζ`), `zDir s` (the `Z` directions of `v(s, ·)`) and
  `pointVec_withZ`: `v(s, z₀[Z := ζ]) = v(s, z₀[Z := 0]) + zDir s *ᵥ ζ`.
* `atomTup`, `atom` (def:atom: the cut profile of `w_l = v vᵀ`, `w_t = 0`), `cutMap_atomTup`.
* `cutT0_atom_withZ`: `T⁰(x, 𝔞_l(s, z₀[Z := ζ]))` does not depend on `ζ`.
* `mixSel`, `mixA`, `mixB` (the forward and reverse forms on `κ = Fin J × ℰ × ℰ × Bool`),
  `cutT1_atom`: `T¹(x, 𝔞)` is `∑_k (A_k v) ⬝ H_k (B_k v)` when `x_e = Z_e H_e Z_eᵀ`.
* `atomQuad`, `mixRead`, `polar_cutT_atom`: the polar form of `ζ ↦ T(x, 𝔞_l(s, z₀[Z := ζ]))` is
  `ζ ⬝ (Φᵀ P Φ) ζ'` with `P = formalPolar (H ∘ mixSel)` and `Φ` the stacked `Z`-linear parts,
  independent of the non-`Z` coordinates `z₀`; witness `polar_cutT_atom_hyps_witness`.
-/

namespace HadwigerAndPlane

open Matrix

section MixerAtom

variable {g n b j : ℕ}

/-- The base value `z₀` with its `Z` block (`Sum.inr 2`) replaced by `ζ`. -/
def withZ (z₀ : BaseCoord g n → ZMod 2) (ζ : Fin n → ZMod 2) : BaseCoord g n → ZMod 2 :=
  fun c => if c.1 = Sum.inr 2 then ζ c.2 else z₀ c

/-- The `Z` directions of `v(s, ·)`: column `i` is `p_s` on the coordinates `(u, Z_i)`. -/
def zDir (s : Fin b → ZMod 2) : Matrix (Coord g n b j) (Fin n) (ZMod 2) :=
  Matrix.of fun c i => if c.2 = some (Sum.inr 2, i) then selEval s c.1 else 0

/-- `v(s, z₀[Z := ζ])` is affine in `ζ` with linear part `zDir s`. -/
theorem pointVec_withZ (s : Fin b → ZMod 2) (z₀ : BaseCoord g n → ZMod 2) (ζ : Fin n → ZMod 2) :
    pointVec (j := j) s (withZ z₀ ζ) = pointVec s (withZ z₀ 0) + zDir s *ᵥ ζ := by
  funext c
  obtain ⟨u, o⟩ := c
  rcases o with _ | ⟨bk, i⟩
  · simp [pointVec, zDir, mulVec, dotProduct]
  · by_cases hb : bk = Sum.inr 2
    · subst hb
      simp [pointVec, withZ, zDir, mulVec, dotProduct]
    · simp [pointVec, withZ, zDir, mulVec, dotProduct, hb]

theorem admissibleAt_withZ {l : ZMod g} {z₀ : BaseCoord g n → ZMod 2} (hz : AdmissibleAt l z₀)
    (ζ : Fin n → ZMod 2) : AdmissibleAt l (withZ z₀ ζ) := by
  intro d t i hl
  simp [withZ, hz d t i hl]

/-- The representation `w_l = v(s, z) v(s, z)ᵀ`, `w_t = 0` for `t ≠ l` of an atom (def:atom). -/
def atomTup (l : ZMod g) (s : Fin b → ZMod 2) (z : BaseCoord g n → ZMod 2) : Tup g n b j :=
  fun t => if t = l then pointMoment s z else 0

theorem atomTup_mem {l : ZMod g} {s : Fin b → ZMod 2} {z : BaseCoord g n → ZMod 2}
    (hz : AdmissibleAt l z) (t : ZMod g) :
    atomTup (j := j) l s z t ∈ momentSpaceAt (n := n) (b := b) j t := by
  unfold atomTup
  split_ifs with h
  · subst h
    exact Submodule.subset_span ⟨s, z, hz, rfl⟩
  · exact zero_mem _

/-- The atom `𝔞_l(s, z) ∈ 𝒳` (def:atom, Section 5). -/
def atom (l : ZMod g) (s : Fin b → ZMod 2) (z : BaseCoord g n → ZMod 2) (hz : AdmissibleAt l z) :
    cutProfileSpace g n b j :=
  ⟨cutMap g n b j (atomTup l s z),
    Submodule.mem_map.2 ⟨atomTup l s z, fun t _ => atomTup_mem hz t, rfl⟩⟩

/-- The component of an atom: `v vᵀ` at every component incident with `l`, zero elsewhere. -/
theorem cutMap_atomTup (l : ZMod g) (s : Fin b → ZMod 2) (z : BaseCoord g n → ZMod 2) :
    cutMap g n b j (atomTup l s z) =
      fun e => if l ∈ e.1 then vecMulVec (pointVec s z) (pointVec s z) else 0 := by
  funext e
  rw [cutMap_apply]
  simp [atomTup, pointMoment]

theorem descend_atom [NeZero g] (F : Tup g n b j →ₗ[ZMod 2] ZMod 2)
    (hF : ∀ c ∈ momentSpaceStar g n b j, F (fun _ => c) = 0) {l : ZMod g} {s : Fin b → ZMod 2}
    {z : BaseCoord g n → ZMod 2} (hz : AdmissibleAt l z) :
    descend F hF (atom l s z hz) = F (atomTup l s z) :=
  descend_apply_of_rep F hF _ (atomTup_mem hz) rfl

variable {r₀ : ℕ}

theorem aRep_atomTup_withZ [NeZero g] (pr : Fin r₀ → Fin n × Fin n) (t l : ZMod g)
    (s : Fin b → ZMod 2) (z₀ : BaseCoord g n → ZMod 2) (ζ ζ' : Fin n → ZMod 2) :
    aRep (j := j) pr t (atomTup l s (withZ z₀ ζ)) =
      aRep (j := j) pr t (atomTup l s (withZ z₀ ζ')) := by
  rw [aRep_apply, aRep_apply]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun d _ => ?_
  unfold atomTup
  split_ifs
  · rw [etaDT_pointMoment, etaDT_pointMoment]
    simp [withZ]
  · rfl

theorem bRep_atomTup_withZ [NeZero g] (pr : Fin r₀ → Fin n × Fin n) (t l : ZMod g)
    (s : Fin b → ZMod 2) (z₀ : BaseCoord g n → ZMod 2) (ζ ζ' : Fin n → ZMod 2) :
    bRep (j := j) pr t (atomTup l s (withZ z₀ ζ)) =
      bRep (j := j) pr t (atomTup l s (withZ z₀ ζ')) := by
  rw [bRep_apply, bRep_apply]
  refine Finset.sum_congr rfl fun l' _ => ?_
  unfold atomTup
  split_ifs
  · rw [etaS_pointMoment, etaS_pointMoment]
    simp [withZ]
  · rfl

/-- `T⁰` has no `Z` variables (Section 5): on an atom it reads only the `O` and `S` blocks. -/
theorem cutT0_atom_withZ [NeZero g] (hg : Odd g) (pr : Fin r₀ → Fin n × Fin n)
    (x : cutProfileSpace g n b j) {l : ZMod g} (s : Fin b → ZMod 2)
    {z₀ : BaseCoord g n → ZMod 2} (hz : AdmissibleAt l z₀) (ζ ζ' : Fin n → ZMod 2) :
    cutT0 hg j pr x (atom l s (withZ z₀ ζ) (admissibleAt_withZ hz ζ)) =
      cutT0 hg j pr x (atom l s (withZ z₀ ζ') (admissibleAt_withZ hz ζ')) := by
  have hA : ∀ t, cutA j pr t (atom l s (withZ z₀ ζ) (admissibleAt_withZ hz ζ)) =
      cutA j pr t (atom l s (withZ z₀ ζ') (admissibleAt_withZ hz ζ')) := fun t => by
    unfold cutA
    rw [descend_atom, descend_atom, aRep_atomTup_withZ pr t l s z₀ ζ ζ']
  have hB : ∀ t, cutB hg j pr t (atom l s (withZ z₀ ζ) (admissibleAt_withZ hz ζ)) =
      cutB hg j pr t (atom l s (withZ z₀ ζ') (admissibleAt_withZ hz ζ')) := fun t => by
    unfold cutB
    rw [descend_atom, descend_atom, bRep_atomTup_withZ pr t l s z₀ ζ ζ']
  rw [cutT0_apply, cutT0_apply, cutATot_eq_sum pr (atom l s (withZ z₀ ζ) _),
    cutATot_eq_sum pr (atom l s (withZ z₀ ζ') _)]
  simp only [hA, hB]

/-- `⟨A, p qᵀ⟩ = p ⬝ A q`. -/
theorem frob_vecMulVec_right {α : Type*} [Fintype α] (A : Matrix α α (ZMod 2)) (p q : α → ZMod 2) :
    frob A (vecMulVec p q) = p ⬝ᵥ (A *ᵥ q) := by
  simp only [frob, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `⟨p qᵀ, B⟩ = p ⬝ B q`. -/
theorem frob_vecMulVec_left {α : Type*} [Fintype α] (B : Matrix α α (ZMod 2)) (p q : α → ZMod 2) :
    frob (vecMulVec p q) B = p ⬝ᵥ (B *ᵥ q) := by
  simp only [frob, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `a ⬝ (Z H Zᵀ) w = (Zᵀ a) ⬝ H (Zᵀ w)`. -/
theorem dotProduct_factor {α : Type*} [Fintype α] {r : ℕ} (a w : α → ZMod 2)
    (Z : Matrix α (Fin r) (ZMod 2)) (H : Matrix (Fin r) (Fin r) (ZMod 2)) :
    a ⬝ᵥ ((Z * H * Zᵀ) *ᵥ w) = (Zᵀ *ᵥ a) ⬝ᵥ (H *ᵥ (Zᵀ *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a Z, ← mulVec_transpose]

/-- The forward product of one indexed matrix (Section 5). -/
theorem frob_fwd {α : Type*} [Fintype α] {r : ℕ} (Lm Rm : Matrix α α (ZMod 2))
    (Z : Matrix α (Fin r) (ZMod 2)) (H : Matrix (Fin r) (Fin r) (ZMod 2)) (v : α → ZMod 2)
    (p : Prop) [Decidable p] :
    frob (Z * H * Zᵀ) (Lm * (if p then vecMulVec v v else 0) * Rmᵀ) =
      ((if p then Zᵀ * Lm else 0) *ᵥ v) ⬝ᵥ (H *ᵥ ((Zᵀ * Rm) *ᵥ v)) := by
  split_ifs
  · rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, frob_vecMulVec_right, dotProduct_factor,
      ← mulVec_mulVec v Zᵀ Lm, ← mulVec_mulVec v Zᵀ Rm]
  · simp [frob]

/-- The reverse product of one indexed matrix (Section 5). -/
theorem frob_rev {α : Type*} [Fintype α] {r : ℕ} (Lm Rm : Matrix α α (ZMod 2))
    (Z : Matrix α (Fin r) (ZMod 2)) (H : Matrix (Fin r) (Fin r) (ZMod 2)) (v : α → ZMod 2)
    (p : Prop) [Decidable p] :
    frob (if p then vecMulVec v v else 0) (Lm * (Z * H * Zᵀ) * Rmᵀ) =
      ((if p then Zᵀ * Lmᵀ else 0) *ᵥ v) ⬝ᵥ (H *ᵥ ((Zᵀ * Rmᵀ) *ᵥ v)) := by
  split_ifs
  · rw [frob_vecMulVec_left, ← mulVec_mulVec v (Lm * (Z * H * Zᵀ)) Rmᵀ,
      ← mulVec_mulVec _ Lm (Z * H * Zᵀ), dotProduct_mulVec v Lm, ← mulVec_transpose,
      dotProduct_factor, ← mulVec_mulVec v Zᵀ Lmᵀ, ← mulVec_mulVec v Zᵀ Rmᵀ]
  · simp [frob]

/-- The component of `κ = Fin J × ℰ × ℰ × Bool` whose factorization a product uses: `e` for a
forward product (`true`), `f` for a reverse product (`false`). -/
def mixSel {J : ℕ} (k : Fin J × Component g × Component g × Bool) : Component g :=
  cond k.2.2.2 k.2.1 k.2.2.1

/-- The left forms: `[l ∈ f] Z_eᵀ L` (forward) and `[l ∈ e] Z_fᵀ Lᵀ` (reverse). -/
def mixA [NeZero g] {J : ℕ} {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (L : Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (l : ZMod g) :
    (k : Fin J × Component g × Component g × Bool) →
      Matrix (Fin (r (mixSel k))) (Coord g n b j) (ZMod 2)
  | (i, e, f, true) => if l ∈ f.1 then (Z e)ᵀ * L i e f else 0
  | (i, e, f, false) => if l ∈ e.1 then (Z f)ᵀ * (L i e f)ᵀ else 0

/-- The right forms: `Z_eᵀ R` (forward) and `Z_fᵀ Rᵀ` (reverse). -/
def mixB [NeZero g] {J : ℕ} {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (R : Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    (k : Fin J × Component g × Component g × Bool) →
      Matrix (Fin (r (mixSel k))) (Coord g n b j) (ZMod 2)
  | (i, e, f, true) => (Z e)ᵀ * R i e f
  | (i, e, f, false) => (Z f)ᵀ * (R i e f)ᵀ

theorem cutB1_apply [NeZero g] {J : ℕ} (L R : Fin J → Component g → Component g →
      Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (X Y : Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    cutB1 L R X Y = ∑ i, ∑ e, ∑ f, frob (X e) (L i e f * Y f * (R i e f)ᵀ) := rfl

/-- `T¹` on an atom (Section 5): a sum of bilinear products of the forward and reverse forms with
middle matrices `H_e`, `H_f`. -/
theorem cutT1_atom [NeZero g] {J : ℕ} (L R : Fin J → Component g → Component g →
      Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    {r : Component g → ℕ} (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (H : (e : Component g) → Matrix (Fin (r e)) (Fin (r e)) (ZMod 2))
    (X : Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (hX : ∀ e, X e = Z e * H e * (Z e)ᵀ) (l : ZMod g) (v : Coord g n b j → ZMod 2) :
    cutT1 L R X (fun e => if l ∈ e.1 then vecMulVec v v else 0) =
      ∑ k, (mixA Z L l k *ᵥ v) ⬝ᵥ (H (mixSel k) *ᵥ (mixB Z R k *ᵥ v)) := by
  simp only [cutT1, LinearMap.add_apply, LinearMap.flip_apply, cutB1_apply,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hX e, hX f]
  exact congrArg₂ (· + ·) (frob_fwd _ _ _ _ _ _) (frob_rev _ _ _ _ _ _)

/-- The quadratic `ζ ↦ T(x, 𝔞_l(s, z₀[Z := ζ]))` of the free `Z` bits. -/
noncomputable def atomQuad [NeZero g] (hg : Odd g) (pr : Fin r₀ → Fin n × Fin n) {J : ℕ}
    (L R : Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (x : cutProfileSpace g n b j) (l : ZMod g) (s : Fin b → ZMod 2)
    {z₀ : BaseCoord g n → ZMod 2} (hz : AdmissibleAt l z₀) (ζ : Fin n → ZMod 2) : ZMod 2 :=
  cutT hg pr L R x (atom l s (withZ z₀ ζ) (admissibleAt_withZ hz ζ))

/-- The stacked `Z`-linear parts `Φ` of the forward and reverse forms (independent of the non-`Z`
coordinates, Section 5). -/
def mixRead [NeZero g] {J : ℕ} {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (L R : Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (l : ZMod g) (s : Fin b → ZMod 2) :
    Matrix (Σ k : Fin J × Component g × Component g × Bool,
      Fin (r (mixSel k)) ⊕ Fin (r (mixSel k))) (Fin n) (ZMod 2) :=
  stackRead (fun k => mixA Z L l k * zDir (g := g) (n := n) (j := j) s)
    (fun k => mixB Z R k * zDir (g := g) (n := n) (j := j) s)

/-- The read polar matrix ¦Φᵀ P Φ¦ on the free ¦Z¦ bits, ¦P = formalPolar (H ∘ mixSel)¦. -/
def atomPolar [NeZero g] {J : ℕ} {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (H : (e : Component g) → Matrix (Fin (r e)) (Fin (r e)) (ZMod 2))
    (L R : Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (l : ZMod g) (s : Fin b → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  let Φ : Matrix (Σ k : Fin J × Component g × Component g × Bool,
      Fin (r (mixSel k)) ⊕ Fin (r (mixSel k))) (Fin n) (ZMod 2) := mixRead Z L R l s
  let P : Matrix (Σ k : Fin J × Component g × Component g × Bool,
      Fin (r (mixSel k)) ⊕ Fin (r (mixSel k))) (Σ k : Fin J × Component g × Component g × Bool,
      Fin (r (mixSel k)) ⊕ Fin (r (mixSel k))) (ZMod 2) := formalPolar (fun k => H (mixSel k))
  Φᵀ * P * Φ

theorem atomQuad_eq [NeZero g] (hg : Odd g) (pr : Fin r₀ → Fin n × Fin n) {J : ℕ}
    (L R : Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (x : cutProfileSpace g n b j) {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (H : (e : Component g) → Matrix (Fin (r e)) (Fin (r e)) (ZMod 2))
    (hx : ∀ e, (x : Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) e =
      Z e * H e * (Z e)ᵀ)
    (l : ZMod g) (s : Fin b → ZMod 2) {z₀ : BaseCoord g n → ZMod 2} (hz : AdmissibleAt l z₀)
    (ζ : Fin n → ZMod 2) :
    atomQuad hg pr L R x l s hz ζ =
      cutT0 hg j pr x (atom l s (withZ z₀ 0) (admissibleAt_withZ hz 0)) +
        formalQuad (a := fun k => r (mixSel k)) (b := fun k => r (mixSel k))
          (fun k => H (mixSel k)) (fun k => mixA Z L l k *ᵥ pointVec s (withZ z₀ 0))
          (fun k => mixA Z L l k * zDir (g := g) (n := n) (j := j) s)
          (fun k => mixB Z R k *ᵥ pointVec s (withZ z₀ 0))
          (fun k => mixB Z R k * zDir (g := g) (n := n) (j := j) s) ζ := by
  unfold atomQuad
  simp only [cutT, LinearMap.add_apply, LinearMap.compl₁₂_apply, Submodule.subtype_apply]
  rw [cutT0_atom_withZ hg pr x s hz ζ 0]
  congr 1
  simp only [atom]
  rw [cutMap_atomTup, cutT1_atom L R Z H _ hx, pointVec_withZ s z₀ ζ]
  unfold formalQuad
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mulVec_add, mulVec_mulVec]

/-- `T⁰` contributes no `Z` term. -/
theorem polar_cutT_atom [NeZero g] (hg : Odd g) (pr : Fin r₀ → Fin n × Fin n) {J : ℕ}
    (L R : Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (x : cutProfileSpace g n b j) {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (H : (e : Component g) → Matrix (Fin (r e)) (Fin (r e)) (ZMod 2))
    (hx : ∀ e, (x : Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) e =
      Z e * H e * (Z e)ᵀ)
    (l : ZMod g) (s : Fin b → ZMod 2) {z₀ : BaseCoord g n → ZMod 2} (hz : AdmissibleAt l z₀)
    (ζ ζ' : Fin n → ZMod 2) :
    atomQuad hg pr L R x l s hz (ζ + ζ') - atomQuad hg pr L R x l s hz ζ -
        atomQuad hg pr L R x l s hz ζ' + atomQuad hg pr L R x l s hz 0 =
      ζ ⬝ᵥ (atomPolar Z H L R l s *ᵥ ζ') := by
  have h := polar_formal_eq (a := fun k => r (mixSel k)) (b := fun k => r (mixSel k))
    (fun k => H (mixSel k)) (fun k => mixA Z L l k *ᵥ pointVec s (withZ z₀ 0))
    (fun k => mixA Z L l k * zDir (g := g) (n := n) (j := j) s)
    (fun k => mixB Z R k *ᵥ pointVec s (withZ z₀ 0))
    (fun k => mixB Z R k * zDir (g := g) (n := n) (j := j) s) ζ ζ'
  simp only [atomQuad_eq hg pr L R x Z H hx l s hz, atomPolar, mixRead]
  linear_combination h

/-- Satisfiability of the hypotheses of `polar_cutT_atom` (regression guard, not evidence): the
zero profile factors with `r = 0`, and the zero base value is allowed at every tag. -/
theorem polar_cutT_atom_hyps_witness (l : ZMod g) :
    (∀ e : Component g,
      ((0 : cutProfileSpace g n b j) : Component g → Matrix (Coord g n b j) (Coord g n b j)
        (ZMod 2)) e =
        (0 : Matrix (Coord g n b j) (Fin 0) (ZMod 2)) * (0 : Matrix (Fin 0) (Fin 0) (ZMod 2)) *
          (0 : Matrix (Coord g n b j) (Fin 0) (ZMod 2))ᵀ) ∧
      AdmissibleAt l (fun _ : BaseCoord g n => (0 : ZMod 2)) :=
  ⟨fun _ => by simp, fun _ _ _ _ => rfl⟩

end MixerAtom

end HadwigerAndPlane
