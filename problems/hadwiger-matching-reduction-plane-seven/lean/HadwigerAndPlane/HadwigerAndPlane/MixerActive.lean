import Mathlib
import HadwigerAndPlane.MixerAtom

set_option autoImplicit false

/-!
# The active forms of a tag-`l` atom

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: "For a tag-`l` atom the contribution from a single indexed matrix uses the
forward forms `Z_eᵀ L v` when `l ∈ f`, and the reverse forms `vᵀ L Z_f` when `l ∈ e`, and the
corresponding forms for `R`" (Section 5). Definitions and proofs are ours, from mathlib alone; the
Lean code of the claim is not used.

* `zDir_rank`: the `n` free `Z` directions of `v(s, ·)` are independent.
* `dotProduct_stack_polar`, `matrix_eq_of_dotProduct`, `stack_polar_restrict`: the polar matrix
  `Φᵀ P Φ` of a stacked read-off only sees indices with nonzero left forms.
* `mixActive`, `mixA_inactive`: the index `(i, e, f, true)` is active at `l` iff `l ∈ f`,
  `(i, e, f, false)` iff `l ∈ e`; inactive indices have zero left forms.
* `omL`, `omR`, `actEntry`, `actSel`, `coordRows`, `reindexMats`, `actRead`: the active read-off
  `Φ_act` as a linear map of the matrices `ω = (L, R)`: the selection `actSel` of the active rows
  composed with the read-off `readPairPi` of the independent matrices; `actRead_apply`: it is the
  stack of the active forms `mixA * zDir s`, `mixB * zDir s`.
* `atomPolar_eq_act`: `atomPolar = Φ_actᵀ P_act Φ_act` over the active indices.

No `decide`, `fin_cases` or `omega` in this module.
-/

namespace HadwigerAndPlane

open Matrix

section MixerActive

variable {g n b j : ℕ}

/-- The `n` free `Z` directions of `v(s, ·)` are independent: `rank (zDir s) = n`. -/
theorem zDir_rank [NeZero g] (s : Fin b → ZMod 2) :
    (zDir (g := g) (n := n) (j := j) s).rank = n := by
  refine le_antisymm ?_ ?_
  · simpa using rank_le_card_width (zDir (g := g) (n := n) (j := j) s)
  · have h : (zDir (g := g) (n := n) (j := j) s).submatrix
        (fun i : Fin n => ((sel0 : SelMono b j), some ((Sum.inr 2 : Block g), i))) id = 1 := by
      ext i i'
      simp [zDir, selEval_sel0, Matrix.one_apply]
    have hle := rank_submatrix_le (zDir (g := g) (n := n) (j := j) s)
      (fun i : Fin n => ((sel0 : SelMono b j), some ((Sum.inr 2 : Block g), i))) id
    rw [h, rank_one, Fintype.card_fin] at hle
    exact hle

variable {F : Type*} [Field F]

/-- The pairing with `Φᵀ P Φ`, block by block. -/
theorem dotProduct_stack_polar {κ : Type*} [Fintype κ] [DecidableEq κ] {a c : κ → ℕ} {m : ℕ}
    (G : (k : κ) → Matrix (Fin (a k)) (Fin (c k)) F) (α : (k : κ) → Matrix (Fin (a k)) (Fin m) F)
    (β : (k : κ) → Matrix (Fin (c k)) (Fin m) F) (ζ ζ' : Fin m → F) :
    ζ ⬝ᵥ (((stackRead α β)ᵀ * formalPolar G * stackRead α β) *ᵥ ζ') =
      ∑ k, ((α k *ᵥ ζ) ⬝ᵥ (G k *ᵥ (β k *ᵥ ζ')) + (β k *ᵥ ζ) ⬝ᵥ ((G k)ᵀ *ᵥ (α k *ᵥ ζ'))) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_formalPolar]
  rfl

/-- Two square matrices with the same pairing `ζ ⬝ M ζ'` are equal. -/
theorem matrix_eq_of_dotProduct {ι : Type*} [Fintype ι] {M N : Matrix ι ι F}
    (h : ∀ ζ ζ' : ι → F, ζ ⬝ᵥ (M *ᵥ ζ') = ζ ⬝ᵥ (N *ᵥ ζ')) : M = N := by
  classical
  ext i i'
  have hi := h (Pi.single i 1) (Pi.single i' 1)
  simpa [Matrix.mulVec_single_one, single_one_dotProduct] using hi

/-- Indices whose left forms vanish do not contribute to `Φᵀ P Φ`. -/
theorem stack_polar_restrict {κ : Type*} [Fintype κ] [DecidableEq κ] {a c : κ → ℕ} {m : ℕ}
    (p : κ → Prop) [DecidablePred p] [DecidableEq {k // p k}]
    (G : (k : κ) → Matrix (Fin (a k)) (Fin (c k)) F) (α : (k : κ) → Matrix (Fin (a k)) (Fin m) F)
    (β : (k : κ) → Matrix (Fin (c k)) (Fin m) F) (hα : ∀ k, ¬ p k → α k = 0) :
    (stackRead α β)ᵀ * formalPolar G * stackRead α β =
      (stackRead (fun k : {k // p k} => α k.1) (fun k => β k.1))ᵀ *
        formalPolar (fun k : {k // p k} => G k.1) *
          stackRead (fun k : {k // p k} => α k.1) (fun k => β k.1) := by
  refine matrix_eq_of_dotProduct fun ζ ζ' => ?_
  rw [dotProduct_stack_polar, dotProduct_stack_polar,
    ← Fintype.sum_subtype_add_sum_subtype p]
  have h0 : ∑ k : {k // ¬ p k}, ((α k.1 *ᵥ ζ) ⬝ᵥ (G k.1 *ᵥ (β k.1 *ᵥ ζ')) +
      (β k.1 *ᵥ ζ) ⬝ᵥ ((G k.1)ᵀ *ᵥ (α k.1 *ᵥ ζ'))) = 0 :=
    Finset.sum_eq_zero fun k _ => by simp [hα k.1 k.2]
  rw [h0, add_zero]

/-- The index set `κ = Fin J × ℰ × ℰ × Bool` of the forward (`true`) and reverse forms. -/
abbrev MixIdx (g J : ℕ) := Fin J × Component g × Component g × Bool

/-- The index set `Fin J × Bool × ℰ × ℰ` of the matrices `L` (`true`) and `R` (`false`). -/
abbrev MatIdx (g J : ℕ) := Fin J × Bool × Component g × Component g

/-- The component whose incidence with the tag activates an index: `f` for a forward index, `e` for
a reverse one (Section 5). -/
abbrev mixActive {J : ℕ} (l : ZMod g) (k : MixIdx g J) : Prop :=
  l ∈ (cond k.2.2.2 k.2.2.1 k.2.1).1

/-- Decidable equality of the active indices. -/
instance mixActiveDecEq {J : ℕ} (l : ZMod g) : DecidableEq {k : MixIdx g J // mixActive l k} :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- The rows of the active read-off: an active index and the two sides of its product. -/
abbrev ActRow (J : ℕ) (r : Component g → ℕ) (l : ZMod g) :=
  Σ k : {k : MixIdx g J // mixActive l k}, Fin (r (mixSel k.1)) ⊕ Fin (r (mixSel k.1))

theorem mixA_inactive [NeZero g] {J : ℕ} {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (L : Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (l : ZMod g) (k : MixIdx g J) (hk : ¬ mixActive l k) :
    mixA Z L l k = 0 := by
  obtain ⟨i, e, f, _ | _⟩ := k
  · simp only [mixActive, cond_false] at hk
    simp [mixA, hk]
  · simp only [mixActive, cond_true] at hk
    simp [mixA, hk]

/-- The matrices `L` (`true`) of one family `ω`. -/
def omL {J : ℕ} (ω : MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) :=
  fun i e f => ω (i, true, e, f)

/-- The matrices `R` (`false`) of one family `ω`. -/
def omR {J : ℕ} (ω : MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) :=
  fun i e f => ω (i, false, e, f)

/-- One row entry of the active read-off, taken from the forward and reverse read-offs `y` of the
matrices: the forward rows of `(i, e, f, true)` read `Z_eᵀ L v` and `Z_eᵀ R v`, the reverse rows of
`(i, e, f, false)` read `vᵀ L Z_f` and `vᵀ R Z_f` (transposed). -/
def actEntry {J : ℕ} {r : Component g → ℕ}
    (y : (k : MatIdx g J) → Matrix (Fin (r k.2.2.1)) (Fin n) (ZMod 2) ×
      Matrix (Fin n) (Fin (r k.2.2.2)) (ZMod 2)) :
    (k : MixIdx g J) → Fin (r (mixSel k)) ⊕ Fin (r (mixSel k)) → Fin n → ZMod 2
  | (i, e, f, true), Sum.inl c, t => (y (i, true, e, f)).1 c t
  | (i, e, f, true), Sum.inr c, t => (y (i, false, e, f)).1 c t
  | (i, e, f, false), Sum.inl c, t => (y (i, true, e, f)).2 t c
  | (i, e, f, false), Sum.inr c, t => (y (i, false, e, f)).2 t c

/-- The selection of the active rows, a linear map. -/
def actSel {J : ℕ} {r : Component g → ℕ} (l : ZMod g) :
    ((k : MatIdx g J) → Matrix (Fin (r k.2.2.1)) (Fin n) (ZMod 2) ×
      Matrix (Fin n) (Fin (r k.2.2.2)) (ZMod 2)) →ₗ[ZMod 2]
      Matrix (ActRow J r l) (Fin n) (ZMod 2) where
  toFun y := Matrix.of fun c t => actEntry y c.1.1 c.2 t
  map_add' y y' := by
    ext ⟨⟨⟨i, e, f, _ | _⟩, hk⟩, c | c⟩ t <;> rfl
  map_smul' a y := by
    ext ⟨⟨⟨i, e, f, _ | _⟩, hk⟩, c | c⟩ t <;> rfl

/-- A matrix on `Coord` rows read on `Fin (card Coord)` rows. -/
noncomputable def coordRows [NeZero g] {β : Type*} (M : Matrix (Coord g n b j) β (ZMod 2)) :
    Matrix (Fin (Fintype.card (Coord g n b j))) β (ZMod 2) :=
  M.submatrix (Fintype.equivFin (Coord g n b j)).symm id

/-- The family `ω` read on `Fin (card Coord)` coordinates, a linear map. -/
noncomputable def reindexMats [NeZero g] {J : ℕ} :
    (MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) →ₗ[ZMod 2]
      (MatIdx g J → Matrix (Fin (Fintype.card (Coord g n b j)))
        (Fin (Fintype.card (Coord g n b j))) (ZMod 2)) :=
  LinearMap.pi fun k => (reindexLinearEquiv (ZMod 2) (ZMod 2) (Fintype.equivFin (Coord g n b j))
    (Fintype.equivFin (Coord g n b j))).toLinearMap ∘ₗ LinearMap.proj k

theorem coordRows_read [NeZero g] {β γ : Type*} (A : Matrix (Coord g n b j) β (ZMod 2))
    (M : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) (B : Matrix (Coord g n b j) γ (ZMod 2)) :
    (coordRows A)ᵀ * reindex (Fintype.equivFin (Coord g n b j))
      (Fintype.equivFin (Coord g n b j)) M * coordRows B = Aᵀ * M * B := by
  rw [coordRows, coordRows, transpose_submatrix, reindex_apply, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_id_id]

/-- The active read-off `Φ_act` as a linear map of `ω = (L, R)`: the forward and reverse read-off
`readPairPi` of the independent matrices, then the selection of the active rows. -/
noncomputable def actRead [NeZero g] {J : ℕ} {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (l : ZMod g) (s : Fin b → ZMod 2) :
    (MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) →ₗ[ZMod 2]
      Matrix (ActRow J r l) (Fin n) (ZMod 2) :=
  actSel l ∘ₗ readPairPi (r := fun k : MatIdx g J => r k.2.2.1) (r' := fun k => r k.2.2.2)
    (fun k => coordRows (Z k.2.2.1)) (fun k => coordRows (Z k.2.2.2))
    (coordRows (zDir (g := g) (n := n) (j := j) s)) ∘ₗ reindexMats

/-- `actRead` is the stack of the active forms `mixA * zDir s` and `mixB * zDir s`. -/
theorem actRead_apply [NeZero g] {J : ℕ} {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (l : ZMod g) (s : Fin b → ZMod 2)
    (ω : MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    actRead Z l s ω = stackRead (fun k : {k : MixIdx g J // mixActive l k} =>
        mixA Z (omL ω) l k.1 * zDir (g := g) (n := n) (j := j) s)
      (fun k => mixB Z (omR ω) k.1 * zDir (g := g) (n := n) (j := j) s) := by
  ext ⟨⟨⟨i, e, f, _ | _⟩, hk⟩, c | c⟩ t
  · simp only [mixActive, cond_false] at hk
    simp only [actRead, LinearMap.comp_apply, actSel, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
      actEntry, readPairPi, LinearMap.pi_apply, LinearMap.proj_apply, readPair_apply, reindexMats,
      LinearEquiv.coe_coe, coe_reindexLinearEquiv, coordRows_read]
    change _ = ((if l ∈ e.1 then (Z f)ᵀ * (ω (i, true, e, f))ᵀ else 0) *
      zDir (g := g) (n := n) (j := j) s) c t
    have hM : (Z f)ᵀ * (ω (i, true, e, f))ᵀ * zDir (g := g) (n := n) (j := j) s =
        (Matrix.transpose (zDir (g := g) (n := n) (j := j) s) * ω (i, true, e, f) * Z f)ᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [if_pos hk, hM]
    rfl
  · simp only [mixActive, cond_false] at hk
    simp only [actRead, LinearMap.comp_apply, actSel, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
      actEntry, readPairPi, LinearMap.pi_apply, LinearMap.proj_apply, readPair_apply, reindexMats,
      LinearEquiv.coe_coe, coe_reindexLinearEquiv, coordRows_read]
    change _ = ((Z f)ᵀ * (ω (i, false, e, f))ᵀ * zDir (g := g) (n := n) (j := j) s) c t
    have hM : (Z f)ᵀ * (ω (i, false, e, f))ᵀ * zDir (g := g) (n := n) (j := j) s =
        (Matrix.transpose (zDir (g := g) (n := n) (j := j) s) * ω (i, false, e, f) * Z f)ᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hM]
    rfl
  · simp only [mixActive, cond_true] at hk
    simp only [actRead, LinearMap.comp_apply, actSel, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
      actEntry, readPairPi, LinearMap.pi_apply, LinearMap.proj_apply, readPair_apply, reindexMats,
      LinearEquiv.coe_coe, coe_reindexLinearEquiv, coordRows_read]
    change _ = ((if l ∈ f.1 then (Z e)ᵀ * ω (i, true, e, f) else 0) *
      zDir (g := g) (n := n) (j := j) s) c t
    rw [if_pos hk]
  · simp only [actRead, LinearMap.comp_apply, actSel, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
      actEntry, readPairPi, LinearMap.pi_apply, LinearMap.proj_apply, readPair_apply, reindexMats,
      LinearEquiv.coe_coe, coe_reindexLinearEquiv, coordRows_read]
    rfl

/-- `atomPolar` is `Φ_actᵀ P_act Φ_act` over the active indices, `Φ_act = actRead Z l s ω` and
`P_act = formalPolar (H ∘ mixSel)` on the active indices. -/
theorem atomPolar_eq_act [NeZero g] {J : ℕ} {r : Component g → ℕ}
    (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (r e)) (ZMod 2))
    (H : (e : Component g) → Matrix (Fin (r e)) (Fin (r e)) (ZMod 2))
    (ω : MatIdx g J → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (l : ZMod g) (s : Fin b → ZMod 2) :
    atomPolar Z H (omL ω) (omR ω) l s =
      ((actRead Z l s ω)ᵀ : Matrix (Fin n) (ActRow J r l) (ZMod 2)) *
        (formalPolar (fun k : {k : MixIdx g J // mixActive l k} => H (mixSel k.1)) :
          Matrix (ActRow J r l) (ActRow J r l) (ZMod 2)) * actRead Z l s ω := by
  rw [actRead_apply]
  simp only [atomPolar, mixRead]
  exact stack_polar_restrict (mixActive l) (fun k => H (mixSel k))
    (fun k => mixA Z (omL ω) l k * zDir (g := g) (n := n) (j := j) s)
    (fun k => mixB Z (omR ω) k * zDir (g := g) (n := n) (j := j) s)
    (fun k hk => by rw [mixA_inactive Z (omL ω) l k hk, Matrix.zero_mul])

end MixerActive

end HadwigerAndPlane
