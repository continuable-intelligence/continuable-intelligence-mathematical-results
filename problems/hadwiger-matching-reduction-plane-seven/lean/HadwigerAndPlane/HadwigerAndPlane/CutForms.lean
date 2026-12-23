import Mathlib
import HadwigerAndPlane.CutKernel

set_option autoImplicit false

/-!
# Testers, cut functionals and the symmetric form `T`

The objects of Section 2 of the preprint (OpenAI, "A counterexample to Hadwiger's conjecture",
23 September 2026) are read as literature and credited. Definitions and proofs are ours, from
mathlib alone; the Lean code of the claim is not used. The field is `F = ZMod 2`.

* `sel0` (the empty selector monomial), `tester` (one ordered matrix entry on the constant-selector
  block), `etaDT`, `etaS`, `etaO`, `eta` (Section 2) for any pairing `pr : Fin r₀ → Fin n × Fin n`
  of base coordinates; `stdPairs` is the paper's pairing `(2ρ - 1, 2ρ)` under `2 r₀ ≤ n` (Section
  2).
* `aRep`, `aTot`, `bRep`, `chiStar` on representations (eq:cut-functionals, Section 2); `descend` (a
  functional on representations killing the constant tuples with value in `W_*` descends to `𝒳`);
  `cutA`, `cutATot`, `cutB` (well defined on `𝒳`, Section 2).
* `cutT0` (eq:T-zero), `frob`, `cutB1`, `cutT1`, `cutT` (eq:T-one) and `cutT_diag` (eq:T-diagonal:
  `T(x, x) = a(x)` on `𝒳`, Section 2).
-/

namespace HadwigerAndPlane

open Matrix

section CutForms

variable {g n b j : ℕ}

/-- The empty selector monomial (`p_∅ = 1`). -/
def sel0 : SelMono b j := ⟨∅, by simp⟩

theorem selEval_sel0 (s : Fin b → ZMod 2) : selEval s (sel0 (b := b) (j := j)) = 1 := by
  simp [selEval, sel0]

/-- The ordered matrix entry at two base coordinates on the constant-selector block. -/
def tester (j : ℕ) (c c' : BaseCoord g n) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun M := M (sel0, some c) (sel0, some c')
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tester_apply (c c' : BaseCoord g n) (M : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    tester j c c' M = M (sel0, some c) (sel0, some c') := rfl

theorem tester_pointMoment (c c' : BaseCoord g n) (s : Fin b → ZMod 2)
    (z : BaseCoord g n → ZMod 2) : tester j c c' (pointMoment s z) = z c * z c' := by
  simp [tester_apply, pointMoment, vecMulVec_apply, pointVec, selEval_sel0]

variable {r₀ : ℕ}

/-- The paper's pairing `(2ρ - 1, 2ρ)` (zero-based `(2ρ, 2ρ + 1)`) of the first `2 r₀` coordinates
(Section 2). -/
def stdPairs (h : 2 * r₀ ≤ n) (ρ : Fin r₀) : Fin n × Fin n :=
  (⟨2 * ρ, by omega⟩, ⟨2 * ρ + 1, by omega⟩)

/-- `η_{d,t}` (Section 2). -/
def etaDT (j : ℕ) (pr : Fin r₀ → Fin n × Fin n) (d t : ZMod g) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ ρ, tester j (Sum.inl (d, t), (pr ρ).1) (Sum.inl (d, t), (pr ρ).2)

/-- `η_S` (Section 2); `S` is the block `Sum.inr 0`. -/
def etaS (g j : ℕ) (pr : Fin r₀ → Fin n × Fin n) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ ρ, tester j (Sum.inr 0, (pr ρ).1) (Sum.inr 0, (pr ρ).2)

/-- `η_O = ∑_{d,t} η_{d,t}` (Section 2). -/
def etaO (g j : ℕ) [NeZero g] (pr : Fin r₀ → Fin n × Fin n) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ d : ZMod g, ∑ t : ZMod g, etaDT j pr d t

/-- `η = η_O + η_S` (Section 2). -/
def eta (g j : ℕ) [NeZero g] (pr : Fin r₀ → Fin n × Fin n) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  etaO g j pr + etaS g j pr

theorem etaDT_pointMoment (pr : Fin r₀ → Fin n × Fin n) (d t : ZMod g) (s : Fin b → ZMod 2)
    (z : BaseCoord g n → ZMod 2) :
    etaDT j pr d t (pointMoment s z) =
      ∑ ρ, z (Sum.inl (d, t), (pr ρ).1) * z (Sum.inl (d, t), (pr ρ).2) := by
  simp [etaDT, LinearMap.sum_apply, tester_pointMoment]

theorem etaS_pointMoment (pr : Fin r₀ → Fin n × Fin n) (s : Fin b → ZMod 2)
    (z : BaseCoord g n → ZMod 2) :
    etaS g j pr (pointMoment s z) = ∑ ρ, z (Sum.inr 0, (pr ρ).1) * z (Sum.inr 0, (pr ρ).2) := by
  simp [etaS, LinearMap.sum_apply, tester_pointMoment]

/-- Every `O`-tester vanishes on `W_*` (Section 2). -/
theorem etaDT_eq_zero_of_mem_star (pr : Fin r₀ → Fin n × Fin n) (d t : ZMod g)
    {M : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)} (hM : M ∈ momentSpaceStar g n b j) :
    etaDT j pr d t M = 0 := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, z, hz, rfl⟩ := hx
    rw [etaDT_pointMoment]
    exact Finset.sum_eq_zero fun ρ _ => by rw [hz d t, zero_mul]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- Tuples `w : ℐ → Mat(ℬ)` representing cut profiles. -/
abbrev Tup (g n b j : ℕ) := ZMod g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)

/-- `a_t(x) = ∑_{l,d} η_{d,t}(w_l)` on a representation (eq:cut-functionals). -/
def aRep [NeZero g] (pr : Fin r₀ → Fin n × Fin n) (t : ZMod g) : Tup g n b j →ₗ[ZMod 2] ZMod 2 :=
  ∑ l : ZMod g, ∑ d : ZMod g, (etaDT j pr d t).comp (LinearMap.proj l)

/-- `a(x) = ∑_l η_O(w_l)` on a representation (eq:cut-functionals). -/
def aTot [NeZero g] (pr : Fin r₀ → Fin n × Fin n) : Tup g n b j →ₗ[ZMod 2] ZMod 2 :=
  ∑ l : ZMod g, (etaO g j pr).comp (LinearMap.proj l)

/-- `b_t(x) = ∑_{l ≠ t} η_S(w_l)` on a representation (eq:cut-functionals). -/
def bRep [NeZero g] (pr : Fin r₀ → Fin n × Fin n) (t : ZMod g) : Tup g n b j →ₗ[ZMod 2] ZMod 2 :=
  ∑ l ∈ Finset.univ.erase t, (etaS g j pr).comp (LinearMap.proj l)

/-- `χ_*(w) = ∑_l η(w_l)` (eq:cut-functionals; used only on a specified representation). -/
def chiStar [NeZero g] (pr : Fin r₀ → Fin n × Fin n) : Tup g n b j →ₗ[ZMod 2] ZMod 2 :=
  ∑ l : ZMod g, (eta g j pr).comp (LinearMap.proj l)

theorem aRep_apply [NeZero g] (pr : Fin r₀ → Fin n × Fin n) (t : ZMod g) (w : Tup g n b j) :
    aRep pr t w = ∑ l, ∑ d, etaDT j pr d t (w l) := by
  simp only [aRep, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem aTot_apply [NeZero g] (pr : Fin r₀ → Fin n × Fin n) (w : Tup g n b j) :
    aTot pr w = ∑ l, etaO g j pr (w l) := by
  simp only [aTot, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem bRep_apply [NeZero g] (pr : Fin r₀ → Fin n × Fin n) (t : ZMod g) (w : Tup g n b j) :
    bRep pr t w = ∑ l ∈ Finset.univ.erase t, etaS g j pr (w l) := by
  simp only [bRep, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- `a = ∑_t a_t` (Section 2). -/
theorem aTot_eq_sum [NeZero g] (pr : Fin r₀ → Fin n × Fin n) (w : Tup g n b j) :
    aTot pr w = ∑ t, aRep pr t w := by
  simp only [aTot_apply, aRep_apply, etaO, LinearMap.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

/-- A constant tuple with value in `W_*` contributes zero to `a_t` (Section 2). -/
theorem aRep_const [NeZero g] (pr : Fin r₀ → Fin n × Fin n) (t : ZMod g)
    {c : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)} (hc : c ∈ momentSpaceStar g n b j) :
    aRep pr t (fun _ => c) = 0 := by
  rw [aRep_apply]
  exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun d _ =>
    etaDT_eq_zero_of_mem_star pr d t hc

theorem aTot_const [NeZero g] (pr : Fin r₀ → Fin n × Fin n)
    {c : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)} (hc : c ∈ momentSpaceStar g n b j) :
    aTot pr (fun _ => c) = 0 := by
  rw [aTot_eq_sum]
  exact Finset.sum_eq_zero fun t _ => aRep_const pr t hc

theorem neZero_of_odd (hg : Odd g) : NeZero g := ⟨by rintro rfl; exact Nat.not_odd_zero hg⟩

/-- For odd `g` a constant tuple contributes `(g - 1) η_S(c) = 0` to `b_t` (Section 2). -/
theorem bRep_const [NeZero g] (hg : Odd g) (pr : Fin r₀ → Fin n × Fin n) (t : ZMod g)
    (c : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    bRep pr t (fun _ => c) = 0 := by
  obtain ⟨k, hk⟩ := hg
  rw [bRep_apply, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t),
    Finset.card_univ, ZMod.card, show g - 1 = 2 * k by omega, nsmul_eq_mul, Nat.cast_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
  rw [h2, zero_mul, zero_mul]

/-- The value `g = 10⁹ + 1` (Section 2) is odd: the hypothesis of `bRep_const` holds at the source's
parameter. -/
theorem odd_paper_g : Odd (10 ^ 9 + 1) := ⟨5 * 10 ^ 8, by norm_num⟩

/-- A chosen representation of a cut profile. -/
noncomputable def cutRep (x : cutProfileSpace g n b j) : Tup g n b j :=
  Classical.choose (Submodule.mem_map.1 x.2)

theorem cutRep_mem (x : cutProfileSpace g n b j) (l : ZMod g) :
    cutRep x l ∈ momentSpaceAt (n := n) (b := b) j l :=
  (Classical.choose_spec (Submodule.mem_map.1 x.2)).1 l (Set.mem_univ l)

theorem cutMap_cutRep (x : cutProfileSpace g n b j) : cutMap g n b j (cutRep x) = x :=
  (Classical.choose_spec (Submodule.mem_map.1 x.2)).2

/-- A functional on representations killing every constant tuple with value in `W_*` agrees on any
two representations of one cut profile. -/
theorem rep_eq_of_cut [NeZero g] (F : Tup g n b j →ₗ[ZMod 2] ZMod 2)
    (hF : ∀ c ∈ momentSpaceStar g n b j, F (fun _ => c) = 0) {w w' : Tup g n b j}
    (hw : ∀ l, w l ∈ momentSpaceAt (n := n) (b := b) j l)
    (hw' : ∀ l, w' l ∈ momentSpaceAt (n := n) (b := b) j l)
    (h : cutMap g n b j w = cutMap g n b j w') : F w = F w' := by
  obtain ⟨c, hc, hdiff⟩ := cut_rep_diff_const hw hw' h
  have hsplit : w = w' + fun _ => c := by
    funext l
    rw [Pi.add_apply, ← hdiff l, add_sub_cancel]
  rw [hsplit, map_add, hF c hc, add_zero]

/-- The descent of such a functional to `𝒳`. -/
noncomputable def descend [NeZero g] (F : Tup g n b j →ₗ[ZMod 2] ZMod 2)
    (hF : ∀ c ∈ momentSpaceStar g n b j, F (fun _ => c) = 0) :
    cutProfileSpace g n b j →ₗ[ZMod 2] ZMod 2 where
  toFun x := F (cutRep x)
  map_add' x y := by
    rw [rep_eq_of_cut F hF (cutRep_mem (x + y)) (w' := cutRep x + cutRep y)
      (fun l => add_mem (cutRep_mem x l) (cutRep_mem y l)) (by
        rw [cutMap_cutRep, map_add, cutMap_cutRep, cutMap_cutRep, Submodule.coe_add]),
      map_add]
  map_smul' r x := by
    rw [rep_eq_of_cut F hF (cutRep_mem (r • x)) (w' := r • cutRep x)
      (fun l => Submodule.smul_mem _ r (cutRep_mem x l)) (by
        rw [cutMap_cutRep, map_smul, cutMap_cutRep, Submodule.coe_smul]),
      map_smul, RingHom.id_apply]

/-- The descended functional is computed by any representation (Section 2). -/
theorem descend_apply_of_rep [NeZero g] (F : Tup g n b j →ₗ[ZMod 2] ZMod 2)
    (hF : ∀ c ∈ momentSpaceStar g n b j, F (fun _ => c) = 0) (x : cutProfileSpace g n b j)
    {w : Tup g n b j} (hw : ∀ l, w l ∈ momentSpaceAt (n := n) (b := b) j l)
    (hx : cutMap g n b j w = x) : descend F hF x = F w :=
  rep_eq_of_cut F hF (cutRep_mem x) hw (by rw [cutMap_cutRep, hx])

/-- `a_t` on `𝒳`. -/
noncomputable def cutA [NeZero g] (j : ℕ) (pr : Fin r₀ → Fin n × Fin n) (t : ZMod g) :
    cutProfileSpace g n b j →ₗ[ZMod 2] ZMod 2 :=
  descend (aRep pr t) fun _ hc => aRep_const pr t hc

/-- `a` on `𝒳`. -/
noncomputable def cutATot [NeZero g] (j : ℕ) (pr : Fin r₀ → Fin n × Fin n) :
    cutProfileSpace g n b j →ₗ[ZMod 2] ZMod 2 :=
  descend (aTot pr) fun _ hc => aTot_const pr hc

/-- `b_t` on `𝒳` (odd `g`). -/
noncomputable def cutB [NeZero g] (hg : Odd g) (j : ℕ) (pr : Fin r₀ → Fin n × Fin n) (t : ZMod g) :
    cutProfileSpace g n b j →ₗ[ZMod 2] ZMod 2 :=
  descend (bRep pr t) fun c _ => bRep_const hg pr t c

/-- `a(x) = ∑_t a_t(x)` on `𝒳` (Section 2). -/
theorem cutATot_eq_sum [NeZero g] (pr : Fin r₀ → Fin n × Fin n) (x : cutProfileSpace g n b j) :
    cutATot j pr x = ∑ t, cutA j pr t x :=
  aTot_eq_sum pr (cutRep x)

/-- `T⁰ = a ⊗ a + ∑_t (a_t ⊗ b_t + b_t ⊗ a_t)` (eq:T-zero, Section 2). -/
noncomputable def cutT0 [NeZero g] (hg : Odd g) (j : ℕ) (pr : Fin r₀ → Fin n × Fin n) :
    cutProfileSpace g n b j →ₗ[ZMod 2] cutProfileSpace g n b j →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2)
    (fun x y => cutATot j pr x * cutATot j pr y +
      ∑ t, (cutA j pr t x * cutB hg j pr t y + cutB hg j pr t x * cutA j pr t y))
    (fun x x' y => by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring)
    (fun r x y => by
      simp only [map_smul, smul_eq_mul, Finset.mul_sum, mul_add]
      ring_nf)
    (fun x y y' => by
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      ring)
    (fun r x y => by
      simp only [map_smul, smul_eq_mul, Finset.mul_sum, mul_add]
      ring_nf)

theorem cutT0_apply [NeZero g] (hg : Odd g) (pr : Fin r₀ → Fin n × Fin n)
    (x y : cutProfileSpace g n b j) :
    cutT0 hg j pr x y = cutATot j pr x * cutATot j pr y +
      ∑ t, (cutA j pr t x * cutB hg j pr t y + cutB hg j pr t x * cutA j pr t y) := rfl

/-- `T⁰` is symmetric (Section 2). -/
theorem cutT0_symm [NeZero g] (hg : Odd g) (pr : Fin r₀ → Fin n × Fin n)
    (x y : cutProfileSpace g n b j) :
    cutT0 hg j pr x y = cutT0 hg j pr y x := by
  rw [cutT0_apply, cutT0_apply, mul_comm (cutATot j pr x)]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- The pairing `⟨A, B⟩ = ∑_{a,c} A_{ac} B_{ac}` of square matrices. -/
def frob {α : Type*} [Fintype α] (A B : Matrix α α (ZMod 2)) : ZMod 2 :=
  ∑ a, ∑ c, A a c * B a c

/-- `B¹(x, y) = ∑_j ∑_{e,f} ⟨x_e, L_j^{ef} y_f (R_j^{ef})ᵀ⟩` (eq:T-one, Section 2), for
endomorphisms `L, R` of `ℬ` given as data. -/
def cutB1 [NeZero g] {J : ℕ} (L R : Fin J → Component g → Component g →
      Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    (Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) →ₗ[ZMod 2]
      (Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2)
    (fun x y => ∑ i, ∑ e, ∑ f, frob (x e) (L i e f * y f * (R i e f)ᵀ))
    (fun x x' y => by
      simp only [frob, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r x y => by
      simp only [frob, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun x y y' => by
      simp only [frob, Pi.add_apply, Matrix.add_mul, Matrix.add_apply, mul_add,
        Finset.sum_add_distrib])
    (fun r x y => by
      simp only [frob, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring)

/-- `T¹(x, y) = B¹(x, y) + B¹(y, x)` (eq:T-one). -/
def cutT1 [NeZero g] {J : ℕ} (L R : Fin J → Component g → Component g →
      Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    (Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) →ₗ[ZMod 2]
      (Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
  cutB1 L R + (cutB1 L R).flip

/-- `T¹` is alternating (Section 2). -/
theorem cutT1_self [NeZero g] {J : ℕ} (L R : Fin J → Component g → Component g →
      Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (x : Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    cutT1 L R x x = 0 := by
  simp only [cutT1, LinearMap.add_apply, LinearMap.flip_apply]
  exact CharTwo.add_self_eq_zero _

/-- `T = T⁰ + T¹` on `𝒳` (eq:T-one). -/
noncomputable def cutT [NeZero g] (hg : Odd g) (pr : Fin r₀ → Fin n × Fin n) {J : ℕ}
    (L R : Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    cutProfileSpace g n b j →ₗ[ZMod 2] cutProfileSpace g n b j →ₗ[ZMod 2] ZMod 2 :=
  cutT0 hg j pr + (cutT1 L R).compl₁₂ (cutProfileSpace g n b j).subtype
    (cutProfileSpace g n b j).subtype

/-- eq:T-diagonal (Section 2): `T(x, x) = a(x)` for every `x ∈ 𝒳`. -/
theorem cutT_diag [NeZero g] (hg : Odd g) (pr : Fin r₀ → Fin n × Fin n) {J : ℕ}
    (L R : Fin J → Component g → Component g → Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))
    (x : cutProfileSpace g n b j) :
    cutT hg pr L R x x = cutATot j pr x := by
  simp only [cutT, LinearMap.add_apply, LinearMap.compl₁₂_apply, Submodule.subtype_apply,
    cutT1_self, add_zero]
  rw [cutT0_apply]
  have hsq : cutATot j pr x * cutATot j pr x = cutATot j pr x := by
    rw [← sq]
    exact ZMod.pow_card _
  rw [hsq]
  conv_rhs => rw [← add_zero (cutATot j pr x)]
  congr 1
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [mul_comm (cutB hg j pr t x)]
  exact CharTwo.add_self_eq_zero _

end CutForms

end HadwigerAndPlane
