import RotaBinary.CommonVectorFactor

/-!
# Frames with a common vector as hollow arrangements one rank down

A frame of `n` bases of `𝔽₂ⁿ⁺¹` whose rows hold one vector `v` is, modulo `v`, a family of `n`
bases of a hyperplane `𝔽₂ⁿ` missing `v` (the zero lifts). A placement with independent column
normals exists exactly when these bases admit a hollow arrangement: each basis `L i` laid along
row `i` of an `n × n` array whose diagonal is a basis, whose columns off the diagonal are
independent, and whose spans off the diagonal meet only in `0`.

* `padLast`: `𝔽₂ⁿ` as the hyperplane of last coordinate zero; `liftFrame L`: the rows `L i`
  padded, each with the last coordinate vector in its last slot.
* `HollowArrangement L`.
* **`exists_columnNormal_liftFrame_iff`**: the padded frame against the hollow arrangement.
* **`exists_columnNormal_iff_hollowArrangement`**: every frame with a common vector, in
  coordinates sending the common vector to the last coordinate vector.
* `CommonVectorStatementAt n`, **`commonVectorStatementAt_iff`**: `R2'` on the frames with a
  common vector is the hollow arrangement of every `n` bases of `𝔽₂ⁿ`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- `𝔽₂ⁿ` as the hyperplane of `𝔽₂ⁿ⁺¹` of last coordinate zero. -/
def padLast (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) where
  toFun x := Fin.snoc (α := fun _ => ZMod 2) x 0
  map_add' x y := by
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k <;> simp
  map_smul' c x := by
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k <;> simp

@[simp]
theorem padLast_last {n : ℕ} (x : Fin n → ZMod 2) : padLast n x (Fin.last n) = 0 := by
  simp [padLast]

@[simp]
theorem padLast_castSucc {n : ℕ} (x : Fin n → ZMod 2) (j : Fin n) :
    padLast n x j.castSucc = x j := by
  simp [padLast]

theorem init_padLast {n : ℕ} (x : Fin n → ZMod 2) : Fin.init (padLast n x) = x := by
  funext j
  simp [Fin.init]

theorem ker_padLast (n : ℕ) : LinearMap.ker (padLast n) = ⊥ := by
  refine LinearMap.ker_eq_bot.2 fun x y h => ?_
  rw [← init_padLast x, ← init_padLast y, h]

/-- A vector is its padded first coordinates plus its last coordinate times the last
coordinate vector. -/
theorem eq_padLast_init_add {n : ℕ} (x : Fin (n + 1) → ZMod 2) :
    x = padLast n (Fin.init x) + x (Fin.last n) • Pi.single (Fin.last n) 1 := by
  ext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp
  · simp [Fin.init, Fin.castSucc_ne_last]

/-- The padded first coordinates differ from the vector by its last coordinate times the last
coordinate vector (characteristic two). -/
theorem padLast_init_eq_add {n : ℕ} (x : Fin (n + 1) → ZMod 2) :
    padLast n (Fin.init x) = x + x (Fin.last n) • Pi.single (Fin.last n) 1 := by
  ext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [CharTwo.add_self_eq_zero]
  · simp [Fin.init, Fin.castSucc_ne_last]

/-- The rows `L i` padded into the hyperplane of last coordinate zero, each completed by the last
coordinate vector in its last slot. -/
def liftFrame {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2) :
    Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2 :=
  fun i => Fin.snoc (α := fun _ => Fin (n + 1) → ZMod 2) (fun j => padLast n (L i j))
    (Pi.single (Fin.last n) 1)

@[simp]
theorem liftFrame_last {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2) (i : Fin n) :
    liftFrame L i (Fin.last n) = Pi.single (Fin.last n) 1 := by
  simp [liftFrame]

@[simp]
theorem liftFrame_castSucc {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2) (i j : Fin n) :
    liftFrame L i j.castSucc = padLast n (L i j) := by
  simp [liftFrame]

/-- The padded vectors lie in the kernel of the last coordinate. -/
theorem span_padLast_le {n : ℕ} {ι : Type*} (y : ι → Fin n → ZMod 2) :
    Submodule.span (ZMod 2) (Set.range fun i => padLast n (y i)) ≤
      LinearMap.ker (LinearMap.proj (Fin.last n) : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
  Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by simp)

theorem single_last_notMem_span_padLast {n : ℕ} {ι : Type*} (y : ι → Fin n → ZMod 2) :
    Pi.single (Fin.last n) (1 : ZMod 2) ∉
      Submodule.span (ZMod 2) (Set.range fun i => padLast n (y i)) := fun hm => by
  simpa using span_padLast_le y hm

/-- A row of the padded frame is a basis exactly when `L i` is. -/
theorem linearIndependent_liftFrame {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2) (i : Fin n) :
    LinearIndependent (ZMod 2) (liftFrame L i) ↔ LinearIndependent (ZMod 2) (L i) := by
  unfold liftFrame
  rw [linearIndependent_finSnoc]
  constructor
  · rintro ⟨h, -⟩
    exact LinearIndependent.of_comp (v := L i) (padLast n) h
  · intro h
    exact ⟨h.map' (padLast n) (ker_padLast n), single_last_notMem_span_padLast (L i)⟩

/-- The first coordinates of the vectors other than the last of a basis whose last vector is the
last coordinate vector form a basis of `𝔽₂ⁿ`. -/
theorem linearIndependent_init_of_last {n : ℕ} (x : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (hx : LinearIndependent (ZMod 2) x) (hlast : x (Fin.last n) = Pi.single (Fin.last n) 1) :
    LinearIndependent (ZMod 2) fun j : Fin n => Fin.init (x j.castSucc) := by
  have h1 := linearIndependent_add_smul_self hx (Fin.last n)
    (fun k => if k = Fin.last n then 0 else x k (Fin.last n)) (if_pos rfl)
  have h2 : (fun k => x k + (if k = Fin.last n then 0 else x k (Fin.last n)) • x (Fin.last n)) =
      Fin.snoc (α := fun _ => Fin (n + 1) → ZMod 2)
        (fun j : Fin n => padLast n (Fin.init (x j.castSucc))) (Pi.single (Fin.last n) 1) := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp [hlast]
    · rw [Fin.snoc_castSucc, padLast_init_eq_add, if_neg (Fin.castSucc_ne_last j), hlast]
  rw [h2, linearIndependent_finSnoc] at h1
  exact LinearIndependent.of_comp (v := fun j : Fin n => Fin.init (x j.castSucc)) (padLast n) h1.1

/-- **Hollow arrangement** of `n` families `L i` of `𝔽₂ⁿ`: permutations `τ i` laying `L i` along
row `i` of an `n × n` array whose diagonal `L i (τ i i)` is a basis, whose column `j` off the
diagonal is independent, and whose spans off the diagonal meet only in `0`. -/
def HollowArrangement {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2) : Prop :=
  ∃ τ : Fin n → Equiv.Perm (Fin n),
    LinearIndependent (ZMod 2) (fun i => L i (τ i i)) ∧
    (∀ j, LinearIndependent (ZMod 2) fun i : {i // i ≠ j} => L i.1 (τ i.1 j)) ∧
    ∀ z : Fin n → ZMod 2,
      (∀ j, z ∈ Submodule.span (ZMod 2) (Set.range fun i : {i // i ≠ j} => L i.1 (τ i.1 j))) →
        z = 0

/-- A permutation of `Fin n` extended to `Fin (n + 1)` by fixing the last element. -/
def permSnoc {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr τ).trans finSuccEquivLast.symm)

@[simp]
theorem permSnoc_castSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    permSnoc τ j.castSucc = (τ j).castSucc := by
  simp [permSnoc]

@[simp]
theorem permSnoc_last {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    permSnoc τ (Fin.last n) = Fin.last n := by
  simp [permSnoc]

/-- The placement of a hollow arrangement: row `i` puts its last vector in column `i` and
`L i (τ i i)` in the last column. -/
theorem liftFrame_hollow_castSucc {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2)
    (τ : Fin n → Equiv.Perm (Fin n)) (i j : Fin n) :
    liftFrame L i (((Equiv.swap i.castSucc (Fin.last n)).trans (permSnoc (τ i))) j.castSucc) =
      if j = i then Pi.single (Fin.last n) 1 else padLast n (L i (τ i j)) := by
  by_cases hji : j = i
  · subst hji
    simp
  · rw [if_neg hji, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
      (fun h => hji (Fin.castSucc_injective _ h)) (Fin.castSucc_ne_last j)]
    simp

theorem liftFrame_hollow_last {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2)
    (τ : Fin n → Equiv.Perm (Fin n)) (i : Fin n) :
    liftFrame L i (((Equiv.swap i.castSucc (Fin.last n)).trans (permSnoc (τ i))) (Fin.last n)) =
      padLast n (L i (τ i i)) := by
  simp

/-- A column holding the last coordinate vector at row `j` and padded vectors elsewhere is
independent when the padded vectors are. -/
theorem linearIndependent_hollowColumn {n : ℕ} (y : Fin n → Fin n → ZMod 2) (j : Fin n)
    (hy : LinearIndependent (ZMod 2) fun i : {i // i ≠ j} => y i.1) :
    LinearIndependent (ZMod 2) fun i =>
      if j = i then Pi.single (Fin.last n) 1 else padLast n (y i) := by
  have h3 := (linearIndependent_option' (x := Pi.single (Fin.last n) (1 : ZMod 2))
    (v := fun i : {i // i ≠ j} => padLast n (y i.1))).2
      ⟨hy.map' (padLast n) (ker_padLast n), single_last_notMem_span_padLast _⟩
  have h4 := (linearIndependent_equiv (Equiv.optionSubtypeNe j).symm).2 h3
  have e : (fun i => if j = i then Pi.single (Fin.last n) 1 else padLast n (y i)) =
      (fun o : Option {i // i ≠ j} =>
        o.casesOn' (Pi.single (Fin.last n) (1 : ZMod 2)) fun i => padLast n (y i.1)) ∘
          (Equiv.optionSubtypeNe j).symm := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Ne.symm hij, Equiv.optionSubtypeNe_symm_of_ne hij]
  rw [e]
  exact h4

/-- A hollow arrangement gives a placement of the padded frame with independent column normals. -/
theorem exists_columnNormal_liftFrame_of_hollow {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2)
    (h : HollowArrangement L) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)),
      LinearIndependent (ZMod 2) (columnNormal (liftFrame L) σ) := by
  obtain ⟨τ, hd, hc, hz⟩ := h
  refine ⟨fun i => (Equiv.swap i.castSucc (Fin.last n)).trans (permSnoc (τ i)), ?_⟩
  rw [linearIndependent_columnNormal_iff]
  refine ⟨fun c => ?_, fun z hzc => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) c
    · simp only [liftFrame_hollow_last]
      exact hd.map' (padLast n) (ker_padLast n)
    · simp only [liftFrame_hollow_castSucc]
      exact linearIndependent_hollowColumn (fun i => L i (τ i j)) j (hc j)
  · have hz0 : z (Fin.last n) = 0 := by
      have h0 := hzc (Fin.last n)
      simp only [liftFrame_hollow_last] at h0
      simpa using span_padLast_le _ h0
    have hinit : ∀ j, Fin.init z ∈
        Submodule.span (ZMod 2) (Set.range fun i : {i // i ≠ j} => L i.1 (τ i.1 j)) := by
      intro j
      have h0 := hzc j.castSucc
      simp only [liftFrame_hollow_castSucc] at h0
      obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 h0
      have e : Fin.init z = ∑ i, μ i • (if j = i then 0 else L i (τ i j)) := by
        rw [← hμ]
        funext k
        simp only [Fin.init, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : j = i
        · simp [hij, Fin.castSucc_ne_last]
        · simp [hij]
      rw [e]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      by_cases hij : j = i
      · rw [if_pos hij]
        exact Submodule.zero_mem _
      · rw [if_neg hij]
        exact Submodule.subset_span ⟨⟨i, Ne.symm hij⟩, rfl⟩
    have hi0 := hz _ hinit
    rw [eq_padLast_init_add z, hi0, hz0, map_zero, zero_smul, add_zero]

/-- A placement of the padded frame with independent column normals gives a hollow arrangement:
the row `i` puts its last vector in a column `p i`, one column `c0` is left, and the array
reads column `p j` as its column `j` and column `c0` as its diagonal. -/
theorem hollow_of_columnNormal_liftFrame {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (hσ : LinearIndependent (ZMod 2) (columnNormal (liftFrame L) σ)) : HollowArrangement L := by
  classical
  rw [linearIndependent_columnNormal_iff] at hσ
  obtain ⟨hind, htriv⟩ := hσ
  set p : Fin n → Fin (n + 1) := fun i => (σ i).symm (Fin.last n) with hpdef
  have hp : ∀ i, σ i (p i) = Fin.last n := fun i => Equiv.apply_symm_apply _ _
  have hlast : ∀ i k, σ i k = Fin.last n → k = p i := fun i k h => by
    change k = (σ i).symm (Fin.last n)
    rw [← h, Equiv.symm_apply_apply]
  have pinj : Function.Injective p := by
    intro i i' h
    apply (hind (p i)).injective
    change liftFrame L i (σ i (p i)) = liftFrame L i' (σ i' (p i))
    rw [hp, h, hp, liftFrame_last, liftFrame_last]
  have hcard : (Finset.univ.image p)ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ pinj, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨c0, hc0⟩ := Finset.card_eq_one.1 hcard
  have hmem : ∀ c, (∀ i, p i ≠ c) ↔ c = c0 := fun c => by
    have := Finset.ext_iff.1 hc0 c
    simpa only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists,
      Finset.mem_singleton] using this
  have hpc0 : ∀ i, p i ≠ c0 := (hmem c0).2 rfl
  have hsurj : ∀ c, c ≠ c0 → ∃ i, p i = c := fun c hc => by
    by_contra hne
    simp only [not_exists] at hne
    exact hc ((hmem c).1 hne)
  set f : Fin n → Fin n → Fin (n + 1) := fun i j => if j = i then c0 else p j with hf
  have hfne : ∀ i j, σ i (f i j) ≠ Fin.last n := fun i j h => by
    have h' := hlast i _ h
    by_cases hji : j = i
    · rw [hf] at h'
      simp only [if_pos hji] at h'
      exact hpc0 i h'.symm
    · rw [hf] at h'
      simp only [if_neg hji] at h'
      exact hji (pinj h')
  have hfinj : ∀ i, Function.Injective (f i) := fun i j j' h => by
    rw [hf] at h
    simp only at h
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · rw [hj, hj']
    · rw [if_pos hj, if_neg hj'] at h
      exact absurd h.symm (hpc0 j')
    · rw [if_neg hj, if_pos hj'] at h
      exact absurd h (hpc0 j)
    · rw [if_neg hj, if_neg hj'] at h
      exact pinj h
  let τ : Fin n → Equiv.Perm (Fin n) := fun i => Equiv.ofBijective
    (fun j => (σ i (f i j)).castPred (hfne i j))
    (Finite.injective_iff_bijective.1 fun j j' h =>
      hfinj i ((σ i).injective ((Fin.castPred_inj (hi := hfne i j) (hj := hfne i j')).1 h)))
  have hτ : ∀ i j, (τ i j).castSucc = σ i (f i j) := fun i j =>
    Fin.castSucc_castPred (σ i (f i j)) (hfne i j)
  have hentry : ∀ i j, liftFrame L i (σ i (f i j)) = padLast n (L i (τ i j)) := fun i j => by
    rw [← hτ, liftFrame_castSucc]
  have hcol0 : (fun i => liftFrame L i (σ i c0)) = fun i => padLast n (L i (τ i i)) :=
    funext fun i => by
      have hfi : f i i = c0 := if_pos rfl
      rw [← hentry i i, hfi]
  have hoff : ∀ j (s : {i // i ≠ j}), liftFrame L s.1 (σ s.1 (p j)) = padLast n (L s.1 (τ s.1 j)) :=
    fun j s => by
      have hfs : f s.1 j = p j := if_neg (Ne.symm s.2)
      rw [← hentry s.1 j, hfs]
  have hdiag : LinearIndependent (ZMod 2) fun i => L i (τ i i) := by
    have h0 := hind c0
    rw [hcol0] at h0
    exact LinearIndependent.of_comp (v := fun i => L i (τ i i)) (padLast n) h0
  refine ⟨τ, hdiag, fun j => ?_, fun z hz => ?_⟩
  · have h0 := (hind (p j)).comp (Subtype.val : {i // i ≠ j} → Fin n) Subtype.val_injective
    have e : ((fun i => liftFrame L i (σ i (p j))) ∘ (Subtype.val : {i // i ≠ j} → Fin n)) =
        fun s => padLast n (L s.1 (τ s.1 j)) := funext fun s => hoff j s
    rw [e] at h0
    exact LinearIndependent.of_comp (v := fun s : {i // i ≠ j} => L s.1 (τ s.1 j)) (padLast n) h0
  · have key : ∀ c, padLast n z ∈
        Submodule.span (ZMod 2) (Set.range fun i => liftFrame L i (σ i c)) := by
      intro c
      by_cases hc : c = c0
      · subst hc
        have htop := hdiag.span_eq_top_of_card_eq_finrank' (by simp)
        have hzmem : z ∈ Submodule.span (ZMod 2) (Set.range fun i => L i (τ i i)) := by
          rw [htop]
          exact Submodule.mem_top
        have hm := Submodule.mem_map_of_mem (f := padLast n) hzmem
        rw [Submodule.map_span, ← Set.range_comp] at hm
        rw [hcol0]
        exact hm
      · obtain ⟨j, rfl⟩ := hsurj c hc
        have hm := Submodule.mem_map_of_mem (f := padLast n) (hz j)
        rw [Submodule.map_span, ← Set.range_comp] at hm
        refine Submodule.span_mono ?_ hm
        rintro _ ⟨s, rfl⟩
        exact ⟨s.1, hoff j s⟩
    have h0 := htriv _ key
    exact LinearMap.ker_eq_bot.1 (ker_padLast n) (h0.trans (map_zero _).symm)

/-- **The padded frame against the hollow arrangement.** -/
theorem exists_columnNormal_liftFrame_iff {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2) :
    (∃ σ : Fin n → Equiv.Perm (Fin (n + 1)),
      LinearIndependent (ZMod 2) (columnNormal (liftFrame L) σ)) ↔ HollowArrangement L :=
  ⟨fun ⟨σ, hσ⟩ => hollow_of_columnNormal_liftFrame L σ hσ,
    exists_columnNormal_liftFrame_of_hollow L⟩

/-- **A frame with a common vector against the hollow arrangement of its zero lifts.** If every
row of `A` holds `v` in the slot `π i (last)` and the invertible `g` sends `v` to the last
coordinate vector, `A` has a placement with independent column normals exactly when the first
coordinates of `g` applied to the other vectors of the rows admit a hollow arrangement. -/
theorem exists_columnNormal_iff_hollowArrangement {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → ZMod 2)
    (π : Fin n → Equiv.Perm (Fin (n + 1))) (hπ : ∀ i, A i (π i (Fin.last n)) = v)
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (hg : g.det ≠ 0)
    (hgv : g *ᵥ v = Pi.single (Fin.last n) 1) :
    (∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ)) ↔
      HollowArrangement fun i j => Fin.init (g *ᵥ A i (π i j.castSucc)) := by
  rw [← exists_columnNormal_liftFrame_iff]
  set A1 : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2 := fun i k => g *ᵥ A i (π i k) with hA1
  have hgu : IsUnit g.det := isUnit_iff_ne_zero.2 hg
  have hinv : g⁻¹.det ≠ 0 := (Matrix.isUnit_nonsing_inv_det g hgu).ne_zero
  have ha : (∃ σ : Fin n → Equiv.Perm (Fin (n + 1)),
      LinearIndependent (ZMod 2) (columnNormal A σ)) ↔
      ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A1 σ) := by
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨fun i => (σ i).trans (π i).symm, ?_⟩
      have e1 : columnNormal A1 (fun i => (σ i).trans (π i).symm) =
          columnNormal (fun i k => g *ᵥ A i k) σ := by
        funext c
        simp only [columnNormal, hA1, Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [e1]
      refine linearIndependent_columnNormal_of_mulVec _ σ g⁻¹ hinv ?_
      have e2 : (fun i k => g⁻¹ *ᵥ (g *ᵥ A i k)) = A := by
        funext i k
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hgu, Matrix.one_mulVec]
      rw [e2]
      exact hσ
    · rintro ⟨σ, hσ⟩
      exact ⟨fun i => (σ i).trans (π i), linearIndependent_columnNormal_of_mulVec A _ g hg hσ⟩
  have hA1last : ∀ i, A1 i (Fin.last n) = Pi.single (Fin.last n) 1 := fun i => by
    simp only [hA1, hπ, hgv]
  set ε : Fin n → Fin (n + 1) → ZMod 2 :=
    fun i k => if k = Fin.last n then 0 else A1 i k (Fin.last n) with hε
  have hε1 : ∀ i k, liftFrame (fun i j => Fin.init (A1 i j.castSucc)) i k =
      A1 i k + ε i k • Pi.single (Fin.last n) 1 := fun i k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [liftFrame_last, hA1last, hε]
      simp
    · rw [liftFrame_castSucc, padLast_init_eq_add, hε]
      simp only [if_neg (Fin.castSucc_ne_last j)]
  have hε2 : ∀ i k, A1 i k = liftFrame (fun i j => Fin.init (A1 i j.castSucc)) i k +
      ε i k • Pi.single (Fin.last n) 1 := fun i k => by
    rw [hε1, add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]
  refine ha.trans ⟨fun ⟨σ, h⟩ => ⟨σ, ?_⟩, fun ⟨σ, h⟩ => ⟨σ, ?_⟩⟩
  · exact linearIndependent_columnNormal_of_modCommon A1 _ (Pi.single (Fin.last n) 1)
      (fun _ => Fin.last n) hA1last (fun i => liftFrame_last _ i) ε hε1 σ h
  · exact linearIndependent_columnNormal_of_modCommon _ A1 (Pi.single (Fin.last n) 1)
      (fun _ => Fin.last n) (fun i => liftFrame_last _ i) hA1last ε hε2 σ h

/-- An invertible matrix keeps a family independent. -/
theorem linearIndependent_mulVec {m : ℕ} {ι : Type*} (g : Matrix (Fin m) (Fin m) (ZMod 2))
    (hg : IsUnit g.det) (x : ι → Fin m → ZMod 2) (hx : LinearIndependent (ZMod 2) x) :
    LinearIndependent (ZMod 2) fun k => g *ᵥ x k := by
  have hker : LinearMap.ker (Matrix.mulVecLin g) = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun y y' hyy => ?_
    have e := congrArg (fun w => g⁻¹ *ᵥ w) hyy
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg,
      Matrix.one_mulVec] using e
  exact hx.map' (Matrix.mulVecLin g) hker

/-- `R2'` on the frames whose `n` rows hold one common vector. -/
def CommonVectorStatementAt (n : ℕ) : Prop :=
  ∀ (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → ZMod 2),
    (∀ i, LinearIndependent (ZMod 2) (A i)) → (∀ i, v ∈ Set.range (A i)) →
      ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ)

/-- **`R2'` on the frames with a common vector is the hollow arrangement of every `n` bases of
`𝔽₂ⁿ`.** -/
theorem commonVectorStatementAt_iff (n : ℕ) :
    CommonVectorStatementAt n ↔ ∀ L : Fin n → Fin n → Fin n → ZMod 2,
      (∀ i, LinearIndependent (ZMod 2) (L i)) → HollowArrangement L := by
  constructor
  · intro h L hL
    rw [← exists_columnNormal_liftFrame_iff]
    exact h (liftFrame L) (Pi.single (Fin.last n) 1)
      (fun i => (linearIndependent_liftFrame L i).2 (hL i))
      (fun i => ⟨Fin.last n, liftFrame_last L i⟩)
  · intro h A v hA hv
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact r2'_of_r2 r2_zero A hA
    · choose κ hκ using hv
      let π : Fin n → Equiv.Perm (Fin (n + 1)) := fun i => Equiv.swap (κ i) (Fin.last n)
      have hπ : ∀ i, A i (π i (Fin.last n)) = v := fun i => by
        simp only [π, Equiv.swap_apply_right, hκ]
      let i0 : Fin n := ⟨0, hn⟩
      let b : Fin (n + 1) → Fin (n + 1) → ZMod 2 := fun k => A i0 (π i0 k)
      have hbli : LinearIndependent (ZMod 2) b := (hA i0).comp _ (π i0).injective
      have hu : IsUnit (colMat b).det := isUnit_iff_ne_zero.2 (det_colMat_ne_zero hbli)
      have hbv : b (Fin.last n) = v := hπ i0
      have hgv : (colMat b)⁻¹ *ᵥ v = Pi.single (Fin.last n) 1 := by
        rw [← hbv, ← colMat_mulVec_single b (Fin.last n), Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      have hg : ((colMat b)⁻¹).det ≠ 0 := (Matrix.isUnit_nonsing_inv_det _ hu).ne_zero
      rw [exists_columnNormal_iff_hollowArrangement A v π hπ _ hg hgv]
      refine h _ fun i => linearIndependent_init_of_last (fun k => (colMat b)⁻¹ *ᵥ A i (π i k))
        (linearIndependent_mulVec _ (Matrix.isUnit_nonsing_inv_det _ hu) (fun k => A i (π i k))
          ((hA i).comp (π i) (π i).injective)) ?_
      rw [hπ, hgv]

end RotaBinary
