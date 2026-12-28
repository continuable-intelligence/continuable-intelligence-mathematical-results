import DepolarizingThreshold.DualSixPolar
import DepolarizingThreshold.IcosahedralFrame

/-! Site vectors of the label frame.

Six integer vectors `siteVec p` of the site space, one for each state `p`, with
`siteVec pᵀ · basisP l · siteVec q = 388800 [rowState l = p] [colState l = q]` (`siteVec_basis`)
and `siteVec p ∘ swap = stateParity p · siteVec p` (`siteVec_swap`); their products over the sites
give the forms of the label strings as products of indicators (`form_prodVec`), and the
combinations `Σ_ρ v ρ · prodVec ρ` give the Gram weights (`form_gramVec`). The exchange of the
two matrix indices carries `basisP` to `basisB` up to the sign `stateSign (rowState l) ·
stateSign (colState l)` (`basisAt_swapYW`).
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix

/-- The site vectors of the six states (fixed table). -/
def siteVec : Fin 6 → Fin 16 → ℤ :=
  ![![0, 0, 0, 0, 45, 0, 0, 45, -45, 0, 0, -45, 0, 0, 0, 0],
    ![0, -20, 0, 0, 10, 0, 0, -10, 10, 0, 0, -10, 0, 0, 20, 0],
    ![0, 0, 0, 0, 45, 0, 0, -45, -45, 0, 0, 45, 0, 0, 0, 0],
    ![0, 0, 0, 0, 30, 0, 0, 30, 30, 0, 0, 30, 0, 0, 0, 0],
    ![0, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 0],
    ![45, 0, 0, -45, 0, 0, -45, 0, 0, 0, -45, 0, 0, 0, 0, 0]]

/-- The signs of the states that carry frame P to frame B. -/
def stateSign : Fin 6 → ℤ := ![1, -1, 1, -1, 1, 1]

/-- The exchange of the two matrix indices of a site point. -/
def swapYW (σ : Fin 2 × SitePoint) : Fin 2 × SitePoint := (σ.1, σ.2.1, σ.2.2.2, σ.2.2.1)

/-- The index of the exchange of the two matrix indices: `4 a + 2 y + w ↦ 4 a + 2 w + y`. -/
def swapYWIndex (i : Fin 16) : Fin 16 :=
  ⟨4 * (i.val / 4) + 2 * (i.val % 2) + i.val / 2 % 2, by omega⟩

theorem pointIndex_swapYW : ∀ σ, pointIndex (swapYW σ) = swapYWIndex (pointIndex σ) := by
  decide

theorem sum_pointIndex (F : Fin 16 → ℂ) : ∑ σ : Fin 2 × SitePoint, F (pointIndex σ) = ∑ i, F i :=
  Equiv.sum_comp pointEquiv F

/-- The images of the site vectors under the intertwiners of their states (fixed table). -/
def siteOut : Fin 6 → Fin 16 → ℤ :=
  ![![0, 0, 0, 0, 1080, 0, 0, 1080, -1080, 0, 0, -1080, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1080, 0, 0, 1080, -1080, 0, 0, -1080, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1080, 0, 0, -1080, -1080, 0, 0, 1080, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1080, 0, 0, -1080, -1080, 0, 0, 1080, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1080, 0, 0, -1080, -1080, 0, 0, 1080, 0, 0, 0, 0],
    ![1080, 0, 0, -1080, 0, 0, -1080, 0, 0, 0, -1080, 0, 0, 0, 0, 0]]

/-- The intertwiner of a state kills the site vectors of the other states (fixed table). -/
theorem interP_siteVec : ∀ (r p : Fin 6) (o : Fin 16),
    ∑ s, interP r o s * siteVec p s = if r = p then siteOut p o else 0 := by
  decide +kernel

/-- The images of the two states of a label have the same square norm (fixed table). -/
theorem siteOut_gram : ∀ l : Fin 14,
    ∑ o, siteOut (rowState l) o * siteOut (colState l) o = 4665600 := by
  decide +kernel

theorem siteVec_basis_index (l : Fin 14) (p q : Fin 6) :
    ∑ i : Fin 16, ∑ j : Fin 16, siteVec p i * basisP l i j * siteVec q j =
      if rowState l = p ∧ colState l = q then 388800 else 0 := by
  have h12 : 12 * ∑ i : Fin 16, ∑ j : Fin 16, siteVec p i * basisP l i j * siteVec q j =
      ∑ o : Fin 16, (∑ i, interP (rowState l) o i * siteVec p i) *
        (∑ j, interP (colState l) o j * siteVec q j) := by
    calc 12 * ∑ i : Fin 16, ∑ j : Fin 16, siteVec p i * basisP l i j * siteVec q j =
        ∑ i : Fin 16, ∑ j : Fin 16, ∑ o : Fin 16,
          (interP (rowState l) o i * siteVec p i) * (interP (colState l) o j * siteVec q j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show 12 * (siteVec p i * basisP l i j * siteVec q j) =
            siteVec p i * (12 * basisP l i j) * siteVec q j by ring, gram_basisP, pairGram,
            Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun o _ => by ring
      _ = ∑ o : Fin 16, ∑ i : Fin 16, ∑ j : Fin 16,
          (interP (rowState l) o i * siteVec p i) * (interP (colState l) o j * siteVec q j) := by
          exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by simp only [Finset.sum_mul_sum]
  simp only [interP_siteVec] at h12
  by_cases hr : rowState l = p
  · by_cases hc : colState l = q
    · rw [if_pos ⟨hr, hc⟩]
      simp only [if_pos hr, if_pos hc] at h12
      have g := siteOut_gram l
      rw [hr, hc] at g
      omega
    · rw [if_neg fun h => hc h.2]
      simp only [if_neg hc, mul_zero, Finset.sum_const_zero] at h12
      omega
  · rw [if_neg fun h => hr h.1]
    simp only [if_neg hr, zero_mul, Finset.sum_const_zero] at h12
    omega

theorem siteVec_basis (l : Fin 14) (p q : Fin 6) :
    ∑ σ : Fin 2 × SitePoint, ∑ τ : Fin 2 × SitePoint,
      (siteVec p (pointIndex σ) : ℂ) * (basisAt l σ τ : ℂ) * (siteVec q (pointIndex τ) : ℂ) =
        if rowState l = p ∧ colState l = q then 388800 else 0 := by
  refine (Finset.sum_congr rfl fun σ _ => sum_pointIndex fun j => (siteVec p (pointIndex σ) : ℂ) *
    (basisP l (pointIndex σ) j : ℂ) * (siteVec q j : ℂ)).trans ?_
  rw [sum_pointIndex fun i => ∑ j, (siteVec p i : ℂ) * (basisP l i j : ℂ) * (siteVec q j : ℂ)]
  have e := congrArg (fun z : ℤ => (z : ℂ)) (siteVec_basis_index l p q)
  push_cast at e
  rw [e]

theorem siteVec_swap_index : ∀ (p : Fin 6) (i : Fin 16),
    siteVec p (swapIndex i) = stateParity p * siteVec p i := by
  decide +kernel

theorem siteVec_swap (p : Fin 6) (σ : Fin 2 × SitePoint) :
    siteVec p (pointIndex (swapPoint σ)) = stateParity p * siteVec p (pointIndex σ) := by
  rw [pointIndex_swapPoint, siteVec_swap_index]

theorem basisP_swapYW_index : ∀ (l : Fin 14) (i j : Fin 16),
    basisP l (swapYWIndex i) (swapYWIndex j) =
      stateSign (rowState l) * stateSign (colState l) * basisB l i j := by
  decide +kernel

theorem basisAt_swapYW (l : Fin 14) (σ τ : Fin 2 × SitePoint) :
    basisAt l (swapYW σ) (swapYW τ) =
      stateSign (rowState l) * stateSign (colState l) * basisB l (pointIndex σ) (pointIndex τ) := by
  rw [basisAt, pointIndex_swapYW, pointIndex_swapYW, basisP_swapYW_index]

theorem stateSign_mul_self : ∀ p, stateSign p * stateSign p = 1 := by
  decide

variable {m : ℕ}

/-- The product of the site vectors of a state string. -/
noncomputable def prodVec (ρ : Fin m → Fin 6) (w : Fin m → Fin 2 × SitePoint) : ℂ :=
  ∏ k, (siteVec (ρ k) (pointIndex (w k)) : ℂ)

/-- A form of a product matrix between product vectors is the product of the site forms. -/
theorem form_sitePow_prod {α : Type*} [Fintype α] (a b : Fin m → α → ℂ)
    (M : Fin m → α → α → ℂ) :
    star (fun w : Fin m → α => ∏ k, a k (w k)) ⬝ᵥ
        (sitePow M *ᵥ fun w : Fin m → α => ∏ k, b k (w k)) =
      ∏ k, ∑ σ, ∑ τ, star (a k σ) * M k σ τ * b k τ := by
  symm
  calc ∏ k, ∑ σ, ∑ τ, star (a k σ) * M k σ τ * b k τ
      = ∏ k, ∑ st : α × α, star (a k st.1) * M k st.1 st.2 * b k st.2 := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type]
    _ = ∑ p : Fin m → α × α, ∏ k, (star (a k (p k).1) * M k (p k).1 (p k).2 * b k (p k).2) :=
        Finset.prod_univ_sum (fun _ => Finset.univ) _ |>.trans (by simp)
    _ = ∑ w : Fin m → α, ∑ w' : Fin m → α,
          ∏ k, (star (a k (w k)) * M k (w k) (w' k) * b k (w' k)) :=
        sum_arrowProd (fun p : Fin m → α × α =>
          ∏ k, (star (a k (p k).1) * M k (p k).1 (p k).2 * b k (p k).2))
    _ = _ := by
        simp only [dotProduct, mulVec, sitePow, of_apply, Pi.star_apply, star_prod,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        ring

theorem form_prodVec (f : Fin m → Fin 14) (ρ κ : Fin m → Fin 6) :
    star (prodVec ρ) ⬝ᵥ (sitePow (fun i σ τ => (basisAt (f i) σ τ : ℂ)) *ᵥ prodVec κ) =
      if (fun i => rowState (f i)) = ρ ∧ (fun i => colState (f i)) = κ then 388800 ^ m else 0 := by
  have e := form_sitePow_prod (fun k σ => (siteVec (ρ k) (pointIndex σ) : ℂ))
    (fun k τ => (siteVec (κ k) (pointIndex τ) : ℂ)) (fun i σ τ => (basisAt (f i) σ τ : ℂ))
  simp only [star_intCast] at e
  rw [show prodVec ρ = fun w => ∏ k, (siteVec (ρ k) (pointIndex (w k)) : ℂ) from rfl,
    show prodVec κ = fun w => ∏ k, (siteVec (κ k) (pointIndex (w k)) : ℂ) from rfl, e]
  simp only [siteVec_basis]
  by_cases hr : (fun i => rowState (f i)) = ρ ∧ (fun i => colState (f i)) = κ
  · rw [if_pos hr]
    rw [Finset.prod_congr rfl fun k _ => if_pos ⟨congrFun hr.1 k, congrFun hr.2 k⟩]
    simp
  · rw [if_neg hr]
    have : ∃ k, ¬ (rowState (f k) = ρ k ∧ colState (f k) = κ k) := by
      by_contra hc
      apply hr
      refine ⟨funext fun k => ?_, funext fun k => ?_⟩
      · by_contra h
        exact hc ⟨k, fun h' => h h'.1⟩
      · by_contra h
        exact hc ⟨k, fun h' => h h'.2⟩
    obtain ⟨k, hk⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

/-- The combination of the product vectors with real weights. -/
noncomputable def gramVec (v : (Fin m → Fin 6) → ℝ) : (Fin m → Fin 2 × SitePoint) → ℂ :=
  ∑ ρ, (v ρ : ℂ) • prodVec ρ

theorem form_gramVec (f : Fin m → Fin 14) (v : (Fin m → Fin 6) → ℝ) :
    star (gramVec v) ⬝ᵥ (sitePow (fun i σ τ => (basisAt (f i) σ τ : ℂ)) *ᵥ gramVec v) =
      388800 ^ m * ((v (fun i => rowState (f i)) * v (fun i => colState (f i)) : ℝ) : ℂ) := by
  simp only [gramVec, star_sum, star_smul, sum_dotProduct, mulVec_sum, dotProduct_sum,
    smul_dotProduct, mulVec_smul, dotProduct_smul, form_prodVec, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]
  simp only [mul_ite, mul_zero, ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  push_cast
  ring

theorem prodVec_swap (ρ : Fin m → Fin 6) (hρ : ∏ i, stateParity (ρ i) = 1)
    (w : Fin m → Fin 2 × SitePoint) : prodVec ρ (swapEquiv m w) = prodVec ρ w := by
  have e : prodVec ρ (swapEquiv m w) = ∏ k, ((stateParity (ρ k) : ℂ) *
      (siteVec (ρ k) (pointIndex (w k)) : ℂ)) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    exact_mod_cast siteVec_swap (ρ k) (w k)
  rw [e, Finset.prod_mul_distrib, prodVec]
  have h1 : ∏ k, (stateParity (ρ k) : ℂ) = 1 := by exact_mod_cast hρ
  rw [h1, one_mul]

end DepolarizingThreshold
