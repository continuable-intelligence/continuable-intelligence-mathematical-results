import DepolarizingThreshold.PositiveSide

/-! The parity transfer of the Schwarz multiplier, uniform in the number `m` of sites. Pauli strings
on `m` sites are the functions `Fin m → Fin 4` (labels `I, X, Y, Z` = `0, 1, 2, 3`). For a site
matrix `X` the string matrix `X^{⊗m}` has entries `∏_i X (P i) (Q i)` (`strProd`). Given site
matrices `B` and `S` (in the application `S` holds the commutation signs `±1` of two Pauli labels,
so `S^{⊗m}` holds those of two strings), the even and odd parts are `E_m = B^{⊗m} ∘ (1 + S^{⊗m})/2`
and `W_m = B^{⊗m} ∘ (1 - S^{⊗m})/2`. The step `m → m + 1` (new site first) is the `2 × 2` transfer
on the parity grading `(E_{m+1}, W_{m+1}) = (e ⊗ E_m + w ⊗ W_m, w ⊗ E_m + e ⊗ W_m)`, `e = E_1`,
`w = W_1`, from the ring identities `(1 + s t) = (1 + t)(1 + s)/2 + (1 - t)(1 - s)/2` and
`(1 - s t) = (1 - t)(1 + s)/2 + (1 + t)(1 - s)/2`; hence every property of pairs that holds at
`m = 0` and is carried by one step holds for every `m` (`parity_law`). If `A = c cᵀ ∘ B` on one
site, the multiplier `T_m = (A^{⊗m} + (A ∘ S)^{⊗m})/2 - (c cᵀ)^{⊗m}` is the diagonal congruence of
`E_m - J` by `c^{⊗m}` (`schwarzMultiplier_eq`), so positivity of `(E_m - J) ∘ G` gives positivity
of `T_m ∘ G` for every complex matrix `G` (`posSemidef_multiplier_of_parity`). The depolarizing
site data (`A = (1 - η) 1 + η J`, `c = (1, η, η, η)`, `B = A / (c cᵀ)`, `η ≠ 0`) satisfy the site
hypothesis (`depolSiteA_eq`). -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section Parity

/-- The string matrix `X^{⊗m}` of a site matrix on Pauli labels. -/
def strProd (X : Matrix (Fin 4) (Fin 4) ℝ) (m : ℕ) : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ :=
  of fun P Q => ∏ i, X (P i) (Q i)

theorem strProd_succ (X : Matrix (Fin 4) (Fin 4) ℝ) (m : ℕ) (P Q : Fin (m + 1) → Fin 4) :
    strProd X (m + 1) P Q = X (P 0) (Q 0) * strProd X m (Fin.tail P) (Fin.tail Q) := by
  simp only [strProd, of_apply, Fin.prod_univ_succ, Fin.tail]

theorem strProd_zero (X : Matrix (Fin 4) (Fin 4) ℝ) (P Q : Fin 0 → Fin 4) :
    strProd X 0 P Q = 1 := by
  simp [strProd]

variable (B S : Matrix (Fin 4) (Fin 4) ℝ)

/-- The even part `E_m = B^{⊗m} ∘ (1 + S^{⊗m})/2`. -/
noncomputable def evenPart (m : ℕ) : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ :=
  of fun P Q => strProd B m P Q * ((1 + strProd S m P Q) / 2)

/-- The odd part `W_m = B^{⊗m} ∘ (1 - S^{⊗m})/2`. -/
noncomputable def oddPart (m : ℕ) : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ :=
  of fun P Q => strProd B m P Q * ((1 - strProd S m P Q) / 2)

/-- The site matrices `e = B ∘ (1 + S)/2` and `w = B ∘ (1 - S)/2`. -/
noncomputable def siteEven : Matrix (Fin 4) (Fin 4) ℝ := of fun a b => B a b * ((1 + S a b) / 2)

noncomputable def siteOdd : Matrix (Fin 4) (Fin 4) ℝ := of fun a b => B a b * ((1 - S a b) / 2)

/-- One step of the transfer, new site first: `(x, y, E, W) ↦ x ⊗ E + y ⊗ W`. -/
def transferStep {m : ℕ} (x y : Matrix (Fin 4) (Fin 4) ℝ)
    (E W : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ) :
    Matrix (Fin (m + 1) → Fin 4) (Fin (m + 1) → Fin 4) ℝ :=
  of fun P Q =>
    x (P 0) (Q 0) * E (Fin.tail P) (Fin.tail Q) + y (P 0) (Q 0) * W (Fin.tail P) (Fin.tail Q)

theorem evenPart_zero : evenPart B S 0 = of fun _ _ => 1 := by
  ext P Q
  simp only [evenPart, of_apply, strProd_zero]
  norm_num

theorem oddPart_zero : oddPart B S 0 = 0 := by
  ext P Q
  simp only [oddPart, of_apply, strProd_zero, Matrix.zero_apply]
  norm_num

/-- `E_{m+1} = e ⊗ E_m + w ⊗ W_m`. -/
theorem evenPart_succ (m : ℕ) :
    evenPart B S (m + 1) =
      transferStep (siteEven B S) (siteOdd B S) (evenPart B S m) (oddPart B S m) := by
  ext P Q
  simp only [evenPart, oddPart, siteEven, siteOdd, transferStep, of_apply, strProd_succ]
  ring

/-- `W_{m+1} = w ⊗ E_m + e ⊗ W_m`. -/
theorem oddPart_succ (m : ℕ) :
    oddPart B S (m + 1) =
      transferStep (siteOdd B S) (siteEven B S) (evenPart B S m) (oddPart B S m) := by
  ext P Q
  simp only [evenPart, oddPart, siteEven, siteOdd, transferStep, of_apply, strProd_succ]
  ring

/-- A law on the parity grading: a property of pairs `(E, W)` that holds at `m = 0` and is
carried by one transfer step holds for `(E_m, W_m)` at every `m`. -/
theorem parity_law
    (K : ∀ m : ℕ, Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ →
      Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ → Prop)
    (h0 : K 0 (evenPart B S 0) (oddPart B S 0))
    (hstep : ∀ (m : ℕ) (E W : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ), K m E W →
      K (m + 1) (transferStep (siteEven B S) (siteOdd B S) E W)
        (transferStep (siteOdd B S) (siteEven B S) E W)) :
    ∀ m : ℕ, K m (evenPart B S m) (oddPart B S m) := by
  intro m
  induction m with
  | zero => exact h0
  | succ m ih =>
    rw [evenPart_succ, oddPart_succ]
    exact hstep m _ _ ih

/-- The Schwarz multiplier `T_m = (A^{⊗m} + (A ∘ S)^{⊗m})/2 - (c cᵀ)^{⊗m}`. -/
noncomputable def schwarzMultiplier (A : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (m : ℕ) :
    Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ :=
  of fun P Q => (strProd A m P Q + strProd (A ⊙ S) m P Q) / 2 - ∏ i, (c (P i) * c (Q i))

/-- `T_m = D_{c^{⊗m}} (E_m - J) D_{c^{⊗m}}` entrywise, when `A = c cᵀ ∘ B` on one site. -/
theorem schwarzMultiplier_eq {A : Matrix (Fin 4) (Fin 4) ℝ} {c : Fin 4 → ℝ}
    (hA : ∀ a b, A a b = c a * c b * B a b) (m : ℕ) (P Q : Fin m → Fin 4) :
    schwarzMultiplier S A c m P Q =
      (∏ i, c (P i)) * (∏ i, c (Q i)) * (evenPart B S m P Q - 1) := by
  simp only [schwarzMultiplier, evenPart, strProd, of_apply, hadamard_apply, hA,
    Finset.prod_mul_distrib]
  ring

/-- Positivity passes from `(E_m - J) ∘ G` to `T_m ∘ G` (diagonal congruence by the real
vector `c^{⊗m}`), for every complex matrix `G` on the strings. -/
theorem posSemidef_multiplier_of_parity {A : Matrix (Fin 4) (Fin 4) ℝ} {c : Fin 4 → ℝ}
    (hA : ∀ a b, A a b = c a * c b * B a b) (m : ℕ)
    (G : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℂ)
    (h : (((evenPart B S m - of fun _ _ => 1).map ((↑) : ℝ → ℂ)) ⊙ G).PosSemidef) :
    (((schwarzMultiplier S A c m).map ((↑) : ℝ → ℂ)) ⊙ G).PosSemidef := by
  set d : (Fin m → Fin 4) → ℂ := fun P => ((∏ i, c (P i) : ℝ) : ℂ) with hd
  have e : (schwarzMultiplier S A c m).map ((↑) : ℝ → ℂ) ⊙ G =
      (diagonal d)ᴴ * (((evenPart B S m - of fun _ _ => 1).map ((↑) : ℝ → ℂ)) ⊙ G) *
        diagonal d := by
    ext P Q
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    simp only [hadamard_apply, map_apply, Matrix.sub_apply, of_apply, schwarzMultiplier_eq B S hA,
      hd, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [e]
  exact h.conjTranspose_mul_mul_same _

end Parity

/-! ### The depolarizing site data -/

/-- `A_{ab} = η^{|ab|}` on Pauli labels: `1` when the product of the labels is the identity, else
`η`; that is `A = (1 - η) 1 + η J`. -/
noncomputable def depolSiteA (η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  of fun a b => if a = b then 1 else η

/-- `c = (1, η, η, η)`. -/
noncomputable def depolSiteC (η : ℝ) : Fin 4 → ℝ := fun a => if a = 0 then 1 else η

/-- The commutation signs of two Pauli labels: `+1` when they commute, `-1` otherwise. -/
noncomputable def pauliSign : Matrix (Fin 4) (Fin 4) ℝ :=
  of fun a b => if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

/-- `B = D_c^{-1} A D_c^{-1}`. -/
noncomputable def depolSiteB (η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  of fun a b => depolSiteA η a b / (depolSiteC η a * depolSiteC η b)

theorem depolSiteC_ne_zero {η : ℝ} (hη : η ≠ 0) (a : Fin 4) : depolSiteC η a ≠ 0 := by
  unfold depolSiteC
  split_ifs
  · exact one_ne_zero
  · exact hη

theorem depolSiteA_eq {η : ℝ} (hη : η ≠ 0) (a b : Fin 4) :
    depolSiteA η a b = depolSiteC η a * depolSiteC η b * depolSiteB η a b := by
  simp only [depolSiteB, of_apply]
  have ha := depolSiteC_ne_zero hη a
  have hb := depolSiteC_ne_zero hη b
  field_simp

/-- The parity transfer for the depolarizing data: the multiplier `T_m` of `D_p`
(`η = 1 - 4p/3 ≠ 0`) is the congruence of `E_m - J` by `c^{⊗m}`, for every `m`. -/
theorem depol_schwarzMultiplier_eq {η : ℝ} (hη : η ≠ 0) (m : ℕ) (P Q : Fin m → Fin 4) :
    schwarzMultiplier pauliSign (depolSiteA η) (depolSiteC η) m P Q =
      (∏ i, depolSiteC η (P i)) * (∏ i, depolSiteC η (Q i)) *
        (evenPart (depolSiteB η) pauliSign m P Q - 1) :=
  schwarzMultiplier_eq (depolSiteB η) pauliSign (depolSiteA_eq hη) m P Q

end DepolarizingThreshold
