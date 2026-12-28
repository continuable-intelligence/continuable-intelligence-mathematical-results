import DepolarizingThreshold.ErasureKronecker

/-! Site tables of the channel `D_p ⊗ E` (`E` the half erasure of a qubit into a qutrit).

The commutant of each site is spanned by Gram matrices `V_lᵀ V_l'` of integer label maps of one
type. On the qubit site the labels are the two contractions (giving `Lᴴ x` and `conj(tr L) x`) and
the spin-`3/2` projection (`depMap`, five basis elements `depBasis`); on the qutrit site the labels
are the thirteen maps of `flagMap` (types `eType`, thirty-three basis elements `flagBasis`), on the
side `x ⊗ conj L` (`side = 0`) and on the side `x ⊗ L` (`side = 1`). The fixed integer tables of
this file expand the site matrices of the kernels `d₀ = [y = y'][a = b]`,
`d₁ = 2 [y = a][y' = b] - d₀` and of the erasure kernel in these bases, and the exchange `Γ` of the
matrix indices of the side `x ⊗ L` in the basis of the side `x ⊗ conj L`.

Tactic marks: `decide +kernel` 50 uses, each on one fixed table: `dep_siteOne_zero`,
`dep_siteOne_one`, `dep_siteTwo_zero`, `dep_siteTwo_one`, `dep_siteThree_zz`, `dep_siteThree_zo`,
`dep_siteThree_oo`, `dep_swap`, `flag_siteOne`, `flag_siteTwo`, `flag_siteThree`, the thirty-three
rows `flag_swap_row_0` ... `flag_swap_row_32`, and on the pair index maps of the two bases
`dPair_idx`, `dPair_of_type`, `dPair_type`, `flagPair_idx`, `flagPair_of_type`, `flagPair_type`;
`fin_cases` 1 site (`flag_swap`: one `fin_cases` on `Fin 33`, each case one row above);
`omega`: none.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

namespace HalfErasure

/-! ### The qubit site -/

/-- An output of a qubit label map: a slot and a point. -/
abbrev DepOut := Fin 2 × DepPoint

/-- `d₀(y, y', a, b) = [y = y'][a = b]`. -/
def depKernelZero (y y' a b : Fin 2) : ℤ := if y = y' ∧ a = b then 1 else 0

/-- `d₁(y, y', a, b) = 2 [y = a][y' = b] - [y = y'][a = b]`. -/
def depKernelOne (y y' a b : Fin 2) : ℤ :=
  (if y = a ∧ y' = b then 2 else 0) - (if y = y' ∧ a = b then 1 else 0)

/-- The two contractions of a qubit point `(a, y, w)` into `ℂ²`. -/
def depContraction (side k w : Fin 2) (σ : DepPoint) : ℤ :=
  if k = 0 then
    (if side = 0 then (if σ.1 = σ.2.1 ∧ σ.2.2 = w then 1 else 0)
      else (if σ.2.2 = σ.1 ∧ σ.2.1 = w then 1 else 0))
  else (if σ.2.1 = σ.2.2 ∧ σ.1 = w then 1 else 0)

/-- The Gram matrices of the contractions. -/
def depContractionGram (side i j : Fin 2) (ρ σ : DepPoint) : ℤ :=
  ∑ w, depContraction side i w ρ * depContraction side j w σ

/-- Three times the projection onto the spin-`3/2` part of a qubit site. -/
def depSpinProj (side : Fin 2) (ρ σ : DepPoint) : ℤ :=
  (if ρ = σ then 3 else 0) -
    (2 * depContractionGram side 0 0 ρ σ - depContractionGram side 0 1 ρ σ -
      depContractionGram side 1 0 ρ σ + 2 * depContractionGram side 1 1 ρ σ)

/-- The three label maps of the qubit site. -/
def depMap (side : Fin 2) (l : Fin 3) (o : DepOut) (σ : DepPoint) : ℤ :=
  if l = 2 then (if o.1 = 1 then depSpinProj side o.2 σ else 0)
  else if o.1 = 0 ∧ o.2.1 = 0 ∧ o.2.2.1 = 0 then
    depContraction side (if l = 0 then 0 else 1) o.2.2.2 σ
  else 0

/-- The types of the qubit labels. -/
def dType : Fin 3 → Fin 2 := ![0, 0, 1]

/-- First labels of the five qubit basis pairs. -/
def dPairOne : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]

/-- Second labels of the five qubit basis pairs. -/
def dPairTwo : Fin 5 → Fin 3 := ![0, 1, 0, 1, 2]

/-- The index of a pair of qubit labels of one type. -/
def dPairIdx : Fin 3 → Fin 3 → Fin 5 := ![![0, 1, 0], ![2, 3, 0], ![0, 0, 4]]

/-- The qubit commutant basis `V_lᵀ V_l'`. -/
def depBasis (side : Fin 2) (g : Fin 5) (σ τ : DepPoint) : ℤ :=
  ∑ o, depMap side (dPairOne g) o σ * depMap side (dPairTwo g) o τ

/-- `9 S₁(d₀)` in the basis. -/
def dOneZero : Fin 5 → ℤ := ![6, -3, -3, 6, 1]

/-- `9 S₁(d₁)` in the basis. -/
def dOneOne : Fin 5 → ℤ := ![12, 3, 3, -6, -1]

/-- `9 S₂(d₀)` in the basis. -/
def dTwoZero : Fin 5 → ℤ := ![6, -3, -3, 6, 1]

/-- `9 S₂(d₁)` in the basis. -/
def dTwoOne : Fin 5 → ℤ := ![-12, 15, 15, -12, 1]

/-- `S₃(d₀, d₀)` in the basis. -/
def dThreeZZ : Fin 5 → ℤ := ![0, 0, 0, 1, 0]

/-- `S₃(d₀, d₁) + S₃(d₁, d₀)` in the basis. -/
def dThreeZO : Fin 5 → ℤ := ![0, 2, 2, -2, 0]

/-- `S₃(d₁, d₁)` in the basis. -/
def dThreeOO : Fin 5 → ℤ := ![4, -2, -2, 1, 0]

/-- `9 Γ` of the basis of the side `x ⊗ L` in the basis of the side `x ⊗ conj L`. -/
def gammaD : Fin 5 → Fin 5 → ℤ :=
  ![![-3, 6, 6, -3, 1],
    ![0, 0, 9, 0, 0],
    ![0, 9, 0, 0, 0],
    ![0, 0, 0, 9, 0],
    ![72, -36, -36, 18, 3]]

/-! ### The qutrit site -/

/-- A point `(o₁, o₂, o₃)` of the output of a qutrit label map. -/
abbrev FlagOut := Fin 2 × Fin 2 × Fin 2

/-- The two contractions of a qutrit point into the flagged qubit. -/
def flagContraction (side i v : Fin 2) (σ : FlagPoint) : ℤ :=
  if i = 0 then
    (if side = 0 then (if σ.1 = σ.2.1 ∧ σ.1 ≠ 2 ∧ σ.2.2 = v.castSucc then 1 else 0)
      else (if σ.1 = σ.2.2 ∧ σ.1 ≠ 2 ∧ σ.2.1 = v.castSucc then 1 else 0))
  else (if σ.1 = v.castSucc ∧ σ.2.1 = σ.2.2 ∧ σ.2.1 ≠ 2 then 1 else 0)

/-- The Gram matrices of the qutrit contractions. -/
def flagGram (side i j : Fin 2) (ρ σ : FlagPoint) : ℤ :=
  ∑ v, flagContraction side i v ρ * flagContraction side j v σ

/-- Three times the projection onto the spin-`3/2` part of the qubit block of a qutrit site. -/
def flagProj (side : Fin 2) (o : FlagOut) (σ : FlagPoint) : ℤ :=
  (if (o.1.castSucc, o.2.1.castSucc, o.2.2.castSucc) = σ then 3 else 0) -
    (2 * flagGram side 0 0 (o.1.castSucc, o.2.1.castSucc, o.2.2.castSucc) σ -
      flagGram side 0 1 (o.1.castSucc, o.2.1.castSucc, o.2.2.castSucc) σ -
      flagGram side 1 0 (o.1.castSucc, o.2.1.castSucc, o.2.2.castSucc) σ +
      2 * flagGram side 1 1 (o.1.castSucc, o.2.1.castSucc, o.2.2.castSucc) σ)

/-- The thirteen label maps of the qutrit site. -/
def flagMap (side : Fin 2) (l : Fin 13) (o : FlagOut) (σ : FlagPoint) : ℤ :=
  if l = 4 then flagProj side o σ
  else if l = 0 ∨ l = 1 then
    (if o.1 = 0 ∧ o.2.1 = 0 then flagContraction side (if l = 0 then 0 else 1) o.2.2 σ else 0)
  else if l = 2 then (if o.1 = 0 ∧ o.2.1 = 0 ∧ σ = (o.2.2.castSucc, 2, 2) then 1 else 0)
  else if l = 3 then
    (if o.1 = 0 ∧ o.2.1 = 0 ∧
      σ = (if side = 0 then (2, 2, o.2.2.castSucc) else (2, o.2.2.castSucc, 2)) then 1 else 0)
  else if l = 12 then
    (if o.1 = 0 ∧ o.2.1 = 0 ∧
      σ = (if side = 0 then (2, o.2.2.castSucc, 2) else (2, 2, o.2.2.castSucc)) then 1 else 0)
  else if l = 5 then
    (if o = (0, 0, 0) then
      (if side = 0 then (if σ.1 = σ.2.1 ∧ σ.1 ≠ 2 ∧ σ.2.2 = 2 then 1 else 0)
        else (if σ.1 = σ.2.2 ∧ σ.1 ≠ 2 ∧ σ.2.1 = 2 then 1 else 0)) else 0)
  else if l = 6 then
    (if o = (0, 0, 0) ∧ σ.1 = 2 ∧ σ.2.1 = σ.2.2 ∧ σ.2.1 ≠ 2 then 1 else 0)
  else if l = 7 then (if o = (0, 0, 0) ∧ σ = (2, 2, 2) then 1 else 0)
  else if l = 10 then
    (if o = (0, 0, 0) then
      (if side = 0 then
        (if σ.2.1 = 2 then
          (if σ.1 = 0 ∧ σ.2.2 = 1 then 1 else 0) - (if σ.1 = 1 ∧ σ.2.2 = 0 then 1 else 0) else 0)
      else
        (if σ.2.2 = 2 then
          (if σ.1 = 0 ∧ σ.2.1 = 1 then 1 else 0) - (if σ.1 = 1 ∧ σ.2.1 = 0 then 1 else 0) else 0))
      else 0)
  else if l = 8 then
    (if o.1 = 0 then
      (if side = 0 then
        (if σ.2.2 = 2 then
          (if σ.1 = o.2.1.castSucc ∧ σ.2.1 = o.2.2.castSucc then 2 else 0) -
            (if o.2.1 = o.2.2 ∧ σ.1 = σ.2.1 ∧ σ.1 ≠ 2 then 1 else 0) else 0)
      else
        (if σ.2.1 = 2 then
          (if σ.1 = o.2.1.castSucc ∧ σ.2.2 = o.2.2.castSucc then 2 else 0) -
            (if o.2.1 = o.2.2 ∧ σ.1 = σ.2.2 ∧ σ.1 ≠ 2 then 1 else 0) else 0))
      else 0)
  else if l = 9 then
    (if o.1 = 0 ∧ σ.1 = 2 then
      (if side = 0 then
        (if σ.2.1 = o.2.2.castSucc ∧ σ.2.2 = o.2.1.castSucc then 2 else 0)
      else (if σ.2.1 = o.2.1.castSucc ∧ σ.2.2 = o.2.2.castSucc then 2 else 0)) -
        (if o.2.1 = o.2.2 ∧ σ.2.1 = σ.2.2 ∧ σ.2.1 ≠ 2 then 1 else 0)
      else 0)
  else
    (if o.1 = 0 then
      (if side = 0 then
        (if σ.2.1 = 2 then
          (if σ.1 = o.2.1.castSucc ∧ σ.2.2 = o.2.2.castSucc then 1 else 0) +
            (if σ.1 = o.2.2.castSucc ∧ σ.2.2 = o.2.1.castSucc then 1 else 0) else 0)
      else
        (if σ.2.2 = 2 then
          (if σ.1 = o.2.1.castSucc ∧ σ.2.1 = o.2.2.castSucc then 1 else 0) +
            (if σ.1 = o.2.2.castSucc ∧ σ.2.1 = o.2.1.castSucc then 1 else 0) else 0))
      else 0)

/-- The types of the qutrit labels. -/
def eType : Fin 13 → Fin 7 := ![0, 0, 0, 0, 1, 2, 2, 2, 3, 3, 4, 5, 6]

/-- First labels of the thirty-three qutrit basis pairs. -/
def flagPairOne : Fin 33 → Fin 13 :=
  ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10,
    11, 12]

/-- Second labels of the thirty-three qutrit basis pairs. -/
def flagPairTwo : Fin 33 → Fin 13 :=
  ![0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7, 5, 6, 7, 5, 6, 7, 8, 9, 8, 9, 10,
    11, 12]

/-- The index of a pair of qutrit labels of one type. -/
def flagPairIdx : Fin 13 → Fin 13 → Fin 33 :=
  ![![0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![8, 9, 10, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![12, 13, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 17, 18, 19, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 20, 21, 22, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 23, 24, 25, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 26, 27, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 28, 29, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32]]

/-- The qutrit commutant basis `V_lᵀ V_l'`. -/
def flagBasis (side : Fin 2) (h : Fin 33) (σ τ : FlagPoint) : ℤ :=
  ∑ o, flagMap side (flagPairOne h) o σ * flagMap side (flagPairTwo h) o τ

/-- `4 S₁(e)` in the basis. -/
def fOne : Fin 33 → ℤ :=
![4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 8, 0, 4, 0, 4, 0, 0, 0, 4, 0, 8, 0, 0, 0, 0, 2,
    1, 0]

/-- `36 S₂(e)` in the basis. -/
def fTwo : Fin 33 → ℤ :=
![-12, 24, 0, 0, 24, -12, 0, 0, 0, 0, 36, 36, 0, 0, 36, 0, 4, 18, 18, 0, 18, 0, 0, 0, 0, 72,
    9, 9, 9, 0, -18, 9, 72]

/-- `S₃(e, e)` in the basis. -/
def fThree : Fin 33 → ℤ :=
![1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 2, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0,
    0, 0]

/-- `36 Γ` of the qutrit basis of the side `x ⊗ L` in the basis of the side `x ⊗ conj L`. -/
def gammaE : Fin 33 → Fin 33 → ℤ :=
  ![![-12, 24, 0, 0, 24, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0],
    ![0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0,
      0, 0, 0],
    ![0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 36],
    ![288, -144, 0, 0, -144, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -18, 9, 0],
    ![0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      108, 18, 0],
    ![0, 0, 0, 144, 0, 0, 0, -72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 144, -72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36,
      0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0,
      0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0,
      0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0]]

/-- A product skipped at a zero coefficient (the second factor is not evaluated there). -/
def sparseTerm (c x : ℤ) : ℤ := if c = 0 then 0 else c * x

theorem sparseTerm_eq (c x : ℤ) : sparseTerm c x = c * x := by
  unfold sparseTerm
  split_ifs with h <;> simp [h]

/-! ### Fixed tables -/

/-- `9 S₁(d₀)` in the basis (fixed table). -/
theorem dep_siteOne_zero : ∀ σ τ : DepPoint,
    9 * siteOne depKernelZero σ τ = ∑ g, dOneZero g * depBasis 0 g σ τ := by
  decide +kernel

/-- `9 S₁(d₁)` in the basis (fixed table). -/
theorem dep_siteOne_one : ∀ σ τ : DepPoint,
    9 * siteOne depKernelOne σ τ = ∑ g, dOneOne g * depBasis 0 g σ τ := by
  decide +kernel

/-- `9 S₂(d₀)` in the basis (fixed table). -/
theorem dep_siteTwo_zero : ∀ σ τ : DepPoint,
    9 * siteTwo depKernelZero σ τ = ∑ g, dTwoZero g * depBasis 0 g σ τ := by
  decide +kernel

/-- `9 S₂(d₁)` in the basis (fixed table). -/
theorem dep_siteTwo_one : ∀ σ τ : DepPoint,
    9 * siteTwo depKernelOne σ τ = ∑ g, dTwoOne g * depBasis 0 g σ τ := by
  decide +kernel

/-- `S₃(d₀, d₀)` in the basis (fixed table). -/
theorem dep_siteThree_zz : ∀ σ τ : DepPoint,
    siteThree depKernelZero depKernelZero σ τ = ∑ g, dThreeZZ g * depBasis 0 g σ τ := by
  decide +kernel

/-- `S₃(d₀, d₁) + S₃(d₁, d₀)` in the basis (fixed table). -/
theorem dep_siteThree_zo : ∀ σ τ : DepPoint,
    siteThree depKernelZero depKernelOne σ τ + siteThree depKernelOne depKernelZero σ τ =
      ∑ g, dThreeZO g * depBasis 0 g σ τ := by
  decide +kernel

/-- `S₃(d₁, d₁)` in the basis (fixed table). -/
theorem dep_siteThree_oo : ∀ σ τ : DepPoint,
    siteThree depKernelOne depKernelOne σ τ = ∑ g, dThreeOO g * depBasis 0 g σ τ := by
  decide +kernel

/-- `9 Γ` of the qubit basis of the side `x ⊗ L` (fixed table). -/
theorem dep_swap : ∀ e : Fin 5, ∀ σ τ : DepPoint,
    9 * depBasis 1 e (σ.1, τ.2) (τ.1, σ.2) = ∑ g, gammaD e g * depBasis 0 g σ τ := by
  decide +kernel

/-- `4 S₁(e)` in the basis (fixed table). -/
theorem flag_siteOne : ∀ σ τ : FlagPoint,
    4 * siteOne erasureKernel σ τ = ∑ h, sparseTerm (fOne h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- `36 S₂(e)` in the basis (fixed table). -/
theorem flag_siteTwo : ∀ σ τ : FlagPoint,
    36 * siteTwo erasureKernel σ τ = ∑ h, sparseTerm (fTwo h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- `S₃(e, e)` in the basis (fixed table). -/
theorem flag_siteThree : ∀ σ τ : FlagPoint,
    siteThree erasureKernel erasureKernel σ τ =
      ∑ h, sparseTerm (fThree h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 0 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_0 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 0 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 0 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 1 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_1 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 1 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 1 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 2 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_2 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 2 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 2 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 3 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_3 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 3 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 3 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 4 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_4 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 4 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 4 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 5 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_5 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 5 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 5 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 6 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_6 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 6 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 6 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 7 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_7 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 7 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 7 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 8 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_8 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 8 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 8 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 9 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_9 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 9 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 9 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 10 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_10 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 10 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 10 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 11 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_11 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 11 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 11 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 12 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_12 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 12 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 12 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 13 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_13 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 13 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 13 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 14 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_14 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 14 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 14 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 15 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_15 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 15 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 15 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 16 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_16 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 16 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 16 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 17 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_17 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 17 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 17 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 18 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_18 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 18 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 18 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 19 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_19 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 19 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 19 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 20 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_20 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 20 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 20 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 21 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_21 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 21 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 21 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 22 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_22 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 22 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 22 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 23 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_23 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 23 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 23 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 24 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_24 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 24 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 24 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 25 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_25 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 25 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 25 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 26 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_26 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 26 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 26 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 27 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_27 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 27 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 27 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 28 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_28 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 28 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 28 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 29 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_29 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 29 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 29 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 30 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_30 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 30 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 30 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 31 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_31 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 31 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 31 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- Row 32 of the qutrit `Γ` table (fixed table). -/
theorem flag_swap_row_32 : ∀ σ τ : FlagPoint,
    36 * flagBasis 1 32 (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE 32 h) (flagBasis 0 h σ τ) := by
  decide +kernel

/-- `36 Γ` of the qutrit basis of the side `x ⊗ L` (the thirty-three rows). -/
theorem flag_swap : ∀ f : Fin 33, ∀ σ τ : FlagPoint,
    36 * flagBasis 1 f (σ.1, τ.2) (τ.1, σ.2) =
      ∑ h, sparseTerm (gammaE f h) (flagBasis 0 h σ τ) := by
  intro f
  fin_cases f
  exacts [flag_swap_row_0, flag_swap_row_1, flag_swap_row_2, flag_swap_row_3, flag_swap_row_4,
    flag_swap_row_5, flag_swap_row_6, flag_swap_row_7, flag_swap_row_8, flag_swap_row_9,
    flag_swap_row_10, flag_swap_row_11, flag_swap_row_12, flag_swap_row_13, flag_swap_row_14,
    flag_swap_row_15, flag_swap_row_16, flag_swap_row_17, flag_swap_row_18, flag_swap_row_19,
    flag_swap_row_20, flag_swap_row_21, flag_swap_row_22, flag_swap_row_23, flag_swap_row_24,
    flag_swap_row_25, flag_swap_row_26, flag_swap_row_27, flag_swap_row_28, flag_swap_row_29,
    flag_swap_row_30, flag_swap_row_31, flag_swap_row_32]

theorem dPair_idx : ∀ g, dPairIdx (dPairOne g) (dPairTwo g) = g := by
  decide +kernel

theorem dPair_of_type : ∀ a b, dType a = dType b →
    dPairOne (dPairIdx a b) = a ∧ dPairTwo (dPairIdx a b) = b := by
  decide +kernel

theorem dPair_type : ∀ g, dType (dPairOne g) = dType (dPairTwo g) := by
  decide +kernel

theorem flagPair_idx : ∀ h, flagPairIdx (flagPairOne h) (flagPairTwo h) = h := by
  decide +kernel

theorem flagPair_of_type : ∀ a b, eType a = eType b →
    flagPairOne (flagPairIdx a b) = a ∧ flagPairTwo (flagPairIdx a b) = b := by
  decide +kernel

theorem flagPair_type : ∀ h, eType (flagPairOne h) = eType (flagPairTwo h) := by
  decide +kernel

end HalfErasure

end DepolarizingThreshold
