import HadwigerAndPlane.CapBlockingQuartic

set_option autoImplicit false

/-!
# Parity blocking: caps meeting every common kernel of two or three functionals

For a finite set `X` in a `ZMod 2`-module, the indicator of the common kernel of `φ` and `ψ` is
`(1 + φ x) (1 + ψ x)`, so modulo `2` the number of points of `X` in that kernel is
`|X| + ∑ φ x + ∑ ψ x + ∑ φ x ψ x`.

* `exists_mem_ker_ker_of_parity`: if `|X|` is odd and `∑_{x ∈ X} φ x ψ x = 0` for all `φ, ψ`,
  then `X` meets the common kernel of every two functionals.
* `exists_mem_ker_three_of_parity`: if moreover `∑_{x ∈ X} φ x ψ x χ x = 0` for all `φ, ψ, χ`,
  then `X` meets the common kernel of every three functionals.
* `exists_cap_seventeen_meets_ker_ker`: a cap of `17` points in `(ZMod 2)^8` meeting the common
  kernel of every two functionals. Its points are the columns of a generator matrix of the doubly
  even code `(e₈ ⊕ e₈) ∩ u^⊥ + ⟨(u, 1)⟩`, `u = (e₀ | 11000000)`; the cap property, the size and the
  vanishing of the coordinate pair sums are checked by `decide` on this one fixed set.

With `fifteen_le_card_of_cap_of_two` the least such cap has between `15` and `17` points.
-/

namespace HadwigerAndPlane

open Finset

section ParityBlocking

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- Parity law for two functionals. -/
theorem exists_mem_ker_ker_of_parity {X : Finset W} (hodd : (X.card : ZMod 2) = 1)
    (hpair : ∀ φ ψ : Module.Dual (ZMod 2) W, ∑ x ∈ X, φ x * ψ x = 0)
    (φ ψ : Module.Dual (ZMod 2) W) : ∃ x ∈ X, φ x = 0 ∧ ψ x = 0 := by
  by_contra h
  have h' : ∀ x ∈ X, φ x = 0 → ψ x ≠ 0 := fun x hx h0 h1 => h ⟨x, hx, h0, h1⟩
  have key : ∀ a b : ZMod 2, (a = 0 → b ≠ 0) → (1 + a) * (1 + b) = 0 := by decide
  have hz : ∀ x ∈ X, (1 + φ x) * (1 + ψ x) = 0 := fun x hx => key _ _ (h' x hx)
  have e : ∀ a b : ZMod 2, (1 + a) * (1 + b) = 1 + a * a + b * b + a * b := by decide
  have hsum : ∑ x ∈ X, (1 + φ x) * (1 + ψ x) =
      (X.card : ZMod 2) + ∑ x ∈ X, φ x * φ x + ∑ x ∈ X, ψ x * ψ x + ∑ x ∈ X, φ x * ψ x := by
    simp only [e, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_eq_zero hz, hpair φ φ, hpair ψ ψ, hpair φ ψ, hodd] at hsum
  exact absurd hsum (by decide)

/-- Parity law for three functionals. -/
theorem exists_mem_ker_three_of_parity {X : Finset W} (hodd : (X.card : ZMod 2) = 1)
    (hpair : ∀ φ ψ : Module.Dual (ZMod 2) W, ∑ x ∈ X, φ x * ψ x = 0)
    (htriple : ∀ φ ψ χ : Module.Dual (ZMod 2) W, ∑ x ∈ X, φ x * ψ x * χ x = 0)
    (φ ψ χ : Module.Dual (ZMod 2) W) : ∃ x ∈ X, φ x = 0 ∧ ψ x = 0 ∧ χ x = 0 := by
  by_contra h
  have h' : ∀ x ∈ X, φ x = 0 → ψ x = 0 → χ x ≠ 0 :=
    fun x hx h0 h1 h2 => h ⟨x, hx, h0, h1, h2⟩
  have key : ∀ a b c : ZMod 2, (a = 0 → b = 0 → c ≠ 0) → (1 + a) * (1 + b) * (1 + c) = 0 := by
    decide
  have hz : ∀ x ∈ X, (1 + φ x) * (1 + ψ x) * (1 + χ x) = 0 :=
    fun x hx => key _ _ _ (h' x hx)
  have e : ∀ a b c : ZMod 2, (1 + a) * (1 + b) * (1 + c) =
      1 + a * a + b * b + c * c + a * b + a * c + b * c + a * b * c := by decide
  have hsum : ∑ x ∈ X, (1 + φ x) * (1 + ψ x) * (1 + χ x) =
      (X.card : ZMod 2) + ∑ x ∈ X, φ x * φ x + ∑ x ∈ X, ψ x * ψ x + ∑ x ∈ X, χ x * χ x +
        ∑ x ∈ X, φ x * ψ x + ∑ x ∈ X, φ x * χ x + ∑ x ∈ X, ψ x * χ x +
          ∑ x ∈ X, φ x * ψ x * χ x := by
    simp only [e, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_eq_zero hz, hpair φ φ, hpair ψ ψ, hpair χ χ, hpair φ ψ, hpair φ χ, hpair ψ χ,
    htriple φ ψ χ, hodd] at hsum
  exact absurd hsum (by decide)

end ParityBlocking

section CapSeventeen

/-- The pair sums over the dual of `(ZMod 2)^n` vanish once the coordinate pair sums vanish. -/
theorem sum_dual_mul_eq_zero_of_coord {n : ℕ} {X : Finset (Fin n → ZMod 2)}
    (hgram : ∀ i j : Fin n, ∑ x ∈ X, x i * x j = 0)
    (φ ψ : Module.Dual (ZMod 2) (Fin n → ZMod 2)) : ∑ x ∈ X, φ x * ψ x = 0 := by
  have hc : ∀ (θ : Module.Dual (ZMod 2) (Fin n → ZMod 2)) (x : Fin n → ZMod 2),
      θ x = ∑ i, x i * θ (Pi.single i 1) := by
    intro θ x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext j
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hji
    · subst hji
      rw [mul_one]
    · rw [mul_zero]
  calc ∑ x ∈ X, φ x * ψ x
      = ∑ x ∈ X, ∑ i, ∑ j, φ (Pi.single i 1) * ψ (Pi.single j 1) * (x i * x j) := by
        refine sum_congr rfl fun x _ => ?_
        rw [hc φ x, hc ψ x, sum_mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ j, φ (Pi.single i 1) * ψ (Pi.single j 1) * ∑ x ∈ X, x i * x j := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
    _ = 0 := by simp [hgram]

/-- The seventeen points: the columns of a generator matrix of
`(e₈ ⊕ e₈) ∩ u^⊥ + ⟨(u, 1)⟩`, row `k` of the matrix being coordinate `k`. -/
def capSeventeenPoint : Fin 17 → Fin 8 → ZMod 2 :=
  ![
    ![0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, 0, 1, 0],
    ![0, 0, 0, 1, 1, 1, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![1, 1, 1, 0, 0, 0, 1, 1],
    ![1, 1, 1, 0, 0, 0, 0, 1],
    ![1, 0, 1, 0, 0, 0, 1, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 1, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1]
  ]

/-- The seventeen-point set. -/
def capSeventeen : Finset (Fin 8 → ZMod 2) := Finset.univ.image capSeventeenPoint

/-- The seventeen points are distinct, by `decide` on this one object. -/
theorem capSeventeenPoint_injective : Function.Injective capSeventeenPoint := by decide

/-- No point is the sum of two points, by `decide` on this one object. -/
theorem capSeventeenPoint_add_ne :
    ∀ k l m : Fin 17, capSeventeenPoint k + capSeventeenPoint l ≠ capSeventeenPoint m := by
  decide

/-- The coordinate pair sums of the points vanish, by `decide` on this one object. -/
theorem capSeventeenPoint_gram :
    ∀ i j : Fin 8, ∑ k, capSeventeenPoint k i * capSeventeenPoint k j = 0 := by
  decide

/-- Size of the fixed set. -/
theorem card_capSeventeen : capSeventeen.card = 17 := by
  rw [capSeventeen, card_image_of_injective _ capSeventeenPoint_injective, card_univ,
    Fintype.card_fin]

/-- The fixed set is a cap. -/
theorem capSeventeen_cap : ∀ a ∈ capSeventeen, ∀ b ∈ capSeventeen, a + b ∉ capSeventeen := by
  intro a ha b hb hab
  simp only [capSeventeen, mem_image, mem_univ, true_and] at ha hb hab
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  obtain ⟨m, hm⟩ := hab
  exact capSeventeenPoint_add_ne k l m hm.symm

/-- The coordinate pair sums vanish on the fixed set. -/
theorem capSeventeen_gram : ∀ i j : Fin 8, ∑ x ∈ capSeventeen, x i * x j = 0 := by
  intro i j
  rw [capSeventeen, sum_image fun a _ b _ h => capSeventeenPoint_injective h]
  exact capSeventeenPoint_gram i j

/-- A cap of `17` points meeting the common kernel of every two functionals. -/
theorem exists_cap_seventeen_meets_ker_ker :
    ∃ X : Finset (Fin 8 → ZMod 2), X.card = 17 ∧ (∀ a ∈ X, ∀ b ∈ X, a + b ∉ X) ∧
      ∀ φ ψ : Module.Dual (ZMod 2) (Fin 8 → ZMod 2), ∃ x ∈ X, φ x = 0 ∧ ψ x = 0 := by
  refine ⟨capSeventeen, card_capSeventeen, capSeventeen_cap, fun φ ψ => ?_⟩
  refine exists_mem_ker_ker_of_parity ?_ (sum_dual_mul_eq_zero_of_coord capSeventeen_gram) φ ψ
  rw [card_capSeventeen]
  decide

end CapSeventeen

end HadwigerAndPlane
