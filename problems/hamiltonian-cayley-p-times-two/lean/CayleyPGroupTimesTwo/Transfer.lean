import CayleyPGroupTimesTwo.Words

set_option autoImplicit false

/-!
# The transfer law (T): the voltage of a closed walk as an abelian Schreier voltage

Let `A` be a subgroup
of a group `G` and `rep` a right transversal of `A` (`rep g ∈ A g`, constant on right cosets).
For a word `t` and a start `x₀` the vertices of the walk are `x₀ * walkProd t i`.

* `schVolt rep g x = rep g * x * (rep (g * x))⁻¹`: the Schreier voltage of the edge from the
  coset `A g` by the letter `x`; it lies in `A` (`schVolt_mem`), depends on `g` only through
  `rep g` (`schVolt_rep`), and the reversed edge carries the inverse (`schVolt_inv`).
* `walkProd_schVolt`: the Schreier voltages telescope along any walk (no hypothesis on `A`).
* `transfer_closed`: when the walk closes in the centre inside `A` (`walkProd t n ∈ A`, central),
  its product is the product of the Schreier voltages. Normality of `A` is not used.
* **`transfer_fiber`** (law (T)): when `A` is moreover commutative, the product of the closed walk
  is the product over the Schreier edges `(rep (x₀ * walkProd t i), t i)` met by the walk of the
  Schreier voltage to the power of its multiplicity: the voltage of the walk depends only on its
  projection to the Schreier graph of `A`.

Consumers: the level count on `W_p` and the ladder value of the
pair law read the ladder value through this law.

Every statement is uniform in the group, the subgroup, the word and its
length; no enumeration.
-/

namespace CayleyPGroupTimesTwo

section Transfer

variable {G : Type} [Group G]

/-- The Schreier voltage of the edge from `g` by the letter `x`, read through `rep`. -/
def schVolt (rep : G → G) (g x : G) : G := rep g * x * (rep (g * x))⁻¹

/-- `rep` is a right transversal of `A`: `rep g ∈ A g`, and `rep` is constant on right cosets. -/
structure IsRightTransversal (A : Subgroup G) (rep : G → G) : Prop where
  mem : ∀ g, g * (rep g)⁻¹ ∈ A
  coset : ∀ a ∈ A, ∀ g, rep (a * g) = rep g

theorem IsRightTransversal.mem' {A : Subgroup G} {rep : G → G} (hr : IsRightTransversal A rep)
    (g : G) : rep g * g⁻¹ ∈ A := by
  have h := A.inv_mem (hr.mem g)
  rwa [mul_inv_rev, inv_inv] at h

/-- The representative is fixed by `rep`. -/
theorem IsRightTransversal.rep_rep {A : Subgroup G} {rep : G → G}
    (hr : IsRightTransversal A rep) (g : G) : rep (rep g) = rep g := by
  have h := hr.coset _ (hr.mem' g) g
  rwa [inv_mul_cancel_right] at h

theorem schVolt_mem {A : Subgroup G} {rep : G → G} (hr : IsRightTransversal A rep) (g x : G) :
    schVolt rep g x ∈ A := by
  have h : schVolt rep g x = (rep g * g⁻¹) * (g * x * (rep (g * x))⁻¹) := by
    simp only [schVolt]
    group
  rw [h]
  exact A.mul_mem (hr.mem' g) (hr.mem (g * x))

/-- The Schreier voltage depends on the vertex only through its coset. -/
theorem schVolt_coset {A : Subgroup G} {rep : G → G} (hr : IsRightTransversal A rep) {a : G}
    (ha : a ∈ A) (g x : G) : schVolt rep (a * g) x = schVolt rep g x := by
  rw [schVolt, schVolt, hr.coset a ha, mul_assoc a g x, hr.coset a ha]

theorem schVolt_rep {A : Subgroup G} {rep : G → G} (hr : IsRightTransversal A rep) (g x : G) :
    schVolt rep (rep g) x = schVolt rep g x := by
  have h := schVolt_coset hr (hr.mem' g) g x
  rwa [inv_mul_cancel_right] at h

/-- The reversed edge carries the inverse voltage (signed counts). -/
theorem schVolt_inv (rep : G → G) (g x : G) :
    schVolt rep (g * x) x⁻¹ = (schVolt rep g x)⁻¹ := by
  simp only [schVolt, mul_inv_cancel_right]
  group

/-- **Telescoping of Schreier voltages along a walk.** -/
theorem walkProd_schVolt (rep : G → G) (t : ℕ → G) (x₀ : G) (n : ℕ) :
    walkProd (fun i => schVolt rep (x₀ * walkProd t i) (t i)) n =
      rep x₀ * walkProd t n * (rep (x₀ * walkProd t n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walkProd_succ, ih, walkProd_succ]
    simp only [schVolt]
    rw [← mul_assoc x₀]
    group

/-- **A closed walk with central product in `A` is the product of its Schreier voltages.** -/
theorem transfer_closed {A : Subgroup G} {rep : G → G} (hr : IsRightTransversal A rep)
    (t : ℕ → G) (x₀ : G) (n : ℕ) (hA : walkProd t n ∈ A)
    (hc : walkProd t n ∈ Subgroup.center G) :
    walkProd t n = walkProd (fun i => schVolt rep (x₀ * walkProd t i) (t i)) n := by
  rw [walkProd_schVolt, Subgroup.mem_center_iff.1 hc x₀, hr.coset _ hA x₀,
    Subgroup.mem_center_iff.1 hc (rep x₀), mul_inv_cancel_right]

open scoped IsMulCommutative

/-- The same law as a commutative product in `A`. -/
theorem transfer_prod {A : Subgroup G} [IsMulCommutative A] {rep : G → G}
    (hr : IsRightTransversal A rep) (t : ℕ → G) (x₀ : G) (n : ℕ) (hA : walkProd t n ∈ A)
    (hc : walkProd t n ∈ Subgroup.center G) :
    walkProd t n = ((∏ i ∈ Finset.range n,
      (⟨schVolt rep (x₀ * walkProd t i) (t i), schVolt_mem hr _ _⟩ : A) : A) : G) := by
  rw [transfer_closed hr t x₀ n hA hc]
  have key : ∀ (f : ℕ → A) (m : ℕ),
      walkProd (fun i => ((f i : A) : G)) m = ((∏ i ∈ Finset.range m, f i : A) : G) := by
    intro f m
    induction m with
    | zero => simp
    | succ m ih => rw [walkProd_succ, ih, Finset.prod_range_succ, Subgroup.coe_mul]
  exact key (fun i => ⟨schVolt rep (x₀ * walkProd t i) (t i), schVolt_mem hr _ _⟩) n

/-- **Law (T).** For a commutative subgroup `A` with a right transversal `rep`, the product of a
walk that closes in the centre inside `A` is the product, over the Schreier edges
`(rep (x₀ * walkProd t i), t i)` that the walk meets, of the Schreier voltage of the edge to the
power of its multiplicity. -/
theorem transfer_fiber [DecidableEq G] {A : Subgroup G} [IsMulCommutative A] {rep : G → G}
    (hr : IsRightTransversal A rep) (t : ℕ → G) (x₀ : G) (n : ℕ) (hA : walkProd t n ∈ A)
    (hc : walkProd t n ∈ Subgroup.center G) :
    walkProd t n = ((∏ e ∈ (Finset.range n).image (fun i => (rep (x₀ * walkProd t i), t i)),
      (⟨schVolt rep e.1 e.2, schVolt_mem hr _ _⟩ : A) ^
        ((Finset.range n).filter (fun i => (rep (x₀ * walkProd t i), t i) = e)).card : A) : G) := by
  rw [transfer_prod hr t x₀ n hA hc]
  congr 1
  rw [← Finset.prod_comp (fun e : G × G => (⟨schVolt rep e.1 e.2, schVolt_mem hr _ _⟩ : A))
    (fun i => (rep (x₀ * walkProd t i), t i))]
  refine Finset.prod_congr rfl (fun i _ => Subtype.ext ?_)
  exact (schVolt_rep hr _ _).symm

end Transfer

end CayleyPGroupTimesTwo
