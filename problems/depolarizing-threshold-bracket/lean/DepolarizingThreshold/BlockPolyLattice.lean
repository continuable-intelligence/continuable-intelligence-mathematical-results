import DepolarizingThreshold.DecomposableGenerating
import DepolarizingThreshold.BlockPolyListForm
import Mathlib.Combinatorics.Nullstellensatz

/-! The lattice law for the generating identity of block families.

A real function on the lattice ℕ^k whose forward differences of order d + 1 vanish
(LatticeDeg d) and which vanishes on the simplex of coordinate sum at most d vanishes on the
whole lattice (eq_zero_of_latticeDeg). Evaluations of polynomials of total degree at most d
are of this class (latticeDeg_eval). With the combinatorial Nullstellensatz on the grid
{0, …, m}^4 and the homogeneity of the identity in the five site coordinates, the generating
identity of decomposableWith_of_blocks at every real point follows from its values at the
points (v, 1) of the simplex of sum at most m (generating_of_simplex). The list form
blockPolyList of BlockPolyListForm evaluates blockPolyInt at integer points
(blockPolyInt_eq_list). -/

set_option autoImplicit false

namespace DepolarizingThreshold

open Finset MvPolynomial

section Lattice

variable {k : ℕ}

/-- The forward difference in direction i of a real function on the lattice ℕ^k. -/
def latticeDiff (i : Fin k) (f : (Fin k → ℕ) → ℝ) : (Fin k → ℕ) → ℝ :=
  fun v => f (v + Pi.single i 1) - f v

/-- The shift in direction i of a real function on the lattice ℕ^k. -/
def latticeShift (i : Fin k) (f : (Fin k → ℕ) → ℝ) : (Fin k → ℕ) → ℝ :=
  fun v => f (v + Pi.single i 1)

/-- Real functions on the lattice ℕ^k whose forward differences of order d + 1 vanish. -/
def LatticeDeg : ℕ → ((Fin k → ℕ) → ℝ) → Prop
  | 0, f => ∀ i, latticeDiff i f = 0
  | d + 1, f => ∀ i, LatticeDeg d (latticeDiff i f)

theorem latticeDeg_zero_iff (f : (Fin k → ℕ) → ℝ) :
    LatticeDeg 0 f ↔ ∀ i, latticeDiff i f = 0 := Iff.rfl

theorem latticeDeg_succ_iff (d : ℕ) (f : (Fin k → ℕ) → ℝ) :
    LatticeDeg (d + 1) f ↔ ∀ i, LatticeDeg d (latticeDiff i f) := Iff.rfl

theorem latticeDiff_zero (i : Fin k) : latticeDiff i (0 : (Fin k → ℕ) → ℝ) = 0 := by
  funext v; simp [latticeDiff]

theorem latticeDiff_add (i : Fin k) (f g : (Fin k → ℕ) → ℝ) :
    latticeDiff i (f + g) = latticeDiff i f + latticeDiff i g := by
  funext v; simp only [latticeDiff, Pi.add_apply]; ring

theorem latticeDiff_sub (i : Fin k) (f g : (Fin k → ℕ) → ℝ) :
    latticeDiff i (f - g) = latticeDiff i f - latticeDiff i g := by
  funext v; simp only [latticeDiff, Pi.sub_apply]; ring

theorem latticeDiff_const_mul (i : Fin k) (c : ℝ) (f : (Fin k → ℕ) → ℝ) :
    latticeDiff i (fun v => c * f v) = fun v => c * latticeDiff i f v := by
  funext v; simp only [latticeDiff]; ring

theorem latticeDiff_mul (i : Fin k) (f g : (Fin k → ℕ) → ℝ) :
    latticeDiff i (f * g) = latticeDiff i f * latticeShift i g + f * latticeDiff i g := by
  funext v; simp only [latticeDiff, latticeShift, Pi.add_apply, Pi.mul_apply]; ring

theorem latticeDiff_shift (i j : Fin k) (f : (Fin k → ℕ) → ℝ) :
    latticeDiff i (latticeShift j f) = latticeShift j (latticeDiff i f) := by
  funext v; simp only [latticeDiff, latticeShift]; rw [add_right_comm]

theorem latticeDeg_zero_fun : ∀ d, LatticeDeg d (0 : (Fin k → ℕ) → ℝ)
  | 0 => fun i => latticeDiff_zero i
  | d + 1 => fun i => by rw [latticeDiff_zero]; exact latticeDeg_zero_fun d

theorem latticeDeg_add : ∀ (d : ℕ) {f g : (Fin k → ℕ) → ℝ}, LatticeDeg d f → LatticeDeg d g →
    LatticeDeg d (f + g)
  | 0, f, g, hf, hg => fun i => by rw [latticeDiff_add, hf i, hg i, add_zero]
  | d + 1, f, g, hf, hg => fun i => by
      rw [latticeDiff_add]; exact latticeDeg_add d (hf i) (hg i)

theorem latticeDeg_sub : ∀ (d : ℕ) {f g : (Fin k → ℕ) → ℝ}, LatticeDeg d f → LatticeDeg d g →
    LatticeDeg d (f - g)
  | 0, f, g, hf, hg => fun i => by rw [latticeDiff_sub, hf i, hg i, sub_zero]
  | d + 1, f, g, hf, hg => fun i => by
      rw [latticeDiff_sub]; exact latticeDeg_sub d (hf i) (hg i)

theorem latticeDeg_const_mul : ∀ (d : ℕ) (c : ℝ) {f : (Fin k → ℕ) → ℝ}, LatticeDeg d f →
    LatticeDeg d (fun v => c * f v)
  | 0, c, f, hf => fun i => by
      rw [latticeDiff_const_mul, hf i]; funext v; simp
  | d + 1, c, f, hf => fun i => by
      rw [latticeDiff_const_mul]; exact latticeDeg_const_mul d c (hf i)

theorem latticeDeg_shift : ∀ (d : ℕ) (j : Fin k) {f : (Fin k → ℕ) → ℝ}, LatticeDeg d f →
    LatticeDeg d (latticeShift j f)
  | 0, j, f, hf => fun i => by
      rw [latticeDiff_shift, hf i]; funext v; simp [latticeShift]
  | d + 1, j, f, hf => fun i => by
      rw [latticeDiff_shift]; exact latticeDeg_shift d j (hf i)

theorem latticeDeg_succ_of : ∀ (d : ℕ) {f : (Fin k → ℕ) → ℝ}, LatticeDeg d f →
    LatticeDeg (d + 1) f
  | 0, f, hf => fun i j => by rw [hf i, latticeDiff_zero]
  | d + 1, f, hf => fun i => latticeDeg_succ_of d (hf i)

theorem latticeDeg_of_le {d e : ℕ} (hde : d ≤ e) {f : (Fin k → ℕ) → ℝ} (hf : LatticeDeg d f) :
    LatticeDeg e f := by
  induction hde with
  | refl => exact hf
  | step _ ih => exact latticeDeg_succ_of _ ih

theorem latticeDeg_const (c : ℝ) : LatticeDeg 0 (fun _ : Fin k → ℕ => c) := fun i => by
  funext v; simp [latticeDiff]

theorem latticeDeg_coord (j : Fin k) : LatticeDeg 1 (fun v : Fin k → ℕ => (v j : ℝ)) := fun i => by
  have h : latticeDiff i (fun v : Fin k → ℕ => (v j : ℝ)) =
      fun _ => ((Pi.single i 1 : Fin k → ℕ) j : ℝ) := by
    funext v; simp only [latticeDiff, Pi.add_apply, Nat.cast_add]; ring
  rw [h]; exact latticeDeg_const _

theorem latticeDeg_mul_aux : ∀ (n a b : ℕ) {f g : (Fin k → ℕ) → ℝ}, a + b = n → LatticeDeg a f →
    LatticeDeg b g → LatticeDeg n (f * g)
  | 0, a, b, f, g, hab, hf, hg => fun i => by
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      rw [latticeDiff_mul, hf i, hg i, zero_mul, mul_zero, add_zero]
  | n + 1, a, b, f, g, hab, hf, hg => fun i => by
      rw [latticeDiff_mul]
      refine latticeDeg_add n ?_ ?_
      · cases a with
        | zero => rw [hf i, zero_mul]; exact latticeDeg_zero_fun n
        | succ a => exact latticeDeg_mul_aux n a b (by omega) (hf i) (latticeDeg_shift b i hg)
      · cases b with
        | zero => rw [hg i, mul_zero]; exact latticeDeg_zero_fun n
        | succ b => exact latticeDeg_mul_aux n a b (by omega) hf (hg i)

theorem latticeDeg_mul {a b : ℕ} {f g : (Fin k → ℕ) → ℝ} (hf : LatticeDeg a f)
    (hg : LatticeDeg b g) : LatticeDeg (a + b) (f * g) :=
  latticeDeg_mul_aux (a + b) a b rfl hf hg

theorem latticeDeg_pow {a : ℕ} {f : (Fin k → ℕ) → ℝ} (hf : LatticeDeg a f) :
    ∀ r : ℕ, LatticeDeg (a * r) (f ^ r)
  | 0 => by
      rw [pow_zero, mul_zero]; exact latticeDeg_const 1
  | r + 1 => by
      rw [pow_succ, Nat.mul_succ]; exact latticeDeg_mul (latticeDeg_pow hf r) hf

theorem latticeDeg_sum {ι : Type*} (s : Finset ι) {d : ℕ} (F : ι → (Fin k → ℕ) → ℝ)
    (hF : ∀ j ∈ s, LatticeDeg d (F j)) : LatticeDeg d (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact latticeDeg_zero_fun d
  | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact latticeDeg_add d (hF j (Finset.mem_insert_self j s))
        (ih fun j' hj' => hF j' (Finset.mem_insert_of_mem hj'))

theorem latticeDeg_prod {ι : Type*} (s : Finset ι) (a : ι → ℕ) (F : ι → (Fin k → ℕ) → ℝ)
    (hF : ∀ j ∈ s, LatticeDeg (a j) (F j)) : LatticeDeg (∑ j ∈ s, a j) (∏ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact latticeDeg_const 1
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      exact latticeDeg_mul (hF j (Finset.mem_insert_self j s))
        (ih fun j' hj' => hF j' (Finset.mem_insert_of_mem hj'))

theorem lattice_eq_zero_of_diff {f : (Fin k → ℕ) → ℝ} (h : ∀ i, latticeDiff i f = 0) :
    ∀ v, f v = f 0 := by
  have key : ∀ n : ℕ, ∀ v : Fin k → ℕ, ∑ i, v i = n → f v = f 0 := by
    intro n
    induction n with
    | zero =>
        intro v hv
        have hv0 : v = 0 := by
          funext i
          exact (Finset.sum_eq_zero_iff.mp hv) i (Finset.mem_univ i)
        rw [hv0]
    | succ n ih =>
        intro v hv
        obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
          by_contra hcon
          have hz : ∀ j, v j = 0 := fun j => by
            by_contra hj
            exact hcon ⟨j, hj⟩
          simp [hz] at hv
        set w : Fin k → ℕ := Function.update v i (v i - 1) with hw
        have hvw : v = w + Pi.single i 1 := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hw]; omega
          · simp [hw, hj]
        have hsum : ∑ j, w j = n := by
          have h1 : ∑ j, v j = ∑ j, w j + 1 := by
            conv_lhs => rw [hvw]
            simp [Finset.sum_add_distrib]
          omega
        have hd := congrFun (h i) w
        simp only [latticeDiff, Pi.zero_apply] at hd
        rw [hvw, ← ih w hsum]
        linarith
  exact fun v => key _ v rfl

theorem eq_zero_of_latticeDeg : ∀ (d : ℕ) {f : (Fin k → ℕ) → ℝ}, LatticeDeg d f →
    (∀ v : Fin k → ℕ, ∑ i, v i ≤ d → f v = 0) → ∀ v, f v = 0
  | 0, f, hf, h0 => fun v => by
      rw [lattice_eq_zero_of_diff hf v]; exact h0 0 (by simp)
  | d + 1, f, hf, h0 => by
      have hd : ∀ i, latticeDiff i f = 0 := fun i => by
        funext v
        refine eq_zero_of_latticeDeg d (hf i) (fun w hw => ?_) v
        have h1 : ∑ j, (w + (Pi.single i 1 : Fin k → ℕ)) j = ∑ j, w j + 1 := by
          simp [Finset.sum_add_distrib]
        simp only [latticeDiff]
        rw [h0 _ (by omega), h0 _ (by omega), sub_zero]
      intro v
      rw [lattice_eq_zero_of_diff hd v]
      exact h0 0 (by simp)

theorem latticeDeg_eval {d : ℕ} (p : MvPolynomial (Fin k) ℝ) (hp : p.totalDegree ≤ d) :
    LatticeDeg d (fun v : Fin k → ℕ => eval (fun i => (v i : ℝ)) p) := by
  have h : (fun v : Fin k → ℕ => eval (fun i => (v i : ℝ)) p) =
      ∑ s ∈ p.support,
        fun v : Fin k → ℕ => p.coeff s * ∏ i, (fun w : Fin k → ℕ => (w i : ℝ) ^ s i) v := by
    funext v
    rw [eval_eq', Finset.sum_apply]
  rw [h]
  refine latticeDeg_sum _ _ fun s hs => ?_
  have hdeg : ∑ i, s i ≤ d := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    omega
  have hprod : LatticeDeg (∑ i, 1 * s i) (∏ i, fun w : Fin k → ℕ => (w i : ℝ) ^ s i) :=
    latticeDeg_prod univ (fun i => 1 * s i) _ fun i _ => by
      have := latticeDeg_pow (latticeDeg_coord i) (s i)
      convert this using 1
      funext w
      simp [Pi.pow_apply]
  have hprod' : LatticeDeg d (∏ i, fun w : Fin k → ℕ => (w i : ℝ) ^ s i) :=
    latticeDeg_of_le (by simpa using hdeg) hprod
  have := latticeDeg_const_mul d (p.coeff s) hprod'
  convert this using 2 with v
  simp [Finset.prod_apply]

end Lattice

section Defect

/-- The block polynomial over a commutative ring. -/
def blockPolyIn {A : Type*} [CommRing A] {B n : ℕ} (Z : Fin B → Fin n → Fin n → ℤ)
    (J R Q : Fin B → ℕ) (y : Fin 5 → A) : A :=
  ∑ b, (2 * (y 0 * y 3 - y 1 * y 2)) ^ J b * (9 * y 4) ^ Q b *
    ∑ a : Fin n, ∑ a' : Fin n, (Z b a a' : A) *
      (y 0 + ((a' : ℕ) : A) * y 1 + ((a : ℕ) : A) * y 2 +
        ((a : ℕ) : A) * ((a' : ℕ) : A) * y 3) ^ R b

theorem blockPoly_eq_blockPolyIn {B n : ℕ} (Z : Fin B → Fin n → Fin n → ℤ) (J R Q : Fin B → ℕ)
    (y : Fin 5 → ℝ) : blockPoly Z J R Q y = blockPolyIn Z J R Q y := rfl

theorem map_blockPolyIn {A A' : Type*} [CommRing A] [CommRing A'] (φ : A →+* A') {B n : ℕ}
    (Z : Fin B → Fin n → Fin n → ℤ) (J R Q : Fin B → ℕ) (y : Fin 5 → A) :
    φ (blockPolyIn Z J R Q y) = blockPolyIn Z J R Q (fun i => φ (y i)) := by
  simp [blockPolyIn, map_sum, map_mul, map_pow, map_sub, map_add, map_intCast, map_natCast,
    map_ofNat]

theorem map_blockPolyIn_alg {A A' : Type*} [CommRing A] [Algebra ℝ A] [CommRing A']
    [Algebra ℝ A'] (φ : A →ₐ[ℝ] A') {B n : ℕ} (Z : Fin B → Fin n → Fin n → ℤ)
    (J R Q : Fin B → ℕ) (y : Fin 5 → A) :
    φ (blockPolyIn Z J R Q y) = blockPolyIn Z J R Q (fun i => φ (y i)) :=
  map_blockPolyIn (φ : A →+* A') Z J R Q y

theorem blockPolyIn_smul {B n m : ℕ} (Z : Fin B → Fin n → Fin n → ℤ) (J R Q : Fin B → ℕ)
    (hm : ∀ b, 2 * J b + R b + Q b = m) (c : ℝ) (y : Fin 5 → ℝ) :
    blockPolyIn Z J R Q (fun i => c * y i) = c ^ m * blockPolyIn Z J R Q y := by
  simp only [blockPolyIn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun a' _ => ?_
  have h1 : 2 * (c * y 0 * (c * y 3) - c * y 1 * (c * y 2)) =
      c ^ 2 * (2 * (y 0 * y 3 - y 1 * y 2)) := by ring
  have h2 : 9 * (c * y 4) = c * (9 * y 4) := by ring
  have h3 : c * y 0 + ((a' : ℕ) : ℝ) * (c * y 1) + ((a : ℕ) : ℝ) * (c * y 2) +
      ((a : ℕ) : ℝ) * ((a' : ℕ) : ℝ) * (c * y 3) =
      c * (y 0 + ((a' : ℕ) : ℝ) * y 1 + ((a : ℕ) : ℝ) * y 2 +
        ((a : ℕ) : ℝ) * ((a' : ℕ) : ℝ) * y 3) := by ring
  rw [h1, h2, h3]
  simp only [mul_pow, ← pow_mul]
  rw [← hm b, pow_add, pow_add]
  ring

theorem totalDegree_intCast_le {σ : Type*} (z : ℤ) :
    ((z : MvPolynomial σ ℝ)).totalDegree ≤ 0 := by
  rw [← map_intCast (C : ℝ →+* MvPolynomial σ ℝ)]; exact (totalDegree_C _).le

theorem totalDegree_natCast_le {σ : Type*} (z : ℕ) :
    ((z : MvPolynomial σ ℝ)).totalDegree ≤ 0 := by
  rw [← map_natCast (C : ℝ →+* MvPolynomial σ ℝ)]; exact (totalDegree_C _).le

theorem totalDegree_ofNat_le {σ : Type*} (z : ℕ) [z.AtLeastTwo] :
    ((OfNat.ofNat z : MvPolynomial σ ℝ)).totalDegree ≤ 0 := by
  rw [← map_ofNat (C : ℝ →+* MvPolynomial σ ℝ)]; exact (totalDegree_C _).le

theorem totalDegree_mul_le' {σ : Type*} {p q : MvPolynomial σ ℝ} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) : (p * q).totalDegree ≤ a + b :=
  (totalDegree_mul p q).trans (add_le_add hp hq)

theorem totalDegree_add_le' {σ : Type*} {p q : MvPolynomial σ ℝ} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p + q).totalDegree ≤ a :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem totalDegree_sub_le' {σ : Type*} {p q : MvPolynomial σ ℝ} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p - q).totalDegree ≤ a :=
  (totalDegree_sub p q).trans (max_le hp hq)

theorem totalDegree_pow_le' {σ : Type*} {p : MvPolynomial σ ℝ} {a : ℕ}
    (hp : p.totalDegree ≤ a) (r : ℕ) : (p ^ r).totalDegree ≤ a * r :=
  (totalDegree_pow p r).trans (by rw [mul_comm a r]; exact Nat.mul_le_mul_left r hp)

theorem totalDegree_blockPolyIn {σ : Type*} {B n m : ℕ} (Z : Fin B → Fin n → Fin n → ℤ)
    (J R Q : Fin B → ℕ) (hm : ∀ b, 2 * J b + R b + Q b = m) (y : Fin 5 → MvPolynomial σ ℝ)
    (hy : ∀ i, (y i).totalDegree ≤ 1) : (blockPolyIn Z J R Q y).totalDegree ≤ m := by
  refine totalDegree_finsetSum_le fun b _ => ?_
  have hdet : (2 * (y 0 * y 3 - y 1 * y 2)).totalDegree ≤ 0 + 2 :=
    totalDegree_mul_le' (totalDegree_ofNat_le 2)
      (totalDegree_sub_le' (totalDegree_mul_le' (hy 0) (hy 3))
        (totalDegree_mul_le' (hy 1) (hy 2)))
  have hpro : (9 * y 4).totalDegree ≤ 0 + 1 :=
    totalDegree_mul_le' (totalDegree_ofNat_le 9) (hy 4)
  have hnode : (∑ a : Fin n, ∑ a' : Fin n, (Z b a a' : MvPolynomial σ ℝ) *
      (y 0 + ((a' : ℕ) : MvPolynomial σ ℝ) * y 1 + ((a : ℕ) : MvPolynomial σ ℝ) * y 2 +
        ((a : ℕ) : MvPolynomial σ ℝ) * ((a' : ℕ) : MvPolynomial σ ℝ) * y 3) ^ R b).totalDegree ≤
      0 + 1 * R b := by
    refine totalDegree_finsetSum_le fun a _ => totalDegree_finsetSum_le fun a' _ => ?_
    refine totalDegree_mul_le' (totalDegree_intCast_le _) (totalDegree_pow_le' ?_ _)
    have h1 : ∀ (u : ℕ) (i : Fin 5), (((u : ℕ) : MvPolynomial σ ℝ) * y i).totalDegree ≤ 1 :=
      fun u i => by simpa using totalDegree_mul_le' (totalDegree_natCast_le u) (hy i)
    have h2 : ((((a : ℕ) : MvPolynomial σ ℝ) * ((a' : ℕ) : MvPolynomial σ ℝ)) * y 3).totalDegree
        ≤ 1 := by
      simpa using totalDegree_mul_le' (totalDegree_mul_le' (totalDegree_natCast_le (a : ℕ))
        (totalDegree_natCast_le (a' : ℕ))) (hy 3)
    exact totalDegree_add_le' (totalDegree_add_le' (totalDegree_add_le' (hy 0) (h1 _ 1))
      (h1 _ 2)) h2
  calc _ ≤ (0 + 2) * J b + (0 + 1) * Q b + (0 + 1 * R b) :=
        totalDegree_mul_le' (totalDegree_mul_le' (totalDegree_pow_le' hdet _)
          (totalDegree_pow_le' hpro _)) hnode
    _ = m := by rw [← hm b]; ring

/-- The defect of the generating identity of a pair of block families over a commutative
ℝ-algebra. -/
noncomputable def generatingDefect {A : Type*} [CommRing A] [Algebra ℝ A] {B n : ℕ} (m : ℕ)
    (J R Q : Fin B → ℕ) (ZP ZQ : Fin B → Fin n → Fin n → ℤ) (s : ℝ) (y₁ y₂ y₃ : Fin 5 → ℝ)
    (x : Fin 5 → A) : A :=
  algebraMap ℝ A s * ((∑ c, algebraMap ℝ A (y₁ c) * x c) ^ m +
      (∑ c, algebraMap ℝ A (y₂ c) * x c) ^ m - 2 * (∑ c, algebraMap ℝ A (y₃ c) * x c) ^ m) -
    blockPolyIn ZP J R Q x - blockPolyIn ZQ J R Q (fun d => ∑ c, (gammaNine d c : A) * x c)

theorem generatingDefect_real {B n : ℕ} (m : ℕ) (J R Q : Fin B → ℕ)
    (ZP ZQ : Fin B → Fin n → Fin n → ℤ) (s : ℝ) (y₁ y₂ y₃ : Fin 5 → ℝ) (x : Fin 5 → ℝ) :
    generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ x =
      s * ((∑ c, y₁ c * x c) ^ m + (∑ c, y₂ c * x c) ^ m - 2 * (∑ c, y₃ c * x c) ^ m) -
        blockPoly ZP J R Q x - blockPoly ZQ J R Q (fun d => ∑ c, (gammaNine d c : ℝ) * x c) := by
  simp [generatingDefect, blockPoly_eq_blockPolyIn]

theorem map_generatingDefect {A A' : Type*} [CommRing A] [Algebra ℝ A] [CommRing A']
    [Algebra ℝ A'] (φ : A →ₐ[ℝ] A') {B n : ℕ} (m : ℕ) (J R Q : Fin B → ℕ)
    (ZP ZQ : Fin B → Fin n → Fin n → ℤ) (s : ℝ) (y₁ y₂ y₃ : Fin 5 → ℝ) (x : Fin 5 → A) :
    φ (generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ x) =
      generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ (fun i => φ (x i)) := by
  simp only [generatingDefect, map_sub, map_mul, map_add, map_pow, map_sum, AlgHom.commutes,
    map_ofNat, map_intCast, map_blockPolyIn_alg]

theorem totalDegree_generatingDefect {σ : Type*} {B n : ℕ} (m : ℕ) (J R Q : Fin B → ℕ)
    (hm : ∀ b, 2 * J b + R b + Q b = m) (ZP ZQ : Fin B → Fin n → Fin n → ℤ) (s : ℝ)
    (y₁ y₂ y₃ : Fin 5 → ℝ) (x : Fin 5 → MvPolynomial σ ℝ) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ x).totalDegree ≤ m := by
  have hlin : ∀ y : Fin 5 → ℝ, (∑ c, algebraMap ℝ (MvPolynomial σ ℝ) (y c) * x c).totalDegree ≤ 1 :=
    fun y => totalDegree_finsetSum_le fun c _ => by
      simpa using totalDegree_mul_le' (totalDegree_C (y c)).le (hx c)
  have hgam : ∀ d, (∑ c, (gammaNine d c : MvPolynomial σ ℝ) * x c).totalDegree ≤ 1 :=
    fun d => totalDegree_finsetSum_le fun c _ => by
      simpa using totalDegree_mul_le' (totalDegree_intCast_le (gammaNine d c)) (hx c)
  have ht : ((∑ c, algebraMap ℝ (MvPolynomial σ ℝ) (y₁ c) * x c) ^ m +
      (∑ c, algebraMap ℝ (MvPolynomial σ ℝ) (y₂ c) * x c) ^ m -
      2 * (∑ c, algebraMap ℝ (MvPolynomial σ ℝ) (y₃ c) * x c) ^ m).totalDegree ≤ m := by
    refine totalDegree_sub_le' (totalDegree_add_le' ?_ ?_) ?_
    · simpa using totalDegree_pow_le' (hlin y₁) m
    · simpa using totalDegree_pow_le' (hlin y₂) m
    · simpa using totalDegree_mul_le' (totalDegree_ofNat_le 2) (totalDegree_pow_le' (hlin y₃) m)
  refine totalDegree_sub_le' (totalDegree_sub_le' ?_ (totalDegree_blockPolyIn ZP J R Q hm x hx))
    (totalDegree_blockPolyIn ZQ J R Q hm _ hgam)
  simpa using totalDegree_mul_le' (totalDegree_C s).le ht

theorem generatingDefect_smul {B n : ℕ} (m : ℕ) (J R Q : Fin B → ℕ)
    (hm : ∀ b, 2 * J b + R b + Q b = m) (ZP ZQ : Fin B → Fin n → Fin n → ℤ) (s : ℝ)
    (y₁ y₂ y₃ : Fin 5 → ℝ) (c : ℝ) (x : Fin 5 → ℝ) :
    generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ (fun i => c * x i) =
      c ^ m * generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ x := by
  have hg : (fun d => ∑ e, (gammaNine d e : ℝ) * (c * x e)) =
      fun d => c * ∑ e, (gammaNine d e : ℝ) * x e := by
    funext d; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  have hl : ∀ y : Fin 5 → ℝ, ∑ e, y e * (c * x e) = c * ∑ e, y e * x e := fun y => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  simp only [generatingDefect, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hg, blockPolyIn_smul ZP J R Q hm, blockPolyIn_smul ZQ J R Q hm, hl, hl, hl]
  ring

end Defect

section Simplex

/-- The point (x, 1) of the chart of the last site coordinate. -/
def chartPoint {A : Type*} [One A] (x : Fin 4 → A) : Fin 5 → A := ![x 0, x 1, x 2, x 3, 1]

theorem generating_chart_eq_zero {B n : ℕ} (m : ℕ) (J R Q : Fin B → ℕ)
    (hm : ∀ b, 2 * J b + R b + Q b = m) (ZP ZQ : Fin B → Fin n → Fin n → ℤ) (s : ℝ)
    (y₁ y₂ y₃ : Fin 5 → ℝ)
    (h : ∀ v : Fin 4 → ℕ, ∑ i, v i ≤ m →
      generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ (chartPoint fun i => (v i : ℝ)) = 0)
    (x : Fin 4 → ℝ) : generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ (chartPoint x) = 0 := by
  set P : MvPolynomial (Fin 4) ℝ :=
    generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ (chartPoint fun i => X i) with hP
  have heval : ∀ x : Fin 4 → ℝ,
      eval x P = generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ (chartPoint x) := by
    intro x
    have hae : eval x P = aeval x P := by
      rw [aeval_eq_eval₂Hom, Algebra.algebraMap_self]; rfl
    rw [hae, hP, map_generatingDefect]
    congr 1
    funext i
    fin_cases i <;> simp [chartPoint]
  have hdeg : P.totalDegree ≤ m :=
    totalDegree_generatingDefect m J R Q hm ZP ZQ s y₁ y₂ y₃ _ fun i => by
      fin_cases i <;> simp [chartPoint, totalDegree_X]
  have hlat : ∀ v : Fin 4 → ℕ, eval (fun i => (v i : ℝ)) P = 0 :=
    eq_zero_of_latticeDeg m (latticeDeg_eval P hdeg) fun v hv => by
      rw [heval]; exact h v hv
  have hP0 : P = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset P
      (fun _ => (Finset.range (m + 1)).image fun j : ℕ => (j : ℝ)) (fun i => ?_) (fun x hx => ?_)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans hdeg)
    · choose v hv using fun i => Finset.mem_image.mp (hx i)
      have hxv : x = fun i => (v i : ℝ) := funext fun i => (hv i).2.symm
      rw [hxv]; exact hlat v
  rw [← heval, hP0, map_zero]

/-- The lattice law for the generating identity: its values at the points (v, 1) of the
simplex of coordinate sum at most m give it at every real point. -/
theorem generating_of_simplex {B n : ℕ} (m : ℕ) (J R Q : Fin B → ℕ)
    (hm : ∀ b, 2 * J b + R b + Q b = m) (ZP ZQ : Fin B → Fin n → Fin n → ℤ) (s : ℝ)
    (y₁ y₂ y₃ : Fin 5 → ℝ)
    (h : ∀ v : Fin 4 → ℕ, ∑ i, v i ≤ m →
      generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ (chartPoint fun i => (v i : ℝ)) = 0)
    (x : Fin 5 → ℝ) :
    s * ((∑ c, y₁ c * x c) ^ m + (∑ c, y₂ c * x c) ^ m - 2 * (∑ c, y₃ c * x c) ^ m) =
      blockPoly ZP J R Q x + blockPoly ZQ J R Q (fun d => ∑ c, (gammaNine d c : ℝ) * x c) := by
  have hchart := generating_chart_eq_zero m J R Q hm ZP ZQ s y₁ y₂ y₃ h
  have hne : ∀ x : Fin 5 → ℝ, x 4 ≠ 0 → generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ x = 0 := by
    intro x hx
    have hxe : x = fun i => x 4 * chartPoint (fun j : Fin 4 => (x 4)⁻¹ * x j.castSucc) i := by
      funext i
      fin_cases i <;> simp [chartPoint, ← mul_assoc, mul_inv_cancel₀ hx]
    rw [hxe, generatingDefect_smul m J R Q hm, hchart, mul_zero]
  have hcont : Continuous fun x : Fin 5 → ℝ => generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ x := by
    unfold generatingDefect blockPolyIn
    fun_prop
  have hall : ∀ x : Fin 5 → ℝ, generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ x = 0 := by
    intro x
    by_cases hx : x 4 = 0
    · let g : ℝ → ℝ := fun t =>
        generatingDefect m J R Q ZP ZQ s y₁ y₂ y₃ (x + t • (Pi.single 4 1 : Fin 5 → ℝ))
      have hg : Continuous g := hcont.comp (by fun_prop)
      have hEq : g = fun _ => 0 :=
        Continuous.ext_on (dense_compl_singleton 0) hg continuous_const fun t ht =>
          hne _ (by simpa [hx] using ht)
      have h0 := congrFun hEq 0
      simpa [g] using h0
    · exact hne x hx
  have hx := hall x
  rw [generatingDefect_real] at hx
  linarith

end Simplex

section Lists

theorem sum_getD_eq_indexSum {α : Type*} (f : ℕ → α → ℤ) (d : α) (hf : ∀ j, f j d = 0) :
    ∀ (n : ℕ) (l : List α) (k : ℕ), l.length ≤ n →
      ∑ a : Fin n, f (k + a) (l.getD a d) = indexSum f k l
  | 0, [], k, _ => by simp [indexSum]
  | 0, x :: xs, k, h => absurd h (by simp)
  | n + 1, [], k, _ => by simp [indexSum, hf]
  | n + 1, x :: xs, k, h => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
        indexSum]
      rw [← sum_getD_eq_indexSum f d hf n xs (k + 1) (by simpa using h)]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [show k + (↑a + 1) = k + 1 + ↑a by omega]

theorem length_getD_le {α : Type*} {n : ℕ} (l : List (List α)) (hl : ∀ x ∈ l, x.length ≤ n)
    (a : ℕ) : (l.getD a []).length ≤ n := by
  rcases lt_or_ge a l.length with ha | ha
  · rw [List.getD_eq_getElem _ _ ha]; exact hl _ (List.getElem_mem ha)
  · rw [List.getD_eq_default _ _ ha]; simp

theorem nodeSum_eq_nodeSumInt {n : ℕ} (rows : List (List ℤ)) (hr : rows.length ≤ n)
    (hrow : ∀ row ∈ rows, row.length ≤ n) (y0 y1 y2 y3 : ℤ) (r : ℕ) :
    ∑ a : Fin n, ∑ a' : Fin n, tableOfRows rows a a' * (y0 + ((a' : ℕ) : ℤ) * y1 +
      ((a : ℕ) : ℤ) * y2 + ((a : ℕ) : ℤ) * ((a' : ℕ) : ℤ) * y3) ^ r =
      nodeSumInt y0 y1 y2 y3 r rows := by
  have hin : ∀ (a : ℕ) (row : List ℤ), row.length ≤ n →
      ∑ a' : Fin n, row.getD a' 0 * (y0 + ((a' : ℕ) : ℤ) * y1 + (a : ℤ) * y2 +
        (a : ℤ) * ((a' : ℕ) : ℤ) * y3) ^ r =
      indexSum (fun a' z => z * (y0 + (a' : ℤ) * y1 + (a : ℤ) * y2 +
        (a : ℤ) * (a' : ℤ) * y3) ^ r) 0 row := by
    intro a row hrow'
    have := sum_getD_eq_indexSum (fun a' z => z * (y0 + (a' : ℤ) * y1 + (a : ℤ) * y2 +
      (a : ℤ) * (a' : ℤ) * y3) ^ r) 0 (fun j => zero_mul _) n row 0 hrow'
    simpa using this
  have hout := sum_getD_eq_indexSum (fun a row => indexSum (fun a' z => z *
    (y0 + (a' : ℤ) * y1 + (a : ℤ) * y2 + (a : ℤ) * (a' : ℤ) * y3) ^ r) 0 row) []
    (fun j => rfl) n rows 0 hr
  simp only [zero_add] at hout
  unfold nodeSumInt
  rw [← hout]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact hin a _ (length_getD_le rows hrow a)

theorem blockPolyInt_eq_list_aux {n : ℕ} (y : Fin 5 → ℤ) :
    ∀ (B : ℕ) (sh : List (ℕ × ℕ × ℕ)) (rs : List (List (List ℤ))), sh.length = rs.length →
      rs.length ≤ B → (∀ rows ∈ rs, rows.length ≤ n ∧ ∀ row ∈ rows, row.length ≤ n) →
      blockPolyInt (tablesOfRows (B := B) (n := n) rs) (shapeSinglets sh) (shapeNodes sh)
        (shapeProjectors sh) y = blockPolyList (y 0) (y 1) (y 2) (y 3) (y 4) sh rs
  | 0, sh, rs, hl, hB, _ => by
      have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrs
      have hsh : sh = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst hsh
      simp [blockPolyInt, blockPolyList]
  | B + 1, sh, [], hl, _, _ => by
      have hsh : sh = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst hsh
      simp [blockPolyInt, blockPolyList, tablesOfRows, tableOfRows]
  | B + 1, [], rows :: rs, hl, _, _ => by simp at hl
  | B + 1, (j, r, q) :: sh, rows :: rs, hl, hB, hrows => by
      have ih := blockPolyInt_eq_list_aux y B sh rs (by simpa using hl) (by simpa using hB)
        (fun x hx => hrows x (List.mem_cons_of_mem _ hx))
      unfold blockPolyInt at ih ⊢
      rw [Fin.sum_univ_succ]
      simp only [blockPolyList]
      rw [← ih]
      congr 1
      · simp only [shapeSinglets, shapeNodes, shapeProjectors, tablesOfRows, Fin.val_zero,
          List.getD_cons_zero]
        congr 1
        exact nodeSum_eq_nodeSumInt rows (hrows rows List.mem_cons_self).1
          (hrows rows List.mem_cons_self).2 _ _ _ _ _

theorem blockPolyInt_eq_list {B n : ℕ} (sh : List (ℕ × ℕ × ℕ)) (rs : List (List (List ℤ)))
    (hl : sh.length = rs.length) (hB : rs.length ≤ B)
    (hrows : ∀ rows ∈ rs, rows.length ≤ n ∧ ∀ row ∈ rows, row.length ≤ n) (y : Fin 5 → ℤ) :
    blockPolyInt (tablesOfRows (B := B) (n := n) rs) (shapeSinglets sh) (shapeNodes sh)
      (shapeProjectors sh) y = blockPolyList (y 0) (y 1) (y 2) (y 3) (y 4) sh rs :=
  blockPolyInt_eq_list_aux y B sh rs hl hB hrows

end Lists

end DepolarizingThreshold
