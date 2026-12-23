import CayleyPGroupTimesTwo.Transfer
import CayleyPGroupTimesTwo.Parity

set_option autoImplicit false

/-!
# The control object of obstruction: the wreath group `W_p = C_p ≀ C_p` and its zigzag value

`W_p` is the set of
pairs `(v, k)`, `v: ZMod p → ZMod p` (lamps), `k: ZMod p` (cursor), with
`(v, k) (w, l) = (v + w (· - k), k + l)`; `y = (e₀, 0)`, `z = (0, 1)`; the all-equal lamps
`constLamp a` are central.

* Law (T) on `W_p` (`Transfer.lean`): the base `A = {(v, 0)}` is a commutative subgroup, `levelRep
  (v, k) = (0, k)` is a right transversal of it (the Schreier graph has the `p` levels as
  vertices), and the Schreier voltages are `schVolt levelRep g y = (e_{pos g}, 0)`,
  `schVolt levelRep g z = 1`, `schVolt levelRep g (y z) = (e_{pos g}, 0)`: the voltage of a closed
  walk is the vector of signed counts of `y`-content edges per level (level count).
* `yzy_pow`: `(y z y)^p = constLamp 2` for every prime `p` (the base part of `y z y` is
  `e₀ + e₁`, and its `p` shifts sum to `2 · 𝟙`).
* **`wreath_zigzag_value`**: on `W_p × ℤ₂` the orbit ladder with crossing label `X = (y z, ζ)` and
  base
  label `(y, 1)⁻¹` over `2p` cases has value `walkProd (fun _ => * ((y, 1)⁻¹)⁻¹) (2p) =
  (constLamp 4, 1)`, central, and `≠ 1` for every prime `p ≥ 5` (`wreath_zigzag_value_ne_one`).

The statements are uniform in the prime `p`; no instance is checked by evaluation.
-/

namespace CayleyPGroupTimesTwo

/-- The wreath group `C_p ≀ C_p`: lamps `ZMod p → ZMod p` and a cursor in `ZMod p`. -/
@[ext] structure Wreath (p : ℕ) where
  /-- The lamp configuration. -/
  lamp : ZMod p → ZMod p
  /-- The cursor. -/
  pos : ZMod p

namespace Wreath

variable {p : ℕ}

/-- The shift of a lamp configuration by `k`. -/
def shift (k : ZMod p) (w : ZMod p → ZMod p) : ZMod p → ZMod p := fun i => w (i - k)

@[simp] theorem shift_apply (k : ZMod p) (w : ZMod p → ZMod p) (i : ZMod p) :
    shift k w i = w (i - k) := rfl

instance : Mul (Wreath p) := ⟨fun a b => ⟨a.lamp + shift a.pos b.lamp, a.pos + b.pos⟩⟩
instance : One (Wreath p) := ⟨⟨0, 0⟩⟩
instance : Inv (Wreath p) := ⟨fun a => ⟨-(shift (-a.pos) a.lamp), -a.pos⟩⟩

@[simp] theorem lamp_mul (a b : Wreath p) : (a * b).lamp = a.lamp + shift a.pos b.lamp := rfl
@[simp] theorem pos_mul (a b : Wreath p) : (a * b).pos = a.pos + b.pos := rfl
@[simp] theorem lamp_one : (1 : Wreath p).lamp = 0 := rfl
@[simp] theorem pos_one : (1 : Wreath p).pos = 0 := rfl
@[simp] theorem lamp_inv (a : Wreath p) : a⁻¹.lamp = -(shift (-a.pos) a.lamp) := rfl
@[simp] theorem pos_inv (a : Wreath p) : a⁻¹.pos = -a.pos := rfl

instance : Group (Wreath p) := Group.ofLeftAxioms
  (fun a b c => by
    ext i
    · simp [sub_sub, add_assoc]
    · simp [add_assoc])
  (fun a => by ext i <;> simp)
  (fun a => by ext i <;> simp)

/-- The lamp at the origin. -/
def y : Wreath p := ⟨Pi.single 0 1, 0⟩

/-- The cursor step. -/
def z : Wreath p := ⟨0, 1⟩

/-- All lamps equal to `a`, cursor at `0`. -/
def constLamp (a : ZMod p) : Wreath p := ⟨fun _ => a, 0⟩

theorem constLamp_mul (a b : ZMod p) : constLamp a * constLamp b = constLamp (a + b) := by
  ext i <;> simp [constLamp]

theorem constLamp_mem_center (a : ZMod p) : constLamp a ∈ Subgroup.center (Wreath p) := by
  rw [Subgroup.mem_center_iff]
  intro g
  ext i <;> simp [constLamp, add_comm]

theorem constLamp_ne_one {a : ZMod p} (ha : a ≠ 0) : constLamp a ≠ 1 := by
  intro h
  apply ha
  have h0 := congrArg (fun g : Wreath p => g.lamp 0) h
  simpa [constLamp] using h0

/-! ### Law (T) on `W_p`: the level count -/

/-- The base subgroup `{(v, 0)}`. -/
def base : Subgroup (Wreath p) where
  carrier := {g | g.pos = 0}
  mul_mem' := by
    intro a b ha hb
    change a.pos = 0 at ha
    change b.pos = 0 at hb
    change (a * b).pos = 0
    simp [ha, hb]
  one_mem' := rfl
  inv_mem' := by
    intro a ha
    change a.pos = 0 at ha
    change (a⁻¹).pos = 0
    simp [ha]

instance : IsMulCommutative (base (p := p)) := by
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  have ha : a.1.pos = 0 := a.2
  have hb : b.1.pos = 0 := b.2
  ext i
  · simp [ha, hb, add_comm]
  · simp [ha, hb]

/-- The level of a vertex as its representative `(0, k)`. -/
def levelRep (g : Wreath p) : Wreath p := ⟨0, g.pos⟩

theorem isRightTransversal_levelRep : IsRightTransversal (base (p := p)) levelRep where
  mem g := by
    change (g * (levelRep g)⁻¹).pos = 0
    simp [levelRep]
  coset a ha g := by
    have ha' : a.pos = 0 := ha
    ext i <;> simp [levelRep, ha']

theorem schVolt_levelRep_y (g : Wreath p) :
    schVolt levelRep g y = ⟨shift g.pos (Pi.single 0 1), 0⟩ := by
  ext i <;> simp [schVolt, levelRep, y]

theorem schVolt_levelRep_z (g : Wreath p) : schVolt levelRep g z = 1 := by
  ext i <;> simp [schVolt, levelRep, z]

theorem schVolt_levelRep_yz (g : Wreath p) :
    schVolt levelRep g (y * z) = ⟨shift g.pos (Pi.single 0 1), 0⟩ := by
  ext i <;> simp [schVolt, levelRep, y, z]

/-! ### The zigzag value -/

theorem yzy_eq : (y * z * y : Wreath p) = ⟨Pi.single 0 1 + shift 1 (Pi.single 0 1), 1⟩ := by
  ext i <;> simp [y, z]

theorem pow_cursor_one (u : ZMod p → ZMod p) (n : ℕ) :
    (⟨u, 1⟩ : Wreath p) ^ n = ⟨∑ k ∈ Finset.range n, shift (k : ZMod p) u, n⟩ := by
  induction n with
  | zero => ext i <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i <;> simp [Finset.sum_range_succ]

theorem sum_range_cast [NeZero p] {M : Type} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ k ∈ Finset.range p, f (k : ZMod p) = ∑ x : ZMod p, f x := by
  have himg : (Finset.range p).image (fun k : ℕ => (k : ZMod p)) = Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    exact ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
  rw [← himg, Finset.sum_image]
  intro a ha b hb hab
  have ha' : a < p := by simpa using ha
  have hb' : b < p := by simpa using hb
  have h := congrArg ZMod.val hab
  simp only at h
  rwa [ZMod.val_cast_of_lt ha', ZMod.val_cast_of_lt hb'] at h

theorem sum_single_sub [NeZero p] (i : ZMod p) :
    ∑ x : ZMod p, (Pi.single (0 : ZMod p) (1 : ZMod p) : ZMod p → ZMod p) (i - x) = 1 := by
  have h := Equiv.sum_comp (Equiv.subLeft i)
    (fun x : ZMod p => (Pi.single (0 : ZMod p) (1 : ZMod p) : ZMod p → ZMod p) x)
  simp only [Equiv.subLeft_apply] at h
  rw [h]
  simp

theorem yzy_pow [hp : Fact p.Prime] : (y * z * y : Wreath p) ^ p = constLamp 2 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [yzy_eq, pow_cursor_one]
  ext i
  · simp only [Finset.sum_apply, shift_apply, Pi.add_apply, constLamp]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ k ∈ Finset.range p,
        (Pi.single (0 : ZMod p) (1 : ZMod p) : ZMod p → ZMod p) (i - (k : ZMod p)) =
        ∑ x : ZMod p, (Pi.single (0 : ZMod p) (1 : ZMod p) : ZMod p → ZMod p) (i - x) :=
      sum_range_cast (fun x => (Pi.single (0 : ZMod p) (1 : ZMod p) : ZMod p → ZMod p) (i - x))
    have h2 : ∑ k ∈ Finset.range p,
        (Pi.single (0 : ZMod p) (1 : ZMod p) : ZMod p → ZMod p) (i - (k : ZMod p) - 1) =
        ∑ x : ZMod p, (Pi.single (0 : ZMod p) (1 : ZMod p) : ZMod p → ZMod p) (i - 1 - x) := by
      rw [sum_range_cast (fun x => (Pi.single (0 : ZMod p) (1 : ZMod p) : ZMod p → ZMod p)
        (i - x - 1))]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [sub_right_comm]
    rw [h1, h2, sum_single_sub, sum_single_sub]
    norm_num
  · simp [constLamp]

end Wreath

open Wreath in
/-- **The zigzag value.** On `W_p × ℤ₂`, crossing label `X = (y z, ζ)`, base label
`(y, 1)⁻¹`, `2p` ladder steps: the orbit ladder value is `(constLamp 4, 1)`. -/
theorem wreath_zigzag_value {p : ℕ} [Fact p.Prime] :
    walkProd (fun _ => ((y * z, zeta) : Wreath p × C2) * (((y, 1) : Wreath p × C2)⁻¹)⁻¹) (2 * p) =
      (constLamp 4, 1) := by
  rw [walkProd_const, inv_inv, Prod.mk_mul_mk, mul_one, mul_comm 2 p, pow_mul, Prod.pow_mk,
    Prod.pow_mk, yzy_pow, pow_two, constLamp_mul, ← pow_mul, mul_comm p 2, pow_mul, pow_two,
    zeta_mul_zeta, one_pow]
  norm_num

open Wreath in
/-- The zigzag value is central and `≠ 1` for every prime `p ≥ 5`. -/
theorem wreath_zigzag_value_ne_one {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    ((constLamp 4, 1) : Wreath p × C2) ∈ Subgroup.center (Wreath p × C2) ∧
      ((constLamp 4, 1) : Wreath p × C2) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [Subgroup.mem_center_iff]
    intro g
    have h := Subgroup.mem_center_iff.1 (constLamp_mem_center (4 : ZMod p)) g.1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul]
      exact h
    · simp
  · intro h
    have h4 : (4 : ZMod p) ≠ 0 := by
      intro h0
      have h0' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
      rw [ZMod.natCast_eq_zero_iff] at h0'
      have := Nat.le_of_dvd (by norm_num) h0'
      omega
    exact constLamp_ne_one h4 (congrArg Prod.fst h)

end CayleyPGroupTimesTwo
