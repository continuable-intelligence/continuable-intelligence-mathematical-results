import DepolarizingThreshold.SoftNest

/-! Soft concatenation, second step: the
bit-flip code decoded with the flags of its three inputs. The decoder reads the flags `f` and the
syndrome `s`, corrects the pattern `x_s` or its complement (bit `t f s`), and writes a new flag
`g f s` next to the decoded qubit. It is trace preserving for every rule `(t, g)`, and its kernel
over three uses of a flagged channel is a sum over `(f, s)` of products of the flag-diagonal
entries of the input kernel; the output is flag-diagonal. -/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

/-- In `Fin 2`, `x + y = z ↔ x = z + y` (`decide` on this one fixed table of `8` cases). -/
theorem fin2_add_eq_iff : ∀ x y z : Fin 2, (x + y = z ↔ x = z + y) := by
  decide

theorem fin2_add_self (x : Fin 2) : x + x = 0 := by
  fin_cases x <;> rfl

/-- Each flagged string of three sites is `(c + x_s(i), f i)_i` for exactly one flag string, one
syndrome and one bit. -/
theorem softBitFlip_iff {F : Type*} (u : Fin 3 → Fin 2 × F) (f : Fin 3 → F) (s : Fin 4)
    (c : Fin 2) :
    (u = fun i => (c + bitFlipPattern s i, f i)) ↔
      (f = (fun i => (u i).2) ∧ s = bitFlipSyndrome (fun i => (u i).1) ∧
        c = bitFlipMajority (fun i => (u i).1)) := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2⟩ := (bitFlip_iff (fun i => c + bitFlipPattern s i) s c).mp rfl
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    funext i
    exact Prod.ext (congrFun (bitFlip_self fun i => (u i).1) i) rfl

section Soft

variable {F G : Type*} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]

/-- The soft bit-flip decoder of the rule `(t, g)`: the Kraus operator of the flags `f` and the
syndrome `s` sends `|c + t f s + x_s(i), f i⟩_i` to `|c, g f s⟩`. -/
def softBitFlipDecoder (t : (Fin 3 → F) → Fin 4 → Fin 2) (g : (Fin 3 → F) → Fin 4 → G) :
    (Fin 3 → F) × Fin 4 → Matrix (Fin 2 × G) (Fin 3 → Fin 2 × F) ℂ :=
  fun k => of fun o u =>
    if u = (fun i => (o.1 + t k.1 k.2 + bitFlipPattern k.2 i, k.1 i)) ∧ o.2 = g k.1 k.2 then 1
    else 0

theorem softBitFlipDecoder_isTracePreserving (t : (Fin 3 → F) → Fin 4 → Fin 2)
    (g : (Fin 3 → F) → Fin 4 → G) : IsTracePreserving (softBitFlipDecoder t g) := by
  rw [IsTracePreserving]
  ext u u'
  rw [Matrix.sum_apply]
  simp only [mul_apply, conjTranspose_apply, softBitFlipDecoder, of_apply, one_apply]
  set f0 : Fin 3 → F := fun i => (u i).2
  set s0 : Fin 4 := bitFlipSyndrome fun i => (u i).1
  have key : ∀ (k : (Fin 3 → F) × Fin 4) (o : Fin 2 × G),
      (u = (fun i => (o.1 + t k.1 k.2 + bitFlipPattern k.2 i, k.1 i)) ∧ o.2 = g k.1 k.2) ↔
        (k = (f0, s0) ∧ o = (bitFlipMajority (fun i => (u i).1) + t f0 s0, g f0 s0)) := by
    rintro ⟨f, s⟩ ⟨c, h⟩
    simp only [Prod.mk.injEq]
    rw [softBitFlip_iff]
    constructor
    · rintro ⟨⟨rfl, rfl, hc⟩, rfl⟩
      exact ⟨⟨rfl, rfl⟩, (fin2_add_eq_iff _ _ _).mp hc, rfl⟩
    · rintro ⟨⟨rfl, rfl⟩, hc, rfl⟩
      exact ⟨⟨rfl, rfl, (fin2_add_eq_iff _ _ _).mpr hc⟩, rfl⟩
  simp only [key]
  rw [Finset.sum_eq_single (f0, s0) (fun k _ hk => by simp [hk]) (by simp)]
  rw [Finset.sum_eq_single (bitFlipMajority (fun i => (u i).1) + t f0 s0, g f0 s0)
    (fun o _ ho => by simp [ho]) (by simp)]
  have hP := (softBitFlip_iff u f0 s0 (bitFlipMajority (fun i => (u i).1) + t f0 s0 + t f0 s0)).mpr
    ⟨rfl, rfl, by rw [add_assoc, fin2_add_self, add_zero]⟩
  simp only [← hP, and_true]
  by_cases hu : u = u'
  · subst hu
    simp
  · simp [hu, Ne.symm hu]

omit [Fintype G] in
/-- The kernel of the soft bit-flip code over three uses of a flagged channel `K`: a sum over the
flags `f` and syndromes `s` with `g f s` equal to both output flags of products of the
flag-diagonal entries of the kernel of `K` at the corrected outputs; for two different output flags
every term vanishes. -/
theorem heisKernel_softBitFlip {ν : Type*} [Fintype ν] (K : ν → Matrix (Fin 2 × F) (Fin 2) ℂ)
    (t : (Fin 3 → F) → Fin 4 → Fin 2) (g : (Fin 3 → F) → Fin 4 → G) (o o' : Fin 2 × G)
    (a a' : Fin 2) :
    heisKernel (comp (softBitFlipDecoder t g) (comp (krausPow K 3) bitFlipEncoder)) o o' a a' =
      ∑ k : (Fin 3 → F) × Fin 4, if o.2 = g k.1 k.2 ∧ o'.2 = g k.1 k.2 then
        ∏ i : Fin 3, heisKernel K (o.1 + t k.1 k.2 + bitFlipPattern k.2 i, k.1 i)
          (o'.1 + t k.1 k.2 + bitFlipPattern k.2 i, k.1 i) a a' else 0 := by
  have hentry : ∀ (k : ((Fin 3 → F) × Fin 4) × (Fin 3 → ν) × Fin 1) (c : Fin 2 × G) (d : Fin 2),
      comp (softBitFlipDecoder t g) (comp (krausPow K 3) bitFlipEncoder) k c d =
        if c.2 = g k.1.1 k.1.2 then
          ∏ i, K (k.2.1 i) (c.1 + t k.1.1 k.1.2 + bitFlipPattern k.1.2 i, k.1.1 i) d else 0 := by
    rintro ⟨⟨f, s⟩, r, u⟩ ⟨c, h⟩ d
    by_cases hh : h = g f s
    · simp [comp, softBitFlipDecoder, bitFlipEncoder, krausPow, mul_apply, hh]
    · simp [comp, softBitFlipDecoder, bitFlipEncoder, krausPow, mul_apply, hh]
  simp only [heisKernel, hentry, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : o.2 = g f s <;> by_cases h2 : o'.2 = g f s
  · simp only [h1, h2, if_true, and_self, star_prod, ← Finset.prod_mul_distrib]
    rw [Fintype.prod_sum]
  all_goals simp [h1, h2]

end Soft

end DepolarizingThreshold
