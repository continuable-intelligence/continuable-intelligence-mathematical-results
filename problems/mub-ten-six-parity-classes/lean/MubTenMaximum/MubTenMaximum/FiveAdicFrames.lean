import Mathlib

/-!
# Four frames modulo `ϖ²` at a ramified place over `5`

Let `K ⊂ ℂ` be a number field with `conj K = K`, and `Q` a prime of `K` over `5` with
`conj Q = Q`, ramification index `2` over `5`, residue field `𝔽₅`, and a uniformiser `ϖ` with
`conj ϖ = -ϖ` (for `K = ℚ(√-15)`: `ϖ = √-15`). Then `O_Q / Q² ≅ 𝔽₅[ε]/(ε²)` with `ϖ ↦ ε`, and
conjugation acts as `ε ↦ -ε`. Let `F₀ = 1, F₁, F₂, F₃` be four mutually unbiased bases of `ℂ^10`
(orthonormal frames, columns the vectors) whose transition matrices `G_ab = F_aᴴ F_b` have entries
in `K`. Every entry `g` of `G_ab` (`a ≠ b`) has `g * conj g = 1/10`, so `T_ab = ϖ G_ab` has unit
entries at `Q` whose residues square to `3/2 = 4` in `𝔽₅`, i.e. are `±2`. The Gram identities
`T_abᴴ T_ac = -ϖ T_bc` (`b ≠ c`) and `T_abᴴ T_ab = 15 • 1` read modulo `Q²` give, with
`T_ab ≡ 2 A_ab + ε B_ab`, the order-`1` and order-`ε` identities collected in `FrameResidues`.

Main result: `FrameResidues.false`, in unfolded form `no_four_frames_mod_five`: no such residue
data exist. The proof is a law, one argument for all data:

1. (`par_trichotomy`, the lift of signs) two sign columns of length `10` with zero product over
   `ZMod 5` are parallel or balanced; three pairwise balanced sign vectors would give
   `∑ (1 + x_i)(1 + y_i) = 10` with every term in `{0, 4}`, so `4 ∣ 10`.
2. (`split_entry`) for columns `s • v`, `t • w` the order-`ε` entry is
   `s t (t ⟪v, β'⟫ - s ⟪w, β⟫)`.
3. (`no_sign_triangle`) no three elements of `ZMod 5` differ pairwise by `±1`.
4. In each reference frame, no class is shared by the three other frames (`no_common_class`), no
   frame has two classes (`no_split_class`, `single_class`), and a shared class moves to the
   reference of either frame that shares it (`transfer`); on `Fin 4` these three facts are
   incompatible (`fin4_cover_exclusion_transfer`).
-/

namespace MubTenMaximum

namespace FiveAdic

open Matrix Finset

/-- A sign of `ZMod 5`: `1` or `-1`. -/
def IsSign (x : ZMod 5) : Prop := x = 1 ∨ x = -1

theorem IsSign.mul {x y : ZMod 5} (hx : IsSign x) (hy : IsSign y) : IsSign (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [IsSign]

theorem IsSign.neg {x : ZMod 5} (hx : IsSign x) : IsSign (-x) := by
  rcases hx with rfl | rfl <;> simp [IsSign]

theorem IsSign.mul_self {x : ZMod 5} (hx : IsSign x) : x * x = 1 := by
  rcases hx with rfl | rfl <;> simp

/-- No three elements of `ZMod 5` differ pairwise by a sign: two steps of `±1` give `0` or
`±2`, never `±1`. The eight sign cases are closed by `decide` on fixed equalities of `ZMod 5`. -/
theorem no_sign_triangle (x y z : ZMod 5) (h₁ : IsSign (y - x)) (h₂ : IsSign (z - x))
    (h₃ : IsSign (z - y)) : False := by
  have hz : z - x = (z - y) + (y - x) := by ring
  rw [hz] at h₂
  unfold IsSign at h₁ h₂ h₃
  rcases h₁ with h₁ | h₁ <;> rcases h₃ with h₃ | h₃ <;> rw [h₁, h₃] at h₂ <;> revert h₂ <;>
    decide

/-- A sign vector of length `10` over `ℤ` with sum divisible by `5` is constant or balanced. -/
theorem sign_sum_cases (Z : Fin 10 → ℤ) (hZ : ∀ r, Z r = 1 ∨ Z r = -1)
    (h5 : (5 : ℤ) ∣ ∑ r, Z r) : (∀ r, Z r = 1) ∨ (∀ r, Z r = -1) ∨ ∑ r, Z r = 0 := by
  have hp : ∀ r, 0 ≤ 1 + Z r := fun r => by rcases hZ r with h | h <;> rw [h] <;> norm_num
  have hm : ∀ r, 0 ≤ 1 - Z r := fun r => by rcases hZ r with h | h <;> rw [h] <;> norm_num
  have he : ∀ r, (2 : ℤ) ∣ 1 + Z r := fun r => by rcases hZ r with h | h <;> rw [h] <;> norm_num
  have sp : ∑ r, (1 + Z r) = 10 + ∑ r, Z r := by rw [Finset.sum_add_distrib]; simp
  have sm : ∑ r, (1 - Z r) = 10 - ∑ r, Z r := by rw [Finset.sum_sub_distrib]; simp
  have np : 0 ≤ ∑ r, (1 + Z r) := Finset.sum_nonneg fun r _ => hp r
  have nm : 0 ≤ ∑ r, (1 - Z r) := Finset.sum_nonneg fun r _ => hm r
  have ev : (2 : ℤ) ∣ ∑ r, (1 + Z r) := Finset.dvd_sum fun r _ => he r
  rw [sp] at np ev
  rw [sm] at nm
  have key : ∑ r, Z r = 10 ∨ ∑ r, Z r = -10 ∨ ∑ r, Z r = 0 := by omega
  rcases key with h | h | h
  · left
    have h0 : ∑ r, (1 - Z r) = 0 := by rw [sm, h]; norm_num
    intro r
    have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hm r).1 h0 r (Finset.mem_univ r)
    linarith
  · right; left
    have h0 : ∑ r, (1 + Z r) = 0 := by rw [sp, h]; norm_num
    intro r
    have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hp r).1 h0 r (Finset.mem_univ r)
    linarith
  · right; right; exact h

/-- Three pairwise balanced sign vectors of length `10` do not exist (`4 ∤ 10`):
`∑ (1 + x_i)(1 + y_i) = 10` while every term is `0` or `4`. -/
theorem no_three_balanced (X Y : Fin 10 → ℤ) (hX : ∀ r, X r = 1 ∨ X r = -1)
    (hY : ∀ r, Y r = 1 ∨ Y r = -1) (h₁ : ∑ r, X r = 0) (h₂ : ∑ r, Y r = 0)
    (h₃ : ∑ r, X r * Y r = 0) : False := by
  have key : ∑ r, (1 + X r) * (1 + Y r) = 10 := by
    have e : ∀ r, (1 + X r) * (1 + Y r) = 1 + X r + Y r + X r * Y r := fun r => by ring
    simp only [e, Finset.sum_add_distrib, h₁, h₂, h₃]
    simp
  have hd : (4 : ℤ) ∣ ∑ r, (1 + X r) * (1 + Y r) := Finset.dvd_sum fun r _ => by
    rcases hX r with h | h <;> rcases hY r with h' | h' <;> rw [h, h'] <;> norm_num
  rw [key] at hd
  omega

/-- The integer sign lifting a sign of `ZMod 5`. -/
def lift (x : ZMod 5) : ℤ := if x = 1 then 1 else -1

theorem lift_sign (x : ZMod 5) : lift x = 1 ∨ lift x = -1 := by
  unfold lift; split_ifs <;> simp

theorem lift_cast {x : ZMod 5} (hx : IsSign x) : ((lift x : ℤ) : ZMod 5) = x := by
  rcases hx with rfl | rfl
  · simp [lift]
  · have : (-1 : ZMod 5) ≠ 1 := by decide
    simp [lift, this]

/-- Two vectors are parallel: equal up to a sign. -/
def Par (u v : Fin 10 → ZMod 5) : Prop := v = u ∨ v = -u

theorem Par.symm {u v : Fin 10 → ZMod 5} (h : Par u v) : Par v u := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right; simp

theorem Par.trans {u v w : Fin 10 → ZMod 5} (h₁ : Par u v) (h₂ : Par v w) : Par u w := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [Par]

theorem Par.exists_sign {u v : Fin 10 → ZMod 5} (h : Par u v) :
    ∃ s, IsSign s ∧ ∀ r, v r = s * u r := by
  rcases h with rfl | rfl
  · exact ⟨1, Or.inl rfl, fun r => by simp⟩
  · exact ⟨-1, Or.inr rfl, fun r => by simp⟩

theorem par_of_sign {u v : Fin 10 → ZMod 5} {s : ZMod 5} (hs : IsSign s)
    (h : ∀ r, v r = s * u r) : Par u v := by
  rcases hs with rfl | rfl
  · left; funext r; simp [h r]
  · right; funext r; simp [h r]

/-- Two sign vectors with zero product over `ZMod 5` are parallel, or their integer lifts are
balanced. -/
theorem par_or_balanced {u v : Fin 10 → ZMod 5} (hu : ∀ r, IsSign (u r))
    (hv : ∀ r, IsSign (v r)) (huv : ∑ r, u r * v r = 0) :
    Par u v ∨ ∑ r, lift (u r) * lift (v r) = 0 := by
  have hX : ∀ r, lift (u r) * lift (v r) = 1 ∨ lift (u r) * lift (v r) = -1 := fun r => by
    rcases lift_sign (u r) with h | h <;> rcases lift_sign (v r) with h' | h' <;> simp [h, h']
  have cu : ∀ r, ((lift (u r) : ℤ) : ZMod 5) = u r := fun r => lift_cast (hu r)
  have cv : ∀ r, ((lift (v r) : ℤ) : ZMod 5) = v r := fun r => lift_cast (hv r)
  have h5 : (5 : ℤ) ∣ ∑ r, lift (u r) * lift (v r) := by
    have h0 : ((∑ r, lift (u r) * lift (v r) : ℤ) : ZMod 5) = 0 := by
      push_cast
      simp only [cu, cv]
      exact huv
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 h0
  rcases sign_sum_cases _ hX h5 with h | h | h
  · left; left
    funext r
    rw [← cv r, ← cu r]
    have := h r
    rcases lift_sign (u r) with h₁ | h₁ <;> rcases lift_sign (v r) with h₂ | h₂ <;>
      simp [h₁, h₂] at this ⊢
  · left; right
    funext r
    rw [Pi.neg_apply, ← cv r, ← cu r]
    have := h r
    rcases lift_sign (u r) with h₁ | h₁ <;> rcases lift_sign (v r) with h₂ | h₂ <;>
      simp [h₁, h₂] at this ⊢
  · right; exact h

/-- Among three sign vectors of length `10` with pairwise zero products over `ZMod 5`, two are
parallel (the lift of signs; `4 ∤ 10`). -/
theorem par_trichotomy {u v w : Fin 10 → ZMod 5} (hu : ∀ r, IsSign (u r))
    (hv : ∀ r, IsSign (v r)) (hw : ∀ r, IsSign (w r)) (huv : ∑ r, u r * v r = 0)
    (huw : ∑ r, u r * w r = 0) (hvw : ∑ r, v r * w r = 0) : Par u v ∨ Par u w ∨ Par v w := by
  rcases par_or_balanced hu hv huv with h₁ | h₁
  · exact Or.inl h₁
  rcases par_or_balanced hu hw huw with h₂ | h₂
  · exact Or.inr (Or.inl h₂)
  rcases par_or_balanced hv hw hvw with h₃ | h₃
  · exact Or.inr (Or.inr h₃)
  exfalso
  refine no_three_balanced (fun r => lift (u r) * lift (v r)) (fun r => lift (u r) * lift (w r))
    ?_ ?_ h₁ h₂ ?_
  · intro r
    rcases lift_sign (u r) with h | h <;> rcases lift_sign (v r) with h' | h' <;> simp [h, h']
  · intro r
    rcases lift_sign (u r) with h | h <;> rcases lift_sign (w r) with h' | h' <;> simp [h, h']
  · have e : ∀ r, lift (u r) * lift (v r) * (lift (u r) * lift (w r)) =
        lift (v r) * lift (w r) := by
      intro r
      rcases lift_sign (u r) with h | h <;> rw [h] <;> ring
    simp only [e]
    exact h₃

/-- The column `e` of a matrix. -/
def col (M : Matrix (Fin 10) (Fin 10) (ZMod 5)) (e : Fin 10) : Fin 10 → ZMod 5 := fun r => M r e

/-- The order-`ε` entry of `M₁ᵀ N₂ - N₁ᵀ M₂` at columns `s • v` of `M₁` and `t • w` of `M₂`. -/
theorem split_entry (M₁ M₂ N₁ N₂ : Matrix (Fin 10) (Fin 10) (ZMod 5)) (e f : Fin 10)
    {v w : Fin 10 → ZMod 5} {s t : ZMod 5} (hs : IsSign s) (ht : IsSign t)
    (h₁ : ∀ r, M₁ r e = s * v r) (h₂ : ∀ r, M₂ r f = t * w r) :
    ∑ r, M₁ r e * N₂ r f - ∑ r, N₁ r e * M₂ r f =
      s * t * (t * ∑ r, v r * N₂ r f - s * ∑ r, w r * N₁ r e) := by
  have e₁ : ∑ r, M₁ r e * N₂ r f = s * ∑ r, v r * N₂ r f := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [h₁]; ring
  have e₂ : ∑ r, N₁ r e * M₂ r f = t * ∑ r, w r * N₁ r e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [h₂]; ring
  rw [e₁, e₂]
  linear_combination (-(s * ∑ r, v r * N₂ r f)) * ht.mul_self +
    (t * ∑ r, w r * N₁ r e) * hs.mul_self

theorem sign_of_split {L c s t P Q : ZMod 5} (hs : IsSign s) (ht : IsSign t)
    (hL : L = s * t * (t * P - s * Q)) (hc : L = -c) (hcs : IsSign c) :
    IsSign (t * P - s * Q) := by
  have e : t * P - s * Q = s * t * (-c) := by
    calc t * P - s * Q = (s * s) * (t * t) * (t * P - s * Q) := by
          rw [hs.mul_self, ht.mul_self]; ring
      _ = s * t * (s * t * (t * P - s * Q)) := by ring
      _ = s * t * (-c) := by rw [← hL, hc]
  rw [e]
  exact (hs.mul ht).mul hcs.neg

theorem eq_of_split_zero {L s t P Q : ZMod 5} (hs : IsSign s) (ht : IsSign t)
    (hL : L = s * t * (t * P - s * Q)) (h0 : L = 0) : t * P = s * Q := by
  have e : t * P - s * Q = 0 := by
    calc t * P - s * Q = (s * s) * (t * t) * (t * P - s * Q) := by
          rw [hs.mul_self, ht.mul_self]; ring
      _ = s * t * (s * t * (t * P - s * Q)) := by ring
      _ = 0 := by rw [← hL, h0, mul_zero]
  exact sub_eq_zero.1 e

/-- Residue data of four frames modulo `ϖ²` at a ramified place over `5` (see the module
docstring): `A a b` is the order-`1` part of `T_ab` scaled to signs, `B a b` its order-`ε` part. -/
structure FrameResidues (A B : Fin 4 → Fin 4 → Matrix (Fin 10) (Fin 10) (ZMod 5)) : Prop where
  sign : ∀ a b, a ≠ b → ∀ i j, IsSign (A a b i j)
  iso : ∀ a b c, a ≠ b → a ≠ c → (A a b)ᵀ * A a c = 0
  cross : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → (A a b)ᵀ * B a c - (B a b)ᵀ * A a c = -A b c
  self : ∀ a b, a ≠ b → (A a b)ᵀ * B a b - (B a b)ᵀ * A a b = 0

variable {A B : Fin 4 → Fin 4 → Matrix (Fin 10) (Fin 10) (ZMod 5)}

namespace FrameResidues

theorem iso_entry (h : FrameResidues A B) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (e f : Fin 10) : ∑ r, A a b r e * A a c r f = 0 := by
  have := congrFun (congrFun (h.iso a b c hab hac) e) f
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] using this

theorem cross_entry (h : FrameResidues A B) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (e f : Fin 10) :
    ∑ r, A a b r e * B a c r f - ∑ r, B a b r e * A a c r f = -A b c e f := by
  have := congrFun (congrFun (h.cross a b c hab hac hbc) e) f
  simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.neg_apply] using this

theorem self_entry (h : FrameResidues A B) {a b : Fin 4} (hab : a ≠ b) (e f : Fin 10) :
    ∑ r, A a b r e * B a b r f - ∑ r, B a b r e * A a b r f = 0 := by
  have := congrFun (congrFun (h.self a b hab) e) f
  simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.zero_apply] using this

/-- Lemma A: in a reference frame `a`, no class is shared by the three other frames. -/
theorem no_common_class (h : FrameResidues A B) {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (e f g : Fin 10)
    (h₁ : Par (col (A a b) e) (col (A a c) f)) (h₂ : Par (col (A a b) e) (col (A a d) g)) :
    False := by
  obtain ⟨s, hs, hsv⟩ := h₁.exists_sign
  obtain ⟨t, ht, htv⟩ := h₂.exists_sign
  have one : IsSign 1 := Or.inl rfl
  have hb : ∀ r, A a b r e = 1 * col (A a b) e r := fun r => by simp [col]
  have q₁ := split_entry (A a b) (A a c) (B a b) (B a c) e f one hs hb hsv
  have q₂ := split_entry (A a b) (A a d) (B a b) (B a d) e g one ht hb htv
  have q₃ := split_entry (A a c) (A a d) (B a c) (B a d) f g hs ht hsv htv
  have k₁ := sign_of_split one hs q₁ (h.cross_entry hab hac hbc e f) (h.sign b c hbc e f)
  have k₂ := sign_of_split one ht q₂ (h.cross_entry hab had hbd e g) (h.sign b d hbd e g)
  have k₃ := sign_of_split hs ht q₃ (h.cross_entry hac had hcd f g) (h.sign c d hcd f g)
  exact no_sign_triangle _ _ _ k₁ k₂ k₃

/-- Lemma B: in a reference frame `a`, no frame meets both classes of two other frames. -/
theorem no_split_class (h : FrameResidues A B) {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (e f g g' : Fin 10)
    (h₁ : Par (col (A a b) e) (col (A a d) g)) (h₂ : Par (col (A a c) f) (col (A a d) g')) :
    False := by
  obtain ⟨s, hs, hsv⟩ := h₁.exists_sign
  obtain ⟨t, ht, htv⟩ := h₂.exists_sign
  have one : IsSign 1 := Or.inl rfl
  have hb : ∀ r, A a b r e = 1 * col (A a b) e r := fun r => by simp [col]
  have hc : ∀ r, A a c r f = 1 * col (A a c) f r := fun r => by simp [col]
  have q₁ := split_entry (A a b) (A a c) (B a b) (B a c) e f one one hb hc
  have k₁ := sign_of_split one one q₁ (h.cross_entry hab hac hbc e f) (h.sign b c hbc e f)
  have q₀ := split_entry (A a d) (A a d) (B a d) (B a d) g g' hs ht hsv htv
  have k₀ := eq_of_split_zero hs ht q₀ (h.self_entry had g g')
  have q₂ := split_entry (A a b) (A a d) (B a b) (B a d) e g' one ht hb htv
  have k₂ := sign_of_split one ht q₂ (h.cross_entry hab had hbd e g') (h.sign b d hbd e g')
  have q₃ := split_entry (A a d) (A a c) (B a d) (B a c) g f hs one hsv hc
  have k₃ := sign_of_split hs one q₃ (h.cross_entry had hac hcd.symm g f)
    (h.sign d c hcd.symm g f)
  rw [← k₀] at k₃
  exact no_sign_triangle _ _ _ k₂ k₁ k₃

/-- In a reference frame `a`, every other frame lies in one class. -/
theorem single_class (h : FrameResidues A B) {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (e e' : Fin 10) :
    Par (col (A a b) e) (col (A a b) e') := by
  have sg : ∀ x, a ≠ x → ∀ j r, IsSign (col (A a x) j r) := fun x hx j r => h.sign a x hx r j
  have dt : ∀ x y, a ≠ x → a ≠ y → ∀ i j, ∑ r, col (A a x) i r * col (A a y) j r = 0 :=
    fun x y hx hy i j => h.iso_entry hx hy i j
  have t₁ := par_trichotomy (sg b hab e) (sg b hab e') (sg c hac 0) (dt b b hab hab e e')
    (dt b c hab hac e 0) (dt b c hab hac e' 0)
  have t₂ := par_trichotomy (sg b hab e) (sg b hab e') (sg d had 0) (dt b b hab hab e e')
    (dt b d hab had e 0) (dt b d hab had e' 0)
  rcases t₁ with t₁ | t₁ | t₁
  · exact t₁
  · rcases t₂ with t₂ | t₂ | t₂
    · exact t₂
    · exact (h.no_common_class hab hac had hbc hbd hcd e 0 0 t₁ t₂).elim
    · exact (h.no_split_class hac had hab hcd hbc.symm hbd.symm 0 0 e e' t₁.symm t₂.symm).elim
  · rcases t₂ with t₂ | t₂ | t₂
    · exact t₂
    · exact (h.no_split_class hac had hab hcd hbc.symm hbd.symm 0 0 e' e t₁.symm t₂.symm).elim
    · exact (h.no_common_class hab hac had hbc hbd hcd e' 0 0 t₁ t₂).elim

/-- The order-`1` parts are antisymmetric under exchange of the frames: `A b a = -(A a b)ᵀ`
(read at a fourth frame `d`). -/
theorem swap_eq (h : FrameResidues A B) {a b d : Fin 4} (hab : a ≠ b) (hda : d ≠ a)
    (hdb : d ≠ b) : A b a = -(A a b)ᵀ := by
  have h₁ := h.cross d a b hda hdb hab
  have h₂ := h.cross d b a hdb hda hab.symm
  calc A b a = -((A d b)ᵀ * B d a - (B d b)ᵀ * A d a) := by rw [h₂, neg_neg]
    _ = ((A d a)ᵀ * B d b - (B d a)ᵀ * A d b)ᵀ := by
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
          neg_sub]
    _ = -(A a b)ᵀ := by rw [h₁, Matrix.transpose_neg]

/-- Transfer: if frames `b` and `c` share their class in the reference `a`, then frames `a` and
`c` share their class in the reference `b`. -/
theorem transfer (h : FrameResidues A B) {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hs : Par (col (A a b) 0) (col (A a c) 0)) : Par (col (A b a) 0) (col (A b c) 0) := by
  have hb : ∀ e, ∃ s, IsSign s ∧ ∀ r, col (A a b) e r = s * col (A a b) 0 r := fun e =>
    (h.single_class hab hac had hbc hbd hcd 0 e).exists_sign
  have hc : ∀ f, ∃ s, IsSign s ∧ ∀ r, col (A a c) f r = s * col (A a b) 0 r := fun f =>
    (hs.trans (h.single_class hac hab had hbc.symm hcd hbd 0 f)).exists_sign
  choose S hS hSv using hb
  choose T hT hTv using hc
  have mb : ∀ e, S e * ∑ r, col (A a b) 0 r * B a b r e =
      S 0 * ∑ r, col (A a b) 0 r * B a b r 0 := fun e =>
    eq_of_split_zero (hS 0) (hS e)
      (split_entry (A a b) (A a b) (B a b) (B a b) 0 e (hS 0) (hS e) (hSv 0) (hSv e))
      (h.self_entry hab 0 e)
  have mc : ∀ f, T f * ∑ r, col (A a b) 0 r * B a c r f =
      T 0 * ∑ r, col (A a b) 0 r * B a c r 0 := fun f =>
    eq_of_split_zero (hT 0) (hT f)
      (split_entry (A a c) (A a c) (B a c) (B a c) 0 f (hT 0) (hT f) (hTv 0) (hTv f))
      (h.self_entry hac 0 f)
  obtain ⟨θ, hθe⟩ : ∃ θ, ∀ e f, A b c e f = -(S e * T f * θ) := by
    refine ⟨T 0 * ∑ r, col (A a b) 0 r * B a c r 0 - S 0 * ∑ r, col (A a b) 0 r * B a b r 0,
      fun e f => ?_⟩
    have q := split_entry (A a b) (A a c) (B a b) (B a c) e f (hS e) (hT f) (hSv e) (hTv f)
    have k := h.cross_entry hab hac hbc e f
    rw [mc f, mb e] at q
    rw [q] at k
    linear_combination k
  have hθ : IsSign θ := by
    have e00 := hθe 0 0
    have : θ = S 0 * T 0 * (-A b c 0 0) := by
      rw [e00]
      linear_combination (-θ * T 0 * T 0) * (hS 0).mul_self + (-θ) * (hT 0).mul_self
    rw [this]
    exact ((hS 0).mul (hT 0)).mul (h.sign b c hbc 0 0).neg
  have hv0 : IsSign (col (A a b) 0 0) := h.sign a b hab 0 0
  refine par_of_sign ((hv0.mul (hT 0)).mul hθ) fun e => ?_
  have hba : A b a e 0 = -(S e * col (A a b) 0 0) := by
    rw [h.swap_eq hab had.symm hbd.symm]
    simp only [Matrix.neg_apply, Matrix.transpose_apply]
    have := hSv e 0
    simp only [col] at this ⊢
    rw [this]
  change A b c e 0 = col (A a b) 0 0 * T 0 * θ * A b a e 0
  rw [hθe, hba]
  linear_combination (S e * T 0 * θ) * hv0.mul_self

end FrameResidues

/-- On four indices, a symmetric relation `S a b c` ("in the reference `a`, frames `b` and `c`
share their class") cannot cover every triple, exclude two pairs at one reference, and transfer.
A fixed argument on the indices `0, 1, 2, 3` (each inequality of `Fin 4` by `decide`). -/
theorem fin4_cover_exclusion_transfer (S : Fin 4 → Fin 4 → Fin 4 → Prop)
    (symm : ∀ a b c, S a b c → S a c b)
    (cover : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      S a b c ∨ S a b d ∨ S a c d)
    (excl : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      S a b c → S a b d → False)
    (transfer : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      S a b c → S b a c) : False := by
  rcases cover 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    with h | h | h
  · have t₁ := transfer 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) h
    rcases cover 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) with k | k | k
    · have t₂ := transfer 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) k
      exact excl 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) h (symm _ _ _ t₂)
    · have t₂ := transfer 3 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) k
      exact excl 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (symm _ _ _ h) (symm _ _ _ t₂)
    · have t₂ := transfer 3 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) k
      exact excl 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (symm _ _ _ t₁) (symm _ _ _ t₂)
  · have t₁ := transfer 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) h
    rcases cover 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) with k | k | k
    · have t₂ := transfer 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) k
      exact excl 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (symm _ _ _ t₂) h
    · have t₂ := transfer 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) k
      exact excl 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (symm _ _ _ h) (symm _ _ _ t₂)
    · have t₂ := transfer 2 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) k
      exact excl 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (symm _ _ _ t₁) (symm _ _ _ t₂)
  · have t₁ := transfer 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) h
    rcases cover 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) with k | k | k
    · have t₂ := transfer 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) k
      exact excl 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (symm _ _ _ t₂) h
    · have t₂ := transfer 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) k
      exact excl 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (symm _ _ _ t₂) (symm _ _ _ h)
    · have t₂ := transfer 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) k
      exact excl 2 3 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (symm _ _ _ t₂) (symm _ _ _ t₁)

/-- **The five-adic frame law.** No residue data of four frames modulo `ϖ²` at a ramified place
over `5` with residue field `𝔽₅` exist in dimension `10`. -/
theorem FrameResidues.false (h : FrameResidues A B) : False := by
  refine fin4_cover_exclusion_transfer (fun a b c => Par (col (A a b) 0) (col (A a c) 0))
    (fun a b c hs => hs.symm) ?_ ?_ ?_
  · intro a b c d hab hac had _ _ _
    exact par_trichotomy (fun r => h.sign a b hab r 0) (fun r => h.sign a c hac r 0)
      (fun r => h.sign a d had r 0) (h.iso_entry hab hac 0 0) (h.iso_entry hab had 0 0)
      (h.iso_entry hac had 0 0)
  · intro a b c d hab hac had hbc hbd hcd h₁ h₂
    exact h.no_common_class hab hac had hbc hbd hcd 0 0 0 h₁ h₂
  · intro a b c d hab hac had hbc hbd hcd hs
    exact h.transfer hab hac had hbc hbd hcd hs

/-- **The five-adic frame law, unfolded.** For all `A B : Fin 4 → Fin 4 → Matrix (Fin 10)
(Fin 10) (ZMod 5)`: sign entries off the diagonal of frames, the order-`1` identities
`(A a b)ᵀ A a c = 0`, and the order-`ε` identities `(A a b)ᵀ B a c - (B a b)ᵀ A a c = -A b c`
(`b ≠ c`) and `= 0` (`b = c`) are incompatible. -/
theorem no_four_frames_mod_five (A B : Fin 4 → Fin 4 → Matrix (Fin 10) (Fin 10) (ZMod 5))
    (hsign : ∀ a b, a ≠ b → ∀ i j, A a b i j = 1 ∨ A a b i j = -1)
    (hiso : ∀ a b c, a ≠ b → a ≠ c → (A a b)ᵀ * A a c = 0)
    (hcross : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → (A a b)ᵀ * B a c - (B a b)ᵀ * A a c = -A b c)
    (hself : ∀ a b, a ≠ b → (A a b)ᵀ * B a b - (B a b)ᵀ * A a b = 0) : False :=
  FrameResidues.false ⟨hsign, hiso, hcross, hself⟩

end FiveAdic

end MubTenMaximum
