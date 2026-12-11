import SsmOneFamilyExplicit.Machine

set_option autoImplicit false

/-!
# The construction

The first layer keeps the indicator `u` of the current pointer and the indicator `v` of its value
under the table being read; at the last entry of a table `u` becomes `v` and `v` becomes zero. The
other layers pass on the output of the first one.
-/

namespace SsmOneFamilyExplicit

open Matrix

/-- Natural numbers below `n`, as reals. -/
noncomputable def natSet (n : ℕ) : Finset ℝ := (Finset.range n).image fun i : ℕ => (i : ℝ)

theorem natCast_mem_natSet {n i : ℕ} (h : i < n) : (i : ℝ) ∈ natSet n :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h, rfl⟩

theorem zero_mem_natSet {n : ℕ} (h : 0 < n) : (0 : ℝ) ∈ natSet n := by
  simpa using natCast_mem_natSet h

theorem one_mem_natSet {n : ℕ} (h : 1 < n) : (1 : ℝ) ∈ natSet n := by
  simpa using natCast_mem_natSet h

/-- The tables of a composition instance. -/
def compositionTable {N K : ℕ} (I : Fin N × (Fin K → Fin N → Fin N)) (i j : ℕ) : ℕ :=
  if hij : i < K ∧ j < N then I.2 ⟨i, hij.1⟩ ⟨j, hij.2⟩ else 0

/-- The pointers of a composition instance. -/
def compositionPointer {N K : ℕ} (I : Fin N × (Fin K → Fin N → Fin N)) (i : ℕ) : ℕ :=
  pointer I.1 I.2 i

theorem compositionTable_pointer {N K : ℕ}
    (I : Fin N × (Fin K → Fin N → Fin N)) {i : ℕ} (hi : i < K) :
    compositionTable I i (compositionPointer I i) = compositionPointer I (i + 1) := by
  have h : compositionPointer I (i + 1) = I.2 ⟨i, hi⟩ (pointer I.1 I.2 i) := by
    rw [compositionPointer, pointer, dif_pos hi]
  rw [h, compositionTable, dif_pos ⟨hi, Fin.is_lt _⟩]
  rfl

theorem compositionTable_lt {N K : ℕ} (hN : 1 ≤ N) (I : Fin N × (Fin K → Fin N → Fin N)) (i j : ℕ) :
    compositionTable I i j < N := by
  simp only [compositionTable]
  split_ifs
  · exact Fin.is_lt _
  · omega

theorem compositionPointer_lt {N K : ℕ} (I : Fin N × (Fin K → Fin N → Fin N)) (i : ℕ) :
    compositionPointer I i < N := Fin.is_lt _

namespace Upper

/-- Registers `u` and `v`. -/
abbrev Reg (r : ℕ) : Type := Fin r ⊕ Fin r

/-- The register `u j`, zero outside the range. -/
def getU {r : ℕ} (h : Reg r → ℝ) (j : ℕ) : ℝ := if hj : j < r then h (Sum.inl ⟨j, hj⟩) else 0

/-- The transition at the entry `j` of a table with the value `y`. -/
noncomputable def token (r j y : ℕ) : (Reg r → ℝ) →ₗ[ℝ] (Reg r → ℝ) where
  toFun h := Sum.elim
    (fun i : Fin r => if j + 1 = r then h (Sum.inr i) + (if (i : ℕ) = y then getU h j else 0)
      else h (Sum.inl i))
    (fun i : Fin r => if j + 1 = r then 0 else h (Sum.inr i) + if (i : ℕ) = y then getU h j else 0)
  map_add' h h' := by
    funext i
    rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, getU] <;>
      split_ifs <;> ring
  map_smul' a h := by
    funext i
    rcases i with i | i <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, getU] <;>
      split_ifs <;> ring

/-- The state with the marks `u` and `v`. -/
def enc (r : ℕ) (u v : Option ℕ) : Reg r → ℝ :=
  Sum.elim (fun i => if u = some (i : ℕ) then 1 else 0) fun i => if v = some (i : ℕ) then 1 else 0

theorem enc_none (r : ℕ) : enc r none none = 0 := by
  funext i
  rcases i with i | i <;> simp [enc]

theorem enc_mem (r : ℕ) (u v : Option ℕ) (i : Reg r) : enc r u v i ∈ natSet 2 := by
  have h0 : (0 : ℝ) ∈ natSet 2 := zero_mem_natSet (by omega)
  have h1 : (1 : ℝ) ∈ natSet 2 := one_mem_natSet (by omega)
  rcases i with i | i <;> simp only [enc, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> assumption

/-- The marks after the entry `j` with the value `y`. -/
def step (r j y : ℕ) (u v : Option ℕ) : Option ℕ × Option ℕ :=
  if j + 1 = r then (if u = some j then some y else v, none)
  else (u, if u = some j then some y else v)

theorem token_enc {r j y : ℕ} (hj : j < r) {u v : Option ℕ} (huv : u = some j → v = none) :
    token r j y (enc r u v) = enc r (step r j y u v).1 (step r j y u v).2 := by
  have hU : getU (enc r u v) j = if u = some j then 1 else 0 := by
    rw [getU, dif_pos hj]
    rfl
  simp only [token, LinearMap.coe_mk, AddHom.coe_mk, hU]
  funext i
  by_cases hu : u = some j
  · have hv := huv hu
    subst hv
    rcases i with i | i <;> by_cases hr : j + 1 = r <;> simp [hu, step, hr, enc, eq_comm]
  · rcases i with i | i <;> by_cases hr : j + 1 = r <;> simp [hu, step, hr, enc]

/-- The invariant: a value is marked only after its argument has been read. -/
def Inv (r t : ℕ) (u v : Option ℕ) : Prop :=
  ∀ x z, u = some x → v = some z → x < (t - 1) % r

theorem Inv.step {r t y : ℕ} (hr : 0 < r) (ht : 1 ≤ t) {u v : Option ℕ} (h : Inv r t u v) :
    (u = some ((t - 1) % r) → v = none) ∧
      Inv r (t + 1) (step r ((t - 1) % r) y u v).1 (step r ((t - 1) % r) y u v).2 := by
  have hlt := Nat.mod_lt (t - 1) hr
  refine ⟨fun hu => ?_, fun x z hx hz => ?_⟩
  · cases v with
    | none => rfl
    | some z => exact absurd (h _ z hu rfl) (lt_irrefl _)
  · unfold Upper.step at hx hz
    by_cases hl : (t - 1) % r + 1 = r
    · rw [if_pos hl] at hz
      cases hz
    · rw [if_neg hl] at hx hz
      have hmod : (t + 1 - 1) % r = (t - 1) % r + 1 := by
        rw [show t + 1 - 1 = (t - 1) + 1 by omega, Nat.add_mod]
        by_cases h1 : r = 1
        · omega
        · rw [Nat.mod_eq_of_lt (show 1 < r by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      by_cases hu : u = some ((t - 1) % r)
      · rw [hu] at hx
        obtain rfl := Option.some.inj hx
        omega
      · simp only [if_neg hu] at hz
        have := h x z hx hz
        omega

/-- The machine. -/
noncomputable def machine (r : ℕ) : Machine (Reg r) (Fin (r + 1)) where
  emb a _ := Fin.ofNat _ a
  A ℓ t w := if ℓ = 1 ∧ 2 ≤ t then token r ((t - 2) % r) w else LinearMap.id
  b ℓ t w := if ℓ = 1 ∧ t = 1 then enc r (some w) none else 0
  out ℓ _ h w := if ℓ = 1 then Fin.ofNat _ ⌊∑ i : Fin r, (i : ℝ) * h (Sum.inl i)⌋₊ else w

variable {r : ℕ} {x : ℕ → ℕ}

theorem y_zero (hx : ∀ t, x t < r) (t : ℕ) : ((machine r).y x 0 t : ℕ) = x t :=
  Nat.mod_eq_of_lt (by have := hx t; omega)

theorem lin_other {ℓ : ℕ} (hℓ : ℓ ≠ 1) (s : ℕ) (v : Reg r → ℝ) (k : ℕ) :
    (machine r).lin x ℓ s v k = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.lin, ih]
    simp only [machine, hℓ, false_and, if_false, LinearMap.id_apply]

theorem aff_other {ℓ : ℕ} (hℓ : ℓ ≠ 1) (s k : ℕ) : (machine r).aff x ℓ s k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.aff, ih, map_zero]
    simp [machine, hℓ]

theorem lin_succ (hx : ∀ t, x t < r) (s : ℕ) (v : Reg r → ℝ) (k : ℕ) :
    (machine r).lin x 1 s v (k + 1) = if 2 ≤ s + k + 1 then
      token r ((s + k + 1 - 2) % r) (x (s + k + 1)) ((machine r).lin x 1 s v k) else
        (machine r).lin x 1 s v k := by
  have h := y_zero hx (s + k + 1)
  rw [Machine.lin, Nat.sub_self]
  simp only [machine, true_and] at h ⊢
  split_ifs
  · rw [h]
  · rfl

theorem lin_enc (hr : 0 < r) (hx : ∀ t, x t < r) (s : ℕ) (u v : Option ℕ) (h : Inv r s u v)
    (k : ℕ) : ∃ u' v', (machine r).lin x 1 s (enc r u v) k = enc r u' v' ∧ Inv r (s + k) u' v' := by
  induction k with
  | zero => exact ⟨u, v, rfl, h⟩
  | succ k ih =>
    obtain ⟨u', v', h1, h2⟩ := ih
    rw [lin_succ hx, h1]
    by_cases ht : 2 ≤ s + k + 1
    · rw [if_pos ht, show s + k + 1 - 2 = s + k - 1 by omega]
      obtain ⟨h3, h4⟩ := h2.step (y := x (s + k + 1)) hr (by omega)
      exact ⟨_, _, token_enc (Nat.mod_lt _ hr) h3, h4⟩
    · rw [if_neg ht]
      refine ⟨u', v', rfl, ?_⟩
      have h5 : s + k = 0 := by omega
      intro a b ha hb
      have := h2 a b ha hb
      rw [h5] at this
      simp at this

theorem aff_succ (s k : ℕ) : (machine r).aff x 1 (s + 1) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.aff, ih, map_zero]
    simp [machine]

theorem aff_zero (hx : ∀ t, x t < r) (k : ℕ) : (machine r).aff x 1 0 (k + 1) =
    (machine r).lin x 1 1 (enc r (some (x 1)) none) k := by
  induction k with
  | zero =>
    have h := y_zero hx 1
    rw [Machine.aff, Machine.aff, map_zero, zero_add, Machine.lin]
    simp only [machine, Nat.zero_add, Nat.sub_self, and_self, if_true] at h ⊢
    rw [h]
  | succ k ih =>
    rw [Machine.aff, ih, lin_succ hx, Nat.sub_self, if_pos (by omega)]
    have h := y_zero hx (0 + (k + 1) + 1)
    simp only [machine, true_and] at h ⊢
    rw [if_pos (by omega), if_neg (by omega), add_zero, h,
      show 0 + (k + 1) + 1 = 1 + k + 1 by omega]

/-- The state of the first layer along a composition instance. -/
theorem lin_path {K : ℕ} (hr : 0 < r) (I : Fin r × (Fin K → Fin r → Fin r))
    (hx : ∀ t, x t < r)
    (hxI : ∀ i j, i < K → j < r → x (2 + i * r + j) = compositionTable I i j) :
    ∀ i ≤ K, (machine r).lin x 1 1 (enc r (some (compositionPointer I 0)) none) (i * r) =
      enc r (some (compositionPointer I i)) none := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.zero_mul]
    rfl
  | succ i ih =>
    intro hi
    have hin : ∀ j < r, (machine r).lin x 1 1 (enc r (some (compositionPointer I 0)) none)
        (i * r + j) = enc r (some (compositionPointer I i))
          (if compositionPointer I i < j then some (compositionPointer I (i + 1)) else none) := by
      intro j
      induction j with
      | zero => intro _; rw [Nat.add_zero (i * r), ih (by omega), if_neg (by omega)]
      | succ j ij =>
        intro hj
        rw [← add_assoc, lin_succ hx, if_pos (by omega), ij (by omega),
          show 1 + (i * r + j) + 1 = 2 + i * r + j by ring, hxI i j (by omega) (by omega),
          show 2 + i * r + j - 2 = j + i * r by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega : j < r), token_enc (by omega)]
        · rw [step, if_neg (by omega)]
          by_cases h : compositionPointer I i = j
          · subst h
            rw [if_pos rfl, if_pos (by omega), compositionTable_pointer I (by omega)]
          · rw [if_neg fun h' => h (Option.some.inj h')]
            by_cases h2 : compositionPointer I i < j
            · rw [if_pos h2, if_pos (by omega)]
            · rw [if_neg h2, if_neg (by omega)]
        · intro h
          rw [if_neg]
          have := Option.some.inj h
          omega
    obtain ⟨j, hj⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    have hlt := compositionPointer_lt I i
    have h1 := hin j (by omega)
    rw [show (i + 1) * r = i * r + j + 1 by rw [add_mul, one_mul, hj]; omega, lin_succ hx,
      if_pos (by omega), h1, show 1 + (i * r + j) + 1 = 2 + i * r + j by ring,
      hxI i j (by omega) (by omega), show 2 + i * r + j - 2 = j + i * r by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : j < r), token_enc (by omega)]
    · rw [step, if_pos hj.symm]
      by_cases h : compositionPointer I i = j
      · rw [if_pos (by rw [h]), ← h, compositionTable_pointer I (by omega)]
      · rw [if_neg fun h' => h (Option.some.inj h'), if_pos (by omega)]
    · intro h
      rw [if_neg]
      have := Option.some.inj h
      omega

theorem y_other (x : ℕ → ℕ) (ℓ t : ℕ) : (machine r).y x (ℓ + 1) t = (machine r).y x 1 t := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [← ih]
    change (machine r).out (ℓ + 1 + 1) t _ _ = _
    simp [machine]

theorem read_enc {a : ℕ} (ha : a < r) :
    ⌊∑ i : Fin r, (i : ℝ) * enc r (some a) none (Sum.inl i)⌋₊ = a := by
  rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin r)]
  · simp [enc]
  · intro i _ hi
    have : a ≠ i := fun h => hi (Fin.ext h.symm)
    simp [enc, this]
  · simp

end Upper

open Upper in
/-- Every depth solves every composition task with `d = 2 r` and one bit. -/
theorem upper (L r K : ℕ) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    ∃ (m : ℕ) (S : SSM L (2 * r) m), Solves S (composition r K) ∧
      HasFullPrecision S (composition r K) 1 := by
  classical
  have h0 : (0 : ℝ) ∈ natSet 2 := zero_mem_natSet (by omega)
  have h1 : (1 : ℝ) ∈ natSet 2 := one_mem_natSet (by omega)
  have e : Reg r ≃ Fin (2 * r) := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin]
    ring)
  have hx : ∀ (I : (composition r K).Instance) t, (composition r K).stream I t < r := by
    intro I t
    simp only [composition, tableStream]
    split_ifs
    · exact Fin.is_lt _
    · exact Fin.is_lt _
    · omega
  have hx1 : ∀ I : (composition r K).Instance, (composition r K).stream I 1 =
      compositionPointer I 0 := fun I => composition_stream_one I
  have hsingle : ∀ i i' : Reg r, (Pi.single i (1 : ℝ) : Reg r → ℝ) i' ∈ natSet 2 := by
    intro i i'
    rw [Pi.single_apply]
    split_ifs <;> assumption
  refine (machine r).exists_ssm L 0 e (composition r K) 1 (natSet 2)
    (Finset.card_image_le.trans (by simp)) h0 h1 ⟨fun w => w, fun I => ?_⟩
    (fun I ℓ s k i i' _ _ _ => ?_) fun I ℓ s k i _ _ _ => ?_
  · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, L = ℓ + 1 := ⟨L - 1, by omega⟩
    rw [y_other]
    have hp := lin_path hr I (hx I) (fun i j _ hj =>
      tableStream_entry r I.1 (compositionTable I) i j hj) K le_rfl
    have ha := aff_zero (hx I) (K * r)
    rw [hx1, hp, ← Machine.scan_eq_aff] at ha
    have hy : (machine r).y ((composition r K).stream I) 1 (1 + K * r) =
        (machine r).out 1 (1 + K * r) ((machine r).scan 1
          ((machine r).y ((composition r K).stream I) 0) (K * r + 1))
          ((machine r).y ((composition r K).stream I) 0 (1 + K * r)) := by
      rw [add_comm (K * r) 1]
      rfl
    change ((machine r).y ((composition r K).stream I) 1 (1 + K * r) : ℕ) = _
    rw [hy]
    change (((if 1 = 1 then Fin.ofNat (r + 1) ⌊∑ i : Fin r, (i : ℝ) * ((machine r).scan 1
      ((machine r).y ((composition r K).stream I) 0) (K * r + 1)) (Sum.inl i)⌋₊ else _) :
        Fin (r + 1)) : ℕ) = _
    rw [if_pos rfl]
    rw [show (machine r).scan 1 ((machine r).y ((composition r K).stream I) 0) (K * r + 1) =
      enc r (some (compositionPointer I K)) none from ha,
      read_enc (compositionPointer_lt I K)]
    have hlt := compositionPointer_lt I K
    exact Nat.mod_eq_of_lt (by omega)
  · by_cases hℓ : ℓ = 1
    swap
    · rw [lin_other hℓ]
      exact hsingle i i'
    subst hℓ
    have hen : ∃ u v, (Pi.single i (1 : ℝ) : Reg r → ℝ) = enc r u v ∧ (u = none ∨ v = none) := by
      rcases i with i | i
      · refine ⟨some i, none, ?_, Or.inr rfl⟩
        funext i'
        rcases i' with i' | i' <;> simp [Pi.single_apply, enc, Fin.ext_iff, eq_comm]
      · refine ⟨none, some i, ?_, Or.inl rfl⟩
        funext i'
        rcases i' with i' | i' <;> simp [Pi.single_apply, enc, Fin.ext_iff, eq_comm]
    obtain ⟨u, v, huv, hn⟩ := hen
    rw [huv]
    obtain ⟨u', v', h2, -⟩ := lin_enc hr (hx I) s u v (fun a b ha hb => by
      rcases hn with rfl | rfl
      · cases ha
      · cases hb) k
    rw [h2]
    exact enc_mem _ _ _ _
  · by_cases hℓ : ℓ = 1
    swap
    · rw [aff_other hℓ]
      exact h0
    subst hℓ
    cases s with
    | succ s => rw [aff_succ]; exact h0
    | zero =>
      cases k with
      | zero => exact h0
      | succ k =>
        rw [aff_zero (hx I)]
        obtain ⟨u', v', h2, -⟩ := lin_enc hr (hx I) 1
          (some ((composition r K).stream I 1)) none (fun a b _ hb => by cases hb) k
        rw [h2]
        exact enc_mem _ _ _ _

end SsmOneFamilyExplicit
