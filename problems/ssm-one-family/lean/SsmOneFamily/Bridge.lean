import SsmOneFamily.Step
import SsmOneFamily.Model

set_option autoImplicit false

/-!
# The cascade of an SSM

The states of the layers at the block boundaries of a composition task form a cascade; affine maps
of `ℝ ^ d` act linearly on `ℝ ^ d × ℝ`.
-/

namespace SsmOneFamily

open Matrix Module

/-- The linear map of an affine map. -/
def toLin {d : ℕ} (q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) :
    ((Fin d → ℝ) × ℝ) →ₗ[ℝ] ((Fin d → ℝ) × ℝ) where
  toFun v := (q.1 *ᵥ v.1 + v.2 • q.2, v.2)
  map_add' v v' := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add, mulVec_add, add_smul]
    abel
  map_smul' a v := by
    refine Prod.ext ?_ rfl
    simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_add, smul_smul, smul_eq_mul,
      RingHom.id_apply]

theorem toLin_apply {d : ℕ} (q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) (v : Fin d → ℝ) (c : ℝ) :
    toLin q (v, c) = (q.1 *ᵥ v + c • q.2, c) := rfl

theorem toLin_ne_zero {d : ℕ} (q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) : toLin q ≠ 0 := by
  intro h
  have := congrArg Prod.snd (LinearMap.congr_fun h (0, 1))
  simp [toLin] at this

theorem toLin_comp {d : ℕ} (q q' : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) :
    toLin q' ∘ₗ toLin q = toLin (q'.1 * q.1, q'.1 *ᵥ q.2 + q'.2) := by
  refine LinearMap.ext fun v => Prod.ext ?_ rfl
  simp only [LinearMap.comp_apply, toLin, LinearMap.coe_mk, AddHom.coe_mk, mulVec_add, mulVec_smul,
    mulVec_mulVec, smul_add, add_assoc]

theorem SSM.toLin_segment_add {L d m : ℕ} (S : SSM L d m) (x : ℕ → ℕ) (ℓ s k j : ℕ) :
    toLin (S.segment x ℓ s (k + j)) =
      toLin (S.segment x ℓ (s + k) j) ∘ₗ toLin (S.segment x ℓ s k) := by
  rw [toLin_comp]
  congr 1
  induction j with
  | zero =>
    refine Prod.ext ?_ ?_
    · simp [segment]
    · simp [segment]
  | succ j ih =>
    rw [← add_assoc, segment, ih, segment, ← add_assoc]
    refine Prod.ext ?_ ?_
    · simp only [mul_assoc]
    · simp only [mulVec_add, mulVec_mulVec, add_assoc]

variable {L d m r K : ℕ}

/-- The stream of the instance with the word `w`, with the identity as the last table. -/
def wordStream (r K : ℕ) (a : Fin r) (w : ℕ → Letter r) : ℕ → ℕ :=
  (composition r (K + 1)).stream (a, fun i => join K w (fun _ => id) i)

theorem wordStream_entry (a : Fin r) (w : ℕ → Letter r) {i j : ℕ} (hi : i < K + 1) (hj : j < r) :
    wordStream r K a w (1 + i * r + j + 1) = (join K w (fun _ => id) i ⟨j, hj⟩ : ℕ) := by
  have h := composition_stream_entry (N := r) (K := K + 1)
    (a, fun i => join K w (fun _ => id) i) ⟨i, hi⟩ ⟨j, hj⟩
  rw [show 1 + i * r + j + 1 = 2 + i * r + j by ring]
  exact h

theorem wordStream_one (a : Fin r) (w : ℕ → Letter r) : wordStream r K a w 1 = a :=
  composition_stream_one (N := r) (K := K + 1) (a, fun i => join K w (fun _ => id) i)

theorem wordPointer (a : Fin r) (w : ℕ → Letter r) : ∀ i ≤ K,
    pointer a (fun i : Fin (K + 1) => join K w (fun _ => id) i) i = act w 0 i a
  | 0, _ => rfl
  | i + 1, hi => by
    rw [pointer, dif_pos (by omega), wordPointer a w i (by omega), act, Nat.zero_add]
    simp only [join, if_pos (show i < K by omega), Function.comp_apply]

/-- The states at the block boundaries. -/
noncomputable def ssmState (S : SSM L d m) (K : ℕ) (a : Fin r) (ℓ : ℕ) (w : ℕ → Letter r) (i : ℕ) :
    (Fin d → ℝ) × ℝ := (S.h (wordStream r K a w) (ℓ + 1) (1 + i * r), 1)

/-- The maps of the blocks. -/
noncomputable def ssmMap (S : SSM L d m) (K : ℕ) (a : Fin r) (ℓ : ℕ) (w : ℕ → Letter r) (i : ℕ) :
    ((Fin d → ℝ) × ℝ) →ₗ[ℝ] ((Fin d → ℝ) × ℝ) :=
  toLin (S.segment (wordStream r K a w) (ℓ + 1) (1 + i * r) r)

theorem ssm_cascade (S : SSM L d m) (a : Fin r) :
    IsCascade L K (ssmState S K a) (ssmMap S K a) := by
  refine ⟨fun ℓ _ w w' => ?_, fun ℓ _ w i _ => ?_, fun ℓ _ w w' i hi hw hlow => ?_⟩
  · have h1 : ∀ ℓ', S.blockSummary r (wordStream r K a w) ℓ' 0 =
        S.blockSummary r (wordStream r K a w') ℓ' 0 := by
      intro ℓ'
      refine S.blockSummary_congr r ℓ' 0 (fun j hj => ?_) fun _ _ i' h => absurd h (by omega)
      obtain rfl : j = 0 := by simp only [blockLength] at hj; omega
      simp only [blockStart, Nat.zero_add, wordStream_one]
    have h2 := S.state_congr r (x := wordStream r K a w) (x' := wordStream r K a w') (ℓ + 1) 1
      (fun ℓ' _ i' hi' => by
        obtain rfl : i' = 0 := by omega
        exact h1 ℓ') ℓ (by omega)
    exact Prod.ext h2 rfl
  · rw [ssmState, ssmState, ssmMap, toLin_apply, one_smul, ← scan_add]
    rw [show 1 + i * r + r = 1 + (i + 1) * r by ring]
  · have hx : ∀ j < r, wordStream r K a w (1 + i * r + j + 1) =
        wordStream r K a w' (1 + i * r + j + 1) := by
      intro j hj
      rw [wordStream_entry a w (by omega) hj, wordStream_entry a w' (by omega) hj]
      simp only [join, if_pos hi, hw]
    have hy := S.y_congr (n := ℓ) hx (fun ℓ' h => congrArg Prod.fst (hlow ℓ' h)) ℓ le_rfl
    rw [ssmMap, ssmMap, S.segment_congr r (by rw [Nat.add_sub_cancel]; exact hy)]

theorem ssm_prod (S : SSM L d m) (a : Fin r) (ℓ : ℕ) (w : ℕ → Letter r) (s k : ℕ) (hk : 1 ≤ k) :
    prod (ssmMap S K a ℓ w) s k =
      toLin (S.segment (wordStream r K a w) (ℓ + 1) (1 + s * r) (k * r)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [Nat.zero_add, one_mul]
      exact LinearMap.comp_id _
    · rw [prod, ih h, add_mul, one_mul, S.toLin_segment_add, ssmMap,
        show 1 + (s + k) * r = 1 + s * r + k * r by ring]

/-- The lower bound for one value of the number of functions. -/
theorem not_solves (S : SSM L d m) {p : ℕ} (hr : 1 ≤ r)
    (hconf : Confused ((Fin d → ℝ) × ℝ) (2 ^ ((d ^ 2 + d) * p)) L r K)
    (hp : HasPrecision S (composition r (K + 1)) p) : ¬ Solves S (composition r (K + 1)) := by
  classical
  rintro ⟨dec, hdec⟩
  obtain ⟨V, hV, hVmem⟩ := hp
  obtain ⟨W, hW, hWmem⟩ := exists_summaries (d := d) V hV
  let a : Fin r := ⟨0, by omega⟩
  obtain ⟨w, w', hne, hst⟩ := hconf _ _ (ssm_cascade S a) (W.image toLin)
    (Finset.card_image_le.trans hW)
    (fun h => by
      obtain ⟨q, -, hq⟩ := Finset.mem_image.mp h
      exact toLin_ne_zero q hq)
    (fun ℓ hℓ w s k h1 h2 => by
      rw [ssm_prod S a ℓ w s k h1]
      refine Finset.mem_image_of_mem _ (hWmem _ ?_ ?_)
      all_goals
        have h3 := Nat.mul_le_mul h2 (le_refl r)
        have h4 := Nat.mul_pos h1 hr
        rw [add_mul] at h3
        have h5 : 1 + s * r + k * r ≤ (composition r (K + 1)).length := by
          simp only [composition, add_mul, one_mul]
          omega
      · exact (hVmem (a, fun i => join K w (fun _ => id) i) (ℓ + 1) _ _ (by omega) (by omega)
          h4 h5).1
      · exact (hVmem (a, fun i => join K w (fun _ => id) i) (ℓ + 1) _ _ (by omega) (by omega)
          h4 h5).2) a
  have hy := S.y_congr (x := wordStream r K a w) (x' := wordStream r K a w') (s := 1 + K * r)
    (k := r) (n := L) (fun j hj => by
      rw [wordStream_entry a w (by omega) hj, wordStream_entry a w' (by omega) hj]
      simp only [join, lt_irrefl, if_false])
    (fun ℓ hℓ => congrArg Prod.fst (hst ℓ hℓ)) L le_rfl (r - 1) (by omega)
  have hlen : 1 + K * r + (r - 1) + 1 = (composition r (K + 1)).length := by
    simp only [composition, add_mul, one_mul]
    omega
  rw [hlen] at hy
  have h1 := hdec (a, fun i => join K w (fun _ => id) i)
  have h2 := hdec (a, fun i => join K w' (fun _ => id) i)
  have h3 : (composition r (K + 1)).answer (a, fun i => join K w (fun _ => id) i) =
      (composition r (K + 1)).answer (a, fun i => join K w' (fun _ => id) i) := by
    rw [← h1, ← h2]
    exact congrArg dec hy
  have hans : ∀ v : ℕ → Letter r,
      (composition r (K + 1)).answer (a, fun i => join K v (fun _ => id) i) =
        (act v 0 K a : ℕ) := by
    intro v
    simp only [composition]
    rw [pointer, dif_pos (by omega), wordPointer a v K le_rfl]
    simp only [join, lt_irrefl, if_false, id]
  rw [hans, hans] at h3
  exact hne (Fin.ext h3)

/-- A number of functions that serves for all depths, dimensions and precisions at once. -/
theorem exists_length_strong : ∃ K : ℕ → ℕ, ∀ (r L d m p : ℕ) (S : SSM L d m), 1 ≤ L →
    Solves S (composition r (K r)) → HasPrecision S (composition r (K r)) p →
      r ≤ L * (d + 1) + 1 ∨ r ^ 2 < (d ^ 2 + d) * p := by
  classical
  have hK : ∀ r L d c : ℕ, ∃ K₀, L * (d + 1) + 2 ≤ r →
      ∀ K ≥ K₀, Confused ((Fin d → ℝ) × ℝ) (2 ^ c) L r K := by
    intro r L d c
    by_cases h : L * (d + 1) + 2 ≤ r
    · have hfin : finrank ℝ ((Fin d → ℝ) × ℝ) = d + 1 := by simp
      obtain ⟨K₀, h1⟩ := confused (E := (Fin d → ℝ) × ℝ) (2 ^ c) (by omega) L r
        (by rw [hfin]; exact h)
      exact ⟨K₀, fun _ => h1⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose K₀ hK₀ using hK
  refine ⟨fun r => ((Finset.range (r + 1) ×ˢ Finset.range (r + 1) ×ˢ Finset.range (r ^ 2 + 1)).sup
    fun q => K₀ r q.1 q.2.1 q.2.2) + 1, fun r L d m p S hL hS hp => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : d + 1 ≤ L * (d + 1) := Nat.le_mul_of_pos_left _ hL
  have h4 : L ≤ L * (d + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine not_solves S (by omega) (hK₀ r L d ((d ^ 2 + d) * p) (by omega) _ ?_) hp hS
  exact Finset.le_sup (f := fun q : ℕ × ℕ × ℕ => K₀ r q.1 q.2.1 q.2.2)
    (b := (L, d, (d ^ 2 + d) * p)) (by
      simp only [Finset.mem_product, Finset.mem_range]
      omega)

end SsmOneFamily
