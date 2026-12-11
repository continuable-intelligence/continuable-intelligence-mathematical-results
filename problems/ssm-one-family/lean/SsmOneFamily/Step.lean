import SsmOneFamily.Segment

set_option autoImplicit false

/-!
# Elimination of layers

A cascade with sufficiently long words and an alphabet of at least `L D + 2` points, `D` the
dimension of the state spaces, confuses two words: the final states of all layers agree and the
final points differ. Induction on the number of layers.
-/

namespace SsmOneFamily

open Module Moves

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem prod_blocks (f : ℕ → E →ₗ[ℝ] E) (c T s k : ℕ) :
    prod (fun i => prod f (c + i * T) T) s k = prod f (c + s * T) (k * T) := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [prod, ih, show (k + 1) * T = k * T + T by ring, prod_add, add_mul, add_assoc]

/-- The conclusion of the elimination for given parameters: confusion on words of length `K`. -/
def Confused (E : Type*) [AddCommGroup E] [Module ℝ E] (Nc L r K : ℕ) : Prop :=
  ∀ (σ : ℕ → (ℕ → Letter r) → ℕ → E) (m : ℕ → (ℕ → Letter r) → ℕ → E →ₗ[ℝ] E),
    IsCascade L K σ m → ∀ V : Finset (E →ₗ[ℝ] E), V.card ≤ Nc → 0 ∉ V →
      (∀ ℓ < L, ∀ w s k, 1 ≤ k → s + k ≤ K → prod (m ℓ w) s k ∈ V) → ∀ a : Fin r,
        ∃ w w' : ℕ → Letter r, act w 0 K a ≠ act w' 0 K a ∧ ∀ ℓ < L, σ ℓ w K = σ ℓ w' K

theorem confused_zero (Nc r K : ℕ) (hr : 2 ≤ r) (hK : 1 ≤ K) : Confused E Nc 0 r K := by
  intro σ m _ V _ _ _ a
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  refine ⟨fun _ _ => ⟨0, by omega⟩, fun _ _ => ⟨1, by omega⟩, ?_, fun ℓ hℓ => absurd hℓ (by omega)⟩
  simp [act]

variable [FiniteDimensional ℝ E]

theorem confused_step (Nc L r K' : ℕ) (hD : 1 ≤ finrank ℝ E)
    (hr : (L + 1) * finrank ℝ E + 2 ≤ r) (hK' : Confused E Nc L (r - finrank ℝ E) K') :
    ∃ K₀, ∀ K ≥ K₀, Confused E Nc (L + 1) r K := by
  classical
  set D := finrank ℝ E with hDdef
  set r' := r - D with hr'
  have hDr : D + 2 ≤ r := by
    have := Nat.mul_le_mul (show 1 ≤ L + 1 by omega) (le_refl D)
    omega
  -- lists of moves for each possible defect
  have hmoves : ∀ j : ℕ, ∃ B : ℕ, j < D → 1 ≤ B ∧ ∃ ι : Fin r' → Fin (r - j),
      Function.Injective ι ∧ ∀ g : Fin r' → Fin r', ∃ l, l.length = B ∧ ev l ∘ ι = ι ∘ g := by
    intro j
    by_cases hj : j < D
    · have hι : Function.Injective (Fin.castLE (show r' ≤ r - j by omega)) :=
        Fin.castLE_injective _
      obtain ⟨B, h1, h2⟩ := exists_length hι (b := ⟨r', by omega⟩) (fun x h => by
        have h3 := congrArg Fin.val h
        have h4 := x.2
        simp only [Fin.val_castLE] at h3
        omega)
      exact ⟨B, fun _ => ⟨h1, _, hι, h2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose B hB using hmoves
  set Bm := (Finset.range D).sup B with hBm
  set Nb := max 1 (Nc ^ (r * r)) with hNb
  set n := K' * (Bm * Nb) + 1 with hn
  refine ⟨chunkLength n D + 1, fun K hK σ m C V hVc hV0 hV a => ?_⟩
  -- the first layer
  let μ : ℕ → Letter r → E →ₗ[ℝ] E := fun i f => m 0 (fun _ => f) i
  have hμ : ∀ w s k, s + k ≤ K → mul μ w s k = prod (m 0 w) s k := fun w s k hk =>
    prod_congr fun i _ h2 => C.dep 0 (by omega) _ _ i (by omega) rfl
      fun ℓ' h => absurd h (by omega)
  have hkpos : 1 ≤ chunkLength n D := by
    obtain ⟨j, hj⟩ : ∃ j, D = j + 1 := ⟨D - 1, by omega⟩
    rw [hj, chunkLength]
    exact Nat.mul_pos (by omega) (by omega)
  have hbound : RankBound μ (r - D) 1 1 (chunkLength n D) := by
    intro w _
    rw [hμ w _ _ (by omega)]
    have h1 := hV 0 (by omega) w 1 (chunkLength n D) hkpos (by omega)
    have h2 : prod (m 0 w) 1 (chunkLength n D) ≠ 0 := fun h => hV0 (h ▸ h1)
    unfold rk
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    exact h2
  obtain ⟨j, hj, R, s, ℓ, hs, hsn, Ch⟩ := exists_chunks μ n D 1 1 (chunkLength n D) le_rfl hbound
    (by omega)
  obtain ⟨hB1, ι, hι, hl⟩ := hB j hj
  obtain ⟨ω, y, z, F⟩ := Ch.exists_frame (by omega)
  choose l hlen hlev using hl
  have hBle : B j ≤ Bm := Finset.le_sup (f := B) (Finset.mem_range.mpr hj)
  set H := B j * Nb with hH
  have hNb1 : 1 ≤ Nb := le_max_left _ _
  have hHpos : 1 ≤ H := Nat.mul_pos hB1 hNb1
  have hHn : K' * H < n := by
    have : K' * H ≤ K' * (Bm * Nb) := Nat.mul_le_mul le_rfl (Nat.mul_le_mul hBle le_rfl)
    omega
  have hVframe : ∀ w k, 1 ≤ k → k ≤ n * (ℓ + 1) → mul μ w s k ∈ V := by
    intro w k h1 h2
    rw [hμ w _ _ (by omega)]
    exact hV 0 (by omega) w s k h1 (by omega)
  have hcol : V.card ^ ((r - j) * (r - j)) ≤ Nb := by
    have h1 : 1 ≤ V.card :=
      Finset.card_pos.mpr ⟨_, hV 0 (by omega) (fun _ => id) 0 1 le_rfl (by omega)⟩
    calc V.card ^ ((r - j) * (r - j)) ≤ Nc ^ ((r - j) * (r - j)) := Nat.pow_le_pow_left hVc _
      _ ≤ Nc ^ (r * r) := Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      _ ≤ Nb := le_max_right _ _
  -- words for the letters of the remaining layers
  have hX : ∀ (i : ℕ) (g : Letter r'), ∃ X : ℕ → Letter r, i < K' →
      (∀ x, act X (pos s ℓ (i * H)) (H * (ℓ + 1)) (z (i * H) (ι x)) =
        z (i * H + H) (ι (g x))) ∧
      mul μ X (pos s ℓ (i * H)) (H * (ℓ + 1)) ∘ₗ base μ s ℓ ω y z (i * H) =
        base μ s ℓ ω y z (i * H + H) := by
    intro i g
    by_cases hi : i < K'
    · have h1 := Nat.mul_le_mul (show i + 1 ≤ K' by omega) (le_refl H)
      rw [add_mul, one_mul] at h1
      obtain ⟨M, ⟨X, h2, h3⟩, h4⟩ := F.real_list V hVframe Nb hNb1 hcol (l g) (i * H)
        (by rw [hlen]; omega)
      rw [hlen] at h2 h3 h4
      refine ⟨X, fun _ => ⟨fun x => ?_, by rw [← hH] at h3 h4; rw [h3, h4]⟩⟩
      rw [← hH] at h2
      rw [h2]
      exact congrArg _ (congrFun (hlev g) x)
    · exact ⟨fun _ => id, fun h => absurd h hi⟩
  choose X hX using hX
  set T := H * (ℓ + 1) with hT
  have hTpos : 0 < T := Nat.mul_pos hHpos (by omega)
  let a' : Fin r' := ⟨0, by omega⟩
  let b : ℕ → ℕ := fun i => s + ℓ + i * T
  have hb : ∀ i, pos s ℓ (i * H) = b i := by
    intro i
    simp only [pos, b, hT]
    ring
  have hbs : ∀ i, b (i + 1) = b i + T := by
    intro i
    simp only [b]
    ring
  have hbK : ∀ i ≤ K', b i ≤ K := by
    intro i hi
    have h1 := Nat.mul_le_mul (show i * H + 1 ≤ n by
      have := Nat.mul_le_mul hi (le_refl H); omega) (le_refl (ℓ + 1))
    have h2 : b i + 1 = s + (i * H + 1) * (ℓ + 1) := by
      simp only [b, hT]
      ring
    omega
  let ex : (ℕ → Letter r') → ℕ → Letter r := fun w =>
    join s (fun _ _ => y 0 (ι a')) (join (s + ℓ) (ω 0) fun p =>
      if (p - (s + ℓ)) / T < K' then X ((p - (s + ℓ)) / T) (w ((p - (s + ℓ)) / T)) p else id)
  have hhead : ∀ w w' p, p < s + ℓ → ex w p = ex w' p := by
    intro w w' p hp
    simp only [ex, join]
    split_ifs <;> rfl
  have hmid : ∀ w, ∀ i < K', ∀ p, b i ≤ p → p < b i + T → ex w p = X i (w i) p := by
    intro w i hi p h1 h2
    have h3 : (p - (s + ℓ)) / T = i := by
      have h4 : p - (s + ℓ) = (p - b i) + i * T := by simp only [b] at h1 ⊢; omega
      rw [h4, Nat.add_mul_div_right _ _ hTpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have h5 : s + ℓ ≤ p := by simp only [b] at h1; omega
    simp only [ex, join]
    rw [if_neg (by omega), if_neg (by omega), h3, if_pos hi]
  have htail : ∀ w p, b K' ≤ p → ex w p = id := by
    intro w p h1
    have h5 : s + ℓ + K' * T ≤ p := h1
    have h3 : K' ≤ (p - (s + ℓ)) / T := by
      rw [Nat.le_div_iff_mul_le hTpos]
      omega
    simp only [ex, join]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  -- the pointer
  have hptr : ∀ w, ∀ i ≤ K', act (ex w) 0 (b i) a = z (i * H) (ι (act w 0 i a')) := by
    intro w i
    induction i with
    | zero =>
      intro _
      have h1 : act (ex w) 0 (s + ℓ) = act (ω 0) s ℓ ∘ act (fun _ _ => y 0 (ι a')) 0 s := by
        rw [act_add, Nat.zero_add]
        congr 1
        · refine act_congr fun p h1 h2 => ?_
          simp only [ex, join]
          rw [if_neg (by omega), if_pos h2]
        · refine act_congr fun p h1 h2 => ?_
          simp only [ex, join]
          rw [if_pos (by omega)]
      have h2 : act (fun _ _ => y 0 (ι a') : ℕ → Letter r) 0 s a = y 0 (ι a') := by
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        rfl
      have h3 := F.act 0 (by omega) (ι a')
      rw [Nat.zero_mul, Nat.add_zero] at h3
      simp only [b, Nat.zero_mul, Nat.add_zero]
      rw [h1, Function.comp_apply, h2, h3]
      rfl
    | succ i ih =>
      intro hi
      have h1 : act (ex w) (b i) T = act (X i (w i)) (b i) T :=
        act_congr fun p h1 h2 => hmid w i (by omega) p h1 h2
      have h2 := (hX i (w i) (by omega)).1 (act w 0 i a')
      rw [hb] at h2
      rw [hbs, act_add, Function.comp_apply, ih (by omega), Nat.zero_add, h1, h2, add_mul, one_mul]
      simp only [act, Nat.zero_add, Function.comp_apply]
  -- the first layer at the boundaries
  let x₀ : E := σ 0 (ex fun _ => id) s
  have hstart : ∀ ℓ' < L + 1, ∀ w w', σ ℓ' (ex w) (s + ℓ) = σ ℓ' (ex w') (s + ℓ) := by
    intro ℓ' hℓ' w w'
    have := C.state_congr (w := ex w) (w' := ex w') (s := 0) (k := s + ℓ) (n := L + 1) le_rfl
      (by have := hbK 0 (by omega); simp only [b] at this; omega)
      (fun i _ h2 => hhead w w' i (by omega))
      (fun ℓ'' h'' => C.init ℓ'' h'' _ _) (s + ℓ) le_rfl ℓ' hℓ'
    rwa [Nat.zero_add] at this
  have hfirst : ∀ w, ∀ i ≤ K', σ 0 (ex w) (b i) = base μ s ℓ ω y z (i * H) x₀ := by
    intro w i
    induction i with
    | zero =>
      intro _
      have hle : s + ℓ ≤ K := by have := hbK 0 (by omega); simp only [b] at this; omega
      simp only [b, Nat.zero_mul, Nat.add_zero]
      rw [hstart 0 (by omega) w fun _ => id, C.state_add (by omega) _ s ℓ hle, ← hμ _ _ _ hle]
      have : mul μ (ex fun _ => id) s ℓ = mul μ (ω 0) s ℓ := prod_congr fun p h1 h2 => by
        simp only [ex, join]
        rw [if_neg (by omega), if_pos h2]
      rw [this]
      rfl
    | succ i ih =>
      intro hi
      have hle : b i + T ≤ K := by rw [← hbs]; exact hbK _ hi
      have h1 : mul μ (ex w) (b i) T = mul μ (X i (w i)) (b i) T := prod_congr fun p h1 h2 => by
        rw [hmid w i (by omega) p h1 h2]
      have h2 := (hX i (w i) (by omega)).2
      rw [hb] at h2
      rw [hbs, C.state_add (by omega) _ _ _ hle, ← hμ _ _ _ hle, ih (by omega), h1, add_mul,
        one_mul, ← h2]
      rfl
  -- the remaining layers
  have hsub : IsCascade L K' (fun ℓ' w i => σ (ℓ' + 1) (ex w) (b i))
      (fun ℓ' w i => prod (m (ℓ' + 1) (ex w)) (b i) T) := by
    refine ⟨fun ℓ' h w w' => ?_, fun ℓ' h w i hi => ?_, fun ℓ' h w w' i hi hw hlow => ?_⟩
    · simp only [b, Nat.zero_mul, Nat.add_zero]
      exact hstart (ℓ' + 1) (by omega) w w'
    · simp only [hbs]
      exact C.state_add (by omega) _ _ _ (by rw [← hbs]; exact hbK _ hi)
    · refine C.prod_congr (by omega) (by rw [← hbs]; exact hbK _ hi) (fun p h1 h2 => ?_)
        fun ℓ'' h'' => ?_
      · rw [hmid w i hi p h1 h2, hmid w' i hi p h1 h2, hw]
      · cases ℓ'' with
        | zero => rw [hfirst w i hi.le, hfirst w' i hi.le]
        | succ ℓ'' => exact hlow ℓ'' (by omega)
  obtain ⟨w, w', hne, hst⟩ := hK' _ _ hsub V hVc hV0 (fun ℓ' h w p k h1 h2 => by
    simp only [b]
    rw [prod_blocks]
    refine hV (ℓ' + 1) (by omega) _ _ _ (Nat.mul_pos h1 hTpos) ?_
    have h3 := hbK _ h2
    simp only [b, add_mul] at h3
    omega) a'
  have hend : b K' + (K - b K') = K := by have := hbK K' le_rfl; omega
  refine ⟨ex w, ex w', ?_, ?_⟩
  · have h1 : ∀ v, act (ex v) 0 K a = z (K' * H) (ι (act v 0 K' a')) := by
      intro v
      rw [← hptr v K' le_rfl]
      have h2 : act (ex v) 0 (b K' + (K - b K')) = act (ex v) 0 (b K') := by
        rw [act_add, act_id (s := 0 + b K') fun p h3 _ => htail v p (by omega)]
        rfl
      rw [hend] at h2
      rw [h2]
    rw [h1, h1]
    exact fun h => hne (hι (F.inj (K' * H) hHn h))
  · intro ℓ' hℓ'
    have := C.state_congr (w := ex w) (w' := ex w') (s := b K') (k := K - b K') (n := L + 1)
      le_rfl (by omega) (fun i h1 _ => by rw [htail w i h1, htail w' i h1])
      (fun ℓ'' h'' => by
        cases ℓ'' with
        | zero => rw [hfirst w K' le_rfl, hfirst w' K' le_rfl]
        | succ ℓ'' => exact hst ℓ'' (by omega)) (K - b K') le_rfl ℓ' hℓ'
    rwa [hend] at this

/-- The elimination of all layers. -/
theorem confused (Nc : ℕ) (hD : 1 ≤ finrank ℝ E) : ∀ (L r : ℕ), L * finrank ℝ E + 2 ≤ r →
    ∃ K₀, ∀ K ≥ K₀, Confused E Nc L r K
  | 0, r, hr => ⟨1, fun K hK => confused_zero Nc r K (by omega) hK⟩
  | L + 1, r, hr => by
    obtain ⟨K', hK'⟩ := confused Nc hD L (r - finrank ℝ E) (by
      rw [add_mul, one_mul] at hr
      omega)
    exact confused_step Nc L r K' hD hr (hK' K' le_rfl)

end

end SsmOneFamily
