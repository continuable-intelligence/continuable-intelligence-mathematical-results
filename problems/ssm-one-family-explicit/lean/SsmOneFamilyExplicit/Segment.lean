import SsmOneFamilyExplicit.Rank
import SsmOneFamilyExplicit.Moves

set_option autoImplicit false

/-!
# Segments on which the first layer stands still

Inside a chunk structure the letters at the free positions are read as maps of `q` points. Among
sufficiently many free positions two are such that every constant word of moves between them
transports the states of the first layer exactly as the word of identities does.
-/

namespace SsmOneFamilyExplicit

open Moves

/-- Two words joined at a position. -/
def join {r : ℕ} (c : ℕ) (w w' : ℕ → Letter r) (i : ℕ) : Letter r := if i < c then w i else w' i

theorem act_join {r : ℕ} (w w' : ℕ → Letter r) (s k l : ℕ) :
    act (join (s + k) w w') s (k + l) = act w' (s + k) l ∘ act w s k := by
  rw [act_add]
  congr 1
  · exact act_congr fun i h1 _ => if_neg (by omega)
  · exact act_congr fun i _ h2 => if_pos h2

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}

theorem mul_join (μ : ℕ → Letter r → E →ₗ[ℝ] E) (w w' : ℕ → Letter r) (s k l : ℕ) :
    mul μ (join (s + k) w w') s (k + l) = mul μ w' (s + k) l ∘ₗ mul μ w s k := by
  unfold mul
  rw [prod_add]
  congr 1
  · exact prod_congr fun i h1 _ => by rw [join, if_neg (by omega)]
  · exact prod_congr fun i _ h2 => by rw [join, if_pos h2]

/-- Words and labels for a chunk structure: `ω k` is the word on chunk `k`, it takes the points
`y k x` to the points `z k x`. -/
structure Frame (μ : ℕ → Letter r → E →ₗ[ℝ] E) (n q R s ℓ : ℕ) (ω : ℕ → ℕ → Letter r)
    (y z : ℕ → Fin q → Fin r) : Prop where
  bound : RankBound μ (q - 1) R s (n * (ℓ + 1))
  rank : ∀ k < n, rk (mul μ (ω k) (s + k * (ℓ + 1)) ℓ) ≤ R
  act : ∀ k < n, ∀ x, act (ω k) (s + k * (ℓ + 1)) ℓ (y k x) = z k x
  inj : ∀ k < n, Function.Injective (z k)

theorem Chunks.exists_frame {μ : ℕ → Letter r → E →ₗ[ℝ] E} {n q R s ℓ : ℕ}
    (C : Chunks μ n q R s ℓ) (hr : 0 < r) : ∃ ω y z, Frame μ n q R s ℓ ω y z := by
  have h : ∀ k, ∃ (w : ℕ → Letter r) (y : Fin q → Fin r), k < n →
      rk (mul μ w (s + k * (ℓ + 1)) ℓ) ≤ R ∧
        Function.Injective (SsmOneFamilyExplicit.act w (s + k * (ℓ + 1)) ℓ ∘ y) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨w, h1, h2⟩ := C.chunk k hk
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq h1
      have h3 : ∀ x : Fin q, ∃ a, SsmOneFamilyExplicit.act w (s + k * (ℓ + 1)) ℓ a =
          (T.equivFinOfCardEq hTc).symm x := by
        intro x
        obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (hT ((T.equivFinOfCardEq hTc).symm x).2)
        exact ⟨a, ha⟩
      choose y hy using h3
      refine ⟨w, y, fun _ => ⟨h2, fun x x' hx => ?_⟩⟩
      simp only [Function.comp_apply, hy] at hx
      exact (T.equivFinOfCardEq hTc).symm.injective (Subtype.ext hx)
    · exact ⟨fun _ => id, fun _ => ⟨0, hr⟩, fun h => absurd h hk⟩
  choose ω y hω using h
  exact ⟨ω, y, fun k => SsmOneFamilyExplicit.act (ω k) (s + k * (ℓ + 1)) ℓ ∘ y k, C.bound,
    fun k hk => (hω k hk).1, fun _ _ _ => rfl, fun k hk => (hω k hk).2⟩

variable [FiniteDimensional ℝ E] {μ : ℕ → Letter r → E →ₗ[ℝ] E} {n q R s ℓ : ℕ}
  {ω : ℕ → ℕ → Letter r} {y z : ℕ → Fin q → Fin r}

/-- The free position after chunk `k`. -/
def pos (s ℓ k : ℕ) : ℕ := s + k * (ℓ + 1) + ℓ

theorem pos_add (s ℓ k j : ℕ) : pos s ℓ (k + j) = pos s ℓ k + j * (ℓ + 1) := by
  simp only [pos]
  ring

/-- The letter at the free position `k` that acts as `φ` on the labels. -/
noncomputable def gap (y z : ℕ → Fin q → Fin r) (k : ℕ) (φ : Letter q) : Letter r :=
  Function.extend (z k) (y (k + 1) ∘ φ) id

/-- The word from the free position `k` to the end of chunk `k + 1`. -/
noncomputable def gapWord (s ℓ : ℕ) (ω : ℕ → ℕ → Letter r) (y z : ℕ → Fin q → Fin r) (k : ℕ)
    (φ : Letter q) : ℕ → Letter r :=
  join (pos s ℓ k + 1) (fun _ => gap y z k φ) (ω (k + 1))

/-- Its product. -/
noncomputable def gapMap (μ : ℕ → Letter r → E →ₗ[ℝ] E) (s ℓ : ℕ) (ω : ℕ → ℕ → Letter r)
    (y z : ℕ → Fin q → Fin r) (k : ℕ) (φ : Letter q) : E →ₗ[ℝ] E :=
  mul μ (gapWord s ℓ ω y z k φ) (pos s ℓ k) (ℓ + 1)

theorem pos_succ (s ℓ k : ℕ) : pos s ℓ k + 1 = s + (k + 1) * (ℓ + 1) := by
  simp only [pos]
  ring

omit [FiniteDimensional ℝ E] in
theorem Frame.gapWord_act (F : Frame μ n q R s ℓ ω y z) {k : ℕ} (hk : k + 1 < n) (φ : Letter q)
    (x : Fin q) : SsmOneFamilyExplicit.act (gapWord s ℓ ω y z k φ) (pos s ℓ k) (ℓ + 1) (z k x) =
      z (k + 1) (φ x) := by
  rw [add_comm ℓ 1, gapWord, act_join, Function.comp_apply, pos_succ]
  have h : SsmOneFamilyExplicit.act (fun _ => gap y z k φ) (pos s ℓ k) 1 (z k x) =
      y (k + 1) (φ x) := by
    change gap y z k φ (z k x) = _
    rw [gap, (F.inj k (by omega)).extend_apply]
    rfl
  rw [h, F.act (k + 1) hk]

omit [FiniteDimensional ℝ E] in
theorem gapMap_eq (k : ℕ) (φ : Letter q) : gapMap μ s ℓ ω y z k φ =
    mul μ (ω (k + 1)) (s + (k + 1) * (ℓ + 1)) ℓ ∘ₗ mul μ (fun _ => gap y z k φ) (pos s ℓ k) 1 := by
  have h := mul_join μ (fun _ => gap y z k φ) (ω (k + 1)) (pos s ℓ k) 1 ℓ
  rw [pos_succ] at h
  rw [gapMap, gapWord, pos_succ, add_comm ℓ 1, add_comm 1 ℓ, ← h, add_comm 1 ℓ]

/-- The range of the product of chunk `k`. -/
def rng (μ : ℕ → Letter r → E →ₗ[ℝ] E) (s ℓ : ℕ) (ω : ℕ → ℕ → Letter r) (k : ℕ) :
    Submodule ℝ E :=
  LinearMap.range (mul μ (ω k) (s + k * (ℓ + 1)) ℓ)

omit [FiniteDimensional ℝ E] in
theorem gapMap_mem (k : ℕ) (φ : Letter q) (v : E) :
    gapMap μ s ℓ ω y z k φ v ∈ rng μ s ℓ ω (k + 1) := by
  rw [gapMap_eq]
  exact ⟨_, rfl⟩

theorem Frame.gapMap_inj (F : Frame μ n q R s ℓ ω y z) {k : ℕ} (hk : k + 1 < n) (φ : Letter q)
    (hφ : q - 1 ≤ (Finset.univ.image φ).card) {v v' : E} (hv : v ∈ rng μ s ℓ ω k)
    (hv' : v' ∈ rng μ s ℓ ω k) (h : gapMap μ s ℓ ω y z k φ v = gapMap μ s ℓ ω y z k φ v') :
    v = v' := by
  refine injOn_of_rk ?_ hv hv' h
  refine (F.rank k (by omega)).trans ?_
  rw [gapMap, show pos s ℓ k = s + k * (ℓ + 1) + ℓ from rfl, ← mul_join]
  have hlen := Nat.mul_le_mul (show k + 2 ≤ n by omega) (le_refl (ℓ + 1))
  have e : (k + 2) * (ℓ + 1) = k * (ℓ + 1) + ℓ + (ℓ + 1) + 1 := by ring
  refine F.bound.sub (by omega) (by omega) _ (hφ.trans ?_)
  unfold size
  rw [act_join, ← Finset.card_image_of_injective _ (F.inj (k + 1) hk)]
  refine Finset.card_le_card fun a ha => ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and] at ha ⊢
  obtain ⟨x, rfl⟩ := ha
  refine ⟨y k x, ?_⟩
  rw [Function.comp_apply, F.act k (by omega)]
  exact F.gapWord_act hk φ x

/-- The product along a word of letters at the free positions `k, …, k + j - 1`. -/
noncomputable def chain (μ : ℕ → Letter r → E →ₗ[ℝ] E) (s ℓ : ℕ) (ω : ℕ → ℕ → Letter r)
    (y z : ℕ → Fin q → Fin r) (Φ : ℕ → Letter q) : ℕ → ℕ → E →ₗ[ℝ] E :=
  prod fun k => gapMap μ s ℓ ω y z k (Φ k)

/-- Some word from the free position `k` to the free position `k + j` acts as `φ` on the labels
and has the product `M`. -/
def Real (μ : ℕ → Letter r → E →ₗ[ℝ] E) (s ℓ : ℕ) (z : ℕ → Fin q → Fin r) (k j : ℕ)
    (φ : Letter q) (M : E →ₗ[ℝ] E) : Prop :=
  ∃ w : ℕ → Letter r,
    (∀ x, SsmOneFamilyExplicit.act w (pos s ℓ k) (j * (ℓ + 1)) (z k x) = z (k + j) (φ x)) ∧
      mul μ w (pos s ℓ k) (j * (ℓ + 1)) = M

omit [FiniteDimensional ℝ E] in
theorem Real.append {k j j' : ℕ} {φ φ' : Letter q} {M M' : E →ₗ[ℝ] E}
    (h : Real μ s ℓ z k j φ M) (h' : Real μ s ℓ z (k + j) j' φ' M') :
    Real μ s ℓ z k (j + j') (φ' ∘ φ) (M' ∘ₗ M) := by
  obtain ⟨w, h1, h2⟩ := h
  obtain ⟨w', h3, h4⟩ := h'
  rw [pos_add] at h3 h4
  refine ⟨join (pos s ℓ k + j * (ℓ + 1)) w w', fun x => ?_, ?_⟩
  · rw [add_mul, act_join, Function.comp_apply, h1, h3, ← add_assoc]
    rfl
  · rw [add_mul, mul_join, h2, h4]

omit [FiniteDimensional ℝ E] in
theorem Frame.real_chain (F : Frame μ n q R s ℓ ω y z) (Φ : ℕ → Letter q) (k j : ℕ)
    (hj : k + j < n) :
    Real μ s ℓ z k j (SsmOneFamilyExplicit.act Φ k j) (chain μ s ℓ ω y z Φ k j) := by
  induction j with
  | zero =>
    refine ⟨fun _ => id, fun x => ?_, ?_⟩
    · rw [Nat.zero_mul]
      rfl
    · rw [Nat.zero_mul]
      rfl
  | succ j ih =>
    refine (ih (by omega)).append ⟨gapWord s ℓ ω y z (k + j) (Φ (k + j)), fun x => ?_, ?_⟩
    · rw [one_mul]
      exact F.gapWord_act (by omega) _ x
    · rw [one_mul]
      rfl

omit [FiniteDimensional ℝ E] in
theorem chain_mem (Φ : ℕ → Letter q) (k j : ℕ) (hj : 1 ≤ j) (v : E) :
    chain μ s ℓ ω y z Φ k j v ∈ rng μ s ℓ ω (k + j) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact gapMap_mem _ _ _

theorem Frame.chain_inj (F : Frame μ n q R s ℓ ω y z) (Φ : ℕ → Letter q)
    (hΦ : ∀ k, q - 1 ≤ (Finset.univ.image (Φ k)).card) {k : ℕ} {v v' : E}
    (hv : v ∈ rng μ s ℓ ω k) (hv' : v' ∈ rng μ s ℓ ω k) (j : ℕ) (hj : k + j < n)
    (h : chain μ s ℓ ω y z Φ k j v = chain μ s ℓ ω y z Φ k j v') : v = v' := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have hm : ∀ u ∈ rng μ s ℓ ω k, chain μ s ℓ ω y z Φ k j u ∈ rng μ s ℓ ω (k + j) := by
      intro u hu
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact hu
      · exact chain_mem Φ k j hj0 u
    exact ih (by omega) (F.gapMap_inj (by omega) (Φ (k + j)) (hΦ _) (hm v hv) (hm v' hv') h)

/-- The product from the start to the free position `k` with identities at the free positions. -/
noncomputable def base (μ : ℕ → Letter r → E →ₗ[ℝ] E) (s ℓ : ℕ) (ω : ℕ → ℕ → Letter r)
    (y z : ℕ → Fin q → Fin r) (k : ℕ) : E →ₗ[ℝ] E :=
  chain μ s ℓ ω y z (fun _ => id) 0 k ∘ₗ mul μ (ω 0) s ℓ

omit [FiniteDimensional ℝ E] in
theorem base_add (k j : ℕ) : base μ s ℓ ω y z (k + j) =
    chain μ s ℓ ω y z (fun _ => id) k j ∘ₗ base μ s ℓ ω y z k := by
  unfold base chain
  rw [prod_add, Nat.zero_add]
  rfl

omit [FiniteDimensional ℝ E] in
theorem base_mem (k : ℕ) (hk : 1 ≤ k) (v : E) :
    base μ s ℓ ω y z k v ∈ rng μ s ℓ ω k := by
  have := chain_mem (μ := μ) (s := s) (ℓ := ℓ) (ω := ω) (y := y) (z := z) (fun _ => id) 0 k hk
    (mul μ (ω 0) s ℓ v)
  rwa [Nat.zero_add] at this

omit [FiniteDimensional ℝ E] in
/-- The products from the start are products of words. -/
theorem Frame.chain_base (F : Frame μ n q R s ℓ ω y z) (Φ : ℕ → Letter q) (k : ℕ) (hk : k < n) :
    ∃ w, mul μ w s (ℓ + k * (ℓ + 1)) = chain μ s ℓ ω y z Φ 0 k ∘ₗ mul μ (ω 0) s ℓ := by
  obtain ⟨w, -, hw⟩ := F.real_chain Φ 0 k (by omega)
  refine ⟨join (s + ℓ) (ω 0) w, ?_⟩
  rw [mul_join, ← hw, pos, Nat.zero_mul]
  rfl

/-- A block of free positions contains a segment on which constant words of moves transport the
states as identities do. -/
theorem Frame.exists_segment (F : Frame μ n q R s ℓ ω y z) (V : Finset (E →ₗ[ℝ] E))
    (hV : ∀ w k, 1 ≤ k → k ≤ n * (ℓ + 1) → mul μ w s k ∈ V) (β N : ℕ) (hN : 1 ≤ N)
    (hc : V.card ^ (q * q) ≤ N) (hn : β + N < n) :
    ∃ a b, a < b ∧ b ≤ N ∧ ∀ e, chain μ s ℓ ω y z (fun _ => mv e) (β + a) (b - a) ∘ₗ
      base μ s ℓ ω y z (β + a) = base μ s ℓ ω y z (β + b) := by
  classical
  have hlen := Nat.mul_le_mul (show β + N + 1 ≤ n by omega) (le_refl (ℓ + 1))
  have hmem : ∀ (a : Fin (N + 1)) (e : Fin q × Fin q),
      chain μ s ℓ ω y z (fun _ => mv (some e)) (β + a) (N - a) ∘ₗ base μ s ℓ ω y z (β + a) ∈ V := by
    intro a e
    obtain ⟨w, hw⟩ := F.chain_base (fun k => if k < β + a then id else mv (some e)) (β + N) hn
    have h1 : chain μ s ℓ ω y z (fun k => if k < β + a then id else mv (some e)) 0 (β + N) =
        chain μ s ℓ ω y z (fun _ => mv (some e)) (β + a) (N - a) ∘ₗ
          chain μ s ℓ ω y z (fun _ => id) 0 (β + a) := by
      have ha := a.2
      rw [show β + N = β + a + (N - a) by omega]
      unfold chain
      rw [prod_add, Nat.zero_add]
      congr 1
      · exact prod_congr fun i h1 _ => by
          simp only [if_neg (show ¬ i < β + a by omega)]
      · exact prod_congr fun i _ h2 => by
          simp only [if_pos (show i < β + a by omega)]
    rw [h1, LinearMap.comp_assoc] at hw
    rw [base, ← hw]
    refine hV _ _ ?_ ?_
    · have := Nat.mul_le_mul (show 1 ≤ β + N by omega) (show 1 ≤ ℓ + 1 by omega)
      omega
    · have e1 : (β + N + 1) * (ℓ + 1) = (β + N) * (ℓ + 1) + ℓ + 1 := by ring
      omega
  let col : Fin (N + 1) → (Fin q × Fin q → V) := fun a e => ⟨_, hmem a e⟩
  obtain ⟨a, b, hab, hcol⟩ : ∃ a b, a ≠ b ∧ col a = col b := by
    refine Fintype.exists_ne_map_eq_of_card_lt col ?_
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨a, b, hab, hcol⟩ : ∃ a b : Fin (N + 1), a < b ∧ col a = col b := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hcol⟩
    · exact ⟨b, a, h, hcol.symm⟩
  have hab' : (a : ℕ) < b := hab
  have hb := b.2
  refine ⟨a, b, hab', by omega, fun e => ?_⟩
  cases e with
  | none =>
    have := base_add (μ := μ) (s := s) (ℓ := ℓ) (ω := ω) (y := y) (z := z) (β + a) (b - a)
    rw [show β + (a : ℕ) + (b - a) = β + b by omega] at this
    exact this.symm
  | some e =>
    have h1 := congrArg Subtype.val (congrFun hcol e)
    simp only [col] at h1
    refine LinearMap.ext fun v => ?_
    have h2 := LinearMap.congr_fun h1 v
    have h3 : chain μ s ℓ ω y z (fun _ => mv (some e)) (β + a) (N - a) =
        chain μ s ℓ ω y z (fun _ => mv (some e)) (β + b) (N - b) ∘ₗ
          chain μ s ℓ ω y z (fun _ => mv (some e)) (β + a) (b - a) := by
      unfold chain
      rw [show N - (a : ℕ) = (b - a) + (N - b) by omega, prod_add,
        show β + (a : ℕ) + (b - a) = β + b by omega]
    rw [h3] at h2
    have h4 := chain_mem (μ := μ) (s := s) (ℓ := ℓ) (ω := ω) (y := y) (z := z)
      (fun _ => mv (some e)) (β + a) (b - a) (by omega) (base μ s ℓ ω y z (β + a) v)
    rw [show β + (a : ℕ) + (b - a) = β + b by omega] at h4
    exact F.chain_inj _ (fun _ => card_image_mv _) h4 (base_mem _ (by omega) v) _ (by omega) h2

theorem act_const_mv (e : Option (Fin q × Fin q)) (k j : ℕ) (hj : 1 ≤ j) :
    SsmOneFamilyExplicit.act (fun _ => mv e) k j = mv e := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rfl
    · rw [SsmOneFamilyExplicit.act, ih h, mv_idem]

/-- A block realises each move with the transport of the identities. -/
theorem Frame.real_move (F : Frame μ n q R s ℓ ω y z) (V : Finset (E →ₗ[ℝ] E))
    (hV : ∀ w k, 1 ≤ k → k ≤ n * (ℓ + 1) → mul μ w s k ∈ V) (β N : ℕ) (hN : 1 ≤ N)
    (hc : V.card ^ (q * q) ≤ N) (hn : β + N < n) (e : Option (Fin q × Fin q)) :
    ∃ M, Real μ s ℓ z β N (mv e) M ∧
      M ∘ₗ base μ s ℓ ω y z β = base μ s ℓ ω y z (β + N) := by
  obtain ⟨a, b, hab, hb, h⟩ := F.exists_segment V hV β N hN hc hn
  have h1 := F.real_chain (fun _ => id) β a (by omega)
  have h2 := F.real_chain (fun _ => mv e) (β + a) (b - a) (by omega)
  have h3 := F.real_chain (fun _ => id) (β + b) (N - b) (by omega)
  rw [act_id fun _ _ _ => rfl] at h1 h3
  rw [act_const_mv e _ _ (by omega)] at h2
  have h4 := h1.append h2
  rw [show a + (b - a) = b by omega] at h4
  have h5 := h4.append h3
  rw [show b + (N - b) = N by omega] at h5
  refine ⟨_, h5, ?_⟩
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← base_add, h e, ← base_add,
    show β + b + (N - b) = β + N by omega]

/-- A list of moves is realised by consecutive blocks. -/
theorem Frame.real_list (F : Frame μ n q R s ℓ ω y z) (V : Finset (E →ₗ[ℝ] E))
    (hV : ∀ w k, 1 ≤ k → k ≤ n * (ℓ + 1) → mul μ w s k ∈ V) (N : ℕ) (hN : 1 ≤ N)
    (hc : V.card ^ (q * q) ≤ N) : ∀ (l : List (Option (Fin q × Fin q))) (β : ℕ),
      β + l.length * N < n → ∃ M, Real μ s ℓ z β (l.length * N) (ev l) M ∧
        M ∘ₗ base μ s ℓ ω y z β = base μ s ℓ ω y z (β + l.length * N)
  | [], β, hn => by
    refine ⟨LinearMap.id, ⟨fun _ => id, fun x => ?_, ?_⟩, ?_⟩
    · rw [List.length_nil, Nat.zero_mul, Nat.zero_mul]
      rfl
    · rw [List.length_nil, Nat.zero_mul, Nat.zero_mul]
      rfl
    · rw [List.length_nil, Nat.zero_mul]
      rfl
  | e :: l, β, hn => by
    rw [List.length_cons, add_mul, one_mul] at hn ⊢
    obtain ⟨M, h1, h2⟩ := F.real_move V hV β N hN hc (by omega) e
    obtain ⟨M', h3, h4⟩ := Frame.real_list F V hV N hN hc l (β + N) (by omega)
    refine ⟨M' ∘ₗ M, ?_, ?_⟩
    · rw [add_comm (l.length * N) N]
      exact h1.append h3
    · rw [LinearMap.comp_assoc, h2, h4, add_assoc, add_comm N]

end

end SsmOneFamilyExplicit
