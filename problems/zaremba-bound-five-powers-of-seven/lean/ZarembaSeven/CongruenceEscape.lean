import ZarembaSeven.QuotientPairGirth
import Mathlib.Data.Fintype.Vector
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace ZarembaSeven

open scoped MatrixGroups Pointwise

/-! Words in g, h in a coset of a congruence kernel of SL(2, ℤ / 7 ^ (a + 1)).

The reduction modulo 7 ^ n of the words in g, h is injective on the words of reduced length at
most k when 2467 ^ (2 k) + 1 < 7 ^ n (wordRed_injOn, from quotientPair_girth). A reduced word
of length l + k is its prefix of length l times its suffix of length k, and in one fibre of the
reduction the prefix determines the suffix; so a fibre holds at most as many words of length
l + k as there are words of length l (card_fibre_le). There are 4 · 3 ^ l reduced words of
length l + 1 (card_wordSphere), so the share of a fibre is at most 3 ^ (-k)
(three_pow_mul_card_fibre_le). The fibres of the reduction modulo 7 ^ m are the cosets of the
congruence kernel of level m (card_coset_congruenceKernel_le).

At bounded level the share does not decay: the kernel of the reduction modulo 7 is a proper
subgroup of index at most 7 ^ 4, and some coset holds a share at least 7 ^ (-4) of the words of
every length (exists_coset_card_ge). So no rate 7 ^ (-γ a) holds over every proper subgroup
(not_escapeFromProperSubgroups). -/

section CongruenceEscape

/-- The reduction modulo 7 ^ n of the word map of g, h. -/
def wordRed (n : ℕ) : FreeGroup (Fin 2) →* SL(2, ZMod (7 ^ n)) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (7 ^ n)))).comp
    (FreeGroup.lift ![ellipticSL, parabolicSL])

theorem dvd_of_wordRed_eq_one (n : ℕ) (u : FreeGroup (Fin 2)) (hu : wordRed n u = 1)
    (i j : Fin 2) :
    (7 : ℤ) ^ n ∣ ((FreeGroup.lift ![ellipticSL, parabolicSL] u : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) i j - 1 * (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  have h := congrArg
    (fun A : SL(2, ZMod (7 ^ n)) => (A : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ n))) i j) hu
  simp only [wordRed, MonoidHom.comp_apply, Matrix.SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.SpecialLinearGroup.coe_one,
    eq_intCast] at h
  have h2 : ((((FreeGroup.lift ![ellipticSL, parabolicSL] u : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) i j - 1 * (1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) :
      ZMod (7 ^ n)) = 0 := by
    rw [Int.cast_sub, h, one_mul]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [Matrix.one_apply_ne hij]
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (7 ^ n)).mp h2
  exact_mod_cast h3

/-- Reduction modulo 7 ^ n is injective on the words of reduced length at most k when
2467 ^ (2 k) + 1 < 7 ^ n. -/
theorem wordRed_injOn (n k : ℕ) (hk : 2467 ^ (2 * k) + 1 < 7 ^ n) :
    Set.InjOn (wordRed n) {w | w.toWord.length ≤ k} := by
  intro w₁ h₁ w₂ h₂ heq
  by_contra hne
  have hu : w₁⁻¹ * w₂ ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
  have hred : wordRed n (w₁⁻¹ * w₂) = 1 := by
    rw [map_mul, map_inv, heq, inv_mul_cancel]
  have hg := quotientPair_girth (w₁⁻¹ * w₂) hu n 1 (Or.inl rfl) (dvd_of_wordRed_eq_one n _ hred)
  have hlen : (w₁⁻¹ * w₂).toWord.length ≤ 2 * k := by
    have hm := FreeGroup.norm_mul_le w₁⁻¹ w₂
    rw [FreeGroup.norm_inv_eq] at hm
    simp only [FreeGroup.norm] at hm
    have h₁' : w₁.toWord.length ≤ k := h₁
    have h₂' : w₂.toWord.length ≤ k := h₂
    omega
  have hp : (2467 : ℤ) ^ (w₁⁻¹ * w₂).toWord.length ≤ 2467 ^ (2 * k) :=
    pow_le_pow_right₀ (by norm_num) hlen
  have hk' : (2467 : ℤ) ^ (2 * k) + 1 < 7 ^ n := by exact_mod_cast hk
  linarith

/-- The reduced words of length l. -/
def wordSphere (l : ℕ) : Finset (FreeGroup (Fin 2)) :=
  ((Finset.univ : Finset (List.Vector (Fin 2 × Bool) l)).image
    fun v => FreeGroup.mk v.toList).filter fun w => w.toWord.length = l

theorem mem_wordSphere (l : ℕ) (w : FreeGroup (Fin 2)) :
    w ∈ wordSphere l ↔ w.toWord.length = l := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨w.toWord, h⟩, Finset.mem_univ _, ?_⟩, h⟩
    exact FreeGroup.mk_toWord

theorem toWord_mk_of_isReduced {L : List (Fin 2 × Bool)} (h : FreeGroup.IsReduced L) :
    (FreeGroup.mk L).toWord = L := by
  rw [FreeGroup.toWord_mk, h.reduce_eq]

theorem toWord_mk_take (w : FreeGroup (Fin 2)) (l : ℕ) :
    (FreeGroup.mk (w.toWord.take l)).toWord = w.toWord.take l :=
  toWord_mk_of_isReduced (FreeGroup.isReduced_toWord.infix (List.take_prefix l _).isInfix)

theorem toWord_mk_drop (w : FreeGroup (Fin 2)) (l : ℕ) :
    (FreeGroup.mk (w.toWord.drop l)).toWord = w.toWord.drop l :=
  toWord_mk_of_isReduced (FreeGroup.isReduced_toWord.infix (List.drop_suffix l _).isInfix)

theorem mk_take_mul_mk_drop (w : FreeGroup (Fin 2)) (l : ℕ) :
    FreeGroup.mk (w.toWord.take l) * FreeGroup.mk (w.toWord.drop l) = w := by
  rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]

/-- In one fibre of the reduction modulo 7 ^ n, the reduced words of length l + k are at most
the reduced words of length l, when 2467 ^ (2 k) + 1 < 7 ^ n. -/
theorem card_fibre_le (n k l : ℕ) (hk : 2467 ^ (2 * k) + 1 < 7 ^ n)
    (y : SL(2, ZMod (7 ^ n))) :
    ((wordSphere (l + k)).filter fun w => wordRed n w = y).card ≤ (wordSphere l).card := by
  refine Finset.card_le_card_of_injOn (fun w => FreeGroup.mk (w.toWord.take l)) ?_ ?_
  · intro w hw
    have hw' := (mem_wordSphere _ _).mp (Finset.mem_filter.mp hw).1
    rw [Finset.mem_coe, mem_wordSphere, toWord_mk_take, List.length_take, hw']
    omega
  · intro w₁ hw₁ w₂ hw₂ hpre
    rw [Finset.mem_coe, Finset.mem_filter, mem_wordSphere] at hw₁ hw₂
    obtain ⟨h₁, e₁⟩ := hw₁
    obtain ⟨h₂, e₂⟩ := hw₂
    simp only at hpre
    have d₁ := mk_take_mul_mk_drop w₁ l
    have d₂ := mk_take_mul_mk_drop w₂ l
    rw [hpre] at d₁
    have hs : FreeGroup.mk (w₁.toWord.drop l) = FreeGroup.mk (w₂.toWord.drop l) := by
      apply wordRed_injOn n k hk
      · change (FreeGroup.mk (w₁.toWord.drop l)).toWord.length ≤ k
        rw [toWord_mk_drop, List.length_drop, h₁]
        omega
      · change (FreeGroup.mk (w₂.toWord.drop l)).toWord.length ≤ k
        rw [toWord_mk_drop, List.length_drop, h₂]
        omega
      · have q₁ := congrArg (wordRed n) d₁
        have q₂ := congrArg (wordRed n) d₂
        rw [map_mul, e₁] at q₁
        rw [map_mul, e₂] at q₂
        exact mul_left_cancel (q₁.trans q₂.symm)
    calc w₁ = FreeGroup.mk (w₂.toWord.take l) * FreeGroup.mk (w₁.toWord.drop l) := d₁.symm
      _ = FreeGroup.mk (w₂.toWord.take l) * FreeGroup.mk (w₂.toWord.drop l) := by rw [hs]
      _ = w₂ := d₂

theorem card_compatible_letters (y : Fin 2 × Bool) :
    Nat.card {x : Fin 2 × Bool // x.1 = y.1 → x.2 = y.2} = 3 := by
  rw [Nat.card_eq_fintype_card]
  revert y
  decide

/-- The reduced words of length l + 1 are counted by the letters that can stand before each
reduced word of length l. -/
theorem card_wordSphere_succ_eq_sum (l : ℕ) :
    (wordSphere (l + 1)).card = ∑ u ∈ wordSphere l,
      Nat.card {x : Fin 2 × Bool // FreeGroup.IsReduced (x :: u.toWord)} := by
  classical
  have H : ∀ w ∈ wordSphere (l + 1), FreeGroup.mk w.toWord.tail ∈ wordSphere l := by
    intro w hw
    rw [mem_wordSphere] at hw ⊢
    have htr : FreeGroup.IsReduced w.toWord.tail :=
      FreeGroup.isReduced_toWord.infix (List.tail_suffix _).isInfix
    rw [toWord_mk_of_isReduced htr, List.length_tail, hw]
    omega
  rw [Finset.card_eq_sum_card_fiberwise H]
  apply Finset.sum_congr rfl
  intro u hu
  rw [mem_wordSphere] at hu
  have hfib : ((wordSphere (l + 1)).filter fun w => FreeGroup.mk w.toWord.tail = u) =
      (Finset.univ.filter fun x : Fin 2 × Bool => FreeGroup.IsReduced (x :: u.toWord)).image
        (fun x => FreeGroup.mk (x :: u.toWord)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_wordSphere]
    constructor
    · rintro ⟨hl, hu'⟩
      obtain ⟨x, t, ht⟩ : ∃ x t, w.toWord = x :: t := by
        cases h : w.toWord with
        | nil => rw [h] at hl; simp at hl
        | cons x t => exact ⟨x, t, rfl⟩
      have htr : FreeGroup.IsReduced t :=
        FreeGroup.isReduced_toWord.infix (by rw [ht]; exact (List.suffix_cons x t).isInfix)
      rw [ht, List.tail_cons] at hu'
      have htu : t = u.toWord := by rw [← hu', toWord_mk_of_isReduced htr]
      refine ⟨x, ?_, ?_⟩
      · rw [← htu, ← ht]
        exact FreeGroup.isReduced_toWord
      · rw [← htu, ← ht, FreeGroup.mk_toWord]
    · rintro ⟨x, hx, rfl⟩
      rw [toWord_mk_of_isReduced hx]
      simp [hu, FreeGroup.mk_toWord]
  rw [hfib, Finset.card_image_of_injOn, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  intro x hx z hz hxz
  have h := congrArg FreeGroup.toWord hxz
  rw [Finset.mem_coe, Finset.mem_filter] at hx hz
  simp only at h
  rw [toWord_mk_of_isReduced hx.2, toWord_mk_of_isReduced hz.2] at h
  exact (List.cons.inj h).1

/-- There are 4 · 3 ^ l reduced words of length l + 1. -/
theorem card_wordSphere (l : ℕ) : (wordSphere (l + 1)).card = 4 * 3 ^ l := by
  induction l with
  | zero =>
    rw [card_wordSphere_succ_eq_sum]
    have h0 : wordSphere 0 = {1} := by
      ext w
      rw [mem_wordSphere, Finset.mem_singleton, List.length_eq_zero_iff,
        FreeGroup.toWord_eq_nil_iff]
    rw [h0, Finset.sum_singleton, FreeGroup.toWord_one]
    have he : ∀ x : Fin 2 × Bool, FreeGroup.IsReduced [x] ↔ True :=
      fun x => iff_true_intro FreeGroup.IsReduced.singleton
    rw [Nat.card_congr (Equiv.subtypeEquivRight he), Nat.card_congr (Equiv.subtypeUnivEquiv
      (fun _ => trivial)), Nat.card_eq_fintype_card]
    rfl
  | succ j ih =>
    rw [card_wordSphere_succ_eq_sum]
    have hc : ∀ u ∈ wordSphere (j + 1),
        Nat.card {x : Fin 2 × Bool // FreeGroup.IsReduced (x :: u.toWord)} = 3 := by
      intro u hu
      rw [mem_wordSphere] at hu
      obtain ⟨y, L, hyL⟩ : ∃ y L, u.toWord = y :: L := by
        cases h : u.toWord with
        | nil => rw [h] at hu; simp at hu
        | cons y L => exact ⟨y, L, rfl⟩
      have hr : FreeGroup.IsReduced (y :: L) := by
        rw [← hyL]
        exact FreeGroup.isReduced_toWord
      have he : ∀ x : Fin 2 × Bool,
          FreeGroup.IsReduced (x :: u.toWord) ↔ (x.1 = y.1 → x.2 = y.2) := by
        intro x
        rw [hyL, FreeGroup.isReduced_cons_cons]
        exact ⟨fun h => h.1, fun h => ⟨h, hr⟩⟩
      rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
      exact card_compatible_letters y
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, ih]
    ring

/-- The share of one fibre of the reduction modulo 7 ^ n among the reduced words of length
l + 1 + k is at most 3 ^ (-k), when 2467 ^ (2 k) + 1 < 7 ^ n. -/
theorem three_pow_mul_card_fibre_le (n k l : ℕ) (hk : 2467 ^ (2 * k) + 1 < 7 ^ n)
    (y : SL(2, ZMod (7 ^ n))) :
    3 ^ k * ((wordSphere (l + 1 + k)).filter fun w => wordRed n w = y).card ≤
      (wordSphere (l + 1 + k)).card := by
  have h1 := card_fibre_le n k (l + 1) hk y
  rw [card_wordSphere] at h1
  have h2 : (wordSphere (l + 1 + k)).card = 4 * 3 ^ (l + k) := by
    rw [show l + 1 + k = (l + k) + 1 by omega]
    exact card_wordSphere _
  rw [h2, pow_add]
  calc 3 ^ k * ((wordSphere (l + 1 + k)).filter fun w => wordRed n w = y).card
      ≤ 3 ^ k * (4 * 3 ^ l) := Nat.mul_le_mul_left _ h1
    _ = 4 * (3 ^ l * 3 ^ k) := by ring

/-- The kernel of the reduction of SL(2, ℤ / 7 ^ (a + 1)) modulo 7 ^ m. -/
def congruenceKernel (a m : ℕ) (hm : m ≤ a + 1) : Subgroup SL(2, ZMod (7 ^ (a + 1))) :=
  (Matrix.SpecialLinearGroup.map
    (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m)))).ker

theorem map_castHom_wordRed (a m : ℕ) (hm : m ≤ a + 1) (w : FreeGroup (Fin 2)) :
    Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m)))
      (wordRed (a + 1) w) = wordRed m w := by
  apply Subtype.ext
  ext i j
  simp [wordRed, Matrix.SpecialLinearGroup.map_apply_coe, map_intCast]

open Classical in
/-- In one coset of the congruence kernel of level m of SL(2, ℤ / 7 ^ (a + 1)), the reduced
words of length l + k are at most the reduced words of length l, when 2467 ^ (2 k) + 1 < 7 ^ m. -/
theorem card_coset_congruenceKernel_le (a m : ℕ) (hm : m ≤ a + 1) (k l : ℕ)
    (hk : 2467 ^ (2 * k) + 1 < 7 ^ m) (x : SL(2, ZMod (7 ^ (a + 1)))) :
    ((wordSphere (l + k)).filter fun w =>
      wordRed (a + 1) w ∈ x • (congruenceKernel a m hm : Set SL(2, ZMod (7 ^ (a + 1))))).card ≤
      (wordSphere l).card := by
  have hf : ((wordSphere (l + k)).filter fun w =>
      wordRed (a + 1) w ∈ x • (congruenceKernel a m hm : Set SL(2, ZMod (7 ^ (a + 1))))) =
      (wordSphere (l + k)).filter fun w => wordRed m w =
        Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m))) x := by
    apply Finset.filter_congr
    intro w _
    rw [mem_leftCoset_iff, SetLike.mem_coe, congruenceKernel, MonoidHom.mem_ker, map_mul,
      map_inv, map_castHom_wordRed a m hm, inv_mul_eq_one, eq_comm]
  rw [hf]
  exact card_fibre_le m k l hk _

theorem congruenceKernel_one_index_le (a : ℕ) :
    (congruenceKernel a 1 (by omega)).index ≤ 7 ^ 4 := by
  rw [congruenceKernel, Subgroup.index_ker]
  calc Nat.card (MonoidHom.range (Matrix.SpecialLinearGroup.map
        (ZMod.castHom (pow_dvd_pow 7 (by omega : 1 ≤ a + 1)) (ZMod (7 ^ 1)))))
      ≤ Nat.card SL(2, ZMod (7 ^ 1)) := Subgroup.card_le_card_group _
    _ ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod (7 ^ 1))) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = 7 ^ 4 := by
        rw [show Matrix (Fin 2) (Fin 2) (ZMod (7 ^ 1)) = (Fin 2 → Fin 2 → ZMod (7 ^ 1)) from rfl,
          Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin 2),
          Fintype.card_fin]
        norm_num

theorem congruenceKernel_one_ne_top (a : ℕ) : congruenceKernel a 1 (by omega) ≠ ⊤ := by
  intro htop
  let T : SL(2, ZMod (7 ^ (a + 1))) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  have hT : T ∈ congruenceKernel a 1 (by omega) := htop ▸ Subgroup.mem_top T
  rw [congruenceKernel, MonoidHom.mem_ker] at hT
  have h1 : ((Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 (by omega : 1 ≤ a + 1))
      (ZMod (7 ^ 1))) T : SL(2, ZMod (7 ^ 1))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ 1))) 0 1 =
      1 := by
    change ZMod.castHom (pow_dvd_pow 7 (by omega : 1 ≤ a + 1)) (ZMod (7 ^ 1))
      ((T : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1) = 1
    simp [T]
  rw [hT, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne (by decide)] at h1
  exact absurd h1 (by decide)

open Classical in
/-- Some coset of a subgroup of finite index holds at least the share one over the index of the
reduced words of each length. -/
theorem exists_coset_card_ge (a l : ℕ) (H : Subgroup SL(2, ZMod (7 ^ (a + 1)))) :
    ∃ x : SL(2, ZMod (7 ^ (a + 1))), (wordSphere l).card ≤
      H.index * ((wordSphere l).filter fun w =>
        wordRed (a + 1) w ∈ x • (H : Set SL(2, ZMod (7 ^ (a + 1))))).card := by
  set G := SL(2, ZMod (7 ^ (a + 1)))
  have hsum : (wordSphere l).card = ∑ q : G ⧸ H, ((wordSphere l).filter fun w =>
      (QuotientGroup.mk (wordRed (a + 1) w) : G ⧸ H) = q).card :=
    Finset.card_eq_sum_card_fiberwise (fun w _ => Finset.mem_univ _)
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image Finset.univ (fun q : G ⧸ H =>
    ((wordSphere l).filter fun w => (QuotientGroup.mk (wordRed (a + 1) w) : G ⧸ H) = q).card)
    Finset.univ_nonempty
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨x, ?_⟩
  have hfilt : ((wordSphere l).filter fun w =>
      (QuotientGroup.mk (wordRed (a + 1) w) : G ⧸ H) = QuotientGroup.mk x) =
      (wordSphere l).filter fun w => wordRed (a + 1) w ∈ x • (H : Set G) := by
    apply Finset.filter_congr
    intro w _
    rw [QuotientGroup.eq, mem_leftCoset_iff, SetLike.mem_coe]
    constructor
    · intro h
      simpa using H.inv_mem h
    · intro h
      simpa using H.inv_mem h
  calc (wordSphere l).card = _ := hsum
    _ ≤ ∑ _q : G ⧸ H, ((wordSphere l).filter fun w =>
          (QuotientGroup.mk (wordRed (a + 1) w) : G ⧸ H) = QuotientGroup.mk x).card :=
        Finset.sum_le_sum fun q _ => hq q (Finset.mem_univ _)
    _ = H.index * ((wordSphere l).filter fun w =>
          (QuotientGroup.mk (wordRed (a + 1) w) : G ⧸ H) = QuotientGroup.mk x).card := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Subgroup.index_eq_card,
          Nat.card_eq_fintype_card]
    _ = _ := by rw [hfilt]

open Classical in
/-- The escape of the reduced words of length ⌊c a⌋ from every coset of every proper subgroup of
SL(2, ℤ / 7 ^ (a + 1)) at the rate 7 ^ (-γ a). -/
def EscapeFromProperSubgroups : Prop :=
  ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ a : ℕ, 2 ≤ a → ∀ H : Subgroup SL(2, ZMod (7 ^ (a + 1))), H ≠ ⊤ →
    ∀ x : SL(2, ZMod (7 ^ (a + 1))),
      ((((wordSphere ⌊c * a⌋₊).filter fun w =>
        wordRed (a + 1) w ∈ x • (H : Set SL(2, ZMod (7 ^ (a + 1))))).card : ℕ) : ℝ) ≤
        4 * (3 : ℝ) ^ ((⌊c * a⌋₊ : ℝ) - 1) * (7 : ℝ) ^ (-(γ * a))

open Classical in
/-- No rate 7 ^ (-γ a) holds over every proper subgroup: the kernel of the reduction modulo 7
keeps a share at least 7 ^ (-4) in one of its cosets at every level. -/
theorem not_escapeFromProperSubgroups : ¬ EscapeFromProperSubgroups := by
  rintro ⟨c, γ, hc, hγ, h⟩
  set a : ℕ := ⌈1 / c⌉₊ + ⌈5 / γ⌉₊ + 2 with ha_def
  have ha2 : 2 ≤ a := by omega
  have hca : 1 ≤ c * a := by
    have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / c⌉₊ : ℝ) ≤ a := by
      rw [ha_def]; push_cast; linarith [(Nat.cast_nonneg ⌈5 / γ⌉₊ : (0 : ℝ) ≤ _)]
    have h3 : 1 / c * c = 1 := by field_simp
    nlinarith
  have hγa : 5 ≤ γ * a := by
    have h1 : 5 / γ ≤ (⌈5 / γ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈5 / γ⌉₊ : ℝ) ≤ a := by
      rw [ha_def]; push_cast; linarith [(Nat.cast_nonneg ⌈1 / c⌉₊ : (0 : ℝ) ≤ _)]
    have h3 : 5 / γ * γ = 5 := by field_simp
    nlinarith
  have hl : 1 ≤ ⌊c * a⌋₊ := (Nat.one_le_floor_iff _).mpr hca
  obtain ⟨j, hj⟩ : ∃ j, ⌊c * a⌋₊ = j + 1 := ⟨⌊c * a⌋₊ - 1, by omega⟩
  obtain ⟨x, hx⟩ := exists_coset_card_ge a ⌊c * a⌋₊ (congruenceKernel a 1 (by omega))
  have hb := h a ha2 (congruenceKernel a 1 (by omega)) (congruenceKernel_one_ne_top a) x
  have hidx := congruenceKernel_one_index_le a
  set cnt := ((wordSphere ⌊c * a⌋₊).filter fun w => wordRed (a + 1) w ∈
    x • (congruenceKernel a 1 (by omega) : Set SL(2, ZMod (7 ^ (a + 1))))).card with hcnt
  have hN : (wordSphere ⌊c * a⌋₊).card = 4 * 3 ^ j := by rw [hj]; exact card_wordSphere j
  have hpow : (3 : ℝ) ^ ((⌊c * a⌋₊ : ℝ) - 1) = 3 ^ j := by
    rw [hj]; push_cast
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [hpow] at hb
  have h7 : (7 : ℝ) ^ (-(γ * a)) ≤ 1 / 7 ^ 5 := by
    have e : (7 : ℝ) ^ (-(5 : ℝ)) = 1 / 7 ^ 5 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [← e]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hxR : ((4 * 3 ^ j : ℕ) : ℝ) ≤ ((congruenceKernel a 1 (by omega)).index : ℝ) * cnt := by
    rw [← hN]; exact_mod_cast hx
  have hidxR : ((congruenceKernel a 1 (by omega)).index : ℝ) ≤ 7 ^ 4 := by exact_mod_cast hidx
  have hpos : (0 : ℝ) < 4 * 3 ^ j := by positivity
  have hcnt0 : (0 : ℝ) ≤ cnt := Nat.cast_nonneg _
  have h7pos : (0 : ℝ) ≤ (7 : ℝ) ^ (-(γ * a)) := Real.rpow_nonneg (by norm_num) _
  push_cast at hxR
  have s1 : (4 * 3 ^ j : ℝ) ≤ 7 ^ 4 * cnt :=
    le_trans hxR (mul_le_mul_of_nonneg_right hidxR hcnt0)
  have s2 : (7 ^ 4 : ℝ) * cnt ≤ 7 ^ 4 * (4 * 3 ^ j * (1 / 7 ^ 5)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact le_trans hb (mul_le_mul_of_nonneg_left h7 (by positivity))
  nlinarith

end CongruenceEscape

end ZarembaSeven
