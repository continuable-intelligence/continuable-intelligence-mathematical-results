import CayleyPGroupTimesTwo.ExchangeJump
import CayleyPGroupTimesTwo.SwitchedFactorGroup
import CayleyPGroupTimesTwo.ParallelLadder

set_option autoImplicit false

/-!
# The base-label law, parts (ii) and (iii)

Setting of
`Exchange.lean`: `φ: G →* Q` with `ker φ` central, `s: Q → G` a section; a set of labels `T` and a
base label `t`; the words are read in the letters `x t⁻¹` (`x ∈ T`).

* `IsBaseWord φ T t m x`: the labels `x i` lie in `T`, the word `Π_{i<m} x i t⁻¹` has image `1` in
  `Q` and value `≠ 1`.
* **`baseWord_points_ne`** (part (ii)): a closed base word of least length has pairwise distinct
  points `φ (Π_{k<i} x k t⁻¹)`, `i < m` (a repeated point splits it into two shorter closed words,
  one of value `≠ 1`).
* **`bijective_succMap_cycleSwitch`** (part (iii)): the constant labelling `t` switched to `x i` at
  distinct points `w i` with `w i φ(x i) = w (i + 1) φ(t)` (indices mod `m`) has a bijective
  successor map.
* **`exists_switch_of_baseWord`**: a closed base word of value `≠ 1` gives a bijective labelling
  with labels in `T` whose voltage differs from that of the constant labelling `t`.

Every statement is uniform in the groups, the labels and the word; the least
length is taken by `Nat.find` over an existence statement, no enumeration.
-/

namespace CayleyPGroupTimesTwo

section ExchangeBaseWord

variable {G Q : Type} [Group G] [Group Q]

/-- A closed base word of length `m`: labels `x i ∈ T`, the word `Π_{i<m} x i t⁻¹` has image `1`
in `Q` and value `≠ 1`. -/
def IsBaseWord (φ : G →* Q) (T : Set G) (t : G) (m : ℕ) (x : ℕ → G) : Prop :=
  (∀ i, x i ∈ T) ∧ φ (walkProd (fun i => x i * t⁻¹) m) = 1 ∧
    walkProd (fun i => x i * t⁻¹) m ≠ 1

/-- **A closed base word of least length has distinct points** (part (ii) of law). -/
theorem baseWord_points_ne (φ : G →* Q) (T : Set G) (t : G) (m : ℕ) (x : ℕ → G)
    (hx : IsBaseWord φ T t m x) (hmin : ∀ m' y, m' < m → ¬ IsBaseWord φ T t m' y)
    (i j : ℕ) (hij : i < j) (hj : j < m) :
    φ (walkProd (fun k => x k * t⁻¹) i) ≠ φ (walkProd (fun k => x k * t⁻¹) j) := by
  intro heq
  obtain ⟨hxT, hcl, hne⟩ := hx
  set u : ℕ → G := fun k => x k * t⁻¹ with hu
  have hj' : walkProd u j = walkProd u i * walkProd (fun k => u (i + k)) (j - i) := by
    rw [← walkProd_shift]
    congr 1
    omega
  have hm' : walkProd u m = walkProd u j * walkProd (fun k => u (j + k)) (m - j) := by
    rw [← walkProd_shift]
    congr 1
    omega
  have hB : φ (walkProd (fun k => u (i + k)) (j - i)) = 1 := by
    rw [hj', map_mul] at heq
    exact (mul_eq_left.1 heq.symm)
  by_cases hB1 : walkProd (fun k => u (i + k)) (j - i) = 1
  · have happ : walkProd (fun k => (if k < i then x k else x (k + (j - i))) * t⁻¹) (i + (m - j)) =
        walkProd u i * walkProd (fun k => u (j + k)) (m - j) := by
      refine walkProd_append u (fun k => u (j + k)) _ i (fun k hk => ?_) (fun k => ?_) (m - j)
      · simp only [hk, if_true, hu]
      · simp only [show ¬ (i + k < i) by omega, if_false, hu]
        congr 2
        omega
    refine hmin (i + (m - j)) (fun k => if k < i then x k else x (k + (j - i))) (by omega)
      ⟨fun k => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hxT k
      · exact hxT _
    · rw [happ, map_mul]
      calc φ (walkProd u i) * φ (walkProd (fun k => u (j + k)) (m - j))
          = φ (walkProd u i) * φ (walkProd (fun k => u (i + k)) (j - i)) *
              φ (walkProd (fun k => u (j + k)) (m - j)) := by rw [hB, mul_one]
        _ = φ (walkProd u m) := by rw [hm', hj', map_mul, map_mul]
        _ = 1 := hcl
    · rw [happ]
      intro h
      apply hne
      rw [hm', hj', hB1, mul_one]
      exact h
  · exact hmin (j - i) (fun k => x (i + k)) (by omega) ⟨fun k => hxT _, hB, hB1⟩

/-- **The cycle switch of the constant labelling is a 2-factor** (part (iii) of law). -/
theorem bijective_succMap_cycleSwitch [Finite Q] (φ : G →* Q) (t : G) (m : ℕ) (hm : 0 < m)
    (w : ℕ → Q) (x : ℕ → G) (κ : Q → G)
    (hwper : ∀ i, w (i + m) = w i) (hwinj : ∀ i j, i < m → j < m → w i = w j → i = j)
    (hrung : ∀ i, w i * φ (x i) = w (i + 1) * φ t)
    (hκw : ∀ i, i < m → κ (w i) = x i) (hκoff : ∀ q, (∀ i, i < m → w i ≠ q) → κ q = t) :
    Function.Bijective (succMap φ κ) := by
  have hmod : ∀ i, w i = w (i % m) := per_mod w m hwper
  have hon : ∀ i, i < m → succMap φ κ (w i) = w (i + 1) * φ t := by
    intro i hi
    simp only [succMap, hκw i hi, hrung i]
  refine Finite.injective_iff_bijective.1 (fun q q' h => ?_)
  by_cases hq : ∃ i, i < m ∧ w i = q
  · obtain ⟨i, hi, rfl⟩ := hq
    by_cases hq' : ∃ j, j < m ∧ w j = q'
    · obtain ⟨j, hj, rfl⟩ := hq'
      rw [hon i hi, hon j hj, mul_left_inj, hmod (i + 1), hmod (j + 1)] at h
      have hmij := hwinj _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h
      have hij : i % m = j % m := Nat.ModEq.add_right_cancel' 1 hmij
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
      rw [hij]
    · exfalso
      rw [hon i hi, succMap, hκoff q' (fun j hj hjq => hq' ⟨j, hj, hjq⟩), mul_left_inj] at h
      exact hq' ⟨(i + 1) % m, Nat.mod_lt _ hm, by rw [← hmod, h]⟩
  · by_cases hq' : ∃ j, j < m ∧ w j = q'
    · exfalso
      obtain ⟨j, hj, rfl⟩ := hq'
      rw [hon j hj, succMap, hκoff q (fun i hi hiq => hq ⟨i, hi, hiq⟩), mul_left_inj] at h
      exact hq ⟨(j + 1) % m, Nat.mod_lt _ hm, by rw [← hmod, h]⟩
    · rw [succMap, succMap, hκoff q (fun i hi hiq => hq ⟨i, hi, hiq⟩),
        hκoff q' (fun j hj hjq => hq' ⟨j, hj, hjq⟩), mul_left_inj] at h
      exact h

/-- **A closed base word of value `≠ 1` moves the voltage of the constant labelling.** A bijective
labelling with labels in `T` (the base label `t` and the letters of a least closed base word)
whose voltage differs from that of the constant labelling `t`. -/
theorem exists_switch_of_baseWord [Fintype Q] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (T : Set G) (t : G) (ht : t ∈ T)
    (hex : ∃ m x, IsBaseWord φ T t m x) :
    ∃ κ : Q → G, (∀ q, κ q ∈ T) ∧ Function.Bijective (succMap φ κ) ∧
      factorVolt φ s hs hker κ ≠ factorVolt φ s hs hker (fun _ => t) := by
  classical
  set m := Nat.find hex with hmdef
  obtain ⟨x, hx⟩ : ∃ x, IsBaseWord φ T t m x := Nat.find_spec hex
  have hmin : ∀ m' y, m' < m → ¬ IsBaseWord φ T t m' y :=
    fun m' y hm' hy => Nat.find_min hex hm' ⟨y, hy⟩
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      exact hx.2.2 (by rw [h0, walkProd_zero])
    · exact h0
  set u : ℕ → G := fun k => x (k % m) * t⁻¹ with hu
  have hcongr : ∀ k, k ≤ m → walkProd u k = walkProd (fun i => x i * t⁻¹) k := by
    intro k hk
    refine walkProd_congr (fun i hi => ?_)
    simp only [hu, Nat.mod_eq_of_lt (show i < m by omega)]
  have huper : ∀ k, u (k + m) = u k := by
    intro k
    simp only [hu, Nat.add_mod_right]
  set w : ℕ → Q := fun k => φ (walkProd u k) with hw
  have hwper : ∀ i, w (i + m) = w i := by
    intro i
    simp only [hw]
    rw [add_comm, walkProd_add_period u m huper, map_mul, hcongr m le_rfl, hx.2.1, one_mul]
  have hwinj : ∀ i j, i < m → j < m → w i = w j → i = j := by
    intro i j hi hj hij
    simp only [hw] at hij
    rw [hcongr i hi.le, hcongr j hj.le] at hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (baseWord_points_ne φ T t m x hx hmin i j h hj)
    · exact h
    · exact absurd hij.symm (baseWord_points_ne φ T t m x hx hmin j i h hi)
  have hrung : ∀ i, w i * φ (x (i % m)) = w (i + 1) * φ t := by
    intro i
    simp only [hw, walkProd_succ, map_mul, hu, map_inv, mul_assoc, inv_mul_cancel, mul_one]
  set κ : Q → G := fun q =>
    if h : ∃ i, i < m ∧ w i = q then x (Nat.find h) else t with hκ
  have hκw : ∀ i, i < m → κ (w i) = x (i % m) := by
    intro i hi
    have h : ∃ j, j < m ∧ w j = w i := ⟨i, hi, rfl⟩
    simp only [hκ, dif_pos h, Nat.mod_eq_of_lt hi]
    congr 1
    exact hwinj _ _ (Nat.find_spec h).1 hi (Nat.find_spec h).2
  have hκoff : ∀ q, (∀ i, i < m → w i ≠ q) → κ q = t := by
    intro q hq
    simp only [hκ]
    rw [dif_neg (fun ⟨i, hi, hiq⟩ => hq i hi hiq)]
  refine ⟨κ, fun q => ?_, bijective_succMap_cycleSwitch φ t m hm w (fun i => x (i % m)) κ hwper
    hwinj hrung hκw hκoff, fun h => ?_⟩
  · simp only [hκ]
    split_ifs
    · exact hx.1 _
    · exact ht
  · have e := factorVolt_ladder φ s hs hker (fun _ => t) κ m w (fun i => x (i % m)) hwper hwinj
      hrung hκw hκoff
    rw [h, left_eq_mul] at e
    apply hx.2.2
    rw [← hcongr m le_rfl]
    exact e

end ExchangeBaseWord

end CayleyPGroupTimesTwo
