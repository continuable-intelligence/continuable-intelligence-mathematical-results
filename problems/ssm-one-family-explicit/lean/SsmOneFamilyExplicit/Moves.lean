import Mathlib

set_option autoImplicit false

/-!
# Moves generate all maps of a set with a buffer point

A move sends one point to another and fixes the rest. Products of moves of `Fin q` realise every
map of a subset that misses a point.
-/

namespace SsmOneFamilyExplicit

namespace Moves

variable {q n : ℕ}

/-- The identity (`none`), or the move of a point to another. -/
def mv : Option (Fin q × Fin q) → Fin q → Fin q
  | none => id
  | some e => fun z => if z = e.1 then e.2 else z

/-- The product of a list, the head acting first. -/
def ev : List (Option (Fin q × Fin q)) → Fin q → Fin q
  | [] => id
  | e :: l => ev l ∘ mv e

theorem ev_append (l l' : List (Option (Fin q × Fin q))) : ev (l ++ l') = ev l' ∘ ev l := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.cons_append, ev, ih, ev]; rfl

theorem ev_replicate (k : ℕ) : ev (List.replicate k (none : Option (Fin q × Fin q))) = id := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, ev, ih]; rfl

theorem mv_idem (e : Option (Fin q × Fin q)) : mv e ∘ mv e = mv e := by
  cases e with
  | none => rfl
  | some e =>
    funext z
    simp only [mv, Function.comp_apply]
    split_ifs <;> simp_all

/-- A move has at least `q - 1` values. -/
theorem card_image_mv (e : Option (Fin q × Fin q)) : q - 1 ≤ (Finset.univ.image (mv e)).card := by
  cases e with
  | none => simp [mv]
  | some e =>
    have h : Finset.univ.erase e.1 ⊆ Finset.univ.image (mv (some e)) := by
      intro z hz
      refine Finset.mem_image.mpr ⟨z, Finset.mem_univ _, ?_⟩
      simp [mv, Finset.ne_of_mem_erase hz]
    have h2 := Finset.card_le_card h
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2

/-- The map `g` of the subset `ι` is a product of moves. -/
def Gen (ι : Fin n → Fin q) (g : Fin n → Fin n) : Prop := ∃ l, ev l ∘ ι = ι ∘ g

variable {ι : Fin n → Fin q}

theorem Gen.comp {g h : Fin n → Fin n} (hg : Gen ι g) (hh : Gen ι h) : Gen ι (h ∘ g) := by
  obtain ⟨l, hl⟩ := hg
  obtain ⟨l', hl'⟩ := hh
  refine ⟨l ++ l', ?_⟩
  rw [ev_append, Function.comp_assoc, hl, ← Function.comp_assoc, hl', Function.comp_assoc]

theorem gen_id : Gen ι id := ⟨[], rfl⟩

theorem gen_move (hι : Function.Injective ι) (x y : Fin n) :
    Gen ι fun z => if z = x then y else z := by
  refine ⟨[some (ι x, ι y)], ?_⟩
  funext z
  simp only [ev, mv, Function.comp_apply, id, hι.eq_iff]
  split_ifs <;> rfl

theorem gen_swap (hι : Function.Injective ι) {b : Fin q} (hb : ∀ x, ι x ≠ b) (x y : Fin n) :
    Gen ι (Equiv.swap x y) := by
  refine ⟨[some (ι x, b), some (ι y, ι x), some (b, ι y)], ?_⟩
  funext z
  simp only [ev, mv, Function.comp_apply, id, hι.eq_iff, Equiv.swap_apply_def]
  by_cases h1 : z = x
  · simp [h1, (hb y).symm]
  · by_cases h2 : z = y
    · subst h2
      simp [h1, hb]
    · simp [h1, h2, hι.eq_iff, hb]

theorem gen_perm (hι : Function.Injective ι) {b : Fin q} (hb : ∀ x, ι x ≠ b)
    (f : Equiv.Perm (Fin n)) : Gen ι f := by
  induction f using Equiv.Perm.swap_induction_on with
  | one => exact gen_id
  | swap_mul f x y _ ih => exact ih.comp (gen_swap hι hb x y)

theorem gen (hι : Function.Injective ι) {b : Fin q} (hb : ∀ x, ι x ≠ b) :
    ∀ (k : ℕ) (g : Fin n → Fin n), n ≤ (Finset.univ.image g).card + k → Gen ι g
  | 0, g, hg => by
    have h1 : Function.Surjective g := by
      have h2 := Finset.card_le_univ (Finset.univ.image g)
      rw [Fintype.card_fin] at h2
      have h3 : Finset.univ.image g = Finset.univ := by
        rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
        omega
      intro v
      obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (h3 ▸ Finset.mem_univ v)
      exact ⟨u, hu⟩
    exact gen_perm hι hb (Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr h1, h1⟩)
  | k + 1, g, hg => by
    by_cases hinj : Function.Injective g
    · exact gen hι hb 0 g (by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        omega)
    obtain ⟨x, y, hxy, hne⟩ : ∃ x y, g x = g y ∧ x ≠ y := by
      simpa [Function.Injective] using hinj
    have hsur : ¬ Function.Surjective g := fun h => hinj (Finite.injective_iff_surjective.mpr h)
    obtain ⟨v, hv⟩ := not_forall.mp hsur
    have hcard : (Finset.univ.image g).card + 1 ≤
        (Finset.univ.image (Function.update g x v)).card := by
      have hvn : v ∉ Finset.univ.image g := by
        intro h
        obtain ⟨z, -, hz⟩ := Finset.mem_image.mp h
        exact hv ⟨z, hz⟩
      rw [← Finset.card_insert_of_notMem hvn]
      refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by simp⟩
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hz
        by_cases hu : u = x
        · refine Finset.mem_image.mpr ⟨y, Finset.mem_univ _, ?_⟩
          rw [Function.update_of_ne hne.symm, hu, hxy]
        · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Function.update_of_ne hu _ _⟩
    have h := (gen_move hι x y).comp (gen hι hb k (Function.update g x v) (by omega))
    convert h using 1
    funext z
    simp only [Function.comp_apply]
    by_cases hz : z = x
    · rw [if_pos hz, Function.update_of_ne hne.symm, hz, hxy]
    · rw [if_neg hz, Function.update_of_ne hz]

/-- The map `g` of the subset `ι` is a product of at most `k` moves. -/
def GenLe (ι : Fin n → Fin q) (g : Fin n → Fin n) (k : ℕ) : Prop :=
  ∃ l, l.length ≤ k ∧ ev l ∘ ι = ι ∘ g

theorem GenLe.comp {g h : Fin n → Fin n} {k k' : ℕ} (hg : GenLe ι g k) (hh : GenLe ι h k') :
    GenLe ι (h ∘ g) (k + k') := by
  obtain ⟨l, hl1, hl⟩ := hg
  obtain ⟨l', hl1', hl'⟩ := hh
  refine ⟨l ++ l', by rw [List.length_append]; omega, ?_⟩
  rw [ev_append, Function.comp_assoc, hl, ← Function.comp_assoc, hl', Function.comp_assoc]

theorem genLe_move (hι : Function.Injective ι) (x y : Fin n) :
    GenLe ι (fun z => if z = x then y else z) 1 := by
  refine ⟨[some (ι x, ι y)], le_rfl, ?_⟩
  funext z
  simp only [ev, mv, Function.comp_apply, id, hι.eq_iff]
  split_ifs <;> rfl

theorem genLe_swap (hι : Function.Injective ι) {b : Fin q} (hb : ∀ x, ι x ≠ b) (x y : Fin n) :
    GenLe ι (Equiv.swap x y) 3 := by
  refine ⟨[some (ι x, b), some (ι y, ι x), some (b, ι y)], le_rfl, ?_⟩
  funext z
  simp only [ev, mv, Function.comp_apply, id, hι.eq_iff, Equiv.swap_apply_def]
  by_cases h1 : z = x
  · simp [h1, (hb y).symm]
  · by_cases h2 : z = y
    · subst h2
      simp [h1, hb]
    · simp [h1, h2, hι.eq_iff, hb]

/-- A permutation moving at most `k` points is a product of at most `3 k` moves. -/
theorem genLe_perm (hι : Function.Injective ι) {b : Fin q} (hb : ∀ x, ι x ≠ b) :
    ∀ (k : ℕ) (f : Equiv.Perm (Fin n)), f.support.card ≤ k → GenLe ι f (3 * k)
  | 0, f, hf => by
    have : f = 1 := Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp (by omega))
    subst this
    exact ⟨[], le_rfl, rfl⟩
  | k + 1, f, hf => by
    by_cases h1 : f = 1
    · subst h1
      exact ⟨[], by simp, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ x := by
      by_contra h
      push Not at h
      exact h1 (Equiv.ext h)
    have h2 := Equiv.Perm.card_support_swap_mul hx
    have h3 := (genLe_perm hι hb k (Equiv.swap x (f x) * f) (by omega)).comp
      (genLe_swap hι hb x (f x))
    have h4 : (Equiv.swap x (f x) : Fin n → Fin n) ∘
        (Equiv.swap x (f x) * f : Equiv.Perm _) = f := by
      funext z
      simp
    rw [h4] at h3
    rwa [show 3 * k + 3 = 3 * (k + 1) by ring] at h3

theorem genLe (hι : Function.Injective ι) {b : Fin q} (hb : ∀ x, ι x ≠ b) :
    ∀ (k : ℕ) (g : Fin n → Fin n), n ≤ (Finset.univ.image g).card + k → GenLe ι g (3 * n + k)
  | 0, g, hg => by
    have h1 : Function.Surjective g := by
      have h2 := Finset.card_le_univ (Finset.univ.image g)
      rw [Fintype.card_fin] at h2
      have h3 : Finset.univ.image g = Finset.univ := by
        rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
        omega
      intro v
      obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (h3 ▸ Finset.mem_univ v)
      exact ⟨u, hu⟩
    let f : Equiv.Perm (Fin n) := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr h1, h1⟩
    have hs := f.support.card_le_univ
    rw [Fintype.card_fin] at hs
    exact genLe_perm hι hb n f hs
  | k + 1, g, hg => by
    by_cases hinj : Function.Injective g
    · obtain ⟨l, h1, h2⟩ := genLe hι hb 0 g (by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        omega)
      exact ⟨l, by omega, h2⟩
    obtain ⟨x, y, hxy, hne⟩ : ∃ x y, g x = g y ∧ x ≠ y := by
      simpa [Function.Injective] using hinj
    have hsur : ¬ Function.Surjective g := fun h => hinj (Finite.injective_iff_surjective.mpr h)
    obtain ⟨v, hv⟩ := not_forall.mp hsur
    have hcard : (Finset.univ.image g).card + 1 ≤
        (Finset.univ.image (Function.update g x v)).card := by
      have hvn : v ∉ Finset.univ.image g := by
        intro h
        obtain ⟨z, -, hz⟩ := Finset.mem_image.mp h
        exact hv ⟨z, hz⟩
      rw [← Finset.card_insert_of_notMem hvn]
      refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by simp⟩
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hz
        by_cases hu : u = x
        · refine Finset.mem_image.mpr ⟨y, Finset.mem_univ _, ?_⟩
          rw [Function.update_of_ne hne.symm, hu, hxy]
        · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Function.update_of_ne hu _ _⟩
    have h := (genLe_move hι x y).comp (genLe hι hb k (Function.update g x v) (by omega))
    rw [show 1 + (3 * n + k) = 3 * n + (k + 1) by ring] at h
    convert h using 1
    funext z
    simp only [Function.comp_apply]
    by_cases hz : z = x
    · rw [if_pos hz, Function.update_of_ne hne.symm, hz, hxy]
    · rw [if_neg hz, Function.update_of_ne hz]

/-- Every map of the subset is a product of exactly `4 n + 1` moves and identities. -/
theorem exists_length (hι : Function.Injective ι) {b : Fin q} (hb : ∀ x, ι x ≠ b)
    (g : Fin n → Fin n) : ∃ l, l.length = 4 * n + 1 ∧ ev l ∘ ι = ι ∘ g := by
  obtain ⟨l, h1, h2⟩ := genLe hι hb n g (by omega)
  refine ⟨l ++ List.replicate (4 * n + 1 - l.length) none, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate]
    omega
  · rw [ev_append, ev_replicate, ← h2]
    rfl

end Moves

end SsmOneFamilyExplicit
