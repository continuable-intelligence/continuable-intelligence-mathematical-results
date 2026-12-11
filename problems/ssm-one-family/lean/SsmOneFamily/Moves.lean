import Mathlib

set_option autoImplicit false

/-!
# Moves generate all maps of a set with a buffer point

A move sends one point to another and fixes the rest. Products of moves of `Fin q` realise every
map of a subset that misses a point.
-/

namespace SsmOneFamily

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

/-- One length serves for all maps of the subset. -/
theorem exists_length (hι : Function.Injective ι) {b : Fin q} (hb : ∀ x, ι x ≠ b) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ g : Fin n → Fin n, ∃ l, l.length = B ∧ ev l ∘ ι = ι ∘ g := by
  have h : ∀ g : Fin n → Fin n, Gen ι g := fun g => gen hι hb n g (by omega)
  choose l hl using h
  refine ⟨(Finset.univ.sup fun g => (l g).length) + 1, by omega, fun g => ?_⟩
  have hle : (l g).length ≤ Finset.univ.sup fun g => (l g).length :=
    Finset.le_sup (f := fun g => (l g).length) (Finset.mem_univ g)
  refine ⟨l g ++ List.replicate ((Finset.univ.sup fun g => (l g).length) + 1 - (l g).length) none,
    ?_, ?_⟩
  · rw [List.length_append, List.length_replicate]
    omega
  · rw [ev_append, ev_replicate, ← hl g]
    rfl

end Moves

end SsmOneFamily
