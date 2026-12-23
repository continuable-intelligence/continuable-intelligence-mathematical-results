import ZarembaSeven.OddOrbit
import ZarembaSeven.Carried
import ZarembaSeven.Doubling

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The lettered tower law.

A tower system of `carried_levels` produces its words level by level,
`W (t + 1) U = W t (X U) [[x U, -1], [1, 0]] (W t (Y U))ᵀ`. When every connector lies between two
and five and every base word is the matrix of a shaped list (a body that begins with a letter from
two to four, or with a one and a letter from one to three; an end of the shape `EndA` or `EndB`;
letters from one to five), every word of every level is the matrix of a shaped list: the fold of
two different shaped lists with such a connector keeps the start of the left half and turns the
start of the right half into its end (`fold_word`, `sandwich_A`, `sandwich_B`). So the letters
of the tower are level-independent and the orbit law needs only the denominators.

* `oddOrb_shapedList`: a list with letters from one to five, a start shape and an end shape.
* `oddOrb_fold_shaped`: the fold of two shaped lists with a connector from two to five is
  the matrix of a shaped list.
* `oddOrb_levels_shaped`: every level of a tower system with connectors from two to five
  and shaped base words is the matrix of a shaped list; `oddOrb_levels_witness` shows that its
  hypotheses are satisfiable (one name, connector two, base list `[3, 2]`).
* `oddOrb_tower_of_sys`: a tower system with the hypotheses of `carried_levels` at
  `R 0 = 7 ^ c₀`, connectors from two to five, shaped base words and a name of cofactor one gives
  `OddOrbTower c₀`; with `oddOrb_oddTower_of_tower` it gives `OddTower`. Its subject is
  a finite tower system; it is an implication towards `OddTower`, not a premise of any theorem
  here.

Decide sites: none (no `decide`, `native_decide`, `interval_cases` or `fin_cases`). -/

/-- A shaped list: letters from one to five, a body that begins with a letter from two to four or
with a one and a letter from one to three, and an end of the shape `EndA` or `EndB`. -/
def oddOrb_shapedList (w : List ℕ) : Prop :=
  ∃ t : List ℕ, (StartA t ∨ StartB t) ∧ (EndA t w ∨ EndB t w) ∧ Letters w

/-- A shaped list of denominator `q` makes `q` shaped. -/
theorem oddOrb_shaped_of_list {w : List ℕ} (h : oddOrb_shapedList w) : Shaped (den w) := by
  obtain ⟨t, hs, he, lw⟩ := h
  exact ⟨t, w, hs, he, lw, rfl⟩

/-- The fold of two shaped lists with a connector from two to five is the matrix of a
shaped list: it begins as the body of the left half and ends as the reversed body of the right
half. -/
theorem oddOrb_fold_shaped {u v : List ℕ} (hu : oddOrb_shapedList u) (hv : oddOrb_shapedList v)
    (x : ℕ) (hx2 : 2 ≤ x) (hx5 : x ≤ 5) :
    ∃ w, oddOrb_shapedList w ∧ mat w = junctionMat (mat u) (x : ℤ) (-1) (mat v) := by
  obtain ⟨tu, hsu, heu, lu⟩ := hu
  obtain ⟨tv, hsv, hev, lv⟩ := hv
  have pu : ∃ e, u = tu ++ e := heu.elim EndA.prefix EndB.prefix
  have pv : ∃ e, v = tv ++ e := hev.elim EndA.prefix EndB.prefix
  have ltu : Letters tu := by
    obtain ⟨e, rfl⟩ := pu
    exact (letters_append.1 lu).1
  have ltv : Letters tv := by
    obtain ⟨e, rfl⟩ := pv
    exact (letters_append.1 lv).1
  obtain ⟨m, lm, em⟩ := fold_word (x - 1) (by omega) (by omega) pu hev lu
  rw [Nat.sub_add_cancel (by omega)] at em
  have lW : Letters (tu ++ m ++ tv.reverse) :=
    letters_append.2 ⟨letters_append.2 ⟨ltu, lm⟩, letters_reverse.2 ltv⟩
  refine ⟨tu ++ m ++ tv.reverse, ?_, em⟩
  rcases hsv with hA | hB
  · obtain ⟨r, hr⟩ := sandwich_A (t := tu) m hA
    exact ⟨tu ++ r, hsu.imp (·.append r) (·.append r), .inl hr, lW⟩
  · obtain ⟨r, hr⟩ := sandwich_B (t := tu) m hB
    exact ⟨tu ++ r, hsu.imp (·.append r) (·.append r), .inr hr, lW⟩

/-- Every level of a tower system with connectors from two to five and shaped base words is
the matrix of a shaped list. -/
theorem oddOrb_levels_shaped {ι : Type*} (x : ι → ℤ) (X Y : ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ t U, W (t + 1) U = junctionMat (W t (X U)) (x U) (-1) (W t (Y U)))
    (hx : ∀ U, 2 ≤ x U ∧ x U ≤ 5) (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W 0 U) :
    ∀ t U, ∃ w, oddOrb_shapedList w ∧ mat w = W t U := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro U
    obtain ⟨u, hu, eu⟩ := ih (X U)
    obtain ⟨v, hv, ev⟩ := ih (Y U)
    have hxU := hx U
    obtain ⟨w, hw, ew⟩ := oddOrb_fold_shaped hu hv (x U).toNat (by omega) (by omega)
    refine ⟨w, hw, ?_⟩
    rw [ew, eu, ev, hW t U, Int.toNat_of_nonneg (by omega)]

/-- The hypotheses of `oddOrb_levels_shaped` are satisfiable: one name, the connector two and the
base list `[3, 2]` (`2 / 7`). -/
theorem oddOrb_levels_witness :
    ∃ (x : Unit → ℤ) (X Y : Unit → Unit) (W : ℕ → Unit → Mat),
      (∀ t U, W (t + 1) U = junctionMat (W t (X U)) (x U) (-1) (W t (Y U))) ∧
      (∀ U, 2 ≤ x U ∧ x U ≤ 5) ∧ (∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W 0 U) := by
  refine ⟨fun _ => 2, id, id, fun t _ => Nat.rec (mat [3, 2]) (fun _ M => junctionMat M 2 (-1) M) t,
    fun t U => rfl, fun _ => by norm_num, fun _ => ⟨[3, 2], ?_, rfl⟩⟩
  refine ⟨[3], .inl ⟨3, [], by norm_num, by norm_num, rfl⟩, .inl ⟨1, le_rfl, by norm_num, rfl⟩, ?_⟩
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  omega

/-- A tower system with the hypotheses of `carried_levels` at `R 0 = 7 ^ c₀`, connectors
from two to five, shaped base words and a name `star` of cofactor one gives `OddOrbTower c₀`. -/
theorem oddOrb_tower_of_sys {ι : Type*} (c₀ : ℕ) (s ε x : ι → ℤ) (X Y : ι → ι)
    (Λ : Set (ι × ι × ℤ × ℤ)) (R : ℕ → ℤ) (W : ℕ → ι → Mat) (hR0 : R 0 = 7 ^ c₀)
    (hRs : ∀ t, R (t + 1) = 7 * R t ^ 2)
    (hW : ∀ t U, W (t + 1) U = junctionMat (W t (X U)) (x U) (-1) (W t (Y U)))
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = ε (X U) * ε (Y U))
    (hlam : ∀ U, s (Y U) * ε (Y (X U)) * s (X (X U)) * s (Y (Y U)) =
      s (X U) * ε (Y (Y U)) * s (X (Y U)) * s (Y (X U)))
    (hprod : ∀ U, (Y (X U), Y (Y U), 7 * s U - x U * s (X U) * s (Y U), s (X U) * s (Y U)) ∈ Λ)
    (hkap : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X B) * ε (X A) * s (Y A) - s A * s (X A) * ε (X B) * s (Y B)) = 0)
    (hclosed : ∀ A B n m, (A, B, n, m) ∈ Λ → (X A, X B, n, m) ∈ Λ)
    (h0q : ∀ U, (W 0 U).q = s U * R 0) (h1q : ∀ U, (W 1 U).q = s U * R 1)
    (h0det : ∀ U, det (W 0 U) = ε U)
    (h0link : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * (W 0 A).a - s A * (W 0 B).a) = n * s A * s B * R 0)
    (hx : ∀ U, 2 ≤ x U ∧ x U ≤ 5) (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W 0 U)
    (star : ι) (hstar : s star = 1) : OddOrbTower c₀ := by
  intro t
  have hR0pos : 0 < R 0 := by rw [hR0]; positivity
  have hq := (carried_levels s ε x X Y Λ R W hR0pos hRs hW hs hε hlam hprod hkap hclosed h0q h1q
    h0det h0link t).1 star
  rw [hstar, one_mul, oddOrb_levels_pow c₀ R hR0 hRs t] at hq
  obtain ⟨w, hw, ew⟩ := oddOrb_levels_shaped x X Y W hW hx h0 t star
  have hd : ((den w : ℕ) : ℤ) = ((7 ^ (2 ^ t * (c₀ + 1) - 1) : ℕ) : ℤ) := by
    rw [← (mat_den w).1, ew, hq]
    push_cast
    ring
  have hd' : den w = 7 ^ (2 ^ t * (c₀ + 1) - 1) := by exact_mod_cast hd
  exact hd' ▸ (oddOrb_shaped_of_list hw).isZaremba

end ZarembaSeven
