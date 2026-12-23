import ExactGapFamilyTwo.LawBlock

/-!
# Subcubes of the lower bound inside the promise

The promise problem `Prom χ f d j b` (`LawBlock.lean`) asks `UNB_d` on `A`, `|A| = d + 2j`,
under the promise `s_B ≠ 0`, `|B| = b`, with `d + j - 2` queries. Fix `c = ⌊b/2⌋ + 1` variables
of the block to the sign `+1`: then `s_B ≥ c - (b - c) ≥ 1` on the whole subcube of the other
variables, so the promise holds there, and the restriction of `EXACT^{d+2j}_{j,j+d}` to that
subcube is `EXACT^{d+2j-c}_{j,j+d}`. When `c ≤ j`, i.e. `b < 2j`, its lower bound `j + d - 1`
(`lower_right`) exceeds the budget `d + j - 2`.

* `Solv.comap`: a solvable kernel stays solvable along any map of inputs.
* `fixLast`, `foldLast`, `solv_fixLast`: the subcube with the last `c` variables fixed to
  `false` (sign `+1`), the fixed variables folded into the index `0`.
* `isUnb_exactFn_center`: `EXACT^{d+2j}_{j,j+d}` is `UNB_d` on all `d + 2j` signs.
* `not_prom_lt`: no block `b < 2j` in the model `EXACT^{d+2j}_{j,j+d}`.
* `not_promAll_lt`, `two_mul_le_of_promAll`: the formula
  `∀ χ f, IsSign χ → IsUnb χ f d → Prom χ f d j b` fails for every `1 ≤ b < 2j`, so a block
  size that serves every model has `2j ≤ b`.
* `not_prom_lt_four`: in the model of `EXACT^n_{2,n-2}` every block `1 ≤ b < 4` is refuted.

No `decide`; `omega` only for arithmetic of sizes and budgets.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

theorem IsGram.comap {X X' : Type} {K : X → X → ℝ} (hK : IsGram K) (e : X' → X) :
    IsGram fun x y => K (e x) (e y) := by
  obtain ⟨W, hW, v, hv⟩ := hK
  exact ⟨W, hW, fun x => v (e x), fun x y => hv (e x) (e y)⟩

/-- **Restriction of inputs.** A solvable kernel stays solvable along any map of inputs. -/
theorem Solv.comap {X X' ι : Type} [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} (e : X' → X) :
    ∀ {T : ℕ} {K : X → X → ℝ}, Solv χ f T K →
      Solv (fun x i => χ (e x) i) (fun x => f (e x)) T fun x y => K (e x) (e y)
  | 0, _, hK => ⟨hK.1.comap e, fun x y hxy => hK.2 (e x) (e y) hxy⟩
  | _ + 1, _, ⟨M, hM, hK, hT⟩ =>
    ⟨fun i x y => M i (e x) (e y), fun i => (hM i).comap e, fun x y => hK (e x) (e y),
      (Solv.comap e hT).of_eq fun x y => Finset.sum_congr rfl fun i _ => by cases i <;> rfl⟩

/-- The subcube: the last `c` variables are fixed to `false` (the sign `+1`). -/
def fixLast (n' c : ℕ) (x : Input n') : Input (n' + c) := fun i =>
  Sum.elim x (fun _ => false) (finSumFinEquiv.symm i)

/-- The fold of the query register: a query of a fixed variable becomes the index `0`. -/
def foldLast (n' c : ℕ) : Option (Fin (n' + c)) → Option (Fin n')
  | none => none
  | some i => Sum.elim some (fun _ => none) (finSumFinEquiv.symm i)

theorem sgn_fixLast {n' c : ℕ} (x y : Input n') (i : Option (Fin (n' + c))) :
    sgn (fun x i => bitSign (fixLast n' c x) i) x i *
        sgn (fun x i => bitSign (fixLast n' c x) i) y i =
      sgn bitSign x (foldLast n' c i) * sgn bitSign y (foldLast n' c i) := by
  rcases i with _ | i
  · rfl
  · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
    rcases p with a | u
    · simp [sgn, foldLast, bitSign, fixLast]
    · simp [sgn, foldLast, bitSign, fixLast]

/-- **The subcube inherits every solvable kernel**, with `n'` free variables. -/
theorem solv_fixLast {n' c : ℕ} {f : Input (n' + c) → Bool} {T : ℕ}
    {K : Input (n' + c) → Input (n' + c) → ℝ} (h : Solv (bitSign (n := n' + c)) f T K) :
    Solv (bitSign (n := n')) (fun x => f (fixLast n' c x)) T
      fun x y => K (fixLast n' c x) (fixLast n' c y) :=
  Solv.fold (foldLast n' c) (fun x y i => sgn_fixLast x y i) (Solv.comap (fixLast n' c) h)

theorem sA_fixLast {n' c : ℕ} (x : Input n') :
    sA bitSign Finset.univ (fixLast n' c x) = sA bitSign Finset.univ x + c := by
  unfold sA
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [bitSign, fixLast]

theorem weight_fixLast {n' c : ℕ} (x : Input n') : weight (fixLast n' c x) = weight x := by
  have h1 := sum_bitSign (fixLast n' c x)
  have h2 := sum_bitSign x
  have h3 := sA_fixLast (c := c) x
  unfold sA at h3
  rw [h1, h2] at h3
  push_cast at h3
  have h4 : (weight (fixLast n' c x) : ℝ) = weight x := by linarith
  exact_mod_cast h4

theorem exactFn_fixLast {n' c k l : ℕ} (x : Input n') :
    exactFn (n' + c) k l (fixLast n' c x) = exactFn n' k l x := by
  simp only [exactFn, weight_fixLast]

/-- On the block made of `Q0` and of the fixed variables the sum is `s_{Q0} + c`. -/
theorem sA_fixLast_block {n' c : ℕ} (Q0 : Finset (Fin n')) (x : Input n') :
    sA bitSign ((Q0.disjSum Finset.univ).map finSumFinEquiv.toEmbedding) (fixLast n' c x) =
      sA bitSign Q0 x + c := by
  unfold sA
  rw [Finset.sum_map, Finset.sum_disjSum]
  simp [bitSign, fixLast]

/-- `EXACT^{d+2j}_{j,j+d}` in the `±1` form asks whether `s² = d²`. -/
theorem isUnb_exactFn_center {n d j : ℕ} (hn : n = d + 2 * j) :
    IsUnb (bitSign (n := n)) (exactFn n j (j + d)) d := by
  intro x
  have hs : sA bitSign Finset.univ x = (n : ℝ) - 2 * weight x := sum_bitSign x
  have hn' : (n : ℝ) = d + 2 * j := by rw [hn]; push_cast; ring
  rw [hs, hn', exactFn, decide_eq_true_iff]
  constructor
  · rintro (h | h)
    · rw [h]
      ring
    · rw [h]
      push_cast
      ring
  · intro h
    have h1 : ((weight x : ℝ) - j) * ((weight x : ℝ) - (j + d)) = 0 := by
      linear_combination h / 4
    rcases mul_eq_zero.1 h1 with h2 | h2
    · left
      exact_mod_cast sub_eq_zero.1 h2
    · right
      have h3 : (weight x : ℝ) = ((j + d : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h3

/-- **No block `b < 2j`** in the model `EXACT^{d+2j}_{j,j+d}`: the subcube with `⌊b/2⌋ + 1`
variables of the block fixed to `+1` lies inside the promise and carries the lower bound
`j + d - 1 > d + j - 2`. -/
theorem not_prom_lt {n d j b : ℕ} (hn : n = d + 2 * j) (hd : 0 < d) (hb : 1 ≤ b)
    (hbj : b < 2 * j) : ¬ Prom (bitSign (n := n)) (exactFn n j (j + d)) d j b := by
  intro hP
  obtain ⟨c, hc⟩ : ∃ c, c = b / 2 + 1 := ⟨_, rfl⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + c := ⟨n - c, by omega⟩
  obtain ⟨Q0, -, hQ0⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n'))) (n := b - c) (by simp; omega)
  obtain ⟨B, hBdef⟩ : ∃ B : Finset (Fin (n' + c)),
      B = (Q0.disjSum Finset.univ).map finSumFinEquiv.toEmbedding := ⟨_, rfl⟩
  have hB : B.card = b := by
    rw [hBdef, Finset.card_map, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin, hQ0]
    omega
  have hpos : ∀ x : Input n', 1 ≤ sA bitSign B (fixLast n' c x) := by
    intro x
    rw [hBdef, sA_fixLast_block]
    have h1 := abs_sA_le (isSign_bitSign n') Q0 x
    rw [hQ0] at h1
    have h2 := neg_abs_le (sA bitSign Q0 x)
    have hcb : c ≤ b := by omega
    have h3 : ((b - c : ℕ) : ℝ) = (b : ℝ) - c := Nat.cast_sub hcb
    have h4 : (b : ℝ) + 1 ≤ 2 * (c : ℝ) := by exact_mod_cast (show b + 1 ≤ 2 * c by omega)
    linarith
  obtain ⟨g, hgdef⟩ : ∃ g : Input (n' + c) → ℝ,
      g = fun x => if sA bitSign B x = 0 then 0 else 1 := ⟨_, rfl⟩
  have hS := hP Finset.univ B g (Finset.subset_univ _) (by simp; omega) hB fun x hx =>
    ⟨rfl, fun h0 => hx (by rw [hgdef]; simp [h0])⟩
  have h2 := solv_fixLast hS
  have hf : (fun x => exactFn (n' + c) j (j + d) (fixLast n' c x)) = exactFn n' j (j + d) :=
    funext fun x => exactFn_fixLast x
  rw [hf] at h2
  have hg1 : ∀ x : Input n', g (fixLast n' c x) = 1 := by
    intro x
    have h0 : sA bitSign B (fixLast n' c x) ≠ 0 := by
      have := hpos x
      intro h
      linarith
    rw [hgdef]
    simp [h0]
  have h3 : Solv (bitSign (n := n')) (exactFn n' j (j + d)) (d + j - 2) fun _ _ => 1 :=
    h2.of_eq fun x y => by rw [hg1 x, hg1 y, one_mul]
  have h4 := lower_right (n := n') hd (by omega) (computesExactly_of_solv h3)
  omega

/-- **The class `b < 2j` is refuted for every model**: the formula
`∀ χ f, IsSign χ → IsUnb χ f d → Prom χ f d j b` fails for every `1 ≤ b < 2j`. -/
theorem not_promAll_lt {d j b : ℕ} (hd : 0 < d) (hb : 1 ≤ b) (hbj : b < 2 * j) :
    ¬ ∀ (X ι : Type) [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool),
      IsSign χ → IsUnb χ f d → Prom χ f d j b := by
  intro hall
  exact not_prom_lt rfl hd hb hbj (hall (Input (d + 2 * j)) (Fin (d + 2 * j)) bitSign
    (exactFn (d + 2 * j) j (j + d)) (isSign_bitSign _) (isUnb_exactFn_center rfl))

/-- A block size that serves every model of `UNB_d` at `(d, j)` satisfies `2j ≤ b`. -/
theorem two_mul_le_of_promAll {d j b : ℕ} (hd : 0 < d) (hb : 1 ≤ b)
    (h : ∀ (X ι : Type) [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool),
      IsSign χ → IsUnb χ f d → Prom χ f d j b) : 2 * j ≤ b := by
  by_contra hlt
  exact not_promAll_lt hd hb (by omega) h

/-- In the model of `EXACT^n_{2,n-2}` (`d = n - 4`, `j = 2`) no block `1 ≤ b < 4` works;
with `not_prom_odd` the live blocks are the even `b` with `4 ≤ b ≤ n`. -/
theorem not_prom_lt_four (n : ℕ) (hn : 6 ≤ n) {b : ℕ} (hb : 1 ≤ b) (hb4 : b < 4) :
    ¬ Prom (bitSign (n := n)) (exactFn n 2 (n - 2)) (n - 4) 2 b := by
  have e : n - 2 = 2 + (n - 4) := by omega
  rw [e]
  exact not_prom_lt (by omega) (by omega) hb (by omega)

end ExactGapFamilyTwo
