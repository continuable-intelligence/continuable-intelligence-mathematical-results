import TreeCoverDegeneracy.Minor

/-!
# The one-parameter representation of a greedily ordered graph

`W G u` is the list of earlier non-neighbours of `u` and `kap G u` its length. In a greedy order
(maximum cardinality search) the vectors `φ ε u`, with coordinates `ε ^ (a * M u)` for
`kap G u ≤ a` and the remaining coordinates determined by prescribed inner products with the
vectors of `W G u`, have the required non-orthogonality for small `ε`.
-/

set_option autoImplicit false

namespace GraphNullity

open Filter Asymptotics Topology Finset

section Det

/-- A determinant with bounded entries is bounded. -/
theorem det_isBigO_one {m : ℕ} {N : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hO : ∀ t s, (fun ε => N ε t s) =O[𝓝[>] 0] fun _ => (1 : ℝ)) :
    (fun ε => (N ε).det) =O[𝓝[>] 0] fun _ => (1 : ℝ) := by
  have hdet : (fun ε => (N ε).det) = fun ε => ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ s, N ε (σ s) s := by
    funext ε; rw [Matrix.det_apply']
  rw [hdet]
  refine IsBigO.fun_sum fun σ _ => IsBigO.const_mul_left ?_ _
  have := IsBigO.finsetProd (s := univ) (l := 𝓝[>] (0 : ℝ)) (f := fun s ε => N ε (σ s) s)
    (g := fun _ _ => (1 : ℝ)) (fun s _ => hO _ s)
  simpa using this

theorem pow_isBigO_pow {a b : ℕ} (h : a ≤ b) :
    (fun ε : ℝ => ε ^ b) =O[𝓝[>] 0] fun ε : ℝ => ε ^ a := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg hε.1.le _),
    Real.norm_of_nonneg (pow_nonneg hε.1.le _)]
  exact pow_le_pow_of_le_one hε.1.le hε.2.le h

theorem pow_isBigO_one (b : ℕ) : (fun ε : ℝ => ε ^ b) =O[𝓝[>] 0] fun _ => (1 : ℝ) := by
  simpa using pow_isBigO_pow (Nat.zero_le b)

theorem pow_isLittleO_pow {a b : ℕ} (h : a < b) :
    (fun ε : ℝ => ε ^ b) =o[𝓝[>] 0] fun ε : ℝ => ε ^ a :=
  (isLittleO_pow_pow (𝕜 := ℝ) h).mono nhdsWithin_le_nhds

end Det

variable {n : ℕ}

/-- The earlier non-neighbours of `u`. -/
def W (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : Finset (Fin n) :=
  univ.filter fun w => w < u ∧ ¬ G.Adj w u

/-- Their number. -/
def kap (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ := (W G u).card

/-- The order of `Fin n` is greedy for `G`: when `i` is placed, it has at most as many earlier
non-neighbours as a later `j` has at that stage. -/
def Greedy (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ i j, i ≤ j → kap G i ≤ ((W G j).filter (· < i)).card

theorem card_filter_lt_emb {s : Finset (Fin n)} {m : ℕ} (h : s.card = m) (t : Fin m) :
    (s.filter (· < s.orderEmbOfFin h t)).card = t := by
  have key : s.filter (· < s.orderEmbOfFin h t) = (Finset.Iio t).image (s.orderEmbOfFin h) := by
    ext x
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hx, hlt⟩
      have hx' : x ∈ Set.range (s.orderEmbOfFin h) := by simpa using hx
      obtain ⟨y, rfl⟩ := hx'
      exact ⟨y, mem_Iio.2 ((s.orderEmbOfFin h).lt_iff_lt.1 hlt), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨s.orderEmbOfFin_mem h y, (s.orderEmbOfFin h).lt_iff_lt.2 (mem_Iio.1 hy)⟩
  rw [key, card_image_of_injective _ (s.orderEmbOfFin h).injective, Fin.card_Iio]

/-- In a greedy order the `s`-th member of `W j`, or of `W j` with one more earlier vertex, has at
most `s` earlier non-neighbours. -/
theorem kap_le_index {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : Greedy G) {j : Fin n}
    {X : Finset (Fin n)} (hWX : W G j ⊆ X) (hX : ∀ x ∈ X, x ≤ j) {m : ℕ} (h : X.card = m)
    (s : Fin m) :
    kap G (X.orderEmbOfFin h s) ≤ s := by
  have hmem : X.orderEmbOfFin h s ∈ X := by simp
  refine (hG _ j (hX _ hmem)).trans ?_
  rw [← card_filter_lt_emb h s]
  exact card_le_card (filter_subset_filter _ hWX)

end GraphNullity
