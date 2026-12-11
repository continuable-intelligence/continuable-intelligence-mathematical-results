import PartitionDiameter.Diameter

/-!
# Relations between the statements

Walks of the polytope and of the exchange graph, the two forms of the bound, the conjecture.
-/

set_option autoImplicit false

namespace PartitionPolytope

open Finset

/-- A walk keeps the shape. -/
theorem shape_getVert {m n : ℕ} {p q : Fin m → Fin n}
    (w : (exchangeGraph (Fin m) (Fin n)).Walk p q) (i : ℕ) : shape (w.getVert i) = shape p := by
  induction i with
  | zero => rw [SimpleGraph.Walk.getVert_zero]
  | succ i ih =>
    by_cases hi : i < w.length
    · have hm : Move (w.getVert i) (w.getVert (i + 1)) := w.adj_getVert_succ hi
      rw [← hm.shape_eq]; exact ih
    · rw [SimpleGraph.Walk.getVert_of_length_le w (by omega)]
      rw [SimpleGraph.Walk.getVert_of_length_le w (by omega)] at ih; exact ih

/-- Edge walks of the polytope and walks of the exchange graph are the same, length by length. -/
theorem edgeWalk_iff {m n : ℕ} (p q : Fin m → Fin n) (hs : shape p = shape q) (t : ℕ) :
    EdgeWalk (partitionPolytope (Fin m) (shape p)) t (incidence p) (incidence q) ↔
      ∃ w : (exchangeGraph (Fin m) (Fin n)).Walk p q, w.length = t := by
  constructor
  · rintro ⟨f, h0, ht, hv, he⟩
    have hv' : ∀ i, i ≤ t → ∃ r : Fin m → Fin n, shape r = shape p ∧ incidence r = f i := by
      intro i hi
      have := hv i hi
      rw [extremePoints_partitionPolytope] at this
      obtain ⟨r, hr, e⟩ := this
      exact ⟨r, hr, e⟩
    have key : ∀ i, i ≤ t → ∀ r : Fin m → Fin n, shape r = shape p → incidence r = f i →
        ∃ w : (exchangeGraph (Fin m) (Fin n)).Walk p r, w.length = i := by
      intro i
      induction i with
      | zero =>
        intro _ r _ hr
        have : r = p := incidence_injective (hr.trans h0)
        subst this
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ i ih =>
        intro hi r hrs hr
        obtain ⟨r', hrs', hr'⟩ := hv' i (by omega)
        obtain ⟨w, hw⟩ := ih (by omega) r' hrs' hr'
        have hstep := he i (by omega)
        rw [← hr, ← hr', ← hrs'] at hstep
        have hne : r' ≠ r := fun h => hstep.1 (by rw [h])
        have hm : Move r' r := (edge_iff (hrs'.trans hrs.symm) hne).1 hstep.2
        have ha : (exchangeGraph (Fin m) (Fin n)).Adj r' r := hm
        exact ⟨w.concat ha, by rw [SimpleGraph.Walk.length_concat, hw]⟩
    exact key t le_rfl q hs.symm ht.symm
  · rintro ⟨w, rfl⟩
    refine ⟨fun i => incidence (w.getVert i), by simp, by simp, ?_, ?_⟩
    · intro i _
      rw [extremePoints_partitionPolytope]
      exact ⟨_, shape_getVert w i, rfl⟩
    · intro i hi
      have ha := w.adj_getVert_succ hi
      have hm : Move (w.getVert i) (w.getVert (i + 1)) := ha
      refine ⟨incidence_ne ha.ne, ?_⟩
      have := (edge_iff hm.shape_eq ha.ne).2 hm
      rwa [shape_getVert w i] at this

/-- The polytope form and the partition form with the size are one sentence. -/
theorem size_iff_diameter : StatementAsymptoticSize ↔ StatementDiameter := by
  constructor
  · intro H ε hε
    obtain ⟨c, h⟩ := H ε hε
    refine ⟨c, fun m n κ x hx y hy => ?_⟩
    obtain ⟨p, rfl⟩ := exists_shape hx.1
    rw [extremePoints_partitionPolytope] at hx hy
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨q', hq', rfl⟩ := hy
    have e : shape q = shape p := hq
    have e' : shape q' = shape p := hq'
    obtain ⟨w, hw⟩ := h m n q q' (e.trans e'.symm)
    refine ⟨w.length, ?_, ?_⟩
    · rw [← e]; exact (edgeWalk_iff q q' (e.trans e'.symm) _).2 ⟨w, rfl⟩
    · rw [← e]; exact hw
  · intro H ε hε
    obtain ⟨c, h⟩ := H ε hε
    refine ⟨c, fun m n p p' hs => ?_⟩
    have hp := incidence_mem_extremePoints p
    have hp' := incidence_mem_extremePoints p'
    rw [← hs] at hp'
    obtain ⟨t, ht, hb⟩ := h m n (shape p) _ hp _ hp'
    obtain ⟨w, rfl⟩ := (edgeWalk_iff p p' hs t).1 ht
    exact ⟨w, hb⟩

/-- The size form gives the out-degree form: delete the items that are loops. -/
theorem asymptotic_of_size (H : StatementAsymptoticSize) : StatementAsymptotic := by
  classical
  intro ε hε
  obtain ⟨c, h⟩ := H ε hε
  refine ⟨c, fun m n p p' hs => ?_⟩
  let e : Fin (Fintype.card {j // p j ≠ p' j}) ≃ {j // p j ≠ p' j} := (Fintype.equivFin _).symm
  let ι : Fin (Fintype.card {j // p j ≠ p' j}) → Fin m := fun i => (e i).1
  have hι : Function.Injective ι := Subtype.val_injective.comp e.injective
  have hre : ∀ f : Fin m → Fin n, shape (f ∘ ι) = shape (fun j : {j // p j ≠ p' j} => f j) := by
    intro f
    funext v
    exact Finset.card_equiv e fun i => by simp [ι]
  have hs' : shape (p ∘ ι) = shape (p' ∘ ι) := by
    rw [hre, hre]; exact shape_moved' hs
  obtain ⟨w, hw⟩ := h _ n (p ∘ ι) (p' ∘ ι) hs'
  obtain ⟨w', hw'⟩ := Within.extend hι p (f := p' ∘ ι) ⟨w, le_rfl⟩
  have he : upd p ι (p' ∘ ι) = p' := by
    funext j
    by_cases hj : p j = p' j
    · rw [upd_of_not _ (by rintro ⟨i, rfl⟩; exact (e i).2 hj), hj]
    · have := upd_apply (r := p) hι (p' ∘ ι) (e.symm ⟨j, hj⟩)
      simpa [ι] using this
  have hk : maxSize (p ∘ ι) = maxOutDegree p p' := by
    unfold maxSize maxOutDegree
    rw [hre]
    exact Finset.sup_congr rfl fun v _ => shape_moved p p' v
  rw [hk] at hw
  refine ⟨w'.copy rfl he, ?_⟩
  rw [SimpleGraph.Walk.length_copy]
  have : (w'.length : ℝ) ≤ w.length := by exact_mod_cast hw'
  exact this.trans hw

/-- One theorem in two forms: the bound with the largest out-degree and the bound for the
diameter. -/
theorem asymptotic_iff_diameter : StatementAsymptotic ↔ StatementDiameter :=
  ⟨fun H => size_iff_diameter.1 fun ε hε => by
    obtain ⟨c, h⟩ := H ε hε
    refine ⟨c, fun m n p p' hs => ?_⟩
    obtain ⟨w, hw⟩ := h m n p p' hs
    have h1 : (maxOutDegree p p' : ℝ) ≤ maxSize p := by
      exact_mod_cast maxOutDegree_le_maxSize p p'
    exact ⟨w, hw.trans (by
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 4 / 3 + ε)])⟩,
    fun H => asymptotic_of_size (size_iff_diameter.2 H)⟩

/-- The bound of Conjecture 1.3 of the source, with zero sizes and any order of the sizes. -/
def ConjectureAllShapes : Prop := ∃ c : ℕ, ∀ (m n : ℕ) (κ : Fin n → ℕ),
  ∀ x ∈ (partitionPolytope (Fin m) κ).extremePoints ℝ,
  ∀ y ∈ (partitionPolytope (Fin m) κ).extremePoints ℝ,
    ∃ t : ℕ, EdgeWalk (partitionPolytope (Fin m) κ) t x y ∧
      t ≤ ⌈(4 * (univ.sup κ : ℕ) : ℝ) / 3⌉₊ + c

/-- The conjecture implies the statement, with one constant for all `ε`. -/
theorem statementDiameter_of_conjecture : ConjectureAllShapes → StatementDiameter := by
  rintro ⟨c, h⟩ ε hε
  refine ⟨c + 1, fun m n κ x hx y hy => ?_⟩
  obtain ⟨t, ht, hb⟩ := h m n κ x hx y hy
  refine ⟨t, ht, ?_⟩
  have h1 := (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (4 * (univ.sup κ : ℕ) : ℝ) / 3)).le
  have h2 : (t : ℝ) ≤ (⌈(4 * (univ.sup κ : ℕ) : ℝ) / 3⌉₊ : ℝ) + c := by exact_mod_cast hb
  have h3 : 0 ≤ ε * ((univ.sup κ : ℕ) : ℝ) := by positivity
  push_cast
  linarith

/-- No additive constant from some `κ₁` on, uniformly in the shape. -/
theorem main_eventually : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ (m n : ℕ) (κ : Fin n → ℕ),
    K ≤ univ.sup κ →
    ∀ x ∈ (partitionPolytope (Fin m) κ).extremePoints ℝ,
    ∀ y ∈ (partitionPolytope (Fin m) κ).extremePoints ℝ,
      ∃ t : ℕ, EdgeWalk (partitionPolytope (Fin m) κ) t x y ∧
        (t : ℝ) ≤ (4 / 3 + ε) * (univ.sup κ : ℕ) := by
  intro ε hε
  obtain ⟨c, h⟩ := main_diameter (ε / 2) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * c / ε)
  refine ⟨K, fun m n κ hκ x hx y hy => ?_⟩
  obtain ⟨t, ht, hb⟩ := h m n κ x hx y hy
  refine ⟨t, ht, hb.trans ?_⟩
  rw [div_lt_iff₀ hε] at hK
  have : (K : ℝ) ≤ (univ.sup κ : ℕ) := by exact_mod_cast hκ
  nlinarith

/-- The polytope is nonempty if and only if the sizes sum to `m`. -/
theorem nonempty_iff {m n : ℕ} (κ : Fin n → ℕ) :
    (partitionPolytope (Fin m) κ).Nonempty ↔ ∑ v, κ v = m := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := exists_shape hx
    unfold shape
    have := Finset.card_eq_sum_card_fiberwise (f := p) (s := univ) (t := univ) (by simp)
    simpa using this.symm
  · intro h
    have hcard : Fintype.card (Fin m) = Fintype.card (Σ v, Fin (κ v)) := by simp [h]
    let e := Fintype.equivOfCardEq hcard
    refine ⟨incidence fun j => (e j).1, ?_⟩
    have hk : shape (fun j => (e j).1) = κ := funext fun v => by
      have : #{j | (e j).1 = v} = #(univ : Finset (Fin (κ v))) := by
        refine (card_bij (fun i _ => e.symm ⟨v, i⟩) (by simp) (fun a _ b _ hab => ?_) ?_).symm
        · simpa using e.symm.injective hab
        · intro j hj
          have hj' : (e j).1 = v := by simpa using hj
          subst hj'
          exact ⟨(e j).2, mem_univ _, by simp⟩
      simpa [shape] using this
    have := incidence_mem (fun j => (e j).1)
    rwa [hk] at this

/-- For `ε ≥ 1/6` the bound follows from `⌈3κ₁/2⌉`, with the constant `1`. -/
theorem bound_of_sixth_le (ε : ℝ) (hε : 1 / 6 ≤ ε) : ∀ (m n : ℕ) (p p' : Fin m → Fin n),
    shape p = shape p' →
    ∃ w : (exchangeGraph (Fin m) (Fin n)).Walk p p',
      (w.length : ℝ) ≤ (4 / 3 + ε) * maxSize p + 1 := by
  intro m n p p' hs
  obtain ⟨w, hw⟩ := exists_walk_threeHalves (maxSize p) p p' hs fun v =>
    (Finset.le_sup (f := outDegree p p') (Finset.mem_univ v)).trans (maxOutDegree_le_maxSize p p')
  refine ⟨w, ?_⟩
  have : (2 * w.length : ℝ) ≤ 3 * maxSize p + 1 := by exact_mod_cast hw
  have h0 : (0 : ℝ) ≤ maxSize p := Nat.cast_nonneg _
  nlinarith

end PartitionPolytope
