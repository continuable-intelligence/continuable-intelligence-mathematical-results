import PartitionDiameter.Full

/-!
# The diameter of the real polytopes
-/

set_option autoImplicit false

namespace PartitionPolytope

open Finset

/-- A cyclic exchange keeps the shape. -/
theorem Move.shape_eq {α β : Type*} [Fintype α] [DecidableEq β] {p q : α → β} (h : Move p q) :
    shape p = shape q := by
  obtain ⟨τ, -, -, rfl⟩ := h
  funext v
  unfold shape
  exact (card_bij (fun j _ => τ j) (by simp) (fun a _ b _ hab => τ.injective hab)
    (fun j hj => ⟨τ.symm j, by simpa using hj, by simp⟩)).symm

theorem incidence_ne {α β : Type*} [DecidableEq β] {p q : α → β} (h : p ≠ q) :
    (incidence p : β → α → ℝ) ≠ incidence q := by
  intro he
  refine h (funext fun j => ?_)
  have := congrFun (congrFun he (p j)) j
  simp only [incidence, if_true] at this
  by_contra hne
  rw [if_neg fun h' => hne h'.symm] at this
  exact one_ne_zero this

/-- A partition polytope with a point has a partition of its shape. -/
theorem exists_shape {m n : ℕ} {κ : Fin n → ℕ} {x : Fin n → Fin m → ℝ}
    (hx : x ∈ partitionPolytope (Fin m) κ) : ∃ p : Fin m → Fin n, shape p = κ := by
  obtain ⟨h1, h2, -⟩ := hx
  have hsum : ∑ v, κ v = m := by
    have h3 : (∑ v, (κ v : ℝ)) = m := by
      calc (∑ v, (κ v : ℝ)) = ∑ v, ∑ j, x v j := sum_congr rfl fun v _ => (h1 v).symm
        _ = ∑ j, ∑ v, x v j := sum_comm
        _ = m := by simp [h2]
    exact_mod_cast h3
  have hcard : Fintype.card (Fin m) = Fintype.card (Σ v, Fin (κ v)) := by simp [hsum]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨fun j => (e j).1, funext fun v => ?_⟩
  have : #{j | (e j).1 = v} = #(univ : Finset (Fin (κ v))) := by
    refine (card_bij (fun i _ => e.symm ⟨v, i⟩) (by simp) (fun a _ b _ hab => ?_) ?_).symm
    · simpa using e.symm.injective hab
    · intro j hj
      have hj' : (e j).1 = v := by simpa using hj
      subst hj'
      exact ⟨(e j).2, mem_univ _, by simp⟩
  simpa [shape] using this

/-- The diameter of every partition polytope is at most `(4/3 + ε) κ₁ + c`. -/
theorem main_diameter : StatementDiameter := by
  intro ε hε
  obtain ⟨c, h⟩ := main_asymptotic_size ε hε
  refine ⟨c, fun m n κ x hx y hy => ?_⟩
  obtain ⟨p, rfl⟩ := exists_shape hx.1
  rw [extremePoints_partitionPolytope] at hx hy
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨q', hq', rfl⟩ := hy
  have hqs : shape q = shape p := hq
  have hqs' : shape q' = shape p := hq'
  obtain ⟨w, hw⟩ := h m n q q' (hqs.trans hqs'.symm)
  have hshape : ∀ i, shape (w.getVert i) = shape p := by
    intro i
    induction i with
    | zero => rw [SimpleGraph.Walk.getVert_zero]; exact hqs
    | succ i ih =>
      by_cases hi : i < w.length
      · have hadj := w.adj_getVert_succ hi
        have hmove : Move (w.getVert i) (w.getVert (i + 1)) := hadj
        rw [← hmove.shape_eq]; exact ih
      · rw [SimpleGraph.Walk.getVert_of_length_le w (by omega)]; exact hqs'
  refine ⟨w.length, ⟨fun i => incidence (w.getVert i), ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · intro i _
    rw [extremePoints_partitionPolytope]
    exact ⟨_, hshape i, rfl⟩
  · intro i hi
    have hadj := w.adj_getVert_succ hi
    have hmove : Move (w.getVert i) (w.getVert (i + 1)) := hadj
    refine ⟨incidence_ne hadj.ne, ?_⟩
    have := (edge_iff hmove.shape_eq hadj.ne).2 hmove
    rwa [hshape i] at this
  · have : maxSize q = univ.sup (shape p) := by rw [maxSize, hqs]
    rw [← this]
    exact hw

end PartitionPolytope
