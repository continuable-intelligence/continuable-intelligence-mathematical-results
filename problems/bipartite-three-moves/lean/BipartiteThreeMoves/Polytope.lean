import BipartiteThreeMoves.Main
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # The edges of the real independent-set polytope

The convex hull of the incidence vectors of independent sets has these vectors as vertices, and two
of them span a one-dimensional exposed face exactly when the symmetric difference induces a
connected subgraph (Chvátal). So `skeleton` is the edge graph of the polytope. -/

set_option autoImplicit false

universe u

namespace BipartiteThreeMoves.Polytope

open scoped symmDiff

section Prelude

variable {V : Type*} {G : SimpleGraph V}

/-- Independence of a finite vertex set. -/
def Independent (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ ⦃a b⦄, a ∈ X → b ∈ X → ¬G.Adj a b

/-- A connected symmetric difference, with an anchor. -/
def Move [DecidableEq V] (G : SimpleGraph V) (P Q : Finset V) : Prop :=
  ∃ a ∈ P ∆ Q, ∀ b ∈ P ∆ Q, Within G (P ∆ Q) a b

theorem Move.ne [DecidableEq V] {P Q : Finset V} (h : Move G P Q) : P ≠ Q := by
  rintro rfl
  obtain ⟨v, hv, _⟩ := h
  simp at hv

theorem move_iff [DecidableEq V] {P Q : Finset V} : Move G P Q ↔ Linked G (P ∆ Q) :=
  ⟨fun ⟨_, ha, h⟩ => linked_of_hub ha h, fun h => by
    obtain ⟨a, ha⟩ := (linked_iff.mp h).1
    exact ⟨a, ha, fun b hb => h.within ha hb⟩⟩

theorem independent_iff {X : Finset V} : Independent G X ↔ G.IsIndepSet (X : Set V) :=
  ⟨fun h _ ha _ hb _ => h ha hb, fun h _ _ ha hb he => h ha hb he.ne he⟩

end Prelude

section Geometry

open Finset Set



variable {V : Type*} [DecidableEq V]

/-- The actual zero-one point of the ambient coordinate space. -/
def incidence (I : Finset V) : V → ℝ := fun v => if v ∈ I then 1 else 0

theorem incidence_apply_mem {I : Finset V} {v : V} (h : v ∈ I) : incidence I v = 1 :=
  if_pos h

theorem incidence_apply_notMem {I : Finset V} {v : V} (h : v ∉ I) : incidence I v = 0 :=
  if_neg h

theorem incidence_injective : Function.Injective (incidence : Finset V → V → ℝ) := by
  intro I J h
  ext v
  have e := congrFun h v
  by_cases hi : v ∈ I <;> by_cases hj : v ∈ J <;> simp_all [incidence]

/-- The convex hull of the independent-set incidence vectors. -/
def independentPolytope (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ (Set.range fun I : {I : Finset V // Independent G I} => incidence I.1)

theorem incidence_mem_polytope {G : SimpleGraph V} {I : Finset V} (h : Independent G I) :
    incidence I ∈ independentPolytope G :=
  subset_convexHull ℝ _ ⟨⟨I, h⟩, rfl⟩

theorem convex_independentPolytope (G : SimpleGraph V) : Convex ℝ (independentPolytope G) :=
  convex_convexHull ℝ _

/-- A one-dimensional face of the actual polytope, on the two distinct incidence vertices. -/
def PolytopeEdge (G : SimpleGraph V) (I J : Finset V) : Prop :=
  I ≠ J ∧ IsExposed ℝ (independentPolytope G) (segment ℝ (incidence I) (incidence J))

/-- A coordinate evaluation as a continuous linear form. -/
def coordinate (v : V) : (V → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj v

omit [DecidableEq V] in
@[simp]
theorem coordinate_apply (v : V) (x : V → ℝ) : coordinate v x = x v := rfl

theorem bound_on_polytope {G : SimpleGraph V} (l : (V → ℝ) →L[ℝ] ℝ) (b : ℝ)
    (h : ∀ I : Finset V, Independent G I → l (incidence I) ≤ b)
    {x : V → ℝ} (hx : x ∈ independentPolytope G) :
    l x ≤ b := by
  apply (convexHull_min (s := Set.range fun I : {I : Finset V // Independent G I} =>
    incidence I.1) (t := {z | l z ≤ b}) ?_ (convex_halfSpace_le l.toLinearMap.isLinear b)) hx
  rintro _ ⟨I, rfl⟩
  exact h _ I.2

theorem polytope_nonnegative {G : SimpleGraph V} {x : V → ℝ} (hx : x ∈ independentPolytope G)
    (v : V) : 0 ≤ x v := by
  have h := bound_on_polytope (-coordinate v) 0 (G := G) (by
    intro I _
    by_cases h : v ∈ I <;> simp [incidence, h]) hx
  simpa only [neg_apply, coordinate_apply, neg_nonpos] using h

theorem polytope_le_one {G : SimpleGraph V} {x : V → ℝ} (hx : x ∈ independentPolytope G)
    (v : V) : x v ≤ 1 := by
  exact bound_on_polytope (coordinate v) 1 (by
    intro I _
    by_cases h : v ∈ I <;> simp [incidence, h]) hx

theorem independent_incidence_at_least_one {G : SimpleGraph V} {I J : Finset V}
    (hi : Independent G I) (hj : Independent G J)
    {u v : V} (hu : u ∈ I ∆ J) (hv : v ∈ I ∆ J) (e : G.Adj u v) :
    incidence I u + incidence I v = 1 ∧ incidence J u + incidence J v = 1 := by
  rcases mem_symmDiff.mp hu with hiu | hju <;> rcases mem_symmDiff.mp hv with hiv | hjv
  · exact (hi hiu.1 hiv.1 e).elim
  · simp only [incidence, if_pos hiu.1, if_neg hjv.2, if_neg hiu.2, if_pos hjv.1,
      add_zero, zero_add, and_self]
  · simp only [incidence, if_pos hiv.1, if_neg hju.2, if_neg hiv.2, if_pos hju.1,
      add_zero, zero_add, and_self]
  · exact (hj hju.1 hjv.1 e).elim

theorem polytope_adj_sum_le_one {G : SimpleGraph V} {x : V → ℝ}
    (hx : x ∈ independentPolytope G) {u v : V} (e : G.Adj u v) :
    x u + x v ≤ 1 := by
  have hs (I : Finset V) (hI : Independent G I) :
      (coordinate u + coordinate v) (incidence I) ≤ 1 := by
    by_cases hu : u ∈ I
    · have hv : v ∉ I := fun hv => hI hu hv e
      simp [incidence, hu, hv]
    · by_cases hv : v ∈ I <;> simp [incidence, hu, hv]
  simpa only [add_apply, coordinate_apply] using
    bound_on_polytope (coordinate u + coordinate v) 1 hs hx

omit [DecidableEq V] in
/-- Simultaneous equality in a valid supporting linear inequality is exposed. -/
theorem linear_eq_exposed {P : Set (V → ℝ)} (l : (V → ℝ) →L[ℝ] ℝ) (b : ℝ)
    (bounded : ∀ x ∈ P, l x ≤ b) :
    IsExposed ℝ P {x | x ∈ P ∧ l x = b} := by
  rintro ⟨anchor, ha, he⟩
  refine ⟨l, ?_⟩
  ext x
  constructor
  · rintro ⟨hP, hx⟩
    exact ⟨hP, fun y hy => hx ▸ bounded y hy⟩
  · rintro ⟨hx, sup⟩
    exact ⟨hx, le_antisymm (bounded x hx) (he ▸ sup anchor ha)⟩

end Geometry

section Exposed

open Finset Set



variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem incidence_eq_off_difference {I J : Finset V} {v : V} (h : v ∉ I ∆ J) :
    incidence I v = incidence J v := by
  have eq : v ∈ I ↔ v ∈ J := by
    constructor
    · intro hi
      by_contra hj
      exact h (mem_symmDiff.mpr (Or.inl ⟨hi, hj⟩))
    · intro hj
      by_contra hi
      exact h (mem_symmDiff.mpr (Or.inr ⟨hj, hi⟩))
  simp only [incidence, eq]

omit [Fintype V] in
private theorem support_coordinate_value {I J : Finset V} {v : V} (h : v ∈ I ∆ J) :
    (incidence I v = 1 ∧ incidence J v = 0) ∨ (incidence I v = 0 ∧ incidence J v = 1) := by
  rcases mem_symmDiff.mp h with h | h
  · exact Or.inl ⟨incidence_apply_mem h.1, incidence_apply_notMem h.2⟩
  · exact Or.inr ⟨incidence_apply_notMem h.2, incidence_apply_mem h.1⟩

omit [Fintype V] in
/-- The tight inequalities common to the two proposed endpoints. -/
def tightConditions (G : SimpleGraph V) (I J : Finset V) (x : V → ℝ) : Prop :=
  (∀ v, v ∉ I ∆ J → x v = incidence I v) ∧
    ∀ u v, u ∈ I ∆ J → v ∈ I ∆ J → G.Adj u v → x u + x v = 1

open scoped Classical in
noncomputable def faceAt (G : SimpleGraph V) (I J : Finset V) :
    Option (V ⊕ (V × V)) → Set (V → ℝ)
  | none => independentPolytope G
  | some (.inl v) =>
    if v ∈ I ∆ J then independentPolytope G
    else if v ∈ I then {x | x ∈ independentPolytope G ∧ coordinate v x = 1}
    else {x | x ∈ independentPolytope G ∧ (-coordinate v) x = 0}
  | some (.inr (u, v)) =>
    if u ∈ I ∆ J ∧ v ∈ I ∆ J ∧ G.Adj u v then
      {x | x ∈ independentPolytope G ∧ (coordinate u + coordinate v) x = 1}
    else independentPolytope G

omit [Fintype V] in
theorem faceAt_exposed (I J : Finset V) (idx : Option (V ⊕ (V × V))) :
    IsExposed ℝ (independentPolytope G) (faceAt G I J idx) := by
  classical
  cases idx with
  | none => exact IsExposed.refl _
  | some idx =>
    cases idx with
    | inl v =>
      by_cases hd : v ∈ I ∆ J
      · simpa only [faceAt, if_pos hd] using IsExposed.refl (independentPolytope G)
      · by_cases hi : v ∈ I
        · rw [faceAt, if_neg hd, if_pos hi]
          exact linear_eq_exposed _ _ (fun _ hx => polytope_le_one hx v)
        · rw [faceAt, if_neg hd, if_neg hi]
          exact linear_eq_exposed _ _ (fun _ hx => by
            simpa only [neg_apply, coordinate_apply, neg_nonpos]
              using polytope_nonnegative hx v)
    | inr pair =>
      obtain ⟨u, v⟩ := pair
      by_cases h : u ∈ I ∆ J ∧ v ∈ I ∆ J ∧ G.Adj u v
      · rw [faceAt, if_pos h]
        exact linear_eq_exposed _ _ (fun _ hx => polytope_adj_sum_le_one hx h.2.2)
      · simpa only [faceAt, if_neg h] using IsExposed.refl (independentPolytope G)

open scoped Classical in
/-- The finitely many supporting slices, including the entire polytope. -/
noncomputable def faceFamily (G : SimpleGraph V) (I J : Finset V) : Finset (Set (V → ℝ)) :=
  univ.image (faceAt G I J)

theorem tight_face_eq_sInter (I J : Finset V) :
    {x | x ∈ independentPolytope G ∧ tightConditions G I J x} =
      ⋂₀ (faceFamily G I J : Set (Set (V → ℝ))) := by
  classical
  ext x
  constructor
  · rintro ⟨hP, out, edges⟩
    apply mem_sInter.mpr
    intro f hf
    obtain ⟨idx, _, rfl⟩ := mem_image.mp hf
    cases idx with
    | none => exact hP
    | some idx =>
      cases idx with
      | inl v =>
        by_cases hd : v ∈ I ∆ J
        · simpa only [faceAt, if_pos hd] using hP
        · by_cases hi : v ∈ I
          · rw [faceAt, if_neg hd, if_pos hi]
            exact ⟨hP, (out v hd).trans (incidence_apply_mem hi)⟩
          · rw [faceAt, if_neg hd, if_neg hi]
            refine ⟨hP, ?_⟩
            simp only [neg_apply, coordinate_apply, out v hd,
              incidence_apply_notMem hi, neg_zero]
      | inr pair =>
        obtain ⟨u, v⟩ := pair
        by_cases h : u ∈ I ∆ J ∧ v ∈ I ∆ J ∧ G.Adj u v
        · rw [faceAt, if_pos h]
          exact ⟨hP, edges u v h.1 h.2.1 h.2.2⟩
        · simpa only [faceAt, if_neg h] using hP
  · intro hx
    have get (idx : Option (V ⊕ (V × V))) : x ∈ faceAt G I J idx :=
      (mem_sInter.mp hx) _ (mem_image_of_mem _ (mem_univ idx))
    refine ⟨get none, ?_, ?_⟩
    · intro v hd
      have step := get (some (.inl v))
      by_cases hi : v ∈ I
      · rw [faceAt, if_neg hd, if_pos hi] at step
        exact step.2.trans (incidence_apply_mem hi).symm
      · rw [faceAt, if_neg hd, if_neg hi] at step
        rw [incidence_apply_notMem hi]
        simpa only [neg_apply, coordinate_apply, neg_eq_zero] using step.2
    · intro u v hu hv e
      have h := get (some (.inr (u, v)))
      rw [faceAt, if_pos (show u ∈ I ∆ J ∧ v ∈ I ∆ J ∧ G.Adj u v from ⟨hu, hv, e⟩)] at h
      exact h.2

omit [Fintype V] in
theorem tight_face_exposed [Finite V] (I J : Finset V) :
    IsExposed ℝ (independentPolytope G)
      {x | x ∈ independentPolytope G ∧ tightConditions G I J x} := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [tight_face_eq_sInter]
  have hf : (faceFamily G I J).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ none)⟩
  apply IsExposed.sInter hf
  intro f hm
  obtain ⟨idx, _, rfl⟩ := mem_image.mp hm
  exact faceAt_exposed I J idx

omit [Fintype V] in
private theorem affine_incidence_tight {I J : Finset V}
    (hi : Independent G I) (hj : Independent G J)
    {a b : ℝ} (hab : a + b = 1) :
    tightConditions G I J (a • incidence I + b • incidence J) := by
  constructor
  · intro v hv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← incidence_eq_off_difference hv,
      ← add_mul, hab, one_mul]
  · intro u v hu hv e
    obtain ⟨h1, h2⟩ := independent_incidence_at_least_one hi hj hu hv e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = a * (incidence I u + incidence I v) + b * (incidence J u + incidence J v) := by ring
      _ = _ := by rw [h1, h2, mul_one, mul_one, hab]

omit [Fintype V] in
theorem tight_face_eq_segment {I J : Finset V} (hi : Independent G I) (hj : Independent G J)
    (conn : Move G I J) :
    {x | x ∈ independentPolytope G ∧ tightConditions G I J x} =
      segment ℝ (incidence I) (incidence J) := by
  ext x
  constructor
  · rintro ⟨hP, ht⟩
    obtain ⟨r, hr, reach⟩ := conn
    let a : ℝ := if r ∈ I then x r else 1 - x r
    let y : V → ℝ := a • incidence I + (1 - a) • incidence J
    have ha : 0 ≤ a ∧ a ≤ 1 := by
      have lo := polytope_nonnegative hP r
      have hi := polytope_le_one hP r
      by_cases h : r ∈ I <;> simp only [a, h, if_true, if_false] <;> constructor <;> linarith
    have hy : tightConditions G I J y := affine_incidence_tight hi hj (by ring)
    have at_anchor : x r = y r := by
      rcases mem_symmDiff.mp hr with h | h
      · simp [y, a, incidence, h.1, h.2]
      · simp [y, a, incidence, h.1, h.2]
    have ext_eq : y = x := by
      funext v
      by_cases hv : v ∈ I ∆ J
      · symm
        exact (reach v hv).stays (p := fun u => x u = y u) at_anchor (fun u v hu hv e eq => by
          have hx₁ := ht.2 u v hu hv e
          have hy₁ := hy.2 u v hu hv e
          linarith)
      · exact (hy.1 v hv).trans (ht.1 v hv).symm
    exact ⟨a, 1 - a, ha.1, by linarith [ha.2], by ring, ext_eq⟩
  · rintro ⟨a, b, ha, hb, hsum, rfl⟩
    exact ⟨convex_independentPolytope G (incidence_mem_polytope hi) (incidence_mem_polytope hj)
      ha hb hsum, affine_incidence_tight hi hj hsum⟩

omit [Fintype V] in
/-- The exposed face is precisely the line segment between the original incidence vectors. -/
theorem edge_of_connected_difference [Finite V] {I J : Finset V} (hi : Independent G I)
    (hj : Independent G J) (conn : Move G I J) : PolytopeEdge G I J := by
  refine ⟨conn.ne, ?_⟩
  rw [← tight_face_eq_segment hi hj conn]
  exact tight_face_exposed I J

end Exposed

section Disconnected

open Finset Set



variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private def replaceOn (C I J : Finset V) : Finset V := (I \ C) ∪ (J ∩ C)

private theorem mem_replaceOn {C I J : Finset V} {v : V} :
    v ∈ replaceOn C I J ↔ if v ∈ C then v ∈ J else v ∈ I := by
  by_cases h : v ∈ C <;> simp [replaceOn, h]

private theorem independent_replaceOn {I J C : Finset V} (hi : Independent G I)
    (hj : Independent G J)
    (closed : ∀ ⦃a b⦄, a ∈ C → b ∈ I ∆ J → G.Adj a b → b ∈ C) :
    Independent G (replaceOn C I J) := by
  intro a b ha hb e
  rw [mem_replaceOn] at ha hb
  have no_cross {u v : V} (hu : u ∈ C) (hv : v ∉ C) (huj : u ∈ J) (hvi : v ∈ I)
      (e : G.Adj u v) : False := by
    have hui : u ∉ I := fun hin => hi hin hvi e
    have hvj : v ∉ J := fun hin => hj huj hin e
    exact hv (closed hu (mem_symmDiff.mpr (Or.inl ⟨hvi, hvj⟩)) e)
  by_cases hca : a ∈ C <;> by_cases hcb : b ∈ C
  · rw [if_pos hca] at ha
    rw [if_pos hcb] at hb
    exact hj ha hb e
  · rw [if_pos hca] at ha
    rw [if_neg hcb] at hb
    exact no_cross hca hcb ha hb e
  · rw [if_neg hca] at ha
    rw [if_pos hcb] at hb
    exact no_cross hcb hca hb ha e.symm
  · rw [if_neg hca] at ha
    rw [if_neg hcb] at hb
    exact hi ha hb e

private theorem incidence_add_of_replaceOn (C I J : Finset V) :
    incidence I + incidence J = incidence (replaceOn C I J) + incidence (replaceOn C J I) := by
  funext v
  by_cases hv : v ∈ C
  · simp only [Pi.add_apply, incidence, mem_replaceOn, if_pos hv, add_comm]
  · simp only [Pi.add_apply, incidence, mem_replaceOn, if_neg hv]

private theorem replaceOn_ne_of_inside {I J C : Finset V} {v : V} (hv : v ∈ C)
    (hd : v ∈ I ∆ J) : replaceOn C I J ≠ I := by
  intro eq
  have hmem : v ∈ I ↔ v ∈ J :=
    (show v ∈ I ↔ v ∈ replaceOn C I J by rw [eq]).trans (by rw [mem_replaceOn, if_pos hv])
  rcases mem_symmDiff.mp hd with h | h
  · exact h.2 (hmem.mp h.1)
  · exact h.2 (hmem.mpr h.1)

private theorem replaceOn_ne_of_outside {I J C : Finset V} {v : V} (hv : v ∉ C)
    (hd : v ∈ I ∆ J) : replaceOn C I J ≠ J := by
  intro eq
  have hmem : v ∈ J ↔ v ∈ I :=
    (show v ∈ J ↔ v ∈ replaceOn C I J by rw [eq]).trans (by rw [mem_replaceOn, if_neg hv])
  rcases mem_symmDiff.mp hd with h | h
  · exact h.2 (hmem.mpr h.1)
  · exact h.2 (hmem.mp h.1)

theorem incidence_in_segment_only_endpoints {I J K : Finset V} (hne : I ≠ J)
    (hm : incidence K ∈ segment ℝ (incidence I) (incidence J)) : K = I ∨ K = J := by
  obtain ⟨a, b, _, _, hab, he⟩ := hm
  obtain ⟨v, hv⟩ := (symmDiff_nonempty.mpr hne)
  have weights : a = 0 ∨ b = 0 := by
    have h := congrFun he v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rcases mem_symmDiff.mp hv with h₀ | h₀ <;>
      by_cases hk : v ∈ K <;> simp [incidence, h₀.1, h₀.2, hk] at h <;>
      (first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
  rcases weights with ha | hb
  · have hb : b = 1 := by linarith
    exact Or.inr (incidence_injective (by
      simpa only [ha, hb, zero_smul, one_smul, zero_add] using he.symm))
  · have ha : a = 1 := by linarith
    exact Or.inl (incidence_injective (by
      simpa only [ha, hb, zero_smul, one_smul, add_zero] using he.symm))

/-- A disconnected difference fails even the defining extremeness of a polytope face. -/
theorem nonextreme_of_disconnected_difference {I J : Finset V} (hi : Independent G I)
    (hj : Independent G J) (hne : I ≠ J) (disconnected : ¬ Move G I J) :
    ¬ IsExtreme ℝ (independentPolytope G) (segment ℝ (incidence I) (incidence J)) := by
  intro extremal
  let D := I ∆ J
  obtain ⟨a, ha⟩ := symmDiff_nonempty.mpr hne
  let C := reach G D {a}
  have aC : a ∈ C := mem_reach_singleton.mpr (Within.refl ha)
  have have_other : ¬ D ⊆ C := by
    intro h
    exact disconnected ⟨a, ha, fun v hv => mem_reach_singleton.mp (h hv)⟩
  obtain ⟨b, hb, nb⟩ := Finset.not_subset.mp have_other
  let K := replaceOn C I J
  let L := replaceOn C J I
  have closed {u v : V} (hu : u ∈ C) (hv : v ∈ I ∆ J) (e : G.Adj u v) : v ∈ C :=
    closed_reach.2 _ hu _ hv e
  have hk : Independent G K := independent_replaceOn hi hj (fun _ _ hu hv e => closed hu hv e)
  have hl : Independent G L := independent_replaceOn hj hi (fun _ _ hu hv e =>
    closed hu (symmDiff_comm J I ▸ hv) e)
  let mid : V → ℝ := (1 / 2 : ℝ) • incidence I + (1 / 2 : ℝ) • incidence J
  have mid_on_segment : mid ∈ segment ℝ (incidence I) (incidence J) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have mid_between_others : mid ∈ openSegment ℝ (incidence K) (incidence L) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    change (1 / 2 : ℝ) • incidence K + (1 / 2 : ℝ) • incidence L = mid
    rw [← smul_add, ← incidence_add_of_replaceOn C I J, smul_add]
  have K_on_segment := extremal.left_mem_of_mem_openSegment
    (incidence_mem_polytope hk) (incidence_mem_polytope hl) mid_on_segment mid_between_others
  exact (incidence_in_segment_only_endpoints hne K_on_segment).elim
    (replaceOn_ne_of_inside aC ha) (replaceOn_ne_of_outside nb hb)

variable [Finite V]

/-- Actual geometric edge adjacency of independent-set incidence vectors. -/
theorem polytopeEdge_iff_connected_difference {I J : Finset V} (hi : Independent G I)
    (hj : Independent G J) : PolytopeEdge G I J ↔ Move G I J := by
  constructor
  · rintro ⟨hne, exposed⟩
    by_contra discon
    exact nonextreme_of_disconnected_difference hi hj hne discon exposed.isExtreme
  · exact edge_of_connected_difference hi hj

end Disconnected

section Skeleton

open Finset Set



variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Every zero-one incidence vector is an actual extreme point of the hull. -/
theorem incidence_extreme {I : Finset V} (hi : Independent G I) :
    incidence I ∈ (independentPolytope G).extremePoints ℝ := by
  refine ⟨incidence_mem_polytope hi, ?_⟩
  intro x hx y hy hxI
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hxI
  funext v
  have eh := congrFun heq v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at eh
  have h0x := polytope_nonnegative hx v
  have h1x := polytope_le_one hx v
  have h0y := polytope_nonnegative hy v
  have h1y := polytope_le_one hy v
  by_cases hv : v ∈ I
  · rw [incidence_apply_mem hv] at eh ⊢
    by_contra ne
    have hlt : x v < 1 := lt_of_le_of_ne h1x ne
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h1y), mul_pos ha (sub_pos.mpr hlt)]
  · rw [incidence_apply_notMem hv] at eh ⊢
    by_contra hn
    have hpos : 0 < x v := lt_of_le_of_ne h0x (Ne.symm hn)
    nlinarith [mul_pos ha hpos, mul_nonneg hb.le h0y]

theorem independentPolytope_vertices :
    (independentPolytope G).extremePoints ℝ =
      Set.range (fun I : {I : Finset V // Independent G I} => incidence I.1) := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨I, rfl⟩
  exact incidence_extreme G I.2

abbrev PolytopeVertex := {v // v ∈ (independentPolytope G).extremePoints ℝ}

/-- The graph of one-dimensional exposed faces of the actual independent-set hull. -/
def polytopeSkeleton : SimpleGraph (PolytopeVertex G) where
  Adj x y := x ≠ y ∧ IsExposed ℝ (independentPolytope G) (segment ℝ x.1 y.1)
  symm := ⟨fun x y h => ⟨h.1.symm, segment_symm ℝ x.1 y.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The canonical inclusion of a specified independent set in the actual vertex type. -/
def asVertex (I : {I : Finset V // Independent G I}) : PolytopeVertex G :=
  ⟨incidence I.1, incidence_extreme G I.2⟩

theorem asVertex_injective : Function.Injective (asVertex G) := by
  intro I J eq
  exact Subtype.ext (incidence_injective (congrArg Subtype.val eq))

theorem asVertex_surjective : Function.Surjective (asVertex G) := by
  rintro ⟨x, hx⟩
  rw [independentPolytope_vertices] at hx
  obtain ⟨I, rfl⟩ := hx
  exact ⟨I, rfl⟩

variable [Finite V]

theorem asVertex_adj_iff (I J : {I : Finset V // Independent G I}) :
    (polytopeSkeleton G).Adj (asVertex G I) (asVertex G J) ↔ Move G I.1 J.1 := by
  rw [← polytopeEdge_iff_connected_difference I.2 J.2]
  constructor
  · exact fun h => ⟨fun e => h.1 (congrArg (asVertex G) (Subtype.ext e)), h.2⟩
  · exact fun h => ⟨fun e => h.1 (congrArg Subtype.val (asVertex_injective G e)), h.2⟩

end Skeleton

/-- A vertex of `skeleton` as a vertex of the polytope. -/
def vertexOf {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (I : {I : Finset V // G.IsIndepSet (I : Set V)}) : PolytopeVertex G :=
  asVertex G ⟨I.1, independent_iff.mpr I.2⟩

/-- `skeleton` is the edge graph of the real independent-set polytope. -/
noncomputable def skeletonIso {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) :
    skeleton G ≃g polytopeSkeleton G where
  toEquiv := Equiv.ofBijective (vertexOf G)
    ⟨fun I J h => by
      have h := asVertex_injective G h
      exact Subtype.ext (congrArg (fun K : {I : Finset V // Independent G I} => K.1) h), fun x => by
      obtain ⟨I, rfl⟩ := asVertex_surjective G x
      exact ⟨⟨I.1, independent_iff.mp I.2⟩, rfl⟩⟩
  map_rel_iff' {I J} := by
    change (polytopeSkeleton G).Adj (vertexOf G I) (vertexOf G J) ↔ (skeleton G).Adj I J
    exact (asVertex_adj_iff G _ _).trans move_iff

/-- The criterion for walks of at most three edges of the real independent-set polytope. -/
theorem criterion_polytope {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (R : Finset V) (hG : G.IsBipartiteWith ((Rᶜ : Finset V) : Set V) (R : Set V))
    (I J : {I : Finset V // G.IsIndepSet (I : Set V)}) :
    (∃ p : (polytopeSkeleton G).Walk (vertexOf G I) (vertexOf G J), p.length ≤ 3) ↔
      Criterion G R (I.1 ∆ R) (J.1 ∆ R) := by
  rw [← main V G R hG I J]
  constructor
  · rintro ⟨p, hp⟩
    let q := p.map (skeletonIso G).symm.toHom
    have hI : (skeletonIso G).symm.toHom (vertexOf G I) = I := (skeletonIso G).symm_apply_apply I
    have hJ : (skeletonIso G).symm.toHom (vertexOf G J) = J := (skeletonIso G).symm_apply_apply J
    exact ⟨q.copy hI hJ, by simpa [q] using hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.map (skeletonIso G).toHom, le_of_eq_of_le (SimpleGraph.Walk.length_map _ p) hp⟩

end BipartiteThreeMoves.Polytope
