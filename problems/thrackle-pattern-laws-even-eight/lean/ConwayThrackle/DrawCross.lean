import ConwayThrackle.Statement
import ConwayThrackle.GenPattern

set_option autoImplicit false

/-!
# From drawings to patterns: directed edges, crossing parameters, signs

* `dgraphOf G`: the simple graph `G` with every edge directed from the first to the second point of
  a chosen representative of the unordered pair (`Quot.out`); `incident_iff`, `indep_iff` read
  incidence and independence back as membership in the unordered pairs.
* `crossParam T e f`: for independent edges `e, f` of a thrackle `T`, the unique parameter `s ∈ (0,
  1)` at which the arc of `e` meets the arc of `f` (`crossParam_spec`, `crossAt_iff`). Filković
  (arXiv:2612.01414v1, Definition 2.1, "Orders"): `f <ₑ g` iff `e`, traversed from its tail to its
  head, meets `f` before `g`; read on the arc from `arc e 0` to `arc e 1`, this is `crossParam T e f
  < crossParam T e g`.
* `crossParam_eq_iff`: two crossings on `r` have the same parameter iff the crossing point of `r`
  and `f` lies on the arc of `g` (a triple point). `NoTriple T` (every point on three arcs is the
  point of a vertex) makes the order total (`crossParam_ne`).
* `pcross u v = u 0 * v 1 - u 1 * v 0`; `pcross_ne_zero`: transversal velocities have nonzero cross
  product; `sgnOf T e f` is the sign of `pcross` at the crossing of `e` and `f`, with `sgnOf_unit`
  and `sgnOf_anti`.
-/

namespace ConwayThrackle.Draw

open Set

variable {V : Type} {G : SimpleGraph V}

/-- The tail of an edge: the first point of the chosen representative of the unordered pair. -/
noncomputable def etl (e : G.edgeSet) : V := (Quot.out (e : Sym2 V)).1

/-- The head of an edge: the second point of the chosen representative. -/
noncomputable def ehd (e : G.edgeSet) : V := (Quot.out (e : Sym2 V)).2

theorem mk_etl_ehd (e : G.edgeSet) : s(etl e, ehd e) = (e : Sym2 V) :=
  Quot.out_eq (e : Sym2 V)

theorem etl_ne_ehd (e : G.edgeSet) : etl e ≠ ehd e := by
  intro h
  apply G.not_isDiag_of_mem_edgeSet e.2
  rw [← mk_etl_ehd e, h]
  exact Sym2.mk_isDiag_iff.mpr rfl

/-- The graph `G` with directed edges. -/
noncomputable def dgraphOf (G : SimpleGraph V) : Gen.DGraph V G.edgeSet where
  tl := etl
  hd := ehd
  tl_ne_hd := etl_ne_ehd
  simple e f h := by
    apply Subtype.ext
    rw [← mk_etl_ehd e, ← mk_etl_ehd f]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]

theorem incident_iff (e : G.edgeSet) (x : V) :
    (dgraphOf G).Incident e x ↔ x ∈ (e : Sym2 V) := by
  rw [← mk_etl_ehd e, Sym2.mem_iff]
  rfl

theorem indep_iff (e f : G.edgeSet) :
    (dgraphOf G).Indep e f ↔ e ≠ f ∧ ∀ x, x ∈ (e : Sym2 V) → x ∉ (f : Sym2 V) := by
  constructor
  · rintro ⟨hne, h1, h2, h3, h4⟩
    refine ⟨hne, fun x hx hy => ?_⟩
    rw [← incident_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
  · rintro ⟨hne, h⟩
    have he1 : etl e ∈ (e : Sym2 V) := (incident_iff e _).1 (Or.inl rfl)
    have he2 : ehd e ∈ (e : Sym2 V) := (incident_iff e _).1 (Or.inr rfl)
    have hf1 : etl f ∈ (f : Sym2 V) := (incident_iff f _).1 (Or.inl rfl)
    have hf2 : ehd f ∈ (f : Sym2 V) := (incident_iff f _).1 (Or.inr rfl)
    refine ⟨hne, fun h' => h _ he1 ?_, fun h' => h _ he1 ?_, fun h' => h _ he2 ?_,
      fun h' => h _ he2 ?_⟩
    · rw [show etl e = etl f from h']; exact hf1
    · rw [show etl e = ehd f from h']; exact hf2
    · rw [show ehd e = etl f from h']; exact hf1
    · rw [show ehd e = ehd f from h']; exact hf2

theorem indep_symm {e f : G.edgeSet} (hind : (dgraphOf G).Indep e f) :
    (dgraphOf G).Indep f e := by
  obtain ⟨hne, h1, h2, h3, h4⟩ := hind
  exact ⟨Ne.symm hne, Ne.symm h1, Ne.symm h3, Ne.symm h2, Ne.symm h4⟩

/-! ## Crossing parameters -/

variable (T : Thrackle G)

/-- Two parameters of one arc that meet a second arc are equal (edges meet once). -/
theorem crossAt_unique {e f : G.edgeSet} (hne : e ≠ f) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : T.arc e s ∈ T.arc f '' Icc 0 1)
    (h' : T.arc e s' ∈ T.arc f '' Icc 0 1) : s = s' := by
  obtain ⟨p, hp, -⟩ := T.meet_once e f hne
  have h1 : T.arc e s ∈ T.arc e '' Icc 0 1 ∩ T.arc f '' Icc 0 1 := ⟨mem_image_of_mem _ hs, h⟩
  have h2 : T.arc e s' ∈ T.arc e '' Icc 0 1 ∩ T.arc f '' Icc 0 1 := ⟨mem_image_of_mem _ hs', h'⟩
  rw [hp, mem_singleton_iff] at h1 h2
  exact T.arc_injOn e hs hs' (h1.trans h2.symm)

/-- Independent edges cross at interior parameters with transversal velocities. -/
theorem exists_cross {e f : G.edgeSet} (hind : (dgraphOf G).Indep e f) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, T.arc e s = T.arc f t ∧
      LinearIndependent ℝ ![deriv (T.arc e) s, deriv (T.arc f) t] := by
  obtain ⟨p, -, hc⟩ := T.meet_once e f hind.1
  rcases hc with ⟨x, hx, hy, -⟩ | ⟨s, hs, t, ht, h1, h2, hli⟩
  · exact absurd hy (((indep_iff e f).1 hind).2 x hx)
  · exact ⟨s, hs, t, ht, h1.trans h2.symm, hli⟩

open scoped Classical in
/-- The parameter of the crossing of `e` with `f` on the arc of `e` (`0` if there is none). -/
noncomputable def crossParam (e f : G.edgeSet) : ℝ :=
  if h : ∃ s ∈ Ioo (0 : ℝ) 1, T.arc e s ∈ T.arc f '' Icc 0 1 then Classical.choose h else 0

theorem crossParam_spec {e f : G.edgeSet} (hind : (dgraphOf G).Indep e f) :
    crossParam T e f ∈ Ioo (0 : ℝ) 1 ∧ T.arc e (crossParam T e f) ∈ T.arc f '' Icc 0 1 := by
  have hex : ∃ s ∈ Ioo (0 : ℝ) 1, T.arc e s ∈ T.arc f '' Icc 0 1 := by
    obtain ⟨s, hs, t, ht, h, -⟩ := exists_cross T hind
    exact ⟨s, hs, t, Ioo_subset_Icc_self ht, h.symm⟩
  unfold crossParam
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-- `s` is a parameter of `e` on the arc of `f` iff it is the crossing parameter. -/
theorem crossAt_iff {e f : G.edgeSet} (hind : (dgraphOf G).Indep e f) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : T.arc e s ∈ T.arc f '' Icc 0 1 ↔ s = crossParam T e f := by
  obtain ⟨h1, h2⟩ := crossParam_spec T hind
  constructor
  · intro h
    exact crossAt_unique T hind.1 hs (Ioo_subset_Icc_self h1) h h2
  · rintro rfl
    exact h2

/-- The two crossing parameters of a pair of independent edges name the same point, and the
velocities there are transversal. -/
theorem crossParam_pair {e f : G.edgeSet} (hind : (dgraphOf G).Indep e f) :
    T.arc e (crossParam T e f) = T.arc f (crossParam T f e) ∧
      LinearIndependent ℝ
        ![deriv (T.arc e) (crossParam T e f), deriv (T.arc f) (crossParam T f e)] := by
  obtain ⟨s, hs, t, ht, h, hli⟩ := exists_cross T hind
  have e1 : s = crossParam T e f :=
    (crossAt_iff T hind (Ioo_subset_Icc_self hs)).1 ⟨t, Ioo_subset_Icc_self ht, h.symm⟩
  have e2 : t = crossParam T f e :=
    (crossAt_iff T (indep_symm hind) (Ioo_subset_Icc_self ht)).1
      ⟨s, Ioo_subset_Icc_self hs, h⟩
  rw [← e1, ← e2]
  exact ⟨h, hli⟩

/-- **Ties are triple points.** Two crossings on `r` have the same parameter iff the crossing
point of `r` with `f` lies on the arc of `g`. -/
theorem crossParam_eq_iff {r f g : G.edgeSet} (hf : (dgraphOf G).Indep r f)
    (hg : (dgraphOf G).Indep r g) :
    crossParam T r f = crossParam T r g ↔ T.arc r (crossParam T r f) ∈ T.arc g '' Icc 0 1 :=
  (crossAt_iff T hg (Ioo_subset_Icc_self (crossParam_spec T hf).1)).symm

/-- No point lies on three arcs unless it is the point of a vertex. -/
def NoTriple : Prop :=
  ∀ e f g : G.edgeSet, e ≠ f → f ≠ g → e ≠ g →
    T.arc e '' Icc 0 1 ∩ T.arc f '' Icc 0 1 ∩ T.arc g '' Icc 0 1 ⊆ range T.pos

/-- Without triple points, different crossings on `r` have different parameters. -/
theorem crossParam_ne (hT : NoTriple T) {r f g : G.edgeSet} (hf : (dgraphOf G).Indep r f)
    (hg : (dgraphOf G).Indep r g) (hfg : f ≠ g) : crossParam T r f ≠ crossParam T r g := by
  intro h
  have h1 := crossParam_spec T hf
  have h3 : T.arc r (crossParam T r f) ∈ T.arc g '' Icc 0 1 := (crossParam_eq_iff T hf hg).1 h
  obtain ⟨x, hx⟩ := hT r f g hf.1 hfg hg.1
    ⟨⟨mem_image_of_mem _ (Ioo_subset_Icc_self h1.1), h1.2⟩, h3⟩
  have hxr := T.arc_avoids r x _ (Ioo_subset_Icc_self h1.1) hx.symm
  rcases (T.arc_ends r x).1 hxr with h0 | h0
  · have := T.arc_injOn r (Ioo_subset_Icc_self h1.1) (left_mem_Icc.2 zero_le_one)
      (hx.symm.trans h0)
    exact (ne_of_gt h1.1.1) this
  · have := T.arc_injOn r (Ioo_subset_Icc_self h1.1) (right_mem_Icc.2 zero_le_one)
      (hx.symm.trans h0)
    exact (ne_of_lt h1.1.2) this

/-! ## Signs -/

/-- The cross product of two vectors of the plane. -/
def pcross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

theorem pcross_anti (u v : Plane) : pcross v u = -pcross u v := by
  unfold pcross; ring

/-- Transversal vectors have nonzero cross product. -/
theorem pcross_ne_zero {u v : Plane} (h : LinearIndependent ℝ ![u, v]) : pcross u v ≠ 0 := by
  intro hc
  have hu : u ≠ 0 := h.ne_zero 0
  have hp := LinearIndependent.pair_iff.1 h
  have a := hp (v 0) (-u 0) (by
    ext i
    fin_cases i
    · simp; ring
    · simp; unfold pcross at hc; linear_combination -hc)
  have b := hp (v 1) (-u 1) (by
    ext i
    fin_cases i
    · simp; unfold pcross at hc; linear_combination hc
    · simp; ring)
  apply hu
  ext i
  fin_cases i
  · simpa using neg_eq_zero.1 a.2
  · simpa using neg_eq_zero.1 b.2

open scoped Classical in
/-- The sign of the crossing of `e` and `f`: `+1` if the cross product of the velocity of `e`
and the velocity of `f` at the crossing is positive, `-1` otherwise. -/
noncomputable def sgnOf (e f : G.edgeSet) : ℤ :=
  if 0 < pcross (deriv (T.arc e) (crossParam T e f)) (deriv (T.arc f) (crossParam T f e))
  then 1 else -1

theorem sgnOf_unit (e f : G.edgeSet) : sgnOf T e f = 1 ∨ sgnOf T e f = -1 := by
  unfold sgnOf; split_ifs <;> simp

theorem sgnOf_anti {e f : G.edgeSet} (hind : (dgraphOf G).Indep e f) :
    sgnOf T f e = -sgnOf T e f := by
  have hne := pcross_ne_zero (crossParam_pair T hind).2
  unfold sgnOf
  rw [pcross_anti]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (not_lt.2 h.le), if_pos (neg_pos.2 h)]
    norm_num
  · rw [if_pos h, if_neg (not_lt.2 (neg_nonpos.2 h.le))]

end ConwayThrackle.Draw
