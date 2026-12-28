import RotaBinary.TreePlusOne

/-!
# Cycle forms of the frame (e, e, J - I, J - I, W)

A **cycle form** of the frame `(e, e, J - I, J - I, W)` (`ComplementTwiceCycle W`) is a cyclic order
`π` of the coordinates and orders `a, b, s, t, β` of the rows `e, e, J - I, J - I, W`: column `c`
holds `e_(a c), e_(b c), J - e_(s c), J - e_(t c), W (β c)`, its rest pair is `π c, π (c + 1)`, the
six points `a c, b c, s c, t c, π c, π (c + 1)` are distinct, and

* for `c ≠ 5` the vector `w = W (β c)` agrees on the rest pair and
  `w (s c) + w (t c) + w (π c) = 1`;
* for `c = 5` the vector `w = W (β 5)` separates the rest pair, and `k` is the point of the rest
  pair with `w (s 5) + w (t 5) + w k = 0`.

**A cycle form gives a tree-plus-one placement** (`treePlusOnePlaced_of_complementTwiceCycle`): the
normal of column `c ≠ 5` is the edge `e_(π c) + e_(π (c + 1))` of the path `π 0 - π 1 - ... - π 5`,
rooted at `π 0`, and the normal of column `5` is `e_(s 5) + e_(t 5) + e_k`, of weight three. A
column is independent when its vector `w` reads `1` on three points `s, t, x` with `x` off the unit
pair: the coordinates `s`, `t` and `x` of a dependence add up to its coefficient of `w`
(`linearIndependent_unitComplementColumn`).

The rows `e` and `J - I` put every coordinate into two unit pairs `{a c, b c}` and two index pairs
`{s c, t c}`; in a cycle form the rest pairs are the edges of the cycle `π`, the tree is a
Hamiltonian path and the rest pair of column `5` closes it.

**Degree law** (`card_treeEdges_le_three_of_complementTwice`): in every tree-plus-one system of a
placement of `(e, e, J - I, J - I, W)` every vertex lies on at most three tree edges. The two
columns of `e_v` have normals vanishing at `v`, so do the two columns of `J - e_v` unless one of
them is the root column, and these columns with the root column are at least three. So a rainbow
spanning tree with a vertex of degree four or five carries no placement, for every `W`.

The basis `(e_0, e_1, e_2, e_3, e_4, J - e_0)` (`unitsComplementBasis`) has a cycle form on the
order `0, 1, ..., 5` (`unitsComplementCycle`), so its frame is tree-plus-one placed
(`unitsComplement_treePlusOnePlaced`).

## decide sites

The values `(2 : ZMod 2) = 0`, `(1 : ZMod 2) + 1 = 0`, `(1 : ZMod 2) + 1 + 1 = 1`,
`(5 : Fin 6) + 1 = 0` and `(-1 : Fin 6) = 5`; for the fixed cycle form `unitsComplementCycle`: the
inverse laws of five fixed permutations, the distinctness of the six points of each of its six
columns and its parity conditions.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- An edge between two coordinate vertices is the sum of their unit vectors. -/
theorem edgeVec_some_eq_single_add_single (x y : Fin 6) :
    edgeVec (some x) (some y) = Pi.single x (1 : ZMod 2) + Pi.single y 1 := by
  funext j
  simp only [edgeVec, Option.some.injEq, Pi.add_apply, Pi.single_apply]
  by_cases hx : x = j
  · subst hx
    by_cases hy : y = x
    · subst hy
      simp
    · simp [hy, Ne.symm hy]
  · by_cases hy : y = j
    · subst hy
      simp [hx, Ne.symm hx]
    · simp [hx, hy, Ne.symm hx, Ne.symm hy]

/-- Reading a vector against a unit vector. -/
theorem sum_mul_single_one (ν : Fin 6 → ZMod 2) (x : Fin 6) :
    ∑ j, ν j * (Pi.single x (1 : ZMod 2) : Fin 6 → ZMod 2) j = ν x := by
  simp [Pi.single_apply]

/-- Reading a unit vector against a vector. -/
theorem sum_single_one_mul (x : Fin 6) (f : Fin 6 → ZMod 2) :
    ∑ j, (Pi.single x (1 : ZMod 2) : Fin 6 → ZMod 2) j * f j = f x := by
  simp [Pi.single_apply]

/-- Reading a vector against `J - e_s`: the coordinate sum plus the coordinate `s`. -/
theorem sum_mul_complementBasis (ν : Fin 6 → ZMod 2) (s : Fin 6) :
    ∑ j, ν j * complementBasis s j = ∑ j, ν j + ν s := by
  have h : ∀ j, ν j * complementBasis s j = ν j + (if j = s then ν j else 0) := by
    intro j
    by_cases hj : j = s
    · subst hj
      simp [complementBasis, CharTwo.add_self_eq_zero]
    · simp [complementBasis, hj]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The coordinate sum of a unit vector. -/
theorem sum_single_one (x : Fin 6) : ∑ j, (Pi.single x (1 : ZMod 2) : Fin 6 → ZMod 2) j = 1 := by
  simp

/-- Six distinct points, as fourteen inequalities. -/
theorem ne_of_nodup_six {a b s t x y : Fin 6} (h : [a, b, s, t, x, y].Nodup) :
    a ≠ b ∧ a ≠ s ∧ a ≠ t ∧ a ≠ x ∧ a ≠ y ∧ b ≠ s ∧ b ≠ t ∧ b ≠ x ∧ b ≠ y ∧ s ≠ t ∧ s ≠ x ∧
      s ≠ y ∧ t ≠ x ∧ t ≠ y := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at h
  tauto

/-- **A column `e_a, e_b, J - e_s, J - e_t, w` is independent** when `w` reads `1` on `s, t, x`
for a point `x` off `a, b, s, t`: the coordinates `s`, `t`, `x` of a dependence add up to its
coefficient of `w`, and the coordinates `s`, `t`, `a`, `b` give the others. -/
theorem linearIndependent_unitComplementColumn {a b s t x : Fin 6} (w : Fin 6 → ZMod 2)
    (hab : a ≠ b) (has : a ≠ s) (hat : a ≠ t) (hax : a ≠ x) (hbs : b ≠ s) (hbt : b ≠ t)
    (hbx : b ≠ x) (hst : s ≠ t) (hsx : s ≠ x) (htx : t ≠ x) (hw : w s + w t + w x = 1) :
    LinearIndependent (ZMod 2) ![Pi.single a (1 : ZMod 2), Pi.single b 1, complementBasis s,
      complementBasis t, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ j, g 0 * (Pi.single a (1 : ZMod 2) : Fin 6 → ZMod 2) j +
      g 1 * (Pi.single b (1 : ZMod 2) : Fin 6 → ZMod 2) j + g 2 * complementBasis s j +
      g 3 * complementBasis t j + g 4 * w j = 0 := by
    intro j
    have h1 := congrFun hg j
    simp only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    simpa using h1
  have hs : g 3 + g 4 * w s = 0 := by
    simpa [complementBasis, Pi.single_apply, has.symm, hbs.symm, hst] using ev s
  have ht : g 2 + g 4 * w t = 0 := by
    simpa [complementBasis, Pi.single_apply, hat.symm, hbt.symm, hst.symm] using ev t
  have hx : g 2 + g 3 + g 4 * w x = 0 := by
    simpa [complementBasis, Pi.single_apply, hax.symm, hbx.symm, hsx.symm, htx.symm] using ev x
  have ha : g 0 + g 2 + g 3 + g 4 * w a = 0 := by
    simpa [complementBasis, Pi.single_apply, hab, has, hat] using ev a
  have hb : g 1 + g 2 + g 3 + g 4 * w b = 0 := by
    simpa [complementBasis, Pi.single_apply, hab.symm, hbs, hbt] using ev b
  have h2 : (2 : ZMod 2) = 0 := by decide
  have g4 : g 4 = 0 := by
    linear_combination hs + ht + hx - g 4 * hw - (g 2 + g 3) * h2
  have g3 : g 3 = 0 := by linear_combination hs - w s * g4
  have g2 : g 2 = 0 := by linear_combination ht - w t * g4
  have g0 : g 0 = 0 := by linear_combination ha - g2 - g3 - w a * g4
  have g1 : g 1 = 0 := by linear_combination hb - g2 - g3 - w b * g4
  intro i
  fin_cases i
  exacts [g0, g1, g2, g3, g4]

/-- A **cycle form** of the frame `(e, e, J - I, J - I, W)`: a cyclic order `π` of the
coordinates, the orders `a, b, s, t, β` of the rows `e, e, J - I, J - I, W`, and the point `k` of
the last rest pair; the six points of every column are distinct, the vector of a column `c ≠ 5`
agrees on its rest pair and reads `1` on `s c, t c, π c`, the vector of column `5` separates its
rest pair and reads `0` on `s 5, t 5, k`. -/
structure ComplementTwiceCycle (W : Fin 6 → Fin 6 → ZMod 2) where
  π : Equiv.Perm (Fin 6)
  a : Equiv.Perm (Fin 6)
  b : Equiv.Perm (Fin 6)
  s : Equiv.Perm (Fin 6)
  t : Equiv.Perm (Fin 6)
  β : Equiv.Perm (Fin 6)
  k : Fin 6
  nodup : ∀ c, [a c, b c, s c, t c, π c, π (c + 1)].Nodup
  agree : ∀ c, c ≠ 5 → W (β c) (π c) = W (β c) (π (c + 1))
  odd : ∀ c, c ≠ 5 → W (β c) (s c) + W (β c) (t c) + W (β c) (π c) = 1
  split : W (β 5) (π 5) ≠ W (β 5) (π 0)
  rest : k = π 5 ∨ k = π 0
  even : W (β 5) (s 5) + W (β 5) (t 5) + W (β 5) k = 0

/-- Two different values of `ZMod 2` add up to `1` (decide site). -/
theorem zmodTwo_add_eq_one_of_ne {x y : ZMod 2} (h : x ≠ y) : x + y = 1 := by
  have key : ∀ u v : ZMod 2, u ≠ v → u + v = 1 := by decide
  exact key x y h

/-- In `Fin 6`, a column other than `5` has a successor other than `0`. -/
theorem add_one_ne_zero_of_ne_five {c : Fin 6} (hc : c ≠ 5) : c + 1 ≠ 0 := by
  intro h
  apply hc
  rw [eq_neg_of_add_eq_zero_left h]
  decide

/-- **A cycle form gives a tree-plus-one placement.** The parent of `π m` is `π (m - 1)` for
`m ≠ 0`, the root is `π 0`, column `c` belongs to the vertex `π (c + 1)`, and the root carries
`e_(s 5) + e_(t 5) + e_k`. -/
theorem treePlusOnePlaced_of_complementTwiceCycle {W : Fin 6 → Fin 6 → ZMod 2}
    (C : ComplementTwiceCycle W) :
    TreePlusOnePlaced (twoWindowFrame complementBasis complementBasis W) := by
  classical
  set p : Fin 6 → Option (Fin 6) := fun x =>
    if C.π.symm x = 0 then none else some (C.π (C.π.symm x - 1)) with hpdef
  set g : Fin 6 → ZMod 2 :=
    Pi.single (C.s 5) 1 + Pi.single (C.t 5) 1 + Pi.single C.k 1 with hgdef
  set σ : Fin 5 → Equiv.Perm (Fin 6) := ![C.a, C.b, C.s, C.t, C.β] with hσdef
  set τ : Equiv.Perm (Fin 6) := (Equiv.addRight 1).trans C.π with hτdef
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h50 : (5 : Fin 6) + 1 = 0 := by decide
  have hsum : ∑ j, g j = 1 := by
    have h3 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
    simp only [hgdef, Pi.add_apply, Finset.sum_add_distrib, sum_single_one]
    exact h3
  have hnormal : ∀ c, treeOneVec p (C.π 0) g (τ c) =
      if c = 5 then g else Pi.single (C.π (c + 1)) 1 + Pi.single (C.π c) 1 := by
    intro c
    simp only [hτdef, Equiv.trans_apply, Equiv.coe_addRight]
    by_cases hc : c = 5
    · subst hc
      simp [treeOneVec, h50]
    · have hc1 := add_one_ne_zero_of_ne_five hc
      have hne : C.π (c + 1) ≠ C.π 0 := fun e => hc1 (C.π.injective e)
      simp only [treeOneVec, if_neg hne, if_neg hc, hpdef, Equiv.symm_apply_apply, if_neg hc1,
        add_sub_cancel_right]
      exact edgeVec_some_eq_single_add_single _ _
  have hcol : ∀ c, (fun i => twoWindowFrame complementBasis complementBasis W i (σ i c)) =
      ![Pi.single (C.a c) (1 : ZMod 2), Pi.single (C.b c) 1, complementBasis (C.s c),
        complementBasis (C.t c), W (C.β c)] := by
    intro c
    funext i
    fin_cases i <;> simp [twoWindowFrame, hσdef]
  refine ⟨σ, p, fun x => (C.π.symm x : ℕ), τ, C.π 0, g, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [hpdef] at hxy
    split_ifs at hxy with hx
    simp only [Option.some.injEq] at hxy
    subst hxy
    simp only [Equiv.symm_apply_apply]
    have hpos : 0 < (C.π.symm x : ℕ) := Fin.pos_iff_ne_zero.2 hx
    rw [Fin.coe_sub_one, if_neg hx]
    omega
  · refine Or.inr ⟨fun x hx => ?_, hsum⟩
    have hx0 : C.π.symm x ≠ 0 := fun e => hx (by rw [← e, Equiv.apply_symm_apply])
    simp [hpdef, hx0]
  · intro c
    rw [hcol c]
    obtain ⟨hab, has, hat, hax, hay, hbs, hbt, hbx, hby, hst, hsx, hsy, htx, hty⟩ :=
      ne_of_nodup_six (C.nodup c)
    by_cases hc : c = 5
    · subst hc
      rw [h50] at hay hby hsy hty
      have hsep : W (C.β 5) (C.π 5) + W (C.β 5) (C.π 0) = 1 :=
        zmodTwo_add_eq_one_of_ne C.split
      have he := C.even
      rcases C.rest with hk | hk
      · rw [hk] at he
        exact linearIndependent_unitComplementColumn _ hab has hat hay hbs hbt hby hst hsy hty
          (by linear_combination he + hsep - W (C.β 5) (C.π 5) * h2)
      · rw [hk] at he
        exact linearIndependent_unitComplementColumn _ hab has hat hax hbs hbt hbx hst hsx htx
          (by linear_combination he + hsep - W (C.β 5) (C.π 0) * h2)
    · exact linearIndependent_unitComplementColumn _ hab has hat hax hbs hbt hbx hst hsx htx
        (C.odd c hc)
  · intro i c
    have hrow := congrFun (hcol c) i
    rw [hrow, hnormal c]
    obtain ⟨hab, has, hat, hax, hay, hbs, hbt, hbx, hby, hst, hsx, hsy, htx, hty⟩ :=
      ne_of_nodup_six (C.nodup c)
    by_cases hc : c = 5
    · subst hc
      rw [h50] at hay hby hsy hty
      rw [if_pos rfl]
      have hka : C.a 5 ≠ C.k := by rcases C.rest with hk | hk <;> rw [hk] <;> assumption
      have hkb : C.b 5 ≠ C.k := by rcases C.rest with hk | hk <;> rw [hk] <;> assumption
      have hks : C.s 5 ≠ C.k := by rcases C.rest with hk | hk <;> rw [hk] <;> assumption
      have hkt : C.t 5 ≠ C.k := by rcases C.rest with hk | hk <;> rw [hk] <;> assumption
      have r0 : ∑ j, g j * (Pi.single (C.a 5) (1 : ZMod 2) : Fin 6 → ZMod 2) j = 0 := by
        rw [sum_mul_single_one]
        simp [hgdef, has, hat, hka]
      have r1 : ∑ j, g j * (Pi.single (C.b 5) (1 : ZMod 2) : Fin 6 → ZMod 2) j = 0 := by
        rw [sum_mul_single_one]
        simp [hgdef, hbs, hbt, hkb]
      have r2 : ∑ j, g j * complementBasis (C.s 5) j = 0 := by
        rw [sum_mul_complementBasis, hsum]
        simp only [hgdef, Pi.add_apply, Pi.single_apply, if_neg hst, if_neg hks, add_zero]
        exact h11
      have r3 : ∑ j, g j * complementBasis (C.t 5) j = 0 := by
        rw [sum_mul_complementBasis, hsum]
        simp only [hgdef, Pi.add_apply, Pi.single_apply, if_neg hst.symm,
          if_neg hkt, add_zero, zero_add]
        exact h11
      have r4 : ∑ j, g j * W (C.β 5) j = 0 := by
        simp only [hgdef, Pi.add_apply, add_mul, Finset.sum_add_distrib, sum_single_one_mul]
        exact C.even
      fin_cases i
      exacts [r0, r1, r2, r3, r4]
    · rw [if_neg hc]
      set ν : Fin 6 → ZMod 2 := Pi.single (C.π (c + 1)) 1 + Pi.single (C.π c) 1 with hνdef
      have hνsum : ∑ j, ν j = 0 := by
        simp only [hνdef, Pi.add_apply, Finset.sum_add_distrib, sum_single_one]
        exact h11
      have r0 : ∑ j, ν j * (Pi.single (C.a c) (1 : ZMod 2) : Fin 6 → ZMod 2) j = 0 := by
        rw [sum_mul_single_one]
        simp [hνdef, hax, hay]
      have r1 : ∑ j, ν j * (Pi.single (C.b c) (1 : ZMod 2) : Fin 6 → ZMod 2) j = 0 := by
        rw [sum_mul_single_one]
        simp [hνdef, hbx, hby]
      have r2 : ∑ j, ν j * complementBasis (C.s c) j = 0 := by
        rw [sum_mul_complementBasis, hνsum]
        simp [hνdef, hsx, hsy]
      have r3 : ∑ j, ν j * complementBasis (C.t c) j = 0 := by
        rw [sum_mul_complementBasis, hνsum]
        simp [hνdef, htx, hty]
      have r4 : ∑ j, ν j * W (C.β c) j = 0 := by
        simp only [hνdef, Pi.add_apply, add_mul, Finset.sum_add_distrib, sum_single_one_mul]
        rw [C.agree c hc]
        exact CharTwo.add_self_eq_zero _
      fin_cases i
      exacts [r0, r1, r2, r3, r4]

/-- **Degree law of `(e, e, J - I, J - I, W)`.** In every tree-plus-one system of a placement
of this frame, every vertex `v` lies on at most three of the five edges: the two columns of `e_v`
have normals vanishing at `v`, the two columns of `J - e_v` have normals vanishing at `v` or the
root normal, the root column is no edge, and these are at least three columns. -/
theorem card_treeEdges_le_three_of_complementTwice (W : Fin 6 → Fin 6 → ZMod 2)
    (σ : Fin 5 → Equiv.Perm (Fin 6)) (p : Fin 6 → Option (Fin 6)) (h : Fin 6 → ℕ)
    (τ : Equiv.Perm (Fin 6)) (z : Fin 6) (g : Fin 6 → ZMod 2)
    (hp : ∀ x y, p x = some y → h y < h x) (hs : TreeOneShape p z g)
    (hind : ∀ c, LinearIndependent (ZMod 2) fun i =>
      twoWindowFrame complementBasis complementBasis W i (σ i c))
    (horth : ∀ i c, ∑ j, treeOneVec p z g (τ c) j *
      twoWindowFrame complementBasis complementBasis W i (σ i c) j = 0) (v : Fin 6) :
    (univ.filter fun x => x ≠ z ∧ (x = v ∨ p x = some v)).card ≤ 3 := by
  classical
  obtain ⟨hroot, hgsum⟩ := treeOneShape_root_of_complementTwice W σ p h τ z g hp hs hind horth
  set E := univ.filter fun x => x ≠ z ∧ (x = v ∨ p x = some v) with hEdef
  have hedge_sum : ∀ c, τ c ≠ z → ∑ j, treeOneVec p z g (τ c) j = 0 := by
    intro c hc
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hroot (τ c) hc)
    simp only [treeOneVec, if_neg hc, hy]
    exact sum_edgeVec_some_some _ _
  have hroot_sum : ∀ c, τ c = z → ∑ j, treeOneVec p z g (τ c) j = 1 := by
    intro c hc
    simp only [treeOneVec, if_pos hc]
    exact hgsum
  have hE : ∀ x ∈ E, x ≠ z ∧ treeOneVec p z g x v = 1 := by
    intro x hx
    simp only [hEdef, mem_filter, mem_univ, true_and] at hx
    obtain ⟨hxz, hxv⟩ := hx
    refine ⟨hxz, ?_⟩
    simp only [treeOneVec, if_neg hxz, edgeVec]
    rcases hxv with rfl | hpv
    · have hpx : p x ≠ some x := fun e => absurd (hp x x e) (lt_irrefl _)
      simp [hpx]
    · have hxv' : x ≠ v := by
        rintro rfl
        exact absurd (hp x x hpv) (lt_irrefl _)
      simp [hpv, hxv']
  obtain ⟨c0, hc0⟩ : ∃ c, σ 0 c = v := ⟨(σ 0).symm v, Equiv.apply_symm_apply _ _⟩
  obtain ⟨c1, hc1⟩ : ∃ c, σ 1 c = v := ⟨(σ 1).symm v, Equiv.apply_symm_apply _ _⟩
  obtain ⟨c2, hc2⟩ : ∃ c, σ 2 c = v := ⟨(σ 2).symm v, Equiv.apply_symm_apply _ _⟩
  obtain ⟨c3, hc3⟩ : ∃ c, σ 3 c = v := ⟨(σ 3).symm v, Equiv.apply_symm_apply _ _⟩
  have n0 : treeOneVec p z g (τ c0) v = 0 := by
    have e := horth 0 c0
    simp only [twoWindowFrame_zero, hc0] at e
    rwa [sum_mul_single_one] at e
  have n1 : treeOneVec p z g (τ c1) v = 0 := by
    have e := horth 1 c1
    simp only [twoWindowFrame_one, hc1] at e
    rwa [sum_mul_single_one] at e
  have n2 : ∑ j, treeOneVec p z g (τ c2) j + treeOneVec p z g (τ c2) v = 0 := by
    have e := horth 2 c2
    simp only [twoWindowFrame_two, hc2] at e
    rwa [sum_mul_complementBasis] at e
  have n3 : ∑ j, treeOneVec p z g (τ c3) j + treeOneVec p z g (τ c3) v = 0 := by
    have e := horth 3 c3
    simp only [twoWindowFrame_three, hc3] at e
    rwa [sum_mul_complementBasis] at e
  have h01 : c0 ≠ c1 := by
    rintro rfl
    have e : twoWindowFrame complementBasis complementBasis W 0 (σ 0 c0) =
        twoWindowFrame complementBasis complementBasis W 1 (σ 1 c0) := by
      simp only [twoWindowFrame_zero, twoWindowFrame_one, hc0, hc1]
    exact absurd ((hind c0).injective (a₁ := 0) (a₂ := 1) e) (by decide)
  have h23 : c2 ≠ c3 := by
    rintro rfl
    have e : twoWindowFrame complementBasis complementBasis W 2 (σ 2 c2) =
        twoWindowFrame complementBasis complementBasis W 3 (σ 3 c2) := by
      simp only [twoWindowFrame_two, twoWindowFrame_three, hc2, hc3]
    exact absurd ((hind c2).injective (a₁ := 2) (a₂ := 3) e) (by decide)
  have offUnit : ∀ c, treeOneVec p z g (τ c) v = 0 → ∀ x ∈ E, τ.symm x ≠ c := by
    intro c hc x hx e
    have h1 := (hE x hx).2
    rw [← e, Equiv.apply_symm_apply] at hc
    rw [hc] at h1
    exact zero_ne_one h1
  have offIndex : ∀ c, ∑ j, treeOneVec p z g (τ c) j + treeOneVec p z g (τ c) v = 0 →
      ∀ x ∈ E, τ.symm x ≠ c := by
    intro c hc x hx e
    obtain ⟨hxz, h1⟩ := hE x hx
    have hx0 : ∑ j, treeOneVec p z g x j = 0 := by
      have e' := hedge_sum (τ.symm x) (by rwa [Equiv.apply_symm_apply])
      rwa [Equiv.apply_symm_apply] at e'
    rw [← e, Equiv.apply_symm_apply, hx0, zero_add] at hc
    rw [hc] at h1
    exact zero_ne_one h1
  have offRoot : ∀ x ∈ E, τ.symm x ≠ τ.symm z := fun x hx e => (hE x hx).1 (τ.symm.injective e)
  have three : ∃ u1 u2 u3 : Fin 6, u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      ∀ x ∈ E, τ.symm x ≠ u1 ∧ τ.symm x ≠ u2 ∧ τ.symm x ≠ u3 := by
    by_cases hz : τ.symm z = c0 ∨ τ.symm z = c1
    · have gv : treeOneVec p z g (τ (τ.symm z)) v = 0 := by
        rcases hz with e | e <;> rw [e] <;> assumption
      have hzi : ∀ c, ∑ j, treeOneVec p z g (τ c) j + treeOneVec p z g (τ c) v = 0 →
          τ.symm z ≠ c := by
        intro c hc e
        rw [← e, hroot_sum _ (Equiv.apply_symm_apply _ _), gv] at hc
        exact absurd hc (by decide)
      exact ⟨c2, c3, τ.symm z, h23, Ne.symm (hzi c2 n2), Ne.symm (hzi c3 n3),
        fun x hx => ⟨offIndex c2 n2 x hx, offIndex c3 n3 x hx, offRoot x hx⟩⟩
    · obtain ⟨hz0, hz1⟩ := not_or.1 hz
      exact ⟨c0, c1, τ.symm z, h01, Ne.symm hz0, Ne.symm hz1,
        fun x hx => ⟨offUnit c0 n0 x hx, offUnit c1 n1 x hx, offRoot x hx⟩⟩
  obtain ⟨u1, u2, u3, h12, h13, h23', hout⟩ := three
  have hsub : E.image τ.symm ⊆ ({u1, u2, u3} : Finset (Fin 6))ᶜ := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    obtain ⟨o1, o2, o3⟩ := hout x hx
    simp [o1, o2, o3]
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ τ.symm.injective, card_compl,
    card_eq_three.2 ⟨u1, u2, u3, h12, h13, h23', rfl⟩, Fintype.card_fin] at hcard
  omega

/-- The basis `(e_0, e_1, e_2, e_3, e_4, J - e_0)`. -/
def unitsComplementBasis : Fin 6 → Fin 6 → ZMod 2 :=
  fun k => if k = 5 then complementBasis 0 else Pi.single k 1

/-- `(e_0, e_1, e_2, e_3, e_4, J - e_0)` is a basis: the coordinate `5` of a dependence is its
coefficient of `J - e_0`, then the coordinate `j < 5` is its coefficient of `e_j`. -/
theorem unitsComplementBasis_linearIndependent :
    LinearIndependent (ZMod 2) unitsComplementBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ j, ∑ k, g k * unitsComplementBasis k j = 0 := fun j => by
    simpa [Finset.sum_apply] using congrFun hg j
  have h5 := ev 5
  simp [Fin.sum_univ_six, unitsComplementBasis, complementBasis] at h5
  intro k
  have hk := ev k
  fin_cases k <;> simp_all [Fin.sum_univ_six, unitsComplementBasis, complementBasis]

/-- The cycle form of `(e, e, J - I, J - I, (e_0, ..., e_4, J - e_0))` on the order `0, ..., 5`:
unit pairs `25, 50, 14, 02, 31, 43`, index pairs `34, 43, 50, 15, 02, 21`, vectors
`e_4, e_3, e_0, e_1, e_2, J - e_0`, and `k = 0` (decide sites). -/
def unitsComplementCycle : ComplementTwiceCycle unitsComplementBasis where
  π := Equiv.refl _
  a := ⟨![2, 5, 1, 0, 3, 4], ![3, 2, 0, 4, 5, 1], by decide, by decide⟩
  b := ⟨![5, 0, 4, 2, 1, 3], ![1, 4, 3, 5, 2, 0], by decide, by decide⟩
  s := ⟨![3, 4, 5, 1, 0, 2], ![4, 3, 5, 0, 1, 2], by decide, by decide⟩
  t := ⟨![4, 3, 0, 5, 2, 1], ![2, 5, 4, 1, 0, 3], by decide, by decide⟩
  β := ⟨![4, 3, 0, 1, 2, 5], ![2, 3, 4, 1, 0, 5], by decide, by decide⟩
  k := 0
  nodup := by decide
  agree := by decide
  odd := by decide
  split := by decide
  rest := by decide
  even := by decide

/-- **The frame `(e, e, J - I, J - I, (e_0, ..., e_4, J - e_0))` is tree-plus-one placed.** -/
theorem unitsComplement_treePlusOnePlaced :
    TreePlusOnePlaced (twoWindowFrame complementBasis complementBasis unitsComplementBasis) :=
  treePlusOnePlaced_of_complementTwiceCycle unitsComplementCycle

end RotaBinary
