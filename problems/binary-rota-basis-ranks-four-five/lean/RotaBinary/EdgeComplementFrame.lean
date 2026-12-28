import RotaBinary.IndexPairSystem

/-!
# Five edge complements in a basis

An edge complement `J - e_u - e_v` (`edgeComplementVec u v`) is zero at `u`, `v` and one
elsewhere. The frame `edgeFrame e z` holds the edge complements of the edge list `e` in rows
`0, …, 4` and a vector `z` in row `5`.

**Relabelling** (`IndexPairSystem.relabel`): a permutation `σ` of the coordinates and a permutation
`ρ` of the rows carry an index pair system of `V` to one of every `W` with
`W (ρ j) (σ x) = V j x`: the cyclic order, the order of the rows and the pairs move along `σ`
and `ρ`.

**Certificates on the closing column** (`nonempty_indexPairSystem_of_edgeCert`): if the five edge
rows carry the path columns of an index pair system (`EdgeCert`, a condition on fixed data) and the
row `z` sits on the closing column, the only condition left is that `z` separates the two ends
`π 5`, `π 0` of the path.

**Seven classes.** For each of the seven edge lists `cricketEdges`, `starTailEdges`,
`pentagonEdges`, `forkTailEdges`, `bullEdges`, `triangleTailEdges`, `triangleCherryEdges` there
is a center `v` and, for every `x ≠ v`, a certificate whose path ends are `v` and `x`; a vector
`z` that is not constant differs from `z v` at some `x`, so every frame `edgeFrame e z` with `z`
not constant has an index pair system (`nonempty_indexPairSystem_cricket` and the six others).

**Relabelled copies** (`nonempty_indexPairSystem_of_fiveEdgeCopy`): if a basis `W` has five rows
that are the edge complements of one of the seven lists after a relabelling `σ`, `ρ`, then `W` has
an index pair system: its last row is not constant, since `0` is not independent and the all-ones
vector is the sum of a fixed set of rows of each list.

## decide sites

For each of the 35 fixed certificates: the inverse laws of its two permutations and its edge
conditions `EdgeCert`; for each list: the all-ones sum of its fixed set of rows and `5 ∉` that set;
the value law `∀ a : ZMod 2, a = 0 ∨ a = 1`.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- The edge complement `J - e_u - e_v`: zero at `u` and `v`, one elsewhere. -/
def edgeComplementVec (u v x : Fin 6) : ZMod 2 := if x = u ∨ x = v then 0 else 1

/-- The edge complement of the edge `e j` of a list. -/
def edgeRow (e : Fin 6 → Fin 6 × Fin 6) (j x : Fin 6) : ZMod 2 :=
  edgeComplementVec (e j).1 (e j).2 x

/-- The edge complements of the list `e` in rows `0, …, 4` and the vector `z` in row `5`. -/
def edgeFrame (e : Fin 6 → Fin 6 × Fin 6) (z : Fin 6 → ZMod 2) (i x : Fin 6) : ZMod 2 :=
  if i = 5 then z x else edgeRow e i x

/-- **Relabelling.** A permutation `σ` of the coordinates and a permutation `ρ` of the rows carry an
index pair system of `V` to an index pair system of `W` when `W (ρ j) (σ x) = V j x`. -/
def IndexPairSystem.relabel {V W : Fin 6 → Fin 6 → ZMod 2} (P : IndexPairSystem V)
    (σ ρ : Equiv.Perm (Fin 6)) (h : ∀ j x, W (ρ j) (σ x) = V j x) : IndexPairSystem W where
  π := P.π.trans σ
  β := P.β.trans ρ
  I c := (P.I c).map σ.toEmbedding
  pair_card c := by rw [card_map]; exact P.pair_card c
  deg_le x := by
    have hset : (univ.filter fun c => x ∈ (P.I c).map σ.toEmbedding) =
        univ.filter fun c => σ.symm x ∈ P.I c := by
      ext c
      simp [Finset.mem_map_equiv]
    rw [hset]
    exact P.deg_le _
  rest c := by
    simp only [Equiv.trans_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    exact P.rest c
  agree c hc := by
    simp only [Equiv.trans_apply, h]
    exact P.agree c hc
  parity c hc := by
    rw [sum_map]
    simp only [Equiv.trans_apply, Equiv.coe_toEmbedding, h]
    exact P.parity c hc
  split := by
    simp only [Equiv.trans_apply, h]
    exact P.split

/-- The conditions of an index pair system on the edge rows of `edgeFrame e z`, with the row `5` on
the closing column: they do not read `z`. -/
def EdgeCert (e : Fin 6 → Fin 6 × Fin 6) (π β : Equiv.Perm (Fin 6)) (I : Fin 6 → Finset (Fin 6)) :
    Prop :=
  β 5 = 5 ∧ (∀ c, (I c).card = 2) ∧ (∀ x, (univ.filter fun c => x ∈ I c).card ≤ 2) ∧
    (∀ c, π c ∉ I c ∧ π (c + 1) ∉ I c) ∧
    ∀ c, c ≠ 5 → edgeRow e (β c) (π c) = edgeRow e (β c) (π (c + 1)) ∧
      ∑ x ∈ I c, edgeRow e (β c) x = 1 + edgeRow e (β c) (π c)

/-- **A certificate on the edge rows closes when `z` separates the ends of the path.** -/
theorem nonempty_indexPairSystem_of_edgeCert (e : Fin 6 → Fin 6 × Fin 6) (z : Fin 6 → ZMod 2)
    (π β : Equiv.Perm (Fin 6)) (I : Fin 6 → Finset (Fin 6)) (h : EdgeCert e π β I)
    (hz : z (π 5) ≠ z (π 0)) : Nonempty (IndexPairSystem (edgeFrame e z)) := by
  obtain ⟨h5, hcard, hdeg, hrest, hpath⟩ := h
  have hrow : ∀ c, c ≠ 5 → edgeFrame e z (β c) = edgeRow e (β c) := by
    intro c hc
    have hβ : β c ≠ 5 := fun h' => hc (β.injective (h'.trans h5.symm))
    funext x
    simp [edgeFrame, hβ]
  refine ⟨⟨π, β, I, hcard, hdeg, hrest, fun c hc => ?_, fun c hc => ?_, ?_⟩⟩
  · rw [hrow c hc]
    exact (hpath c hc).1
  · rw [hrow c hc]
    exact (hpath c hc).2
  · simp only [edgeFrame, h5, if_true]
    exact hz

/-- Edge list of the cricket: the triangle `012` with the pendant edges `03`, `04`; the point `5`
is isolated. Row `5` is never read. -/
def cricketEdges : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (0, 0)]

/-- Edge list of the star `01, 02, 03, 04` with the tail `45`. Row `5` is never read. -/
def starTailEdges : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (4, 5), (0, 0)]

/-- Edge list of the pentagon `01234`; the point `5` is isolated. Row `5` is never read. -/
def pentagonEdges : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 0)]

/-- Edge list of the fork `01, 02` with the path `0345`. Row `5` is never read. -/
def forkTailEdges : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (3, 4), (4, 5), (0, 0)]

/-- Edge list of the bull: the triangle `012` with the pendant edges `03`, `14`; the point `5` is
isolated. Row `5` is never read. -/
def bullEdges : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (0, 0)]

/-- Edge list of the triangle `012` with the path `034`; the point `5` is isolated. Row `5` is
never read. -/
def triangleTailEdges : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (1, 2), (0, 3), (3, 4), (0, 0)]

/-- Edge list of the triangle `012` beside the path `345`. Row `5` is never read. -/
def triangleCherryEdges : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (1, 2), (3, 4), (4, 5), (0, 0)]

/-- **Every split at the center closes `cricketEdges`**: for every `z` and every `x` with `z x ≠ z
0` the frame `edgeFrame cricketEdges z` has an index pair system (five fixed certificates; decide
sites). -/
theorem nonempty_indexPairSystem_cricket (z : Fin 6 → ZMod 2) (x : Fin 6) (hx : z x ≠ z 0) :
    Nonempty (IndexPairSystem (edgeFrame cricketEdges z)) := by
  fin_cases x
  · exact absurd rfl hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 5, 3, 2, 4, 1], ![0, 5, 3, 2, 4, 1], by decide, by decide⟩
      ⟨![4, 1, 3, 0, 2, 5], ![3, 1, 4, 2, 0, 5], by decide, by decide⟩
      ![{3, 4}, {0, 2}, {1, 5}, {0, 1}, {2, 5}, {3, 4}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 5, 3, 1, 4, 2], ![0, 3, 5, 2, 4, 1], by decide, by decide⟩
      ⟨![4, 0, 3, 1, 2, 5], ![1, 3, 4, 2, 0, 5], by decide, by decide⟩
      ![{3, 4}, {0, 1}, {2, 5}, {0, 2}, {1, 5}, {3, 4}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 5, 1, 2, 4, 3], ![0, 2, 3, 5, 4, 1], by decide, by decide⟩
      ⟨![4, 1, 3, 2, 0, 5], ![4, 1, 3, 2, 0, 5], by decide, by decide⟩
      ![{3, 4}, {0, 2}, {3, 5}, {1, 5}, {0, 1}, {2, 4}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 5, 1, 2, 3, 4], ![0, 2, 3, 4, 5, 1], by decide, by decide⟩
      ⟨![4, 1, 2, 3, 0, 5], ![4, 1, 2, 3, 0, 5], by decide, by decide⟩
      ![{3, 4}, {0, 2}, {4, 5}, {1, 5}, {0, 1}, {2, 3}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 3, 4, 1, 2, 5], ![0, 3, 4, 1, 2, 5], by decide, by decide⟩
      ⟨![4, 0, 1, 2, 3, 5], ![1, 2, 3, 4, 0, 5], by decide, by decide⟩
      ![{4, 5}, {0, 1}, {0, 2}, {4, 5}, {1, 3}, {2, 3}] (by unfold EdgeCert; decide) hx

/-- **Every split at the center closes `starTailEdges`**: for every `z` and every `x` with `z x ≠
z 0` the frame `edgeFrame starTailEdges z` has an index pair system (five fixed certificates;
decide sites). -/
theorem nonempty_indexPairSystem_starTail (z : Fin 6 → ZMod 2) (x : Fin 6) (hx : z x ≠ z 0) :
    Nonempty (IndexPairSystem (edgeFrame starTailEdges z)) := by
  fin_cases x
  · exact absurd rfl hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 2, 4, 3, 5, 1], ![0, 5, 1, 3, 2, 4], by decide, by decide⟩
      ⟨![4, 2, 0, 1, 3, 5], ![2, 3, 1, 4, 0, 5], by decide, by decide⟩
      ![{1, 3}, {0, 3}, {2, 5}, {1, 4}, {0, 4}, {2, 5}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 1, 4, 3, 5, 2], ![0, 1, 5, 3, 2, 4], by decide, by decide⟩
      ⟨![4, 2, 1, 0, 3, 5], ![3, 2, 1, 4, 0, 5], by decide, by decide⟩
      ![{2, 3}, {0, 3}, {1, 5}, {2, 4}, {0, 4}, {1, 5}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 2, 4, 1, 5, 3], ![0, 3, 1, 5, 2, 4], by decide, by decide⟩
      ⟨![4, 0, 2, 1, 3, 5], ![1, 3, 2, 4, 0, 5], by decide, by decide⟩
      ![{1, 3}, {0, 1}, {2, 5}, {3, 4}, {0, 4}, {2, 5}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 5, 4], by decide, by decide⟩
      ⟨![4, 2, 3, 0, 1, 5], ![3, 4, 1, 2, 0, 5], by decide, by decide⟩
      ![{2, 3}, {4, 5}, {0, 4}, {0, 1}, {1, 3}, {2, 5}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 1, 2, 4, 3, 5], ![0, 1, 2, 4, 3, 5], by decide, by decide⟩
      ⟨![4, 2, 0, 1, 3, 5], ![2, 3, 1, 4, 0, 5], by decide, by decide⟩
      ![{2, 3}, {4, 5}, {0, 1}, {1, 5}, {0, 4}, {2, 3}] (by unfold EdgeCert; decide) hx

/-- **Every split at the center closes `pentagonEdges`**: for every `z` and every `x` with `z x ≠
z 5` the frame `edgeFrame pentagonEdges z` has an index pair system (five fixed certificates;
decide sites). -/
theorem nonempty_indexPairSystem_pentagon (z : Fin 6 → ZMod 2) (x : Fin 6) (hx : z x ≠ z 5) :
    Nonempty (IndexPairSystem (edgeFrame pentagonEdges z)) := by
  fin_cases x
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![5, 2, 4, 1, 3, 0], ![5, 3, 1, 4, 2, 0], by decide, by decide⟩
      ⟨![3, 0, 2, 4, 1, 5], ![1, 4, 2, 0, 3, 5], by decide, by decide⟩
      ![{3, 4}, {0, 1}, {0, 5}, {2, 5}, {1, 2}, {3, 4}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![5, 3, 0, 2, 4, 1], ![2, 5, 3, 1, 4, 0], by decide, by decide⟩
      ⟨![4, 1, 3, 0, 2, 5], ![3, 1, 4, 2, 0, 5], by decide, by decide⟩
      ![{0, 4}, {1, 2}, {1, 5}, {3, 5}, {2, 3}, {0, 4}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![5, 4, 1, 3, 0, 2], ![4, 2, 5, 3, 1, 0], by decide, by decide⟩
      ⟨![0, 2, 4, 1, 3, 5], ![0, 3, 1, 4, 2, 5], by decide, by decide⟩
      ![{0, 1}, {2, 3}, {2, 5}, {4, 5}, {3, 4}, {0, 1}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![5, 0, 2, 4, 1, 3], ![1, 4, 2, 5, 3, 0], by decide, by decide⟩
      ⟨![1, 3, 0, 2, 4, 5], ![2, 0, 3, 1, 4, 5], by decide, by decide⟩
      ![{1, 2}, {3, 4}, {3, 5}, {0, 5}, {0, 4}, {1, 2}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![5, 1, 3, 0, 2, 4], ![3, 1, 4, 2, 5, 0], by decide, by decide⟩
      ⟨![2, 4, 1, 3, 0, 5], ![4, 2, 0, 3, 1, 5], by decide, by decide⟩
      ![{2, 3}, {0, 4}, {4, 5}, {1, 5}, {0, 1}, {2, 3}] (by unfold EdgeCert; decide) hx
  · exact absurd rfl hx

/-- **Every split at the center closes `forkTailEdges`**: for every `z` and every `x` with `z x ≠
z 0` the frame `edgeFrame forkTailEdges z` has an index pair system (five fixed certificates;
decide sites). -/
theorem nonempty_indexPairSystem_forkTail (z : Fin 6 → ZMod 2) (x : Fin 6) (hx : z x ≠ z 0) :
    Nonempty (IndexPairSystem (edgeFrame forkTailEdges z)) := by
  fin_cases x
  · exact absurd rfl hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 2, 3, 5, 4, 1], ![0, 5, 1, 2, 4, 3], by decide, by decide⟩
      ⟨![3, 4, 0, 2, 1, 5], ![2, 4, 3, 0, 1, 5], by decide, by decide⟩
      ![{1, 5}, {0, 1}, {2, 4}, {0, 3}, {3, 5}, {2, 4}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 1, 3, 5, 4, 2], ![0, 1, 5, 2, 4, 3], by decide, by decide⟩
      ⟨![3, 4, 1, 2, 0, 5], ![4, 2, 3, 0, 1, 5], by decide, by decide⟩
      ![{2, 5}, {0, 2}, {1, 4}, {0, 3}, {3, 5}, {1, 4}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 1, 4, 2, 5, 3], ![0, 1, 3, 5, 2, 4], by decide, by decide⟩
      ⟨![4, 1, 2, 3, 0, 5], ![4, 1, 2, 3, 0, 5], by decide, by decide⟩
      ![{4, 5}, {3, 5}, {0, 3}, {0, 1}, {2, 4}, {1, 2}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 1, 3, 2, 5, 4], ![0, 1, 3, 2, 5, 4], by decide, by decide⟩
      ⟨![3, 1, 4, 0, 2, 5], ![3, 1, 4, 0, 2, 5], by decide, by decide⟩
      ![{2, 5}, {4, 5}, {0, 1}, {3, 4}, {0, 3}, {1, 2}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 1, 4, 2, 3, 5], ![0, 1, 3, 4, 2, 5], by decide, by decide⟩
      ⟨![3, 1, 2, 4, 0, 5], ![4, 1, 2, 0, 3, 5], by decide, by decide⟩
      ![{2, 5}, {3, 5}, {0, 3}, {0, 1}, {2, 4}, {1, 4}] (by unfold EdgeCert; decide) hx

/-- **Every split at the center closes `bullEdges`**: for every `z` and every `x` with `z x ≠ z 2`
the frame `edgeFrame bullEdges z` has an index pair system (five fixed certificates; decide
sites). -/
theorem nonempty_indexPairSystem_bull (z : Fin 6 → ZMod 2) (x : Fin 6) (hx : z x ≠ z 2) :
    Nonempty (IndexPairSystem (edgeFrame bullEdges z)) := by
  fin_cases x
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 5, 1, 3, 4, 2], ![0, 2, 5, 3, 4, 1], by decide, by decide⟩
      ⟨![4, 3, 1, 2, 0, 5], ![4, 2, 3, 1, 0, 5], by decide, by decide⟩
      ![{1, 4}, {2, 4}, {0, 2}, {0, 5}, {3, 5}, {1, 3}] (by unfold EdgeCert; decide) hx.symm
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![1, 5, 0, 4, 3, 2], ![2, 0, 5, 4, 3, 1], by decide, by decide⟩
      ⟨![3, 4, 2, 1, 0, 5], ![4, 3, 2, 0, 1, 5], by decide, by decide⟩
      ![{0, 3}, {2, 3}, {1, 2}, {1, 5}, {4, 5}, {0, 4}] (by unfold EdgeCert; decide) hx.symm
  · exact absurd rfl hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![3, 1, 5, 0, 4, 2], ![3, 1, 5, 0, 4, 2], by decide, by decide⟩
      ⟨![1, 3, 4, 2, 0, 5], ![4, 0, 3, 1, 2, 5], by decide, by decide⟩
      ![{0, 2}, {2, 4}, {1, 4}, {3, 5}, {3, 5}, {0, 1}] (by unfold EdgeCert; decide) hx.symm
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![4, 0, 5, 1, 3, 2], ![1, 3, 5, 4, 0, 2], by decide, by decide⟩
      ⟨![2, 4, 3, 1, 0, 5], ![4, 3, 0, 2, 1, 5], by decide, by decide⟩
      ![{1, 2}, {2, 3}, {0, 3}, {4, 5}, {4, 5}, {0, 1}] (by unfold EdgeCert; decide) hx.symm
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![2, 0, 3, 4, 1, 5], ![1, 4, 0, 2, 3, 5], by decide, by decide⟩
      ⟨![4, 2, 0, 1, 3, 5], ![2, 3, 1, 4, 0, 5], by decide, by decide⟩
      ![{3, 5}, {1, 2}, {0, 1}, {3, 5}, {2, 4}, {0, 4}] (by unfold EdgeCert; decide) hx

/-- **Every split at the center closes `triangleTailEdges`**: for every `z` and every `x` with `z
x ≠ z 0` the frame `edgeFrame triangleTailEdges z` has an index pair system (five fixed
certificates; decide sites). -/
theorem nonempty_indexPairSystem_triangleTail (z : Fin 6 → ZMod 2) (x : Fin 6) (hx : z x ≠ z 0) :
    Nonempty (IndexPairSystem (edgeFrame triangleTailEdges z)) := by
  fin_cases x
  · exact absurd rfl hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 4, 2, 5, 3, 1], ![0, 5, 2, 4, 1, 3], by decide, by decide⟩
      ⟨![2, 3, 4, 0, 1, 5], ![3, 4, 0, 1, 2, 5], by decide, by decide⟩
      ![{1, 2}, {0, 3}, {0, 1}, {2, 4}, {4, 5}, {3, 5}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 4, 1, 5, 3, 2], ![0, 2, 5, 4, 1, 3], by decide, by decide⟩
      ⟨![2, 3, 4, 1, 0, 5], ![4, 3, 0, 1, 2, 5], by decide, by decide⟩
      ![{1, 2}, {0, 3}, {0, 2}, {1, 4}, {4, 5}, {3, 5}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 4, 1, 5, 2, 3], ![0, 2, 4, 5, 1, 3], by decide, by decide⟩
      ⟨![2, 1, 3, 4, 0, 5], ![4, 1, 0, 2, 3, 5], by decide, by decide⟩
      ![{1, 2}, {3, 5}, {0, 3}, {0, 1}, {4, 5}, {2, 4}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 5, 1, 3, 2, 4], ![0, 2, 4, 3, 5, 1], by decide, by decide⟩
      ⟨![2, 4, 1, 0, 3, 5], ![3, 2, 0, 4, 1, 5], by decide, by decide⟩
      ![{1, 2}, {0, 2}, {4, 5}, {4, 5}, {0, 3}, {1, 3}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 4, 1, 3, 2, 5], ![0, 2, 4, 3, 1, 5], by decide, by decide⟩
      ⟨![2, 3, 1, 0, 4, 5], ![3, 2, 0, 1, 4, 5], by decide, by decide⟩
      ![{1, 2}, {0, 3}, {4, 5}, {4, 5}, {0, 1}, {2, 3}] (by unfold EdgeCert; decide) hx

/-- **Every split at the center closes `triangleCherryEdges`**: for every `z` and every `x` with
`z x ≠ z 0` the frame `edgeFrame triangleCherryEdges z` has an index pair system (five fixed
certificates; decide sites). -/
theorem nonempty_indexPairSystem_triangleCherry (z : Fin 6 → ZMod 2) (x : Fin 6) (hx : z x ≠ z 0) :
    Nonempty (IndexPairSystem (edgeFrame triangleCherryEdges z)) := by
  fin_cases x
  · exact absurd rfl hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 3, 2, 5, 4, 1], ![0, 5, 2, 1, 4, 3], by decide, by decide⟩
      ⟨![4, 0, 3, 2, 1, 5], ![1, 4, 3, 2, 0, 5], by decide, by decide⟩
      ![{4, 5}, {0, 1}, {3, 4}, {1, 2}, {0, 2}, {3, 5}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 3, 1, 5, 4, 2], ![0, 2, 5, 1, 4, 3], by decide, by decide⟩
      ⟨![4, 1, 3, 2, 0, 5], ![4, 1, 3, 2, 0, 5], by decide, by decide⟩
      ![{4, 5}, {0, 2}, {3, 4}, {1, 2}, {0, 1}, {3, 5}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 4, 1, 5, 2, 3], ![0, 2, 4, 5, 1, 3], by decide, by decide⟩
      ⟨![2, 1, 3, 0, 4, 5], ![3, 1, 0, 2, 4, 5], by decide, by decide⟩
      ![{1, 2}, {3, 5}, {0, 2}, {3, 4}, {0, 1}, {4, 5}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 3, 1, 5, 2, 4], ![0, 2, 4, 1, 5, 3], by decide, by decide⟩
      ⟨![2, 4, 1, 3, 0, 5], ![4, 2, 0, 3, 1, 5], by decide, by decide⟩
      ![{1, 2}, {4, 5}, {0, 2}, {3, 4}, {0, 1}, {3, 5}] (by unfold EdgeCert; decide) hx
  · exact nonempty_indexPairSystem_of_edgeCert _ _
      ⟨![0, 4, 1, 3, 2, 5], ![0, 2, 4, 3, 1, 5], by decide, by decide⟩
      ⟨![2, 1, 4, 0, 3, 5], ![3, 1, 0, 4, 2, 5], by decide, by decide⟩
      ![{1, 2}, {3, 5}, {0, 2}, {4, 5}, {0, 1}, {3, 4}] (by unfold EdgeCert; decide) hx

/-- **A relabelled copy of a closed list.** If every split at `v` closes `edgeFrame e z`, the rows
`S` of `e` sum to the all-ones vector, `W` is a basis and the rows `ρ j`, `j ≠ 5`, of `W` are the
edge complements of `e` relabelled by `σ`, then `W` has an index pair system. -/
theorem nonempty_indexPairSystem_of_classCopy (e : Fin 6 → Fin 6 × Fin 6) (v : Fin 6)
    (hstar : ∀ (z : Fin 6 → ZMod 2) (x : Fin 6), z x ≠ z v →
      Nonempty (IndexPairSystem (edgeFrame e z)))
    (S : Finset (Fin 6)) (hS5 : 5 ∉ S) (hJ : ∀ x, ∑ j ∈ S, edgeRow e j x = 1)
    (W : Fin 6 → Fin 6 → ZMod 2) (hW : LinearIndependent (ZMod 2) W) (σ ρ : Equiv.Perm (Fin 6))
    (hrow : ∀ j, j ≠ 5 → ∀ x, W (ρ j) (σ x) = edgeRow e j x) :
    Nonempty (IndexPairSystem W) := by
  set z : Fin 6 → ZMod 2 := fun x => W (ρ 5) (σ x) with hzdef
  have hVW : ∀ j x, W (ρ j) (σ x) = edgeFrame e z j x := by
    intro j x
    by_cases hj : j = 5
    · subst hj
      simp [edgeFrame, hzdef]
    · simp [edgeFrame, hj, hrow j hj x]
  have hval : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hnc : ∃ x, z x ≠ z v := by
    by_contra hcon
    have hconst : ∀ y, W (ρ 5) y = z v := fun y => by
      by_contra hy
      exact hcon ⟨σ.symm y, by simpa [hzdef] using hy⟩
    rcases hval (z v) with h0 | h1
    · apply hW.ne_zero (ρ 5)
      funext y
      rw [hconst y, h0]
      rfl
    · have hnot : ρ 5 ∉ S.image ρ := by
        rw [mem_image]
        rintro ⟨j, hj, hjρ⟩
        exact hS5 (ρ.injective hjρ ▸ hj)
      have hsum : ∑ i ∈ insert (ρ 5) (S.image ρ), (fun _ => (1 : ZMod 2)) i • W i = 0 := by
        rw [sum_insert hnot, sum_image (fun a _ b _ hab => ρ.injective hab)]
        funext y
        simp only [one_smul, Pi.add_apply, Finset.sum_apply, Pi.zero_apply]
        have hrows : ∑ j ∈ S, W (ρ j) y = 1 := by
          rw [← hJ (σ.symm y)]
          refine sum_congr rfl fun j hj => ?_
          have hj5 : j ≠ 5 := fun h => hS5 (h ▸ hj)
          rw [← hrow j hj5 (σ.symm y), Equiv.apply_symm_apply]
        rw [hrows, hconst y, h1]
        exact (by decide : (1 : ZMod 2) + 1 = 0)
      have h10 := linearIndependent_iff'.1 hW _ _ hsum (ρ 5) (mem_insert_self _ _)
      exact one_ne_zero h10
  obtain ⟨x, hx⟩ := hnc
  obtain ⟨P⟩ := hstar z x hx
  exact ⟨P.relabel σ ρ hVW⟩

/-- **Five edge complements of a relabelled class list.** If a basis `W` has rows `ρ j`, `j ≠ 5`,
equal to the edge complements of one of the seven lists relabelled by `σ`, then `W` has an index
pair system. -/
theorem nonempty_indexPairSystem_of_fiveEdgeCopy (e : Fin 6 → Fin 6 × Fin 6)
    (he : e = cricketEdges ∨ e = starTailEdges ∨ e = pentagonEdges ∨ e = forkTailEdges ∨
      e = bullEdges ∨ e = triangleTailEdges ∨ e = triangleCherryEdges)
    (W : Fin 6 → Fin 6 → ZMod 2) (hW : LinearIndependent (ZMod 2) W) (σ ρ : Equiv.Perm (Fin 6))
    (hrow : ∀ j, j ≠ 5 → ∀ x, W (ρ j) (σ x) = edgeRow e j x) :
    Nonempty (IndexPairSystem W) := by
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nonempty_indexPairSystem_of_classCopy _ 0 (nonempty_indexPairSystem_cricket)
      {0, 1, 4} (by decide) (by decide) W hW σ ρ hrow
  · exact nonempty_indexPairSystem_of_classCopy _ 0 (nonempty_indexPairSystem_starTail)
      {0, 1, 2, 4} (by decide) (by decide) W hW σ ρ hrow
  · exact nonempty_indexPairSystem_of_classCopy _ 5 (nonempty_indexPairSystem_pentagon)
      {0, 1, 2, 3, 4} (by decide) (by decide) W hW σ ρ hrow
  · exact nonempty_indexPairSystem_of_classCopy _ 0 (nonempty_indexPairSystem_forkTail)
      {0, 1, 2, 4} (by decide) (by decide) W hW σ ρ hrow
  · exact nonempty_indexPairSystem_of_classCopy _ 2 (nonempty_indexPairSystem_bull)
      {0, 1, 2} (by decide) (by decide) W hW σ ρ hrow
  · exact nonempty_indexPairSystem_of_classCopy _ 0 (nonempty_indexPairSystem_triangleTail)
      {0, 1, 2} (by decide) (by decide) W hW σ ρ hrow
  · exact nonempty_indexPairSystem_of_classCopy _ 0 (nonempty_indexPairSystem_triangleCherry)
      {0, 1, 2} (by decide) (by decide) W hW σ ρ hrow

end RotaBinary
