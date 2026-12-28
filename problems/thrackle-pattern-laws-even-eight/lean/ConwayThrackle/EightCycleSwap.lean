import ConwayThrackle.EightHubSegment
import ConwayThrackle.GenRestrict

set_option autoImplicit false

/-!
# The swap of the two cycles of the figure-eight; the place chain along a B-cut

The figure-eight `C_m ∨ C_n` and `C_n ∨ C_m` are one graph: the map sending the edge `A_i` of
`eight n m` (its first cycle, of length `n`) to the edge `B_i` of `eight m n` and back
(`Sum.swap` on edges), the vertex `b_j` to `b_j`, the hub to the hub and the vertex `a_i`
(`i ≠ 0`) to `a_i` (the unused vertex to the unused vertex) commutes with tails and heads
(`swapEmb`). The pull-back of a pattern along it (`swapPat`) keeps (K2) (`condK2_comap`) and
carries the block law along the B-edges, `Block P xfc_S xfc_T`, to the block law along the edges
of the first cycle (`block_swapPat`). So every law proved along an A-cut holds along a B-cut:
the place chain along `B_x` (`placeChain_swap`), with the place bit read as "along `B_y` some
A-edge comes before `B_x`" (`omg_Pi_swapPat`, definitional).

Every size `m, n ≥ 3`; no parity and no sign pattern is assumed. No decide sites.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv)

variable {m n : ℕ}

/-- The vertex map of the swap of the cycles: the vertices of the first cycle of `eight n m` go
to those of `B`, the vertices `a_i` (`i ≠ 0`) of its second cycle to those of `A`, the unused
vertex to the unused vertex. -/
def swapV (hm : 0 < m) (hn : 0 < n) : Fin n ⊕ Fin m → Fin m ⊕ Fin n
  | .inl j => vB hm j
  | .inr i => if i.val = 0 then .inr ⟨0, hn⟩ else .inl i

theorem swapV_injective (hm : 0 < m) (hn : 0 < n) : Function.Injective (swapV hm hn) := by
  rintro (j | i) (j' | i') h
  · exact congrArg Sum.inl (vB_injective hm h)
  · simp only [swapV, vB] at h
    split_ifs at h with h1 h2 h2 <;> simp_all [Fin.ext_iff]
  · simp only [swapV, vB] at h
    split_ifs at h with h1 h2 h2 <;> simp_all [Fin.ext_iff]
  · simp only [swapV] at h
    split_ifs at h with h1 h2 h2 <;> simp_all [Fin.ext_iff]

/-- **The swap of the cycles** as an embedding (indeed an isomorphism) of figure-eights. -/
def swapEmb (hm : 3 ≤ m) (hn : 3 ≤ n) : DEmb (eight hn hm) (eight hm hn) where
  fv := swapV (by omega) (by omega)
  fe := Sum.swap
  fv_inj := swapV_injective _ _
  fe_inj := fun a b h => by simpa using congrArg Sum.swap h
  tl_map := by
    rintro (j | i)
    · rfl
    · change (Sum.inl i : Fin m ⊕ Fin n) = swapV _ _ (vB _ i)
      by_cases h : i.val = 0
      · simp only [vB, h, if_true, swapV]
        exact congrArg Sum.inl (Fin.ext h)
      · simp [vB, h, swapV]
  hd_map := by
    rintro (j | i)
    · rfl
    · change (Sum.inl (nxt i) : Fin m ⊕ Fin n) = swapV _ _ (vB _ (nxt i))
      by_cases h : (nxt i).val = 0
      · simp only [vB, h, if_true, swapV]
        exact congrArg Sum.inl (Fin.ext h)
      · simp [vB, h, swapV]

/-- The pattern seen from the other cycle: the pull-back along the swap of the cycles. -/
def swapPat {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) : Pattern (eight hn hm) :=
  (swapEmb hm hn).comap P

theorem swapPat_lt {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (e f g : Fin n ⊕ Fin m) : (swapPat P).lt e f g = P.lt e.swap f.swap g.swap := rfl

theorem swapPat_sgn {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (e f : Fin n ⊕ Fin m) : (swapPat P).sgn e f = P.sgn e.swap f.swap := rfl

/-- The place bit along a B-edge: along `B_y` some A-edge comes before `B_x`. -/
theorem omg_Pi_swapPat {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (y x : Fin n) :
    omg_Pi (swapPat P) y x = decide (∃ i : Fin m, P.lt (.inr y) (.inl i) (.inr x) = true) :=
  rfl

/-- (K2) is seen alike from both cycles. -/
theorem condK2_swapPat {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (hK : CondK2 P) :
    CondK2 (swapPat P) :=
  (swapEmb hm hn).condK2_comap P hK

/-- (K) is seen alike from both cycles. -/
theorem condK_swapPat {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (hK : CondK P) :
    CondK (swapPat P) :=
  (swapEmb hm hn).condK_comap P hK

/-- The block law along the B-edges is the block law along the first cycle of the swap. -/
theorem block_swapPat {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hB : Block P xfc_S xfc_T) : Block (swapPat P) xfc_T xfc_S := by
  rintro e f g k ⟨j, rfl⟩ ⟨i, rfl⟩ ⟨i', rfl⟩ ⟨j', rfl⟩ h1 h2
  exact hB (.inr j) (.inl i) (.inl i') (.inr j') ⟨j, rfl⟩ ⟨i, rfl⟩ ⟨i', rfl⟩ ⟨j', rfl⟩ h1 h2

/-- The leg ends seen from the other cycle are the images of the leg ends. -/
theorem legEnd_swapPat {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (r e : Fin n ⊕ Fin m) (z : Fin n ⊕ Fin m) :
    (swapEmb hm hn).mapEnd (legEnd (swapPat P) r e z) =
      legEnd P r.swap e.swap (swapV (by omega) (by omega) z) :=
  (swapEmb hm hn).map_legEnd P r e z

/-- **The place chain along a B-cut.** Cut `B_x` off the hub, a vertex `b_y` off the hub and
off the cut, hub A-edges `A_{t₀}`, `A_{t₁}`, on a pattern with (K2) whose A-crossings form one
block along every B-edge: the place chain of `placeChain` with the cycles exchanged. -/
theorem placeChain_swap (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_S xfc_T) (x : Fin n) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (y : Fin n) (hy0 : y.val ≠ 0) (hyx : y ≠ x) (hyx1 : y ≠ nxt x) (t₀ t₁ : Fin m)
    (h₀ : AtHub t₀) (h₁ : AtHub t₁) :
    (if ¬ (eight hn hm).Indep (.inl (prv y)) (.inl x) ∨
          omg_Pi (swapPat P) (prv y) x = false then
        chainCoef (swapPat P) x t₀ t₁ (prv y) else 0) +
        (if ¬ (eight hn hm).Indep (.inl y) (.inl x) ∨ omg_Pi (swapPat P) y x = true then
          chainCoef (swapPat P) x t₀ t₁ y else 0) =
      vtxArc (swapPat P) x y (legEnd (swapPat P) (.inl x) (.inr t₁) (.inl ⟨0, by omega⟩)) -
        vtxArc (swapPat P) x y (legEnd (swapPat P) (.inl x) (.inr t₀) (.inl ⟨0, by omega⟩)) :=
  placeChain hn hm (swapPat P) (condK2_swapPat P hK) (block_swapPat P hB) x hx0 hx1 y hy0 hyx
    hyx1 t₀ t₁ h₀ h₁

end ConwayThrackle.Gen.EightHub
