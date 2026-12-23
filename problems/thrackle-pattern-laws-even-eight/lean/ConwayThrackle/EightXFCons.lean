import ConwayThrackle.GenCondT
import ConwayThrackle.GenBlock
import ConwayThrackle.GenEight

set_option autoImplicit false

/-!
# The figure-eight question: the block exclusion at the touching rotation, the block property, the hub parity, EightQuestion

Setting: the figure-eight `Glue.eight hm hn` (the cycle `A` = the `inl` edges, the cycle `B` = the
`inr` edges, hub `a₀ = b₀`), `S` the edges of `B`, `T` the edges of `A`, the family `F = {(p, q) : 3
≤ p, 3 ≤ q, 9 ≤ p + q}` with `m = 2p`, `n = 2q`. The hub bits are `β₁ = rot(h; A_{m-1}, B_{n-1},
A₀)` and `β₂ = rot(h; A_{m-1}, B₀, A₀)`; `ρ₀` is `β₁ = false ∧ β₂ = false` (the form of
`Glue.glue_rot_rho0`).

* `xfc_CPLC` : the block exclusion at the touching rotation with the hypothesis `CondK` (the stronger form of the block exclusion at the touching rotation, with `CondK2`, (c) and the span of the
  cross per-vertex family, implies it: all three are consequences of `CondK`).
* `xfc_BLK` : a (K)-pattern on an F-eight with `ρ₀` is a block table.
* `xfc_MIR` : no (K)-pattern on an F-eight has both hub bits `true`.
* `xfc_O10F`: the touching exclusion on F, read on `Glue.eight`; `xfc_O10F_iff`: `xfc_O10F ↔
  xfc_CPLC ∧ xfc_BLK`.
* `xfc_hub_par` (a law): on every `Glue.eight (2p) (2q)` a (K)-pattern has `β₁ = β₂`
  (`figureEight_law'`, `(2p)(2q) - 4` even).
* `xfc_eightQuestion_of_cplC` : `xfc_CPLC → xfc_BLK → xfc_MIR → EightQuestion p q` on F.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv prv_val)
open ConwayThrackle.Glue (eight vB)

/-- The family `F` of the figure-eight question: `3 ≤ p`, `3 ≤ q`, `9 ≤ p + q`. -/
def xfc_F (p q : ℕ) : Prop := 3 ≤ p ∧ 3 ≤ q ∧ 9 ≤ p + q

section Eight

variable {m n : ℕ}

/-- The cycle `A` of the eight, directed. -/
def xfc_cA (hm : 3 ≤ m) (hn : 3 ≤ n) : GCycle (eight hm hn) m where
  v x := .inl x
  a x := .inl x
  v_inj := Sum.inl_injective
  a_ends _ := Or.inl ⟨rfl, rfl⟩

/-- The cycle `B` of the eight, directed, `b₀` the hub. -/
def xfc_cB (hm : 3 ≤ m) (hn : 3 ≤ n) : GCycle (eight hm hn) n where
  v t := vB (by omega) t
  a t := .inr t
  v_inj := Glue.vB_injective _
  a_ends _ := Or.inl ⟨rfl, rfl⟩

/-- The edges of `B`. -/
def xfc_S : Fin m ⊕ Fin n → Prop := fun e => ∃ t, e = .inr t

/-- The edges of `A`. -/
def xfc_T : Fin m ⊕ Fin n → Prop := fun e => ∃ i, e = .inl i

/-- The hub bit `β₁ = rot(h; A_{m-1}, B_{n-1}, A₀)`. -/
def xfc_b1 (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) : Bool :=
  P.rot (.inl ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩) (.inr ⟨n - 1, by omega⟩)
    (.inl ⟨0, by omega⟩)

/-- The hub bit `β₂ = rot(h; A_{m-1}, B₀, A₀)`. -/
def xfc_b2 (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) : Bool :=
  P.rot (.inl ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩) (.inr ⟨0, by omega⟩)
    (.inl ⟨0, by omega⟩)

/-- The touching rotation `ρ₀` at the hub: neither hub edge of `B` lies on the arc of the
rotation from `A_{m-1}` to `A₀`. -/
def xfc_rho0 (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) : Prop :=
  xfc_b1 hm hn P = false ∧ xfc_b2 hm hn P = false

/-- **The hub parity on an even-even eight.** For every (K)-pattern on `Glue.eight (2p) (2q)` the two
 hub bits agree: either `ρ₀` or both hub edges of `B` on the arc (the figure-eight law, `(2p)(2q) -
 4` even). -/
theorem xfc_hub_par {p q : ℕ} (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q) (P : Pattern (eight hp hq))
    (hK : CondK P) : xfc_b1 hp hq P = xfc_b2 hp hq P := by
  have hhub : (xfc_cA hp hq).v ⟨0, by omega⟩ = (xfc_cB hp hq).v ⟨0, by omega⟩ := by
    simp [xfc_cA, xfc_cB, vB]
  have hCD : ∀ k t, (xfc_cA hp hq).v k = (xfc_cB hp hq).v t →
      k = ⟨0, by omega⟩ ∧ t = ⟨0, by omega⟩ := by
    intro k t h
    have h' := (Glue.inl_eq_vB (by omega) k t).mp h
    exact ⟨Fin.ext h'.1, Fin.ext h'.2⟩
  have key := figureEight_law' P hK hp hq (xfc_cA hp hq) (xfc_cB hp hq) ⟨0, by omega⟩
    ⟨0, by omega⟩ hhub hCD
  have h4 : 2 * p * (2 * q) - 4 = 2 * (2 * (p * q) - 2) := by
    have e : 2 * p * (2 * q) = 4 * (p * q) := by ring
    rw [e]
    omega
  have hev : ((2 * p * (2 * q) - 4 : ℕ) : ZMod 2) = 0 := by
    rw [h4, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hA : prv (⟨0, by omega⟩ : Fin (2 * p)) = ⟨2 * p - 1, by omega⟩ :=
    Fin.ext (by simp [prv_val])
  have hB : prv (⟨0, by omega⟩ : Fin (2 * q)) = ⟨2 * q - 1, by omega⟩ :=
    Fin.ext (by simp [prv_val])
  rw [hev, zero_add, hA, hB] at key
  by_contra hne
  revert key
  change RankParity.ind (xfc_b1 hp hq P ≠ xfc_b2 hp hq P) = 0 → False
  rw [RankParity.ind_pos hne]
  exact one_ne_zero

end Eight

/-- **The block exclusion at the touching rotation**: no (K)-pattern on an F-eight with `ρ₀` is a block
 table. -/
def xfc_CPLC : Prop :=
  ∀ (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q), xfc_F p q →
    ∀ P : Pattern (eight hp hq), CondK P → BlockTable P xfc_S xfc_T → xfc_rho0 hp hq P → False

/-- **The block property**: every (K)-pattern on an F-eight with `ρ₀` is a block table (`S` the edges
 of `B`, `T` the edges of `A`). -/
def xfc_BLK : Prop :=
  ∀ (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q), xfc_F p q →
    ∀ P : Pattern (eight hp hq), CondK P → xfc_rho0 hp hq P → BlockTable P xfc_S xfc_T

/-- **The mirror exclusion**: no (K)-pattern on an F-eight has both hub edges of `B` on the arc of the
 rotation from `A_{m-1}` to `A₀`. -/
def xfc_MIR : Prop :=
  ∀ (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q), xfc_F p q →
    ∀ P : Pattern (eight hp hq), CondK P → xfc_b1 hp hq P = true → xfc_b2 hp hq P = true →
      False

/-- **The touching exclusion on F**, read on `Glue.eight`: no (K)-pattern on an F-eight with `ρ₀`. -/
def xfc_O10F : Prop :=
  ∀ (p q : ℕ) (hp : 3 ≤ 2 * p) (hq : 3 ≤ 2 * q), xfc_F p q →
    ∀ P : Pattern (eight hp hq), CondK P → xfc_rho0 hp hq P → False

/-- **The joint law**: `xfc_O10F ↔ xfc_CPLC ∧ xfc_BLK`. Both follow from `xfc_O10F` because their
 hypotheses then never hold; the converse is the chain. -/
theorem xfc_O10F_iff : xfc_O10F ↔ xfc_CPLC ∧ xfc_BLK := by
  constructor
  · intro h
    exact ⟨fun p q hp hq hF P hK _ hρ => h p q hp hq hF P hK hρ,
      fun p q hp hq hF P hK hρ => (h p q hp hq hF P hK hρ).elim⟩
  · rintro ⟨hC, hB⟩ p q hp hq hF P hK hρ
    exact hC p q hp hq hF P hK (hB p q hp hq hF P hK hρ) hρ

/-- **The consumer half of the figure-eight question.** the block exclusion at the touching rotation,
 the block property and the mirror exclusion give `EightQuestion p q` for every `(p, q) ∈ F`. -/
theorem xfc_eightQuestion_of_cplC (hC : xfc_CPLC) (hB : xfc_BLK) (hM : xfc_MIR) :
    ∀ (p q : ℕ) (h1 : 3 ≤ p) (h2 : 3 ≤ q), 9 ≤ p + q →
      EightQuestion p q (by omega) (by omega) := by
  intro p q h1 h2 h3
  apply eightQuestion_of_noK
  rintro ⟨P, hK⟩
  have hF : xfc_F p q := ⟨h1, h2, h3⟩
  have hpar := xfc_hub_par (by omega) (by omega) P hK
  cases hb : xfc_b1 (by omega) (by omega) P
  · have hb2 : xfc_b2 (by omega) (by omega) P = false := by rw [← hpar]; exact hb
    exact (xfc_O10F_iff.mpr ⟨hC, hB⟩) p q _ _ hF P hK ⟨hb, hb2⟩
  · have hb2 : xfc_b2 (by omega) (by omega) P = true := by rw [← hpar]; exact hb
    exact hM p q _ _ hF P hK hb hb2

end ConwayThrackle.Gen
