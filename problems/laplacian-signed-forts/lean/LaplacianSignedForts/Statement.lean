import Mathlib

set_option autoImplicit false

/-!
# Leaders that control a weighted Laplacian for all positive weights

`G` is a finite simple graph and `w` gives every edge a positive weight. The weighted Laplacian is
`(L x) v = ∑_{u ~ v} w(uv) (x v - x u)`, and a set `S` of leaders enters the system `x' = L x + B u`
through the columns `e_s`, `s ∈ S`, of `B`.

The first statement asserts that `S` controls the Laplacians of all positive weights exactly when
no signed fort of `G` vanishes on `S`. A signed fort is a nonzero sign vector in which every zero
vertex either has only zero neighbours or has a neighbour of each sign.

The second statement compares the least number of such leaders with the zero forcing number. In the
layer graph with `k + 1 ≥ 2` layers of three vertices the first number is `3` and the second is
`k + 3`.
-/

namespace LaplacianSignedForts

open Matrix

universe u

section Control

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- `(A, B)` is controllable: the Kalman matrix `[B, A B, …, A ^ (n - 1) B]` has rank `n`. -/
def Controllable (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  (Matrix.of fun (i : n) (j : Fin (Fintype.card n) × m) => (A ^ (j.1 : ℕ) * B) i j.2).rank =
    Fintype.card n

end Control

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The weighted Laplacian of `G`: the matrix of `x ↦ (v ↦ ∑_{u ~ v} w(uv) (x v - x u))`. Only the
values of `w` on the edges of `G` enter. -/
noncomputable def weightedLaplacian (G : SimpleGraph V) (w : Sym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun v => ∑ u, if G.Adj v u then w s(v, u) else 0) -
    Matrix.of fun v u => if G.Adj v u then w s(v, u) else 0

/-- The input matrix of the leader set `S`: its columns are the unit vectors `e_s`, `s ∈ S`. -/
def leaderInput (S : Finset V) : Matrix V S ℝ :=
  Matrix.of fun v s => if v = s then 1 else 0

/-- The leaders in `S` control the weighted Laplacian of `G` for all positive edge weights. -/
def ControlsAllWeights (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ w : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < w e) →
    Controllable (weightedLaplacian G w) (leaderInput S)

omit [Fintype V] [DecidableEq V] in
/-- A signed fort of `G`: a nonzero vector of signs such that every vertex of sign zero either has
only neighbours of sign zero or has both a positive and a negative neighbour. -/
def IsSignedFort (G : SimpleGraph V) (σ : V → SignType) : Prop :=
  σ ≠ 0 ∧ ∀ v, σ v = 0 →
    (∀ u, G.Adj v u → σ u = 0) ∨ ((∃ u, G.Adj v u ∧ σ u = 1) ∧ ∃ u, G.Adj v u ∧ σ u = -1)

omit [Fintype V] [DecidableEq V] in
/-- The zero forcing process started from `Z`: the vertices of `Z` are black; a black vertex all of
whose neighbours except possibly `u` are black makes its neighbour `u` black. -/
inductive Forced (G : SimpleGraph V) (Z : Finset V) : V → Prop
  | start {v : V} : v ∈ Z → Forced G Z v
  | force {v u : V} : Forced G Z v → G.Adj v u →
      (∀ u', G.Adj v u' → u' ≠ u → Forced G Z u') → Forced G Z u

omit [Fintype V] [DecidableEq V] in
/-- `Z` is a zero forcing set of `G`: the process started from `Z` blackens every vertex. -/
def IsZeroForcing (G : SimpleGraph V) (Z : Finset V) : Prop := ∀ v, Forced G Z v

end Graphs

/-- The layer graph with the `k + 1` layers `{i} × Fin 3`: two vertices are adjacent when their
layers are equal or consecutive and their second coordinates differ. Each layer is a triangle, and
consecutive layers are joined by a complete bipartite graph minus a perfect matching. -/
def layerGraph (k : ℕ) : SimpleGraph (Fin (k + 1) × Fin 3) where
  Adj p q := p.2 ≠ q.2 ∧ (p.1 : ℕ) ≤ q.1 + 1 ∧ (q.1 : ℕ) ≤ p.1 + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For every finite simple graph and every set `S` of its vertices: the leaders in `S` control the
weighted Laplacian for all positive weights if and only if no signed fort vanishes on `S`. -/
def Statement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
    ControlsAllWeights G S ↔ ∀ σ : V → SignType, IsSignedFort G σ → ∃ s ∈ S, σ s ≠ 0

/-- For every `k ≥ 1` the layer graph is connected, the least number of leaders that control its
weighted Laplacian for all positive weights is `3`, and its zero forcing number is `k + 3`. -/
def GapStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (layerGraph k).Connected ∧
    IsLeast {m | ∃ S : Finset (Fin (k + 1) × Fin 3),
      S.card = m ∧ ControlsAllWeights (layerGraph k) S} 3 ∧
    IsLeast {m | ∃ Z : Finset (Fin (k + 1) × Fin 3),
      Z.card = m ∧ IsZeroForcing (layerGraph k) Z} (k + 3)

end LaplacianSignedForts
