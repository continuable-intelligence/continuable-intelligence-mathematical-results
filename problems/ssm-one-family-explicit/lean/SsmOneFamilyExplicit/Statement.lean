import Mathlib

set_option autoImplicit false

/-!
# One family of composition tasks for all depths

The generalized `L`-layer state space model (SSM) with state dimension `d`, its finite precision
`p` and the `K`-function composition task, as in arXiv:2604.14501, and two statements: for the
explicit number `Kexp r` of functions the composition tasks on `[r]` need
`d² p ≥ (r - 1)² / (4 L²)` at every depth `L` and are solved at every depth with `d = 2 r` and one
bit; and `Kexp r ≤ 2 ^ ((r + 2) ^ (r + 5))`.

Elements of `[N]` are the numbers `0, …, N - 1`; times start at `1`, as in the stream encoding.
-/

namespace SsmOneFamilyExplicit

open Matrix

/-- A generalized SSM with `L` layers, state dimension `d` and layer width `m`, for one fixed
input length (so every component may depend on the length). Tokens are natural numbers. Layers
are `1, …, L`; the components at other layer indices are never used. No relation between the
components is required. -/
structure SSM (L d m : ℕ) where
  /-- The embedding `emb(x_t, t)`. -/
  emb : ℕ → ℕ → Fin m → ℝ
  /-- The fixed initial state `h_{ℓ,0}`. -/
  init : ℕ → Fin d → ℝ
  /-- The transition matrix of layer `ℓ` at time `t`, a function of the layer input. -/
  A : ℕ → ℕ → (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℝ
  /-- The input matrix of layer `ℓ` at time `t`, a function of the layer input. -/
  B : ℕ → ℕ → (Fin m → ℝ) → Matrix (Fin d) (Fin m) ℝ
  /-- The readout `out_{ℓ,t}`. -/
  out : ℕ → ℕ → (Fin d → ℝ) → (Fin m → ℝ) → Fin m → ℝ

namespace SSM

variable {L d m : ℕ} (S : SSM L d m)

/-- The states of layer `ℓ` on the sequence `u` of layer inputs:
`h_t = A_{ℓ,t} h_{t-1} + B_{ℓ,t} u_t`. -/
noncomputable def scan (ℓ : ℕ) (u : ℕ → Fin m → ℝ) : ℕ → Fin d → ℝ
  | 0 => S.init ℓ
  | t + 1 => S.A ℓ (t + 1) (u (t + 1)) *ᵥ scan ℓ u t + S.B ℓ (t + 1) (u (t + 1)) *ᵥ u (t + 1)

/-- The output `y_{ℓ,t}` of layer `ℓ` at time `t` on the token stream `x`; `y_{0,t}` is the
embedding of the token. -/
noncomputable def y (x : ℕ → ℕ) : ℕ → ℕ → Fin m → ℝ
  | 0, t => S.emb (x t) t
  | ℓ + 1, t => S.out (ℓ + 1) t (S.scan (ℓ + 1) (y x ℓ) t) (y x ℓ t)

/-- The state `h_{ℓ,t}` of layer `ℓ ≥ 1` at time `t` on the token stream `x`. -/
noncomputable def h (x : ℕ → ℕ) (ℓ t : ℕ) : Fin d → ℝ := S.scan ℓ (S.y x (ℓ - 1)) t

/-- The composed affine map `v ↦ M v + w` of layer `ℓ ≥ 1` over the times `s + 1, …, s + k` on the
token stream `x`, given as the pair `(M, w)`. -/
noncomputable def segment (x : ℕ → ℕ) (ℓ s : ℕ) : ℕ → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)
  | 0 => (1, 0)
  | k + 1 =>
    (S.A ℓ (s + k + 1) (S.y x (ℓ - 1) (s + k + 1)) * (segment x ℓ s k).1,
      S.A ℓ (s + k + 1) (S.y x (ℓ - 1) (s + k + 1)) *ᵥ (segment x ℓ s k).2 +
        S.B ℓ (s + k + 1) (S.y x (ℓ - 1) (s + k + 1)) *ᵥ S.y x (ℓ - 1) (s + k + 1))

end SSM

/-- A task: instances, the common length of their token streams, the stream of an instance (token
at time `t`, for `1 ≤ t ≤ length`) and the answer. -/
structure Task where
  /-- The instances. -/
  Instance : Type
  /-- The input length `n`. -/
  length : ℕ
  /-- The token at a time. -/
  stream : Instance → ℕ → ℕ
  /-- The required answer. -/
  answer : Instance → ℕ

/-- The network output at the final time determines the answer, on every instance. -/
def Solves {L d m : ℕ} (S : SSM L d m) (T : Task) : Prop :=
  ∃ dec : (Fin m → ℝ) → ℕ, ∀ I, dec (S.y (T.stream I) L T.length) = T.answer I

/-- Precision `p` of the interval summaries: some set of at most `2 ^ p` reals contains all
entries of the composed affine maps of all nonempty time intervals, for all layers and instances
(arithmetic is exact). With intervals of length one this covers the transition matrices and the
vectors `B_{ℓ,t} y_{ℓ-1,t}`. The lower bounds assume only this. -/
def HasPrecision {L d m : ℕ} (S : SSM L d m) (T : Task) (p : ℕ) : Prop :=
  ∃ V : Finset ℝ, V.card ≤ 2 ^ p ∧
    ∀ (I : T.Instance) (ℓ s k : ℕ), 1 ≤ ℓ → ℓ ≤ L → 1 ≤ k → s + k ≤ T.length →
      (∀ i j, (S.segment (T.stream I) ℓ s k).1 i j ∈ V) ∧
        ∀ i, (S.segment (T.stream I) ℓ s k).2 i ∈ V

/-- Full precision `p`: some set of at most `2 ^ p` reals contains the entries of all interval
summaries, and also all entries of the matrices `B`, all states and all layer outputs (embeddings
included) that occur on the instances. The constructions have this stronger property. -/
def HasFullPrecision {L d m : ℕ} (S : SSM L d m) (T : Task) (p : ℕ) : Prop :=
  ∃ V : Finset ℝ, V.card ≤ 2 ^ p ∧
    ∀ I : T.Instance,
      (∀ ℓ s k : ℕ, 1 ≤ ℓ → ℓ ≤ L → 1 ≤ k → s + k ≤ T.length →
        (∀ i j, (S.segment (T.stream I) ℓ s k).1 i j ∈ V) ∧
          ∀ i, (S.segment (T.stream I) ℓ s k).2 i ∈ V) ∧
      (∀ ℓ t : ℕ, 1 ≤ ℓ → ℓ ≤ L → 1 ≤ t → t ≤ T.length →
        (∀ i j, S.B ℓ t (S.y (T.stream I) (ℓ - 1) t) i j ∈ V) ∧
          ∀ i, S.h (T.stream I) ℓ t i ∈ V) ∧
      (∀ ℓ i, 1 ≤ ℓ → ℓ ≤ L → S.init ℓ i ∈ V) ∧
      ∀ ℓ t i, ℓ ≤ L → 1 ≤ t → t ≤ T.length → S.y (T.stream I) ℓ t i ∈ V

/-- The canonical blockwise stream: the token at time `1` is `a`, then the tables follow one
after another, each in the order of its `N` arguments. With `i` and `j` counted from `0`, the
entry `j` of table `i` is the token at time `2 + i N + j`. -/
def tableStream (N a : ℕ) (table : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  if t ≤ 1 then a else table ((t - 2) / N) ((t - 2) % N)

/-- The pointers `x_0 = a`, `x_{i+1} = f_i(x_i)`. -/
def pointer {N K : ℕ} (a : Fin N) (f : Fin K → Fin N → Fin N) : ℕ → Fin N
  | 0 => a
  | i + 1 => if hi : i < K then f ⟨i, hi⟩ (pointer a f i) else pointer a f i

/-- The `K`-function composition task on `[N]`: an element `a` and functions `f_0, …, f_{K-1}`,
the answer is `f_{K-1}(⋯ f_0(a) ⋯)`. -/
def composition (N K : ℕ) : Task where
  Instance := Fin N × (Fin K → Fin N → Fin N)
  length := 1 + K * N
  stream I := tableStream N I.1 fun i j =>
    if hij : i < K ∧ j < N then I.2 ⟨i, hij.1⟩ ⟨j, hij.2⟩ else 0
  answer I := pointer I.1 I.2 K

/-- The length of an interval that contains `n` chunks of equal rank, for defects up to `j`:
`chunkLength n (j + 1) = n (chunkLength n j + 1)`. -/
def chunkLength (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => n * (chunkLength n j + 1)

/-- The number of functions that defeats `L` layers on the alphabet `[r]`, for states of
dimension `D` (the affine states of `ℝ ^ (D - 1)`) and at most `Nc` interval summaries. One
layer is removed at a time: the alphabet shrinks by `D`, the remaining `L` layers need `K'`
letters, each letter is spelled by `4 (r - D) + 1` moves, each move by a block of `max 1 (Nc ^
(r r))` free positions. -/
def depthLength (D Nc : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | L + 1, r =>
    chunkLength (depthLength D Nc L (r - D) * ((4 * (r - D) + 1) * max 1 (Nc ^ (r * r))) + 1) D + 1

/-- The number of functions of the family on `[r]`: the largest `depthLength` over the depths
`L ≤ r`, dimensions `d ≤ r` and summary counts `2 ^ c`, `c ≤ r²`, plus one for the last table. -/
def Kexp (r : ℕ) : ℕ :=
  ((Finset.range (r + 1) ×ˢ Finset.range (r + 1) ×ˢ Finset.range (r ^ 2 + 1)).sup
    fun q => depthLength (q.2.1 + 1) (2 ^ q.2.2) q.1 r) + 1

/-- The family `T_r`, the composition of `Kexp r` functions on `[r]`, has both bounds at every
depth. (a) Every `L`-layer SSM of dimension `d` and precision `p` that solves `T_r` satisfies
`(r - 1)² ≤ 4 L² d² p`. (b) For every `L` some `L`-layer SSM of dimension `2 r` and full precision
`1` solves `T_r`, so `d² p = 4 r²` and `d p = 2 r`. (For `r = 0` the subtraction is truncated and
(a) says nothing.) -/
def ExplicitStatement : Prop :=
  (∀ (r L d m p : ℕ) (S : SSM L d m), 1 ≤ L → 1 ≤ d → 1 ≤ p →
    Solves S (composition r (Kexp r)) → HasPrecision S (composition r (Kexp r)) p →
      (r - 1) ^ 2 ≤ 4 * L ^ 2 * d ^ 2 * p) ∧
  ∀ L r : ℕ, 1 ≤ L → 1 ≤ r → ∃ (m : ℕ) (S : SSM L (2 * r) m),
    Solves S (composition r (Kexp r)) ∧ HasFullPrecision S (composition r (Kexp r)) 1

/-- A closed upper bound for the number of functions. -/
def BoundStatement : Prop := ∀ r : ℕ, Kexp r ≤ 2 ^ ((r + 2) ^ (r + 5))

end SsmOneFamilyExplicit
