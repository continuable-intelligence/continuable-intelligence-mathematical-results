import CayleyPGroupTimesTwo.Parity
import CayleyPGroupTimesTwo.Sanity
import BurnsideBasis.Frattini

set_option autoImplicit false

/-!
# Witte's theorem through the cyclic-layer lemma

Source (read, credited): F. Maghsoudi, D. Marušič, B. Miraftab, arXiv:2611.13415v1, Lemma 2.4
("Let A be a finite p-group, m ≥ 1, and ∅ ≠ S_i ⊆ A for i ∈ Z_m. The digraph
D = D(A; m; S_0, ..., S_{m-1}) has a directed hamiltonian cycle whenever it is strongly
connected") and Corollary 2.6 (Witte, J. Combin. Theory Ser. B 40 (1986): "Every strongly
connected Cayley digraph of a non-trivial finite p-group has a directed hamiltonian cycle").
The proof below is ours, in word form; it follows the source's induction on `|A|` for all `m`
at once and replaces its minimal generating set of `A/Φ(A)` by an extremal choice of the
homomorphism onto `C_p`.

Word form. The layered digraph `D(A; m; S)` has vertices `A × ℤ_m` and arcs
`(x, i) → (x s, i + 1)`, `s ∈ S_i`; the layer sets are an `m`-periodic family `S : ℕ → Set A`.

* `LayerReach S m g`: `(g, 0)` is reachable from `(1, 0)` (a word `w`, `w j ∈ S j`, with
  `walkProd w (k m) = g`); in a finite group these `g` form a subgroup (`reachSubgroup`).
* `IsLayerHamWord S m L s`: a directed Hamiltonian cycle through `(1, 0)` of length `L = m |A|`.
* `exists_layer_hom` (choice step): an `m`-periodic choice `a j ∈ S j` and
  `φ : A →* Multiplicative (ZMod p)` with `φ (a_0 ⋯ a_{m-1}) ≠ 1` such that the restricted layers
  `S'_j = {s ∈ S_j : φ s = φ (a_j)}` still reach every vertex of layer `0` (Burnside basis
  theorem through `BurnsideBasis.exists_hom_ker_eq`; `φ` maximizes the number of kept labels).
* `layer_hamiltonian` (cyclic-layer lemma, W3 + W): the unfolding
  `Ψ(n, j) = (n r_j, j mod m)`, `T_j = r_j S'_j r_{j+1}⁻¹ ⊆ ker φ`, `r_j = a_0 ⋯ a_{(j mod mp)-1}`,
  identifies `D(ker φ; m p; T)` with `D(A; m; S')`; induction on `|A|`.
* `main_pgroup` (W4, `m = 1`, `S_0 = T ∪ T⁻¹`): `PGroupStatement`.

Every statement is uniform in `p`, `A`, `m` and `S`; no group, set or word is inspected case by
case.
-/

namespace CayleyPGroupTimesTwo

open Subgroup

/-! ### Words: images, products, concatenation, conjugation -/

/-- A monoid homomorphism maps prefix products to prefix products. -/
theorem map_walkProd {M N : Type} [Monoid M] [Monoid N] (f : M →* N) (s : ℕ → M) (i : ℕ) :
    f (walkProd s i) = walkProd (fun j => f (s j)) i := by
  induction i with
  | zero => simp
  | succ i ih => rw [walkProd_succ, map_mul, ih, walkProd_succ]

/-- In a commutative monoid a prefix product is a finite product. -/
theorem walkProd_eq_prod {M : Type} [CommMonoid M] (s : ℕ → M) (i : ℕ) :
    walkProd s i = ∏ j ∈ Finset.range i, s j := by
  induction i with
  | zero => simp
  | succ i ih => rw [walkProd_succ, ih, Finset.prod_range_succ]

/-- Prefix products of a concatenation. -/
theorem walkProd_append {M : Type} [Monoid M] (u v w : ℕ → M) (L : ℕ)
    (hlo : ∀ j, j < L → w j = u j) (hhi : ∀ j, w (L + j) = v j) (n : ℕ) :
    walkProd w (L + n) = walkProd u L * walkProd v n := by
  have hpre : walkProd w L = walkProd u L := walkProd_congr hlo
  induction n with
  | zero => simp [hpre]
  | succ n ih => rw [← add_assoc, walkProd_succ, ih, hhi, walkProd_succ, mul_assoc]

/-- Prefix products of a conjugated word telescope. -/
theorem walkProd_conj {M : Type} [Group M] (r w : ℕ → M) (i : ℕ) :
    walkProd (fun j => r j * w j * (r (j + 1))⁻¹) i = r 0 * walkProd w i * (r i)⁻¹ := by
  induction i with
  | zero => simp
  | succ i ih => rw [walkProd_succ, ih, walkProd_succ]; group

/-- Prefix products of an inversely conjugated word telescope. -/
theorem walkProd_conj_inv {M : Type} [Group M] (r w : ℕ → M) (i : ℕ) :
    walkProd (fun j => (r j)⁻¹ * w j * r (j + 1)) i = (r 0)⁻¹ * walkProd w i * r i := by
  induction i with
  | zero => simp
  | succ i ih => rw [walkProd_succ, ih, walkProd_succ]; group

/-- A periodic sequence is determined by residues. -/
theorem periodic_mod {M : Type} (s : ℕ → M) (m : ℕ) (hper : ∀ i, s (i + m) = s i) (j : ℕ) :
    s (j % m) = s j := by
  conv_rhs => rw [← Nat.mod_add_div' j m]
  exact (periodic_add_mul s m hper _ _).symm

/-- Changing an `m`-periodic word at the residue `i` changes the image of one trip under a
homomorphism to a commutative group by the quotient of the two labels. -/
theorem map_walkProd_update {A C : Type} [Monoid A] [CommMonoid C] (ψ : A →* C) (a : ℕ → A)
    {m i : ℕ} (hi : i < m) (s : A) :
    ψ (walkProd (fun j => if j % m = i then s else a j) m) * ψ (a i) =
      ψ (walkProd a m) * ψ s := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.2 hi
  rw [map_walkProd, map_walkProd, walkProd_eq_prod, walkProd_eq_prod,
    ← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have hE : ∏ j ∈ (Finset.range m).erase i, ψ (if j % m = i then s else a j) =
      ∏ j ∈ (Finset.range m).erase i, ψ (a j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_erase.1 hj
    rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hj'.2), if_neg hj'.1]
  rw [hE, Nat.mod_eq_of_lt hi, if_pos rfl]
  simp only [mul_comm, mul_left_comm]

/-! ### Layered digraphs `D(A; m; S_0, ..., S_{m-1})` in word form -/

/-- `g` is the product of a word of whole trips through the `m` layers: there are `k` and a
word `w` with `w j ∈ S j` whose prefix product of length `k m` is `g` (the vertex `(g, 0)` is
reachable from `(1, 0)`). -/
def LayerReach {A : Type} [Group A] (S : ℕ → Set A) (m : ℕ) (g : A) : Prop :=
  ∃ k : ℕ, ∃ w : ℕ → A, (∀ j, w j ∈ S j) ∧ walkProd w (k * m) = g

theorem layerReach_one {A : Type} [Group A] {S : ℕ → Set A} (m : ℕ)
    (hne : ∀ j, (S j).Nonempty) : LayerReach S m 1 :=
  ⟨0, fun j => (hne j).some, fun j => (hne j).some_mem, by simp⟩

theorem layerReach_mul {A : Type} [Group A] {S : ℕ → Set A} {m : ℕ}
    (hS : ∀ j, S (j + m) = S j) {g h : A} (hg : LayerReach S m g) (hh : LayerReach S m h) :
    LayerReach S m (g * h) := by
  obtain ⟨k1, u, hu, rfl⟩ := hg
  obtain ⟨k2, v, hv, rfl⟩ := hh
  refine ⟨k1 + k2, fun j => if j < k1 * m then u j else v (j - k1 * m), ?_, ?_⟩
  · intro j
    dsimp only
    by_cases hj : j < k1 * m
    · rw [if_pos hj]
      exact hu j
    · rw [if_neg hj]
      have h1 := hv (j - k1 * m)
      rwa [← periodic_add_mul S m hS (j - k1 * m) k1, Nat.sub_add_cancel (by omega)] at h1
  · rw [add_mul]
    refine walkProd_append u v _ (k1 * m) (fun j hj => if_pos hj) (fun j => ?_) _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem layerReach_inv {A : Type} [Group A] [Finite A] {S : ℕ → Set A} {m : ℕ}
    (hS : ∀ j, S (j + m) = S j) (hne : ∀ j, (S j).Nonempty) {g : A}
    (hg : LayerReach S m g) : LayerReach S m g⁻¹ := by
  have hpow : ∀ n : ℕ, LayerReach S m (g ^ n) := by
    intro n
    induction n with
    | zero => simpa using layerReach_one m hne
    | succ n ih => rw [pow_succ]; exact layerReach_mul hS ih hg
  have h1 : g ^ (orderOf g - 1) * g = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact hpow _

/-- In a finite group the vertices `(g, 0)` reachable from `(1, 0)` form a subgroup. -/
def reachSubgroup {A : Type} [Group A] [Finite A] (S : ℕ → Set A) (m : ℕ)
    (hS : ∀ j, S (j + m) = S j) (hne : ∀ j, (S j).Nonempty) : Subgroup A where
  carrier := {g | LayerReach S m g}
  mul_mem' := fun ha hb => layerReach_mul hS ha hb
  one_mem' := layerReach_one m hne
  inv_mem' := fun ha => layerReach_inv hS hne ha

/-- If every vertex of layer `0` is reachable, a homomorphism to a commutative group that is
trivial on the trip product of `a` and constant on each layer set is trivial. -/
theorem eq_one_of_layer_const {A C : Type} [Group A] [CommGroup C] {S : ℕ → Set A} {m : ℕ}
    (hS : ∀ j, S (j + m) = S j) {a : ℕ → A} (ha : ∀ j, a (j + m) = a j)
    (hR : ∀ g, LayerReach S m g) (ψ : A →* C) (hb : ψ (walkProd a m) = 1)
    (hD : ∀ j, j < m → ∀ s ∈ S j, ψ s = ψ (a j)) (hm : 0 < m) : ψ = 1 := by
  ext g
  obtain ⟨k, w, hw, rfl⟩ := hR g
  have hwa : ∀ j, ψ (w j) = ψ (a j) := by
    intro j
    have h1 := hw j
    rw [← periodic_mod S m hS j] at h1
    rw [hD _ (Nat.mod_lt _ hm) _ h1, periodic_mod a m ha]
  rw [map_walkProd, walkProd_congr (fun j _ => hwa j), ← map_walkProd,
    ← add_zero (k * m), walkProd_mul_add a m ha, map_mul, map_pow, hb, one_pow, walkProd_zero,
    map_one, one_mul, MonoidHom.one_apply]

/-! ### The choice of a homomorphism onto `C_p` (Burnside basis step) -/

/-- The scaled character `x ↦ u · ψ x` of `Multiplicative (ZMod p)`-valued homomorphisms. -/
def scaleHom {A : Type} [Group A] {p : ℕ} (u : ZMod p) (ψ : A →* Multiplicative (ZMod p)) :
    A →* Multiplicative (ZMod p) :=
  (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft u)).comp ψ

theorem scaleHom_apply {A : Type} [Group A] {p : ℕ} (u : ZMod p)
    (ψ : A →* Multiplicative (ZMod p)) (x : A) :
    scaleHom u ψ x = Multiplicative.ofAdd (u * (ψ x).toAdd) := rfl

/-- A nontrivial finite `p`-group has a nontrivial homomorphism onto `Multiplicative (ZMod p)`. -/
theorem exists_hom_ne_one {p : ℕ} [Fact p.Prime] {A : Type} [Group A] [Finite A]
    [Nontrivial A] (hA : IsPGroup p A) : ∃ ψ : A →* Multiplicative (ZMod p), ψ ≠ 1 := by
  have : Finite (Subgroup A) :=
    Finite.of_injective (fun K : Subgroup A => (K : Set A)) SetLike.coe_injective
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup A)).resolve_left bot_ne_top
  obtain ⟨ψ, -, hk⟩ := BurnsideBasis.exists_hom_ker_eq hA hM
  refine ⟨ψ, fun h => hM.1 ?_⟩
  rw [← hk, h]
  exact MonoidHom.ker_one

/-- **Choice step of the cyclic-layer lemma** (MMM arXiv:2611.13415v1, proof of Lemma 2.4, the
homomorphism `φ` and the representatives `a_i`). For a nontrivial finite `p`-group `A`, an
`m`-periodic family of nonempty layer sets `S j` such that every vertex of layer `0` is reachable
from `(1, 0)`, there are an `m`-periodic choice `a j ∈ S j` and a homomorphism
`φ : A →* Multiplicative (ZMod p)` with `φ (a_0 ⋯ a_{m-1}) ≠ 1` such that every homomorphism `ψ`
that kills `a_0 ⋯ a_{m-1}` and is constant on each restricted layer
`{s ∈ S j : φ s = φ (a j)}` is trivial. The extremal choice maximizes the number of labels kept
by the restriction; no candidate is tried. -/
theorem exists_layer_hom {p : ℕ} [Fact p.Prime] {A : Type} [Group A] [Finite A] [Nontrivial A]
    (hA : IsPGroup p A) {m : ℕ} (hm : 0 < m) {S : ℕ → Set A} (hS : ∀ j, S (j + m) = S j)
    (hne : ∀ j, (S j).Nonempty) (hR : ∀ g, LayerReach S m g) :
    ∃ a : ℕ → A, (∀ j, a (j + m) = a j) ∧ (∀ j, a j ∈ S j) ∧
      ∃ φ : A →* Multiplicative (ZMod p), φ (walkProd a m) ≠ 1 ∧
        ∀ ψ : A →* Multiplicative (ZMod p), ψ (walkProd a m) = 1 →
          (∀ j, j < m → ∀ s ∈ S j, φ s = φ (a j) → ψ s = ψ (a j)) → ψ = 1 := by
  -- an initial periodic choice
  let a0 : ℕ → A := fun j => (hne (j % m)).some
  have ha0 : ∀ j, a0 (j + m) = a0 j := fun j => by simp only [a0, Nat.add_mod_right]
  have ha0S : ∀ j, a0 j ∈ S j := fun j => by
    rw [← periodic_mod S m hS j]
    exact (hne (j % m)).some_mem
  obtain ⟨ψ0, hψ0⟩ := exists_hom_ne_one hA
  -- a periodic choice whose trip product is not killed by `ψ0`
  obtain ⟨a, ha, haS, hψa⟩ : ∃ a : ℕ → A, (∀ j, a (j + m) = a j) ∧ (∀ j, a j ∈ S j) ∧
      ψ0 (walkProd a m) ≠ 1 := by
    by_cases h0 : ψ0 (walkProd a0 m) = 1
    · have hex : ∃ i, i < m ∧ ∃ s ∈ S i, ψ0 s ≠ ψ0 (a0 i) := by
        by_contra hc
        push Not at hc
        exact hψ0 (eq_one_of_layer_const hS ha0 hR ψ0 h0 hc hm)
      obtain ⟨i, hi, s, hsS, hs⟩ := hex
      refine ⟨fun j => if j % m = i then s else a0 j, fun j => ?_, fun j => ?_, ?_⟩
      · simp only [Nat.add_mod_right, ha0]
      · dsimp only
        split_ifs with hj
        · rw [← periodic_mod S m hS j, hj]
          exact hsS
        · exact ha0S j
      · intro h1
        have h2 := map_walkProd_update ψ0 a0 hi s
        rw [h1, h0, one_mul, one_mul] at h2
        exact hs h2.symm
    · exact ⟨a0, ha0, ha0S, h0⟩
  refine ⟨a, ha, haS, ?_⟩
  -- the extremal homomorphism
  let kept : (A →* Multiplicative (ZMod p)) → Set (Fin m × A) :=
    fun φ => {x | x.2 ∈ S x.1 ∧ φ x.2 = φ (a x.1)}
  have hfin : Finite (A →* Multiplicative (ZMod p)) :=
    Finite.of_injective (fun φ : A →* Multiplicative (ZMod p) => (φ : A → _))
      DFunLike.coe_injective
  obtain ⟨φ, hφ, hmax⟩ := Set.exists_max_image
    {φ : A →* Multiplicative (ZMod p) | φ (walkProd a m) ≠ 1} (fun φ => (kept φ).ncard)
    (Set.toFinite _) ⟨ψ0, hψa⟩
  refine ⟨φ, hφ, fun ψ hψb hψD => ?_⟩
  by_contra hψ
  have hex : ∃ i, i < m ∧ ∃ s ∈ S i, ψ s ≠ ψ (a i) := by
    by_contra hc
    push Not at hc
    exact hψ (eq_one_of_layer_const hS ha hR ψ hψb hc hm)
  obtain ⟨i, hi, s, hsS, hs⟩ := hex
  have hφs : φ s ≠ φ (a i) := fun h => hs (hψD i hi s hsS h)
  have hden : (ψ s).toAdd - (ψ (a i)).toAdd ≠ 0 :=
    sub_ne_zero.2 fun h => hs (Multiplicative.toAdd.injective h)
  set u : ZMod p := ((φ (a i)).toAdd - (φ s).toAdd) / ((ψ s).toAdd - (ψ (a i)).toAdd)
    with hudef
  have hu : u * ((ψ s).toAdd - (ψ (a i)).toAdd) = (φ (a i)).toAdd - (φ s).toAdd := by
    rw [hudef, div_mul_cancel₀ _ hden]
  set φ' : A →* Multiplicative (ZMod p) := φ * scaleHom u ψ with hφ'
  have hφ'apply : ∀ x, φ' x = φ x * Multiplicative.ofAdd (u * (ψ x).toAdd) := fun x => rfl
  have hφ'b : φ' (walkProd a m) ≠ 1 := by
    rw [hφ'apply, hψb, toAdd_one, mul_zero, ofAdd_zero, mul_one]
    exact hφ
  have hle : kept φ ⊆ kept φ' := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rw [hφ'apply, hφ'apply, hx.2, hψD x.1 x.1.2 x.2 hx.1 hx.2]
  have hnew : ((⟨i, hi⟩, s) : Fin m × A) ∈ kept φ' := by
    refine ⟨hsS, ?_⟩
    change φ' s = φ' (a i)
    rw [hφ'apply, hφ'apply]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    linear_combination hu
  have hsub : kept φ ⊂ kept φ' :=
    (Set.ssubset_iff_of_subset hle).2 ⟨_, hnew, fun h => hφs h.2⟩
  have h1 := hmax φ' hφ'b
  have h2 := Set.ncard_lt_ncard hsub (Set.toFinite _)
  exact absurd h1 (not_le.2 h2)

/-! ### The cyclic-layer lemma -/

/-- A Hamiltonian word of the layered digraph `D(A; m; S)` of length `L`, read from `(1, 0)`:
labels `s j ∈ S j`, the walk closes (`walkProd s L = 1`), and the vertices
`(walkProd s i, i mod m)`, `i < L`, are pairwise distinct. -/
def IsLayerHamWord {A : Type} [Group A] (S : ℕ → Set A) (m L : ℕ) (s : ℕ → A) : Prop :=
  (∀ j, s j ∈ S j) ∧ walkProd s L = 1 ∧
    ∀ i j, i < L → j < L → i % m = j % m → walkProd s i = walkProd s j → i = j

/-- Coercion of prefix products out of a subgroup. -/
theorem coe_walkProd {A : Type} [Group A] {K : Subgroup A} (t : ℕ → K) (i : ℕ) :
    ((walkProd t i : K) : A) = walkProd (fun j => (t j : A)) i :=
  map_walkProd K.subtype t i

/-- The cyclic-layer lemma by induction on `|A|`, for all `m` at once. -/
theorem layer_hamiltonian_aux {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ∀ (A : Type) [Group A] [Finite A], Nat.card A = n → IsPGroup p A →
      ∀ m : ℕ, 0 < m → ∀ S : ℕ → Set A, (∀ j, S (j + m) = S j) → (∀ j, (S j).Nonempty) →
        (∀ g, LayerReach S m g) → ∃ s, IsLayerHamWord S m (m * Nat.card A) s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ hcard hA m hm S hS hne hR
  by_cases h1 : Nat.card A = 1
  · have hsub : Subsingleton A := (Nat.card_eq_one_iff_unique.1 h1).1
    refine ⟨fun j => (hne j).some, fun j => (hne j).some_mem, Subsingleton.elim _ _, ?_⟩
    intro i j hi hj hij _
    rw [h1, mul_one] at hi hj
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
  have hnt : Nontrivial A := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    have := Nat.card_pos (α := A)
    omega
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨a, ha, haS, φ, hφb, hφ⟩ := exists_layer_hom hA hm hS hne hR
  -- restricted layers `S' j = {s ∈ S j : φ s = φ (a j)}`
  let S' : ℕ → Set A := fun j => {x | x ∈ S j ∧ φ x = φ (a j)}
  have hS' : ∀ j, S' (j + m) = S' j := fun j => by simp only [S', hS, ha]
  have haS' : ∀ j, a j ∈ S' j := fun j => ⟨haS j, rfl⟩
  have hne' : ∀ j, (S' j).Nonempty := fun j => ⟨a j, haS' j⟩
  -- every vertex of layer `0` is reachable in the restricted digraph
  have hR' : ∀ g, LayerReach S' m g := by
    have : Finite (Subgroup A) :=
      Finite.of_injective (fun K : Subgroup A => (K : Set A)) SetLike.coe_injective
    suffices htop : reachSubgroup S' m hS' hne' = ⊤ by
      intro g
      have hg : g ∈ reachSubgroup S' m hS' hne' := htop ▸ mem_top g
      exact hg
    by_contra hnt'
    obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hnt'
    obtain ⟨ψ, -, hk⟩ := BurnsideBasis.exists_hom_ker_eq hA hM
    have hkill : ∀ g, LayerReach S' m g → ψ g = 1 := fun g hg => by
      rw [← MonoidHom.mem_ker, hk]
      exact hle hg
    have hb : ψ (walkProd a m) = 1 := hkill _ ⟨1, a, haS', by rw [one_mul]⟩
    have hψ1 : ψ = 1 := by
      refine hφ ψ hb fun j hj s hsS hφs => ?_
      have hwS : ∀ l, (fun l => if l % m = j then s else a l) l ∈ S' l := by
        intro l
        dsimp only
        split_ifs with hl
        · rw [← periodic_mod S' m hS' l, hl]
          exact ⟨hsS, hφs⟩
        · exact haS' l
      have hw := hkill _ ⟨1, _, hwS, rfl⟩
      have h2 := map_walkProd_update ψ a hj s
      rw [one_mul] at hw
      rw [hw, hb, one_mul, one_mul] at h2
      exact h2.symm
    apply hM.1
    rw [← hk, hψ1]
    exact MonoidHom.ker_one
  -- `ζ = φ (a_0 ⋯ a_{m-1})` has order `p`, and `|A| = p |ker φ|`
  have hC : Nat.card (Multiplicative (ZMod p)) = p := by simp
  have hζp : orderOf (φ (walkProd a m)) = p :=
    orderOf_eq_prime (by
      have h1 := pow_card_eq_one' (G := Multiplicative (ZMod p)) (x := φ (walkProd a m))
      rwa [hC] at h1) hφb
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (mem_zpowers_of_prime_card hC hφb (g' := y))
    exact ⟨walkProd a m ^ k, by rw [map_zpow, hk]⟩
  have hcardN : Nat.card A = Nat.card φ.ker * p := by
    have h1 := φ.ker.card_mul_index
    rw [Subgroup.index_ker, φ.range_eq_top_of_surjective hsurj, Subgroup.card_top, hC] at h1
    exact h1.symm
  -- the quotient walk: blocks `B_{z,i}` visited in one cycle of length `m p`
  have hgen : ∀ j, φ (walkProd a j) = φ (walkProd a m) ^ (j / m) * φ (walkProd a (j % m)) :=
    fun j => by
      conv_lhs => rw [← Nat.div_add_mod' j m]
      rw [walkProd_mul_add a m ha, map_mul, map_pow]
  have hblock : ∀ i j, i % m = j % m → φ (walkProd a i) = φ (walkProd a j) →
      i % (m * p) = j % (m * p) := fun i j hij h => by
    rw [hgen i, hgen j, hij] at h
    have h2 := (pow_inj_mod).1 (mul_right_cancel h)
    rw [hζp] at h2
    rw [Nat.mod_mul, Nat.mod_mul, hij, h2]
  -- block representatives `r j = a_0 ⋯ a_{(j mod m p) - 1}`
  let r : ℕ → A := fun j => walkProd a (j % (m * p))
  have hr0 : ∀ q, r (m * p * q) = 1 := fun q => by simp [r, Nat.mul_mod_right]
  have hrper : ∀ j, r (j + m * p) = r j := fun j => by simp only [r, Nat.add_mod_right]
  have hφr : ∀ j, φ (r j) = φ (walkProd a j) := fun j => by
    simp only [r]
    have hz := pow_mod_orderOf (φ (walkProd a m)) (j / m)
    rw [hζp] at hz
    rw [hgen, hgen j, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, hz]
  have hstep : ∀ j, φ (r (j + 1)) = φ (r j) * φ (a j) := fun j => by
    rw [hφr, hφr, walkProd_succ, map_mul]
  have hmemN : ∀ j x, φ x = φ (a j) → r j * x * (r (j + 1))⁻¹ ∈ φ.ker := fun j x hx => by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hstep, hx]
    exact mul_inv_cancel _
  -- the unfolded digraph `E = D(ker φ; m p; T_0, ..., T_{mp-1})`, `T_j = r_j S'_j r_{j+1}⁻¹`
  let T : ℕ → Set φ.ker := fun j => {x | (r j)⁻¹ * (x : A) * r (j + 1) ∈ S' j}
  have hT : ∀ j, T (j + m * p) = T j := fun j => by
    have h1 : S' (j + m * p) = S' j := by
      rw [mul_comm m p]
      exact periodic_add_mul S' m hS' j p
    have h2 : r (j + m * p + 1) = r (j + 1) := by
      rw [show j + m * p + 1 = j + 1 + m * p by ring, hrper]
    ext x
    simp only [T, Set.mem_ofPred_eq, hrper, h2, h1]
  have hTne : ∀ j, (T j).Nonempty := fun j =>
    ⟨⟨r j * a j * (r (j + 1))⁻¹, hmemN j (a j) rfl⟩, by
      change (r j)⁻¹ * (r j * a j * (r (j + 1))⁻¹) * r (j + 1) ∈ S' j
      rw [show (r j)⁻¹ * (r j * a j * (r (j + 1))⁻¹) * r (j + 1) = a j by group]
      exact haS' j⟩
  have hφw : ∀ w : ℕ → A, (∀ j, w j ∈ S' j) → ∀ i, φ (walkProd w i) = φ (walkProd a i) := by
    intro w hw i
    rw [map_walkProd, map_walkProd]
    exact walkProd_congr fun j _ => (hw j).2
  have hRT : ∀ g, LayerReach T (m * p) g := by
    intro x
    obtain ⟨k, w, hw, hwx⟩ := hR' x
    have hk : (k * m) % (m * p) = 0 := by
      have h0 := hblock (k * m) 0 (by simp [Nat.mul_mod_left]) (by
        rw [← hφw w hw (k * m), hwx, walkProd_zero, map_one]
        exact MonoidHom.mem_ker.1 x.2)
      simpa using h0
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hk
    refine ⟨q, fun j => ⟨r j * w j * (r (j + 1))⁻¹, hmemN j (w j) (hw j).2⟩, fun j => ?_, ?_⟩
    · change (r j)⁻¹ * (r j * w j * (r (j + 1))⁻¹) * r (j + 1) ∈ S' j
      rw [show (r j)⁻¹ * (r j * w j * (r (j + 1))⁻¹) * r (j + 1) = w j by group]
      exact hw j
    · apply Subtype.ext
      rw [coe_walkProd]
      change walkProd (fun j => r j * w j * (r (j + 1))⁻¹) (q * (m * p)) = x
      rw [walkProd_conj, mul_comm q, ← hq, ← hwx]
      have hr0' : r 0 = 1 := by simpa using hr0 0
      have hrk : r (k * m) = 1 := by rw [hq]; exact hr0 q
      rw [hr0', hrk, one_mul, inv_one, mul_one]
  have hNlt : Nat.card φ.ker < n := by
    rw [← hcard, hcardN]
    have := Nat.card_pos (α := φ.ker)
    nlinarith
  obtain ⟨t, htT, htclose, htinj⟩ := ih _ hNlt φ.ker rfl (hA.to_subgroup φ.ker) (m * p)
    (Nat.mul_pos hm (by omega)) T hT hTne hRT
  -- the Hamiltonian word of `E` read back in `D' ⊆ D`
  let s : ℕ → A := fun j => (r j)⁻¹ * (t j : A) * r (j + 1)
  have hws : ∀ i, walkProd s i = ((walkProd t i : φ.ker) : A) * r i := fun i => by
    rw [show walkProd s i = (r 0)⁻¹ * walkProd (fun j => (t j : A)) i * r i from
      walkProd_conj_inv r (fun j => (t j : A)) i, ← coe_walkProd]
    simp [r]
  have hL : m * Nat.card A = m * p * Nat.card φ.ker := by rw [hcardN]; ring
  refine ⟨s, fun j => (htT j).1, ?_, ?_⟩
  · rw [hws, hL, htclose, hr0]
    simp
  · intro i j hi hj hij heq
    rw [hws, hws] at heq
    have hφeq : φ (r i) = φ (r j) := by
      have h3 := congrArg φ heq
      rwa [map_mul, map_mul, MonoidHom.mem_ker.1 (walkProd t i).2,
        MonoidHom.mem_ker.1 (walkProd t j).2, one_mul, one_mul] at h3
    rw [hφr, hφr] at hφeq
    have hmod := hblock i j hij hφeq
    have hrr : r i = r j := by simp only [r, hmod]
    rw [hrr] at heq
    have htt : walkProd t i = walkProd t j := Subtype.ext (mul_right_cancel heq)
    rw [hL] at hi hj
    exact htinj i j hi hj hmod htt

/-- **Cyclic-layer lemma** (MMM arXiv:2611.13415v1, Lemma 2.4; our proof in word form). For a
prime `p`, a finite `p`-group `A`, `m ≥ 1` and an `m`-periodic family of nonempty sets
`S j ⊆ A` such that every vertex `(g, 0)` of the layered digraph `D(A; m; S_0, ..., S_{m-1})` is
reachable from `(1, 0)`, the digraph has a directed Hamiltonian cycle through `(1, 0)`: a word
`s` with `s j ∈ S j` of length `m |A|` whose walk closes and visits every vertex once. -/
theorem layer_hamiltonian {p : ℕ} [Fact p.Prime] {A : Type} [Group A] [Finite A]
    (hA : IsPGroup p A) {m : ℕ} (hm : 0 < m) {S : ℕ → Set A} (hS : ∀ j, S (j + m) = S j)
    (hne : ∀ j, (S j).Nonempty) (hR : ∀ g, LayerReach S m g) :
    ∃ s, IsLayerHamWord S m (m * Nat.card A) s :=
  layer_hamiltonian_aux _ A rfl hA m hm S hS hne hR

/-- **Witte's theorem** (D. Witte, J. Combin. Theory Ser. B 40 (1986); MMM arXiv:2611.13415v1,
Corollary 2.6; our proof through `layer_hamiltonian` with `m = 1`, `S_0 = T ∪ T⁻¹`): every
connected Cayley graph on a finite `p`-group with at least three vertices has a Hamiltonian
cycle. -/
theorem main_pgroup : PGroupStatement := by
  intro p hp P _ _ _ hP h3 T hconn
  have : Fact p.Prime := ⟨hp⟩
  have hcl := (connected_iff_closure_eq_top T).1 hconn
  let S : ℕ → Set P := fun _ => {x | x ∈ T ∨ x⁻¹ ∈ T}
  have hne : ∀ j, (S j).Nonempty := by
    intro j
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hT : T ⊆ {1} := fun x hx => by
      have hx' : x ∈ S j := Or.inl hx
      rw [h] at hx'
      exact hx'.elim
    have hbot : Subgroup.closure T = ⊥ := Subgroup.closure_eq_bot_iff.2 hT
    have hsub : ∀ x y : P, x = y := fun x y => by
      have hx : x ∈ Subgroup.closure T := hcl ▸ mem_top x
      have hy : y ∈ Subgroup.closure T := hcl ▸ mem_top y
      rw [hbot, Subgroup.mem_bot] at hx hy
      rw [hx, hy]
    have := Fintype.card_le_one_iff.2 hsub
    omega
  have hR : ∀ g, LayerReach S 1 g := by
    have hle : Subgroup.closure T ≤ reachSubgroup S 1 (fun _ => rfl) hne := by
      rw [Subgroup.closure_le]
      intro x hx
      exact ⟨1, fun _ => x, fun _ => Or.inl hx, by rw [walkProd_const]; simp⟩
    intro g
    have hg : g ∈ reachSubgroup S 1 (fun _ => rfl) hne := hle (hcl ▸ mem_top g)
    exact hg
  obtain ⟨s, hs, hclose, hinj⟩ := layer_hamiltonian hP one_pos (fun _ => rfl) hne hR
  rw [one_mul, Nat.card_eq_fintype_card] at hclose hinj
  exact hasHamiltonianCycle_of_isHamWord ⟨fun i _ => hs i, hclose,
    fun i j hi hj h => hinj i j hi hj (by simp [Nat.mod_one]) h⟩ h3

end CayleyPGroupTimesTwo
