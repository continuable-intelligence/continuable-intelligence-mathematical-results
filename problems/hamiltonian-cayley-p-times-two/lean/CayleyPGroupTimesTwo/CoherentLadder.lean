import CayleyPGroupTimesTwo.Merge

set_option autoImplicit false

/-!
# The coherent ladder law (2-factors as successor maps, their voltage, coherent switches)

Step "coherent ladder law" of the proof. The
voltage of the factor-group lemma is read on 2-factors of the quotient Cayley graph.

Setting: `φ : G →* Q` with `ker φ` central, `s : Q → G` a section (`φ (s q) = q`).

* `edgeVolt φ s q x = s q * x * (s (q * φ x))⁻¹` is the voltage of the directed edge
  `q → q φ(x)` carried by the label `x`; `cVolt` is the same element in `Subgroup.center G`.
* `edgeVolt_telescope`: for any word `t` and start `x₀`,
  `s x₀ * walkProd t n * (s (x₀ * φ (walkProd t n)))⁻¹` is the product of the edge voltages
  along the walk (no centrality needed).
* A labelling `ℓ : Q → G` defines the successor map `succMap φ ℓ q = q * φ (ℓ q)`; when it is a
  bijection it is a 2-factor of the quotient Cayley graph. `factorVolt` is the product of the
  edge voltages over all vertices.
* `walkProd_orbitWord_of_oneCycle`: when the successor map is one cycle (`IsOneCycle`), the
  label word along the cycle has product `factorVolt`.
* `factorVolt_of_two_cycles`: when the successor map is two cycles (from `x` of length `a`
  and from `y` of length `b`), `factorVolt` is the product of the two cycle products; for a
  cycle `U` with its reversed partner this product is `1` (`exists_rev_partner`).
* `hasHamiltonianCycle_of_oneCycle`: one cycle with `factorVolt ≠ 1`, `ker φ` of prime order:
  the Factor Group Lemma lifts it to a Hamiltonian cycle of `mulCayley S` on `G`.
* `factorVolt_update`: changing the labels on a finite set `W` multiplies `factorVolt` by the
  product of the voltage changes on `W`.
* `ladder_change`, **`factorVolt_ladder`** (coherent ladder switch): `F` with labels `ℓ`,
  cases `w i → f (w (i+1))` with labels `r i` (`w i φ(r i) = w (i+1) φ(ℓ (w (i+1)))`, indices mod
  `m`), `ℓ'` = `ℓ` except `ℓ' (w i) = r i`. Then
  `factorVolt ℓ' = factorVolt ℓ * Π_i r i (ℓ (w (i+1)))⁻¹`: no segment of `F` is reversed.
* **`hasHamiltonianCycle_of_coherent_ladder`**: `factorVolt ℓ = 1`, `succMap φ ℓ'` one cycle,
  `Π_i r i (ℓ (w (i+1)))⁻¹ ≠ 1` ⟹ `HasHamiltonianCycle (mulCayley S)`.

Every statement is uniform in the groups, the labellings and the lengths;
no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section Ladder

variable {G Q : Type} [Group G] [Group Q]

/- The center of a group is commutative, and the products of voltages are taken there. The
commutative group structure is mathlib's: `Subgroup.center.isMulCommutative` read through the
scoped instance of `IsMulCommutative` (note [commutative subobjects]); no global instance is
declared here. -/
open scoped IsMulCommutative

/-- The voltage of the directed edge `q → q φ(x)` of the quotient Cayley graph read through the
section `s`. -/
def edgeVolt (φ : G →* Q) (s : Q → G) (q : Q) (x : G) : G := s q * x * (s (q * φ x))⁻¹

theorem edgeVolt_map (φ : G →* Q) {s : Q → G} (hs : ∀ q, φ (s q) = q) (q : Q) (x : G) :
    φ (edgeVolt φ s q x) = 1 := by
  simp only [edgeVolt, map_mul, map_inv, hs, mul_inv_cancel]

/-- The edge voltage as an element of the center. -/
def cVolt (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (q : Q) (x : G) : Subgroup.center G :=
  ⟨edgeVolt φ s q x, hker (MonoidHom.mem_ker.2 (edgeVolt_map φ hs q x))⟩

theorem cVolt_coe (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (q : Q) (x : G) :
    (cVolt φ s hs hker q x : G) = s q * x * (s (q * φ x))⁻¹ := rfl

/-- **Telescoping of edge voltages along a walk.** -/
theorem edgeVolt_telescope (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (t : ℕ → G) (x₀ : Q) (n : ℕ) :
    s x₀ * walkProd t n * (s (x₀ * φ (walkProd t n)))⁻¹ =
      ((∏ i ∈ Finset.range n, cVolt φ s hs hker (x₀ * φ (walkProd t i)) (t i) :
        Subgroup.center G) : G) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Subgroup.coe_mul, ← ih, cVolt_coe, walkProd_succ, map_mul,
      ← mul_assoc x₀]
    group

/-- A central element is fixed by conjugation. -/
theorem conj_central {g z : G} (hz : z ∈ Subgroup.center G) : g * z * g⁻¹ = z := by
  rw [Subgroup.mem_center_iff.1 hz g, mul_inv_cancel_right]

/-- The successor map of a labelling: `q ↦ q φ(ℓ q)`. -/
def succMap (φ : G →* Q) (ℓ : Q → G) (q : Q) : Q := q * φ (ℓ q)

/-- The label word along the orbit of `x` under the successor map. -/
def orbitWord (φ : G →* Q) (ℓ : Q → G) (x : Q) (i : ℕ) : G := ℓ ((succMap φ ℓ)^[i] x)

theorem map_walkProd_orbitWord (φ : G →* Q) (ℓ : Q → G) (x : Q) (i : ℕ) :
    x * φ (walkProd (orbitWord φ ℓ x) i) = (succMap φ ℓ)^[i] x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [walkProd_succ, map_mul, ← mul_assoc, ih, Function.iterate_succ_apply']
    rfl

/-- The successor map is one cycle through `1`. -/
structure IsOneCycle [Fintype Q] (f : Q → Q) : Prop where
  inj : ∀ i j, i < Fintype.card Q → j < Fintype.card Q → f^[i] 1 = f^[j] 1 → i = j
  close : f^[Fintype.card Q] 1 = 1

/-- The voltage of a labelling (a 2-factor when its successor map is a bijection): the product
of the edge voltages over all vertices. -/
def factorVolt [Fintype Q] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G) : Subgroup.center G :=
  ∏ q, cVolt φ s hs hker q (ℓ q)

/-- The product of the voltages along an injective orbit segment is the product over its image. -/
theorem prod_orbit_eq [DecidableEq Q] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G) (x : Q) (a : ℕ)
    (hinj : ∀ i j, i < a → j < a → (succMap φ ℓ)^[i] x = (succMap φ ℓ)^[j] x → i = j) :
    ∏ i ∈ Finset.range a, cVolt φ s hs hker (x * φ (walkProd (orbitWord φ ℓ x) i))
        (orbitWord φ ℓ x i) =
      ∏ q ∈ (Finset.range a).image (fun i => (succMap φ ℓ)^[i] x), cVolt φ s hs hker q (ℓ q) := by
  rw [Finset.prod_image (fun i hi j hj h =>
    hinj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_walkProd_orbitWord]
  rfl

/-- The product of a closed orbit word from `x` of length `a`, as the voltage product over the
orbit (the conjugation by `s x` is trivial on the central product). -/
theorem walkProd_orbitWord_eq [DecidableEq Q] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G) (x : Q) (a : ℕ)
    (hinj : ∀ i j, i < a → j < a → (succMap φ ℓ)^[i] x = (succMap φ ℓ)^[j] x → i = j)
    (hclose : (succMap φ ℓ)^[a] x = x) :
    walkProd (orbitWord φ ℓ x) a =
      ((∏ q ∈ (Finset.range a).image (fun i => (succMap φ ℓ)^[i] x), cVolt φ s hs hker q (ℓ q) :
        Subgroup.center G) : G) := by
  rw [← prod_orbit_eq φ s hs hker ℓ x a hinj, ← edgeVolt_telescope, map_walkProd_orbitWord,
    hclose]
  have hW : φ (walkProd (orbitWord φ ℓ x) a) = 1 := by
    have h := map_walkProd_orbitWord φ ℓ x a
    rw [hclose] at h
    exact mul_eq_left.1 h
  exact (conj_central (hker (MonoidHom.mem_ker.2 hW))).symm

/-- **One cycle: the walk product is the voltage of the labelling.** -/
theorem walkProd_orbitWord_of_oneCycle [Fintype Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G)
    (hcyc : IsOneCycle (succMap φ ℓ)) :
    walkProd (orbitWord φ ℓ 1) (Fintype.card Q) = (factorVolt φ s hs hker ℓ : G) := by
  classical
  rw [walkProd_orbitWord_eq φ s hs hker ℓ 1 _ hcyc.inj hcyc.close, factorVolt]
  congr 2
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_image_of_injOn (fun i hi j hj h =>
    hcyc.inj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h), Finset.card_range]

/-- **Two cycles: the voltage of the 2-factor is the product of the two cycle products.** -/
theorem factorVolt_of_two_cycles [Fintype Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G) (x y : Q) (a b : ℕ)
    (hinjx : ∀ i j, i < a → j < a → (succMap φ ℓ)^[i] x = (succMap φ ℓ)^[j] x → i = j)
    (hinjy : ∀ i j, i < b → j < b → (succMap φ ℓ)^[i] y = (succMap φ ℓ)^[j] y → i = j)
    (hclx : (succMap φ ℓ)^[a] x = x) (hcly : (succMap φ ℓ)^[b] y = y)
    (hdisj : ∀ i j, i < a → j < b → (succMap φ ℓ)^[i] x ≠ (succMap φ ℓ)^[j] y)
    (hcard : a + b = Fintype.card Q) :
    (factorVolt φ s hs hker ℓ : G) =
      walkProd (orbitWord φ ℓ x) a * walkProd (orbitWord φ ℓ y) b := by
  classical
  set A := (Finset.range a).image (fun i => (succMap φ ℓ)^[i] x) with hA
  set B := (Finset.range b).image (fun i => (succMap φ ℓ)^[i] y) with hB
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hqA hqB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hqA
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 hqB
    exact hdisj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij.symm
  have hcA : A.card = a := by
    rw [hA, Finset.card_image_of_injOn (fun i hi j hj h =>
      hinjx i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h), Finset.card_range]
  have hcB : B.card = b := by
    rw [hB, Finset.card_image_of_injOn (fun i hi j hj h =>
      hinjy i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h), Finset.card_range]
  have huniv : A ∪ B = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hAB, hcA, hcB, hcard]
  rw [walkProd_orbitWord_eq φ s hs hker ℓ x a hinjx hclx,
    walkProd_orbitWord_eq φ s hs hker ℓ y b hinjy hcly, ← Subgroup.coe_mul,
    ← Finset.prod_union hAB, huniv]
  rfl

/-- **One cycle with voltage `≠ 1` lifts** (Factor Group Lemma in successor form). -/
theorem hasHamiltonianCycle_of_oneCycle [Fintype G] [Fintype Q] [DecidableEq G] (φ : G →* Q)
    (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (ℓ : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ))
    (hν : factorVolt φ s hs hker ℓ ≠ 1) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  have himg : ∀ i, φ (walkProd (orbitWord φ ℓ 1) i) = (succMap φ ℓ)^[i] 1 := by
    intro i
    have h := map_walkProd_orbitWord φ ℓ 1 i
    rwa [one_mul] at h
  have hclose : φ (walkProd (orbitWord φ ℓ 1) (Fintype.card Q)) = 1 := by
    rw [himg, hcyc.close]
  refine factor_group_lemma_hasHamiltonianCycle φ hφ S (orbitWord φ ℓ 1) (fun i _ => hℓ _) ?_ ?_
    hclose ?_ h3
  · intro i
    simp only [orbitWord]
    rw [Function.iterate_add_apply, hcyc.close]
  · intro i j hi hj hij
    rw [himg, himg] at hij
    exact hcyc.inj i j hi hj hij
  · refine orderOf_eq_card_ker_of_ne_one φ hp hclose ?_
    rw [walkProd_orbitWord_of_oneCycle φ s hs hker ℓ hcyc]
    intro h
    exact hν (Subtype.ext h)

/-- **Changing the labels on a finite set.** -/
theorem factorVolt_update [Fintype Q] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ ℓ' : Q → G) (W : Finset Q)
    (hW : ∀ q, q ∉ W → ℓ' q = ℓ q) :
    factorVolt φ s hs hker ℓ' =
      factorVolt φ s hs hker ℓ *
        ∏ q ∈ W, cVolt φ s hs hker q (ℓ' q) * (cVolt φ s hs hker q (ℓ q))⁻¹ := by
  have e : factorVolt φ s hs hker ℓ' =
      ∏ q, cVolt φ s hs hker q (ℓ q) *
        (cVolt φ s hs hker q (ℓ' q) * (cVolt φ s hs hker q (ℓ q))⁻¹) := by
    refine Finset.prod_congr rfl (fun q _ => ?_)
    rw [mul_comm, inv_mul_cancel_right]
  rw [e, Finset.prod_mul_distrib]
  congr 1
  refine (Finset.prod_subset (Finset.subset_univ W) (fun q _ hq => ?_)).symm
  rw [hW q hq, mul_inv_cancel]

/-- **Coherent ladder, the change of voltage.** Ladder steps `w i → f (w (i + 1))` with labels `r i`
(indices mod `m`): the voltage changes on the ladder vertices multiply to the product of the
closed ladder word `r 0 (ℓ (w 1))⁻¹ r 1 (ℓ (w 2))⁻¹ ⋯`, which is central. -/
theorem ladder_change (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G) (m : ℕ) (w : ℕ → Q) (r : ℕ → G)
    (hwper : ∀ i, w (i + m) = w i)
    (hrung : ∀ i, w i * φ (r i) = w (i + 1) * φ (ℓ (w (i + 1)))) :
    ((∏ i ∈ Finset.range m, cVolt φ s hs hker (w i) (r i) *
        (cVolt φ s hs hker (w i) (ℓ (w i)))⁻¹ : Subgroup.center G) : G) =
      walkProd (fun i => r i * (ℓ (w (i + 1)))⁻¹) m ∧
    walkProd (fun i => r i * (ℓ (w (i + 1)))⁻¹) m ∈ Subgroup.center G := by
  set t : ℕ → G := fun i => r i * (ℓ (w (i + 1)))⁻¹ with ht
  set g : ℕ → Subgroup.center G := fun i => cVolt φ s hs hker (w i) (ℓ (w i)) with hg
  have hstep : ∀ i, w i * φ (t i) = w (i + 1) := by
    intro i
    rw [ht]
    simp only [map_mul, map_inv, ← mul_assoc, hrung i, mul_inv_cancel_right]
  have hvert : ∀ i, w 0 * φ (walkProd t i) = w i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [walkProd_succ, map_mul, ← mul_assoc, ih, hstep]
  have hone : ∀ i, cVolt φ s hs hker (w i) (r i) * (g (i + 1))⁻¹ =
      cVolt φ s hs hker (w i) (t i) := by
    intro i
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, Subgroup.coe_inv, cVolt_coe, hg]
    simp only
    rw [cVolt_coe, cVolt_coe, hrung i, hstep i, ht]
    group
  have hshift : ∏ i ∈ Finset.range m, (g i)⁻¹ = ∏ i ∈ Finset.range m, (g (i + 1))⁻¹ := by
    have h1 := Finset.prod_range_succ (fun i => (g i)⁻¹) m
    have h2 := Finset.prod_range_succ' (fun i => (g i)⁻¹) m
    have hgm : g m = g 0 := by
      rw [hg]
      simp only
      rw [show m = 0 + m by omega, hwper 0]
    rw [h2, hgm] at h1
    exact (mul_right_cancel h1).symm
  have hW : φ (walkProd t m) = 1 := by
    have h := hvert m
    rw [show w m = w (0 + m) by rw [zero_add], hwper 0] at h
    exact mul_eq_left.1 h
  have hcen : walkProd t m ∈ Subgroup.center G := hker (MonoidHom.mem_ker.2 hW)
  refine ⟨?_, hcen⟩
  rw [Finset.prod_mul_distrib, hshift, ← Finset.prod_mul_distrib]
  have e2 : ∏ i ∈ Finset.range m, cVolt φ s hs hker (w i) (r i) * (g (i + 1))⁻¹ =
      ∏ i ∈ Finset.range m, cVolt φ s hs hker (w 0 * φ (walkProd t i)) (t i) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hone i, hvert i]
  rw [e2, ← edgeVolt_telescope, hW, mul_one]
  exact conj_central hcen

/-- **Coherent ladder switch: the voltage of the switched labelling.** `ℓ'` equals `ℓ` off the
ladder vertices `w 0, …, w (m - 1)` (distinct) and carries the ladder labels there. Then
`factorVolt ℓ' = factorVolt ℓ · Π_i r i (ℓ (w (i + 1)))⁻¹`. -/
theorem factorVolt_ladder [Fintype Q] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ ℓ' : Q → G) (m : ℕ) (w : ℕ → Q) (r : ℕ → G)
    (hwper : ∀ i, w (i + m) = w i) (hwinj : ∀ i j, i < m → j < m → w i = w j → i = j)
    (hrung : ∀ i, w i * φ (r i) = w (i + 1) * φ (ℓ (w (i + 1))))
    (hℓw : ∀ i, i < m → ℓ' (w i) = r i) (hℓoff : ∀ q, (∀ i, i < m → w i ≠ q) → ℓ' q = ℓ q) :
    (factorVolt φ s hs hker ℓ' : G) =
      (factorVolt φ s hs hker ℓ : G) * walkProd (fun i => r i * (ℓ (w (i + 1)))⁻¹) m := by
  classical
  have hupd := factorVolt_update φ s hs hker ℓ ℓ' ((Finset.range m).image w) (fun q hq => by
    refine hℓoff q (fun i hi hwq => hq ?_)
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hwq⟩)
  rw [Finset.prod_image (fun i hi j hj h =>
    hwinj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h)] at hupd
  have e : ∏ i ∈ Finset.range m,
      cVolt φ s hs hker (w i) (ℓ' (w i)) * (cVolt φ s hs hker (w i) (ℓ (w i)))⁻¹ =
      ∏ i ∈ Finset.range m,
        cVolt φ s hs hker (w i) (r i) * (cVolt φ s hs hker (w i) (ℓ (w i)))⁻¹ :=
    Finset.prod_congr rfl (fun i hi => by rw [hℓw i (Finset.mem_range.1 hi)])
  rw [e] at hupd
  rw [hupd, Subgroup.coe_mul, (ladder_change φ s hs hker ℓ m w r hwper hrung).1]

/-- **Coherent ladder law.** A 2-factor `F` of the quotient
Cayley graph with labels `ℓ` and voltage `1`; distinct ladder vertices `w 0, …, w (m - 1)` and
ladder labels `r i` with `w i φ(r i) = f (w (i + 1))`; the switched labelling `ℓ'` (`ℓ` off the
ladder vertices, `r i` at `w i`, labels in `S ∪ S⁻¹`) is one cycle. If the ladder word
`Π_i r i (ℓ (w (i + 1)))⁻¹` is `≠ 1`, then `mulCayley S` on `G` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_coherent_ladder [Fintype G] [Fintype Q] [DecidableEq G]
    (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (ℓ ℓ' : Q → G) (hF : factorVolt φ s hs hker ℓ = 1) (m : ℕ) (w : ℕ → Q) (r : ℕ → G)
    (hwper : ∀ i, w (i + m) = w i) (hwinj : ∀ i j, i < m → j < m → w i = w j → i = j)
    (hrung : ∀ i, w i * φ (r i) = w (i + 1) * φ (ℓ (w (i + 1))))
    (hℓw : ∀ i, i < m → ℓ' (w i) = r i) (hℓoff : ∀ q, (∀ i, i < m → w i ≠ q) → ℓ' q = ℓ q)
    (hℓ' : ∀ q, ℓ' q ∈ S ∨ (ℓ' q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ'))
    (hZ : walkProd (fun i => r i * (ℓ (w (i + 1)))⁻¹) m ≠ 1) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  refine hasHamiltonianCycle_of_oneCycle φ hφ hker hp S s hs ℓ' hℓ' hcyc ?_ h3
  intro h
  apply hZ
  have e := factorVolt_ladder φ s hs hker ℓ ℓ' m w r hwper hwinj hrung hℓw hℓoff
  rw [h, hF] at e
  simpa using e.symm

/-- **Coherent ladder law, general form.** The same switch with no condition on the voltage of
`F`: the switched one-cycle lifts as soon as `factorVolt ℓ · Π_i r i (ℓ (w (i + 1)))⁻¹ ≠ 1`
(the case `factorVolt ℓ = 1` is `hasHamiltonianCycle_of_coherent_ladder`). -/
theorem hasHamiltonianCycle_of_ladder_volt [Fintype G] [Fintype Q] [DecidableEq G]
    (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (ℓ ℓ' : Q → G) (m : ℕ) (w : ℕ → Q) (r : ℕ → G)
    (hwper : ∀ i, w (i + m) = w i) (hwinj : ∀ i j, i < m → j < m → w i = w j → i = j)
    (hrung : ∀ i, w i * φ (r i) = w (i + 1) * φ (ℓ (w (i + 1))))
    (hℓw : ∀ i, i < m → ℓ' (w i) = r i) (hℓoff : ∀ q, (∀ i, i < m → w i ≠ q) → ℓ' q = ℓ q)
    (hℓ' : ∀ q, ℓ' q ∈ S ∨ (ℓ' q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ'))
    (hν : (factorVolt φ s hs hker ℓ : G) * walkProd (fun i => r i * (ℓ (w (i + 1)))⁻¹) m ≠ 1)
    (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  refine hasHamiltonianCycle_of_oneCycle φ hφ hker hp S s hs ℓ' hℓ' hcyc ?_ h3
  intro h
  apply hν
  rw [← factorVolt_ladder φ s hs hker ℓ ℓ' m w r hwper hwinj hrung hℓw hℓoff, h]
  rfl

end Ladder

end CayleyPGroupTimesTwo
