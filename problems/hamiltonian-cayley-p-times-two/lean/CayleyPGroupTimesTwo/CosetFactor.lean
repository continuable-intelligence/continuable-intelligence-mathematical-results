import CayleyPGroupTimesTwo.CoherentLadder
import CayleyPGroupTimesTwo.TwoCosetsPlus

set_option autoImplicit false

/-!
# A 2-factor from two closed words; the coset 2-factor `U ⊔ rev-partner(U)` has voltage `1`

* `wordVert φ x u i = x φ(walkProd u i)`: the vertices of the closed word `u` read from `x`.
* `labelOfTwo φ x y u v a b`: the labelling of `Q` that carries `u i` at `wordVert φ x u i`
  (`i < a`) and `v j` at `wordVert φ y v j` (`j < b`).
* `labelOfTwo_u`, `labelOfTwo_v`: its values on the two cycles; `iterate_labelOfTwo_u`,
  `iterate_labelOfTwo_v`: its successor map runs along the two words;
  `labelOfTwo_mem`: its labels lie in `S ∪ S⁻¹` when those of `u` and `v` do and the two vertex
  sets cover `Q` (`a + b = |Q|`).
* **`factorVolt_labelOfTwo`**: the voltage of this 2-factor is `(Π u)(Π v)`.
* **`factorVolt_cosetFactor`**: for two Hamiltonian cycles `U`, `V` of `P / N` (labels in `T`, read
  as even labels `(t, 1)`), the coset 2-factor of `(P / N) × ℤ₂` (`U` on the coset `1` from `1`,
  `V` on the coset `ζ` from `(1, ζ)`) has voltage `(Π U Π V, 1)`; with `V` the reversed partner of
  `U` (`exists_rev_partner`) it is `1` (`factorVolt_cosetFactor_rev`).

Uniform in the groups, the words and the lengths; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section TwoWords

variable {G Q : Type} [Group G] [Group Q]

/-- The vertices of a word `u` read from `x`. -/
def wordVert (φ : G →* Q) (x : Q) (u : ℕ → G) (i : ℕ) : Q := x * φ (walkProd u i)

open Classical in
/-- The labelling of the 2-factor made of the closed words `u` (from `x`, length `a`) and `v`
(from `y`, length `b`). -/
noncomputable def labelOfTwo (φ : G →* Q) (x y : Q) (u v : ℕ → G) (a b : ℕ) (q : Q) : G :=
  if h : ∃ i, i < a ∧ wordVert φ x u i = q then u (Nat.find h)
  else if h' : ∃ j, j < b ∧ wordVert φ y v j = q then v (Nat.find h') else 1

theorem labelOfTwo_u (φ : G →* Q) (x y : Q) (u v : ℕ → G) (a b : ℕ)
    (hinju : ∀ i j, i < a → j < a → wordVert φ x u i = wordVert φ x u j → i = j)
    {i : ℕ} (hi : i < a) : labelOfTwo φ x y u v a b (wordVert φ x u i) = u i := by
  classical
  have h : ∃ k, k < a ∧ wordVert φ x u k = wordVert φ x u i := ⟨i, hi, rfl⟩
  rw [labelOfTwo, dif_pos h]
  have hk := Nat.find_spec h
  rw [hinju _ _ hk.1 hi hk.2]

theorem labelOfTwo_v (φ : G →* Q) (x y : Q) (u v : ℕ → G) (a b : ℕ)
    (hinjv : ∀ i j, i < b → j < b → wordVert φ y v i = wordVert φ y v j → i = j)
    (hdisj : ∀ i j, i < a → j < b → wordVert φ x u i ≠ wordVert φ y v j)
    {j : ℕ} (hj : j < b) : labelOfTwo φ x y u v a b (wordVert φ y v j) = v j := by
  classical
  have hn : ¬ ∃ k, k < a ∧ wordVert φ x u k = wordVert φ y v j := by
    rintro ⟨k, hk, he⟩
    exact hdisj k j hk hj he
  have h : ∃ k, k < b ∧ wordVert φ y v k = wordVert φ y v j := ⟨j, hj, rfl⟩
  rw [labelOfTwo, dif_neg hn, dif_pos h]
  have hk := Nat.find_spec h
  rw [hinjv _ _ hk.1 hj hk.2]

/-- The successor map of `labelOfTwo` runs along a word whose labels it carries. -/
theorem iterate_succMap_of_label (φ : G →* Q) (ℓ : Q → G) (x : Q) (u : ℕ → G) (a : ℕ)
    (hlab : ∀ i, i < a → ℓ (wordVert φ x u i) = u i) :
    ∀ i, i ≤ a → (succMap φ ℓ)^[i] x = wordVert φ x u i := by
  intro i
  induction i with
  | zero => intro _; simp [wordVert]
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    change wordVert φ x u i * φ (ℓ (wordVert φ x u i)) = wordVert φ x u (i + 1)
    rw [hlab i (by omega), wordVert, wordVert, walkProd_succ, map_mul, mul_assoc]

/-- The two vertex sets cover `Q` when `a + b = |Q|`. -/
theorem cover_of_two [Fintype Q] (φ : G →* Q) (x y : Q) (u v : ℕ → G) (a b : ℕ)
    (hinju : ∀ i j, i < a → j < a → wordVert φ x u i = wordVert φ x u j → i = j)
    (hinjv : ∀ i j, i < b → j < b → wordVert φ y v i = wordVert φ y v j → i = j)
    (hdisj : ∀ i j, i < a → j < b → wordVert φ x u i ≠ wordVert φ y v j)
    (hcard : a + b = Fintype.card Q) (q : Q) :
    (∃ i, i < a ∧ wordVert φ x u i = q) ∨ (∃ j, j < b ∧ wordVert φ y v j = q) := by
  classical
  set A := (Finset.range a).image (wordVert φ x u) with hA
  set B := (Finset.range b).image (wordVert φ y v) with hB
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hqA hqB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hqA
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 hqB
    exact hdisj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij.symm
  have hcA : A.card = a := by
    rw [hA, Finset.card_image_of_injOn (fun i hi j hj h =>
      hinju i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h), Finset.card_range]
  have hcB : B.card = b := by
    rw [hB, Finset.card_image_of_injOn (fun i hi j hj h =>
      hinjv i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h), Finset.card_range]
  have huniv : A ∪ B = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hAB, hcA, hcB, hcard]
  have hq : q ∈ A ∪ B := by rw [huniv]; exact Finset.mem_univ q
  rcases Finset.mem_union.1 hq with h | h
  · obtain ⟨i, hi, he⟩ := Finset.mem_image.1 h
    exact Or.inl ⟨i, Finset.mem_range.1 hi, he⟩
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨j, Finset.mem_range.1 hj, he⟩

/-- The labels of `labelOfTwo` lie in `S ∪ S⁻¹`. -/
theorem labelOfTwo_mem [Fintype Q] (φ : G →* Q) (S : Set G) (x y : Q) (u v : ℕ → G) (a b : ℕ)
    (hinju : ∀ i j, i < a → j < a → wordVert φ x u i = wordVert φ x u j → i = j)
    (hinjv : ∀ i j, i < b → j < b → wordVert φ y v i = wordVert φ y v j → i = j)
    (hdisj : ∀ i j, i < a → j < b → wordVert φ x u i ≠ wordVert φ y v j)
    (hcard : a + b = Fintype.card Q)
    (humem : ∀ i, i < a → u i ∈ S ∨ (u i)⁻¹ ∈ S) (hvmem : ∀ j, j < b → v j ∈ S ∨ (v j)⁻¹ ∈ S)
    (q : Q) : labelOfTwo φ x y u v a b q ∈ S ∨ (labelOfTwo φ x y u v a b q)⁻¹ ∈ S := by
  rcases cover_of_two φ x y u v a b hinju hinjv hdisj hcard q with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [labelOfTwo_u φ x y u v a b hinju hi]; exact humem i hi
  · rw [labelOfTwo_v φ x y u v a b hinjv hdisj hj]; exact hvmem j hj

/-- **The voltage of the 2-factor of two closed words is `(Π u)(Π v)`.** -/
theorem factorVolt_labelOfTwo [Fintype Q] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (x y : Q) (u v : ℕ → G) (a b : ℕ)
    (hinju : ∀ i j, i < a → j < a → wordVert φ x u i = wordVert φ x u j → i = j)
    (hinjv : ∀ i j, i < b → j < b → wordVert φ y v i = wordVert φ y v j → i = j)
    (hdisj : ∀ i j, i < a → j < b → wordVert φ x u i ≠ wordVert φ y v j)
    (hcu : φ (walkProd u a) = 1) (hcv : φ (walkProd v b) = 1)
    (hcard : a + b = Fintype.card Q) :
    (factorVolt φ s hs hker (labelOfTwo φ x y u v a b) : G) = walkProd u a * walkProd v b := by
  set ℓ := labelOfTwo φ x y u v a b with hℓ
  have hlu : ∀ i, i < a → ℓ (wordVert φ x u i) = u i :=
    fun i hi => labelOfTwo_u φ x y u v a b hinju hi
  have hlv : ∀ j, j < b → ℓ (wordVert φ y v j) = v j :=
    fun j hj => labelOfTwo_v φ x y u v a b hinjv hdisj hj
  have itu := iterate_succMap_of_label φ ℓ x u a hlu
  have itv := iterate_succMap_of_label φ ℓ y v b hlv
  have hwu : walkProd (orbitWord φ ℓ x) a = walkProd u a := by
    refine walkProd_congr (fun i hi => ?_)
    change ℓ ((succMap φ ℓ)^[i] x) = u i
    rw [itu i hi.le, hlu i hi]
  have hwv : walkProd (orbitWord φ ℓ y) b = walkProd v b := by
    refine walkProd_congr (fun i hi => ?_)
    change ℓ ((succMap φ ℓ)^[i] y) = v i
    rw [itv i hi.le, hlv i hi]
  rw [factorVolt_of_two_cycles φ s hs hker ℓ x y a b
    (fun i j hi hj h => hinju i j hi hj (by rwa [itu i hi.le, itu j hj.le] at h))
    (fun i j hi hj h => hinjv i j hi hj (by rwa [itv i hi.le, itv j hj.le] at h))
    (by rw [itu a le_rfl, wordVert, hcu, mul_one])
    (by rw [itv b le_rfl, wordVert, hcv, mul_one])
    (fun i j hi hj h => hdisj i j hi hj (by rwa [itu i hi.le, itv j hj.le] at h)) hcard,
    hwu, hwv]

end TwoWords

section Coset

variable {P : Type} [Group P]

/-- The coset 2-factor of `(P / N) × ℤ₂`: `U` on the coset `1`, `V` on the coset `ζ`. -/
noncomputable def cosetFactor (N : Subgroup P) [N.Normal] (U V : ℕ → P) (k : ℕ) :
    (P ⧸ N) × C2 → P × C2 :=
  labelOfTwo (quotProd N) 1 (1, zeta) (fun i => (U i, (1 : C2))) (fun i => (V i, (1 : C2))) k k

theorem wordVert_coset (N : Subgroup P) [N.Normal] (X : ℕ → P) (c : C2) (i : ℕ) :
    wordVert (quotProd N) ((1 : P ⧸ N), c) (fun j => (X j, (1 : C2))) i =
      (((walkProd X i : P) : P ⧸ N), c) := by
  rw [wordVert, walkProd_lift, quotProd_apply, Prod.mk_mul_mk, one_mul, mul_one]

/-- **The coset 2-factor has voltage `(Π U · Π V, 1)`.** -/
theorem factorVolt_cosetFactor (N : Subgroup P) [N.Normal] (hNc : N ≤ Subgroup.center P)
    [Fintype (P ⧸ N)] (T : Set P) {U V : ℕ → P}
    (hU : IsQuotCycle (QuotientGroup.mk' N) T U (Nat.card (P ⧸ N)))
    (hV : IsQuotCycle (QuotientGroup.mk' N) T V (Nat.card (P ⧸ N)))
    (s : (P ⧸ N) × C2 → P × C2) (hs : ∀ q, quotProd N (s q) = q) :
    (factorVolt (quotProd N) s hs (ker_quotProd_le_center N hNc)
        (cosetFactor N U V (Nat.card (P ⧸ N))) : P × C2) =
      (walkProd U (Nat.card (P ⧸ N)) * walkProd V (Nat.card (P ⧸ N)), (1 : C2)) := by
  set k := Nat.card (P ⧸ N) with hk
  have e1 : ((1 : (P ⧸ N) × C2)) = ((1 : P ⧸ N), (1 : C2)) := rfl
  have hinj : ∀ (X : ℕ → P) (c : C2), IsQuotCycle (QuotientGroup.mk' N) T X k →
      ∀ i j, i < k → j < k →
        wordVert (quotProd N) ((1 : P ⧸ N), c) (fun l => (X l, (1 : C2))) i =
          wordVert (quotProd N) ((1 : P ⧸ N), c) (fun l => (X l, (1 : C2))) j → i = j := by
    intro X c hX i j hi hj h
    rw [wordVert_coset, wordVert_coset] at h
    exact hX.inj i j hi hj (congrArg Prod.fst h)
  have hclose : ∀ (X : ℕ → P), IsQuotCycle (QuotientGroup.mk' N) T X k →
      quotProd N (walkProd (fun l => (X l, (1 : C2))) k) = 1 := by
    intro X hX
    rw [walkProd_lift, quotProd_apply]
    exact Prod.ext hX.close rfl
  have hcard : k + k = Fintype.card ((P ⧸ N) × C2) := by
    rw [card_prod_C2, hk, Nat.card_eq_fintype_card]
    ring
  have h := factorVolt_labelOfTwo (quotProd N) s hs (ker_quotProd_le_center N hNc) 1 (1, zeta)
    (fun i => (U i, (1 : C2))) (fun i => (V i, (1 : C2))) k k
    (by rw [e1]; exact hinj U 1 hU) (hinj V zeta hV)
    (by
      intro i j _ _ h
      rw [e1, wordVert_coset, wordVert_coset] at h
      exact zeta_ne_one (congrArg Prod.snd h).symm)
    (hclose U hU) (hclose V hV) hcard
  rw [cosetFactor, h, walkProd_lift, walkProd_lift, Prod.mk_mul_mk, mul_one]

/-- **The coset 2-factor of a cycle and its reversed partner has voltage `1`.** -/
theorem factorVolt_cosetFactor_rev (N : Subgroup P) [N.Normal] (hNc : N ≤ Subgroup.center P)
    [Fintype (P ⧸ N)] (T : Set P) {U V : ℕ → P}
    (hU : IsQuotCycle (QuotientGroup.mk' N) T U (Nat.card (P ⧸ N)))
    (hV : IsQuotCycle (QuotientGroup.mk' N) T V (Nat.card (P ⧸ N)))
    (hUV : walkProd U (Nat.card (P ⧸ N)) * walkProd V (Nat.card (P ⧸ N)) = 1)
    (s : (P ⧸ N) × C2 → P × C2) (hs : ∀ q, quotProd N (s q) = q) :
    factorVolt (quotProd N) s hs (ker_quotProd_le_center N hNc)
        (cosetFactor N U V (Nat.card (P ⧸ N))) = 1 := by
  refine Subtype.ext ?_
  rw [factorVolt_cosetFactor N hNc T hU hV s hs, hUV]
  rfl

end Coset

end CayleyPGroupTimesTwo
