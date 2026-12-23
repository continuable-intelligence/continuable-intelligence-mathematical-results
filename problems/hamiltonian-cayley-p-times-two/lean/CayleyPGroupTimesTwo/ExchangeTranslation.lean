import CayleyPGroupTimesTwo.ExchangeTransversalCover

set_option autoImplicit false

/-!
# The translation class of the transversal law (step on `r ≥ 2`)

Step on `r ≥ 2`: when is the hypothesis
`htr` of `jointCoverAt_of_transversal` (every cycle of the exchange permutation meets every coset
`y ⟨φ a⟩` exactly once) met? Setting of `ExchangeTransversal.lean`.

* **`htr_of_complement`** (translation law): if `⟨g⟩` and `⟨φ a⟩` are complements in `Q`
  (`Subgroup.IsComplement'`, an exact factorization `Q = ⟨g⟩ ⟨φ a⟩`), then every cycle of the
  right translation by `g` meets every coset `y ⟨φ a⟩` in exactly one point.
* `exchange_rightMul_iff`: the exchange permutation of `(ℓ, κ)` is the right translation
  by `g` iff `φ (ℓ z) = g⁻¹ φ (κ (z g⁻¹))` for every `z`: the class is a law in `(g, κ)`.
* **`jointCoverAt_of_complement`**: on the translation class with an exact factorization,
  `V(κ_K) ≠ 1` and `|ker φ|` dividing `orderOf (φ a)`, `JointCoverAt` holds at `ℓ`.
* `exchange_fixed_iff`, **`label_ne_of_transversal`** ((Fix), empty side): a point is fixed
  by the exchange permutation iff `ℓ` and the reference have the same image there; so on the
  transversal class with `⟨φ a⟩ ≠ ⊤` the base labelling never takes the reference label.

Uniform in the groups, the labellings and the sets; no enumeration and no
orbit count.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeTranslation

variable {G Q : Type} [Group G] [Group Q]

/-- The cycles of the right translation by `g` are the left cosets of `⟨g⟩`. -/
theorem sameCycle_mulRight_iff (g v w : Q) :
    (Equiv.mulRight g).SameCycle v w ↔ v⁻¹ * w ∈ Subgroup.zpowers g := by
  constructor
  · rintro ⟨i, hi⟩
    rw [Equiv.zpow_mulRight, Equiv.coe_mulRight] at hi
    exact Subgroup.mem_zpowers_iff.2 ⟨i, by rw [← hi]; group⟩
  · intro h
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h
    exact ⟨i, by rw [Equiv.zpow_mulRight, Equiv.coe_mulRight, hi]; group⟩

/-- **Translation law.** With an exact factorization `Q = ⟨g⟩ ⟨φ a⟩`, every cycle of the
right translation by `g` meets every coset `y ⟨φ a⟩` in exactly one point. -/
theorem htr_of_complement [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G) (g : Q)
    (hc : Subgroup.IsComplement' (Subgroup.zpowers g) (Subgroup.zpowers (φ a))) (v y : Q) :
    ∃! w, w ∈ orbitSet φ a y ∧ (Equiv.mulRight g).SameCycle v w := by
  obtain ⟨⟨u, t⟩, hut, huniq⟩ := hc.existsUnique (v⁻¹ * y)
  have hut' : v * (u : Q) = y * (t : Q)⁻¹ := by
    have e : y = v * ((u : Q) * (t : Q)) := by rw [hut]; group
    rw [e]
    group
  refine ⟨v * u, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_orbitSet, hut', inv_mul_cancel_left]
    exact Subgroup.inv_mem _ t.2
  · rw [sameCycle_mulRight_iff, inv_mul_cancel_left]
    exact u.2
  · rintro w ⟨hwO, hwc⟩
    rw [mem_orbitSet] at hwO
    rw [sameCycle_mulRight_iff] at hwc
    have hp := huniq (⟨⟨v⁻¹ * w, hwc⟩, ⟨(y⁻¹ * w)⁻¹, Subgroup.inv_mem _ hwO⟩⟩) (by
      change v⁻¹ * w * (y⁻¹ * w)⁻¹ = v⁻¹ * y
      group)
    have hu : v⁻¹ * w = (u : Q) := congrArg (fun x => ((x.1 : Set.Elem _) : Q)) hp
    calc w = v * (v⁻¹ * w) := by group
      _ = v * u := by rw [hu]

/-- **Right translation.** The exchange relation with the right translation by `g` is a law in
`(g, κ)`. -/
theorem exchange_rightMul_iff (φ : G →* Q) (ℓ κ : Q → G) (g : Q) :
    (∀ x, x * φ (κ x) = Equiv.mulRight g x * φ (ℓ (Equiv.mulRight g x))) ↔
      ∀ z, φ (ℓ z) = g⁻¹ * φ (κ (z * g⁻¹)) := by
  simp only [Equiv.coe_mulRight]
  constructor
  · intro h z
    have hz := h (z * g⁻¹)
    rw [inv_mul_cancel_right] at hz
    calc φ (ℓ z) = z⁻¹ * (z * φ (ℓ z)) := by group
      _ = z⁻¹ * (z * g⁻¹ * φ (κ (z * g⁻¹))) := by rw [hz]
      _ = g⁻¹ * φ (κ (z * g⁻¹)) := by group
  · intro h x
    rw [h (x * g), mul_inv_cancel_right]
    group

/-- On the translation class with an exact factorization `Q = ⟨g⟩ ⟨φ a⟩`,
`JointCoverAt` holds at `ℓ`. -/
theorem jointCoverAt_of_complement [Fintype Q] [DecidableEq Q] [DecidableEq G] (φ : G →* Q)
    (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (ℓ : Q → G) (hcyc : IsOneCycle (succMap φ ℓ)) (a : G)
    (ha : a ∈ S ∨ a⁻¹ ∈ S) (K : Finset Q) (g : Q)
    (hT : ∀ z, φ (ℓ z) = g⁻¹ * φ (multiRevLabel φ a K (z * g⁻¹)))
    (hκ : factorVolt φ s hs hker (multiRevLabel φ a K) ≠ 1)
    (hpm : Nat.card φ.ker ∣ orderOf (φ a))
    (hc : Subgroup.IsComplement' (Subgroup.zpowers g) (Subgroup.zpowers (φ a))) :
    JointCoverAt (Nat.card φ.ker) φ S s hs hker ℓ :=
  jointCoverAt_of_transversal φ S s hs hker hp ℓ hcyc a ha K (Equiv.mulRight g)
    ((exchange_rightMul_iff φ ℓ _ g).2 hT) hκ hpm 1
    (fun v y => htr_of_complement φ a g hc v y)

/-- **(Fix).** A point is fixed by an exchange permutation iff the two labellings have the same
image there. -/
theorem exchange_fixed_iff (φ : G →* Q) (ℓ κ : Q → G) (hf : Function.Injective (succMap φ ℓ))
    (T : Equiv.Perm Q) (hT : ∀ x, x * φ (κ x) = T x * φ (ℓ (T x))) (q : Q) :
    T q = q ↔ φ (ℓ q) = φ (κ q) := by
  constructor
  · intro h
    have hq := hT q
    rw [h] at hq
    exact (mul_left_cancel hq).symm
  · intro h
    apply hf
    change T q * φ (ℓ (T q)) = q * φ (ℓ q)
    rw [← hT q, h]

/-- **(Fix), empty side of the transversal class.** If every cycle of the exchange
permutation meets every coset `y ⟨φ a⟩` exactly once and `⟨φ a⟩ ≠ ⊤`, the base labelling never
has the image of the reference label. -/
theorem label_ne_of_transversal [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G) (ℓ κ : Q → G)
    (hf : Function.Injective (succMap φ ℓ)) (T : Equiv.Perm Q)
    (hT : ∀ x, x * φ (κ x) = T x * φ (ℓ (T x)))
    (htr : ∀ v y, ∃! w, w ∈ orbitSet φ a y ∧ T.SameCycle v w)
    (hprop : Subgroup.zpowers (φ a) ≠ ⊤) (q : Q) : φ (ℓ q) ≠ φ (κ q) := by
  intro hq
  have hfix : T q = q := (exchange_fixed_iff φ ℓ κ hf T hT q).2 hq
  obtain ⟨h, hh⟩ : ∃ h, h ∉ Subgroup.zpowers (φ a) := by
    by_contra hall
    exact hprop (eq_top_iff.2 fun x _ => by
      by_contra hx
      exact hall ⟨x, hx⟩)
  obtain ⟨w, ⟨hwO, hwc⟩, _⟩ := htr q (q * h)
  have hqw : q = w := hwc.eq_of_left hfix
  rw [← hqw, mem_orbitSet] at hwO
  apply hh
  have e : h = ((q * h)⁻¹ * q)⁻¹ := by group
  rw [e]
  exact Subgroup.inv_mem _ hwO

end ExchangeTranslation

end CayleyPGroupTimesTwo
