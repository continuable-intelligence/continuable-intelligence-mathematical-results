import RotaBinary.RungTwo

/-!
# Chow's descent over the field with two elements

Chow (Reduction of Rota's basis conjecture to a problem on three bases, SIAM J. Discrete Math. 23
(2009) 369-371), Conjecture 2 with "3" replaced by `k` (his `C(k)`, before Theorem 4): "Let M be a
matroid of rank n on kn elements that is a disjoint union of k bases. Let I1, I2..., In be
disjoint independent sets of M, with 0 ≤ |Ii| ≤ k for all i. Then there exists an n × k grid G
containing each element of M exactly once, such that for every i the elements of Ii appear in the
ith row of G and such that every column of G is a basis of M."

`ChowAt k n` is this sentence for vector matroids over `ZMod 2` of rank `n`: the elements are a
finite type `E` labelled by `φ : E → 𝔽₂ⁿ`, the `k` bases are the classes of `β : E → ι` with
`card ι = k` (each class has `n` elements and is independent), the sets `Ii` are the classes
`row x = some i`. The grid is the bijection `x ↦ (R x, C x)` onto `Fin n × ι`.

`vectorStatementAt_of_chowAt`: Chow's proof of his Theorems 3 and 4 (descent on
`μ(β, τ) = ∑_{i ≠ j} |βi ∩ τj|`), at one rank `n`: `C(k)` at rank `n` gives Rota's basis
conjecture for `𝔽₂ⁿ` whenever `2 ≤ k ≤ n`.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- **Chow's `C(k)` at rank `n`** over `ZMod 2`, vector form. -/
def ChowAt (k n : ℕ) : Prop :=
  ∀ (E ι : Type) [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι],
    Fintype.card ι = k →
    ∀ (φ : E → Fin n → ZMod 2) (β : E → ι),
      (∀ l, #{x | β x = l} = n ∧ LinearIndepOn (ZMod 2) φ {x | β x = l}) →
      ∀ row : E → Option (Fin n),
        (∀ r, #{x | row x = some r} ≤ k) →
        (∀ r, LinearIndepOn (ZMod 2) φ {x | row x = some r}) →
        ∃ (R : E → Fin n) (C : E → ι),
          (∀ x r, row x = some r → R x = r) ∧
          Function.Bijective (fun x => (R x, C x)) ∧
          ∀ l, LinearIndepOn (ZMod 2) φ {x | C x = l}

variable {n : ℕ}

/-- A family of independent classes of the `n * n` positions of `𝔽₂ⁿ` partitioned into `n`
classes: every class has exactly `n` elements. -/
theorem card_class_eq (v : Fin n × Fin n → Fin n → ZMod 2) (b : Fin n × Fin n → Fin n)
    (hb : ∀ l, LinearIndepOn (ZMod 2) v {x | b x = l}) (l : Fin n) : #{x | b x = l} = n := by
  have hle : ∀ m, #{x | b x = m} ≤ n := by
    intro m
    have h := (hb m).fintype_card_le_finrank
    rw [Module.finrank_fin_fun] at h
    simpa [Set.coe_ofPred, Fintype.card_subtype] using h
  have hsum : ∑ m, #{x | b x = m} = n * n := by
    rw [← card_eq_sum_card_fiberwise (f := b) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
    simp
  by_contra hne
  have hlt : ∑ m, #{x | b x = m} < ∑ _m : Fin n, n :=
    Finset.sum_lt_sum (fun m _ => hle m) ⟨l, mem_univ _, lt_of_le_of_ne (hle l) hne⟩
  simp [hsum] at hlt

/-- The state of Chow's descent for the rows `B`: a partition of the positions `(r, p)` into
independent classes `bIdx` (bases) and a labelling `tIdx` injective on every row (transversals). -/
structure DoublePartition (B : Fin n → Fin n → Fin n → ZMod 2) where
  bIdx : Fin n × Fin n → Fin n
  tIdx : Fin n × Fin n → Fin n
  bind : ∀ l, LinearIndepOn (ZMod 2) (fun x : Fin n × Fin n => B x.1 x.2) {x | bIdx x = l}
  tinj : ∀ r p p', tIdx (r, p) = tIdx (r, p') → p = p'

/-- Chow's `μ`: the positions whose basis and transversal differ. -/
def DoublePartition.mism {B : Fin n → Fin n → Fin n → ZMod 2} (D : DoublePartition B) :
    Finset (Fin n × Fin n) :=
  {x | D.bIdx x ≠ D.tIdx x}

/-- `μ = 0` gives the grid: transversal `j` is basis `j`. -/
theorem grid_of_mism_eq_empty {B : Fin n → Fin n → Fin n → ZMod 2} (D : DoublePartition B)
    (h : D.mism = ∅) :
    ∃ σ : Fin n → Equiv.Perm (Fin n), ∀ j, LinearIndependent (ZMod 2) fun i => B i (σ i j) := by
  have hbij : ∀ r, Function.Bijective fun p => D.tIdx (r, p) := fun r =>
    Finite.injective_iff_bijective.1 fun p p' hp => D.tinj r p p' hp
  refine ⟨fun r => (Equiv.ofBijective _ (hbij r)).symm, fun j => ?_⟩
  have ht : ∀ r, D.tIdx (r, (Equiv.ofBijective _ (hbij r)).symm j) = j := fun r =>
    (Equiv.ofBijective _ (hbij r)).apply_symm_apply j
  have hb : ∀ x, D.bIdx x = D.tIdx x := by
    intro x
    by_contra hx
    have : x ∈ D.mism := by simp [DoublePartition.mism, hx]
    simp [h] at this
  let f : Fin n → {x : Fin n × Fin n | D.bIdx x = j} := fun r =>
    ⟨(r, (Equiv.ofBijective _ (hbij r)).symm j), by
      change D.bIdx _ = j; rw [hb, ht]⟩
  have hf : Function.Injective f := by
    intro r r' hr
    have := congrArg (fun x => x.1.1) hr
    simpa [f] using this
  exact (D.bind j).comp f hf

/-- **One step of Chow's descent.** -/
theorem exists_mism_lt {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (hC : ChowAt k n)
    {B : Fin n → Fin n → Fin n → ZMod 2} (hB : ∀ i, LinearIndependent (ZMod 2) (B i))
    (D : DoublePartition B) (p0 : Fin n × Fin n) (hp0 : p0 ∈ D.mism) :
    ∃ D' : DoublePartition B, #D'.mism < #D.mism := by
  classical
  have hp0' : D.bIdx p0 ≠ D.tIdx p0 := by simpa [DoublePartition.mism] using hp0
  -- the set `K` of `k` indices containing the basis and the transversal of `p0`
  obtain ⟨K, hsub, -, hK⟩ := exists_subsuperset_card_eq (s := {D.bIdx p0, D.tIdx p0})
    (t := (univ : Finset (Fin n))) (n := k) (subset_univ _)
    (by rw [card_pair hp0']; exact hk2) (by simpa using hkn)
  have hiK : D.bIdx p0 ∈ K := hsub (by simp)
  have hjK : D.tIdx p0 ∈ K := hsub (by simp)
  let v : Fin n × Fin n → Fin n → ZMod 2 := fun x => B x.1 x.2
  let E := {x : Fin n × Fin n // D.bIdx x ∈ K}
  let ι := {l : Fin n // l ∈ K}
  have hι : Fintype.card ι = k := by simp [ι, hK]
  let φ : E → Fin n → ZMod 2 := fun x => v x.1
  let β : E → ι := fun x => ⟨D.bIdx x.1, x.2⟩
  let row : E → Option (Fin n) := fun x => if D.tIdx x.1 ∈ K then some x.1.1 else none
  -- the classes of `β` are the bases `bIdx = l`, `l ∈ K`
  have hβ : ∀ l, #{x | β x = l} = n ∧ LinearIndepOn (ZMod 2) φ {x | β x = l} := by
    intro l
    have hind : LinearIndepOn (ZMod 2) φ {x | β x = l} := by
      let f : {x | β x = l} → {x : Fin n × Fin n | D.bIdx x = l.1} := fun x =>
        ⟨x.1.1, show D.bIdx x.1.1 = l.1 from congrArg Subtype.val (show β x.1 = l from x.2)⟩
      have hf : Function.Injective f := by
        intro x y hxy
        exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hxy))
      exact (D.bind l.1).comp f hf
    refine ⟨?_, hind⟩
    refine Eq.trans ?_ (card_class_eq v D.bIdx D.bind l.1)
    refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
      (fun y hy => ?_)
    · simp only [mem_filter, mem_univ, true_and, β] at hx ⊢
      rw [← hx]
    · simp only [mem_filter, mem_univ, true_and] at hy
      exact ⟨⟨y, hy ▸ l.2⟩, by simp [β, hy], rfl⟩
  -- the rows: elements of `S ∩ T`, at most `k` per row, independent
  have hrowpos : ∀ x r, row x = some r → x.1.1 = r ∧ D.tIdx x.1 ∈ K := by
    intro x r hx
    by_cases ht : D.tIdx x.1 ∈ K
    · simp only [row, if_pos ht, Option.some.injEq] at hx
      exact ⟨hx, ht⟩
    · simp [row, ht] at hx
  have hrowcard : ∀ r, #{x | row x = some r} ≤ k := by
    intro r
    rw [← hK]
    refine card_le_card_of_injOn (fun x : E => D.tIdx x.1) ?_ ?_
    · intro x hx
      exact (hrowpos x r (by simpa using hx)).2
    · intro x hx y hy hxy
      have hx' := hrowpos x r (by simpa using hx)
      have hy' := hrowpos y r (by simpa using hy)
      have hx1 : x.1 = (r, x.1.2) := Prod.ext hx'.1 rfl
      have hy1 : y.1 = (r, y.1.2) := Prod.ext hy'.1 rfl
      have h2 : x.1.2 = y.1.2 := D.tinj r _ _ (by
        simp only at hxy
        rw [← hx1, ← hy1]
        exact hxy)
      exact Subtype.ext (Prod.ext (hx'.1.trans hy'.1.symm) h2)
  have hrowind : ∀ r, LinearIndepOn (ZMod 2) φ {x | row x = some r} := by
    intro r
    let g : {x | row x = some r} → Fin n := fun x => x.1.1.2
    have hg : Function.Injective g := by
      intro x y hxy
      have hx' := hrowpos x.1 r x.2
      have hy' := hrowpos y.1 r y.2
      exact Subtype.ext (Subtype.ext (Prod.ext (hx'.1.trans hy'.1.symm) hxy))
    have hfun : (fun x : {x | row x = some r} => φ x) = B r ∘ g := by
      funext x
      simp only [φ, v, g, Function.comp_apply]
      rw [(hrowpos x.1 r x.2).1]
    unfold LinearIndepOn
    rw [hfun]
    exact (hB r).comp g hg
  obtain ⟨R, C, hR, hbij, hcol⟩ := hC E ι hι φ β hβ row hrowcard hrowind
  -- the new bases: `C` on the classes in `K`
  let bIdx' : Fin n × Fin n → Fin n := fun y =>
    if h : D.bIdx y ∈ K then (C ⟨y, h⟩).1 else D.bIdx y
  have hb'K : ∀ y, D.bIdx y ∈ K → bIdx' y ∈ K := by
    intro y h
    simp only [bIdx', dif_pos h]
    exact (C ⟨y, h⟩).2
  have hb'nK : ∀ y, D.bIdx y ∉ K → bIdx' y = D.bIdx y := by
    intro y h
    simp only [bIdx', dif_neg h]
  -- in a row `r`, positions of `S ∩ T` (`Q`), of `T` (`P`), the rest of `T` (`L`)
  let Q : Fin n → Finset (Fin n) := fun r => {p | D.bIdx (r, p) ∈ K ∧ D.tIdx (r, p) ∈ K}
  let P : Fin n → Finset (Fin n) := fun r => {p | D.tIdx (r, p) ∈ K}
  let L : Fin n → Finset (Fin n) := fun r => P r \ Q r
  let W : Fin n → Finset (Fin n) := fun r => K \ (Q r).image fun p => bIdx' (r, p)
  have hQrow : ∀ r p (hp : p ∈ Q r), row ⟨(r, p), (mem_filter.1 hp).2.1⟩ = some r := by
    intro r p hp
    simp only [row, if_pos (mem_filter.1 hp).2.2]
  have hinjQ : ∀ r, Set.InjOn (fun p => bIdx' (r, p)) (Q r) := by
    intro r p hp p' hp' h
    have hp1 := (mem_filter.1 hp).2.1
    have hp1' := (mem_filter.1 hp').2.1
    simp only [bIdx', dif_pos hp1, dif_pos hp1'] at h
    have hC' : C ⟨(r, p), hp1⟩ = C ⟨(r, p'), hp1'⟩ := Subtype.ext h
    have hR1 := hR _ r (hQrow r p hp)
    have hR2 := hR _ r (hQrow r p' hp')
    have := hbij.1 (a₁ := ⟨(r, p), hp1⟩) (a₂ := ⟨(r, p'), hp1'⟩) (by
      simp only [Prod.mk.injEq]
      exact ⟨hR1.trans hR2.symm, hC'⟩)
    exact congrArg (fun x : E => x.1.2) this
  have hPcard : ∀ r, #(P r) = k := by
    intro r
    have hbijr : Function.Bijective fun p => D.tIdx (r, p) :=
      Finite.injective_iff_bijective.1 fun p p' hp => D.tinj r p p' hp
    rw [← hK, ← card_image_of_injective _ hbijr.1]
    congr 1
    ext l
    simp only [mem_image, mem_filter, mem_univ, true_and, P]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hl
      obtain ⟨p, hp⟩ := hbijr.2 l
      exact ⟨p, by rw [show D.tIdx (r, p) = l from hp]; exact hl, hp⟩
  have hQP : ∀ r, Q r ⊆ P r := by
    intro r p hp
    simp only [mem_filter, mem_univ, true_and, Q, P] at hp ⊢
    exact hp.2
  have hLW : ∀ r, #(L r) = #(W r) := by
    intro r
    have h1 : #(L r) = k - #(Q r) := by
      simp only [L]
      rw [card_sdiff_of_subset (hQP r), hPcard]
    have himg : (Q r).image (fun p => bIdx' (r, p)) ⊆ K := by
      intro l hl
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hl
      exact hb'K _ (mem_filter.1 hp).2.1
    have h2 : #(W r) = k - #(Q r) := by
      simp only [W]
      rw [card_sdiff_of_subset himg, hK, card_image_of_injOn (hinjQ r)]
    rw [h1, h2]
  have hε : ∀ r, Nonempty (L r ≃ W r) := fun r =>
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hLW r])⟩
  let ε : ∀ r, L r ≃ W r := fun r => (hε r).some
  -- the new transversals
  let tIdx' : Fin n × Fin n → Fin n := fun y =>
    if y.2 ∈ Q y.1 then bIdx' y else if h : y.2 ∈ L y.1 then (ε y.1 ⟨y.2, h⟩).1 else D.tIdx y
  have htQ : ∀ r p, p ∈ Q r → tIdx' (r, p) = bIdx' (r, p) := by
    intro r p hp
    simp only [tIdx', if_pos hp]
  have htL : ∀ r p (h : p ∈ L r), tIdx' (r, p) = (ε r ⟨p, h⟩).1 := by
    intro r p h
    have hq : p ∉ Q r := (mem_sdiff.1 h).2
    simp only [tIdx', if_neg hq, dif_pos h]
  have htP : ∀ r p, p ∉ P r → tIdx' (r, p) = D.tIdx (r, p) := by
    intro r p hp
    have hq : p ∉ Q r := fun h => hp (hQP r h)
    have hl : p ∉ L r := fun h => hp (mem_sdiff.1 h).1
    simp only [tIdx', if_neg hq, dif_neg hl]
  have hcases : ∀ r p, p ∈ Q r ∨ p ∈ L r ∨ p ∉ P r := by
    intro r p
    by_cases hq : p ∈ Q r
    · exact Or.inl hq
    · by_cases hpp : p ∈ P r
      · exact Or.inr (Or.inl (mem_sdiff.2 ⟨hpp, hq⟩))
      · exact Or.inr (Or.inr hpp)
  -- values: on `Q` in the image of `Q`, on `L` in `W`, outside `P` outside `K`
  have hvQ : ∀ r p, p ∈ Q r → tIdx' (r, p) ∈ (Q r).image fun p => bIdx' (r, p) := by
    intro r p hp
    rw [htQ r p hp]
    exact mem_image_of_mem _ hp
  have hvL : ∀ r p (h : p ∈ L r), tIdx' (r, p) ∈ W r := by
    intro r p h
    rw [htL r p h]
    exact (ε r ⟨p, h⟩).2
  have hvP : ∀ r p, p ∉ P r → tIdx' (r, p) ∉ K := by
    intro r p hp
    rw [htP r p hp]
    simpa [P] using hp
  have hQK : ∀ r p, p ∈ Q r → tIdx' (r, p) ∈ K := by
    intro r p hp
    rw [htQ r p hp]
    exact hb'K _ (mem_filter.1 hp).2.1
  have hWK : ∀ r l, l ∈ W r → l ∈ K := fun r l hl => (mem_sdiff.1 hl).1
  have hWQ : ∀ r l, l ∈ W r → l ∉ (Q r).image fun p => bIdx' (r, p) :=
    fun r l hl => (mem_sdiff.1 hl).2
  have tinj' : ∀ r p p', tIdx' (r, p) = tIdx' (r, p') → p = p' := by
    intro r p p' h
    rcases hcases r p with hp | hp | hp <;> rcases hcases r p' with hp' | hp' | hp'
    · rw [htQ r p hp, htQ r p' hp'] at h
      exact hinjQ r hp hp' h
    · exact absurd (h ▸ hvQ r p hp) (hWQ r _ (hvL r p' hp'))
    · exact absurd (h ▸ hQK r p hp) (hvP r p' hp')
    · exact absurd (h.symm ▸ hvQ r p' hp') (hWQ r _ (hvL r p hp))
    · rw [htL r p hp, htL r p' hp'] at h
      have := (ε r).injective (Subtype.ext h)
      exact congrArg Subtype.val this
    · exact absurd (h ▸ hWK r _ (hvL r p hp)) (hvP r p' hp')
    · exact absurd (h.symm ▸ hQK r p' hp') (hvP r p hp)
    · exact absurd (h.symm ▸ hWK r _ (hvL r p' hp')) (hvP r p hp)
    · rw [htP r p hp, htP r p' hp'] at h
      exact D.tinj r p p' h
  have bind' : ∀ l, LinearIndepOn (ZMod 2) (fun x : Fin n × Fin n => B x.1 x.2)
      {x | bIdx' x = l} := by
    intro l
    by_cases hl : l ∈ K
    · have hin : ∀ y, bIdx' y = l → D.bIdx y ∈ K := by
        intro y hy
        by_contra hy'
        rw [hb'nK y hy'] at hy
        exact hy' (hy ▸ hl)
      let g : {x | bIdx' x = l} → {x : E | C x = ⟨l, hl⟩} := fun y =>
        ⟨⟨y.1, hin y.1 y.2⟩, by
          have h := y.2
          simp only [Set.mem_ofPred_eq, bIdx', dif_pos (hin y.1 y.2)] at h ⊢
          exact Subtype.ext h⟩
      have hg : Function.Injective g := by
        intro y y' hyy
        exact Subtype.ext (congrArg (fun z => z.1.1) hyy)
      exact (hcol ⟨l, hl⟩).comp g hg
    · have hout : ∀ y, bIdx' y = l → D.bIdx y = l := by
        intro y hy
        by_cases hy' : D.bIdx y ∈ K
        · exact absurd (hy ▸ hb'K y hy') hl
        · rw [← hb'nK y hy', hy]
      let g : {x | bIdx' x = l} → {x : Fin n × Fin n | D.bIdx x = l} := fun y =>
        ⟨y.1, hout y.1 y.2⟩
      have hg : Function.Injective g := by
        intro y y' hyy
        exact Subtype.ext (congrArg (fun z => z.1) hyy)
      exact (D.bind l).comp g hg
  let D' : DoublePartition B := ⟨bIdx', tIdx', bind', tinj'⟩
  refine ⟨D', lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem hp0)⟩
  intro y hy
  have hy' : bIdx' y ≠ tIdx' y := by simpa [DoublePartition.mism, D'] using hy
  obtain ⟨r, p⟩ := y
  have hp0Q : p0.2 ∈ Q p0.1 := by simp [Q, hiK, hjK]
  rcases hcases r p with hp | hp | hp
  · exact absurd (htQ r p hp).symm hy'
  · have hq : p ∉ Q r := (mem_sdiff.1 hp).2
    have hP : D.tIdx (r, p) ∈ K := by simpa [P] using (mem_sdiff.1 hp).1
    have hbK : D.bIdx (r, p) ∉ K := fun h => hq (by simp [Q, h, hP])
    refine mem_erase.2 ⟨fun he => hq (by subst he; exact hp0Q), ?_⟩
    simp only [DoublePartition.mism, mem_filter, mem_univ, true_and]
    exact fun he => hbK (he ▸ hP)
  · have hP : D.tIdx (r, p) ∉ K := by simpa [P] using hp
    refine mem_erase.2 ⟨fun he => hp (by subst he; exact hQP _ hp0Q), ?_⟩
    simp only [DoublePartition.mism, mem_filter, mem_univ, true_and]
    by_cases hbK : D.bIdx (r, p) ∈ K
    · exact fun he => hP (he ▸ hbK)
    · rw [htP r p hp, hb'nK _ hbK] at hy'
      exact hy'

/-- **Chow's descent** (Theorems 3 and 4 of Chow, SIAM J. Discrete Math. 23 (2009) 369-371, at one
rank, over `ZMod 2`): `C(k)` at rank `n` gives Rota's basis conjecture for `𝔽₂ⁿ`, `2 ≤ k ≤ n`. -/
theorem vectorStatementAt_of_chowAt {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (hC : ChowAt k n) :
    VectorStatementAt n := by
  intro B hB
  -- the start: the rows are the bases, the labels the transversals
  let D0 : DoublePartition B :=
    { bIdx := fun x => x.1
      tIdx := fun x => x.2
      bind := fun l => by
        let g : {x : Fin n × Fin n | x.1 = l} → Fin n := fun x => x.1.2
        have hg : Function.Injective g := fun x y h =>
          Subtype.ext (Prod.ext (x.2.trans y.2.symm) h)
        have hfun : (fun x : {x : Fin n × Fin n | x.1 = l} => B x.1.1 x.1.2) = B l ∘ g := by
          funext x
          simp only [g, Function.comp_apply]
          rw [show x.1.1 = l from x.2]
        unfold LinearIndepOn
        rw [hfun]
        exact (hB l).comp g hg
      tinj := fun _ _ _ h => h }
  suffices h : ∀ m, ∀ D : DoublePartition B, #D.mism = m →
      ∃ σ : Fin n → Equiv.Perm (Fin n), ∀ j, LinearIndependent (ZMod 2) fun i => B i (σ i j) from
    h _ D0 rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D hD
    by_cases he : D.mism = ∅
    · exact grid_of_mism_eq_empty D he
    · obtain ⟨p0, hp0⟩ := nonempty_iff_ne_empty.2 he
      obtain ⟨D', hD'⟩ := exists_mism_lt hk2 hkn hC hB D p0 hp0
      exact ih _ (hD ▸ hD') D' rfl

end RotaBinary
