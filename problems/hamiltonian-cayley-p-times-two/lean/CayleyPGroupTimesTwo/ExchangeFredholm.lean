import CayleyPGroupTimesTwo.ExchangeFunctional

set_option autoImplicit false

/-!
# Certificate of the dual form over `F_p` (Fredholm alternative for `JointCoverAt`)

Step on `r ≥ 2`. Every edge voltage
`cVolt q x` lies in `ker φ`, of order `p = |ker φ|`, so the voltage of a labelling depends on its
edge vector only modulo `p`.

* `cVolt_pow_card`, `cVolt_zpow_congr`: `cVolt q x ^ p = 1`; exponents act modulo `p`.
* **`factorVolt_zpow_eq_of_modCount`**: an edge identity modulo `p`
  (`Σ_i c_i χ_{lab i} ≡ M χ_κ`) gives `Π_i V(lab i)^{c_i} = V(κ)^M` (the integer identity of
  `factorVolt_zpow_eq_of_edgeCover` is not needed).
* `exists_factorVolt_ne_of_span`: an `F_p`-combination of labellings equal to `χ_κ`, `V(κ) ≠ 1`,
  has a member of voltage `≠ 1`.
* **`jointCoverAt_of_annihilator`** (certificate, Fredholm over `F_p`): if every functional
  `y: Q → G → ZMod p` vanishing on all one-cycle labellings with labels in `S ∪ S⁻¹` vanishes on a
  labelling `κ` with `V(κ) ≠ 1`, then `JointCoverAt` holds at `ℓ`. With
  `not_jointCoverAt_of_functional` (obstruction) this is the dual form of step at `(N, ℓ)`.

Uniform in the groups, the labellings and the coefficients; finite-dimensional
duality over `ZMod p`; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeFredholm

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative

/-- An edge voltage has order dividing `|ker φ|`. -/
theorem cVolt_pow_card [Finite G] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (q : Q) (x : G) :
    cVolt φ s hs hker q x ^ Nat.card φ.ker = 1 := by
  apply Subtype.ext
  have hmem : (cVolt φ s hs hker q x : G) ∈ φ.ker := MonoidHom.mem_ker.2 (edgeVolt_map φ hs q x)
  have h := congrArg Subtype.val
    (pow_card_eq_one' (x := (⟨(cVolt φ s hs hker q x : G), hmem⟩ : φ.ker)))
  simpa using h

/-- Exponents of an edge voltage act modulo `|ker φ|`. -/
theorem cVolt_zpow_congr [Finite G] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (q : Q) (x : G) (e e' : ℤ)
    (h : (e : ZMod (Nat.card φ.ker)) = e') :
    cVolt φ s hs hker q x ^ e = cVolt φ s hs hker q x ^ e' := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub e e' _).1 h
  have he : e' = e + (Nat.card φ.ker : ℤ) * k := by omega
  rw [he, zpow_add, zpow_mul, zpow_natCast, cVolt_pow_card, one_zpow, mul_one]

/-- **Edge identity modulo `p`.** -/
theorem factorVolt_zpow_eq_of_modCount [Fintype Q] [Finite G] [DecidableEq G] {ι : Type}
    (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (I : Finset ι) (lab : ι → Q → G) (c : ι → ℤ) (κ : Q → G) (M : ℤ)
    (hcov : ∀ q x, ((∑ i ∈ I, (if lab i q = x then c i else 0) : ℤ) : ZMod (Nat.card φ.ker)) =
      ((if κ q = x then M else 0 : ℤ) : ZMod (Nat.card φ.ker))) :
    ∏ i ∈ I, factorVolt φ s hs hker (lab i) ^ c i = factorVolt φ s hs hker κ ^ M := by
  have : Fintype G := Fintype.ofFinite G
  unfold factorVolt
  simp_rw [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun q _ => ?_)
  set F := cVolt φ s hs hker q with hF
  have hinner : ∀ x, ∏ i ∈ I with lab i q = x, F (lab i q) ^ c i =
      F x ^ (∑ i ∈ I, (if lab i q = x then c i else 0)) := by
    intro x
    rw [← Finset.sum_filter, zpow_finset_sum]
    exact Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun i => lab i q) (t := Finset.univ)
    (fun i _ => Finset.mem_univ _)]
  simp_rw [hinner]
  rw [Finset.prod_congr rfl (fun x _ => cVolt_zpow_congr φ s hs hker q x _ _ (hcov q x))]
  rw [Finset.prod_eq_single (κ q) (fun x _ hx => by rw [if_neg (Ne.symm hx), zpow_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]

/-- An `F_p`-combination of labellings equal to `χ_κ` with `V(κ) ≠ 1` has a member of voltage
`≠ 1`. -/
theorem exists_factorVolt_ne_of_span [Fintype Q] [Finite G] [DecidableEq G] {ι : Type}
    (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    [NeZero (Nat.card φ.ker)] (I : Finset ι) (lab : ι → Q → G) (c : ι → ZMod (Nat.card φ.ker))
    (κ : Q → G) (hκ : factorVolt φ s hs hker κ ≠ 1)
    (hcov : ∀ q x, ∑ i ∈ I, (if lab i q = x then c i else 0) = if κ q = x then 1 else 0) :
    ∃ i ∈ I, factorVolt φ s hs hker (lab i) ≠ 1 := by
  by_contra hall
  push Not at hall
  apply hκ
  have h := factorVolt_zpow_eq_of_modCount φ s hs hker I lab (fun i => ((c i).val : ℤ)) κ 1
    (fun q x => by
      push_cast
      rw [← hcov q x]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> simp)
  rw [zpow_one] at h
  rw [← h]
  exact Finset.prod_eq_one (fun i hi => by rw [hall i hi, one_zpow])

/-- **Certificate over `F_p` (Fredholm).** If every functional vanishing on all one-cycle
labellings with labels in `S ∪ S⁻¹` vanishes on a labelling `κ` with `V(κ) ≠ 1`, then
`JointCoverAt` holds at `ℓ`. -/
theorem jointCoverAt_of_annihilator [Fintype Q] [Finite G] [DecidableEq Q] [DecidableEq G]
    (φ : G →* Q) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime) (ℓ : Q → G)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ)) (κ : Q → G)
    (hκ : factorVolt φ s hs hker κ ≠ 1)
    (hann : ∀ y : Q → G → ZMod (Nat.card φ.ker),
      (∀ lab : Q → G, (∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) → IsOneCycle (succMap φ lab) →
        ∑ q, y q (lab q) = 0) → ∑ q, y q (κ q) = 0) :
    JointCoverAt (Nat.card φ.ker) φ S s hs hker ℓ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.card φ.ker).Prime := ⟨hp⟩
  set n := Nat.card φ.ker with hn
  let Λ := {lab : Q → G // (∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) ∧ IsOneCycle (succMap φ lab)}
  have : Fintype Λ := Fintype.ofFinite Λ
  let v : (Q → G) → (Q × G → ZMod n) := fun lab qx => if lab qx.1 = qx.2 then 1 else 0
  have hval : ∀ (f : Module.Dual (ZMod n) (Q × G → ZMod n)) (lab : Q → G),
      f (v lab) = ∑ q, f (fun j => if (q, lab q) = j then 1 else 0) := by
    intro f lab
    rw [LinearMap.pi_apply_eq_sum_univ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp [v]
  have hmem : v κ ∈ Submodule.span (ZMod n) (Set.range (fun l : Λ => v l.1)) := by
    by_contra hnot
    obtain ⟨f, hf, hfP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    apply hf
    have hy := hann (fun q x => f (fun j => if (q, x) = j then 1 else 0)) (fun lab hlab hc => by
      rw [← hval f lab]
      have hin : v lab ∈ Submodule.span (ZMod n) (Set.range (fun l : Λ => v l.1)) :=
        Submodule.subset_span ⟨⟨lab, hlab, hc⟩, rfl⟩
      have h0 : f (v lab) ∈ (Submodule.span (ZMod n) (Set.range (fun l : Λ => v l.1))).map f :=
        Submodule.mem_map_of_mem hin
      rw [hfP] at h0
      exact (Submodule.mem_bot _).1 h0)
    rw [hval f κ]
    exact hy
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod n)).1 hmem
  obtain ⟨l, -, hl⟩ :=
    exists_factorVolt_ne_of_span φ s hs hker Finset.univ (fun l : Λ => l.1) c κ hκ
    (fun q x => by
      have h := congrFun hc (q, x)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, mul_ite, mul_one, mul_zero] at h
      exact h)
  exact (jointCoverAt_iff φ S s hs hker hp ℓ hℓ hcyc).2 ⟨l.1, l.2.1, l.2.2, hl⟩

end ExchangeFredholm

end CayleyPGroupTimesTwo
