import RotaBinary.FullPCore

/-!
# The full-flat law: a flat of dimension three holding three vectors of every row

Four bases
of `𝔽₂⁵` and a subspace `P` of
finrank three that holds three vectors of every row admit a placement with independent column
normals. The placement is built by laws, without trial:

* **(G)** the P-parts of rows 1-3 form a grid with independent columns (`fullP_rota_three`): its
  columns give the X-entries (columns 0, 1) and the vector `q` of each row for the Y-columns; the
  P-part of row 0 and `q` are matched by `fullP_r2_two` (pairs independent, planes meeting in 0);
* **(C)** `fullP_class_law`: the two vectors off `P` of each row are ordered so that every
  Y-column receives two classes of `V ⧸ P` that differ. With `m j` the sum of the two classes of
  row `j`: if a nonzero class avoids `m 0, m 1, m 2`, every row puts that class first; otherwise
  `m 0, m 1, m 2` are pairwise distinct and row `j` puts `m (j - 1)` first. Only `m j ≠ 0` is
  checked in either case;
* The rows are reindexed by `fullP_lift` (a permutation of `Fin 2 ⊕ Fin 3 = Fin 5`) and
  `fullP_core` applies to the fixed placement `fullP_sigma`.

* `fullP_span_row`, `fullP_row_classes`, `fullP_cov`: the classes of the two vectors off `P`
  of a row are nonzero, distinct, and with their sum they exhaust `V ⧸ P`.
* **`fullP_good`**: the full-flat law.

## decide sites

`decide` only on the fixed facts `(2 : Fin 3) ≠ 0`, `(0 : Fin 3) ≠ 1`, `(1 : Fin 3) ≠ 2`
(distinctness of two numerals). `fin_cases` only on one index of `Fin 4`, `Fin 3` or `Fin 2`
(a family of constant size).
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- Three pairwise constraints on `Fin 3` leave one index. -/
theorem fullP_fin3_third {a b j j' : Fin 3} (hab : a ≠ b) (h1 : j ≠ a) (h2 : j ≠ b)
    (h3 : j' ≠ a) (h4 : j' ≠ b) : j = j' := by
  have e0 : a.val ≠ b.val := fun e => hab (Fin.ext e)
  have e1 : j.val ≠ a.val := fun e => h1 (Fin.ext e)
  have e2 : j.val ≠ b.val := fun e => h2 (Fin.ext e)
  have e3 : j'.val ≠ a.val := fun e => h3 (Fin.ext e)
  have e4 : j'.val ≠ b.val := fun e => h4 (Fin.ext e)
  have la := a.isLt
  have lb := b.isLt
  have lj := j.isLt
  have lj' := j'.isLt
  exact Fin.ext (by omega)

section Classes

variable {Q : Type*} [AddCommGroup Q] [Module (ZMod 2) Q]

/-- The order of a row: the class `z` (one of the two) first, the other, `z + m`, second. -/
theorem fullP_order (u : Fin 2 → Q) {z : Q} (hz : z = u 0 ∨ z = u 1) :
    ∃ s : Equiv.Perm (Fin 2), u (s 0) = z ∧ u (s 1) = z + (u 0 + u 1) := by
  rcases hz with rfl | rfl
  · refine ⟨1, rfl, ?_⟩
    change u 1 = u 0 + (u 0 + u 1)
    rw [← add_assoc, fullP_add_self, zero_add]
  · refine ⟨Equiv.swap 0 1, by rw [Equiv.swap_apply_left], ?_⟩
    rw [Equiv.swap_apply_right]
    rw [add_comm (u 0) (u 1), ← add_assoc, fullP_add_self, zero_add]

/-- **The class law (C)** (two-colouring of the triangle of rows 1-3). Each row `j` has two
nonzero classes `u j 0 ≠ u j 1` that with their sum exhaust the nonzero classes. The rows can be
ordered so that the three Y-columns of `fullP_sigma` receive two different classes each. -/
theorem fullP_class_law (u : Fin 3 → Fin 2 → Q) (h0 : ∀ j, u j 0 ≠ 0) (h1 : ∀ j, u j 1 ≠ 0)
    (h01 : ∀ j, u j 0 + u j 1 ≠ 0)
    (hcov : ∀ j w, w = 0 ∨ w = u j 0 ∨ w = u j 1 ∨ w = u j 0 + u j 1) :
    ∃ s : Fin 3 → Equiv.Perm (Fin 2),
      u 1 (s 1 1) ≠ u 2 (s 2 0) ∧ u 0 (s 0 0) ≠ u 2 (s 2 1) ∧ u 0 (s 0 1) ≠ u 1 (s 1 0) := by
  have pick : ∀ j w, w ≠ 0 → w ≠ u j 0 + u j 1 → w = u j 0 ∨ w = u j 1 := by
    intro j w hw hwm
    rcases hcov j w with h | h | h | h
    · exact absurd h hw
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hwm
  suffices hz : ∃ z : Fin 3 → Q, (∀ j, z j = u j 0 ∨ z j = u j 1) ∧
      z 1 + (u 1 0 + u 1 1) ≠ z 2 ∧ z 0 ≠ z 2 + (u 2 0 + u 2 1) ∧ z 0 + (u 0 0 + u 0 1) ≠ z 1 by
    obtain ⟨z, hzu, c1, c2, c3⟩ := hz
    choose s hs0 hs1 using fun j => fullP_order (u j) (hzu j)
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [hs1, hs0]
      exact c1
    · rw [hs0, hs1]
      exact c2
    · rw [hs1, hs0]
      exact c3
  by_cases hA : ∃ w, w ≠ 0 ∧ ∀ j, w ≠ u j 0 + u j 1
  · obtain ⟨w, hw0, hwm⟩ := hA
    refine ⟨fun _ => w, fun j => pick j w hw0 (hwm j), fun h => h01 1 ?_, fun h => h01 2 ?_,
      fun h => h01 0 ?_⟩
    · exact add_left_cancel (h.trans (add_zero w).symm)
    · exact (add_left_cancel ((add_zero w).trans h)).symm
    · exact add_left_cancel (h.trans (add_zero w).symm)
  · have hA' : ∀ w, w ≠ 0 → ∃ j, w = u j 0 + u j 1 := by
      intro w hw
      by_contra hc
      exact hA ⟨w, hw, fun j hj => hc ⟨j, hj⟩⟩
    have dist : ∀ a b, a ≠ b → u a 0 + u a 1 ≠ u b 0 + u b 1 := by
      intro a b hab hm
      obtain ⟨j, hj⟩ := hA' (u a 0) (h0 a)
      obtain ⟨j', hj'⟩ := hA' (u a 1) (h1 a)
      have ha0 : u a 0 ≠ u a 0 + u a 1 := fun e =>
        h1 a (add_left_cancel ((add_zero (u a 0)).trans e)).symm
      have ha1 : u a 1 ≠ u a 0 + u a 1 := fun e =>
        h0 a (add_right_cancel ((zero_add (u a 1)).trans e)).symm
      have hja : j ≠ a := fun e => ha0 (hj.trans (by rw [e]))
      have hjb : j ≠ b := fun e => ha0 (hj.trans (by rw [e, ← hm]))
      have hj'a : j' ≠ a := fun e => ha1 (hj'.trans (by rw [e]))
      have hj'b : j' ≠ b := fun e => ha1 (hj'.trans (by rw [e, ← hm]))
      have hjj := fullP_fin3_third hab hja hjb hj'a hj'b
      have he : u a 0 = u a 1 := by rw [hj, hj', hjj]
      apply h01 a
      rw [he, fullP_add_self]
    refine ⟨![u 2 0 + u 2 1, u 0 0 + u 0 1, u 1 0 + u 1 1], fun j => ?_, ?_, ?_, ?_⟩
    · fin_cases j
      · exact pick 0 _ (h01 2) (dist 2 0 (by decide))
      · exact pick 1 _ (h01 0) (dist 0 1 (by decide))
      · exact pick 2 _ (h01 1) (dist 1 2 (by decide))
    · change (u 0 0 + u 0 1) + (u 1 0 + u 1 1) ≠ u 1 0 + u 1 1
      exact fun h => h01 0 (add_right_cancel (h.trans (zero_add _).symm))
    · change u 2 0 + u 2 1 ≠ (u 1 0 + u 1 1) + (u 2 0 + u 2 1)
      exact fun h => h01 1 (add_right_cancel ((zero_add _).trans h)).symm
    · change (u 2 0 + u 2 1) + (u 0 0 + u 0 1) ≠ u 0 0 + u 0 1
      exact fun h => h01 2 (add_right_cancel (h.trans (zero_add _).symm))

end Classes

/-- The permutation of `Fin 5 = Fin 2 ⊕ Fin 3` acting by `s` on `0, 1` and by `τ` on
`2, 3, 4`. -/
def fullP_lift (s : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr s τ)

theorem fullP_lift_castAdd (s : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)) (k : Fin 2) :
    fullP_lift s τ (Fin.castAdd 3 k) = Fin.castAdd 3 (s k) := by
  rw [fullP_lift, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem fullP_lift_natAdd (s : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    fullP_lift s τ (Fin.natAdd 2 k) = Fin.natAdd 2 (τ k) := by
  rw [fullP_lift, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The vectors `2, 3, 4` of a basis of `𝔽₂⁵` lying in `P` (finrank 3) span `P`. -/
theorem fullP_span_row (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hdim : finrank (ZMod 2) P = 3)
    (v : Fin 5 → Fin 5 → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (hP : ∀ k : Fin 3, v (Fin.natAdd 2 k) ∈ P) :
    P ≤ span (ZMod 2) (Set.range ![v 2, v 3, v 4]) := by
  have hli : LinearIndependent (ZMod 2) ![v 2, v 3, v 4] := by
    have h := hv.comp (Fin.natAdd 2 : Fin 3 → Fin 5) (fun a b h => Fin.ext (by
      have h' := congrArg Fin.val h
      simp only [Fin.val_natAdd] at h'
      omega))
    have e : (v ∘ (Fin.natAdd 2 : Fin 3 → Fin 5)) = ![v 2, v 3, v 4] := by
      funext k
      fin_cases k <;> rfl
    rwa [e] at h
  have hle : span (ZMod 2) (Set.range ![v 2, v 3, v 4]) ≤ P := by
    rw [span_le, Set.range_subset_iff]
    intro k
    fin_cases k
    exacts [hP 0, hP 1, hP 2]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).ge
  rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]

/-- The classes of the vectors `0`, `1` of such a basis are nonzero and distinct. -/
theorem fullP_row_classes (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hdim : finrank (ZMod 2) P = 3) (v : Fin 5 → Fin 5 → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) (hP : ∀ k : Fin 3, v (Fin.natAdd 2 k) ∈ P) :
    P.mkQ (v 0) ≠ 0 ∧ P.mkQ (v 1) ≠ 0 ∧ P.mkQ (v 0) + P.mkQ (v 1) ≠ 0 := by
  have hs := fullP_span_row P hdim v hv hP
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact one_ne_zero (fullP_row_off v hv hs (s := 1) (t := 0)
      (by rwa [one_smul, zero_smul, add_zero])).1
  · rw [mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact one_ne_zero (fullP_row_off v hv hs (s := 0) (t := 1)
      (by rwa [one_smul, zero_smul, zero_add])).2
  · rw [← map_add, mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact one_ne_zero (fullP_row_off v hv hs (s := 1) (t := 1)
      (by rwa [one_smul, one_smul])).1

/-- With their sum, the classes of the vectors `0`, `1` of such a basis exhaust `V ⧸ P`. -/
theorem fullP_cov (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (v : Fin 5 → Fin 5 → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) (hP : ∀ k : Fin 3, v (Fin.natAdd 2 k) ∈ P)
    (w : (Fin 5 → ZMod 2) ⧸ P) :
    w = 0 ∨ w = P.mkQ (v 0) ∨ w = P.mkQ (v 1) ∨ w = P.mkQ (v 0) + P.mkQ (v 1) := by
  obtain ⟨x, rfl⟩ := P.mkQ_surjective w
  have htop := hv.span_eq_top_of_card_eq_finrank (by simp)
  have hx : x ∈ span (ZMod 2) (Set.range v) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).1 hx
  have hz : ∀ k : Fin 3, P.mkQ (v (Fin.natAdd 2 k)) = 0 := fun k => by
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hP k
  have h2 : P.mkQ (v 2) = 0 := hz 0
  have h3 : P.mkQ (v 3) = 0 := hz 1
  have h4 : P.mkQ (v 4) = 0 := hz 2
  have hq : P.mkQ x = c 0 • P.mkQ (v 0) + c 1 • P.mkQ (v 1) := by
    rw [← hc, map_sum, Fin.sum_univ_five]
    simp only [map_smul, h2, h3, h4, smul_zero, add_zero]
  rw [hq]
  rcases zmod_two_zero_or_one (c 0) with h | h <;> rcases zmod_two_zero_or_one (c 1) with h' | h'
  · left
    rw [h, h', zero_smul, zero_smul, add_zero]
  · right; right; left
    rw [h, h', zero_smul, one_smul, zero_add]
  · right; left
    rw [h, h', zero_smul, one_smul, add_zero]
  · right; right; right
    rw [h, h', one_smul, one_smul]

/-- Different classes: the sum lies off `P`. -/
theorem fullP_add_not_mem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {P : Submodule (ZMod 2) V} {x y : V} (h : P.mkQ x ≠ P.mkQ y) : x + y ∉ P := by
  intro hxy
  apply h
  rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq]
  rw [show x - y = x + y - (y + y) by abel, fullP_add_self, sub_zero]
  exact hxy

/-- **The full-flat law.** Four bases of `𝔽₂⁵` and a subspace `P` of finrank three holding three
vectors of every row (the vectors `π i 2, π i 3, π i 4` of row `i`) admit a placement with
independent column normals. -/
theorem fullP_good (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hdim : finrank (ZMod 2) P = 3) (π : Fin 4 → Equiv.Perm (Fin 5))
    (hπ : ∀ i (k : Fin 3), A i (π i (Fin.natAdd 2 k)) ∈ P) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : Fin 4 → Fin 5 → Fin 5 → ZMod 2, A₁ = fun i k => A i (π i k) :=
    ⟨_, rfl⟩
  have hli₁ : ∀ i, LinearIndependent (ZMod 2) (A₁ i) := fun i => by
    rw [hA₁]
    exact (hA i).comp _ (π i).injective
  have hP₁ : ∀ i (k : Fin 3), A₁ i (Fin.natAdd 2 k) ∈ P := fun i k => by
    rw [hA₁]
    exact hπ i k
  have hnat : Function.Injective (Fin.natAdd 2 : Fin 3 → Fin 5) := fun a b h => Fin.ext (by
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd] at h'
    omega)
  -- (G) the Rota grid of the P-parts of rows 1-3
  obtain ⟨τ, hτ⟩ := fullP_rota_three P hdim (fun j k => A₁ j.succ (Fin.natAdd 2 k))
    (fun j k => hP₁ j.succ k) (fun j => (hli₁ j.succ).comp _ hnat)
  -- (G) the matching of the P-part of row 0 with the third column q of the grid
  obtain ⟨ρ, hρli, hρmeet⟩ := fullP_r2_two P hdim
    ![fun k => A₁ 0 (Fin.natAdd 2 k), fun j => A₁ j.succ (Fin.natAdd 2 (τ j 2))]
    (fun i k => by
      fin_cases i
      · exact hP₁ 0 k
      · exact hP₁ k.succ (τ k 2))
    (fun i => by
      fin_cases i
      · exact (hli₁ 0).comp _ hnat
      · exact hτ 2)
  set δ : Equiv.Perm (Fin 3) := (ρ 1).symm.trans (ρ 0) with hδ
  have hpair : ∀ j, LinearIndependent (ZMod 2)
      ![A₁ 0 (Fin.natAdd 2 (δ j)), A₁ j.succ (Fin.natAdd 2 (τ j 2))] := by
    intro j
    have h := hρli ((ρ 1).symm j)
    have e : (fun i => ![fun k => A₁ 0 (Fin.natAdd 2 k),
        fun j => A₁ j.succ (Fin.natAdd 2 (τ j 2))] i (ρ i ((ρ 1).symm j))) =
        ![A₁ 0 (Fin.natAdd 2 (δ j)), A₁ j.succ (Fin.natAdd 2 (τ j 2))] := by
      funext i
      fin_cases i
      · rfl
      · change A₁ (ρ 1 ((ρ 1).symm j)).succ (Fin.natAdd 2 (τ (ρ 1 ((ρ 1).symm j)) 2)) =
          A₁ j.succ (Fin.natAdd 2 (τ j 2))
        rw [Equiv.apply_symm_apply]
    rwa [e] at h
  have hmeet : ∀ z, (∀ j, z ∈ span (ZMod 2)
      {A₁ 0 (Fin.natAdd 2 (δ j)), A₁ j.succ (Fin.natAdd 2 (τ j 2))}) → z = 0 := by
    intro z hz
    apply hρmeet z
    intro c
    have h := hz (ρ 1 c)
    have e : (fun i => ![fun k => A₁ 0 (Fin.natAdd 2 k),
        fun j => A₁ j.succ (Fin.natAdd 2 (τ j 2))] i (ρ i c)) =
        ![A₁ 0 (Fin.natAdd 2 (δ (ρ 1 c))), A₁ (ρ 1 c).succ (Fin.natAdd 2 (τ (ρ 1 c) 2))] := by
      funext i
      fin_cases i
      · change A₁ 0 (Fin.natAdd 2 (ρ 0 c)) = A₁ 0 (Fin.natAdd 2 (δ (ρ 1 c)))
        rw [hδ, Equiv.trans_apply, Equiv.symm_apply_apply]
      · rfl
    rw [e, Matrix.range_cons_cons_empty]
    exact h
  -- (C) the class law on rows 1-3
  obtain ⟨s, hs1, hs2, hs3⟩ := fullP_class_law
    (fun j k => P.mkQ (A₁ j.succ (Fin.castAdd 3 k)))
    (fun j => (fullP_row_classes P hdim _ (hli₁ j.succ) (hP₁ j.succ)).1)
    (fun j => (fullP_row_classes P hdim _ (hli₁ j.succ) (hP₁ j.succ)).2.1)
    (fun j => (fullP_row_classes P hdim _ (hli₁ j.succ) (hP₁ j.succ)).2.2)
    (fun j w => fullP_cov P _ (hli₁ j.succ) (hP₁ j.succ) w)
  -- the normalized frame
  let π' : Fin 4 → Equiv.Perm (Fin 5) := Fin.cases (fullP_lift 1 δ) fun j => fullP_lift (s j) (τ j)
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : Fin 4 → Fin 5 → Fin 5 → ZMod 2, A₂ = fun i k => A₁ i (π' i k) :=
    ⟨_, rfl⟩
  have hX : ∀ j (k : Fin 2), A₂ j.succ (Fin.castAdd 3 k) = A₁ j.succ (Fin.castAdd 3 (s j k)) := by
    intro j k
    rw [hA₂]
    exact congrArg (A₁ j.succ) (fullP_lift_castAdd (s j) (τ j) k)
  have hY : ∀ j (k : Fin 3), A₂ j.succ (Fin.natAdd 2 k) = A₁ j.succ (Fin.natAdd 2 (τ j k)) := by
    intro j k
    rw [hA₂]
    exact congrArg (A₁ j.succ) (fullP_lift_natAdd (s j) (τ j) k)
  have h0 : ∀ k : Fin 3, A₂ 0 (Fin.natAdd 2 k) = A₁ 0 (Fin.natAdd 2 (δ k)) := by
    intro k
    rw [hA₂]
    exact congrArg (A₁ 0) (fullP_lift_natAdd 1 δ k)
  have hli₂ : ∀ i, LinearIndependent (ZMod 2) (A₂ i) := fun i => by
    rw [hA₂]
    exact (hli₁ i).comp _ (π' i).injective
  have hP₂ : ∀ i (k : Fin 3), A₂ i (Fin.natAdd 2 k) ∈ P := by
    intro i k
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h0]
      exact hP₁ 0 _
    · rw [hY]
      exact hP₁ _ _
  have hcol : ∀ c : Fin 3, (fun j : Fin 3 => A₂ j.succ (Fin.natAdd 2 c)) =
      fun j => A₁ j.succ (Fin.natAdd 2 (τ j c)) := fun c => funext fun j => hY j c
  have hx : LinearIndependent (ZMod 2) ![A₂ 1 2, A₂ 2 2, A₂ 3 2] := by
    have e : ![A₂ 1 2, A₂ 2 2, A₂ 3 2] = fun j : Fin 3 => A₂ j.succ (Fin.natAdd 2 (0 : Fin 3)) := by
      funext j
      fin_cases j <;> rfl
    rw [e, hcol]
    exact hτ 0
  have hw : LinearIndependent (ZMod 2) ![A₂ 1 3, A₂ 2 3, A₂ 3 3] := by
    have e : ![A₂ 1 3, A₂ 2 3, A₂ 3 3] = fun j : Fin 3 => A₂ j.succ (Fin.natAdd 2 (1 : Fin 3)) := by
      funext j
      fin_cases j <;> rfl
    rw [e, hcol]
    exact hτ 1
  have hy : ∀ j : Fin 3, A₂ 0 (Fin.natAdd 2 j) = A₁ 0 (Fin.natAdd 2 (δ j)) ∧
      A₂ j.succ (Fin.natAdd 2 (2 : Fin 3)) = A₁ j.succ (Fin.natAdd 2 (τ j 2)) :=
    fun j => ⟨h0 j, hY j 2⟩
  have e02 : A₂ 0 2 = A₁ 0 (Fin.natAdd 2 (δ 0)) := (hy 0).1
  have e03 : A₂ 0 3 = A₁ 0 (Fin.natAdd 2 (δ 1)) := (hy 1).1
  have e04 : A₂ 0 4 = A₁ 0 (Fin.natAdd 2 (δ 2)) := (hy 2).1
  have e14 : A₂ 1 4 = A₁ 1 (Fin.natAdd 2 (τ 0 2)) := (hy 0).2
  have e24 : A₂ 2 4 = A₁ 2 (Fin.natAdd 2 (τ 1 2)) := (hy 1).2
  have e34 : A₂ 3 4 = A₁ 3 (Fin.natAdd 2 (τ 2 2)) := (hy 2).2
  have hc2 : A₂ 2 1 + A₂ 3 0 ∉ P := by
    apply fullP_add_not_mem
    rw [show A₂ 2 1 = A₁ 2 (Fin.castAdd 3 (s 1 1)) from hX 1 1,
      show A₂ 3 0 = A₁ 3 (Fin.castAdd 3 (s 2 0)) from hX 2 0]
    exact hs1
  have hc3 : A₂ 1 0 + A₂ 3 1 ∉ P := by
    apply fullP_add_not_mem
    rw [show A₂ 1 0 = A₁ 1 (Fin.castAdd 3 (s 0 0)) from hX 0 0,
      show A₂ 3 1 = A₁ 3 (Fin.castAdd 3 (s 2 1)) from hX 2 1]
    exact hs2
  have hc4 : A₂ 1 1 + A₂ 2 0 ∉ P := by
    apply fullP_add_not_mem
    rw [show A₂ 1 1 = A₁ 1 (Fin.castAdd 3 (s 0 1)) from hX 0 1,
      show A₂ 2 0 = A₁ 2 (Fin.castAdd 3 (s 1 0)) from hX 1 0]
    exact hs3
  have hgood := fullP_core A₂ P hdim hli₂ hP₂ hx hw
    (by rw [e02, e14]; exact hpair 0) (by rw [e03, e24]; exact hpair 1)
    (by rw [e04, e34]; exact hpair 2)
    (fun z h2 h3 h4 => by
      rw [e02, e14] at h2
      rw [e03, e24] at h3
      rw [e04, e34] at h4
      refine hmeet z fun j => ?_
      fin_cases j
      exacts [h2, h3, h4])
    hc2 hc3 hc4
  refine ⟨fun i => π i * π' i * fullP_sigma i, ?_⟩
  subst hA₂
  subst hA₁
  exact hgood

end RotaBinary
