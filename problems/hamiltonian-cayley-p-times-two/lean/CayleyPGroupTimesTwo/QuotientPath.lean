import CayleyPGroupTimesTwo.PathRung
import CayleyPGroupTimesTwo.MixedRotation

set_option autoImplicit false

/-!
# A Hamiltonian path of a quotient that leaves a proper subgroup at its last step

`exists_path_of_quotient`: let `p` be an odd prime, `P` a finite `p`-group, `N ◁ P`, `K` a proper
subgroup with `N ≤ K`, and `E ⊆ P` generating `P` modulo `N`. Then there are `n = |P / N| ≥ 2` and
labels `y 0, …, y (n - 2) ∈ E ∪ E⁻¹` whose prefix products lie in pairwise distinct cosets of `N`
and end outside `K`.

Witte's theorem (`main_pgroup`) gives a Hamiltonian cycle of the quotient Cayley graph
`Cay(P / N; E N / N)` as a label word `s`. Its prefix products run through all of `P / N`, so some
label `s i₀` lies outside `K / N` (else `K / N = P / N`); the rotation of the cycle that starts
right after the step `i₀` ends at `(s i₀)⁻¹ ∉ K / N`; the labels are lifted to `E ∪ E⁻¹`. Uniform
in `p`, `P`, `N`, `K`, `E`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **A Hamiltonian path of `P / N` with its last vertex outside `K`.** -/
theorem exists_path_of_quotient {p : ℕ} [hpf : Fact p.Prime] (hp2 : p ≠ 2) {P : Type} [Group P]
    [Finite P] (hP : IsPGroup p P) (N K : Subgroup P) [hN : N.Normal] (hNK : N ≤ K)
    (hK : K ≠ ⊤) (E : Set P) (hE : Subgroup.closure E ⊔ N = ⊤) :
    ∃ n : ℕ, 2 ≤ n ∧ Nat.card P = n * Nat.card N ∧ ∃ y : ℕ → P,
      (∀ j, j + 1 < n → y j ∈ E ∨ (y j)⁻¹ ∈ E) ∧
      (∀ i j, i < n → j < n → walkProd y i * (walkProd y j)⁻¹ ∈ N → i = j) ∧
      walkProd y (n - 1) ∉ K := by
  classical
  set Q := P ⧸ N with hQdef
  let _ : Fintype Q := Fintype.ofFinite Q
  set F : P →* Q := QuotientGroup.mk' N with hFdef
  have hFsurj : Function.Surjective F := QuotientGroup.mk'_surjective N
  have hQ : IsPGroup p Q := hP.to_quotient N
  set n := Fintype.card Q with hndef
  have hcard : Nat.card P = n * Nat.card N := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, hndef, Nat.card_eq_fintype_card]
  -- `P / N` is a nontrivial `p`-group, so `n ≥ p ≥ 3`
  have hNtop : N ≠ ⊤ := fun h => hK (top_le_iff.1 (h ▸ hNK))
  have hn1 : 1 < n := by
    obtain ⟨g, hg⟩ : ∃ g : P, g ∉ N := by
      by_contra h
      push Not at h
      exact hNtop (eq_top_iff.2 fun g _ => h g)
    rw [hndef, Fintype.one_lt_card_iff]
    refine ⟨F g, 1, fun h => hg ?_⟩
    rwa [hFdef, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h
  have hp3 : 3 ≤ p := by
    have := hpf.out.two_le
    omega
  have hn3 : 3 ≤ n := by
    obtain ⟨k, hk⟩ := hQ.exists_card_eq
    rw [Nat.card_eq_fintype_card, ← hndef] at hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk
      omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hpf.out.pos (Nat.one_le_iff_ne_zero.2 hk0)
      _ = n := hk.symm
  -- the quotient Cayley graph is connected
  set T : Set Q := F '' E with hTdef
  have hTcl : Subgroup.closure T = ⊤ := by
    rw [hTdef, ← MonoidHom.map_closure]
    have h1 := congrArg (Subgroup.map F) hE
    rw [Subgroup.map_sup, hFdef, QuotientGroup.map_mk'_self, sup_bot_eq,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at h1
    exact h1
  have hconn : (mulCayley T).Connected := (connected_iff_closure_eq_top T).2 hTcl
  obtain ⟨s, hs⟩ := exists_isHamWord_of_hasHamiltonianCycle
    (main_pgroup p hpf.out Q hQ hn3 T hconn)
  -- some label of the cycle lies outside `K / N`
  set Kb := K.map F with hKbdef
  have hKmem : ∀ g : P, F g ∈ Kb → g ∈ K := by
    intro g hg
    obtain ⟨k, hk, hkg⟩ := hg
    have h1 : k⁻¹ * g ∈ N := by
      rw [← QuotientGroup.eq]
      exact hkg
    have h2 := K.mul_mem hk (hNK h1)
    rwa [mul_inv_cancel_left] at h2
  obtain ⟨i₀, hi₀, hsi₀⟩ : ∃ i₀, i₀ < n ∧ s i₀ ∉ Kb := by
    by_contra hall
    push Not at hall
    have hpre : ∀ j, j ≤ n → walkProd s j ∈ Kb := by
      intro j
      induction j with
      | zero => intro _; exact Kb.one_mem
      | succ j ih =>
        intro hj
        rw [walkProd_succ]
        exact Kb.mul_mem (ih (by omega)) (hall j (by omega))
    let f : Fin n → Q := fun j => walkProd s j
    have hfinj : Function.Injective f := by
      intro a b hab
      exact Fin.ext (hs.inj a b a.2 b.2 hab)
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp [hndef]⟩
    apply hK
    rw [eq_top_iff]
    intro g _
    obtain ⟨j, hj⟩ := hfbij.2 (F g)
    apply hKmem
    rw [← hj]
    exact hpre j (by omega)
  -- the periodic extension of the cycle and its rotation after the step `i₀`
  set s' : ℕ → Q := fun j => s (j % n) with hs'def
  have hs'per : ∀ j, s' (j + n) = s' j := by
    intro j
    simp only [hs'def, Nat.add_mod_right]
  have hs'pre : ∀ j, j ≤ n → walkProd s' j = walkProd s j := by
    intro j hj
    refine walkProd_congr (fun i hi => ?_)
    simp only [hs'def]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hs'close : (MonoidHom.id Q) (walkProd s' n) = 1 := by
    rw [MonoidHom.id_apply, hs'pre n le_rfl, hs.close]
  have hs'inj : ∀ j j', j < n → j' < n →
      (MonoidHom.id Q) (walkProd s' j) = (MonoidHom.id Q) (walkProd s' j') → j = j' := by
    intro j j' hj hj' h
    rw [MonoidHom.id_apply, MonoidHom.id_apply, hs'pre j hj.le, hs'pre j' hj'.le] at h
    exact hs.inj j j' hj hj' h
  set u : ℕ → Q := fun j => s' (j + (i₀ + 1)) with hudef
  have huinj := rot_inj (MonoidHom.id Q) s' hs'per hs'close hs'inj (i₀ + 1)
  -- the last prefix product of the rotation is `(s i₀)⁻¹`
  have hend : walkProd u (n - 1) = (s i₀)⁻¹ := by
    have h1 := walkProd_add_shift s' (i₀ + 1) (n - 1)
    have h2 : walkProd s' (i₀ + 1 + (n - 1)) = walkProd s' i₀ := by
      have e1 := map_walkProd_mod (MonoidHom.id Q) s' hs'per hs'close (i₀ + 1 + (n - 1))
      have e2 := map_walkProd_mod (MonoidHom.id Q) s' hs'per hs'close i₀
      rw [MonoidHom.id_apply, MonoidHom.id_apply] at e1 e2
      rw [e1, e2, show i₀ + 1 + (n - 1) = i₀ + n by omega, Nat.add_mod_right]
    rw [h2, walkProd_succ] at h1
    have h3 : s' i₀ = s i₀ := by
      simp only [hs'def]
      rw [Nat.mod_eq_of_lt hi₀]
    rw [← h3]
    have h4 := congrArg (fun z => (walkProd s' i₀ * s' i₀)⁻¹ * z) h1
    rw [← mul_assoc, inv_mul_cancel, one_mul, mul_inv_rev, inv_mul_cancel_right] at h4
    exact h4.symm
  -- lifts of the labels to `E ∪ E⁻¹`
  have hlift : ∀ j, ∃ e : P, j < n → (e ∈ E ∨ e⁻¹ ∈ E) ∧ F e = s j := by
    intro j
    by_cases hj : j < n
    · rcases hs.mem j hj with h | h
      · obtain ⟨e, he, hes⟩ := h
        exact ⟨e, fun _ => ⟨Or.inl he, hes⟩⟩
      · obtain ⟨e, he, hes⟩ := h
        refine ⟨e⁻¹, fun _ => ⟨Or.inr (by rwa [inv_inv]), ?_⟩⟩
        rw [map_inv, hes, inv_inv]
    · exact ⟨1, fun h => absurd h hj⟩
  choose lift hlift using hlift
  set y : ℕ → P := fun j => lift ((j + (i₀ + 1)) % n) with hydef
  have hyu : ∀ j, F (y j) = u j := by
    intro j
    simp only [hydef, hudef, hs'def]
    exact (hlift _ (Nat.mod_lt _ (by omega))).2
  have hFy : ∀ j, F (walkProd y j) = walkProd u j := by
    intro j
    rw [map_walkProd]
    exact walkProd_congr (fun i _ => hyu i)
  refine ⟨n, by omega, hcard, y, ?_, ?_, ?_⟩
  · intro j _
    exact (hlift _ (Nat.mod_lt _ (by omega))).1
  · intro i j hi hj hmem
    have h1 : F (walkProd y i) = F (walkProd y j) := by
      rw [hFdef, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem,
        div_eq_mul_inv]
      exact hmem
    rw [hFy, hFy] at h1
    exact huinj i j hi hj (by rw [MonoidHom.id_apply, MonoidHom.id_apply]; exact h1)
  · intro hK'
    apply hsi₀
    have h1 : F (walkProd y (n - 1)) ∈ Kb := ⟨_, hK', rfl⟩
    rw [hFy, hend] at h1
    have h2 := Kb.inv_mem h1
    rwa [inv_inv] at h2

end CayleyPGroupTimesTwo
