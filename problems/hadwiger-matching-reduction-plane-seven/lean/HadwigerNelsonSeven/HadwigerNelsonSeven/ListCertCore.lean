import Mathlib
import HadwigerNelsonSeven.ListCertCompact

set_option autoImplicit false

/-!
# Every list certificate contains a five-chromatic core

`not_fourColourable_of_listCert`: the points of a certificate of `ListCert T0` for a triple `T0`,
together with the centre `0`, carry no proper 4-colouring. A proper 4-colouring of `insert 0 V`
keeps the points of `V` on the unit circle off the colour of `0`, so they use three colours, and an
injection of the four colours into six that sends those three onto `T0` gives a colouring that
the certificate forbids. So every certificate contains, with the centre, a unit-distance graph of
chromatic number at least five (`exists_core_of_listCert`).
-/

namespace HadwigerNelsonSeven

/-- **The core law.** A certificate set `V` for a triple, with the centre added, has no proper
4-colouring. -/
theorem not_fourColourable_of_listCert {T0 : Finset (Fin 6)} (hT0 : T0.card = 3)
    {V : Finset Plane}
    (hV : ∀ col : Plane → Fin 6, (∀ v ∈ V, ∀ w ∈ V, dist v w = 1 → col v ≠ col w) →
      ∃ v ∈ V, ‖v‖ = 1 ∧ col v ∉ T0) :
    ¬ ∃ col : Plane → Fin 4,
      ∀ v ∈ insert (0 : Plane) V, ∀ w ∈ insert (0 : Plane) V, dist v w = 1 → col v ≠ col w := by
  classical
  rintro ⟨col, hcol⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 6, b ∉ T0 := by
    by_contra hall
    have hsub : (Finset.univ : Finset (Fin 6)) ⊆ T0 := fun x _ => by
      by_contra hx
      exact hall ⟨x, hx⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, hT0] at hle
    omega
  set a : Fin 4 := col 0 with ha
  set e : {i : Fin 4 // i ≠ a} ≃ {x // x ∈ T0} :=
    (finSuccAboveEquiv a).symm.trans (T0.orderIsoOfFin hT0).toEquiv with he
  set φ : Fin 4 → Fin 6 := fun i => if h : i = a then b else (e ⟨i, h⟩ : Fin 6) with hφdef
  have hφT : ∀ i, i ≠ a → φ i ∈ T0 := by
    intro i hi
    rw [hφdef]
    simp only [dif_neg hi]
    exact (e ⟨i, hi⟩).2
  have hφa : φ a = b := by
    rw [hφdef]
    simp only [dif_pos]
  have hφ : Function.Injective φ := by
    intro i j hij
    by_cases hi : i = a
    · by_cases hj : j = a
      · rw [hi, hj]
      · rw [hi, hφa] at hij
        rw [hij] at hb
        exact absurd (hφT j hj) hb
    · by_cases hj : j = a
      · rw [hj, hφa] at hij
        rw [← hij] at hb
        exact absurd (hφT i hi) hb
      · have h2 : (e ⟨i, hi⟩ : Fin 6) = e ⟨j, hj⟩ := by
          have h3 := hij
          rw [hφdef] at h3
          simpa only [dif_neg hi, dif_neg hj] using h3
        have h4 := e.injective (Subtype.ext h2)
        exact congrArg Subtype.val h4
  obtain ⟨v, hv, hv1, hvT⟩ := hV (fun x => φ (col x)) (fun v hv w hw hvw heq =>
    hcol v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw) hvw (hφ heq))
  have hva : col v ≠ a := hcol v (Finset.mem_insert_of_mem hv) 0 (Finset.mem_insert_self 0 V)
    (by rw [dist_eq_norm, sub_zero]; exact hv1)
  exact hvT (hφT _ hva)

/-- **Every certificate has a five-chromatic core** containing the centre. -/
theorem exists_core_of_listCert {T0 : Finset (Fin 6)} (hT0 : T0.card = 3) (h : ListCert T0) :
    ∃ V : Finset Plane, (0 : Plane) ∈ V ∧ ¬ ∃ col : Plane → Fin 4,
      ∀ v ∈ V, ∀ w ∈ V, dist v w = 1 → col v ≠ col w := by
  obtain ⟨V, hV⟩ := h
  exact ⟨insert 0 V, Finset.mem_insert_self 0 V, not_fourColourable_of_listCert hT0 hV⟩

end HadwigerNelsonSeven
