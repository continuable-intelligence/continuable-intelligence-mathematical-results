import DepolarizingThreshold.ConcatNest

/-! Soft concatenation, nesting: codes
whose decoder has any output alphabet `β` (for a qubit with a classical flag, `β = Fin 2 × F`),
the nesting step for them, and the flag drop, which traces the flag out and returns a
qubit code whose kernel is the sum of the flag-diagonal blocks. -/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

/-- A code over `m` uses of `N` whose decoder has the output alphabet `β`, with composite
Heisenberg kernel `χ`. -/
def CodeKerOutput {κ : Type*} [Fintype κ] (N : κ → Matrix (Fin 2) (Fin 2) ℂ) {β : Type*}
    [Fintype β] (χ : β → β → Fin 2 → Fin 2 → ℂ) : Prop :=
  ∃ (m r s : ℕ) (E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ)
    (D : Fin s → Matrix β (Fin m → Fin 2) ℂ),
    IsTracePreserving E ∧ IsTracePreserving D ∧ heisKernel (comp D (comp (krausPow N m) E)) = χ

theorem codeKerOutput_of_codeKer {κ : Type*} [Fintype κ] {N : κ → Matrix (Fin 2) (Fin 2) ℂ}
    {χ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ} (h : CodeKer N χ) : CodeKerOutput N χ := h

/-- The nesting step with any output alphabets: if a code over `N^{⊗m}` with outputs
in `β` has the kernel `χ` and `K` has the kernel `χ`, then for every encoder `E_c` of one qubit
into `n` qubits and every decoder `D_c` from `β^n` to `β'` the composite `D_c ∘ K^{⊗n} ∘ E_c` is
realized by a code over `N^{⊗ n m}`. -/
theorem codeKerOutput_nest {κ : Type*} [Fintype κ] {N : κ → Matrix (Fin 2) (Fin 2) ℂ}
    {β β' : Type*} [Fintype β] [DecidableEq β] [Fintype β'] {χ : β → β → Fin 2 → Fin 2 → ℂ}
    (h : CodeKerOutput N χ) {n : ℕ} {ι ο : Type*} [Fintype ι] [Fintype ο]
    {Ec : ι → Matrix (Fin n → Fin 2) (Fin 2) ℂ} {Dc : ο → Matrix β' (Fin n → β) ℂ}
    (hEc : IsTracePreserving Ec) (hDc : IsTracePreserving Dc) {ν : Type*} [Fintype ν]
    {K : ν → Matrix β (Fin 2) ℂ} (hK : heisKernel K = χ) :
    CodeKerOutput N (heisKernel (comp Dc (comp (krausPow K n) Ec))) := by
  obtain ⟨m, r, s, E, D, hE, hD, hχ⟩ := h
  set e := flatEquiv n m (Fin 2)
  set E' := comp (reindexKraus e.symm) (comp (krausPow E n) Ec)
  set D' := comp Dc (comp (krausPow D n) (reindexKraus e))
  have hE' : IsTracePreserving E' :=
    isTracePreserving_comp (reindexKraus_isTracePreserving _)
      (isTracePreserving_comp (isTracePreserving_krausPow hE n) hEc)
  have hD' : IsTracePreserving D' :=
    isTracePreserving_comp hDc
      (isTracePreserving_comp (isTracePreserving_krausPow hD n) (reindexKraus_isTracePreserving _))
  refine ⟨n * m, _, _, finKraus E', finKraus D', isTracePreserving_finKraus hE',
    isTracePreserving_finKraus hD', heisKernel_eq_of_adjointMap fun X => ?_⟩
  have hKK : ∀ Y, adjointMap K Y = adjointMap (comp D (comp (krausPow N m) E)) Y :=
    adjointMap_eq_of_heisKernel (hK.trans hχ.symm)
  simp only [adjointMap_comp, adjointMap_finKraus, E', D', adjointMap_reindexKraus]
  rw [adjointMap_krausPow_congr hKK, adjointMap_krausPow_comp, adjointMap_krausPow_comp,
    adjointMap_krausPow_krausPow]

/-! ### The flag drop -/

/-- Tracing out a classical flag: one Kraus operator `|b⟩⟨b, f|` for each flag `f`. -/
def flagDrop (F : Type*) [DecidableEq F] : F → Matrix (Fin 2) (Fin 2 × F) ℂ :=
  fun f => of fun b u => if u = (b, f) then 1 else 0

theorem flagDrop_isTracePreserving (F : Type*) [Fintype F] [DecidableEq F] :
    IsTracePreserving (flagDrop F) := by
  rw [IsTracePreserving]
  ext u u'
  rw [Matrix.sum_apply]
  simp only [mul_apply, conjTranspose_apply, flagDrop, of_apply, one_apply]
  rw [Finset.sum_eq_single u.2 (fun f _ hf => by
    refine Finset.sum_eq_zero fun b _ => ?_
    have : u ≠ (b, f) := fun hu => hf (by rw [hu])
    simp [this]) (by simp)]
  rw [Finset.sum_eq_single u.1 (fun b _ hb => by
    have : u ≠ (b, u.2) := fun hu => hb (by rw [hu])
    simp [this]) (by simp)]
  by_cases h : u = u'
  · subst h
    simp
  · have h' : u' ≠ (u.1, u.2) := fun hu => h (by rw [hu])
    simp [h, h']

/-- The kernel after the flag drop is the sum of the flag-diagonal blocks. -/
theorem heisKernel_flagDrop {F : Type*} [Fintype F] [DecidableEq F] {μ : Type*} [Fintype μ]
    (K : μ → Matrix (Fin 2 × F) (Fin 2) ℂ) (b b' a a' : Fin 2) :
    heisKernel (comp (flagDrop F) K) b b' a a' = ∑ f, heisKernel K (b, f) (b', f) a a' := by
  have hm : ∀ (f : F) (k : μ) (c d : Fin 2), (flagDrop F f * K k) c d = K k (c, f) d := by
    intro f k c d
    simp [flagDrop, mul_apply, ite_mul]
  simp only [heisKernel, comp, Fintype.sum_prod_type, hm]

/-- The flag drop of a flagged code is a qubit code whose kernel is the sum of the
flag-diagonal blocks. -/
theorem codeKer_of_codeKerOutput_flag {κ : Type*} [Fintype κ] {N : κ → Matrix (Fin 2) (Fin 2) ℂ}
    {F : Type*} [Fintype F] {χ : Fin 2 × F → Fin 2 × F → Fin 2 → Fin 2 → ℂ}
    (h : CodeKerOutput N χ) : CodeKer N (fun b b' a a' => ∑ f, χ (b, f) (b', f) a a') := by
  classical
  obtain ⟨m, r, s, E, D, hE, hD, hχ⟩ := h
  refine ⟨m, r, _, E, finKraus (comp (flagDrop F) D), hE,
    isTracePreserving_finKraus (isTracePreserving_comp (flagDrop_isTracePreserving F) hD), ?_⟩
  have hmap : ∀ X, adjointMap (comp (finKraus (comp (flagDrop F) D)) (comp (krausPow N m) E)) X =
      adjointMap (comp (flagDrop F) (comp D (comp (krausPow N m) E))) X := by
    intro X
    simp only [adjointMap_comp, adjointMap_finKraus]
  rw [heisKernel_eq_of_adjointMap hmap]
  funext b b' a a'
  rw [heisKernel_flagDrop, hχ]

end DepolarizingThreshold
