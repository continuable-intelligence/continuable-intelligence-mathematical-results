import RotaBinary.CouplingReduction

/-!
# The coupling law fails on a frame with a repeated basis

`CouplingStatement` (CouplingReduction.lean) asks, at every admissible occupied flat
`F_ab (A i0)`, for an invertible `g` with two rows vanishing on the flat and a placement `σ`
whose column `c` lies in the kernel of row `c` of `g`, with independent columns. A column whose
row of `g` is `π` is an independent transversal of the zero sets of `π` in the rows, so the
rows equal to one basis put pairwise distinct vectors of that basis into the kernel of `π`.

* `card_le_card_of_column` (**column multiplicity**, any field, any sizes): in an independent
  column, the rows of a set `S` equal to one family take pairwise distinct indices; if these lie in
  `Z`, then `#S ≤ #Z`.
* `pairTransvectionBasis o a b`: the basis `e_t + [t ∉ {o, a, b}] (e_a + e_b)` of `𝔽₂ᴺ`, the image
  of the standard basis under the involution `v ↦ v + (∑_{s ∉ {o, a, b}} v s) (e_a + e_b)`. Its
  vectors with coordinate `a` zero are those at `o` and `b`; with coordinate `b` zero, those at `o`
  and `a`; its vector at `o` is `e_o`.
* `repeatedBasisFrame i0 o a b`: row `i0` the standard basis, every other row
  `pairTransvectionBasis o a b`. Its rows are bases, the vector `o` of a row `j ≠ i0` lies on
  `F_ab (A i0)`, and `AdmissibleAt A i0 a b` holds with the coordinate forms at `a` and `b`.
* **`repeatedBasisFrame_no_coupling`**: with at least four rows there is no `(g, σ)` of the
  coupling law at `F_ab (A i0)`. Two distinct nonzero rows of `g` vanishing on the flat include the
  coordinate form at `a` or at `b`, whose kernel holds two vectors of the repeated basis.
* **`not_couplingStatementAt`**, **`not_couplingStatement`**: the coupling law fails at every
  `n ≥ 4`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- **Column multiplicity.** In an independent column, the rows of `S` equal to one family take
pairwise distinct indices; if these lie in `Z`, then `#S ≤ #Z`. -/
theorem card_le_card_of_column {K : Type*} [Field K] {m N : ℕ} (A : Fin m → Fin N → Fin N → K)
    (σ : Fin m → Equiv.Perm (Fin N)) (c : Fin N)
    (hli : LinearIndependent K fun i => A i (σ i c)) (v : Fin N → Fin N → K)
    (S : Finset (Fin m)) (hS : ∀ i ∈ S, A i = v) (Z : Finset (Fin N))
    (hZ : ∀ i ∈ S, σ i c ∈ Z) : S.card ≤ Z.card :=
  Finset.card_le_card_of_injOn (fun i => σ i c) (fun i hi => hZ i hi) fun i hi i' hi' h =>
    hli.injective (show A i (σ i c) = A i' (σ i' c) by
      rw [hS i hi, hS i' hi']
      exact congrArg v h)

/-- The basis `e_t + [t ∉ {o, a, b}] (e_a + e_b)` of `𝔽₂ᴺ`. -/
def pairTransvectionBasis {N : ℕ} (o a b : Fin N) (t : Fin N) : Fin N → ZMod 2 := fun s =>
  if s = t then 1 else if (s = a ∨ s = b) ∧ t ≠ o ∧ t ≠ a ∧ t ≠ b then 1 else 0

theorem pairTransvectionBasis_self {N : ℕ} (o a b t : Fin N) :
    pairTransvectionBasis o a b t t = 1 := by
  simp [pairTransvectionBasis]

theorem pairTransvectionBasis_apply_of_ne {N : ℕ} (o a b t : Fin N) {s : Fin N} (hsa : s ≠ a)
    (hsb : s ≠ b) : pairTransvectionBasis o a b t s = if s = t then 1 else 0 := by
  simp [pairTransvectionBasis, hsa, hsb]

/-- The vector at `o` is `e_o`. -/
theorem pairTransvectionBasis_base {N : ℕ} (o a b : Fin N) :
    pairTransvectionBasis o a b o = Pi.single o 1 := by
  funext s
  simp [pairTransvectionBasis, Pi.single_apply]

theorem pairTransvectionBasis_right_left {N : ℕ} (o : Fin N) {a b : Fin N} (hab : a ≠ b) :
    pairTransvectionBasis o a b b a = 0 := by
  simp [pairTransvectionBasis, hab]

theorem pairTransvectionBasis_left_right {N : ℕ} (o : Fin N) {a b : Fin N} (hab : a ≠ b) :
    pairTransvectionBasis o a b a b = 0 := by
  simp [pairTransvectionBasis, Ne.symm hab]

/-- The vectors with coordinate `a` zero are those at `o` and `b`. -/
theorem pairTransvectionBasis_left_eq_zero {N : ℕ} {o a b t : Fin N}
    (h : pairTransvectionBasis o a b t a = 0) : t = o ∨ t = b := by
  by_contra hc
  rw [not_or] at hc
  have hta : t ≠ a := fun e => by
    subst e
    rw [pairTransvectionBasis_self] at h
    exact one_ne_zero h
  have h1 : pairTransvectionBasis o a b t a = 1 := by
    simp [pairTransvectionBasis, hta, Ne.symm hta, hc.1, hc.2]
  rw [h1] at h
  exact one_ne_zero h

/-- The vectors with coordinate `b` zero are those at `o` and `a`. -/
theorem pairTransvectionBasis_right_eq_zero {N : ℕ} {o a b t : Fin N}
    (h : pairTransvectionBasis o a b t b = 0) : t = o ∨ t = a := by
  by_contra hc
  rw [not_or] at hc
  have htb : t ≠ b := fun e => by
    subst e
    rw [pairTransvectionBasis_self] at h
    exact one_ne_zero h
  have h1 : pairTransvectionBasis o a b t b = 1 := by
    simp [pairTransvectionBasis, htb, Ne.symm htb, hc.1, hc.2]
  rw [h1] at h
  exact one_ne_zero h

/-- `pairTransvectionBasis o a b` is a basis: coordinates off `{a, b}` read the coefficients there,
then coordinates `a` and `b` read the coefficients at `a` and `b`. -/
theorem linearIndependent_pairTransvectionBasis {N : ℕ} (o : Fin N) {a b : Fin N} (hab : a ≠ b) :
    LinearIndependent (ZMod 2) (pairTransvectionBasis o a b) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hcoord : ∀ s, ∑ t, w t * pairTransvectionBasis o a b t s = 0 := fun s => by
    have h := congrFun hw s
    rw [Finset.sum_apply] at h
    simpa using h
  have hout : ∀ s, s ≠ a → s ≠ b → w s = 0 := by
    intro s hsa hsb
    have h := hcoord s
    rwa [Finset.sum_eq_single s (fun t _ hts => by
        rw [pairTransvectionBasis_apply_of_ne o a b t hsa hsb, if_neg (Ne.symm hts), mul_zero])
      (fun hs => absurd (Finset.mem_univ s) hs), pairTransvectionBasis_self, mul_one] at h
  have ha : w a = 0 := by
    have h := hcoord a
    rwa [Finset.sum_eq_single a (fun t _ hta => by
        by_cases htb : t = b
        · rw [htb, pairTransvectionBasis_right_left o hab, mul_zero]
        · rw [hout t hta htb, zero_mul])
      (fun hs => absurd (Finset.mem_univ a) hs), pairTransvectionBasis_self, mul_one] at h
  have hb : w b = 0 := by
    have h := hcoord b
    rwa [Finset.sum_eq_single b (fun t _ htb => by
        by_cases hta : t = a
        · rw [hta, pairTransvectionBasis_left_right o hab, mul_zero]
        · rw [hout t hta htb, zero_mul])
      (fun hs => absurd (Finset.mem_univ b) hs), pairTransvectionBasis_self, mul_one] at h
  intro s
  by_cases hsa : s = a
  · rw [hsa]
    exact ha
  by_cases hsb : s = b
  · rw [hsb]
    exact hb
  exact hout s hsa hsb

/-- Row `i0` the standard basis, every other row `pairTransvectionBasis o a b`. -/
def repeatedBasisFrame {m N : ℕ} (i0 : Fin m) (o a b : Fin N) : Fin m → Fin N → Fin N → ZMod 2 :=
  fun i => if i = i0 then fun t => Pi.single t 1 else pairTransvectionBasis o a b

theorem repeatedBasisFrame_self {m N : ℕ} (i0 : Fin m) (o a b : Fin N) :
    repeatedBasisFrame i0 o a b i0 = fun t => Pi.single t 1 := by
  simp [repeatedBasisFrame]

theorem repeatedBasisFrame_of_ne {m N : ℕ} {i0 i : Fin m} (o a b : Fin N) (h : i ≠ i0) :
    repeatedBasisFrame i0 o a b i = pairTransvectionBasis o a b := by
  simp [repeatedBasisFrame, h]

theorem repeatedBasisFrame_indep {m N : ℕ} (i0 : Fin m) (o : Fin N) {a b : Fin N} (hab : a ≠ b)
    (i : Fin m) : LinearIndependent (ZMod 2) (repeatedBasisFrame i0 o a b i) := by
  by_cases hi : i = i0
  · rw [hi, repeatedBasisFrame_self]
    exact Pi.linearIndependent_single_one (Fin N) (ZMod 2)
  · rw [repeatedBasisFrame_of_ne o a b hi]
    exact linearIndependent_pairTransvectionBasis o hab

/-- The vector `o` of a row `j ≠ i0` lies on `F_ab (A i0)`. -/
theorem repeatedBasisFrame_occupied {m N : ℕ} {i0 j : Fin m} (hj : j ≠ i0) {o a b : Fin N}
    (hoa : o ≠ a) (hob : o ≠ b) :
    repeatedBasisFrame i0 o a b j o ∈
      Submodule.span (ZMod 2) (repeatedBasisFrame i0 o a b i0 '' {c | c ≠ a ∧ c ≠ b}) := by
  rw [repeatedBasisFrame_of_ne o a b hj, pairTransvectionBasis_base]
  exact Submodule.subset_span ⟨o, ⟨hoa, hob⟩, by rw [repeatedBasisFrame_self]⟩

/-- `F_ab (A i0)` is admissible, with the coordinate forms at `a` and `b` and the vectors at
`b` and `a` of every row. -/
theorem repeatedBasisFrame_admissibleAt {m N : ℕ} (i0 : Fin m) (o : Fin N) {a b : Fin N}
    (hab : a ≠ b) : AdmissibleAt (repeatedBasisFrame i0 o a b) i0 a b := by
  refine ⟨LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin N => ZMod 2) a,
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin N => ZMod 2) b, ?_, ?_, ?_, ?_, ?_,
    fun i => ⟨b, a, hab.symm, ?_, ?_⟩⟩
  · intro h
    have h1 := LinearMap.congr_fun h (Pi.single a 1)
    simp at h1
  · intro h
    have h1 := LinearMap.congr_fun h (Pi.single b 1)
    simp at h1
  · intro h
    have h1 := LinearMap.congr_fun h (Pi.single a 1)
    simp [Ne.symm hab] at h1
  · intro c hca _
    rw [repeatedBasisFrame_self]
    simp [Ne.symm hca]
  · intro c _ hcb
    rw [repeatedBasisFrame_self]
    simp [Ne.symm hcb]
  · by_cases hi : i = i0
    · rw [hi, repeatedBasisFrame_self]
      simp [hab]
    · rw [repeatedBasisFrame_of_ne o a b hi]
      exact pairTransvectionBasis_right_left o hab
  · by_cases hi : i = i0
    · rw [hi, repeatedBasisFrame_self]
      simp [Ne.symm hab]
    · rw [repeatedBasisFrame_of_ne o a b hi]
      exact pairTransvectionBasis_left_right o hab

/-- **No coupling at the repeated basis.** With at least four rows there is no invertible `g`
with two rows vanishing on `F_ab (A i0)` and a placement with zero diagonal and independent
columns. -/
theorem repeatedBasisFrame_no_coupling {m N : ℕ} (i0 : Fin m) (o : Fin N) {a b : Fin N}
    (hab : a ≠ b) (hm : 4 ≤ m) :
    ¬ ∃ g : Matrix (Fin N) (Fin N) (ZMod 2), g.det ≠ 0 ∧
        (∃ c0 c1, c0 ≠ c1 ∧ ∀ t, t ≠ a → t ≠ b →
          (g *ᵥ repeatedBasisFrame i0 o a b i0 t) c0 = 0 ∧
            (g *ᵥ repeatedBasisFrame i0 o a b i0 t) c1 = 0) ∧
        ∃ σ : Fin m → Equiv.Perm (Fin N),
          (∀ i c, (g *ᵥ repeatedBasisFrame i0 o a b i (σ i c)) c = 0) ∧
            ∀ c, LinearIndependent (ZMod 2) fun i => repeatedBasisFrame i0 o a b i (σ i c) := by
  rintro ⟨g, hg, ⟨c0, c1, hc, hflat⟩, σ, hz, hli⟩
  have hsingle : ∀ c t, (g *ᵥ repeatedBasisFrame i0 o a b i0 t) c = g c t := by
    intro c t
    simp [repeatedBasisFrame_self]
  have hoff : ∀ c, (c = c0 ∨ c = c1) → ∀ t, t ≠ a → t ≠ b → g c t = 0 := by
    rintro c (rfl | rfl) t hta htb
    · rw [← hsingle]
      exact (hflat t hta htb).1
    · rw [← hsingle]
      exact (hflat t hta htb).2
  have hact : ∀ c, (∀ t, t ≠ a → t ≠ b → g c t = 0) → ∀ x : Fin N → ZMod 2,
      (g *ᵥ x) c = g c a * x a + g c b * x b := by
    intro c hc' x
    simp only [mulVec, dotProduct]
    exact Fintype.sum_eq_add a b hab fun t ht => by rw [hc' t ht.1 ht.2, zero_mul]
  have hmult : ∀ c w, (∀ i, i ≠ i0 → σ i c = o ∨ σ i c = w) → False := by
    intro c w hcw
    have h1 := card_le_card_of_column (repeatedBasisFrame i0 o a b) σ c (hli c)
      (pairTransvectionBasis o a b) (Finset.univ.erase i0)
      (fun i hi => repeatedBasisFrame_of_ne o a b (Finset.ne_of_mem_erase hi)) {o, w}
      (fun i hi => by rcases hcw i (Finset.ne_of_mem_erase hi) with h | h <;> simp [h])
    have h2 : ({o, w} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hrow : ∀ c, (c = c0 ∨ c = c1) → g c a = 1 ∧ g c b = 1 := by
    intro c hc'
    have hoc := hoff c hc'
    have hz' : ∀ i, i ≠ i0 → g c a * pairTransvectionBasis o a b (σ i c) a +
        g c b * pairTransvectionBasis o a b (σ i c) b = 0 := fun i hi => by
      have h := hz i c
      rwa [hact c hoc, repeatedBasisFrame_of_ne o a b hi] at h
    rcases zmod_two_zero_or_one (g c a) with ha | ha <;>
      rcases zmod_two_zero_or_one (g c b) with hb | hb
    · refine absurd (det_eq_zero_of_row_eq_zero c fun t => ?_) hg
      by_cases hta : t = a
      · rw [hta, ha]
      by_cases htb : t = b
      · rw [htb, hb]
      exact hoc t hta htb
    · refine (hmult c a fun i hi => pairTransvectionBasis_right_eq_zero (b := b) ?_).elim
      have h := hz' i hi
      rwa [ha, hb, zero_mul, zero_add, one_mul] at h
    · refine (hmult c b fun i hi => pairTransvectionBasis_left_eq_zero (a := a) ?_).elim
      have h := hz' i hi
      rwa [ha, hb, zero_mul, add_zero, one_mul] at h
    · exact ⟨ha, hb⟩
  have h0 := hrow c0 (Or.inl rfl)
  have h1 := hrow c1 (Or.inr rfl)
  refine hg (det_zero_of_row_eq hc (funext fun t => ?_))
  by_cases hta : t = a
  · rw [hta, h0.1, h1.1]
  by_cases htb : t = b
  · rw [htb, h0.2, h1.2]
  rw [hoff c0 (Or.inl rfl) t hta htb, hoff c1 (Or.inr rfl) t hta htb]

/-- The coupling law at one `n`. -/
def CouplingStatementAt (n : ℕ) : Prop :=
  ∀ A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2,
    (∀ i, LinearIndependent (ZMod 2) (A i)) →
    ∀ (i0 j : Fin n) (k a b : Fin (n + 1)), j ≠ i0 → a ≠ b →
      A j k ∈ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) → AdmissibleAt A i0 a b →
      ∃ g : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2), g.det ≠ 0 ∧
        (∃ c0 c1, c0 ≠ c1 ∧ ∀ t, t ≠ a → t ≠ b → (g *ᵥ A i0 t) c0 = 0 ∧ (g *ᵥ A i0 t) c1 = 0) ∧
        ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), (∀ i c, (g *ᵥ A i (σ i c)) c = 0) ∧
          ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)

theorem couplingStatement_iff : CouplingStatement ↔ ∀ n, 4 ≤ n → CouplingStatementAt n :=
  Iff.rfl

/-- **The coupling law fails at every `n ≥ 4`**, at the repeated basis frame. -/
theorem not_couplingStatementAt {n : ℕ} (hn : 4 ≤ n) : ¬ CouplingStatementAt n := by
  intro h
  obtain ⟨i0, j, hj⟩ : ∃ i0 j : Fin n, j ≠ i0 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  obtain ⟨o, a, b, hoa, hob, hab⟩ : ∃ o a b : Fin (n + 1), o ≠ a ∧ o ≠ b ∧ a ≠ b :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
      by simp [Fin.ext_iff]⟩
  exact repeatedBasisFrame_no_coupling i0 o hab hn
    (h _ (repeatedBasisFrame_indep i0 o hab) i0 j o a b hj hab
      (repeatedBasisFrame_occupied hj hoa hob) (repeatedBasisFrame_admissibleAt i0 o hab))

/-- **The coupling law is false.** -/
theorem not_couplingStatement : ¬ CouplingStatement := fun h =>
  not_couplingStatementAt (le_refl 4) (h 4 (le_refl 4))

end RotaBinary
