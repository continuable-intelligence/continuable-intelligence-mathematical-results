import MubSixMaximum.ChirpBasis

set_option autoImplicit false

/-!
# Normal form and the reduction of `Statement` to `U6`

* `mubSizes_downward`: the set of sizes is closed downward (restrict the family along `Fin.castLE`).
* `unbiased_star_mul`: multiplying both bases by `Uᴴ`, `U` unitary, keeps them mutually unbiased.
* `normal_form`: a family of `m + 1` pairwise mutually unbiased bases can be taken with
  `B 0 = 1` (multiply every member by `(B 0)ᴴ`).
* `four_mem_iff`: four mutually unbiased bases of `ℂ^d` exist iff three unitaries exist that are
  unbiased to the standard basis and pairwise unbiased.
* `upper_iff`: `3` bounds `mubSizes d` from above iff `4 ∉ mubSizes d`.
* `U6` (no three unitaries of order `6` unbiased to the standard basis are pairwise unbiased),
  `statement_iff_U6 : Statement ↔ U6` (with `three_mem`) and `not_statement_of_four_mem`: the
  whole question in dimension `6` is `U6`, in both directions.

The same text as the module `MubTenMaximum.Reduction` of the project for dimension ten in this
package, with `10 ↦ 6` and the namespace renamed; the lemmas before `U6` are the same for every
`d`. Nothing is imported from that project.
-/

namespace MubSixMaximum

open Matrix

theorem mubSizes_downward {d m k : ℕ} (hm : m ∈ mubSizes d) (hk : k ≤ m) : k ∈ mubSizes d := by
  obtain ⟨B, hU, hB⟩ := hm
  exact ⟨fun i => B (Fin.castLE hk i), fun i => hU _,
    fun i j hij => hB _ _ fun h => hij (Fin.castLE_injective hk h)⟩

theorem unbiased_star_mul {d : ℕ} {U A B : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (h : Unbiased A B) : Unbiased (star U * A) (star U * B) := by
  intro i j
  have e : (star U * A).conjTranspose * (star U * B) = A.conjTranspose * B := by
    rw [conjTranspose_mul, ← star_eq_conjTranspose (star U), star_star, mul_assoc,
      ← mul_assoc U, (mem_unitaryGroup_iff).1 hU, one_mul]
  rw [e]
  exact h i j

/-- Normal form: a family of `m + 1` pairwise mutually unbiased bases in normal form `B 0 = 1`. -/
theorem normal_form {d m : ℕ} (hm : m + 1 ∈ mubSizes d) :
    ∃ B : Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ, (∀ i, B i ∈ unitaryGroup (Fin d) ℂ) ∧
      (∀ i j, i ≠ j → Unbiased (B i) (B j)) ∧ B 0 = 1 := by
  obtain ⟨B, hU, hB⟩ := hm
  exact ⟨fun i => star (B 0) * B i,
    fun i => Submonoid.mul_mem _ (Unitary.star_mem (hU 0)) (hU i),
    fun i j hij => unbiased_star_mul (hU 0) (hB i j hij), (mem_unitaryGroup_iff').1 (hU 0)⟩

theorem four_mem_iff {d : ℕ} : 4 ∈ mubSizes d ↔ ∃ H₁ H₂ H₃ : Matrix (Fin d) (Fin d) ℂ,
    H₁ ∈ unitaryGroup (Fin d) ℂ ∧ H₂ ∈ unitaryGroup (Fin d) ℂ ∧ H₃ ∈ unitaryGroup (Fin d) ℂ ∧
    Unbiased 1 H₁ ∧ Unbiased 1 H₂ ∧ Unbiased 1 H₃ ∧
    Unbiased H₁ H₂ ∧ Unbiased H₁ H₃ ∧ Unbiased H₂ H₃ := by
  constructor
  · intro h
    obtain ⟨B, hU, hB, h0⟩ := normal_form (m := 3) h
    refine ⟨B 1, B 2, B 3, hU 1, hU 2, hU 3, ?_, ?_, ?_, hB 1 2 (by simp), hB 1 3 (by simp),
      hB 2 3 (by simp)⟩ <;> rw [← h0] <;> exact hB _ _ (by simp)
  · rintro ⟨H₁, H₂, H₃, u1, u2, u3, o1, o2, o3, b12, b13, b23⟩
    refine ⟨![1, H₁, H₂, H₃], fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact Submonoid.one_mem _
      · exact u1
      · exact u2
      · exact u3
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact o1
      · exact o2
      · exact o3
      · exact unbiased_symm o1
      · exact absurd rfl hij
      · exact b12
      · exact b13
      · exact unbiased_symm o2
      · exact unbiased_symm b12
      · exact absurd rfl hij
      · exact b23
      · exact unbiased_symm o3
      · exact unbiased_symm b13
      · exact unbiased_symm b23
      · exact absurd rfl hij

theorem upper_iff {d : ℕ} : 3 ∈ upperBounds (mubSizes d) ↔ 4 ∉ mubSizes d := by
  rw [mem_upperBounds]
  constructor
  · intro h h4
    have := h 4 h4
    omega
  · intro h m hm
    by_contra hlt
    exact h (mubSizes_downward hm (by omega))

/-- No three unitaries of order `6`, each unbiased to the standard
basis, are pairwise mutually unbiased. -/
def U6 : Prop :=
  ∀ H₁ H₂ H₃ : Matrix (Fin 6) (Fin 6) ℂ,
    H₁ ∈ unitaryGroup (Fin 6) ℂ → H₂ ∈ unitaryGroup (Fin 6) ℂ → H₃ ∈ unitaryGroup (Fin 6) ℂ →
    Unbiased 1 H₁ → Unbiased 1 H₂ → Unbiased 1 H₃ →
    ¬ (Unbiased H₁ H₂ ∧ Unbiased H₁ H₃ ∧ Unbiased H₂ H₃)

theorem U6_iff : U6 ↔ 4 ∉ mubSizes 6 := by
  rw [four_mem_iff]
  constructor
  · rintro h ⟨H₁, H₂, H₃, u1, u2, u3, o1, o2, o3, b⟩
    exact h H₁ H₂ H₃ u1 u2 u3 o1 o2 o3 b
  · intro h H₁ H₂ H₃ u1 u2 u3 o1 o2 o3 b
    exact h ⟨H₁, H₂, H₃, u1, u2, u3, o1, o2, o3, b⟩

/-- The whole question in dimension six is `U6`: `Statement ↔ U6`. -/
theorem statement_iff_U6 : Statement ↔ U6 := by
  rw [statement_iff, U6_iff, ← upper_iff]
  exact ⟨fun h => h.2, fun h => ⟨three_mem, h⟩⟩

/-- Four mutually unbiased bases of `ℂ^6` refute `Statement`. -/
theorem not_statement_of_four_mem (h : 4 ∈ mubSizes 6) : ¬ Statement := by
  rw [statement_iff_U6, U6_iff]
  exact fun h' => h' h

end MubSixMaximum
