import BorceaDegreeFour.Triangle
import BorceaDegreeFour.Diagonal

set_option autoImplicit false

/-!
# `Statement` without an infimum: the convex case K4c and the triangle case K4t

Four points of the plane are affinely dependent (`exists_affine_dep`, dimension count), and the
sign pattern of the weights decides their position (`four_point_cases`, Radon in the plane): two
segments joining them in pairs meet, or one point lies in the closed triangle of the other three.
On the stratum of four distinct zeros `σ_1` then has a closed form (Lemma 5 of the note: (a) for
meeting diagonals, (b) for a point in a triangle), and `Statement` is equivalent to two
inequalities without an infimum over centers (`statement_iff_k4ct`):

* K4c: if the diagonals `[a, c]`, `[b, d]` meet, `∃ ζ ∈ roots F', 4 |a - ζ| ≤ |a - c| + |b - d|`;
* K4t: if `p ≠ a` lies in the triangle of `a, q, s`,
  `∃ ζ ∈ roots F', 4 |a - ζ| ≤ |a - p| + |q - p| + |s - p|`.

When `a` itself lies in the triangle of the other zeros, `a` is a median and Lemma 7 of the note
closes K4 (`exists_critical_of_mem_triangle`), so that case does not appear in K4t.
-/

namespace BorceaDegreeFour

open Polynomial

/-- Four points of the plane are affinely dependent: real weights, not all zero, with zero sum
and zero weighted sum. -/
lemma exists_affine_dep (a x y z : ℂ) : ∃ wa wx wy wz : ℝ, wa + wx + wy + wz = 0 ∧
    (wa : ℂ) * a + (wx : ℂ) * x + (wy : ℂ) * y + (wz : ℂ) * z = 0 ∧
    (wa ≠ 0 ∨ wx ≠ 0 ∨ wy ≠ 0 ∨ wz ≠ 0) := by
  have h : ¬ LinearIndependent ℝ ![x - a, y - a, z - a] := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp [Complex.finrank_real_complex] at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.real_smul] at hg
  refine ⟨-(g 0 + g 1 + g 2), g 0, g 1, g 2, by ring, ?_, ?_⟩
  · push_cast
    linear_combination hg
  · fin_cases i
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))


/-- One positive weight against three nonpositive ones: the first point lies in the closed
triangle of the other three. -/
lemma tri_of_weights (p q r u : ℂ) (wp wq wr wu : ℝ) (hp : 0 < wp) (hq : wq ≤ 0) (hr : wr ≤ 0)
    (hu : wu ≤ 0) (hs : wp + wq + wr + wu = 0)
    (hv : (wp : ℂ) * p + (wq : ℂ) * q + (wr : ℂ) * r + (wu : ℂ) * u = 0) :
    ∃ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ l₁ + l₂ + l₃ = 1 ∧
      p = (l₁ : ℂ) * q + (l₂ : ℂ) * r + (l₃ : ℂ) * u := by
  refine ⟨-wq / wp, -wr / wp, -wu / wp, div_nonneg (by linarith) hp.le,
    div_nonneg (by linarith) hp.le, div_nonneg (by linarith) hp.le, ?_, ?_⟩
  · field_simp
    linarith
  · have h0 : (wp : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    push_cast
    field_simp
    linear_combination hv

/-- Two positive weights against two nonpositive ones: the segments `[p, q]` and `[r, u]`
meet. -/
lemma diag_of_weights (p q r u : ℂ) (wp wq wr wu : ℝ) (hp : 0 < wp) (hq : 0 < wq)
    (hr : wr ≤ 0) (hu : wu ≤ 0) (hs : wp + wq + wr + wu = 0)
    (hv : (wp : ℂ) * p + (wq : ℂ) * q + (wr : ℂ) * r + (wu : ℂ) * u = 0) :
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      p + (s : ℂ) * (q - p) = r + (t : ℂ) * (u - r) := by
  have hP : 0 < wp + wq := by linarith
  refine ⟨wq / (wp + wq), -wu / (wp + wq), div_nonneg hq.le hP.le, ?_,
    div_nonneg (by linarith) hP.le, ?_, ?_⟩
  · rw [div_le_one hP]; linarith
  · rw [div_le_one hP]; linarith
  · have h0 : ((wp + wq : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    have hs' : (wr : ℂ) = -(wp + wq + wu) := by
      have : ((wp + wq + wr + wu : ℝ) : ℂ) = 0 := by exact_mod_cast hs
      push_cast at this
      linear_combination this
    push_cast at h0 ⊢
    field_simp
    rw [hs'] at hv
    linear_combination hv

/-- Four points of the plane (Radon in the plane, from an explicit affine dependence): the
diagonals of some pairing through `a` meet, or one point lies in the closed triangle of the
other three. -/
theorem four_point_cases (a x y z : ℂ) :
    (∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ a + (s : ℂ) * (x - a) = y + (t : ℂ) * (z - y)) ∨
    (∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ a + (s : ℂ) * (y - a) = x + (t : ℂ) * (z - x)) ∨
    (∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ a + (s : ℂ) * (z - a) = x + (t : ℂ) * (y - x)) ∨
    (∃ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ l₁ + l₂ + l₃ = 1 ∧
      a = (l₁ : ℂ) * x + (l₂ : ℂ) * y + (l₃ : ℂ) * z) ∨
    (∃ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ l₁ + l₂ + l₃ = 1 ∧
      x = (l₁ : ℂ) * a + (l₂ : ℂ) * y + (l₃ : ℂ) * z) ∨
    (∃ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ l₁ + l₂ + l₃ = 1 ∧
      y = (l₁ : ℂ) * a + (l₂ : ℂ) * x + (l₃ : ℂ) * z) ∨
    (∃ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ l₁ + l₂ + l₃ = 1 ∧
      z = (l₁ : ℂ) * a + (l₂ : ℂ) * x + (l₃ : ℂ) * y) := by
  obtain ⟨wa, wx, wy, wz, hs, hv, hne⟩ := exists_affine_dep a x y z
  have nv : ((-wa : ℝ) : ℂ) * a + ((-wx : ℝ) : ℂ) * x + ((-wy : ℝ) : ℂ) * y
      + ((-wz : ℝ) : ℂ) * z = 0 := by push_cast; linear_combination -hv
  have ns : -wa + -wx + -wy + -wz = 0 := by linarith
  rcases lt_or_ge 0 wa with ha | ha <;> rcases lt_or_ge 0 wx with hx | hx <;>
    rcases lt_or_ge 0 wy with hy | hy <;> rcases lt_or_ge 0 wz with hz | hz
  · linarith
  · -- + + + -
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (tri_of_weights z a x y (-wz) (-wa)
      (-wx) (-wy) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linear_combination nv)))))))
  · -- + + - +
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tri_of_weights y a x z (-wy) (-wa)
      (-wx) (-wz) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linear_combination nv)))))))
  · -- + + - -
    exact Or.inl (diag_of_weights a x y z wa wx wy wz ha hx hy hz hs hv)
  · -- + - + +
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tri_of_weights x a y z (-wx) (-wa)
      (-wy) (-wz) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linear_combination nv))))))
  · -- + - + -
    exact Or.inr (Or.inl (diag_of_weights a y x z wa wy wx wz ha hy hx hz (by linarith)
      (by linear_combination hv)))
  · -- + - - +
    exact Or.inr (Or.inr (Or.inl (diag_of_weights a z x y wa wz wx wy ha hz hx hy
      (by linarith) (by linear_combination hv))))
  · -- + - - -
    exact Or.inr (Or.inr (Or.inr (Or.inl (tri_of_weights a x y z wa wx wy wz ha hx hy hz hs
      hv))))
  · -- - + + +
    exact Or.inr (Or.inr (Or.inr (Or.inl (tri_of_weights a x y z (-wa) (-wx) (-wy) (-wz)
      (by linarith) (by linarith) (by linarith) (by linarith) ns nv))))
  · -- - + + -
    obtain ⟨s, t, h1, h2, h3, h4, h⟩ := diag_of_weights x y a z wx wy wa wz hx hy ha hz
      (by linarith) (by linear_combination hv)
    exact Or.inr (Or.inr (Or.inl ⟨t, s, h3, h4, h1, h2, h.symm⟩))
  · -- - + - +
    obtain ⟨s, t, h1, h2, h3, h4, h⟩ := diag_of_weights x z a y wx wz wa wy hx hz ha hy
      (by linarith) (by linear_combination hv)
    exact Or.inr (Or.inl ⟨t, s, h3, h4, h1, h2, h.symm⟩)
  · -- - + - -
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tri_of_weights x a y z wx wa wy wz hx ha hy
      hz (by linarith) (by linear_combination hv))))))
  · -- - - + +
    obtain ⟨s, t, h1, h2, h3, h4, h⟩ := diag_of_weights y z a x wy wz wa wx hy hz ha hx
      (by linarith) (by linear_combination hv)
    exact Or.inl ⟨t, s, h3, h4, h1, h2, h.symm⟩
  · -- - - + -
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tri_of_weights y a x z wy wa wx wz hy
      ha hx hz (by linarith) (by linear_combination hv)))))))
  · -- - - - +
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (tri_of_weights z a x y wz wa wx wy hz
      ha hx hy (by linarith) (by linear_combination hv)))))))
  · -- - - - -
    exfalso
    rcases hne with h | h | h | h
    · exact h (by linarith)
    · exact h (by linarith)
    · exact h (by linarith)
    · exact h (by linarith)


/-- K4c, the convex case of K4 on the stratum of four distinct zeros, without an infimum: if the
diagonals `[a, c]` and `[b, d]` meet, some critical point `ζ` has
`4 ‖a - ζ‖ ≤ ‖a - c‖ + ‖b - d‖`. -/
def K4c : Prop :=
  ∀ F : ℂ[X], F.natDegree = 4 → ∀ a b c d : ℂ, F.roots = a ::ₘ b ::ₘ c ::ₘ {d} →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → a + (s : ℂ) * (c - a) = b + (t : ℂ) * (d - b) →
    ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖a - c‖ + ‖b - d‖

/-- K4t, the triangle case of K4 on the stratum of four distinct zeros, without an infimum: if
the zero `p ≠ a` lies in the closed triangle of `a, q, s`, some critical point `ζ` has
`4 ‖a - ζ‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖`. -/
def K4t : Prop :=
  ∀ F : ℂ[X], F.natDegree = 4 → ∀ a p q s : ℂ, F.roots = a ::ₘ p ::ₘ q ::ₘ {s} →
    a ≠ p → a ≠ q → a ≠ s → p ≠ q → p ≠ s → q ≠ s →
    ∀ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ l₃ → l₁ + l₂ + l₃ = 1 →
    p = (l₁ : ℂ) * a + (l₂ : ℂ) * q + (l₃ : ℂ) * s →
    ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖

lemma roots_swap₁₂ (F : ℂ[X]) (a x y z : ℂ) (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) :
    F.roots = x ::ₘ a ::ₘ y ::ₘ {z} := by
  rw [hr, Multiset.cons_swap]

lemma roots_swap₂₃ (F : ℂ[X]) (a x y z : ℂ) (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) :
    F.roots = a ::ₘ y ::ₘ x ::ₘ {z} := by
  rw [hr, Multiset.cons_swap x y]

lemma roots_swap₃₄ (F : ℂ[X]) (a x y z : ℂ) (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) :
    F.roots = a ::ₘ x ::ₘ z ::ₘ {y} := by
  rw [hr, ← Multiset.cons_zero, ← Multiset.cons_zero, Multiset.cons_swap y z]

/-- Reduction without an infimum: `Statement` holds iff K4c and K4t hold. The direction `⇐`
dispatches the zero patterns (`exists_critical_or_distinct`), then the four distinct zeros by
`four_point_cases`: convex position (Lemma 5(a) of the note), `a` in the triangle of the others
(Lemma 5(b) with Lemma 7), or another zero in a triangle (Lemma 5(b)). Proposition 9 of the
note. -/
theorem statement_iff_k4ct : Statement ↔ K4c ∧ K4t := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro F hF a b c d hr hab hac had hbc hbd hcd s t hs0 hs1 ht0 ht1 hO
      have ha : a ∈ F.roots := by rw [hr]; exact Multiset.mem_cons_self _ _
      exact (exists_critical_iff_diagonals F hF a b c d hr s t hs0 hs1 ht0 ht1 hO).mp
        (h F hF a ha)
    · intro F hF a p q s hr hap haq has hpq hps hqs l₁ l₂ l₃ hl₁ hl₂ hl₃ hl hp
      have ha : a ∈ F.roots := by rw [hr]; exact Multiset.mem_cons_self _ _
      exact (exists_critical_iff_triangle F hF p a q s (roots_swap₁₂ F a p q s hr) hap.symm
        hpq hps l₁ l₂ l₃ hl₁ hl₂ hl₃ hl hp a).mp (h F hF a ha)
  · rintro ⟨hc, ht⟩ F hF a ha
    rcases exists_critical_or_distinct F hF a ha with h1 |
      ⟨x, y, z, hr, hax, hay, haz, hxy, hxz, hyz⟩
    · exact h1
    rcases four_point_cases a x y z with ⟨s, t, hs0, hs1, ht0, ht1, hO⟩ |
      ⟨s, t, hs0, hs1, ht0, ht1, hO⟩ | ⟨s, t, hs0, hs1, ht0, ht1, hO⟩ |
      ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, hl, hp⟩ | ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, hl, hp⟩ |
      ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, hl, hp⟩ | ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, hl, hp⟩
    · have hr' := roots_swap₂₃ F a x y z hr
      exact (exists_critical_iff_diagonals F hF a y x z hr' s t hs0 hs1 ht0 ht1 hO).mpr
        (hc F hF a y x z hr' hay hax haz hxy.symm hyz hxz s t hs0 hs1 ht0 ht1 hO)
    · exact (exists_critical_iff_diagonals F hF a x y z hr s t hs0 hs1 ht0 ht1 hO).mpr
        (hc F hF a x y z hr hax hay haz hxy hxz hyz s t hs0 hs1 ht0 ht1 hO)
    · have hr' := roots_swap₃₄ F a x y z hr
      exact (exists_critical_iff_diagonals F hF a x z y hr' s t hs0 hs1 ht0 ht1 hO).mpr
        (hc F hF a x z y hr' hax haz hay hxz hxy hyz.symm s t hs0 hs1 ht0 ht1 hO)
    · exact exists_critical_of_mem_triangle F hF a x y z hr hax hay haz l₁ l₂ l₃ hl₁ hl₂ hl₃
        hl hp
    · exact (exists_critical_iff_triangle F hF x a y z (roots_swap₁₂ F a x y z hr) hax.symm
        hxy hxz l₁ l₂ l₃ hl₁ hl₂ hl₃ hl hp a).mpr
        (ht F hF a x y z hr hax hay haz hxy hxz hyz l₁ l₂ l₃ hl₁ hl₂ hl₃ hl hp)
    · have hr' := roots_swap₂₃ F a x y z hr
      exact (exists_critical_iff_triangle F hF y a x z (roots_swap₁₂ F a y x z hr') hay.symm
        hxy.symm hyz l₁ l₂ l₃ hl₁ hl₂ hl₃ hl hp a).mpr
        (ht F hF a y x z hr' hay hax haz hxy.symm hyz hxz l₁ l₂ l₃ hl₁ hl₂ hl₃ hl hp)
    · have hr' : F.roots = a ::ₘ z ::ₘ x ::ₘ {y} :=
        roots_swap₂₃ F a x z y (roots_swap₃₄ F a x y z hr)
      exact (exists_critical_iff_triangle F hF z a x y (roots_swap₁₂ F a z x y hr') haz.symm
        hxz.symm hyz.symm l₁ l₂ l₃ hl₁ hl₂ hl₃ hl hp a).mpr
        (ht F hF a z x y hr' haz hax hay hxz.symm hyz.symm hxy l₁ l₂ l₃ hl₁ hl₂ hl₃ hl hp)

end BorceaDegreeFour
