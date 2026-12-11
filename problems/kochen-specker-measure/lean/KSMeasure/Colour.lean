import Mathlib

/-! # Thirty-seven integer rays -/

set_option autoImplicit false

namespace KSMeasure

/-- Integer vectors. -/
abbrev Z3 := ℤ × ℤ × ℤ

/-- The integer dot product. -/
def dot (x y : Z3) : ℤ := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

/-- The combination of three vectors. -/
def comb (a b c : Z3) (α β γ : ℤ) : Z3 :=
  (α * a.1 + β * b.1 + γ * c.1, α * a.2.1 + β * b.2.1 + γ * c.2.1,
    α * a.2.2 + β * b.2.2 + γ * c.2.2)

/-- An orthonormal frame of integer vectors. -/
def IsFrame (a b c : Z3) : Prop :=
  dot a a = 1 ∧ dot b b = 1 ∧ dot c c = 1 ∧ dot a b = 0 ∧ dot a c = 0 ∧ dot b c = 0

theorem dot_comb {a b c : Z3} (h : IsFrame a b c) (α β γ α' β' γ' : ℤ) :
    dot (comb a b c α β γ) (comb a b c α' β' γ') = α * α' + β * β' + γ * γ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [dot, comb] at *
  linear_combination α * α' * h1 + β * β' * h2 + γ * γ' * h3 + (α * β' + β * α') * h4 +
    (α * γ' + γ * α') * h5 + (β * γ' + γ * β') * h6

/-- A colouring of the rays in a set of rays: two orthogonal rays do not both have the value `1`,
and three orthogonal rays have values with sum `1`. -/
def Colouring (P : Z3 → Prop) (v : Z3 → ℕ) : Prop :=
  (∀ x y, x ≠ 0 → y ≠ 0 → dot x y = 0 → P x → P y → v x + v y ≤ 1) ∧
    ∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 → dot x y = 0 → dot x z = 0 → dot y z = 0 →
      P x → P y → P z → v x + v y + v z = 1

theorem comb_ne_zero {a b c : Z3} (h : IsFrame a b c) {α β γ : ℤ}
    (hne : α * α + β * β + γ * γ ≠ 0) :
    comb a b c α β γ ≠ 0 := by
  intro h0
  have := dot_comb h α β γ α β γ
  rw [h0] at this
  exact hne (this.symm.trans (by simp [dot]))

/-- In a frame whose third vector has the value `1` and in which the rays `b + c` and `a + c` have
the value `1`, one of four rays is missing. -/
theorem branch {P : Z3 → Prop} {v : Z3 → ℕ} (hv : Colouring P v) {a b c : Z3}
    (h : IsFrame a b c)
    (h100 : P (comb a b c 1 0 0)) (h010 : P (comb a b c 0 1 0)) (h001 : P (comb a b c 0 0 1))
    (h011 : P (comb a b c 0 1 1)) (h101 : P (comb a b c 1 0 1)) (h10m : P (comb a b c 1 0 (-1)))
    (h110 : P (comb a b c 1 1 0)) (h1m1 : P (comb a b c 1 (-1) 1))
    (hm11 : P (comb a b c (-1) 1 1))
    (v001 : v (comb a b c 0 0 1) = 1) (v011 : v (comb a b c 0 1 1) = 1)
    (v101 : v (comb a b c 1 0 1) = 1) :
    ¬(P (comb a b c 1 (-1) 2) ∧ P (comb a b c 0 2 1) ∧ P (comb a b c 0 1 (-2)) ∧
      P (comb a b c 1 2 1)) := by
  rintro ⟨p1, p2, p3, p4⟩
  have pr : ∀ {α β γ α' β' γ' : ℤ}, α * α + β * β + γ * γ ≠ 0 → α' * α' + β' * β' + γ' * γ' ≠ 0 →
      α * α' + β * β' + γ * γ' = 0 → P (comb a b c α β γ) → P (comb a b c α' β' γ') →
      v (comb a b c α β γ) + v (comb a b c α' β' γ') ≤ 1 := fun n1 n2 ho hP hP' =>
    hv.1 _ _ (comb_ne_zero h n1) (comb_ne_zero h n2) (by rw [dot_comb h, ho]) hP hP'
  have tr : ∀ {α β γ α' β' γ' α'' β'' γ'' : ℤ}, α * α + β * β + γ * γ ≠ 0 →
      α' * α' + β' * β' + γ' * γ' ≠ 0 → α'' * α'' + β'' * β'' + γ'' * γ'' ≠ 0 →
      α * α' + β * β' + γ * γ' = 0 → α * α'' + β * β'' + γ * γ'' = 0 →
      α' * α'' + β' * β'' + γ' * γ'' = 0 → P (comb a b c α β γ) → P (comb a b c α' β' γ') →
      P (comb a b c α'' β'' γ'') →
      v (comb a b c α β γ) + v (comb a b c α' β' γ') + v (comb a b c α'' β'' γ'') = 1 :=
    fun n1 n2 n3 o1 o2 o3 hP hP' hP'' =>
      hv.2 _ _ _ (comb_ne_zero h n1) (comb_ne_zero h n2) (comb_ne_zero h n3)
        (by rw [dot_comb h, o1]) (by rw [dot_comb h, o2]) (by rw [dot_comb h, o3]) hP hP' hP''
  have e100 := pr (by norm_num) (by norm_num) (by norm_num) h100 h001
  have e010 := pr (by norm_num) (by norm_num) (by norm_num) h010 h001
  have e110 := pr (by norm_num) (by norm_num) (by norm_num) h110 h001
  have e10m := tr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h010 h101 h10m
  have e1m1 := pr (by norm_num) (by norm_num) (by norm_num) h1m1 h011
  have em11 := pr (by norm_num) (by norm_num) (by norm_num) hm11 h101
  have e1m2 := tr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hm11 h110 p1
  have e021 := pr (by norm_num) (by norm_num) (by norm_num) p2 p1
  have e01m := tr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h100 p2 p3
  have e121 := pr (by norm_num) (by norm_num) (by norm_num) p4 p3
  have last := tr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h1m1 h10m p4
  omega

/-- The representative of a ray: the first nonzero coordinate is positive. -/
def canon (x : Z3) : Z3 :=
  if 0 < x.1 ∨ (x.1 = 0 ∧ (0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 ≤ x.2.2))) then x
  else (-x.1, -x.2.1, -x.2.2)

/-- The rays of weight one: coordinates `0, ±1`. -/
def heavy : List Z3 :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0),
    (1, -1, 0), (1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]

/-- The rays of weight one half. -/
def light : List Z3 :=
  [(0, 1, 2), (0, 1, -2), (0, 2, 1), (0, 2, -1), (1, 0, 2), (1, 0, -2), (2, 0, 1), (2, 0, -1),
    (1, 2, 0), (1, -2, 0), (2, 1, 0), (2, -1, 0), (1, 1, 2), (1, 1, -2), (1, -1, 2), (1, -1, -2),
    (1, 2, 1), (1, 2, -1), (1, -2, 1), (1, -2, -1), (2, 1, 1), (2, 1, -1), (2, -1, 1),
    (2, -1, -1)]

/-- The rays of the two branches of a frame. -/
def rayA (a b c : Z3) : List Z3 :=
  [comb a b c 1 (-1) 2, comb a b c 0 2 1, comb a b c 0 1 (-2), comb a b c 1 2 1]

/-- The frames: a coordinate axis and signs for the other two. -/
def frames : List (Z3 × Z3 × Z3) :=
  [((1, 0, 0), (0, 1, 0), (0, 0, 1)), ((-1, 0, 0), (0, 1, 0), (0, 0, 1)),
    ((1, 0, 0), (0, -1, 0), (0, 0, 1)), ((-1, 0, 0), (0, -1, 0), (0, 0, 1)),
    ((0, 1, 0), (0, 0, 1), (1, 0, 0)), ((0, -1, 0), (0, 0, 1), (1, 0, 0)),
    ((0, 1, 0), (0, 0, -1), (1, 0, 0)), ((0, -1, 0), (0, 0, -1), (1, 0, 0)),
    ((0, 0, 1), (1, 0, 0), (0, 1, 0)), ((0, 0, -1), (1, 0, 0), (0, 1, 0)),
    ((0, 0, 1), (-1, 0, 0), (0, 1, 0)), ((0, 0, -1), (-1, 0, 0), (0, 1, 0))]

theorem frames_spec : ∀ F ∈ frames, IsFrame F.1 F.2.1 F.2.2 ∧ IsFrame F.2.1 F.1 F.2.2 ∧
    (∀ α ∈ [(1 : ℤ), 0, -1], ∀ β ∈ [(1 : ℤ), 0, -1], ∀ γ ∈ [(1 : ℤ), 0, -1],
      α * α + β * β + γ * γ ≠ 0 → canon (comb F.1 F.2.1 F.2.2 α β γ) ∈ heavy) ∧
    ∀ x ∈ rayA F.1 F.2.1 F.2.2, ∀ y ∈ rayA F.2.1 F.1 F.2.2,
      canon x ∈ light ∧ canon y ∈ light ∧ canon x ≠ canon y := by
  unfold IsFrame
  decide +kernel

/-- **At least two light rays are missing** from a coloured set that contains all heavy rays. -/
theorem two_missing {P : Z3 → Prop} {v : Z3 → ℕ}
    (hv : Colouring (fun x => P (canon x)) fun x => v (canon x)) (hP : ∀ x ∈ heavy, P x) :
    ∃ x ∈ light, ∃ y ∈ light, x ≠ y ∧ ¬P x ∧ ¬P y := by
  have key : ∀ F ∈ frames, v (canon (comb F.1 F.2.1 F.2.2 0 0 1)) = 1 →
      v (canon (comb F.1 F.2.1 F.2.2 0 1 1)) = 1 → v (canon (comb F.1 F.2.1 F.2.2 1 0 1)) = 1 →
      ∃ x ∈ light, ∃ y ∈ light, x ≠ y ∧ ¬P x ∧ ¬P y := by
    intro F hF h1 h2 h3
    obtain ⟨hf, hf', hh, hl⟩ := frames_spec F hF
    have hP' : ∀ α ∈ [(1 : ℤ), 0, -1], ∀ β ∈ [(1 : ℤ), 0, -1], ∀ γ ∈ [(1 : ℤ), 0, -1],
        α * α + β * β + γ * γ ≠ 0 → P (canon (comb F.1 F.2.1 F.2.2 α β γ)) :=
      fun α hα β hβ γ hγ hne => hP _ (hh α hα β hβ γ hγ hne)
    have hsw : ∀ α β γ, comb F.2.1 F.1 F.2.2 α β γ = comb F.1 F.2.1 F.2.2 β α γ := by
      intro α β γ
      simp only [comb]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
    have bA := branch hv hf (hP' 1 (by simp) 0 (by simp) 0 (by simp) (by norm_num))
      (hP' 0 (by simp) 1 (by simp) 0 (by simp) (by norm_num))
      (hP' 0 (by simp) 0 (by simp) 1 (by simp) (by norm_num))
      (hP' 0 (by simp) 1 (by simp) 1 (by simp) (by norm_num))
      (hP' 1 (by simp) 0 (by simp) 1 (by simp) (by norm_num))
      (hP' 1 (by simp) 0 (by simp) (-1) (by simp) (by norm_num))
      (hP' 1 (by simp) 1 (by simp) 0 (by simp) (by norm_num))
      (hP' 1 (by simp) (-1) (by simp) 1 (by simp) (by norm_num))
      (hP' (-1) (by simp) 1 (by simp) 1 (by simp) (by norm_num)) h1 h2 h3
    have bB := branch hv hf'
      (by rw [hsw]; exact hP' 0 (by simp) 1 (by simp) 0 (by simp) (by norm_num))
      (by rw [hsw]; exact hP' 1 (by simp) 0 (by simp) 0 (by simp) (by norm_num))
      (by rw [hsw]; exact hP' 0 (by simp) 0 (by simp) 1 (by simp) (by norm_num))
      (by rw [hsw]; exact hP' 1 (by simp) 0 (by simp) 1 (by simp) (by norm_num))
      (by rw [hsw]; exact hP' 0 (by simp) 1 (by simp) 1 (by simp) (by norm_num))
      (by rw [hsw]; exact hP' 0 (by simp) 1 (by simp) (-1) (by simp) (by norm_num))
      (by rw [hsw]; exact hP' 1 (by simp) 1 (by simp) 0 (by simp) (by norm_num))
      (by rw [hsw]; exact hP' (-1) (by simp) 1 (by simp) 1 (by simp) (by norm_num))
      (by rw [hsw]; exact hP' 1 (by simp) (-1) (by simp) 1 (by simp) (by norm_num))
      (by rw [hsw]; exact h1) (by rw [hsw]; exact h3) (by rw [hsw]; exact h2)
    have miss : ∀ {a b c : Z3}, ¬(P (canon (comb a b c 1 (-1) 2)) ∧ P (canon (comb a b c 0 2 1)) ∧
        P (canon (comb a b c 0 1 (-2))) ∧ P (canon (comb a b c 1 2 1))) →
        ∃ x ∈ rayA a b c, ¬P (canon x) := by
      intro a b c hn
      by_contra hno
      push Not at hno
      exact hn ⟨hno _ (by simp [rayA]), hno _ (by simp [rayA]), hno _ (by simp [rayA]),
        hno _ (by simp [rayA])⟩
    obtain ⟨x, hx, hPx⟩ := miss bA
    obtain ⟨y, hy, hPy⟩ := miss bB
    obtain ⟨hx', hy', hxy⟩ := hl x hx y hy
    exact ⟨_, hx', _, hy', hxy, hPx, hPy⟩
  have tr := fun x y z hx hy hz o1 o2 o3 p1 p2 p3 =>
    hv.2 x y z hx hy hz o1 o2 o3 p1 p2 p3
  have hax := tr (1, 0, 0) (0, 1, 0) (0, 0, 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hP _ (by decide)) (hP _ (by decide)) (hP _ (by decide))
  have hx := tr (1, 0, 0) (0, 1, 1) (0, 1, -1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hP _ (by decide)) (hP _ (by decide)) (hP _ (by decide))
  have hy := tr (0, 1, 0) (1, 0, 1) (1, 0, -1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hP _ (by decide)) (hP _ (by decide)) (hP _ (by decide))
  have hz := tr (0, 0, 1) (1, 1, 0) (1, -1, 0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hP _ (by decide)) (hP _ (by decide)) (hP _ (by decide))
  simp only [show canon (1, 0, 0) = (1, 0, 0) by decide, show canon (0, 1, 0) = (0, 1, 0) by decide,
    show canon (0, 0, 1) = (0, 0, 1) by decide, show canon (0, 1, 1) = (0, 1, 1) by decide,
    show canon (0, 1, -1) = (0, 1, -1) by decide, show canon (1, 0, 1) = (1, 0, 1) by decide,
    show canon (1, 0, -1) = (1, 0, -1) by decide, show canon (1, 1, 0) = (1, 1, 0) by decide,
    show canon (1, -1, 0) = (1, -1, 0) by decide] at hax hx hy hz
  have red : ∀ F ∈ frames, ∀ p q r : Z3, canon (comb F.1 F.2.1 F.2.2 0 0 1) = p →
      canon (comb F.1 F.2.1 F.2.2 0 1 1) = q → canon (comb F.1 F.2.1 F.2.2 1 0 1) = r →
      v p = 1 → v q = 1 → v r = 1 → ∃ x ∈ light, ∃ y ∈ light, x ≠ y ∧ ¬P x ∧ ¬P y := by
    rintro F hF p q r rfl rfl rfl h1 h2 h3
    exact key F hF h1 h2 h3
  rcases (by omega : v (0, 0, 1) = 1 ∨ v (1, 0, 0) = 1 ∨ v (0, 1, 0) = 1) with h | h | h
  · rcases (by omega : v (0, 1, 1) = 1 ∨ v (0, 1, -1) = 1) with h1 | h1 <;>
      rcases (by omega : v (1, 0, 1) = 1 ∨ v (1, 0, -1) = 1) with h2 | h2
    · exact red ((1, 0, 0), (0, 1, 0), (0, 0, 1)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2
    · exact red ((-1, 0, 0), (0, 1, 0), (0, 0, 1)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2
    · exact red ((1, 0, 0), (0, -1, 0), (0, 0, 1)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2
    · exact red ((-1, 0, 0), (0, -1, 0), (0, 0, 1)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2
  · rcases (by omega : v (1, 0, 1) = 1 ∨ v (1, 0, -1) = 1) with h1 | h1 <;>
      rcases (by omega : v (1, 1, 0) = 1 ∨ v (1, -1, 0) = 1) with h2 | h2
    · exact red ((0, 1, 0), (0, 0, 1), (1, 0, 0)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2
    · exact red ((0, -1, 0), (0, 0, 1), (1, 0, 0)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2
    · exact red ((0, 1, 0), (0, 0, -1), (1, 0, 0)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2
    · exact red ((0, -1, 0), (0, 0, -1), (1, 0, 0)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2
  · rcases (by omega : v (1, 1, 0) = 1 ∨ v (1, -1, 0) = 1) with h1 | h1 <;>
      rcases (by omega : v (0, 1, 1) = 1 ∨ v (0, 1, -1) = 1) with h2 | h2
    · exact red ((0, 0, 1), (1, 0, 0), (0, 1, 0)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2
    · exact red ((0, 0, -1), (1, 0, 0), (0, 1, 0)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2
    · exact red ((0, 0, 1), (-1, 0, 0), (0, 1, 0)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2
    · exact red ((0, 0, -1), (-1, 0, 0), (0, 1, 0)) (by decide) _ _ _ (by decide) (by decide)
        (by decide) h h1 h2

end KSMeasure
