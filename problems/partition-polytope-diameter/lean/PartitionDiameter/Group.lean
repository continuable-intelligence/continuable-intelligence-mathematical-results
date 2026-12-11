import PartitionDiameter.Steps

/-!
# Groups of identical layers

A family of identical layers with `t ≥ 2` nontrivial cycles is resolved at the price `4/3` per
layer. The construction generalises Section 4 of the report `attacks_retry` of the repository
graph-theory-AI (MIT licence), where six identical layers take eight exchanges: independent bits
replace the three linear forms on `𝔽₂²`, and the subdivision of the cycles is built in.
-/

set_option autoImplicit false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Equiv Equiv.Perm

variable {β : Type*}

/-- Piecewise permutations: `P` where the bit of the class is set, `Q` elsewhere. -/
def pw (root : β → β) (P Q : Perm β) (hP : ∀ v, root (P v) = root v)
    (hQ : ∀ v, root (Q v) = root v) (x : β → Bool) : Perm β where
  toFun v := if x (root v) then P v else Q v
  invFun v := if x (root v) then P.symm v else Q.symm v
  left_inv v := by
    by_cases h : x (root v)
    · simp [h, hP]
    · simp [h, hQ]
  right_inv v := by
    have hP' : root (P.symm v) = root v := by rw [← hP]; simp
    have hQ' : root (Q.symm v) = root v := by rw [← hQ]; simp
    by_cases h : x (root v)
    · simp [h, hP']
    · simp [h, hQ']

/-- The data of a permutation without fixed points: the representatives `A` of its cycles, the
class map, and a cyclic order of the representatives. -/
structure Frame (F : Perm β) where
  A : Set β
  root : β → β
  τ : Perm β
  ne : ∀ v, F v ≠ v
  root_mem : ∀ v, root v ∈ A
  root_same : ∀ v, F.SameCycle (root v) v
  uniq : ∀ a ∈ A, ∀ a' ∈ A, F.SameCycle a a' → a = a'
  cyc : τ.IsCycleOn A
  fix : ∀ v ∉ A, τ v = v
  τne : ∀ a ∈ A, τ a ≠ a

namespace Frame

variable {F : Perm β} (D : Frame F)

theorem root_eq {v w : β} (h : F.SameCycle v w) : D.root v = D.root w :=
  D.uniq _ (D.root_mem v) _ (D.root_mem w) ((D.root_same v).trans (h.trans (D.root_same w).symm))

theorem root_of_mem {a : β} (ha : a ∈ D.A) : D.root a = a :=
  D.uniq _ (D.root_mem a) _ ha (D.root_same a)

theorem root_F (v : β) : D.root (F v) = D.root v :=
  D.root_eq (sameCycle_apply_left.2 (SameCycle.refl _ _))

theorem F_notMem {a : β} (ha : a ∈ D.A) : F a ∉ D.A := fun h =>
  D.ne a ((D.root_of_mem h).symm.trans ((D.root_F a).trans (D.root_of_mem ha)))

theorem τmem {a : β} (ha : a ∈ D.A) : D.τ a ∈ D.A := D.cyc.1.1 ha

theorem τimem {a : β} (ha : a ∈ D.A) : D.τ⁻¹ a ∈ D.A := D.cyc.inv.1.1 ha

section

variable [DecidableEq β]

/-- The exchange of every representative with its successor, as a function. -/
def wf (v : β) : β := swap (D.root v) (F (D.root v)) v

theorem wf_root {a : β} (ha : a ∈ D.A) : D.wf a = F a := by
  rw [wf, D.root_of_mem ha, swap_apply_left]

theorem wf_succ {a : β} (ha : a ∈ D.A) : D.wf (F a) = a := by
  rw [wf, D.root_F, D.root_of_mem ha, swap_apply_right]

theorem wf_other {v : β} (h1 : v ≠ D.root v) (h2 : v ≠ F (D.root v)) : D.wf v = v :=
  swap_apply_of_ne_of_ne h1 h2

theorem wf_cases (v : β) : (v ∈ D.A ∧ D.root v = v) ∨ (∃ a ∈ D.A, v = F a ∧ D.root v = a) ∨
    (v ≠ D.root v ∧ v ≠ F (D.root v)) := by
  by_cases h1 : v = D.root v
  · left
    rw [h1, D.root_of_mem (D.root_mem v)]
    exact ⟨D.root_mem v, rfl⟩
  · right
    by_cases h2 : v = F (D.root v)
    · exact Or.inl ⟨D.root v, D.root_mem v, h2, rfl⟩
    · exact Or.inr ⟨h1, h2⟩

theorem root_wf (v : β) : D.root (D.wf v) = D.root v := by
  rcases D.wf_cases v with ⟨h, -⟩ | ⟨a, ha, rfl, -⟩ | ⟨h1, h2⟩
  · rw [D.wf_root h, D.root_F]
  · rw [D.wf_succ ha, D.root_F]
  · rw [D.wf_other h1 h2]

theorem wf_wf (v : β) : D.wf (D.wf v) = v := by
  rcases D.wf_cases v with ⟨h, -⟩ | ⟨a, ha, rfl, -⟩ | ⟨h1, h2⟩
  · rw [D.wf_root h, D.wf_succ h]
  · rw [D.wf_succ ha, D.wf_root ha]
  · rw [D.wf_other h1 h2, D.wf_other h1 h2]

/-- The exchange of every representative with its successor. -/
def W : Perm β := ⟨D.wf, D.wf, D.wf_wf, D.wf_wf⟩

/-- The choice of one of two special clusters in every cycle. -/
def s (x : β → Bool) : Perm β := pw D.root 1 D.W (fun _ => rfl) D.root_wf x

/-- The arcs of the second half. -/
def G (x : β → Bool) : Perm β := pw D.root D.W F D.root_wf D.root_F x

theorem s_true {x : β → Bool} {v : β} (h : x (D.root v) = true) : D.s x v = v := if_pos h

theorem s_false {x : β → Bool} {v : β} (h : x (D.root v) = false) : D.s x v = D.wf v :=
  if_neg (by simp [h])

theorem G_true {x : β → Bool} {v : β} (h : x (D.root v) = true) : D.G x v = D.wf v := if_pos h

theorem G_false {x : β → Bool} {v : β} (h : x (D.root v) = false) : D.G x v = F v :=
  if_neg (by simp [h])

theorem root_s (x : β → Bool) (v : β) : D.root (D.s x v) = D.root v := by
  cases h : x (D.root v) with
  | true => rw [D.s_true h]
  | false => rw [D.s_false h, D.root_wf]

theorem root_G (x : β → Bool) (v : β) : D.root (D.G x v) = D.root v := by
  cases h : x (D.root v) with
  | true => rw [D.G_true h, D.root_wf]
  | false => rw [D.G_false h, D.root_F]

theorem s_congr {x y : β → Bool} {v : β} (h : x (D.root v) = y (D.root v)) :
    D.s x v = D.s y v := by
  cases h' : y (D.root v) with
  | true => rw [D.s_true h', D.s_true (h.trans h')]
  | false => rw [D.s_false h', D.s_false (h.trans h')]

/-- The flipped bit. -/
def flip (a : β) (x : β → Bool) : β → Bool := Function.update x a (!x a)

omit D in
theorem flip_flip (a : β) (x : β → Bool) : flip a (flip a x) = x := by
  simp [flip]

theorem s_flip {a : β} (ha : a ∈ D.A) (x : β → Bool) : D.s (flip a x) a = D.s x (F a) := by
  have h1 : D.root a = a := D.root_of_mem ha
  have h2 : D.root (F a) = a := (D.root_F a).trans h1
  cases h : x a with
  | true =>
    rw [D.s_false (by simp [h1, flip, h]), D.s_true (by rw [h2, h]), D.wf_root ha]
  | false =>
    rw [D.s_true (by simp [h1, flip, h]), D.s_false (by rw [h2, h]), D.wf_succ ha]

/-- The cyclic order of the chosen clusters. -/
def τx (x : β → Bool) : Perm β := D.s x * D.τ * (D.s x)⁻¹

theorem τx_apply (x : β → Bool) (v : β) : D.τx x (D.s x v) = D.s x (D.τ v) := by
  simp [τx]

theorem τx_inv_apply (x : β → Bool) (v : β) : (D.τx x)⁻¹ (D.s x v) = D.s x (D.τ⁻¹ v) := by
  simp [τx, mul_assoc]

theorem τx_cyc (x : β → Bool) : (D.τx x).IsCycleOn (D.s x '' D.A) := D.cyc.conj

theorem τx_fix (x : β → Bool) : ∀ v ∉ D.s x '' D.A, D.τx x v = v := by
  intro v hv
  have h : (D.s x)⁻¹ v ∉ D.A := fun h => hv ⟨_, h, by simp⟩
  rw [τx, Perm.mul_apply, Perm.mul_apply, D.fix _ h]
  simp

theorem τx_inv_fix (x : β → Bool) : ∀ v ∉ D.s x '' D.A, (D.τx x)⁻¹ v = v := fun v hv => by
  rw [inv_eq_iff_eq, D.τx_fix x v hv]

/-- The exchange `x` of the first half. -/
def σ₁ (x : β → Bool) : Perm β := (D.τx x)⁻¹ * F

/-- The exchange `x` of the second half. -/
def σ₂ (x : β → Bool) : Perm β := D.τx x * D.G x

omit D [DecidableEq β] in
theorem cyc_moved {σ : Perm β} {S : Set β} (h : σ.IsCycleOn S) (hfix : ∀ v ∉ S, σ v = v) :
    σ.IsCycleOn {v | σ v ≠ v} := by
  have hm : ∀ v, σ v ≠ v → v ∈ S := fun v hv => by
    by_contra hc
    exact hv (hfix v hc)
  exact ⟨bijOn_of_fix fun v hv => not_not.1 hv, fun v hv w hw => h.2 (hm v hv) (hm w hw)⟩

theorem s_same [Finite β] (x : β → Bool) {a : β} {v : β} (h : D.root v = a) :
    F.SameCycle (D.s x a) v := by
  have ha : a ∈ D.A := h ▸ D.root_mem v
  have h1 : F.SameCycle a v := h ▸ D.root_same v
  cases h' : x (D.root a) with
  | true => rwa [D.s_true h']
  | false => rw [D.s_false h', D.wf_root ha, sameCycle_apply_left]; exact h1

theorem σ₁_cyc [Finite β] (x : β → Bool) : (D.σ₁ x).IsCycleOn {v | D.σ₁ x v ≠ v} := by
  refine cyc_moved (isCycleOn_inv_mul (π := F) (X := D.s x '' D.A) (fun v _ => D.ne v)
    (D.τx_cyc x) (D.τx_fix x) (fun v _ => ?_) ?_) fun v hv => absurd (D.ne v) hv
  · exact ⟨D.s x (D.root v), ⟨_, D.root_mem v, rfl⟩, D.s_same x rfl⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ h
    have := D.root_eq h
    rw [D.root_s, D.root_s, D.root_of_mem ha, D.root_of_mem ha'] at this
    rw [this]

theorem root_pow (x : β → Bool) (k : ℕ) (v : β) : D.root ((D.G x ^ k) v) = D.root v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, D.root_G, ih]

theorem G_root [Finite β] (x : β → Bool) {v w : β} (h : (D.G x).SameCycle v w) :
    D.root v = D.root w := by
  obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
  exact (D.root_pow x k v).symm

theorem G_same [Finite β] {x : β → Bool} {v w : β} (hx : x (D.root v) = false)
    (h : F.SameCycle v w) : (D.G x).SameCycle v w := by
  obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
  refine ⟨k, ?_⟩
  rw [zpow_natCast]
  clear h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, D.G_false, pow_succ', Perm.mul_apply]
    rw [← ih, D.root_pow, hx]

theorem σ₂_cyc [Finite β] (x : β → Bool) : (D.σ₂ x).IsCycleOn {v | D.σ₂ x v ≠ v} := by
  have key : ((D.τx x)⁻¹⁻¹ * D.G x).IsCycleOn {v | D.G x v ≠ v} := by
    refine isCycleOn_inv_mul (X := D.s x '' D.A) ?_ (D.τx_cyc x).inv (D.τx_inv_fix x) ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      have ha' := D.root_of_mem ha
      rw [Set.mem_ofPred_eq]
      cases h : x a with
      | true =>
        rw [D.s_true (by rw [ha', h]), D.G_true (by rw [ha', h]), D.wf_root ha]
        exact D.ne a
      | false =>
        rw [D.s_false (by rw [ha', h]), D.wf_root ha, D.G_false (by rw [D.root_F, ha', h])]
        exact D.ne _
    · intro v hv
      refine ⟨D.s x (D.root v), ⟨_, D.root_mem v, rfl⟩, ?_⟩
      have hr := D.root_of_mem (D.root_mem v)
      cases h : x (D.root v) with
      | false =>
        refine D.G_same ?_ (D.s_same x rfl)
        rw [D.root_s, hr, h]
      | true =>
        rw [D.s_true (by rw [hr, h])]
        rcases D.wf_cases v with ⟨-, h1⟩ | ⟨a, ha, rfl, h1⟩ | ⟨h1, h2⟩
        · rw [h1]
        · rw [h1]
          rw [h1] at h
          have : D.G x a = F a := by
            rw [D.G_true (by rw [D.root_of_mem ha, h]), D.wf_root ha]
          rw [← this, sameCycle_apply_right]
        · exact absurd ((D.G_true h).trans (D.wf_other h1 h2)) hv
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ h
      have := D.G_root x h
      rw [D.root_s, D.root_s, D.root_of_mem ha, D.root_of_mem ha'] at this
      rw [this]
  rw [inv_inv] at key
  refine cyc_moved (S := {v | D.G x v ≠ v}) key fun v hv => ?_
  have hv' : D.G x v = v := not_not.1 hv
  rw [σ₂, Perm.mul_apply, hv']
  refine D.τx_fix x v ?_
  rintro ⟨a, ha, rfl⟩
  have ha' := D.root_of_mem ha
  cases h : x a with
  | true =>
    rw [D.s_true (by rw [ha', h]), D.G_true (by rw [ha', h]), D.wf_root ha] at hv'
    exact D.ne a hv'
  | false =>
    rw [D.s_false (by rw [ha', h]), D.wf_root ha, D.G_false (by rw [D.root_F, ha', h])] at hv'
    exact D.ne _ hv'

theorem notMem_image {x : β → Bool} {v : β} (h : v ≠ D.s x (D.root v)) : v ∉ D.s x '' D.A := by
  rintro ⟨a, ha, rfl⟩
  rw [D.root_s, D.root_of_mem ha] at h
  exact h rfl

theorem σ₁_eq {x : β → Bool} {v : β} (h : F v ≠ D.s x (D.root v)) : D.σ₁ x v = F v := by
  rw [σ₁, Perm.mul_apply]
  exact D.τx_inv_fix x _ (D.notMem_image (by rwa [D.root_F]))

theorem σ₁_token {x : β → Bool} {v : β} (h : F v = D.s x (D.root v)) :
    D.σ₁ x v = D.s x (D.τ⁻¹ (D.root v)) := by
  rw [σ₁, Perm.mul_apply, h, D.τx_inv_apply]

/-- The originals of the second half. -/
def Orig (y : β → Bool) (v : β) : Prop := y (D.root v) = decide (D.root v = v)

instance (y : β → Bool) : DecidablePred (D.Orig y) := fun v => by
  unfold Orig; infer_instance

theorem G_orig {y : β → Bool} {u : β} (h : D.Orig y u) : D.G y u = F u := by
  unfold Orig at h
  by_cases hu : D.root u = u
  · rw [decide_eq_true hu] at h
    rw [D.G_true h, D.wf_root (hu ▸ D.root_mem u)]
  · rw [decide_eq_false hu] at h
    exact D.G_false h

theorem σ₂_orig {y : β → Bool} {u : β} (h : D.Orig y u) : D.σ₂ y u = F u := by
  rw [σ₂, Perm.mul_apply, D.G_orig h]
  refine D.τx_fix y _ (D.notMem_image ?_)
  rw [D.root_F]
  unfold Orig at h
  have hr := D.root_of_mem (D.root_mem u)
  by_cases hu : D.root u = u
  · rw [decide_eq_true hu] at h
    rw [D.s_true (by rw [hr, h]), hu]
    exact D.ne u
  · rw [decide_eq_false hu] at h
    rw [D.s_false (by rw [hr, h]), D.wf_root (D.root_mem u)]
    exact fun h => hu (F.injective h).symm

theorem not_orig {a : β} (ha : a ∈ D.A) (y : β → Bool) : ¬ D.Orig y (D.s y (F a)) ∧
    D.root (D.s y (F a)) = a ∧ D.σ₂ y (D.s y (F a)) = D.s y (D.τ a) := by
  have ha' := D.root_of_mem ha
  have hr : D.root (D.s y (F a)) = a := by rw [D.root_s, D.root_F, ha']
  have hrF : D.root (F a) = a := by rw [D.root_F, ha']
  have hG : D.G y (D.s y (F a)) = D.s y a := by
    cases h : y a with
    | true =>
      rw [D.s_true (by rw [hrF, h]), D.G_true (by rw [hrF, h]), D.wf_succ ha,
        D.s_true (by rw [ha', h])]
    | false =>
      rw [D.s_false (by rw [hrF, h]), D.wf_succ ha, D.G_false (by rw [ha', h]),
        D.s_false (by rw [ha', h]), D.wf_root ha]
  refine ⟨?_, hr, by rw [σ₂, Perm.mul_apply, hG, D.τx_apply]⟩
  unfold Orig
  rw [hr]
  cases h : y a with
  | true =>
    rw [D.s_true (by rw [hrF, h])]
    simpa using (D.ne a).symm
  | false =>
    rw [D.s_false (by rw [hrF, h]), D.wf_succ ha]
    simp

theorem of_not_orig {y : β → Bool} {u : β} (h : ¬ D.Orig y u) (hu : D.σ₂ y u ≠ u) :
    u = D.s y (F (D.root u)) := by
  unfold Orig at h
  have hr := D.root_of_mem (D.root_mem u)
  cases hy : y (D.root u) with
  | false =>
    rw [hy] at h
    have hu' : D.root u = u := by
      by_contra hc
      exact h (by simp [hc])
    rw [D.s_false (by rw [D.root_F, hr, hy]), D.wf_succ (D.root_mem u), hu']
  | true =>
    rw [hy] at h
    have hu' : u ≠ D.root u := fun hc => h (by simp [← hc])
    rw [D.s_true (by rw [D.root_F, hr, hy])]
    by_contra hc
    refine hu ?_
    rw [σ₂, Perm.mul_apply, D.G_true hy, D.wf_other hu' hc]
    refine D.τx_fix y _ (D.notMem_image ?_)
    rwa [D.s_true (by rw [hr, hy])]

/-- The items of a group: whole layers `x`, and half layers. -/
abbrev Item : Type _ := ((β → Bool) × β) ⊕ {z : (β → Bool) × β // D.Orig z.1 z.2}

/-- The positions in the first half. -/
def pos₁ [Fintype β] (P : Finset (β → Bool)) : D.Item → β :=
  Sum.elim (fun z => if z.1 ∈ P then D.σ₁ z.1 z.2 else z.2) fun z => z.1.2

/-- The positions in the second half. -/
def pos₂ [Fintype β] (Q : Finset (β → Bool)) : D.Item → β :=
  Sum.elim (fun z => if flip (D.τ⁻¹ (D.root z.2)) z.1 ∈ Q then F z.2 else D.σ₁ z.1 z.2)
    fun z => if z.1.1 ∈ Q then F z.1.2 else z.1.2

theorem step₁ [Fintype β] (P : Finset (β → Bool)) (x : β → Bool) (hx : x ∉ P) :
    Within (D.pos₁ P) (D.pos₁ (insert x P)) 1 := by
  refine Within.step (D.σ₁_cyc x) (fun v => Sum.inl (x, v)) (fun v _ => ?_) (fun v _ => ?_) ?_
  · exact if_neg hx
  · exact if_pos (Finset.mem_insert_self x P)
  · rintro (⟨x', v⟩ | z) h
    · by_cases hx' : x' = x
      · subst hx'
        by_cases hv : D.σ₁ x' v = v
        · simp [pos₁, hv]
        · exact absurd rfl (h v hv)
      · simp [pos₁, hx']
    · rfl

theorem step₂ [Fintype β] (Q : Finset (β → Bool)) (y : β → Bool) (hy : y ∉ Q) :
    Within (D.pos₂ Q) (D.pos₂ (insert y Q)) 1 := by
  let tok : β → D.Item := fun u => Sum.inl (flip (D.root u) y,
    F⁻¹ (D.s (flip (D.root u) y) (D.τ (D.root u))))
  let it : β → D.Item := fun u => if h : D.Orig y u then Sum.inr ⟨(y, u), h⟩ else tok u
  have it1 : ∀ u (h : D.Orig y u), it u = Sum.inr ⟨(y, u), h⟩ := fun u h => dif_pos h
  have it2 : ∀ u, ¬ D.Orig y u → it u = tok u := fun u h => dif_neg h
  -- the facts on tokens
  have hF : ∀ w : β, F (F⁻¹ w) = w := fun w => by simp
  have hrt : ∀ u, D.root (F⁻¹ (D.s (flip (D.root u) y) (D.τ (D.root u)))) = D.τ (D.root u) := by
    intro u
    rw [← D.root_F, hF, D.root_s, D.root_of_mem (D.τmem (D.root_mem u))]
  have hst : ∀ u, D.s (flip (D.root u) y) (D.τ (D.root u)) = D.s y (D.τ (D.root u)) := by
    intro u
    refine D.s_congr ?_
    rw [D.root_of_mem (D.τmem (D.root_mem u)), flip,
      Function.update_of_ne (D.τne _ (D.root_mem u))]
  have hττ : ∀ a, D.τ⁻¹ (D.τ a) = a := fun a => by simp
  refine Within.step (D.σ₂_cyc y) it (fun u hu => ?_) (fun u hu => ?_) ?_
  · by_cases h : D.Orig y u
    · rw [it1 u h]
      exact if_neg hy
    · rw [it2 u h]
      change (if flip (D.τ⁻¹ (D.root _)) _ ∈ Q then _ else _) = u
      rw [hrt, hττ, flip_flip, if_neg hy, D.σ₁_token (by rw [hF, hrt]), hrt, hττ,
        D.s_flip (D.root_mem u)]
      exact (D.of_not_orig h hu).symm
  · by_cases h : D.Orig y u
    · rw [it1 u h, D.σ₂_orig h]
      exact if_pos (Finset.mem_insert_self y Q)
    · rw [it2 u h]
      change (if flip (D.τ⁻¹ (D.root _)) _ ∈ insert y Q then _ else _) = _
      rw [hrt, hττ, flip_flip, if_pos (Finset.mem_insert_self y Q), hF, hst]
      have h1 := D.of_not_orig h hu
      have h2 := (D.not_orig (D.root_mem u) y).2.2
      rw [← h1] at h2
      exact h2.symm
  · rintro (⟨x, w⟩ | ⟨⟨y', v⟩, hv⟩) h
    · by_cases hx : flip (D.τ⁻¹ (D.root w)) x = y
      · by_cases hw : F w = D.s x (D.root w)
        · exfalso
          set a := D.τ⁻¹ (D.root w) with ha
          have haA : a ∈ D.A := D.τimem (D.root_mem w)
          have hτa : D.τ a = D.root w := by simp [ha]
          obtain ⟨n1, n2, n3⟩ := D.not_orig haA y
          refine h (D.s y (F a)) ?_ ?_
          · rw [n3]
            intro hc
            have hc' := congrArg D.root hc
            rw [D.root_s, n2, D.root_of_mem (D.τmem haA)] at hc'
            exact D.τne a haA hc'
          · rw [it2 _ n1]
            have hx' : flip a y = x := by rw [← hx, flip_flip]
            change (Sum.inl (flip (D.root (D.s y (F a))) y, F⁻¹ (D.s
              (flip (D.root (D.s y (F a))) y) (D.τ (D.root (D.s y (F a)))))) : D.Item) = _
            rw [n2, hx', hτa, ← hw]
            simp
        · simp [pos₂, D.σ₁_eq hw]
      · refine (if_congr ?_ rfl rfl : (if flip (D.τ⁻¹ (D.root w)) x ∈ insert y Q then F w
          else D.σ₁ x w) = if flip (D.τ⁻¹ (D.root w)) x ∈ Q then F w else D.σ₁ x w)
        rw [Finset.mem_insert, or_iff_right hx]
    · by_cases hy' : y' = y
      · subst hy'
        exact absurd (it1 v hv) (h v (by rw [D.σ₂_orig hv]; exact D.ne v))
      · simp [pos₂, hy']

/-- A group of identical layers. -/
theorem group [Fintype β] : Within (Sum.elim (fun z => z.2) (fun z => z.1.2) : D.Item → β)
    (Sum.elim (fun z => F z.2) (fun z => F z.1.2)) (2 * 2 ^ Fintype.card β) := by
  have h1 := Within.steps D.pos₁ D.step₁
  have h2 := Within.steps D.pos₂ D.step₂
  have e1 : D.pos₁ ∅ = Sum.elim (fun z => z.2) (fun z => z.1.2) := by
    funext z; rcases z with z | z <;> simp [pos₁]
  have e2 : D.pos₁ Finset.univ = D.pos₂ ∅ := by
    funext z; rcases z with z | z <;> simp [pos₁, pos₂]
  have e3 : D.pos₂ Finset.univ = Sum.elim (fun z => F z.2) (fun z => F z.1.2) := by
    funext z; rcases z with z | z <;> simp [pos₂]
  rw [e1, e2] at h1
  rw [e3] at h2
  refine (h1.trans h2).mono ?_
  simp [two_mul]

end

end Frame

end PartitionPolytope
