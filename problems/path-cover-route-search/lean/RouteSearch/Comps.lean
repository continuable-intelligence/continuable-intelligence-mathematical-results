import RouteSearch.MainC

/-!
# The components of a rooted tree without a set of vertices

`comps F t` lists the components of `t` without the vertices of `F`, each rooted at its top vertex.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace RouteSearch

open Classical

namespace RT

variable {V : Type} {B : ℕ}

/-- the part of `t` connected to the root without `F` (meaningful when the root is not in `F`) -/
def cut (F : Finset V) : RT V → RT V
  | node v L => node v (L.flatMap fun c => if c.root ∈ F then [] else [cut F c])

/-- the component of the root, if the root is not in `F` -/
def top (F : Finset V) (t : RT V) : List (RT V) := if t.root ∈ F then [] else [cut F t]

/-- the components that do not contain the root -/
def low (F : Finset V) : RT V → List (RT V)
  | node v L => L.flatMap fun c => (if v ∈ F then top F c else []) ++ low F c

def comps (F : Finset V) (t : RT V) : List (RT V) := top F t ++ low F t

theorem cut_node (F : Finset V) (v : V) (L : List (RT V)) :
    cut F (node v L) = node v (L.flatMap (top F)) := by
  rw [cut]; rfl

theorem low_node (F : Finset V) (v : V) (L : List (RT V)) :
    low F (node v L) = L.flatMap fun c => (if v ∈ F then top F c else []) ++ low F c := by
  rw [low]

@[simp] theorem root_cut (F : Finset V) (t : RT V) : (cut F t).root = t.root := by
  cases t; rw [cut_node]; rfl

theorem top_mem {F : Finset V} {t : RT V} (h : t.root ∈ F) : top F t = [] := if_pos h

theorem top_notMem {F : Finset V} {t : RT V} (h : t.root ∉ F) : top F t = [cut F t] := if_neg h

theorem low_node_mem {F : Finset V} {v : V} (h : v ∈ F) (L : List (RT V)) :
    low F (node v L) = L.flatMap (comps F) := by
  rw [low_node]; simp only [if_pos h]; rfl

theorem low_node_notMem {F : Finset V} {v : V} (h : v ∉ F) (L : List (RT V)) :
    low F (node v L) = L.flatMap (low F) := by
  rw [low_node]; simp only [if_neg h, List.nil_append]

theorem comps_node_mem {F : Finset V} {v : V} (h : v ∈ F) (L : List (RT V)) :
    comps F (node v L) = L.flatMap (comps F) := by
  unfold comps top
  rw [root_node, if_pos h, low_node_mem h]
  rfl

theorem comps_node_notMem {F : Finset V} {v : V} (h : v ∉ F) (L : List (RT V)) :
    comps F (node v L) = node v (L.flatMap (top F)) :: L.flatMap (low F) := by
  unfold comps
  rw [show top F (node v L) = [cut F (node v L)] by unfold top; rw [root_node, if_neg h],
    low_node_notMem h, cut_node]
  rfl

theorem flatMap_congr' {α β : Type} {L : List α} {f g : α → List β} (h : ∀ c ∈ L, f c = g c) :
    L.flatMap f = L.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

/-- nothing is cut off a tree without vertices of `F` -/
theorem cut_disjoint {F : Finset V} {t : RT V} : (∀ x ∈ t.verts, x ∉ F) →
    cut F t = t ∧ low F t = [] := by
  induction t using ind with
  | h v L ih =>
    intro h
    have hc : ∀ c ∈ L, cut F c = c ∧ low F c = [] := fun c hc =>
      ih c hc fun x hx => h x (mem_verts_node.2 (Or.inr ⟨c, hc, hx⟩))
    have hv : v ∉ F := h v (mem_verts_node.2 (Or.inl rfl))
    constructor
    · rw [cut_node]
      congr 1
      have : ∀ c ∈ L, top F c = [c] := fun c hcL => by
        unfold top
        rw [if_neg (h _ (mem_verts_node.2 (Or.inr ⟨c, hcL, root_mem c⟩))), (hc c hcL).1]
      rw [flatMap_congr' this]; simp
    · rw [low_node_notMem hv, flatMap_congr' fun c hcL => (hc c hcL).2]; simp

theorem comps_disjoint {F : Finset V} {t : RT V} (h : ∀ x ∈ t.verts, x ∉ F) : comps F t = [t] := by
  unfold comps top
  rw [if_neg (h _ (root_mem t)), (cut_disjoint h).1, (cut_disjoint h).2]
  rfl

theorem comps_empty (t : RT V) : comps ∅ t = [t] := comps_disjoint (by simp)

theorem perm_flatMap_append {α β : Type} (L : List α) (f g : α → List β) :
    (L.flatMap fun c => f c ++ g c).Perm (L.flatMap f ++ L.flatMap g) := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.flatMap_cons]
    refine (ih.append_left _).trans ?_
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega

/-- the vertices of the components -/
theorem verts_comps (F : Finset V) (t : RT V) :
    ((comps F t).flatMap verts).Perm (t.verts.filter fun x => x ∉ F) := by
  induction t using ind with
  | h v L ih =>
    have h1 : ((L.flatMap (comps F)).flatMap verts).Perm
        ((L.flatMap verts).filter fun x => x ∉ F) := by
      rw [List.flatMap_assoc, List.filter_flatMap]
      exact List.Perm.flatMap_left _ ih
    by_cases hv : v ∈ F
    · rw [comps_node_mem hv, verts_node, List.filter_cons_of_neg (by simp [hv])]
      exact h1
    · rw [comps_node_notMem hv, verts_node, List.filter_cons_of_pos (by simp [hv]),
        List.flatMap_cons, verts_node, List.cons_append, ← List.flatMap_append]
      refine List.Perm.cons _ (List.Perm.trans ?_ h1)
      exact (perm_flatMap_append L (top F) (low F)).symm.flatMap_right _

theorem mem_comps_verts {F : Finset V} {t D : RT V} (hD : D ∈ comps F t) {x : V}
    (hx : x ∈ D.verts) : x ∈ t.verts ∧ x ∉ F := by
  have := (verts_comps F t).mem_iff.1 (List.mem_flatMap.2 ⟨D, hD, hx⟩)
  simpa using this

theorem exists_comp {F : Finset V} {t : RT V} {x : V} (hx : x ∈ t.verts) (hF : x ∉ F) :
    ∃ D ∈ comps F t, x ∈ D.verts :=
  List.mem_flatMap.1 ((verts_comps F t).mem_iff.2 (by simpa using ⟨hx, hF⟩))

theorem comps_nodup {F : Finset V} {t : RT V} (hg : Good t) :
    ((comps F t).flatMap verts).Nodup := (verts_comps F t).nodup_iff.2 (hg.filter _)

theorem good_comps {F : Finset V} {t : RT V} (hg : Good t) {D : RT V} (hD : D ∈ comps F t) :
    Good D := (List.nodup_flatMap.1 (comps_nodup hg)).1 D hD

theorem comps_eq {F : Finset V} {t : RT V} (hg : Good t) {D D' : RT V} (hD : D ∈ comps F t)
    (hD' : D' ∈ comps F t) {x : V} (hx : x ∈ D.verts) (hx' : x ∈ D'.verts) : D = D' := by
  by_contra hne
  have hp := (List.nodup_flatMap.1 (comps_nodup (F := F) hg)).2
  have hs : Std.Symm (Function.onFun List.Disjoint (verts (V := V))) := ⟨fun a b hd => hd.symm⟩
  exact (hp.forall hD hD' hne) hx hx'

/-- cutting in two rounds -/
theorem comps_union [DecidableEq V] (F G : Finset V) (t : RT V) :
    top (F ∪ G) t = (top F t).flatMap (top G) ∧
    (low (F ∪ G) t).Perm ((top F t).flatMap (low G) ++ (low F t).flatMap (comps G)) := by
  induction t using ind with
  | h v L ih =>
    have hT : L.flatMap (top (F ∪ G)) = (L.flatMap (top F)).flatMap (top G) := by
      rw [List.flatMap_assoc]; exact flatMap_congr' fun c hc => (ih c hc).1
    have hB : (L.flatMap (low (F ∪ G))).Perm
        ((L.flatMap (top F)).flatMap (low G) ++ (L.flatMap (low F)).flatMap (comps G)) := by
      rw [List.flatMap_assoc, List.flatMap_assoc]
      exact (List.Perm.flatMap_left _ fun c hc => (ih c hc).2).trans (perm_flatMap_append _ _ _)
    have hC : (L.flatMap (comps (F ∪ G))).Perm ((L.flatMap (comps F)).flatMap (comps G)) := by
      have e1 := perm_flatMap_append L (top (F ∪ G)) (low (F ∪ G))
      have e2 := (perm_flatMap_append L (top F) (low F)).flatMap_right (comps G)
      refine e1.trans (List.Perm.trans ?_ e2.symm)
      rw [List.flatMap_append]
      have e3 := perm_flatMap_append (L.flatMap (top F)) (top G) (low G)
      rw [hT]
      refine (hB.append_left _).trans ?_
      rw [← List.append_assoc]
      exact e3.symm.append_right _
    by_cases hF : v ∈ F
    · have hU : v ∈ F ∪ G := Finset.mem_union_left _ hF
      refine ⟨by unfold top; rw [root_node, if_pos hF, if_pos hU]; rfl, ?_⟩
      rw [low_node_mem hU, low_node_mem hF,
        show top F (node v L) = [] by unfold top; rw [root_node, if_pos hF]]
      exact hC
    · have e0 : top F (node v L) = [node v (L.flatMap (top F))] := by
        rw [top_notMem (by simpa using hF), cut_node]
      rw [e0, low_node_notMem hF, List.flatMap_singleton, List.flatMap_singleton]
      by_cases hG : v ∈ G
      · have hU : v ∈ F ∪ G := Finset.mem_union_right _ hG
        refine ⟨by unfold top; rw [root_node, root_node, if_pos hG, if_pos hU], ?_⟩
        rw [low_node_mem hU, low_node_mem hG]
        refine hC.trans ?_
        rw [← List.flatMap_append]
        exact (perm_flatMap_append L (top F) (low F)).flatMap_right _
      · have hU : v ∉ F ∪ G := by simp [hF, hG]
        refine ⟨?_, ?_⟩
        · conv_lhs => unfold top
          conv_rhs => unfold top
          rw [root_node, root_node, if_neg hG, if_neg hU, cut_node, cut_node]
          exact congrArg (fun l => [node v l]) hT
        · rw [low_node_notMem hU, low_node_notMem hG]
          exact hB

theorem comps_insert [DecidableEq V] (F : Finset V) (r : V) (t : RT V) :
    (comps (insert r F) t).Perm ((comps F t).flatMap (comps {r})) := by
  rw [show insert r F = F ∪ {r} by ext; simp]
  obtain ⟨h1, h2⟩ := comps_union F {r} t
  unfold comps
  rw [List.flatMap_append, h1]
  refine (h2.append_left _).trans ?_
  rw [← List.append_assoc]
  exact (perm_flatMap_append (top F t) (top {r}) (low {r})).symm.append_right _

/-- the part above the vertex, rooted at its top -/
def ups : Ctx V → List (RT V)
  | [] => []
  | (w, R₁, R₂) :: X => [plug X (node w (R₁ ++ R₂))]

theorem root_plug : ∀ (X : Ctx V) (a b : RT V), a.root = b.root → (plug X a).root = (plug X b).root := by
  intro X
  induction X with
  | nil => intro a b h; exact h
  | cons e X ih => obtain ⟨w, R₁, R₂⟩ := e; intro a b _; exact ih _ _ rfl

theorem cut_plug {r : V} : ∀ (X : Ctx V) (c : RT V), Good (plug X c) → r ∈ c.verts → r ≠ c.root →
    (plug X c).root ≠ r ∧ cut {r} (plug X c) = plug X (cut {r} c) ∧
      low {r} (plug X c) = low {r} c := by
  intro X
  induction X with
  | nil => intro c _ _ h; exact ⟨Ne.symm h, rfl, rfl⟩
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    intro c hg hr hne
    have hgp : Good (node w (R₁ ++ c :: R₂)) := by
      obtain ⟨l, hl⟩ := verts_plug X
      have := (hl (node w (R₁ ++ c :: R₂))).nodup_iff.1 hg
      exact (List.nodup_append.1 this).1
    have hcm : c ∈ R₁ ++ c :: R₂ := by simp
    have hw : r ≠ w := fun e => hgp.notMem hcm (e ▸ hr)
    obtain ⟨h1, h2, h3⟩ := ih (node w (R₁ ++ c :: R₂)) hg
      (mem_verts_node.2 (Or.inr ⟨c, hcm, hr⟩)) hw
    have hnd := hgp.nodup
    have hsub : ∀ d ∈ R₁ ++ R₂, d ≠ c ∧ d ∈ R₁ ++ c :: R₂ := by
      intro d hd
      have h := (List.nodup_middle.1 hnd)
      rw [List.nodup_cons] at h
      refine ⟨fun e => h.1 (e ▸ hd), ?_⟩
      rcases List.mem_append.1 hd with h | h <;> simp [h]
    have hdis : ∀ d ∈ R₁ ++ R₂, ∀ x ∈ d.verts, x ∉ ({r} : Finset V) := by
      intro d hd x hx hxr
      rw [Finset.mem_singleton] at hxr
      exact (hsub d hd).1 (hgp.eq_of_mem (hsub d hd).2 hcm (hxr ▸ hx) hr)
    have ht : ∀ d ∈ R₁ ++ R₂, top {r} d = [d] ∧ low {r} d = [] := by
      intro d hd
      refine ⟨?_, (cut_disjoint (hdis d hd)).2⟩
      unfold top
      rw [if_neg (hdis d hd _ (root_mem d)), (cut_disjoint (hdis d hd)).1]
    have ht1 : R₁.flatMap (top {r}) = R₁ := by
      rw [flatMap_congr' fun d hd => (ht d (by simp [hd])).1]; simp
    have ht2 : R₂.flatMap (top {r}) = R₂ := by
      rw [flatMap_congr' fun d hd => (ht d (by simp [hd])).1]; simp
    have hb1 : R₁.flatMap (low {r}) = [] := by
      rw [flatMap_congr' fun d hd => (ht d (by simp [hd])).2]; simp
    have hb2 : R₂.flatMap (low {r}) = [] := by
      rw [flatMap_congr' fun d hd => (ht d (by simp [hd])).2]; simp
    have htc : top {r} c = [cut {r} c] := by
      unfold top; rw [if_neg (by simpa using Ne.symm hne)]
    refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
    · rw [cut_node, List.flatMap_append, List.flatMap_cons, ht1, ht2, htc]
      rfl
    · rw [low_node_notMem (by simpa using Ne.symm hw), List.flatMap_append, List.flatMap_cons,
        hb1, hb2, List.append_nil, List.nil_append]

/-- the components without one vertex -/
theorem comps_one (X : Ctx V) {r : V} {M : List (RT V)} (hg : Good (plug X (node r M))) :
    comps {r} (plug X (node r M)) = ups X ++ M := by
  have hdis : ∀ {w : V} {R : List (RT V)}, Good (node w R) → ∀ d ∈ R, r ∉ d.verts → comps {r} d = [d] :=
    fun _ d _ hr => comps_disjoint fun x hx hxr => hr (Finset.mem_singleton.1 hxr ▸ hx)
  have hM : ∀ {M : List (RT V)}, Good (node r M) → M.flatMap (comps {r}) = M := fun {M} hg => by
    rw [flatMap_congr' fun d hd => hdis hg d hd (hg.notMem hd)]; simp
  cases X with
  | nil =>
    change comps {r} (node r M) = M
    rw [comps_node_mem (by simp), hM hg]
  | cons e X =>
    obtain ⟨w, R₁, R₂⟩ := e
    have hcm : node r M ∈ R₁ ++ node r M :: R₂ := by simp
    have hgp : Good (node w (R₁ ++ node r M :: R₂)) := by
      obtain ⟨l, hl⟩ := verts_plug X
      have := (hl (node w (R₁ ++ node r M :: R₂))).nodup_iff.1 hg
      exact (List.nodup_append.1 this).1
    have hw : r ≠ w := hgp.ne hcm (root_mem (node r M))
    obtain ⟨h1, h2, h3⟩ := cut_plug (r := r) X (node w (R₁ ++ node r M :: R₂)) hg
      (mem_verts_node.2 (Or.inr ⟨_, hcm, root_mem (node r M)⟩)) hw
    have hnd := List.nodup_cons.1 (List.nodup_middle.1 hgp.nodup)
    have hd : ∀ d ∈ R₁ ++ R₂, top {r} d = [d] ∧ low {r} d = [] := by
      intro d hd
      have hdm : d ∈ R₁ ++ node r M :: R₂ := by
        rcases List.mem_append.1 hd with h | h <;> simp [h]
      have hne : d ≠ node r M := fun e => hnd.1 (e ▸ hd)
      have hdis' : ∀ x ∈ d.verts, x ∉ ({r} : Finset V) := fun x hx hxr =>
        hne (hgp.eq_of_mem hdm hcm (Finset.mem_singleton.1 hxr ▸ hx) (root_mem (node r M)))
      refine ⟨?_, (cut_disjoint hdis').2⟩
      unfold top
      rw [if_neg (hdis' _ (root_mem d)), (cut_disjoint hdis').1]
    have ht1 : R₁.flatMap (top {r}) = R₁ := by
      rw [flatMap_congr' fun d hd' => (hd d (by simp [hd'])).1]; simp
    have ht2 : R₂.flatMap (top {r}) = R₂ := by
      rw [flatMap_congr' fun d hd' => (hd d (by simp [hd'])).1]; simp
    have hb1 : R₁.flatMap (low {r}) = [] := by
      rw [flatMap_congr' fun d hd' => (hd d (by simp [hd'])).2]; simp
    have hb2 : R₂.flatMap (low {r}) = [] := by
      rw [flatMap_congr' fun d hd' => (hd d (by simp [hd'])).2]; simp
    have htr : top {r} (node r M) = [] := by unfold top; simp
    have hbr : low {r} (node r M) = M := by rw [low_node_mem (by simp), hM (hgp.kid hcm)]
    change comps {r} (plug X (node w (R₁ ++ node r M :: R₂))) = [plug X (node w (R₁ ++ R₂))] ++ M
    unfold comps
    rw [top_notMem (by simpa using h1), h2, h3, cut_node, low_node_notMem (by simpa using Ne.symm hw),
      List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_cons, ht1, ht2, hb1,
      hb2, htr, hbr]
    simp

end RT

end RouteSearch
