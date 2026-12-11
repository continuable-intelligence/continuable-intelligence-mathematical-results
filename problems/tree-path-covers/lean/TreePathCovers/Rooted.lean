import TreePathCovers.Reroot

/-!
# The bound for rooted trees
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace TreePathCovers

open Classical

namespace RT

variable {V : Type} {B : ℕ}

/-- add children to the root -/
def ext (X : List (RT V)) : RT V → RT V
  | node w M => node w (X ++ M)

theorem ext_nil (t : RT V) : ext [] t = t := by cases t; rfl

/-- The root of the packing is moved along a path. -/
theorem path [LinearOrder V] (c : RT V) : ∀ X : List (RT V), Good (ext X c) → ∀ x ∈ c.verts,
    ∃ t', t'.root = x ∧ Same B (ext X c) t' ∧ ∀ (S : Finset V) (n : ℕ), NR B t' S → n = cnt S t' →
      Kan B t' n S → ∃ S', W B t' (2 * size (ext X c) ^ 2 * size c) S S' ∧ Kan B (ext X c) n S' := by
  induction c using ind with
  | h w M' ih =>
    intro X hg x hx
    rcases mem_verts_node.1 hx with rfl | ⟨c₂, hc₂, hx₂⟩
    · exact ⟨ext X (node x M'), rfl, Same.refl _, fun S n hN _ hk =>
        ⟨S, W.nil hN.1 (Eqv.refl _ _), hk⟩⟩
    · have hih := ih c₂ hc₂
      obtain ⟨w₂, M₂⟩ := c₂
      set R := M'.erase (node w₂ M₂) with hR
      have hp : (X ++ M').Perm (node w₂ M₂ :: (X ++ R)) :=
        ((List.perm_cons_erase hc₂).append_left X).trans List.perm_middle
      have hg' : Good (node w (X ++ M')) := hg
      have s1 : Same B (node w (X ++ M')) (node w (node w₂ M₂ :: (X ++ R))) := same_perm hp
      have hgP := s1.good hg'
      have s2 := same_flip (B := B) hgP
      have hgQ := s2.good hgP
      obtain ⟨t', hr, s3, hK⟩ := hih [node w (X ++ R)] hgQ x hx₂
      have s3' : Same B (node w₂ (node w (X ++ R) :: M₂)) t' := s3
      have s := (s1.trans s2).trans s3'
      refine ⟨t', hr, s, fun S n hN hn hk => ?_⟩
      obtain ⟨S₁, hW₁, hk₁⟩ := hK S n hN hn hk
      have hN₁ : NR B (node w₂ (node w (X ++ R) :: M₂)) S₁ := s3'.symm.NR (hN.of_W hW₁)
      have hn₁ : n = cnt S₁ (node w₂ (node w (X ++ R) :: M₂)) := by
        rw [s3'.cnt, ← hW₁.cnt_eq (s3'.good hgQ)]; exact hn
      obtain ⟨S₂, hW₂, hk₂⟩ := reroot hgQ hN₁ hn₁ hk₁
      refine ⟨S₂, (hW₁.trans (s3'.W hW₂)).mono ?_, kan_perm hgP.inj hp.symm hk₂⟩
      have e1 : size (ext [node w (X ++ R)] (node w₂ M₂)) = size (ext X (node w M')) :=
        (s1.trans s2).size.symm
      have e2 : size (node w₂ (node w (X ++ R) :: M₂)) = size (ext X (node w M')) :=
        (s1.trans s2).size.symm
      rw [e1, e2]
      have h3 := size_lt_of_mem (v := w) hc₂
      calc 2 * size (ext X (node w M')) ^ 2 * size (node w₂ M₂) + 2 * size (ext X (node w M')) ^ 2
          = 2 * size (ext X (node w M')) ^ 2 * (size (node w₂ M₂) + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h3

/-- slides that keep `F` occupied -/
def FW (B : ℕ) (t : RT V) (F : Finset V) : Finset V → Finset V → Prop :=
  Relation.ReflTransGen (fun S S' => Step B t S S' ∧ F ⊆ S ∧ F ⊆ S')

theorem FW.mono {t : RT V} {F F' : Finset V} (h : F' ⊆ F) {S S' : Finset V} (hW : FW B t F S S') :
    FW B t F' S S' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h.trans h2, h.trans h3⟩) _ _ hW

/-- the first vertex of `F` that is vacated -/
theorem first_exit {t : RT V} {F : Finset V} (hF : ∀ x ∈ F, x ∈ t.verts) {m : ℕ} {S S' : Finset V}
    (hW : W B t m S S') (hS : F ⊆ S) {x : V} (hx : x ∈ F) (hx' : x ∉ S') :
    ∃ r ∈ F, ∃ S₂, FW B t (F.erase r) S S₂ ∧ r ∉ S₂ := by
  induction hW with
  | nil _ h2 => exact absurd ((h2 x (hF x hx)).1 (hS hx)) hx'
  | @step m S S₁ S₂ h1 _ ih =>
    by_cases hF1 : F ⊆ S₁
    · obtain ⟨r, hr, S₃, h3, h4⟩ := ih hF1 hx'
      exact ⟨r, hr, S₃, Relation.ReflTransGen.head
        ⟨h1, (Finset.erase_subset _ _).trans hS, (Finset.erase_subset _ _).trans hF1⟩ h3, h4⟩
    · obtain ⟨r, hr, hr1⟩ := Finset.not_subset.1 hF1
      refine ⟨r, hr, S₁, Relation.ReflTransGen.single
        ⟨h1, (Finset.erase_subset _ _).trans hS, ?_⟩, hr1⟩
      obtain ⟨_, _, a, b, hab, ha, hb, ha', hb', hxx⟩ := h1
      have hra : r = a := by
        by_contra hne
        have hrb : r ≠ b := fun e => hb (e ▸ hS hr)
        exact hr1 ((hxx r (hF r hr) hne hrb).1 (hS hr))
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_erase.1 hy
      have hya : y ≠ a := fun e => hy1 (e.trans hra.symm)
      by_cases hyb : y = b
      · rw [hyb]; exact hb'
      · exact (hxx y (hF y hy2) hya hyb).1 (hS hy2)

/-- If every vertex outside a set `F` of occupied vertices can be vacated with `F` kept occupied,
then some occupied vertex `r` can be kept occupied while each other vertex is vacated. -/
theorem exists_last {t : RT V} {S : Finset V} (hN : NR B t S) : ∀ (n : ℕ) (F : Finset V),
    F.card = n + 1 → F ⊆ S → (∀ x ∈ F, x ∈ t.verts) →
    (∀ x ∈ t.verts, x ∉ F → ∃ S', FW B t F S S' ∧ x ∉ S') →
    ∃ r ∈ S, r ∈ t.verts ∧ ∀ x ∈ t.verts, x ≠ r → ∃ S', FW B t {r} S S' ∧ x ∉ S' := by
  intro n
  induction n with
  | zero =>
    intro F hc hS hF hx
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 hc
    exact ⟨r, hS (by simp), hF r (by simp), fun x hxt hne => hx x hxt (by simpa using hne)⟩
  | succ n ih =>
    intro F hc hS hF hx
    obtain ⟨y, hy⟩ : F.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, S', hW, hyS'⟩ := hN.2 y (hF y hy)
    obtain ⟨r, hr, S₂, h3, h4⟩ := first_exit hF hW hS hy hyS'
    refine ih (F.erase r) (by rw [Finset.card_erase_of_mem hr]; omega)
      ((Finset.erase_subset _ _).trans hS) (fun x hx => hF x (Finset.mem_of_mem_erase hx)) ?_
    intro x hxt hxF
    by_cases hxr : x = r
    · exact ⟨S₂, h3, hxr ▸ h4⟩
    · obtain ⟨S₃, h5, h6⟩ := hx x hxt (fun h => hxF (Finset.mem_erase.2 ⟨hxr, h⟩))
      exact ⟨S₃, h5.mono (Finset.erase_subset _ _), h6⟩

theorem FW.kid {v : V} {L : List (RT V)} (hg : Good (node v L)) {S S' : Finset V}
    (h : FW B (node v L) {v} S S') (hok : ok B S (node v L)) {c : RT V} (hc : c ∈ L) :
    ∃ m, W B c m S S' := by
  induction h with
  | refl => exact ⟨0, W.nil ((ok_node.1 hok).1 c hc) (Eqv.refl _ _)⟩
  | @tail S₁ S₂ _ h2 ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨hs, h3, h4⟩ := h2
    have hv1 : v ∈ S₁ := h3 (by simp)
    have hv2 : v ∈ S₂ := h4 (by simp)
    rcases step_cases hg hs with ⟨c₀, _, hs', _, ho⟩ | ⟨_, _, _, _, hn, _⟩ | ⟨_, _, _, _, hn, _⟩
    · by_cases e : c = c₀
      · subst e; exact ⟨m + 1, hm.trans (W.one hs')⟩
      · exact ⟨m, hm.congr_right (ho c hc e)⟩
    · exact absurd hv2 hn
    · exact absurd hv1 hn

/-- Independent slides in the children, with the root occupied. -/
theorem combine {v : V} {L : List (RT V)} (hg : Good (node v L)) {S : Finset V} (hv : v ∈ S)
    (hok : ok B S (node v L)) {P : RT V → Finset V → Prop}
    (hP : ∀ c S S', Eqv c S S' → P c S → P c S') {f : RT V → ℕ}
    (h : ∀ c ∈ L, ∃ S', W B c (f c) S S' ∧ P c S') :
    ∃ S', W B (node v L) (L.map f).sum S S' ∧ v ∈ S' ∧ ∀ c ∈ L, P c S' := by
  have key : ∀ L₀ : List (RT V), L₀.Nodup → L₀ ⊆ L →
      ∃ S', W B (node v L) (L₀.map f).sum S S' ∧ v ∈ S' ∧ (∀ c ∈ L₀, P c S') ∧
        ∀ c ∈ L, c ∉ L₀ → Eqv c S S' := by
    intro L₀
    induction L₀ with
    | nil =>
      intro _ _
      exact ⟨S, W.nil hok (Eqv.refl _ _), hv, by simp, fun c _ _ => Eqv.refl c S⟩
    | cons c₀ L₀ ih =>
      intro hn hs
      rw [List.nodup_cons] at hn
      have hs' : L₀ ⊆ L := fun x hx => hs (List.mem_cons_of_mem _ hx)
      have hc₀ : c₀ ∈ L := hs (by simp)
      obtain ⟨S₁, hW₁, hv₁, hP₁, hE₁⟩ := ih hn.2 hs'
      obtain ⟨S₂, hW₂, hP₂⟩ := h c₀ hc₀
      have hl := hW₂.lift hg hc₀ S₁ (hE₁ c₀ hc₀ hn.1).symm hv₁ (ok_node.1 hW₁.ok_right).1
      have hother : ∀ c ∈ L, c ≠ c₀ → Eqv c S₁ (patch c₀ S₁ S₂) := by
        intro c hc hne x hx
        rw [mem_patch_of_notMem]
        exact fun hx' => hne (hg.eq_of_mem hc hc₀ hx hx')
      refine ⟨patch c₀ S₁ S₂, (hW₁.trans hl).mono ?_,
        (mem_patch_of_notMem (hg.notMem hc₀)).2 hv₁, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons]; omega
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hP c S₂ _ (fun x hx => (mem_patch_of_mem hx).symm) hP₂
        · have hne : c ≠ c₀ := fun e => hn.1 (e ▸ hc)
          exact hP c S₁ _ (hother c (hs' hc) hne) (hP₁ c hc)
      · intro c hc hn'
        simp only [List.mem_cons, not_or] at hn'
        exact (hE₁ c hc hn'.2).trans (hother c hc hn'.1)
  obtain ⟨S', h1, h2, h3, _⟩ := key L hg.nodup (List.Subset.refl _)
  exact ⟨S', h1, h2, h3⟩

theorem sum_pow_le (l : List ℕ) (k : ℕ) : (l.map fun a => k * a ^ 4).sum ≤ k * l.sum ^ 4 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h : a ^ 4 + l.sum ^ 4 ≤ (a + l.sum) ^ 4 := by
      have e : (a + l.sum) ^ 4 = a ^ 4 + l.sum ^ 4 +
          (4 * a ^ 3 * l.sum + 6 * a ^ 2 * l.sum ^ 2 + 4 * a * l.sum ^ 3) := by ring
      rw [e]; exact Nat.le_add_right _ _
    calc _ ≤ k * a ^ 4 + k * l.sum ^ 4 := Nat.add_le_add_left ih _
      _ = k * (a ^ 4 + l.sum ^ 4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h

variable [LinearOrder V]

theorem kan_empty {t : RT V} {S : Finset V} : fat B S t → (∀ x ∈ t.verts, x ∉ S) →
    need B t ≤ 0 → Kan B t 0 S := by
  induction t using ind with
  | h v L ih =>
    intro hf hS hn
    rw [fat_node] at hf
    rw [need_node] at hn
    rw [kan_node]
    refine ⟨?_, ?_⟩
    · have := hS v (mem_verts_node.2 (Or.inl rfl))
      simp [this]
    · rw [show 0 - 1 - (L.map (need B)).sum = 0 by omega]
      intro c hc
      have h0 : need B c = 0 := by
        have := List.single_le_sum (l := L.map (need B)) (by simp) _ (List.mem_map_of_mem hc)
        omega
      rw [gs_zero, h0]
      exact ih c hc (hf.1 c hc) (fun x hx => hS x (mem_verts_node.2 (Or.inr ⟨c, hc, hx⟩))) h0.le

/-- A state in which every vertex can be vacated reaches the canonical state with the same number of
tokens in at most `3 * size ^ 4` slides. -/
theorem pack : ∀ (N : ℕ) (t : RT V), size t ≤ N → Good t → ∀ S, NR B t S →
    ∃ S', W B t (3 * size t ^ 4) S S' ∧ Kan B t (cnt S t) S' := by
  intro N
  induction N with
  | zero => intro t ht; have := size_pos t; omega
  | succ N ih =>
    intro t ht hg S hN
    by_cases hemp : ∀ x ∈ t.verts, x ∉ S
    · have hc : cnt S t = 0 := by
        unfold cnt; rw [List.countP_eq_zero]; intro x hx; simpa using hemp x hx
      have hf := hN.fat hg
      refine ⟨S, W.nil hN.1 (Eqv.refl _ _), ?_⟩
      rw [hc]
      exact kan_empty hf hemp (hc ▸ hf.need_le)
    · push Not at hemp
      obtain ⟨y, hy, hyS⟩ := hemp
      set F := t.verts.toFinset.filter (fun x => x ∈ S) with hFdef
      have hFpos : 0 < F.card := Finset.card_pos.2 ⟨y, by simp [hFdef, hy, hyS]⟩
      obtain ⟨r, hrS, hrt, hr⟩ := exists_last hN (F.card - 1) F (by omega)
        (fun x hx => (Finset.mem_filter.1 hx).2)
        (fun x hx => List.mem_toFinset.1 (Finset.mem_filter.1 hx).1)
        (fun x hx hxF => ⟨S, Relation.ReflTransGen.refl, fun hxS => hxF (by simp [hFdef, hx, hxS])⟩)
      obtain ⟨t', hroot, hsame, hpath⟩ := path (B := B) t [] (by rw [ext_nil]; exact hg) r hrt
      rw [ext_nil] at hsame hpath
      have hg' := hsame.good hg
      have hN' := hsame.NR hN
      obtain ⟨v, L⟩ := t'
      rw [root_node] at hroot
      subst hroot
      have hsz := size_node v L
      have hkid : ∀ c ∈ L, NR B c S := by
        intro c hc
        refine ⟨(ok_node.1 hN'.1).1 c hc, fun x hx => ?_⟩
        obtain ⟨S', h1, h2⟩ := hr x (hsame.perm.mem_iff.2 (mem_verts_node.2 (Or.inr ⟨c, hc, hx⟩)))
          (hg'.ne hc hx)
        have h3 : FW B (node v L) {v} S S' :=
          Relation.ReflTransGen.mono (fun _ _ ⟨a1, a2, a3⟩ => ⟨hsame.step a1, a2, a3⟩) _ _ h1
        obtain ⟨m, hm⟩ := h3.kid hg' hN'.1 hc
        exact ⟨m, S', hm, h2⟩
      obtain ⟨S₁, hW₁, hv₁, hk₁⟩ := combine hg' hrS hN'.1 (P := fun c S' => Kan B c (cnt S c) S')
        (fun _ _ _ e h => h.congr e) (f := fun c => 3 * size c ^ 4) (fun c hc => by
          have := size_lt_of_mem (v := v) hc
          have := hsame.size
          exact ih c (by omega) (hg'.kid hc) S (hkid c hc))
      have hfat := (fat_node.1 (hN'.fat hg')).1
      have hcap : ∀ c ∈ L, (cnt S c - need B c) ≤ cap B c := fun c _ => by
        have := cnt_le S c
        unfold cap; omega
      have hs₁ : Sides B L (fun c => cnt S c - need B c) S₁ := by
        intro c hc
        have h1 := (hfat c hc).need_le
        rw [show need B c + (cnt S c - need B c) = cnt S c by omega]
        exact hk₁ c hc
      have hfree := (hN'.of_W hW₁).free hg' hv₁ (fun c hc => (hs₁.spec hg' hcap hc).2.1)
      obtain ⟨S₂, hW₂, hk₂⟩ := norm_cnt hg' hcap hs₁ hv₁ hfree
      rw [← hW₁.cnt_eq hg', ← hsame.cnt] at hk₂
      obtain ⟨S₃, hW₃, hk₃⟩ := hpath S₂ _ (hN'.of_W (hW₁.trans hW₂))
        (by rw [hsame.cnt, (hW₁.trans hW₂).cnt_eq hg']) hk₂
      refine ⟨S₃, hsame.symm.W (((hW₁.trans hW₂).trans hW₃).mono ?_), hk₃⟩
      have h1 := sum_pow_le (L.map size) 3
      rw [List.map_map] at h1
      have h2 : (L.map fun c => 3 * size c ^ 4).sum ≤ 3 * (L.map size).sum ^ 4 := h1
      rw [hsame.size, hsz]
      generalize (L.map size).sum = q at *
      nlinarith [h2, sq_nonneg q, Nat.zero_le (q ^ 3)]

/-- Two states joined by slides are joined by at most `6 * size ^ 4` slides. -/
theorem bound : ∀ (N : ℕ) (t : RT V), size t ≤ N → Good t → ∀ (m : ℕ) (X Y : Finset V),
    W B t m X Y → W B t (6 * size t ^ 4) X Y := by
  intro N
  induction N with
  | zero => intro t ht; have := size_pos t; omega
  | succ N ih =>
    intro t ht hg m X Y hXY
    by_cases hN : NR B t X
    · obtain ⟨S₁, hW₁, hk₁⟩ := pack (size t) t le_rfl hg X hN
      obtain ⟨S₂, hW₂, hk₂⟩ := pack (size t) t le_rfl hg Y (hN.of_W hXY)
      rw [← hXY.cnt_eq hg] at hk₂
      exact ((hW₁.congr_right (hk₁.unique hk₂)).trans hW₂.symm).mono (by omega)
    · unfold NR at hN
      push Not at hN
      obtain ⟨x, hx, hxX⟩ := hN hXY.ok_left
      obtain ⟨t', hroot, hsame, _⟩ := path (B := B) t [] (by rw [ext_nil]; exact hg) x hx
      rw [ext_nil] at hsame
      have hg' := hsame.good hg
      obtain ⟨v, L⟩ := t'
      rw [root_node] at hroot
      subst hroot
      have hXY' := hsame.W hXY
      have hin : ∀ m S', W B (node v L) m X S' → v ∈ S' := fun m S' h => hxX m S' (hsame.symm.W h)
      have hkid : ∀ (m : ℕ) (S S' : Finset V), W B (node v L) m S S' →
          (∀ n S', W B (node v L) n S S' → v ∈ S') → ∀ c ∈ L, W B c m S S' := by
        intro m S S' h
        induction h with
        | nil h1 h2 =>
          intro _ c hc
          exact W.nil ((ok_node.1 h1).1 c hc) ((eqv_node.1 h2).2 c hc)
        | @step m S S₁ S₂ h1 _ ih =>
          intro hall c hc
          have hv1 : v ∈ S := hall 0 S (W.nil h1.1 (Eqv.refl _ _))
          have hv2 : v ∈ S₁ := hall 1 S₁ (W.one h1)
          have h3 := ih (fun n S' h => hall (n + 1) S' (W.step h1 h)) c hc
          rcases step_cases hg' h1 with ⟨c₀, _, hs', _, ho⟩ | ⟨_, _, _, _, hn, _⟩ |
            ⟨_, _, _, _, hn, _⟩
          · by_cases e : c = c₀
            · subst e; exact W.step hs' h3
            · exact (h3.congr_left (ho c hc e).symm).mono (by omega)
          · exact absurd hv2 hn
          · exact absurd hv1 hn
      obtain ⟨S₁, hW₁, hv₁, hE⟩ := combine hg' (hin 0 X (W.nil hXY'.ok_left (Eqv.refl _ _)))
        hXY'.ok_left (P := fun c S' => Eqv c Y S') (fun _ _ _ e h => Eqv.trans h e)
        (f := fun c => 6 * size c ^ 4) (fun c hc => by
          have := size_lt_of_mem (v := v) hc
          have := hsame.size
          exact ⟨Y, ih c (by omega) (hg'.kid hc) m X Y (hkid m X Y hXY' hin c hc), Eqv.refl _ _⟩)
      have hE' : Eqv (node v L) S₁ Y := eqv_node.2
        ⟨⟨fun _ => hin m Y hXY', fun _ => hv₁⟩, fun c hc => (hE c hc).symm⟩
      refine hsame.symm.W ((hW₁.congr_right hE').mono ?_)
      have h1 := sum_pow_le (L.map size) 6
      rw [List.map_map] at h1
      have h2 : (L.map fun c => 6 * size c ^ 4).sum ≤ 6 * (L.map size).sum ^ 4 := h1
      rw [hsame.size, size_node]
      refine h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))

end RT

end TreePathCovers
