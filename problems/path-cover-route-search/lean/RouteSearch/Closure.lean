import RouteSearch.Locate

/-!
# The thawing closure: soundness, completeness, reachability
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace RouteSearch

open Classical

namespace RT

variable {V : Type} {B : ℕ} [LinearOrder V]

/-- The test: the components next to `r` inside the component `D` fit when they are canonical. -/
def FreeAt (B : ℕ) (S : Finset V) (r : V) (D : RT V) : Prop :=
  ∃ X M, loc r D = some (X, M) ∧ upl X ++ M ≠ [] ∧
    Free B (upl X ++ M) (fun c => cnt S c - need B c)

/-- the token of `F` at `r` can be thawed -/
def CanThaw (B : ℕ) (t : RT V) (S F : Finset V) (r : V) : Prop :=
  ∃ D ∈ comps (F.erase r) t, r ∈ D.verts ∧ FreeAt B S r D

/-- the tokens of `t` -/
def toks (t : RT V) (S : Finset V) : Finset V := S.filter (fun x => x ∈ t.verts)

/-- the sets of frozen tokens met by the closure -/
inductive Thaws (B : ℕ) (t : RT V) (S : Finset V) : Finset V → Prop
  | init : Thaws B t S (toks t S)
  | step {F : Finset V} {r : V} : Thaws B t S F → r ∈ F → CanThaw B t S F r →
      Thaws B t S (F.erase r)

def Stuck (B : ℕ) (t : RT V) (S F : Finset V) : Prop := ∀ r ∈ F, ¬ CanThaw B t S F r

theorem Thaws.sub {t : RT V} {S F : Finset V} (h : Thaws B t S F) : F ⊆ toks t S := by
  induction h with
  | init => exact Finset.Subset.refl _
  | step _ _ _ ih => exact (Finset.erase_subset _ _).trans ih

theorem exists_stuck (t : RT V) (S : Finset V) : ∃ F, Thaws B t S F ∧ Stuck B t S F := by
  have key : ∀ n (F : Finset V), F.card = n → Thaws B t S F → ∃ F, Thaws B t S F ∧ Stuck B t S F := by
    intro n
    induction n with
    | zero =>
      intro F hc h
      rw [Finset.card_eq_zero] at hc
      exact ⟨F, h, fun r hr => by rw [hc] at hr; simp at hr⟩
    | succ n ih =>
      intro F hc h
      by_cases hs : Stuck B t S F
      · exact ⟨F, h, hs⟩
      · unfold Stuck at hs
        push Not at hs
        obtain ⟨r, hr, hT⟩ := hs
        exact ih (F.erase r) (by rw [Finset.card_erase_of_mem hr]; omega) (h.step hr hT)
  exact key _ _ rfl Thaws.init

/-- packing of a part next to the vertex `r`, rooted at the neighbour of `r` -/
theorem pack_side {X : Ctx V} {r : V} {M : List (RT V)} (hg : Good (plug X (node r M)))
    (hd : Dec (plug X (node r M))) {S : Finset V} {c : RT V} (hc : c ∈ upl X ++ M) (hN : NR B c S) :
    ∃ m S', W B c m S S' ∧ Kan B c (cnt S c) S' := by
  rcases List.mem_append.1 hc with hcX | hcM
  · cases X with
    | nil => simp [upl] at hcX
    | cons e X =>
      obtain ⟨w, R₁, R₂⟩ := e
      simp only [upl, List.mem_singleton] at hcX
      have hgU : Good (plug X (node w (R₁ ++ R₂))) := good_remove hg
      have hdp := dec_node.1 (dec_plug X _ hd).1
      have hdU : Dec (plug X (node w (R₁ ++ R₂))) := by
        refine dec_plug_congr X _ _ hd (Dec.mk (fun x hx => hdp.1 x ?_)
          fun x hx => hdp.2 x ?_) rfl
        · rcases List.mem_append.1 hx with h | h <;> simp [h]
        · rcases List.mem_append.1 hx with h | h <;> simp [h]
      have hsU : Same B (plug X (node w (R₁ ++ R₂))) c := by
        rw [hcX]; exact same_foc X _ hgU
      have hNU := hsU.symm.NR hN
      obtain ⟨S₁, hW₁, hk₁⟩ := pack _ _ le_rfl hgU hdU S hNU
      obtain ⟨S₂, hW₂, hk₂⟩ := moveDown' X _ hgU hdU S₁ _ (hNU.of_W hW₁) (hW₁.cnt_eq hgU) hk₁
      refine ⟨_, S₂, hsU.W (hW₁.trans hW₂), ?_⟩
      rw [← hsU.cnt, hcX]
      exact hk₂
  · have hsub := same_foc (B := B) X (node r M) hg
    have hg' : Good (node r (upl X ++ M)) := hsub.good hg
    have hdM := (dec_node.1 (dec_plug X _ hd).1).1 c hcM
    obtain ⟨S₁, hW₁, hk₁⟩ := pack _ c le_rfl (hg'.kid hc) hdM S hN
    exact ⟨_, S₁, hW₁, hk₁⟩

omit [LinearOrder V] in
theorem NR.cnt_lt {t : RT V} (hg : Good t) {S : Finset V} (h : NR B t S) : cnt S t < size t := by
  obtain ⟨m, S', hW, hr⟩ := h.2 t.root (root_mem t)
  rw [hW.cnt_eq hg]
  obtain ⟨v, L⟩ := t
  rw [root_node] at hr
  rw [cnt_node, if_neg hr, size_node]
  have : (L.map (cnt S')).sum ≤ (L.map size).sum := List.sum_le_sum fun c _ => cnt_le S' c
  omega

/-- A token whose neighbouring components fit can be thawed. -/
theorem nr_merge {r : V} {L : List (RT V)} (hg : Good (node r L)) {S : Finset V} (hr : r ∈ S)
    (hN : ∀ c ∈ L, NR B c S)
    (hP : ∀ c ∈ L, ∃ S', (∃ m, W B c m S S') ∧ Kan B c (cnt S c) S') (hne : L ≠ [])
    (hf : Free B L (fun c => cnt S c - need B c)) : NR B (node r L) S := by
  have hok : ok B S (node r L) := ok_node.2 ⟨fun c hc => (hN c hc).1, Or.inl hr⟩
  refine ⟨hok, fun x hx => ?_⟩
  rcases mem_verts_node.1 hx with rfl | ⟨c, hc, hxc⟩
  · have hP' : ∀ c : RT V, ∃ m, c ∈ L → ∃ S', W B c m S S' ∧ Kan B c (cnt S c) S' := by
      intro c
      by_cases hc : c ∈ L
      · obtain ⟨S', ⟨m, hW⟩, hk⟩ := hP c hc
        exact ⟨m, fun _ => ⟨S', hW, hk⟩⟩
      · exact ⟨0, fun h => absurd h hc⟩
    choose f hf' using hP'
    obtain ⟨S₁, hW, hv, hk⟩ := combine hg hr hok (P := fun c S' => Kan B c (cnt S c) S')
      (fun _ _ _ e h => h.congr e) (f := f) (fun c hc => hf' c hc)
    have hneed : ∀ c ∈ L, need B c ≤ cnt S c := fun c hc => ((hN c hc).fat (hg.kid hc)).need_le
    have hcap : ∀ c ∈ L, (fun c => cnt S c - need B c) c ≤ cap B c := fun c _ => by
      have := cnt_le S c
      simp only [cap]; omega
    have hlt : ∀ c ∈ L, (fun c => cnt S c - need B c) c < cap B c := fun c hc => by
      have h1 := (hN c hc).cnt_lt (hg.kid hc)
      have h2 := hneed c hc
      simp only [cap]; omega
    have hs : Sides B L (fun c => cnt S c - need B c) S₁ := by
      intro c hc
      have := hneed c hc
      rw [show need B c + (cnt S c - need B c) = cnt S c by omega]
      exact hk c hc
    obtain ⟨A, hA, ha⟩ : ∃ A ∈ L, adm B L (inc (fun c => cnt S c - need B c) A) := by
      rcases hf with hf | hf
      · obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil L hne
        refine ⟨A, hA, hf.mono fun c _ => ?_⟩
        unfold inc; split
        · exact Nat.le_succ _
        · exact le_rfl
      · exact hf
    obtain ⟨S₂, hW₂, hv₂, _⟩ := openRoot hg hcap hs hv hA (hlt A hA) ha (ins_rem A (hg.kid hA)).1
    exact ⟨_, S₂, hW.trans hW₂, hv₂⟩
  · obtain ⟨m, S', hW, hx'⟩ := (hN c hc).2 x hxc
    refine ⟨m, _, hW.lift hg hc S (Eqv.refl _ _) hr (ok_node.1 hok).1, ?_⟩
    rw [mem_patch_of_mem hxc]; exact hx'

theorem sides_NR {t : RT V} (hg : Good t) {F S : Finset V} {r : V} (hr : r ∈ F)
    (hN : ∀ D ∈ comps F t, NR B D S) {X : Ctx V} {M : List (RT V)}
    (hD : plug X (node r M) ∈ comps (F.erase r) t) : ∀ c ∈ upl X ++ M, NR B c S := by
  intro c hc
  have hgD := good_comps hg hD
  obtain ⟨d, hd, hs⟩ := forall₂_right (ups_same (B := B) hgD) hc
  refine hs.NR (hN d ?_)
  rw [← Finset.insert_erase hr, mem_comps_insert]
  exact ⟨_, hD, by rw [comps_one X hgD]; exact hd⟩

theorem canThaw_congr {t : RT V} (hg : Good t) {F S S₁ : Finset V} {r : V} (hr : r ∈ F)
    (hc : ∀ D ∈ comps F t, cnt S D = cnt S₁ D) (h : CanThaw B t S₁ F r) : CanThaw B t S F r := by
  obtain ⟨D, hD, hrD, X, M, hloc, hne, hf⟩ := h
  obtain rfl := loc_plug hloc
  refine ⟨_, hD, hrD, X, M, hloc, hne, ?_⟩
  have hgD := good_comps hg hD
  have hcc : ∀ c ∈ upl X ++ M, cnt S c = cnt S₁ c := by
    intro c hc'
    obtain ⟨d, hd, hs⟩ := forall₂_right (ups_same (B := B) hgD) hc'
    rw [← hs.cnt, ← hs.cnt]
    refine hc d ?_
    rw [← Finset.insert_erase hr, mem_comps_insert]
    exact ⟨_, hD, by rw [comps_one X hgD]; exact hd⟩
  rcases hf with hf | ⟨c₀, hc₀, hf⟩
  · refine Or.inl (hf.mono fun c hc' => ?_)
    rw [hcc c hc']
  · refine Or.inr ⟨c₀, hc₀, hf.mono fun c hc' => ?_⟩
    unfold inc
    simp only [hcc c hc', le_refl]

/-- thawing a token keeps every component nonrigid -/
theorem nr_thaw {t : RT V} (hg : Good t) (hd : Dec t) {F S : Finset V} {r : V} (hr : r ∈ F)
    (hrS : r ∈ S) (hN : ∀ D ∈ comps F t, NR B D S) (hT : CanThaw B t S F r) :
    ∀ D ∈ comps (F.erase r) t, NR B D S := by
  intro D hD
  by_cases hrD : r ∈ D.verts
  · obtain ⟨D', hD', hrD', X, M, hloc, hne, hf⟩ := hT
    obtain rfl := loc_plug hloc
    obtain rfl : D = plug X (node r M) := comps_eq hg hD hD' hrD hrD'
    have hgD := good_comps hg hD'
    have hs := same_foc (B := B) X (node r M) hgD
    have hN := sides_NR hg hr hN hD'
    refine hs.symm.NR (nr_merge (hs.good hgD) hrS hN (fun c hc => ?_) hne hf)
    obtain ⟨m, S', a, b⟩ := pack_side hgD (dec_comps hd hD') hc (hN c hc)
    exact ⟨S', ⟨m, a⟩, b⟩
  · refine hN D ?_
    rw [← Finset.insert_erase hr, mem_comps_insert]
    exact ⟨D, hD, by rw [comps_of_notMem hrD]; simp⟩

/-- Soundness: every component of the closure is nonrigid. -/
theorem Thaws.nr {t : RT V} (hg : Good t) (hd : Dec t) {S : Finset V} (hok : ok B S t)
    {F : Finset V} (h : Thaws B t S F) : ∀ D ∈ comps F t, NR B D S := by
  induction h with
  | init =>
    intro D hD
    have hsub : toks t S ⊆ S := Finset.filter_subset _ _
    refine ⟨(ok_comps hg _ hsub).1 hok D hD, fun x hx => ⟨0, S, ?_, ?_⟩⟩
    · exact W.nil ((ok_comps hg _ hsub).1 hok D hD) (Eqv.refl _ _)
    · intro hxS
      obtain ⟨h1, h2⟩ := mem_comps_verts hD hx
      exact h2 (Finset.mem_filter.2 ⟨hxS, h1⟩)
  | @step F r hF hr hT ih =>
    exact nr_thaw hg hd hr (Finset.mem_filter.1 (hF.sub hr)).1 ih hT

omit [LinearOrder V] in
theorem cnt_step_comps {t : RT V} (hg : Good t) {S S' : Finset V} (h : Step B t S S') {F : Finset V}
    (h1 : F ⊆ S) (h2 : F ⊆ S') {D : RT V} (hD : D ∈ comps F t) : cnt S D = cnt S' D :=
  (step_comps_W hg h h1 h2 hD).cnt_eq (good_comps hg hD)

/-- One slide moves no token of a stuck set. -/
theorem stuck_step {t : RT V} (hg : Good t) {F S S₁ : Finset V} (hFS : F ⊆ toks t S)
    (hN : ∀ D ∈ comps F t, NR B D S) (hst : Stuck B t S F) (h : Step B t S S₁) : F ⊆ S₁ := by
  intro r hrF
  by_contra hr₁
  have hrS : r ∈ S := (Finset.mem_filter.1 (hFS hrF)).1
  have hrt : r ∈ t.verts := (Finset.mem_filter.1 (hFS hrF)).2
  have hFS' : F ⊆ S := hFS.trans (Finset.filter_subset _ _)
  have hF' : F.erase r ⊆ S := (Finset.erase_subset _ _).trans hFS'
  have hF₁ : F.erase r ⊆ S₁ := by
    intro x hx
    obtain ⟨hxr, hxF⟩ := Finset.mem_erase.1 hx
    obtain ⟨_, _, a, b, _, _, hb, _, _, hxx⟩ := h
    have hra : r = a := by
      by_contra hne
      exact hr₁ ((hxx r hrt hne fun e => hb (e ▸ hrS)).1 hrS)
    exact (hxx x (Finset.mem_filter.1 (hFS hxF)).2 (fun e => hxr (e.trans hra.symm))
      (fun e => hb (e ▸ hFS' hxF))).1 (hFS' hxF)
  obtain ⟨D, hD, hs⟩ := step_comps hg h _ hF' hF₁
  have hrD : r ∈ D.verts := by
    by_contra hno
    exact hr₁ ((h.off hs (fun y hy => (mem_comps_verts hD hy).1) hrt hno).1 hrS)
  have hgD := good_comps hg hD
  obtain ⟨X, M, hloc⟩ := exists_loc hrD
  obtain rfl := loc_plug hloc
  refine hst r hrF ⟨_, hD, hrD, X, M, hloc, ?_⟩
  have hsm := same_foc (B := B) X (node r M) hgD
  have hsides := sides_NR hg hrF hN hD
  rcases step_cases (hsm.good hgD) (hsm.step hs) with ⟨_, _, _, hvv, _⟩ |
    ⟨c₀, hc₀, _, _, _, _, ho, _⟩ | ⟨_, _, hv, _⟩
  · exact absurd (hvv.1 hrS) hr₁
  · refine ⟨List.ne_nil_of_mem hc₀, Or.inr ⟨c₀, hc₀, ?_⟩⟩
    have hok₁ := (hsm.ok S₁).1 hs.2.1
    have hfit : Fits B (upl X ++ M) (val S₁) := (ok_node.1 hok₁).2.resolve_left hr₁
    refine Fits.mono hfit fun c hcL => ?_
    by_cases h0 : inc (fun c => cnt S c - need B c) c₀ c = 0
    · rw [if_pos h0]
      have hne : c ≠ c₀ := by rintro rfl; simp [inc] at h0
      have hg0 : cnt S c - need B c = 0 := by simpa [inc, hne] using h0
      have hfat := (hsides c hcL).fat ((hsm.good hgD).kid hcL)
      have := hfat.need_le
      rw [← (ho c hcL hne).val_eq]
      exact hfat.tau_le (by omega)
    · rw [if_neg h0]; exact Nat.zero_le _
  · exact absurd hv hr₁

theorem stuck_congr {t : RT V} (hg : Good t) {F S S₁ : Finset V}
    (hc : ∀ D ∈ comps F t, cnt S D = cnt S₁ D) (hst : Stuck B t S F) : Stuck B t S₁ F :=
  fun r hr h => hst r hr (canThaw_congr hg hr hc h)

/-- Completeness: the closure is never left, and the numbers of tokens do not change. -/
theorem stuck_W {t : RT V} (hg : Good t) {F : Finset V} {m : ℕ} {S S' : Finset V}
    (h : W B t m S S') : F ⊆ toks t S → (∀ D ∈ comps F t, NR B D S) → Stuck B t S F →
    F ⊆ toks t S' ∧ (∀ D ∈ comps F t, NR B D S') ∧ Stuck B t S' F ∧
      ∀ D ∈ comps F t, cnt S D = cnt S' D := by
  induction h with
  | @nil m S S' h1 h2 =>
    intro hF hN hst
    have hc : ∀ D ∈ comps F t, Eqv D S S' := fun D hD x hx => h2 x (mem_comps_verts hD hx).1
    refine ⟨fun x hx => ?_, fun D hD => ?_, ?_, fun D hD => (hc D hD).cnt_eq⟩
    · obtain ⟨a, b⟩ := Finset.mem_filter.1 (hF hx)
      exact Finset.mem_filter.2 ⟨(h2 x b).1 a, b⟩
    · exact (hN D hD).of_W (W.nil (m := 0) (hN D hD).1 (hc D hD))
    · exact stuck_congr hg (fun D hD => (hc D hD).cnt_eq) hst
  | @step m S S₁ S₂ h1 _ ih =>
    intro hF hN hst
    have hF₁ := stuck_step hg hF hN hst h1
    have hF₀ : F ⊆ S := hF.trans (Finset.filter_subset _ _)
    have hcnt : ∀ D ∈ comps F t, cnt S D = cnt S₁ D := fun D hD => cnt_step_comps hg h1 hF₀ hF₁ hD
    obtain ⟨a1, a2, a3, a4⟩ := ih
      (fun x hx => Finset.mem_filter.2 ⟨hF₁ hx, (Finset.mem_filter.1 (hF hx)).2⟩)
      (fun D hD => (hN D hD).of_W (step_comps_W hg h1 hF₀ hF₁ hD))
      (stuck_congr hg hcnt hst)
    exact ⟨a1, a2, a3, fun D hD => (hcnt D hD).trans (a4 D hD)⟩

/-- The closure computes the rigid tokens: the vertices occupied in every reachable state. -/
theorem thaw_rigid {t : RT V} (hg : Good t) (hd : Dec t) {S : Finset V} (hok : ok B S t)
    {F : Finset V} (hT : Thaws B t S F) (hst : Stuck B t S F) {x : V} (hx : x ∈ t.verts) :
    x ∈ F ↔ ∀ m S', W B t m S S' → x ∈ S' := by
  constructor
  · intro hxF m S' hW
    exact (Finset.mem_filter.1 ((stuck_W hg hW hT.sub (hT.nr hg hd hok) hst).1 hxF)).1
  · intro h
    by_contra hxF
    obtain ⟨D, hD, hxD⟩ := exists_comp hx hxF
    obtain ⟨m, S', hW, hx'⟩ := (hT.nr hg hd hok D hD).2 x hxD
    obtain ⟨R', h1, _, h3, _⟩ := W_comps hg hD hW S (Eqv.refl _ _)
      (hT.sub.trans (Finset.filter_subset _ _)) hok
    exact hx' ((h3 x hxD).1 (h m R' h1))

/-- every component can be brought to its canonical state -/
theorem pack_comps {t : RT V} (hg : Good t) (hd : Dec t) {F S : Finset V} (hF : F ⊆ S)
    (hok : ok B S t) (hN : ∀ D ∈ comps F t, NR B D S) : ∀ P : List (RT V), P ⊆ comps F t →
    ∃ m S', W B t m S S' ∧ F ⊆ S' ∧ (∀ D ∈ P, Kan B D (cnt S D) S') ∧
      ∀ D ∈ comps F t, D ∉ P → Eqv D S S' := by
  intro P
  induction P with
  | nil => intro _; exact ⟨0, S, W.nil hok (Eqv.refl _ _), hF, by simp, fun D _ _ => Eqv.refl D S⟩
  | cons D P ih =>
    intro hP
    obtain ⟨m, S₁, hW, hF₁, hk, hE⟩ := ih fun x hx => hP (by simp [hx])
    have hD : D ∈ comps F t := hP (by simp)
    by_cases hDP : D ∈ P
    · refine ⟨m, S₁, hW, hF₁, fun D' hD' => ?_, fun D' hD' hn => hE D' hD' fun h => hn (by simp [h])⟩
      rcases List.mem_cons.1 hD' with rfl | h
      · exact hk _ hDP
      · exact hk _ h
    · have he := hE D hD hDP
      obtain ⟨S₂, hW₂, hk₂⟩ := pack _ D le_rfl (good_comps hg hD) (dec_comps hd hD) S (hN D hD)
      obtain ⟨R, h1, h2, h3, h4⟩ := W_comps hg hD hW₂ S₁ he.symm hF₁ hW.ok_right
      have hoff : ∀ D' ∈ comps F t, D' ≠ D → Eqv D' S₁ R := fun D' hD' hne x hx =>
        h4 x fun hx' => hne (comps_eq hg hD' hD hx hx')
      refine ⟨_, R, hW.trans h1, h2, fun D' hD' => ?_, fun D' hD' hn => ?_⟩
      · by_cases e : D' = D
        · subst e; exact hk₂.congr h3.symm
        · have hD'' := (List.mem_cons.1 hD').resolve_left e
          exact (hk D' hD'').congr (hoff D' (hP (by simp [hD''])) e)
      · simp only [List.mem_cons, not_or] at hn
        exact (hE D' hD' hn.2).trans (hoff D' hD' hn.1)

/-- The reachability criterion: `X` and `Y` are joined by slides exactly when their closures have
the same frozen tokens and each component without them has as many tokens in `X` as in `Y`. -/
theorem reach_iff {t : RT V} (hg : Good t) (hd : Dec t) {X Y : Finset V} (hX : ok B X t)
    (hY : ok B Y t) {F F' : Finset V} (hT : Thaws B t X F) (hst : Stuck B t X F)
    (hT' : Thaws B t Y F') (hst' : Stuck B t Y F') :
    (∃ m, W B t m X Y) ↔ F = F' ∧ ∀ D ∈ comps F t, cnt X D = cnt Y D := by
  constructor
  · rintro ⟨m, hW⟩
    refine ⟨?_, (stuck_W hg hW hT.sub (hT.nr hg hd hX) hst).2.2.2⟩
    ext x
    by_cases hx : x ∈ t.verts
    · rw [thaw_rigid hg hd hX hT hst hx, thaw_rigid hg hd hY hT' hst' hx]
      exact ⟨fun h n S' h' => h _ S' (hW.trans h'), fun h n S' h' => h _ S' (hW.symm.trans h')⟩
    · exact ⟨fun h => absurd (Finset.mem_filter.1 (hT.sub h)).2 hx,
        fun h => absurd (Finset.mem_filter.1 (hT'.sub h)).2 hx⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨m, S, a1, a2, a3, _⟩ := pack_comps hg hd (hT.sub.trans (Finset.filter_subset _ _)) hX
      (hT.nr hg hd hX) (comps F t) (List.Subset.refl _)
    obtain ⟨n, S', b1, b2, b3, _⟩ := pack_comps hg hd (hT'.sub.trans (Finset.filter_subset _ _)) hY
      (hT'.nr hg hd hY) (comps F t) (List.Subset.refl _)
    refine ⟨m + n, (a1.congr_right fun x hx => ?_).trans b1.symm⟩
    by_cases hxF : x ∈ F
    · exact ⟨fun _ => b2 hxF, fun _ => a2 hxF⟩
    · obtain ⟨D, hD, hxD⟩ := exists_comp hx hxF
      have h1 := b3 D hD
      rw [← hc D hD] at h1
      exact (a3 D hD).unique h1 x hxD

end RT

end RouteSearch
