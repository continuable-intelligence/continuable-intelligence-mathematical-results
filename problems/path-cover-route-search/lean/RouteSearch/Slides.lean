import RouteSearch.Legal

/-!
# The slides of insertion, removal and normalisation
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace RouteSearch

open Classical

namespace RT

variable {V : Type} [LinearOrder V] (B : ℕ)

/-- insertion at the root of the canonical state with `n` tokens -/
def insS : ℕ → RT V → ℕ → List (V × V)
  | 0, _, _ => []
  | k + 1, node v L, n =>
    if (L.map (need B)).sum < n then
      match (seq B L)[n - 1 - (L.map (need B)).sum]? with
      | some A => insS k A (need B A + gs B L (n - 1 - (L.map (need B)).sum) A) ++ [(v, A.root)]
      | none => []
    else []

/-- removal at the root of the canonical state with `n` tokens -/
def remS : ℕ → RT V → ℕ → List (V × V)
  | 0, _, _ => []
  | k + 1, node v L, n =>
    if n - 1 - (L.map (need B)).sum = 0 then []
    else
      match (seq B L)[n - 1 - (L.map (need B)).sum - 1]? with
      | some C => (C.root, v) :: remS k C (need B C + gs B L (n - 1 - (L.map (need B)).sum) C)
      | none => []

variable {B}

theorem gs_succ_get {L : List (RT V)} {j : ℕ} (hj : j < (L.map (cap B)).sum) :
    ∃ A ∈ L, (seq B L)[j]? = some A ∧ gs B L (j + 1) = inc (gs B L j) A := by
  rw [← seq_length] at hj
  refine ⟨(seq B L)[j], mem_seq B (List.getElem_mem hj), List.getElem?_eq_getElem hj, ?_⟩
  funext c
  unfold gs inc
  rw [← List.take_append_getElem hj, List.count_append, List.count_singleton]
  by_cases h : c = (seq B L)[j]
  · simp [h]
  · simp [h, Ne.symm h]

variable (B)

def InsS (t : RT V) : Prop := ∀ (k n : ℕ) (S : Finset V), size t ≤ k → need B t ≤ n → n < size t →
  Kan B t n S →
  ∃ S', Q B t (insS B k t n) (size t) S S' ∧ t.root ∉ S' ∧ Kan B t (n + 1) (insert t.root S')

def RemS (t : RT V) : Prop := ∀ (k n : ℕ) (S : Finset V), size t ≤ k → need B t < n → n ≤ size t →
  Kan B t n S → ∃ S', Q B t (remS B k t n) (size t) (S.erase t.root) S' ∧ Kan B t (n - 1) S'

variable {B}

theorem openRootS {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ} {S : Finset V}
    (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) (hv : v ∈ S) {A : RT V} (hA : A ∈ L)
    (hgA : g A < cap B A) (ha : adm B L (inc g A)) (hI : InsS B A) {k : ℕ} (hk : size A ≤ k) :
    ∃ S', Q B (node v L) (insS B k A (need B A + g A) ++ [(v, A.root)]) (size A + 1) S S' ∧
      v ∉ S' ∧ Sides B L (inc g A) S' := by
  obtain ⟨S₁, hW, hr, hk⟩ := hI k _ S hk (Nat.le_add_right _ _) (by unfold cap at hgA; omega) (hs A hA)
  have hW' := hW.lift hg hA S (Eqv.refl _ _) hv (fun c hcL => (hs.spec hg hc hcL).1)
  set R := patch A S S₁ with hR
  have hvR : v ∈ R := (mem_patch_of_notMem (hg.notMem hA)).2 hv
  have hrR : A.root ∉ R := fun h => hr ((mem_patch_of_mem (root_mem A)).1 h)
  have hvA : A.root ≠ v := hg.ne hA (root_mem A)
  set S' := insert A.root (R.erase v) with hS'
  have e1 : Eqv A S' (insert A.root S₁) := by
    intro x hx
    rw [hS', Finset.mem_insert, Finset.mem_insert, Finset.mem_erase, hR, mem_patch_of_mem hx]
    simp [hg.ne hA hx]
  have e2 : ∀ c ∈ L, c ≠ A → Eqv c S S' := by
    intro c hcL hne x hx
    have hxA : x ∉ A.verts := fun h => hne (hg.eq_of_mem hcL hA hx h)
    have hxr : x ≠ A.root := fun h => hxA (h ▸ root_mem A)
    rw [hS', Finset.mem_insert, Finset.mem_erase, hR, mem_patch_of_notMem hxA]
    simp [hg.ne hcL hx, hxr]
  have hs' : Sides B L (inc g A) S' := by
    intro c hcL
    by_cases hcA : c = A
    · subst hcA
      have : inc g c c = g c + 1 := by simp [inc]
      rw [this, ← add_assoc]
      exact hk.congr e1.symm
    · have : inc g A c = g c := by simp [inc, hcA]
      rw [this]
      exact (hs c hcL).congr (e2 c hcL hcA)
  have hvS' : v ∉ S' := by
    rw [hS', Finset.mem_insert, Finset.mem_erase]
    simp [Ne.symm hvA]
  refine ⟨S', hW'.trans (Q.one ?_), hvS', hs'⟩
  refine ⟨hW'.ok_right, hs'.ok_of_adm hg (inc_le hc hgA) ha, Adj.down hA, hvR, hrR,
    hvS', by simp [hS'], ?_⟩
  intro x _ hxv hxA
  rw [hS', Finset.mem_insert, Finset.mem_erase]
  simp [hxv, hxA]

theorem closeRootS {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ} {S : Finset V}
    (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) (hv : v ∉ S) (ha : adm B L g) {C : RT V}
    (hC : C ∈ L) (hgC : 1 ≤ g C) (hI : RemS B C) {k : ℕ} (hk : size C ≤ k) :
    ∃ S', Q B (node v L) ((C.root, v) :: remS B k C (need B C + g C)) (size C + 1) S S' ∧ v ∈ S' ∧
      Sides B L (dec g C) S' := by
  have hcap := hc C hC
  have hlt := need_lt_size B C
  obtain ⟨S₁, hW, hk⟩ := hI k _ S hk (by omega) (by unfold cap at hcap; omega) (hs C hC)
  have hvC : C.root ≠ v := hg.ne hC (root_mem C)
  have hrS : C.root ∈ S := (hs.spec hg hc hC).2.2.1 (by omega)
  set R := insert v (S.erase C.root) with hR
  have hvR : v ∈ R := by simp [hR]
  have e1 : Eqv C R (S.erase C.root) := by
    intro x hx
    rw [hR, Finset.mem_insert]
    simp [hg.ne hC hx]
  have e2 : ∀ c ∈ L, c ≠ C → Eqv c S R := by
    intro c hcL hne x hx
    have hxr : x ≠ C.root := fun h => hne (hg.eq_of_mem hcL hC hx (h ▸ root_mem C))
    rw [hR, Finset.mem_insert, Finset.mem_erase]
    simp [hg.ne hcL hx, hxr]
  have hokR : ∀ c ∈ L, ok B R c := by
    intro c hcL
    by_cases hcC : c = C
    · subst hcC; exact e1.ok_iff.2 hW.ok_left
    · exact (e2 c hcL hcC).ok_iff.1 (hs.spec hg hc hcL).1
  have hW' := hW.lift hg hC R e1 hvR hokR
  have hstep : StepAt B (node v L) C.root v S R := by
    refine ⟨hs.ok_of_adm hg hc ha, ok_node.2 ⟨hokR, Or.inl hvR⟩, Adj.up hC, hrS, hv, ?_,
      hvR, ?_⟩
    · rw [hR, Finset.mem_insert]; simp [hvC]
    · intro x _ hxC hxv
      rw [hR, Finset.mem_insert, Finset.mem_erase]
      simp [hxC, hxv]
  refine ⟨patch C R S₁, ((Q.one hstep).trans hW').mono (by omega),
    (mem_patch_of_notMem (hg.notMem hC)).2 hvR, ?_⟩
  intro c hcL
  by_cases hcC : c = C
  · subst hcC
    have : need B c + dec g c c = need B c + g c - 1 := by simp [dec]; omega
    rw [this]
    exact hk.congr fun x hx => (mem_patch_of_mem hx).symm
  · have : dec g C c = g c := by simp [dec, hcC]
    rw [this]
    refine (hs c hcL).congr ((e2 c hcL hcC).trans ?_)
    intro x hx
    rw [mem_patch_of_notMem]
    exact fun h => hcC (hg.eq_of_mem hcL hC hx h)

/-- Insertion and removal at the root, with the lists of slides. -/
theorem ins_remS (t : RT V) : Good t → InsS B t ∧ RemS B t := by
  induction t using ind with
  | h v L ih =>
    intro hg
    have hcs := cap_sum (B := B) L
    have hcap : ∀ j, ∀ c ∈ L, gs B L j c ≤ cap B c := fun j c _ => gs_le_cap B hg.nodup j c
    constructor
    · intro k n S hfuel h1 h2 hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := size_pos (node v L); omega⟩
      have hok := (hk.spec hg h1 h2.le).1
      rw [kan_node] at hk
      obtain ⟨hv, hs⟩ := hk
      rw [need_node] at h1
      rw [insS]
      have hfk : ∀ c ∈ L, size c ≤ k := fun c hc => by
        have := size_lt_of_mem (v := v) hc; omega
      rw [size_node] at h2
      set N := (L.map (need B)).sum with hN
      by_cases hvS : v ∈ S
      · have hn := hv.1 hvS
        obtain ⟨A, hA, hget, he⟩ := gs_succ_get (B := B) (L := L) (j := n - 1 - N) (by omega)
        have hadm : adm B L (inc (gs B L (n - 1 - N)) A) := by
          rw [← he]; exact (adm_gs_iff B).2 (by omega)
        have hlt : gs B L (n - 1 - N) A < cap B A := by
          have := hcap (n - 1 - N + 1) A hA
          rw [he] at this
          simpa [inc] using this
        obtain ⟨S', hW, hv', hs'⟩ := openRootS hg (hcap _) hs hvS hA hlt hadm
          (ih A hA (hg.kid hA)).1 (hfk A hA)
        rw [if_pos hn, hget]
        refine ⟨S', hW.mono (size_lt_of_mem hA), hv', ?_⟩
        rw [kan_node]
        refine ⟨by simp; omega, ?_⟩
        rw [show n + 1 - 1 - N = n - 1 - N + 1 by omega, he]
        intro c hcL
        refine (hs' c hcL).congr ?_
        intro x hx
        simp [hg.ne hcL hx]
      · have hn : ¬ N < n := fun h => hvS (hv.2 h)
        rw [if_neg hn]
        refine ⟨S, Q.nil hok (Eqv.refl _ _), hvS, ?_⟩
        rw [kan_node]
        refine ⟨by simp; omega, ?_⟩
        rw [show n + 1 - 1 - N = n - 1 - N by omega]
        intro c hcL
        refine (hs c hcL).congr ?_
        intro x hx
        simp [hg.ne hcL hx]
    · intro k n S hfuel h1 h2 hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := size_pos (node v L); omega⟩
      rw [kan_node] at hk
      obtain ⟨hv, hs⟩ := hk
      rw [need_node] at h1
      rw [remS]
      have hfk : ∀ c ∈ L, size c ≤ k := fun c hc => by
        have := size_lt_of_mem (v := v) hc; omega
      rw [size_node] at h2
      set N := (L.map (need B)).sum with hN
      have hs0 : Sides B L (gs B L (n - 1 - N)) (S.erase v) := by
        intro c hcL
        refine (hs c hcL).congr ?_
        intro x hx
        simp [hg.ne hcL hx]
      have hadm : adm B L (gs B L (n - 1 - N)) := (adm_gs_iff B).2 (by omega)
      by_cases hj : n - 1 - N = 0
      · rw [if_pos hj]
        refine ⟨S.erase v, Q.nil (hs0.ok_of_adm hg (hcap _) hadm) (Eqv.refl _ _), ?_⟩
        rw [kan_node]
        refine ⟨by simp; omega, ?_⟩
        rw [show n - 1 - 1 - N = n - 1 - N by omega]
        exact hs0
      · obtain ⟨C, hC, hget, he⟩ := gs_succ_get (B := B) (L := L) (j := n - 1 - N - 1) (by omega)
        rw [show n - 1 - N - 1 + 1 = n - 1 - N by omega] at he
        have hgC : 1 ≤ gs B L (n - 1 - N) C := by rw [he]; simp [inc]
        obtain ⟨S', hW, hv', hs'⟩ := closeRootS hg (hcap _) hs0 (by simp) hadm hC hgC
          (ih C hC (hg.kid hC)).2 (hfk C hC)
        rw [if_neg hj, hget]
        refine ⟨S', hW.mono (size_lt_of_mem hC), ?_⟩
        rw [kan_node]
        refine ⟨by simp only [hv', true_iff]; omega, ?_⟩
        rw [show n - 1 - 1 - N = n - 1 - N - 1 by omega]
        have hd : dec (gs B L (n - 1 - N)) C = gs B L (n - 1 - N - 1) := by
          rw [he]; funext c; unfold dec inc; split <;> simp
        rw [← hd]
        exact hs'

variable (B)

/-- one exchange after the other -/
def normS (v : V) (L : List (RT V)) (j : ℕ) : ℕ → (RT V → ℕ) → List (V × V)
  | 0, _ => []
  | δ + 1, g =>
    match L.find? (fun A => decide (g A < gs B L j A ∧ adm B L (inc g A))),
        L.find? (fun C => decide (gs B L j C < g C)) with
    | some A, some C => (insS B (size A) A (need B A + g A) ++ [(v, A.root)]) ++
        ((C.root, v) :: remS B (size C) C (need B C + g C)) ++ normS v L j δ (dec (inc g A) C)
    | _, _ => []

variable {B}

omit [LinearOrder V] in
theorem find_of_exists {L : List (RT V)} {p : RT V → Prop} [DecidablePred p] (h : ∃ x ∈ L, p x) :
    ∃ x ∈ L, p x ∧ L.find? (fun x => decide (p x)) = some x := by
  obtain ⟨x, hx, hp⟩ := h
  have : (L.find? fun x => decide (p x)).isSome := List.find?_isSome.2 ⟨x, hx, by simpa using hp⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 this
  exact ⟨y, List.mem_of_find?_eq_some hy, by simpa using List.find?_some hy, hy⟩

/-- Normalisation at an occupied root, with the lists of slides. -/
theorem norm_spec {v : V} {L : List (RT V)} (hg : Good (node v L)) {j : ℕ}
    (hj : j ≤ (L.map (cap B)).sum) : ∀ (δ : ℕ) (g : RT V → ℕ) (S : Finset V),
    (L.map fun c => g c - gs B L j c).sum ≤ δ → (∀ c ∈ L, g c ≤ cap B c) → Sides B L g S → v ∈ S →
    Free B L g → (L.map g).sum = j → ∀ D, (L.map fun c => g c - gs B L j c).sum ≤ D →
    ∃ S', Q B (node v L) (normS B v L j δ g) (D * (size (node v L) + 1)) S S' ∧ v ∈ S' ∧
      Sides B L (gs B L j) S' := by
  have stop : ∀ (δ : ℕ) (g : RT V → ℕ) (S : Finset V), (∀ c ∈ L, g c = gs B L j c) →
      (∀ c ∈ L, g c ≤ cap B c) → Sides B L g S → v ∈ S → ∀ m,
      ∃ S', Q B (node v L) (normS B v L j δ g) m S S' ∧ v ∈ S' ∧ Sides B L (gs B L j) S' := by
    intro δ g S hne hc hs hv m
    have e : normS B v L j δ g = [] := by
      cases δ with
      | zero => rfl
      | succ δ =>
        rw [normS]
        have : L.find? (fun C => decide (gs B L j C < g C)) = none := by
          rw [List.find?_eq_none]
          intro c hcL
          simp [hne c hcL]
        rw [this]
        split
        · rename_i h; simp at h
        · rfl
    rw [e]
    refine ⟨S, Q.nil (hs.ok_of_mem hg hc hv) (Eqv.refl _ _), hv, fun c hcL => ?_⟩
    rw [← hne c hcL]; exact hs c hcL
  intro δ
  induction δ with
  | zero =>
    intro g S hd hc hs hv hf hsum D hD
    by_cases hne : ∃ c ∈ L, g c ≠ gs B L j c
    · obtain ⟨A, hA, C, hC, h1, h2, _⟩ := exchange B hg.nodup hg.inj hf hj hsum hne
      have := List.single_le_sum (l := L.map fun c => g c - gs B L j c) (by simp) _
        (List.mem_map_of_mem hC)
      omega
    · push Not at hne
      exact stop 0 g S hne hc hs hv _
  | succ δ ih =>
    intro g S hd hc hs hv hf hsum D hD
    by_cases hne : ∃ c ∈ L, g c ≠ gs B L j c
    · obtain ⟨A₀, hA₀, C₀, hC₀, h1₀, h2₀, hadm₀⟩ := exchange B hg.nodup hg.inj hf hj hsum hne
      obtain ⟨A, hA, ⟨h1, hadm⟩, hfA⟩ := find_of_exists
        (p := fun A => g A < gs B L j A ∧ adm B L (inc g A)) ⟨A₀, hA₀, h1₀, hadm₀⟩
      obtain ⟨C, hC, h2, hfC⟩ := find_of_exists (p := fun C => gs B L j C < g C) ⟨C₀, hC₀, h2₀⟩
      have hAC : A ≠ C := by rintro rfl; omega
      have hgA : g A < cap B A := lt_of_lt_of_le h1 (gs_le_cap B hg.nodup j A)
      obtain ⟨S₁, hW₁, hv₁, hs₁⟩ := openRootS hg hc hs hv hA hgA hadm (ins_remS A (hg.kid hA)).1 le_rfl
      have hgC : inc g A C = g C := by simp [inc, hAC.symm]
      obtain ⟨S₂, hW₂, hv₂, hs₂⟩ := closeRootS hg (inc_le hc hgA) hs₁ hv₁ hadm hC
        (by rw [hgC]; omega) (ins_remS C (hg.kid hC)).2 le_rfl
      rw [hgC] at hW₂
      have hval : ∀ c, dec (inc g A) C c = if c = C then g c - 1 else if c = A then g c + 1 else g c := by
        intro c
        unfold dec inc
        by_cases e1 : c = C
        · subst e1; simp [hAC.symm]
        · simp [e1]
      have hlt : (L.map fun c => dec (inc g A) C c - gs B L j c).sum <
          (L.map fun c => g c - gs B L j c).sum := by
        refine sum_lt_of_le (A := C) ?_ hC ?_
        · intro c _
          rw [hval]
          by_cases e1 : c = C
          · rw [if_pos e1]; omega
          · by_cases e2 : c = A
            · subst e2; rw [if_neg e1, if_pos rfl]; omega
            · rw [if_neg e1, if_neg e2]
        · rw [hval, if_pos rfl]; omega
      have hsum' : (L.map (dec (inc g A) C)).sum = j := by
        have e1 : (L.map fun c => dec (inc g A) C c + if c = C then 1 else 0).sum =
            (L.map fun c => g c + if c = A then 1 else 0).sum := by
          congr 1
          apply List.map_congr_left
          intro c _
          rw [hval]
          by_cases e1 : c = C
          · subst e1; simp [hAC.symm]; omega
          · by_cases e2 : c = A
            · simp [e2, hAC]
            · simp [e1, e2]
        have e3 : ∀ D ∈ L, (L.map fun c => if c = D then 1 else 0).sum = 1 := by
          intro D hD
          have h1 := sum_count hg.nodup [D] (by simpa using hD)
          have h2 : (fun c => if c = D then 1 else 0) = fun c : RT V => [D].count c := by
            funext c
            by_cases h : c = D
            · simp [h]
            · simp [h, Ne.symm h]
          rw [h2, h1]; rfl
        rw [List.sum_map_add, List.sum_map_add, e3 A hA, e3 C hC] at e1
        have e4 : (L.map fun c => g c).sum = j := hsum
        have e5 : (L.map fun c => dec (inc g A) C c).sum = j := by
          rw [← hsum]; exact Nat.add_right_cancel e1
        exact e5
      have hf' : Free B L (dec (inc g A) C) := by
        refine Or.inr ⟨C, hC, ?_⟩
        refine adm.mono hadm fun c _ => ?_
        by_cases e1 : c = C
        · subst e1
          simp only [inc, dec, if_true, if_neg hAC.symm]
          omega
        · simp only [inc, dec, if_neg e1, le_refl]
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      obtain ⟨S₃, hW₃, hv₃, hs₃⟩ := ih (dec (inc g A) C) S₂ (by omega)
        (dec_le (inc_le hc hgA)) hs₂ hv₂ hf' hsum' D' (by omega)
      have hsz := size_add_le (v := v) hg.nodup hA hC hAC
      refine ⟨S₃, ?_, hv₃, hs₃⟩
      rw [normS, hfA, hfC]
      refine ((hW₁.trans hW₂).trans hW₃).mono ?_
      rw [add_mul, one_mul]
      omega
    · push Not at hne
      exact stop _ g S hne hc hs hv _

/-- the slides from a vector to the canonical one -/
theorem normS_cnt {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ} {S : Finset V}
    (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) (hv : v ∈ S) (hf : Free B L g) {D : ℕ}
    (hD : (L.map fun c => g c - gs B L (L.map g).sum c).sum ≤ D) :
    ∃ S', Q B (node v L) (normS B v L (L.map g).sum (L.map g).sum g)
      (D * (size (node v L) + 1)) S S' ∧ Kan B (node v L) (cnt S (node v L)) S' := by
  have hj : (L.map g).sum ≤ (L.map (cap B)).sum := List.sum_le_sum hc
  obtain ⟨S', hW, hv', hs'⟩ := norm_spec hg hj (L.map g).sum g S
    (List.sum_le_sum fun c _ => Nat.sub_le _ _) hc hs hv hf rfl D hD
  refine ⟨S', hW, ?_⟩
  rw [cnt_node, if_pos hv, hs.cnt hg hc, ← add_assoc, kan_node]
  refine ⟨by simp only [hv', true_iff]; omega, ?_⟩
  rw [show 1 + (L.map (need B)).sum + (L.map g).sum - 1 - (L.map (need B)).sum = (L.map g).sum by
    omega]
  exact hs'

end RT

end RouteSearch
