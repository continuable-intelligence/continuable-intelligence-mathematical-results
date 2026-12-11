import RouteSearch.Up

/-!
# The thawing loop and the search for a route in a rooted tree
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace RouteSearch

open Classical

namespace RT

variable {V : Type} [LinearOrder V] (B : ℕ) (t : RT V) (S : Finset V)

/-- the test of one frozen token; the answer is the place where it is thawed -/
def tryThaw (F : List V) (r : V) : Option (Ctx V × List (RT V)) :=
  match (comps (F.erase r).toFinset t).find? (fun D => decide (r ∈ D.verts)) with
  | none => none
  | some D =>
    match loc r D with
    | none => none
    | some (X, M) =>
      if upl X ++ M ≠ [] ∧ Free B (upl X ++ M) (fun c => cnt S c - need B c) then some (X, M)
      else none

/-- the thawing loop: the final frozen tokens and the slides -/
def loop : ℕ → List V → List V × List (V × V)
  | 0, F => (F, [])
  | k + 1, F =>
    match F.findSome? (fun r => (tryThaw B t S F r).map fun p => (r, p)) with
    | none => (F, [])
    | some (r, X, M) => ((loop k (F.erase r)).1, thawS B S X r M ++ (loop k (F.erase r)).2)

/-- the tokens of `t` as a list -/
def tokl : List V := t.verts.filter fun x => decide (x ∈ S)

def run : List V × List (V × V) := loop B t S (tokl t S).length (tokl t S)

variable {B t S}

theorem erase_toFinset {F : List V} (hn : F.Nodup) (r : V) :
    (F.erase r).toFinset = F.toFinset.erase r := by
  ext x
  rw [List.mem_toFinset, hn.mem_erase_iff, Finset.mem_erase, List.mem_toFinset]

theorem tryThaw_some {F : List V} (hn : F.Nodup) {r : V} {X : Ctx V} {M : List (RT V)}
    (h : tryThaw B t S F r = some (X, M)) :
    plug X (node r M) ∈ comps (F.toFinset.erase r) t ∧ CanThaw B t S F.toFinset r := by
  unfold tryThaw at h
  split at h
  · simp at h
  · rename_i D hD
    split at h
    · simp at h
    · rename_i X' M' hloc
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := List.mem_of_find?_eq_some hD
        rw [erase_toFinset hn] at h1
        have h2 : r ∈ D.verts := by simpa using List.find?_some hD
        refine ⟨?_, D, h1, h2, X', M', hloc, hc.1, hc.2⟩
        rw [← loc_plug hloc]; exact h1
      · simp at h

theorem tryThaw_none (hg : Good t) {F : List V} (hn : F.Nodup) {r : V}
    (h : tryThaw B t S F r = none) : ¬ CanThaw B t S F.toFinset r := by
  rintro ⟨D, hD, hrD, X, M, hloc, hne, hf⟩
  unfold tryThaw at h
  rw [erase_toFinset hn] at h
  split at h
  · rename_i h1
    have := List.find?_eq_none.1 h1 D hD
    simp [hrD] at this
  · rename_i D' hD'
    have h1 := List.mem_of_find?_eq_some hD'
    have h2 : r ∈ D'.verts := by simpa using List.find?_some hD'
    obtain rfl : D' = D := comps_eq hg h1 hD h2 hrD
    rw [hloc] at h
    simp only at h
    rw [if_pos ⟨hne, hf⟩] at h
    simp at h

theorem loop_spec (hg : Good t) (hd : Dec t) : ∀ (k : ℕ) (F : List V), F.Nodup → F.length ≤ k →
    Thaws B t S F.toFinset → ∀ R : Finset V, F.toFinset ⊆ R → ok B R t →
    (∀ D ∈ comps F.toFinset t, NR B D R ∧ cnt R D = cnt S D ∧ Kan B D (cnt S D) R) →
    (loop B t S k F).1.Nodup ∧ Thaws B t S (loop B t S k F).1.toFinset ∧
      Stuck B t S (loop B t S k F).1.toFinset ∧
      ∃ R', Q B t (loop B t S k F).2 (F.length * (9 * size t ^ 2)) R R' ∧
        (loop B t S k F).1.toFinset ⊆ R' ∧
        ∀ D ∈ comps (loop B t S k F).1.toFinset t, Kan B D (cnt S D) R' := by
  intro k
  induction k with
  | zero =>
    intro F hn hl hT R hF hok hK
    have hF0 : F = [] := List.length_eq_zero_iff.1 (by omega)
    subst hF0
    exact ⟨hn, hT, fun r hr => by simp [loop] at hr, R, Q.nil hok (Eqv.refl _ _), hF,
      fun D hD => (hK D hD).2.2⟩
  | succ k ih =>
    intro F hn hl hT R hF hok hK
    rw [loop]
    split
    · rename_i hnone
      refine ⟨hn, hT, fun r hr => ?_, R, Q.nil hok (Eqv.refl _ _), hF, fun D hD => (hK D hD).2.2⟩
      have h1 := List.findSome?_eq_none_iff.1 hnone r (List.mem_toFinset.1 hr)
      exact tryThaw_none hg hn (Option.map_eq_none_iff.1 h1)
    · rename_i r X M hsome
      obtain ⟨r', hr', h1⟩ := List.exists_of_findSome?_eq_some hsome
      rw [Option.map_eq_some_iff] at h1
      obtain ⟨⟨X', M'⟩, h1, h2⟩ := h1
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      obtain ⟨hDm, hC⟩ := tryThaw_some hn h1
      have hrF : r' ∈ F.toFinset := List.mem_toFinset.2 hr'
      have hgD := good_comps hg hDm
      have hdD := dec_comps hd hDm
      have hC' : CanThaw B t R F.toFinset r' :=
        canThaw_congr hg hrF (fun D hD => (hK D hD).2.1) hC
      have hNR := nr_thaw hg hd hrF (hF hrF) (fun D hD => (hK D hD).1) hC'
      have hsub : ∀ d ∈ ups X' ++ M', d ∈ comps F.toFinset t := by
        intro d hd'
        rw [← Finset.insert_erase hrF, mem_comps_insert]
        exact ⟨_, hDm, by rw [comps_one X' hgD]; exact hd'⟩
      have hout : ∀ D ∈ comps (F.toFinset.erase r') t, D ≠ plug X' (node r' M') →
          D ∈ comps F.toFinset t := by
        intro D hD hne
        rw [← Finset.insert_erase hrF, mem_comps_insert]
        refine ⟨D, hD, ?_⟩
        rw [comps_of_notMem]
        · simp
        · intro hrD
          refine hne (comps_eq hg hD hDm hrD ?_)
          obtain ⟨l, hl⟩ := verts_plug X'
          exact (hl _).mem_iff.2 (List.mem_append_left _ (root_mem (node r' M')))
      have hcD : cnt R (plug X' (node r' M')) = cnt S (plug X' (node r' M')) := by
        have hs := same_foc (B := B) X' (node r' M') hgD
        rw [hs.cnt, hs.cnt]
        change cnt R (node r' (upl X' ++ M')) = cnt S (node r' (upl X' ++ M'))
        rw [cnt_node, cnt_node, if_pos (hF hrF),
          if_pos (Finset.mem_filter.1 (hT.sub hrF)).1]
        congr 2
        refine List.map_congr_left fun c hc => ?_
        obtain ⟨d, hd', hsd⟩ := forall₂_right (ups_same (B := B) hgD) hc
        rw [← hsd.cnt, ← hsd.cnt]
        exact (hK d (hsub d hd')).2.1
      obtain ⟨R₁, hQ, hk₁⟩ := thawS_spec hgD hdD (S := S) (R := R)
        (fun d hd' => (hK d (hsub d hd')).2.1) hcD (hF hrF) (fun d hd' => (hK d (hsub d hd')).1)
        (fun d hd' => (hK d (hsub d hd')).2.2) (hNR _ hDm)
      have hF' : F.toFinset.erase r' ⊆ R := (Finset.erase_subset _ _).trans hF
      obtain ⟨R₂, hL, hF₂, hE, ho⟩ := hQ.1.inComp hg hDm R (Eqv.refl _ _) hF' hok
      have hEn := erase_toFinset hn r'
      have hWD : W B (plug X' (node r' M')) _ R R₂ := (hQ.congr_right hE.symm).W
      have hszD : size (plug X' (node r' M')) ≤ size t := by
        have h1 := (verts_comps (F.toFinset.erase r') t).length_eq.le.trans (List.length_filter_le _ _)
        have h2 : size (plug X' (node r' M')) ≤
            ((comps (F.toFinset.erase r') t).flatMap verts).length := by
          rw [List.length_flatMap]
          exact List.single_le_sum (by simp) _ (List.mem_map_of_mem hDm)
        unfold size at h2 ⊢
        omega
      have hQt : Q B t (thawS B S X' r' M') (9 * size t ^ 2) R R₂ :=
        ⟨hL, hQ.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hszD 2))⟩
      have hlen : (F.erase r').length + 1 = F.length := by
        rw [List.length_erase_of_mem hr']
        have := List.length_pos_of_mem hr'
        omega
      obtain ⟨a1, a2, a3, R₃, a4, a5, a6⟩ := ih (F.erase r') (hn.erase r') (by omega)
        (by rw [hEn]; exact hT.step hrF hC) R₂ (by rw [hEn]; exact hF₂) hL.W.ok_right (by
          rw [hEn]
          intro D hD
          by_cases e : D = plug X' (node r' M')
          · subst e
            exact ⟨(hNR _ hD).of_W hWD, (hWD.cnt_eq hgD).symm.trans hcD, hk₁.congr hE.symm⟩
          · have he : Eqv D R R₂ := fun x hx => ho x fun hx' => e (comps_eq hg hD hDm hx hx')
            obtain ⟨b1, b2, b3⟩ := hK D (hout D hD e)
            exact ⟨b1.of_W (W.nil (m := 0) b1.1 he), he.cnt_eq.symm.trans b2, b3.congr he⟩)
      refine ⟨a1, a2, a3, R₃, (hQt.trans a4).mono ?_, a5, a6⟩
      rw [← hlen, add_mul, one_mul, add_comm]

/-- The loop computes the rigid tokens and a short way to the canonical state. -/
theorem run_spec (hg : Good t) (hd : Dec t) (hok : ok B S t) :
    Thaws B t S (run B t S).1.toFinset ∧ Stuck B t S (run B t S).1.toFinset ∧
      ∃ R, Q B t (run B t S).2 (9 * size t ^ 3) S R ∧ (run B t S).1.toFinset ⊆ R ∧
        ∀ D ∈ comps (run B t S).1.toFinset t, Kan B D (cnt S D) R := by
  have hn : (tokl t S).Nodup := List.Nodup.filter _ hg
  have he : (tokl t S).toFinset = toks t S := by
    ext x; simp [tokl, toks, and_comm]
  have hsub : toks t S ⊆ S := Finset.filter_subset _ _
  have h0 : Thaws B t S (tokl t S).toFinset := by rw [he]; exact Thaws.init
  obtain ⟨_, h1, h2, R, h3, h4, h5⟩ := loop_spec hg hd (tokl t S).length (tokl t S) hn le_rfl h0 S
    (by rw [he]; exact hsub) hok (by
      intro D hD
      have hN := h0.nr hg hd hok D hD
      refine ⟨hN, rfl, ?_⟩
      have hemp : ∀ x ∈ D.verts, x ∉ S := by
        intro x hx hxS
        obtain ⟨a, b⟩ := mem_comps_verts hD hx
        exact b (by rw [he]; exact Finset.mem_filter.2 ⟨hxS, a⟩)
      have hc : cnt S D = 0 := by
        unfold cnt; rw [List.countP_eq_zero]; intro x hx; simpa using hemp x hx
      have hf := hN.fat (good_comps hg hD)
      rw [hc]
      exact kan_empty hf hemp (hc ▸ hf.need_le))
  refine ⟨h1, h2, R, h3.mono ?_, h4, h5⟩
  have hl : (tokl t S).length ≤ size t := List.length_filter_le _ _
  calc (tokl t S).length * (9 * size t ^ 2) ≤ size t * (9 * size t ^ 2) := Nat.mul_le_mul_right _ hl
    _ = 9 * size t ^ 3 := by ring

variable (B t)

/-- a route from `X` to `Y`, if there is one -/
def findS (X Y : Finset V) : Option (List (V × V)) :=
  if ok B X t ∧ ok B Y t ∧ (run B t X).1.toFinset = (run B t Y).1.toFinset ∧
      ∀ D ∈ comps (run B t X).1.toFinset t, cnt X D = cnt Y D then
    some ((run B t X).2 ++ rev (run B t Y).2)
  else none

variable {B t}

/-- `findS` answers exactly on the reachable pairs. -/
theorem findS_isSome (hg : Good t) (hd : Dec t) (X Y : Finset V) :
    (findS B t X Y).isSome ↔ ∃ m, W B t m X Y := by
  unfold findS
  constructor
  · intro h
    split at h
    · rename_i hc
      obtain ⟨hX, hY, hF, hcnt⟩ := hc
      obtain ⟨a1, a2, _⟩ := run_spec hg hd hX
      obtain ⟨b1, b2, _⟩ := run_spec hg hd hY
      exact (reach_iff hg hd hX hY a1 a2 b1 b2).2 ⟨hF, hcnt⟩
    · simp at h
  · rintro ⟨m, hW⟩
    obtain ⟨a1, a2, _⟩ := run_spec hg hd hW.ok_left
    obtain ⟨b1, b2, _⟩ := run_spec hg hd hW.ok_right
    rw [if_pos ⟨hW.ok_left, hW.ok_right,
      (reach_iff hg hd hW.ok_left hW.ok_right a1 a2 b1 b2).1 ⟨m, hW⟩⟩]
    rfl

/-- The answer of `findS` is a legal list of at most `18 * n ^ 3` slides from `X` to `Y`. -/
theorem findS_spec (hg : Good t) (hd : Dec t) {X Y : Finset V} {l : List (V × V)}
    (h : findS B t X Y = some l) : Q B t l (18 * size t ^ 3) X Y := by
  unfold findS at h
  split at h
  · rename_i hc
    obtain ⟨hX, hY, hF, hcnt⟩ := hc
    obtain ⟨_, _, R, a3, a4, a5⟩ := run_spec hg hd hX
    obtain ⟨_, _, R', b3, b4, b5⟩ := run_spec hg hd hY
    rw [Option.some.injEq] at h
    subst h
    have he : Eqv t R R' := by
      intro x hx
      by_cases hxF : x ∈ (run B t X).1.toFinset
      · exact ⟨fun _ => b4 (hF ▸ hxF), fun _ => a4 hxF⟩
      · obtain ⟨D, hD, hxD⟩ := exists_comp hx hxF
        have h1 := b5 D (hF ▸ hD)
        rw [← hcnt D hD] at h1
        exact (a5 D hD).unique h1 x hxD
    exact ((a3.congr_right he).trans b3.symm).mono (by omega)
  · simp at h

end RT

end RouteSearch
