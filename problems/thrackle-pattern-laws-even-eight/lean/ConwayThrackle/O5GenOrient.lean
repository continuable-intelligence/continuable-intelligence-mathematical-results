import ConwayThrackle.O5GenPat

set_option autoImplicit false

/-!
# The thrackle oriented by the directed edges of `dgraphOf`

* `o5g_opar`, `o5g_opar_invol`, `o5g_opar_Icc`, `o5g_opar_Ioo`, `o5g_oarc_image`,
  `o5g_oarc_hasDeriv`, `o5g_li_smul`: the reparametrisation.
* `o5g_orient`, `o5g_orient_tl`, `o5g_orient_hd`, `o5g_noTriple_orient`.
* `patternOfO`, `o5g_orient_restrict`, **`o5g_restrictO`** (RESTRICT for the oriented pattern).
-/

namespace ConwayThrackle.Draw.O5Gen

open Set
open ConwayThrackle.Draw.O6Restrict

variable {V : Type} {G : SimpleGraph V} (T : Thrackle G)

open scoped Classical in
/-- The parameter of the arc of `e` read from `etl e` to `ehd e`. -/
noncomputable def o5g_opar (e : G.edgeSet) (t : ℝ) : ℝ :=
  if T.pos (etl e) = T.arc e 0 then t else 1 - t

open scoped Classical in
/-- The factor `±1` of the velocity under `o5g_opar`. -/
noncomputable def o5g_osign (e : G.edgeSet) : ℝ :=
  if T.pos (etl e) = T.arc e 0 then 1 else -1

theorem o5g_osign_ne (e : G.edgeSet) : o5g_osign T e ≠ 0 := by
  unfold o5g_osign
  split_ifs <;> norm_num

theorem o5g_opar_invol (e : G.edgeSet) (t : ℝ) : o5g_opar T e (o5g_opar T e t) = t := by
  unfold o5g_opar
  split_ifs <;> ring

theorem o5g_opar_Icc (e : G.edgeSet) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    o5g_opar T e t ∈ Icc (0 : ℝ) 1 := by
  unfold o5g_opar
  split_ifs
  · exact ht
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem o5g_opar_Ioo (e : G.edgeSet) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    o5g_opar T e t ∈ Ioo (0 : ℝ) 1 := by
  unfold o5g_opar
  split_ifs
  · exact ht
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem o5g_oarc_image (e : G.edgeSet) :
    (fun t => T.arc e (o5g_opar T e t)) '' Icc 0 1 = T.arc e '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, o5g_opar_Icc T e ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨o5g_opar T e t, o5g_opar_Icc T e ht, by simp only [o5g_opar_invol]⟩

theorem o5g_oarc_hasDeriv (e : G.edgeSet) (t : ℝ) :
    HasDerivAt (fun s => T.arc e (o5g_opar T e s))
      (o5g_osign T e • deriv (T.arc e) (o5g_opar T e t)) t := by
  have hd : Differentiable ℝ (T.arc e) := (T.arc_smooth e).differentiable (by simp)
  by_cases h : T.pos (etl e) = T.arc e 0
  · simp only [o5g_opar, o5g_osign, h, if_true, one_smul]
    exact (hd t).hasDerivAt
  · simp only [o5g_opar, o5g_osign, h, if_false, neg_one_smul]
    exact HasDerivAt.comp_const_sub 1 t (hd (1 - t)).hasDerivAt

theorem o5g_li_smul {a b : Plane} {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : LinearIndependent ℝ ![a, b]) : LinearIndependent ℝ ![c • a, d • b] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have h' := h (s * c) (t * d) (by rw [mul_smul, mul_smul]; exact hst)
  exact ⟨(mul_eq_zero.1 h'.1).resolve_right hc, (mul_eq_zero.1 h'.2).resolve_right hd⟩

/-- **The oriented thrackle**: every arc runs from `etl e` to `ehd e`. -/
noncomputable def o5g_orient : Thrackle G where
  pos := T.pos
  arc e t := T.arc e (o5g_opar T e t)
  pos_injective := T.pos_injective
  arc_smooth e := by
    by_cases h : T.pos (etl e) = T.arc e 0
    · have hf : (fun t => T.arc e (o5g_opar T e t)) = T.arc e := by
        funext t
        simp [o5g_opar, h]
      rw [hf]
      exact T.arc_smooth e
    · have hf : (fun t => T.arc e (o5g_opar T e t)) = fun t => T.arc e (1 - t) := by
        funext t
        simp [o5g_opar, h]
      rw [hf]
      exact (T.arc_smooth e).comp (contDiff_const.sub contDiff_id)
  arc_injOn e s hs t ht hst := by
    have h' := T.arc_injOn e (o5g_opar_Icc T e hs) (o5g_opar_Icc T e ht) hst
    rw [← o5g_opar_invol T e s, ← o5g_opar_invol T e t, h']
  arc_regular e t ht := by
    rw [(o5g_oarc_hasDeriv T e t).deriv]
    exact smul_ne_zero (o5g_osign_ne T e) (T.arc_regular e _ (o5g_opar_Icc T e ht))
  arc_ends e x := by
    rw [T.arc_ends e x]
    unfold o5g_opar
    split_ifs
    · exact Iff.rfl
    · rw [sub_zero, sub_self]
      exact Or.comm
  arc_avoids e x t ht h := T.arc_avoids e x _ (o5g_opar_Icc T e ht) h
  meet_once e f hne := by
    obtain ⟨p, hp, hc⟩ := T.meet_once e f hne
    refine ⟨p, by rw [o5g_oarc_image, o5g_oarc_image]; exact hp, ?_⟩
    rcases hc with h | ⟨s, hs, t, ht, h1, h2, hli⟩
    · exact Or.inl h
    · refine Or.inr ⟨o5g_opar T e s, o5g_opar_Ioo T e hs, o5g_opar T f t,
        o5g_opar_Ioo T f ht, ?_, ?_, ?_⟩
      · simp only [o5g_opar_invol]
        exact h1
      · simp only [o5g_opar_invol]
        exact h2
      · rw [(o5g_oarc_hasDeriv T e _).deriv, (o5g_oarc_hasDeriv T f _).deriv, o5g_opar_invol,
          o5g_opar_invol]
        exact o5g_li_smul (o5g_osign_ne T e) (o5g_osign_ne T f) hli

theorem o5g_orient_tl (e : G.edgeSet) : (o5g_orient T).arc e 0 = T.pos (etl e) := by
  change T.arc e (o5g_opar T e 0) = _
  unfold o5g_opar
  split_ifs with h
  · exact h.symm
  · rw [sub_zero]
    have hm : etl e ∈ (e : Sym2 V) := (incident_iff e _).1 (Or.inl rfl)
    exact (((T.arc_ends e _).1 hm).resolve_left h).symm

theorem o5g_orient_hd (e : G.edgeSet) : (o5g_orient T).arc e 1 = T.pos (ehd e) := by
  have hm : ehd e ∈ (e : Sym2 V) := (incident_iff e _).1 (Or.inr rfl)
  rcases ((o5g_orient T).arc_ends e _).1 hm with h | h
  · exfalso
    rw [o5g_orient_tl] at h
    exact etl_ne_ehd e (T.pos_injective h).symm
  · exact h.symm

theorem o5g_noTriple_orient (hT : NoTriple T) : NoTriple (o5g_orient T) := by
  intro e f g h1 h2 h3
  change (fun t => T.arc e (o5g_opar T e t)) '' Icc 0 1 ∩
      (fun t => T.arc f (o5g_opar T f t)) '' Icc 0 1 ∩
      (fun t => T.arc g (o5g_opar T g t)) '' Icc 0 1 ⊆ range T.pos
  rw [o5g_oarc_image, o5g_oarc_image, o5g_oarc_image]
  exact hT e f g h1 h2 h3

/-- **The pattern of the oriented drawing** (orders and signs read from `etl e` to `ehd e`). -/
noncomputable def patternOfO (hT : NoTriple T) : Gen.Pattern (dgraphOf G) :=
  patternOf (o5g_orient T) (o5g_noTriple_orient T hT)

variable {G' : SimpleGraph V}

theorem o5g_orient_restrict (h : G' ≤ G) :
    o5g_orient (restrict h T) = restrict h (o5g_orient T) := rfl

/-- **Restriction law for the oriented pattern.** -/
theorem o5g_restrictO (h : G' ≤ G) (hT : NoTriple T) :
    (inclEmb h).comap (patternOfO T hT) =
      patternOfO (restrict h T) (noTriple_restrict h T hT) :=
  o5g_restrict (o5g_orient T) h (o5g_noTriple_orient T hT)

end ConwayThrackle.Draw.O5Gen
