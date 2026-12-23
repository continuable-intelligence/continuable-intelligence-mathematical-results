import ConwayThrackle.DrawCycle
import CurveIndex.CornerAll
import CurveIndex.Plane

/-!
# Legs of a thrackled cycle as curves of the winding-index library

Filković (arXiv:2612.01414v1), Definition 2.4: an edge `aₖ` independent of the cut edge `r` has two
legs, the part of `aₖ` from its crossing with `r` to its tail (attached to the tail) and the part
from the crossing to its head (attached to the head). Here a leg is the piece `subarc (cwalk k)
(oparam k r) b` (`b = 0`: tail leg, `b = 1`: head leg) of the walk of `aₖ` read in `ℂ`, and the cut
edge is `ρ = cwalk r`.

* `cwalk`, `hasDerivAt_walk`, `hasDerivAt_cwalk`: the walk in `ℂ` and its velocity;
* `cross_cwalk`: at the crossing, the cross product of the velocities of the walks of `aₖ` and `r`
  is `eps k * eps r` times the cross product of the arcs' velocities;
* `leg_meet`: a leg meets the arc of `r` only at its start;
* `leg_endPos`: the leg leaves `ρ (oparam r k)` transversally, so it satisfies `EndPos` with the
  position `kpos (oparam r k) ε`, where `ε` is the side read from the cross product.
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

variable {n : ℕ} (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

/-- The walk of `aₖ` read in `ℂ`. -/
noncomputable def cwalk (k : Fin n) (t : ℝ) : ℂ := toC (walk T hn k t)

theorem differentiable_arc (e : (SimpleGraph.cycleGraph n).edgeSet) :
    Differentiable ℝ (T.arc e) :=
  (T.arc_smooth e).differentiable (by simp)

open scoped Classical in
/-- The velocity of the walk: the velocity of the arc, reversed when the arc runs backwards. -/
theorem hasDerivAt_walk (k : Fin n) (t : ℝ) :
    HasDerivAt (walk T hn k)
      (if Fwd T hn k then deriv (T.arc (cedge hn k)) t
        else -deriv (T.arc (cedge hn k)) (1 - t)) t := by
  unfold walk
  split_ifs with h
  · exact (differentiable_arc T _ t).hasDerivAt
  · have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 := ((differentiable_arc T (cedge hn k) (1 - t)).hasDerivAt).scomp t h1
    simpa [Function.comp_def, neg_one_smul] using h2

open scoped Classical in
/-- The velocity of the walk of `aₖ` at `t`. -/
noncomputable def wvel (k : Fin n) (t : ℝ) : Plane :=
  if Fwd T hn k then deriv (T.arc (cedge hn k)) t else -deriv (T.arc (cedge hn k)) (1 - t)

theorem hasDerivAt_cwalk (k : Fin n) (t : ℝ) :
    HasDerivAt (cwalk T hn k) (toC (wvel T hn k t)) t :=
  hasDerivAt_toC (hasDerivAt_walk T hn k t)

theorem cross_toC (a b : Plane) : cross (toC a) (toC b) = pcross a b := by
  simp only [cross, pcross, toC_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem cross_real_mul_left (c : ℝ) (a b : ℂ) : cross ((c : ℂ) * a) b = c * cross a b := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- At the crossing parameter the velocity of the walk is `eps k` times that of the arc. -/
theorem wvel_oparam {k l : Fin n} :
    wvel T hn k (oparam T hn k l) =
      (eps T hn k : ℝ) • deriv (T.arc (cedge hn k)) (crossParam T (cedge hn k) (cedge hn l)) := by
  unfold wvel oparam eps
  split_ifs with h
  · simp
  · simp [sub_sub_cancel]

/-- **Sign at the crossing.** The cross product of the walk velocities of `aₖ` and `aₗ` at their
crossing is `eps k * eps l` times the cross product of the arc velocities; it is nonzero. -/
theorem cross_wvel {k l : Fin n} :
    pcross (wvel T hn k (oparam T hn k l)) (wvel T hn l (oparam T hn l k)) =
      (eps T hn k : ℝ) * (eps T hn l : ℝ) *
        pcross (deriv (T.arc (cedge hn k)) (crossParam T (cedge hn k) (cedge hn l)))
          (deriv (T.arc (cedge hn l)) (crossParam T (cedge hn l) (cedge hn k))) := by
  rw [wvel_oparam, wvel_oparam]
  simp only [pcross, PiLp.smul_apply, smul_eq_mul]
  ring

theorem pcross_arc_ne {k l : Fin n} (h : RankParity.Indep k l) :
    pcross (deriv (T.arc (cedge hn k)) (crossParam T (cedge hn k) (cedge hn l)))
      (deriv (T.arc (cedge hn l)) (crossParam T (cedge hn l) (cedge hn k))) ≠ 0 :=
  pcross_ne_zero (crossParam_pair T (cedge_indep hn h)).2

theorem eps_sq (k : Fin n) : (eps T hn k : ℝ) * (eps T hn k : ℝ) = 1 := by
  rcases eps_unit T hn k with h | h <;> simp [h]

theorem walk_mem (k : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    walk T hn k t ∈ T.arc (cedge hn k) '' Icc 0 1 := by
  unfold walk
  split_ifs
  · exact ⟨t, ht, rfl⟩
  · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩

theorem indep_swap {k l : Fin n} (h : RankParity.Indep k l) : RankParity.Indep l k :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2.1.symm, h.2.2.1.symm, h.2.2.2.2.symm⟩

/-- The two crossing parameters name one point. -/
theorem walk_oparam_eq {k l : Fin n} (h : RankParity.Indep k l) :
    walk T hn k (oparam T hn k l) = walk T hn l (oparam T hn l k) := by
  have hkl := cedge_indep hn h
  obtain ⟨p, hp, -⟩ := T.meet_once (cedge hn k) (cedge hn l) hkl.1
  have h1 := oparam_spec T hn h
  have h2 := oparam_spec T hn (indep_swap h)
  have a : walk T hn k (oparam T hn k l) ∈ ({p} : Set Plane) := by
    rw [← hp]; exact ⟨walk_mem T hn k (Ioo_subset_Icc_self h1.1), h1.2⟩
  have b : walk T hn l (oparam T hn l k) ∈ ({p} : Set Plane) := by
    rw [← hp]; exact ⟨h2.2, walk_mem T hn l (Ioo_subset_Icc_self h2.1)⟩
  exact (Set.mem_singleton_iff.1 a).trans (Set.mem_singleton_iff.1 b).symm

theorem cross_real_mul_right (c : ℝ) (a b : ℂ) : cross a ((c : ℂ) * b) = c * cross a b := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The leg of `aₖ` cut by `r`: the piece of the walk of `aₖ` from its crossing with `r` to the
parameter `b` (`b = 0`: the leg attached to the tail, `b = 1`: the leg attached to the head). -/
noncomputable def leg (r k : Fin n) (b : ℝ) : ℝ → ℂ := subarc (cwalk T hn k) (oparam T hn k r) b

theorem leg_zero {r k : Fin n} (h : RankParity.Indep k r) (b : ℝ) :
    leg T hn r k b 0 = cwalk T hn r (oparam T hn r k) := by
  unfold leg cwalk
  rw [subarc_zero, walk_oparam_eq T hn h]

theorem leg_one (r k : Fin n) (b : ℝ) : leg T hn r k b 1 = cwalk T hn k b :=
  subarc_one _ _ _

/-- **A leg meets the cut edge only at its start.** -/
theorem leg_meet {r k : Fin n} (h : RankParity.Indep k r) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hbo : b ≠ oparam T hn k r) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, leg T hn r k b t = cwalk T hn r s → t = 0 := by
  intro t ht s hs he
  unfold leg subarc cwalk at he
  have he' := toC.injective he
  have hm : walk T hn k (oparam T hn k r + t * (b - oparam T hn k r)) ∈
      T.arc (cedge hn r) '' Icc 0 1 := by
    rw [he']
    exact walk_mem T hn r hs
  have hp := oparam_unique T hn h
    (subarc_param_mem (Ioo_subset_Icc_self (oparam_spec T hn h).1) hb ht) hm
  have h0 : t * (b - oparam T hn k r) = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact h0
  · exact absurd (sub_eq_zero.1 h0) hbo

/-- The cross product of the arc velocities of `aₖ` and `aᵣ` at their crossing. -/
noncomputable def pc (k r : Fin n) : ℝ :=
  pcross (deriv (T.arc (cedge hn k)) (crossParam T (cedge hn k) (cedge hn r)))
    (deriv (T.arc (cedge hn r)) (crossParam T (cedge hn r) (cedge hn k)))

/-- The side of the end of the leg: `+1` when the leg leaves the arc of `r` to its left. -/
noncomputable def legSide (r k : Fin n) (b : ℝ) : ℝ :=
  if 0 < (oparam T hn k r - b) * ((eps T hn k : ℝ) * (eps T hn r : ℝ) * pc T hn k r) then 1
  else -1

/-- **The leg leaves the arc transversally** (Definition 2.4 in the index language): `EndPos` with
the position `kpos (oparam r k) (legSide r k b)`. -/
theorem leg_endPos {r k : Fin n} (h : RankParity.Indep k r) {b : ℝ} (hbo : b ≠ oparam T hn k r) :
    EndPos (cwalk T hn r) (leg T hn r k b) 0 1 (oparam T hn r k)
      (kpos (oparam T hn r k) (legSide T hn r k b)) := by
  set o := oparam T hn k r
  have hd0 := hasDerivAt_subarc (a := o) (b := b) (u := 0)
    (hasDerivAt_cwalk T hn k (o + 0 * (b - o)))
  rw [zero_mul, add_zero] at hd0
  have hρ : deriv (cwalk T hn r) (oparam T hn r k) = toC (wvel T hn r (oparam T hn r k)) :=
    (hasDerivAt_cwalk T hn r _).deriv
  have hc : cross (deriv (cwalk T hn r) (oparam T hn r k))
      (((b - o : ℝ) : ℂ) * toC (wvel T hn k o)) =
      (o - b) * ((eps T hn k : ℝ) * (eps T hn r : ℝ) * pc T hn k r) := by
    rw [hρ, cross_real_mul_right, cross_toC, pcross_anti, cross_wvel]
    unfold pc
    ring
  have hne : (o - b) * ((eps T hn k : ℝ) * (eps T hn r : ℝ) * pc T hn k r) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.2 (Ne.symm hbo)) (mul_ne_zero (mul_ne_zero ?_ ?_)
      (pcross_arc_ne T hn h))
    · rcases eps_unit T hn k with e | e <;> simp [e]
    · rcases eps_unit T hn r with e | e <;> simp [e]
  refine Or.inl ⟨(oparam_spec T hn (indep_swap h)).1, _, legSide T hn r k b, hd0, ?_, ?_, rfl⟩
  · unfold legSide; split_ifs <;> simp
  · rw [one_mul, hc]
    unfold legSide
    split_ifs with hs
    · simpa using hs
    · have := lt_of_le_of_ne (not_lt.1 hs) hne
      linarith

theorem pc_ne {k r : Fin n} (h : RankParity.Indep k r) : pc T hn k r ≠ 0 :=
  pcross_arc_ne T hn h

theorem side_sign {o E P : ℝ} (ho : 0 < o) (hE : E = 1 ∨ E = -1) (hP : P ≠ 0) :
    (if 0 < o * (E * P) then (1 : ℝ) else -1) = E * (if 0 < P then 1 else -1) := by
  rcases hE with rfl | rfl <;> rcases lt_or_gt_of_ne hP with hp | hp
  · rw [if_neg (by nlinarith), if_neg (by linarith)]; ring
  · rw [if_pos (by nlinarith), if_pos hp]; ring
  · rw [if_pos (by nlinarith), if_neg (by linarith)]; ring
  · rw [if_neg (by nlinarith), if_pos hp]; ring

theorem eps_mul_unit (k r : Fin n) :
    (eps T hn k : ℝ) * (eps T hn r : ℝ) = 1 ∨ (eps T hn k : ℝ) * (eps T hn r : ℝ) = -1 := by
  rcases eps_unit T hn k with e | e <;> rcases eps_unit T hn r with f | f <;> simp [e, f]

theorem sgn_cyclePattern (hT : NoTriple T) (k r : Fin n) :
    (((cyclePattern T hn hT).sgn k r : ℤ) : ℝ) =
      (eps T hn k : ℝ) * (eps T hn r : ℝ) * (if 0 < pc T hn k r then 1 else -1) := by
  change ((eps T hn k * eps T hn r * sgnOf T (cedge hn k) (cedge hn r) : ℤ) : ℝ) = _
  unfold sgnOf pc
  split_ifs <;> push_cast <;> ring

/-- **The side of the tail leg is the sign of the pattern** (Definition 2.4: the leg attached to the
tail ends on the left side iff `sgn(aₖ, r) = +1`). -/
theorem legSide_tail (hT : NoTriple T) {r k : Fin n} (h : RankParity.Indep k r) :
    legSide T hn r k 0 = (((cyclePattern T hn hT).sgn k r : ℤ) : ℝ) := by
  rw [sgn_cyclePattern, legSide, sub_zero]
  exact side_sign (oparam_spec T hn h).1.1 (eps_mul_unit T hn k r) (pc_ne T hn h)

/-- **The side of the head leg is minus the sign of the pattern.** -/
theorem legSide_head (hT : NoTriple T) {r k : Fin n} (h : RankParity.Indep k r) :
    legSide T hn r k 1 = -(((cyclePattern T hn hT).sgn k r : ℤ) : ℝ) := by
  have ho := (oparam_spec T hn h).1
  have e : (oparam T hn k r - 1) * ((eps T hn k : ℝ) * (eps T hn r : ℝ) * pc T hn k r) =
      (1 - oparam T hn k r) * ((-((eps T hn k : ℝ) * (eps T hn r : ℝ))) * pc T hn k r) := by ring
  rw [sgn_cyclePattern, legSide, e, side_sign (by linarith [ho.2])
    (by rcases eps_mul_unit T hn k r with u | u <;> simp [u]) (pc_ne T hn h)]
  ring

end ConwayThrackle.Draw
