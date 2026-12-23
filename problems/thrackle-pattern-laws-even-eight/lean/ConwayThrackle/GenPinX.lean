import ConwayThrackle.GenPin

set_option autoImplicit false

/-!
# An active hub-path right side on the empty-self-window class is a gap split

* `pinX_split`: where the self window `W_r(B_{j₀-2}, B_{j₀})` is empty and the hub-path right side
  `R_r(B_{j₀-2}, B_{j₀-1}, A_{i₀})` is nonzero, the two right sides differ, the self right side is
  `0`, and the hub-path window is active with value `sgn(B_{j₀-2}, A_{i₀}) = R_r(.., A_{i₀})`;
* `pinX_gap`: in that case `A_{i₀}` and `B_{j₀}` are not in one gap of `{B_{j₀-2}, B_{j₀-1}}` along
  `r`: not both first, not both last, and not with equal comparisons and equal sign against `r`
  (contrapositive of `aplVal_first_eq`, `aplVal_last_eq`, `aplVal_congr`).

All statements are laws for every pattern with (K2), every figure-eight and every cut; no size
parameter.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

variable (P : Pattern G) {n m : ℕ} (A : GCycle G n) (B : GCycle G m) {i₀ : Fin n} {j₀ : Fin m}
  {r : E}

/-- **The gap-split law at one cut.** An empty self window of `(B_{j₀-2}, B_{j₀})` and a nonzero
 hub-path right side at `r` give: the two right sides differ, the self right side vanishes, and the
 hub-path window is active with the value of its right side. -/
theorem pinX_split (hK : CondK2 P) (hA : Directed A) (hB : Directed B)
    (hh : A.v i₀ = B.v j₀) (ia : G.Indep (B.a (prv (prv j₀))) r)
    (ib : G.Indep (B.a (prv j₀)) r) (ic : G.Indep (A.a i₀) r) (ic' : G.Indep (B.a j₀) r)
    (hac : B.a (prv (prv j₀)) ≠ A.a i₀) (hac' : B.a (prv (prv j₀)) ≠ B.a j₀)
    (hH : aplWin P r (B.a (prv (prv j₀))) (B.a j₀) = 0)
    (hR : aplVal P r (B.a (prv (prv j₀))) (B.a (prv j₀)) (A.a i₀) ≠ 0) :
    aplVal P r (B.a (prv (prv j₀))) (B.a (prv j₀)) (B.a j₀) = 0 ∧
      aplVal P r (B.a (prv (prv j₀))) (B.a (prv j₀)) (A.a i₀) ≠
        aplVal P r (B.a (prv (prv j₀))) (B.a (prv j₀)) (B.a j₀) ∧
      (G.Indep (B.a (prv (prv j₀))) (A.a i₀) ∧ P.lt (B.a (prv (prv j₀))) r (A.a i₀) = true ∧
        P.lt (A.a i₀) (B.a (prv (prv j₀))) r = true) ∧
      P.sgn (B.a (prv (prv j₀))) (A.a i₀) =
        aplVal P r (B.a (prv (prv j₀))) (B.a (prv j₀)) (A.a i₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := hub_path B hB A hA hh.symm
  have hc' : G.tl (B.a j₀) = A.v i₀ := (hB j₀).1.trans hh.symm
  have eB := aplVal_eq P hK h1 h2 h3 hc' ia ib ic' hac'
  have eA := aplVal_eq P hK h1 h2 h3 h4 ia ib ic hac
  have z : aplVal P r (B.a (prv (prv j₀))) (B.a (prv j₀)) (B.a j₀) = 0 := by rw [eB, hH]
  have hW : aplWin P r (B.a (prv (prv j₀))) (A.a i₀) ≠ 0 := by rw [← eA]; exact hR
  have hcond : G.Indep (B.a (prv (prv j₀))) (A.a i₀) ∧
      P.lt (B.a (prv (prv j₀))) r (A.a i₀) = true ∧
      P.lt (A.a i₀) (B.a (prv (prv j₀))) r = true := by
    by_contra hc
    apply hW
    unfold aplWin
    rw [if_neg hc]
  refine ⟨z, by rw [z]; exact hR, hcond, ?_⟩
  rw [eA]
  unfold aplWin
  rw [if_pos hcond]

/-- **The gap-split law, the gap split.** Under the hypotheses of `pinX_split`, along `r` the exits
 `A_{i₀}` and `B_{j₀}` are not both first, not both last, and not in the middle gap with equal
 comparisons and equal sign against `r`. -/
theorem pinX_gap (hK : CondK2 P) (hA : Directed A) (hB : Directed B)
    (hh : A.v i₀ = B.v j₀) (ia : G.Indep (B.a (prv (prv j₀))) r)
    (ib : G.Indep (B.a (prv j₀)) r) (ic : G.Indep (A.a i₀) r) (ic' : G.Indep (B.a j₀) r)
    (hac : B.a (prv (prv j₀)) ≠ A.a i₀) (hac' : B.a (prv (prv j₀)) ≠ B.a j₀)
    (hca : A.a i₀ ≠ B.a (prv (prv j₀))) (hcb : A.a i₀ ≠ B.a (prv j₀))
    (hca' : B.a j₀ ≠ B.a (prv (prv j₀))) (hcb' : B.a j₀ ≠ B.a (prv j₀))
    (hH : aplWin P r (B.a (prv (prv j₀))) (B.a j₀) = 0)
    (hR : aplVal P r (B.a (prv (prv j₀))) (B.a (prv j₀)) (A.a i₀) ≠ 0) :
    ¬ (P.lt r (A.a i₀) (B.a (prv (prv j₀))) = true ∧ P.lt r (A.a i₀) (B.a (prv j₀)) = true ∧
        P.lt r (B.a j₀) (B.a (prv (prv j₀))) = true ∧ P.lt r (B.a j₀) (B.a (prv j₀)) = true) ∧
      ¬ (P.lt r (B.a (prv (prv j₀))) (A.a i₀) = true ∧ P.lt r (B.a (prv j₀)) (A.a i₀) = true ∧
        P.lt r (B.a (prv (prv j₀))) (B.a j₀) = true ∧ P.lt r (B.a (prv j₀)) (B.a j₀) = true) ∧
      ¬ (P.lt r (A.a i₀) (B.a (prv (prv j₀))) = P.lt r (B.a j₀) (B.a (prv (prv j₀))) ∧
        P.lt r (A.a i₀) (B.a (prv j₀)) = P.lt r (B.a j₀) (B.a (prv j₀)) ∧
        P.sgn (A.a i₀) r = P.sgn (B.a j₀) r) := by
  have hne := (pinX_split P A B hK hA hB hh ia ib ic ic' hac hac' hH hR).2.1
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x1, x2, x3, x4⟩
    exact hne (aplVal_first_eq P x1 x2 x3 x4)
  · rintro ⟨x1, x2, x3, x4⟩
    exact hne (aplVal_last_eq P x1 x2 x3 x4)
  · rintro ⟨x1, x2, x3⟩
    exact hne (aplVal_congr P ia ib ic ic' hca hcb hca' hcb' x1 x2 x3)

end ConwayThrackle.Gen
