import RouteSearch.Reroot

/-!
# The slides that move the root of the packing along a path, and one thawing step
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace RouteSearch

open Classical

namespace RT

variable {V : Type} [LinearOrder V] (B : ℕ)

/-- the root of the packing with `n` tokens moves from the root of the part to the top -/
def upS : Ctx V → RT V → ℕ → List (V × V)
  | [], _, _ => []
  | (w, R₁, R₂) :: X, c, n =>
    rerootS B c.root w c.kids (upl X ++ (R₁ ++ R₂)) n ++ upS X (node w (R₁ ++ c :: R₂)) n

variable {B}

/-- The root of the packing moves upwards, with the lists of slides. -/
theorem up_spec : ∀ (X : Ctx V) (c : RT V), Good (plug X c) → Dec (plug X c) →
    ∀ (S : Finset V) (n : ℕ), NR B (foc X c) S → n = cnt S (foc X c) → Kan B (foc X c) n S →
    ∃ S', Q B (plug X c) (upS B X c n) (2 * (size (plug X c) - size c) * (size (plug X c) + 1)) S S' ∧
      Kan B (plug X c) n S' := by
  intro X
  induction X with
  | nil =>
    rintro ⟨v, M⟩ _ _ S n hN _ hk
    exact ⟨S, Q.nil hN.1 (Eqv.refl _ _), hk⟩
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    rintro ⟨v, M⟩ hg hd S n hN hn hk
    set p := node w (R₁ ++ node v M :: R₂) with hp
    have hs := same_foc (B := B) ((w, R₁, R₂) :: X) (node v M) hg
    have hgf : Good (node v (node w (upl X ++ (R₁ ++ R₂)) :: M)) := hs.good hg
    obtain ⟨hdc, hup⟩ := dec_plug ((w, R₁, R₂) :: X) (node v M) hd
    have hdX := dec_plug X p hd
    have hvw : v < w := hup (node w (upl X ++ (R₁ ++ R₂))) (by simp [upl])
    have hupX : ∀ u ∈ upl X, v < u.root := fun u hu => hvw.trans (hdX.2 u hu)
    have hszf : size (node v (node w (upl X ++ (R₁ ++ R₂)) :: M)) = size (plug X p) := hs.size.symm
    obtain ⟨S₁, hW₁, hk₁⟩ := rerootS_spec hgf hN hn hk (D := chg B v (upl X ++ (R₁ ++ R₂)))
      (Or.inr ⟨le_rfl, fun c hc => ((dec_node.1 hdc).2 c hc).trans hvw⟩)
    have hgr := (same_flip (B := B) hgf).good hgf
    have hperm := (perm_mid X R₁ R₂ (node v M)).symm
    have hk₂ : Kan B (foc X p) n S₁ := kan_perm hgr.inj hperm hk₁
    have hsf : Same B (plug X p) (foc X p) := same_foc X p hg
    have hsb : Same B (node v (node w (upl X ++ (R₁ ++ R₂)) :: M)) (foc X p) := hs.symm.trans hsf
    have hN₁ : NR B (foc X p) S₁ := hsb.NR (hN.of_W hW₁.W)
    have hn₁ : n = cnt S₁ (foc X p) := by
      rw [← hsb.cnt, ← hW₁.cnt_eq hgf]; exact hn
    obtain ⟨S₂, hW₂, hk₃⟩ := ih p hg hd S₁ n hN₁ hn₁ hk₂
    refine ⟨S₂, ((hs.symm.Q hW₁).trans hW₂).mono ?_, hk₃⟩
    have hpl : plug ((w, R₁, R₂) :: X) (node v M) = plug X p := rfl
    rw [hszf, hpl, ← add_mul]
    refine Nat.mul_le_mul_right _ ?_
    have h1 := chg_le (B := B) (R₁ := R₁) (R₂ := R₂) hupX
    have h2 := size_le_plug X p
    have h3 : size p = 1 + ((R₁.map size).sum + (size (node v M) + (R₂.map size).sum)) := by
      rw [hp, size_node]; simp
    omega

variable (B)

/-- the part above the vertex is brought to the canonical state for the neighbour of the vertex -/
def sideS (S : Finset V) : Ctx V → List (V × V)
  | [] => []
  | (w, R₁, R₂) :: X => rev (upS B X (node w (R₁ ++ R₂)) (cnt S (plug X (node w (R₁ ++ R₂)))))

/-- the slides of one thawing step -/
def thawS (S : Finset V) (X : Ctx V) (r : V) (M : List (RT V)) : List (V × V) :=
  sideS B S X ++ normS B r (upl X ++ M)
      ((upl X ++ M).map fun c => cnt S c - need B c).sum
      ((upl X ++ M).map fun c => cnt S c - need B c).sum (fun c => cnt S c - need B c) ++
    upS B X (node r M) (cnt S (plug X (node r M)))

variable {B}

/-- One thawing step brings the merged component to its canonical state. -/
theorem thawS_spec {X : Ctx V} {r : V} {M : List (RT V)} (hg : Good (plug X (node r M)))
    (hd : Dec (plug X (node r M))) {S R : Finset V}
    (hcnt : ∀ d ∈ ups X ++ M, cnt R d = cnt S d) (hcD : cnt R (plug X (node r M)) = cnt S (plug X (node r M)))
    (hr : r ∈ R) (hN : ∀ d ∈ ups X ++ M, NR B d R) (hk : ∀ d ∈ ups X ++ M, Kan B d (cnt S d) R)
    (hND : NR B (plug X (node r M)) R) :
    ∃ R', Q B (plug X (node r M)) (thawS B S X r M) (9 * size (plug X (node r M)) ^ 2) R R' ∧
      Kan B (plug X (node r M)) (cnt S (plug X (node r M))) R' := by
  have hs := same_foc (B := B) X (node r M) hg
  have hg' : Good (node r (upl X ++ M)) := hs.good hg
  have hNf : NR B (node r (upl X ++ M)) R := hs.NR hND
  have hMk : ∀ c ∈ M, Kan B c (cnt S c) R := fun c hc => hk c (by simp [hc])
  -- the upper side
  obtain ⟨R₁, hQ₁, hr₁, hk₁⟩ : ∃ R₁, Q B (node r (upl X ++ M)) (sideS B S X)
      (2 * size (plug X (node r M)) * (size (plug X (node r M)) + 1)) R R₁ ∧ r ∈ R₁ ∧
      ∀ c ∈ upl X ++ M, Kan B c (cnt S c) R₁ := by
    cases X with
    | nil => exact ⟨R, Q.nil hNf.1 (Eqv.refl _ _), hr, fun c hc => hMk c (by simpa [upl] using hc)⟩
    | cons e X =>
      obtain ⟨w, A₁, A₂⟩ := e
      have hgU : Good (plug X (node w (A₁ ++ A₂))) := good_remove hg
      have hdU : Dec (plug X (node w (A₁ ++ A₂))) := by
        have hdp := dec_node.1 (dec_plug X _ hd).1
        refine dec_plug_congr X _ _ hd (Dec.mk (fun x hx => hdp.1 x ?_)
          fun x hx => hdp.2 x ?_) rfl
        · rcases List.mem_append.1 hx with h | h <;> simp [h]
        · rcases List.mem_append.1 hx with h | h <;> simp [h]
      have hUm : plug X (node w (A₁ ++ A₂)) ∈ ups ((w, A₁, A₂) :: X) ++ M := by simp [ups]
      have hNU := hN _ hUm
      have hkU := hk _ hUm
      have hcU := hcnt _ hUm
      have hsU := same_foc (B := B) X (node w (A₁ ++ A₂)) hgU
      obtain ⟨S₁, hW, hkf⟩ := moveDown' X (node w (A₁ ++ A₂)) hgU hdU R _ hNU hcU.symm hkU
      have hNf₁ := hsU.NR (hNU.of_W hW)
      obtain ⟨S₂, hQ, hk2⟩ := up_spec X (node w (A₁ ++ A₂)) hgU hdU S₁ _ hNf₁
        (by rw [← hcU, ← hsU.cnt, ← hW.cnt_eq hgU]) hkf
      have hQ' : Q B (plug X (node w (A₁ ++ A₂))) (sideS B S ((w, A₁, A₂) :: X)) _ R S₁ :=
        (hQ.congr_right (hk2.unique hkU)).symm
      have hcm : foc X (node w (A₁ ++ A₂)) ∈ upl ((w, A₁, A₂) :: X) ++ M := by
        simp [upl, foc]
      have hlift := (hsU.Q hQ').lift hg' hcm R (Eqv.refl _ _) hr (ok_node.1 hNf.1).1
      refine ⟨_, hlift.mono ?_, (mem_patch_of_notMem (hg'.notMem hcm)).2 hr, ?_⟩
      · have h1 : size (plug X (node w (A₁ ++ A₂))) ≤ size (plug ((w, A₁, A₂) :: X) (node r M)) := by
          have := size_lt_of_mem (v := r) hcm
          rw [← hsU.size] at this
          have h2 := hs.size
          change size (plug ((w, A₁, A₂) :: X) (node r M)) =
            size (node r (upl ((w, A₁, A₂) :: X) ++ M)) at h2
          omega
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans h1)) (by omega)
      · intro c hc
        by_cases e : c = foc X (node w (A₁ ++ A₂))
        · rw [e, ← hsU.cnt]
          exact hkf.congr fun x hx => (mem_patch_of_mem hx).symm
        · have hcM : c ∈ M := by
            rcases List.mem_append.1 hc with h | h
            · exact absurd (by simpa [upl, foc] using h) e
            · exact h
          refine (hMk c hcM).congr fun x hx => ?_
          rw [mem_patch_of_notMem]
          exact fun hx' => e (hg'.eq_of_mem hc hcm hx hx')
  have hcL : ∀ c ∈ upl X ++ M, cnt R c = cnt S c := by
    intro c hc
    obtain ⟨d, hd', hsd⟩ := forall₂_right (ups_same (B := B) hg) hc
    rw [← hsd.cnt, ← hsd.cnt]; exact hcnt d hd'
  have hN₁ := hNf.of_W hQ₁.W
  have hNL : ∀ c ∈ upl X ++ M, need B c ≤ cnt S c := by
    intro c hc
    obtain ⟨d, hd', hsd⟩ := forall₂_right (ups_same (B := B) hg) hc
    rw [← hcL c hc]
    exact ((hsd.NR (hN d hd')).fat (hg'.kid hc)).need_le
  have hcap : ∀ c ∈ upl X ++ M, (fun c => cnt S c - need B c) c ≤ cap B c := fun c _ => by
    have := cnt_le S c
    simp only [cap]; omega
  have hsides : Sides B (upl X ++ M) (fun c => cnt S c - need B c) R₁ := by
    intro c hc
    have := hNL c hc
    rw [show need B c + (cnt S c - need B c) = cnt S c by omega]
    exact hk₁ c hc
  have hfree := hN₁.free hg' hr₁ fun c hc => (hsides.spec hg' hcap hc).2.1
  obtain ⟨R₂, hQ₂, hk₂⟩ := normS_cnt hg' hcap hsides hr₁ hfree
    (D := ((upl X ++ M).map fun c => cnt S c - need B c).sum)
    (List.sum_le_sum fun c _ => Nat.sub_le _ _)
  have hn : cnt R₁ (node r (upl X ++ M)) = cnt S (plug X (node r M)) := by
    rw [← hQ₁.cnt_eq hg', ← hcD]; exact (hs.cnt R).symm
  rw [hn] at hk₂
  obtain ⟨R₃, hQ₃, hk₃⟩ := up_spec X (node r M) hg hd R₂ _ (hN₁.of_W hQ₂.W)
    (by rw [← hn]; exact hQ₂.cnt_eq hg') hk₂
  refine ⟨R₃, (((hs.symm.Q hQ₁).trans (hs.symm.Q hQ₂)).trans hQ₃).mono ?_, hk₃⟩
  have h1 : ((upl X ++ M).map fun c => cnt S c - need B c).sum ≤ ((upl X ++ M).map (cap B)).sum :=
    List.sum_le_sum hcap
  have h2 := cap_sum (B := B) (upl X ++ M)
  have h3 := size_node r (upl X ++ M)
  have h4 : size (plug X (node r M)) = size (node r (upl X ++ M)) := hs.size
  rw [← h4] at h3 ⊢
  have h5 : 2 * (size (plug X (node r M)) - size (node r M)) * (size (plug X (node r M)) + 1) ≤
      2 * size (plug X (node r M)) * (size (plug X (node r M)) + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  obtain ⟨q, hq⟩ : ∃ q, size (plug X (node r M)) = q + 1 := ⟨size (plug X (node r M)) - 1, by omega⟩
  rw [hq] at h3 h5 ⊢
  have h6 : ((upl X ++ M).map fun c => cnt S c - need B c).sum * (q + 1 + 1) ≤ q * (q + 1 + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

end RT

end RouteSearch
