import ConwayThrackle.EightOmegaPlace
import ConwayThrackle.EightCupTable

set_option autoImplicit false

/-!
# The flip law on the table of both cycles

At a cut `A_x` off the hub and a vertex `b_l` where the sign of `A_x` changes, the flip law
`omg_flip` (module `EightOmegaPlace`) is one (K2) instance for every A-edge `A_k` off the cut:
`(1 - Π(k-1, x)) G(A_{k-1}) + Π(k, x) G(A_k) = 0`, with the factor `1` at the two neighbours of
the cut. The whole-edge terms `G` read the orders of the A-edges along `B_{l-1}` and `B_l` and the
signs of these two edges against `A_k` (`omg_G_eq`): bits of the table of both cycles, where a hub
A-edge and a hub B-edge meet in no term. The place bit `Π(j, x)` (`omg_Pi`) is one bit for every
pair of A-edges, the same at every vertex `b_l`; it is not a bit of the table.

* `flipG`: the whole-edge terms on a table, with the independence guard `tabIndep`. `FlipEqs`:
  the flip law at every cut off the hub and every vertex `b_l`, `1 ≤ l ≤ n - 1`, with given
  place bits. `FlipTab`: some place bits meet it. `FlipTabs`: both cycles.
* `flipEqs_pattern`: every pattern with (K2) whose A-edges see the B-edges as one block meets
  `FlipEqs` on its own sign and order bits with its own place bits; `flipTabs_pattern`: both
  cycles under a block table; `hubCrossCutLaws_cupTabs_flipTabs_pattern`: together with the hub
  cross laws and the cup parity.
* `transPi`: the place bits `Π(j, x) = [j = 0]`. `flipTabs_trans`: the table with the orders
  `transO` meets the flip law of both cycles with these bits;
  `hubCrossCutLaws_cupTabs_flipTabs_trans`: with the hub cross laws and the cup parity.
* `flipEqs_hubRow_forced`: when at the vertex `b_1` the cut meets `A_8` in no term and `A_9`
  in one, every choice of place bits meeting the flip law has `Π(0, x) = 1`, and `Π(9, x) = 0`
  off the neighbour of the cut. `flipEqs_trans_forced`, `flipEqs_trans_swap_forced`: on the
  table with the orders `transO` the place bits are pinned at the hub edges for `2 ≤ x ≤ 8`.

decide sites: `flipEqs_trans`, `flipEqs_trans_swap` (the one fixed table with the orders
`transO` and the one fixed choice `transPi`, size `10`); `flipG_trans_one`,
`flipG_trans_swap_one` (values of the same table at the vertex `b_1`); residues of `ZMod 2` in
`checkS_flip_one` and `checkS_swap_flip_one`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv prv_val nxt_prv)

variable {m n : ℕ}

/-- `B_t` and `A_k` share no vertex: not both at the hub. -/
def tabIndep (m n t k : ℕ) : Bool := !decide ((k = 0 ∨ k + 1 = m) ∧ (t = 0 ∨ t + 1 = n))

/-- An A-edge off the hub shares no vertex with any B-edge. -/
theorem tabIndep_off {x : ℕ} (t : ℕ) (h1 : 1 ≤ x) (h2 : x + 2 ≤ m) : tabIndep m n t x = true := by
  unfold tabIndep
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and]
  rintro (h | h) <;> omega

/-- **The whole-edge terms of the flip law on a table.** `S a b` is the bit of the sign of `A_a`
against `B_b`, so `-bitSgn (S k t)` is the sign of `B_t` against `A_k`; `oB s a a'` is
`[A_a <_{B_s} A_a']`. At the cut `A_x` and the vertex `b_l` the terms of `A_k` against
`B_{l-1}` and `B_l`: `[A_x <_{B_{l-1}} A_k] σ_{l-1}(k) + [A_k <_{B_l} A_x] σ_l(k)`, each only
when the two edges share no vertex. -/
def flipG (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (oB : ℕ → ℕ → ℕ → Bool) (x l k : ℕ) : ℤ :=
  (if (tabIndep m n (l - 1) k && oB (l - 1) x k) = true then -bitSgn (S k (l - 1)) else 0) +
    (if (tabIndep m n l k && oB l k x) = true then -bitSgn (S k l) else 0)

/-- **The flip law on a table with place bits `Π`.** At every cut `A_x` off the hub, every vertex
`b_l`, `1 ≤ l ≤ n - 1`, where the sign of `A_x` changes, and every `A_k` off the cut:
`(1 - Π(k-1, x)) G(A_{k-1}) + Π(k, x) G(A_k) = 0`, with the factor `1` at the neighbours
`A_{x+1}` (in place of `1 - Π`) and `A_{x-1}` (in place of `Π`). -/
def FlipEqs (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (oB : ℕ → ℕ → ℕ → Bool) (Pi : ℕ → ℕ → Bool) :
    Prop :=
  ∀ x, 1 ≤ x → x + 2 ≤ m → ∀ l, 1 ≤ l → l < n → S x (l - 1) ≠ S x l →
    ∀ k, k < m → k ≠ x → k ≠ x + 1 →
      (if prvN m k = x + 1 then (1 : ℤ) else if Pi (prvN m k) x = true then 0 else 1) *
          flipG m n S oB x l (prvN m k) +
        (if k = x - 1 then (1 : ℤ) else if Pi k x = true then 1 else 0) * flipG m n S oB x l k = 0

/-- **The flip law on a table**: some place bits meet it. -/
def FlipTab (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (oB : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∃ Pi : ℕ → ℕ → Bool, FlipEqs m n S oB Pi

/-- **The flip law of both cycles on one table**: along the B-edges, and along the A-edges with the
flipped transposed sign bits. -/
def FlipTabs (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (oA oB : ℕ → ℕ → ℕ → Bool) : Prop :=
  FlipTab m n S oB ∧ FlipTab n m (fun a b => 1 + S b a) oA

/-- `flipG` reads the signs only where the two edges share no vertex, and the orders only along
the B-edges. -/
theorem flipG_congr {S S' : ℕ → ℕ → ZMod 2} {o o' : ℕ → ℕ → ℕ → Bool}
    (hS : ∀ a < m, ∀ b < n, tabIndep m n b a = true → S a b = S' a b)
    (ho : ∀ s < n, ∀ a < m, ∀ a' < m, o s a a' = o' s a a') {x l k : ℕ} (hx : x < m)
    (hl1 : 1 ≤ l) (hl : l < n) (hk : k < m) :
    flipG m n S o x l k = flipG m n S' o' x l k := by
  unfold flipG
  rw [ho (l - 1) (by omega) x hx k hk, ho l hl k hk x hx]
  congr 1
  · by_cases g : tabIndep m n (l - 1) k = true
    · rw [hS k hk (l - 1) (by omega) g]
    · simp [g]
  · by_cases g : tabIndep m n l k = true
    · rw [hS k hk l hl g]
    · simp [g]

/-- The flip law passes to a table with the same bits where it reads them. -/
theorem flipEqs_congr {S S' : ℕ → ℕ → ZMod 2} {o o' : ℕ → ℕ → ℕ → Bool} {Pi : ℕ → ℕ → Bool}
    (hS : ∀ a < m, ∀ b < n, tabIndep m n b a = true → S a b = S' a b)
    (ho : ∀ s < n, ∀ a < m, ∀ a' < m, o s a a' = o' s a a') (h : FlipEqs m n S o Pi) :
    FlipEqs m n S' o' Pi := by
  intro x hx1 hx2 l hl1 hl2 hs k hk hkx hkx1
  have hxm : x < m := by omega
  have hs' : S x (l - 1) ≠ S x l := by
    rwa [hS x hxm (l - 1) (by omega) (tabIndep_off (l - 1) hx1 hx2),
      hS x hxm l hl2 (tabIndep_off l hx1 hx2)]
  have e := h x hx1 hx2 l hl1 hl2 hs' k hk hkx hkx1
  rwa [flipG_congr hS ho hxm hl1 hl2 (prvN_lt hk), flipG_congr hS ho hxm hl1 hl2 hk] at e

section Pattern

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The place bits of a pattern on the table: `Π(j, x)` of `omg_Pi`. -/
def tabPi (P : Pattern (eight hm hn)) (j x : ℕ) : Bool :=
  if h : j < m ∧ x < m then omg_Pi P ⟨j, h.1⟩ ⟨x, h.2⟩ else false

theorem tabPi_fin (P : Pattern (eight hm hn)) (j x : Fin m) :
    tabPi P j.val x.val = omg_Pi P j x :=
  dif_pos ⟨j.isLt, x.isLt⟩

theorem tabOrdB_fin (P : Pattern (eight hm hn)) (s : Fin n) (a a' : Fin m) :
    tabOrdB P s.val a.val a'.val = P.lt (.inr s) (.inl a) (.inl a') :=
  dif_pos ⟨s.isLt, a.isLt, a'.isLt⟩

theorem tabSgn_fin (P : Pattern (eight hm hn)) (a : Fin m) (b : Fin n) :
    tabSgn P a.val b.val = sgnBit (P.sgn (.inl a) (.inr b)) :=
  dif_pos ⟨a.isLt, b.isLt⟩

/-- Two edges of the two cycles are independent exactly when `tabIndep` holds. -/
theorem tabIndep_iff (t : Fin n) (k : Fin m) :
    (eight hm hn).Indep (.inr t) (.inl k) ↔ tabIndep m n t.val k.val = true := by
  rw [indep_rl, CrossI, atHub_iff, atHub_iff]
  unfold tabIndep
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]

/-- One whole-edge term on the table: the term of `B_t` against `A_k` present when the order bit
`c` holds, which forces the two edges to share no vertex. -/
theorem flipTerm_pattern (P : Pattern (eight hm hn)) (t : Fin n) (k : Fin m) (c : Bool)
    (hc : c = true → (eight hm hn).Indep (.inr t) (.inl k)) :
    (if c = true then P.sgn (.inr t) (.inl k) else 0) =
      if (tabIndep m n t.val k.val && c) = true then -bitSgn (tabSgn P k.val t.val) else 0 := by
  cases c
  · simp
  · have i := hc rfl
    have i' : (eight hm hn).Indep (.inl k) (.inr t) := indep_comm.mp i
    rw [(tabIndep_iff t k).mp i, Bool.and_self, if_pos rfl, if_pos rfl, tabSgn_fin,
      P.sgn_anti _ _ i', bitSgn_sgnBit (P.sgn_unit _ _ i')]

/-- **The whole-edge terms of a pattern on its table**, at the cut `A_x` off the hub and the vertex
`b_l`, `l ≠ 0`. -/
theorem flipG_pattern (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (l : Fin n)
    (hl : l.val ≠ 0) (k : Fin m) :
    omg_G P (.inl x) (.inr l) (.inr (prv l)) (.inr l) (.inl k) =
      flipG m n (tabSgn P) (tabOrdB P) x.val l.val k.val := by
  have h1 : (eight hm hn).hd (.inr (prv l)) = .inr l := by
    change vB _ (nxt (prv l)) = _
    rw [nxt_prv, vB_of_ne _ hl]
  have h2 : (eight hm hn).tl (.inr l) = .inr l := by
    change vB _ l = _
    rw [vB_of_ne _ hl]
  have i1 : (eight hm hn).Indep (.inr (prv l)) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hx h.1)
  have i2 : (eight hm hn).Indep (.inr l) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hx h.1)
  have pl : l.val - 1 = (prv l).val := by
    rw [prv_val, if_neg hl]
  rw [omg_G_eq P h1 h2 i1 i2]
  unfold flipG
  rw [pl, tabOrdB_fin P (prv l) x k, tabOrdB_fin P l k x,
    ← flipTerm_pattern P (prv l) k (P.lt (.inr (prv l)) (.inl x) (.inl k))
      (fun h => (P.lt_dom _ _ _ h).2),
    ← flipTerm_pattern P l k (P.lt (.inr l) (.inl k) (.inl x)) (fun h => (P.lt_dom _ _ _ h).1)]

/-- **The flip law on the table of a pattern.** Every pattern with (K2) whose A-edges see the
B-edges as one block meets `FlipEqs` on its own sign bits, its orders along the B-edges and its own
place bits. -/
theorem flipEqs_pattern (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) : FlipEqs m n (tabSgn P) (tabOrdB P) (tabPi P) := by
  intro x hx1 hx2 l hl1 hl2 hs k hk hkx hkx1
  have hxm : x < m := by omega
  have hX : ¬ AtHub (⟨x, hxm⟩ : Fin m) := by
    rw [atHub_iff]
    change ¬ (x = 0 ∨ x + 1 = m)
    omega
  have hnx : (nxt (⟨x, hxm⟩ : Fin m)).val = x + 1 := by
    change (x + 1) % m = x + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hpx : (prv (⟨x, hxm⟩ : Fin m)).val = x - 1 := by
    rw [prv_val]
    exact if_neg (show ¬ x = 0 by omega)
  have hl0 : (⟨l, hl2⟩ : Fin n).val ≠ 0 := by
    change l ≠ 0
    omega
  have pk : (prv (⟨k, hk⟩ : Fin m)).val = prvN m k := prv_val _
  have hl' : l - 1 < n := by omega
  have pl : prv (⟨l, hl2⟩ : Fin n) = ⟨l - 1, hl'⟩ := by
    apply Fin.ext
    rw [prv_val]
    exact if_neg (show ¬ l = 0 by omega)
  have hs' : P.sgn (.inr (prv ⟨l, hl2⟩)) (.inl ⟨x, hxm⟩) ≠
      P.sgn (.inr ⟨l, hl2⟩) (.inl ⟨x, hxm⟩) := by
    intro h
    apply hs
    have i1 : (eight hm hn).Indep (.inl ⟨x, hxm⟩) (.inr ⟨l - 1, hl'⟩) :=
      (indep_lr _ _).mpr (fun c => hX c.1)
    have i2 : (eight hm hn).Indep (.inl ⟨x, hxm⟩) (.inr ⟨l, hl2⟩) :=
      (indep_lr _ _).mpr (fun c => hX c.1)
    rw [pl, P.sgn_anti _ _ i1, P.sgn_anti _ _ i2, neg_inj] at h
    have s1 : tabSgn P x (l - 1) = sgnBit (P.sgn (.inl ⟨x, hxm⟩) (.inr ⟨l - 1, hl'⟩)) :=
      dif_pos ⟨hxm, hl'⟩
    have s2 : tabSgn P x l = sgnBit (P.sgn (.inl ⟨x, hxm⟩) (.inr ⟨l, hl2⟩)) :=
      dif_pos ⟨hxm, hl2⟩
    rw [s1, s2, h]
  have e := omg_flip hm hn P hK hB ⟨x, hxm⟩ (by change x ≠ 0; omega) (by rw [hnx]; omega)
    ⟨l, hl2⟩ hl0 ⟨k, hk⟩ (fun h => hkx (congrArg Fin.val h))
    (fun h => hkx1 (by rw [← hnx]; exact congrArg Fin.val h)) hs'
  rw [flipG_pattern P _ hX _ hl0, flipG_pattern P _ hX _ hl0,
    ← tabPi_fin P (prv ⟨k, hk⟩) ⟨x, hxm⟩, ← tabPi_fin P ⟨k, hk⟩ ⟨x, hxm⟩, pk] at e
  have c1 : (prv (⟨k, hk⟩ : Fin m) = nxt ⟨x, hxm⟩) ↔ prvN m k = x + 1 := by
    rw [Fin.ext_iff, pk, hnx]
  have c2 : ((⟨k, hk⟩ : Fin m) = prv ⟨x, hxm⟩) ↔ k = x - 1 := by
    rw [Fin.ext_iff, hpx]
  by_cases a1 : prvN m k = x + 1 <;> by_cases a2 : k = x - 1
  · rw [if_pos (c1.mpr a1), if_pos (c2.mpr a2)] at e
    rw [if_pos a1, if_pos a2]
    exact e
  · rw [if_pos (c1.mpr a1), if_neg (fun h => a2 (c2.mp h))] at e
    rw [if_pos a1, if_neg a2]
    exact e
  · rw [if_neg (fun h => a1 (c1.mp h)), if_pos (c2.mpr a2)] at e
    rw [if_neg a1, if_pos a2]
    exact e
  · rw [if_neg (fun h => a1 (c1.mp h)), if_neg (fun h => a2 (c2.mp h))] at e
    rw [if_neg a1, if_neg a2]
    exact e

/-- **The flip law along the B-edges on the table of a pattern** with (K2) and the block law along
the A-edges: some place bits meet it. -/
theorem flipTab_pattern (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) : FlipTab m n (tabSgn P) (tabOrdB P) :=
  ⟨tabPi P, flipEqs_pattern P hK hB⟩

/-- The sign bit of an edge of the second cycle against an edge of the first, seen from the other
cycle, wherever the two edges share no vertex. -/
theorem tabSgn_swapPat_indep (P : Pattern (eight hm hn)) (a b : ℕ) (ha : a < n) (hb : b < m)
    (h : tabIndep n m b a = true) : tabSgn (swapPat P) a b = 1 + tabSgn P b a := by
  have i : (eight hm hn).Indep (.inl ⟨b, hb⟩) (.inr ⟨a, ha⟩) := by
    rw [indep_lr, CrossI, atHub_iff, atHub_iff]
    unfold tabIndep at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    change ¬ ((b = 0 ∨ b + 1 = m) ∧ (a = 0 ∨ a + 1 = n))
    exact fun c => h ⟨c.2, c.1⟩
  unfold tabSgn
  rw [dif_pos ⟨ha, hb⟩, dif_pos ⟨hb, ha⟩]
  change sgnBit (P.sgn (.inr ⟨a, ha⟩) (.inl ⟨b, hb⟩)) =
    1 + sgnBit (P.sgn (.inl ⟨b, hb⟩) (.inr ⟨a, ha⟩))
  rw [P.sgn_anti _ _ i, sgnBit_neg _ (P.sgn_unit _ _ i), add_comm]

/-- **The flip law along the A-edges on the table of a pattern**, with the flipped transposed sign
bits, the orders along the A-edges and the place bits of the swapped pattern. -/
theorem flipEqs_pattern_swap (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_S xfc_T) :
    FlipEqs n m (fun a b => 1 + tabSgn P b a) (tabOrdA P) (tabPi (swapPat P)) :=
  flipEqs_congr (fun a ha b hb h => tabSgn_swapPat_indep P a b ha hb h)
    (fun _ _ _ _ _ _ => rfl)
    (flipEqs_pattern (swapPat P) (condK2_swapPat P hK) (block_swapPat P hB))

/-- **The flip law of both cycles on the table of a pattern** with (K2) and a block table. -/
theorem flipTabs_pattern (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T) : FlipTabs m n (tabSgn P) (tabOrdA P) (tabOrdB P) :=
  ⟨⟨tabPi P, flipEqs_pattern P hK hB.2⟩, ⟨tabPi (swapPat P), flipEqs_pattern_swap P hK hB.1⟩⟩

/-- **The table of one pattern meets the hub cross laws, the edge cut laws, the cup parity and the
flip law of both cycles**, under (K2) and a block table. -/
theorem hubCrossCutLaws_cupTabs_flipTabs_pattern (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T) :
    ∃ (πA hA₀ hA₁ πB hB₀ hB₁ : ℕ → ZMod 2) (β₀ β₁ : ℕ → Bool),
      HubCrossCutLaws m n (tabSgn P) πA hA₀ hA₁ πB hB₀ hB₁ (tabOrdA P) (tabOrdB P) β₀ β₁ ∧
        CupTabs m n (tabSgn P) (tabOrdA P) (tabOrdB P) ∧
          FlipTabs m n (tabSgn P) (tabOrdA P) (tabOrdB P) := by
  obtain ⟨πA, hA₀, hA₁, πB, hB₀, hB₁, β₀, β₁, h, c⟩ := hubCrossCutLaws_cupTabs_pattern P hK hB
  exact ⟨πA, hA₀, hA₁, πB, hB₀, hB₁, β₀, β₁, h, c, flipTabs_pattern P hK hB⟩

end Pattern

/-! ## The exchanged check table -/

/-- The place bits `Π(j, x) = [j = 0]`: along `A_0` the other block precedes every edge, along
every other edge it follows. -/
def transPi (j _x : ℕ) : Bool := decide (j = 0)

/-- **The flip law along the B-edges on the exchanged table** with the place bits `transPi`
(decide on this one object). -/
theorem flipEqs_trans : FlipEqs 10 10 checkS transO transPi := by
  intro x hx1 hx2 l hl1 hl2 hs
  have hx : x ≤ 8 := by omega
  revert hs
  unfold flipG tabIndep transPi prvN checkS transO transPos transThreeFour checkPos bitSgn
    tablePos
  interval_cases x <;> interval_cases l <;> decide

/-- **The flip law along the A-edges on the exchanged table** with the place bits `transPi`
(decide on this one object). -/
theorem flipEqs_trans_swap : FlipEqs 10 10 (fun a b => 1 + checkS b a) transO transPi := by
  intro x hx1 hx2 l hl1 hl2 hs
  have hx : x ≤ 8 := by omega
  revert hs
  unfold flipG tabIndep transPi prvN checkS transO transPos transThreeFour checkPos bitSgn
    tablePos
  interval_cases x <;> interval_cases l <;> decide

/-- **The flip law of both cycles on the exchanged table.** -/
theorem flipTabs_trans : FlipTabs 10 10 checkS transO transO :=
  ⟨⟨transPi, flipEqs_trans⟩, ⟨transPi, flipEqs_trans_swap⟩⟩

/-- **One table of `C_10 ∨ C_10` meets the hub cross laws, the edge cut laws, the cup parity and
the flip law of both cycles.** -/
theorem hubCrossCutLaws_cupTabs_flipTabs_trans :
    HubCrossCutLaws 10 10 checkS (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) transO transO hubCheckBeta0 hubCheckBeta1 ∧
    CupTabs 10 10 checkS transO transO ∧ FlipTabs 10 10 checkS transO transO :=
  ⟨hubCrossCutLaws_trans, cupTabs_trans, flipTabs_trans⟩

/-! ## The place bits pinned at the hub row -/

/-- **The hub row pins the place bits.** At the vertex `b_1` of the cut `A_x`, `2 ≤ x ≤ 8`, where
the sign of `A_x` changes, `A_8` carries no term and `A_9` a nonzero one: every choice of place
bits meeting the flip law has `Π(0, x) = 1`, and `Π(9, x) = 0` when `A_9` is not the neighbour
`A_{x+1}`. -/
theorem flipEqs_hubRow_forced {S : ℕ → ℕ → ZMod 2} {o : ℕ → ℕ → ℕ → Bool} {Pi : ℕ → ℕ → Bool}
    (h : FlipEqs 10 10 S o Pi) {x : ℕ} (hx1 : 2 ≤ x) (hx2 : x ≤ 8) (hs : S x 0 ≠ S x 1)
    (g8 : flipG 10 10 S o x 1 8 = 0) (g9 : flipG 10 10 S o x 1 9 ≠ 0) :
    (x ≤ 7 → Pi 9 x = false) ∧ Pi 0 x = true := by
  have p9 : x ≤ 7 → Pi 9 x = false := by
    intro h7
    have e := h x (by omega) (by omega) 1 le_rfl (by norm_num) hs 9 (by norm_num) (by omega)
      (by omega)
    have p : prvN 10 9 = 8 := rfl
    rw [p, g8, mul_zero, zero_add, if_neg (show ¬ (9 = x - 1) by omega)] at e
    cases hb : Pi 9 x
    · rfl
    · rw [hb, if_pos rfl, one_mul] at e
      exact absurd e g9
  refine ⟨p9, ?_⟩
  have e := h x (by omega) (by omega) 1 le_rfl (by norm_num) hs 0 (by norm_num) (by omega)
    (by omega)
  have p : prvN 10 0 = 9 := rfl
  have f1 : (if (9 : ℕ) = x + 1 then (1 : ℤ) else if Pi 9 x = true then 0 else 1) = 1 := by
    by_cases h8 : x = 8
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), p9 (by omega)]
      rfl
  rw [p, f1, one_mul, if_neg (show ¬ (0 = x - 1) by omega)] at e
  cases hb : Pi 0 x
  · rw [hb] at e
    simp only [Bool.false_eq_true, if_false, zero_mul, add_zero] at e
    exact absurd e g9
  · rfl

/-- The sign of every A-edge changes at `b_1` on the check table. -/
theorem checkS_flip_one (x : ℕ) : checkS x 0 ≠ checkS x 1 := by
  unfold checkS
  by_cases h : (x + 0) % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
    decide
  · rw [if_neg h, if_pos (by omega)]
    decide

/-- The sign of every B-edge changes at `a_1` on the check table. -/
theorem checkS_swap_flip_one (x : ℕ) : 1 + checkS 0 x ≠ 1 + checkS 1 x := by
  unfold checkS
  by_cases h : (0 + x) % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
    decide
  · rw [if_neg h, if_pos (by omega)]
    decide

/-- The terms of `A_8` and `A_9` at `b_1` on the exchanged table (decide on this one object). -/
theorem flipG_trans_one (x : ℕ) (h1 : 2 ≤ x) (h2 : x ≤ 8) :
    flipG 10 10 checkS transO x 1 8 = 0 ∧ flipG 10 10 checkS transO x 1 9 = -1 := by
  unfold flipG tabIndep checkS transO transPos transThreeFour checkPos bitSgn tablePos
  interval_cases x <;> decide

/-- The terms of `B_8` and `B_9` at `a_1` on the exchanged table (decide on this one object). -/
theorem flipG_trans_swap_one (x : ℕ) (h1 : 2 ≤ x) (h2 : x ≤ 8) :
    flipG 10 10 (fun a b => 1 + checkS b a) transO x 1 8 = 0 ∧
      flipG 10 10 (fun a b => 1 + checkS b a) transO x 1 9 = 1 := by
  unfold flipG tabIndep checkS transO transPos transThreeFour checkPos bitSgn tablePos
  interval_cases x <;> decide

/-- **The place bits of the B-cycle are pinned on the exchanged table**: every choice meeting the
flip law along the B-edges has `Π(9, x) = 0` for `2 ≤ x ≤ 7` and `Π(0, x) = 1` for `2 ≤ x ≤ 8`. -/
theorem flipEqs_trans_forced (Pi : ℕ → ℕ → Bool) (h : FlipEqs 10 10 checkS transO Pi) :
    (∀ x, 2 ≤ x → x ≤ 7 → Pi 9 x = false) ∧ ∀ x, 2 ≤ x → x ≤ 8 → Pi 0 x = true := by
  have key : ∀ x, 2 ≤ x → x ≤ 8 → (x ≤ 7 → Pi 9 x = false) ∧ Pi 0 x = true := by
    intro x h1 h2
    have v := flipG_trans_one x h1 h2
    exact flipEqs_hubRow_forced h h1 h2 (checkS_flip_one x) v.1 (by rw [v.2]; decide)
  exact ⟨fun x h1 h2 => (key x h1 (by omega)).1 h2, fun x h1 h2 => (key x h1 h2).2⟩

/-- **The place bits of the A-cycle are pinned on the exchanged table**: every choice meeting the
flip law along the A-edges has `Π(9, x) = 0` for `2 ≤ x ≤ 7` and `Π(0, x) = 1` for `2 ≤ x ≤ 8`. -/
theorem flipEqs_trans_swap_forced (Pi : ℕ → ℕ → Bool)
    (h : FlipEqs 10 10 (fun a b => 1 + checkS b a) transO Pi) :
    (∀ x, 2 ≤ x → x ≤ 7 → Pi 9 x = false) ∧ ∀ x, 2 ≤ x → x ≤ 8 → Pi 0 x = true := by
  have key : ∀ x, 2 ≤ x → x ≤ 8 → (x ≤ 7 → Pi 9 x = false) ∧ Pi 0 x = true := by
    intro x h1 h2
    have v := flipG_trans_swap_one x h1 h2
    exact flipEqs_hubRow_forced h h1 h2 (checkS_swap_flip_one x) v.1 (by rw [v.2]; decide)
  exact ⟨fun x h1 h2 => (key x h1 (by omega)).1 h2, fun x h1 h2 => (key x h1 h2).2⟩

end ConwayThrackle.Gen.EightHub
