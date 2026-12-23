import CayleyPGroupTimesTwo.ExchangeHamSpanCovOne
import CayleyPGroupTimesTwo.RemainderLift

set_option autoImplicit false

/-!
# The voltage cochain and the exchange data of non-Hamiltonian closed walks

Setting: an extension `φ: G →* Q` with central kernel, a section `s`, and a
character `θ` of the center of `G` with values in `Multiplicative (ZMod n)`.

* **`voltCochain`**: the voltage cochain `y_c (q, x) = log θ (s q · x · s (q φ x)⁻¹)`, built from
  the section; **`sum_voltCochain`**: its value on a labelling is `log θ` of the labelling's
  voltage (the exchange data of every labelling, a 2-factor of non-Hamiltonian cycles included).
* **`flat_of_hamSpanLaw`**: the span law together with flatness of every one-cycle labelling
  makes every labelling with bijective successor map flat;
  **`not_hamSpanLaw_of_factorVolt_ne_one`**: one non-flat bijective labelling at a flat level
  refutes the span law there, with the voltage cochain as its Farkas functional.
* **`centralLift_of_jointCoverLaw`**, **`jointCoverLaw_of_hamSpanLaw`**,
  **`centralLift_of_hamSpanLaw`**: at one case of the hypotheses of `JointCOV` /
  `HamSpanCOVOne`, the span law (or at `S \ {1}`) at one admissible `N` gives `CentralLift P S`.
  **`centralLift_of_jointCov`**, **`centralLift_of_hamSpanCovOne`**: the steps `JointCOV` and
  `HamSpanCOVOne` give a central lift at every case of their hypotheses, so on the residual
  (`¬ CentralLift P S`) the span law fails at every case: it is the emptiness of the residual.

Uniform in the groups, labellings, characters and steps; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section VoltageCochain

variable {G Q : Type} [Group G] [Group Q]

/-- **The voltage cochain** `y_c (q, x) = log θ (cVolt q x)` of a section. -/
def voltCochain [Fintype Q] {n : ℕ} (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (θ : Subgroup.center G →* Multiplicative (ZMod n))
    (q : Q) (x : G) : ZMod n :=
  Multiplicative.toAdd (θ (cVolt φ s hs hker q x))

/-- The voltage cochain summed along a labelling is `log θ` of the labelling's voltage. -/
theorem sum_voltCochain [Fintype Q] {n : ℕ} (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (θ : Subgroup.center G →* Multiplicative (ZMod n)) (lab : Q → G) :
    ∑ q, voltCochain φ s hs hker θ q (lab q) =
      Multiplicative.toAdd (θ (factorVolt φ s hs hker lab)) := by
  simp only [voltCochain, factorVolt, map_prod, toAdd_prod]

/-- The span law `HamSpanLaw` and flat one-cycle labellings make every bijective labelling flat. -/
theorem flat_of_hamSpanLaw [Fintype Q] {n : ℕ} (φ : G →* Q) (S : Set G) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (θ : Subgroup.center G →* Multiplicative (ZMod n)) (hHS : HamSpanLaw n φ S)
    (hflat : ∀ lab : Q → G, (∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) → IsOneCycle (succMap φ lab) →
      θ (factorVolt φ s hs hker lab) = 1)
    (κ : Q → G) (hκS : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S) (hκb : Function.Bijective (succMap φ κ)) :
    θ (factorVolt φ s hs hker κ) = 1 := by
  obtain ⟨u, w, huw, hpot⟩ := hHS (voltCochain φ s hs hker θ) (fun lab hl hc => by
    rw [sum_voltCochain, hflat lab hl hc, toAdd_one])
  have h := sum_potential_of_bijective φ κ hκb u w huw
  have h2 : ∑ q, voltCochain φ s hs hker θ q (κ q) = 0 := by
    rw [← h]
    exact Finset.sum_congr rfl (fun q _ => hpot q (κ q) (hκS q))
  rw [sum_voltCochain] at h2
  exact Multiplicative.toAdd.injective (by rw [h2, toAdd_one])

/-- **Obstruction to the span law by the voltage cochain.** At a level where every one-cycle
labelling is flat, one non-flat bijective labelling refutes the span law. -/
theorem not_hamSpanLaw_of_factorVolt_ne_one [Fintype Q] {n : ℕ} (φ : G →* Q) (S : Set G) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (θ : Subgroup.center G →* Multiplicative (ZMod n))
    (hflat : ∀ lab : Q → G, (∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) → IsOneCycle (succMap φ lab) →
      θ (factorVolt φ s hs hker lab) = 1)
    (κ : Q → G) (hκS : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S) (hκb : Function.Bijective (succMap φ κ))
    (hne : θ (factorVolt φ s hs hker κ) ≠ 1) : ¬ HamSpanLaw n φ S :=
  fun hHS => hne (flat_of_hamSpanLaw φ S s hs hker θ hHS hflat κ hκS hκb)

end VoltageCochain

/-- **The joint cover law `JointCoverLaw` at one admissible `N` gives a central lift.** -/
theorem centralLift_of_jointCoverLaw {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Fintype P]
    [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) (N : Subgroup P)
    (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p) (hNtop : N ≠ ⊤)
    (hlaw : ∀ [N.Normal] [Fintype (P ⧸ N)] [DecidableEq (P ⧸ N)],
      JointCoverLaw p (quotMap N) S) :
    CentralLift P S := by
  classical
  have : N.Normal := normal_of_le_center_adm N hNc
  obtain ⟨hφ, hker, hcard, ℓ, hℓ, hcyc⟩ := exchangeConfig hp hP hIH S hconn N hNc hNp hNtop
  have hp' : (Nat.card (quotMap N).ker).Prime := hcard ▸ hp
  refine ⟨(P ⧸ N) × C2, inferInstance, inferInstance, quotMap N, hφ, hker, hp', ?_⟩
  set s := Function.surjInv hφ
  have hs : ∀ q, quotMap N (s q) = q := Function.surjInv_eq hφ
  by_cases hν : factorVolt (quotMap N) s hs hker ℓ = 1
  · have hJ := hlaw s hs hker ℓ hℓ hcyc hν
    rw [← hcard] at hJ
    obtain ⟨lab, hl, hc, hv⟩ := (jointCoverAt_iff (quotMap N) S s hs hker hp' ℓ hℓ hcyc).1 hJ
    exact liftWordAt_of_oneCycle _ hker S s hs lab hl hc hv
  · exact liftWordAt_of_oneCycle _ hker S s hs ℓ hℓ hcyc hν

/-- `HamSpanLaw` at `S \ {1}` at one admissible `N` gives `JointCoverLaw` there. -/
theorem jointCoverLaw_of_hamSpanLaw {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type} [Group P]
    [Fintype P] [DecidableEq P] (h3 : 3 ≤ Fintype.card (P × C2)) (S : Set (P × C2))
    (hconn : (mulCayley S).Connected) (N : Subgroup P) [N.Normal] [Fintype (P ⧸ N)]
    [DecidableEq (P ⧸ N)] (hNp : Nat.card N = p)
    (hHS : HamSpanLaw p (quotMap N) (S \ {1})) : JointCoverLaw p (quotMap N) S := by
  intro s hs hker ℓ hℓ hcyc _
  have hgen : Subgroup.closure S = ⊤ := (connected_iff_closure_eq_top S).1 hconn
  obtain ⟨t, ht, ht1⟩ : ∃ t ∈ S, t ≠ 1 := by
    by_contra hne
    have hbot : Subgroup.closure S = ⊥ := by
      rw [eq_bot_iff, Subgroup.closure_le]
      intro x hx
      by_cases hx1 : x = 1
      · rw [hx1]
        exact one_mem _
      · exact absurd ⟨x, hx, hx1⟩ hne
    rw [hbot] at hgen
    have h1 : ∀ x : P × C2, x = 1 := fun x =>
      Subgroup.mem_bot.1 (hgen ▸ Subgroup.mem_top x)
    have : Fintype.card (P × C2) ≤ 1 :=
      Fintype.card_le_one_iff.2 (fun a b => by rw [h1 a, h1 b])
    omega
  have hcard : Nat.card (quotMap N).ker = p := (card_ker_quotMap N).trans hNp
  rw [← hcard] at hHS hp hp2 ⊢
  exact jointCoverAt_of_hamSpan_sdiff (quotMap N) S s hs hker hp (hp.odd_of_ne_two hp2) hgen t ht
    ht1 ℓ hℓ hcyc (two_le_card_quot_prod N) hHS

/-- **Central lift from the span law**: `HamSpanLaw` at `S \ {1}` at one admissible `N`
gives a central lift. -/
theorem centralLift_of_hamSpanLaw {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type} [Group P]
    [Fintype P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (h3 : 3 ≤ Fintype.card (P × C2)) (S : Set (P × C2)) (hconn : (mulCayley S).Connected)
    (N : Subgroup P) (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p) (hNtop : N ≠ ⊤)
    (hHS : ∀ [N.Normal] [Fintype (P ⧸ N)] [DecidableEq (P ⧸ N)],
      HamSpanLaw p (quotMap N) (S \ {1})) :
    CentralLift P S := by
  classical
  exact centralLift_of_jointCoverLaw hp hP hIH S hconn N hNc hNp hNtop
    (jointCoverLaw_of_hamSpanLaw hp hp2 h3 S hconn N hNp hHS)

/-- **`JointCOV` gives a central lift at every case of its hypotheses.** -/
theorem centralLift_of_jointCov (h : JointCOV) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Fintype P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (h3 : 3 ≤ Fintype.card (P × C2)) (S : Set (P × C2)) (hconn : (mulCayley S).Connected)
    (hz : ((1 : P), zeta) ∉ S) (hodd : Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤)
    (hc : ∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1)
    (hD : ¬ (Nat.card (commutator P) ≤ p ^ 2 ∧ ∀ e ∈ commutator P, e ^ p = 1))
    (hC : ¬ CutSquareConfig p P S) (hT : ¬ TwoCosetPlusConfig p P S)
    (hL : ¬ ParallelLadderConfig P S) (hK : ¬ CollisionConfig p P S) :
    CentralLift P S := by
  classical
  obtain ⟨N, hNc, hNp, hNtop, hlaw⟩ := h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  exact centralLift_of_jointCoverLaw hp hP hIH S hconn N hNc hNp hNtop hlaw

/-- **`HamSpanCOVOne` gives a central lift at every case of its hypotheses.** -/
theorem centralLift_of_hamSpanCovOne (h : HamSpanCOVOne) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Fintype P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (h3 : 3 ≤ Fintype.card (P × C2)) (S : Set (P × C2)) (hconn : (mulCayley S).Connected)
    (hz : ((1 : P), zeta) ∉ S) (hodd : Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤)
    (hc : ∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1)
    (hD : ¬ (Nat.card (commutator P) ≤ p ^ 2 ∧ ∀ e ∈ commutator P, e ^ p = 1))
    (hC : ¬ CutSquareConfig p P S) (hT : ¬ TwoCosetPlusConfig p P S)
    (hL : ¬ ParallelLadderConfig P S) (hK : ¬ CollisionConfig p P S) :
    CentralLift P S := by
  classical
  exact centralLift_of_jointCov (jointCov_of_hamSpanCovOne h) hp hp2 hP hIH h3 S hconn hz hodd hc
    hD hC hT hL hK

end CayleyPGroupTimesTwo
