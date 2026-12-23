import CayleyPGroupTimesTwo.PathRung
import CayleyPGroupTimesTwo.QuotientPath

set_option autoImplicit false

/-!
# The path case over a path of arbitrary labels

`hasHamiltonianCycle_of_path_rung` (file `PathRung.lean`) walks the quotient `P / N` along even
labels. Here the path may use any labels `t j ∈ S ∪ S⁻¹`, odd or even: the representatives of the
cosets of `A = N × 1` are the prefix products `W j = walkProd t j` themselves (forward half) and
`W j z`, `z = (1, ζ)` central, in reverse order (backward half). Off the two crossing edges every
layer
value is `W j t j W (j + 1)⁻¹ = 1`, resp. `W (k + 1) z t k⁻¹ (W k z)⁻¹ = 1`; the crossing edges
carry
`(g x^(±1) g⁻¹, 1)` with `g = (W (n - 1)).1` and `(x^(±1), 1)`. A coset `A W i` and a coset
`A W k z` differ in the second coordinate when `(W i).1 N = (W k).1 N`, so only the first
coordinates of the path must run once through `P / N` (`hasHamiltonianCycle_of_path_rung_all`).

`exists_path_rung_all` combines it with `exists_path_of_quotient` for the labels `fst '' S`: for
`x ∈ N ◁ P` with `(x, ζ) ∈ S`, `S` connected, and a proper subgroup `K ⊇ N` such that
`N ≤ ⟨x, g x g⁻¹⟩` for every `g ∉ K`, the graph `mulCayley S` is Hamiltonian. Uniform in `p`, `P`,
`N`, `K`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **Path case, arbitrary labels.** Let `p` be an odd prime, `P` a finite `p`-group, `N ◁ P` with
`|P| = n |N|`, `n ≥ 2`, `x ∈ N` with `(x, ζ) ∈ S`, and `t 0, …, t (n - 2) ∈ S ∪ S⁻¹` whose prefix
products have first coordinates in pairwise distinct cosets of `N`. If `x` and `g x g⁻¹`,
`g = (walkProd t (n - 1)).1`, generate a subgroup containing `N`, then `mulCayley S` has a
Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_path_rung_all {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (N : Subgroup P) (hNn : N.Normal) (hxN : x ∈ N)
    {n : ℕ} (hn : 2 ≤ n) (hcardN : Nat.card P = n * Nat.card N) (t : ℕ → P × C2)
    (ht : ∀ j, j + 1 < n → t j ∈ S ∨ (t j)⁻¹ ∈ S)
    (hdist : ∀ i j, i < n → j < n →
      (walkProd t i).1 * ((walkProd t j).1)⁻¹ ∈ N → i = j)
    (hgen : N ≤ Subgroup.closure
      {x, (walkProd t (n - 1)).1 * x * ((walkProd t (n - 1)).1)⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have := Fintype.ofFinite P
  have hp : 2 ≤ n := hn
  set A : Subgroup (P × C2) := N.prod ⊥ with hAdef
  have hmemA : ∀ g : P × C2, g ∈ A ↔ g.1 ∈ N ∧ g.2 = 1 := by
    intro g
    rw [hAdef, Subgroup.mem_prod, Subgroup.mem_bot]
  set m := 2 * n with hmdef
  have hm0 : 0 < m := by omega
  -- cardinalities
  have hcardA : Nat.card A = Nat.card N := by
    rw [Nat.card_congr (Subgroup.prodEquiv N ⊥).toEquiv, Nat.card_prod, Subgroup.card_bot,
      mul_one]
  have hcard : Fintype.card (P × C2) = m * Nat.card A := by
    rw [hcardA, Fintype.card_prod, ← Nat.card_eq_fintype_card, hcardN]
    have h2 : Fintype.card C2 = 2 := rfl
    rw [h2, hmdef]
    ring
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    rw [hcard]
    have := Nat.card_pos (α := A)
    nlinarith
  have hAp : IsPGroup p A := by
    intro g
    obtain ⟨k, hk⟩ := hP (g : P × C2).1
    refine ⟨k, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    ext
    · simpa using hk
    · simp [((hmemA _).1 g.2).2]
  -- representatives and labels
  set z : P × C2 := ((1 : P), zeta) with hzdef
  have hz : ∀ g : P × C2, z * g = g * z := fun g => Prod.ext (by simp [hzdef]) (mul_comm _ _)
  let ρ : ℕ → ℕ := fun j => if j % m < n then j % m else 2 * n - 1 - j % m
  let R : ℕ → P × C2 := fun j =>
    if j % m < n then walkProd t (j % m) else walkProd t (2 * n - 1 - j % m) * z
  let L : ℕ → Set (P × C2) := fun j =>
    if j % m = n - 1 ∨ j % m = m - 1 then {((x, zeta) : P × C2), ((x, zeta) : P × C2)⁻¹}
    else if j % m < n then {t (j % m)}
    else {(t (2 * n - 2 - j % m))⁻¹}
  have hnext : ∀ j, (j + 1) % m = if j % m = m - 1 then 0 else j % m + 1 := by
    intro j
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)]
    split_ifs with h
    · rw [h, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by have := Nat.mod_lt j hm0; omega)
  have hRper : ∀ j, R (j + m) = R j := by
    intro j
    simp only [R, Nat.add_mod_right]
  have hR0 : R 0 = 1 := by
    simp only [R]
    rw [if_pos (by rw [Nat.zero_mod]; omega), Nat.zero_mod, walkProd_zero]
  have hR1 : ∀ j, (R j).1 = (walkProd t (ρ j)).1 := by
    intro j
    simp only [R, ρ]
    split_ifs
    · rfl
    · simp [hzdef]
  have hR2 : ∀ j, (R j).2 = (walkProd t (ρ j)).2 * (if j % m < n then 1 else zeta) := by
    intro j
    simp only [R, ρ]
    split_ifs
    · rw [mul_one]
    · simp [hzdef]
  have hRdist : ∀ i j, i < m → j < m → R i * (R j)⁻¹ ∈ A → i = j := by
    intro i j hi hj hmem
    rw [hmemA] at hmem
    obtain ⟨h1, h2⟩ := hmem
    rw [Prod.fst_mul, Prod.fst_inv, hR1, hR1] at h1
    rw [Prod.snd_mul, Prod.snd_inv, hR2, hR2] at h2
    have hρi : ρ i < n := by simp only [ρ]; split_ifs <;> omega
    have hρj : ρ j < n := by simp only [ρ]; split_ifs <;> omega
    have hρ := hdist _ _ hρi hρj h1
    rw [hρ] at h2
    have h2' := mul_left_cancel (mul_inv_eq_one.1 h2)
    simp only [ρ, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hρ h2'
    split_ifs at hρ h2' with h3 h4 h4
    · exact hρ
    · exact absurd h2'.symm zeta_ne_one
    · exact absurd h2' zeta_ne_one
    · omega
  -- the value of a step
  have hstep : ∀ j, ∀ s ∈ L j, R j * s * (R (j + 1))⁻¹ =
      if j % m = n - 1 then
        (((walkProd t (n - 1)).1 * s.1 * ((walkProd t (n - 1)).1)⁻¹, 1) : P × C2)
      else if j % m = m - 1 then ((s.1, 1) : P × C2) else 1 := by
    intro j s hs
    have hr := Nat.mod_lt j hm0
    simp only [L] at hs
    have hs2 : (j % m = n - 1 ∨ j % m = m - 1) → s.2 = zeta := by
      intro hc
      rw [if_pos hc] at hs
      rcases hs with rfl | hs
      · rfl
      · rw [Set.mem_singleton_iff] at hs
        subst hs
        simp [inv_eq_of_mul_eq_one_right zeta_mul_zeta]
    by_cases hA1 : j % m = n - 1
    · have hn : (j + 1) % m = n := by
        rw [hnext, if_neg (by omega), hA1]
        omega
      have c1 : n - 1 < n := by omega
      have c2 : ¬ n < n := lt_irrefl n
      simp only [R, hn, hA1, c1, c2, if_true, if_false]
      rw [show 2 * n - 1 - n = n - 1 by omega]
      ext
      · simp [hzdef]
      · simp only [Prod.snd_mul, Prod.snd_inv, hs2 (Or.inl hA1), hzdef]
        exact mul_inv_cancel ((walkProd t (n - 1)).2 * zeta)
    · by_cases hA2 : j % m = m - 1
      · have hn : (j + 1) % m = 0 := by
          rw [hnext, if_pos hA2]
        have c1 : ¬ m - 1 < n := by omega
        have c2 : (0 : ℕ) < n := by omega
        have c3 : ¬ m - 1 = n - 1 := by omega
        simp only [R, hn, hA2, c1, c2, c3, if_true, if_false]
        rw [show 2 * n - 1 - (m - 1) = 0 by omega]
        ext
        · simp [hzdef]
        · simp [hzdef, hs2 (Or.inr hA2), zeta_mul_zeta]
      · rw [if_neg (by tauto)] at hs
        have hn : (j + 1) % m = j % m + 1 := by
          rw [hnext, if_neg hA2]
        simp only [R, hn, hA1, hA2, if_false]
        by_cases hlow : j % m < n
        · rw [if_pos hlow, Set.mem_singleton_iff] at hs
          subst hs
          rw [if_pos hlow, if_pos (by omega), walkProd_succ, mul_inv_cancel]
        · rw [if_neg hlow, Set.mem_singleton_iff] at hs
          subst hs
          rw [if_neg hlow, if_neg (by omega)]
          have e : 2 * n - 1 - j % m = (2 * n - 1 - (j % m + 1)) + 1 := by omega
          have e' : 2 * n - 2 - j % m = 2 * n - 1 - (j % m + 1) := by omega
          rw [e, e', walkProd_succ]
          set k := 2 * n - 1 - (j % m + 1)
          have hzt := hz (t k)⁻¹
          calc walkProd t k * t k * z * (t k)⁻¹ * (walkProd t k * z)⁻¹
              = walkProd t k * t k * (z * (t k)⁻¹) * (walkProd t k * z)⁻¹ := by group
            _ = 1 := by rw [hzt]; group
  have hLA : ∀ j, ∀ s ∈ L j, R j * s * (R (j + 1))⁻¹ ∈ A := by
    intro j s hs
    rw [hstep j s hs, hmemA]
    have hsM : (j % m = n - 1 ∨ j % m = m - 1) → s.1 ∈ N := by
      intro hc
      simp only [L, if_pos hc] at hs
      rcases hs with rfl | hs
      · exact hxN
      · rw [Set.mem_singleton_iff] at hs
        subst hs
        exact N.inv_mem hxN
    split_ifs with h1 h2
    · exact ⟨hNn.conj_mem _ (hsM (Or.inl h1)) _, rfl⟩
    · exact ⟨hsM (Or.inr h2), rfl⟩
    · exact ⟨N.one_mem, rfl⟩
  have hLper : ∀ j, L (j + m) = L j := by
    intro j
    simp only [L, Nat.add_mod_right]
  have hLne : ∀ j, (L j).Nonempty := by
    intro j
    simp only [L]
    split_ifs
    · exact ⟨_, Set.mem_insert _ _⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hLS : ∀ j, ∀ s ∈ L j, s ∈ S ∨ s⁻¹ ∈ S := by
    intro j s hs
    simp only [L] at hs
    split_ifs at hs
    · rcases hs with rfl | hs
      · exact Or.inl hx
      · rw [Set.mem_singleton_iff] at hs
        subst hs
        right
        rwa [inv_inv]
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact ht _ (by omega)
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      have h := ht (2 * n - 2 - j % m) (by omega)
      rw [inv_inv]
      exact h.symm
  -- the layered digraph and its reach
  set T := layerSets A R L with hTdef
  have hTper : ∀ j, T (j + m) = T j := by
    intro j
    ext a
    simp only [hTdef, layerSets, Set.mem_ofPred_eq, hLper,
      show j + m + 1 = (j + 1) + m by ring, hRper]
  have hTne : ∀ j, (T j).Nonempty := by
    intro j
    obtain ⟨s, hs⟩ := hLne j
    exact ⟨⟨_, hLA j s hs⟩, s, hs, rfl⟩
  set K := reachSubgroup T m hTper hTne with hKdef
  have hrung : ∀ j, (j % m = n - 1 ∨ j % m = m - 1) →
      ((x, zeta) : P × C2) ∈ L j ∧ ((x, zeta) : P × C2)⁻¹ ∈ L j := by
    intro j hc
    simp only [L, if_pos hc]
    exact ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl⟩
  have hmm1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
  have hpm1 : (n - 1) % m = n - 1 := Nat.mod_eq_of_lt (by omega)
  have hne1 : ¬ (m - 1 = n - 1) := by omega
  let g₀ : A := ⟨(x, 1), (hmemA _).2 ⟨hxN, rfl⟩⟩
  let c₁ : A := ⟨((walkProd t (n - 1)).1 * x * ((walkProd t (n - 1)).1)⁻¹, 1),
    (hmemA _).2 ⟨hNn.conj_mem _ hxN _, rfl⟩⟩
  have ht₁ : g₀ ∈ T (m - 1) := by
    refine ⟨(x, zeta), (hrung _ (Or.inr hmm1)).1, ?_⟩
    rw [hstep _ _ (hrung _ (Or.inr hmm1)).1, hmm1, if_neg hne1, if_pos rfl]
  have ht₂ : g₀⁻¹ ∈ T (m - 1) := by
    refine ⟨((x, zeta) : P × C2)⁻¹, (hrung _ (Or.inr hmm1)).2, ?_⟩
    rw [hstep _ _ (hrung _ (Or.inr hmm1)).2, hmm1, if_neg hne1, if_pos rfl]
    ext <;> simp [g₀]
  have hc₁ : c₁ ∈ T (n - 1) := by
    refine ⟨(x, zeta), (hrung _ (Or.inl hpm1)).1, ?_⟩
    rw [hstep _ _ (hrung _ (Or.inl hpm1)).1, hpm1, if_pos rfl]
  have hone : ∀ j, ¬ (j % m = n - 1) → ¬ (j % m = m - 1) → (1 : A) ∈ T j := by
    intro j h1 h2
    obtain ⟨s, hs⟩ := hLne j
    refine ⟨s, hs, ?_⟩
    rw [hstep j s hs, if_neg h1, if_neg h2]
    rfl
  have hsq : g₀ * g₀ ∈ K := by
    have h := mem_reachSubgroup_of_two_choices hm0 hTper hTne ht₁ ht₂
    rwa [inv_inv] at h
  have hodd : Odd (orderOf g₀) := odd_orderOf_of_isPGroup Fact.out hp2 hAp g₀
  have hg₀ : g₀ ∈ K := by
    obtain ⟨q, hq⟩ := hodd
    have h : (g₀ * g₀) ^ (q + 1) = g₀ := by
      rw [← pow_two, ← pow_mul, show 2 * (q + 1) = orderOf g₀ + 1 by omega, pow_succ,
        pow_orderOf_eq_one, one_mul]
    have h' := Subgroup.pow_mem _ hsq (q + 1)
    rwa [h] at h'
  -- one trip through the two crossing edges
  let wt : ℕ → A := fun j => if j % m = n - 1 then c₁ else if j % m = m - 1 then g₀ else 1
  have hTmod : ∀ j, T j = T (j % m) := by
    intro j
    have h := periodic_add_mul T m hTper (j % m) (j / m)
    rw [Nat.mod_add_div' j m] at h
    exact h
  have hwt : ∀ j, wt j ∈ T j := by
    intro j
    simp only [wt]
    split_ifs with h1 h2
    · rw [hTmod j, h1]
      exact hc₁
    · rw [hTmod j, h2]
      exact ht₁
    · exact hone j h1 h2
  have hprod : ∀ k, k ≤ m →
      walkProd wt k = (if n ≤ k then c₁ else 1) * (if k = m then g₀ else 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [walkProd_zero, if_neg (show ¬ (n ≤ 0) by omega), if_neg (show ¬ (0 = m) by omega),
        mul_one]
    | succ k ih =>
      intro hn
      rw [walkProd_succ, ih (by omega)]
      simp only [wt, Nat.mod_eq_of_lt (show k < m by omega)]
      rw [if_neg (show ¬ (k = m) by omega), mul_one]
      by_cases h1 : k = n - 1
      · rw [if_pos h1, if_neg (show ¬ (n ≤ k) by omega), if_pos (show n ≤ k + 1 by omega),
          if_neg (show ¬ (k + 1 = m) by omega), one_mul, mul_one]
      · by_cases h2 : k = m - 1
        · rw [if_neg h1, if_pos h2, if_pos (show n ≤ k by omega), if_pos (show n ≤ k + 1 by omega),
            if_pos (show k + 1 = m by omega)]
        · rw [if_neg h1, if_neg h2, if_neg (show ¬ (k + 1 = m) by omega), mul_one, mul_one]
          by_cases h3 : n ≤ k
          · rw [if_pos h3, if_pos (show n ≤ k + 1 by omega)]
          · rw [if_neg h3, if_neg (show ¬ (n ≤ k + 1) by omega)]
  have hcg : c₁ * g₀ ∈ K := by
    refine ⟨1, wt, hwt, ?_⟩
    rw [one_mul, hprod m le_rfl, if_pos (show n ≤ m by omega), if_pos rfl]
  have hc₁K : c₁ ∈ K := by
    have h := K.mul_mem hcg (K.inv_mem hg₀)
    rwa [mul_inv_cancel_right] at h
  -- every element of `A` is reachable
  set K' : Subgroup P := (K.map A.subtype).comap (MonoidHom.inl P C2) with hK'def
  have hxK' : x ∈ K' := ⟨g₀, hg₀, rfl⟩
  have hcK' : (walkProd t (n - 1)).1 * x * ((walkProd t (n - 1)).1)⁻¹ ∈ K' := ⟨c₁, hc₁K, rfl⟩
  have hMK' : N ≤ K' := by
    refine hgen.trans ((Subgroup.closure_le _).2 ?_)
    intro z hz
    rcases hz with rfl | hz
    · exact hxK'
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hcK'
  have hreach : ∀ g, LayerReach T m g := by
    intro g
    have hg := (hmemA _).1 g.2
    obtain ⟨k, hk, hkg⟩ := hMK' hg.1
    have hk' : (k : P × C2) = g := by
      rw [show (k : P × C2) = A.subtype k from rfl, hkg]
      ext
      · rfl
      · exact hg.2.symm
    rw [← Subtype.ext hk']
    exact hk
  obtain ⟨s, hs⟩ := layer_transfer S A hAp hm0 hcard R hRper hR0 hRdist L hLper hLne hLS hLA
    hreach
  exact hasHamiltonianCycle_of_isHamWord hs h3

/-- **Path case through a quotient.** Let `p` be an odd prime, `P` a finite `p`-group, `S` a
connected label set on `P × ℤ₂`, `(x, ζ) ∈ S`, `N ◁ P` with `x ∈ N`, and `K` a proper subgroup with
`N ≤ K` such that `N ≤ ⟨x, g x g⁻¹⟩` for every `g ∉ K`. Then `mulCayley S` has a Hamiltonian
cycle (`exists_path_of_quotient` for the labels `fst '' S`, lifted to `S ∪ S⁻¹`, and
`hasHamiltonianCycle_of_path_rung_all`). -/
theorem hasHamiltonianCycle_of_rung_subgroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2))
    (hconn : (mulCayley S).Connected) (x : P) (hx : ((x, zeta) : P × C2) ∈ S)
    (N K : Subgroup P) [N.Normal] (hxN : x ∈ N) (hNK : N ≤ K) (hK : K ≠ ⊤)
    (hgen : ∀ g : P, g ∉ K → N ≤ Subgroup.closure {x, g * x * g⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  set E : Set P := Prod.fst '' S with hEdef
  have hE : Subgroup.closure E ⊔ N = ⊤ := by
    rw [(connected_iff_closure_eq_top E).1 (connected_fst S hconn), top_sup_eq]
  obtain ⟨n, hn, hcardN, y, hy, hdist, hend⟩ := exists_path_of_quotient hp2 hP N K hNK hK E hE
  have hlift : ∀ j, ∃ τ : P × C2, j + 1 < n → (τ ∈ S ∨ τ⁻¹ ∈ S) ∧ τ.1 = y j := by
    intro j
    by_cases hj : j + 1 < n
    · rcases hy j hj with h | h
      · obtain ⟨σ, hσ, hσ1⟩ := h
        exact ⟨σ, fun _ => ⟨Or.inl hσ, hσ1⟩⟩
      · obtain ⟨σ, hσ, hσ1⟩ := h
        refine ⟨σ⁻¹, fun _ => ⟨Or.inr (by rwa [inv_inv]), ?_⟩⟩
        rw [Prod.fst_inv, hσ1, inv_inv]
    · exact ⟨1, fun h => absurd h hj⟩
  choose t ht using hlift
  have hfst : ∀ i, i ≤ n - 1 → (walkProd t i).1 = walkProd y i := by
    intro i hi
    have h := map_walkProd (MonoidHom.fst P C2) t i
    rw [MonoidHom.coe_fst] at h
    rw [h]
    exact walkProd_congr (fun j hj => (ht j (by omega)).2)
  refine hasHamiltonianCycle_of_path_rung_all hp2 hP S x hx N inferInstance hxN hn hcardN t
    (fun j hj => (ht j hj).1) ?_ ?_
  · intro i j hi hj hmem
    rw [hfst i (by omega), hfst j (by omega)] at hmem
    exact hdist i j hi hj hmem
  · rw [hfst (n - 1) le_rfl]
    exact hgen _ hend

end CayleyPGroupTimesTwo
