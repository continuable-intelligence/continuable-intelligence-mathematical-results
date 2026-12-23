import CayleyPGroupTimesTwo.PrismStep

set_option autoImplicit false

/-!
# The prism step over a noncommutative quotient

`hasHamiltonianCycle_of_prism` (file `PrismStep.lean`) uses the commutativity of the quotient `Q`
only through `φ c * φ (t j) = φ (t j) * φ c`: the grid `x j * c ^ e` of the prism is then still the
image of the prism word (`prism_image_comm`), and the commutators `γ j = c⁻¹ (t j)⁻¹ c (t j)` still
lie in the central kernel. This file proves the two statements for every group `Q` under that
hypothesis; the proofs are those of `prism_image` and `hasHamiltonianCycle_of_prism` with the
commutation used at the two places where they used `mul_right_comm`.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section PrismComm

variable {G : Type} [Group G]

/-- The image of the prism word in a quotient in which `φ c` commutes with every `φ (t j)`. -/
theorem prism_image_comm {Q : Type} [Group Q] (φ : G →* Q) (t : ℕ → G) (c : G) {r k : ℕ}
    (hcomm : ∀ j, φ c * φ (t j) = φ (t j) * φ c) (hk : 1 ≤ k) : ∀ n, n ≤ 2 * k * (r + 2) →
      φ (walkProd (prismWord t c r k) n) =
        φ (walkProd t (snakeCoord r k n).1) * φ c ^ (snakeCoord r k n).2 := by
  have htot := snake_total (r := r) hk
  have hpow : ∀ j e, φ c ^ e * φ (t j) = φ (t j) * φ c ^ e := fun j e =>
    (Commute.pow_left (hcomm j) e).eq
  intro n
  induction n with
  | zero => intro _; rw [snakeCoord_p1 (by omega)]; simp
  | succ n ih =>
    intro hn
    rw [walkProd_succ, map_mul, ih (by omega), prismWord_of_lt t c (by omega)]
    rcases snake_step (r := r) hk (t := n) (by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [prismLabel_right t c h1, h1, h2, walkProd_succ, map_mul, mul_assoc, hpow,
        ← mul_assoc]
    · rw [prismLabel_left t c h1, map_inv, h1, ← h2, walkProd_succ, map_mul,
        mul_assoc (φ (walkProd t _)) (φ (t _)), ← hpow, ← mul_assoc, mul_inv_cancel_right]
    · rw [prismLabel_up t c h1 h2, h1, h2, pow_succ, mul_assoc]
    · rw [prismLabel_down t c h1 h2, map_inv, h1, h2, pow_succ, ← mul_assoc,
        mul_inv_cancel_right]

/-- **The prism step over a noncommutative quotient.** As `hasHamiltonianCycle_of_prism`, with
`Q` any group and `φ c` commuting with every `φ (t j)`. -/
theorem hasHamiltonianCycle_of_prism_comm {Q : Type} [Group Q] [Fintype G] [DecidableEq G]
    [Fintype Q] (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcardker : Nat.card φ.ker = p)
    (S : Set G) {c : G} (hc : c ∈ S) (K : Subgroup Q) {k r : ℕ} (hk : 1 ≤ k)
    (t : ℕ → G) (ht : ∀ j, t j ∈ S ∨ (t j)⁻¹ ∈ S) (htper : ∀ j, t (j + 2 * k) = t j)
    (htK : ∀ j, φ (t j) ∈ K) (hKcard : Nat.card K = 2 * k)
    (hcomm : ∀ j, φ c * φ (t j) = φ (t j) * φ c) (htclose : φ (walkProd t (2 * k)) = 1)
    (htinj : ∀ j j', j < 2 * k → j' < 2 * k → φ (walkProd t j) = φ (walkProd t j') → j = j')
    (hcK : ∀ e, 0 < e → e < r + 2 → φ c ^ e ∉ K)
    (hQcard : Fintype.card Q = 2 * k * (r + 2))
    (hnc : ∃ g : G, c * g ≠ g * c) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have htot := snake_total (r := r) hk
  have hcen : ∀ x ∈ φ.ker, ∀ g : G, g * x = x * g := fun x hx g =>
    Subgroup.mem_center_iff.1 (hker hx) g
  set γ : ℕ → G := fun m => c⁻¹ * (t m)⁻¹ * c * t m with hγdef
  have hγker : ∀ m, γ m ∈ φ.ker := by
    intro m
    rw [MonoidHom.mem_ker, hγdef]
    simp only [map_mul, map_inv]
    calc (φ c)⁻¹ * (φ (t m))⁻¹ * φ c * φ (t m)
        = (φ c)⁻¹ * ((φ (t m))⁻¹ * (φ c * φ (t m))) := by simp only [mul_assoc]
      _ = 1 := by rw [hcomm m, inv_mul_cancel_left, inv_mul_cancel]
  have hγc : ∀ m g, g * γ m = γ m * g := fun m g => hcen _ (hγker m) g
  have hct : ∀ m, c * t m = t m * c * γ m := fun m => by simp only [hγdef]; group
  have hprefK : ∀ n, φ (walkProd t n) ∈ K := by
    intro n
    rw [map_walkProd]
    exact walkProd_mem htK n
  -- the image of the cycle of `K` is periodic
  have hφper : ∀ q a, φ (walkProd t (a + 2 * k * q)) = φ (walkProd t a) := by
    intro q
    induction q with
    | zero => intro a; simp
    | succ q ih =>
      intro a
      rw [Nat.mul_succ, ← add_assoc, add_comm _ (2 * k), walkProd_add_period t (2 * k) htper,
        map_mul, htclose, one_mul, ih]
  have hφmod : ∀ n, φ (walkProd t n) = φ (walkProd t (n % (2 * k))) := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n (2 * k)]
    exact hφper _ _
  -- rotations
  have hrot : ∀ i j, φ (walkProd (fun m => t (i + m)) j) =
      (φ (walkProd t i))⁻¹ * φ (walkProd t (i + j)) := by
    intro i j
    rw [walkProd_append t (fun m => t (i + m)) t i (fun _ _ => rfl) (fun _ => rfl) j, map_mul,
      inv_mul_cancel_left]
  -- the grid `x (i + j) * c ^ e` is injective
  have hgrid : ∀ i j j' e e', j < 2 * k → j' < 2 * k → e < r + 2 → e' < r + 2 →
      φ (walkProd t (i + j)) * φ c ^ e = φ (walkProd t (i + j')) * φ c ^ e' →
        j = j' ∧ e = e' := by
    have key : ∀ i j j' e e', e' ≤ e → e < r + 2 →
        φ (walkProd t (i + j)) * φ c ^ e = φ (walkProd t (i + j')) * φ c ^ e' → e = e' := by
      intro i j j' e e' hle he h
      by_contra hne
      apply hcK (e - e') (by omega) (by omega)
      have h3 : φ (walkProd t (i + j)) * φ c ^ (e - e') * φ c ^ e' =
          φ (walkProd t (i + j')) * φ c ^ e' := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, h]
      rw [← inv_mul_cancel_left (φ (walkProd t (i + j))) (φ c ^ (e - e')), mul_right_cancel h3]
      exact K.mul_mem (K.inv_mem (hprefK _)) (hprefK _)
    intro i j j' e e' hj hj' he he' h
    have hee : e = e' := by
      rcases le_total e' e with hle | hle
      · exact key i j j' e e' hle he h
      · exact (key i j' j e' e hle he' h.symm).symm
    subst hee
    refine ⟨?_, rfl⟩
    have h1 := mul_right_cancel h
    rw [hφmod (i + j), hφmod (i + j')] at h1
    have h2 : (i + j) % (2 * k) = (i + j') % (2 * k) :=
      htinj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
    have h4 : j % (2 * k) = j' % (2 * k) := Nat.ModEq.add_left_cancel' i h2
    rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h4
  -- the voltage of the prism over the rotation `i`
  have hword : ∀ i, walkProd (prismWord (fun m => t (i + m)) c r k) (2 * k * (r + 2)) =
      walkProd (fun j => γ (i + j) ^ altE r j) (2 * k - 1) := fun i =>
    prism_prod (t := fun m => t (i + m)) (γ := fun m => γ (i + m)) (fun _ g => hγc _ g)
      (fun _ => hct _) hk
  -- some rotation has voltage `≠ 1`
  have hgood : ∃ i, walkProd (fun j => γ (i + j) ^ altE r j) (2 * k - 1) ≠ 1 := by
    by_contra hall
    push Not at hall
    let _ : CommGroup (Subgroup.center G) :=
      { (inferInstance : Group (Subgroup.center G)) with
        mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 b.2 a) }
    let γ' : ℕ → Subgroup.center G := fun m => ⟨γ m, hker (hγker m)⟩
    have hcoe : ∀ (u : ℕ → Subgroup.center G) n,
        ((walkProd u n : Subgroup.center G) : G) = walkProd (fun j => (u j : G)) n := by
      intro u n
      induction n with
      | zero => rfl
      | succ n ih => rw [walkProd_succ, walkProd_succ, ← ih]; rfl
    have hsum0 : ∀ i, walkProd (fun j => γ (i + j)) (2 * k) = 1 := by
      intro i
      have h := mul_walkProd_comm (t := fun m => t (i + m)) (γ := fun m => γ (i + m))
        (fun _ g => hγc _ g) (fun _ => hct _) (2 * k)
      have hW : walkProd (fun m => t (i + m)) (2 * k) ∈ φ.ker := by
        rw [MonoidHom.mem_ker, hrot, hφmod (i + 2 * k), hφmod i, Nat.add_mod_right,
          inv_mul_cancel]
      rw [← hcen _ hW c] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    have hexp0 : ∀ m, γ m ^ k = 1 := by
      intro m
      have hpow : (t m) ^ (2 * k) ∈ φ.ker := by
        rw [MonoidHom.mem_ker, map_pow, ← hKcard]
        have := pow_card_eq_one' (G := K) (x := ⟨φ (t m), htK m⟩)
        exact congrArg Subtype.val this
      have h1 := pow_mul_pow_comm_central (hγc m) (hct m) 1 (2 * k)
      rw [pow_one, mul_one, hcen _ hpow c] at h1
      have h2 : γ m ^ (2 * k) = 1 := mul_left_cancel (h1.symm.trans (mul_one _).symm)
      have hd1 : orderOf (γ m) ∣ p := by
        rw [← hcardker, ← Subgroup.orderOf_mk (γ m) (hγker m)]
        exact orderOf_dvd_natCard _
      rcases (Nat.dvd_prime hp).1 hd1 with h | h
      · rw [orderOf_eq_one_iff.1 h, one_pow]
      · rw [← orderOf_dvd_iff_pow_eq_one, h]
        have hd2 : p ∣ 2 * k := h ▸ orderOf_dvd_of_pow_eq_one h2
        exact (Nat.Coprime.dvd_of_dvd_mul_left
          ((Nat.coprime_primes hp Nat.prime_two).2 hp2) hd2)
    have hγ1 := alternation γ' r k hk
      (fun m => Subtype.ext (by simp only [γ', hγdef, htper]))
      (fun i => Subtype.ext (by rw [hcoe]; exact hsum0 i))
      (fun m => Subtype.ext (show (γ m) ^ k = 1 from hexp0 m))
      (fun i => Subtype.ext (by rw [hcoe]; exact hall i))
    have hγ1' : ∀ m, γ m = 1 := fun m => congrArg Subtype.val (hγ1 m)
    -- then `c` is central
    have hct1 : ∀ m, c * t m = t m * c := fun m => by rw [hct, hγ1', mul_one]
    have hcw : ∀ n, c * walkProd t n = walkProd t n * c := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [walkProd_succ, ← mul_assoc, ih, mul_assoc, hct1, mul_assoc]
    obtain ⟨g, hg⟩ := hnc
    apply hg
    let f : Fin (2 * k) × Fin (r + 2) → Q := fun x => φ (walkProd t x.1) * φ c ^ (x.2 : ℕ)
    have hfinj : Function.Injective f := fun x y hxy => by
      have h := hgrid 0 x.1 y.1 x.2 y.2 x.1.2 y.1.2 x.2.2 y.2.2 (by simpa [f] using hxy)
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    have hfsurj : Function.Surjective f := by
      refine (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, ?_⟩ |>.2
      simp [hQcard]
    obtain ⟨⟨j, e⟩, hje⟩ := hfsurj (φ g)
    set ν := (walkProd t j * c ^ (e : ℕ))⁻¹ * g with hν
    have hνker : ν ∈ φ.ker := by
      rw [MonoidHom.mem_ker, hν, map_mul, map_inv, map_mul, map_pow]
      rw [← hje]
      exact inv_mul_cancel _
    have hg' : g = walkProd t j * c ^ (e : ℕ) * ν := by rw [hν, mul_inv_cancel_left]
    obtain ⟨ν', hν'ker, hg''⟩ : ∃ ν' ∈ φ.ker, g = walkProd t j * c ^ (e : ℕ) * ν' :=
      ⟨ν, hνker, hg'⟩
    have hA : c * (walkProd t j * c ^ (e : ℕ)) = walkProd t j * c ^ (e : ℕ) * c := by
      rw [← mul_assoc, hcw, mul_assoc, ← pow_succ', pow_succ, mul_assoc]
    rw [hg'', ← mul_assoc, hA, mul_assoc, hcen _ hν'ker c, ← mul_assoc]
  obtain ⟨i, hi⟩ := hgood
  have hci : ∀ m, φ c * φ (t (i + m)) = φ (t (i + m)) * φ c := fun m => hcomm (i + m)
  have hgoodker : walkProd (fun j => γ (i + j) ^ altE r j) (2 * k - 1) ∈ φ.ker :=
    walkProd_mem (fun j => φ.ker.pow_mem (hγker _) _) _
  refine factor_group_lemma_hasHamiltonianCycle φ hφ S (prismWord (fun m => t (i + m)) c r k)
    (fun n _ => prismWord_mem S (fun j => ht _) hc r k n)
    (fun n => by rw [hQcard]; exact prismWord_periodic _ _ r k n) ?_ ?_ ?_ h3
  · intro n1 n2 hn1 hn2 h
    rw [hQcard] at hn1 hn2
    rw [prism_image_comm φ _ c hci hk n1 hn1.le, prism_image_comm φ _ c hci hk n2 hn2.le,
      hrot, hrot,
      mul_assoc, mul_assoc] at h
    obtain ⟨a1, b1⟩ := snakeCoord_lt (r := r) hk hn1
    obtain ⟨a2, b2⟩ := snakeCoord_lt (r := r) hk hn2
    obtain ⟨e1, e2⟩ := hgrid i _ _ _ _ a1 a2 b1 b2 (mul_left_cancel h)
    rw [← snakeIndex_coord (r := r) (k := k) hk hn1, ← snakeIndex_coord (r := r) (k := k) hk hn2,
      Prod.ext e1 e2]
  · rw [hQcard, prism_image_comm φ _ c hci hk _ le_rfl, snakeCoord_p4 (by omega),
      show 2 * k - 1 - (2 * k * (r + 2) - snakeT3 r k - (r + 2)) = 0 by omega]
    simp
  · rw [hQcard, hword i, hcardker]
    have hd : orderOf (walkProd (fun j => γ (i + j) ^ altE r j) (2 * k - 1)) ∣ p := by
      rw [← hcardker, ← Subgroup.orderOf_mk _ hgoodker]
      exact orderOf_dvd_natCard _
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hi
    · exact h

end PrismComm

end CayleyPGroupTimesTwo
