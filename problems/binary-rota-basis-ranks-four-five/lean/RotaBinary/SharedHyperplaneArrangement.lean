import RotaBinary.HollowArrangement

/-!
# Hollow arrangements of bases sharing a hyperplane basis

Rows `L i` of `𝔽₂ⁿ`, `n = m + 1`, each made of one basis `h` of a hyperplane `K` and one vector
`x i` outside `K`, in any order, admit a hollow arrangement. The array is the law
`M i c = φ (c - i) + i` modulo `n`, with `φ k = 2 k` for `2 k < n` and `φ k = 2 k + e - n` otherwise
(`e = 1` for even `n`, `e = 0` for odd `n`, where `M i c = 2 c - i`): its rows are permutations, its
diagonal is the identity, its columns off the diagonal hold distinct symbols, and column `c` misses
the symbol `c + δ` (`δ = n / 2` for even `n`, `0` for odd `n`). The symbol of `x` meets a column at
most once, so every column is part of one basis `h, x r`; the column missing `x` lies in `K`, the
column missing `h l` lies in a span without `h l`, and the spans meet in `0`. The vectors `x i`
play no role.

* `snoc_eq_of_ne_last`, `exists_column_basis`, `coeff_eq_zero_of_mem_span_compl`.
* **`hollowArrangement_of_array`**: any array with the four properties.
* `hollowArray` and its properties `hollowArray_injective`, `hollowArray_self`, `hollowArray_col`,
  `hollowArray_miss`, for every `n`.
* **`hollowArrangement_of_sharedHyperplane`**, and **`exists_columnNormal_of_sharedHyperplane`**:
  `R2'` on the frames with a common vector whose rows agree modulo that vector except in one
  vector.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Away from the last slot, `Fin.snoc h a` does not depend on `a`. -/
theorem snoc_eq_of_ne_last {V : Type*} {m : ℕ} (h : Fin m → V) (a b : V) {k : Fin (m + 1)}
    (hk : k ≠ Fin.last m) :
    Fin.snoc (α := fun _ => V) h a k = Fin.snoc (α := fun _ => V) h b k := by
  rw [← Fin.castSucc_castPred k hk, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- A column whose symbols off the diagonal are distinct reads one basis `h, x r`. -/
theorem exists_column_basis {V : Type*} {m : ℕ} (h : Fin m → V) (x : Fin (m + 1) → V)
    (M : Fin (m + 1) → Fin (m + 1) → Fin (m + 1)) (c : Fin (m + 1))
    (hM : ∀ i i', i ≠ c → i' ≠ c → M i c = M i' c → i = i') :
    ∃ r, ∀ s, s ≠ c →
      Fin.snoc (α := fun _ => V) h (x s) (M s c) = Fin.snoc (α := fun _ => V) h (x r) (M s c) := by
  by_cases hex : ∃ s0, s0 ≠ c ∧ M s0 c = Fin.last m
  · obtain ⟨s0, hs0c, hs0⟩ := hex
    refine ⟨s0, fun s hs => ?_⟩
    by_cases hsl : M s c = Fin.last m
    · rw [hM s s0 hs hs0c (hsl.trans hs0.symm)]
    · exact snoc_eq_of_ne_last h _ _ hsl
  · exact ⟨c, fun s hs => snoc_eq_of_ne_last h _ _ fun hsl => hex ⟨s, hs, hsl⟩⟩

section Symbols

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- An independent family has coefficient `0` at `k0` on the span of its other members. -/
theorem coeff_eq_zero_of_mem_span_compl {ι : Type*} [Fintype ι] {B : ι → V}
    (hB : LinearIndependent (ZMod 2) B) (c : ι → ZMod 2) (k0 : ι)
    (hm : ∑ k, c k • B k ∈ Submodule.span (ZMod 2) (B '' {k0}ᶜ)) : c k0 = 0 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)] at hm
  have hrest : ∑ k ∈ Finset.univ.erase k0, c k • B k ∈ Submodule.span (ZMod 2) (B '' {k0}ᶜ) :=
    Submodule.sum_mem _ fun k hk =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.ne_of_mem_erase hk, rfl⟩)
  have h1 : c k0 • B k0 ∈ Submodule.span (ZMod 2) (B '' {k0}ᶜ) := by
    have h2 := Submodule.sub_mem _ hm hrest
    rwa [add_sub_cancel_right] at h2
  by_contra hne
  have h2 := Submodule.smul_mem _ (c k0)⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
  exact hB.notMem_span_image (s := {k0}ᶜ) (fun hk => hk rfl) h2

end Symbols

/-- **Hollow arrangement from an array.** Rows made of one independent family `h` and one vector
`x i` outside its span admit a hollow arrangement as soon as an array of symbols has rows that are
permutations, the identity as diagonal, distinct symbols in each column off the diagonal, and every
symbol missed by some column off the diagonal. -/
theorem hollowArrangement_of_array {m : ℕ} (h : Fin m → Fin (m + 1) → ZMod 2)
    (hh : LinearIndependent (ZMod 2) h) (x : Fin (m + 1) → Fin (m + 1) → ZMod 2)
    (hx : ∀ i, x i ∉ Submodule.span (ZMod 2) (Set.range h))
    (L : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ZMod 2)
    (ρ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)))
    (hL : ∀ i k, L i (ρ i k) = Fin.snoc (α := fun _ => Fin (m + 1) → ZMod 2) h (x i) k)
    (M : Fin (m + 1) → Fin (m + 1) → Fin (m + 1))
    (hrow : ∀ i, Function.Injective (M i)) (hdiag : ∀ i, M i i = i)
    (hcol : ∀ c i i', i ≠ c → i' ≠ c → M i c = M i' c → i = i')
    (hmiss : ∀ s, ∃ c, ∀ i, i ≠ c → M i c ≠ s) : HollowArrangement L := by
  classical
  set S : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ZMod 2 :=
    fun r => Fin.snoc (α := fun _ => Fin (m + 1) → ZMod 2) h (x r) with hS
  have hSli : ∀ r, LinearIndependent (ZMod 2) (S r) := fun r =>
    linearIndependent_finSnoc.2 ⟨hh, hx r⟩
  let τ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) := fun i =>
    (Equiv.ofBijective (M i) (Finite.injective_iff_bijective.1 (hrow i))).trans (ρ i)
  have hτ : ∀ i c, L i (τ i c) = S i (M i c) := fun i c => hL i (M i c)
  have hcolrep : ∀ c, ∃ r, ∀ s, s ≠ c → S s (M s c) = S r (M s c) := fun c =>
    exists_column_basis h x M c (hcol c)
  refine ⟨τ, ?_, fun j => ?_, fun z hz => ?_⟩
  · have e : (fun i => L i (τ i i)) = S (Fin.last m) := funext fun i => by
      rw [hτ, hdiag]
      refine Fin.lastCases ?_ (fun l => ?_) i
      · rfl
      · simp only [hS, Fin.snoc_castSucc]
    rw [e]
    exact hSli _
  · obtain ⟨r, hr⟩ := hcolrep j
    have e : (fun s : {i // i ≠ j} => L s.1 (τ s.1 j)) =
        S r ∘ fun s : {i // i ≠ j} => M s.1 j := funext fun s => by
      rw [Function.comp_apply, hτ, hr s.1 s.2]
    rw [e]
    exact (hSli r).comp _ fun s s' hss => Subtype.ext (hcol j s.1 s'.1 s.2 s'.2 hss)
  · have hspan : ∀ j r, (∀ s, s ≠ j → S s (M s j) = S r (M s j)) → ∀ k,
        (∀ s, s ≠ j → M s j ≠ k) → z ∈ Submodule.span (ZMod 2) (S r '' {k}ᶜ) := by
      intro j r hr k hk
      refine Submodule.span_mono ?_ (hz j)
      rintro _ ⟨s, rfl⟩
      exact ⟨M s.1 j, hk s.1 s.2, by beta_reduce; rw [hτ, hr s.1 s.2]⟩
    obtain ⟨c1, hc1⟩ := hmiss (Fin.last m)
    obtain ⟨r1, hr1⟩ := hcolrep c1
    have hz1 := hspan c1 r1 hr1 (Fin.last m) hc1
    have hK : S r1 '' {Fin.last m}ᶜ ⊆ Set.range h := by
      rintro _ ⟨k, hk, rfl⟩
      have hk' : k ≠ Fin.last m := hk
      refine ⟨k.castPred hk', ?_⟩
      simp only [hS]
      conv_rhs => rw [← Fin.castSucc_castPred k hk']
      rw [Fin.snoc_castSucc]
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1
      (Submodule.span_mono hK hz1)
    have hall : ∀ l, a l = 0 := by
      intro l
      obtain ⟨c, hc⟩ := hmiss l.castSucc
      obtain ⟨r, hr⟩ := hcolrep c
      have hzl := hspan c r hr l.castSucc hc
      have hsum : ∑ k, (Fin.snoc (α := fun _ => ZMod 2) a 0 : Fin (m + 1) → ZMod 2) k • S r k =
          z := by
        rw [Fin.sum_univ_castSucc, ← ha]
        simp [hS]
      rw [← hsum] at hzl
      simpa using coeff_eq_zero_of_mem_span_compl (hSli r) _ l.castSucc hzl
    rw [← ha]
    simp [hall]

/-- The residue of `c - i` modulo `n`. -/
def hollowDiff {n : ℕ} (i c : Fin n) : ℕ :=
  if i.val ≤ c.val then c.val - i.val else c.val + n - i.val

/-- The near-orthomorphism of `ℤ / n`: `2 k` on the lower half, `2 k + e - n` on the upper half,
`e = 1 - n % 2`. -/
def hollowPhi (n k : ℕ) : ℕ :=
  if 2 * k < n then 2 * k else 2 * k + (1 - n % 2) - n

theorem hollowDiff_spec {n : ℕ} (i c : Fin n) :
    (i.val ≤ c.val ∧ hollowDiff i c = c.val - i.val) ∨
      (c.val < i.val ∧ hollowDiff i c = c.val + n - i.val) := by
  unfold hollowDiff
  split_ifs with h0
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

theorem hollowPhi_spec (n k : ℕ) :
    (2 * k < n ∧ hollowPhi n k = 2 * k) ∨
      (n ≤ 2 * k ∧ hollowPhi n k = 2 * k + (1 - n % 2) - n) := by
  unfold hollowPhi
  split_ifs with h0
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

theorem hollowPhi_diff_lt {n : ℕ} (i c : Fin n) : hollowPhi n (hollowDiff i c) < n := by
  have := i.isLt
  have := c.isLt
  rcases hollowDiff_spec i c with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
  rcases hollowPhi_spec n (hollowDiff i c) with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> omega

/-- **The array** `M i c = φ (c - i) + i` modulo `n`. -/
def hollowArray {n : ℕ} (i c : Fin n) : Fin n :=
  ⟨if hollowPhi n (hollowDiff i c) + i.val < n then hollowPhi n (hollowDiff i c) + i.val
    else hollowPhi n (hollowDiff i c) + i.val - n, by
    have := hollowPhi_diff_lt i c
    have := i.isLt
    split_ifs <;> omega⟩

theorem hollowArray_spec {n : ℕ} (i c : Fin n) :
    (hollowPhi n (hollowDiff i c) + i.val < n ∧
        (hollowArray i c).val = hollowPhi n (hollowDiff i c) + i.val) ∨
      (n ≤ hollowPhi n (hollowDiff i c) + i.val ∧
        (hollowArray i c).val = hollowPhi n (hollowDiff i c) + i.val - n) := by
  unfold hollowArray
  split_ifs with h0
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

/-- The rows of the array are permutations. -/
theorem hollowArray_injective {n : ℕ} (i : Fin n) : Function.Injective (hollowArray i) := by
  intro c c' h
  have hv := congrArg Fin.val h
  have := i.isLt
  have := c.isLt
  have := c'.isLt
  apply Fin.ext
  rcases hollowArray_spec i c with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases hollowArray_spec i c' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  rcases hollowPhi_spec n (hollowDiff i c) with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
  rcases hollowPhi_spec n (hollowDiff i c') with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
  rcases hollowDiff_spec i c with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
  rcases hollowDiff_spec i c' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega

/-- The diagonal of the array is the identity. -/
theorem hollowArray_self {n : ℕ} (i : Fin n) : hollowArray i i = i := by
  have := i.isLt
  apply Fin.ext
  rcases hollowArray_spec i i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases hollowPhi_spec n (hollowDiff i i) with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
  rcases hollowDiff_spec i i with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> omega

/-- The columns of the array off the diagonal hold distinct symbols. -/
theorem hollowArray_col {n : ℕ} (c i i' : Fin n) (hi : i ≠ c) (hi' : i' ≠ c)
    (h : hollowArray i c = hollowArray i' c) : i = i' := by
  have hv := congrArg Fin.val h
  have h1 := Fin.val_injective.ne hi
  have h2 := Fin.val_injective.ne hi'
  have := i.isLt
  have := i'.isLt
  have := c.isLt
  apply Fin.ext
  rcases hollowArray_spec i c with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases hollowArray_spec i' c with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  rcases hollowPhi_spec n (hollowDiff i c) with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
  rcases hollowPhi_spec n (hollowDiff i' c) with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
  rcases hollowDiff_spec i c with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
  rcases hollowDiff_spec i' c with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega

/-- Every symbol `s` is missed off the diagonal by the column `s - δ`, `δ = n / 2` for even `n` and
`0` for odd `n`. -/
theorem hollowArray_miss {n : ℕ} (s : Fin n) : ∃ c, ∀ i, i ≠ c → hollowArray i c ≠ s := by
  have hs := s.isLt
  have hδ : ∃ δ : ℕ, δ < n ∧ ((n % 2 = 0 ∧ δ = n / 2) ∨ (n % 2 = 1 ∧ δ = 0)) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · exact ⟨n / 2, by omega, Or.inl ⟨h0, rfl⟩⟩
    · exact ⟨0, by omega, Or.inr ⟨h0, rfl⟩⟩
  obtain ⟨δ, hδn, hδ⟩ := hδ
  refine ⟨⟨if δ ≤ s.val then s.val - δ else s.val + n - δ, by split_ifs <;> omega⟩,
    fun i hi h => ?_⟩
  set c : Fin n := ⟨if δ ≤ s.val then s.val - δ else s.val + n - δ, by split_ifs <;> omega⟩
    with hcdef
  have hcv : (δ ≤ s.val ∧ c.val = s.val - δ) ∨ (s.val < δ ∧ c.val = s.val + n - δ) := by
    rw [hcdef]
    split_ifs with h0
    · exact Or.inl ⟨h0, rfl⟩
    · exact Or.inr ⟨by omega, rfl⟩
  have hv := congrArg Fin.val h
  have h1 := Fin.val_injective.ne hi
  have := i.isLt
  have := c.isLt
  rcases hollowArray_spec i c with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases hollowPhi_spec n (hollowDiff i c) with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
  rcases hollowDiff_spec i c with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
  rcases hcv with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> omega

/-- **Rows sharing a basis of a hyperplane admit a hollow arrangement**, every `n = m + 1`: each
row `L i` is, in the order `ρ i`, an independent family `h` of `m` vectors followed by a vector
`x i` outside its span. -/
theorem hollowArrangement_of_sharedHyperplane {m : ℕ} (h : Fin m → Fin (m + 1) → ZMod 2)
    (hh : LinearIndependent (ZMod 2) h) (x : Fin (m + 1) → Fin (m + 1) → ZMod 2)
    (hx : ∀ i, x i ∉ Submodule.span (ZMod 2) (Set.range h))
    (L : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ZMod 2)
    (ρ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)))
    (hL : ∀ i k, L i (ρ i k) = Fin.snoc (α := fun _ => Fin (m + 1) → ZMod 2) h (x i) k) :
    HollowArrangement L :=
  hollowArrangement_of_array h hh x hx L ρ hL hollowArray hollowArray_injective hollowArray_self
    (fun c i i' => hollowArray_col c i i') hollowArray_miss

/-- **`R2'` on the frames whose rows agree modulo a common vector except in one vector.** Every
row of `A` holds `v` in the slot `π i (last)`; in coordinates `g` sending `v` to the last coordinate
vector, the first coordinates of the other vectors of row `i` are, in the order `ρ i`, a common
independent family `h` and one vector `x i` outside its span. -/
theorem exists_columnNormal_of_sharedHyperplane {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1 + 1) → Fin (m + 1 + 1) → ZMod 2)
    (v : Fin (m + 1 + 1) → ZMod 2) (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1 + 1)))
    (hπ : ∀ i, A i (π i (Fin.last (m + 1))) = v)
    (g : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) (ZMod 2)) (hg : g.det ≠ 0)
    (hgv : g *ᵥ v = Pi.single (Fin.last (m + 1)) 1) (h : Fin m → Fin (m + 1) → ZMod 2)
    (hh : LinearIndependent (ZMod 2) h) (x : Fin (m + 1) → Fin (m + 1) → ZMod 2)
    (hx : ∀ i, x i ∉ Submodule.span (ZMod 2) (Set.range h))
    (ρ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)))
    (hA : ∀ i k, Fin.init (g *ᵥ A i (π i (ρ i k).castSucc)) =
      Fin.snoc (α := fun _ => Fin (m + 1) → ZMod 2) h (x i) k) :
    ∃ σ : Fin (m + 1) → Equiv.Perm (Fin (m + 1 + 1)),
      LinearIndependent (ZMod 2) (columnNormal A σ) :=
  (exists_columnNormal_iff_hollowArrangement A v π hπ g hg hgv).2
    (hollowArrangement_of_sharedHyperplane h hh x hx _ ρ hA)

end RotaBinary
