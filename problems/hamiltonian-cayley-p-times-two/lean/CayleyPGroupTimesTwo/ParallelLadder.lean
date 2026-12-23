import CayleyPGroupTimesTwo.CosetFactor

set_option autoImplicit false

/-!
# The return map of a coherent switch and the parallel ladder

The switched successor map of a coherent
ladder is one cycle when the first-return map on the case set is one cycle; for a parallel ladder on
a 2-factor of two cycles the return map is `i ↦ i + 3 (mod 2n)`.

* `isOneCycle_of_periodic_reach`: a map of a finite set whose orbit from `1` is periodic and
  reaches every point is one cycle (`IsOneCycle`).
* `exists_iterate_mem_of_agree`, `iterate_switch_arc`: a map `f'` that agrees with `f` off a
  set `W` follows `f` until `W`; after a switch `f' w = f v` it follows the `f`-arc from `v`.
* **`isOneCycle_of_return`** (return-map law): `f` surjective, `f'` equal to `f` off the case
  vertices `w 0, …, w (m - 1)` and `f' (w i) = f (w (i + 1))`; every point reaches a case under
  `f`; the first case after `w (i + 1)` along `f` is `w (i + c)`, `Nat.Coprime c m`. Then `f'`
  is one cycle.
* `parW`: the ladder vertices of a parallel ladder, `w (2j) = f^[α j] x`, `w (2j+1) = f^[β j] y`.
* **`isOneCycle_parallel`**: `f` with two disjoint cycles of length `k` from `x` and `y`
  covering the set, positions `α`, `β` strictly increasing with `α (j + n) = α j + k`,
  `β (j + n) = β j + k`, `n ≥ 1`, `¬ 3 ∣ n`, and the coherent switch at the `2n` ladder vertices:
  the switched map is one cycle (`c = 3`, `m = 2n`). `parW_inj`: the ladder vertices are distinct.
* **`hasHamiltonianCycle_of_parallel_ladder`**: the 2-factor `labelOfTwo` of two closed words of
  length `k` with a parallel ladder switch lifts to a Hamiltonian cycle of `mulCayley S` as soon as
  `(Π u)(Π v) · Π_i r i (ℓ (w (i + 1)))⁻¹ ≠ 1`.

The brief's form of the positions (`α` strictly increasing below `k` on `j < n`, indices mod
`n`) is the restriction of the form used here to `j < n` with `α 0 < k`; the periodic form
`α (j + n) = α j + k` is its extension `α j = α (j % n) + k (j / n)`.

Uniform in the set, the maps, `k`, `n` and the positions; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ReturnMap

variable {Q : Type}

/-- Periodic extension of a periodic sequence. -/
theorem per_mod {X : Type} (w : ℕ → X) (m : ℕ) (hw : ∀ i, w (i + m) = w i) (i : ℕ) :
    w i = w (i % m) := by
  have h : ∀ t j, w (j + m * t) = w j := by
    intro t
    induction t with
    | zero => intro j; simp
    | succ t ih => intro j; rw [Nat.mul_succ, ← add_assoc, hw, ih]
  conv_lhs => rw [← Nat.mod_add_div i m]
  exact h _ _

/-- **One cycle from a periodic orbit through `1` that reaches every point.** -/
theorem isOneCycle_of_periodic_reach [Group Q] [Fintype Q] (f : Q → Q)
    (hper : 1 ∈ Function.periodicPts f) (hreach : ∀ q, ∃ n, f^[n] 1 = q) :
    IsOneCycle f := by
  classical
  have hppos : 0 < Function.minimalPeriod f 1 := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hinj : Set.InjOn (fun i => f^[i] 1) (Set.Iio (Function.minimalPeriod f 1)) :=
    Function.iterate_injOn_Iio_minimalPeriod
  have himg : (Finset.range (Function.minimalPeriod f 1)).image (fun i => f^[i] 1) =
      Finset.univ := by
    refine Finset.eq_univ_iff_forall.2 (fun q => ?_)
    obtain ⟨n, rfl⟩ := hreach q
    exact Finset.mem_image.2 ⟨n % Function.minimalPeriod f 1,
      Finset.mem_range.2 (Nat.mod_lt _ hppos), Function.iterate_mod_minimalPeriod_eq⟩
  have hcard : Function.minimalPeriod f 1 = Fintype.card Q := by
    rw [← Finset.card_univ, ← himg, Finset.card_image_of_injOn (fun i hi j hj h =>
      hinj (Set.mem_Iio.2 (Finset.mem_range.1 hi)) (Set.mem_Iio.2 (Finset.mem_range.1 hj)) h),
      Finset.card_range]
  refine ⟨fun i j hi hj h => ?_, ?_⟩
  · rw [← hcard] at hi hj
    exact hinj (Set.mem_Iio.2 hi) (Set.mem_Iio.2 hj) h
  · rw [← hcard]
    exact Function.iterate_minimalPeriod

/-- A map that agrees with `f` off `W` reaches `W` whenever `f` does. -/
theorem exists_iterate_mem_of_agree (f f' : Q → Q) (W : Set Q)
    (hoff : ∀ q, q ∉ W → f' q = f q) (q : Q) (h : ∃ d, f^[d] q ∈ W) :
    ∃ e, f'^[e] q ∈ W := by
  classical
  have hd : f^[Nat.find h] q ∈ W := Nat.find_spec h
  have heq : ∀ i, i ≤ Nat.find h → f'^[i] q = f^[i] q := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
        hoff _ (Nat.find_min h (by omega))]
  exact ⟨Nat.find h, by rw [heq _ le_rfl]; exact hd⟩

/-- After a switch `f' w = f v`, the map `f'` follows the `f`-arc from `v` while it avoids `W`. -/
theorem iterate_switch_arc (f f' : Q → Q) (W : Set Q) (hoff : ∀ q, q ∉ W → f' q = f q)
    (w v : Q) (hwv : f' w = f v) (d : ℕ) (hd : 1 ≤ d)
    (hfree : ∀ e, 1 ≤ e → e < d → f^[e] v ∉ W) : f'^[d] w = f^[d] v := by
  have key : ∀ e, 1 ≤ e → e ≤ d → f'^[e] w = f^[e] v := by
    intro e
    induction e with
    | zero => intro h; omega
    | succ e ih =>
      intro _ hle
      rcases Nat.eq_zero_or_pos e with rfl | hpos
      · simpa using hwv
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hpos (by omega),
          hoff _ (hfree e hpos (by omega))]
  exact key d hd le_rfl

/-- **Return-map law.** `f` surjective; `f'` equals `f` off the ladder vertices
`w 0, …, w (m - 1)` (period `m`) and `f' (w i) = f (w (i + 1))`; every point reaches a case under
`f`; the first case after `w (i + 1)` along `f` is `w (i + c)` with `Nat.Coprime c m`. Then the
switched map `f'` is one cycle. -/
theorem isOneCycle_of_return [Group Q] [Fintype Q] (f f' : Q → Q) (hfs : Function.Surjective f)
    (m c : ℕ) (hm : 0 < m) (hc : Nat.Coprime c m) (w : ℕ → Q) (hwper : ∀ i, w (i + m) = w i)
    (hoff : ∀ q, (∀ i, i < m → w i ≠ q) → f' q = f q)
    (hsw : ∀ i, i < m → f' (w i) = f (w (i + 1)))
    (hreach : ∀ q, ∃ d i, i < m ∧ f^[d] q = w i)
    (hnext : ∀ i, i < m → ∃ d, 1 ≤ d ∧ f^[d] (w (i + 1)) = w (i + c) ∧
      ∀ e, 1 ≤ e → e < d → ∀ j, j < m → f^[e] (w (i + 1)) ≠ w j) :
    IsOneCycle f' := by
  classical
  set W : Set Q := {q | ∃ i, i < m ∧ w i = q} with hW
  have hoffW : ∀ q, q ∉ W → f' q = f q := fun q hq =>
    hoff q (fun i hi hwq => hq ⟨i, hi, hwq⟩)
  have hmod : ∀ i, w i = w (i % m) := per_mod w m hwper
  have hswall : ∀ i, f' (w i) = f (w (i + 1)) := by
    intro i
    rw [hmod i, hsw _ (Nat.mod_lt _ hm), hmod (i % m + 1), hmod (i + 1), Nat.add_mod (i % m),
      Nat.mod_mod, ← Nat.add_mod]
  -- `f'` is surjective, hence injective
  have hsurj : Function.Surjective f' := by
    intro q
    obtain ⟨a, rfl⟩ := hfs q
    by_cases ha : a ∈ W
    · obtain ⟨i, _, rfl⟩ := ha
      refine ⟨w (i + m - 1), ?_⟩
      rw [hswall, show i + m - 1 + 1 = i + m by omega, hwper]
    · exact ⟨a, hoffW a ha⟩
  have hinj : Function.Injective f' := Finite.injective_iff_surjective.2 hsurj
  -- reachability under `f'`
  have htrans : ∀ a b c', (∃ n, f'^[n] a = b) → (∃ n, f'^[n] b = c') → ∃ n, f'^[n] a = c' := by
    rintro a b c' ⟨n₁, rfl⟩ ⟨n₂, rfl⟩
    exact ⟨n₂ + n₁, Function.iterate_add_apply f' n₂ n₁ a⟩
  have hsymm : ∀ a b, (∃ n, f'^[n] a = b) → ∃ n, f'^[n] b = a := by
    rintro a b ⟨n, rfl⟩
    set p := Function.minimalPeriod f' a with hp
    have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts a)
    refine ⟨p * n - n, ?_⟩
    rw [← Function.iterate_add_apply, show p * n - n + n = p * n by
      have : n ≤ p * n := Nat.le_mul_of_pos_left n hpos
      omega]
    exact ((Function.isPeriodicPt_minimalPeriod f' a).mul_const n).eq
  -- one step of the return map
  have hstep : ∀ i, ∃ n, f'^[n] (w i) = w (i + c) := by
    intro i
    have hi := Nat.mod_lt i hm
    obtain ⟨d, hd1, hdw, hfree⟩ := hnext (i % m) hi
    refine ⟨d, ?_⟩
    rw [hmod i, iterate_switch_arc f f' W hoffW (w (i % m)) (w (i % m + 1)) (hsw _ hi) d hd1
      (fun e he1 hed hmem => by
        obtain ⟨j, hj, hjw⟩ := hmem
        exact hfree e he1 hed j hj hjw.symm), hdw, hmod (i % m + c), hmod (i + c),
      Nat.add_mod (i % m), Nat.mod_mod, ← Nat.add_mod]
  have hsteps : ∀ t i, ∃ n, f'^[n] (w i) = w (i + c * t) := by
    intro t
    induction t with
    | zero => intro i; exact ⟨0, by simp⟩
    | succ t ih =>
      intro i
      obtain ⟨n, hn⟩ := hstep (i + c * t)
      refine htrans _ _ _ (ih i) ⟨n, ?_⟩
      rw [hn, Nat.mul_succ, add_assoc]
  have hall : ∀ j, ∃ n, f'^[n] (w 0) = w j := by
    intro j
    rcases Nat.lt_or_ge 1 m with hm1 | hm1
    · obtain ⟨t, _, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hm1
      obtain ⟨n, hn⟩ := hsteps (t * j) 0
      refine ⟨n, ?_⟩
      rw [hn, zero_add, hmod, hmod j, ← mul_assoc, Nat.mul_mod, ht, one_mul, Nat.mod_mod]
    · have hm1' : m = 1 := by omega
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply, hmod 0, hmod j, hm1', Nat.mod_one, Nat.mod_one]
  have hrung : ∀ q, ∃ i, (∃ n, f'^[n] q = w i) := by
    intro q
    obtain ⟨d, i, hi, hd⟩ := hreach q
    obtain ⟨e, j, _, hj⟩ := exists_iterate_mem_of_agree f f' W hoffW q ⟨d, ⟨i, hi, hd.symm⟩⟩
    exact ⟨j, e, hj.symm⟩
  refine isOneCycle_of_periodic_reach f' (hinj.mem_periodicPts 1) (fun q => ?_)
  obtain ⟨i, hi⟩ := hrung 1
  obtain ⟨j, hj⟩ := hrung q
  exact htrans _ _ _ hi (htrans _ _ _ (hsymm _ _ (hall i)) (htrans _ _ _ (hall j) (hsymm _ _ hj)))

end ReturnMap

section Parallel

variable {Q : Type}

/-- The ladder vertices of a parallel ladder: `w (2j) = f^[α j] x`, `w (2j+1) = f^[β j] y`. -/
def parW (f : Q → Q) (x y : Q) (α β : ℕ → ℕ) (i : ℕ) : Q :=
  if i % 2 = 0 then f^[α (i / 2)] x else f^[β (i / 2)] y

theorem parW_even (f : Q → Q) (x y : Q) (α β : ℕ → ℕ) (j : ℕ) :
    parW f x y α β (2 * j) = f^[α j] x := by
  rw [parW, if_pos (by omega), show 2 * j / 2 = j by omega]

theorem parW_odd (f : Q → Q) (x y : Q) (α β : ℕ → ℕ) (j : ℕ) :
    parW f x y α β (2 * j + 1) = f^[β j] y := by
  rw [parW, if_neg (by omega), show (2 * j + 1) / 2 = j by omega]

theorem parW_per (f : Q → Q) (x y : Q) (k n : ℕ) (α β : ℕ → ℕ) (hx : f^[k] x = x)
    (hy : f^[k] y = y) (hαn : ∀ j, α (j + n) = α j + k) (hβn : ∀ j, β (j + n) = β j + k)
    (i : ℕ) : parW f x y α β (i + 2 * n) = parW f x y α β i := by
  have e1 : (i + 2 * n) % 2 = i % 2 := by omega
  have e2 : (i + 2 * n) / 2 = i / 2 + n := by omega
  simp only [parW, e1, e2, hαn, hβn]
  split_ifs
  · rw [Function.iterate_add_apply, hx]
  · rw [Function.iterate_add_apply, hy]

/-- Two positions of one cycle inside one period window give the same vertex only when equal. -/
theorem pos_eq_of_window (f : Q → Q) (hf : Function.Injective f) (z : Q) (k : ℕ) (γ0 s t : ℕ)
    (hinj : ∀ i j, i < k → j < k → f^[i] z = f^[j] z → i = j)
    (hs0 : γ0 ≤ s) (hs1 : s < γ0 + k) (ht0 : γ0 ≤ t) (ht1 : t < γ0 + k)
    (h : f^[s] z = f^[t] z) : s = t := by
  have e1 : f^[s] z = f^[γ0] (f^[s - γ0] z) := by
    rw [← Function.iterate_add_apply]; congr 1; omega
  have e2 : f^[t] z = f^[γ0] (f^[t - γ0] z) := by
    rw [← Function.iterate_add_apply]; congr 1; omega
  rw [e1, e2] at h
  have := hinj _ _ (by omega) (by omega) ((hf.iterate γ0) h)
  omega

/-- Vertices of two disjoint cycles of length `k` stay apart at all positions. -/
theorem ne_of_disj (f : Q → Q) (x y : Q) (k : ℕ) (hk : 0 < k) (hx : f^[k] x = x)
    (hy : f^[k] y = y) (hdisj : ∀ i j, i < k → j < k → f^[i] x ≠ f^[j] y) (i j : ℕ) :
    f^[i] x ≠ f^[j] y := by
  have hpx : Function.IsPeriodicPt f k x := hx
  have hpy : Function.IsPeriodicPt f k y := hy
  rw [← hpx.iterate_mod_apply i, ← hpy.iterate_mod_apply j]
  exact hdisj _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk)

/-- Strictly between two consecutive case positions of one cycle there is no ladder vertex of it. -/
theorem window_ne (f : Q → Q) (hf : Function.Injective f) (z : Q) (k n : ℕ) (γ : ℕ → ℕ)
    (hinj : ∀ i j, i < k → j < k → f^[i] z = f^[j] z → i = j) (hγ : StrictMono γ)
    (hγn : γ n = γ 0 + k) {t s j : ℕ} (ht : t + 1 ≤ n) (hs1 : γ t < s) (hs2 : s < γ (t + 1))
    (hj : j < n) : f^[s] z ≠ f^[γ j] z := by
  intro h
  have h0t : γ 0 ≤ γ t := hγ.monotone (Nat.zero_le t)
  have htn : γ (t + 1) ≤ γ n := hγ.monotone ht
  have h0j : γ 0 ≤ γ j := hγ.monotone (Nat.zero_le j)
  have hjn : γ j < γ n := hγ hj
  have hsj := pos_eq_of_window f hf z k (γ 0) s (γ j) hinj (by omega) (by omega) h0j (by omega) h
  rw [hsj] at hs1 hs2
  have := hγ.lt_iff_lt.1 hs1
  have := hγ.lt_iff_lt.1 hs2
  omega

/-- The arc of one cycle from a case position to the next: no ladder vertex in between. -/
theorem arc_free (f : Q → Q) (hf : Function.Injective f) (z z' : Q) (k n : ℕ)
    (hinj : ∀ i j, i < k → j < k → f^[i] z = f^[j] z → i = j)
    (hdisj : ∀ i j, f^[i] z ≠ f^[j] z') (γ δ : ℕ → ℕ) (hγ : StrictMono γ)
    (hγn : γ n = γ 0 + k) {t : ℕ} (ht : t + 1 ≤ n) (e : ℕ) (he1 : 1 ≤ e)
    (he2 : e < γ (t + 1) - γ t) (j : ℕ) (hj : j < n) :
    f^[e] (f^[γ t] z) ≠ f^[γ j] z ∧ f^[e] (f^[γ t] z) ≠ f^[δ j] z' := by
  rw [← Function.iterate_add_apply]
  exact ⟨window_ne f hf z k n γ hinj hγ hγn ht (by omega) (by omega) hj, hdisj _ _⟩

/-- **The ladder vertices of a parallel ladder are distinct.** -/
theorem parW_inj (f : Q → Q) (hf : Function.Injective f) (x y : Q) (k n : ℕ) (α β : ℕ → ℕ)
    (hinjx : ∀ i j, i < k → j < k → f^[i] x = f^[j] x → i = j)
    (hinjy : ∀ i j, i < k → j < k → f^[i] y = f^[j] y → i = j)
    (hdisj : ∀ i j, f^[i] x ≠ f^[j] y) (hα : StrictMono α) (hβ : StrictMono β)
    (hαn : α n = α 0 + k) (hβn : β n = β 0 + k) :
    ∀ i j, i < 2 * n → j < 2 * n → parW f x y α β i = parW f x y α β j → i = j := by
  have key : ∀ (z : Q) (γ : ℕ → ℕ), (∀ i j, i < k → j < k → f^[i] z = f^[j] z → i = j) →
      StrictMono γ → γ n = γ 0 + k → ∀ a b, a < n → b < n → f^[γ a] z = f^[γ b] z → a = b := by
    intro z γ hinj hγ hγn a b ha hb h
    have h0a : γ 0 ≤ γ a := hγ.monotone (Nat.zero_le a)
    have h0b : γ 0 ≤ γ b := hγ.monotone (Nat.zero_le b)
    have han : γ a < γ n := hγ ha
    have hbn : γ b < γ n := hγ hb
    exact hγ.injective (pos_eq_of_window f hf z k (γ 0) _ _ hinj h0a (by omega) h0b (by omega) h)
  intro i j hi hj h
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨b, rfl | rfl⟩
  · rw [parW_even, parW_even] at h
    have := key x α hinjx hα hαn a b (by omega) (by omega) h
    omega
  · rw [parW_even, parW_odd] at h
    exact absurd h (hdisj _ _)
  · rw [parW_odd, parW_even] at h
    exact absurd h.symm (hdisj _ _)
  · rw [parW_odd, parW_odd] at h
    have := key y β hinjy hβ hβn a b (by omega) (by omega) h
    omega

/-- A map whose two cycles of length `k` cover the set is surjective. -/
theorem surjective_of_two_cycles (f : Q → Q) (x y : Q) (k : ℕ) (hk : 0 < k) (hx : f^[k] x = x)
    (hy : f^[k] y = y) (hcover : ∀ q, (∃ i, f^[i] x = q) ∨ (∃ j, f^[j] y = q)) :
    Function.Surjective f := by
  have back : ∀ (z : Q), f^[k] z = z → ∀ i, f (f^[i + k - 1] z) = f^[i] z := by
    intro z hz i
    rw [← Function.iterate_succ_apply' f, show (i + k - 1).succ = i + k by omega,
      Function.iterate_add_apply, hz]
  intro q
  rcases hcover q with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨_, back x hx i⟩
  · exact ⟨_, back y hy i⟩

/-- **Parallel ladder.** `f` is two disjoint cycles of length `k` from `x` and `y`
covering the set; case positions `α`, `β` strictly increasing with `α (j + n) = α j + k`,
`β (j + n) = β j + k`, `n ≥ 1`, `¬ 3 ∣ n`; `f'` is the coherent switch at the `2n` ladder vertices
(`f' (x_{α j}) = f (y_{β j})`, `f' (y_{β j}) = f (x_{α (j+1)})`, `f` elsewhere). Then `f'` is one
cycle (its return map on the ladder vertices is `i ↦ i + 3` mod `2n`). -/
theorem isOneCycle_parallel [Group Q] [Fintype Q] (f f' : Q → Q) (x y : Q) (k n : ℕ)
    (α β : ℕ → ℕ) (hx : f^[k] x = x) (hy : f^[k] y = y)
    (hinjx : ∀ i j, i < k → j < k → f^[i] x = f^[j] x → i = j)
    (hinjy : ∀ i j, i < k → j < k → f^[i] y = f^[j] y → i = j)
    (hdisj : ∀ i j, i < k → j < k → f^[i] x ≠ f^[j] y)
    (hcover : ∀ q, (∃ i, f^[i] x = q) ∨ (∃ j, f^[j] y = q))
    (hn : 1 ≤ n) (h3 : ¬ 3 ∣ n) (hα : StrictMono α) (hβ : StrictMono β)
    (hαn : ∀ j, α (j + n) = α j + k) (hβn : ∀ j, β (j + n) = β j + k)
    (hoff : ∀ q, (∀ i, i < 2 * n → parW f x y α β i ≠ q) → f' q = f q)
    (hswA : ∀ j, j < n → f' (f^[α j] x) = f (f^[β j] y))
    (hswB : ∀ j, j < n → f' (f^[β j] y) = f (f^[α (j + 1)] x)) :
    IsOneCycle f' := by
  have hαn0 : α n = α 0 + k := by simpa using hαn 0
  have hβn0 : β n = β 0 + k := by simpa using hβn 0
  have hk : 0 < k := by
    have := hα (show 0 < n by omega)
    omega
  have hfs : Function.Surjective f := surjective_of_two_cycles f x y k hk hx hy hcover
  have hf : Function.Injective f := Finite.injective_iff_surjective.2 hfs
  have hdx := ne_of_disj f x y k hk hx hy hdisj
  have hdy : ∀ i j, f^[i] y ≠ f^[j] x := fun i j h => hdx j i h.symm
  have hc : Nat.Coprime 3 (2 * n) :=
    Nat.Coprime.mul_right (by norm_num) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
  -- membership in the case set, by parity
  have hnotW : ∀ (q : Q), (∀ a, a < n → q ≠ f^[α a] x) → (∀ a, a < n → q ≠ f^[β a] y) →
      ∀ j, j < 2 * n → q ≠ parW f x y α β j := by
    intro q hA hB j hj
    rcases Nat.even_or_odd' j with ⟨a, rfl | rfl⟩
    · rw [parW_even]; exact hA a (by omega)
    · rw [parW_odd]; exact hB a (by omega)
  refine isOneCycle_of_return f f' hfs (2 * n) 3 (by omega) hc (parW f x y α β)
    (parW_per f x y k n α β hx hy hαn hβn) hoff ?_ ?_ ?_
  · -- the switch at every ladder vertex
    intro i hi
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · rw [parW_even, parW_odd]; exact hswA j (by omega)
    · rw [parW_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, parW_even]
      exact hswB j (by omega)
  · -- every point reaches a case under `f`
    have hto : ∀ (z : Q), f^[k] z = z → ∀ s γ0, f^[γ0 + (k * s - s)] (f^[s] z) = f^[γ0] z := by
      intro z hz s γ0
      have hks : s ≤ k * s := Nat.le_mul_of_pos_left s hk
      rw [← Function.iterate_add_apply, show γ0 + (k * s - s) + s = γ0 + k * s by omega,
        Function.iterate_add_apply, ((show Function.IsPeriodicPt f k z from hz).mul_const s).eq]
    intro q
    rcases hcover q with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨_, 0, by omega, by rw [hto x hx s (α 0), show 0 = 2 * 0 by rfl, parW_even]⟩
    · exact ⟨_, 1, by omega, by rw [hto y hy s (β 0), show 1 = 2 * 0 + 1 by rfl, parW_odd]⟩
  · -- the first case after `w (i + 1)` is `w (i + 3)`
    intro i hi
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · -- from `y_{β j}` to `y_{β (j+1)}`
      refine ⟨β (j + 1) - β j, ?_, ?_, ?_⟩
      · have := hβ (show j < j + 1 by omega); omega
      · rw [parW_odd, show 2 * j + 3 = 2 * (j + 1) + 1 by ring, parW_odd,
          ← Function.iterate_add_apply]
        have := hβ (show j < j + 1 by omega)
        congr 1; omega
      · intro e he1 he2 jj hjj
        rw [parW_odd]
        exact hnotW _ (fun a _ h => hdy _ _ (by rw [← Function.iterate_add_apply] at h; exact h))
          (fun a ha => (arc_free f hf y x k n hinjy hdy β α hβ hβn0 (by omega) e he1 he2
            a ha).1) jj hjj
    · -- from `x_{α (j+1)}` to `x_{α (j+2)}` (indices mod `n`)
      have hw2 : parW f x y α β (2 * j + 1 + 1) = f^[α (j + 1)] x := by
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, parW_even]
      have hw4 : parW f x y α β (2 * j + 1 + 3) = f^[α (j + 2)] x := by
        rw [show 2 * j + 1 + 3 = 2 * (j + 2) by ring, parW_even]
      -- normalise the start position into the window `t + 1 ≤ n`
      obtain ⟨t, ht, hst, hst1⟩ : ∃ t, t + 1 ≤ n ∧ f^[α (j + 1)] x = f^[α t] x ∧
          f^[α (j + 2)] x = f^[α (t + 1)] x ∧ α (j + 2) - α (j + 1) = α (t + 1) - α t := by
        rcases Nat.lt_or_ge (j + 1) n with hlt | hge
        · exact ⟨j + 1, by omega, rfl, rfl, rfl⟩
        · have hj1 : j + 1 = 0 + n := by omega
          have hj2 : j + 2 = 1 + n := by omega
          refine ⟨0, hn, ?_, ?_, ?_⟩
          · rw [hj1, hαn, Function.iterate_add_apply, hx]
          · rw [hj2, hαn, Function.iterate_add_apply, hx]
          · rw [hj1, hj2, hαn, hαn]; simp only [zero_add]; omega
      refine ⟨α (j + 2) - α (j + 1), ?_, ?_, ?_⟩
      · have := hα (show j + 1 < j + 2 by omega); omega
      · rw [hw2, hw4, ← Function.iterate_add_apply]
        have := hα (show j + 1 < j + 2 by omega)
        congr 1; omega
      · intro e he1 he2 jj hjj
        rw [hw2, hst]
        rw [hst1.2] at he2
        exact hnotW _ (fun a ha => (arc_free f hf x y k n hinjx hdx α β hα hαn0 ht e he1
            he2 a ha).1)
          (fun a ha => (arc_free f hf x y k n hinjx hdx α β hα hαn0 ht e he1 he2 a ha).2)
          jj hjj

end Parallel

section Lift

variable {G Q : Type} [Group G] [Group Q]

/-- **Parallel ladder on the 2-factor of two closed words, lifted.** The 2-factor
`ℓ = labelOfTwo φ x y u v k k` of two closed words of length `k`; ladder vertices
`parW (succMap φ ℓ) x y α β` with the positions of `isOneCycle_parallel` (`n ≥ 1`, `¬ 3 ∣ n`); case
labels `r i` with `w i φ(r i) = f (w (i + 1))`; `ℓ'` = `ℓ` off the ladder vertices and `r i` at
`w i`,
labels in `S ∪ S⁻¹`. If `(Π u)(Π v) · Π_i r i (ℓ (w (i + 1)))⁻¹ ≠ 1`, then `mulCayley S` on `G`
has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_parallel_ladder [Fintype G] [Fintype Q] [DecidableEq G]
    (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (x y : Q) (u v : ℕ → G) (k : ℕ)
    (hinju : ∀ i j, i < k → j < k → wordVert φ x u i = wordVert φ x u j → i = j)
    (hinjv : ∀ i j, i < k → j < k → wordVert φ y v i = wordVert φ y v j → i = j)
    (hdisj : ∀ i j, i < k → j < k → wordVert φ x u i ≠ wordVert φ y v j)
    (hcu : φ (walkProd u k) = 1) (hcv : φ (walkProd v k) = 1)
    (hcard : k + k = Fintype.card Q)
    (n : ℕ) (hn : 1 ≤ n) (h3 : ¬ 3 ∣ n) (α β : ℕ → ℕ) (hα : StrictMono α) (hβ : StrictMono β)
    (hαn : ∀ j, α (j + n) = α j + k) (hβn : ∀ j, β (j + n) = β j + k)
    (ℓ ℓ' : Q → G) (hℓ : ℓ = labelOfTwo φ x y u v k k) (r : ℕ → G)
    (hrung : ∀ i, parW (succMap φ ℓ) x y α β i * φ (r i) =
      succMap φ ℓ (parW (succMap φ ℓ) x y α β (i + 1)))
    (hℓw : ∀ i, i < 2 * n → ℓ' (parW (succMap φ ℓ) x y α β i) = r i)
    (hℓoff : ∀ q, (∀ i, i < 2 * n → parW (succMap φ ℓ) x y α β i ≠ q) → ℓ' q = ℓ q)
    (hℓ' : ∀ q, ℓ' q ∈ S ∨ (ℓ' q)⁻¹ ∈ S)
    (hν : walkProd u k * walkProd v k *
      walkProd (fun i => r i * (ℓ (parW (succMap φ ℓ) x y α β (i + 1)))⁻¹) (2 * n) ≠ 1)
    (h3G : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  have hlu : ∀ i, i < k → ℓ (wordVert φ x u i) = u i := fun i hi => by
    rw [hℓ]; exact labelOfTwo_u φ x y u v k k hinju hi
  have hlv : ∀ j, j < k → ℓ (wordVert φ y v j) = v j := fun j hj => by
    rw [hℓ]; exact labelOfTwo_v φ x y u v k k hinjv hdisj hj
  have itu := iterate_succMap_of_label φ ℓ x u k hlu
  have itv := iterate_succMap_of_label φ ℓ y v k hlv
  set f := succMap φ ℓ with hf
  have hx : f^[k] x = x := by rw [itu k le_rfl, wordVert, hcu, mul_one]
  have hy : f^[k] y = y := by rw [itv k le_rfl, wordVert, hcv, mul_one]
  have hinjx : ∀ i j, i < k → j < k → f^[i] x = f^[j] x → i = j := fun i j hi hj h =>
    hinju i j hi hj (by rwa [itu i hi.le, itu j hj.le] at h)
  have hinjy : ∀ i j, i < k → j < k → f^[i] y = f^[j] y → i = j := fun i j hi hj h =>
    hinjv i j hi hj (by rwa [itv i hi.le, itv j hj.le] at h)
  have hdisjf : ∀ i j, i < k → j < k → f^[i] x ≠ f^[j] y := fun i j hi hj h =>
    hdisj i j hi hj (by rwa [itu i hi.le, itv j hj.le] at h)
  have hcover : ∀ q, (∃ i, f^[i] x = q) ∨ (∃ j, f^[j] y = q) := by
    intro q
    rcases cover_of_two φ x y u v k k hinju hinjv hdisj hcard q with ⟨i, hi, he⟩ | ⟨j, hj, he⟩
    · exact Or.inl ⟨i, by rw [itu i hi.le]; exact he⟩
    · exact Or.inr ⟨j, by rw [itv j hj.le]; exact he⟩
  have hk : 0 < k := by
    have h1 := hα (show 0 < n by omega)
    have h2 := hαn 0
    rw [zero_add] at h2
    omega
  have hfinj : Function.Injective f :=
    Finite.injective_iff_surjective.2 (surjective_of_two_cycles f x y k hk hx hy hcover)
  have hcyc : IsOneCycle (succMap φ ℓ') := by
    refine isOneCycle_parallel f (succMap φ ℓ') x y k n α β hx hy hinjx hinjy hdisjf hcover hn h3
      hα hβ hαn hβn (fun q hq => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · change q * φ (ℓ' q) = q * φ (ℓ q)
      rw [hℓoff q hq]
    · have h1 := hrung (2 * j)
      rw [parW_even, parW_odd] at h1
      have h2 := hℓw (2 * j) (by omega)
      rw [parW_even] at h2
      change f^[α j] x * φ (ℓ' (f^[α j] x)) = f (f^[β j] y)
      rw [h2, h1]
    · have h1 := hrung (2 * j + 1)
      rw [parW_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, parW_even] at h1
      have h2 := hℓw (2 * j + 1) (by omega)
      rw [parW_odd] at h2
      change f^[β j] y * φ (ℓ' (f^[β j] y)) = f (f^[α (j + 1)] x)
      rw [h2, h1]
  refine hasHamiltonianCycle_of_ladder_volt φ hφ hker hp S s hs ℓ ℓ' (2 * n) (parW f x y α β) r
    (parW_per f x y k n α β hx hy hαn hβn)
    (parW_inj f hfinj x y k n α β hinjx hinjy (ne_of_disj f x y k hk hx hy hdisjf) hα hβ
      (by simpa using hαn 0) (by simpa using hβn 0)) hrung hℓw hℓoff hℓ' hcyc ?_ h3G
  have hfv := factorVolt_labelOfTwo φ s hs hker x y u v k k hinju hinjv hdisj hcu hcv hcard
  rw [← hℓ] at hfv
  rw [hfv]
  exact hν

end Lift

end CayleyPGroupTimesTwo
