import Mathlib

set_option autoImplicit false

/-!
Lemma 4 of the note: the resultant `Res(p, G)` of an integer polynomial `p` with odd
leading coefficient and `G ≡ 2 ^ w H (mod p)` is divisible by `2 ^ (w deg p)`, and it is bounded
above through a growth bound of `G` and the Mahler measure of `p`.
-/

open Polynomial

namespace OddCoeffLehmer

/-- The product formula over `ℂ` for the resultant of an integer polynomial. -/
theorem resultant_cast_eq_prod (p G : ℤ[X]) :
    ((resultant p G : ℤ) : ℂ) = ((p.leadingCoeff : ℤ) : ℂ) ^ G.natDegree *
      ((p.map (Int.castRingHom ℂ)).roots.map (G.map (Int.castRingHom ℂ)).eval).prod := by
  have hinj := (Int.castRingHom ℂ).injective_int
  have h := resultant_eq_prod_eval (p.map (Int.castRingHom ℂ)) (G.map (Int.castRingHom ℂ))
    G.natDegree (natDegree_map_le) (IsAlgClosed.splits _)
  rw [natDegree_map_eq_of_injective hinj, resultant_map_map,
    leadingCoeff_map_of_injective hinj] at h
  simpa using h

/-- Lemma 4(a): if `p` has odd leading coefficient and divides `G - 2 ^ w H`, then
`2 ^ (w deg p) ∣ Res(p, G)`. -/
theorem two_pow_dvd_resultant (p G H : ℤ[X]) (w : ℕ) (hp : Odd p.leadingCoeff)
    (hdvd : p ∣ G - C (2 ^ w) * H) : (2 : ℤ) ^ (w * p.natDegree) ∣ resultant p G := by
  set φ := Int.castRingHom ℂ
  have hinj := φ.injective_int
  have hroot : ∀ α ∈ (p.map φ).roots,
      (G.map φ).eval α = 2 ^ w * (H.map φ).eval α := by
    intro α hα
    obtain ⟨q, hq⟩ := hdvd
    have h0 : (p.map φ).eval α = 0 := (mem_roots'.mp hα).2
    have := congrArg (fun P : ℤ[X] => (P.map φ).eval α) hq
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, eval_sub, eval_mul, eval_C, h0,
      zero_mul] at this
    rw [sub_eq_zero] at this
    simpa [φ] using this
  have hcard : (p.map φ).roots.card = p.natDegree := by
    rw [← (IsAlgClosed.splits (p.map φ)).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective hinj]
  have key : ((resultant p G * p.leadingCoeff ^ H.natDegree : ℤ) : ℂ) =
      ((p.leadingCoeff ^ G.natDegree * 2 ^ (w * p.natDegree) * resultant p H : ℤ) : ℂ) := by
    push_cast
    rw [resultant_cast_eq_prod, resultant_cast_eq_prod,
      Multiset.map_congr rfl hroot, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, hcard, pow_mul]
    ring
  have key' := Int.cast_injective key
  have hcop : IsCoprime ((2 : ℤ) ^ (w * p.natDegree)) (p.leadingCoeff ^ H.natDegree) := by
    obtain ⟨k, hk⟩ := hp
    have : IsCoprime (2 : ℤ) p.leadingCoeff := ⟨-k, 1, by rw [hk]; ring⟩
    exact this.pow
  refine hcop.dvd_of_dvd_mul_right ?_
  rw [key']
  exact ⟨p.leadingCoeff ^ G.natDegree * resultant p H, by ring⟩

/-- Lemma 4(b): a growth bound `‖G(z)‖ ≤ B max(1, ‖z‖) ^ deg G` bounds the resultant by
`B ^ (deg p) M(p) ^ (deg G)`. -/
theorem norm_resultant_le (p G : ℤ[X]) (B : ℝ)
    (hG : ∀ z : ℂ, ‖(G.map (Int.castRingHom ℂ)).eval z‖ ≤ B * max 1 ‖z‖ ^ G.natDegree) :
    |((resultant p G : ℤ) : ℝ)| ≤
      B ^ p.natDegree * (p.map (Int.castRingHom ℂ)).mahlerMeasure ^ G.natDegree := by
  set φ := Int.castRingHom ℂ
  have hinj := φ.injective_int
  have hcard : (p.map φ).roots.card = p.natDegree := by
    rw [← (IsAlgClosed.splits (p.map φ)).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective hinj]
  have habs : |((resultant p G : ℤ) : ℝ)| = ‖((resultant p G : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
  have hn : ‖((p.map φ).roots.map (G.map φ).eval).prod‖ =
      ((p.map φ).roots.map fun α => ‖(G.map φ).eval α‖).prod := by
    rw [show ‖((p.map φ).roots.map (G.map φ).eval).prod‖ =
      (normHom.toMonoidHom : ℂ →* ℝ) ((p.map φ).roots.map (G.map φ).eval).prod from rfl,
      map_multiset_prod, Multiset.map_map]
    rfl
  rw [habs, resultant_cast_eq_prod, norm_mul, norm_pow, hn,
    mahlerMeasure_eq_leadingCoeff_mul_prod_roots, leadingCoeff_map_of_injective hinj]
  have hprod : ((p.map φ).roots.map fun α => ‖(G.map φ).eval α‖).prod ≤
      ((p.map φ).roots.map fun α => B * max 1 ‖α‖ ^ G.natDegree).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) (fun α _ => hG α)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard,
    Multiset.prod_map_pow] at hprod
  calc ‖((p.leadingCoeff : ℤ) : ℂ)‖ ^ G.natDegree *
        ((p.map φ).roots.map fun α => ‖(G.map φ).eval α‖).prod
      ≤ ‖((p.leadingCoeff : ℤ) : ℂ)‖ ^ G.natDegree *
        (B ^ p.natDegree * ((p.map φ).roots.map fun α => max 1 ‖α‖).prod ^ G.natDegree) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = B ^ p.natDegree * (‖φ p.leadingCoeff‖ *
        ((p.map φ).roots.map fun α => max 1 ‖α‖).prod) ^ G.natDegree := by
        simp only [φ, eq_intCast]; ring

end OddCoeffLehmer
