import CayleyPGroupTimesTwo.ClassTwo

set_option autoImplicit false

/-!
# The case `P' ≅ C_p × C_p`, class three: the repetition obstruction

In class three (`γ₃ = [P', P]` of order `p`, central) the Factor Group Lemma over `γ₃` needs a
Hamiltonian cycle of `Ḡ = (P / γ₃) × ℤ₂` whose voltage generates `γ₃`. The cycles of `Ḡ` that the
proof builds are `p`-fold repetitions of a closed word of
`Q = (P / P') × ℤ₂`. This file proves that every such repetition has voltage `1`:

* `walkProd_repetition_eq_one`: an `m`-periodic word that closes in `Q` through `θ` with
  `ker θ` of exponent `p` has `walkProd t (p m) = 1`;
* `orderOf_repetition_ne`: hence the order hypothesis of `factor_group_lemma` over a quotient
  `ψ : G →* Ḡ` with `|Ḡ| = p m` and `|ker ψ| = p` fails for such a word.

So needs a cycle of `Ḡ` that is not a repetition through `Q`. Uniform; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

/-- **Repetitions through a quotient of exponent `p` have trivial voltage.** -/
theorem walkProd_repetition_eq_one {G Q : Type} [Group G] [Group Q] (θ : G →* Q) {p m : ℕ}
    (hexp : ∀ x, θ x = 1 → x ^ p = 1) (t : ℕ → G) (hper : ∀ j, t (j + m) = t j)
    (hclose : θ (walkProd t m) = 1) : walkProd t (p * m) = 1 := by
  have h := walkProd_mul_add t m hper p 0
  rw [add_zero, walkProd_zero, mul_one] at h
  rw [h]
  exact hexp _ hclose

/-- **The Factor Group Lemma fails for repetitions.** Let `ψ : G →* G₁` with `|G₁| = p m`, `p` a
prime with `|ker ψ| = p`, and `θ : G →* Q` with `ker θ` of exponent `p`. For every `m`-periodic
word `t` that closes in `Q`, the voltage `walkProd t |G₁|` has order `1 ≠ |ker ψ|`. -/
theorem orderOf_repetition_ne {G G₁ Q : Type} [Group G] [Group G₁] [Fintype G₁] [Group Q]
    (ψ : G →* G₁) (θ : G →* Q) {p m : ℕ} (hp : p.Prime) (hcardker : Nat.card ψ.ker = p)
    (hcard : Fintype.card G₁ = p * m) (hexp : ∀ x, θ x = 1 → x ^ p = 1) (t : ℕ → G)
    (hper : ∀ j, t (j + m) = t j) (hclose : θ (walkProd t m) = 1) :
    orderOf (walkProd t (Fintype.card G₁)) ≠ Nat.card ψ.ker := by
  rw [hcard, walkProd_repetition_eq_one θ hexp t hper hclose, orderOf_one, hcardker]
  exact hp.one_lt.ne

end CayleyPGroupTimesTwo
