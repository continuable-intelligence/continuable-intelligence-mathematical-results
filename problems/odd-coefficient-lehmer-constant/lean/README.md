# The Mahler measure of polynomials with odd coefficients: the constant 2649/6180

This Lean project accompanies the note "The Mahler measure of polynomials with odd coefficients: the constant
2649/6180" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The initial run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `OddCoeffLehmer.lean`. The main theorem is `OddCoeffLehmer.main`, of type
`OddCoeffLehmer.Statement`; the definitions and the statement are in `OddCoeffLehmer/Statement.lean`.

## Formal scope

`Statement` says: there is a constant `c > 0.42784` (`recordConstant = 42784 / 10^5`) such that every polynomial
`f ∈ ℤ[X]` of degree `n` whose coefficients `a_0, …, a_n` are all odd (`OddCoeffs f`) and which is divisible by no
cyclotomic polynomial `Φ_k`, `k ≥ 1` (`NoCyclotomicFactor f`), satisfies `c · n/(n+1) ≤ log M(f)`, where
`log M(f)` (`logMahler f`) is mathlib's logarithmic Mahler measure of `f` over `ℂ` (the Jensen integral). `main`
proves it with `c = 2649/6180 = 0.428640…`.

Borwein, Dobrowolski and Mossinghoff ([Ann. of Math. 166 (2007)](https://annals.math.princeton.edu/wp-content/uploads/annals-v166-n2-p02.pdf), Corollary 3.4) and Garza, Ishak,
Mossinghoff, Pinner and Wiles ([J. Théor. Nombres Bordeaux 22 (2010)](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.721.pdf), Theorem 1.1) prove bounds of this form with
`c = (log 5)/4` and, in the root form `h(α) ≥ c/(n+1)`, `c = 0.427800`. No read source asks for a constant above
`0.42784`; the threshold and the exact statement are ours. The threshold is explained in the note by a computation
outside Lean (see below) and is not used in any proof.

The proof is the auxiliary-polynomial method of the two papers (in the resultant form of Theorem 3.3 of Borwein,
Dobrowolski and Mossinghoff; Garza et al. argue with the product formula), with the step where a factor of `f`
shares a root with the auxiliary polynomial handled by Kronecker's theorem in mathlib's Mahler-measure form.
`OddCoeffLehmer.bdm_route_check` reproves the constant `(log 5)/4` of Borwein, Dobrowolski and Mossinghoff through
`OddCoeffLehmer.logMahler_ge_of_sup`, as a check of the method. The bound
`sup_{[0,1/4]} |T| ≤ exp(-2649)` for the auxiliary polynomial `T` of degree `1545` is checked in the kernel: real
roots by sign changes at rational bracket ends, the tangent bound for real-rooted polynomials on the fourteen gaps
between consecutive roots, and one fixed natural-number inequality per gap evaluated by `decide +kernel` (fourteen
inequalities; no `native_decide`).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `OddCoeffLehmer.main_explicit`, `OddCoeffLehmer.main`, `OddCoeffLehmer.Statement`, `OddCoeffLehmer.recordConstant` |
| `prop:sanity` | `OddCoeffLehmer.oddCoeffs_X_sub_three`, `OddCoeffLehmer.noCyclotomicFactor_X_sub_three`, `OddCoeffLehmer.logMahler_X_sub_three`, `OddCoeffLehmer.statement_constant_le`, `OddCoeffLehmer.oddCoeffs_one`, `OddCoeffLehmer.noCyclotomicFactor_one`, `OddCoeffLehmer.conclusion_one`, `OddCoeffLehmer.oddCoeffs_X_add_one`, `OddCoeffLehmer.logMahler_X_add_one`, `OddCoeffLehmer.noCyclotomicFactor_essential` |
| `lem:cong` | `OddCoeffLehmer.exists_two_mul_of_odd`, `OddCoeffLehmer.phi`, `OddCoeffLehmer.aeval_phi`, `OddCoeffLehmer.phi_expand_congr` |
| `lem:res` | `OddCoeffLehmer.resultant_cast_eq_prod`, `OddCoeffLehmer.two_pow_dvd_resultant`, `OddCoeffLehmer.norm_resultant_le` |
| `lem:phi` | `OddCoeffLehmer.eval_map_phi`, `OddCoeffLehmer.natDegree_phi`, `OddCoeffLehmer.eval_map_phi_zero`, `OddCoeffLehmer.eval_map_phi_eq`, `OddCoeffLehmer.eval_map_phi_inv`, `OddCoeffLehmer.norm_eq_one_of_quadratic`, `OddCoeffLehmer.norm_eq_one_of_phi_root`, `OddCoeffLehmer.norm_eval_map_phi_circle`, `OddCoeffLehmer.norm_eval_le_of_circle` |
| `prop:aux` | `OddCoeffLehmer.logMahler_ge_of_aux`, `OddCoeffLehmer.expand_growth`, `OddCoeffLehmer.logMahler_nonneg`, `OddCoeffLehmer.logMahler_mul`, `Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one`, `Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast` |
| `prop:sup` | `OddCoeffLehmer.logMahler_ge_of_sup` |
| `prop:bdm` | `OddCoeffLehmer.bdm_route_check`, `OddCoeffLehmer.bdmT`, `OddCoeffLehmer.natDegree_bdmT` |
| `lem:tangent` | `OddCoeffLehmer.roots_eq_of_brackets`, `OddCoeffLehmer.exists_root_of_eval_map_prodPow`, `OddCoeffLehmer.abs_sub_le_tangent`, `OddCoeffLehmer.abs_prod_le_tangent`, `OddCoeffLehmer.eval_derivative_prod_X_sub_C`, `OddCoeffLehmer.abs_eval_le_tangent`, `OddCoeffLehmer.abs_eval_prodPow_le`, `OddCoeffLehmer.gap_bound`, `OddCoeffLehmer.value_le_exp_neg`, `OddCoeffLehmer.pow_mul_abs_eval_prodPow` |
| `prop:cert` | `OddCoeffLehmer.certT`, `OddCoeffLehmer.map_certT`, `OddCoeffLehmer.natDegree_certT`, `OddCoeffLehmer.degSum_factorsR`, `OddCoeffLehmer.roots_certT`, `OddCoeffLehmer.roots_p29`, `OddCoeffLehmer.roots_p33`, `OddCoeffLehmer.roots_p169`, `OddCoeffLehmer.roots_pQ`, `OddCoeffLehmer.rootSeq`, `OddCoeffLehmer.strictMono_rootSeq`, `OddCoeffLehmer.mem_roots_factorsR`, `OddCoeffLehmer.side_of_strictMono`, `OddCoeffLehmer.kappa`, `OddCoeffLehmer.gap0`, `OddCoeffLehmer.gap13`, `OddCoeffLehmer.sup_bound` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the class `D_2`, cyclotomic factors, `log M` | `OddCoeffLehmer.OddCoeffs`, `OddCoeffLehmer.NoCyclotomicFactor`, `OddCoeffLehmer.logMahler` |
| Section 1, `log M` as `log(|lc f| ∏ max(1, |α|))` | `Polynomial.logMahlerMeasure_eq_log_MahlerMeasure`, `Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots` |
| Section 2, the polynomial `φ_S` | `OddCoeffLehmer.phi` |
| Section 3, the factors of `T` and their degrees and roots | `OddCoeffLehmer.pT`, `OddCoeffLehmer.p4`, `OddCoeffLehmer.p5`, `OddCoeffLehmer.p6`, `OddCoeffLehmer.p29`, `OddCoeffLehmer.p33`, `OddCoeffLehmer.p169`, `OddCoeffLehmer.pQ`, `OddCoeffLehmer.factorsR`, `OddCoeffLehmer.card_factorsR`, `OddCoeffLehmer.ne_zero_factorsR`, `OddCoeffLehmer.roots_pT`, `OddCoeffLehmer.roots_p4`, `OddCoeffLehmer.roots_p5`, `OddCoeffLehmer.roots_p6` |
| Section 3, the gaps `j = 1, …, 12` | `OddCoeffLehmer.gap1`, `OddCoeffLehmer.gap2`, `OddCoeffLehmer.gap3`, `OddCoeffLehmer.gap4`, `OddCoeffLehmer.gap5`, `OddCoeffLehmer.gap6`, `OddCoeffLehmer.gap7`, `OddCoeffLehmer.gap8`, `OddCoeffLehmer.gap9`, `OddCoeffLehmer.gap10`, `OddCoeffLehmer.gap11`, `OddCoeffLehmer.gap12` |
| Section 3, products of powers | `OddCoeffLehmer.prodPow`, `OddCoeffLehmer.map_prodPow`, `OddCoeffLehmer.eval_prodPow`, `OddCoeffLehmer.prodPow_ne_zero`, `OddCoeffLehmer.natDegree_prodPow` |
| Section 4, `2649/6180 ≤ c_2^* ≤ 2 log 3` | `OddCoeffLehmer.main`, `OddCoeffLehmer.statement_constant_le` |
| Section 4, Question 2: a real-rooted `T` gives an admissible constant | `OddCoeffLehmer.logMahler_ge_of_sup` |

Not used in the note: `OddCoeffLehmer.noCyclotomicFactor_of_no_unimodular_root` (used for the witness `X - 3`),
`OddCoeffLehmer.roots_one_sub_C_mul_X`, the degree lemmas `OddCoeffLehmer.natDegree_pT` … `natDegree_pQ`,
`OddCoeffLehmer.prodPow_cons`, `OddCoeffLehmer.prodPow_nil` and `OddCoeffLehmer.statement_witness` (the hypotheses
of `Statement` are inhabited).

## Outside the Lean project

### Cited from the literature
* Borwein, Dobrowolski and Mossinghoff, [Ann. of Math. 166 (2007)](https://annals.math.princeton.edu/wp-content/uploads/annals-v166-n2-p02.pdf): the class `D_m` ((1.2)), the abstract with the
  normalization `(1 - 1/n)` for degree `n - 1`, Theorem 3.3 (p. 354, with the coprimality assumption
  `gcd(f(x), F(x^n)) = 1`), Corollary 3.4 (p. 355, constant `(log 5)/4`, auxiliary polynomial `(1 + x^2)(1 - x^2)^4`),
  and the remark after it on the measure `1.556030…` of `1 + x - x^2 - x^3 - x^4 + x^5 + x^6`.
* Garza, Ishak, Mossinghoff, Pinner and Wiles, [J. Théor. Nombres Bordeaux 22 (2010)](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.721.pdf): Section 1 (the bounds of
  Borwein-Dobrowolski-Mossinghoff, and the value `0.416230…` of their reference [2] (Dubickas and Mossinghoff, 2005,
  cited, not read, as reported by Garza et al.)),
  Theorem 1.1 (`c_2 = 0.427800`, root form; `c_3 = 0.620362`), Theorem 1.2 (`c_2 ≤ log((1 + √5)/2)` for the root
  form), Section 3 (seven factor types, the bound (3.5), the exponents `(3977, 780, 328, 96, 24, 16, 16)`, the
  irreducibility argument for `g(β^2) ≠ 0`, and the remark on additional factors, p. 378).
* Smyth, [arXiv:math/0701397v2](https://arxiv.org/abs/math/0701397v2), Section 5.4: Borwein, Hare and Mossinghoff prove `M(P) ≥ (1 + √5)/2` for nonreciprocal
  `P` with odd coefficients (Borwein, Hare and Mossinghoff, 2004, reference [28] there, cited, not read, as reported
  by Smyth); Lean formalizations of that bound are claimed in the GitHub repositories
  stalex444/golden-mahler-bound-odd ("The golden ratio as the sharp Mahler bound for nonreciprocal polynomials with
  odd coefficients", commit a433fcc7d663, 2026-11-20) and yooeonwoo/lehmer-mahler-measure-lean (commit eeefaf1a1c6f,
  2026-11-29), whose READMEs were read; neither was built.
* Chervonyi, Gukov and Luong, [arXiv:2610.30277v1](https://arxiv.org/abs/2610.30277v1), Section 1: Lehmer's polynomial is proved optimal for degree
  `d ≤ 54` (their references [28-30], papers of Boyd, of Mossinghoff, and of Mossinghoff, Rhin and Wu, cited,
  not read, as reported there).

### Computed outside Lean
* The threshold `0.42784`: under `u = 1 - 8t` the seven factor types of Garza et al. become, up to powers of `2`, the
  polynomials `t, 1 - 4t, 1 - 5t, 1 - 6t, 29t^2 - 11t + 1, 33t^2 - 12t + 1, 169t^3 - 94t^2 + 17t - 1`, and an exact
  rational dual certificate bounds their bound (3.5) by `1337/3125 = 0.42784` for all nonnegative exponents. Checked by
  an exact-arithmetic script; not used in any proof.
* The search for the quartic `941t^4 - 703t^3 + 193t^2 - 23t + 1` (lattice reduction) and for the exponents (a linear
  program over a grid) are guides. The certificate numbers (brackets, points `t0`, integers, `n_j`) were produced in
  exact rational arithmetic by the generator script of the certificate, which also writes
  `OddCoeffLehmer/Certificate.lean`; every one of them is checked by the kernel.

### Reading of the sources
* The statement in the note that no read source asks for a constant above `0.42784`.
* The comparison of the step `Res(p, G) = 0` of `OddCoeffLehmer.logMahler_ge_of_aux` with the coprimality assumption
  of Borwein-Dobrowolski-Mossinghoff and the irreducibility argument of Garza et al.

### Scope
* The optimal constant `c_2^*`, a real-rooted integer `T` on `[0, 1/4]` with `-log max|T| / (4 deg T) > 2649/6180`,
  and the optimal constants for the classes `D_m`, `m ≥ 3`, are the next questions, stated as formulas in "Further
  questions".
