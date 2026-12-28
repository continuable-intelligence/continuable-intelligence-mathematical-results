# An inclusion-exclusion bound for systems of congruences

For distinct moduli, seven is the largest number of distinct prime factors of the common period that guarantees the inclusion–exclusion bound for every choice of residues. Eight primes already suffice for a complete covering of the integers with the bound strictly below one.

Harrington, Klein, Lowrance and Trifonov proved the bound for moduli built from $`2,3,5`$ and asked when the restriction can be weakened in [Theorem 1.9 and Problem 4](https://arxiv.org/abs/2605.18644v1). [M. Schroeder, Proposition 3.7](https://doi.org/10.5281/zenodo.22874487) gave a counterexample with 75 moduli. [F. Majchrzak](https://doi.org/10.5281/zenodo.24408596) gave a negative answer even for complete coverings in revision 2 dated 20 November 2026, published on 21 November 2026. His Sections 1–3 give complete coverings with the sum tending to minus infinity, a separate 210-modulus example and a construction on ten primes. His Section 4 proves sufficiency when the graph joining coprime moduli is chordal.

## Result

Let $`M`$ be a finite set of integers $`m\ge2`$, let $`S_k(M)`$ be the sum of $`1/(m_1\cdots m_k)`$ over the sets of $`k`$ pairwise coprime elements of $`M`$, and $`B(M)=S_1(M)-S_2(M)+S_3(M)`$. For a residue class modulo each $`m\in M`$, let $`\delta`$ be the density of the integers in at least one of the classes.

**Theorem 1.** If $`\mathop{\mathrm{lcm}}\nolimits (M)`$ has at most seven prime factors, then $`\delta\le B(M)`$ for every choice of the classes.

**Theorem 2.** There are a set $`M`$ such that the prime factors of $`\mathop{\mathrm{lcm}}\nolimits (M)`$ are $`2,3,5,7,11,13,17,19`$, and classes with $`\delta>B(M)`$.

**Theorem 3.** For every $`c`$ there are a set $`M`$ with $`B(M)<c`$ and classes that cover all integers.

**Corollary.** Among complete coverings with $`B(M)<1`$, the minimum number of distinct prime factors of the least common multiple is eight.

Theorems 1 and 2 determine the sharp threshold for arbitrary systems. Theorem 3 gives a different explicit construction for Majchrzak's unboundedness result. The corollary determines the minimum $`r`$ for complete coverings, for which Majchrzak proved $`4\le r\le10`$. Which other sets of eight primes permit a violation?

## How the proof works

- **Recurrences.** With $`J_n=\sum_{k\le n}(-1)^kS_k`$ and $`I=\sum_k(-1)^kS_k`$, adding a modulus $`m`$ changes $`J_{n+1}`$, $`I`$ and the uncovered density $`U`$ by $`\frac1m`$ times the same quantity for the moduli coprime to $`m`$ (exactly for $`J`$ and $`I`$, as a lower bound for $`U`$, by the Chinese remainder theorem). Since $`B=1-J_3`$ and $`\delta=1-U`$, Theorem 1 says $`U\ge J_3`$.
- **Shearer's lemma.** In the region where all $`I(G)>0`$, the events "$`x`$ lies in the class of $`m`$" with independence for coprime moduli satisfy $`I\le U`$; sets with $`S_1<1`$ lie in the region, and a block of pairwise non-coprime moduli can be added while $`I`$ stays positive.
- **Outside the region.** If the moduli not divisible by the smallest prime $`p_1`$ leave the region, an explicit estimate of the weights $`\prod_{k\in T}1/(p_k-1)`$ over supports of at most five odd primes, carried out with exact rational constants, shows $`J_3(M)\le0`$, so the bound is trivial. Otherwise Shearer's lemma gives $`U(M)\ge I(M)\ge J_3(M)`$.
- **Eight primes.** Moduli divisible by $`3`$ or $`5`$ built from $`3,5,7,11,13,17`$ have no three pairwise coprime elements and $`J_2\le-0.0255`$; adding the even divisors of $`2^{12}\cdot19`$, coprime to them, gives $`1-B(M)>\frac1{4096}`$, while the classes $`\lfloor m/2\rfloor`$ leave uncovered only multiples of $`2^{12}`$.
- **Coverings with small bound.** The classes $`0\bmod2`$, $`0\bmod3`$, $`1\bmod4`$, $`5\bmod6`$, $`7\bmod12`$ cover all integers with $`B=\frac{13}{12}`$; adding the moduli $`5(6i+1)`$ gives $`B(M)=1+\frac1{12}(1-W)`$ with $`W=\sum_i\frac1{5(6i+1)}\to\infty`$.
- **The minimum for complete coverings.** Put $`H=4096`$. Any integer missed by the eight-prime example is a multiple of $`H`$. Scale each of the five covering classes $`a\bmod d`$ above to $`Ha\bmod Hd`$. The new moduli introduce no new prime. They share a factor of two, so a pairwise coprime subset contains at most one of them. The increase in $`B`$ is less than $`1/H`$, which leaves the bound strictly below one.

## Formal verification

Lean proves the three theorems and the corollary. The density is computed over one period and the sums are exact rationals. The minimum is stated for coverage of every integer. The proof includes the recurrences, Shearer's lemma for this setting, the weight estimates and the case analysis. To bound the increase from the five extra classes, Lean uses an upper estimate for the coprime pair sum. The note evaluates which odd moduli are coprime to each new modulus. Comparisons with the literature are outside the formal statements.

[The bound for at most seven primes](lean/CoprimeDensity/Seven.lean#L351 "CoprimeDensity.main_seven") · [A counterexample with eight primes](lean/CoprimeDensity/Eight.lean#L473 "CoprimeDensity.main_eight") · [Coverings with arbitrarily small bound](lean/CoprimeDensity/Covering.lean#L129 "CoprimeDensity.main_covering") · [Shearer's inequality](lean/CoprimeDensity/Shearer.lean#L78 "CoprimeDensity.shearer") · [The minimum for complete coverings](lean/CoprimeDensity/CompleteEight.lean#L169 "CoprimeDensity.complete_cover_minimum")

[Guide](GUIDE.pdf) · [Research note](coprime-density-bound.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CoprimeDensity`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
