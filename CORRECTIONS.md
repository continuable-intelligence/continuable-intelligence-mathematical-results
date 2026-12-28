# Corrections and documentation updates

We record changes to published results and their documentation here. [Browse the catalogue](README.md#catalogue) · [Report an issue](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues)

## 28 December 2026

### Lean verification and dependency checks

The guides and formalization notes clarify the intended axiom bound. New builds report the transitive axiom dependencies of project declarations. The workflow now checks the downloaded Mathlib archives against pinned hashes before unpacking. Previously checked projects retain their original build records. The theorem statements and proofs are unchanged.

### Path cover references

The two path cover records now link directly to the paper by Hoang, Suzuki and Yagita where they distinguish the cited results from the Lean proofs.

### Lean build history

The build plan now identifies the successful job behind each reused Lake project. The historical index covers all 210 project paths. We also document the trust assumptions for the Mathlib cache and how to build dependencies locally. Thank you to Daniel Ari Friedman for both questions.

### Reuse and permissions

We replaced the initial permission notice with the Apache License 2.0 for our original research materials, catalogue data and website code. Prior permissions and third-party terms remain in effect. Thank you to Daniel Ari Friedman for raising the question.

### Foguel–Hankel estimates

In the [Foguel–Hankel paper](problems/foguel-hankel-car-bound/foguel-hankel-car-bound.pdf#page=6) we now derive a sharper estimate from [Éric Ricard’s thesis, pp. 70–72](https://www.imj-prg.fr/theses/pdf/eric_ricard.pdf#page=70). With our normalization, his weighted matrix estimate gives $`B`$. We explain the extension to contractive families and the resulting similarity bound $`B+\sqrt{1+B^2}`$. This argument appears in a separate remark. The existing Lean theorem still proves $`2B+\sqrt{1+4B^2}`$. We have updated the guide and the list of further questions. We thank Daniel Ari Friedman for pointing us to Ricard’s earlier estimate.

### References and verification

We restored the section numbers for Majchrzak’s constructions in the [covering problem](problems/coprime-density-bound/) and linked the cited versions of Cintioli and Majchrzak in the catalogue. The new [link checks](CONTRIBUTING.md#checking-references) address Daniel Ari Friedman’s [proposal](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/126). The [Lean build plan](CONTRIBUTING.md#reading-a-build-plan) can now reuse completed groups after a revision to a pull request. We shortened six source comments in the [tridisc project](problems/tridisc-tetrablock-least-size-three/) to comply with the line length limit.

## 27 December 2026

### Mathlib revisions

All 210 Lake projects now request Mathlib at the full commit recorded in their manifests. Previously 25 projects requested the release tag in the package declaration. Resolving dependencies from the declaration now selects the same commit directly. The resolved dependency versions and the mathematical proofs are unchanged. Thanks to Daniel Ari Friedman for [PR #114](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/114).

### Building libraries by name

Ten auxiliary libraries in nine Lake projects now select their modules explicitly. Previously a request for one of these libraries by name looked for a missing root file. The default targets already reached all 97 modules through imports. The fix leaves those targets and the proofs unchanged.

For example, in the [bipyramid project](problems/bipyramid-fuglede/), the FivePointFuglede library includes four modules under its own directory. Thank you to Daniel Ari Friedman for identifying the issue and contributing the library declarations in [PR #109](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/109).

### Lean build settings

The [module index](LEAN_BUILD.md) lists the local heartbeat limits, how the workflow sets a build group’s time budget and the scope of the linter exceptions. Thanks to Daniel Ari Friedman for the counts and the request to document these settings. The proofs and build settings are unchanged.

### Links to the original literature

The record and Lean project READMEs now link arXiv and DOI references directly to the cited works. We also added links to journal articles, including the references in the [Rota](problems/binary-rota-basis-ranks-four-five/) and [Hadwiger](problems/hadwiger-matching-reduction-plane-seven/) studies. The [orthonormal bases study](problems/orthonormal-bases-sharpness/) identifies the report by Gribonval and Nielsen and locates the quotation on page 21. The [harmonic interval study](problems/harmonic-interval-unit-fraction/) distinguishes Steinerberger’s first version from the later joint paper with Lim.

Thank you to Daniel Ari Friedman (@docxology) for identifying missing links and contributing citation edits.

### Dual mean values and powers of ten

The [two-critical-point study](problems/dual-mean-value-two-critical/) now cites Teng Zhang’s preprint of 19 December, which claims a proof of the full dual Smale conjecture and a classification of equality. We retain the historical questions in context. Our Lean proof gives the non-strict bound for exactly two distinct critical points.

The [powers of ten study](problems/zaremba-powers-of-ten/) now cites Toru Tanaka’s preprint of 21 December. It credits our bound-five construction and claims bound four for powers of ten with positive exponent and twice powers of ten with nonnegative exponent.

We thank Daniel Ari Friedman (@docxology) for both references. These preprints are unrefereed. We have not independently verified their proofs. Our formal results are unchanged.

### Lifting flows, copositive matrices and powers of seven

In the [flow study](problems/direct-lifts-of-flow-moves/), Goel’s earlier cut criterion gives the same direct-lift test as our binary formulation. A bijection on connected components can still require a detour for a single edge. Our examples have shortest detours of length two, including at modulus six.

For [Parrilo’s hierarchy](problems/copositive-hierarchy-strictness/), we credit the Omega Institute’s earlier public Lean proof of all three assertions. We explain how reindexing the five coordinates reconciles the two sign conventions for the Horn matrix.

The [mixed denominator study](problems/zaremba-two-seven-family/) now cites the results reported by Wang and by SU-sakana for pure powers of seven. Our proof concerns a family of products of powers of two and seven.

We thank Daniel Ari Friedman (@docxology) for identifying these sources. The three Lean projects are unchanged.

### Threshold functions, ternary forms and densities of additive sets

For [weighted thresholds](problems/threshold-entropy-product-measures/), we now cite Ali Uyar’s later preprint, which reports a constant of 35/4 for the entropy inequality. Our Lean proof gives 1300.

Keito Takeyama previously determined the ten strict inclusions in Example 3.2 for ternary forms of degree ten. The [filtration study](problems/ternary-cone-filtrations/) now separates this case from the general theorem on degrees and monomial orders.

For infinite B₃ sets, Aleksei Voskresenskii’s later preprint reports a lower limit strictly below 53/46. The [density study](problems/b3-lower-limit/) compares this with our bound. The [block inequality study](problems/b3-liminf-limsup-block-law/) explains how the same preprint relates the lower and upper limits for every odd order at least three.

We thank Daniel Ari Friedman (@docxology) for these references. The cited estimates are identified separately from the results proved in the accompanying Lean projects.

### Last gradients, dilation bounds, similarity and quantum resets

The [gradient study](problems/inexact-gradient-worst-case/) asks about the last gradient after several steps. An anonymous [manuscript](https://doi.org/10.5281/zenodo.25459820) studies the smallest gradient norm along the trajectory. We added a two-step example in the [formalization notes](problems/inexact-gradient-worst-case/lean/README.md) showing how those scores can differ. The one-step theorem is unchanged.

For [commuting dilations](problems/commuting-dilation-lower-bound/), the elementary upper bound in Lean ensures the set of admissible constants is nonempty. We now give the stronger estimates of Thompson and the later preprint of Dhang and Mukherjee alongside our certified lower bounds.

The [Foguel–Hankel study](problems/foguel-hankel-car-bound/) now credits Ricard for the similarity result on infinite CAR families, with references to the accounts we consulted. We describe how our indexing affects the weighted sum and make no priority claim for the quantitative estimates.

For [quantum reset times](problems/quantum-reset-speed-limit/) we now cite the 18 December preprint on constant replacer generators and distinguish its assumptions from those for varying channels and free Hamiltonian control.

We thank Daniel Ari Friedman (@docxology) for these references and corrections. All four Lean projects retain their original statements and proofs.

### Conjugate zeros, polynomial barriers and sensor errors

In the [balanced Nyman–Beurling study](problems/balanced-nyman-positive-gain/), the README and guide now count both members of each conjugate pair in the critical-line form of Burnol’s sum. Together they give S. Restricting the sum to positive ordinates gives S/2. The balanced lower bound remains 2Q.

The [polynomial barrier study](problems/barrier-degree-margin/) now cites Zhao, Zhao and Gan on additive disturbances and Lyapunov degree. Our degree estimates keep the vector field fixed while a vertical dilation moves the unsafe arc.

The [sensor estimation study](problems/adversarial-estimation-radius/) credits Pajic and coauthors for work on dynamical systems with bounded noise and corrupted sensors. Mo and Murray studied the static minimax problem for which we prove the exact worst-case error.

We thank Daniel Ari Friedman (@docxology) for identifying the normalization error and the missing references. The three formal statements and their proofs are unchanged.

### Titles for citation

Use the linked catalogue title when citing a result. The [citation title index](TITLES.md) lists the corresponding record heading and the title stored in the PDF wherever the wording differs. We thank Daniel Ari Friedman (@docxology) for identifying the discrepancies.

The [quadratic column](problems/wilmshurst-column-two-excess/) construction requires n ≥ 3 with n ≡ 2 (mod 4). For [Cayley graphs](problems/hamiltonian-cayley-p-times-two/) the commutator subgroup has order at most p² and exponent dividing p. This includes the trivial subgroup. The [EXACT study](problems/exact-query-all-gaps/) gives finite reductions at even gaps d ≥ 4.

The limit in the [two-paving theorem](problems/triangular-two-paving-limit/) is a limit of suprema over matrices of each order. [Strictness in Parrilo’s hierarchy](problems/copositive-hierarchy-strictness/) holds for n ≥ 5. The [harmonic interval theorem](problems/harmonic-interval-value-two/) assumes a fixed bound on the gcd. The [two-state memory bound](problems/bcmp-k14-public-bound/) concerns a specified class of three-priority games.

We restored the exponents in the PDF metadata for the [family of denominators built from 2 and 7](problems/zaremba-two-seven-family/). The printed pages and the Lean sources are unchanged.

### Finite certificates and the scope of eight studies

An [anonymous note on Zenodo](https://doi.org/10.5281/zenodo.23509172) gives rational certificates for nine instances of the exact quantum query problem. Five have weight gap [four](problems/exact-query-unbalance-four/), three have gap [five](problems/exact-query-unbalance-five/) and one has gap [six](problems/exact-query-unbalance-six/). We checked feasibility of all nine upper-bound certificates with exact rational arithmetic. The note also reports numerical experiments. None of its nine rational certificates covers gap [seven](problems/exact-query-unbalance-seven/) or [eight](problems/exact-query-unbalance-eight/). Our five theorems cover every admissible input size for their respective gaps.

The [eleven-set cover](problems/borsuk-projectors-eleven/) now credits the earlier exact certificate and explains where Kalai’s conditional construction fits. The [depth separation paper](problems/ridge-depth-separation/) distinguishes our uniform ball from the product laws and uniform cubes studied by Zhu and Ren. Its question on constant radius allows dependent coordinates.

The [equiangular lines paper](problems/equiangular-seventh-triangle-free/) distinguishes the counterexamples reported in an unrefereed alphaXiv preprint from our triangle-free bound at angle parameter 1/7. In Proposition 2(i) we corrected the basis indices in the explicit example to match the Lean construction.

We thank Daniel Ari Friedman (@docxology) for the references and proposed corrections. All eight studies retain the same Lean statements and proofs.

### Earlier results and the scope of seven papers

Our [quartic proof](problems/borcea-one-variance-degree-four/) now cites Teng Zhang’s all-degree mean-deviation theorem and his stronger comparison in degree four. Both PDFs identify the 11 December edition of Schubr’s paper.

In the [plateau endpoint paper](problems/rational-plateau-gap/), Morris and Sidorov already observed that rational base matrices in their setting give endpoints of degree one or two. We give explicit coefficient and separation bounds for the left endpoint formula under integer matrix hypotheses that allow nonstandard pairs.

The [Pauli rotation paper](problems/pauli-layer-t-count/) credits Kasra Masoudi for the case of one operator per layer. Our theorem allows several operators in a layer and gives exact T-depth under an additional size condition.

The [multiplier paper](problems/zames-falb-discrete-no-multiplier/) distinguishes the numerical bounds 1.86 in the preprint and 1.8408 in the journal article. At slope bound 2 the multiplier test fails. A [separate proof](problems/g1-stability-and-zames-falb/) establishes stability of the same scalar loop with a static nonlinearity vanishing at zero.

The [matrix mortality paper](problems/pair-mortality-rational-parameters/) now distinguishes the undecidability theorem of Quartz and coauthors for families of 5,799 integer matrices of size two from the questions for pairs. The [trace-preserving reduction](problems/ppt-squared-four-cptp-bridge/) and [cyclic sign theorem](problems/cyclic-sign-ppt-squared-four/) distinguish the higher-dimensional counterexamples from the questions in dimension four.

We thank Daniel Ari Friedman (@docxology) for locating sources and proposing corrections. The Lean statements and proofs in all seven packages are unchanged.

### Formulations and companion results

The catalogue now identifies where we formulated a question, selected a case or gave a precise statement of a result. We clarified the same distinctions in the individual records.

For [harmonic intervals](problems/harmonic-interval-unit-fraction/), the [second continued-fraction condition](problems/harmonic-interval-second-floor/) improves the counting estimate without a restriction on the gcd. Both papers appeared on the same day.

The [study of two polynomial families](problems/harmonic-valence-quadratic-pencils/) links to its two lower-bound constructions. The general upper bound of Lundberg, Rosen and Zhang applies to harmonic polynomials. Their examples establishing asymptotic sharpness use mixed terms outside the harmonic class.

We thank Daniel Ari Friedman (@docxology) for the questions and proposed links. The Lean declarations and proofs are unchanged.

### Harmonic intervals

The [comparison of right endpoints](problems/harmonic-interval-comparable/) explains how a subsequent moment estimate implies our first theorem. The [unit fraction study](problems/harmonic-interval-unit-fraction/) credits the earlier arguments posted on Left to Solve.

Gao and Yuan proved finiteness in Lean when one interval consists of a single term. Their subsequent paper and exact computation give six solutions, three for each total. We have updated the [bounded region](problems/harmonic-interval-region/), [two continued fractions](problems/harmonic-interval-second-floor/), [total two](problems/harmonic-interval-value-two/) and [counting](problems/harmonic-interval-value-two-count/) studies. That classification leaves the separate question about square values in shrinking intervals unanswered.

We thank Daniel Ari Friedman (@docxology) for identifying these references and proposing corrections. All Lean statements and proofs in these six studies are unchanged.

### Earlier results and editions of the sources

The [Golomb ruler study](problems/golomb-ruler-distribution/) gives Lean proofs for a fixed triple. Bado obtained earlier bounds, and Cintioli proved the uniform version before our publication. The [Kuramoto study](problems/kuramoto-four-cluster-saddle/) now distinguishes the algebraic saddle calculation from Huang’s null-basin theorem and cites the sharp connectivity results of Huang and O’Keeffe.

Our [paper on harmonic cubics in dimensions three and four](problems/harmonic-cubic-chebyshev-four/) appeared on 4 December, before the [separate ternary case](problems/harmonic-cubic-chebyshev-ratio/) on 11 December. The latter now cites Zixuan He’s parallel work of 10 December. Both notes discuss Del Gobbo’s subsequent claim for dimension ten and specify what remains unverified.

The [unitary dilation question](problems/unitary-evolution-dilations/) is Problem 7.4 in version 4 of Dahya’s paper. Versions 5 and 6 omit it. We thank Daniel Ari Friedman (@docxology) for the references and proposed corrections. These updates leave the Lean statements and proofs unchanged.

### Complete coverings by congruence classes

The [congruence study](problems/coprime-density-bound/) now credits Schroeder and Majchrzak and distinguishes the earlier complete-covering result from the construction in Theorem 3. A new corollary proves in Lean that eight distinct prime factors of the common period are necessary and sufficient for a complete covering with the bound below one. We thank Daniel Ari Friedman (@docxology) for pointing us to Majchrzak’s paper.

### Questions, sources and earlier results

The revised question descriptions cite the relevant papers directly and identify formulations introduced here. The [author index](https://sotaresearch.org/invitation.html) now explains its coverage. Six records add missing credits, including the question of Zhang and Ge about dimension and the problem of Bournez and Branicky on matrix mortality.

The [projector cover](problems/borsuk-projectors-eleven/) now opens with the earlier exact certificate for eleven sets. We distinguish Kalai’s conditional proposal in high dimensions, OpenAI’s lower bound in dimension nine and our explicit Lean proof of the upper bound. The [five-point Fuglede study](problems/five-point-fuglede/) makes explicit that adding an eigenvalue gives an admissible bound.

We thank Daniel Ari Friedman (@docxology) for identifying missing references and attributions. All theorem statements and proofs are unchanged.

### Earlier proofs, normalizations and scope

We now cite Sebastian Pokutta’s earlier proofs for the [Fishburn–Reeds matrices](problems/root-lines-grothendieck/) and the [E₈ Bell matrix](problems/e8-classical-bound/). The catalogue gives the classical and vector values in the same normalization. The Fishburn–Reeds guide distinguishes our explicit improvement from the known optimal shifts in dimensions seven through ten.

The [graph complement study](problems/graph-complement-nu/) credits Sidney Holden’s degeneracy argument and explains why the Strong Arnold condition matters when comparing two minimum ranks. The [positive realization paper](problems/positive-realization-order/) now relates its criterion and witnesses to Kevin Fathi’s earlier work by an explicit change of coordinates.

The [exact quantum query record](problems/exact-query-all-gaps/) now cites both December proofs of the general lower bound for nonconstant symmetric Boolean functions. The [cheap-control study](problems/witsenhausen-cheap-control-rate/) explains how a later preprint on improvements over affine controllers relates to the full gap studied here.

We thank Daniel Ari Friedman (@docxology) for the references and proposed edits. These changes preserve all Lean statements and proofs.

### Earlier results and precise statements

The [power-domination study](problems/power-domination-reconstruction/) now cites an earlier [MathDB draft](https://mathdb.com/abs/2611.00034) of the same classification. We distinguish the labeled rigidity theorem, including the exceptional three-by-three case, from the argument using published relabeling and small cases.

The [two-state game](problems/bcmp-k1-h1/) already occurs in the LICS paper. The twelve related records now distinguish that construction from the revised family used for the growing memory bound. The [family study](problems/bcmp-k7-hs-memory/) explains which positions agree in the first case.

In [rational dilation on symmetrized polydiscs](problems/tridisc-tetrablock-least-size-three/), Pal and Tomar’s later four-by-four examples leave a minimum-size question in dimensions divisible by six. The [pentablock record](problems/pentablock-rational-dilation/) compares their construction with ours. We also linked the [cubic bound on tree routes](problems/exact-detours/) and distinguished the [constant for a fixed spectrum](problems/five-point-fuglede/) from a bound uniform over spectra.

The records on [common support](problems/common-compact-support/), [Chebyshev centers](problems/chebyshev-center-location/) and [chromatic memory](problems/chromatic-memory-borel-games/) now link the exact Lean statements with their hypotheses. The [switching example](problems/switched-minimal-realization/) distinguishes the specific claim in Example 19 from the question about almost all switching times.

We corrected version references for [small-noise recovery](problems/small-noise-recovery/), [one-variance bounds](problems/borcea-one-variance-degree-four/) and [Chowla’s cosine problem](problems/chowla-cosine-doubling/). We restored the parameter restriction in [Banerjee’s bound](problems/two-colour-rado-numbers/) and distinguished finding [an exchange sequence](problems/arborescence-packing-distances/) from finding a shortest one.

We thank Daniel Ari Friedman (@docxology) for identifying these issues and proposing corrections. The formal statements and proofs are unchanged.

### Companion results and catalogue summaries

The [exact query study](problems/exact-query-all-gaps/) now links the proofs for gaps four through seven. In each case the companion proof supplies the column statement used in the reduction. For the separate weight-two result, the formula for the query count requires both fixed-weight conditions in Theorem 14.

The [memory study](problems/bcmp-k2-gs-memory/) now distinguishes the exact memory cost of the binary simulation from the question of a computable bound over the whole class. The [spark construction](problems/orthonormal-bases-spark/) links the characterization of equality when dimension may vary. The [nuclear norm study](problems/nuclear-bias-dimension/) now points to the counterexample for three-by-three matrix completion and distinguishes the classification of individual observation patterns.

For [small maximal Sidon sets](problems/small-maximal-sidon-sets/), the paper and guide now identify the field and the nonzero labelled points used in the construction. They distinguish the quotient at parameter four from the separate count in dimensions four and five.

We expanded eleven other catalogue summaries to include missing conclusions and their hypotheses. No theorem or proof changed in these corrections. We thank Daniel Ari Friedman (@docxology) for [the catalogue review](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/113), [the companion references](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/217) and [the correction to the Sidon construction](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/242).

### What the main theorems prove

The [circulant](problems/circulant-copositive-six-parrilo/) and [bordered Horn](problems/bordered-horn-copositive-six-parrilo/) studies now state the sufficient Parrilo levels directly in their main Lean theorems. Level two suffices for the circulant family and level one for bordered Horn matrices. Both facts were present in the earlier proofs. Each project retains the corresponding existence statement as a corollary.

In the [Sinkhorn study](problems/sinkhorn-uniform-contraction/), the local contraction factor lies strictly below Birkhoff’s bound on the quadratic branch when the cross-ratio cap exceeds one. The new Lean theorem covers every odd dimension on that branch. The previous direct comparison covered dimension three. At a cap of one both quantities vanish. The proof of Lemma 5 in the note now explicitly orders the two extreme coordinates.

For [moment extensions](problems/sparse-moment-extensions/), the hypothesis that the selected monomials have no common zero on the sphere forces the full list. We separate that case from the conclusions that hold for a shorter prefix. For [least rank](problems/matrix-moments-least-rank/), the upper bound uses the displayed four masses inside the proof. Its statement asserts existence. A separate lower bound gives the exact minimum.

### Earlier results and companion studies

In [volume sampling](problems/seidel-volume-sampling/) we now credit The Blank Beyond’s Theorem 1.1 for the sharp comparison and Holden for the lower bound. The note links the earlier preprint. Our Lean proof gives the supremum by a rotation argument. The criterion for equality of the two errors is a separate result.

The [period-three argument](problems/kalman-discrete-period-three/) and the [earlier interval](problems/g1-absolute-stability-interval/) now link to the [exact stability threshold](problems/g1-stability-and-zames-falb/). The earlier bounds remain valid. The [crossed-lines study](problems/matrix-moments-crossed-lines/) now identifies the [subsequent result on singular data](problems/matrix-moments-least-rank/).

We clarified coefficients in [prescribed rates](problems/prescribed-rates-range/), the repeated-basis example in [orthonormal bases](problems/orthonormal-bases-dimensions/), the scaled projection in [regularization](problems/chebyshev-center-regularization/) and the weight-one condition in the [even-gap reduction](problems/exact-query-all-gaps/). The [switched observability note](problems/switched-observability-conjecture/) distinguishes observability of the full system from observability of a single mode. The guides for [Foguel–Hankel operators](problems/foguel-hankel-car-bound/) and [three moves on a bipartite polytope](problems/bipartite-three-moves/) now give the precise hypotheses and tests.

### Shared proofs and source links

The catalogue links to a [map of shared Lean proofs](SHARED_LEAN.md). The map identifies projects included in full, declarations that serve two records, and examples of modules adapted under different namespaces. Forty catalogue entries point to related work. The [block measurement](problems/qubit-mub-blocks/) and [p-group](problems/witte-pgroup-hamiltonian/) guides now distinguish identical files from shared arguments. The [dilation study](problems/tridisc-tetrablock-least-size-three/) restores acknowledgements in eight source headers. For [harmonic intervals](problems/harmonic-interval-connected/) we explain how the remaining question about separated pairs relates to the [localization result](problems/harmonic-interval-comparable/).

Thanks to [Daniel Ari Friedman](https://github.com/docxology) for the source comparisons, counterexamples, and proposed edits, including [proof links](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/153), [the overlap map](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/127), [literature and code references](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/168), [module credits](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/237) and [the rank example](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/110).

### Certificates for the qubit depolarizing channel

The [revised study](problems/depolarizing-threshold-bracket/) gives unrestricted tests at six and seven uses, a certificate through twelve uses and a sharp one- and two-use criterion alongside a fixed half-erasure channel. The finite-use tests leave the capacity threshold open. The [previous version](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/799253dc6cf05362b1425cb11434c78d2b7e05ef/problems/depolarizing-threshold-bracket) preserves the earlier statements. The new version retains every earlier Lean result.

We added the dated December references for the capacity estimates and the separate finite-use thresholds, including the version of Goel’s preprint cited in the comparison. Thanks to [Daniel Ari Friedman](https://github.com/docxology) for his chronology and source corrections in [#86](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/86) and [#123](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/123), and for pointing out the ambiguity in the scope of the corrections log in [#261](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/261) and [#262](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/262).

### Lean build configuration

We removed two obsolete G₁ paths and collected the build settings for large proofs in [one place](.github/workflows/lean.yml). The verification plan checks the listed project paths and module names. Thanks to [Daniel Ari Friedman](https://github.com/docxology) for [#83](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/83) and the cleanup proposed in [#107](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/107).

### Five expanded studies

[Revision 799253d](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/799253dc6cf05362b1425cb11434c78d2b7e05ef) updated five papers, five guides and their Lean projects.

The [previous snapshot](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/b812c16d68f9b6c5d3fe2bb81fe4b2dcaa0fe3a6) preserves the earlier papers and formalizations. These revisions retain all previous Lean modules and add 450. The catalogue count is unchanged.

- [Rota’s basis conjecture](problems/binary-rota-basis-ranks-four-five/) now includes constructions with two free rows and a separate analysis of order six. The general rank-five reduction remains conditional.
- [Hadwiger’s conjecture and plane colouring](problems/hadwiger-matching-reduction-plane-seven/) now includes connected matching bounds through dimension 17 and additional criteria for colourings of the plane. We made the dimension restrictions and the distinction between arbitrarily large orders and every sufficiently large order explicit.
- [Thrackle patterns](problems/thrackle-pattern-laws-even-eight/) now includes parity and rank laws for even figure-eights. We distinguish the conjecture from the statements proved in Lean and give the updated bounds for drawings with their sources.
- [Powers of seven](problems/zaremba-bound-five-powers-of-seven/) now characterizes odd folds with connectors from two to five. Theorem 24 rules out the hypotheses of the earlier Theorem 16. That implication gives no construction for the general conjecture.
- [The three-dimensional Lieb–Thirring sum](problems/lieb-thirring-sum-three/) now covers cube wells and both directions of the duality. The strict oscillator deficit requires positive energy. The historical conjecture is due to Lieb and Thirring. The linked survey is by Schimmer.

We thank [Daniel Ari Friedman](https://github.com/docxology) for pointing out omissions in the summaries, formalization notes and literature references.

### Statements and hypotheses

[Revision b812c16](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/b812c16d68f9b6c5d3fe2bb81fe4b2dcaa0fe3a6) corrected explanatory text in two papers, on Rota’s conjecture and mutually unbiased bases, and in their two guides plus the Toeplitz guide. The other 399 PDF changes concerned metadata. The Lean statements and proof sources stayed unchanged.

We corrected the error bound for Witsenhausen's three-level strategy to add the contributions of overlapping events. We separated connected and disconnected graphs in the tree-cover argument. In the Toeplitz study we restored the sign condition on the perturbation estimate, the exceptional cases for the decay exponent and the two cases of the projection argument.

The output-feedback and half-graph summaries now specify the constructions that witness existence. We restored the shifted weight-one row in the exact-query condition, the hypotheses of the parity and residue tests for mutually unbiased bases, and the conditions on coordinates and marks in the binary basis study. The latter now distinguishes the vector theorem from its matroid consequence and identifies both assumptions in rank five.

We also corrected the catalogue descriptions of sectorial products, Foguel–Hankel operators, Chebyshev centers, representation rates, smooth totients, Gram forms, orthonormal bases and bipartite moves. We aligned the Casas–Alvero notation and the chronology of the tree-cover papers. These edits leave the Lean statements and proofs unchanged.

### Records and verification instructions

The [publication history](PUBLICATION_HISTORY.md) distinguishes the November checks from the first GitHub publication and traces the 13 withdrawals on 21 December to 9 entries on 23 December. The PDF author metadata now consistently identifies SOTA PROJECT. We removed build timestamps, including the fixed dates in older PDFs. The build examples include the Mathlib cache step and the catalogue example checks out a tagged snapshot.

Thanks to [Daniel Ari Friedman (@docxology)](https://github.com/docxology) for the reports and proposed corrections.

### Verification and autonomous research

Thanks to [Daniel Ari Friedman (@docxology)](https://github.com/docxology) for raising [#1](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/1) and [#2](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/2).

All 202 guides now describe Lean verification and link to the accompanying Lean project. In the [previous revision](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/4ccbec3c3a2cd9d9ef536eb9841662b2ff3b2842), 195 guides used “independent audit” for checks conducted within the project. The other seven now include the same verification statement. The [README](README.md#autonomous-research) explains the work performed by Continuable Intelligence, the role of the team and the scope of internal checks.

The first 45 guides also described checks of the archived packages prepared for the [first batch of 45 records](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/dc2042a72892bfa7567084dca72cba2077774a04). At that time we rebuilt the extracted projects with pinned dependencies and checked their axiom dependencies. These records apply to the versions checked at the time. Readers can [rebuild the current projects](README.md#verify-a-result) and compare their formal statements with the papers.

The [guide update a6b1f8c](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/a6b1f8cfe97bb707b97c97eb2218d51ff49586b2) changed the 202 guides and repository documentation. That revision left the research papers and Lean sources unchanged.

### Contributor updates

[Daniel Ari Friedman (@docxology)](https://github.com/docxology) contributed the following four changes. The [combined changes](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/compare/d4a06d49ec8641a3e308f8447216cdc5d2685bb2...4ccbec3c3a2cd9d9ef536eb9841662b2ff3b2842) affect eight README files across six records. These four changes left the theorem statements, proofs, papers and guides unchanged.

#### Conway’s thrackle conjecture

The two verification tables now distinguish the definition of Conway’s thrackle conjecture from the statements proved in Theorem 1. The conjecture remains open in this package.

[Issue #54](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/54) · [PR #85](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/85) · [c47655f](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/c47655f4a3a20a84c62339b45d2ba519f72cb959) · [Verification](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/actions/runs/52166551930)

#### Links to formal statements

Three records now link directly to five headline Lean declarations and include the Mathlib cache command in their build instructions. This update covers direct lifts of flow moves, exact mass closure and fixed signal realization.

[Issue #41](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/41) · [Issue #68](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/68) · [PR #103](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/103) · [0c444af](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/0c444af5e580929ba700117827f77d0a38aa30d6) · [Verification](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/actions/runs/52166618315)

#### G₁ stability and Zames–Falb multipliers

The G1Odd and G1Window projects now each have a README with the mathematical scope, build instructions and Lean entry point.

[Issue #67](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/67) · [PR #104](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/104) · [a74e1c6](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/a74e1c6dfa3dadd40ec59bb20ecda87ad50455b3) · [Verification](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/actions/runs/52166673788)

#### Hamiltonian Cayley graphs

The Hamiltonian Cayley graph record now links four arXiv identifiers to the cited papers. This change covers that record only.

[Issue #62](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/62) · [PR #128](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/128) · [4ccbec3](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/4ccbec3c3a2cd9d9ef536eb9841662b2ff3b2842) · [Verification](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/actions/runs/52166729509)

GitHub Actions reused the existing verification of all 210 Lean projects after each merge. No proof required rebuilding.
