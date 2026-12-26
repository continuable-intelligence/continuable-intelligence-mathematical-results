# Shared Lean files and repeated headline declarations

This map records cross-record duplication in the Lean projects of the catalogue. The figures below were pinned on snapshot commit `d4a06d4` (202 problem directories).

## Methodology and reproducer

The scan hashes every `problems/**/*.lean` file by content (SHA-256), groups files by hash, and retains hashes that occur under more than one problem directory. A separate declaration scan locates the three exposed repeated headline declarations.

```bash
git clone https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results.git
cd continuable-intelligence-mathematical-results
python3 - <<'PY'
import hashlib, pathlib, collections
root=pathlib.Path('problems')
by=collections.defaultdict(set); files=collections.defaultdict(int)
for p in root.rglob('*.lean'):
    rid=p.relative_to(root).parts[0]; h=hashlib.sha256(p.read_bytes()).hexdigest(); by[h].add(rid); files[h]+=1
cross=[h for h,v in by.items() if len(v)>1]
print('groups',len(cross),'files',sum(files[h] for h in cross),'records',len(set().union(*[by[h] for h in cross])))
for a,b in [('exact-query-all-gaps','exact-query-unbalance-eight'),('harmonic-interval-value-two-count','harmonic-interval-value-two'),('qubit-mub-blocks','qubit-mub-incompatibility'),('g1-stability-and-zames-falb','g1-absolute-stability-interval'),('two-column-equality','seidel-volume-sampling')]:
    ha={hashlib.sha256(p.read_bytes()).hexdigest() for p in (root/a/'lean').rglob('*.lean')}
    hb={hashlib.sha256(p.read_bytes()).hexdigest() for p in (root/b/'lean').rglob('*.lean')}
    print(a,b,'shared hashes',len(ha&hb))
PY
rg -n 'theorem robustlyStable_of_cert9|theorem layer_hamiltonian |theorem main ' problems --glob '*.lean'
```

Output summary at `d4a06d4`: **177 cross-record identical-`.lean` hash groups, covering 428 files across 43 records** (of 202 records). The 177 groups induce **88 record pairs** sharing at least one file. The five query pairs reported `shared hashes 25`, `9`, `21`, `18`, and `7`, respectively. (Including the 4 hash groups that occur only within a single record gives 181 groups / 436 files.)

## Named embedded and copied pairs

| Record A | Record B | Shared `.lean` files | Relationship |
|---|---|---:|---|
| [`exact-query-all-gaps`](problems/exact-query-all-gaps/) | [`exact-query-unbalance-eight`](problems/exact-query-unbalance-eight/) | 25 | A contains all 25 files of B's project; A's README:17,25 credits the earlier note and reproduces Theorem 3. |
| [`harmonic-interval-value-two-count`](problems/harmonic-interval-value-two-count/) | [`harmonic-interval-value-two`](problems/harmonic-interval-value-two/) | 9 | A contains all 9 files of B's project and adds the count theorem. |
| [`qubit-mub-blocks`](problems/qubit-mub-blocks/) | [`qubit-mub-incompatibility`](problems/qubit-mub-incompatibility/) | 21 | Shared `QubitMub` base project (21 files including Main/Statement); headline declarations differ. |
| [`g1-stability-and-zames-falb`](problems/g1-stability-and-zames-falb/) | [`g1-absolute-stability-interval`](problems/g1-absolute-stability-interval/) | 18 | 18 shared content hashes; the larger record embeds the `G1AbsStability` modules in both its `G1Odd` and `G1Window` roots. |
| [`two-column-equality`](problems/two-column-equality/) | [`seidel-volume-sampling`](problems/seidel-volume-sampling/) | 7 | A includes the `SeidelVolumeSampling` base modules (7 files including Main/Statement). |
| [`hamiltonian-cayley-p-times-two`](problems/hamiltonian-cayley-p-times-two/) | [`witte-pgroup-hamiltonian`](problems/witte-pgroup-hamiltonian/) | 4 | Shared `CayleyPGroupTimesTwo/Witte.lean` and companions, including the repeated `layer_hamiltonian` declaration. |

## Complete cross-record shared-hash map

The pair counts below are the number of distinct `.lean` content hashes shared by each record pair. The first table lists every pair with two or more shared files (17 pairs); the second covers all 71 pairs sharing exactly one file.

### Pairs sharing two or more files

| Record A | Record B | Shared files |
|---|---|---:|
| atomic-dual-ternary-sextics | order-convexity-of-exact-masses | 53 |
| order-convexity-of-exact-masses | positive-polynomial-adiabatic-reductions | 52 |
| atomic-dual-ternary-sextics | positive-polynomial-adiabatic-reductions | 50 |
| exact-query-all-gaps | exact-query-unbalance-eight | 25 |
| qubit-mub-blocks | qubit-mub-incompatibility | 21 |
| g1-absolute-stability-interval | g1-stability-and-zames-falb | 18 |
| exact-mass-closure | order-convexity-of-exact-masses | 13 |
| harmonic-interval-value-two | harmonic-interval-value-two-count | 9 |
| binary-tree-minors-in-bipartite-doubles | vertex-cover-reconfiguration-kernel | 8 |
| seidel-volume-sampling | two-column-equality | 7 |
| bipyramid-fuglede | five-point-fuglede | 4 |
| hamiltonian-cayley-p-times-two | witte-pgroup-hamiltonian | 4 |
| atomic-dual-ternary-sextics | sparse-moment-extensions | 3 |
| g1-stability-and-zames-falb | zames-falb-discrete-no-multiplier | 2 |
| graph-complement-nu | tree-cover-degeneracy | 2 |
| harmonic-valence-quadratic-pencils | wilmshurst-column-two-excess | 2 |
| partition-polytope-diameter | partition-polytope-distances | 2 |

### Pairs sharing exactly one file

The twelve `bcmp-*` records (`bcmp-k1-h1`, `bcmp-k2-gs-memory`, `bcmp-k3-theorem-r`, `bcmp-k4-compressed-gs`, `bcmp-k5-binary-simulation`, `bcmp-k6-profile-tower`, `bcmp-k7-hs-memory`, `bcmp-k8-residual-index`, `bcmp-k10-reset-uniformisation`, `bcmp-k11-landing-ambiguity`, `bcmp-k12-segment-coherence`, `bcmp-k14-public-bound`) form a complete graph of 66 pairs, each pair sharing 1 file.

The remaining 5 single-file pairs are:

| Record A | Record B | Shared files |
|---|---|---:|
| g1-absolute-stability-interval | kalman-discrete-period-three | 1 |
| g1-stability-and-zames-falb | kalman-discrete-period-three | 1 |
| g1-stability-and-zames-falb | zames-falb-two-frequencies | 1 |
| harmonic-valence-column-two | harmonic-valence-quadratic-pencils | 1 |
| zames-falb-discrete-no-multiplier | zames-falb-two-frequencies | 1 |

All 88 record pairs in the map share the 177 distinct cross-record hashes reported above.

## Repeated headline declarations

Three documented headline declarations are repeated under two record ids each:

1. **`G1AbsStability.robustlyStable_of_cert9`**
   - [`problems/g1-absolute-stability-interval/lean/G1AbsStability/StrictLMI.lean:207`](problems/g1-absolute-stability-interval/lean/G1AbsStability/StrictLMI.lean#L207)
   - [`problems/g1-stability-and-zames-falb/lean/G1Window/G1AbsStability/StrictLMI.lean:207`](problems/g1-stability-and-zames-falb/lean/G1Window/G1AbsStability/StrictLMI.lean#L207)
2. **`CayleyPGroupTimesTwo.layer_hamiltonian`**
   - [`problems/hamiltonian-cayley-p-times-two/lean/CayleyPGroupTimesTwo/Witte.lean:465`](problems/hamiltonian-cayley-p-times-two/lean/CayleyPGroupTimesTwo/Witte.lean#L465)
   - [`problems/witte-pgroup-hamiltonian/lean/CayleyPGroupTimesTwo/Witte.lean:466`](problems/witte-pgroup-hamiltonian/lean/CayleyPGroupTimesTwo/Witte.lean#L466)
3. **`ExactUnbalanceEight.main`**
   - [`problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Main.lean:79`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Main.lean#L79)
   - [`problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Main.lean:79`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Main.lean#L79)

These duplicates should be weighed when treating the 202 catalogue entries as independent proof bases.
