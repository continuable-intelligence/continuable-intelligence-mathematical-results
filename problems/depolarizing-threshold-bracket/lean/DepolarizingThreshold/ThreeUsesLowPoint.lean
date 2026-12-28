import DepolarizingThreshold.ThreeUsesDecomposable

/-! Three uses of the depolarizing channel pass the symmetrized Schwarz test at `p = 23/100`.

The point: `300` times the site kernel of `D_p` is
`(300 - 400 p) [y = a][y' = b] + 200 p [y = y'][a = b]`, integral exactly when `200 p` is an
integer; `23/100 = 46/200` is the least such point above the opening point of the decomposable
class at three uses (about `0.229240`, from a numerical convex program), and there the kernel is
`208 [y = a][y' = b] + 46 [y = y'][a = b]` (`η = 52/75`).

The law is the one of `ThreeUsesDecomposable`: the Schwarz form of three uses is `zᴴ W z` in
`z = x ⊗ conj L` with `W = w₁^{⊗3} + w₂^{⊗3} - 2 w₃^{⊗3}`, every site matrix lies in the
commutant spanned by the five basis elements `siteBasis`, and `W = P + Γ^{⊗3} Q` with `P`, `Q`
weighted sums of squares of label combinations. The parts free of `p` (site maps, basis, the
`Γ` table `nine_swap`, the Gram split `siteGram_split`, the expansion lemmas) are imported; the
kernel, the site coefficients and the certificate are those of `p = 23/100`. The law
`schwarz_form_identity_low` gives
`729 · 300⁶ F(x, L) = Σ_k p_k |u_k|² + Σ_k 729 q_k |u'_k|²` with nonnegative weights. The
certificate is one fixed rational object (26 + 26 weighted label vectors, found by a numerical
convex program, rounded exactly and checked here by the kernel).

Consumers: `schwarzTest_three_lowPoint` and `schwarzTest_three_of_lowPoint_le` (every
`p ∈ [23/100, 3/4]`, by monotonicity in `p`).

Tactic marks: `decide +kernel` 6 uses, each on one fixed table of the certificate
(`nine_lowSiteOne`, `nine_lowSiteTwo`, `lowSiteThree_basis`, `lowQTab_gram`, `lowCoefW_split`,
`lowWeights_nonneg`); `fin_cases` 1 site (`scaleKernel_lowPoint`: 4 nested `fin_cases` on
`Fin 2`, 16 cases of one fixed identity); `omega`: none.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- `300` times the site kernel of `D_{23/100}`: `208 [y = a][y' = b] + 46 [y = y'][a = b]`. -/
def lowKernel (y y' a b : Fin 2) : ℤ :=
  (if y = a ∧ y' = b then 208 else 0) + (if y = y' ∧ a = b then 46 else 0)

/-- The site matrix of `x ⊗ conj L ↦ xᴴ Φ(L Lᴴ) x` (times `300`). -/
def lowSiteOne (σ τ : SitePoint) : ℤ := if σ.2.2 = τ.2.2 then lowKernel σ.2.1 τ.2.1 σ.1 τ.1 else 0

/-- The site matrix of `x ⊗ conj L ↦ xᴴ Φ(Lᴴ L) x` (times `300`). -/
def lowSiteTwo (σ τ : SitePoint) : ℤ := if σ.2.1 = τ.2.1 then lowKernel τ.2.2 σ.2.2 σ.1 τ.1 else 0

/-- The site matrix of `x ⊗ conj L ↦ |Φ(L)ᴴ x|²` (times `300²`). -/
def lowSiteThree (σ τ : SitePoint) : ℤ :=
  ∑ c, lowKernel σ.2.1 σ.2.2 σ.1 c * lowKernel τ.2.1 τ.2.2 τ.1 c

/-- `9 w₁ = Σ_g lowCoefOne g C_g`. -/
def lowCoefOne : Fin 5 → ℤ := ![2148, -138, -138, 276, 46]

/-- `9 w₂ = Σ_g lowCoefTwo g C_g`. -/
def lowCoefTwo : Fin 5 → ℤ := ![-348, 1110, 1110, -348, 254]

/-- `w₃ = Σ_g lowCoefThree g C_g`. -/
def lowCoefThree : Fin 5 → ℤ := ![43264, 9568, 9568, 2116, 0]

/-- The coefficient of `⊗ C_f` in `9³ 300⁶ W`. -/
def lowCoefW (f : Fin 3 → Fin 5) : ℤ :=
  300 ^ 3 * ∏ i, lowCoefOne (f i) + 300 ^ 3 * ∏ i, lowCoefTwo (f i) - 1458 * ∏ i, lowCoefThree (f i)

/-- The weights of the first square sum (fixed certificate data). -/
def lowPWeight : Fin 26 → ℚ :=
  ![147389853303318528, 1276040463555016829484144000 / 98721127309,
  118289093654563542511557627806208000 / 12155544729795542119,
  24704751632755106369726790637500 / 382042097919090947,
  6770296953602304660868438179730944000 / 33470171054893537732699,
  1213431882294216197818241884691411767374146400000 / 20640427774003934024145945171865201,
  215648345505429324729965063900333030400000 / 3698110034584538725376218483, 6073541247594240,
  8182875929674823766792000 / 19526560081, 17507302524540240149541032064000 / 467699813081551427,
  92088110804622219061617600000 / 10688563116019151, 6073541247594240,
  8182875929674823766792000 / 19526560081, 17507302524540240149541032064000 / 467699813081551427,
  92088110804622219061617600000 / 10688563116019151, 159701470801920,
  153017065682161704000 / 96270659, 6073541247594240, 8182875929674823766792000 / 19526560081,
  17507302524540240149541032064000 / 467699813081551427,
  92088110804622219061617600000 / 10688563116019151, 159701470801920,
  153017065682161704000 / 96270659, 159701470801920, 153017065682161704000 / 96270659,
  299076399360]

/-- The vectors of the first square sum, by label string (fixed certificate data). -/
def lowPVec : Fin 26 → Fin 3 → Fin 3 → Fin 3 → ℚ :=
  ![![![![1, -133148333393 / 394884509236, 0], ![-133148333393 / 394884509236,
  61371948293 / 789769018472, 0], ![0, 0, 0]], ![![-133148333393 / 394884509236,
  61371948293 / 789769018472, 0], ![61371948293 / 789769018472, 1277635763 / 112824145496, 0], ![0,
  0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 1, 0],
  ![-6042871163090086967 / 12155544729795542119, -7566095798121712637 / 24311089459591084238, 0],
  ![0, 0, 0]], ![![-6042871163090086967 / 12155544729795542119,
  -7566095798121712637 / 24311089459591084238, 0], ![15024799176236373739 / 24311089459591084238,
  18795008195841675 / 24311089459591084238, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0,
  0]]], ![![![0, 0, 0], ![1, -7566095798121712637 / 12225347133410910304, 0], ![0, 0, 0]],
  ![![-6042871163090086967 / 6112673566705455152,
  231145517444551817519271103 / 375606785216187644514167136, 0],
  ![-1987231208377812653913985 / 375606785216187644514167136,
  18795008195841675 / 12225347133410910304, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0,
  0]]], ![![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]],
  ![![269991877958078681455262 / 502052565823403065990485,
  -163028440977478862640031 / 502052565823403065990485, 0],
  ![-163028440977478862640031 / 502052565823403065990485,
  -155495811423742340719027 / 502052565823403065990485, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![1,
  -3630382147899575337964786949 / 8061720004575217979429153068, 0],
  ![-3630382147899575337964786949 / 8061720004575217979429153068,
  807476073377885421553749341 / 4030860002287608989714576534, 0], ![0, 0, 0]], ![![0, 0, 0], ![0,
  0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 0],
  ![-332749967703070264338358051 / 3698110034584538725376218483,
  -1682680033440734230518930216 / 3698110034584538725376218483, 0], ![0, 0, 0]], ![![0, 0, 0], ![0,
  0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![1, -1 / 2, 0], ![0,
  0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 1], ![0, 0,
  6755286329 / 39053120162], ![0, 0, 0]], ![![0, 0, 6755286329 / 39053120162], ![0, 0,
  -3783463316 / 19526560081], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0],
  ![0, 0, 1], ![0, 0, 0]], ![![0, 0, -446322686849513125 / 467699813081551427], ![0, 0,
  -7422108969401666 / 467699813081551427], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]],
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 1], ![0, 0,
  -3711054484700833 / 10688563116019151], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]],
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![1, 6755286329 / 39053120162, 0]], ![![0,
  0, 0], ![0, 0, 0], ![6755286329 / 39053120162, -3783463316 / 19526560081, 0]], ![![0, 0, 0], ![0,
  0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 0],
  ![-446322686849513125 / 467699813081551427, -7422108969401666 / 467699813081551427, 0]], ![![0,
  0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0,
  0], ![1, -3711054484700833 / 10688563116019151, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]],
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]], ![![0, 0, 0], ![0, 0, 0], ![0,
  0, -186658301 / 770165272]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]],
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![1,
  6755286329 / 39053120162, 0], ![6755286329 / 39053120162, -3783463316 / 19526560081, 0], ![0, 0,
  0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 1,
  0], ![-446322686849513125 / 467699813081551427, -7422108969401666 / 467699813081551427, 0], ![0,
  0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0,
  0, 0], ![1, -3711054484700833 / 10688563116019151, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]],
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 1],
  ![0, 0, -186658301 / 770165272], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0,
  0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![1,
  -186658301 / 770165272, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
  ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]]]

/-- The weights of the second square sum (fixed certificate data). -/
def lowQWeight : Fin 26 → ℚ :=
  ![370581023600640, 389340359750025000000 / 8273789, 2357904313698053400000000 / 64088948107,
  12893375843027185500000 / 17077279009, 3138213969994312800000000 / 11790924410633,
  39818451688846621128000000 / 1698610327837571, 116645841965377512000000 / 5004334873759,
  7955820000000, 923667705000000 / 1637, 19124002800000000 / 2280661, 63592000000 / 21,
  7955820000000, 923667705000000 / 1637, 19124002800000000 / 2280661, 63592000000 / 21,
  96120000000, 27360000000 / 89, 7955820000000, 923667705000000 / 1637,
  19124002800000000 / 2280661, 63592000000 / 21, 96120000000, 27360000000 / 89, 96120000000,
  27360000000 / 89, 40000000]

/-- The vectors of the second square sum, by label string (fixed certificate data). -/
def lowQVec : Fin 26 → Fin 3 → Fin 3 → Fin 3 → ℚ :=
  ![![![![1, -6155753 / 198570936, 0], ![-6155753 / 198570936, -11349137 / 397141872, 0], ![0, 0,
  0]], ![![-6155753 / 198570936, -11349137 / 397141872, 0], ![-11349137 / 397141872,
  -7795133 / 132380624, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 1, 0],
  ![-29934390089 / 64088948107, 81197557787 / 640889481070, 0], ![0, 0, 0]],
  ![![-29934390089 / 64088948107, 81197557787 / 640889481070, 0], ![-35269789241 / 128177896214,
  -3573504507 / 640889481070, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0,
  0], ![1, 81197557787 / 341545580180, 0], ![0, 0, 0]], ![![-29934390089 / 34154558018,
  -89352644165269 / 323443664430460, 0], ![-755720666577 / 323443664430460,
  -3573504507 / 341545580180, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0,
  0], ![0, 1, 0], ![0, 0, 0]], ![![-39009454248010 / 11790924410633,
  2135693882857 / 35372773231899, 0], ![2135693882857 / 35372773231899,
  9435010187201 / 35372773231899, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0,
  0, 0], ![0, 0, 0], ![0, 0, 0]], ![![1, -2120580706061 / 53810253257790, 0],
  ![-2120580706061 / 53810253257790, -22663965216773 / 107620506515580, 0], ![0, 0, 0]], ![![0, 0,
  0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 0],
  ![-376690452020 / 5004334873759, -4627644421739 / 10008669747518, 0], ![0, 0, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![1, -1 / 2, 0],
  ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 1], ![0, 0, -1063 / 3274], ![0,
  0, 0]], ![![0, 0, -1063 / 3274], ![0, 0, 337 / 4911], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0,
  0, 0]]], ![![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 0, -2263651 / 2280661], ![0, 0,
  -544 / 2280661], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]], ![![0, 0, 1], ![0, 0, -272 / 8505], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0,
  0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 0,
  0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![1, -1063 / 3274, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![-1063 / 3274, 337 / 4911, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0,
  0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 0], ![-2263651 / 2280661, -544 / 2280661, 0]],
  ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![1, -272 / 8505, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0,
  0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0,
  0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, -15 / 178]],
  ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 1]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0,
  0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![1, -1063 / 3274, 0], ![-1063 / 3274,
  337 / 4911, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]], ![![0, 1, 0], ![-2263651 / 2280661, -544 / 2280661, 0], ![0, 0, 0]]], ![![![0, 0,
  0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![1,
  -272 / 8505, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]], ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
  ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 1], ![0, 0, -15 / 178], ![0, 0, 0]]], ![![![0,
  0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 1],
  ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
  ![![0, 0, 0], ![0, 0, 0], ![1, -15 / 178, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0,
  0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]], ![![![0, 0, 0], ![0, 0,
  0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]]]

/-- The coefficients of the second Gram operator, by basis string (fixed certificate data). -/
def lowQTab : Fin 5 → Fin 5 → Fin 5 → ℚ :=
  ![![![370581023600640, -11488112478720, -11488112478720, 47413215682560, 7955820000000],
  ![-11488112478720, -10590106717440, -21623084317440, 6290197845120, -2583090000000],
  ![-11488112478720, -21623084317440, -10590106717440, 6290197845120, -2583090000000],
  ![47413215682560, 6290197845120, 6290197845120, 3892348650240, 1402920000000], ![7955820000000,
  -2583090000000, -2583090000000, 1402920000000, 96120000000]], ![![-11488112478720,
  -10590106717440, -21623084317440, 6290197845120, -2583090000000], ![-10590106717440,
  -21821383514880, -12620062154880, 414085530240, 545940000000], ![-21623084317440,
  -12620062154880, -12620062154880, -1312711349760, 278640000000], ![6290197845120, 414085530240,
  -1312711349760, 700216980480, -177390000000], ![-2583090000000, 545940000000, 278640000000,
  -177390000000, -8100000000]], ![![-11488112478720, -21623084317440, -10590106717440,
  6290197845120, -2583090000000], ![-21623084317440, -12620062154880, -12620062154880,
  -1312711349760, 278640000000], ![-10590106717440, -12620062154880, -21821383514880, 414085530240,
  545940000000], ![6290197845120, -1312711349760, 414085530240, 700216980480, -177390000000],
  ![-2583090000000, 278640000000, 545940000000, -177390000000, -8100000000]], ![![47413215682560,
  6290197845120, 6290197845120, 3892348650240, 1402920000000], ![6290197845120, 414085530240,
  -1312711349760, 700216980480, -177390000000], ![6290197845120, -1312711349760, 414085530240,
  700216980480, -177390000000], ![3892348650240, 700216980480, 700216980480, 1366783320960,
  40500000000], ![1402920000000, -177390000000, -177390000000, 40500000000, 990000000]],
  ![![7955820000000, -2583090000000, -2583090000000, 1402920000000, 96120000000], ![-2583090000000,
  545940000000, 278640000000, -177390000000, -8100000000], ![-2583090000000, 278640000000,
  545940000000, -177390000000, -8100000000], ![1402920000000, -177390000000, -177390000000,
  40500000000, 990000000], ![96120000000, -8100000000, -8100000000, 990000000, 40000000]]]


open Matrix
open scoped ComplexOrder

/-! ### The kernel of three uses -/

/-- `χ_{52/75} = k/300` with `k = lowKernel`, one fixed identity on `Fin 2⁴` (16 cases). -/
theorem scaleKernel_lowPoint (y y' a b : Fin 2) :
    scaleKernel (1 - 4 * (23 / 100) / 3) y y' a b = (lowKernel y y' a b : ℂ) / 300 := by
  fin_cases y <;> fin_cases y' <;> fin_cases a <;> fin_cases b <;>
    simp [scaleKernel, lowKernel] <;> norm_num

/-- The kernel of three uses of `D_{23/100}`. -/
theorem prod_heisKernel_lowPoint (y y' a b : Fin 3 → Fin 2) :
    ∏ i, heisKernel (depolarizing (23 / 100)) (y i) (y' i) (a i) (b i) =
      (∏ i, (lowKernel (y i) (y' i) (a i) (b i) : ℂ)) / 300 ^ 3 := by
  simp only [heisKernel_depolarizing (show (0 : ℝ) ≤ 23 / 100 by norm_num)
    (show (23 / 100 : ℝ) ≤ 1 by norm_num), scaleKernel_lowPoint, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The quadratic form of `Φ(X)` for three uses of `D_{23/100}`, in kernel form. -/
theorem dot_adjointMap_lowPoint (X : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ)
    (x : (Fin 3 → Fin 2) → ℂ) :
    (300 : ℂ) ^ 3 * (star x ⬝ᵥ (adjointMap (krausPow (depolarizing (23 / 100)) 3) X *ᵥ x)) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * X y y' *
        ∏ i, (lowKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  simp only [dotProduct, mulVec, adjointMap_krausPow_apply, prod_heisKernel_lowPoint, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- The form of `lowSiteOne` is `300³ xᴴ Φ(L Lᴴ) x` in kernel form. -/
theorem form_lowSiteOne (x : (Fin 3 → Fin 2) → ℂ) (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) :
    star (liftConj x L) ⬝ᵥ (tensorMat (fun _ σ τ => (lowSiteOne σ τ : ℂ)) *ᵥ liftConj x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (L * Lᴴ) y y' *
        ∏ i, (lowKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  have hp : ∀ a y w b y' w' : Fin 3 → Fin 2,
      ∏ i, (lowSiteOne (a i, y i, w i) (b i, y' i, w' i) : ℂ) =
        if w = w' then ∏ i, (lowKernel (y i) (y' i) (a i) (b i) : ℂ) else 0 := by
    intro a y w b y' w'
    simp only [lowSiteOne, Int.cast_ite, Int.cast_zero, Fintype.prod_ite_zero, ← funext_iff]
  simp only [dotProduct, mulVec, tensorMat, of_apply, Pi.star_apply, sum_sitePoints, liftConj]
  simp only [hp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_perm_one]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [star_mul', star_star]
  ring

/-- The form of `lowSiteTwo` is `300³ xᴴ Φ(Lᴴ L) x` in kernel form. -/
theorem form_lowSiteTwo (x : (Fin 3 → Fin 2) → ℂ) (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) :
    star (liftConj x L) ⬝ᵥ (tensorMat (fun _ σ τ => (lowSiteTwo σ τ : ℂ)) *ᵥ liftConj x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (Lᴴ * L) y y' *
        ∏ i, (lowKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  have hp : ∀ a y w b y' w' : Fin 3 → Fin 2,
      ∏ i, (lowSiteTwo (a i, y i, w i) (b i, y' i, w' i) : ℂ) =
        if y = y' then ∏ i, (lowKernel (w' i) (w i) (a i) (b i) : ℂ) else 0 := by
    intro a y w b y' w'
    simp only [lowSiteTwo, Int.cast_ite, Int.cast_zero, Fintype.prod_ite_zero, ← funext_iff]
  simp only [dotProduct, mulVec, tensorMat, of_apply, Pi.star_apply, sum_sitePoints', liftConj]
  simp only [hp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_perm_two]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w' _ =>
    Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [star_mul', star_star]
  ring

/-- The site product of the kernel of `D_{23/100}` (times `300³`), from site points to outputs. -/
noncomputable def lowKernelMat : Matrix (Fin 3 → Fin 2) (Fin 3 → SitePoint) ℂ :=
  tensorMat fun _ c σ => (lowKernel σ.2.1 σ.2.2 σ.1 c : ℂ)

/-- `300³ Φ(L)ᴴ x = lowKernelMat (x ⊗ conj L)`. -/
theorem conjTranspose_adjointMap_mulVec_low (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ)
    (x : (Fin 3 → Fin 2) → ℂ) :
    (300 : ℂ) ^ 3 • ((adjointMap (krausPow (depolarizing (23 / 100)) 3) L)ᴴ *ᵥ x) =
      lowKernelMat *ᵥ liftConj x L := by
  funext c
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, conjTranspose_apply,
    adjointMap_krausPow_apply, prod_heisKernel_lowPoint, lowKernelMat, tensorMat, of_apply,
    sum_sitePoints, liftConj, star_sum, star_mul', star_div₀, star_prod, star_intCast, star_pow,
    star_ofNat, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun w _ => ?_
  ring

/-- The form of `lowSiteThree` is `300⁶ |Φ(L)ᴴ x|²`. -/
theorem form_lowSiteThree (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) (x : (Fin 3 → Fin 2) → ℂ) :
    (300 : ℂ) ^ 6 * (star x ⬝ᵥ ((adjointMap (krausPow (depolarizing (23 / 100)) 3) L *
        (adjointMap (krausPow (depolarizing (23 / 100)) 3) L)ᴴ) *ᵥ x)) =
      star (liftConj x L) ⬝ᵥ (tensorMat (fun _ σ τ => (lowSiteThree σ τ : ℂ)) *ᵥ liftConj x L) := by
  set M := adjointMap (krausPow (depolarizing (23 / 100)) 3) L
  have h1 : star x ⬝ᵥ ((M * Mᴴ) *ᵥ x) = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
    rw [star_mulVec_dot_mulVec, conjTranspose_conjTranspose]
  have h2 : lowKernelMatᴴ * lowKernelMat = tensorMat (fun _ σ τ => (lowSiteThree σ τ : ℂ)) := by
    rw [lowKernelMat, tensorMat_conjTranspose_mul]
    congr 1
    funext i σ τ
    simp [lowSiteThree, star_intCast]
  rw [h1, ← h2, ← star_mulVec_dot_mulVec, ← conjTranspose_adjointMap_mulVec_low]
  simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, star_pow, star_ofNat]
  ring

/-- `300³ xᴴ Φ(L Lᴴ + Lᴴ L) x` as the sum of the two forms. -/
theorem form_lowSiteOne_add_lowSiteTwo (x : (Fin 3 → Fin 2) → ℂ)
    (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) :
    (300 : ℂ) ^ 3 * (star x ⬝ᵥ
        (adjointMap (krausPow (depolarizing (23 / 100)) 3) (L * Lᴴ + Lᴴ * L) *ᵥ x)) =
      star (liftConj x L) ⬝ᵥ (tensorMat (fun _ σ τ => (lowSiteOne σ τ : ℂ)) *ᵥ liftConj x L) +
      star (liftConj x L) ⬝ᵥ (tensorMat (fun _ σ τ => (lowSiteTwo σ τ : ℂ)) *ᵥ liftConj x L) := by
  rw [dot_adjointMap_lowPoint, form_lowSiteOne, form_lowSiteTwo]
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-! ### The certificate -/

/-- The labels of the first square sum as functions of the label string. -/
def lowPVecAt (k : Fin 26) (ι : Fin 3 → Fin 3) : ℚ := lowPVec k (ι 0) (ι 1) (ι 2)

/-- The labels of the second square sum as functions of the label string. -/
def lowQVecAt (k : Fin 26) (ι : Fin 3 → Fin 3) : ℚ := lowQVec k (ι 0) (ι 1) (ι 2)

/-- The coefficients of the second Gram operator as functions of the basis string. -/
def lowQTabAt (e : Fin 3 → Fin 5) : ℚ := lowQTab (e 0) (e 1) (e 2)

/-- The squares of the first sum: `|Σ_ι p_k(ι) (⊗_i V_{ι_i}) (x ⊗ conj L)|²`. -/
noncomputable def lowFirstSquare (k : Fin 26) (x : (Fin 3 → Fin 2) → ℂ)
    (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) : ℂ :=
  star (labelMat (siteMapC 0) (fun ι => (lowPVecAt k ι : ℂ)) *ᵥ liftConj x L) ⬝ᵥ
    (labelMat (siteMapC 0) (fun ι => (lowPVecAt k ι : ℂ)) *ᵥ liftConj x L)

/-- The squares of the second sum: `|Σ_ι q_k(ι) (⊗_i V'_{ι_i}) (x ⊗ L)|²`. -/
noncomputable def lowSecondSquare (k : Fin 26) (x : (Fin 3 → Fin 2) → ℂ)
    (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) : ℂ :=
  star (labelMat (siteMapC 1) (fun ι => (lowQVecAt k ι : ℂ)) *ᵥ liftPlain x L) ⬝ᵥ
    (labelMat (siteMapC 1) (fun ι => (lowQVecAt k ι : ℂ)) *ᵥ liftPlain x L)

/-- The decomposition law: the site identities, the Gram identity of the second operator and the
coefficient identity give `729 · 300⁶ xᴴ (Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ) x` as a sum of squares
with the weights `lowPWeight` and `729 lowQWeight`. -/
theorem schwarz_form_identity_low
    (h1 : ∀ σ τ : SitePoint, 9 * lowSiteOne σ τ = ∑ g, lowCoefOne g * siteBasis 0 g σ τ)
    (h2 : ∀ σ τ : SitePoint, 9 * lowSiteTwo σ τ = ∑ g, lowCoefTwo g * siteBasis 0 g σ τ)
    (h3 : ∀ σ τ : SitePoint, lowSiteThree σ τ = ∑ g, lowCoefThree g * siteBasis 0 g σ τ)
    (hs : ∀ side : Fin 2, ∀ a b : Fin 3, ∀ σ τ : SitePoint, siteGram side a b σ τ =
      ∑ g, if pairOne g = a ∧ pairTwo g = b then siteBasis side g σ τ else 0)
    (hg : ∀ e : Fin 5, ∀ σ τ : SitePoint,
      9 * siteBasis 1 e (σ.1, τ.2) (τ.1, σ.2) = ∑ g, gammaNine e g * siteBasis 0 g σ τ)
    (hq : ∀ e : Fin 3 → Fin 5, lowQTabAt e =
      ∑ k, lowQWeight k * lowQVecAt k (fun i => pairOne (e i)) *
        lowQVecAt k (fun i => pairTwo (e i)))
    (hc : ∀ f : Fin 3 → Fin 5, (lowCoefW f : ℚ) =
      ∑ k, lowPWeight k * lowPVecAt k (fun i => pairOne (f i)) *
          lowPVecAt k (fun i => pairTwo (f i)) +
        ∑ e : Fin 3 → Fin 5, lowQTabAt e * ∏ i, (gammaNine (e i) (f i) : ℚ))
    (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) (x : (Fin 3 → Fin 2) → ℂ) :
    (729 * 300 ^ 6 : ℂ) * (star x ⬝ᵥ
        ((adjointMap (krausPow (depolarizing (23 / 100)) 3) (L * Lᴴ + Lᴴ * L) -
          (2 : ℂ) • (adjointMap (krausPow (depolarizing (23 / 100)) 3) L *
            (adjointMap (krausPow (depolarizing (23 / 100)) 3) L)ᴴ)) *ᵥ x)) =
      ∑ k, (lowPWeight k : ℂ) * lowFirstSquare k x L +
        ∑ k, ((729 * lowQWeight k : ℚ) : ℂ) * lowSecondSquare k x L := by
  set z := liftConj x L
  have e1 : (9 : ℂ) ^ 3 * (star z ⬝ᵥ (tensorMat (fun _ σ τ => (lowSiteOne σ τ : ℂ)) *ᵥ z)) =
      ∑ f : Fin 3 → Fin 5, (∏ i, (lowCoefOne (f i) : ℂ)) * basisForm 0 z f :=
    form_expand 9 _ (fun _ g => (lowCoefOne g : ℂ)) (fun g σ τ => (siteBasis 0 g σ τ : ℂ))
      (fun _ σ τ => by exact_mod_cast h1 σ τ) z
  have e2 : (9 : ℂ) ^ 3 * (star z ⬝ᵥ (tensorMat (fun _ σ τ => (lowSiteTwo σ τ : ℂ)) *ᵥ z)) =
      ∑ f : Fin 3 → Fin 5, (∏ i, (lowCoefTwo (f i) : ℂ)) * basisForm 0 z f :=
    form_expand 9 _ (fun _ g => (lowCoefTwo g : ℂ)) (fun g σ τ => (siteBasis 0 g σ τ : ℂ))
      (fun _ σ τ => by exact_mod_cast h2 σ τ) z
  have e3 : (1 : ℂ) ^ 3 * (star z ⬝ᵥ (tensorMat (fun _ σ τ => (lowSiteThree σ τ : ℂ)) *ᵥ z)) =
      ∑ f : Fin 3 → Fin 5, (∏ i, (lowCoefThree (f i) : ℂ)) * basisForm 0 z f :=
    form_expand 1 _ (fun _ g => (lowCoefThree g : ℂ)) (fun g σ τ => (siteBasis 0 g σ τ : ℂ))
      (fun _ σ τ => by rw [one_mul]; exact_mod_cast h3 σ τ) z
  have hsum : ∑ f : Fin 3 → Fin 5, (lowCoefW f : ℂ) * basisForm 0 z f =
      300 ^ 3 * ∑ f : Fin 3 → Fin 5, (∏ i, (lowCoefOne (f i) : ℂ)) * basisForm 0 z f +
        300 ^ 3 * ∑ f : Fin 3 → Fin 5, (∏ i, (lowCoefTwo (f i) : ℂ)) * basisForm 0 z f -
        1458 * ∑ f : Fin 3 → Fin 5, (∏ i, (lowCoefThree (f i) : ℂ)) * basisForm 0 z f := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [lowCoefW]
    push_cast
    ring
  have hU12 := form_lowSiteOne_add_lowSiteTwo x L
  have hU3 := form_lowSiteThree L x
  have hΓ : ∀ e : Fin 3 → Fin 5, 729 * basisForm 1 (liftPlain x L) e =
      ∑ f : Fin 3 → Fin 5, (∏ i, (gammaNine (e i) (f i) : ℂ)) * basisForm 0 z f := by
    intro e
    rw [show (729 : ℂ) = 9 ^ 3 by norm_num, basisForm, swap_form]
    exact form_expand 9 _ (fun i g => (gammaNine (e i) g : ℂ))
      (fun g σ τ => (siteBasis 0 g σ τ : ℂ)) (fun i σ τ => by exact_mod_cast hg (e i) σ τ) z
  have hP : ∀ k, lowFirstSquare k x L = ∑ f : Fin 3 → Fin 5,
      ((lowPVecAt k (fun i => pairOne (f i)) * lowPVecAt k (fun i => pairTwo (f i)) : ℚ) : ℂ) *
        basisForm 0 z f := fun k => square_eq 0 (hs 0) (lowPVecAt k) z
  have hQ : ∀ k, lowSecondSquare k x L = ∑ e : Fin 3 → Fin 5,
      ((lowQVecAt k (fun i => pairOne (e i)) * lowQVecAt k (fun i => pairTwo (e i)) : ℚ) : ℂ) *
        basisForm 1 (liftPlain x L) e := fun k => square_eq 1 (hs 1) (lowQVecAt k) (liftPlain x L)
  have hL : (729 * 300 ^ 6 : ℂ) * (star x ⬝ᵥ
        ((adjointMap (krausPow (depolarizing (23 / 100)) 3) (L * Lᴴ + Lᴴ * L) -
          (2 : ℂ) • (adjointMap (krausPow (depolarizing (23 / 100)) 3) L *
            (adjointMap (krausPow (depolarizing (23 / 100)) 3) L)ᴴ)) *ᵥ x)) =
      ∑ f : Fin 3 → Fin 5, (lowCoefW f : ℂ) * basisForm 0 z f := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    linear_combination (729 * 300 ^ 3 : ℂ) * hU12 - 1458 * hU3 + 300 ^ 3 * e1 + 300 ^ 3 * e2 -
      1458 * e3 - hsum
  rw [hL]
  simp only [hP, hQ]
  rw [sum_mul_sum_comm, sum_mul_sum_comm]
  have hQ2 : ∑ e : Fin 3 → Fin 5, (∑ k, ((729 * lowQWeight k : ℚ) : ℂ) *
        ((lowQVecAt k (fun i => pairOne (e i)) * lowQVecAt k (fun i => pairTwo (e i)) : ℚ) : ℂ)) *
        basisForm 1 (liftPlain x L) e =
      ∑ f : Fin 3 → Fin 5, (∑ e : Fin 3 → Fin 5, (lowQTabAt e : ℂ) *
        ∏ i, (gammaNine (e i) (f i) : ℂ)) * basisForm 0 z f := by
    refine Eq.trans ?_ (sum_mul_sum_comm (fun e : Fin 3 → Fin 5 => (lowQTabAt e : ℂ))
      (fun e f : Fin 3 → Fin 5 => ∏ i, (gammaNine (e i) (f i) : ℂ)) fun f => basisForm 0 z f)
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hΓ e, hq e]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hQ2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← add_mul]
  congr 1
  have := hc f
  simp only [mul_assoc] at this
  exact_mod_cast this

/-! ### The fixed certificate, checked by the kernel -/

/-- `9 w₁` in the basis (fixed table, `decide +kernel`). -/
theorem nine_lowSiteOne :
    ∀ σ τ : SitePoint, 9 * lowSiteOne σ τ = ∑ g, lowCoefOne g * siteBasis 0 g σ τ := by
  decide +kernel

/-- `9 w₂` in the basis (fixed table, `decide +kernel`). -/
theorem nine_lowSiteTwo :
    ∀ σ τ : SitePoint, 9 * lowSiteTwo σ τ = ∑ g, lowCoefTwo g * siteBasis 0 g σ τ := by
  decide +kernel

/-- `w₃` in the basis (fixed table, `decide +kernel`). -/
theorem lowSiteThree_basis :
    ∀ σ τ : SitePoint, lowSiteThree σ τ = ∑ g, lowCoefThree g * siteBasis 0 g σ τ := by
  decide +kernel

/-- The Gram identity of the second operator (fixed certificate, `decide +kernel`). -/
theorem lowQTab_gram : ∀ e : Fin 3 → Fin 5, lowQTabAt e =
    ∑ k, lowQWeight k * lowQVecAt k (fun i => pairOne (e i)) *
      lowQVecAt k (fun i => pairTwo (e i)) := by
  decide +kernel

/-- The coefficient identity `W = P + Γ^{⊗3} Q` (fixed certificate, `decide +kernel`). -/
theorem lowCoefW_split : ∀ f : Fin 3 → Fin 5, (lowCoefW f : ℚ) =
    ∑ k, lowPWeight k * lowPVecAt k (fun i => pairOne (f i)) *
        lowPVecAt k (fun i => pairTwo (f i)) +
      ∑ e : Fin 3 → Fin 5, lowQTabAt e * ∏ i, (gammaNine (e i) (f i) : ℚ) := by
  decide +kernel

/-- The weights are nonnegative (fixed certificate, `decide +kernel`). -/
theorem lowWeights_nonneg : ∀ k, 0 ≤ lowPWeight k ∧ 0 ≤ lowQWeight k := by
  decide +kernel

/-- Three uses of `D_{23/100}` pass the symmetrized Schwarz test. -/
theorem schwarzTest_three_lowPoint : SchwarzTest (krausPow (depolarizing (23 / 100)) 3) := by
  intro L
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, ← adjointMap_conjTranspose,
      conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, star_ofNat]
  · have key := schwarz_form_identity_low nine_lowSiteOne nine_lowSiteTwo lowSiteThree_basis
      siteGram_split nine_swap lowQTab_gram lowCoefW_split L x
    have hR : 0 ≤ ∑ k, (lowPWeight k : ℂ) * lowFirstSquare k x L +
        ∑ k, ((729 * lowQWeight k : ℚ) : ℂ) * lowSecondSquare k x L := by
      refine add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (dotProduct_star_self_nonneg _))
        (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (dotProduct_star_self_nonneg _))
      · rw [← Complex.ofReal_ratCast]
        exact Complex.zero_le_real.mpr (Rat.cast_nonneg.mpr (lowWeights_nonneg k).1)
      · rw [← Complex.ofReal_ratCast]
        exact Complex.zero_le_real.mpr
          (Rat.cast_nonneg.mpr (mul_nonneg (by norm_num) (lowWeights_nonneg k).2))
    have hQ : star x ⬝ᵥ ((adjointMap (krausPow (depolarizing (23 / 100)) 3) (L * Lᴴ + Lᴴ * L) -
          (2 : ℂ) • (adjointMap (krausPow (depolarizing (23 / 100)) 3) L *
            (adjointMap (krausPow (depolarizing (23 / 100)) 3) L)ᴴ)) *ᵥ x) =
        ((1 / (729 * 300 ^ 6) : ℝ) : ℂ) * ((729 * 300 ^ 6 : ℂ) * (star x ⬝ᵥ
          ((adjointMap (krausPow (depolarizing (23 / 100)) 3) (L * Lᴴ + Lᴴ * L) -
            (2 : ℂ) • (adjointMap (krausPow (depolarizing (23 / 100)) 3) L *
              (adjointMap (krausPow (depolarizing (23 / 100)) 3) L)ᴴ)) *ᵥ x))) := by
      push_cast
      ring
    rw [hQ, key]
    exact mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) hR

/-- Three uses pass the test on the whole segment `23/100 ≤ p ≤ 3/4` (monotonicity in `p`). -/
theorem schwarzTest_three_of_lowPoint_le {p : ℝ} (hp : 23 / 100 ≤ p) (hp' : p ≤ 3 / 4) :
    SchwarzTest (krausPow (depolarizing p) 3) :=
  schwarzTest_depolarizing_mono (by norm_num) hp hp' schwarzTest_three_lowPoint

end DepolarizingThreshold
