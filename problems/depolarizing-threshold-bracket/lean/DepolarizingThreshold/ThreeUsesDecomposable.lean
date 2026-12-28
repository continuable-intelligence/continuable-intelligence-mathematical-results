import DepolarizingThreshold.NearQuarter

/-! Three uses of the depolarizing channel pass the symmetrized Schwarz test at `p = 47/200`.

At `p = 47/200` (`η = 103/150`) the site kernel is `k/300` with
`k = 206 [y = a][y' = b] + 47 [y = y'][a = b]`. The Schwarz form
`F(x, L) = xᴴ (Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ) x` of three uses is the Hermitian form `zᴴ W z` in
`z = x ⊗ conj L` with `W = w₁^{⊗3} + w₂^{⊗3} - 2 w₃^{⊗3}`. Every site matrix lies in the
five-dimensional commutant spanned by `B_{ij} = A_iᵀ A_j` (the contractions giving `Lᴴ x` and
`conj(tr L) x`) and `9 Π` (`Π` the spin `3/2` projection), and `W = P + Γ^{⊗3} Q` with `P`, `Q`
positive in the block form of the commutant: `P` is a weighted sum of the squares
`|Σ_ι l(ι) (⊗_i V_{ι_i}) z|²` over label strings `ι`, `Q` the same on the side `x ⊗ L` (`Γ`
exchanges the matrix indices between the two sides of a site). The law `schwarz_form_identity_of`
turns the site identities, the Gram identity of `Q` and the coefficient identity into
`729 · 300⁶ F(x, L) = Σ_k p_k |u_k|² + Σ_k 729 q_k |u'_k|²` with nonnegative weights. The
certificate is one fixed rational object (26 + 26 weighted label vectors, found by a numerical
convex program and checked here by the kernel).

Consumers: `schwarzTest_three_midpoint` and `schwarzTest_three_of_midpoint_le` (every
`p ∈ [47/200, 3/4]`, by monotonicity in `p`).

Tactic marks: `decide +kernel` 8 uses, each on one fixed table of the certificate (`nine_siteOne`,
`nine_siteTwo`, `siteThree_basis`, `siteGram_split`, `nine_swap`, `qTab_gram`, `coefW_split`,
`weights_nonneg`); `fin_cases` 1 site (`scaleKernel_midpoint`: 4 nested `fin_cases` on `Fin 2`,
16 cases of one fixed identity); `omega`: none.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- A site point `(a, y, w)`: an input index and the row and column indices of a matrix entry. -/
abbrev SitePoint := Fin 2 × Fin 2 × Fin 2

/-- An output point of the site maps. -/
abbrev SiteOut := Fin 2 × SitePoint

/-- `300` times the site kernel of `D_{47/200}`: `206 [y = a][y' = b] + 47 [y = y'][a = b]`. -/
def midKernel (y y' a b : Fin 2) : ℤ :=
  (if y = a ∧ y' = b then 206 else 0) + (if y = y' ∧ a = b then 47 else 0)

/-- The site matrix of `x ⊗ conj L ↦ xᴴ Φ(L Lᴴ) x` (times `300`). -/
def siteOne (σ τ : SitePoint) : ℤ := if σ.2.2 = τ.2.2 then midKernel σ.2.1 τ.2.1 σ.1 τ.1 else 0

/-- The site matrix of `x ⊗ conj L ↦ xᴴ Φ(Lᴴ L) x` (times `300`). -/
def siteTwo (σ τ : SitePoint) : ℤ := if σ.2.1 = τ.2.1 then midKernel τ.2.2 σ.2.2 σ.1 τ.1 else 0

/-- The site matrix of `x ⊗ conj L ↦ |Φ(L)ᴴ x|²` (times `300²`). -/
def siteThree (σ τ : SitePoint) : ℤ :=
  ∑ c, midKernel σ.2.1 σ.2.2 σ.1 c * midKernel τ.2.1 τ.2.2 τ.1 c

/-- The two contractions of a site point; `side = 0` for `x ⊗ conj L`, `side = 1` for `x ⊗ L`. -/
def contraction (side k w : Fin 2) (σ : SitePoint) : ℤ :=
  if k = 0 then
    (if side = 0 then (if σ.1 = σ.2.1 ∧ σ.2.2 = w then 1 else 0)
      else (if σ.2.2 = σ.1 ∧ σ.2.1 = w then 1 else 0))
  else (if σ.2.1 = σ.2.2 ∧ σ.1 = w then 1 else 0)

/-- The Gram matrices `Aᵢᵀ Aⱼ` of the contractions. -/
def contractionGram (side i j : Fin 2) (ρ σ : SitePoint) : ℤ :=
  ∑ w, contraction side i w ρ * contraction side j w σ

/-- Three times the projection onto the spin `3/2` part: `3 - (2 B₀₀ - B₀₁ - B₁₀ + 2 B₁₁)`. -/
def spinProj (side : Fin 2) (ρ σ : SitePoint) : ℤ :=
  (if ρ = σ then 3 else 0) - (2 * contractionGram side 0 0 ρ σ - contractionGram side 0 1 ρ σ -
    contractionGram side 1 0 ρ σ + 2 * contractionGram side 1 1 ρ σ)

/-- The three site maps: the contractions (outputs `(0, 0, 0, w)`) and `3 Π` (outputs `(1, ρ)`). -/
def siteMap (side : Fin 2) (k : Fin 3) (o : SiteOut) (σ : SitePoint) : ℤ :=
  if k = 2 then (if o.1 = 1 then spinProj side o.2 σ else 0)
  else if o.1 = 0 ∧ o.2.1 = 0 ∧ o.2.2.1 = 0 then
    contraction side (if k = 0 then 0 else 1) o.2.2.2 σ else 0

/-- The site Gram matrices `V_aᵀ V_b`. -/
def siteGram (side : Fin 2) (a b : Fin 3) (σ τ : SitePoint) : ℤ :=
  ∑ o, siteMap side a o σ * siteMap side b o τ

/-- First label of a basis index: `B₀₀, B₀₁, B₁₀, B₁₁, 9 Π`. -/
def pairOne : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]

/-- Second label of a basis index. -/
def pairTwo : Fin 5 → Fin 3 := ![0, 1, 0, 1, 2]

/-- The site basis of the commutant on each side. -/
def siteBasis (side : Fin 2) (g : Fin 5) (σ τ : SitePoint) : ℤ :=
  siteGram side (pairOne g) (pairTwo g) σ τ

/-- `9 w₁ = Σ_g coefOne g C_g`. -/
def coefOne : Fin 5 → ℤ := ![2136, -141, -141, 282, 47]

/-- `9 w₂ = Σ_g coefTwo g C_g`. -/
def coefTwo : Fin 5 → ℤ := ![-336, 1095, 1095, -336, 253]

/-- `w₃ = Σ_g coefThree g C_g`. -/
def coefThree : Fin 5 → ℤ := ![42436, 9682, 9682, 2209, 0]

/-- `9 Γ C'_e = Σ_g gammaNine e g C_g`. -/
def gammaNine : Fin 5 → Fin 5 → ℤ :=
  ![![-3, 6, 6, -3, 1], ![0, 0, 9, 0, 0], ![0, 9, 0, 0, 0], ![0, 0, 0, 9, 0],
    ![72, -36, -36, 18, 3]]

/-- The coefficient of `⊗ C_f` in `9³ 300⁶ W`. -/
def coefW (f : Fin 3 → Fin 5) : ℤ :=
  300 ^ 3 * ∏ i, coefOne (f i) + 300 ^ 3 * ∏ i, coefTwo (f i) - 1458 * ∏ i, coefThree (f i)

/-- The weights of the first square sum (fixed certificate data). -/
def pWeight : Fin 26 → ℚ :=
  ![153797199132154752, 20218230873928778724696960000 / 1648203865871,
  15159656838600607339531129512960000 / 1604988352411406633,
  518791076697684065472347076000000 / 1252870158721546441,
  3002243436156601140585999065838360000 / 2196443109526342806281,
  4878495069972974768077078131554758069089112593750 / 12361763659759895732038142068838081,
  8172865234097869488368550383045904801750000 / 20897450049440552923774259221, 6019501524710400,
  247026351178490181120000 / 322547021, 28515361548582254756322360000 / 132365800314263,
  9379195785918052620849000000 / 161202261433979, 6019501524710400,
  247026351178490181120000 / 322547021, 28515361548582254756322360000 / 132365800314263,
  9379195785918052620849000000 / 161202261433979, 44103591763200, 298772946170543160000 / 28358791,
  6019501524710400, 247026351178490181120000 / 322547021,
  28515361548582254756322360000 / 132365800314263, 9379195785918052620849000000 / 161202261433979,
  44103591763200, 298772946170543160000 / 28358791, 44103591763200,
  298772946170543160000 / 28358791, 1968602745600]

/-- The vectors of the first square sum, by label string (fixed certificate data). -/
def pVec : Fin 26 → Fin 3 → Fin 3 → Fin 3 → ℚ :=
  ![![![![1, -1142971163321 / 3296407731742, 0], ![-1142971163321 / 3296407731742,
  617953378271 / 6592815463484, 0], ![0, 0, 0]], ![![-1142971163321 / 3296407731742,
  617953378271 / 6592815463484, 0], ![617953378271 / 6592815463484, -73150510721 / 13185630926968,
  0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 1, 0],
  ![-2309224739791127017 / 4814965057234219899, -1340099509510644196 / 4814965057234219899, 0],
  ![0, 0, 0]], ![![-2309224739791127017 / 4814965057234219899,
  -1340099509510644196 / 4814965057234219899, 0], ![20240580039788445881 / 38519720457873759192,
  414949801773997795 / 77039440915747518384, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0,
  0]]], ![![![0, 0, 0], ![1, -670049754755322098 / 1252870158721546441, 0], ![0, 0, 0]],
  ![![-2309224739791127017 / 2505740317443092882,
  44109202511889021389194253 / 86646415401238039206282176, 0],
  ![-2960926386313765508652305 / 86646415401238039206282176,
  414949801773997795 / 40091845079089486112, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0,
  0]]], ![![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]],
  ![![24353427403887448537921 / 65893293285790284188430,
  -16092901735474590874223 / 65893293285790284188430, 0],
  ![-16092901735474590874223 / 65893293285790284188430,
  -91768407033569653417889 / 263573173143161136753720, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![1,
  -4878070566496065612060354842 / 11439732648058989256919673319, 0],
  ![-4878070566496065612060354842 / 11439732648058989256919673319,
  8072549617925273191321746049 / 45758930592235957027678693276, 0], ![0, 0, 0]], ![![0, 0, 0], ![0,
  0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 0],
  ![-1982015246677425590065087417 / 20897450049440552923774259221,
  -9457717401381563666854585902 / 20897450049440552923774259221, 0], ![0, 0, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![1, -1 / 2, 0],
  ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 1], ![0, 0,
  96717039 / 645094042], ![0, 0, 0]], ![![0, 0, 96717039 / 645094042], ![0, 0, -1595479 / 9848764],
  ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]],
  ![![0, 0, -897724141080125 / 1058926402514104], ![0, 0, -118449042597839 / 2117852805028208],
  ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
  ![![0, 0, 1], ![0, 0, -118449042597839 / 322404522867958], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]],
  ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![1, 96717039 / 645094042,
  0]], ![![0, 0, 0], ![0, 0, 0], ![96717039 / 645094042, -1595479 / 9848764, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 0],
  ![-897724141080125 / 1058926402514104, -118449042597839 / 2117852805028208, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![1,
  -118449042597839 / 322404522867958, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0,
  0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]], ![![0, 0, 0], ![0, 0, 0], ![0, 0,
  -15200031 / 56717582]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0,
  0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0,
  0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![1,
  96717039 / 645094042, 0], ![96717039 / 645094042, -1595479 / 9848764, 0], ![0, 0, 0]]], ![![![0,
  0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 0],
  ![-897724141080125 / 1058926402514104, -118449042597839 / 2117852805028208, 0], ![0, 0, 0]]],
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0],
  ![1, -118449042597839 / 322404522867958, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0,
  0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]], ![![![0, 0,
  0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 1], ![0, 0,
  -15200031 / 56717582], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0,
  0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0,
  0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![1, -15200031 / 56717582,
  0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0,
  0], ![0, 0, 0], ![0, 1, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]]]

/-- The weights of the second square sum (fixed certificate data). -/
def qWeight : Fin 26 → ℚ :=
  ![353483697254400, 70334138772900000000 / 1578413, 32994891709257600000000 / 964803001,
  17966601740784375000 / 31222739, 4977679415587200000000 / 3379960351,
  2842309785772800000000 / 15342886369, 4244525809200000000 / 23134391, 8715600000000,
  82968300000000 / 269, 502013700000000 / 10243, 5375700000000 / 283, 8715600000000,
  82968300000000 / 269, 502013700000000 / 10243, 5375700000000 / 283, 227700000000,
  734400000000 / 253, 8715600000000, 82968300000000 / 269, 502013700000000 / 10243,
  5375700000000 / 283, 227700000000, 734400000000 / 253, 227700000000, 734400000000 / 253,
  300000000]

/-- The vectors of the second square sum, by label string (fixed certificate data). -/
def qVec : Fin 26 → Fin 3 → Fin 3 → Fin 3 → ℚ :=
  ![![![![1, -79571 / 6313652, 0], ![-79571 / 6313652, -1665727 / 37881912, 0], ![0, 0, 0]],
  ![![-79571 / 6313652, -1665727 / 37881912, 0], ![-1665727 / 37881912, -626193 / 12627304, 0],
  ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 1, 0], ![-465239177 / 964803001,
  260017537 / 1929606002, 0], ![0, 0, 0]], ![![-465239177 / 964803001, 260017537 / 1929606002, 0],
  ![-541816267 / 1929606002, -6271727 / 1929606002, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0,
  0, 0]]], ![![![0, 0, 0], ![1, 260017537 / 999127648, 0], ![0, 0, 0]], ![![-465239177 / 499563824,
  -127272017993 / 452604824544, 0], ![-382806697 / 452604824544, -6271727 / 999127648, 0], ![0, 0,
  0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]],
  ![![-7801086030 / 3379960351, -13252205 / 23659722457, 0], ![-13252205 / 23659722457,
  1835291529 / 23659722457, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0,
  0], ![0, 0, 0], ![0, 0, 0]], ![![1, -27338468 / 711259633, 0], ![-27338468 / 711259633,
  -601905761 / 2845038532, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 0], ![-9070955 / 92537564, -83466609 / 185075128, 0], ![0, 0,
  0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0,
  0], ![1, -1 / 2, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 1], ![0, 0,
  -84 / 269], ![0, 0, 0]], ![![0, 0, -84 / 269], ![0, 0, 31 / 538], ![0, 0, 0]], ![![0, 0, 0], ![0,
  0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 0, -9394 / 10243], ![0, 0,
  97 / 10243], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]], ![![0, 0, 1], ![0, 0, 97 / 849], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0,
  0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 0,
  0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![1, -84 / 269, 0]], ![![0, 0, 0], ![0,
  0, 0], ![-84 / 269, 31 / 538, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0,
  0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 0], ![-9394 / 10243, 97 / 10243, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![1,
  97 / 849, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
  ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 1]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, -14 / 253]], ![![0, 0, 0], ![0, 0, 0],
  ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]],
  ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![0, 0, 0]], ![![1, -84 / 269, 0], ![-84 / 269, 31 / 538, 0], ![0, 0, 0]]], ![![![0,
  0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 0],
  ![-9394 / 10243, 97 / 10243, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0,
  0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![1, 97 / 849, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0,
  0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 1, 0], ![0, 0,
  0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0,
  1], ![0, 0, -14 / 253], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0,
  0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0,
  0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![1, -14 / 253, 0]]],
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0],
  ![0, 0, 0], ![0, 1, 0]]], ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0,
  0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]]]

/-- The coefficients of the second Gram operator, by basis string (fixed certificate data). -/
def qTab : Fin 5 → Fin 5 → Fin 5 → ℚ :=
  ![![![353483697254400, -4454957491200, -4454957491200, 44616181017600, 8715600000000],
  ![-4454957491200, -15543231782400, -21431218982400, 6200428435200, -2721600000000],
  ![-4454957491200, -21431218982400, -15543231782400, 6200428435200, -2721600000000],
  ![44616181017600, 6200428435200, 6200428435200, 4384189670400, 1158300000000], ![8715600000000,
  -2721600000000, -2721600000000, 1158300000000, 227700000000]], ![![-4454957491200,
  -15543231782400, -21431218982400, 6200428435200, -2721600000000], ![-15543231782400,
  -17529396364800, -12316171564800, 76091270400, 502200000000], ![-21431218982400, -12316171564800,
  -12316171564800, -1010410329600, 567000000000], ![6200428435200, 76091270400, -1010410329600,
  740048140800, -153900000000], ![-2721600000000, 502200000000, 567000000000, -153900000000,
  -12600000000]], ![![-4454957491200, -21431218982400, -15543231782400, 6200428435200,
  -2721600000000], ![-21431218982400, -12316171564800, -12316171564800, -1010410329600,
  567000000000], ![-15543231782400, -12316171564800, -17529396364800, 76091270400, 502200000000],
  ![6200428435200, -1010410329600, 76091270400, 740048140800, -153900000000], ![-2721600000000,
  567000000000, 502200000000, -153900000000, -12600000000]], ![![44616181017600, 6200428435200,
  6200428435200, 4384189670400, 1158300000000], ![6200428435200, 76091270400, -1010410329600,
  740048140800, -153900000000], ![6200428435200, -1010410329600, 76091270400, 740048140800,
  -153900000000], ![4384189670400, 740048140800, 740048140800, 1024033881600, 48600000000],
  ![1158300000000, -153900000000, -153900000000, 48600000000, 3600000000]], ![![8715600000000,
  -2721600000000, -2721600000000, 1158300000000, 227700000000], ![-2721600000000, 502200000000,
  567000000000, -153900000000, -12600000000], ![-2721600000000, 567000000000, 502200000000,
  -153900000000, -12600000000], ![1158300000000, -153900000000, -153900000000, 48600000000,
  3600000000], ![227700000000, -12600000000, -12600000000, 3600000000, 300000000]]]


open Matrix
open scoped ComplexOrder

/-! ### Site product matrices on three sites -/

section TensorForm

/-- The site product matrix `⊗_i M_i` on three sites. -/
noncomputable def tensorMat {α β : Type*} (M : Fin 3 → α → β → ℂ) :
    Matrix (Fin 3 → α) (Fin 3 → β) ℂ :=
  of fun s t => ∏ i, M i (s i) (t i)

/-- Multilinearity of the site product: `λ M_i = Σ_g c_{i g} N_g` at every site gives
`λ³ ⊗_i M_i = Σ_f (∏_i c_{i f_i}) ⊗_i N_{f_i}`. -/
theorem tensorMat_expand {α β ι : Type*} [Fintype ι] (lam : ℂ) (M : Fin 3 → α → β → ℂ)
    (c : Fin 3 → ι → ℂ) (N : ι → α → β → ℂ)
    (hM : ∀ i σ τ, lam * M i σ τ = ∑ g, c i g * N g σ τ) :
    lam ^ 3 • tensorMat M = ∑ f : Fin 3 → ι, (∏ i, c i (f i)) • tensorMat fun i => N (f i) := by
  ext s t
  have h3 : lam ^ 3 * ∏ i, M i (s i) (t i) = ∏ i, (lam * M i (s i) (t i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [tensorMat, Matrix.smul_apply, of_apply, Matrix.sum_apply, smul_eq_mul, h3, hM]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib

/-- The quadratic form of a combination of matrices. -/
theorem dot_sum_smul_mulVec {κ ι : Type*} [Fintype κ] (z : κ → ℂ) (s : Finset ι) (a : ι → ℂ)
    (A : ι → Matrix κ κ ℂ) :
    star z ⬝ᵥ ((∑ f ∈ s, a f • A f) *ᵥ z) = ∑ f ∈ s, a f * (star z ⬝ᵥ (A f *ᵥ z)) := by
  simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]

/-- The quadratic form of a scaled site product. -/
theorem form_expand {α ι : Type*} [Fintype α] [Fintype ι] (lam : ℂ) (M : Fin 3 → α → α → ℂ)
    (c : Fin 3 → ι → ℂ) (N : ι → α → α → ℂ)
    (hM : ∀ i σ τ, lam * M i σ τ = ∑ g, c i g * N g σ τ) (z : (Fin 3 → α) → ℂ) :
    lam ^ 3 * (star z ⬝ᵥ (tensorMat M *ᵥ z)) =
      ∑ f : Fin 3 → ι, (∏ i, c i (f i)) * (star z ⬝ᵥ (tensorMat (fun i => N (f i)) *ᵥ z)) := by
  rw [← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, tensorMat_expand lam M c N hM,
    dot_sum_smul_mulVec]

/-- `(A z)ᴴ (B z) = zᴴ (Aᴴ B) z`. -/
theorem star_mulVec_dot_mulVec {κ ρ : Type*} [Fintype κ] [Fintype ρ] (A B : Matrix ρ κ ℂ)
    (z : κ → ℂ) : star (A *ᵥ z) ⬝ᵥ (B *ᵥ z) = star z ⬝ᵥ ((Aᴴ * B) *ᵥ z) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- `(⊗_i A_i)ᴴ (⊗_i B_i) = ⊗_i (A_iᴴ B_i)`. -/
theorem tensorMat_conjTranspose_mul {γ α β : Type*} [Fintype γ] (A : Fin 3 → γ → α → ℂ)
    (B : Fin 3 → γ → β → ℂ) :
    (tensorMat A)ᴴ * tensorMat B = tensorMat fun i σ τ => ∑ o, star (A i o σ) * B i o τ := by
  ext s t
  simp only [tensorMat, mul_apply, conjTranspose_apply, of_apply, star_prod]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib.symm

/-- The label combination `Σ_ι l_ι ⊗_i V_{ι_i}`. -/
noncomputable def labelMat {γ α : Type*} (V : Fin 3 → γ → α → ℂ) (l : (Fin 3 → Fin 3) → ℂ) :
    Matrix (Fin 3 → γ) (Fin 3 → α) ℂ :=
  ∑ ι, l ι • tensorMat fun i => V (ι i)

/-- The Gram expansion of a label combination. -/
theorem labelMat_gram {γ α : Type*} [Fintype γ] [Fintype α] (V : Fin 3 → γ → α → ℂ)
    (l : (Fin 3 → Fin 3) → ℂ) (z : (Fin 3 → α) → ℂ) :
    star (labelMat V l *ᵥ z) ⬝ᵥ (labelMat V l *ᵥ z) =
      ∑ ι, ∑ ι', star (l ι) * l ι' * (star z ⬝ᵥ
        (tensorMat (fun i σ τ => ∑ o, star (V (ι i) o σ) * V (ι' i) o τ) *ᵥ z)) := by
  rw [star_mulVec_dot_mulVec]
  simp only [labelMat, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, tensorMat_conjTranspose_mul, sum_mulVec,
    smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun ι' _ => by ring

/-- Reordering three sums. -/
theorem sum_comm_three {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (g : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, g a b c = ∑ c, ∑ a, ∑ b, g a b c := by
  calc ∑ a, ∑ b, ∑ c, g a b c = ∑ a, ∑ c, ∑ b, g a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, g a b c := Finset.sum_comm

/-- Exchanging a weighted sum of expansions:
`Σ_k a_k Σ_f b_{k f} F_f = Σ_f (Σ_k a_k b_{k f}) F_f`. -/
theorem sum_mul_sum_comm {K X : Type*} [Fintype K] [Fintype X] (a : K → ℂ) (b : K → X → ℂ)
    (F : X → ℂ) : ∑ k, a k * ∑ f, b k f * F f = ∑ f, (∑ k, a k * b k f) * F f := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => by ring

end TensorForm

/-! ### Labels of the commutant basis -/

/-- Collapse of the label sums on the basis strings: only `ι = pairOne ∘ f`, `ι' = pairTwo ∘ f`
survive. -/
theorem sum_labels_collapse (G : (Fin 3 → Fin 3) → (Fin 3 → Fin 3) → ℂ) (f : Fin 3 → Fin 5) :
    ∑ ι, ∑ ι', (∏ i, if pairOne (f i) = ι i ∧ pairTwo (f i) = ι' i then (1 : ℂ) else 0) *
        G ι ι' = G (fun i => pairOne (f i)) (fun i => pairTwo (f i)) := by
  rw [Finset.sum_eq_single (fun i => pairOne (f i)), Finset.sum_eq_single (fun i => pairTwo (f i))]
  · simp
  · intro ι' _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun hc => hi hc.2.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro ι _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine Finset.sum_eq_zero fun ι' _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun hc => hi hc.1.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The site maps as complex matrices. -/
noncomputable def siteMapC (side : Fin 2) (a : Fin 3) (o : SiteOut) (σ : SitePoint) : ℂ :=
  (siteMap side a o σ : ℂ)

/-- The quadratic form of the basis string `f` on one side. -/
noncomputable def basisForm (side : Fin 2) (z : (Fin 3 → SitePoint) → ℂ) (f : Fin 3 → Fin 5) : ℂ :=
  star z ⬝ᵥ (tensorMat (fun i σ τ => (siteBasis side (f i) σ τ : ℂ)) *ᵥ z)

/-- The site Gram matrices in the basis, as complex site products. -/
theorem labelGram_expand (side : Fin 2)
    (hs : ∀ a b : Fin 3, ∀ σ τ : SitePoint,
      siteGram side a b σ τ =
        ∑ g, if pairOne g = a ∧ pairTwo g = b then siteBasis side g σ τ else 0)
    (ι ι' : Fin 3 → Fin 3) :
    tensorMat (fun i σ τ => ∑ o, star (siteMapC side (ι i) o σ) * siteMapC side (ι' i) o τ) =
      ∑ f : Fin 3 → Fin 5,
        (∏ i, if pairOne (f i) = ι i ∧ pairTwo (f i) = ι' i then (1 : ℂ) else 0) •
        tensorMat fun i σ τ => (siteBasis side (f i) σ τ : ℂ) := by
  have h := tensorMat_expand 1
    (fun i σ τ => ∑ o, star (siteMapC side (ι i) o σ) * siteMapC side (ι' i) o τ)
    (fun i g => if pairOne g = ι i ∧ pairTwo g = ι' i then (1 : ℂ) else 0)
    (fun g σ τ => (siteBasis side g σ τ : ℂ)) ?_
  · rwa [one_pow, one_smul] at h
  · intro i σ τ
    have e := congrArg (fun n : ℤ => (n : ℂ)) (hs (ι i) (ι' i) σ τ)
    simp only [siteGram, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_zero] at e
    simp only [siteMapC, star_intCast, one_mul, e, ite_mul, zero_mul]

/-- The square of a label combination with rational labels, in the basis forms. -/
theorem square_eq (side : Fin 2)
    (hs : ∀ a b : Fin 3, ∀ σ τ : SitePoint,
      siteGram side a b σ τ =
        ∑ g, if pairOne g = a ∧ pairTwo g = b then siteBasis side g σ τ else 0)
    (l : (Fin 3 → Fin 3) → ℚ) (z : (Fin 3 → SitePoint) → ℂ) :
    star (labelMat (siteMapC side) (fun ι => (l ι : ℂ)) *ᵥ z) ⬝ᵥ
        (labelMat (siteMapC side) (fun ι => (l ι : ℂ)) *ᵥ z) =
      ∑ f : Fin 3 → Fin 5, ((l (fun i => pairOne (f i)) * l (fun i => pairTwo (f i)) : ℚ) : ℂ) *
        basisForm side z f := by
  rw [labelMat_gram]
  simp only [labelGram_expand side hs, dot_sum_smul_mulVec, Finset.mul_sum]
  rw [sum_comm_three]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Eq.trans ?_ (sum_labels_collapse
    (fun ι ι' => ((l ι * l ι' : ℚ) : ℂ) * basisForm side z f) f)
  refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun ι' _ => ?_
  simp only [basisForm, star_ratCast, Rat.cast_mul]
  ring

/-! ### The Schwarz form of three uses as a form on three sites -/

/-- The vector `x ⊗ conj L` on three sites. -/
noncomputable def liftConj (x : (Fin 3 → Fin 2) → ℂ) (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ)
    (s : Fin 3 → SitePoint) : ℂ :=
  x (fun i => (s i).1) * star (L (fun i => (s i).2.1) (fun i => (s i).2.2))

/-- The vector `x ⊗ L` on three sites. -/
noncomputable def liftPlain (x : (Fin 3 → Fin 2) → ℂ)
    (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) (s : Fin 3 → SitePoint) : ℂ :=
  x (fun i => (s i).1) * L (fun i => (s i).2.1) (fun i => (s i).2.2)

/-- A sum over three-site points as a sum over its three coordinate strings. -/
theorem sum_sitePoints (h : (Fin 3 → SitePoint) → ℂ) :
    ∑ s, h s = ∑ a : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2, ∑ w : Fin 3 → Fin 2,
      h fun i => (a i, y i, w i) := by
  let e : (Fin 3 → SitePoint) ≃ (Fin 3 → Fin 2) × (Fin 3 → Fin 2) × (Fin 3 → Fin 2) :=
    { toFun := fun s => (fun i => (s i).1, fun i => (s i).2.1, fun i => (s i).2.2)
      invFun := fun p i => (p.1 i, p.2.1 i, p.2.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e h (fun p => h fun i => (p.1 i, p.2.1 i, p.2.2 i)) fun _ => rfl,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _

/-- The same with the last two coordinate strings exchanged. -/
theorem sum_sitePoints' (h : (Fin 3 → SitePoint) → ℂ) :
    ∑ s, h s = ∑ a : Fin 3 → Fin 2, ∑ w : Fin 3 → Fin 2, ∑ y : Fin 3 → Fin 2,
      h fun i => (a i, y i, w i) := by
  rw [sum_sitePoints]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The involution `(s, t) ↦ ((a_s, (y, w)_t), (a_t, (y, w)_s))` of pairs of three-site points. -/
theorem sum_swap_sitePoints (h : (Fin 3 → SitePoint) → (Fin 3 → SitePoint) → ℂ) :
    ∑ s, ∑ t, h s t = ∑ s : Fin 3 → SitePoint, ∑ t : Fin 3 → SitePoint,
      h (fun i => ((s i).1, (t i).2)) (fun i => ((t i).1, (s i).2)) := by
  let e : (Fin 3 → SitePoint) × (Fin 3 → SitePoint) ≃ (Fin 3 → SitePoint) × (Fin 3 → SitePoint) :=
    { toFun := fun p => (fun i => ((p.1 i).1, (p.2 i).2), fun i => ((p.2 i).1, (p.1 i).2))
      invFun := fun p => (fun i => ((p.1 i).1, (p.2 i).2), fun i => ((p.2 i).1, (p.1 i).2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The form of `x ⊗ L` is the form of `x ⊗ conj L` with the site matrices exchanged. -/
theorem swap_form (x : (Fin 3 → Fin 2) → ℂ) (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ)
    (M : Fin 3 → SitePoint → SitePoint → ℂ) :
    star (liftPlain x L) ⬝ᵥ (tensorMat M *ᵥ liftPlain x L) =
      star (liftConj x L) ⬝ᵥ
        (tensorMat (fun i σ τ => M i (σ.1, τ.2) (τ.1, σ.2)) *ᵥ liftConj x L) := by
  simp only [dotProduct, mulVec, tensorMat, of_apply, Pi.star_apply, Finset.mul_sum]
  rw [sum_swap_sitePoints]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [liftConj, liftPlain, star_mul', star_star]
  ring

/-- `χ_{103/150} = k/300` with `k = midKernel`, one fixed identity on `Fin 2⁴` (16 cases). -/
theorem scaleKernel_midpoint (y y' a b : Fin 2) :
    scaleKernel (1 - 4 * (47 / 200) / 3) y y' a b = (midKernel y y' a b : ℂ) / 300 := by
  fin_cases y <;> fin_cases y' <;> fin_cases a <;> fin_cases b <;>
    simp [scaleKernel, midKernel] <;> norm_num

/-- The kernel of three uses of `D_{47/200}`. -/
theorem prod_heisKernel_midpoint (y y' a b : Fin 3 → Fin 2) :
    ∏ i, heisKernel (depolarizing (47 / 200)) (y i) (y' i) (a i) (b i) =
      (∏ i, (midKernel (y i) (y' i) (a i) (b i) : ℂ)) / 300 ^ 3 := by
  simp only [heisKernel_depolarizing (show (0 : ℝ) ≤ 47 / 200 by norm_num)
    (show (47 / 200 : ℝ) ≤ 1 by norm_num), scaleKernel_midpoint, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The quadratic form of `Φ(X)` for three uses of `D_{47/200}`, in kernel form. -/
theorem dot_adjointMap_midpoint (X : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ)
    (x : (Fin 3 → Fin 2) → ℂ) :
    (300 : ℂ) ^ 3 * (star x ⬝ᵥ (adjointMap (krausPow (depolarizing (47 / 200)) 3) X *ᵥ x)) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * X y y' *
        ∏ i, (midKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  simp only [dotProduct, mulVec, adjointMap_krausPow_apply, prod_heisKernel_midpoint, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- Reordering four sums, first pattern. -/
theorem sum_perm_one {A : Type*} [Fintype A] (g : A → A → A → A → ℂ) :
    ∑ y, ∑ w, ∑ b, ∑ y', g y w b y' = ∑ b, ∑ y, ∑ y', ∑ w, g y w b y' := by
  calc ∑ y, ∑ w, ∑ b, ∑ y', g y w b y' = ∑ y, ∑ b, ∑ w, ∑ y', g y w b y' :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ b, ∑ y, ∑ w, ∑ y', g y w b y' := Finset.sum_comm
    _ = ∑ b, ∑ y, ∑ y', ∑ w, g y w b y' :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm

/-- Reordering four sums, second pattern. -/
theorem sum_perm_two {A : Type*} [Fintype A] (g : A → A → A → A → ℂ) :
    ∑ w, ∑ y, ∑ b, ∑ w', g w y b w' = ∑ b, ∑ w', ∑ w, ∑ y, g w y b w' := by
  calc ∑ w, ∑ y, ∑ b, ∑ w', g w y b w' = ∑ w, ∑ b, ∑ y, ∑ w', g w y b w' :=
        Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ b, ∑ w, ∑ y, ∑ w', g w y b w' := Finset.sum_comm
    _ = ∑ b, ∑ w', ∑ w, ∑ y, g w y b w' := Finset.sum_congr rfl fun b _ => by
        rw [sum_comm_three]

/-- The form of `siteOne` is `300³ xᴴ Φ(L Lᴴ) x` in kernel form. -/
theorem form_siteOne (x : (Fin 3 → Fin 2) → ℂ) (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) :
    star (liftConj x L) ⬝ᵥ (tensorMat (fun _ σ τ => (siteOne σ τ : ℂ)) *ᵥ liftConj x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (L * Lᴴ) y y' *
        ∏ i, (midKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  have hp : ∀ a y w b y' w' : Fin 3 → Fin 2,
      ∏ i, (siteOne (a i, y i, w i) (b i, y' i, w' i) : ℂ) =
        if w = w' then ∏ i, (midKernel (y i) (y' i) (a i) (b i) : ℂ) else 0 := by
    intro a y w b y' w'
    simp only [siteOne, Int.cast_ite, Int.cast_zero, Fintype.prod_ite_zero, ← funext_iff]
  simp only [dotProduct, mulVec, tensorMat, of_apply, Pi.star_apply, sum_sitePoints, liftConj]
  simp only [hp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_perm_one]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [star_mul', star_star]
  ring

/-- The form of `siteTwo` is `300³ xᴴ Φ(Lᴴ L) x` in kernel form. -/
theorem form_siteTwo (x : (Fin 3 → Fin 2) → ℂ) (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) :
    star (liftConj x L) ⬝ᵥ (tensorMat (fun _ σ τ => (siteTwo σ τ : ℂ)) *ᵥ liftConj x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (Lᴴ * L) y y' *
        ∏ i, (midKernel (y i) (y' i) (a i) (b i) : ℂ) := by
  have hp : ∀ a y w b y' w' : Fin 3 → Fin 2,
      ∏ i, (siteTwo (a i, y i, w i) (b i, y' i, w' i) : ℂ) =
        if y = y' then ∏ i, (midKernel (w' i) (w i) (a i) (b i) : ℂ) else 0 := by
    intro a y w b y' w'
    simp only [siteTwo, Int.cast_ite, Int.cast_zero, Fintype.prod_ite_zero, ← funext_iff]
  simp only [dotProduct, mulVec, tensorMat, of_apply, Pi.star_apply, sum_sitePoints', liftConj]
  simp only [hp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_perm_two]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w' _ =>
    Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [star_mul', star_star]
  ring

/-- The site product of the kernel of `D_{47/200}` (times `300³`), from site points to outputs. -/
noncomputable def kernelMat : Matrix (Fin 3 → Fin 2) (Fin 3 → SitePoint) ℂ :=
  tensorMat fun _ c σ => (midKernel σ.2.1 σ.2.2 σ.1 c : ℂ)

/-- `300³ Φ(L)ᴴ x = kernelMat (x ⊗ conj L)`. -/
theorem conjTranspose_adjointMap_mulVec (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ)
    (x : (Fin 3 → Fin 2) → ℂ) :
    (300 : ℂ) ^ 3 • ((adjointMap (krausPow (depolarizing (47 / 200)) 3) L)ᴴ *ᵥ x) =
      kernelMat *ᵥ liftConj x L := by
  funext c
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, conjTranspose_apply,
    adjointMap_krausPow_apply, prod_heisKernel_midpoint, kernelMat, tensorMat, of_apply,
    sum_sitePoints, liftConj, star_sum, star_mul', star_div₀, star_prod, star_intCast, star_pow,
    star_ofNat, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun w _ => ?_
  ring

/-- The form of `siteThree` is `300⁶ |Φ(L)ᴴ x|²`. -/
theorem form_siteThree (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) (x : (Fin 3 → Fin 2) → ℂ) :
    (300 : ℂ) ^ 6 * (star x ⬝ᵥ ((adjointMap (krausPow (depolarizing (47 / 200)) 3) L *
        (adjointMap (krausPow (depolarizing (47 / 200)) 3) L)ᴴ) *ᵥ x)) =
      star (liftConj x L) ⬝ᵥ (tensorMat (fun _ σ τ => (siteThree σ τ : ℂ)) *ᵥ liftConj x L) := by
  set M := adjointMap (krausPow (depolarizing (47 / 200)) 3) L
  have h1 : star x ⬝ᵥ ((M * Mᴴ) *ᵥ x) = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
    rw [star_mulVec_dot_mulVec, conjTranspose_conjTranspose]
  have h2 : kernelMatᴴ * kernelMat = tensorMat (fun _ σ τ => (siteThree σ τ : ℂ)) := by
    rw [kernelMat, tensorMat_conjTranspose_mul]
    congr 1
    funext i σ τ
    simp [siteThree, star_intCast]
  rw [h1, ← h2, ← star_mulVec_dot_mulVec, ← conjTranspose_adjointMap_mulVec]
  simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, star_pow, star_ofNat]
  ring

/-- `300³ xᴴ Φ(L Lᴴ + Lᴴ L) x` as the sum of the two forms. -/
theorem form_siteOne_add_siteTwo (x : (Fin 3 → Fin 2) → ℂ)
    (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) :
    (300 : ℂ) ^ 3 * (star x ⬝ᵥ
        (adjointMap (krausPow (depolarizing (47 / 200)) 3) (L * Lᴴ + Lᴴ * L) *ᵥ x)) =
      star (liftConj x L) ⬝ᵥ (tensorMat (fun _ σ τ => (siteOne σ τ : ℂ)) *ᵥ liftConj x L) +
      star (liftConj x L) ⬝ᵥ (tensorMat (fun _ σ τ => (siteTwo σ τ : ℂ)) *ᵥ liftConj x L) := by
  rw [dot_adjointMap_midpoint, form_siteOne, form_siteTwo]
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-! ### The certificate -/

/-- The labels of the first square sum as functions of the label string. -/
def pVecAt (k : Fin 26) (ι : Fin 3 → Fin 3) : ℚ := pVec k (ι 0) (ι 1) (ι 2)

/-- The labels of the second square sum as functions of the label string. -/
def qVecAt (k : Fin 26) (ι : Fin 3 → Fin 3) : ℚ := qVec k (ι 0) (ι 1) (ι 2)

/-- The coefficients of the second Gram operator as functions of the basis string. -/
def qTabAt (e : Fin 3 → Fin 5) : ℚ := qTab (e 0) (e 1) (e 2)

/-- The squares of the first sum: `|Σ_ι p_k(ι) (⊗_i V_{ι_i}) (x ⊗ conj L)|²`. -/
noncomputable def firstSquare (k : Fin 26) (x : (Fin 3 → Fin 2) → ℂ)
    (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) : ℂ :=
  star (labelMat (siteMapC 0) (fun ι => (pVecAt k ι : ℂ)) *ᵥ liftConj x L) ⬝ᵥ
    (labelMat (siteMapC 0) (fun ι => (pVecAt k ι : ℂ)) *ᵥ liftConj x L)

/-- The squares of the second sum: `|Σ_ι q_k(ι) (⊗_i V'_{ι_i}) (x ⊗ L)|²`. -/
noncomputable def secondSquare (k : Fin 26) (x : (Fin 3 → Fin 2) → ℂ)
    (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) : ℂ :=
  star (labelMat (siteMapC 1) (fun ι => (qVecAt k ι : ℂ)) *ᵥ liftPlain x L) ⬝ᵥ
    (labelMat (siteMapC 1) (fun ι => (qVecAt k ι : ℂ)) *ᵥ liftPlain x L)

/-- The decomposition law: the site identities, the Gram identity of the second operator and the
coefficient identity give `729 · 300⁶ xᴴ (Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ) x` as a sum of squares
with the weights `pWeight` and `729 qWeight`. -/
theorem schwarz_form_identity_of
    (h1 : ∀ σ τ : SitePoint, 9 * siteOne σ τ = ∑ g, coefOne g * siteBasis 0 g σ τ)
    (h2 : ∀ σ τ : SitePoint, 9 * siteTwo σ τ = ∑ g, coefTwo g * siteBasis 0 g σ τ)
    (h3 : ∀ σ τ : SitePoint, siteThree σ τ = ∑ g, coefThree g * siteBasis 0 g σ τ)
    (hs : ∀ side : Fin 2, ∀ a b : Fin 3, ∀ σ τ : SitePoint, siteGram side a b σ τ =
      ∑ g, if pairOne g = a ∧ pairTwo g = b then siteBasis side g σ τ else 0)
    (hg : ∀ e : Fin 5, ∀ σ τ : SitePoint,
      9 * siteBasis 1 e (σ.1, τ.2) (τ.1, σ.2) = ∑ g, gammaNine e g * siteBasis 0 g σ τ)
    (hq : ∀ e : Fin 3 → Fin 5, qTabAt e =
      ∑ k, qWeight k * qVecAt k (fun i => pairOne (e i)) * qVecAt k (fun i => pairTwo (e i)))
    (hc : ∀ f : Fin 3 → Fin 5, (coefW f : ℚ) =
      ∑ k, pWeight k * pVecAt k (fun i => pairOne (f i)) * pVecAt k (fun i => pairTwo (f i)) +
        ∑ e : Fin 3 → Fin 5, qTabAt e * ∏ i, (gammaNine (e i) (f i) : ℚ))
    (L : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) (x : (Fin 3 → Fin 2) → ℂ) :
    (729 * 300 ^ 6 : ℂ) * (star x ⬝ᵥ
        ((adjointMap (krausPow (depolarizing (47 / 200)) 3) (L * Lᴴ + Lᴴ * L) -
          (2 : ℂ) • (adjointMap (krausPow (depolarizing (47 / 200)) 3) L *
            (adjointMap (krausPow (depolarizing (47 / 200)) 3) L)ᴴ)) *ᵥ x)) =
      ∑ k, (pWeight k : ℂ) * firstSquare k x L +
        ∑ k, ((729 * qWeight k : ℚ) : ℂ) * secondSquare k x L := by
  set z := liftConj x L
  have e1 : (9 : ℂ) ^ 3 * (star z ⬝ᵥ (tensorMat (fun _ σ τ => (siteOne σ τ : ℂ)) *ᵥ z)) =
      ∑ f : Fin 3 → Fin 5, (∏ i, (coefOne (f i) : ℂ)) * basisForm 0 z f :=
    form_expand 9 _ (fun _ g => (coefOne g : ℂ)) (fun g σ τ => (siteBasis 0 g σ τ : ℂ))
      (fun _ σ τ => by exact_mod_cast h1 σ τ) z
  have e2 : (9 : ℂ) ^ 3 * (star z ⬝ᵥ (tensorMat (fun _ σ τ => (siteTwo σ τ : ℂ)) *ᵥ z)) =
      ∑ f : Fin 3 → Fin 5, (∏ i, (coefTwo (f i) : ℂ)) * basisForm 0 z f :=
    form_expand 9 _ (fun _ g => (coefTwo g : ℂ)) (fun g σ τ => (siteBasis 0 g σ τ : ℂ))
      (fun _ σ τ => by exact_mod_cast h2 σ τ) z
  have e3 : (1 : ℂ) ^ 3 * (star z ⬝ᵥ (tensorMat (fun _ σ τ => (siteThree σ τ : ℂ)) *ᵥ z)) =
      ∑ f : Fin 3 → Fin 5, (∏ i, (coefThree (f i) : ℂ)) * basisForm 0 z f :=
    form_expand 1 _ (fun _ g => (coefThree g : ℂ)) (fun g σ τ => (siteBasis 0 g σ τ : ℂ))
      (fun _ σ τ => by rw [one_mul]; exact_mod_cast h3 σ τ) z
  have hsum : ∑ f : Fin 3 → Fin 5, (coefW f : ℂ) * basisForm 0 z f =
      300 ^ 3 * ∑ f : Fin 3 → Fin 5, (∏ i, (coefOne (f i) : ℂ)) * basisForm 0 z f +
        300 ^ 3 * ∑ f : Fin 3 → Fin 5, (∏ i, (coefTwo (f i) : ℂ)) * basisForm 0 z f -
        1458 * ∑ f : Fin 3 → Fin 5, (∏ i, (coefThree (f i) : ℂ)) * basisForm 0 z f := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [coefW]
    push_cast
    ring
  have hU12 := form_siteOne_add_siteTwo x L
  have hU3 := form_siteThree L x
  have hΓ : ∀ e : Fin 3 → Fin 5, 729 * basisForm 1 (liftPlain x L) e =
      ∑ f : Fin 3 → Fin 5, (∏ i, (gammaNine (e i) (f i) : ℂ)) * basisForm 0 z f := by
    intro e
    rw [show (729 : ℂ) = 9 ^ 3 by norm_num, basisForm, swap_form]
    exact form_expand 9 _ (fun i g => (gammaNine (e i) g : ℂ))
      (fun g σ τ => (siteBasis 0 g σ τ : ℂ)) (fun i σ τ => by exact_mod_cast hg (e i) σ τ) z
  have hP : ∀ k, firstSquare k x L = ∑ f : Fin 3 → Fin 5,
      ((pVecAt k (fun i => pairOne (f i)) * pVecAt k (fun i => pairTwo (f i)) : ℚ) : ℂ) *
        basisForm 0 z f := fun k => square_eq 0 (hs 0) (pVecAt k) z
  have hQ : ∀ k, secondSquare k x L = ∑ e : Fin 3 → Fin 5,
      ((qVecAt k (fun i => pairOne (e i)) * qVecAt k (fun i => pairTwo (e i)) : ℚ) : ℂ) *
        basisForm 1 (liftPlain x L) e := fun k => square_eq 1 (hs 1) (qVecAt k) (liftPlain x L)
  have hL : (729 * 300 ^ 6 : ℂ) * (star x ⬝ᵥ
        ((adjointMap (krausPow (depolarizing (47 / 200)) 3) (L * Lᴴ + Lᴴ * L) -
          (2 : ℂ) • (adjointMap (krausPow (depolarizing (47 / 200)) 3) L *
            (adjointMap (krausPow (depolarizing (47 / 200)) 3) L)ᴴ)) *ᵥ x)) =
      ∑ f : Fin 3 → Fin 5, (coefW f : ℂ) * basisForm 0 z f := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    linear_combination (729 * 300 ^ 3 : ℂ) * hU12 - 1458 * hU3 + 300 ^ 3 * e1 + 300 ^ 3 * e2 -
      1458 * e3 - hsum
  rw [hL]
  simp only [hP, hQ]
  rw [sum_mul_sum_comm, sum_mul_sum_comm]
  have hQ2 : ∑ e : Fin 3 → Fin 5, (∑ k, ((729 * qWeight k : ℚ) : ℂ) *
        ((qVecAt k (fun i => pairOne (e i)) * qVecAt k (fun i => pairTwo (e i)) : ℚ) : ℂ)) *
        basisForm 1 (liftPlain x L) e =
      ∑ f : Fin 3 → Fin 5, (∑ e : Fin 3 → Fin 5, (qTabAt e : ℂ) *
        ∏ i, (gammaNine (e i) (f i) : ℂ)) * basisForm 0 z f := by
    refine Eq.trans ?_ (sum_mul_sum_comm (fun e : Fin 3 → Fin 5 => (qTabAt e : ℂ))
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
theorem nine_siteOne : ∀ σ τ : SitePoint, 9 * siteOne σ τ = ∑ g, coefOne g * siteBasis 0 g σ τ := by
  decide +kernel

/-- `9 w₂` in the basis (fixed table, `decide +kernel`). -/
theorem nine_siteTwo : ∀ σ τ : SitePoint, 9 * siteTwo σ τ = ∑ g, coefTwo g * siteBasis 0 g σ τ := by
  decide +kernel

/-- `w₃` in the basis (fixed table, `decide +kernel`). -/
theorem siteThree_basis :
    ∀ σ τ : SitePoint, siteThree σ τ = ∑ g, coefThree g * siteBasis 0 g σ τ := by
  decide +kernel

/-- The site Gram matrices: `V_aᵀ V_b` is the basis element of `(a, b)`, or `0` for a mixed pair
(fixed table, `decide +kernel`). -/
theorem siteGram_split : ∀ side : Fin 2, ∀ a b : Fin 3, ∀ σ τ : SitePoint, siteGram side a b σ τ =
    ∑ g, if pairOne g = a ∧ pairTwo g = b then siteBasis side g σ τ else 0 := by
  decide +kernel

/-- `9 Γ C'_e` in the basis (fixed table, `decide +kernel`). -/
theorem nine_swap : ∀ e : Fin 5, ∀ σ τ : SitePoint,
    9 * siteBasis 1 e (σ.1, τ.2) (τ.1, σ.2) = ∑ g, gammaNine e g * siteBasis 0 g σ τ := by
  decide +kernel

/-- The Gram identity of the second operator (fixed certificate, `decide +kernel`). -/
theorem qTab_gram : ∀ e : Fin 3 → Fin 5, qTabAt e =
    ∑ k, qWeight k * qVecAt k (fun i => pairOne (e i)) * qVecAt k (fun i => pairTwo (e i)) := by
  decide +kernel

/-- The coefficient identity `W = P + Γ^{⊗3} Q` (fixed certificate, `decide +kernel`). -/
theorem coefW_split : ∀ f : Fin 3 → Fin 5, (coefW f : ℚ) =
    ∑ k, pWeight k * pVecAt k (fun i => pairOne (f i)) * pVecAt k (fun i => pairTwo (f i)) +
      ∑ e : Fin 3 → Fin 5, qTabAt e * ∏ i, (gammaNine (e i) (f i) : ℚ) := by
  decide +kernel

/-- The weights are nonnegative (fixed certificate, `decide +kernel`). -/
theorem weights_nonneg : ∀ k, 0 ≤ pWeight k ∧ 0 ≤ qWeight k := by
  decide +kernel

/-- Three uses of `D_{47/200}` pass the symmetrized Schwarz test. -/
theorem schwarzTest_three_midpoint : SchwarzTest (krausPow (depolarizing (47 / 200)) 3) := by
  intro L
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, ← adjointMap_conjTranspose,
      conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, star_ofNat]
  · have key := schwarz_form_identity_of nine_siteOne nine_siteTwo siteThree_basis siteGram_split
      nine_swap qTab_gram coefW_split L x
    have hR : 0 ≤ ∑ k, (pWeight k : ℂ) * firstSquare k x L +
        ∑ k, ((729 * qWeight k : ℚ) : ℂ) * secondSquare k x L := by
      refine add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (dotProduct_star_self_nonneg _))
        (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (dotProduct_star_self_nonneg _))
      · rw [← Complex.ofReal_ratCast]
        exact Complex.zero_le_real.mpr (Rat.cast_nonneg.mpr (weights_nonneg k).1)
      · rw [← Complex.ofReal_ratCast]
        exact Complex.zero_le_real.mpr
          (Rat.cast_nonneg.mpr (mul_nonneg (by norm_num) (weights_nonneg k).2))
    have hQ : star x ⬝ᵥ ((adjointMap (krausPow (depolarizing (47 / 200)) 3) (L * Lᴴ + Lᴴ * L) -
          (2 : ℂ) • (adjointMap (krausPow (depolarizing (47 / 200)) 3) L *
            (adjointMap (krausPow (depolarizing (47 / 200)) 3) L)ᴴ)) *ᵥ x) =
        ((1 / (729 * 300 ^ 6) : ℝ) : ℂ) * ((729 * 300 ^ 6 : ℂ) * (star x ⬝ᵥ
          ((adjointMap (krausPow (depolarizing (47 / 200)) 3) (L * Lᴴ + Lᴴ * L) -
            (2 : ℂ) • (adjointMap (krausPow (depolarizing (47 / 200)) 3) L *
              (adjointMap (krausPow (depolarizing (47 / 200)) 3) L)ᴴ)) *ᵥ x))) := by
      push_cast
      ring
    rw [hQ, key]
    exact mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) hR

/-- Three uses pass the test on the whole segment `47/200 ≤ p ≤ 3/4` (monotonicity in `p`). -/
theorem schwarzTest_three_of_midpoint_le {p : ℝ} (hp : 47 / 200 ≤ p) (hp' : p ≤ 3 / 4) :
    SchwarzTest (krausPow (depolarizing p) 3) :=
  schwarzTest_depolarizing_mono (by norm_num) hp hp' schwarzTest_three_midpoint

end DepolarizingThreshold
