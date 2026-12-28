import DepolarizingThreshold.ErasureValuedRecursion

/-! A valued step of the erasure site at `p = 10/41`.

At `η = 1 - 4p/3 = 83/123` (`p = 10/41`, the rational of least denominator between the threshold
point `p_E` of `D_p ⊗ E` and `1/4`; `(83/123)³ + 3 (83/123)² - 83/123 - 1 < 0`) the table of the
Schwarz form, `W = tableOne ⊗ e₁ + tableTwo ⊗ e₂ - 2 tableThree ⊗ e₃`, is the sum of twenty-four
products `c (u uᵀ) ⊗ (f fᵀ)` (`c ≥ 0`, a qubit label vector `u` of one block, `siteSquare`, in
`SideP`; an erasure label vector `f` of one type, `flagSquare`, in `FlagP`) and of the exchange
`siteGamma ⊗ flagGamma` of twenty-five such products (`schwarz_eq_sides`, from one fixed integer
certificate, `separableStep_certificate`). The products come from the separable cover of real
positive tables with a symmetric off-diagonal block on the forced face, where every block is
`v vᵀ ⊗ F + Σ (μ v + q)(μ v + q)ᵀ ⊗ Y` with `v = (2, -1)`, `q = (1, 2)` and rational nodes `μ`.

The coordinates of `tableOne ⊗ e₁` minus the first products, of `tableTwo ⊗ e₂` minus the exchanged
products and of `2 tableThree ⊗ e₃` in the basis `siteGamma (stepBase i)` of the qubit tables with
equal entries `1`, `2` (a basis inside `SideP ∩ SideQ`) are the slots of four generators, and their
node is `0`. This gives `separableStep : ValuedStep FlagP FlagQ FlagNode eOne eTwo eThree η` at
`η = 1 - 4 (10/41)/3`; its generator `1` has `evOne (E₂ 1) < 0` (`separableStep_evOne_neg`).

Tactic marks: `decide +kernel`: 2 sites, each on one fixed object (`separableStep_certificate`: the
165 coordinates of `W` over `ℤ`, the sign of `evOne (E₂ 1)`, the block supports of the qubit vectors
and the quotients of `stepScale`; `gammaE_eq_exchangeColumn`: the columns of `gammaE`);
`fin_cases`: 5 sites (`siteMatrix_siteSquare`, `sideP_of_det`, `sideP_stepBase`,
`sideP_siteGamma_stepBase`, `dual_expand`), each on one fixed finite index; `omega`: none.
-/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

namespace HalfErasure

noncomputable section

/-! ### Rank-one tables -/

/-- The qubit table of a label vector: the products of its entries at the five label pairs. -/
def siteSquare {R : Type*} [Mul R] (u : Fin 3 → R) : Fin 5 → R :=
  fun k => u (dPairOne k) * u (dPairTwo k)

/-- The erasure table of a label vector: the products of its entries at the thirty-three label
pairs. -/
def flagSquare {R : Type*} [Mul R] (f : Fin 13 → R) : Fin 33 → R :=
  fun h => f (flagPairOne h) * f (flagPairTwo h)

/-- A label vector restricted to the labels of one type. -/
def typeMask {R : Type*} [Zero R] (e : Fin 7) (g : Fin 13 → R) : Fin 13 → R :=
  fun l => if eType l = e then g l else 0

theorem siteMatrix_siteSquare (u : Fin 3 → ℝ) (h0 : u 0 * u 2 = 0) (h1 : u 1 * u 2 = 0) :
    siteMatrix (siteSquare u) = vecMulVec u u := by
  have h0' : u 2 * u 0 = 0 := by rw [mul_comm]; exact h0
  have h1' : u 2 * u 1 = 0 := by rw [mul_comm]; exact h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [siteMatrix, siteSquare, dPairOne, dPairTwo, vecMulVec_apply, h0, h1, h0', h1']

theorem sideP_siteSquare (u : Fin 3 → ℝ) (h0 : u 0 * u 2 = 0) (h1 : u 1 * u 2 = 0) :
    SideP (siteSquare u) := by
  have h := posSemidef_vecMulVec_self_star u
  rw [star_trivial] at h
  rw [SideP, siteMatrix_siteSquare u h0 h1]
  exact h

theorem flagMatrix_flagSquare (f : Fin 13 → ℝ)
    (hf : ∀ l l', eType l ≠ eType l' → f l * f l' = 0) :
    flagMatrix (flagSquare f) = vecMulVec f f := by
  ext l l'
  simp only [flagMatrix, flagSquare, vecMulVec_apply]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := flagPair_of_type l l' h
    rw [h1, h2]
  · exact (hf l l' h).symm

theorem flagP_flagSquare (f : Fin 13 → ℝ)
    (hf : ∀ l l', eType l ≠ eType l' → f l * f l' = 0) : FlagP (flagSquare f) := by
  have h := posSemidef_vecMulVec_self_star f
  rw [star_trivial] at h
  rw [FlagP, flagMatrix_flagSquare f hf]
  exact h

theorem typeMask_mul_eq_zero (e : Fin 7) (g : Fin 13 → ℝ) (l l' : Fin 13)
    (h : eType l ≠ eType l') : typeMask e g l * typeMask e g l' = 0 := by
  by_cases h1 : eType l = e
  · by_cases h2 : eType l' = e
    · exact absurd (h1.trans h2.symm) h
    · simp [typeMask, h2]
  · simp [typeMask, h1]

theorem flagP_zero : FlagP 0 := by
  have h : flagMatrix 0 = 0 := by
    ext l l'
    simp [flagMatrix]
  rw [FlagP, h]
  exact PosSemidef.zero

theorem flagNode_zero : FlagNode 0 :=
  ⟨0, 0, flagP_zero, ⟨0, flagP_zero, (map_zero flagGamma).symm⟩, (add_zero 0).symm⟩

/-- A qubit table with positive entry `0`, equal entries `1`, `2`, a positive `2 × 2` block and a
positive entry `4` is in `SideP`: it is a positive sum of three tables `siteSquare`. -/
theorem sideP_of_det (t : Fin 5 → ℝ) (h0 : 0 < t 0) (h21 : t 2 = t 1)
    (hd : t 1 * t 1 ≤ t 0 * t 3) (h4 : 0 ≤ t 4) : SideP t := by
  have hne : t 0 ≠ 0 := h0.ne'
  have e : t = t 0 • siteSquare ![1, t 1 / t 0, 0] +
      (t 3 - t 1 * t 1 / t 0) • siteSquare ![0, 1, 0] + t 4 • siteSquare ![0, 0, 1] := by
    funext k
    fin_cases k <;> simp [siteSquare, dPairOne, dPairTwo, h21]
    all_goals field_simp
    ring
  have hc : 0 ≤ t 3 - t 1 * t 1 / t 0 := by
    rw [sub_nonneg, div_le_iff₀ h0, mul_comm (t 3)]
    exact hd
  rw [e]
  exact (((sideP_siteSquare _ (by simp) (by simp)).smul h0.le).add
    ((sideP_siteSquare _ (by simp) (by simp)).smul hc)).add
    ((sideP_siteSquare _ (by simp) (by simp)).smul h4)

/-! ### The exchange of the erasure site, column by column -/

/-- The nonzero entries of the column `h` of `36 Γ` of the erasure site, with their rows. -/
def exchangeColumn : Fin 33 → List (Fin 33 × ℤ) :=
  ![[(0, -12), (16, 288)],
    [(0, 24), (4, 36), (16, -144)],
    [(8, 36)],
    [(27, 144)],
    [(0, 24), (1, 36), (16, -144)],
    [(0, -12), (5, 36), (16, 72)],
    [(9, 36)],
    [(18, 36), (27, -72)],
    [(2, 36)],
    [(6, 36)],
    [(10, 36)],
    [(19, 36)],
    [(28, 144)],
    [(20, 36), (28, -72)],
    [(23, 36)],
    [(32, 36)],
    [(0, 4), (16, 12)],
    [(30, -18), (31, 108)],
    [(3, 18), (7, 36)],
    [(11, 36)],
    [(12, 18), (13, 36)],
    [(21, 36)],
    [(24, 36)],
    [(14, 36)],
    [(22, 36)],
    [(25, 36)],
    [(30, 9), (31, 18)],
    [(3, 9)],
    [(12, 9)],
    [(29, 36)],
    [(17, -18), (26, 108)],
    [(17, 9), (26, 18)],
    [(15, 36)]]

/-- `36 Γ` of the erasure site, column by column: the entry `h` of `b (36 Γ)`. -/
def flagExchange {R : Type*} [Ring R] (b : Fin 33 → R) (h : Fin 33) : R :=
  ((exchangeColumn h).map fun t => (t.2 : R) * b t.1).sum

/-- The columns of `36 Γ` (one fixed table). -/
theorem gammaE_eq_exchangeColumn :
    ∀ i h, gammaE i h = ((exchangeColumn h).map fun t => if t.1 = i then t.2 else 0).sum := by
  decide +kernel

theorem sum_mul_column {R : Type*} [CommRing R] (b : Fin 33 → R) (l : List (Fin 33 × ℤ)) :
    ∑ i, b i * (((l.map fun t => if t.1 = i then t.2 else 0).sum : ℤ) : R) =
      (l.map fun t => (t.2 : R) * b t.1).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add, Finset.sum_add_distrib, ih]
    congr 1
    simp [Int.cast_ite, mul_ite, Finset.sum_ite_eq, mul_comm]

theorem flagExchange_eq_sum {R : Type*} [CommRing R] (b : Fin 33 → R) (h : Fin 33) :
    flagExchange b h = ∑ i, b i * (gammaE i h : R) := by
  rw [flagExchange, ← sum_mul_column b (exchangeColumn h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gammaE_eq_exchangeColumn i h]


/-! ### The certificate at `p = 10/41` -/

/-- The scale of the products: the common denominator of their weights. -/
def stepScale : ℕ :=
  (554840596356229672404095732833357807500000000000000000000000 +
    10 ^ 60 * (141388729438587953581438907687780514900420212940198415989246 +
    10 ^ 60 * (190089234340910653644755063870543025314007800346931998717421 +
    10 ^ 60 * (377518729667410368989397835187723616399978784062109936260669 +
    10 ^ 60 * 346400631714774167537192073881142797))))

/-- `stepScale / 6535728`. -/
def stepRatio : ℕ :=
  (601777576245614315073955403911505012656250000000000000000000 +
    10 ^ 60 * (53531778156730120743695818038772067592242960603656232358264 +
    10 ^ 60 * (486942723150234272434632170242559646078145435980169362453884 +
    10 ^ 60 * (55813426984527150978493748423715795351889858326231456099448 +
    10 ^ 60 * 53001078336609811108600614022))))

/-- `stepScale / 2214`. -/
def stepRatioTwo : ℕ :=
  (447405077053458098316352346762797361250000000000000000000000 +
    10 ^ 60 * (25809118667316435390054850455143532301219701993197921597104 +
    10 ^ 60 * (454918739491572227034166556036075222685327013459957963865726 +
    10 ^ 60 * (761236458324149688513545346809027878778861779035258405571933 +
    10 ^ 60 * 156459183249672162392589012593108))))

/-- The qubit label vectors of the first products (side `x ⊗ conj L`). -/
def atomOneSite : Fin 25 → Fin 3 → ℤ :=
  ![
    ![2, -1, 0],
    ![2, -1, 0],
    ![2, -1, 0],
    ![9448982479087, 967176917683, 0],
    ![2, -1, 0],
    ![2, -1, 0],
    ![5371449290620, 2594700476971, 0],
    ![2, -1, 0],
    ![709234826884, 828204126613, 0],
    ![2, -1, 0],
    ![845063639, 180006696, 0],
    ![2, -1, 0],
    ![10757744895875, 1156508770352, 0],
    ![2, -1, 0],
    ![378146831893, 659547583306, 0],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 0]]

/-- The erasure types of the first products (side `x ⊗ conj L`). -/
def atomOneType : Fin 25 → Fin 7 :=
  ![0, 0, 0, 0, 2, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 0, 0, 0, 2, 2, 3, 4, 5, 6, 0]

/-- The erasure label vectors of the first products (side `x ⊗ conj L`). -/
def atomOneLabel : Fin 25 → Fin 13 → ℤ :=
  ![
    ![77500000000000, 0, -92400440420631, 77500000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 2251583887368726574679, -1359339266250000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 15813550980581261423369033, 0, -5030251133866460917512472, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![2500000000000, 0, 1484233329089, 2500000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 81145564628075476693, 45478030000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 731706267113, 0, 467842162410, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The weights of the first products (side `x ⊗ conj L`), times `stepScale`. -/
def atomOneWeight : Fin 25 → ℕ :=
  ![
    (274731249628850826195644693461980707652553491482269911759016 +
      10 ^ 60 * (13814538676971827620945664591294318184481164035446993500201 +
      10 ^ 60 * (562985166134914997157341559665176867221232697919746558530798 +
      10 ^ 60 * (151371916221823531897551288918756884204306860314768417571467 +
      10 ^ 60 * 2363506)))),
    (224743461892602950450099809560392550358106053790465657643864 +
      10 ^ 60 * (455966019529510752818969643409123634816689619597132530709755 +
      10 ^ 60 * (868350109767624313725750435679910988871100194797325704824713 +
      10 ^ 60 * 43038037689767539572249177534359314587204177961))),
    (395945281244880173909163022096574428022024464560000000000000 +
      10 ^ 60 * (481529704409154530701518300380459937037328524490610959429302 +
      10 ^ 60 * (238985631529020764982334177161412378891277112036146129180001 +
      10 ^ 60 * (426908610282071800935342059674141504567902626777083948132165 +
      10 ^ 60 * 8265785312789307833107594179030133)))),
    (793756815043150671668451327010467117597219501170000000000000 +
      10 ^ 60 * (903702400237157414711945015928660803209900202558062449825245 +
      10 ^ 60 * (158238580649030196451173574204289451171336387752394681094563 +
      10 ^ 60 * (800686959133508186553992697972047340373100702019367187080413 +
      10 ^ 60 * 989609801)))),
    (806758320418704362073728787740087010567598893342500000000000 +
      10 ^ 60 * (396091655321058156632112540971426544580892938302285656814837 +
      10 ^ 60 * (766564197897673639810358202681603272982172536161025996402325 +
      10 ^ 60 * 33726810485675953524663200231401485253412952))),
    (549397732207234078649603167125482073331775112100000000000000 +
      10 ^ 60 * (541892188163266885711856757137836748839953146879789164634784 +
      10 ^ 60 * (740452303470252219061753026797466299095271636516673748119858 +
      10 ^ 60 * (290755189859589856030507186501299741355744848210310726925377 +
      10 ^ 60 * 1292608702130759236896006060442993)))),
    (200195823484173546121695632450858279498784362802500000000000 +
      10 ^ 60 * (449576827063832808796740560104518780506337278134218265585296 +
      10 ^ 60 * (844075236520789009084723553245852376246990004618913041004976 +
      10 ^ 60 * (27639344690973836105803235421869338940102095736918561232415 +
      10 ^ 60 * 533340637)))),
    (861620756977075748414030182147016666831048186972750000000000 +
      10 ^ 60 * (691326810907092913396157891615638229919378810163556372453608 +
      10 ^ 60 * (610680779552545022027347241988740305538863244975347568439767 +
      10 ^ 60 * (382663950503907199534229876681707244235066676617284200501697 +
      10 ^ 60 * 396288021472111339447767362436386)))),
    (296733276955254775070634082312035513485595548022750000000000 +
      10 ^ 60 * (518860270849552130995863387030722757687714039110946376695751 +
      10 ^ 60 * (857691973330273129464852383520246463432201067297297668400300 +
      10 ^ 60 * (761686047623387362998726372672579979267375130020388070629646 +
      10 ^ 60 * 1190486139)))),
    (398364075771339363047070454338278877352383852785000000000000 +
      10 ^ 60 * (148284843535627521298299390092403530033853059657679928544585 +
      10 ^ 60 * (631299263710696530383133776292676069572858379986807300043640 +
      10 ^ 60 * (495063293699981647742532699289879580485296728063150609245833 +
      10 ^ 60 * 7537180603198946943129852114683361)))),
    (584854864886550358573620657291997798379300043865000000000000 +
      10 ^ 60 * (202705630179579965975556772659997075722367745506735530347908 +
      10 ^ 60 * (181633068408947401478432506911856928331455618248380646548784 +
      10 ^ 60 * (814411327012293816738722683534510483733784192672419482748233 +
      10 ^ 60 * 46567066580985572)))),
    (210424155109025048667745232623977563603464182247500000000000 +
      10 ^ 60 * (158312264018038433869425736219823238332479653488617867204496 +
      10 ^ 60 * (498877829124852785062692126229950624903104399864681088567864 +
      10 ^ 60 * (364920784175249078295393154771158821232293113108639283600637 +
      10 ^ 60 * 1119412763523900399704047601491372)))),
    (820933073819829490703031761396350389027702685047500000000000 +
      10 ^ 60 * (285880970744063354769265411056601911810163092619857616541312 +
      10 ^ 60 * (463331539484066125898451598301400523815898975742703426057355 +
      10 ^ 60 * (286467676358182525999401464425988163280832969557051497552616 +
      10 ^ 60 * 215462970)))),
    (682998044294522250640024120503015386862944431696000000000000 +
      10 ^ 60 * (991698033196275028560735561446486576308299556896843823633826 +
      10 ^ 60 * (851887334682053427950200309672250545370751375945378125537950 +
      10 ^ 60 * (707785274776987230836485276231918925552155690425447797431200 +
      10 ^ 60 * 2103932373762593614028742618210404)))),
    (901535868649430566539090550025886744645052525204000000000000 +
      10 ^ 60 * (369347735615263858312112936569856822856511987134981906784918 +
      10 ^ 60 * (136794437482526408370046515942750843860277692606702135157559 +
      10 ^ 60 * (970818784866384344002155386405250977898847755646347365140524 +
      10 ^ 60 * 13274549184)))),
    (363903046378233349110734231696246571065914612327509640951556 +
      10 ^ 60 * (593046443071865484370323282589179735412593248175521456459303 +
      10 ^ 60 * (92357692912826897830187055739966373031126509332979315440712 +
      10 ^ 60 * (398950919656284840297948035956666637279003243345109788889212 +
      10 ^ 60 * 500669386)))),
    (458420464600604943127146514483280920376523725326153674682076 +
      10 ^ 60 * (227559861600379202761199191189454454989903297182967553544553 +
      10 ^ 60 * (858971408120209688893393133356043477652587824124770503004705 +
      10 ^ 60 * 18510046310986840865217084709923158162499809866684))),
    (714059991403823178308070804860856446960156858090000000000000 +
      10 ^ 60 * (515141353055155973612381130165316965719752313905225199585676 +
      10 ^ 60 * (320371435724471161638922804944967428792615512565652301892632 +
      10 ^ 60 * (890684027068812929342211295563673080067114197606452682842204 +
      10 ^ 60 * 1058825588546279835573564687608796)))),
    (646589893461161253989903576764609740559027645005000000000000 +
      10 ^ 60 * (645008255627330317759163635963888616869926453730277070988480 +
      10 ^ 60 * (383111901857306265195073594343346126828568233370320774831215 +
      10 ^ 60 * (533702261448232888768937450754779595517020256422321615731131 +
      10 ^ 60 * 14540294294)))),
    (444229593770229499861045176909913157788061888940000000000000 +
      10 ^ 60 * (652108486862367420006175648777623117846372345560871948329495 +
      10 ^ 60 * (845120234067942223076465686753350733240849270626668728496546 +
      10 ^ 60 * (190645180440909814344570214776275865053577631841132155393305 +
      10 ^ 60 * 1549191007182753387384828409467065)))),
    (147971276541669956495140659642684990567315569557500000000000 +
      10 ^ 60 * (780668565061584151688616310611614459796580613880167051795571 +
      10 ^ 60 * (8555131430574038877523624172100379562915337210824606545911 +
      10 ^ 60 * (783964309658259942444874255911086735355320161082010401444460 +
      10 ^ 60 * 284177335046980812128504681511486)))),
    (747964943971801355233021028860603345700079019140000000000000 +
      10 ^ 60 * (14981258421803424542356188330401978505246746027860418684609 +
      10 ^ 60 * (741566951761706611841519865371725100897961638897780328786671 +
      10 ^ 60 * (947262895421722860407582167406645130425446929622570586461592 +
      10 ^ 60 * 818915189622498250883715090109473)))),
    (131170574708395444507761410755956407008768598070000000000000 +
      10 ^ 60 * (151613254457984843340493443001835236082482396854833167088225 +
      10 ^ 60 * (805625927789438769257536265488426789489643349296933506953091 +
      10 ^ 60 * (698199141872805401842846542529065269283126232906262791072494 +
      10 ^ 60 * 253468452060177245047332789377571)))),
    (32308602834463757032580771616808946760118022050000000000000 +
      10 ^ 60 * (257598171361217694063075824056635902647528413168978334959483 +
      10 ^ 60 * (860728988577843969187795526794720645732700498388792632465122 +
      10 ^ 60 * (386897458690694650623429549925142339859685907336840818287901 +
      10 ^ 60 * 1912323086787351566105772730961919)))),
    0]

/-- The qubit label vectors of the exchanged products (side `x ⊗ L`). -/
def atomTwoSite : Fin 25 → Fin 3 → ℤ :=
  ![
    ![2, -1, 0],
    ![2, -1, 0],
    ![2, -1, 0],
    ![83, 20, 0],
    ![4809353168107, 590452416694, 0],
    ![2, -1, 0],
    ![2, -1, 0],
    ![963468191, 334334046, 0],
    ![2, -1, 0],
    ![19734092, 25721225, 0],
    ![2, -1, 0],
    ![602071284, 128226641, 0],
    ![2, -1, 0],
    ![23005928, 2473363, 0],
    ![2, -1, 0],
    ![92945651, 153851559, 0],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1]]

/-- The erasure types of the exchanged products (side `x ⊗ L`). -/
def atomTwoType : Fin 25 → Fin 7 :=
  ![0, 0, 0, 0, 0, 2, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 0, 0, 0, 2, 2, 3, 4, 5, 6]

/-- The erasure label vectors of the exchanged products (side `x ⊗ L`). -/
def atomTwoLabel : Fin 25 → Fin 13 → ℤ :=
  ![
    ![7568359375, 0, 9026969176, 7568359375, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 19243271013360350669, 13892413037695312500, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 94238958657463374, 0, 150887482109660135, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![2500000000000, 0, -1485975960387, 2500000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 882404642337013693, -389970000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 8532107, 0, 2261819, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The weights of the exchanged products (side `x ⊗ L`), times `stepScale`. -/
def atomTwoWeight : Fin 25 → ℕ :=
  ![
    (590990994408620038373485058605712186398112503905861920358400 +
      10 ^ 60 * (405465353213308475531232864515735990901561615082301378719707 +
      10 ^ 60 * (880729964391376313760267738425531904721436387705974688289547 +
      10 ^ 60 * (160007473713513273685286813092164017058753524261797351596087 +
      10 ^ 60 * 764912292031)))),
    (128105749928854718975315241683695874175920207781321959065600 +
      10 ^ 60 * (341874844962873995912007951433206150836151420525253183608620 +
      10 ^ 60 * (902440836368694153953761319448494397512351299716768202139245 +
      10 ^ 60 * 397884162292242048548786741579755478110064527205930))),
    (597975804561474178113826126833670047954475882786000000000000 +
      10 ^ 60 * (761199082058500924005297857607503773445916851317372362506553 +
      10 ^ 60 * (796505965740070547532702217895879757150975798339320984832697 +
      10 ^ 60 * (559681082364148647393294850166927683730221252193786820802813 +
      10 ^ 60 * 28314480800709462337777815935106)))),
    (67851717497076210049303602607670008437500000000000000000000 +
      10 ^ 60 * (702354518771153413829130545359181378394828640402437488238843 +
      10 ^ 60 * (657961815433489514956421446828373097385430290653446241635922 +
      10 ^ 60 * (703875617989684767318995832282477196901259905550820970732965 +
      10 ^ 60 * 35334052224406540739067076014)))),
    (814611404880913777627973859327296641695076998379000000000000 +
      10 ^ 60 * (244032596805074974612494344425108665603865188082965443686840 +
      10 ^ 60 * (916511586743924148224375021452720809403136997997359784211231 +
      10 ^ 60 * (326979487072284644905757261720963703624992954707220865584788 +
      10 ^ 60 * 11608417)))),
    (268602923944352967719044614978242690612232578736250000000000 +
      10 ^ 60 * (68209860379016250348102471426366663767390135891707222407821 +
      10 ^ 60 * (251609512060940850996286179574157697358479560771356493988607 +
      10 ^ 60 * 6756363890174699376895042576589028269209130004899212647227))),
    (329327313360552911376139948247242924777406850558750000000000 +
      10 ^ 60 * (350950868890325808746218368131049736665746269419289327299354 +
      10 ^ 60 * (250556076814479420087634586917490848587205731914252441844330 +
      10 ^ 60 * (165905387382709342401650531989604318260799801305553656768280 +
      10 ^ 60 * 78505736980478087194908615095197)))),
    (768256697224845646818179852078171237905385193702500000000000 +
      10 ^ 60 * (147576418979712564493697606702514919799489218822597414504570 +
      10 ^ 60 * (342534378981106359406379356394922390591597892358030829356493 +
      10 ^ 60 * (635482620463184165851533562611001283873173596885957913366478 +
      10 ^ 60 * 212237565773650)))),
    (347360046716573550380199393865353749112708487928750000000000 +
      10 ^ 60 * (705583046623309916932686817185878930861428406531682754533859 +
      10 ^ 60 * (888145093184977044283257176072657612460528232161220035442420 +
      10 ^ 60 * (816918226428041925736126814286191168999220623861207568348812 +
      10 ^ 60 * 1446160915269939599226498521004)))),
    (982145300040229395333013517239376839526765654516250000000000 +
      10 ^ 60 * (473185911897753018419205989656516158843196384950645403859327 +
      10 ^ 60 * (701200012076117166090902382337440763189152334260219371507455 +
      10 ^ 60 * (414099635156216816453060036685505322371370582110995552669585 +
      10 ^ 60 * 4866780851966286)))),
    (696636946181622183000389466523013817932462383711250000000000 +
      10 ^ 60 * (262485130825468074079767806975542321090455512092098039503556 +
      10 ^ 60 * (72476115035169827956288834374454702919676477904667090418684 +
      10 ^ 60 * (551718795097733969024990083329256051863765081005710276457011 +
      10 ^ 60 * 27546197538991601304684665481735)))),
    (388283852786591070297404676241211051929763994351250000000000 +
      10 ^ 60 * (50851470838399652062072023142828260028591236500142012843579 +
      10 ^ 60 * (474976687050252980960349233890577932109684972094171319292585 +
      10 ^ 60 * (743220298339000753529256050117111512414182214367978520507938 +
      10 ^ 60 * 403483657233838)))),
    (754663876528943022677669136124746398837775232045000000000000 +
      10 ^ 60 * (782201519140651308953813360651889723367587001271351302444486 +
      10 ^ 60 * (75563591828513765575432760095842161483201500203934692287319 +
      10 ^ 60 * (639451540212845368179263965456140205031218616559524964372792 +
      10 ^ 60 * 4775870309160540649607654531476)))),
    (707753030797287226194647734374340174612141153490000000000000 +
      10 ^ 60 * (122980431696744765957862528384914850255418010093146937646899 +
      10 ^ 60 * (479908307793960650517146381689813254553862417177429527890699 +
      10 ^ 60 * (533207708686593494092551992999995025585591360358905058932859 +
      10 ^ 60 * 99139246445729029)))),
    (149565186850267224154230619741726773923232029312500000000000 +
      10 ^ 60 * (619107501356111544183773074030924522661908623280332819104541 +
      10 ^ 60 * (157651216165832860651523065842646790255165072637302783111004 +
      10 ^ 60 * (139455491806833307291264546475065069599757510596618436669715 +
      10 ^ 60 * 7252206060131089681450226412588)))),
    (412848459790016200565325687039253650302377681167500000000000 +
      10 ^ 60 * (941760954049003249080596547969023181882237204397070743314577 +
      10 ^ 60 * (196938064496926635182523396781835390223412255296035972658420 +
      10 ^ 60 * (772706325409628658555487833608362866001940462308490765926701 +
      10 ^ 60 * 864599266283466)))),
    (467172540266599485645403500715111872132919489544220708768369 +
      10 ^ 60 * (989484711244048967544352849637620925109298127309183708198948 +
      10 ^ 60 * (148433202755903786721698108196728291274787427497941294183458 +
      10 ^ 60 * (883947379381655200124376382827026748880490750751065153669411 +
      10 ^ 60 * 1545275)))),
    (882187584219828175250573158260235564313524066158526381722511 +
      10 ^ 60 * (554935234863900604059036245618374936348379784019862816923060 +
      10 ^ 60 * (474070826713562189653225857468510392214950924460860526046442 +
      10 ^ 60 * 157025752175258659142672694149943944203860373037152742))),
    (116736039353019922367001937148917384021989406357500000000000 +
      10 ^ 60 * (861753866589572759988932834475160276302223202392519003573537 +
      10 ^ 60 * (714053189506912926915113101270655415545468645469604641821226 +
      10 ^ 60 * (52713615187662945180498339124169466435704709578351071753317 +
      10 ^ 60 * 4129672772525818273394312649807)))),
    (792097660294221138198829782816969871805461261112500000000000 +
      10 ^ 60 * (713857275816347252291484816961735215921131150657030271010677 +
      10 ^ 60 * (471893232197076682928430945803252733260820020113755620571804 +
      10 ^ 60 * (101382855302414044606753484026519105415226177536055054396281 +
      10 ^ 60 * 202998293220405093)))),
    (464645195928395173240629584702401893155809594087500000000000 +
      10 ^ 60 * (588639401291720444645257468842319563892901896664408125376396 +
      10 ^ 60 * (424951348576742156714349153951224941915031519406462185232343 +
      10 ^ 60 * (580392349064976182655265424633191879075265542387953466932244 +
      10 ^ 60 * 1757766821696634687068260084877)))),
    (717883568834599318208388239288162869864061853750000000000000 +
      10 ^ 60 * (22541229442173548539157666296029278901089693408402407794717 +
      10 ^ 60 * (942848760410876645814101311380975168665769475933353516876580 +
      10 ^ 60 * (66007177926039614966024675088610892385914232101123121463357 +
      10 ^ 60 * 1614400144106705007807083660323)))),
    (782310975006248168650332917180117300396380010807500000000000 +
      10 ^ 60 * (414421347208636484506372378480730442489261845455261396345077 +
      10 ^ 60 * (365263493423026821256003090521280555260183379029663118660117 +
      10 ^ 60 * (539000366509046455245639708680934781959047491605730488021233 +
      10 ^ 60 * 2786585588166961028110355456321)))),
    (274589183002156439680469424656679202568762443502500000000000 +
      10 ^ 60 * (874263651789539133641845045703814722670750054347646281646790 +
      10 ^ 60 * (605002467789078175550581297915897662510739817185386053711876 +
      10 ^ 60 * (783311700222250337419224937791082071391005251303930822408603 +
      10 ^ 60 * 1353036364269695606336094257082)))),
    (138024852490104295895969708714707895597963299860000000000000 +
      10 ^ 60 * (139774436646370897847991067070174620873428151671271143227769 +
      10 ^ 60 * (153508033168202472740898634032658221902849996941651739446038 +
      10 ^ 60 * (696033925861862168648029913270392750941943155829841862903574 +
      10 ^ 60 * 7010292483545430229210615636547))))]

/-- The table `6535728 W` at `η = 83/123`,
`W = tableOne ⊗ e₁ + tableTwo ⊗ e₂ - 2 tableThree ⊗ e₃`. -/
def schwarzTableInt (k : Fin 5) (h : Fin 33) : ℤ :=
  369 * (123 * dOneZero k + 83 * dOneOne k) * fOne h +
    41 * (123 * dTwoZero k + 83 * dTwoOne k) * fTwo h -
    54 * (15129 * dThreeZZ k + 10209 * dThreeZO k + 6889 * dThreeOO k) * fThree h

/-- The first products summed, times `stepScale`. -/
def sideOneInt (k : Fin 5) (h : Fin 33) : ℤ :=
  ∑ r, (atomOneWeight r : ℤ) * siteSquare (atomOneSite r) k *
    flagSquare (typeMask (atomOneType r) (atomOneLabel r)) h

/-- The exchanged products summed, times `stepScale`. -/
def sideTwoInt (k : Fin 5) (h : Fin 33) : ℤ :=
  ∑ r, (atomTwoWeight r : ℤ) * (∑ i, siteSquare (atomTwoSite r) i * gammaD i k) *
    flagExchange (flagSquare (typeMask (atomTwoType r) (atomTwoLabel r))) h

/-- The value at `L = 1`, `x = |0⟩` of the exchanged products at the qubit coordinate `k`, times
`stepScale / 36`. -/
def twoMassInt (k : Fin 5) : ℤ :=
  ∑ r, (atomTwoWeight r : ℤ) * (∑ i, siteSquare (atomTwoSite r) i * gammaD i k) *
    (typeMask (atomTwoType r) (atomTwoLabel r) 0 + 2 * typeMask (atomTwoType r) (atomTwoLabel r) 1 +
      typeMask (atomTwoType r) (atomTwoLabel r) 2) ^ 2

/-- `648` times the coordinate functional of the generator `1`. -/
def dualTwoInt : Fin 5 → ℤ := ![-50, -27, -27, 54, 174]

/-- The fixed certificate at `p = 10/41` (one `decide +kernel`): the 165 coordinates of
`6535728 stepRatio W = Σ (first products) + Σ (exchanged products)` over `ℤ`, the sign of the
value at `L = 1` of the slot `T2` of the generator `1`, the block supports of the qubit label
vectors and the two quotients of `stepScale`. -/
theorem separableStep_certificate :
    (∀ k h, (stepRatio : ℤ) * schwarzTableInt k h = sideOneInt k h + sideTwoInt k h) ∧
    ∑ k, dualTwoInt k * ((stepRatioTwo : ℤ) * (123 * dTwoZero k + 83 * dTwoOne k) -
      36 * twoMassInt k) < 0 ∧
    (∀ r, atomOneSite r 0 * atomOneSite r 2 = 0 ∧ atomOneSite r 1 * atomOneSite r 2 = 0) ∧
    (∀ r, atomTwoSite r 0 * atomTwoSite r 2 = 0 ∧ atomTwoSite r 1 * atomTwoSite r 2 = 0) ∧
    stepScale = stepRatio * 6535728 ∧ stepScale = stepRatioTwo * 2214 ∧ 0 < stepRatio ∧
    0 < stepRatioTwo := by
  decide +kernel


/-! ### The products as tables of the cones -/

/-- The qubit table of the first product `r`. -/
def stepAtomSiteOne (r : Fin 25) : Fin 5 → ℝ :=
  ((atomOneWeight r : ℝ) / stepScale) • siteSquare fun i => (atomOneSite r i : ℝ)

/-- The erasure table of the first product `r`. -/
def stepAtomFlagOne (r : Fin 25) : Fin 33 → ℝ :=
  flagSquare (typeMask (atomOneType r) fun l => (atomOneLabel r l : ℝ))

/-- The qubit table of the exchanged product `r` before the exchange. -/
def stepAtomSiteTwo (r : Fin 25) : Fin 5 → ℝ :=
  ((atomTwoWeight r : ℝ) / stepScale) • siteSquare fun i => (atomTwoSite r i : ℝ)

/-- The erasure table of the exchanged product `r` before the exchange. -/
def stepAtomFlagTwo (r : Fin 25) : Fin 33 → ℝ :=
  flagSquare (typeMask (atomTwoType r) fun l => (atomTwoLabel r l : ℝ))

theorem sideP_stepAtomSiteOne (r : Fin 25) : SideP (stepAtomSiteOne r) := by
  obtain ⟨-, -, hs, -⟩ := separableStep_certificate
  obtain ⟨h0, h1⟩ := hs r
  refine SideP.smul (sideP_siteSquare _ ?_ ?_) (by positivity)
  · show (atomOneSite r 0 : ℝ) * (atomOneSite r 2 : ℝ) = 0
    exact_mod_cast h0
  · show (atomOneSite r 1 : ℝ) * (atomOneSite r 2 : ℝ) = 0
    exact_mod_cast h1

theorem sideP_stepAtomSiteTwo (r : Fin 25) : SideP (stepAtomSiteTwo r) := by
  obtain ⟨-, -, -, hs, -⟩ := separableStep_certificate
  obtain ⟨h0, h1⟩ := hs r
  refine SideP.smul (sideP_siteSquare _ ?_ ?_) (by positivity)
  · show (atomTwoSite r 0 : ℝ) * (atomTwoSite r 2 : ℝ) = 0
    exact_mod_cast h0
  · show (atomTwoSite r 1 : ℝ) * (atomTwoSite r 2 : ℝ) = 0
    exact_mod_cast h1

theorem flagP_stepAtomFlagOne (r : Fin 25) : FlagP (stepAtomFlagOne r) :=
  flagP_flagSquare _ fun l l' h => typeMask_mul_eq_zero _ _ l l' h

theorem flagP_stepAtomFlagTwo (r : Fin 25) : FlagP (stepAtomFlagTwo r) :=
  flagP_flagSquare _ fun l l' h => typeMask_mul_eq_zero _ _ l l' h

/-- The first products summed at the qubit coordinate `k`. -/
def stepSideOne (k : Fin 5) : Fin 33 → ℝ :=
  ∑ r, stepAtomSiteOne r k • stepAtomFlagOne r

/-- The exchanged products summed at the qubit coordinate `k`. -/
def stepSideTwo (k : Fin 5) : Fin 33 → ℝ :=
  ∑ r, siteGamma (stepAtomSiteTwo r) k • flagGamma (stepAtomFlagTwo r)

theorem siteSquare_intCast (u : Fin 3 → ℤ) (k : Fin 5) :
    ((siteSquare u k : ℤ) : ℝ) = siteSquare (fun i => (u i : ℝ)) k := by
  simp [siteSquare]

theorem typeMask_intCast (e : Fin 7) (g : Fin 13 → ℤ) (l : Fin 13) :
    ((typeMask e g l : ℤ) : ℝ) = typeMask e (fun l => (g l : ℝ)) l := by
  unfold typeMask
  split_ifs <;> simp

theorem flagSquare_typeMask_intCast (e : Fin 7) (g : Fin 13 → ℤ) (h : Fin 33) :
    ((flagSquare (typeMask e g) h : ℤ) : ℝ) = flagSquare (typeMask e fun l => (g l : ℝ)) h := by
  simp only [flagSquare, Int.cast_mul, typeMask_intCast]

theorem stepSideOne_apply (k : Fin 5) (h : Fin 33) :
    stepSideOne k h = (sideOneInt k h : ℝ) / stepScale := by
  simp only [stepSideOne, sideOneInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_natCast, siteSquare_intCast, flagSquare_typeMask_intCast,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [stepAtomSiteOne, stepAtomFlagOne, Pi.smul_apply, smul_eq_mul]
  ring

theorem stepSideTwo_apply (k : Fin 5) (h : Fin 33) :
    stepSideTwo k h = (sideTwoInt k h : ℝ) / stepScale := by
  simp only [stepSideTwo, sideTwoInt, flagExchange_eq_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_id, siteSquare_intCast,
    flagSquare_typeMask_intCast, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [stepAtomSiteTwo, map_smul]
  simp only [stepAtomFlagTwo, Pi.smul_apply, smul_eq_mul, siteGamma_apply, flagGamma,
    LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-! ### The Schwarz form at `p = 10/41` -/

theorem schwarz_apply (k : Fin 5) (h : Fin 33) :
    (tableOne (1 - 4 * (10 / 41) / 3) k • eOne + tableTwo (1 - 4 * (10 / 41) / 3) k • eTwo -
      (2 * tableThree (1 - 4 * (10 / 41) / 3) k) • eThree) h =
      (schwarzTableInt k h : ℝ) / 6535728 := by
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tableOne, tableTwo,
    tableThree, eOne, eTwo, eThree, schwarzTableInt]
  push_cast
  ring

theorem stepScale_eq : (stepScale : ℝ) = stepRatio * 6535728 := by
  obtain ⟨-, -, -, -, h, -⟩ := separableStep_certificate
  rw [h, Nat.cast_mul, Nat.cast_ofNat]

theorem stepScale_two : (stepScale : ℝ) = stepRatioTwo * 2214 := by
  obtain ⟨-, -, -, -, -, h, -⟩ := separableStep_certificate
  rw [h, Nat.cast_mul, Nat.cast_ofNat]

/-- The Schwarz form at `η = 1 - 4 (10/41)/3` is the first products plus the exchanged products. -/
theorem schwarz_eq_sides (k : Fin 5) :
    tableOne (1 - 4 * (10 / 41) / 3) k • eOne + tableTwo (1 - 4 * (10 / 41) / 3) k • eTwo -
      (2 * tableThree (1 - 4 * (10 / 41) / 3) k) • eThree = stepSideOne k + stepSideTwo k := by
  funext h
  have c : ((stepRatio : ℤ) : ℝ) * (schwarzTableInt k h : ℝ) =
      (sideOneInt k h : ℝ) + (sideTwoInt k h : ℝ) := by
    obtain ⟨hid, -⟩ := separableStep_certificate
    exact_mod_cast hid k h
  obtain ⟨-, -, -, -, -, -, hρ0, -⟩ := separableStep_certificate
  have hρ : (stepRatio : ℝ) ≠ 0 := by exact_mod_cast hρ0.ne'
  rw [schwarz_apply, Pi.add_apply, stepSideOne_apply, stepSideTwo_apply, stepScale_eq, ← add_div,
    ← c]
  push_cast
  field_simp

/-! ### The basis of the generators -/

/-- Four qubit tables of `SideP` whose exchanges are a basis of the tables with equal entries
`1`, `2`: the identity table plus one of `e₀`, `e₃`, `e₄`, `(1, 1)(1, 1)ᵀ`. -/
def stepBase : Fin 4 → Fin 5 → ℝ :=
  ![![2, 0, 0, 1, 1], ![1, 0, 0, 2, 1], ![1, 0, 0, 1, 2], ![2, 1, 1, 2, 1]]

/-- The coordinate functionals of the basis `siteGamma (stepBase i)`. -/
def stepDual : Fin 4 → Fin 5 → ℝ :=
  ![![-25 / 324, -1 / 24, -1 / 24, -1 / 36, 101 / 108],
    ![-25 / 324, -1 / 24, -1 / 24, 1 / 12, 29 / 108],
    ![5 / 108, 1 / 72, 1 / 72, -1 / 36, -13 / 36],
    ![2 / 27, 1 / 18, 1 / 18, 0, -4 / 9]]

theorem sideP_stepBase (i : Fin 4) : SideP (stepBase i) := by
  fin_cases i <;> refine sideP_of_det _ ?_ ?_ ?_ ?_ <;> simp [stepBase]
  norm_num

theorem sideP_siteGamma_stepBase (i : Fin 4) : SideP (siteGamma (stepBase i)) := by
  fin_cases i <;> refine sideP_of_det _ ?_ ?_ ?_ ?_ <;>
    simp [stepBase, siteGamma_apply, Fin.sum_univ_five, gammaD] <;> norm_num

/-- A table with equal entries `1`, `2` is the sum of the basis times its coordinates. -/
theorem dual_expand {V : Type*} [AddCommGroup V] [Module ℝ V] (X : Fin 5 → V) (hX : X 1 = X 2)
    (k : Fin 5) : ∑ i, siteGamma (stepBase i) k • ∑ k', stepDual i k' • X k' = X k := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_five, siteGamma_apply]
  fin_cases k
  all_goals simp [stepBase, stepDual, gammaD, ← hX]
  all_goals module

theorem tableOne_one_two (η : ℝ) : tableOne η 1 = tableOne η 2 := by
  simp [tableOne, dOneZero, dOneOne]

theorem tableTwo_one_two (η : ℝ) : tableTwo η 1 = tableTwo η 2 := by
  simp [tableTwo, dTwoZero, dTwoOne]

theorem tableThree_one_two (η : ℝ) : tableThree η 1 = tableThree η 2 := by
  simp [tableThree, dThreeZZ, dThreeZO, dThreeOO]

theorem siteSquare_one_two (u : Fin 3 → ℝ) : siteSquare u 1 = siteSquare u 2 := by
  simp [siteSquare, dPairOne, dPairTwo, mul_comm]

theorem siteGamma_one_two (b : Fin 5 → ℝ) (hb : b 1 = b 2) : siteGamma b 1 = siteGamma b 2 := by
  simp [siteGamma_apply, Fin.sum_univ_five, gammaD, hb]

theorem stepSideOne_one_two : stepSideOne 1 = stepSideOne 2 := by
  simp only [stepSideOne, stepAtomSiteOne, Pi.smul_apply, siteSquare_one_two]

theorem stepSideTwo_one_two : stepSideTwo 1 = stepSideTwo 2 := by
  unfold stepSideTwo
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [siteGamma_one_two]
  simp only [stepAtomSiteTwo, Pi.smul_apply, siteSquare_one_two]

theorem quarter_sum {V : Type*} [AddCommGroup V] [Module ℝ V] (x : Fin 25 → V) :
    ∑ _j : Fin 4, ∑ r, (4⁻¹ : ℝ) • x r = ∑ r, x r := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-! ### The generators -/

/-- The slot `S1` of the generator `i`: the coordinate `i` of `tableOne ⊗ e₁` minus the first
products. -/
def stepSlotOne (i : Fin 4) : Fin 33 → ℝ :=
  ∑ k, stepDual i k • (tableOne (1 - 4 * (10 / 41) / 3) k • eOne - stepSideOne k)

/-- The slot `T2` of the generator `i`: the coordinate `i` of `tableTwo ⊗ e₂` minus the exchanged
products. -/
def stepSlotTwo (i : Fin 4) : Fin 33 → ℝ :=
  ∑ k, stepDual i k • (tableTwo (1 - 4 * (10 / 41) / 3) k • eTwo - stepSideTwo k)

/-- The slot `-S3` of the generator `i`: the coordinate `i` of `2 tableThree ⊗ e₃`. -/
def stepSlotThree (i : Fin 4) : Fin 33 → ℝ :=
  ∑ k, stepDual i k • ((2 * tableThree (1 - 4 * (10 / 41) / 3) k) • eThree)

theorem stepSlotOne_eq (k : Fin 5) :
    tableOne (1 - 4 * (10 / 41) / 3) k • eOne = ∑ i, siteGamma (stepBase i) k • stepSlotOne i +
      ∑ _j : Fin 4, ∑ r : Fin 25, ((0 : Fin 5 → ℝ) k • (0 : Fin 33 → ℝ) +
        ((4⁻¹ : ℝ) • stepAtomSiteOne r) k • stepAtomFlagOne r) := by
  have hX : tableOne (1 - 4 * (10 / 41) / 3) 1 • eOne - stepSideOne 1 =
      tableOne (1 - 4 * (10 / 41) / 3) 2 • eOne - stepSideOne 2 := by
    rw [tableOne_one_two, stepSideOne_one_two]
  have e := dual_expand (fun k' => tableOne (1 - 4 * (10 / 41) / 3) k' • eOne - stepSideOne k')
    hX k
  simp only [stepSlotOne, e, Pi.zero_apply, smul_zero, zero_add, Pi.smul_apply, smul_eq_mul,
    mul_smul, quarter_sum]
  rw [stepSideOne, sub_add_cancel]

theorem stepSlotTwo_eq (k : Fin 5) :
    tableTwo (1 - 4 * (10 / 41) / 3) k • eTwo = ∑ i, siteGamma (stepBase i) k • stepSlotTwo i +
      ∑ _j : Fin 4, ∑ r : Fin 25,
        ((4⁻¹ : ℝ) • siteGamma (stepAtomSiteTwo r)) k • flagGamma (stepAtomFlagTwo r) := by
  have hX : tableTwo (1 - 4 * (10 / 41) / 3) 1 • eTwo - stepSideTwo 1 =
      tableTwo (1 - 4 * (10 / 41) / 3) 2 • eTwo - stepSideTwo 2 := by
    rw [tableTwo_one_two, stepSideTwo_one_two]
  have e := dual_expand (fun k' => tableTwo (1 - 4 * (10 / 41) / 3) k' • eTwo - stepSideTwo k')
    hX k
  simp only [stepSlotTwo, e, Pi.smul_apply, smul_eq_mul, mul_smul, quarter_sum]
  rw [stepSideTwo, sub_add_cancel]

theorem stepSlotThree_eq (k : Fin 5) :
    (2 * tableThree (1 - 4 * (10 / 41) / 3) k) • eThree =
      ∑ i, siteGamma (stepBase i) k • stepSlotThree i +
      ∑ _j : Fin 4, ∑ _r : Fin 25, ((0 : Fin 5 → ℝ) k • (0 : Fin 33 → ℝ) -
        (0 : Fin 5 → ℝ) k • (0 : Fin 33 → ℝ)) := by
  have hX : (2 * tableThree (1 - 4 * (10 / 41) / 3) 1) • eThree =
      (2 * tableThree (1 - 4 * (10 / 41) / 3) 2) • eThree := by
    rw [tableThree_one_two]
  have e := dual_expand (fun k' => (2 * tableThree (1 - 4 * (10 / 41) / 3) k') • eThree) hX k
  simp only [stepSlotThree, e, sub_self, Finset.sum_const_zero, add_zero]

theorem stepSlot_node (i : Fin 4) : stepSlotOne i + stepSlotTwo i - stepSlotThree i = 0 := by
  simp only [stepSlotOne, stepSlotTwo, stepSlotThree, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← smul_add, ← smul_sub]
  refine Finset.sum_eq_zero fun k _ => ?_
  have e := schwarz_eq_sides k
  have h : tableOne (1 - 4 * (10 / 41) / 3) k • eOne - stepSideOne k +
      (tableTwo (1 - 4 * (10 / 41) / 3) k • eTwo - stepSideTwo k) -
      (2 * tableThree (1 - 4 * (10 / 41) / 3) k) • eThree =
      (tableOne (1 - 4 * (10 / 41) / 3) k • eOne + tableTwo (1 - 4 * (10 / 41) / 3) k • eTwo -
        (2 * tableThree (1 - 4 * (10 / 41) / 3) k) • eThree) - (stepSideOne k + stepSideTwo k) := by
    abel
  rw [h, e, sub_self, smul_zero]

/-- The valued step of the erasure site at `p = 10/41`: four generators with the slots
`stepSlotOne`, `stepSlotTwo`, `stepSlotThree`, the qubit tables `siteGamma (stepBase i)`, the first
products as atoms of `S1` and the exchanged products as atoms of `T2`. -/
def separableStep : ValuedStep FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3) where
  K := 4
  E₁ := stepSlotOne
  E₂ := stepSlotTwo
  E₃ := stepSlotThree
  R i := siteGamma (stepBase i)
  n := 25
  aq _ _ := 0
  ae _ _ := 0
  bq _ r := (4⁻¹ : ℝ) • stepAtomSiteOne r
  be _ r := stepAtomFlagOne r
  cq _ _ := 0
  ce _ _ := 0
  nq _ r := (4⁻¹ : ℝ) • siteGamma (stepAtomSiteTwo r)
  ne _ r := flagGamma (stepAtomFlagTwo r)
  node i := by
    rw [stepSlot_node i]
    exact flagNode_zero
  R_mem i := ⟨sideP_siteGamma_stepBase i, stepBase i, sideP_stepBase i, rfl⟩
  a_mem _ _ := ⟨sideP_zero, flagP_zero⟩
  b_mem _ r := ⟨(sideP_stepAtomSiteOne r).smul (by norm_num), flagP_stepAtomFlagOne r⟩
  c_mem _ _ := ⟨sideP_zero, flagP_zero⟩
  n_mem _ r := ⟨SideQ.smul ⟨_, sideP_stepAtomSiteTwo r, rfl⟩ (by norm_num), _,
    flagP_stepAtomFlagTwo r, rfl⟩
  slot_one := stepSlotOne_eq
  slot_two := stepSlotTwo_eq
  slot_three := stepSlotThree_eq

theorem separableStep_nonempty :
    Nonempty (ValuedStep FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3)) :=
  ⟨separableStep⟩

/-- `η = 83/123` lies below the positive root of `η³ + 3η² - η - 1`, so `p = 10/41` lies above the
threshold point of `D_p ⊗ E`, and below `1/4`. -/
theorem tenFortyOne_window :
    (1 - 4 * (10 / 41) / 3 : ℝ) ^ 3 + 3 * (1 - 4 * (10 / 41) / 3) ^ 2 -
      (1 - 4 * (10 / 41) / 3) - 1 < 0 ∧ (10 / 41 : ℝ) < 1 / 4 := by
  norm_num

/-! ### The named generator -/

theorem evOne_flagSquare (f : Fin 13 → ℝ) : evOne (flagSquare f) = (f 0 + 2 * f 1 + f 2) ^ 2 := by
  simp [evOne_apply, Fin.sum_univ_succ, evWeight, flagSquare, flagPairOne, flagPairTwo]
  ring

theorem evOne_stepSideTwo (k : Fin 5) :
    evOne (stepSideTwo k) = 36 / stepScale * (twoMassInt k : ℝ) := by
  rw [stepSideTwo, map_sum, twoMassInt, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, evOne_flagGamma, stepAtomFlagTwo, evOne_flagSquare, stepAtomSiteTwo, map_smul,
    Pi.smul_apply, siteGamma_apply, smul_eq_mul, smul_eq_mul]
  push_cast [typeMask_intCast, siteSquare_intCast]
  ring

/-- The generator `1` of `separableStep` has a negative slot `T2` at `L = 1`, `x = |0⟩`. -/
theorem separableStep_evOne_neg : evOne (separableStep.E₂ (1 : Fin 4)) < 0 := by
  obtain ⟨-, hc, -⟩ := separableStep_certificate
  obtain ⟨-, -, -, -, -, -, -, hσ0⟩ := separableStep_certificate
  have hσ : (0 : ℝ) < stepRatioTwo := by exact_mod_cast hσ0
  have key : evOne (separableStep.E₂ (1 : Fin 4)) = (∑ k, (dualTwoInt k : ℝ) * ((stepRatioTwo : ℝ) *
      (123 * (dTwoZero k : ℝ) + 83 * (dTwoOne k : ℝ)) - 36 * (twoMassInt k : ℝ))) /
      (648 * (stepRatioTwo * 2214)) := by
    change evOne (stepSlotTwo 1) = _
    rw [stepSlotTwo, map_sum]
    simp only [map_smul, map_sub, evOne_eTwo, evOne_stepSideTwo, smul_eq_mul, Fin.sum_univ_five,
      stepScale_two]
    simp [stepDual, dualTwoInt, tableTwo, dTwoZero, dTwoOne]
    field_simp
    ring
  rw [key]
  refine div_neg_of_neg_of_pos ?_ (mul_pos (by norm_num) (mul_pos hσ (by norm_num)))
  exact_mod_cast hc

end

end HalfErasure

end DepolarizingThreshold
