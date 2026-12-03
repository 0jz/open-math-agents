import OMAReductions.R_oeis_a143935_R1

namespace FiniteIntervals

def qAtanh (z : ℚ) : ℚ :=
  ∑ i ∈ Finset.range 8, z ^ (2 * i + 1) / (2 * i + 1)

def qTail (z : ℚ) : ℚ := z ^ 17 / (1 - z ^ 2)

def qLog2Lo : ℚ := 2 * qAtanh (1 / 3)

def qLog2Hi : ℚ := qLog2Lo + 2 * qTail (1 / 3)

def qLogZ (e m : ℕ) : ℚ := ((m : ℚ) - 2 ^ e) / ((m : ℚ) + 2 ^ e)

def qLogLo (e m : ℕ) : ℚ := (e : ℚ) * qLog2Lo + 2 * qAtanh (qLogZ e m)

def qLogHi (e m : ℕ) : ℚ :=
  (e : ℚ) * qLog2Hi + 2 * (qAtanh (qLogZ e m) + qTail (qLogZ e m))

theorem qAtanh_cast (z : ℚ) :
    (qAtanh z : ℝ) = ∑ i ∈ Finset.range 8, (z : ℝ) ^ (2 * i + 1) / (2 * i + 1) := by
  simp only [qAtanh, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_add, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat]

theorem qTail_cast (z : ℚ) :
    (qTail z : ℝ) = (z : ℝ) ^ 17 / (1 - (z : ℝ) ^ 2) := by
  simp only [qTail, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_one]

theorem qLog2_bounds : (qLog2Lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (qLog2Hi : ℝ) := by
  have hl := Real.sum_range_le_log_div (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 : ℝ) / 3 < 1) 8
  have hu := Real.log_div_le_sum_range_add (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 : ℝ) / 3 < 1) 8
  have heq : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [heq] at hl hu
  simp only [qLog2Lo, qLog2Hi, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
    qAtanh_cast, qTail_cast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at *
  constructor <;> norm_num at * <;> linarith

theorem qLog_bounds (e m : ℕ) (hm : 2 ^ e ≤ m) :
    (qLogLo e m : ℝ) ≤ Real.log (m : ℝ) ∧
      Real.log (m : ℝ) ≤ (qLogHi e m : ℝ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hcast : (2 : ℝ) ^ e ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := hpow.trans_le hcast
  have hden : (0 : ℝ) < (m : ℝ) + (2 : ℝ) ^ e := by positivity
  have hz_cast : (qLogZ e m : ℝ) =
      ((m : ℝ) - (2 : ℝ) ^ e) / ((m : ℝ) + (2 : ℝ) ^ e) := by
    simp only [qLogZ, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat]
  have hz0 : (0 : ℝ) ≤ (qLogZ e m : ℝ) := by
    rw [hz_cast]
    exact div_nonneg (sub_nonneg.mpr hcast) hden.le
  have hz1 : (qLogZ e m : ℝ) < 1 := by
    rw [hz_cast, div_lt_one hden]
    linarith
  have hratio : (1 + (qLogZ e m : ℝ)) / (1 - (qLogZ e m : ℝ)) =
      (m : ℝ) / (2 : ℝ) ^ e := by
    apply (div_eq_iff (sub_pos.mpr hz1).ne').mpr
    rw [hz_cast]
    field_simp [hden.ne', hpow.ne']
    ring
  have hl := Real.sum_range_le_log_div hz0 hz1 8
  have hu := Real.log_div_le_sum_range_add hz0 hz1 8
  rw [hratio, Real.log_div hmpos.ne' hpow.ne', Real.log_pow] at hl hu
  have hlog2l := mul_le_mul_of_nonneg_left qLog2_bounds.1 (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
  have hlog2u := mul_le_mul_of_nonneg_left qLog2_bounds.2 (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
  simp only [qLogLo, qLogHi, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_ofNat, qAtanh_cast, qTail_cast]
  constructor <;> norm_num at hu <;> linarith

def homPoly (a2 b2 : ℤ) : List ℤ → ℤ → ℤ → ℤ
  | [], u, _ => u
  | c :: cs, u, v => homPoly a2 b2 cs (u * a2 + c * v) (v * b2)

def fastAtanh (a b : ℤ) : ℚ :=
  ((a * homPoly (a * a) (b * b)
    [3465, 4095, 5005, 6435, 9009, 15015, 45045]
    3003 (b * b) : ℤ) : ℚ) / ((45045 * b ^ 15 : ℤ) : ℚ)

def fastTail (a b : ℤ) : ℚ :=
  ((a ^ 17 : ℤ) : ℚ) / ((b ^ 15 * (b * b - a * a) : ℤ) : ℚ)

theorem fastAtanh_eq (a b : ℤ) (hb : b ≠ 0) :
    fastAtanh a b = qAtanh ((a : ℚ) / (b : ℚ)) := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  norm_num [fastAtanh, homPoly, qAtanh, Finset.sum_range_succ]
  field_simp [hbq]
  ring

theorem fastTail_eq (a b : ℤ) (hb : b ≠ 0) :
    fastTail a b = qTail ((a : ℚ) / (b : ℚ)) := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  simp only [fastTail, qTail, Int.cast_pow, Int.cast_mul, Int.cast_sub]
  simp only [← pow_two]
  have heq : 1 - ((a : ℚ) / (b : ℚ)) ^ 2 =
      ((b : ℚ) ^ 2 - (a : ℚ) ^ 2) / (b : ℚ) ^ 2 := by
    field_simp [hbq]
  rw [heq]
  by_cases hz : (b : ℚ) ^ 2 - (a : ℚ) ^ 2 = 0
  · simp only [hz, mul_zero, div_zero, zero_div]
  · field_simp [hbq, hz]

def lowerPair (e m : ℕ) : ℤ × ℤ :=
  let h := (2 : ℤ)^e
  let a := (m : ℤ)-h
  let b := (m : ℤ)+h
  let num := a * homPoly (a*a) (b*b)
    [3465,4095,5005,6435,9009,15015,45045]
    3003 (b*b)
  let den := 45045*b^15
  ((e : ℤ)*149337754816*den+2*num*215448838605,
    215448838605*den)

def upperPair (e m : ℕ) : ℤ × ℤ :=
  let h := (2 : ℤ)^e
  let a := (m : ℤ)-h
  let b := (m : ℤ)+h
  let c := b*b-a*a
  let num := a * homPoly (a*a) (b*b)
    [3465,4095,5005,6435,9009,15015,45045]
    3003 (b*b)
  let den := 45045*b^15
  ((e : ℤ)*597351034279*den*c +2*num*861795354420*c+
    2*a^17*861795354420*45045,
    861795354420*den*c)

end FiniteIntervals

namespace FiniteIntervals

theorem qLog2Lo_value :
    qLog2Lo = (149337754816 : ℚ) / 215448838605 := by
  norm_num [qLog2Lo, qAtanh, Finset.sum_range_succ]

theorem qLog2Hi_value :
    qLog2Hi = (597351034279 : ℚ) / 861795354420 := by
  norm_num [qLog2Hi, qLog2Lo, qAtanh, qTail, Finset.sum_range_succ]

theorem qLogZ_as_int_fraction (e m : ℕ) :
    qLogZ e m = ((((m : ℤ) - 2 ^ e : ℤ) : ℚ) /
      (((m : ℤ) + 2 ^ e : ℤ) : ℚ)) := by
  simp only [qLogZ, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_pow, Int.cast_ofNat]

theorem lowerPair_den_pos (e m : ℕ) : 0 < (lowerPair e m).2 := by
  dsimp [lowerPair]
  positivity

theorem upperPair_den_pos (e m : ℕ) (hm : 0 < m) : 0 < (upperPair e m).2 := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hh : (0 : ℤ) < (2 : ℤ) ^ e := by positivity
  have hc : (0 : ℤ) < ((m : ℤ) + 2 ^ e) * ((m : ℤ) + 2 ^ e) -
      ((m : ℤ) - 2 ^ e) * ((m : ℤ) - 2 ^ e) := by
    nlinarith [mul_pos hm' hh]
  dsimp [upperPair]
  positivity

set_option maxHeartbeats 1000000 in
theorem lowerPair_value (e m : ℕ) :
    ((lowerPair e m).1 : ℚ) / ((lowerPair e m).2 : ℚ) = qLogLo e m := by
  have hb : (m : ℤ) + (2 : ℤ) ^ e ≠ 0 := by positivity
  have hbq : (m : ℚ) + (2 : ℚ) ^ e ≠ 0 := by positivity
  rw [qLogLo, qLog2Lo_value, qLogZ_as_int_fraction, ← fastAtanh_eq _ _ hb]
  dsimp [lowerPair, fastAtanh]
  push_cast
  field_simp [hbq]

set_option maxHeartbeats 1000000 in
theorem upperPair_value (e m : ℕ) (hm : 0 < m) :
    ((upperPair e m).1 : ℚ) / ((upperPair e m).2 : ℚ) = qLogHi e m := by
  have hb : (m : ℤ) + (2 : ℤ) ^ e ≠ 0 := by positivity
  have hbq : (m : ℚ) + (2 : ℚ) ^ e ≠ 0 := by positivity
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hh : (0 : ℚ) < (2 : ℚ) ^ e := by positivity
  have hcq : ((m : ℚ) + 2 ^ e) * ((m : ℚ) + 2 ^ e) -
      ((m : ℚ) - 2 ^ e) * ((m : ℚ) - 2 ^ e) ≠ 0 := by
    apply ne_of_gt
    nlinarith [mul_pos hm' hh]
  rw [qLogHi, qLog2Hi_value, qLogZ_as_int_fraction,
    ← fastAtanh_eq _ _ hb, ← fastTail_eq _ _ hb]
  have hident (E A B C H : ℚ) (hB : B ≠ 0) (hC : C ≠ 0) :
      (E * 597351034279 * (45045 * B ^ 15) * C +
        2 * (A * H) * 861795354420 * C +
        2 * A ^ 17 * 861795354420 * 45045) /
        (861795354420 * (45045 * B ^ 15) * C) =
      E * (597351034279 / 861795354420) +
        2 * (A * H / (45045 * B ^ 15) + A ^ 17 / (B ^ 15 * C)) := by
    field_simp [hB, hC]
    <;> ring
  dsimp [upperPair, fastAtanh, fastTail]
  push_cast
  exact hident _ _ _ _ _ hbq hcq

theorem pair_log_bounds (e m : ℕ) (hm : 2 ^ e ≤ m) :
    ((lowerPair e m).1 : ℝ) / ((lowerPair e m).2 : ℝ) ≤ Real.log (m : ℝ) ∧
      Real.log (m : ℝ) ≤ ((upperPair e m).1 : ℝ) / ((upperPair e m).2 : ℝ) := by
  have hmpos : 0 < m := (pow_pos (by decide : 0 < 2) e).trans_le hm
  have hl : ((lowerPair e m).1 : ℝ) / ((lowerPair e m).2 : ℝ) =
      (qLogLo e m : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using
      congrArg (fun x : ℚ => (x : ℝ)) (lowerPair_value e m)
  have hu : ((upperPair e m).1 : ℝ) / ((upperPair e m).2 : ℝ) =
      (qLogHi e m : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using
      congrArg (fun x : ℚ => (x : ℝ)) (upperPair_value e m hmpos)
  rw [hl, hu]
  exact qLog_bounds e m hm

end FiniteIntervals

namespace FiniteIntervals

def scale : ℤ := 1000000000000

def band (n : ℕ) : ℕ :=
  if n < 2 then 0 else if n < 4 then 1 else if n < 8 then 2 else if n < 16 then 3 else if n < 32 then 4 else if n < 64 then 5 else if n < 128 then 6 else if n < 256 then 7 else if n < 512 then 8 else if n < 1024 then 9 else if n < 2048 then 10 else if n < 4096 then 11 else if n < 8192 then 12 else if n < 16384 then 13 else if n < 32768 then 14 else 15

def bases : List ℕ := [2030773892046, 6817301503817, 22885659489698, 76827086199014, 257908284289895, 865797290984736, 2906478755191647, 9757039947274813, 32754352104816681, 109956255955061482, 369122801909339156, 1239144073303901254, 4159802717311718470, 13964444506292808276, 46878595842486072801, 157371297309595459218]

def coefs : List ℤ := [845970823, -1166401197, 1678857852, -2556881874, 4208533623, -7762843689, 17229102342, -55008639499, 652717965751, 1747171171693, 1000000000000]

def approx (n : ℕ) : ℕ :=
  let k := band n
  let z := (2 * (n : ℤ) + 1) * scale / (3 * (2 : ℤ) ^ k) - scale
  let v := coefs.foldl (fun a c => c + a * z / scale) 0
  (((bases[k]! : ℤ) * v) / scale ^ 2).toNat

def wheel : ℕ := 152660857853700700651376015571747734404577893293499455741508374099058462945361292498052641394469515490070150681647612116548246242943015737329119433504106146575867292503916861545353584253416437220940917965034669689687698631560320782168234996812892256509241891152013090939915867404314514252178218641919670439341800069650512747902225210563534600130804624185138623748381160061623425629476258558538655575335450540673699883210248790159929540310871649602734914301027979416454101639124447530020992213633735858522549290502348590367148816203577993161991150212676574672757635947458971204556862164586316658523812597497665067102155959194117365608135777159864478021252599190722877092603977397754060337001766165349002168176023405447079785597989238071763370238826429220356256912712443099637159106872427016998907556940830424830948298448761944219583184365060922045226365165986919198013583796705676277827165403742878472306584486892607316259562059903742230279818487034895402741471966658990306545992250178104659659511070785340224852515958574426013851078688082857235575738641597064225201187338727528753476991836805507420010130682719313606649406618349827162397109454833552735448616057033148449472776744665003854527884956701326601899052569980709921150913786192106416314856528508163032970596896257416513710614322778251400215032620231288476373770780664018115455346596520534153913317110953063194425485573675377454790272648139342257436466807474011009998119711242295233426215460071208225280538089148871818157407721563446856272278350146286023355046404219397725099294839647685463444683756738994420920342678963795551049381264487493596042886253151725858820311345289948104800843612662792645825030537515057441048816879588312545379315512839799792415059337539709529580872193727942498550298527009637314607065053185793163854387018199797673673764491047673830813421511890513241635176027513809713126666176273836396643896510926541937670603982308780798043394622990470516313767653996577184559151703464706362152265938412624460414932966764153052093920632028851908686862860211171955722706682033667303660444492566720206624790874006743431334018917484830707320428298665801898545776952568232744036508965841927755600134573213363178111673995578246722152419335091646982559941086478580669749392988842258238839385896718878544520365910187651183040092139253992294152967870178200144218358672831843431233086944254357766242482802840488075050653791576658886348645268228818061427181635843887254995680222618685971432682200056396889304255516223529024868988760526106805557046190423857136355812191352945095156825767456646077995783858459090052677405939999679595822641503866534375608508384387544808257347350218494299603014062123793370121946277538016209711381551454529770663928409836526405683812317288564995619728842037757285313607533506958832143475671593372969641944853721668700426100087120853878406852145423221213277539681256960127606696960297958414813067739964571644488270290409052428765535237487709496661667306228691388786016544324262323830902693250066912569752577548363544965058419358964812455069465387814800367690775026351108848980471837649544215180818173915394091483455809223455187294471593621576283688001956154146703621518488333929283593480961706694999010627654207994791752743882606257442127975996605693494851319532200835797479772013277119264088504578532107153102257635512839473916727641641156570248543153320952947653874551535820536840681272947023110211746097670680746761892960909657234614242392486126380125732974301773514316455569234831016035803320815423781455495241066866204274319581035309574735201307937297926179555698345955592041123961590632869058253429754703310605713116843481403246204887306741530184425603479319325795312008173920972680032154132467262401781797139397066206367901765445156184213424787799282065112248813799136277894563589463670636151884915900157868380429322979947278511066478933528268937289405924048359969918353311329931413346418952214371487537525702333841301540563224917144787902593594619154629110000095774673150149084730345800064059469888676526306286688174892734617686901745612875894464796935430902939222251792241807019940883563932140880533999512681031373850405348482894776084372003197146417802353547270729255087030583336303373702227235565763650499065551502441534720973294722769608374258839352328923073591243621922769181513718517114006736767888155583731105784571868140422497998300157197852868496014701184554150589637386978005097352675921551071998143775038401184009329187462860787461281798707627904054188555533928511656762341723723489070197666434758188435084960127249609472297506418011570726926545142720138017265616555157161146232750506186468722341574309378233022081699878148764503058557565548789529059123150563708922842418075054812209784533306430253704453541635357223910222465117992030559906564469546568213601278186616474816731290432313731277631839419981389565738968578338904421222760356713717376620555368016464085774097633284147732301968162932440092635935646240408994023152009502809319394509838553984616140465878322764424328471572166706442247180863561704833590330313676946866994562474007288485095897197895499957274042603703443138701225640773119518973657318457152272010879214626203404756030486640725578278947313708719769003953181914269267437077371140959539007086685617779760359860989572485922157301694117654233697958850755356399537729293949107046818591924008747341399708710994632920140650360719126125501462567090285619972972804463250261126326006144680817342038728769728801247297247471888155350064091047998618026037953568912650930634765253816035367748810634660678919486131200000

def gcdTest (a b : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => if b=0 then decide (a=1) else gcdTest b (a%b) k

def smallPrimeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 111).all (fun i => decide (p=i+2 ∨ p%(i+2)≠0))

def primeTest (p : ℕ) : Bool :=
  if p≤12735 then smallPrimeTest p else decide (p≤162180225) && gcdTest p wheel 64

def cheapTest (p : ℕ) : Bool :=
  decide (p≤37) || [2,3,5,7,11,13,17,19,23,29,31,37].all (fun d => decide (p%d≠0))

def logBand (m : ℕ) : ℕ :=
  if m < 2 then 0 else if m < 4 then 1 else if m < 8 then 2 else if m < 16 then 3 else if m < 32 then 4 else if m < 64 then 5 else if m < 128 then 6 else if m < 256 then 7 else if m < 512 then 8 else if m < 1024 then 9 else if m < 2048 then 10 else if m < 4096 then 11 else if m < 8192 then 12 else if m < 16384 then 13 else if m < 32768 then 14 else if m < 65536 then 15 else if m < 131072 then 16 else if m < 262144 then 17 else if m < 524288 then 18 else if m < 1048576 then 19 else if m < 2097152 then 20 else if m < 4194304 then 21 else if m < 8388608 then 22 else if m < 16777216 then 23 else if m < 33554432 then 24 else if m < 67108864 then 25 else if m < 134217728 then 26 else if m < 268435456 then 27 else 28

def intervalTest (n p : ℕ) : Bool :=
  let hN := upperPair (logBand n) n
  let lP := lowerPair (logBand p) p
  let hP := upperPair (logBand p) p
  let lN := lowerPair (logBand (n+1)) (n+1)
  decide (3089*hN.1*lP.2 ≤ 1768*lP.1*hN.2 ∧
    265*hP.1*lN.2 ≤ 463*lN.1*hP.2)

def seek (n p : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => if cheapTest p && primeTest p then intervalTest n p else seek n (p+2) k

def checkOne (n : ℕ) : Bool :=
  if n=15 then true else if n=1 then seek n 2 100 else
    match (if n=21 then 211 else if n=61 then 1327 else approx n) with
    | 0 => seek n 1 100
    | p+1 => seek n (p+1 + (1-(p+1)%2)) 100

end FiniteIntervals

namespace A143935Bridge

lemma exponent_bounds_of_log_bounds {lo16 hi16 lo127 hi127 : ℝ}
    (h16lo : lo16 ≤ Real.log 16) (h16hi : Real.log 16 ≤ hi16)
    (h127lo : lo127 ≤ Real.log 127) (h127hi : Real.log 127 ≤ hi127)
    (hl : (463 : ℝ) / 265 * hi16 < lo127)
    (hu : hi127 < (3089 : ℝ) / 1768 * lo16) :
    (463 : ℝ) / 265 < Real.log 127 / Real.log 16 ∧
      Real.log 127 / Real.log 16 < (3089 : ℝ) / 1768 := by
  have hlog : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  constructor
  · apply (lt_div_iff₀ hlog).mpr
    exact (mul_le_mul_of_nonneg_left h16hi (by norm_num)).trans_lt (hl.trans_le h127lo)
  · apply (div_lt_iff₀ hlog).mpr
    exact (h127hi.trans_lt hu).trans_le
      (mul_le_mul_of_nonneg_left h16lo (by norm_num))

lemma sixteen_power : (16 : ℝ) ^ (Real.log 127 / Real.log 16) = 127 := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hlog : Real.log (16 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hexp : Real.log (16 : ℝ) * (Real.log 127 / Real.log 16) = Real.log 127 := by
    field_simp [hlog]
  rw [hexp, Real.exp_log (by norm_num : (0 : ℝ) < 127)]

end A143935Bridge

namespace A143935Bridge

lemma power_interval_of_log_certificate {n p : ℕ} {K nHi pLo pHi n1Lo : ℝ}
    (hn : 0 < n) (hp : 0 < p)
    (hkl : (463 : ℝ) / 265 < K) (hku : K < (3089 : ℝ) / 1768)
    (hnHi : Real.log (n : ℝ) ≤ nHi)
    (hpLo : pLo ≤ Real.log (p : ℝ))
    (hpHi : Real.log (p : ℝ) ≤ pHi)
    (hn1Lo : n1Lo ≤ Real.log ((n + 1 : ℕ) : ℝ))
    (hl : (3089 : ℝ) / 1768 * nHi ≤ pLo)
    (hu : pHi ≤ (463 : ℝ) / 265 * n1Lo) :
    (n : ℝ) ^ K ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ K := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hn10 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn11 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  constructor
  · apply (Real.rpow_le_iff_le_log hn0 hp0).mpr
    calc
      K * Real.log (n : ℝ) ≤ (3089 : ℝ) / 1768 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hku.le (Real.log_nonneg hn1)
      _ ≤ (3089 : ℝ) / 1768 * nHi :=
        mul_le_mul_of_nonneg_left hnHi (by norm_num)
      _ ≤ pLo := hl
      _ ≤ Real.log (p : ℝ) := hpLo
  · apply (Real.le_rpow_iff_log_le hp0 hn10).mpr
    calc
      Real.log (p : ℝ) ≤ pHi := hpHi
      _ ≤ (463 : ℝ) / 265 * n1Lo := hu
      _ ≤ (463 : ℝ) / 265 * Real.log ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hn1Lo (by norm_num)
      _ ≤ K * Real.log ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hkl.le (Real.log_nonneg hn11)

end A143935Bridge

namespace FiniteIntervals

def divisorCover (b w : ℕ) : Bool :=
  (List.range (b - 1)).all (fun m => decide (w % (m + 2) = 0))

theorem divisorCover_sound {b w : ℕ} (h : divisorCover b w = true)
    {d : ℕ} (hd : 2 ≤ d) (hdb : d ≤ b) : d ∣ w := by
  unfold divisorCover at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have hi : d - 2 ∈ List.range (b - 1) := by
    rw [List.mem_range]
    omega
  have hz := h (d - 2) hi
  have heq : d - 2 + 2 = d := by omega
  rw [heq] at hz
  exact Nat.dvd_of_mod_eq_zero hz

theorem prime_of_wheel {p b w : ℕ} (hcover : divisorCover b w = true)
    (hp2 : 2 ≤ p) (hpb : p ≤ b * b) (hgcd : Nat.gcd p w = 1) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp2, ?_⟩
  intro d hd2 hds hdp
  have hdsb : Nat.sqrt p ≤ b := by
    simpa using Nat.sqrt_le_sqrt hpb
  have hdw := divisorCover_sound hcover hd2 (hds.trans hdsb)
  have heq : d = 1 := Nat.eq_one_of_dvd_coprimes hgcd hdp hdw
  omega

def coverSlice (start count : ℕ) : Bool :=
  (List.range count).all (fun i => decide (wheel % (start + i) = 0))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_0 : coverSlice 2 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_1 : coverSlice 1002 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_2 : coverSlice 2002 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_3 : coverSlice 3002 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_4 : coverSlice 4002 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_5 : coverSlice 5002 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_6 : coverSlice 6002 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_7 : coverSlice 7002 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_8 : coverSlice 8002 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_9 : coverSlice 9002 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_10 : coverSlice 10002 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_11 : coverSlice 11002 1000 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cover_12 : coverSlice 12002 734 = true := by
  decide +kernel

theorem slice_sound {start count : ℕ} (h : coverSlice start count = true)
    (i : ℕ) (hi : i < count) : wheel % (start + i) = 0 := by
  unfold coverSlice at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h i (List.mem_range.mpr hi)

theorem wheel_cover : divisorCover 12735 wheel = true := by
  unfold divisorCover
  simp only [List.all_eq_true, decide_eq_true_eq]
  intro m hm
  have hmmax : m < 12734 := by simpa using hm
  by_cases h0 : m < 1000
  · have hh := slice_sound cover_0 (m - 0) (by omega)
    have heq : 2 + (m - 0) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  by_cases h1 : m < 2000
  · have hh := slice_sound cover_1 (m - 1000) (by omega)
    have heq : 1002 + (m - 1000) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  by_cases h2 : m < 3000
  · have hh := slice_sound cover_2 (m - 2000) (by omega)
    have heq : 2002 + (m - 2000) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  by_cases h3 : m < 4000
  · have hh := slice_sound cover_3 (m - 3000) (by omega)
    have heq : 3002 + (m - 3000) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  by_cases h4 : m < 5000
  · have hh := slice_sound cover_4 (m - 4000) (by omega)
    have heq : 4002 + (m - 4000) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  by_cases h5 : m < 6000
  · have hh := slice_sound cover_5 (m - 5000) (by omega)
    have heq : 5002 + (m - 5000) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  by_cases h6 : m < 7000
  · have hh := slice_sound cover_6 (m - 6000) (by omega)
    have heq : 6002 + (m - 6000) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  by_cases h7 : m < 8000
  · have hh := slice_sound cover_7 (m - 7000) (by omega)
    have heq : 7002 + (m - 7000) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  by_cases h8 : m < 9000
  · have hh := slice_sound cover_8 (m - 8000) (by omega)
    have heq : 8002 + (m - 8000) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  by_cases h9 : m < 10000
  · have hh := slice_sound cover_9 (m - 9000) (by omega)
    have heq : 9002 + (m - 9000) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  by_cases h10 : m < 11000
  · have hh := slice_sound cover_10 (m - 10000) (by omega)
    have heq : 10002 + (m - 10000) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  by_cases h11 : m < 12000
  · have hh := slice_sound cover_11 (m - 11000) (by omega)
    have heq : 11002 + (m - 11000) = m + 2 := by omega
    rw [heq] at hh
    exact hh
  have hh := slice_sound cover_12 (m - 12000) (by omega)
  have heq : 12002 + (m - 12000) = m + 2 := by omega
  rw [heq] at hh
  exact hh

end FiniteIntervals

namespace FiniteIntervals

theorem gcdTest_sound (a b fuel : ℕ) (h : gcdTest a b fuel = true) :
    Nat.gcd a b = 1 := by
  induction fuel generalizing a b with
  | zero => simp [gcdTest] at h
  | succ fuel ih =>
    by_cases hb : b = 0
    · subst b
      simpa [gcdTest] using h
    · simp only [gcdTest, hb, ↓reduceIte] at h
      calc
        Nat.gcd a b = Nat.gcd b a := Nat.gcd_comm _ _
        _ = Nat.gcd (a % b) b := Nat.gcd_rec _ _
        _ = Nat.gcd b (a % b) := Nat.gcd_comm _ _
        _ = 1 := ih _ _ h

theorem smallPrimeTest_sound {p : ℕ} (hp : p ≤ 12735)
    (h : smallPrimeTest p = true) : p.Prime := by
  unfold smallPrimeTest at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1, ?_⟩
  intro m hm2 hms hmd
  have hs : Nat.sqrt p < 113 := Nat.sqrt_lt.mpr (by norm_num; omega)
  have hi : m - 2 ∈ List.range 111 := by
    rw [List.mem_range]
    omega
  have hz := h.2 (m - 2) hi
  have heq : m - 2 + 2 = m := by omega
  rw [heq] at hz
  rcases hz with he | hnz
  · have hlt : m < p := hms.trans_lt (Nat.sqrt_lt_self (by omega))
    omega
  · exact hnz (Nat.mod_eq_zero_of_dvd hmd)

theorem primeTest_sound
    (hcover : ∀ d : ℕ, 2 ≤ d → d ≤ 12735 → d ∣ wheel)
    {p : ℕ} (h : primeTest p = true) : p.Prime := by
  unfold primeTest at h
  split_ifs at h with hp
  · exact smallPrimeTest_sound hp h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hgcd : Nat.gcd p wheel = 1 := gcdTest_sound _ _ _ h.2
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d hd2 hds hdp
    have hpb : p ≤ 12735 * 12735 := by norm_num; exact h.1
    have hs : Nat.sqrt p ≤ 12735 := by
      have hs' : Nat.sqrt p < 12736 := Nat.sqrt_lt.mpr (by norm_num; omega)
      omega
    have hdw : d ∣ wheel := hcover d hd2 (hds.trans hs)
    have heq : d = 1 := Nat.eq_one_of_dvd_coprimes hgcd hdp hdw
    omega

set_option maxHeartbeats 1000000 in
theorem logBand_le {m : ℕ} (hm : 0 < m) : 2 ^ logBand m ≤ m := by
  unfold logBand
  by_cases h0 : m < 2
  · rw [if_pos h0]
    norm_num; omega
  rw [if_neg h0]
  by_cases h1 : m < 4
  · rw [if_pos h1]
    norm_num; omega
  rw [if_neg h1]
  by_cases h2 : m < 8
  · rw [if_pos h2]
    norm_num; omega
  rw [if_neg h2]
  by_cases h3 : m < 16
  · rw [if_pos h3]
    norm_num; omega
  rw [if_neg h3]
  by_cases h4 : m < 32
  · rw [if_pos h4]
    norm_num; omega
  rw [if_neg h4]
  by_cases h5 : m < 64
  · rw [if_pos h5]
    norm_num; omega
  rw [if_neg h5]
  by_cases h6 : m < 128
  · rw [if_pos h6]
    norm_num; omega
  rw [if_neg h6]
  by_cases h7 : m < 256
  · rw [if_pos h7]
    norm_num; omega
  rw [if_neg h7]
  by_cases h8 : m < 512
  · rw [if_pos h8]
    norm_num; omega
  rw [if_neg h8]
  by_cases h9 : m < 1024
  · rw [if_pos h9]
    norm_num; omega
  rw [if_neg h9]
  by_cases h10 : m < 2048
  · rw [if_pos h10]
    norm_num; omega
  rw [if_neg h10]
  by_cases h11 : m < 4096
  · rw [if_pos h11]
    norm_num; omega
  rw [if_neg h11]
  by_cases h12 : m < 8192
  · rw [if_pos h12]
    norm_num; omega
  rw [if_neg h12]
  by_cases h13 : m < 16384
  · rw [if_pos h13]
    norm_num; omega
  rw [if_neg h13]
  by_cases h14 : m < 32768
  · rw [if_pos h14]
    norm_num; omega
  rw [if_neg h14]
  by_cases h15 : m < 65536
  · rw [if_pos h15]
    norm_num; omega
  rw [if_neg h15]
  by_cases h16 : m < 131072
  · rw [if_pos h16]
    norm_num; omega
  rw [if_neg h16]
  by_cases h17 : m < 262144
  · rw [if_pos h17]
    norm_num; omega
  rw [if_neg h17]
  by_cases h18 : m < 524288
  · rw [if_pos h18]
    norm_num; omega
  rw [if_neg h18]
  by_cases h19 : m < 1048576
  · rw [if_pos h19]
    norm_num; omega
  rw [if_neg h19]
  by_cases h20 : m < 2097152
  · rw [if_pos h20]
    norm_num; omega
  rw [if_neg h20]
  by_cases h21 : m < 4194304
  · rw [if_pos h21]
    norm_num; omega
  rw [if_neg h21]
  by_cases h22 : m < 8388608
  · rw [if_pos h22]
    norm_num; omega
  rw [if_neg h22]
  by_cases h23 : m < 16777216
  · rw [if_pos h23]
    norm_num; omega
  rw [if_neg h23]
  by_cases h24 : m < 33554432
  · rw [if_pos h24]
    norm_num; omega
  rw [if_neg h24]
  by_cases h25 : m < 67108864
  · rw [if_pos h25]
    norm_num; omega
  rw [if_neg h25]
  by_cases h26 : m < 134217728
  · rw [if_pos h26]
    norm_num; omega
  rw [if_neg h26]
  by_cases h27 : m < 268435456
  · rw [if_pos h27]
    norm_num; omega
  rw [if_neg h27]
  norm_num; omega

theorem seek_sound {n p fuel : ℕ} (h : seek n p fuel = true) :
    ∃ q : ℕ, primeTest q = true ∧ intervalTest n q = true := by
  induction fuel generalizing p with
  | zero => simp [seek] at h
  | succ fuel ih =>
    simp only [seek] at h
    split_ifs at h with hp
    · have hp' : (cheapTest p && primeTest p) = true := hp
      exact ⟨p, (Bool.and_eq_true_iff.mp hp').2, h⟩
    · exact ih h

theorem intervalTest_sound {n p : ℕ} {K : ℝ}
    (hn : 0 < n) (hp : 0 < p)
    (hkl : (463 : ℝ) / 265 < K) (hku : K < (3089 : ℝ) / 1768)
    (h : intervalTest n p = true) :
    (n : ℝ) ^ K ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ K := by
  let hN := upperPair (logBand n) n
  let lP := lowerPair (logBand p) p
  let hP := upperPair (logBand p) p
  let lN := lowerPair (logBand (n + 1)) (n + 1)
  have hi : 3089 * hN.1 * lP.2 ≤ 1768 * lP.1 * hN.2 ∧
      265 * hP.1 * lN.2 ≤ 463 * lN.1 * hP.2 := by
    exact of_decide_eq_true h
  have hNd : (0 : ℝ) < hN.2 := by
    exact_mod_cast upperPair_den_pos (logBand n) n hn
  have lPd : (0 : ℝ) < lP.2 := by
    exact_mod_cast lowerPair_den_pos (logBand p) p
  have hPd : (0 : ℝ) < hP.2 := by
    exact_mod_cast upperPair_den_pos (logBand p) p hp
  have lNd : (0 : ℝ) < lN.2 := by
    exact_mod_cast lowerPair_den_pos (logBand (n + 1)) (n + 1)
  have hlr : (3089 : ℝ) * (hN.1 : ℝ) * (lP.2 : ℝ) ≤
      1768 * (lP.1 : ℝ) * (hN.2 : ℝ) := by exact_mod_cast hi.1
  have hur : (265 : ℝ) * (hP.1 : ℝ) * (lN.2 : ℝ) ≤
      463 * (lN.1 : ℝ) * (hP.2 : ℝ) := by exact_mod_cast hi.2
  have hl : (3089 : ℝ) / 1768 * ((hN.1 : ℝ) / (hN.2 : ℝ)) ≤
      (lP.1 : ℝ) / (lP.2 : ℝ) := by
    calc
      (3089 : ℝ) / 1768 * ((hN.1 : ℝ) / (hN.2 : ℝ)) =
          (3089 * (hN.1 : ℝ)) / (1768 * (hN.2 : ℝ)) := by ring
      _ ≤ (lP.1 : ℝ) / (lP.2 : ℝ) := by
        apply (div_le_div_iff₀ (mul_pos (by norm_num) hNd) lPd).mpr
        nlinarith only [hlr]
  have hu : (hP.1 : ℝ) / (hP.2 : ℝ) ≤
      (463 : ℝ) / 265 * ((lN.1 : ℝ) / (lN.2 : ℝ)) := by
    calc
      (hP.1 : ℝ) / (hP.2 : ℝ) ≤
          (463 * (lN.1 : ℝ)) / (265 * (lN.2 : ℝ)) := by
        apply (div_le_div_iff₀ hPd (mul_pos (by norm_num) lNd)).mpr
        nlinarith only [hur]
      _ = (463 : ℝ) / 265 * ((lN.1 : ℝ) / (lN.2 : ℝ)) := by ring
  exact A143935Bridge.power_interval_of_log_certificate hn hp hkl hku
    (pair_log_bounds (logBand n) n (logBand_le hn)).2
    (pair_log_bounds (logBand p) p (logBand_le hp)).1
    (pair_log_bounds (logBand p) p (logBand_le hp)).2
    (pair_log_bounds (logBand (n + 1)) (n + 1) (logBand_le (by omega))).1 hl hu

theorem checkOne_sound {n : ℕ} {K : ℝ}
    (hcover : ∀ d : ℕ, 2 ≤ d → d ≤ 12735 → d ∣ wheel)
    (hkl : (463 : ℝ) / 265 < K) (hku : K < (3089 : ℝ) / 1768)
    (h16 : (16 : ℝ) ^ K = 127)
    (hn : 0 < n) (h : checkOne n = true) :
    ∃ p : ℕ, Nat.Prime p ∧ (n : ℝ) ^ K ≤ (p : ℝ) ∧
      (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ K := by
  by_cases hn15 : n = 15
  · subst n
    have hK : 0 ≤ K := by linarith
    refine ⟨127, by decide, ?_, ?_⟩
    · calc
        (15 : ℝ) ^ K ≤ (16 : ℝ) ^ K :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) hK
        _ = (127 : ℝ) := h16
    · simpa only [Nat.reduceAdd, Nat.cast_ofNat] using h16.ge
  · have hs : ∃ p fuel : ℕ, seek n p fuel = true := by
      unfold checkOne at h
      rw [if_neg hn15] at h
      by_cases hn1 : n = 1
      · rw [if_pos hn1] at h
        exact ⟨2, 100, h⟩
      · rw [if_neg hn1] at h
        split at h
        · exact ⟨1, 100, h⟩
        · exact ⟨_, 100, h⟩
    obtain ⟨start, fuel, hs⟩ := hs
    obtain ⟨p, hpt, hit⟩ := seek_sound hs
    have hp := primeTest_sound hcover hpt
    exact ⟨p, hp, intervalTest_sound hn hp.pos hkl hku hit⟩

set_option maxHeartbeats 1000000 in
theorem exponent_bounds :
    (463 : ℝ) / 265 < Real.log 127 / Real.log 16 ∧
      Real.log 127 / Real.log 16 < (3089 : ℝ) / 1768 := by
  have h16 := pair_log_bounds 4 16 (by decide : 2 ^ 4 ≤ 16)
  have h127 := pair_log_bounds 6 127 (by decide : 2 ^ 6 ≤ 127)
  apply A143935Bridge.exponent_bounds_of_log_bounds h16.1 h16.2 h127.1 h127.2
  · norm_num [lowerPair, upperPair, homPoly]
  · norm_num [lowerPair, upperPair, homPoly]

end FiniteIntervals

namespace FiniteIntervals

def checkedIndex (n : ℕ) : Bool :=
  Nat.casesOn n (checkOne 0) (fun k => checkOne (Nat.succ k))

theorem checkedIndex_eq (n : ℕ) : checkedIndex n = checkOne n := by
  cases n <;> rfl

def checkChunk (b : ℕ) : Bool :=
  (List.range 200).all (fun i => checkedIndex (b * 200 + i + 1))

set_option maxRecDepth 100000 in
theorem c0 : checkChunk 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : checkChunk 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : checkChunk 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : checkChunk 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : checkChunk 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : checkChunk 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : checkChunk 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : checkChunk 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : checkChunk 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9 : checkChunk 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c10 : checkChunk 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c11 : checkChunk 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c12 : checkChunk 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c13 : checkChunk 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c14 : checkChunk 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c15 : checkChunk 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c16 : checkChunk 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c17 : checkChunk 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c18 : checkChunk 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c19 : checkChunk 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c20 : checkChunk 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c21 : checkChunk 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c22 : checkChunk 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c23 : checkChunk 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c24 : checkChunk 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c25 : checkChunk 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26 : checkChunk 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c27 : checkChunk 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c28 : checkChunk 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c29 : checkChunk 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c30 : checkChunk 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c31 : checkChunk 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c32 : checkChunk 32 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33 : checkChunk 33 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c34 : checkChunk 34 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c35 : checkChunk 35 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c36 : checkChunk 36 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c37 : checkChunk 37 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c38 : checkChunk 38 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c39 : checkChunk 39 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c40 : checkChunk 40 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c41 : checkChunk 41 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c42 : checkChunk 42 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c43 : checkChunk 43 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c44 : checkChunk 44 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c45 : checkChunk 45 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c46 : checkChunk 46 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c47 : checkChunk 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c48 : checkChunk 48 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c49 : checkChunk 49 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c50 : checkChunk 50 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c51 : checkChunk 51 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c52 : checkChunk 52 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c53 : checkChunk 53 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c54 : checkChunk 54 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c55 : checkChunk 55 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c56 : checkChunk 56 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c57 : checkChunk 57 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c58 : checkChunk 58 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c59 : checkChunk 59 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c60 : checkChunk 60 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c61 : checkChunk 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c62 : checkChunk 62 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c63 : checkChunk 63 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c64 : checkChunk 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c65 : checkChunk 65 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c66 : checkChunk 66 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c67 : checkChunk 67 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c68 : checkChunk 68 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c69 : checkChunk 69 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c70 : checkChunk 70 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c71 : checkChunk 71 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c72 : checkChunk 72 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c73 : checkChunk 73 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c74 : checkChunk 74 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c75 : checkChunk 75 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c76 : checkChunk 76 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c77 : checkChunk 77 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c78 : checkChunk 78 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c79 : checkChunk 79 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c80 : checkChunk 80 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c81 : checkChunk 81 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c82 : checkChunk 82 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c83 : checkChunk 83 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c84 : checkChunk 84 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c85 : checkChunk 85 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c86 : checkChunk 86 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c87 : checkChunk 87 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c88 : checkChunk 88 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c89 : checkChunk 89 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c90 : checkChunk 90 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c91 : checkChunk 91 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c92 : checkChunk 92 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c93 : checkChunk 93 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c94 : checkChunk 94 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c95 : checkChunk 95 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c96 : checkChunk 96 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c97 : checkChunk 97 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c98 : checkChunk 98 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c99 : checkChunk 99 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c100 : checkChunk 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c101 : checkChunk 101 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c102 : checkChunk 102 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c103 : checkChunk 103 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c104 : checkChunk 104 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c105 : checkChunk 105 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c106 : checkChunk 106 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c107 : checkChunk 107 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c108 : checkChunk 108 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c109 : checkChunk 109 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c110 : checkChunk 110 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c111 : checkChunk 111 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c112 : checkChunk 112 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c113 : checkChunk 113 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c114 : checkChunk 114 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c115 : checkChunk 115 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c116 : checkChunk 116 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c117 : checkChunk 117 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c118 : checkChunk 118 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c119 : checkChunk 119 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c120 : checkChunk 120 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c121 : checkChunk 121 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c122 : checkChunk 122 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c123 : checkChunk 123 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c124 : checkChunk 124 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c125 : checkChunk 125 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c126 : checkChunk 126 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c127 : checkChunk 127 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c128 : checkChunk 128 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c129 : checkChunk 129 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c130 : checkChunk 130 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c131 : checkChunk 131 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c132 : checkChunk 132 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c133 : checkChunk 133 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c134 : checkChunk 134 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c135 : checkChunk 135 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c136 : checkChunk 136 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c137 : checkChunk 137 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c138 : checkChunk 138 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c139 : checkChunk 139 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c140 : checkChunk 140 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c141 : checkChunk 141 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c142 : checkChunk 142 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c143 : checkChunk 143 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c144 : checkChunk 144 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c145 : checkChunk 145 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c146 : checkChunk 146 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c147 : checkChunk 147 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c148 : checkChunk 148 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c149 : checkChunk 149 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c150 : checkChunk 150 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c151 : checkChunk 151 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c152 : checkChunk 152 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c153 : checkChunk 153 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c154 : checkChunk 154 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c155 : checkChunk 155 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c156 : checkChunk 156 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c157 : checkChunk 157 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c158 : checkChunk 158 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c159 : checkChunk 159 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c160 : checkChunk 160 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c161 : checkChunk 161 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c162 : checkChunk 162 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c163 : checkChunk 163 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c164 : checkChunk 164 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c165 : checkChunk 165 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c166 : checkChunk 166 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c167 : checkChunk 167 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c168 : checkChunk 168 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c169 : checkChunk 169 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c170 : checkChunk 170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c171 : checkChunk 171 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c172 : checkChunk 172 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c173 : checkChunk 173 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c174 : checkChunk 174 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c175 : checkChunk 175 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c176 : checkChunk 176 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c177 : checkChunk 177 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c178 : checkChunk 178 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c179 : checkChunk 179 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c180 : checkChunk 180 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c181 : checkChunk 181 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c182 : checkChunk 182 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c183 : checkChunk 183 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c184 : checkChunk 184 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c185 : checkChunk 185 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c186 : checkChunk 186 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c187 : checkChunk 187 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c188 : checkChunk 188 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c189 : checkChunk 189 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c190 : checkChunk 190 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c191 : checkChunk 191 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c192 : checkChunk 192 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c193 : checkChunk 193 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c194 : checkChunk 194 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c195 : checkChunk 195 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c196 : checkChunk 196 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c197 : checkChunk 197 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c198 : checkChunk 198 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c199 : checkChunk 199 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c200 : checkChunk 200 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c201 : checkChunk 201 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c202 : checkChunk 202 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c203 : checkChunk 203 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c204 : checkChunk 204 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c205 : checkChunk 205 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c206 : checkChunk 206 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c207 : checkChunk 207 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c208 : checkChunk 208 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c209 : checkChunk 209 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c210 : checkChunk 210 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c211 : checkChunk 211 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c212 : checkChunk 212 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c213 : checkChunk 213 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c214 : checkChunk 214 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c215 : checkChunk 215 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c216 : checkChunk 216 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c217 : checkChunk 217 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c218 : checkChunk 218 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c219 : checkChunk 219 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c220 : checkChunk 220 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c221 : checkChunk 221 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c222 : checkChunk 222 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c223 : checkChunk 223 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c224 : checkChunk 224 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c225 : checkChunk 225 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c226 : checkChunk 226 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c227 : checkChunk 227 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c228 : checkChunk 228 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c229 : checkChunk 229 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c230 : checkChunk 230 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c231 : checkChunk 231 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c232 : checkChunk 232 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c233 : checkChunk 233 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c234 : checkChunk 234 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c235 : checkChunk 235 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c236 : checkChunk 236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c237 : checkChunk 237 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c238 : checkChunk 238 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c239 : checkChunk 239 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c240 : checkChunk 240 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c241 : checkChunk 241 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c242 : checkChunk 242 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c243 : checkChunk 243 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c244 : checkChunk 244 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c245 : checkChunk 245 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c246 : checkChunk 246 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c247 : checkChunk 247 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c248 : checkChunk 248 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c249 : checkChunk 249 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem allChunks (b : ℕ) (hb : b < 250) : checkChunk b = true := by
  interval_cases b
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89
  · exact c90
  · exact c91
  · exact c92
  · exact c93
  · exact c94
  · exact c95
  · exact c96
  · exact c97
  · exact c98
  · exact c99
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
  · exact c112
  · exact c113
  · exact c114
  · exact c115
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122
  · exact c123
  · exact c124
  · exact c125
  · exact c126
  · exact c127
  · exact c128
  · exact c129
  · exact c130
  · exact c131
  · exact c132
  · exact c133
  · exact c134
  · exact c135
  · exact c136
  · exact c137
  · exact c138
  · exact c139
  · exact c140
  · exact c141
  · exact c142
  · exact c143
  · exact c144
  · exact c145
  · exact c146
  · exact c147
  · exact c148
  · exact c149
  · exact c150
  · exact c151
  · exact c152
  · exact c153
  · exact c154
  · exact c155
  · exact c156
  · exact c157
  · exact c158
  · exact c159
  · exact c160
  · exact c161
  · exact c162
  · exact c163
  · exact c164
  · exact c165
  · exact c166
  · exact c167
  · exact c168
  · exact c169
  · exact c170
  · exact c171
  · exact c172
  · exact c173
  · exact c174
  · exact c175
  · exact c176
  · exact c177
  · exact c178
  · exact c179
  · exact c180
  · exact c181
  · exact c182
  · exact c183
  · exact c184
  · exact c185
  · exact c186
  · exact c187
  · exact c188
  · exact c189
  · exact c190
  · exact c191
  · exact c192
  · exact c193
  · exact c194
  · exact c195
  · exact c196
  · exact c197
  · exact c198
  · exact c199
  · exact c200
  · exact c201
  · exact c202
  · exact c203
  · exact c204
  · exact c205
  · exact c206
  · exact c207
  · exact c208
  · exact c209
  · exact c210
  · exact c211
  · exact c212
  · exact c213
  · exact c214
  · exact c215
  · exact c216
  · exact c217
  · exact c218
  · exact c219
  · exact c220
  · exact c221
  · exact c222
  · exact c223
  · exact c224
  · exact c225
  · exact c226
  · exact c227
  · exact c228
  · exact c229
  · exact c230
  · exact c231
  · exact c232
  · exact c233
  · exact c234
  · exact c235
  · exact c236
  · exact c237
  · exact c238
  · exact c239
  · exact c240
  · exact c241
  · exact c242
  · exact c243
  · exact c244
  · exact c245
  · exact c246
  · exact c247
  · exact c248
  · exact c249

theorem allChecked (n : ℕ) (hn : 0 < n) (hnmax : n ≤ 50000) : checkOne n = true := by
  have hb : (n - 1) / 200 < 250 := by omega
  have h := allChunks ((n - 1) / 200) hb
  unfold checkChunk at h
  simp only [List.all_eq_true] at h
  have hr : (n - 1) % 200 < 200 := Nat.mod_lt _ (by decide)
  have hi : (n - 1) % 200 ∈ List.range 200 := List.mem_range.mpr hr
  have hc := h ((n - 1) % 200) hi
  rw [checkedIndex_eq] at hc
  have hdiv := Nat.mod_add_div (n - 1) 200
  have hindex : (n - 1) / 200 * 200 + (n - 1) % 200 + 1 = n := by omega
  simpa only [hindex] using hc

end FiniteIntervals

theorem OMA.solution : OMA.R_oeis_a143935_R1.H1 := by
  intro n hn hmax
  exact FiniteIntervals.checkOne_sound
    (fun d hd hb => FiniteIntervals.divisorCover_sound FiniteIntervals.wheel_cover hd hb)
    FiniteIntervals.exponent_bounds.1 FiniteIntervals.exponent_bounds.2
    A143935Bridge.sixteen_power hn (FiniteIntervals.allChecked n hn hmax)
