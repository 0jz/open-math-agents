import OMAStatements.S_mo_491434


namespace OMA.X_mo_491434

open UpperHalfPlane ModularForm MatrixGroups ModularFormClass EisensteinSeries PowerSeries
open OMA.S_mo_491434

noncomputable def sX : PowerSeries ℤ := PowerSeries.mk fun n => (ArithmeticFunction.sigma 3 n : ℤ)
noncomputable def sY : PowerSeries ℤ := PowerSeries.mk fun n => (ArithmeticFunction.sigma 5 n : ℤ)
noncomputable def sZ : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((ArithmeticFunction.sigma 5 n : ℤ) - ArithmeticFunction.sigma 3 n) / 24
noncomputable def sW : PowerSeries ℤ := PowerSeries.mk fun n => (ArithmeticFunction.sigma 11 n : ℤ)

/-- coefficient table up to degree 5 -/
def tab (A : PowerSeries ℤ) (v : List ℤ) : Prop := ∀ n < 6, coeff n A = v.getD n 0

def conv (a b : List ℤ) : List ℤ :=
  (List.range 6).map (fun n => ∑ i ∈ Finset.range (n + 1), a.getD i 0 * b.getD (n - i) 0)

def ladd (a b : List ℤ) : List ℤ := (List.range 6).map (fun n => a.getD n 0 + b.getD n 0)
def lsub (a b : List ℤ) : List ℤ := (List.range 6).map (fun n => a.getD n 0 - b.getD n 0)
def lsc (c : ℤ) (a : List ℤ) : List ℤ := (List.range 6).map (fun n => c * a.getD n 0)

theorem getD_map_range {f : ℕ → ℤ} {n : ℕ} (hn : n < 6) :
    ((List.range 6).map f).getD n 0 = f n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn]
  rfl

theorem tab_mul {A B : PowerSeries ℤ} {a b : List ℤ} (ha : tab A a) (hb : tab B b) :
    tab (A * B) (conv a b) := by
  intro n hn
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, conv, getD_map_range hn]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [ha i (by omega), hb (n - i) (by omega)]

theorem tab_add {A B : PowerSeries ℤ} {a b : List ℤ} (ha : tab A a) (hb : tab B b) :
    tab (A + B) (ladd a b) := by
  intro n hn
  rw [map_add, ladd, getD_map_range hn, ha n hn, hb n hn]

theorem tab_sub {A B : PowerSeries ℤ} {a b : List ℤ} (ha : tab A a) (hb : tab B b) :
    tab (A - B) (lsub a b) := by
  intro n hn
  rw [map_sub, lsub, getD_map_range hn, ha n hn, hb n hn]

theorem tab_nmul (k : ℕ) [k.AtLeastTwo] {A : PowerSeries ℤ} {a : List ℤ} (ha : tab A a) :
    tab ((OfNat.ofNat k : PowerSeries ℤ) * A) (lsc (OfNat.ofNat k) a) := by
  intro n hn
  rw [← map_ofNat (PowerSeries.C (R := ℤ)) k, coeff_C_mul, lsc, getD_map_range hn, ha n hn]

theorem tab_neg {A : PowerSeries ℤ} {a : List ℤ} (ha : tab A a) :
    tab (-A) (lsc (-1) a) := by
  intro n hn
  rw [map_neg, lsc, getD_map_range hn, ha n hn]
  ring

theorem tab_one : tab 1 [1, 0, 0, 0, 0, 0] := by
  intro n hn
  interval_cases n <;> simp [coeff_one]

theorem tab_ofNat_const (k : ℕ) [k.AtLeastTwo] :
    tab (OfNat.ofNat k : PowerSeries ℤ) [OfNat.ofNat k, 0, 0, 0, 0, 0] := by
  intro n hn
  have h : (OfNat.ofNat k : PowerSeries ℤ) = PowerSeries.C (OfNat.ofNat k) :=
    (map_ofNat (PowerSeries.C (R := ℤ)) k).symm
  rw [h, coeff_C]
  interval_cases n <;> simp

theorem tab_congr {A : PowerSeries ℤ} {a b : List ℤ} (ha : tab A a) (h : a = b) : tab A b :=
  h ▸ ha

theorem tX : tab sX [0, 1, 9, 28, 73, 126] := by
  intro n hn
  interval_cases n <;> simp only [sX, coeff_mk] <;> decide

theorem tY : tab sY [0, 1, 33, 244, 1057, 3126] := by
  intro n hn
  interval_cases n <;> simp only [sY, coeff_mk] <;> decide

theorem tZ : tab sZ [0, 0, 1, 9, 41, 125] := by
  intro n hn
  interval_cases n <;> simp only [sZ, coeff_mk] <;> decide

theorem tW : tab sW [0, 1, 2049, 177148, 4196353, 48828126] := by
  intro n hn
  interval_cases n <;> simp only [sW, coeff_mk] <;> decide

theorem dvd24 (d : ℕ) : (24 : ℤ) ∣ (d : ℤ) ^ 5 - (d : ℤ) ^ 3 := by
  have h : ∀ x : ZMod 24, x ^ 5 - x ^ 3 = 0 := by decide
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((d : ℤ) ^ 5 - (d : ℤ) ^ 3) 24).mp
    (by push_cast; exact h _)
  exact_mod_cast this

theorem hYZ : sY = sX + 24 * sZ := by
  ext n
  have h : (24 : ℤ) ∣ (ArithmeticFunction.sigma 5 n : ℤ) - ArithmeticFunction.sigma 3 n := by
    rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun d _ => dvd24 d
  rw [map_add, ← map_ofNat (PowerSeries.C (R := ℤ)) 24, coeff_C_mul]
  simp only [sX, sY, sZ, coeff_mk]
  rw [Int.mul_ediv_cancel' h]
  ring

/-- the integer-to-complex map on power series -/
noncomputable abbrev φ : PowerSeries ℤ →+* PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ)

theorem φ_coeff (A : PowerSeries ℤ) (n : ℕ) : coeff n (φ A) = ((coeff n A : ℤ) : ℂ) := by
  simp [φ, coeff_map]

theorem qE4 : qExpansion 1 E₄ = φ (1 + 240 * sX) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩ n, φ_coeff]
  have hb : bernoulli 4 = -1 / 30 := by decide +kernel
  rcases n with _ | n
  · simp [sX]
  · have h : coeff (n + 1) (1 + 240 * sX) = 240 * (ArithmeticFunction.sigma 3 (n + 1) : ℤ) := by
      rw [← map_ofNat (PowerSeries.C (R := ℤ)) 240]
      simp only [map_add, coeff_C_mul, coeff_one, sX, coeff_mk]
      simp
    rw [h]
    simp [hb]
    norm_num

theorem qE6 : qExpansion 1 E₆ = φ (1 - 504 * sY) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩ n, φ_coeff]
  have hb : bernoulli 6 = 1 / 42 := by decide +kernel
  rcases n with _ | n
  · simp [sY]
  · have h : coeff (n + 1) (1 - 504 * sY) = -504 * (ArithmeticFunction.sigma 5 (n + 1) : ℤ) := by
      rw [← map_ofNat (PowerSeries.C (R := ℤ)) 504]
      simp only [map_sub, coeff_C_mul, coeff_one, sY, coeff_mk]
      simp
    rw [h]
    simp [hb]
    norm_num

theorem qE12 : (691 : ℂ) • qExpansion 1 (E (by norm_num : 3 ≤ 12)) = φ (691 + 65520 * sW) := by
  ext n
  rw [coeff_smul, E_qExpansion_coeff _ ⟨6, rfl⟩ n, φ_coeff]
  have hb : bernoulli 12 = -691 / 2730 := by decide +kernel
  rcases n with _ | n
  · simp [sW, map_ofNat]
  · have h : coeff (n + 1) (691 + 65520 * sW) = 65520 * (ArithmeticFunction.sigma 11 (n + 1) : ℤ) := by
      rw [← map_ofNat (PowerSeries.C (R := ℤ)) 65520, ← map_ofNat (PowerSeries.C (R := ℤ)) 691]
      simp only [map_add, coeff_C_mul, coeff_C, sW, coeff_mk]
      simp
    rw [h]
    simp [hb]
    ring

theorem tab_pow2 {A : PowerSeries ℤ} {a : List ℤ} (ha : tab A a) : tab (A ^ 2) (conv a a) := by
  rw [pow_two]; exact tab_mul ha ha

theorem tab_pow3 {A : PowerSeries ℤ} {a : List ℤ} (ha : tab A a) :
    tab (A ^ 3) (conv (conv a a) a) := by
  rw [pow_succ, pow_two]; exact tab_mul (tab_mul ha ha) ha

theorem tab_pow4 {A : PowerSeries ℤ} {a : List ℤ} (ha : tab A a) :
    tab (A ^ 4) (conv (conv (conv a a) a) a) := by
  rw [pow_succ, pow_succ, pow_two]; exact tab_mul (tab_mul (tab_mul ha ha) ha) ha

noncomputable def E12 : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by norm_num) (E (by norm_num : 3 ≤ 12))

noncomputable def Fr : ModularForm 𝒮ℒ 12 :=
  (691 : ℂ) • E12 - (441 : ℂ) • ModularForm.mcast (by decide) (E₄.pow 3) -
    (250 : ℂ) • ModularForm.mcast (by decide) (E₆.pow 2)

noncomputable def Gs : PowerSeries ℤ :=
  691 + 65520 * sW - 441 * (1 + 240 * sX) ^ 3 - 250 * (1 - 504 * sY) ^ 2

theorem qFr : qExpansion 1 Fr = φ Gs := by
  have h1 := ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL
    ((691 : ℂ) • E12 - (441 : ℂ) • ModularForm.mcast (by decide) (E₄.pow 3))
    ((250 : ℂ) • ModularForm.mcast (b := 12) (by decide) (E₆.pow 2))
  have h2 := ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL
    ((691 : ℂ) • E12) ((441 : ℂ) • ModularForm.mcast (b := 12) (by decide) (E₄.pow 3))
  rw [Fr, FunLike.coe_sub, h1, FunLike.coe_sub, h2]
  rw [FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  rw [E12, ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mcast, qE12,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, qE4, qE6]
  simp only [Gs, Algebra.smul_def, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]

theorem tGs : tab Gs [0, 0, 0, 0, 0, 0] :=
  tab_congr (tab_sub (tab_sub (tab_add (tab_ofNat_const 691) (tab_nmul 65520 tW))
    (tab_nmul 441 (tab_pow3 (tab_add tab_one (tab_nmul 240 tX)))))
    (tab_nmul 250 (tab_pow2 (tab_sub tab_one (tab_nmul 504 tY))))) (by decide)

theorem hRel : 441 * (1 + 240 * sX) ^ 3 + 250 * (1 - 504 * sY) ^ 2 = 691 + 65520 * sW := by
  have hord : (↑((12 : ℤ).toNat / 12) : ℕ∞) < (qExpansion 1 Fr).order := by
    rw [qFr]
    have : ((2 : ℕ) : ℕ∞) ≤ (φ Gs).order := by
      refine PowerSeries.nat_le_order _ 2 fun i hi => ?_
      rw [φ_coeff, tGs i (by omega)]
      interval_cases i <;> simp
    refine lt_of_lt_of_le ?_ this
    rw [show (12 : ℤ).toNat = 12 from rfl]
    norm_num
  have hF : Fr = 0 := sturm_bound_levelOne hord
  have h0 : φ Gs = 0 := by
    rw [← qFr, hF, FunLike.coe_zero]
    exact qExpansion_zero 1
  have hG : Gs = 0 := by
    apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
    simpa using h0
  unfold Gs at hG
  linear_combination -hG

noncomputable def PD : PowerSeries ℤ :=
  sX + 14 * sZ + 100 * sX ^ 2 + 8000 * sX ^ 3 - 147 * (sX + 24 * sZ) ^ 2

noncomputable def PT : PowerSeries ℤ :=
  -sY + 756 * sY ^ 2 - 254016 * sY ^ 3 + 32006016 * sY ^ 4

noncomputable def PK : PowerSeries ℤ := 309 * PD ^ 2 + PD * (1 - 504 * sY) ^ 2 + PT

noncomputable def PM : PowerSeries ℤ :=
  (14112) * sW + (1302646) * sZ + (-171291456) * sZ * sW + (-23689921836) * sZ ^ 2 +
    (1035970725888) * sZ ^ 2 * sW + (191256131743488) * sZ ^ 3 + (-578358542392307712) * sZ ^ 4 +
    (-14112) * sX + (-7154784) * sX * sW + (-1145683812) * sX * sZ +
    (86330893824) * sX * sZ * sW + (18896391557568) * sX * sZ ^ 2 +
    (-96393090398717952) * sX * sZ ^ 3 + (-22936342) * sX ^ 2 + (1794326688) * sX ^ 2 * sW +
    (777407932140) * sX ^ 2 * sZ + (-7227118128408192) * sX ^ 2 * sZ ^ 2 +
    (12148807354) * sX ^ 3 + (-338688000) * sX ^ 3 * sW + (-251654867735712) * sX ^ 3 * sZ +
    (-96203998279065600) * sX ^ 3 * sZ ^ 2 + (-3159992507307) * sX ^ 4 +
    (-8016999856588800) * sX ^ 4 * sZ + (-166232982345600) * sX ^ 5 + (31513920000000) * sX ^ 6

theorem hD : 1728 * PD = (1 + 240 * sX) ^ 3 - (1 - 504 * sY) ^ 2 := by
  rw [PD, hYZ]
  ring

theorem hT : 2016 * PT = (1 - 504 * sY) ^ 4 - 1 := by
  rw [PT]
  ring

theorem hK : PK = 65 * PM := by
  have h := hRel
  rw [hYZ] at h
  rw [PK, PT, PM, PD, hYZ]
  linear_combination (7 * ((1 - 504 * (sX + 24 * sZ)) ^ 2 -
    6 * (sX + 14 * sZ + 100 * sX ^ 2 + 8000 * sX ^ 3 - 147 * (sX + 24 * sZ) ^ 2) + 1)) * h

theorem qadd {k : ℤ} (f g : ModularForm 𝒮ℒ k) :
    qExpansion 1 ⇑(f + g) = qExpansion 1 f + qExpansion 1 g := by
  rw [FunLike.coe_add]
  exact ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL f g

theorem qsub {k : ℤ} (f g : ModularForm 𝒮ℒ k) :
    qExpansion 1 ⇑(f - g) = qExpansion 1 f - qExpansion 1 g := by
  rw [FunLike.coe_sub]
  exact ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f g

theorem qsmul {k : ℤ} (c : ℂ) (f : ModularForm 𝒮ℒ k) :
    qExpansion 1 ⇑(c • f) = c • qExpansion 1 f := by
  rw [FunLike.coe_smul]
  exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c f

theorem smul_φ (c : ℂ) (A : PowerSeries ℤ) : c • φ A = PowerSeries.C c * φ A := by
  rw [Algebra.smul_def]
  rfl

noncomputable def Dm : ModularForm 𝒮ℒ 12 :=
  (1 / 1728 : ℂ) • (ModularForm.mcast (by decide) (E₄.pow 3) -
    ModularForm.mcast (by decide) (E₆.pow 2))

noncomputable def g0 : ModularForm 𝒮ℒ 24 := ModularForm.mcast (by decide) (Dm.pow 2)

noncomputable def g2 : ModularForm 𝒮ℒ 24 :=
  (1 / 2016 : ℂ) • ModularForm.mcast (by decide) (E₆.pow 4)

noncomputable def g1 : ModularForm 𝒮ℒ 24 :=
  (1 / 65 : ℂ) • ((309 : ℂ) • g0 + ModularForm.mcast (by decide) (Dm.mul (E₆.pow 2)) + g2)

theorem φ1728 : (1728 : PowerSeries ℂ) * φ PD = φ ((1 + 240 * sX) ^ 3 - (1 - 504 * sY) ^ 2) := by
  rw [← hD]
  simp [map_mul, map_ofNat]

theorem φ2016 : (2016 : PowerSeries ℂ) * φ PT = φ ((1 - 504 * sY) ^ 4) - 1 := by
  have := congrArg φ hT
  simpa [map_mul, map_ofNat, map_sub] using this

theorem qDm : qExpansion 1 Dm = φ PD := by
  rw [Dm, qsmul, qsub, ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, qE4, qE6, ← map_pow, ← map_pow,
    ← map_sub, ← φ1728]
  rw [show (1728 : PowerSeries ℂ) * φ PD = (1728 : ℂ) • φ PD by rw [Algebra.smul_def, map_ofNat],
    smul_smul]
  norm_num

theorem qg0 : qExpansion 1 g0 = φ (PD ^ 2) := by
  rw [g0, ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    qDm, map_pow]

theorem qg2 : qExpansion 1 g2 = PowerSeries.C (1 / 2016 : ℂ) + φ PT := by
  rw [g2, qsmul, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, qE6, ← map_pow]
  have h : φ ((1 - 504 * sY) ^ 4) = (2016 : ℂ) • φ PT + 1 := by
    rw [Algebra.smul_def, map_ofNat, φ2016]
    ring
  rw [h, smul_add, smul_smul, Algebra.smul_def, Algebra.smul_def]
  norm_num
  ring

theorem qg1 : qExpansion 1 g1 = PowerSeries.C (1 / 131040 : ℂ) + φ PM := by
  rw [g1, qsmul, qadd, qadd, qsmul, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, qg0, qg2, qDm, qE6]
  have hk := congrArg φ hK
  simp only [PK, map_add, map_mul, map_pow, map_sub, map_ofNat, map_one] at hk
  rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_eq]
  simp only [map_pow, map_sub, map_mul, map_ofNat, map_one] at hk ⊢
  have h1 : PowerSeries.C (1 / 65 : ℂ) * 65 = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := ℂ)) 65, ← map_mul]
    norm_num
  have h2 : PowerSeries.C (1 / 65 : ℂ) * PowerSeries.C (1 / 2016 : ℂ) =
      PowerSeries.C (1 / 131040 : ℂ) := by
    rw [← map_mul]
    norm_num
  linear_combination PowerSeries.C (1 / 65 : ℂ) * hk + φ PM * h1 + h2

theorem tPD : tab PD [0, 1, -24, 252, -1472, 4830] := by
  rw [PD]
  exact tab_congr (tab_sub (tab_add (tab_add (tab_add tX (tab_nmul 14 tZ))
    (tab_nmul 100 (tab_pow2 tX))) (tab_nmul 8000 (tab_pow3 tX)))
    (tab_nmul 147 (tab_pow2 (tab_add tX (tab_nmul 24 tZ))))) (by decide)

theorem tPD2 : tab (PD ^ 2) [0, 0, 1, -48, 1080, -15040] :=
  tab_congr (tab_pow2 tPD) (by decide)

theorem tPT : tab PT [0, -1, 723, -204364, 8049587, 3222753810] := by
  rw [PT]
  exact tab_congr (tab_add (tab_sub (tab_add (tab_neg tY) (tab_nmul 756 (tab_pow2 tY)))
    (tab_nmul 254016 (tab_pow3 tY))) (tab_nmul 32006016 (tab_pow4 tY))) (by decide)

theorem tPK : tab PK [0, 0, 0, 26000, 19348875, 3278283840] := by
  rw [PK]
  exact tab_congr (tab_add (tab_add (tab_nmul 309 tPD2)
    (tab_mul tPD (tab_pow2 (tab_sub tab_one (tab_nmul 504 tY))))) tPT) (by decide)

theorem tPM : tab PM [0, 0, 0, 400, 297675, 50435136] := by
  intro n hn
  have h := tPK n hn
  rw [hK, ← map_ofNat (PowerSeries.C (R := ℤ)) 65, coeff_C_mul] at h
  interval_cases n <;> norm_num at h ⊢ <;> omega

theorem cg0 : ⇑g0 = B0 := by
  funext z
  simp only [g0, Dm, B0, D, Q, R]
  repeat (first | rw [ModularForm.coe_pow] | simp only [ModularForm.coe_mcast, FunLike.coe_smul,
    FunLike.coe_sub, FunLike.coe_add, ModularForm.coe_mul, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul])
  ring

theorem cg2 : ⇑g2 = B2 := by
  funext z
  simp only [g2, B2, R]
  repeat (first | rw [ModularForm.coe_pow] | simp only [ModularForm.coe_mcast, FunLike.coe_smul,
    FunLike.coe_sub, FunLike.coe_add, ModularForm.coe_mul, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul])
  ring

theorem cg1 : ⇑g1 = B1 := by
  funext z
  simp only [g1, g0, g2, Dm, B1, D, Q, R]
  repeat (first | rw [ModularForm.coe_pow] | simp only [ModularForm.coe_mcast, FunLike.coe_smul,
    FunLike.coe_sub, FunLike.coe_add, ModularForm.coe_mul, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul])
  ring

theorem coeff_comb (a b c : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    coeff n (qExpansion 1 ⇑(a • g0 + b • g1 + c • g2)) =
      a * ((coeff n (PD ^ 2) : ℤ) : ℂ) + b * ((coeff n PM : ℤ) : ℂ) +
        c * ((coeff n PT : ℤ) : ℂ) := by
  rw [qadd, qadd, qsmul, qsmul, qsmul, qg0, qg1, qg2]
  have hn0 : n ≠ 0 := by omega
  simp only [map_add, coeff_smul, smul_eq_mul, φ_coeff, coeff_C, hn0, if_false, mul_add,
    mul_zero, zero_add]

theorem coeff_comb0 (a b c : ℂ) :
    coeff 0 (qExpansion 1 ⇑(a • g0 + b • g1 + c • g2)) = b / 131040 + c / 2016 := by
  rw [qadd, qadd, qsmul, qsmul, qsmul, qg0, qg1, qg2]
  have h1 := tPD2 0 (by norm_num)
  have h2 := tPM 0 (by norm_num)
  have h3 := tPT 0 (by norm_num)
  simp only [map_add, coeff_smul, smul_eq_mul, φ_coeff, coeff_zero_C, h1, h2, h3]
  norm_num
  ring

theorem lin_indep (a b c : ℂ) (h : a • g0 + b • g1 + c • g2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hq : ∀ n, coeff n (qExpansion 1 ⇑(a • g0 + b • g1 + c • g2)) = 0 := by
    intro n
    rw [h, FunLike.coe_zero, qExpansion_zero]
    simp
  have e0 := coeff_comb0 a b c
  have e1 := coeff_comb a b c 1 le_rfl
  have e2 := coeff_comb a b c 2 (by norm_num)
  rw [hq] at e0 e1 e2
  rw [tPD2 1 (by norm_num), tPM 1 (by norm_num), tPT 1 (by norm_num)] at e1
  rw [tPD2 2 (by norm_num), tPM 2 (by norm_num), tPT 2 (by norm_num)] at e2
  norm_num at e1 e2
  have hc : c = 0 := by linear_combination e1
  have ha : a = 0 := by linear_combination -e2 - 723 * hc
  have hb : b = 0 := by linear_combination -131040 * e0 - 65 * hc
  exact ⟨ha, hb, hc⟩

theorem span_all (f : ModularForm 𝒮ℒ 24) : ∃ a b c : ℂ, f = a • g0 + b • g1 + c • g2 := by
  have hrank : Module.finrank ℂ (ModularForm 𝒮ℒ 24) = 3 := by
    apply Module.finrank_eq_of_rank_eq
    have := dimension_level_one 24 ⟨12, rfl⟩
    simp only [Nat.cast_ofNat] at this
    rw [this]
    norm_num [Nat.ModEq]
  have hli : LinearIndependent ℂ ![g0, g1, g2] := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    rw [Fin.sum_univ_three] at hw
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hw
    obtain ⟨h0, h1, h2⟩ := lin_indep _ _ _ hw
    intro i
    fin_cases i <;> simp [h0, h1, h2]
  have hspan := hli.span_eq_top_of_card_eq_finrank (by rw [hrank]; rfl)
  have hf : f ∈ Submodule.span ℂ (Set.range ![g0, g1, g2]) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  refine ⟨w 0, w 1, w 2, ?_⟩
  rw [← hw, Fin.sum_univ_three]
  simp

theorem coe_comb (a b c : ℂ) : ⇑(a • g0 + b • g1 + c • g2) = a • B0 + b • B1 + c • B2 := by
  rw [FunLike.coe_add, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, FunLike.coe_smul,
    cg0, cg1, cg2]

end OMA.X_mo_491434

open OMA.X_mo_491434 in
theorem OMA.solution : type_of% @OMA.S_mo_491434.main := by
  refine ⟨⟨g0, g1, g2, cg0, cg1, cg2⟩, fun f => ⟨fun hf => ?_, fun ⟨a, b, c, h⟩ => ?_⟩,
    fun a b c h => ?_⟩
  · obtain ⟨α, β, γ, rfl⟩ := span_all f
    obtain ⟨m1, h1⟩ := hf 1 (by norm_num)
    obtain ⟨m2, h2⟩ := hf 2 (by norm_num)
    obtain ⟨m3, h3⟩ := hf 3 (by norm_num)
    obtain ⟨m4, h4⟩ := hf 4 (by norm_num)
    obtain ⟨m5, h5⟩ := hf 5 (by norm_num)
    rw [coeff_comb _ _ _ 1 (by norm_num), tPD2 1 (by norm_num), tPM 1 (by norm_num),
      tPT 1 (by norm_num)] at h1
    rw [coeff_comb _ _ _ 2 (by norm_num), tPD2 2 (by norm_num), tPM 2 (by norm_num),
      tPT 2 (by norm_num)] at h2
    rw [coeff_comb _ _ _ 3 (by norm_num), tPD2 3 (by norm_num), tPM 3 (by norm_num),
      tPT 3 (by norm_num)] at h3
    rw [coeff_comb _ _ _ 4 (by norm_num), tPD2 4 (by norm_num), tPM 4 (by norm_num),
      tPT 4 (by norm_num)] at h4
    rw [coeff_comb _ _ _ 5 (by norm_num), tPD2 5 (by norm_num), tPM 5 (by norm_num),
      tPT 5 (by norm_num)] at h5
    norm_num at h1 h2 h3 h4 h5
    have hγ : γ = ((-m1 : ℤ) : ℂ) := by push_cast; linear_combination -h1
    have hα : α = ((m2 + 723 * m1 : ℤ) : ℂ) := by push_cast; linear_combination h2 + 723 * h1
    set A : ℤ := m2 + 723 * m1
    set G : ℤ := -m1
    have hβ : β = ((67560890929 * (m3 + 48 * A + 204364 * G) +
        (-90783245) * (m4 - 1080 * A - 8049587 * G) +
        (-9) * (m5 + 15040 * A - 3222753810 * G) : ℤ) : ℂ) := by
      push_cast
      rw [← hα, ← hγ]
      linear_combination 67560890929 * h3 + (-90783245) * h4 + (-9) * h5
    obtain ⟨Bz, hBz⟩ : ∃ Bz : ℤ, β = (Bz : ℂ) := ⟨_, hβ⟩
    refine ⟨A, Bz, G, ?_⟩
    rw [coe_comb, hα, hBz, hγ]
  · have hf : f = (a : ℂ) • g0 + (b : ℂ) • g1 + (c : ℂ) • g2 :=
      DFunLike.coe_injective (by rw [h, coe_comb])
    intro n hn
    rw [hf, coeff_comb _ _ _ n hn]
    exact ⟨a * PowerSeries.coeff n (PD ^ 2) + b * PowerSeries.coeff n PM +
      c * PowerSeries.coeff n PT, by push_cast; ring⟩
  · have h0 : (a : ℂ) • g0 + (b : ℂ) • g1 + (c : ℂ) • g2 = 0 :=
      DFunLike.coe_injective (by rw [coe_comb, h, FunLike.coe_zero])
    obtain ⟨ha, hb, hc⟩ := lin_indep _ _ _ h0
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hc⟩
