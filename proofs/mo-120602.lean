import OMAStatements.S_mo_120602

open scoped BigOperators Topology
open Set Filter
namespace OMA.S_mo_120602

lemma oma_strength (w : ℝ) : 0 ≤ strength w :=
  sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))

lemma oma_den_pos {a v z : ℝ} (ha : 0 ≤ a) (hv : v ≤ 1) (hz : z ≤ 1) :
    0 < 1+a*(1-v)*(1-z) := by positivity

lemma oma_factor_one {a v z : ℝ} (ha : 0 ≤ a) (hv : v ≤ 1) (hz : z ∈ Icc 0 1) :
    1 ≤ factor a v z :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg ha hz.1) (oma_den_pos ha hv hz.2).le)

lemma oma_factor_diff {a v v' z z' d : ℝ} (ha : 0 ≤ a)
    (hv : v ≤ v') (hv' : v' ∈ Icc 0 1) (hz : z ≤ z')
    (hz0 : 0 ≤ z) (hz' : z' ∈ Icc 0 1) (hdv : v' - v ≤ d) (hdz : z' - z ≤ d) :
    0 ≤ factor a v' z' - factor a v z ∧
      factor a v' z' - factor a v z ≤ (a + 2*a^2)*d := by
  let A := 1+a*(1-v)*(1-z)
  let B := 1+a*(1-v')*(1-z')
  have hA : 1 ≤ A := by
    dsimp only [A]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr (hv.trans hv'.2))) (sub_nonneg.mpr (hz.trans hz'.2)))
  have hB : 1 ≤ B := by
    dsimp only [B]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hv'.2)) (sub_nonneg.mpr hz'.2))
  have hh : A-B = a*((v'-v)*(1-z)+(1-v')*(z'-z)) := by dsimp [A,B]; ring
  have hnon : 0 ≤ A-B := by
    rw [hh]
    exact mul_nonneg ha (add_nonneg (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (hz.trans hz'.2)))
      (mul_nonneg (sub_nonneg.mpr hv'.2) (sub_nonneg.mpr hz)))
  have hbound : A-B ≤ a*(d+d) := by
    rw [hh]
    apply mul_le_mul_of_nonneg_left _ ha
    exact add_le_add ((mul_le_of_le_one_right (sub_nonneg.mpr hv) (by linarith)).trans hdv)
      ((mul_le_of_le_one_left (sub_nonneg.mpr hz) (by linarith [hv'.1])).trans hdz)
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have he : factor a v' z' - factor a v z = a*(z'-z)/B + a*z*(A-B)/(A*B) := by
    unfold factor
    change (1+a*z'/B)-(1+a*z/A) = _
    field_simp
    <;> ring
  rw [he]
  have h₁ : 0 ≤ a*(z'-z) := mul_nonneg ha (sub_nonneg.mpr hz)
  have h₂ : 0 ≤ a*z*(A-B) := mul_nonneg (mul_nonneg ha hz0) hnon
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ a*(z'-z) + a*z*(A-B) := add_le_add (div_le_self h₁ hB)
      (div_le_self h₂ (by simpa using mul_le_mul hA hB zero_le_one (zero_le_one.trans hA)))
    _ ≤ a*d + a*(a*(d+d)) := add_le_add (mul_le_mul_of_nonneg_left hdz ha)
      ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha (hz.trans hz'.2)) hnon).trans
        (mul_le_mul_of_nonneg_left hbound ha))
    _ = _ := by ring

noncomputable def oma_resp (c x : ℝ) : ℝ := (1+c/x)⁻¹

lemma oma_resp_eq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : oma_resp c x = x/(x+c) := by
  unfold oma_resp
  have hp : 0 < x+c := add_pos hx hc
  field_simp

lemma oma_resp_single {c x y : ℝ} (hc : 0 < c) (hx : 1 ≤ x) (hxy : x ≤ y) :
    0 ≤ oma_resp c y - oma_resp c x ∧ oma_resp c y - oma_resp c x ≤ (y-x)/4 := by
  have hxp := zero_lt_one.trans_le hx
  have hyp := hxp.trans_le hxy
  have hxc := add_pos hxp hc
  have hyc := add_pos hyp hc
  have he : oma_resp c y - oma_resp c x = (y-x)*c/((x+c)*(y+c)) := by
    rw [oma_resp_eq hc hyp, oma_resp_eq hc hxp]
    field_simp
    <;> ring
  rw [he]
  refine ⟨by positivity, (div_le_iff₀ (mul_pos hxc hyc)).2 ?_⟩
  have hb : 4*c ≤ (x+c)*(y+c) := by
    calc
      _ ≤ (1+c)*(1+c) := by nlinarith [sq_nonneg (c-1)]
      _ ≤ _ := mul_le_mul (by linarith) (by linarith [hx.trans hxy]) (by positivity) hxc.le
  linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hxy)]

lemma oma_resp_scale {c a x : ℝ} : oma_resp c (a*x) = oma_resp (c/a) x := by
  simp [oma_resp, div_div]

lemma oma_resp_prod {ι : Type} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 1 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) :
    0 ≤ oma_resp c (∏ i ∈ s, b i) - oma_resp c (∏ i ∈ s, a i) ∧
      oma_resp c (∏ i ∈ s, b i) - oma_resp c (∏ i ∈ s, a i) ≤ ∑ i ∈ s, (b i-a i)/4 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert i s hi ih =>
    have hai := ha i (Finset.mem_insert_self i s)
    have habi := hab i (Finset.mem_insert_self i s)
    have hb : 0 < ∏ j ∈ s, b j := Finset.prod_pos fun j hj =>
      zero_lt_one.trans_le ((ha j (Finset.mem_insert_of_mem hj)).trans (hab j (Finset.mem_insert_of_mem hj)))
    obtain ⟨h₁,h₂⟩ := ih (div_pos hc (zero_lt_one.trans_le hai))
      (fun j hj => ha j (Finset.mem_insert_of_mem hj)) (fun j hj => hab j (Finset.mem_insert_of_mem hj))
    rw [← oma_resp_scale, ← oma_resp_scale] at h₁ h₂
    obtain ⟨h₃,h₄⟩ := oma_resp_single (div_pos hc hb) hai habi
    rw [← oma_resp_scale, ← oma_resp_scale, mul_comm (∏ j ∈ s, b j) (b i),
      mul_comm (∏ j ∈ s, b j) (a i)] at h₃ h₄
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    constructor <;> linarith

lemma oma_step_prod_pos {n : ℕ} (w : Fin n → Fin n → ℝ) {x : State n} (hx : x ∈ box n) (c : Site n) :
    0 < ∏ j, factor (strength (w c.1 j)) (x (c.1,!c.2)) (x (neighbor w c j)) :=
  Finset.prod_pos fun _ _ => zero_lt_one.trans_le (oma_factor_one (oma_strength _) (hx.2 _) ⟨hx.1 _, hx.2 _⟩)

lemma oma_step_maps {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    MapsTo (step w θ) (box n) (box n) := by
  intro x hx
  have h (c : Site n) : 0 ≤ Real.exp (-bias w θ c) /
      (∏ j, factor (strength (w c.1 j)) (x (c.1,!c.2)) (x (neighbor w c j))) :=
    div_nonneg (Real.exp_pos _).le (oma_step_prod_pos w hx c).le
  exact ⟨fun c => inv_nonneg.mpr (by linarith [h c]),
    fun c => inv_le_one_of_one_le₀ (by linarith [h c])⟩

lemma oma_step_cont {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ContinuousOn (step w θ) (box n) := by
  apply continuousOn_pi.2
  intro c
  have hprod : ContinuousOn (fun x : State n => ∏ j, factor (strength (w c.1 j))
      (x (c.1,!c.2)) (x (neighbor w c j))) (box n) := by
    apply continuousOn_finsetProd
    intro j hj
    have hv := (continuous_apply (c.1,!c.2) : Continuous (fun x : State n => x (c.1,!c.2))).continuousOn (s := box n)
    have hz := (continuous_apply (neighbor w c j) : Continuous (fun x : State n => x (neighbor w c j))).continuousOn (s := box n)
    unfold factor
    refine continuousOn_const.add ((continuousOn_const.mul hz).div
      (continuousOn_const.add ((continuousOn_const.mul (continuousOn_const.sub hv)).mul
        (continuousOn_const.sub hz))) ?_)
    intro x hx
    exact (oma_den_pos (oma_strength (w c.1 j)) (hx.2 _) (hx.2 _)).ne'
  unfold step
  refine (continuousOn_const.add (continuousOn_const.div hprod
    (fun x hx => (oma_step_prod_pos w hx c).ne'))).inv₀ ?_
  intro x hx
  exact (add_pos zero_lt_one (div_pos (Real.exp_pos (-bias w θ c)) (oma_step_prod_pos w hx c))).ne'

lemma oma_step_diff {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {x y : State n} (hx : x ∈ box n) (hy : y ∈ box n) (hxy : x ≤ y) {d : ℝ}
    (hd : ∀ i, y i - x i ≤ d) (c : Site n) :
    0 ≤ step w θ y c - step w θ x c ∧ step w θ y c - step w θ x c ≤ rowSlope w c.1 * d := by
  let a (j : Fin n) := strength (w c.1 j)
  let f (u : State n) (j : Fin n) := factor (a j) (u (c.1,!c.2)) (u (neighbor w c j))
  have h (j : Fin n) : 0 ≤ f y j - f x j ∧ f y j - f x j ≤ (a j + 2*(a j)^2)*d :=
    oma_factor_diff (oma_strength _) (hxy _) ⟨hy.1 _, hy.2 _⟩ (hxy _) (hx.1 _) ⟨hy.1 _, hy.2 _⟩ (hd _) (hd _)
  obtain ⟨h₁,h₂⟩ := oma_resp_prod Finset.univ (Real.exp_pos (-bias w θ c)) (a := f x) (b := f y)
    (fun j _ => oma_factor_one (oma_strength _) (hx.2 _) ⟨hx.1 _, hx.2 _⟩) (fun j _ => sub_nonneg.mp (h j).1)
  refine ⟨h₁, h₂.trans ?_⟩
  calc
    _ ≤ ∑ j, ((a j + 2*(a j)^2)*d)/4 := Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (h j).2 (by norm_num)
    _ = rowSlope w c.1 * d := by rw [← Finset.sum_div, ← Finset.sum_mul]; unfold rowSlope; dsimp [a]; ring

lemma oma_zero (n : ℕ) : (0 : State n) ∈ box n := ⟨le_rfl, zero_le_one⟩

lemma oma_parallel {n : ℕ} {F : State n → State n} (hm : MonotoneOn F (box n))
    (hf : MapsTo F (box n) (box n)) (hc : ContinuousOn F (box n)) :
    ∃ p ∈ box n, F p = p ∧ (∀ v ∈ box n, F v = v → p ≤ v) ∧
      (∀ k, F^[k] 0 ∈ box n) ∧ (∀ k, F^[k] 0 ≤ p) ∧ Monotone (fun k => F^[k] 0) := by
  have hx (k : ℕ) : F^[k] 0 ∈ box n := by
    induction k with
    | zero => exact oma_zero n
    | succ k ih => rw [Function.iterate_succ_apply']; exact hf ih
  have hm' : Monotone (fun k => F^[k] 0) := by
    apply monotone_nat_of_le_succ
    intro k
    induction k with
    | zero => exact (hf (oma_zero n)).1
    | succ k ih => simpa only [Function.iterate_succ_apply' F (k+1), Function.iterate_succ_apply' F k] using hm (hx k) (hx (k+1)) ih
  let p (i : Site n) := ⨆ k, (F^[k] 0) i
  have hb (i : Site n) : BddAbove (Set.range fun k => (F^[k] 0) i) := ⟨1, by rintro a ⟨k,rfl⟩; exact (hx k).2 i⟩
  have hle (k : ℕ) (i : Site n) : (F^[k] 0) i ≤ p i := le_ciSup (hb i) k
  have hp : p ∈ box n := ⟨fun i => ((hx 0).1 i).trans (hle 0 i), fun i => ciSup_le fun k => (hx k).2 i⟩
  have ht : Tendsto (fun k => F^[k] 0) atTop (𝓝 p) :=
    tendsto_pi_nhds.2 fun i => tendsto_atTop_ciSup (fun a b h => hm' h i) (hb i)
  refine ⟨p, hp, ?_, ?_, hx, hle, hm'⟩
  · have h₁ : Tendsto (fun k => F (F^[k] 0)) atTop (𝓝 (F p)) :=
      (hc p hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall hx⟩)
    have h₂ : Tendsto (fun k => F (F^[k] 0)) atTop (𝓝 p) := by
      simpa only [Function.comp_def, Function.iterate_succ_apply'] using ht.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h₁ h₂
  · intro v hv hvF
    have h (k : ℕ) : F^[k] 0 ≤ v := by
      induction k with
      | zero => exact hv.1
      | succ k ih => rw [Function.iterate_succ_apply']; simpa only [hvF] using hm (hx k) hv ih
    exact fun i => ciSup_le fun k => h k i

lemma oma_certificate {n : ℕ} {F : State n → State n} (hc : ContinuousOn F (box n))
    {p : State n} (hp : p ∈ box n) (hpf : F p = p) (hleast : ∀ v ∈ box n, F v = v → p ≤ v)
    (ε : ℝ) (he : 0 < ε) : ∃ κ > 0, certificate F ε κ := by
  let X := {z // z ∈ box n}
  have hb : IsCompact (box n) := isCompact_Icc
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hb
  have hc' : Continuous (fun z : X => F z.1) := continuousOn_iff_continuous_domRestrict.mp hc
  let S : Set X := {z | z.1 ≤ F z.1} ∩ ⋃ i : Site n, {z | ε ≤ p i - z.1 i}
  have hS : IsClosed S := (isClosed_le continuous_subtype_val hc').inter
    (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const
      (continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)))
  let g (z : X) : ℝ := ∑ i : Site n, (F z.1 i - z.1 i)
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hc').sub ((continuous_apply i).comp continuous_subtype_val)
  by_cases hne : S.Nonempty
  · obtain ⟨m, hm, hmin⟩ := hS.isCompact.exists_isMinOn hne hg.continuousOn
    have hgain : ∀ i, 0 ≤ F m.1 i - m.1 i := fun i => sub_nonneg.mpr (hm.1 i)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm.2
    have hpos : 0 < g m := by
      by_contra! h
      have hfix : F m.1 = m.1 := by
        funext j
        have hj : F m.1 j - m.1 j ≤ g m := Finset.single_le_sum (fun a _ => hgain a) (Finset.mem_univ j)
        linarith [hgain j]
      change ε ≤ p i - m.1 i at hi
      linarith [hleast m.1 m.2 hfix i]
    exact ⟨g m, hpos, fun z hz hzF hfar => hmin (show (⟨z,hz⟩ : X) ∈ S from ⟨hzF, mem_iUnion.2 (hfar p hp hpf)⟩)⟩
  · exact ⟨1, zero_lt_one, fun z hz hzF hfar => (hne ⟨⟨z,hz⟩, hzF, mem_iUnion.2 (hfar p hp hpf)⟩).elim⟩

def oma_block {n : ℕ} (F : State n → State n) (x : State n) (i : Fin n) : State n :=
  fun j => if j.1 = i then F x j else x j

lemma oma_fold {n : ℕ} {F : State n → State n} (hm : MonotoneOn F (box n)) (hf : MapsTo F (box n) (box n))
    {p : State n} (hp : p ∈ box n) (hpf : F p = p) (l : List (Fin n)) {x : State n}
    (hx : x ∈ box n) (hxf : x ≤ F x) (hxp : x ≤ p) :
    let y := l.foldl (oma_block F) x
    y ∈ box n ∧ y ≤ F y ∧ x ≤ y ∧ y ≤ p ∧ (∀ i, i.1 ∈ l → F x i ≤ y i) := by
  induction l generalizing x with
  | nil => exact ⟨hx, hxf, le_rfl, hxp, fun i h => False.elim (List.not_mem_nil h)⟩
  | cons j l ih =>
    let z := oma_block F x j
    have hxz : x ≤ z := by intro i; by_cases h : i.1 = j <;> simp [z, oma_block, h, hxf i]
    have hzF : z ≤ F x := by intro i; by_cases h : i.1 = j <;> simp [z, oma_block, h, hxf i]
    have hz : z ∈ box n := ⟨hx.1.trans hxz, hzF.trans (hf hx).2⟩
    have ⟨hy, hyF, hzy, hyp, hycover⟩ := ih hz (hzF.trans (hm hx hz hxz)) (hzF.trans (by simpa only [hpf] using hm hx hp hxp))
    refine ⟨hy, hyF, hxz.trans hzy, hyp, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with he | he
    · exact (show F x i = z i by simp [z, oma_block, he]).le.trans (hzy i)
    · exact (hm hx hz hxz i).trans (hycover i he)

lemma oma_sweep_compare {n : ℕ} {F : State n → State n} (hm : MonotoneOn F (box n))
    (hf : MapsTo F (box n) (box n)) {p : State n} (hp : p ∈ box n) (hpf : F p = p)
    (hx : ∀ k, F^[k] 0 ∈ box n) :
    ∀ k, let y := (sweep F)^[k] 0
      y ∈ box n ∧ y ≤ F y ∧ F^[k] 0 ≤ y ∧ y ≤ p := by
  intro k
  induction k with
  | zero => exact ⟨oma_zero n, (hf (oma_zero n)).1, le_rfl, hp.1⟩
  | succ k ih =>
    dsimp only at ih ⊢
    simp only [Function.iterate_succ_apply' _ k]
    obtain ⟨hy, hyf, hxy, hyp⟩ := ih
    obtain ⟨hz, hzf, -, hzp, hcover⟩ := oma_fold hm hf hp hpf (List.finRange n) hy hyf hyp
    exact ⟨hz, hzf, fun i => (hm (hx k) hy hxy i).trans (hcover i (List.mem_finRange i.1)), hzp⟩

lemma oma_cert_bound {n : ℕ} {F : State n → State n} {p : State n}
    (hleast : ∀ v ∈ box n, F v = v → p ≤ v)
    (hx : ∀ k, F^[k] 0 ∈ box n) (hm : Monotone (fun k => F^[k] 0))
    {ε κ : ℝ} (hcert : certificate F ε κ) {k : ℕ} (hk : 2*(n:ℝ) < (k:ℝ)*κ) (i : Site n) :
    p i - (F^[k] 0) i < ε := by
  by_contra! h
  let s (t : ℕ) : ℝ := ∑ j : Site n, (F^[t] 0) j
  have hgain (t : ℕ) (ht : t ∈ Finset.range k) : κ ≤ s (t+1) - s t := by
    change κ ≤ (∑ j : Site n, (F^[t+1] 0) j) - (∑ j : Site n, (F^[t] 0) j)
    rw [← Finset.sum_sub_distrib, Function.iterate_succ_apply']
    apply hcert (F^[t] 0) (hx t) (by simpa only [Function.iterate_succ_apply'] using hm (Nat.le_succ t))
    intro v hv hvF
    exact ⟨i, by linarith [hleast v hv hvF i, hm (Finset.mem_range.mp ht).le i]⟩
  have hs := Finset.sum_le_sum hgain
  rw [Finset.sum_range_sub] at hs
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hs₀ : 0 ≤ s 0 := Finset.sum_nonneg fun j _ => (hx 0).1 j
  have hsk : s k ≤ 2*(n:ℝ) := by
    calc
      _ ≤ ∑ _ : Site n, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hx k).2 j
      _ = _ := by simp [Site, Fintype.card_prod, mul_comm]
  linarith

lemma oma_geom {n : ℕ} {F : State n → State n} {p : State n} {q : ℝ}
    (hp : p ∈ box n) (hpf : F p = p) (hx : ∀ k, F^[k] 0 ∈ box n) (hxp : ∀ k, F^[k] 0 ≤ p)
    (hcontract : ∀ x y : State n, x ∈ box n → y ∈ box n → x ≤ y →
      ∀ d : ℝ, (∀ i, y i - x i ≤ d) → ∀ i, F y i - F x i ≤ q*d) :
    ∀ (k : ℕ) i, p i - (F^[k] 0) i ≤ q^k := by
  intro k
  induction k with
  | zero => intro i; simpa using hp.2 i
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply', pow_succ, mul_comm]
    simpa only [hpf] using hcontract (F^[k] 0) p (hx k) hp (hxp k) (q^k) ih i

end OMA.S_mo_120602

open OMA.S_mo_120602 in
theorem OMA.solution : type_of% @OMA.S_mo_120602.main := by
  intro n w θ
  let F := step w θ
  have hm : MonotoneOn F (box n) := by
    intro x hx y hy hxy i
    have hd (j : Site n) : y j - x j ≤ 1 :=
      (sub_le_sub_right (show y j ≤ 1 from hy.2 j) (x j)).trans (sub_le_self 1 (hx.1 j))
    exact sub_nonneg.mp (oma_step_diff w θ hx hy hxy hd i).1
  have hf := oma_step_maps w θ
  have hc := oma_step_cont w θ
  obtain ⟨p, hp, hpf, hleast, hx, hxp, hmono⟩ := oma_parallel hm hf hc
  have hsw := oma_sweep_compare hm hf hp hpf hx
  refine ⟨p, hp, hpf, hleast, fun k => (hsw k).2.2.2, oma_certificate hc hp hpf hleast, ?_, ?_⟩
  · intro ε κ _ _ hcert k hk i
    exact lt_of_le_of_lt (sub_le_sub_left ((hsw k).2.2.1 i) _) (oma_cert_bound hleast hx hmono hcert hk i)
  · intro q hq _ hrow k i
    have hpar := oma_geom (q := q) hp hpf hx hxp (by
      intro x y hx' hy' hxy d hd c
      have hd0 := (sub_nonneg.mpr (hxy c)).trans (hd c)
      exact (oma_step_diff w θ hx' hy' hxy hd c).2.trans (mul_le_mul_of_nonneg_right (hrow c.1) hd0))
    exact (sub_le_sub_left ((hsw k).2.2.1 i) _).trans (hpar k i)