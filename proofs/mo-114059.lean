import OMAStatements.S_mo_114059

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal NNReal
namespace OMA.ConvexTent
abbrev J := Icc (0 : ℝ) 1
abbrev H := Icc (0 : ℝ) (1 / 2)
theorem zeroJ : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
theorem oneJ : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩
theorem zeroH : (0 : ℝ) ∈ H := ⟨le_rfl, by norm_num⟩
theorem halfH : (1 / 2 : ℝ) ∈ H := ⟨by norm_num, le_rfl⟩
theorem subJ {a b x : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hx : x ∈ Icc a b) : x ∈ J :=
  ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
noncomputable def sec (F : ℝ → ℝ) (x y : ℝ) : ℝ := (F y - F x) / (y - x)
theorem sec_swap (F : ℝ → ℝ) (x y : ℝ) : sec F x y = sec F y x := by
  unfold sec
  rw [← neg_sub (F y) (F x), ← neg_sub y x, neg_div_neg_eq]
theorem sec_nonneg {F : ℝ → ℝ} (hm : MonotoneOn F J) {x y : ℝ}
    (hx : x ∈ J) (hy : y ∈ J) (h : x < y) : 0 ≤ sec F x y :=
  div_nonneg (sub_nonneg.mpr (hm hx hy h.le)) (sub_nonneg.mpr h.le)

-- A monotone gauge controlling the oscillation of all secants in every subinterval.
def Control (F V : ℝ → ℝ) : Prop :=
  MonotoneOn V J ∧ ∀ a ∈ J, ∀ b ∈ J, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
    ∀ z ∈ Icc a b, ∀ t ∈ Icc a b, x < y → z < t →
      |sec F x y - sec F z t| ≤ V b - V a

theorem ctrl_add {F G V W : ℝ → ℝ} (hF : Control F V) (hG : Control G W) :
    Control (F + G) (V + W) := by
  refine ⟨hF.1.add hG.1, ?_⟩
  intro a ha b hb x hx y hy z hz t ht hxy hzt
  have E (u v : ℝ) : sec (F+G) u v = sec F u v + sec G u v := by
    unfold sec
    rw [← add_div]
    simp only [Pi.add_apply]
    congr 1
    ring
  rw [E, E, show sec F x y + sec G x y - (sec F z t + sec G z t) =
      (sec F x y - sec F z t) + (sec G x y - sec G z t) by ring]
  have h := abs_add_le (sec F x y - sec F z t) (sec G x y - sec G z t)
  simp only [Pi.add_apply]
  linarith [hF.2 a ha b hb x hx y hy z hz t ht hxy hzt,
    hG.2 a ha b hb x hx y hy z hz t ht hxy hzt]

theorem ctrl_shift {F V : ℝ → ℝ} (h : Control F V) (K : ℝ) : Control (fun x => F x + K) V := by
  refine ⟨h.1, ?_⟩
  have he (a b : ℝ) : sec (fun x => F x + K) a b = sec F a b := by unfold sec; rw [add_sub_add_right_eq_sub]
  simpa only [he] using h.2

theorem ctrl_id : Control id (fun _ => 0) := by
  refine ⟨fun _ _ _ _ _ => le_rfl, ?_⟩
  intro a ha b hb x hx y hy z hz t ht hxy hzt
  simp [sec, sub_ne_zero.mpr hxy.ne', sub_ne_zero.mpr hzt.ne']

structure Branch where
  fn : ℝ → ℝ
  sgn : ℝ
  sign : sgn = 1 ∨ sgn = -1
  mem : MapsTo fn J J
  dir : ∀ x ∈ J, ∀ y ∈ J, x < y → 0 < sgn * (fn y - fn x)
namespace Branch
noncomputable def pull (B : Branch) (F : ℝ → ℝ) (x : ℝ) := B.sgn * F (B.fn x)
noncomputable def identity : Branch := ⟨id, 1, Or.inl rfl, fun _ h => h, by
  intro x hx y hy h
  simpa using sub_pos.mpr h⟩
theorem mono {F : ℝ → ℝ} (B : Branch) (hF : MonotoneOn F J) : MonotoneOn (B.pull F) J := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have h := B.dir x hx y hy hxy
  rcases B.sign with he | he
  · rw [he, one_mul] at h
    simpa [pull, he] using hF (B.mem hx) (B.mem hy) (sub_pos.mp h).le
  · rw [he] at h
    have hb : B.fn y ≤ B.fn x := by linarith
    simpa [pull, he] using hF (B.mem hy) (B.mem hx) hb
noncomputable def comp (A B : Branch) : Branch where
  fn := A.fn ∘ B.fn
  sgn := B.sgn * A.sgn
  sign := by rcases A.sign with ha | ha <;> rcases B.sign with hb | hb <;> simp [ha, hb]
  mem := A.mem.comp B.mem
  dir := by
    intro x hx y hy hxy
    have h := B.dir x hx y hy hxy
    rcases B.sign with hb | hb
    · rw [hb, one_mul, sub_pos] at h
      simpa [hb] using A.dir _ (B.mem hx) _ (B.mem hy) h
    · rw [hb] at h
      have h' : B.fn y < B.fn x := by linarith
      have h'' := A.dir _ (B.mem hy) _ (B.mem hx) h'
      dsimp
      rw [hb]
      linarith
theorem pull_comp (A B : Branch) (F : ℝ → ℝ) : (A.comp B).pull F = B.pull (A.pull F) := by
  funext x
  simp [pull, comp, mul_assoc]
theorem bounds (B : Branch) {a b x : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hx : x ∈ Icc a b) :
    B.fn x ∈ Icc (min (B.fn a) (B.fn b)) (max (B.fn a) (B.fn b)) := by
  have hxJ := subJ ha hb hx
  have h₁ := B.mono (monotone_id.monotoneOn J) ha hxJ hx.1
  have h₂ := B.mono (monotone_id.monotoneOn J) hxJ hb hx.2
  rcases B.sign with he | he
  · simp [pull, he] at h₁ h₂
    rw [min_eq_left (h₁.trans h₂), max_eq_right (h₁.trans h₂)]
    exact ⟨h₁, h₂⟩
  · simp [pull, he] at h₁ h₂
    rw [min_eq_right (h₂.trans h₁), max_eq_left (h₂.trans h₁)]
    exact ⟨h₂, h₁⟩
theorem jump (B : Branch) (F : ℝ → ℝ) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (hab : a < b) : B.pull F b - B.pull F a =
      F (max (B.fn a) (B.fn b)) - F (min (B.fn a) (B.fn b)) := by
  have h := B.dir a ha b hb hab
  rcases B.sign with he | he
  · rw [he, one_mul, sub_pos] at h
    simp [pull, he, max_eq_right h.le, min_eq_left h.le]
  · rw [he] at h
    have h' : B.fn b ≤ B.fn a := by linarith
    simp [pull, he, max_eq_left h', min_eq_right h']
    ring
theorem sec_pull (B : Branch) (F : ℝ → ℝ) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J)
    (hxy : x < y) : sec (B.pull F) x y =
      sec (B.pull id) x y * sec F (B.fn x) (B.fn y) := by
  have hb : B.fn y - B.fn x ≠ 0 := by
    intro h
    simpa [h] using B.dir x hx y hy hxy
  unfold sec pull
  dsimp
  field_simp [hb, sub_ne_zero.mpr hxy.ne']
theorem pos_sec (B : Branch) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) :
    0 < sec (B.pull id) x y := by
  unfold sec pull
  dsimp
  rw [← mul_sub]
  exact div_pos (B.dir x hx y hy hxy) (sub_pos.mpr hxy)
theorem distinct (B : Branch) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) : B.fn x ≠ B.fn y := by
  intro e
  simpa [e] using B.dir x hx y hy hxy
end Branch

def SBound (F : ℝ → ℝ) (c a b : ℝ) := ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → |sec F x y| ≤ c

theorem SBound.symm {F : ℝ → ℝ} {c a b x y : ℝ} (hc : SBound F c a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : x ≠ y) : |sec F x y| ≤ c := by
  rcases h.lt_or_gt with hl | hl
  · exact hc x hx y hy hl
  · rw [sec_swap]; exact hc y hy x hx hl

theorem SBound.localize {F : ℝ → ℝ} {D a b : ℝ} (h : SBound F D 0 1) (ha : a ∈ J) (hb : b ∈ J) :
    SBound F D a b := fun x hx y hy hxy => h x (subJ ha hb hx) y (subJ ha hb hy) hxy

theorem ctrl_comp (B : Branch) {F V W : ℝ → ℝ} {c D : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hF : Control F V) (hB : Control (B.pull id) W) (hbc : SBound (B.pull id) c 0 1)
    (hFD : SBound F D (min (B.fn 0) (B.fn 1)) (max (B.fn 0) (B.fn 1))) :
    Control (B.pull F) (fun x => c * B.pull V x + D * W x) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (B.mono hF.1 hx hy hxy) hc)
      (mul_le_mul_of_nonneg_left (hB.1 hx hy hxy) hD)
  intro a ha b hb x hx y hy z hz t ht hxy hzt
  have xJ := subJ ha hb hx
  have yJ := subJ ha hb hy
  have zJ := subJ ha hb hz
  have tJ := subJ ha hb ht
  have fact : |sec F (B.fn x) (B.fn y) - sec F (B.fn z) (B.fn t)| ≤ B.pull V b - B.pull V a := by
    rw [B.jump V ha hb (hx.1.trans_lt (hxy.trans_le hy.2))]
    have hmin : min (B.fn a) (B.fn b) ∈ J := min_rec' (· ∈ J) (B.mem ha) (B.mem hb)
    have hmax : max (B.fn a) (B.fn b) ∈ J := max_rec' (· ∈ J) (B.mem ha) (B.mem hb)
    have hp := hF.2 _ hmin _ hmax
    have X := B.bounds ha hb hx
    have Y := B.bounds ha hb hy
    have Z := B.bounds ha hb hz
    have T := B.bounds ha hb ht
    rcases (B.distinct xJ yJ hxy).lt_or_gt with h₁ | h₁ <;>
      rcases (B.distinct zJ tJ hzt).lt_or_gt with h₂ | h₂
    · exact hp _ X _ Y _ Z _ T h₁ h₂
    · rw [sec_swap F (B.fn z)]; exact hp _ X _ Y _ T _ Z h₁ h₂
    · rw [sec_swap F (B.fn x)]; exact hp _ Y _ X _ Z _ T h₁ h₂
    · rw [sec_swap F (B.fn x), sec_swap F (B.fn z)]; exact hp _ Y _ X _ T _ Z h₁ h₂
  rw [B.sec_pull F xJ yJ hxy, B.sec_pull F zJ tJ hzt]
  have helper (p q r s : ℝ) : |p * q - r * s| ≤ |p| * |q - s| + |s| * |p - r| := by
    rw [show p * q - r * s = p * (q - s) + s * (p - r) by ring, ← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  have h₁ := mul_le_mul (hbc x xJ y yJ hxy) fact (abs_nonneg _) hc
  have h₂ := mul_le_mul (hFD.symm (B.bounds zeroJ oneJ zJ) (B.bounds zeroJ oneJ tJ)
    (B.distinct zJ tJ hzt)) (hB.2 a ha b hb x hx y hy z hz t ht hxy hzt) (abs_nonneg _) hD
  linarith [helper (sec (B.pull id) x y) (sec F (B.fn x) (B.fn y))
    (sec (B.pull id) z t) (sec F (B.fn z) (B.fn t))]

theorem concaveControl {h : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hm : MonotoneOn h J)
    (hh : ConcaveOn ℝ J h) (hb : SBound h c 0 1) :
    ∃ W, Control h W ∧ W 1 - W 0 ≤ c := by
  let A (a : ℝ) : Set ℝ := {r | r = 0 ∨ ∃ x ∈ Icc a 1, ∃ y ∈ Icc a 1, x < y ∧ r = sec h x y}
  have bound (a : ℝ) (ha : a ∈ J) (r : ℝ) (hr : r ∈ A a) : r ≤ c := by
    rcases hr with rfl | ⟨x,hx,y,hy,hl,rfl⟩
    · exact hc
    · exact (le_abs_self _).trans (hb _ ⟨ha.1.trans hx.1, hx.2⟩ _ ⟨ha.1.trans hy.1, hy.2⟩ hl)
  have upper (a : ℝ) (ha : a ∈ J) : BddAbove (A a) := ⟨c, fun r hr => bound a ha r hr⟩
  have ne (a : ℝ) : (A a).Nonempty := ⟨0, Or.inl rfl⟩
  refine ⟨fun a => -sSup (A a), ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    apply neg_le_neg
    apply csSup_le (ne b)
    intro r hr
    apply le_csSup (upper a ha)
    rcases hr with rfl | ⟨x,hx,y,hy,hl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x,⟨hab.trans hx.1,hx.2⟩,y,⟨hab.trans hy.1,hy.2⟩,hl,rfl⟩
  · intro a ha b hb x hx y hy z hz t ht hxy hzt
    have between (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) :
        sSup (A b) ≤ sec h u v ∧ sec h u v ≤ sSup (A a) := by
      have uj := subJ ha hb hu
      have vj := subJ ha hb hv
      refine ⟨csSup_le (ne b) ?_, le_csSup (upper a ha) (Or.inr ⟨u, ⟨hu.1,uj.2⟩, v, ⟨hv.1,vj.2⟩, huv, rfl⟩)⟩
      intro r hr
      rcases hr with rfl | ⟨p,hp,q,hq,hpq,rfl⟩
      · exact sec_nonneg hm uj vj huv
      · have qj : q ∈ J := ⟨hb.1.trans hq.1,hq.2⟩
        rcases (hv.2.trans hp.1).eq_or_lt with he | hl
        · subst p
          exact hh.slope_anti_adjacent uj qj huv hpq
        · exact (hh.slope_anti_adjacent vj qj hl hpq).trans (hh.slope_anti_adjacent uj ⟨hb.1.trans hp.1,hp.2⟩ huv hl)
    obtain ⟨h₁,h₂⟩ := between x y hx hy hxy
    obtain ⟨h₃,h₄⟩ := between z t hz ht hzt
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h₁ := le_csSup (upper 1 oneJ) (show 0 ∈ A 1 from Or.inl rfl)
    have h₂ := csSup_le (ne 0) (bound 0 zeroJ)
    linarith

structure Full where
  L : Branch
  R : Branch
  ls : L.sgn = 1
  rs : R.sgn = -1
  l0 : L.fn 0 = 0
  r0 : R.fn 0 = 1
  l1 : L.fn 1 = 1 / 2
  r1 : R.fn 1 = 1 / 2
noncomputable def normPull (B : Branch) (F : ℝ → ℝ) (x : ℝ) : ℝ := B.pull F x - B.pull F 0
noncomputable def Full.op (S : Full) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun F := normPull S.L F + normPull S.R F
  map_add' F G := by ext x; simp [normPull, Branch.pull]; ring
  map_smul' r F := by ext x; simp [normPull, Branch.pull]; ring

theorem op_eval (S : Full) (F : ℝ → ℝ) (x : ℝ) : S.op F x =
    F (S.L.fn x) - F 0 + (F 1 - F (S.R.fn x)) := by
  change normPull S.L F x + normPull S.R F x = _
  simp [normPull, Branch.pull, S.ls, S.rs, S.l0, S.r0]
  ring

theorem op_np (S : Full) (B : Branch) (F : ℝ → ℝ) :
    S.op (normPull B F) = normPull (B.comp S.L) F + normPull (B.comp S.R) F := by
  ext x
  change normPull S.L (normPull B F) x + normPull S.R (normPull B F) x = _
  simp [normPull, Branch.pull, Branch.comp]
  ring

theorem splitJump (S : Full) (F : ℝ → ℝ) :
    (S.L.pull F 1 - S.L.pull F 0) + (S.R.pull F 1 - S.R.pull F 0) = F 1 - F 0 := by
  simp [Branch.pull, S.ls, S.rs, S.l0, S.r0, S.l1, S.r1]
  ring

def Good (c : ℝ) (n : ℕ) (B : Branch) :=
  ∃ W : ℝ → ℝ, Control (B.pull id) W ∧ SBound (B.pull id) (c^n) 0 1 ∧ W 1 - W 0 ≤ (n : ℝ) * c^n

theorem good_id (c : ℝ) : Good c 0 Branch.identity := by
  have he : Branch.identity.pull id = id := by funext x; simp [Branch.identity, Branch.pull]
  refine ⟨fun _ => 0, he.symm ▸ ctrl_id, ?_, by simp⟩
  rw [he, pow_zero]
  intro x hx y hy hxy
  simp [sec, sub_ne_zero.mpr hxy.ne']

theorem good_comp {c : ℝ} (hc : 0 ≤ c) {A B : Branch} {n : ℕ}
    (hA : Good c n A) (hB : Good c 1 B) : Good c (n+1) (A.comp B) := by
  obtain ⟨V,hV,hAv,hV'⟩ := hA
  obtain ⟨W,hW,hBw,hW'⟩ := hB
  simp only [pow_one] at hBw
  simp only [Nat.cast_one, one_mul, pow_one] at hW'
  have hp : 0 ≤ c^n := pow_nonneg hc _
  have hmin : min (B.fn 0) (B.fn 1) ∈ J := min_rec' (· ∈ J) (B.mem zeroJ) (B.mem oneJ)
  have hmax : max (B.fn 0) (B.fn 1) ∈ J := max_rec' (· ∈ J) (B.mem zeroJ) (B.mem oneJ)
  refine ⟨fun x => c * B.pull V x + c^n * W x, ?_, ?_, ?_⟩
  · rw [Branch.pull_comp]
    exact ctrl_comp B hc hp hV hW hBw (hAv.localize hmin hmax)
  · intro x hx y hy hxy
    rw [Branch.pull_comp, B.sec_pull _ hx hy hxy, abs_mul, pow_succ, mul_comm (c^n) c]
    exact mul_le_mul (hBw x hx y hy hxy) (hAv.symm (B.mem hx) (B.mem hy) (B.distinct hx hy hxy)) (abs_nonneg _) hc
  · have hb := B.jump V zeroJ oneJ zero_lt_one
    have h₁ := hV.1 zeroJ hmin hmin.1
    have h₂ := hV.1 hmax oneJ hmax.2
    have hh : B.pull V 1 - B.pull V 0 ≤ (n:ℝ) * c^n := by rw [hb]; linarith
    push_cast
    simp only [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hh hc, mul_le_mul_of_nonneg_left hW' hp]

theorem localBound (B : Branch) (F V : ℝ → ℝ) (hF : MonotoneOn F J) (hV : Control F V) :
    let w := B.pull id 1 - B.pull id 0
    SBound F ((B.pull F 1 - B.pull F 0) / w + (B.pull V 1 - B.pull V 0))
      (min (B.fn 0) (B.fn 1)) (max (B.fn 0) (B.fn 1)) := by
  dsimp only
  let a := min (B.fn 0) (B.fn 1)
  let b := max (B.fn 0) (B.fn 1)
  have ha : a ∈ J := min_rec' (· ∈ J) (B.mem zeroJ) (B.mem oneJ)
  have hb : b ∈ J := max_rec' (· ∈ J) (B.mem zeroJ) (B.mem oneJ)
  rw [B.jump F zeroJ oneJ zero_lt_one, B.jump id zeroJ oneJ zero_lt_one, B.jump V zeroJ oneJ zero_lt_one]
  change SBound F (sec F a b + (V b - V a)) a b
  intro x hx y hy hxy
  have hab : a < b := hx.1.trans_lt (hxy.trans_le hy.2)
  have key := (abs_le.mp (hV.2 a ha b hb x hx y hy a ⟨le_rfl,hab.le⟩ b ⟨hab.le,le_rfl⟩ hxy hab)).2
  rw [abs_of_nonneg (sec_nonneg hF (subJ ha hb hx) (subJ ha hb hy) hxy)]
  linarith

theorem leaf {c : ℝ} (hc : 0 ≤ c) (B : Branch) (n : ℕ) (hB : Good c n B) :
    ∃ D ≥ (0 : ℝ), ∀ F V : ℝ → ℝ, MonotoneOn F J → Control F V →
      ∃ U, Control (normPull B F) U ∧
        U 1 - U 0 ≤ ((n : ℝ) + 1) * c ^ n * (B.pull V 1 - B.pull V 0) +
          D * (B.pull F 1 - B.pull F 0) := by
  obtain ⟨W,hW,hBw,hW'⟩ := hB
  let w := B.pull id 1 - B.pull id 0
  have hw : 0 < w := by simpa [w, sec] using B.pos_sec zeroJ oneJ zero_lt_one
  have hp : 0 ≤ c^n := pow_nonneg hc _
  refine ⟨(n:ℝ)*c^n/w, div_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) hw.le, ?_⟩
  intro F V hF hV
  let A := B.pull V 1 - B.pull V 0
  let E := B.pull F 1 - B.pull F 0
  have hA : 0 ≤ A := sub_nonneg.mpr (B.mono hV.1 zeroJ oneJ zero_le_one)
  have hE : 0 ≤ E := sub_nonneg.mpr (B.mono hF zeroJ oneJ zero_le_one)
  have hD : 0 ≤ E/w+A := add_nonneg (div_nonneg hE hw.le) hA
  have h := ctrl_comp B hp hD hV hW hBw (localBound B F V hF hV)
  refine ⟨fun x => c^n * B.pull V x + (E/w+A) * W x, ?_, ?_⟩
  · change Control (fun x => B.pull F x - B.pull F 0) _
    simpa only [sub_eq_add_neg] using ctrl_shift h (- B.pull F 0)
  · change c^n * B.pull V 1 + (E/w+A)*W 1 - (c^n * B.pull V 0 + (E/w+A)*W 0) ≤
        ((n:ℝ)+1)*c^n * A + ((n:ℝ)*c^n/w)*E
    calc
      _ = c^n*A + (E/w+A)*(W 1-W 0) := by dsimp [A]; ring
      _ ≤ c^n*A + (E/w+A)*((n:ℝ)*c^n) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hW' hD)
      _ = _ := by ring

-- The endpoint increments add over the two descendant branches at each split.
theorem oneIterAux (S : Full) (c : ℝ) (hc : 0 ≤ c)
    (hL : Good c 1 S.L) (hR : Good c 1 S.R) (m : ℕ) :
    ∀ (B : Branch) (n : ℕ), Good c n B →
       ∃ D ≥ (0 : ℝ), ∀ F V : ℝ → ℝ, MonotoneOn F J → Control F V →
        ∃ U : ℝ → ℝ, Control ((S.op^[m]) (normPull B F)) U ∧
          U 1 - U 0 ≤ (((n+m : ℕ) : ℝ) + 1) * c ^ (n+m) * (B.pull V 1 - B.pull V 0) +
            D * (B.pull F 1 - B.pull F 0) := by
  induction m with
  | zero => simpa using leaf hc
  | succ m ih =>
    intro B n hB
    obtain ⟨DL, hDL, HL⟩ := ih (B.comp S.L) (n+1) (good_comp hc hB hL)
    obtain ⟨DR, _, HR⟩ := ih (B.comp S.R) (n+1) (good_comp hc hB hR)
    refine ⟨max DL DR, hDL.trans (le_max_left _ _), ?_⟩
    intro F V hF hV
    obtain ⟨UL, hUL, hUl⟩ := HL F V hF hV
    obtain ⟨UR, hUR, hUr⟩ := HR F V hF hV
    have hadd (i : ℕ) (P Q : ℝ → ℝ) : (S.op^[i]) (P+Q) = (S.op^[i]) P + (S.op^[i]) Q := by
      induction i with
      | zero => rfl
      | succ i hi => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', hi, map_add]
    refine ⟨UL + UR, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, op_np, hadd]
      exact ctrl_add hUL hUR
    · rw [show n + (m+1) = n+1+m by omega]
      rw [Branch.pull_comp, Branch.pull_comp] at hUl hUr
      have hhL := mul_le_mul_of_nonneg_right (le_max_left DL DR)
        (sub_nonneg.mpr (S.L.mono (B.mono hF) zeroJ oneJ zero_le_one))
      have hhR := mul_le_mul_of_nonneg_right (le_max_right DL DR)
        (sub_nonneg.mpr (S.R.mono (B.mono hF) zeroJ oneJ zero_le_one))
      have hA (P : ℝ → ℝ) (k : ℝ) :
          k * (S.L.pull P 1 - S.L.pull P 0) + k * (S.R.pull P 1 - S.R.pull P 0) = k * (P 1 - P 0) := by
        rw [← mul_add, splitJump]
      simp only [Pi.add_apply]
      linarith [hA (B.pull F) (max DL DR), hA (B.pull V) ((((n+1+m : ℕ) : ℝ) + 1) * c ^ (n+1+m))]

def CDF (F : ℝ → ℝ) : Prop := MonotoneOn F J ∧ F 0 = 0 ∧ F 1 = 1

theorem cdf_mem {F : ℝ → ℝ} (hF : CDF F) {x : ℝ} (hx : x ∈ J) : F x ∈ J := by
  constructor
  · simpa [hF.2.1] using hF.1 zeroJ hx hx.1
  · simpa [hF.2.2] using hF.1 hx oneJ hx.2

theorem cdf_op (S : Full) {F : ℝ → ℝ} (hF : CDF F) : CDF (S.op F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy h
    change normPull S.L F x + normPull S.R F x ≤ normPull S.L F y + normPull S.R F y
    exact add_le_add (sub_le_sub_right (S.L.mono hF.1 hx hy h) _) (sub_le_sub_right (S.R.mono hF.1 hx hy h) _)
  · simp [op_eval, S.l0, S.r0]
  · simp [op_eval, S.l1, S.r1, hF.2.1, hF.2.2]

theorem iterate_est (S : Full) (c : ℝ) (hc : 0 ≤ c) (hL : Good c 1 S.L) (hR : Good c 1 S.R) (n : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ F V : ℝ → ℝ, CDF F → Control F V →
      ∃ U, Control ((S.op^[n]) F) U ∧ U 1 - U 0 ≤ ((n : ℝ)+1) * c ^ n * (V 1 - V 0) + D := by
  obtain ⟨D,hD,h⟩ := oneIterAux S c hc hL hR n Branch.identity 0 (good_id c)
  refine ⟨D,hD,?_⟩
  intro F V hF hV
  have he : normPull Branch.identity F = F := by
    funext x
    simp [normPull, Branch.identity, Branch.pull, hF.2.1]
  have hh := h F V hF.1 hV
  rw [he] at hh
  simpa [Branch.pull, Branch.identity, hF.2.1, hF.2.2] using hh

theorem pow_small {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) : ∃ n : ℕ, ((n : ℝ) + 1) * c ^ n < 1 := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * c ^ n) atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 : ℕ) * c ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 1 hc hc'
    simpa only [pow_one, add_mul, one_mul, add_zero] using H.add (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc')
  exact (h.eventually (Iio_mem_nhds zero_lt_one)).exists

theorem uniform (S : Full) (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (hu : ∀ n, CDF ((S.op^[n]) id)) (hL : Good c 1 S.L) (hR : Good c 1 S.R) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) x y, x ∈ J → y ∈ J → x ≤ y →
      (S.op^[n]) id y - (S.op^[n]) id x ≤ C * (y-x) := by
  classical
  obtain ⟨m, hm⟩ := pow_small hc hc'
  choose D hD hit using iterate_est S c hc hL hR
  let q := ((m : ℝ) + 1) * c ^ m
  have hm0 : 0 < m := by
    by_contra! h
    have e : m = 0 := by omega
    simp [e] at hm
  let M := (∑ i ∈ Finset.range m, D i) + D m / (1-q)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : 0 < 1-q := sub_pos.mpr hm
  have hp : 0 ≤ ∑ i ∈ Finset.range m, D i := Finset.sum_nonneg (fun i _ => hD i)
  have hM : 0 ≤ M := add_nonneg hp (div_nonneg (hD m) hq'.le)
  have hh : D m ≤ (1-q) * M := by
    dsimp [M]
    rw [mul_add, mul_div_cancel₀ _ hq'.ne']
    exact le_add_of_nonneg_left (mul_nonneg hq'.le hp)
  have bound (n : ℕ) : ∃ V, Control ((S.op^[n]) id) V ∧ V 1 - V 0 ≤ M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < m
      · obtain ⟨U, hU, hU'⟩ := hit n id (fun _ => 0) (hu 0) ctrl_id
        refine ⟨U, hU, le_trans (by simpa using hU') ?_⟩
        exact (Finset.single_le_sum (f := D) (fun i _ => hD i) (Finset.mem_range.mpr hn)).trans
          (le_add_of_nonneg_right (div_nonneg (hD m) hq'.le))
      · let k := n-m
        have hk : k < n := by dsimp [k]; omega
        obtain ⟨V, hV, hV'⟩ := ih k hk
        obtain ⟨U, hU, hU'⟩ := hit m _ _ (hu k) hV
        have he : m+k = n := by dsimp [k]; omega
        rw [← Function.iterate_add_apply, he] at hU
        exact ⟨U, hU, le_trans hU' (by linarith [mul_le_mul_of_nonneg_left hV' hq])⟩
  refine ⟨1+M, by linarith, ?_⟩
  intro n x y hx hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨V, hV, hv⟩ := bound n
  have hi := (abs_le.mp (hV.2 0 zeroJ 1 oneJ x hx y hy 0 zeroJ 1 oneJ hxy zero_lt_one)).2
  have hsec : sec ((S.op^[n]) id) 0 1 = 1 := by simp [sec, (hu n).2.1, (hu n).2.2]
  rw [hsec] at hi
  exact (div_le_iff₀ (sub_pos.mpr hxy)).mp (show sec ((S.op^[n]) id) x y ≤ 1+M by linarith)

theorem coe0 : ((0 : unitInterval) : ℝ) = 0 := rfl
theorem coe1 : ((1 : unitInterval) : ℝ) = 1 := rfl

theorem lim_point (u : ℕ → unitInterval → unitInterval) :
    ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ ∃ F : unitInterval → ℝ,
      ∀ x : unitInterval, Tendsto (fun n => (u n x : ℝ)) l (𝓝 (F x)) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (U.map u) (le_principal_iff.mpr (by simp))
  refine ⟨U, inferInstance, Ultrafilter.of_le _, (fun x => (z x : ℝ)), ?_⟩
  intro x
  exact (continuous_subtype_val.comp (continuous_apply x)).continuousAt.tendsto.comp hz

theorem fix (S : Full) (u : ℕ → ℝ → ℝ) (hu : ∀ n, CDF (u n))
    (hu' : ∀ n, S.op (u n) = u (n+1)) (C : ℝ) (hc : 0 ≤ C)
    (hC : ∀ n x y, x ∈ J → y ∈ J → x ≤ y → u n y - u n x ≤ C * (y-x)) :
    ∃ F : unitInterval → ℝ, Monotone F ∧ F 0 = 0 ∧ F 1 = 1 ∧
      Monotone (fun x : unitInterval => C * x.val - F x) ∧
      Continuous F ∧ ∀ x : unitInterval,
      F ⟨S.L.fn x, S.L.mem x.2⟩ + 1 - F ⟨S.R.fn x, S.R.mem x.2⟩ = F x := by
  let A (n : ℕ) : ℝ → ℝ := ((n+1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n+1), u i
  have heval (n : ℕ) (x : ℝ) : A n x = ((n+1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n+1), u i x := by simp [A]
  have hp (n : ℕ) : (0:ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have hsum (n : ℕ) (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (h : x ≤ y) :
      0 ≤ A n y - A n x ∧ A n y - A n x ≤ C * (y-x) := by
    rw [heval, heval, ← mul_sub, ← Finset.sum_sub_distrib]
    refine ⟨mul_nonneg (inv_nonneg.mpr (hp n).le) (Finset.sum_nonneg (fun i _ => sub_nonneg.mpr ((hu i).1 hx hy h))), ?_⟩
    calc
      _ ≤ ((n+1 : ℕ) : ℝ)⁻¹ * (∑ _i ∈ Finset.range (n+1), C * (y-x)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hC i x y hx hy h)) (inv_nonneg.mpr (hp n).le)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hp n).ne', one_mul]
  have hA (n : ℕ) : CDF (A n) := by
    refine ⟨fun x hx y hy h => sub_nonneg.mp (hsum n x y hx hy h).1, ?_, ?_⟩
    · simp [heval, fun i => (hu i).2.1]
    · simpa only [heval, fun i => (hu i).2.2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using inv_mul_cancel₀ (hp n).ne'
  obtain ⟨l, hl, hle, F, hF⟩ := lim_point (fun n x => ⟨A n x, cdf_mem (hA n) x.2⟩)
  let : l.NeBot := hl
  have ht (x : unitInterval) : Tendsto (fun n => A n x) l (𝓝 (F x)) := hF x
  have f0 : F 0 = 0 := by
    have h := ht 0
    simp only [coe0, fun n => (hA n).2.1] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have f1 : F 1 = 1 := by
    have h := ht 1
    simp only [coe1, fun n => (hA n).2.2] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have bounds (x y : unitInterval) (h : x ≤ y) : 0 ≤ F y - F x ∧ F y - F x ≤ C * (y.val-x.val) := by
    have ht' := (ht y).sub (ht x)
    exact ⟨ge_of_tendsto' ht' (fun n => (hsum n x y x.2 y.2 h).1), le_of_tendsto' ht' (fun n => (hsum n x y x.2 y.2 h).2)⟩
  refine ⟨F, fun x y h => sub_nonneg.mp (bounds x y h).1, f0, f1, ?_, ?_, ?_⟩
  · intro x y h
    linarith [(bounds x y h).2]
  · let K : ℝ≥0 := ⟨C, hc⟩
    have hLip : LipschitzWith K F := by
      apply LipschitzWith.of_dist_le_mul
      have aux (x y : unitInterval) (h : x ≤ y) : dist (F x) (F y) ≤ C * dist x y := by
        rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos, abs_of_nonpos]
        · linarith [(bounds x y h).2]
        · exact sub_nonpos.mpr h
        · linarith [(bounds x y h).1]
      intro x y
      rcases le_total x y with h | h
      · exact aux x y h
      · rw [dist_comm (F x), dist_comm x]; exact aux y x h
    exact hLip.continuous
  · intro x
    have hdiff (n : ℕ) : S.op (A n) x - A n x = ((n+1 : ℕ) : ℝ)⁻¹ * (u (n+1) x - u 0 x) := by
      simp only [A, map_smul, map_sum, hu', Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1
      induction n with
      | zero => simp
      | succ n hi => rw [Finset.sum_range_succ, hi]; ring
    have hz : Tendsto (fun n => S.op (A n) x - A n x) l (𝓝 0) := by
      have hi : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹) l (𝓝 0) := by
        apply Tendsto.mono_left _ hle
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      apply squeeze_zero_norm' (f := fun n => S.op (A n) x - A n x) _ hi
      apply Eventually.of_forall
      intro n
      rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hp n).le)]
      apply mul_le_of_le_one_right (inv_nonneg.mpr (hp n).le)
      have h₁ := cdf_mem (hu (n+1)) x.2
      have h₂ := cdf_mem (hu 0) x.2
      exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
    have ht' := (((ht ⟨S.L.fn x, S.L.mem x.2⟩).sub (ht 0)).add
      ((ht 1).sub (ht ⟨S.R.fn x, S.R.mem x.2⟩))).sub (ht x)
    have he : F ⟨S.L.fn x, S.L.mem x.2⟩ - F 0 + (F 1 - F ⟨S.R.fn x, S.R.mem x.2⟩) - F x = 0 :=
      tendsto_nhds_unique (by simpa only [op_eval, coe0, coe1] using ht') hz
    linarith

theorem lower {g : ℝ → ℝ} {d : ℝ} (hg : ConvexOn ℝ H g)
    (hd : HasDerivWithinAt g d J 0) {a b : ℝ} (ha : a ∈ H) (hb : b ∈ H)
    (hab : a < b) : d ≤ (g b - g a) / (b - a) := by
  have hle : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin 0 (J \ {0}) := by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx hy
    exact ⟨⟨hx.le, hy.le⟩, by simpa using hx.ne'⟩
  have hr : HasDerivWithinAt g d (Ioi 0) 0 :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mpr
      ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left hle)
  have cv (x : ℝ) (hx : x ∈ H) (hxp : 0 < x) : d ≤ (g x - g 0) / (x - 0) := by
    simpa [slope, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hg.le_slope_of_hasDerivWithinAt_Ioi zeroH hx hxp hr
  rcases ha.1.eq_or_lt with rfl | hp
  · exact cv b hb hab
  · exact (cv a ha hp).trans (hg.slope_mono_adjacent zeroH hb hp hab)

theorem inverse {g : ℝ → ℝ} {d : ℝ} (hd : 1 < d) (hg : Continuous g)
    (hm : StrictMonoOn g H) (h0 : g 0 = 0) (h1 : g (1 / 2) = 1)
    (hc : ConvexOn ℝ H g) (hder : HasDerivWithinAt g d J 0) :
    ∃ h : ℝ → ℝ, MapsTo h J H ∧ (∀ x ∈ J, g (h x) = x) ∧
      h 0 = 0 ∧ h 1 = 1 / 2 ∧ StrictMonoOn h J ∧ ConcaveOn ℝ J h ∧
      (∀ a ∈ J, ∀ b ∈ J, a < b → h b - h a ≤ d⁻¹ * (b - a)) := by
  classical
  have hsur : ∀ x : ℝ, ∃ y : ℝ, x ∈ J → y ∈ H ∧ g y = x := by
    intro x
    by_cases hx : x ∈ J
    · have hi := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) hg.continuousOn
      rw [h0, h1] at hi
      obtain ⟨y, hy, he⟩ := hi hx
      exact ⟨y, fun _ => ⟨hy, he⟩⟩
    · exact ⟨0, fun hh => (hx hh).elim⟩
  choose h hh using hsur
  have hm' : MapsTo h J H := fun x hx => (hh x hx).1
  have hg' : ∀ x ∈ J, g (h x) = x := fun x hx => (hh x hx).2
  have hinj : InjOn g H := hm.injOn
  have hh0 : h 0 = 0 := hinj (hm' zeroJ) zeroH ((hg' 0 zeroJ).trans h0.symm)
  have hh1 : h 1 = 1 / 2 := hinj (hm' oneJ) halfH ((hg' 1 oneJ).trans h1.symm)
  have hhmono : StrictMonoOn h J := by
    intro a ha b hb hab
    by_contra! hba
    have hle := hm.monotoneOn (hm' hb) (hm' ha) hba
    rw [hg' b hb, hg' a ha] at hle
    exact (not_le_of_gt hab) hle
  refine ⟨h, hm', hg', hh0, hh1, hhmono, ⟨convex_Icc .., ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hxy := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
    have hmem := hc.1 (hm' hx) (hm' hy) ha hb hab
    have hi := hc.2 (hm' hx) (hm' hy) ha hb hab
    rw [hg' x hx, hg' y hy, ← hg' _ hxy] at hi
    by_contra! hlt
    exact (not_lt_of_ge hi) (hm (hm' hxy) hmem hlt)
  · intro a ha b hb hab
    have hp := sub_pos.mpr (hhmono ha hb hab)
    have hi := lower hc hder (hm' ha) (hm' hb) (hhmono ha hb hab)
    rw [hg' a ha, hg' b hb, le_div_iff₀ hp] at hi
    rw [← div_eq_inv_mul, le_div_iff₀ (by linarith : 0 < d)]
    linarith

theorem zero_leU (x : unitInterval) : (0 : unitInterval) ≤ x := x.2.1
theorem le_oneU (x : unitInterval) : x ≤ (1 : unitInterval) := x.2.2
noncomputable def st (F : unitInterval → ℝ) (hF : Monotone F) (hC : Continuous F) :
    StieltjesFunction unitInterval := ⟨F, hF, fun _ => hC.continuousAt.continuousWithinAt⟩

theorem st_Iic (F : unitInterval → ℝ) (hF : Monotone F) (hC : Continuous F)
    (x : unitInterval) : (st F hF hC).measure (Iic x) = ENNReal.ofReal (F x - F 0) := by
  have ht : Tendsto (st F hF hC : unitInterval → ℝ) atBot (𝓝 (F 0)) := by
    rw [atBot_eq_pure_of_isBot zero_leU, tendsto_pure_left]
    intro s hs
    exact mem_of_mem_nhds hs
  exact StieltjesFunction.measure_Iic _ ht x

theorem dom (F : unitInterval → ℝ) (hF : Monotone F) (hC : Continuous F)
    (C : ℝ) (hG : Monotone fun x : unitInterval => C * x.val - F x) (hC0 : 0 ≤ C) :
    (st F hF hC).measure ≪ volume := by
  let G := fun x : unitInterval => C * x.val - F x
  have hGC : Continuous G := (continuous_const.mul continuous_subtype_val).sub hC
  have he : (st F hF hC).measure + (st G hG hGC).measure = ENNReal.ofReal C • volume := by
    apply Measure.ext_of_Iic
    intro x
    rw [Measure.add_apply, Measure.smul_apply, st_Iic, st_Iic, unitInterval.volume_Iic,
      smul_eq_mul, ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (sub_nonneg.mpr (hF (zero_leU x)))
        (sub_nonneg.mpr (hG (zero_leU x)))]
    congr 1
    change F x - F 0 + (C * x.val - F x - (C * 0 - F 0)) = C * x.val
    ring
  intro s hs
  have h := congrArg (fun μ : Measure unitInterval => μ s) he
  simp only [Measure.add_apply, Measure.smul_apply, hs, smul_zero] at h
  exact le_antisymm ((le_add_of_nonneg_right (show 0 ≤ (st G hG hGC).measure s from bot_le)).trans_eq h) bot_le

theorem finalMeasure (f : unitInterval → unitInterval) (hf : Continuous f)
    (L R : unitInterval → unitInterval) (F : unitInterval → ℝ) (hF : Monotone F)
    (f0 : F 0 = 0) (f1 : F 1 = 1) (C : ℝ) (hC0 : 0 ≤ C)
    (hG : Monotone fun x : unitInterval => C * x.val - F x) (hC : Continuous F)
    (eq : ∀ x, F (L x) + 1 - F (R x) = F x)
    (pre : ∀ x, f ⁻¹' Iic x = Iic (L x) ∪ Ici (R x))
    (dis : ∀ x < (1:unitInterval), L x < R x) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧ μ ≪ volume ∧ MeasurePreserving f μ μ := by
  let μ := (st F hF hC).measure
  have hac : μ ≪ volume := dom F hF hC C hG hC0
  have ic (x : unitInterval) : μ (Iic x) = ENNReal.ofReal (F x) := by
    rw [show μ = (st F hF hC).measure from rfl, st_Iic, f0, sub_zero]
  have univIic : Iic (1 : unitInterval) = univ := Set.eq_univ_of_forall le_oneU
  have hu : μ univ = 1 := by rw [← univIic, ic, f1, ENNReal.ofReal_one]
  let : IsProbabilityMeasure μ := ⟨hu⟩
  let : NullSingletonClass μ := ⟨fun x => hac (measure_singleton x)⟩
  have ci (x : unitInterval) : μ (Ici x) = ENNReal.ofReal (1 - F x) := by
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), hu,
      measure_congr (Iio_ae_eq_Iic (μ := μ) (a := x)), ic,
      ENNReal.ofReal_sub 1 (by simpa [f0] using hF (zero_leU x)), ENNReal.ofReal_one]
  refine ⟨μ, inferInstance, hac, ⟨hf.measurable, ?_⟩⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hf.measurable measurableSet_Iic]
  rcases (le_oneU x).eq_or_lt with rfl | hx
  · simp [univIic]
  · rw [pre, measure_union _ measurableSet_Ici, ic, ci, ic,
      ← ENNReal.ofReal_add (by simpa [f0] using hF (zero_leU (L x)))
        (sub_nonneg.mpr (by simpa [f1] using hF (le_oneU (R x))))]
    · congr 1
      linarith [eq x]
    · exact Set.disjoint_left.mpr fun y hy hy' => (not_le_of_gt (dis x hx)) (hy'.trans hy)

theorem fibers (f : unitInterval → unitInterval) (h : ℝ → ℝ)
    (hm : StrictMonoOn (fun x => (f (projIcc (0 : ℝ) 1 zero_le_one x) : ℝ)) H)
    (hs : ∀ x, f x = f (unitInterval.symm x)) (hh : MapsTo h J H)
    (hr : ∀ x ∈ J, (f (projIcc (0 : ℝ) 1 zero_le_one (h x)) : ℝ) = x)
    (L R : unitInterval → unitInterval) (hL : ∀ x, (L x).val = h x)
    (hR : ∀ x, (R x).val = 1 - h x) (x : unitInterval) :
    f ⁻¹' Iic x = Iic (L x) ∪ Ici (R x) := by
  let g := fun z => (f (projIcc (0 : ℝ) 1 zero_le_one z) : ℝ)
  have key (y : ℝ) (hy : y ∈ H) : g y ≤ (x : ℝ) ↔ y ≤ h x := by
    have he := hm.le_iff_le hy (hh x.2)
    rw [hr x x.2] at he
    exact he
  ext y
  change (f y).val ≤ x.val ↔ y.val ≤ (L x).val ∨ (R x).val ≤ y.val
  rw [hL, hR]
  have hy : g y = (f y).val := by
    change (f (projIcc 0 1 zero_le_one y.val)).val = _
    rw [projIcc_of_mem _ y.2]
  have hy' : g (1 - y.val) = (f y).val := by
    have E : (unitInterval.symm y).val = 1 - y.val := rfl
    rw [← E]
    change (f (projIcc 0 1 zero_le_one (unitInterval.symm y).val)).val = _
    rw [projIcc_of_mem _ (unitInterval.symm y).2, ← hs y]
  have hx := (hh x.2).2
  by_cases hyL : y.val ≤ 1 / 2
  · rw [← hy, key _ ⟨y.2.1, hyL⟩]
    constructor
    · exact Or.inl
    · rintro (hl | hr')
      · exact hl
      · linarith
  · rw [← hy', key _ ⟨by linarith [y.2.2], by linarith⟩]
    constructor
    · intro e; right; linarith
    · rintro (hl | hr')
      · exfalso; exact hyL (hl.trans hx)
      · linarith

noncomputable def makeFull (h : ℝ → ℝ) (hh : MapsTo h J H) (h0 : h 0 = 0)
    (h1 : h 1 = 1/2) (hm : StrictMonoOn h J) : Full where
  L := ⟨h, 1, Or.inl rfl, fun _ hx => ⟨(hh hx).1, by linarith [(hh hx).2]⟩, by
    intro x hx y hy hxy
    simpa using sub_pos.mpr (hm hx hy hxy)⟩
  R := ⟨fun x => 1-h x, -1, Or.inr rfl, fun _ hx => ⟨by linarith [(hh hx).2], by linarith [(hh hx).1]⟩, by
    intro x hx y hy hxy
    linarith [hm hx hy hxy]⟩
  ls := rfl
  rs := rfl
  l0 := h0
  r0 := by dsimp; rw [h0, sub_zero]
  l1 := h1
  r1 := by dsimp; rw [h1]; norm_num

end OMA.ConvexTent

open OMA.ConvexTent

theorem OMA.solution : type_of% @OMA.S_mo_114059.main := by
  intro f g hm h0 h1 hs hd hc _ _ _ hf
  obtain ⟨d, hd, hder⟩ := hd
  have hg : Continuous g := continuous_subtype_val.comp (hf.comp continuous_projIcc)
  obtain ⟨h, hh, hr, hz, ho, hmono, hconc, hLip⟩ := inverse hd hg hm h0 h1 hc hder
  let S := makeFull h hh hz ho hmono
  let c := d⁻¹
  have hcp : 0 ≤ c := inv_nonneg.mpr (by linarith)
  have hcl : c < 1 := inv_lt_one_of_one_lt₀ hd
  have hb : SBound h c 0 1 := by
    intro x hx y hy hxy
    rw [abs_of_nonneg (sec_nonneg hmono.monotoneOn hx hy hxy)]
    exact (div_le_iff₀ (sub_pos.mpr hxy)).mpr (hLip x hx y hy hxy)
  obtain ⟨W,hW,hW'⟩ := concaveControl hcp hmono.monotoneOn hconc hb
  have hL : S.L.pull id = h := by funext x; simp [S, makeFull, Branch.pull]
  have hR : S.R.pull id = fun x => h x + (-1) := by funext x; simp [S, makeFull, Branch.pull]; ring
  have goodL : Good c 1 S.L := by
    refine ⟨W, ?_, ?_, by simpa using hW'⟩
    · rwa [hL]
    · simpa [hL] using hb
  have goodR : Good c 1 S.R := by
    refine ⟨W, ?_, ?_, by simpa using hW'⟩
    · rw [hR]; exact ctrl_shift hW (-1)
    · rw [hR, pow_one]
      intro x hx y hy hxy
      unfold sec
      rw [add_sub_add_right_eq_sub]
      exact hb x hx y hy hxy
  have hu (n : ℕ) : CDF ((S.op^[n]) id) := by
    induction n with
    | zero => exact ⟨monotone_id.monotoneOn J, rfl, rfl⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact cdf_op S ih
  obtain ⟨C,hC,hun⟩ := uniform S c hcp hcl hu goodL goodR
  obtain ⟨F,hF,fz,fo,hG,hFC,he⟩ := fix S _ hu (fun n => (Function.iterate_succ_apply' _ _ _).symm) C hC hun
  let L (x : unitInterval) : unitInterval := ⟨S.L.fn x, S.L.mem x.2⟩
  let R (x : unitInterval) : unitInterval := ⟨S.R.fn x, S.R.mem x.2⟩
  refine finalMeasure f hf L R F hF fz fo C hC hG hFC he (fibers f h hm hs hh hr L R (fun _ => rfl) (fun _ => rfl)) ?_
  intro x hx
  change h x.val < 1 - h x.val
  have hlt := hmono x.2 oneJ (show x.val < 1 from hx)
  linarith
