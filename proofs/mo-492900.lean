import OMAStatements.S_mo_492900

open OMA.S_mo_492900 Set Filter
open scoped Topology NNReal UniformConvergence
namespace FoldWindow
abbrev P := PosReal
abbrev win (F : ℝ → ℝ) (x : P) := {i : P × P | F x ≤ F i.1 - F i.2}
abbrev cost (f : P → ℝ) (i : P × P) := max 0 (max (f i.1 - i.1.val) (i.2.val - f i.2))
abbrev costs (F : ℝ → ℝ) (f : P → ℝ) (x : P) := cost f '' win F x
lemma qle {F f x i} (hi : i ∈ win F x) : sInf (costs F f x) ≤ cost f i :=
  csInf_le ⟨0,by rintro _ ⟨j,_,rfl⟩; exact le_max_left ..⟩ ⟨i,hi,rfl⟩
lemma leq {F f x c} (h : (win F x).Nonempty) (H : ∀ i ∈ win F x, c ≤ cost f i) : c ≤ sInf (costs F f x) :=
  le_csInf (h.image _) (by rintro _ ⟨i,hi,rfl⟩; exact H i hi)
lemma qcmp {F f g x c} (h : (win F x).Nonempty) (hc : 0 ≤ c) (hh : ∀ x, |f x - g x| ≤ c) :
    sInf (costs F f x) ≤ sInf (costs F g x) + c := by
  rw [← sub_le_iff_le_add]
  apply leq h
  intro i hi
  apply sub_le_iff_le_add.mpr
  apply (qle hi).trans
  have ha := (abs_le.mp (hh i.1)).2
  have hb := (abs_le.mp (hh i.2)).1
  dsimp only [cost]
  rw [← max_add_add_right, ← max_add_add_right]
  exact max_le_max (by linarith) (max_le_max (by linarith) (by linarith))
def Barrier (F : ℝ → ℝ) (W : P → ℝ) :=
  (∀ x, 0 ≤ W x) ∧ ∀ x, ∃ i ∈ win F x, W i.1 - i.1.val ≤ W x ∧ i.2.val ≤ W x
lemma minD (c a b : ℝ) : dist (min c a) (min c b) ≤ dist a b := by
  rw [Real.dist_eq,Real.dist_eq,abs_le]; simp only [min_def]; split_ifs <;> constructor <;> linarith [le_abs_self (a-b),neg_abs_le (a-b)]
lemma approx {F : ℝ → ℝ} (ha : Antitone F) {W : P → ℝ} (hb : Barrier F W)
    (B : ℝ) (hB : 0 ≤ B) (k : ℝ≥0) (hk : k < 1) : ∃ g : P → ℝ,
    Antitone g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ W x) ∧ ∀ x, g x = min B ((k:ℝ)*sInf (costs F g x)) := by
  classical
  have wn (x : P) : (win F x).Nonempty := let ⟨i,h,_⟩ := hb.2 x; ⟨i,h⟩
  let E := P →ᵤ Icc 0 B
  let ev (f : E) (x : P) := min (W x) (UniformFun.toFun f x).val
  have ev0 (f : E) (x : P) : 0 ≤ ev f x := le_min (hb.1 x) (UniformFun.toFun f x).property.1
  have q0 (f : P → ℝ) (x : P) : 0 ≤ sInf (costs F f x) := leq (wn x) fun _ _ => le_max_left ..
  let T : E → E := fun f => UniformFun.ofFun fun x => ⟨min B ((k:ℝ)*sInf (costs F (ev f) x)),
    le_min hB (mul_nonneg k.coe_nonneg (q0 _ x)),min_le_left _ _⟩
  have cmp (f g : E) (x : P) : sInf (costs F (ev f) x) ≤ sInf (costs F (ev g) x) + dist f g := by
    apply qcmp (wn x) dist_nonneg
    intro a
    have hd := (UniformFun.dist_le dist_nonneg).mp (le_refl (dist f g)) a
    exact (minD ..).trans hd
  have hc : ContractingWith k T := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    apply (UniformFun.dist_le (mul_nonneg k.coe_nonneg dist_nonneg)).mpr
    intro x
    change dist (min B _) (min B _) ≤ _
    apply (minD B _ _).trans
    rw [Real.dist_eq,← mul_sub,abs_mul]
    exact mul_le_mul (le_of_eq (abs_of_nonneg k.coe_nonneg)) (abs_le.mpr ⟨by linarith [cmp g f x, dist_comm g f],by linarith [cmp f g x]⟩) (abs_nonneg _) k.coe_nonneg
  letI : Nonempty E := ⟨UniformFun.ofFun (fun _ => ⟨0,le_rfl,hB⟩)⟩
  let f := hc.fixedPoint T
  have he (x : P) : (UniformFun.toFun f x).val = min B ((k:ℝ)*sInf (costs F (ev f) x)) :=
    congrArg (fun t : E => (UniformFun.toFun t x).val) (hc.fixedPoint_isFixedPt.eq.symm)
  have eqn (x : P) : ev f x = min B ((k:ℝ)*sInf (costs F (ev f) x)) := by
    obtain ⟨i,hi,h1,h2⟩ := hb.2 x
    have hq : sInf (costs F (ev f) x) ≤ W x := (qle hi).trans (max_le (hb.1 x) (max_le
      ((sub_le_sub_right (min_le_left ..) _).trans h1) (by linarith [ev0 f i.2])))
    dsimp only [ev]
    rw [he,min_eq_right]
    exact (min_le_right ..).trans ((mul_le_of_le_one_left (q0 _ _) (show (k:ℝ) ≤ 1 by exact_mod_cast hk.le)).trans hq)
  refine ⟨ev f,?_,fun x => ⟨ev0 _ _,min_le_left ..⟩,eqn⟩
  intro x y h
  rw [eqn x,eqn y]
  apply min_le_min le_rfl
  apply mul_le_mul_of_nonneg_left _ k.coe_nonneg
  exact leq (wn x) fun i hi => qle ((ha (show (x:ℝ) ≤ y from h)).trans hi)

structure Bounds (F : ℝ → ℝ) (g : P → ℝ) : Prop where
  anti : Antitone g
  pos : ∀ x, 0 ≤ g x
  upper : ∀ (x a b : P), F x ≤ F a - F b → g x ≤ cost g (a,b)
  lower : ∀ (x a b : P), F a - F b < F x → min (g a - a.val) (b.val - g b) ≤ g x
  edge : ∀ (x b : P), F 0 - F b < F x → b.val - g b ≤ g x
lemma limitWin {F W} (ha : Antitone F) (hb : Barrier F W) : ∃ g, Bounds F g := by
  classical
  let k (n : ℕ) : ℝ≥0 := ⟨1-1/(n+1:ℝ),sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩
  have hk (n : ℕ) : k n < 1 := by change 1-1/(n+1:ℝ) < 1; linarith [show (0:ℝ) < 1/(n+1) by positivity]
  choose u hm hu he using fun n : ℕ => approx ha hb n (Nat.cast_nonneg _) (k n) (hk n)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have htop : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have lim (x : P) : ∃ v ∈ Icc 0 (W x), Tendsto (fun n => u n x) (U : Filter ℕ) (𝓝 v) := by
    apply isCompact_Icc.ultrafilter_le_nhds' (U.map (fun n => u n x))
    change ∀ᶠ n in (U : Filter ℕ), u n x ∈ Icc 0 (W x)
    exact Eventually.of_forall fun n => hu n x
  choose g hg hg' using lim
  have k1 : Tendsto (fun n => (k n : ℝ)) (U : Filter ℕ) (𝓝 1) := by
    change Tendsto (fun n : ℕ => 1-1/(n+1:ℝ)) _ _
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact (by simpa using h : Tendsto _ atTop (𝓝 (1:ℝ))).mono_left htop
  have wn (x : P) : (win F x).Nonempty := let ⟨i,h,_⟩ := hb.2 x; ⟨i,h⟩
  have unc (x : P) : ∀ᶠ n in (U : Filter ℕ), u n x = (k n:ℝ)*sInf (costs F (u n) x) := by
    filter_upwards [htop (tendsto_natCast_atTop_atTop.eventually_gt_atTop (W x))] with n hn
    have := (hu n x).2
    rw [he n x] at this
    rw [he n x,min_eq_right]
    exact le_of_not_gt (fun h => by rw [min_eq_left h.le] at this; linarith)
  have pass (x : P) (A : ℕ → ℝ) (a : ℝ) (hA : Tendsto A (U : Filter ℕ) (𝓝 a))
      (H : ∀ n, A n ≤ sInf (costs F (u n) x)) : a ≤ g x := by
    have hlim := k1.mul hA
    rw [one_mul] at hlim
    apply le_of_tendsto_of_tendsto hlim (hg' x)
    filter_upwards [unc x] with n hn
    exact hn ▸ mul_le_mul_of_nonneg_left (H n) (k n).coe_nonneg
  refine ⟨g,fun {x y} h => le_of_tendsto_of_tendsto' (hg' y) (hg' x) (fun n => hm n h),fun x => (hg x).1,?_,?_,?_⟩
  · intro x a b hab
    have hlim : Tendsto (fun n => (k n:ℝ) * cost (u n) (a,b)) (U : Filter ℕ) (𝓝 (1 * cost g (a,b))) := k1.mul (tendsto_const_nhds.max (((hg' a).sub tendsto_const_nhds).max (tendsto_const_nhds.sub (hg' b))))
    apply le_of_tendsto_of_tendsto (hg' x) (by simpa only [one_mul] using hlim)
    filter_upwards [unc x] with n hn
    exact hn ▸ mul_le_mul_of_nonneg_left (qle (F := F) (i := (a,b)) hab) (k n).coe_nonneg
  · intro x a b hab
    apply pass x _ _ (((hg' a).sub tendsto_const_nhds).min (tendsto_const_nhds.sub (hg' b)))
    intro n
    apply leq (wn x)
    intro ⟨c,d⟩ hi
    change F x ≤ F c - F d at hi
    by_cases h : c ≤ a
    · exact (min_le_left ..).trans ((sub_le_sub (hm n h) (show c.val ≤ a.val from h)).trans ((le_max_left ..).trans (le_max_right ..)))
    · have hd : b ≤ d := le_of_not_gt (fun h' => by linarith [ha (show a.val ≤ c.val from (le_of_not_ge h)),ha (show d.val ≤ b.val from h'.le)])
      exact (min_le_right ..).trans ((sub_le_sub (show b.val ≤ d.val from hd) (hm n hd)).trans ((le_max_right ..).trans (le_max_right ..)))
  · intro x b hab
    apply pass x _ _ (tendsto_const_nhds.sub (hg' b))
    intro n
    apply leq (wn x)
    intro ⟨c,d⟩ hi
    change F x ≤ F c - F d at hi
    have hd : b ≤ d := le_of_not_gt (fun h' => by linarith [ha c.property.le,ha (show d.val ≤ b.val from h'.le)])
    exact (sub_le_sub (show b.val ≤ d.val from hd) (hm n hd)).trans ((le_max_right ..).trans (le_max_right ..))

lemma mkBarrier {F : ℝ → ℝ} (ha : Antitone F) (hpos : ∀ x, 0 < F x)
    {c : ℝ} (hs : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → c * (b-a) ≤ F a - F b)
    {A : ℝ} (hA : 1 ≤ A) (ht : ∀ b ≥ A, b^3 * F b ≤ c/4) : ∃ W, Barrier F W := by
  let W (x : P) := A + 1 / min x.val 1
  have hU (x : P) : 0 < min x.val 1 := lt_min x.property one_pos
  have hW (x : P) : 0 < W x := by dsimp [W]; linarith [one_div_pos.mpr (hU x)]
  refine ⟨W,fun x => (hW x).le,?_⟩
  intro x
  let u := min x.val 1
  have hu : 0 < u := hU x
  have hu1 : u ≤ 1 := min_le_right ..
  let a := u - u^3/4
  have hpow : u^3 ≤ u := by nlinarith [mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hu1)) (by linarith : 0 ≤ 1+u)]
  have ha2 : u/2 ≤ a := by dsimp [a]; linarith
  have ha0 : 0 < a := by linarith
  have hau : a ≤ u := by dsimp [a]; linarith [pow_pos hu 3]
  let b := W x
  have hb : A ≤ b := le_add_of_nonneg_right (one_div_pos.mpr hu).le
  refine ⟨(⟨a,ha0⟩,⟨b,hW x⟩),?_,?_,le_rfl⟩
  · have hbu : 1 ≤ b*u := by dsimp only [b,W,u]; rw [add_mul,one_div_mul_cancel (hU x).ne']; nlinarith [mul_nonneg (by linarith : 0 ≤ A) hu.le]
    have hb3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hbu 3
    simp only [one_pow,mul_pow] at hb3
    have h1 := mul_le_mul_of_nonneg_right (ht b hb) (pow_pos hu 3).le
    have h2 := mul_le_mul_of_nonneg_right hb3 (hpos b).le
    have h3 := hs ha0.le hau hu1
    have h4 := ha (show u ≤ x.val from min_le_left ..)
    change F x.val ≤ F a - F b
    dsimp only [a] at h3
    nlinarith
  · change A + 1 / min a 1 - a ≤ A + 1 / u
    rw [min_eq_left (hau.trans hu1)]
    have hsq := mul_le_mul ha2 ha2 (by linarith) ha0.le
    have hm := mul_le_mul_of_nonneg_right hsq hu.le
    field_simp [ha0.ne',hu.ne']
    dsimp only [a] at *
    nlinarith

structure Pick (g : P → ℝ) (p : ℝ → ℝ) : Prop where
  pos : ∀ r, 0 < p r
  lo : ∀ r (x : P), x.val < p r → p r - r ≤ g x
  hi : ∀ r (x : P), p r < x.val → g x ≤ p r - r
lemma tick {s : ℝ → Prop} {d : ℝ} (hd : 0<d) (h : ∀ᶠ e in 𝓝[>] (0:ℝ), s e) : ∃ e, 0 < e ∧ e < d ∧ s e := by
  have ep : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  exact (ep.and (((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds).and h)).exists
lemma getPick {F g} (hF : Continuous F) (hpos : ∀ x, 0 < F x) (D : Bounds F g) : ∃ p, Pick g p := by
  let o : P := ⟨1,show (0:ℝ)<1 from one_pos⟩
  let S (r : ℝ) := {z : ℝ | ∃ x : P, x.val = z ∧ z - g x < r}
  have sn (r : ℝ) : ∃ x : P, x.val ∈ S r := by
    let b : P := ⟨2+|r|+g o,by change 0<2+|r|+g o; have := D.pos o; positivity⟩
    have hb : o ≤ b := by change 1 ≤ 2+|r|+g o; linarith [abs_nonneg r,D.pos o]
    have hx0 : ∀ᶠ x in 𝓝[>] (0:ℝ), F 0 - F b < F x := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact hF.continuousAt.tendsto (eventually_gt_nhds (show F 0-F b < F 0 by linarith [hpos b]))
    obtain ⟨x,hx0,hx1,hx⟩ := tick one_pos hx0
    let z : P := ⟨x,hx0⟩
    refine ⟨z,z,rfl,?_⟩
    have h := D.edge z b hx
    change 2+|r|+g o - g b ≤ g z at h
    change x - g z < r
    linarith [D.anti hb,neg_abs_le r]
  have sb (r : ℝ) : BddAbove (S r) := by
    use max 1 (r+g o)
    rintro _ ⟨x,rfl,hx⟩
    by_cases h : x ≤ o
    · exact (show x.val ≤ 1 from h).trans (le_max_left ..)
    · exact (show x.val ≤ r+g o by linarith [D.anti (le_of_not_ge h)]).trans (le_max_right ..)
  let p (r : ℝ) := sSup (S r)
  have hpos' (r : ℝ) : 0 < p r := let ⟨x,hx⟩ := sn r; x.property.trans_le (le_csSup (sb r) hx)
  refine ⟨p,hpos',?_,?_⟩
  · intro r x hx
    obtain ⟨w,hw⟩ := sn r
    obtain ⟨z,⟨y,hy,hz⟩,hxz⟩ := exists_lt_of_lt_csSup (show (S r).Nonempty from ⟨w.val,hw⟩) hx
    apply sub_le_iff_le_add.mpr
    apply csSup_le ⟨w.val,hw⟩
    rintro _ ⟨u,rfl,hu⟩
    by_cases h : x ≤ u
    · linarith [D.anti h]
    · have hxy : x ≤ y := by change x.val ≤ y.val; linarith
      have hh : u.val ≤ x.val := le_of_not_ge h
      linarith [D.anti hxy]
  · intro r x hx
    by_contra! hn
    obtain ⟨y,h1,h2⟩ := exists_between (lt_min hx (show p r < g x + r by linarith))
    let z : P := ⟨y,(hpos' r).trans h1⟩
    have hzx : z ≤ x := (lt_min_iff.mp h2).1.le
    have hz : y ∈ S r := ⟨z,rfl,by linarith [D.anti hzx,(lt_min_iff.mp h2).2]⟩
    exact h1.not_ge (le_csSup (sb r) hz)
lemma graphEq {F g p} (C : Continuous F) (fp : ∀ x, 0 < F x) (D : Bounds F g) (H : Pick g p) (r : ℝ) :
    F (p r) = F (p (r-p r)) - F (p (p r-r)) := by
  let t := p r - r
  let a := p (-t)
  let b := p t
  let z := p r
  have ha := H.pos (-t)
  have hb := H.pos t
  have hz := H.pos r
  have eq1 : r - p r = -t := by dsimp [t]; ring
  rw [eq1]
  change F z = F a - F b
  have right : F z ≤ F a - F b := by
    by_contra! hn
    have ev : ∀ᶠ e in 𝓝[>] (0:ℝ), F (a-e) - F (b+e) < F (z+e) := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      apply ContinuousAt.eventually_lt (f := fun e => F (a-e) - F (b+e)) (g := fun e => F (z+e)) (by fun_prop) (by fun_prop)
      simpa using hn
    obtain ⟨e,he,hea,h⟩ := tick (show 0<a from ha) ev
    let A : P := ⟨a-e,sub_pos.mpr hea⟩
    let B : P := ⟨b+e,add_pos hb he⟩
    let X : P := ⟨z+e,add_pos hz he⟩
    have h1 := D.lower X A B h
    have h2 : g X ≤ t := H.hi r X (lt_add_of_pos_right _ he)
    have h3 : a - (-t) ≤ g A := H.lo (-t) A (sub_lt_self _ he)
    have h4 : g B ≤ b-t := H.hi t B (lt_add_of_pos_right _ he)
    exact (lt_min (show t < g A - A.val by dsimp [A]; linarith) (show t < B.val - g B by dsimp [B]; linarith)).not_ge (h1.trans h2)
  have ht : 0 < t := by
    by_contra! hn
    have hq := H.hi r (⟨z+1,by change 0<z+1; linarith⟩ : P) (lt_add_one z)
    have ht0 : t = 0 := le_antisymm hn ((D.pos _).trans hq)
    have he : a=b := by simp [a,b,ht0]
    linarith [fp z,show F a = F b from congrArg F he]
  apply le_antisymm right
  by_contra! hn
  have ev : ∀ᶠ e in 𝓝[>] (0:ℝ), F (z-e) < F (a+e) - F (b-e) := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply ContinuousAt.eventually_lt (f := fun e => F (z-e)) (g := fun e => F (a+e) - F (b-e)) (by fun_prop) (by fun_prop)
    simpa using hn
  obtain ⟨e,he,he1,h⟩ := tick (lt_min hz hb) ev
  let A : P := ⟨a+e,add_pos ha he⟩
  let B : P := ⟨b-e,sub_pos.mpr (lt_min_iff.mp he1).2⟩
  let X : P := ⟨z-e,sub_pos.mpr (lt_min_iff.mp he1).1⟩
  have h1 := D.upper X A B h.le
  have h2 : t ≤ g X := H.lo r X (sub_lt_self _ he)
  have h3 : g A ≤ a - (-t) := H.hi (-t) A (lt_add_of_pos_right _ he)
  have h4 : b-t ≤ g B := H.lo t B (sub_lt_self _ he)
  exact (max_lt ht (max_lt (show g A - A.val < t by dsimp [A]; linarith) (show B.val - g B < t by dsimp [B]; linarith))).not_ge (h2.trans h1)
lemma pOrder {g p} (H : Pick g p) {r s : ℝ} (h : p r < p s) : p s - s ≤ p r - r := by
  obtain ⟨x,hx,hy⟩ := exists_between h
  let z : P := ⟨x,(H.pos _).trans hx⟩
  exact (H.lo s z hy).trans (H.hi r z hx)
lemma pMono {g p} (H : Pick g p) : Monotone p := by
  intro r s hrs
  by_contra! hn
  linarith [pOrder H hn]
lemma qAnti {g p} (H : Pick g p) : Antitone (fun r => p r - r) := by
  intro r s hrs
  rcases ((pMono H) hrs).eq_or_lt with h|h
  · dsimp; linarith
  · exact pOrder H h
lemma pCont {g p} (H : Pick g p) : Continuous p := by
  suffices h : LipschitzWith 1 p from h.continuous
  apply LipschitzWith.of_dist_le_mul
  intro r s
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total r s with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr ((pMono H) h)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [show p s - s ≤ p r - r from qAnti H h]
  · rw [abs_of_nonneg (sub_nonneg.mpr ((pMono H) h)),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [show p r - r ≤ p s - s from qAnti H h]
lemma shift_plateau {p F : ℝ → ℝ} (hp : Monotone p) (hF : StrictAnti F)
    (hf : ∀ r, F (p r) = F (p (r - p r)) - F (p (p r - r)))
    {r s : ℝ} (hrs : r ≤ s) (he : p r = p s) : p (r - p r) = p (s - p r) := by
  have h1 := hf r
  have h2 := hf s
  rw [← he] at h2
  apply le_antisymm (hp (by linarith))
  by_contra! h
  have h3 := hF h
  have h4 := hF.antitone (hp (show p r - s ≤ p r - r by linarith))
  linarith
lemma no_plateau {p : ℝ → ℝ} (hp : Monotone p) (hpos : ∀ x, 0 < p x)
    (ht : ∀ ε > 0, ∃ a, p a < ε)
    (hs : ∀ a b, a ≤ b → p a = p b → p (a - p a) = p (b - p a)) : StrictMono p := by
  intro x y hxy
  by_contra! hn
  let d := y - x
  have hd : 0 < d := sub_pos.mpr hxy
  have eq0 : p x = p (x + d) := by simpa [d] using le_antisymm (hp hxy.le) hn
  let f := fun a : ℝ => a - p a
  have hstep (a : ℝ) (ha : p a = p (a + d)) : p (f a) = p (f a + d) := by
    simpa [f, sub_add_eq_add_sub] using hs a (a+d) (by linarith) ha
  have heq (n : ℕ) : p (f^[n] x) = p (f^[n] x + d) := by
    induction n with
    | zero => exact eq0
    | succ n ih => simpa [Function.iterate_succ_apply'] using hstep _ ih
  have hu (a : ℝ) : ∃ n : ℕ, f^[n] x < a := by
    by_contra! H
    have bound (n : ℕ) : f^[n] x ≤ x - n * p a := by
      induction n with
      | zero => simp
      | succ n ih =>
        have H' := hp (H n)
        rw [Function.iterate_succ_apply']
        dsimp [f]
        push_cast
        nlinarith
    obtain ⟨n,hn⟩ := exists_nat_gt ((x-a)/p a)
    have := (div_lt_iff₀ (hpos a)).mp hn
    linarith [H n, bound n]
  obtain ⟨a,ha⟩ := ht d hd
  obtain ⟨n,hn⟩ := hu a
  let z := f^[n] x
  have hz : p z < d := lt_of_le_of_lt (hp hn.le) ha
  have hc (k : ℕ) : p (f^[n+k] x) = p z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let w := f^[n+k] x
      change p (f^[n+k+1] x) = p z
      rw [Function.iterate_succ_apply']
      change p (w - p w) = p z
      have h1 : p (w - p w) = p (w - p w + d) := hstep _ (heq (n+k))
      have h2 : p w = p z := ih
      apply le_antisymm
      · exact (hp (by linarith [hpos w] : w - p w ≤ w)).trans h2.le
      · rw [h1, ← h2]
        apply hp
        linarith
  obtain ⟨b,hb⟩ := ht (p z) (hpos z)
  obtain ⟨m,hm⟩ := hu b
  have hdec : Antitone (fun i : ℕ => f^[i] x) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [Function.iterate_succ_apply']
    exact sub_le_self _ (hpos _).le
  have hlast := hp ((hdec (show m ≤ n+m by omega)).trans hm.le)
  linarith [hc m]

open MeasureTheory ProbabilityTheory
lemma pdfcont : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
lemma gdif (a b : ℝ) : G a - G b = ∫ x in a..b, gaussianPDFReal 0 1 x := by
  have aux (x y : ℝ) (h : x ≤ y) : G x - G y = ∫ z in x..y, gaussianPDFReal 0 1 z := by
    rw [intervalIntegral.integral_of_le h]
    have hu : Ioc x y ∪ Ioi y = Ioi x := Ioc_union_Ioi_eq_Ioi h
    have hd : Disjoint (Ioc x y) (Ioi y) := disjoint_left.mpr (fun _ ht hs => hs.not_ge ht.2)
    have he := measureReal_union (μ := gaussianReal 0 1) hd measurableSet_Ioi
    rw [hu] at he
    have hpdf : (gaussianReal 0 1).real (Ioc x y) = ∫ z in Ioc x y, gaussianPDFReal 0 1 z := by
      rw [measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
    change (gaussianReal 0 1).real _ - (gaussianReal 0 1).real _ = _
    linarith
  rcases le_total a b with h|h
  · exact aux a b h
  · rw [intervalIntegral.integral_symm]; linarith [aux b a h]
lemma Ganti : StrictAnti G := by
  intro a b hab
  have h := intervalIntegral.integral_pos hab pdfcont.continuousOn (fun x _ => gaussianPDFReal_nonneg 0 1 x) ⟨a,left_mem_Icc.mpr hab.le,gaussianPDFReal_pos 0 1 a one_ne_zero⟩
  linarith [gdif a b]
lemma Gcont : Continuous G := by
  have he : G = fun b => G 0 - ∫ x in 0..b, gaussianPDFReal 0 1 x := by funext b; linarith [gdif 0 b]
  rw [he]; exact continuous_const.sub ((integrable_gaussianPDFReal 0 1).continuous_primitive 0)
lemma Gpos (x : ℝ) : 0 < G x := lt_of_le_of_lt ENNReal.toReal_nonneg (Ganti (lt_add_one x))
lemma Gslope : ∃ c > 0, ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → c * (b-a) ≤ G a - G b := by
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) pdfcont.continuousOn
  refine ⟨_,gaussianPDFReal_pos 0 1 u one_ne_zero,?_⟩
  intro a b ha hab hb
  rw [gdif, mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on hab (intervalIntegrable_const) (pdfcont.intervalIntegrable _ _) (fun x hx => hmin ⟨ha.trans hx.1,hx.2.trans hb⟩)
lemma Gtail (c : ℝ) (hc : 0 < c) : ∃ A ≥ (1:ℝ), ∀ b ≥ A, b^3 * G b ≤ c := by
  let M := mgf id (gaussianReal 0 1) 1
  have hp (b : ℝ) : G b ≤ Real.exp (-b) * M := by
    have h := measure_ge_le_exp_mul_mgf (X := (id : ℝ → ℝ)) (μ := gaussianReal 0 1) b (show (0:ℝ) ≤ 1 by norm_num) (integrable_exp_mul_gaussianReal ..)
    exact (measureReal_mono (μ := gaussianReal 0 1) (show Ioi b ⊆ {z | b ≤ id z} from fun z hz => le_of_lt (show b < z from hz))).trans (by simpa [M] using h)
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).mul_const M
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ht.eventually_lt_const (by simpa using hc))
  refine ⟨max 1 A,le_max_left ..,fun b hb => ?_⟩
  calc
    b^3 * G b ≤ b^3 * (Real.exp (-b) * M) := mul_le_mul_of_nonneg_left (hp _) (by have := (le_max_left 1 A).trans hb; positivity)
    _ ≤ _ := by simpa [mul_assoc] using (hA b ((le_max_right ..).trans hb)).le
lemma Gsmall (e : ℝ) (he : 0 < e) : ∃ a, G a < e := by
  obtain ⟨A,hA,hh⟩ := Gtail (e/2) (half_pos he)
  have h3 : (1:ℝ) ≤ A^3 := one_le_pow₀ hA
  have hg : 0 ≤ G A := ENNReal.toReal_nonneg
  exact ⟨A,by nlinarith [hh A le_rfl,mul_nonneg (sub_nonneg.mpr h3) hg]⟩
end FoldWindow

open FoldWindow
theorem OMA.solution : type_of% @OMA.S_mo_492900.main := by
  classical
  obtain ⟨c,hc,hs⟩ := Gslope
  obtain ⟨A0,hA0,htail⟩ := Gtail (c/4) (by positivity)
  obtain ⟨W,hW⟩ := mkBarrier Ganti.antitone Gpos hs hA0 htail
  obtain ⟨g,D⟩ := limitWin Ganti.antitone hW
  obtain ⟨p,H⟩ := getPick Gcont Gpos D
  have hf := graphEq Gcont Gpos D H
  let q (r : ℝ) := p r-r
  have he (r : ℝ) : G (p r) = G (p (-q r)) - G (p (q r)) := by simpa [q] using hf r
  have hq (r : ℝ) : 0 < q r := by
    have h0 : 0 ≤ q r := (D.pos _).trans (H.hi r (⟨p r+1,show 0<p r+1 by linarith [H.pos r]⟩ : P) (lt_add_one _))
    apply h0.lt_of_ne
    intro hn
    have hh := he r
    rw [← hn,neg_zero,sub_self] at hh
    linarith [Gpos (p r)]
  have small (e : ℝ) (ep : 0 < e) : ∃ a, p a < e := by
    let x : P := ⟨e/2,half_pos ep⟩
    refine ⟨-g x, lt_of_le_of_lt ?_ (show x.val < e from half_lt_self ep)⟩
    by_contra! h
    linarith [H.lo (-g x) x h,H.pos (-g x)]
  have mp := no_plateau (pMono H) H.pos small (fun _ _ => shift_plateau (pMono H) Ganti hf)
  have aq : StrictAnti q := by
    intro a b hab
    apply ((qAnti H) hab.le).lt_of_ne
    intro hn
    change q b = q a at hn
    have h1 := he a
    rw [← hn] at h1
    have h2 := he b
    have hh := Ganti (mp hab)
    linarith
  let Pm (r : ℝ) : P := ⟨p r,H.pos r⟩
  let Qm (r : ℝ) : P := ⟨q r,hq r⟩
  have sp : Function.Surjective Pm := by
    intro x
    obtain ⟨a,he⟩ := small x.val x.property
    obtain ⟨r,hr⟩ := intermediate_value_univ a x.val (pCont H) (show x.val ∈ Icc (p a) (p x.val) from ⟨he.le,by linarith [show 0 < p x.val - x.val from hq x.val]⟩)
    exact ⟨r,Subtype.ext hr⟩
  have sq' (e : ℝ) (ep : 0 < e) : ∃ r, q r ≤ e := by
    have hd := Ganti (mp (show -e < e by linarith))
    obtain ⟨b,hb⟩ := Gsmall _ (sub_pos.mpr hd)
    refine ⟨b,?_⟩
    by_contra! h
    have h1 := Ganti.antitone (mp.monotone (neg_le_neg h.le))
    have h2 := Ganti.antitone (mp.monotone h.le)
    have h3 := Ganti.antitone (show b ≤ p b by linarith [show 0 < p b-b from hq b])
    linarith [he b]
  have cq : Continuous q := (pCont H).sub continuous_id
  have sq : Function.Surjective Qm := by
    intro x
    obtain ⟨r,hr⟩ := sq' x.val x.property
    obtain ⟨s,hs⟩ := intermediate_value_univ r (-x.val) cq (show x.val ∈ Icc (q r) (q (-x.val)) from ⟨hr,by dsimp [q]; linarith [H.pos (-x.val)]⟩)
    exact ⟨s,Subtype.ext hs⟩
  let A : ℝ ≃o P := { Equiv.ofBijective Pm ⟨(show StrictMono Pm from mp).injective,sp⟩ with
    map_rel_iff' := by intro a b; exact mp.le_iff_le }
  let B := Equiv.ofBijective Qm ⟨(show StrictAnti Qm from aq).injective,sq⟩
  refine ⟨A.symm.toEquiv.trans B, (cq.subtype_mk _).comp A.symm.continuous, (show StrictAnti Qm from aq).comp_strictMono A.symm.strictMono, A.symm.toEquiv,?_,?_⟩
  · intro x
    obtain ⟨r,rfl⟩ := A.surjective x
    change A.symm (A r) = (A r).val - (B (A.symm (A r))).val
    rw [A.symm_apply_apply]
    change r = p r - (p r - r)
    ring
  · intro t ht
    let x : P := ⟨t,ht⟩
    change G (p (B.symm x)) = G (p (-t)) - G (p t)
    have hb : q (B.symm x) = t := congrArg Subtype.val (B.apply_symm_apply x)
    simpa only [hb] using he (B.symm x)