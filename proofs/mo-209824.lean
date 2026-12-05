import OMAStatements.S_mo_209824

namespace OMA.Ex
open Set MeasureTheory S_mo_209824
open scoped Matrix
abbrev R2 := ℝ × ℝ
abbrev Pt := ℤ × ℤ
noncomputable abbrev vol : Measure R2 := volume
noncomputable def lin (u v : R2) : R2 →ₗ[ℝ] R2 :=
  let e := LinearEquiv.finTwoArrow ℝ ℝ
  e.toLinearMap.comp ((!![u.1,v.1;u.2,v.2] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin.comp e.symm.toLinearMap)
lemma lin_apply (u v z : R2) : lin u v z = (u.1*z.1+v.1*z.2,u.2*z.1+v.2*z.2) := by
  simp [lin, Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma lin_det (u v : R2) : LinearMap.det (lin u v) = u.1*v.2-u.2*v.1 := by
  let e := LinearEquiv.finTwoArrow ℝ ℝ
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![u.1,v.1;u.2,v.2]
  change LinearMap.det (e.toLinearMap.comp (M.toLin'.comp e.symm.toLinearMap)) = _
  rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_fin_two]
  simp [M,mul_comm]
noncomputable def aff (p u v : R2) : R2 →ᵃ[ℝ] R2 :=
  (lin u v).toAffineMap + AffineMap.const ℝ R2 p
lemma aff_apply (p u v z : R2) : aff p u v z = (p.1+u.1*z.1+v.1*z.2,p.2+u.2*z.1+v.2*z.2) := by
  simp [aff, lin_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add]; constructor <;> ring
lemma vol_aff (p u v : R2) (s : Set R2) :
    vol (aff p u v '' s) = ENNReal.ofReal |u.1*v.2-u.2*v.1| * vol s := by
  have he : aff p u v '' s = (fun z : R2 => p + z) '' (lin u v '' s) := by
    rw [Set.image_image]; congr 1; funext z; simp [aff, add_comm]
  have ht (S : Set R2) : (fun h : R2 => p+h) ⁻¹' ((fun z => p+z) '' S) = S := by
    ext z; simp [mem_preimage]
  rw [he, ← measure_preimage_add vol p, ht, Measure.addHaar_image_linearMap, lin_det]

def sq : Set R2 := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
def st : Set R2 := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
lemma vol_sq : vol sq = 1 := by
  change (volume.prod volume : Measure R2) _ = _
  rw [sq, Measure.prod_prod, Real.volume_Icc]
  simp
lemma vol_st : vol st = ENNReal.ofReal (1/2) := by
  let U : Set R2 := {z ∈ sq | 1 ≤ z.1 + z.2}
  let L : Set R2 := {z : R2 | z.1 + z.2 = 1}
  have hU : MeasurableSet U := (measurableSet_Icc.prod measurableSet_Icc).inter
    (isClosed_le continuous_const (continuous_fst.add continuous_snd)).measurableSet
  have hLm : MeasurableSet L := (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
  have hL : vol L = 0 := by
    change (volume.prod volume : Measure R2) L = 0
    rw [Measure.prod_apply hLm]
    have hsec (x : ℝ) : (fun y : ℝ => (x,y)) ⁻¹' L = {1-x} := by
      ext y; change x+y=1 ↔ y=1-x; constructor <;> intro h <;> linarith
    simp [hsec]
  have he : (fun z : R2 => ((1,1):R2) - z) ⁻¹' U = st := by
    ext ⟨x,y⟩; change (((0 ≤ 1-x ∧ 1-x ≤ 1) ∧ (0 ≤ 1-y ∧ 1-y ≤ 1)) ∧ 1 ≤ (1-x)+(1-y)) ↔ (0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1)
    constructor
    · rintro ⟨⟨⟨a,b⟩,c,d⟩,e⟩; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨a,b,c⟩; exact ⟨⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,by linarith⟩
  have hv : vol st = vol U := by
    rw [← he, (vol.measurePreserving_sub_left ((1,1):R2)).measure_preimage hU.nullMeasurableSet]
  have hcov : st ∪ (U \ L) = sq := by
    ext ⟨x,y⟩; simp only [mem_union, mem_sdiff, U, L, sq, st, mem_ofPred_eq, mem_prod, mem_Icc]
    constructor
    · rintro (h|h)
      · exact ⟨⟨h.1, by linarith [h.2.1,h.2.2]⟩,⟨h.2.1,by linarith [h.1,h.2.2]⟩⟩
      · exact h.1.1
    · intro h
      by_cases hc : x+y ≤ 1
      · exact Or.inl ⟨h.1.1,h.2.1,hc⟩
      · exact Or.inr ⟨⟨h, by linarith⟩, by linarith⟩
  have hd : Disjoint st (U \ L) := by
    refine Set.disjoint_left.mpr ?_
    intro ⟨x,y⟩ h1 h2
    exact h2.2 (le_antisymm h1.2.2 h2.1.2)
  have hm : vol (U \ L) = vol U := measure_sdiff_null hL
  have hadd : vol st + vol st = 1 := by
    rw [← vol_sq, ← hcov, measure_union hd (hU.diff hLm), hm, hv]
  have hf : vol st ≠ ⊤ := by intro h; simp [h] at hadd
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hf hf, ENNReal.toReal_one] at hreal
  rw [← ENNReal.ofReal_toReal hf, show (vol st).toReal = 1/2 by linarith]

lemma interp {S : Set R2} (hS : Convex ℝ S) {p q : R2} (hp : p ∈ S) (hq : q ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (1-t) • p + t • q ∈ S :=
  hS hp hq (by linarith [ht.2]) ht.1 (by ring)
lemma sq_hull : convexHull ℝ ({(0,0),(1,0),(0,1),(1,1)} : Set R2) = sq := by
  let S := convexHull ℝ ({(0,0),(1,0),(0,1),(1,1)} : Set R2)
  apply le_antisymm
  · apply convexHull_min _ ((convex_Icc _ _).prod (convex_Icc _ _))
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> norm_num [sq, mem_prod]
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hs : Convex ℝ S := convex_convexHull _ _
    have ha : ((0,0):R2) ∈ S := subset_convexHull ℝ _ (by simp)
    have hb : ((1,0):R2) ∈ S := subset_convexHull ℝ _ (by simp)
    have hc : ((0,1):R2) ∈ S := subset_convexHull ℝ _ (by simp)
    have hd : ((1,1):R2) ∈ S := subset_convexHull ℝ _ (by simp)
    have h0 : (x,0) ∈ S := by simpa [Prod.smul_mk, Prod.mk_add_mk] using interp hs ha hb hx
    have h1 : (x,1) ∈ S := by
      convert interp hs hc hd hx using 1 <;> simp [Prod.smul_mk, Prod.mk_add_mk]
    convert interp hs h0 h1 hy using 1 <;> simp [Prod.smul_mk, Prod.mk_add_mk] <;> ring
lemma st_sub_hull : st ⊆ convexHull ℝ ({(0,0),(1,0),(0,1)} : Set R2) := by
  let S := convexHull ℝ ({(0,0),(1,0),(0,1)} : Set R2)
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
  have hs : Convex ℝ S := convex_convexHull _ _
  have ha : ((0,0):R2) ∈ S := subset_convexHull ℝ _ (by simp)
  have hb : ((1,0):R2) ∈ S := subset_convexHull ℝ _ (by simp)
  have hc : ((0,1):R2) ∈ S := subset_convexHull ℝ _ (by simp)
  by_cases h0 : x+y = 0
  · have : (x,y) = ((0,0):R2) := Prod.ext (by linarith) (by linarith)
    rwa [this]
  · have hp : 0 < x+y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm h0)
    have ht : y/(x+y) ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hp).2 (by linarith)⟩
    have hm := interp hs ha (interp hs hb hc ht) (show x+y ∈ Icc (0:ℝ) 1 from ⟨hp.le,hxy⟩)
    convert hm using 1 <;> simp [Prod.smul_mk, Prod.mk_add_mk] <;> field_simp <;> ring_nf <;> simp

def dt (a b : Pt) : ℤ := a.1*b.2-a.2*b.1
def pts : List Pt := [(0,0),(1,0),(18,47),(0,-1),(13,34),(5,11)]
noncomputable def poly : Set R2 := convexHull ℝ (latticePoint '' (↑pts.toFinset : Set Pt))
lemma polygon_vertex (x : Pt) (h : x ∈ pts) : latticePoint x ∈ poly :=
  subset_convexHull ℝ _ ⟨x, by simpa using h, rfl⟩
lemma halfplane (a b c : ℝ) : Convex ℝ {z : R2 | a*z.1+b*z.2 ≤ c} := by
  intro x hx y hy s t hs ht hst
  change a*x.1+b*x.2 ≤ c at hx
  change a*y.1+b*y.2 ≤ c at hy
  change a*(s*x.1+t*y.1)+b*(s*x.2+t*y.2) ≤ c
  have hsum : s*c+t*c=c := by rw [← add_mul,hst,one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]
lemma ineq_on_poly (a b c : ℝ) (h : ∀ x ∈ pts, a*(latticePoint x).1+b*(latticePoint x).2 ≤ c)
    {z : R2} (hz : z ∈ poly) : a*z.1+b*z.2 ≤ c := by
  apply convexHull_min _ (halfplane a b c) hz
  rintro _ ⟨x,hx,rfl⟩
  exact h x (by simpa using hx)

noncomputable def T0 : Set R2 := aff (0,0) (1,0) (18,47) '' st
noncomputable def T1 : Set R2 := aff (0,0) (1,0) (0,-1) '' st
noncomputable def T2 : Set R2 := aff (0,0) (18,47) (13,34) '' st
noncomputable def T3 : Set R2 := aff (1,0) (4,11) (17,47) '' st
lemma poly_sub : poly ⊆ T0 ∪ (T1 ∪ (T2 ∪ T3)) := by
  rintro ⟨x,y⟩ hz
  have h1 := ineq_on_poly (-1) 0 0 (by intro k hk; simp [pts] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [latticePoint]) hz
  have h2 := ineq_on_poly 1 (-1) 1 (by intro k hk; simp [pts] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [latticePoint]) hz
  have h3 := ineq_on_poly (-34) 13 0 (by intro k hk; simp [pts] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [latticePoint]) hz
  have h4 := ineq_on_poly (-13) 5 1 (by intro k hk; simp [pts] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [latticePoint]) hz
  have h5 := ineq_on_poly 11 (-4) 11 (by intro k hk; simp [pts] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [latticePoint]) hz
  have h6 := ineq_on_poly 36 (-13) 37 (by intro k hk; simp [pts] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [latticePoint]) hz
  dsimp only [Prod.fst, Prod.snd] at h1 h2 h3 h4 h5 h6
  by_cases hy : y ≤ 0
  · exact Or.inr (Or.inl ⟨(x,-y), ⟨by linarith,by linarith,by linarith⟩, by simp [aff_apply]⟩)
  by_cases hx : 47*x-18*y ≤ 0
  · refine Or.inr (Or.inr (Or.inl ⟨(34*x-13*y,18*y-47*x), ⟨by linarith,by linarith,by linarith⟩, ?_⟩))
    simp [aff_apply, Prod.ext_iff]; constructor <;> ring
  by_cases hh : 47*x-17*y ≤ 47
  · refine Or.inl ⟨((47*x-18*y)/47,y/47),⟨by linarith,by linarith,by linarith⟩,?_⟩
    simp [aff_apply, Prod.ext_iff]; ring_nf; simp
  · refine Or.inr (Or.inr (Or.inr ⟨(47*(x-1)-17*y,4*y-11*(x-1)),⟨by linarith,by linarith,by linarith⟩,?_⟩))
    simp [aff_apply, Prod.ext_iff]; constructor <;> ring
lemma poly_bnd : vol poly ≤ ENNReal.ofReal 25 := by
  calc
    vol poly ≤ vol (T0 ∪ (T1 ∪ (T2 ∪ T3))) := measure_mono poly_sub
    _ ≤ vol T0 + (vol T1 + (vol T2 + vol T3)) := by
      exact (measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))))
    _ = ENNReal.ofReal 25 := by
      simp only [T0,T1,T2,T3,vol_aff,vol_st,← ENNReal.ofReal_mul (abs_nonneg _)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num
lemma polygon : IsLatticePolygon poly := by
  have hsub : T0 ⊆ poly := by
    unfold T0
    refine (Set.image_mono st_sub_hull).trans ?_
    rw [AffineMap.image_convexHull]
    apply convexHull_min _ (convex_convexHull _ _)
    rintro _ ⟨q,hq,rfl⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hq
    rcases hq with rfl|rfl|rfl
    · simpa [aff_apply,latticePoint,poly] using polygon_vertex (0,0) (by decide)
    · simpa [aff_apply,latticePoint,poly] using polygon_vertex (1,0) (by decide)
    · simpa [aff_apply,latticePoint,poly] using polygon_vertex (18,47) (by decide)
  have hfin : vol poly ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top poly_bnd
  have hpos : 0 < vol.real T0 := by
    unfold Measure.real
    rw [T0,vol_aff,vol_st,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  exact ⟨hpos.trans_le (measureReal_mono hsub hfin), ⟨pts.toFinset, rfl⟩⟩
lemma area_bnd : area poly ≤ 25 := by
  unfold area Measure.real
  simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top poly_bnd

noncomputable def parHull (p u v : Pt) : Set R2 :=
  convexHull ℝ (latticePoint '' ({p,p+u,p+v,p+u+v} : Set Pt))
lemma par_swap (p u v : Pt) : parHull p u v = parHull p v u := by
  have h : p+u+v = p+v+u := by abel
  unfold parHull
  congr 2
  ext x
  simp only [mem_insert_iff,mem_singleton_iff,h]
  tauto
lemma img_cons {α β : Type*} (f : α → β) (x : α) (S : Set α) :
    f '' insert x S = insert (f x) (f '' S) := by
  ext y
  simp only [mem_image, mem_insert_iff]
  constructor
  · rintro ⟨z,(rfl|hz),rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨z,hz,rfl⟩
  · rintro (rfl|⟨z,hz,rfl⟩)
    · exact ⟨x,Or.inl rfl,rfl⟩
    · exact ⟨z,Or.inr hz,rfl⟩
lemma par_image (p u v : Pt) : parHull p u v = aff (latticePoint p) (latticePoint u) (latticePoint v) '' sq := by
  rw [← sq_hull, AffineMap.image_convexHull]
  unfold parHull
  simp [img_cons, Set.image_singleton, aff_apply, latticePoint, Prod.fst_add, Prod.snd_add, Int.cast_add]
lemma par_area (p u v : Pt) : area (parHull p u v) = |(dt u v : ℝ)| := by
  rw [par_image, area, Measure.real, vol_aff, vol_sq, mul_one,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  push_cast [dt, latticePoint]
  rfl
lemma par_coord (p u v x : Pt) (hD : 0 < dt u v) (hx : latticePoint x ∈ parHull p u v) :
    (0 ≤ dt (x-p) v ∧ dt (x-p) v ≤ dt u v) ∧
    (0 ≤ dt u (x-p) ∧ dt u (x-p) ≤ dt u v) := by
  rw [par_image] at hx
  obtain ⟨⟨s,t⟩,⟨hs,ht⟩,he⟩ := hx
  rw [aff_apply] at he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  simp only [latticePoint] at ex ey
  have hd : 0 < (dt u v : ℝ) := by exact_mod_cast hD
  have e1 : (dt (x-p) v : ℝ) = s * (dt u v : ℝ) := by
    push_cast [dt,Prod.fst_sub,Prod.snd_sub]
    rw [← ex,← ey]
    ring
  have e2 : (dt u (x-p) : ℝ) = t * (dt u v : ℝ) := by
    push_cast [dt,Prod.fst_sub,Prod.snd_sub]
    rw [← ex,← ey]
    ring
  exact_mod_cast show (0 ≤ (dt (x-p) v : ℝ) ∧ (dt (x-p) v : ℝ) ≤ (dt u v : ℝ)) ∧
    (0 ≤ (dt u (x-p) : ℝ) ∧ (dt u (x-p) : ℝ) ≤ (dt u v : ℝ)) from by
      rw [e1,e2]
      exact ⟨⟨mul_nonneg hs.1 hd.le, mul_le_of_le_one_left hd.le hs.2⟩,
        ⟨mul_nonneg ht.1 hd.le, mul_le_of_le_one_left hd.le ht.2⟩⟩

def edges : List Pt := ((List.range 101).flatMap fun y : ℕ =>
    let Y := (y:ℤ)-50
    (List.range 7).map fun j : ℕ => ((18*Y)/47 + (j:ℤ)-3,Y)).filter fun z =>
    pts.all fun a => pts.all fun b => decide (|dt z a - dt z b| ≤ 50)
def shifts (D : ℤ) (f : Pt → ℤ) : List ℕ := (List.range (D.toNat+1)).filter fun k =>
    pts.all fun x => decide (0 ≤ f x + k ∧ f x + k ≤ D)
def check : Bool := edges.any fun u => edges.any fun v =>
  let D := dt u v
  decide (0 < D ∧ D ≤ 50) &&
  (shifts D (fun x => dt x v)).any fun k => (shifts D (dt u)).any fun l =>
    ((k:ℤ)*u.1+(l:ℤ)*v.1)%D == 0 && ((k:ℤ)*u.2+(l:ℤ)*v.2)%D == 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
lemma check_false : check = false := by decide
lemma mem_edges (z : Pt) (h : ∀ a ∈ pts, ∀ b ∈ pts, |dt z a - dt z b| ≤ 50) : z ∈ edges := by
  have h1 := h (1,0) (by decide) (0,0) (by decide)
  have h2 := h (18,47) (by decide) (0,0) (by decide)
  simp [dt, abs_le] at h1 h2
  rcases z with ⟨x,y⟩
  have hy : 0 ≤ y+50 ∧ y+50 < 101 := by omega
  have hx : 0 ≤ x-18*y/47+3 ∧ x-18*y/47+3 < 7 := by omega
  simp only [edges, List.mem_filter, List.mem_flatMap, List.mem_map, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨(y+50).toNat, by rw [List.mem_range]; omega, (x-18*y/47+3).toNat, by rw [List.mem_range]; omega, ?_⟩, h⟩
  apply Prod.ext <;> dsimp <;> omega
lemma mem_shifts (D : ℤ) (f : Pt → ℤ) (k : ℤ) (hk : 0 ≤ k ∧ k ≤ D)
    (h : ∀ x ∈ pts, 0 ≤ f x + k ∧ f x + k ≤ D) : k.toNat ∈ shifts D f := by
  simpa [shifts, List.all_eq_true, Int.toNat_of_nonneg hk.1] using
    And.intro (show k.toNat < D.toNat+1 by omega) h
lemma no_cover (p u v : Pt) (hD : 0 < dt u v ∧ dt u v ≤ 50)
    (h : ∀ x ∈ pts, (0 ≤ dt (x-p) v ∧ dt (x-p) v ≤ dt u v) ∧
                      (0 ≤ dt u (x-p) ∧ dt u (x-p) ≤ dt u v)) : False := by
  let D := dt u v
  let k := -dt p v
  let l := -dt u p
  have hA (x : Pt) (hx : x ∈ pts) : 0 ≤ dt x v + k ∧ dt x v + k ≤ D := by
    have e : dt (x-p) v = dt x v + k := by simp [dt,k]; ring
    exact e ▸ (h x hx).1
  have hB (x : Pt) (hx : x ∈ pts) : 0 ≤ dt u x + l ∧ dt u x + l ≤ D := by
    have e : dt u (x-p) = dt u x + l := by simp [dt,l]; ring
    exact e ▸ (h x hx).2
  have hu : u ∈ edges := by
    apply mem_edges
    intro a ha b hb
    have h1 := hB a ha
    have h2 := hB b hb
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2,hD.2], by linarith [h1.2,h2.1,hD.2]⟩
  have hv : v ∈ edges := by
    apply mem_edges
    intro a ha b hb
    have h1 := hA a ha
    have h2 := hA b hb
    have e (x : Pt) : dt v x = -dt x v := by unfold dt; ring
    rw [e,e]
    exact abs_le.mpr ⟨by linarith [h1.2,h2.1,hD.2], by linarith [h1.1,h2.2,hD.2]⟩
  have hk : 0 ≤ k ∧ k ≤ D := by simpa [dt] using hA (0,0) (by decide)
  have hl : 0 ≤ l ∧ l ≤ D := by simpa [dt] using hB (0,0) (by decide)
  have hx : k*u.1+l*v.1 = (-p.1)*D := by dsimp [D,k,l,dt]; ring
  have hy : k*u.2+l*v.2 = (-p.2)*D := by dsimp [D,k,l,dt]; ring
  have H : check = true := by
    unfold check
    rw [List.any_eq_true]
    refine ⟨u,hu,?_⟩
    rw [List.any_eq_true]
    refine ⟨v,hv,?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
    refine ⟨hD,k.toNat,mem_shifts D _ k hk hA,l.toNat,mem_shifts D _ l hl hB,?_⟩
    rw [Int.toNat_of_nonneg hk.1, Int.toNat_of_nonneg hl.1, hx, hy]
    change ((-p.1)*D)%D=0 ∧ ((-p.2)*D)%D=0
    simp
  rw [check_false] at H
  contradiction
lemma no_small_par (p u v : Pt) (hp : 0 < dt u v) (hs : poly ⊆ parHull p u v)
    (ha : area (parHull p u v) ≤ 2 * area poly) : False := by
  have hu : (dt u v : ℝ) ≤ 50 := by
    have h0 : (0:ℝ) ≤ (dt u v : ℝ) := by exact_mod_cast hp.le
    rw [par_area,abs_of_nonneg h0] at ha
    linarith [area_bnd]
  exact no_cover p u v ⟨hp, by exact_mod_cast hu⟩
    (fun x hx => par_coord p u v x hp (hs (polygon_vertex x hx)))
end OMA.Ex

open OMA.Ex OMA.S_mo_209824
open scoped Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_209824.main) := by
  intro h
  obtain ⟨P,hP,hs,ha⟩ := h.1 poly polygon
  rcases hP with ⟨p,u,v,hd,rfl⟩
  have hn : dt u v ≠ 0 := by
    simpa [Matrix.det_fin_two, dt, mul_comm] using hd
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hv : 0 < dt v u := by unfold dt at *; nlinarith
    exact no_small_par p v u hv ((par_swap p u v) ▸ hs) ((par_swap p u v) ▸ ha)
  · exact no_small_par p u v hpos hs ha