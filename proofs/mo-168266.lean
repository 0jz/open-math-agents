import OMAStatements.S_mo_168266

namespace OMA.S_mo_168266
open Set

abbrev X (p : Plane) : ℝ := p 0
abbrev Y (p : Plane) : ℝ := p 1
def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
@[simp] lemma pt_x (x y : ℝ) : X (pt x y) = x := rfl
@[simp] lemma pt_y (x y : ℝ) : Y (pt x y) = y := rfl
lemma extxy {p q : Plane} (hx : X p = X q) (hy : Y p = Y q) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i <;> assumption
lemma linexy (p q : Plane) (t : ℝ) : AffineMap.lineMap p q t =
    pt ((1-t)*X p+t*X q) ((1-t)*Y p+t*Y q) := by
  apply extxy <;> simp [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply] <;> ring
lemma segxy (p q : Plane) : segment ℝ p q =
    {z | ∃ t : ℝ, t ∈ Icc 0 1 ∧ z = pt ((1-t)*X p+t*X q) ((1-t)*Y p+t*Y q)} := by
  ext z
  rw [segment_eq_image_lineMap]
  simp only [mem_image,linexy,mem_ofPred_eq]
  exact exists_congr (fun t => and_congr_right (fun _ => eq_comm))
lemma edge_seg {m : ℕ} (p : Polygon Plane m) (i : Fin m) : Polygon.edgeSet ℝ p i =
    segment ℝ (p.vertices i) (p.vertices (finRotate m i)) := by rw [Polygon.edgeSet, affineSegment_eq_segment]
lemma rotate_val (k : ℕ) (j : Fin (k+2)) :
    (finRotate (k+2) j).val = if j.val+1 < k+2 then j.val+1 else 0 := by
  rw [finRotate_apply]
  change (j.val+1) % (k+2) = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : j.val+1=k+2 := by omega
    simp [this]
lemma rotate_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : finRotate m i ≠ i := by
  obtain ⟨k,rfl⟩ : ∃ k,m=k+2 := ⟨m-2,by omega⟩
  intro h
  have hv := congrArg Fin.val h
  rw [rotate_val] at hv
  split_ifs at hv <;> omega
noncomputable def pat {n m : ℕ} (p : Fin n → Polygon Plane m) (x : Plane) (i : Fin n) : Bool := by
  classical
  exact if x ∈ polygonInterior (p i) then true else false
lemma atom_range {n m : ℕ} (p : Fin n → Polygon Plane m) : atomCount p = (range (pat p)).ncard := by
  unfold atomCount
  congr 1
  ext b
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,?_⟩
    funext i
    by_cases h : x ∈ polygonInterior (p i)
    · simpa [pat,h] using ((hx i).2 h).symm
    · have hi := mt (hx i).1 h
      simpa [pat,h] using (Bool.eq_false_of_not_eq_true hi).symm
  · rintro ⟨x,rfl⟩
    exact ⟨x,fun i => by simp [pat]⟩

lemma segbase (a b : ℝ) (hab : a < b) : segment ℝ (pt a 0) (pt b 0) =
    {z | Y z = 0 ∧ a ≤ X z ∧ X z ≤ b} := by
  rw [segxy]
  ext z
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    simp only [mem_ofPred_eq, pt_x, pt_y, mul_zero, add_zero, true_and]
    constructor <;> nlinarith [mul_nonneg ht (sub_nonneg.mpr hab.le), mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hab.le)]
  · rintro ⟨hy,ha,hb⟩
    refine ⟨(X z-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr ha) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    apply extxy
    · simp only [pt_x]; field_simp [ne_of_gt (show b-a > 0 by linarith)]; ring
    · simp [hy]
lemma segleft (c R : ℝ) (hR : 0 < R) : segment ℝ (pt c R) (pt (c-R) 0) =
    {z | 0 ≤ Y z ∧ Y z ≤ R ∧ X z - Y z = c-R} := by
  rw [segxy]
  ext z
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    simp only [mem_ofPred_eq, pt_x, pt_y, mul_zero, add_zero]
    exact ⟨mul_nonneg (by linarith) hR.le, by nlinarith, by ring⟩
  · rintro ⟨hy,hy',hx⟩
    refine ⟨1-Y z/R, ⟨by linarith [(div_le_one hR).2 hy'], by linarith [div_nonneg hy hR.le]⟩, ?_⟩
    apply extxy <;> simp only [pt_x, pt_y] <;> field_simp [hR.ne'] <;> nlinarith
lemma segright (c R : ℝ) (hR : 0 < R) : segment ℝ (pt (c+R) 0) (pt c R) =
    {z | 0 ≤ Y z ∧ Y z ≤ R ∧ X z + Y z = c+R} := by
  rw [segxy]
  ext z
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    simp only [mem_ofPred_eq, pt_x, pt_y, mul_zero, zero_add]
    exact ⟨mul_nonneg ht hR.le, by nlinarith, by ring⟩
  · rintro ⟨hy,hy',hx⟩
    refine ⟨Y z/R, ⟨div_nonneg hy hR.le, (div_le_one hR).2 hy'⟩, ?_⟩
    apply extxy <;> simp only [pt_x, pt_y] <;> field_simp [hR.ne'] <;> nlinarith
noncomputable def base (c R : ℝ) (k j : ℕ) : ℝ := c-R+2*R*(j:ℝ)/(k:ℝ)
lemma base_strict (c R : ℝ) (hR : 0 < R) (k : ℕ) (hk : 0 < k) : StrictMono (base c R k) := by
  intro a b hab
  unfold base
  have hab' : (a:ℝ) < (b:ℝ) := by exact_mod_cast hab
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  gcongr
@[simp] lemma base_zero (c R : ℝ) (k : ℕ) : base c R k 0 = c-R := by simp [base]
lemma base_last (c R : ℝ) (k : ℕ) (hk : 0 < k) : base c R k k = c+R := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold base
  field_simp [hk']; ring
noncomputable def tri (c R : ℝ) (k : ℕ) : Polygon Plane (k+2) :=
  ⟨fun j => if j.val = 0 then pt c R else pt (base c R k (j.val-1)) 0⟩
lemma ends (c R : ℝ) (k : ℕ) (j : Fin (k+2)) :
    (tri c R k).vertices j = (if j.val=0 then pt c R else pt (base c R k (j.val-1)) 0) ∧
    (tri c R k).vertices (finRotate (k+2) j) = (if j.val+1<k+2 then pt (base c R k j.val) 0 else pt c R) := by
  refine ⟨rfl,?_⟩
  simp only [tri, rotate_val]
  by_cases h : j.val+1<k+2 <;> simp [h]

section
variable {c R : ℝ} {k : ℕ}
lemma tri_edge (hR : 0 < R) (hk : 0 < k) (j : Fin (k+2)) : Polygon.edgeSet ℝ (tri c R k) j =
    if j.val = 0 then {z | 0 ≤ Y z ∧ Y z ≤ R ∧ X z - Y z = c-R}
    else if j.val+1 < k+2 then {z | Y z = 0 ∧ base c R k (j.val-1) ≤ X z ∧ X z ≤ base c R k j.val}
    else {z | 0 ≤ Y z ∧ Y z ≤ R ∧ X z + Y z = c+R} := by
  have he := ends c R k j
  have hjlt := j.isLt
  rw [edge_seg,he.1,he.2]
  by_cases h0 : j.val=0
  · simp [h0,segleft c R hR]
  · rw [if_neg h0,if_neg h0]
    split_ifs with hmid
    · exact segbase _ _ (base_strict c R hR k hk (by omega))
    · have hj : j.val-1=k := by omega
      rw [hj,base_last c R k hk,segright c R hR]
lemma tri_simple (hR : 0 < R) (hk : 0 < k) : IsSimplePolygon (tri c R k) := by
  have hb := base_strict c R hR k hk
  have he := ends c R k
  have he' := tri_edge hR hk (c := c)
  constructor
  · intro i j hij
    rw [(he i).1,(he j).1] at hij
    apply Fin.ext
    split_ifs at hij with hi hj hj
    · omega
    · have h := congrArg Y hij
      simp at h
      linarith
    · have h := congrArg Y hij
      simp at h
      linarith
    · have h := congrArg X hij
      simp at h
      have := hb.injective h
      omega
  · intro i j hne
    wlog hlt : i.val < j.val generalizing i j
    · rw [inter_comm, inter_comm ({(tri c R k).vertices i, _} : Set Plane)]
      exact this j i hne.symm (by have := Fin.val_ne_of_ne hne; omega)
    intro z hz
    rcases hz with ⟨hi,hj⟩
    rw [he' i] at hi
    rw [he' j] at hj
    have hj0 : j.val ≠ 0 := by omega
    have hiM : i.val+1 < k+2 := by have := j.isLt; omega
    rw [if_neg hj0] at hj
    rw [(he i).1,(he i).2,(he j).1,(he j).2,if_neg hj0,if_pos hiM]
    by_cases hi0 : i.val = 0
    · rw [if_pos hi0] at hi ⊢
      by_cases hjM : j.val+1 < k+2
      · rw [if_pos hjM] at hj ⊢
        rcases hi with ⟨_,_,hl⟩
        rcases hj with ⟨hy,hx,_⟩
        have hh : X z = c-R := by linarith
        have : j.val-1=0 := by
          by_contra hh'
          have h := hb (show 0 < j.val-1 by omega)
          rw [base_zero] at h
          linarith
        have hz : z = pt (c-R) 0 := extxy (by simpa using hh) (by simpa using hy)
        simp [hi0,this,hz]
      · rw [if_neg hjM] at hj ⊢
        rcases hi with ⟨_,_,hl⟩
        rcases hj with ⟨_,_,hr⟩
        have hz : z = pt c R := extxy (by simp; linarith) (by simp; linarith)
        simp [hz]
    · rw [if_neg hi0,if_pos hiM] at hi
      rw [if_neg hi0]
      by_cases hjM : j.val+1 < k+2
      · rw [if_pos hjM] at hj ⊢
        rcases hi with ⟨hy,_,hu⟩
        rcases hj with ⟨_,hl,_⟩
        have hh : i.val=j.val-1 := by
          by_contra hh'
          have h := hb (show i.val < j.val-1 by omega)
          linarith
        have hz : z = pt (base c R k i.val) 0 := extxy (by simp; rw [← hh] at hl; linarith) (by simpa using hy)
        simp [← hh,hz]
      · rw [if_neg hjM] at hj ⊢
        rcases hi with ⟨hy,_,hu⟩
        rcases hj with ⟨_,_,hr⟩
        have hjk : j.val-1=k := by have := j.isLt; omega
        have hh : i.val=k := by
          by_contra hh'
          have h := hb (show i.val < k by omega)
          rw [base_last c R k hk] at h
          linarith
        have hz : z = pt (c+R) 0 := extxy (by simp; linarith) (by simpa using hy)
        simp [hh,hjk,base_last c R k hk,hz]
lemma tri_boundary (hR : 0 < R) (hk : 0 < k) : Polygon.boundary ℝ (tri c R k) =
    {z | Y z = 0 ∧ c-R ≤ X z ∧ X z ≤ c+R} ∪
    ({z | 0 ≤ Y z ∧ Y z ≤ R ∧ X z - Y z = c-R} ∪ {z | 0 ≤ Y z ∧ Y z ≤ R ∧ X z + Y z = c+R}) := by
  have hb := (base_strict c R hR k hk).monotone
  have he := tri_edge hR hk (c := c)
  ext z
  simp only [Polygon.boundary,mem_iUnion,he,mem_union,mem_ofPred_eq]
  constructor
  · rintro ⟨j,hj⟩
    split_ifs at hj with h0 hm
    · exact Or.inr (Or.inl hj)
    · refine Or.inl ⟨hj.1,?_,?_⟩
      · exact (base_zero c R k ▸ hb (Nat.zero_le (j.val-1))).trans hj.2.1
      · have h := hb (show j.val ≤ k by omega)
        rw [base_last c R k hk] at h
        exact hj.2.2.trans h
    · exact Or.inr (Or.inr hj)
  · rintro (⟨hy,hl,hu⟩ | h | h)
    · have claim (l : ℕ) (hlk : l ≤ k) (hx : X z ≤ base c R k l) :
          ∃ j : Fin (k+2), z ∈ (if j.val = 0 then {z | 0 ≤ Y z ∧ Y z ≤ R ∧ X z - Y z = c-R}
            else if j.val + 1 < k+2 then {z | Y z = 0 ∧ base c R k (j.val-1) ≤ X z ∧ X z ≤ base c R k j.val}
            else {z | 0 ≤ Y z ∧ Y z ≤ R ∧ X z + Y z = c+R}) := by
        induction l with
        | zero =>
          refine ⟨⟨0,by omega⟩,?_⟩
          rw [base_zero] at hx
          exact ⟨by linarith,by linarith,by linarith⟩
        | succ l ih =>
          by_cases h : X z ≤ base c R k l
          · exact ih (by omega) h
          · refine ⟨⟨l+1,by omega⟩,?_⟩
            simp only [if_neg (show l+1 ≠ 0 by omega), if_pos (show l+1+1<k+2 by omega), Nat.add_sub_cancel, mem_ofPred_eq]
            exact ⟨hy,le_of_not_ge h,hx⟩
      exact claim k le_rfl (by rwa [base_last c R k hk])
    · exact ⟨⟨0,by omega⟩,by simpa using h⟩
    · refine ⟨⟨k+1,by omega⟩,?_⟩
      simpa [show ¬k+1+1<k+2 by omega] using h
end

noncomputable def margin (c R : ℝ) (z : Plane) : ℝ := min (Y z) (min (X z-Y z-(c-R)) (c+R-X z-Y z))
lemma margin_cont (c R : ℝ) : Continuous (margin c R) := by
  have hx : Continuous X := PiLp.continuous_apply 2 _ 0
  have hy : Continuous Y := PiLp.continuous_apply 2 _ 1
  exact hy.min (((hx.sub hy).sub continuous_const).min ((continuous_const.sub hx).sub hy))
lemma vert_cont (a : ℝ) : Continuous (pt a) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_id
lemma box_bounded (c R : ℝ) : Bornology.IsBounded {z : Plane | X z ∈ Icc (c-R) (c+R) ∧ Y z ∈ Icc 0 R} := by
  have h : Continuous (fun p : ℝ × ℝ => pt p.1 p.2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  apply ((isCompact_Icc.prod isCompact_Icc).image h).isBounded.subset
  intro z hz
  exact ⟨(X z,Y z),hz,extxy (by simp) (by simp)⟩
lemma interior_shape {m : ℕ} {p : Polygon Plane m} {c R : ℝ} (hR : 0 < R)
    (hb : Polygon.boundary ℝ p = {z | Y z = 0 ∧ c-R ≤ X z ∧ X z ≤ c+R} ∪
    ({z | 0 ≤ Y z ∧ Y z ≤ R ∧ X z - Y z = c-R} ∪ {z | 0 ≤ Y z ∧ Y z ≤ R ∧ X z + Y z = c+R})) (z : Plane) :
    z ∈ polygonInterior p ↔ 0 < Y z ∧ c-R < X z-Y z ∧ X z+Y z < c+R := by
  have hzero (q : Plane) : q ∈ Polygon.boundary ℝ p ↔ margin c R q = 0 := by
    rw [hb]
    simp only [mem_union, mem_ofPred_eq, margin, min_def]
    split_ifs <;> constructor
    all_goals first | (rintro (⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩) <;> linarith) | (intro h; first | (left; exact ⟨by linarith,by linarith,by linarith⟩) | (right; left; exact ⟨by linarith,by linarith,by linarith⟩) | (right; right; exact ⟨by linarith,by linarith,by linarith⟩))
  have hpos (q : Plane) : 0 < margin c R q ↔ 0 < Y q ∧ c-R < X q-Y q ∧ X q+Y q < c+R := by
    simp only [margin, lt_min_iff]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,by linarith,by linarith⟩
  rw [← hpos]
  let U : Set Plane := (Polygon.boundary ℝ p)ᶜ
  have hu (q : Plane) : q ∈ U ↔ margin c R q ≠ 0 := not_congr (hzero q)
  change (z ∈ U ∧ Bornology.IsBounded (connectedComponentIn U z)) ↔ _
  constructor
  · rintro ⟨hz,hbound⟩
    by_contra! hneg
    have hn : margin c R z < 0 := lt_of_le_of_ne hneg ((hu z).1 hz)
    obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hbound
    have hcoord (t : ℝ) (ht : pt (X z) t ∈ connectedComponentIn U z) : |t| ≤ C := by
      have h' := PiLp.norm_apply_le (pt (X z) t) (1 : Fin 2)
      change ‖t‖ ≤ _ at h'
      rw [← Real.norm_eq_abs]
      exact h'.trans (hC _ ht)
    have hz' : pt (X z) (Y z) = z := extxy (by simp) (by simp)
    by_cases hy : Y z < 0
    · have hs : pt (X z) '' Iic (Y z) ⊆ U := by
        rintro _ ⟨t,(ht : t ≤ Y z),rfl⟩
        apply (hu _).2
        unfold margin
        have := min_le_left t (min (X z-t-(c-R)) (c+R-X z-t))
        simp only [pt_x,pt_y]
        linarith
      have hsub := (isPreconnected_Iic.image _ (vert_cont _).continuousOn).subset_connectedComponentIn (show z ∈ pt (X z) '' Iic (Y z) from ⟨Y z,mem_Iic.mpr le_rfl,hz'⟩) hs
      have hh := hcoord (min (Y z) (-C-1)) (hsub ⟨_,mem_Iic.mpr (min_le_left _ _),rfl⟩)
      linarith [neg_le_abs (min (Y z) (-C-1)),min_le_right (Y z) (-C-1)]
    · have hs : pt (X z) '' Ici (Y z) ⊆ U := by
        rintro _ ⟨t,(ht : Y z ≤ t),rfl⟩
        apply (hu _).2
        unfold margin at hn ⊢
        simp only [min_lt_iff] at hn
        simp only [pt_x,pt_y]
        have hh : min t (min (X z-t-(c-R)) (c+R-X z-t)) < 0 := by
          simp only [min_lt_iff]
          rcases hn with hn|hn|hn
          · contradiction
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (by linarith))
        exact hh.ne
      have hsub := (isPreconnected_Ici.image _ (vert_cont _).continuousOn).subset_connectedComponentIn (show z ∈ pt (X z) '' Ici (Y z) from ⟨Y z,mem_Ici.mpr le_rfl,hz'⟩) hs
      have hh := hcoord (max (Y z) (C+1)) (hsub ⟨_,mem_Ici.mpr (le_max_left _ _),rfl⟩)
      linarith [le_abs_self (max (Y z) (C+1)),le_max_right (Y z) (C+1)]
  · intro hz
    have hzU := (hu z).2 hz.ne'
    refine ⟨hzU,(box_bounded c R).subset ?_⟩
    intro q hq
    have hqpos : 0 < margin c R q := by
      by_contra! hqneg
      obtain ⟨r,hr,hr0⟩ := isPreconnected_connectedComponentIn.intermediate_value hq (mem_connectedComponentIn hzU) (margin_cont c R).continuousOn (show 0 ∈ Icc (margin c R q) (margin c R z) from ⟨hqneg,hz.le⟩)
      exact (hu r).1 (connectedComponentIn_subset U z hr) hr0
    obtain ⟨hy,hl,hr⟩ := (hpos q).1 hqpos
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma lower_generic {n m : ℕ} {p : Fin n → Polygon Plane m}
    (empty_real : (fun _ => false) ∈ range (pat p))
    (interval_real : ∀ a b : Fin (n+1), a < b →
     (fun i : Fin n => decide (a ≤ i.castSucc ∧ i.castSucc < b)) ∈ range (pat p)) :
     1+n*(n+1)/2 ≤ atomCount p := by
  classical
  let C : Type := {s : Finset (Fin (n+1)) // s.card = 2}
  have ends' (s : C) : ∃ a b : Fin (n+1), a < b ∧ s.val = {a,b} := by
    obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp s.property
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,hs⟩
    · exact ⟨b,a,h,hs.trans (Finset.pair_comm _ _)⟩
  choose a b hslt hs using ends'
  let f : Option C → Fin n → Bool := fun s i =>
    match s with
    | none => false
    | some s => decide (a s ≤ i.castSucc ∧ i.castSucc < b s)
  have witness (s : C) : ∃ i : Fin n, i.castSucc = a s := by
    have h := hslt s
    have hb := (b s).isLt
    exact ⟨⟨(a s).val,by omega⟩,rfl⟩
  have last (s : C) : ∃ i : Fin n, i.castSucc.val+1 = (b s).val := by
    have h := hslt s
    have hb := (b s).isLt
    exact ⟨⟨(b s).val-1,by omega⟩,by simp; omega⟩
  have hinj : Function.Injective f := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        obtain ⟨i,hi⟩ := witness y
        have h := congrFun he i
        simp [f,hi,hslt y] at h
    | some x =>
      cases y with
      | none =>
        obtain ⟨i,hi⟩ := witness x
        have h := congrFun he i
        simp [f,hi,hslt x] at h
      | some y =>
        have same (i : Fin n) : (a x ≤ i.castSucc ∧ i.castSucc < b x) ↔ (a y ≤ i.castSucc ∧ i.castSucc < b y) := by
          have h := congrFun he i
          change decide (a x ≤ i.castSucc ∧ i.castSucc < b x) = decide (a y ≤ i.castSucc ∧ i.castSucc < b y) at h
          constructor <;> intro hp
          · exact of_decide_eq_true (h.symm.trans (decide_eq_true hp))
          · exact of_decide_eq_true (h.trans (decide_eq_true hp))
        have ha : a x = a y := by
          obtain ⟨i,hi⟩ := witness x
          obtain ⟨j,hj⟩ := witness y
          apply le_antisymm
          · exact hj ▸ ((same j).2 ⟨hj ▸ le_rfl,hj ▸ hslt y⟩).1
          · exact hi ▸ ((same i).1 ⟨hi ▸ le_rfl,hi ▸ hslt x⟩).1
        have hb : b x = b y := by
          obtain ⟨i,hi⟩ := last x
          obtain ⟨j,hj⟩ := last y
          have hx := hslt x
          have hy := hslt y
          have h₁ := ((same i).1 ⟨by omega,by omega⟩).2
          have h₂ := ((same j).2 ⟨by omega,by omega⟩).2
          apply Fin.ext
          omega
        exact congrArg some (Subtype.ext ((hs x).trans (by rw [ha,hb,← hs y])))
  have hmap : MapsTo f univ (range (pat p)) := by
    intro x _
    cases x with
    | none => exact empty_real
    | some x => exact interval_real _ _ (hslt x)
  rw [atom_range]
  have hc := ncard_le_ncard_of_injOn f hmap hinj.injOn
  have hh : n*(n+1)/2 < (range (pat p)).ncard := by
    simpa [C,Nat.card_eq_fintype_card,Fintype.card_finset_len,Nat.choose_two_right,Nat.mul_comm] using hc
  omega
lemma triangle_intervals {n k : ℕ} (h : ∀ i : Fin n, ∀ z : Plane,
     z ∈ polygonInterior (tri (i.val:ℝ) ((n:ℝ)+1) k) ↔
       0 < Y z ∧ (i.val:ℝ)-((n:ℝ)+1) < X z-Y z ∧ X z+Y z < (i.val:ℝ)+((n:ℝ)+1)) :
    ((fun _ => false) ∈ range (pat (fun i : Fin n => tri (i.val:ℝ) ((n:ℝ)+1) k))) ∧
    (∀ a b : Fin (n+1), a < b → (fun i : Fin n => decide (a ≤ i.castSucc ∧ i.castSucc < b)) ∈
      range (pat (fun i : Fin n => tri (i.val:ℝ) ((n:ℝ)+1) k))) := by
  constructor
  · refine ⟨pt 0 (-1),?_⟩
    funext i
    simp [pat,h]
  · intro a b hab
    let ar : ℝ := a.val
    let br : ℝ := b.val
    refine ⟨pt ((ar+br-1)/2) ((n:ℝ)+1-(br-ar)/2),?_⟩
    funext i
    have hb : br ≤ (n:ℝ) := by
      have hh : b.val ≤ n := by have := b.isLt; omega
      dsimp [br]
      exact_mod_cast hh
    have ha : 0 ≤ ar := by dsimp [ar]; positivity
    have hy : 0 < (n:ℝ)+1-(br-ar)/2 := by linarith
    have he : ((i.val:ℝ) < br-1/2 ∧ ar-1/2 < (i.val:ℝ)) ↔ a ≤ i.castSucc ∧ i.castSucc < b := by
      have h₁ : (i.val:ℝ) < br-1/2 ↔ i.val < b.val := by
        constructor
        · intro h'
          have hl : (i.val:ℝ) < b.val := by dsimp [br] at h'; linarith
          exact_mod_cast hl
        · intro h'
          have hl : (i.val+1:ℕ) ≤ b.val := by omega
          have hr : (i.val:ℝ)+1 ≤ (b.val:ℝ) := by exact_mod_cast hl
          dsimp [br]; linarith
      have h₂ : ar-1/2 < (i.val:ℝ) ↔ a.val ≤ i.val := by
        constructor
        · intro hn
          by_contra! h'
          have hl : (i.val+1:ℕ) ≤ a.val := by omega
          have hr : (i.val:ℝ)+1 ≤ (a.val:ℝ) := by exact_mod_cast hl
          dsimp [ar] at hn; linarith
        · intro h'
          have hl : (a.val:ℝ) ≤ i.val := by exact_mod_cast h'
          dsimp [ar]; linarith
      rw [h₁,h₂,and_comm]
      rfl
    have h' : pt ((ar+br-1)/2) ((n:ℝ)+1-(br-ar)/2) ∈ polygonInterior (tri (i.val:ℝ) ((n:ℝ)+1) k) ↔ a ≤ i.castSucc ∧ i.castSucc < b := by
      rw [h,← he]
      simp only [pt_x,pt_y,hy,true_and]
      constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
    by_cases hp : a ≤ i.castSucc ∧ i.castSucc < b <;> simp [pat,h',hp]
lemma lower (n m : ℕ) (hm : 3 ≤ m) :
    ∃ p : Fin n → Polygon Plane m, (∀ i, IsSimplePolygon (p i)) ∧ 1 + n * (n + 1) / 2 ≤ atomCount p := by
  obtain ⟨k,rfl⟩ : ∃ k,m=k+2 := ⟨m-2,by omega⟩
  have hk : 0 < k := by omega
  have hR : 0 < (n:ℝ)+1 := by positivity
  refine ⟨fun i => tri (i.val:ℝ) ((n:ℝ)+1) k, fun i => tri_simple hR hk,?_⟩
  obtain ⟨he,hi⟩ := triangle_intervals (n := n) (k := k) (fun i z => interior_shape hR (tri_boundary hR hk) z)
  exact lower_generic he hi

noncomputable def sig (t : ℝ) : Ordering := if t < 0 then .lt else if 0 < t then .gt else .eq
lemma sig_set (o : Ordering) : {r | sig r = o} =
    match o with | .lt => Iio 0 | .eq => ({0} : Set ℝ) | .gt => Ioi 0 := by
  ext x
  rcases lt_trichotomy x 0 with h|rfl|h
  · cases o <;> simp [sig,h,not_lt_of_ge h.le,h.ne]
  · cases o <;> simp [sig]
  · cases o <;> simp [sig,h,h.le,not_lt_of_ge h.le,h.ne']
lemma sig_eq (z : ℝ) : sig z = Ordering.eq ↔ z = 0 := by
  change z ∈ {r | sig r = Ordering.eq} ↔ _
  rw [sig_set]; rfl
lemma count_add {V A : Type*} [TopologicalSpace V] [Finite A]
    (g : V → A) (f : V → ℝ) (hf : Continuous f) (hg : ∀ a, IsPreconnected (g ⁻¹' {a})) :
    (range (fun x => (sig (f x), g x))).ncard ≤ (range g).ncard + 2 * (g '' (f ⁻¹' {0})).ncard := by
  let L := g '' (f ⁻¹' Iio 0)
  let R := g '' (f ⁻¹' Ioi 0)
  let Z := g '' (f ⁻¹' ({0} : Set ℝ))
  change _ ≤ _ + 2 * Z.ncard
  have hcover : range (fun x => (sig (f x), g x)) ⊆
      (Prod.mk Ordering.lt '' L ∪ Prod.mk Ordering.gt '' R) ∪ Prod.mk Ordering.eq '' Z := by
    rintro _ ⟨x,rfl⟩
    change (sig (f x),g x) ∈ _
    rcases lt_trichotomy (f x) 0 with h|h|h
    · have hs : sig (f x) = .lt := by simp [sig,h]
      rw [hs]
      exact Or.inl (Or.inl ⟨g x, ⟨x,h,rfl⟩, rfl⟩)
    · have hs : sig (f x) = .eq := by simp [sig,h]
      rw [hs]
      exact Or.inr ⟨g x, ⟨x,h,rfl⟩, rfl⟩
    · have hs : sig (f x) = .gt := by simp [sig,h,not_lt_of_ge h.le]
      rw [hs]
      exact Or.inl (Or.inr ⟨g x, ⟨x,h,rfl⟩, rfl⟩)
  have hA : (L ∪ R).ncard ≤ (range g).ncard := ncard_le_ncard (union_subset (image_subset_range _ _) (image_subset_range _ _))
  have hZ : (L ∩ R).ncard ≤ Z.ncard := by
    apply ncard_le_ncard (ht := Set.toFinite _)
    rintro a ⟨⟨x,hx,hxa⟩,⟨y,hy,hya⟩⟩
    obtain ⟨z,hza,hz⟩ := (hg a).intermediate_value (show x ∈ g ⁻¹' {a} from hxa) (show y ∈ g ⁻¹' {a} from hya) hf.continuousOn (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨le_of_lt hx, le_of_lt hy⟩)
    exact ⟨z,hz,hza⟩
  have hL := ncard_image_of_injective L (fun a b h => congrArg Prod.snd h : Function.Injective (Prod.mk Ordering.lt))
  have hR := ncard_image_of_injective R (fun a b h => congrArg Prod.snd h : Function.Injective (Prod.mk Ordering.gt))
  have hz := ncard_image_of_injective Z (fun a b h => congrArg Prod.snd h : Function.Injective (Prod.mk Ordering.eq))
  have h := ncard_le_ncard hcover
  have h' := ncard_union_le (Prod.mk Ordering.lt '' L ∪ Prod.mk Ordering.gt '' R) (Prod.mk Ordering.eq '' Z)
  have h'' := ncard_union_le (Prod.mk Ordering.lt '' L) (Prod.mk Ordering.gt '' R)
  have hu := ncard_union_add_ncard_inter L R
  omega

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
noncomputable def signs {k : ℕ} (f : Fin k → V →ᵃ[ℝ] ℝ) (x : V) (i : Fin k) : Ordering := sig (f i x)
lemma cvxfiber {k : ℕ} (f : Fin k → V →ᵃ[ℝ] ℝ) (a : Fin k → Ordering) : Convex ℝ (signs f ⁻¹' {a}) := by
  have h : (signs f ⁻¹' {a}) = ⋂ i, f i ⁻¹' {r | sig r = a i} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    exact funext_iff
  rw [h]
  apply convex_iInter
  intro i
  apply Convex.affine_preimage
  rw [sig_set]
  cases a i
  · exact convex_Iio _
  · exact convex_singleton _
  · exact convex_Ioi _
lemma signs_step [FiniteDimensional ℝ V] {k : ℕ} (f : Fin (k+1) → V →ᵃ[ℝ] ℝ) :
    (range (signs f)).ncard ≤ (range (signs (fun i => f i.succ))).ncard +
      2 * (signs (fun i => f (Fin.succ i)) '' ((f 0) ⁻¹' {0})).ncard := by
  let g : V → Fin k → Ordering := signs (fun i => f i.succ)
  let T : (Fin (k+1) → Ordering) → Ordering × (Fin k → Ordering) := fun a => (a 0, fun i => a i.succ)
  have hi : Function.Injective T := by
    intro a b h
    funext i
    refine Fin.cases (congrArg Prod.fst h) (fun j => congrFun (congrArg Prod.snd h) j) i
  have he : T '' range (signs f) = range (fun x => (sig (f 0 x), g x)) := by
    ext a
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩; exact ⟨signs f x,⟨x,rfl⟩,rfl⟩
  rw [← ncard_image_of_injective _ hi, he]
  apply count_add g (f 0)
  · exact (f 0).continuous_of_finiteDimensional
  · intro a
    exact (cvxfiber _ _).isPreconnected
lemma signs_const {k : ℕ} (f : Fin (k+1) → V →ᵃ[ℝ] ℝ) (h : ∀ x, f 0 x = f 0 0) :
    (range (signs f)).ncard ≤ (range (signs (fun i => f i.succ))).ncard := by
  apply ncard_le_ncard_of_injOn (fun a i => a i.succ)
  · rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    funext i
    refine Fin.cases ?_ (congrFun he) i
    change sig (f 0 x) = sig (f 0 y)
    rw [h x,h y]
lemma signs_zero (f : Fin 0 → V →ᵃ[ℝ] ℝ) : (range (signs f)).ncard ≤ 1 := by
  have h := Set.ncard_le_card (range (signs f))
  simpa [Nat.card_eq_fintype_card] using h
end
lemma signs_real (k : ℕ) (f : Fin k → ℝ →ᵃ[ℝ] ℝ) : (range (signs f)).ncard ≤ 1 + 2*k := by
  induction k with
  | zero => simpa using signs_zero f
  | succ k ih =>
    by_cases hc : ∀ x, f 0 x = f 0 0
    · have := (signs_const f hc).trans (ih _)
      omega
    · have hlin (x : ℝ) : f 0 x = x * (f 0).linear 1 + f 0 0 := by
        have h := congrFun (f 0).decomp x
        change f 0 x = (f 0).linear x + f 0 0 at h
        rw [h]
        have he := LinearMap.map_smul (f 0).linear x (1:ℝ)
        simpa [smul_eq_mul] using congrArg (fun z : ℝ => z + f 0 0) he
      have hm : (f 0).linear 1 ≠ 0 := by
        intro hh
        apply hc
        intro x
        rw [hlin x,hh,mul_zero,zero_add]
      have hz : (((f 0 : ℝ → ℝ) ⁻¹' ({0} : Set ℝ))).Subsingleton := by
        intro x hx y hy
        change f 0 x = 0 at hx
        change f 0 y = 0 at hy
        rw [hlin] at hx hy
        have he : (x-y) * (f 0).linear 1 = 0 := by linarith only [hx,hy]
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hm)
      have hZ : (signs (fun i => f (Fin.succ i)) '' ((f 0) ⁻¹' {0})).ncard ≤ 1 := by
        apply ncard_le_one_iff_subsingleton.mpr
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        rw [hz hx hy]
      have := signs_step f
      have := ih (fun i => f i.succ)
      omega
noncomputable def aff (a b c : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  (a • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0 + b • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1 : Plane →ₗ[ℝ] ℝ).toAffineMap + AffineMap.const ℝ Plane c
@[simp] lemma aff_app (a b c : ℝ) (p : Plane) : aff a b c p = a * X p + b * Y p + c := rfl
lemma af_eq (f : Plane →ᵃ[ℝ] ℝ) : ∃ a b c : ℝ, f = aff a b c := by
  refine ⟨f.linear (pt 1 0),f.linear (pt 0 1), f 0,?_⟩
  ext p
  have hp : X p • pt 1 0 + Y p • pt 0 1 = p := by
    apply extxy <;> simp [PiLp.add_apply, PiLp.smul_apply, X, Y, pt]
  have h := congrFun f.decomp p
  change f p = f.linear p + f 0 at h
  have he := congrArg f.linear hp
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  rw [h,← he,aff_app,mul_comm (X p),mul_comm (Y p)]
lemma slope_exists {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ l : ℝ →ᵃ[ℝ] Plane, range l = (aff a b c) ⁻¹' {0} := by
  by_cases hb : b = 0
  · have ha := h.resolve_right (not_not_intro hb)
    let l : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap (pt (-c/a) 0) (pt (-c/a) 1)
    refine ⟨l, ?_⟩
    have eval (t : ℝ) : l t = pt (-c/a) t := by dsimp [l]; rw [linexy]; simp; ring
    ext p
    change (∃ t, l t = p) ↔ aff a b c p = 0
    simp only [eval, aff_app, hb, zero_mul,add_zero]
    constructor
    · rintro ⟨t,rfl⟩
      simp only [pt_x]
      field_simp [ha]
      ring
    · intro hp
      refine ⟨Y p,extxy ?_ (by simp)⟩
      rw [pt_x, div_eq_iff ha]
      linarith
  · let l : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap (pt 0 (-c/b)) (pt 1 ((-a-c)/b))
    refine ⟨l, ?_⟩
    have eval (t : ℝ) : l t = pt t ((-a*t-c)/b) := by dsimp [l]; rw [linexy]; simp; ring
    ext p
    change (∃ t, l t = p) ↔ aff a b c p = 0
    simp only [eval, aff_app]
    constructor
    · rintro ⟨t,rfl⟩
      simp only [pt_x,pt_y]
      field_simp [hb]
      ring
    · intro hp
      refine ⟨X p,extxy (by simp) ?_⟩
      rw [pt_y, div_eq_iff hb]
      linarith
lemma arange {f : Plane →ᵃ[ℝ] ℝ} (h : ¬ ∀ x, f x = f 0) :
    ∃ l : ℝ →ᵃ[ℝ] Plane, range l = f ⁻¹' {0} := by
  obtain ⟨a,b,c,rfl⟩ := af_eq f
  apply slope_exists
  by_contra! hh
  exact h (by simp [hh.1, hh.2])
lemma signs_plane (k : ℕ) (f : Fin k → Plane →ᵃ[ℝ] ℝ) : (range (signs f)).ncard ≤ 1 + 2*k^2 := by
  induction k with
  | zero => simpa using signs_zero f
  | succ k ih =>
    have ih' := ih (fun i => f i.succ)
    by_cases hc : ∀ x, f 0 x = f 0 0
    · have := signs_const f hc
      nlinarith only [this,ih',show 0 ≤ k by omega]
    · obtain ⟨l,hl⟩ := arange hc
      let g : Fin k → ℝ →ᵃ[ℝ] ℝ := fun i => (f i.succ).comp l
      have hr : signs (fun i => f i.succ) '' ((f 0) ⁻¹' {0}) = range (signs g) := by
        rw [← hl]
        ext a
        constructor
        · rintro ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨x,rfl⟩
        · rintro ⟨x,rfl⟩; exact ⟨l x,⟨x,rfl⟩,rfl⟩
      have hs := signs_step f
      rw [hr] at hs
      have hb := signs_real k g
      nlinarith only [hs,hb,ih']

lemma segment_par (l : ℝ →ᵃ[ℝ] Plane) (a b : ℝ) :
    segment ℝ (l a) (l b) = l '' uIcc a b := by
  rw [← image_segment, segment_eq_uIcc]
lemma segment_clear {m : ℕ} (hm : 3 ≤ m) (p : Polygon Plane m) (hp : IsSimplePolygon p)
    {x y : Plane} (hxy : x ≠ y) (hx : x ∉ Polygon.boundary ℝ p)
    (hhit : ∀ (i : Fin m) (t : ℝ), t ∈ Icc 0 1 →
      AffineMap.lineMap x y t ∈ Polygon.edgeSet ℝ p i →
      p.vertices i ∈ range (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] Plane) ∧
      p.vertices (finRotate m i) ∈ range (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] Plane)) :
    segment ℝ x y ⊆ (Polygon.boundary ℝ p)ᶜ := by
  let l : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x y
  have hl : Function.Injective l := AffineMap.lineMap_injective ℝ hxy
  have h0 : l 0 = x := AffineMap.lineMap_apply_zero _ _
  let S : Set ℝ := {t | 0 < t ∧ t ≤ 1 ∧ l t ∈ range p.vertices}
  have hS : S.Finite := ((finite_range p.vertices).preimage hl.injOn).subset (fun t ht => ht.2.2)
  intro z hz hz'
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz'
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hhit i t ht hi
  have hin (j : Fin m) (u v r : ℝ) (hu : l u = p.vertices j) (hv : l v = p.vertices (finRotate m j)) :
      l r ∈ Polygon.edgeSet ℝ p j ↔ r ∈ uIcc u v := by
    rw [edge_seg,← hu,← hv,segment_par]
    constructor
    · rintro ⟨r',hr',he⟩
      exact (hl he) ▸ hr'
    · intro hr
      exact ⟨r,hr,rfl⟩
  have hno (j : Fin m) (u v : ℝ) (hu : l u = p.vertices j) (hv : l v = p.vertices (finRotate m j)) :
      (0:ℝ) ∉ uIcc u v := by
    intro h
    exact hx (mem_iUnion.mpr ⟨j, h0 ▸ (hin j u v 0 hu hv).2 h⟩)
  have hab := (hin i a b t ha hb).1 hi
  have hnab := hno i a b ha hb
  rw [uIcc,mem_Icc] at hab hnab
  have hmin : min a b ∈ S := by
    have ht0 := ht.1
    have ht1 := ht.2
    refine ⟨?_,hab.1.trans ht1,?_⟩
    · by_contra! h
      exact hnab ⟨h,ht0.trans hab.2⟩
    · rcases le_total a b with h|h
      · rw [min_eq_left h]; exact ⟨i,ha.symm⟩
      · rw [min_eq_right h]; exact ⟨finRotate m i,hb.symm⟩
  obtain ⟨s,hs,hleast⟩ := exists_min_image S id hS ⟨_,hmin⟩
  obtain ⟨hs0,hs1,⟨j,hj⟩⟩ := hs
  have hst : s ∈ Icc (0:ℝ) 1 := ⟨hs0.le,hs1⟩
  let q : Fin m := (finRotate m).symm j
  have hq : finRotate m q = j := Equiv.apply_symm_apply _ _
  have hqj : q ≠ j := fun he => rotate_ne hm q (hq.trans he.symm)
  have hj1 : l s ∈ Polygon.edgeSet ℝ p j := by
    rw [edge_seg,← hj]; exact left_mem_segment ℝ _ _
  have hq1 : l s ∈ Polygon.edgeSet ℝ p q := by
    rw [edge_seg,hq,← hj]
    exact right_mem_segment ℝ _ _
  obtain ⟨c,hc⟩ := (hhit q s hst hq1).1
  obtain ⟨d,hd⟩ := (hhit j s hst hj1).2
  have hsmin (r : ℝ) (k : Fin m) (hr : l r = p.vertices k) (hn : (0:ℝ) ∉ uIcc r s) (hk : k ≠ j) : s < r := by
    by_contra! hsr
    have hr0 : 0 < r := by
      by_contra! hn'
      exact hn (by rw [uIcc_of_le hsr]; exact ⟨hn',hs0.le⟩)
    have hh : s ≤ r := hleast r ⟨hr0,hsr.trans hs1,⟨k,hr.symm⟩⟩
    rw [le_antisymm hsr hh] at hr
    exact hk (hp.1 (hr.symm.trans hj.symm))
  have hqv : l s = p.vertices (finRotate m q) := by rw [hq]; exact hj.symm
  have hc' : s < c := hsmin c q hc (hno q c s hc hqv) hqj
  have hd' : s < d := hsmin d (finRotate m j) hd (by rw [uIcc_comm]; exact hno j s d hj.symm hd) (rotate_ne hm j)
  let r := (s+min c d)/2
  have hrcd : s < r ∧ r < c ∧ r < d := by
    have h := lt_min hc' hd'
    have h₁ := min_le_left c d
    have h₂ := min_le_right c d
    dsimp [r]; exact ⟨by linarith,by linarith,by linarith⟩
  have he1 : l r ∈ Polygon.edgeSet ℝ p q := by
    apply (hin q c s r hc hqv).2
    rw [uIcc_comm c s, uIcc_of_le hc'.le]
    exact ⟨hrcd.1.le,hrcd.2.1.le⟩
  have he2 : l r ∈ Polygon.edgeSet ℝ p j := by
    apply (hin j s d r hj.symm hd).2
    rw [uIcc_of_le hd'.le]
    exact ⟨hrcd.1.le,hrcd.2.2.le⟩
  have hpair := (hp.2 q j hqj ⟨he1,he2⟩).1
  simp only [mem_insert_iff,mem_singleton_iff] at hpair
  rcases hpair with hh|hh
  · exact hrcd.2.1.ne (hl (hh.trans hc.symm))
  · rw [hq,hj] at hh
    exact hrcd.1.ne' (hl hh)
noncomputable def eline (a b : Plane) : Plane →ᵃ[ℝ] ℝ :=
  aff (Y b-Y a) (X a-X b) (-(Y b-Y a)*X a-(X a-X b)*Y a)
@[simp] lemma eline_a (a b : Plane) : eline a b a = 0 := by simp [eline]; ring
@[simp] lemma eline_b (a b : Plane) : eline a b b = 0 := by simp [eline]; ring
lemma eline_nc {a b : Plane} (h : a ≠ b) : ¬ ∀ x, eline a b x = eline a b 0 := by
  intro hh
  have he := hh (pt 0 1)
  have hf := hh (pt 1 0)
  simp [eline, X, Y] at he hf
  exact h (extxy (by linarith) (by linarith))
lemma range_strip (l : ℝ →ᵃ[ℝ] Plane) {x y : Plane} (hx : x ∈ range l) (hy : y ∈ range l) (hxy : x ≠ y) :
    range (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] Plane) = range l := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have hab : b-a ≠ 0 := sub_ne_zero.mpr (fun he => hxy (congrArg l he.symm))
  have hs : Function.Surjective (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] ℝ) := by
    intro t
    refine ⟨(t-a)/(b-a),?_⟩
    rw [AffineMap.lineMap_apply_module']
    change (t-a)/(b-a)*(b-a)+a=t
    rw [div_mul_cancel₀ _ hab]
    ring
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨AffineMap.lineMap a b t,l.apply_lineMap a b t⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨s,hs⟩ := hs t
    exact ⟨s,by rw [← l.apply_lineMap,hs]⟩
noncomputable def plines {m : ℕ} (p : Polygon Plane m) (j : Fin m) : Plane →ᵃ[ℝ] ℝ := eline (p.vertices j) (p.vertices (finRotate m j))
lemma polygon_same {m : ℕ} (hm : 3 ≤ m) (p : Polygon Plane m) (hp : IsSimplePolygon p)
    {x y : Plane} (he : signs (plines p) x = signs (plines p) y) :
    x ∈ polygonInterior p ↔ y ∈ polygonInterior p := by
  have forward (x y : Plane) (he : signs (plines p) x = signs (plines p) y) (hx : x ∈ polygonInterior p) : y ∈ polygonInterior p := by
    by_cases hxy : x = y
    · rwa [← hxy]
    have hseg := segment_clear hm p hp hxy hx.1
    have hs : segment ℝ x y ⊆ (Polygon.boundary ℝ p)ᶜ := by
      apply hseg
      intro j t ht hz
      let f := plines p j
      have ha : f (p.vertices j) = 0 := by simp [f,plines]
      have hb : f (p.vertices (finRotate m j)) = 0 := by simp [f,plines]
      have hn : ¬ ∀ z, f z = f 0 := eline_nc (fun h => rotate_ne hm j (hp.1 h).symm)
      obtain ⟨l,hl⟩ := arange hn
      have hl' (z : Plane) : z ∈ range l ↔ f z = 0 := by rw [hl]; rfl
      have hpz : f (AffineMap.lineMap x y t) = 0 := by
        rw [edge_seg] at hz
        have hh : f (AffineMap.lineMap x y t) ∈ f '' segment ℝ (p.vertices j) (p.vertices (finRotate m j)) := ⟨_,hz,rfl⟩
        rw [image_segment,ha,hb,segment_same,mem_singleton_iff] at hh
        exact hh
      have hmem : AffineMap.lineMap x y t ∈ signs (plines p) ⁻¹' {signs (plines p) x} :=
        (cvxfiber _ _).segment_subset (show x ∈ signs (plines p) ⁻¹' {signs (plines p) x} from rfl)
          (show y ∈ signs (plines p) ⁻¹' {signs (plines p) x} from he.symm) (lineMap_mem_segment ℝ x y ht)
      have hp' : sig (f (AffineMap.lineMap x y t)) = sig (f x) := congrFun (show signs (plines p) (AffineMap.lineMap x y t) = signs (plines p) x from hmem) j
      have hfx : sig (f x) = Ordering.eq := hp'.symm.trans ((sig_eq _).2 hpz)
      have hfy : sig (f y) = Ordering.eq := (congrFun he j).symm.trans hfx
      rw [range_strip l ((hl' x).2 ((sig_eq _).1 hfx)) ((hl' y).2 ((sig_eq _).1 hfy)) hxy]
      exact ⟨(hl' _).2 ha,(hl' _).2 hb⟩
    have hy := hs (right_mem_segment ℝ x y)
    have hc : Convex ℝ (segment ℝ x y) := convex_segment x y
    have hy' := (hc.isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ x y) hs) (right_mem_segment ℝ x y)
    exact ⟨hy,connectedComponentIn_eq hy' ▸ hx.2⟩
  exact ⟨forward x y he,forward y x he.symm⟩
lemma upper {n m : ℕ} (hm : 3 ≤ m) (p : Fin n → Polygon Plane m) (hp : ∀ i, IsSimplePolygon (p i)) :
    atomCount p ≤ 1+2*(n*m)^2 := by
  classical
  let e : Fin (n*m) ≃ Fin n × Fin m := finProdFinEquiv.symm
  let f : Fin (n*m) → Plane →ᵃ[ℝ] ℝ := fun j => plines (p (e j).1) (e j).2
  have hxy (x y : Plane) (he : signs f x = signs f y) : pat p x = pat p y := by
    funext i
    have hh : signs (plines (p i)) x = signs (plines (p i)) y := by
      funext j
      have hz := congrFun he (e.symm (i,j))
      simpa [signs,f] using hz
    simp [pat,polygon_same hm (p i) (hp i) hh]
  let g (b : Fin n → Bool) : Fin (n*m) → Ordering :=
    signs f (if h : b ∈ range (pat p) then Classical.choose h else 0)
  have hg (b : Fin n → Bool) (hb : b ∈ range (pat p)) : g b = signs f (Classical.choose hb) := by simp only [g,dif_pos hb]
  rw [atom_range]
  apply le_trans ?_ (signs_plane _ f)
  apply ncard_le_ncard_of_injOn g
  · intro b hb
    rw [hg b hb]
    exact ⟨_,rfl⟩
  · intro a ha b hb he
    rw [hg a ha, hg b hb] at he
    exact (Classical.choose_spec ha).symm.trans ((hxy _ _ he).trans (Classical.choose_spec hb))

end OMA.S_mo_168266

open OMA.S_mo_168266 Set

theorem OMA.solution : type_of% @OMA.S_mo_168266.main := by
  intro n m hm
  have basic (p : Fin n → Polygon Plane m) : atomCount p ≤ 2 ^ n := by
    rw [atom_range]
    simpa [Nat.card_eq_fintype_card] using ncard_le_card (range (pat p))
  obtain ⟨p,hp,hl⟩ := lower n m hm
  let S := attainableCounts n m
  have hmem : atomCount p ∈ S := ⟨p,hp,rfl⟩
  have hbdd : BddAbove S := ⟨2^n, by
    rintro _ ⟨q,_,rfl⟩
    exact basic q⟩
  have hk : IsGreatest S (sSup S) := ⟨Nat.sSup_mem ⟨_,hmem⟩ hbdd, fun _ h => le_csSup hbdd h⟩
  refine ⟨sSup S,hk,hl.trans (hk.2 hmem),?_⟩
  obtain ⟨q,hq,hcount⟩ := hk.1
  rw [← hcount]
  exact le_min (basic q) (upper hm q hq)
