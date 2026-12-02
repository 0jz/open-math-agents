import OMAStatements.S_mo_194691

open scoped Topology Topology.Homotopy
open OMA.S_mo_194691
namespace OMS
abbrev J : Type := ↑unitInterval
abbrev Cub (n : ℕ) := Fin n → J
noncomputable def clip : C(ℝ, J) := ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩
lemma clip_low {x : ℝ} (h : x ≤ 0) : clip x = 0 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 0
  exact max_eq_left (min_le_of_right_le h)
lemma clip_high {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 1
  rw [min_eq_left h, max_eq_right zero_le_one]
@[simp] lemma clip_val (x : J) : clip x.val = x := by
  apply Subtype.ext
  change max 0 (min 1 x.val) = x.val
  rw [min_eq_right x.property.2, max_eq_right x.property.1]
noncomputable def spread (n : ℕ) : C(J × Cub n, Cub n) where
  toFun tx i := clip ((1 + tx.1.val) * (tx.2 i).val - tx.1.val / 2)
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply clip.continuous.comp
    fun_prop
lemma spread_zero {n : ℕ} (x : Cub n) : spread n (0,x) = x := by
  funext i
  change clip ((1 + (0 : ℝ)) * (x i).val - 0 / 2) = x i
  simp
lemma spread_boundary {n : ℕ} (t : J) {x : Cub n} (hx : x ∈ Cube.boundary (Fin n)) :
    spread n (t,x) ∈ Cube.boundary (Fin n) := by
  obtain ⟨i, hi | hi⟩ := hx
  · refine ⟨i, Or.inl (clip_low ?_)⟩
    change (1 + t.val) * (x i).val - t.val / 2 ≤ 0
    rw [hi]
    change (1 + t.val) * 0 - t.val / 2 ≤ 0
    linarith [t.property.1]
  · refine ⟨i, Or.inr (clip_high ?_)⟩
    change 1 ≤ (1 + t.val) * (x i).val - t.val / 2
    rw [hi]
    change 1 ≤ (1 + t.val) * 1 - t.val / 2
    linarith [t.property.1]
lemma nzfin {n : ℕ} (hn : 1 ≤ n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_univ _⟩
noncomputable def depth {n : ℕ} (hn : 1 ≤ n) (x : Cub n) : ℝ :=
  Finset.univ.inf' (nzfin hn) fun i => min (4 * (x i).val) (4 * (1 - (x i).val))
lemma depth_cont {n : ℕ} (hn : 1 ≤ n) : Continuous (depth hn) := by
  apply Continuous.finset_inf'_apply
  intro i hi
  fun_prop
lemma depth_bound {n : ℕ} (hn : 1 ≤ n) {x : Cub n} (hx : x ∈ Cube.boundary (Fin n)) :
    depth hn x = 0 := by
  unfold depth
  apply le_antisymm
  · obtain ⟨i, hi | hi⟩ := hx
    · exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (by rw [hi]; exact min_le_of_left_le (by norm_num))
    · exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (by rw [hi]; exact min_le_of_right_le (by norm_num))
  · apply Finset.le_inf'
    intro i hi
    exact le_min (by linarith [(x i).property.1]) (by linarith [(x i).property.2])
lemma stretch_boundary {n : ℕ} (hn : 1 ≤ n) {x : Cub n} (hx : depth hn x ≤ 1) :
    spread n (1,x) ∈ Cube.boundary (Fin n) := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' (nzfin hn)
    (fun i => min (4 * (x i).val) (4 * (1 - (x i).val)))
  change depth hn x = _ at he
  rw [he, min_le_iff] at hx
  rcases hx with hx | hx
  · exact ⟨i, Or.inl (clip_low (by change (1 + (1 : ℝ)) * (x i).val - 1 / 2 ≤ 0; linarith))⟩
  · exact ⟨i, Or.inr (clip_high (by change 1 ≤ (1 + (1 : ℝ)) * (x i).val - 1 / 2; linarith))⟩
noncomputable def multI : C(J × J, J) :=
  ⟨fun x => clip (x.1.val * x.2.val), clip.continuous.comp (by fun_prop)⟩
@[simp] lemma multI_one (x : J) : multI (x,1) = x := by
  change clip (x.val * 1) = x
  simp
@[simp] lemma multI_one_left (x : J) : multI (1,x) = x := by
  change clip (1 * x.val) = x
  simp
@[simp] lemma multI_zero (x : J) : multI (x,0) = 0 := by
  change clip (x.val * 0) = 0
  simpa using clip_val (0 : J)
@[simp] lemma multI_zero_left (x : J) : multI (0,x) = 0 := by
  change clip (0 * x.val) = 0
  simpa using clip_val (0 : J)

section
variable {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
variable {n : ℕ}
noncomputable def cap (hn : 1 ≤ n) (a : C(J × J,U)) (f : C(J × Cub n,U))
    (join : ∀ w x, x ∈ Cube.boundary (Fin n) → f (w,x) = a (w,1)) : C(J × Cub n,U) :=
  ⟨fun wx => if depth hn wx.2 ≤ 1 then a (wx.1,clip (depth hn wx.2)) else f (wx.1,spread n (1,wx.2)), by
    apply Continuous.if_le
    · exact a.continuous.comp (continuous_fst.prodMk (clip.continuous.comp ((depth_cont hn).comp continuous_snd)))
    · exact f.continuous.comp (continuous_fst.prodMk ((spread n).continuous.comp (continuous_const.prodMk continuous_snd)))
    · exact (depth_cont hn).comp continuous_snd
    · exact continuous_const
    · intro wx h
      change depth hn wx.2 = 1 at h
      rw [h, clip_high le_rfl, join _ _ (stretch_boundary hn h.le)]⟩
lemma cap_apply (hn : 1 ≤ n) (a : C(J × J,U)) (f : C(J × Cub n,U))
    (join : ∀ w x, x ∈ Cube.boundary (Fin n) → f (w,x) = a (w,1)) (w : J) (x : Cub n) :
    cap hn a f join (w,x) =
      if depth hn x ≤ 1 then a (w,clip (depth hn x)) else f (w,spread n (1,x)) := rfl
lemma cap_boundary (hn : 1 ≤ n) (a : C(J × J,U)) (f : C(J × Cub n,U))
    (join : ∀ w x, x ∈ Cube.boundary (Fin n) → f (w,x) = a (w,1)) (w : J)
    {x : Cub n} (hx : x ∈ Cube.boundary (Fin n)) : cap hn a f join (w,x) = a (w,0) := by
  rw [cap_apply, depth_bound hn hx, clip_low le_rfl, if_pos zero_le_one]
lemma gen_hom {u : U} {a b : GenLoop (Fin n) U u} (F : C(J × Cub n,U))
    (h0 : ∀ x, F (0,x) = a x) (h1 : ∀ x, F (1,x) = b x)
    (hb : ∀ t x, x ∈ Cube.boundary (Fin n) → F (t,x) = u) : GenLoop.Homotopic a b := by
  refine ⟨{ toContinuousMap := F, map_zero_left := h0, map_one_left := h1, prop' := ?_ }⟩
  intro t x hx
  exact (hb t x hx).trans (GenLoop.boundary a x hx).symm
noncomputable def stretch {u : U} (a : GenLoop (Fin n) U u) : GenLoop (Fin n) U u :=
  ⟨a.val.comp ⟨fun x => spread n (1,x), (spread n).continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun _ hx => GenLoop.boundary a _ (spread_boundary 1 hx)⟩
lemma stretch_hom {u : U} (a : GenLoop (Fin n) U u) : GenLoop.Homotopic a (stretch a) :=
  gen_hom (a.val.comp (spread n)) (fun x => congrArg a (spread_zero x)) (fun _ => rfl)
    (fun t _ hx => GenLoop.boundary a _ (spread_boundary t hx))

structure Deform (r : C(U,V)) where
  s : C(V,U)
  H : C(J × U,U)
  rs : ∀ v, r (s v) = v
  h0 : ∀ u, H (0,u) = u
  h1 : ∀ u, H (1,u) = s (r u)
  hr : ∀ t u, r (H (t,u)) = r u

variable {r : C(U,V)} (D : Deform r) (u : U) (hn : 1 ≤ n)
noncomputable def edge : C(J × J,U) :=
  D.H.comp ⟨fun z => (z.2,u), continuous_snd.prodMk continuous_const⟩
noncomputable def lifted (a : GenLoop (Fin n) V (r u)) : GenLoop (Fin n) U u := by
  let F := cap hn (edge D u) (D.s.comp (a.val.comp ContinuousMap.snd)) (by
    intro t x hx
    change D.s (a x) = D.H (1,u)
    rw [GenLoop.boundary a x hx, D.h1])
  refine ⟨⟨fun x => F (1,x), F.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro x hx
  change F (1,x) = u
  dsimp only [F]
  rw [cap_boundary _ _ _ _ _ hx]
  exact D.h0 u
lemma lifted_apply (a : GenLoop (Fin n) V (r u)) (x : Cub n) :
    lifted D u hn a x = if depth hn x ≤ 1 then D.H (clip (depth hn x),u) else D.s (a (spread n (1,x))) := rfl
lemma lift_image (a : GenLoop (Fin n) V (r u)) :
    mapGenLoop r u (lifted D u hn a) = stretch a := by
  apply GenLoop.ext
  intro x
  change r (lifted D u hn a x) = a (spread n (1,x))
  rw [lifted_apply]
  split_ifs with h
  · rw [D.hr, GenLoop.boundary a _ (stretch_boundary hn h)]
  · exact D.rs _
lemma lift_rel {a b : GenLoop (Fin n) V (r u)} (h : GenLoop.Homotopic a b) :
    GenLoop.Homotopic (lifted D u hn a) (lifted D u hn b) := by
  obtain ⟨K⟩ := h
  have hk (t : J) (x : Cub n) (hx : x ∈ Cube.boundary (Fin n)) : K (t,x) = r u :=
    (K.eq_fst t hx).trans (GenLoop.boundary a x hx)
  apply gen_hom (cap hn (edge D u) (D.s.comp K.toContinuousMap) (by
    intro t x hx
    change D.s (K (t,x)) = D.H (1,u)
    rw [hk t x hx, D.h1]))
  · intro x
    rw [cap_apply, lifted_apply]
    split_ifs
    · rfl
    · exact congrArg D.s (K.apply_zero _)
  · intro x
    rw [cap_apply, lifted_apply]
    split_ifs
    · rfl
    · exact congrArg D.s (K.apply_one _)
  · intro t x hx
    rw [cap_boundary _ _ _ _ _ hx]
    exact D.h0 u
lemma deform_loop (a : GenLoop (Fin n) U u) :
    GenLoop.Homotopic a (lifted D u hn (mapGenLoop r u a)) := by
  refine (stretch_hom a).trans (gen_hom (cap hn
    (D.H.comp ⟨fun z => (multI z,u), multI.continuous.prodMk continuous_const⟩)
    (D.H.comp ⟨fun z => (z.1,a z.2), continuous_fst.prodMk (a.val.continuous.comp continuous_snd)⟩)
    (by
      intro t x hx
      change D.H (t,a x) = D.H (multI (t,1),u)
      rw [GenLoop.boundary a x hx, multI_one])) ?_ ?_ ?_)
  · intro x
    rw [cap_apply]
    change (if depth hn x ≤ 1 then D.H (multI (0,clip (depth hn x)),u)
       else D.H (0,a (spread n (1,x)))) = a (spread n (1,x))
    split_ifs with hx
    · rw [multI_zero_left, D.h0, GenLoop.boundary a _ (stretch_boundary hn hx)]
    · exact D.h0 _
  · intro x
    rw [cap_apply, lifted_apply]
    change (if depth hn x ≤ 1 then D.H (multI (1,clip (depth hn x)),u)
       else D.H (1,a (spread n (1,x)))) = _
    split_ifs
    · rw [multI_one_left]
    · exact D.h1 _
  · intro t x hx
    rw [cap_boundary _ _ _ _ _ hx]
    change D.H (multI (t,0),u) = u
    rw [multI_zero, D.h0]
lemma weak_deform (D : Deform r) : IsWeakHomotopyEquivalence r := by
  constructor
  · have join (x : U) : Joined x (D.s (r x)) :=
      ⟨{ toContinuousMap := ⟨fun t => D.H (t,x), D.H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
          source' := D.h0 x, target' := D.h1 x }⟩
    constructor
    · intro x y h
      induction x using Quot.inductionOn with
      | _ x =>
        induction y using Quot.inductionOn with
        | _ y =>
          change (Quotient.mk (pathSetoid V) (r x)) = Quotient.mk (pathSetoid V) (r y) at h
          exact Quot.sound ((join x).trans (((Quotient.exact h : Joined (r x) (r y)).map D.s.continuous).trans (join y).symm))
    · intro y
      induction y using Quot.inductionOn with
      | _ y =>
        refine ⟨Quot.mk Joined (D.s y), ?_⟩
        change Quot.mk Joined (r (D.s y)) = Quot.mk Joined y
        rw [D.rs]
  · intro u n hn
    constructor
    · intro a b h
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b =>
          exact Quotient.sound ((deform_loop D u hn a).trans
            ((lift_rel D u hn (Quotient.exact h)).trans (deform_loop D u hn b).symm))
    · intro a
      induction a using Quotient.inductionOn with
      | _ a =>
        refine ⟨Quotient.mk _ (lifted D u hn a), ?_⟩
        change Quotient.mk _ (mapGenLoop r u (lifted D u hn a)) = Quotient.mk _ a
        rw [lift_image]
        exact Quotient.sound (stretch_hom a).symm
end

lemma bij_cancel {U V W : Type*} {k : U → V} {l : V → W} (hl : Function.Bijective l) :
    Function.Bijective (l ∘ k) ↔ Function.Bijective k := by
  constructor
  · intro h
    refine ⟨fun _ _ eq => h.1 (congrArg l eq), fun y => ?_⟩
    obtain ⟨x, hx⟩ := h.2 (l y)
    exact ⟨x, hl.1 hx⟩
  · intro h
    exact hl.comp h

section
variable {U V W : Type*} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
lemma pc_comp (g : C(U,V)) (f : C(V,W)) :
    mapPathComponents (f.comp g) = mapPathComponents f ∘ mapPathComponents g := by
  funext x
  induction x using Quot.inductionOn with
  | _ x => rfl
lemma hg_comp (g : C(U,V)) (f : C(V,W)) (x : U) (n : ℕ) :
    mapHomotopyGroup (f.comp g) x n = mapHomotopyGroup f (g x) n ∘ mapHomotopyGroup g x n := by
  funext y
  induction y using Quotient.inductionOn with
  | _ y => rfl
lemma weak_cancel (g : C(U,V)) (f : C(V,W)) (hf : IsWeakHomotopyEquivalence f) :
    IsWeakHomotopyEquivalence (f.comp g) ↔ IsWeakHomotopyEquivalence g := by
  unfold IsWeakHomotopyEquivalence
  simp only [pc_comp, hg_comp]
  exact and_congr (bij_cancel hf.1) (forall_congr' fun a => forall_congr' fun n =>
    forall_congr' fun hn => bij_cancel (hf.2 (g a) n hn))
lemma weak_comp (g : C(U,V)) (f : C(V,W)) (hg : IsWeakHomotopyEquivalence g)
    (hf : IsWeakHomotopyEquivalence f) : IsWeakHomotopyEquivalence (f.comp g) :=
  (weak_cancel g f hf).2 hg
lemma weak_iso (r : C(U,V)) (s : C(V,U)) (rs : ∀ v, r (s v) = v)
    (sr : ∀ u, s (r u) = u) : IsWeakHomotopyEquivalence r :=
  weak_deform ⟨s, ContinuousMap.snd, rs, fun _ => rfl, fun u => (sr u).symm, fun _ _ => rfl⟩
def hMap (e : U ≃ₜ V) : C(U,V) := ⟨e,e.continuous⟩
lemma weak_pre_iso (f : C(V,W)) (e : U ≃ₜ V) :
    IsWeakHomotopyEquivalence (f.comp (hMap e)) ↔ IsWeakHomotopyEquivalence f := by
  constructor
  · intro h
    have hh := weak_comp (hMap e.symm) (f.comp (hMap e))
      (weak_iso _ (hMap e) e.symm_apply_apply e.apply_symm_apply) h
    have he : (f.comp (hMap e)).comp (hMap e.symm) = f := by
      apply ContinuousMap.ext
      intro x
      change f (e (e.symm x)) = f x
      rw [e.apply_symm_apply]
    rwa [he] at hh
  · intro h
    exact weak_comp (hMap e) f
      (weak_iso _ (hMap e.symm) e.apply_symm_apply e.symm_apply_apply) h
end

noncomputable def line : C(J × (J × J), J) :=
  ⟨fun x => clip ((1-x.1.val) * x.2.1.val + x.1.val * x.2.2.val), clip.continuous.comp (by fun_prop)⟩
@[simp] lemma line_zero (a b : J) : line (0,a,b) = a := by
  change clip ((1-0) * a.val + 0 * b.val) = a
  simp
@[simp] lemma line_one (a b : J) : line (1,a,b) = b := by
  change clip ((1-1) * a.val + 1 * b.val) = b
  simp
@[simp] lemma line_self (t a : J) : line (t,a,a) = a := by
  change clip ((1-t.val) * a.val + t.val * a.val) = a
  rw [show (1-t.val) * a.val + t.val * a.val = a.val by ring, clip_val]

section
variable {U : Type*} [TopologicalSpace U]
noncomputable def hfRet (g : C(U,J)) (b : J) : C(HomotopyFiber g b,U) :=
  ⟨fun x => x.val.1, continuous_fst.comp continuous_subtype_val⟩
noncomputable def hfSec (g : C(U,J)) (b : J) : C(U,HomotopyFiber g b) := by
  let f : C(U × J,J) := ⟨fun z => line (z.2,g z.1,b), line.continuous.comp (by fun_prop)⟩
  have hp (u : U) : (f.curry u) 0 = g u ∧ (f.curry u) 1 = b := by
    change line (0,g u,b) = _ ∧ line (1,g u,b) = _
    simp
  exact ⟨fun u => ⟨(u,f.curry u),hp u⟩, (continuous_id.prodMk f.curry.continuous).subtype_mk _⟩
noncomputable def hfRaw (g : C(U,J)) (b : J) : C((J × HomotopyFiber g b) × J,J) :=
  ⟨fun z => line (z.1.1,z.1.2.val.2 z.2,line (z.2,g z.1.2.val.1,b)), by
    apply line.continuous.comp
    apply continuous_fst.fst.prodMk
    apply Continuous.prodMk
    · fun_prop
    · exact line.continuous.comp (by fun_prop)⟩
noncomputable def hfFlow (g : C(U,J)) (b : J) : C(J × HomotopyFiber g b, HomotopyFiber g b) := by
  have hp (z : J × HomotopyFiber g b) : ((hfRaw g b).curry z) 0 = g z.2.val.1 ∧
      ((hfRaw g b).curry z) 1 = b := by
    change line (z.1,z.2.val.2 0,line (0,g z.2.val.1,b)) = _ ∧
      line (z.1,z.2.val.2 1,line (1,g z.2.val.1,b)) = _
    rw [z.2.property.1,z.2.property.2]
    simp
  exact ⟨fun z => ⟨(z.2.val.1, (hfRaw g b).curry z),hp z⟩,
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (hfRaw g b).curry.continuous).subtype_mk _⟩
lemma hfFlow_zero (g : C(U,J)) (b : J) (z : HomotopyFiber g b) : hfFlow g b (0,z) = z := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  · apply ContinuousMap.ext
    intro t
    exact line_zero _ _
lemma hfFlow_one (g : C(U,J)) (b : J) (z : HomotopyFiber g b) :
    hfFlow g b (1,z) = hfSec g b (hfRet g b z) := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  · apply ContinuousMap.ext
    intro t
    exact line_one _ _
lemma hfWeak (g : C(U,J)) (b : J) : IsWeakHomotopyEquivalence (hfRet g b) :=
  weak_deform ⟨hfSec g b, hfFlow g b, fun _ => rfl, hfFlow_zero g b, hfFlow_one g b, fun _ _ => rfl⟩
end

section
variable {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
variable (g : C(U,V))
abbrev MC := MappingCylinder g
noncomputable def cIn : C(U × J, MC g) :=
  ⟨fun a => Quot.mk (cylinderRel g) (.inl a), continuous_quot_mk.comp continuous_inl⟩
noncomputable def cTop : C(V, MC g) :=
  ⟨fun a => Quot.mk (cylinderRel g) (.inr a), continuous_quot_mk.comp continuous_inr⟩
@[simp] lemma glue (a : U) : cIn g (a,1) = cTop g (g a) := Quot.sound ⟨a,rfl,rfl⟩
noncomputable def cRet : C(MC g,V) :=
  ⟨Quot.lift (Sum.elim (fun a => g a.1) id) (by rintro _ _ ⟨a,rfl,rfl⟩; rfl),
    continuous_quot_lift _ ((g.continuous.comp continuous_fst).sumElim continuous_id)⟩
noncomputable def cFlow : J × MC g → MC g := fun tz =>
  Quot.lift (fun u => Sum.elim (fun a => cIn g (a.1,line (tz.1,a.2,1))) (cTop g) u)
    (by rintro _ _ ⟨a,rfl,rfl⟩; change cIn g (a,line (tz.1,1,1)) = cTop g (g a); rw [line_self, glue]) tz.2
lemma cFlow_cont : Continuous (cFlow g) := by
  apply (isQuotientMap_quot_mk (r := cylinderRel g)).continuous_lift_prod_right
  let L : J × (U × J) → MC g := fun z => cIn g (z.2.1, line (z.1,z.2.2,1))
  let R : J × V → MC g := fun z => cTop g z.2
  have hL : Continuous L := (cIn g).continuous.comp
      (continuous_snd.fst.prodMk (line.continuous.comp (by fun_prop)))
  have hR : Continuous R := (cTop g).continuous.comp continuous_snd
  convert ((hL.sumElim hR).comp (Homeomorph.prodSumDistrib (X := J) (Y := U × J) (Z := V)).continuous) using 1
  funext z
  rcases z with ⟨t,a | v⟩ <;> rfl
lemma cFlow_zero (z : MC g) : cFlow g (0,z) = z := by
  induction z using Quot.inductionOn with
  | _ z =>
    cases z with
    | inl a =>
      change cIn g (a.1,line (0,a.2,1)) = cIn g a
      rw [line_zero]
    | inr b => rfl
lemma cFlow_one (z : MC g) : cFlow g (1,z) = cTop g (cRet g z) := by
  induction z using Quot.inductionOn with
  | _ z =>
    cases z with
    | inl a =>
      change cIn g (a.1,line (1,a.2,1)) = cTop g (g a.1)
      rw [line_one, glue]
    | inr b => rfl
lemma cFlow_ret (t : J) (z : MC g) : cRet g (cFlow g (t,z)) = cRet g z := by
  induction z using Quot.inductionOn with
  | _ z => cases z <;> rfl
lemma cWeak : IsWeakHomotopyEquivalence (cRet g) :=
  weak_deform ⟨cTop g, ⟨cFlow g,cFlow_cont g⟩, fun _ => rfl, cFlow_zero g, cFlow_one g, cFlow_ret g⟩
noncomputable def slice (b : J) : C(U, StrictFiber (cylinderProjection g) b) :=
  ⟨fun a => ⟨cIn g (a,b), rfl⟩,
    (cIn g).continuous.comp (continuous_id.prodMk continuous_const) |>.subtype_mk _⟩
noncomputable def topSlice : C(V, StrictFiber (cylinderProjection g) 1) :=
  ⟨fun a => ⟨cTop g a,rfl⟩, (cTop g).continuous.subtype_mk _⟩
lemma topSlice_inverse (z : StrictFiber (cylinderProjection g) 1) :
    topSlice g (cRet g z.val) = z := by
  rcases z with ⟨z,hz⟩
  apply Subtype.ext
  induction z using Quot.inductionOn with
  | _ z =>
    cases z with
    | inl a =>
      change a.2 = 1 at hz
      change cTop g (g a.1) = cIn g a
      rw [← glue]
      congr 1
      exact Prod.ext rfl hz.symm
    | inr b => rfl
noncomputable def cOpen (s : Set U) : Set (MC g) :=
  fun z => Quot.lift (fun u => Sum.elim (fun a : U × J => a.1 ∈ s ∧ a.2 ≠ 1) (fun _ : V => False) u)
    (by rintro _ _ ⟨a,rfl,rfl⟩; exact propext (by simp)) z
lemma cOpen_isOpen {s : Set U} (hs : IsOpen s) : IsOpen (cOpen g s) := by
  apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  refine ⟨?_, isOpen_empty⟩
  exact (hs.preimage continuous_fst).inter ((isOpen_ne (x := (1 : J))).preimage continuous_snd)
lemma slice_mem {b : J} (hb : b ≠ 1) (s : Set U) (a : U) :
    (slice g b a).val ∈ cOpen g s ↔ a ∈ s := by
  change (a ∈ s ∧ b ≠ 1) ↔ a ∈ s
  simp [hb]
lemma slice_bij (b : J) (hb : b ≠ 1) : Function.Bijective (slice g b) := by
  constructor
  · intro a a' h
    have ha : (slice g b a).val ∈ cOpen g {a} := (slice_mem g hb {a} a).2 rfl
    rw [h] at ha
    exact ((slice_mem g hb {a} a').1 ha).symm
  · rintro ⟨z,hz⟩
    induction z using Quot.inductionOn with
    | _ z =>
      cases z with
      | inl a =>
        change a.2 = b at hz
        refine ⟨a.1, Subtype.ext ?_⟩
        change cIn g (a.1,b) = cIn g a
        exact congrArg (cIn g) (Prod.ext rfl hz.symm)
      | inr d => exact (hb hz.symm).elim
noncomputable def sliceHomeo (b : J) (hb : b ≠ 1) : U ≃ₜ StrictFiber (cylinderProjection g) b where
  toEquiv := Equiv.ofBijective (slice g b) (slice_bij g b hb)
  continuous_toFun := (slice g b).continuous
  continuous_invFun := by
    let e := Equiv.ofBijective (slice g b) (slice_bij g b hb)
    change Continuous e.symm
    apply continuous_def.mpr
    intro s hs
    have he : e.symm ⁻¹' s = Subtype.val ⁻¹' cOpen g s := by
      ext z
      obtain ⟨a, rfl⟩ := e.surjective z
      change e.symm (e a) ∈ s ↔ (slice g b a).val ∈ cOpen g s
      rw [e.symm_apply_apply]
      exact (slice_mem g hb s a).symm
    rw [he]
    exact (cOpen_isOpen g hs).preimage continuous_subtype_val
noncomputable def strictRet (b : J) : C(StrictFiber (cylinderProjection g) b,V) :=
  ⟨fun z => cRet g z.val, (cRet g).continuous.comp continuous_subtype_val⟩
lemma weak_fiber_iff (b : J) :
    IsWeakHomotopyEquivalence (fiberComparison (cylinderProjection g) b) ↔
      IsWeakHomotopyEquivalence (strictRet g b) :=
  (weak_cancel _ _ (hfWeak (cylinderProjection g) b)).symm.trans
    (weak_cancel _ _ (cWeak g)).symm
lemma weak_strict_iff (b : J) (hb : b ≠ 1) :
    IsWeakHomotopyEquivalence (strictRet g b) ↔ IsWeakHomotopyEquivalence g := by
  have hh := weak_pre_iso (strictRet g b) (sliceHomeo g b hb)
  have he : (strictRet g b).comp (hMap (sliceHomeo g b hb)) = g :=
    ContinuousMap.ext fun _ => rfl
  rw [he] at hh
  exact hh.symm
lemma weak_cylinder : IsWeakHomotopyEquivalence g ↔ IsQuasifibration (cylinderProjection g) := by
  constructor
  · intro h b
    apply (weak_fiber_iff g b).2
    by_cases hb : b = 1
    · subst b
      exact weak_iso _ (topSlice g) (fun _ => rfl) (topSlice_inverse g)
    · exact (weak_strict_iff g b hb).2 h
  · intro h
    exact (weak_strict_iff g 0 (by exact zero_ne_one)).1 ((weak_fiber_iff g 0).1 (h 0))
end
end OMS

theorem OMA.solution : type_of% @OMA.S_mo_194691.main := by
  intros
  apply OMS.weak_cylinder
