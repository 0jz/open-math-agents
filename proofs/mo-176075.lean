import OMAStatements.S_mo_176075

open Set Filter Topology

namespace OMA.Example176075

abbrev A := ZMod 2
abbrev B := ℕ → A
abbrev H := B →ₜ+ A

instance : TopologicalSpace H := ⊥
instance : DiscreteTopology H := ⟨rfl⟩

structure G where
  a : A
  b : B
  h : H

def mulG (x y : G) : G := ⟨x.a + y.a + x.h y.b, x.b + y.b, x.h + y.h⟩
def invG (x : G) : G := ⟨-x.a + x.h x.b, -x.b, -x.h⟩
def oneG : G := ⟨0, 0, 0⟩

@[simp] lemma neg_eval (h : H) (b : B) : (-h) b = -(h b) := by
  rfl

instance : Group G where
  mul := mulG
  inv := invG
  one := oneG
  mul_assoc x y z := by
    change mulG (mulG x y) z = mulG x (mulG y z)
    simp only [mulG, G.mk.injEq, map_add, ContinuousAddMonoidHom.add_apply]
    exact ⟨by abel, add_assoc _ _ _, add_assoc _ _ _⟩
  one_mul x := by
    change mulG oneG x = x
    cases x
    simp [mulG, oneG]
  mul_one x := by
    change mulG x oneG = x
    cases x
    simp [mulG, oneG]
  inv_mul_cancel x := by
    change mulG (invG x) x = oneG
    simp only [mulG, invG, oneG, G.mk.injEq, neg_eval]
    exact ⟨by abel, neg_add_cancel _, neg_add_cancel _⟩

def coords (x : G) : A × B × H := (x.a, x.b, x.h)

instance : TopologicalSpace G := TopologicalSpace.induced coords inferInstance

lemma inducing : IsInducing coords := ⟨rfl⟩

lemma cont_a : Continuous G.a := continuous_fst.comp inducing.continuous
lemma cont_b : Continuous G.b := continuous_snd.fst.comp inducing.continuous
lemma cont_h : Continuous G.h := continuous_snd.snd.comp inducing.continuous

instance : T2Space G := (show IsEmbedding coords from ⟨inducing, by
  intro x y e
  cases x
  cases y
  simpa [coords] using e⟩).t2Space

lemma cont_eval : Continuous (fun p : B × H => p.2 p.1) :=
  continuous_prod_of_discrete_right.mpr fun h => h.continuous_toFun

instance : IsTopologicalGroup G where
  continuous_mul := by
    apply inducing.continuous_iff.mpr
    change Continuous (fun p : G × G =>
      (p.1.a + p.2.a + p.1.h p.2.b, p.1.b + p.2.b, p.1.h + p.2.h))
    exact (((cont_a.comp continuous_fst).add (cont_a.comp continuous_snd)).add
      (cont_eval.comp ((cont_b.comp continuous_snd).prodMk (cont_h.comp continuous_fst)))).prodMk
      (((cont_b.comp continuous_fst).add (cont_b.comp continuous_snd)).prodMk
        ((cont_h.comp continuous_fst).add (cont_h.comp continuous_snd)))
  continuous_inv := by
    apply inducing.continuous_iff.mpr
    change Continuous (fun x : G => (-x.a + x.h x.b, -x.b, -x.h))
    exact (cont_a.neg.add (cont_eval.comp (cont_b.prodMk cont_h))).prodMk
      (cont_b.neg.prodMk cont_h.neg)

lemma conjugate_b (g x : G) : (g * x * g⁻¹).b = x.b := by
  change g.b + x.b + -g.b = x.b
  abel

lemma conjugate_h (g x : G) : (g * x * g⁻¹).h = x.h := by
  change g.h + x.h + -g.h = x.h
  abel

lemma one_mem : (1 : G) ∈ S_mo_176075.invariantKernel G := by
  apply Set.mem_sInter.mpr
  intro V hV
  exact mem_of_mem_nhds hV.2.1

lemma kernel_coord {D : Type} [TopologicalSpace D] [DiscreteTopology D] [T2Space D]
    {f : G → D} (hf : Continuous f) (hc : ∀ g x : G, f (g * x * g⁻¹) = f x)
    {x : G} (hx : x ∈ S_mo_176075.invariantKernel G) : f x = f 1 := by
  let V := f ⁻¹' ({f 1} : Set D)
  have hv : IsClosed V ∧ V ∈ nhds (1 : G) ∧ ∀ g x : G, x ∈ V → g * x * g⁻¹ ∈ V := by
    refine ⟨isClosed_singleton.preimage hf, ?_, ?_⟩
    · exact ((isOpen_discrete _).preimage hf).mem_nhds (Set.mem_singleton _)
    · intro g y hy
      change f (g * y * g⁻¹) ∈ ({f 1} : Set D)
      rw [hc]
      exact hy
  exact Set.mem_singleton_iff.mp (Set.mem_sInter.mp hx V hv : x ∈ V)

lemma isolated : ∃ U : Set G, U ∈ nhds (1 : G) ∧
    S_mo_176075.invariantKernel G ∩ U = ({1} : Set G) := by
  let U := G.a ⁻¹' ({0} : Set A)
  have hu : IsOpen U := (isOpen_discrete _).preimage cont_a
  have he : (1 : G) ∈ U := Set.mem_singleton _
  refine ⟨U, hu.mem_nhds he, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, ha⟩
    have hb : x.b = 0 := by
      funext i
      exact kernel_coord ((continuous_apply i).comp cont_b)
        (fun g y => congrFun (conjugate_b g y) i) hx
    have hh : x.h = 0 := kernel_coord cont_h conjugate_h hx
    have ha' : x.a = 0 := Set.mem_singleton_iff.mp ha
    apply Set.mem_singleton_iff.mpr
    change x = ⟨0, 0, 0⟩
    cases x
    simp_all
  · intro hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨one_mem, he⟩

def ev (n : ℕ) : H where
  toFun b := b n
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_apply n

def delta (n : ℕ) : B := fun i => if n = i then 1 else 0

lemma tendsto_delta : Tendsto delta atTop (nhds (0 : B)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_atTop_of_eventually_const (i₀ := i+1)
  intro n hn
  simp [delta, show n ≠ i by omega]

lemma tendsto_step (a : A) : Tendsto (fun n => G.mk a (delta n) 0) atTop (nhds ⟨a, 0, 0⟩) := by
  apply inducing.tendsto_nhds_iff.mpr
  change Tendsto (fun n => (a, delta n, (0 : H))) atTop (nhds (a, (0 : B), (0 : H)))
  exact tendsto_const_nhds.prodMk_nhds (tendsto_delta.prodMk_nhds tendsto_const_nhds)

lemma step_conj (n : ℕ) : (G.mk 0 0 (ev n)) * (G.mk 0 (delta n) 0) *
    (G.mk 0 0 (ev n))⁻¹ = G.mk 1 (delta n) 0 := by
  change mulG (mulG ⟨0, 0, ev n⟩ ⟨0, delta n, 0⟩) (invG ⟨0, 0, ev n⟩) = _
  have hd : ev n (delta n) = 1 := by
    change (if n = n then 1 else 0) = (1 : A)
    simp
  simp [mulG, invG, hd]

lemma nontrivial_kernel : S_mo_176075.invariantKernel G ≠ ({1} : Set G) := by
  have hk : G.mk 1 0 0 ∈ S_mo_176075.invariantKernel G := by
    apply Set.mem_sInter.mpr
    intro V hV
    obtain ⟨hv, hn, hi⟩ := hV
    have h0 : ∀ᶠ n in atTop, G.mk 0 (delta n) 0 ∈ V := (tendsto_step 0) hn
    have h1 : ∀ᶠ n in atTop, G.mk 1 (delta n) 0 ∈ V := by
      filter_upwards [h0] with n hn'
      simpa only [step_conj] using hi (G.mk 0 0 (ev n)) _ hn'
    exact hv.mem_of_tendsto (tendsto_step 1) h1
  intro heq
  rw [heq] at hk
  have h := congrArg G.a (Set.mem_singleton_iff.mp hk)
  exact one_ne_zero (show (1 : A) = 0 from h)

universe u

lemma lift_kernel (x : ULift.{u} G) : x ∈ S_mo_176075.invariantKernel (ULift.{u} G) ↔
    x.down ∈ S_mo_176075.invariantKernel G := by
  have hd : Continuous (ULift.down : ULift.{u} G → G) := Homeomorph.ulift.continuous
  have hu : Continuous (ULift.up : G → ULift.{u} G) := Homeomorph.ulift.symm.continuous
  simp only [S_mo_176075.invariantKernel, Set.mem_sInter, Set.mem_ofPred_eq]
  constructor
  · intro hx V hV
    refine hx (ULift.down ⁻¹' V) ⟨hV.1.preimage hd, hd.continuousAt hV.2.1, ?_⟩
    intro g y hy
    exact hV.2.2 g.down y.down hy
  · intro hx V hV
    refine hx (ULift.up ⁻¹' V) ⟨hV.1.preimage hu, hu.continuousAt hV.2.1, ?_⟩
    intro g y hy
    exact hV.2.2 (ULift.up g) (ULift.up y) hy

lemma lift_eq_one (x : ULift.{u} G) : x = 1 ↔ x.down = 1 := by
  constructor
  · intro h
    exact congrArg ULift.down h
  · intro h
    exact congrArg ULift.up h

lemma lift_nontrivial : S_mo_176075.invariantKernel (ULift.{u} G) ≠ ({1} : Set (ULift.{u} G)) := by
  intro heq
  apply nontrivial_kernel
  ext x
  simpa only [heq, Set.mem_singleton_iff, lift_eq_one] using
    (lift_kernel (ULift.up x : ULift.{u} G)).symm

lemma lift_isolated : ∃ U : Set (ULift.{u} G), U ∈ nhds (1 : ULift.{u} G) ∧
    S_mo_176075.invariantKernel (ULift.{u} G) ∩ U = ({1} : Set (ULift.{u} G)) := by
  obtain ⟨U, hU, heq⟩ := isolated
  have hd : Continuous (ULift.down : ULift.{u} G → G) := Homeomorph.ulift.continuous
  refine ⟨ULift.down ⁻¹' U, hd.continuousAt hU, ?_⟩
  ext x
  have h := Set.ext_iff.mp heq x.down
  simpa only [Set.mem_inter_iff, lift_kernel, Set.mem_preimage, Set.mem_singleton_iff, lift_eq_one]
    using h

end OMA.Example176075

open OMA.Example176075

theorem OMA.solution : type_of% @OMA.S_mo_176075.main := by
  exact ⟨ULift G, inferInstance, inferInstance, inferInstance, inferInstance,
    lift_nontrivial, lift_isolated⟩
