import OMAStatements.S_mo_339252

open Topology OMA.S_mo_339252
open scoped unitInterval
namespace OMA.Build
universe u
abbrev Q := ULift.{u} (Fin 2 → I)
abbrev T := AddCircle (1 : ℝ)
instance cubeConnected : ConnectedSpace Q.{u} := Function.Surjective.connectedSpace Equiv.ulift.symm.surjective continuous_uliftUp

section
open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicTopology
abbrev Zobj := AddCommGrpCat.of (ULift.{u} ℤ)
lemma detects (X : SSet.{u}) (k : X _⦋1⦌) (hk : X.δ 0 k = X.δ 1 k) (w : X _⦋1⦌ → ℤ) (hw : ∀ x : X _⦋2⦌, w (X.δ 0 x) - w (X.δ 1 x) + w (X.δ 2 x) = 0) (hwk : w k = 1) : ¬ Function.Surjective (fun a : ↥(X.homology (C := AddCommGrpCat.{u}) Zobj 1) => 2 • a) := by
  let R := Zobj.{u}
  let K := X.chainComplex (C := AddCommGrpCat.{u}) R
  let v : R ⟶ K.X 1 := X.ιChainComplex k
  let p : K.X 1 ⟶ R := Sigma.desc (fun x : X _⦋1⦌ => w x • 𝟙 R)
  have hp (x : X _⦋1⦌) : X.ιChainComplex x ≫ p = w x • 𝟙 R := by apply Sigma.ι_desc
  have hv : v ≫ K.d 1 0 = 0 := by
    rw [show v ≫ K.d 1 0 = _ from X.ιChainComplex_d R (n := 0) k]
    simp [Fin.sum_univ_two, hk]
  have hdp : K.d 2 1 ≫ p = 0 := by
    apply Sigma.hom_ext
    intro x
    change X.ιChainComplex x ≫ (X.chainComplex R).d (1+1) 1 ≫ p = _
    rw [← Category.assoc, X.ιChainComplex_d]
    simp [Fin.sum_univ_succ, Preadditive.add_comp, hp, ← add_assoc, ← sub_eq_add_neg]
    rw [← sub_smul, ← add_smul, hw, zero_smul]
    exact (comp_zero (f := X.ιChainComplex x) (Z := R)).symm
  let a := K.liftCycles' v 0 rfl hv ≫ K.homologyπ 1
  let b := K.homologyι 1 ≫ K.descOpcycles' p 2 rfl hdp
  have hab : a ≫ b = 𝟙 R := by simp [a, b, v, hp, hwk]
  intro hs
  obtain ⟨z, hz⟩ := hs (a (ULift.up 1))
  have h := congrArg b hz
  change b (2 • z) = (a ≫ b) (ULift.up 1) at h
  rw [hab, map_nsmul b.hom, two_nsmul] at h
  have e := congrArg ULift.down h
  change (b z).down + (b z).down = (1 : ℤ) at e
  omega
abbrev D (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))
lemma liftExists {n : ℕ} (f : C(D n, T)) : ∃ L : C(D n, ℝ), ∀ a, (L a : T) = f a := by
  let a : D n := stdSimplex.vertex 0
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (f a)
  have : ContractibleSpace (D n) := (convex_stdSimplex ℝ _).contractibleSpace ⟨a, a.property⟩
  have : LocallyPathConnectedSpace (D n) := (convex_stdSimplex ℝ _).locallyPathConnectedSpace
  obtain ⟨L, ⟨_, hL⟩, _⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts f a b hb
  exact ⟨L, congrFun hL⟩
lemma increments {A : Type} [TopologicalSpace A] [PreconnectedSpace A] (F L : C(A, ℝ)) (h : ∀ a, (F a : T) = (L a : T)) (a b : A) : ⌊F b⌋ - ⌊F a⌋ = ⌊L b⌋ - ⌊L a⌋ := by
  have hv : F a - L a ∈ AddSubgroup.zmultiples (1 : ℝ) := (QuotientAddGroup.eq_iff_sub_mem).mp (h a)
  obtain ⟨z, hz⟩ := hv
  simp at hz
  have hshift : (fun x => F x) = (fun x => L x + (z : ℝ)) := by
    apply (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq F.continuous (L.continuous.add continuous_const) _ a
    · change F a = L a + ↑z
      linarith
    · funext x
      change (F x : T) = ((L x + ↑z : ℝ) : T)
      rw [h x, AddCircle.coe_add]
      simp
  rw [congrFun hshift a, congrFun hshift b, Int.floor_add_intCast, Int.floor_add_intCast]
  omega
lemma circle_retract {Y : Type u} [TopologicalSpace Y] (s : C(T,Y)) (r : C(Y,T)) (hs : Function.LeftInverse r s) : ¬ HasRationalIntegralHomology Y 1 := by
  let X := TopCat.toSSet.obj (TopCat.of Y)
  let φ (n : ℕ) := TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)
  let face {n : ℕ} (i : Fin (n+2)) : C(D n, D (n+1)) := ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩
  have hface {n : ℕ} (i : Fin (n+2)) (x : X _⦋n+1⦌) (a : D n) : φ n (X.δ i x) a = φ (n+1) x (face i a) := rfl
  let v {n : ℕ} (i : Fin (n+1)) : D n := stdSimplex.vertex i
  have fv {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) : face i (v j) = v (i.succAbove j) := stdSimplex.map_vertex _ _
  let f : C(D 1, ℝ) := ⟨fun a => a.val 1, (continuous_apply _).comp continuous_subtype_val⟩
  let p : C(ℝ,T) := ⟨_, (AddCircle.isCoveringMap_coe (1:ℝ)).continuous⟩
  let k := (φ 1).symm (s.comp (p.comp f))
  let L {n : ℕ} (x : X _⦋n⦌) := (liftExists (r.comp (φ n x))).choose
  have hL {n : ℕ} (x : X _⦋n⦌) (a : D n) : (L x a : T) = r (φ n x a) := (liftExists (r.comp (φ n x))).choose_spec a
  let w (x : X _⦋1⦌) := ⌊L x (v 1)⌋ - ⌊L x (v 0)⌋
  intro h
  apply detects X k _ w _ _ (h 2 (by decide)).2
  · apply (φ 0).injective
    ext a
    have e : a = v 0 := Subsingleton.elim _ _
    rw [e, hface, hface, fv, fv]
    simp [k, f, p, v, stdSimplex.vertex, Fin.succAbove]
    exact congrArg s (AddCircle.coe_period (1:ℝ))
  · intro x
    have H (i : Fin 3) : w (X.δ i x) = ⌊L x (v (i.succAbove 1))⌋ - ⌊L x (v (i.succAbove 0))⌋ := by
      have h := increments (L (X.δ i x)) ((L x).comp (face i)) (fun a => (hL _ a).trans (hL x _).symm) (v 0) (v 1)
      simpa only [ContinuousMap.comp_apply, fv] using h
    rw [H, H, H]
    let g (i : Fin 3) := ⌊L x (v i)⌋
    change (g 2 - g 1) - (g 2 - g 0) + (g 1 - g 0) = 0
    omega
  · have h := increments (L k) f (fun a => (hL k a).trans (by simpa [k, p] using hs (p (f a)))) (v 0) (v 1)
    change _ - _ = _
    rw [h]
    norm_num [f, v, stdSimplex.vertex]
set_option maxHeartbeats 600000 in
lemma cubeRat (n : ℕ) (hn : 0 < n) : HasRationalIntegralHomology Q.{u} n := by
  let X := TopCat.of Q.{u}
  let Y := TopCat.of PUnit.{u+1}
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let F : TopCat.{u} ⥤ AddCommGrpCat.{u} := (singularHomologyFunctor AddCommGrpCat.{u} n).obj R
  let a : X ⟶ Y := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let b : Y ⟶ X := TopCat.ofHom (ContinuousMap.const _ (ULift.up (fun _ : Fin 2 => (0 : I))))
  let H : TopCat.Homotopy (a ≫ b) (𝟙 X) := {
    toFun := fun p => ⟨fun i => p.1 * p.2.down i⟩
    continuous_toFun := continuous_uliftUp.comp (continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp (continuous_uliftDown.comp continuous_snd)))
    map_zero_left := fun x => ULift.ext _ _ (funext fun i => zero_mul _)
    map_one_left := fun x => ULift.ext _ _ (funext fun i => one_mul _) }
  have hH : F.map (a ≫ b) = F.map (𝟙 X) := H.congr_homologyMap_singularChainComplexFunctor R n
  have hz : IsZero (F.obj Y) := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{u} n R Y hn.ne'
  rw [F.map_comp, F.map_id, hz.eq_of_tgt (F.map a) 0, zero_comp] at hH
  have hall (z : F.obj X) : z = 0 := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hH.symm) z
  change ∀ m : ℕ, 0 < m → Function.Bijective (fun z : F.obj X => m • z)
  intro m _
  constructor
  · exact fun x y _ => (hall x).trans (hall y).symm
  · exact fun x => ⟨0,(smul_zero m).trans (hall x).symm⟩
end

open Set Filter Metric
lemma finiteCharts {Y : Type u} [TopologicalSpace Y] {P : Type} [Finite P] (d : P → ℕ) (c : Y → P) (f : (p : P) → C((Fin (d p) → ℝ),Y)) (g : (p : P) → C(Y,(Fin (d p) → ℝ))) (h1 : ∀ p x, x ∈ ball 0 1 → g p (f p x) = x ∧ c (f p x) = p) (h2 : ∀ y, f (c y) (g (c y) y) = y ∧ g (c y) y ∈ ball 0 1) (h3 : ∀ p x, x ∈ sphere 0 1 → d (c (f p x)) < d p) : Nonempty (CWComplex (univ : Set Y)) := by
  classical
  let A (n : ℕ) := ULift.{u} {p : P // d p = n}
  let m (p : P) : PartialEquiv (Fin (d p) → ℝ) Y := {
    toFun := f p, invFun := g p, source := ball 0 1, target := {y | c y = p},
    map_source' := fun _ h => (h1 p _ h).2, map_target' := fun {y} (h : c y = p) => h ▸ (h2 y).2,
    left_inv' := fun _ h => (h1 p _ h).1, right_inv' := fun {y} (h : c y = p) => h ▸ (h2 y).1 }
  let M (n : ℕ) (a : A n) : PartialEquiv (Fin n → ℝ) Y := a.down.property ▸ m a.down.val
  have cellmem (y : Y) : y ∈ M (d (c y)) ⟨⟨c y,rfl⟩⟩ '' closedBall 0 1 := ⟨_, ball_subset_closedBall (h2 y).2, (h2 y).1⟩
  refine ⟨CWComplex.mkFinite univ A M ?_ (fun n => by dsimp [A]; infer_instance) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · obtain ⟨b, hb⟩ := (Set.finite_range d).bddAbove
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    exact ⟨fun a => by have := hb (mem_range_self a.down.val); have := a.down.property; omega⟩
  · rintro n ⟨⟨p,rfl⟩⟩; rfl
  · rintro n ⟨⟨p,rfl⟩⟩; exact (f p).continuous.continuousOn
  · rintro n ⟨⟨p,rfl⟩⟩; exact (g p).continuous.continuousOn
  · rintro ⟨_,⟨⟨p,rfl⟩⟩⟩ _ ⟨_,⟨⟨q,rfl⟩⟩⟩ _ hn
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ ⟨z,hz,e⟩
    change f q z = f p x at e
    have hpq := ((h1 q z hz).2.symm.trans (congrArg c e)).trans (h1 p x hx).2
    cases hpq
    exact hn rfl
  · rintro _ ⟨⟨p,rfl⟩⟩ x hx
    exact mem_iUnion.mpr ⟨d (c (f p x)), mem_iUnion.mpr ⟨h3 p x hx, mem_iUnion.mpr ⟨⟨⟨_,rfl⟩⟩, cellmem (f p x)⟩⟩⟩
  · exact eq_univ_of_forall fun y => mem_iUnion.mpr ⟨d (c y), mem_iUnion.mpr ⟨⟨⟨c y,rfl⟩⟩,cellmem y⟩⟩
lemma coord : ∃ (f : C(ℝ,I)) (g : C(I,ℝ)), (∀ t, g (f t) = max (-1) (min 1 t)) ∧ (∀ x, f (g x) = x) ∧ (∀ x, |g x| < 1 ↔ x ≠ 0 ∧ x ≠ 1) := by
  let f (t : ℝ) := Set.projIcc 0 1 (by norm_num : (0:ℝ) ≤ 1) ((t+1)/2)
  let g (x : I) : ℝ := 2*x-1
  refine ⟨⟨f, by fun_prop⟩, ⟨g, by fun_prop⟩, ?_, ?_, ?_⟩ <;> intro t
  · change 2 * (max 0 (min 1 ((t+1)/2))) - 1 = _
    grind
  · apply Subtype.ext
    change max 0 (min 1 ((2*(t:ℝ)-1+1)/2)) = (t:ℝ)
    have := t.property.1
    have := t.property.2
    grind
  · change |2*(t:ℝ)-1| < 1 ↔ _
    rw [abs_lt, ← unitInterval.coe_ne_zero, ← unitInterval.coe_ne_one]
    have := t.property.1
    have := t.property.2
    constructor <;> rintro ⟨h,j⟩ <;> constructor <;> grind
abbrev Pat := Fin 2 → Option Bool
lemma cubeCW : Nonempty (CWComplex (univ : Set Q.{u})) := by
  classical
  obtain ⟨f,g,hg,hf,hi⟩ := coord
  let tag (x : I) : Option Bool := if x = 0 then some false else if x = 1 then some true else none
  have tagN (x) : tag x = none ↔ |g x| < 1 := by by_cases h : x = 0 <;> by_cases k : x = 1 <;> simp [tag,hi,h,k]
  let V (p : Pat) := Finset.univ.filter (fun i => p i = none)
  have memV (p : Pat) (i : Fin 2) : i ∈ V p ↔ p i = none := by simp [V]
  let d (p : Pat) := (V p).card
  let e (p : Pat) : ↥(V p) ≃ Fin (d p) := Fintype.equivFinOfCardEq (by simp [d])
  let c (y : Q.{u}) (i : Fin 2) := tag (y.down i)
  let F (p : Pat) (z : Fin (d p) → ℝ) : Q.{u} := ⟨fun i => if h : i ∈ V p then f (z (e p ⟨i,h⟩)) else if p i = some false then 0 else 1⟩
  let G (p : Pat) (y : Q.{u}) (j : Fin (d p)) := g (y.down ((e p).symm j).val)
  have hF (p) : Continuous (F p) := by
    apply continuous_uliftUp.comp
    apply continuous_pi
    intro i
    by_cases h : i ∈ V p <;> simp only [h,dif_pos,dif_neg,not_false_eq_true]
    · exact f.continuous.comp (continuous_apply _)
    · exact continuous_const
  have hG (p) : Continuous (G p) := continuous_pi fun j => g.continuous.comp ((continuous_apply _).comp continuous_uliftDown)
  have balliff {n : ℕ} {z : Fin n → ℝ} : z ∈ ball 0 1 ↔ ∀ i, |z i| < 1 := by rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_one]; simp [Real.norm_eq_abs]
  have cbiff {n : ℕ} {z : Fin n → ℝ} : z ∈ closedBall 0 1 ↔ ∀ i, |z i| ≤ 1 := by simp [Metric.mem_closedBall, pi_norm_le_iff_of_nonneg, Real.norm_eq_abs]
  have gf {t} (h : |t| ≤ 1) : g (f t) = t := by rw [hg]; have := abs_le.mp h; grind
  have act p z (a : ↥(V p)) : (F p z).down a.val = f (z (e p a)) := by simp [F, a.property]
  have inact (p) z i (h : i ∉ V p) : c (F p z) i = p i := by
    have hn := mt (memV p i).2 h
    cases ha : p i with
    | none => contradiction
    | some b => cases b <;> simp [c, tag, F, h, ha]
  apply finiteCharts d c (fun p => ⟨F p, hF p⟩) (fun p => ⟨G p, hG p⟩)
  · intro p z hz
    have h := balliff.mp hz
    constructor
    · funext j
      change g ((F p z).down _) = _
      rw [act, Equiv.apply_symm_apply, gf (h j).le]
    · funext i
      by_cases a : i ∈ V p
      · rw [(memV p i).mp a]
        apply (tagN _).2
        change |g ((F p z).down i)| < 1
        rw [show (F p z).down i = _ from act p z ⟨i,a⟩, gf (h _).le]
        exact h _
      · exact inact p z i a
  · intro y
    constructor
    · apply ULift.ext; funext i
      by_cases a : i ∈ V (c y)
      · simp [F, G, a, hf]
      · have hn := mt (memV _ _).2 a
        change tag (y.down i) ≠ none at hn
        change (F (c y) (G (c y) y)).down i = y.down i
        simp only [F, dif_neg a, c]
        by_cases h : y.down i = 0 <;> by_cases h' : y.down i = 1 <;> simp_all [tag]
    · apply balliff.mpr
      intro j
      exact (tagN _).mp ((memV _ _).mp ((e (c y)).symm j).property)
  · intro p z hz
    have hsub : V (c (F p z)) ⊆ V p := by
      intro i h
      by_contra hn
      exact hn ((memV _ _).2 ((inact p z i hn).symm.trans ((memV _ _).1 h)))
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    have hcb := cbiff.mp (sphere_subset_closedBall hz)
    have hball : z ∈ ball 0 1 := by
      apply balliff.mpr
      intro j
      let a := (e p).symm j
      have ha : a.val ∈ V (c (F p z)) := by rw [show V (c (F p z)) = V p from heq]; exact a.property
      have h := (tagN _).mp ((memV _ _).mp ha)
      rw [act, gf (hcb _)] at h
      simpa [a] using h
    exact ne_of_lt (Metric.mem_ball.mp hball) (Metric.mem_sphere.mp hz)

lemma exists_free (X : Type u) [TopologicalSpace X] (b : X) : ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (j : C(X,G)), IsReducedFreeTopologicalGroup b j := by
  classical
  let A := {x : X // x ≠ b}
  let G := FreeGroup A
  let gen (x : X) : G := if h : x = b then 1 else FreeGroup.of ⟨x,h⟩
  let t := GroupTopology.coinduced gen
  letI : TopologicalSpace G := t.toTopologicalSpace
  letI : IsTopologicalGroup G := t.toIsTopologicalGroup
  let j : C(X,G) := ⟨gen, GroupTopology.coinduced_continuous gen⟩
  refine ⟨G, inferInstance, inferInstance, inferInstance, j, ?_, ?_⟩
  · simp [j, gen]
  · intro K _ tK _ f hf
    let l := FreeGroup.lift (fun a : A => f a.val)
    have e (x : X) : l (gen x) = f x := by by_cases h : x = b <;> simp [gen, l, h, hf]
    let t' : GroupTopology G := { toTopologicalSpace := TopologicalSpace.induced l tK, toIsTopologicalGroup := topologicalGroup_induced l }
    have hle : t ≤ t' := by
      apply sInf_le
      apply Continuous.coinduced_le
      apply continuous_induced_rng.mpr
      simpa only [Function.comp_def, e] using f.continuous
    let F : ContinuousMonoidHom G K := ⟨l, continuous_iff_le_induced.mpr hle⟩
    refine ⟨F, e, ?_⟩
    intro m hm
    apply ContinuousMonoidHom.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro a
    simpa [j, gen, a.property, F, l] using hm a.val
lemma component {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (M : Subgroup G) (hm : M.Normal) (hc : IsClosed (M : Set G)) : ∃ N : Subgroup G, N ≤ M ∧ N.Normal ∧ IsClosed (N : Set G) ∧ IsConnected (N : Set G) ∧ ∀ s : Set G, IsPreconnected s → 1 ∈ s → s ⊆ M → s ⊆ N := by
  let N := (Subgroup.connectedComponentOfOne M).map M.subtype
  have hn : (N : Set G) = connectedComponentIn (M : Set G) 1 := (connectedComponentIn_eq_image M.one_mem).symm
  have hc' : IsClosed (N : Set G) := hc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hN : IsConnected (N : Set G) := isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  have hsub : N ≤ M := by change (N : Set G) ⊆ M; rw [hn]; exact connectedComponentIn_subset _ _
  have hmax (s : Set G) (hs : IsPreconnected s) (h1 : 1 ∈ s) (hm : s ⊆ M) : s ⊆ N := hn ▸ hs.subset_connectedComponentIn h1 hm
  refine ⟨N,hsub,⟨?_⟩, hc',hN,hmax⟩
  intro a ha b
  let v (x : G) := b*x*b⁻¹
  have hv : Continuous v := by fun_prop
  apply hmax (v '' N) (hN.2.image _ hv.continuousOn) ⟨1,N.one_mem,by simp [v]⟩ _ ⟨a,ha,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hm.conj_mem x (hsub hx) b
lemma embed {X G : Type u} [TopologicalSpace X] (x : X) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (j : C(X,G)) (hj : IsReducedFreeTopologicalGroup x j) (N : Subgroup G) (s r : C(X,X)) (hs : s x = x) (hr : r x = x) (e : Function.LeftInverse r s) (hsN : ∀ a, j (s a) ∈ N) : ∃ h : ContinuousMonoidHom G N, IsEmbedding (fun g => h g) := by
  let S : C(X,N) := ⟨fun a => ⟨j (s a),hsN a⟩, (j.continuous.comp s.continuous).subtype_mk _⟩
  have sb : S x = 1 := Subtype.ext ((congrArg j hs).trans hj.1)
  obtain ⟨H,hH,_⟩ := hj.2 N S sb
  obtain ⟨R,hR,_⟩ := hj.2 G (j.comp r) (by simpa [hr] using hj.1)
  let val : ContinuousMonoidHom N G := ⟨N.subtype,continuous_subtype_val⟩
  let ret := R.comp val
  have hh : ret.comp H = ContinuousMonoidHom.id G := by
    apply (hj.2 G j hj.1).unique
    · intro a
      change R ((H (j a)).val) = j a
      rw [hH]
      exact (hR (s a)).trans (congrArg j (e a))
    · intro a; rfl
  have li : Function.LeftInverse ret H := fun g => DFunLike.congr_fun hh g
  exact ⟨H,li.isEmbedding ret.continuous H.continuous⟩
lemma splitCube : ∃ (q : I → I → Q.{u}) (cut : C(I,I)) (s r : C(Q.{u},Q.{u})), (Continuous (Function.uncurry q)) ∧ (∀ t v, (q t v).down 0 = t ∧ (q t v).down 1 = v) ∧ cut 0 = 0 ∧ cut 1 = 1 ∧ (∀ x, cut ((s x).down 0) = 0) ∧ (Function.LeftInverse r s) ∧ s (q 0 0) = q 0 0 ∧ r (q 0 0) = q 0 0 := by
  let q (a b : I) : Q.{u} := ⟨![a,b]⟩
  have hq : Continuous (Function.uncurry q) := by
    apply continuous_uliftUp.comp
    apply continuous_pi
    intro i; fin_cases i <;> first | exact continuous_fst | exact continuous_snd
  let P : ℝ → I := Set.projIcc 0 1 (by norm_num)
  have hp : Continuous P := by fun_prop
  let cut : C(I,I) := ⟨fun x => P (2*(x:ℝ)-1), by fun_prop⟩
  let s : C(Q.{u},Q.{u}) := ⟨fun x => q (P ((x.down 0:ℝ)/2)) (x.down 1), hq.comp (by fun_prop : Continuous (fun x : Q.{u} => (P ((x.down 0:ℝ)/2), x.down 1)))⟩
  let r : C(Q.{u},Q.{u}) := ⟨fun x => q (P (2*(x.down 0:ℝ))) (x.down 1), hq.comp (by fun_prop : Continuous (fun x : Q.{u} => (P (2*(x.down 0:ℝ)), x.down 1)))⟩
  refine ⟨q,cut,s,r,hq,fun _ _ => ⟨rfl,rfl⟩,?_ ,?_,?_,?_,?_,?_⟩
  · apply Subtype.ext; norm_num [cut,P,projIcc]
  · apply Subtype.ext; norm_num [cut,P,projIcc]
  · intro x
    apply Subtype.ext
    change max 0 (min 1 (2 * max 0 (min 1 ((x.down 0 : ℝ)/2)) - 1)) = 0
    have := (x.down 0).property.2; grind
  · intro x; apply ULift.ext; funext i; fin_cases i
    · apply Subtype.ext
      change max 0 (min 1 (2 * max 0 (min 1 ((x.down 0 : ℝ)/2)) )) = (x.down 0 : ℝ)
      have := (x.down 0).property.2; have := (x.down 0).property.1; grind
    · rfl
  all_goals apply ULift.ext; funext i; fin_cases i <;> apply Subtype.ext <;> norm_num [s,r,q,P,projIcc]
open MeasureTheory
lemma step_family : let E := Lp T 1 (volume : Measure I); ∃ (F : C(I × T,E)) (c : T →+ E), IsEmbedding c ∧ (∀ z, F (0,z) = 0) ∧ (∀ z, F (1,z) = c z) ∧ (∀ t, F (t,0) = 0) := by
  intro E
  let g (x : I) (c : T) : E := indicatorConstLp 1 (measurableSet_Iic (a := x)) (measure_ne_top _ _) c
  have hd (x : I) (c d : T) : dist (g x c) (g x d) = dist c d * (x:ℝ) := by
    rw [dist_eq_norm, dist_eq_norm]
    have e : g x c - g x d = g x (c-d) := indicatorConstLp_sub
    rw [e]
    change ‖indicatorConstLp 1 _ _ (c - d)‖ = _
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Measure.real, x.property.1]
  have hg (c : T) : Continuous (fun x => g x c) := by
    apply continuous_indicatorConstLp_set (by norm_num)
    intro x
    have eq (y : I) : symmDiff (Iic y) (Iic x) = uIoc y x := by ext a; simp [symmDiff, uIoc]; grind
    simp only [eq, unitInterval.volume_uIoc]
    simpa using ((continuous_const (y := x)).edist continuous_id).tendsto x
  have hc : Continuous (fun q : I × T => g q.1 q.2) := by
    apply continuous_prod_of_continuous_lipschitzWith' _ 1 _ hg
    intro x
    apply LipschitzWith.mk_one
    intro a b
    rw [hd]
    exact mul_le_of_le_one_right dist_nonneg x.property.2
  have hz (x : I) : g x 0 = 0 := by simp [g, indicatorConstLp]
  have add (x : I) (a b : T) : g x (a+b) = g x a + g x b := by simpa only [g] using (indicatorConstLp_add (p := 1) (hs := measurableSet_Iic (a := x)) (hμs := measure_ne_top volume _) (c := a) (c' := b)).symm
  let c : T →+ E := {toFun := g 1, map_zero' := hz 1, map_add' := add 1}
  refine ⟨⟨_, hc⟩, c, Isometry.isEmbedding (Isometry.of_dist_eq fun a b => by simpa [c] using hd 1 a b), ?_, fun _ => rfl, hz⟩
  intro z
  apply eq_of_dist_eq_zero
  change dist (g 0 z) 0 = 0
  simpa only [hz, show ((0 : I) : ℝ) = 0 from rfl, mul_zero] using hd 0 z 0
lemma groupData {E : Type} [NormedAddCommGroup E] (F : C(I × T,E)) (c : T →+ E) (hc : IsEmbedding c) (f0 : ∀ z, F (0,z) = 0) (f1 : ∀ z, F (1,z) = c z) (fz : ∀ t, F (t,0) = 0) (q : I → I → Q.{u}) (cut : C(I,I)) (hq : Continuous (Function.uncurry q)) (hv : ∀ t v, (q t v).down 0 = t ∧ (q t v).down 1 = v) (ct0 : cut 0 = 0) (ct1 : cut 1 = 1) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (j : C(Q.{u},G)) (hj : IsReducedFreeTopologicalGroup (q 0 0) j) : ∃ (M : Subgroup G) (l : C(I,G)) (r : C(M,T)), M.Normal ∧ IsClosed (M : Set G) ∧ (∀ y, cut (y.down 0) = 0 → j y ∈ M) ∧ l 0 = 1 ∧ l 1 = 1 ∧ ∀ t, ∃ ht : l t ∈ M, r ⟨l t, ht⟩ = ((t:ℝ):T) := by
  classical
  let f (x : Q.{u}) := F (cut (x.down 0), ((x.down 1 : ℝ) : T))
  have hf : Continuous f := by fun_prop
  let W := Multiplicative E
  let U := ULift.{u} W
  let f' : C(Q.{u},U) := ⟨fun x => ⟨Multiplicative.ofAdd (f x)⟩, continuous_uliftUp.comp hf⟩
  have hf' : f' (q 0 0) = 1 := by
    apply ULift.ext
    change f (q 0 0) = 0
    simp [f,(hv _ _).1,ct0, f0]
  obtain ⟨H, hH, _⟩ := hj.2 U f' hf'
  let p : G →* W := MulEquiv.ulift.toMonoidHom.comp H.toMonoidHom
  have hp : Continuous p := continuous_uliftDown.comp H.continuous
  have hpj (x) : p (j x) = Multiplicative.ofAdd (f x) := congrArg ULift.down (hH x)
  let C := c.toMultiplicative.range
  let M := C.comap p
  have hM (g : G) : g ∈ M ↔ ∃ a : T, c a = (p g).toAdd := Iff.rfl
  have hC : IsClosed (C : Set W) := (isCompact_range hc.continuous).isClosed
  have hcl : IsClosed (M : Set G) := hC.preimage hp
  let r (g : M) : T := (hM g.val).mp g.property |>.choose
  have hr (g : M) : c (r g) = (p g.val).toAdd := ((hM g.val).mp g.property).choose_spec
  have hrc : Continuous r := by
    apply hc.continuous_iff.mpr
    simp only [Function.comp_def, hr]
    exact hp.comp continuous_subtype_val
  let J (a b : I) := j (q a b)
  have hJ : Continuous (Function.uncurry J) := j.continuous.comp hq
  let l (t : I) := J 1 t * (J t 1)⁻¹ * J 0 1 * (J 0 t)⁻¹ * J t 0 * (J 1 0)⁻¹
  have hl : Continuous l := by
    unfold l
    exact (((((hJ.comp (continuous_const.prodMk continuous_id)).mul (hJ.comp (continuous_id.prodMk continuous_const)).inv).mul continuous_const).mul (hJ.comp (continuous_const.prodMk continuous_id)).inv).mul (hJ.comp (continuous_id.prodMk continuous_const))).mul continuous_const
  have hPJ (a b : I) : (p (J a b)).toAdd = F (cut a, ((b:ℝ) : T)) := by rw [show p (J a b) = _ from hpj _]; simp [f,(hv _ _).1,(hv _ _).2]
  have hloop (t : I) : (p (l t)).toAdd = c ((t:ℝ):T) := by
    simp only [l, map_mul, map_inv]
    change (p (J 1 t)).toAdd + -(p (J t 1)).toAdd + (p (J 0 1)).toAdd + -(p (J 0 t)).toAdd + (p (J t 0)).toAdd + -(p (J 1 0)).toAdd = _
    simp [hPJ,ct0,ct1,f0,f1,fz, AddCircle.coe_period]
  refine ⟨M,⟨l,hl⟩,⟨r,hrc⟩, inferInstance,hcl, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact (hM _).2 ⟨0, by simp [hpj, f,hy, f0]⟩
  · change l 0 = 1; simp [l, mul_assoc]
  · change l 1 = 1; simp [l, mul_assoc]
  · intro t
    have h := (hM (l t)).2 ⟨_,(hloop t).symm⟩
    exact ⟨h,hc.injective ((hr ⟨_,h⟩).trans (hloop t))⟩
lemma loopDescent {Y : Type u} [TopologicalSpace Y] (l : C(I,Y)) (h : l 0 = l 1) (r : C(Y,T)) (e : ∀ t : I, r (l t) = ((t:ℝ) : T)) : ∃ s : C(T,Y), Function.LeftInverse r s := by
  let f (t : ℝ) := l (Set.projIcc 0 1 (by norm_num) t)
  have hf : Continuous f := by fun_prop
  have he : f 0 = f 1 := by simpa [f] using h
  refine ⟨⟨_,AddCircle.liftIco_zero_continuous he hf.continuousOn⟩, ?_⟩
  intro y
  let z := AddCircle.equivIco (1:ℝ) 0 y
  have hz : z.val ∈ unitInterval := ⟨z.property.1, by simpa using z.property.2.le⟩
  change r (f z.val) = y
  exact (e _).trans (by simpa [projIcc_of_mem _ hz,z] using (AddCircle.coe_equivIco (y := y) (a := (0:ℝ))))
lemma refuteCube (hyp : ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (x : Q.{u}) (j : C(Q.{u},G)), IsReducedFreeTopologicalGroup x j → ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → IsConnected (N : Set G) → (∃ h : ContinuousMonoidHom G N, IsEmbedding (fun g => h g)) → HasRationalIntegralHomology N 1) : False := by
  obtain ⟨q,cut,s,r,hq,hv,ct0,ct1,cs,eli,hs,hr⟩ := splitCube.{u}
  obtain ⟨G,gG,tG,tg,j,hj⟩ := exists_free Q.{u} (q 0 0)
  obtain ⟨F,c,hc,f0,f1,fz⟩ := step_family
  obtain ⟨M,l,p,hn,hcl,hm,h0,h1,ht⟩ := groupData F c hc f0 f1 fz q cut hq hv ct0 ct1 G j hj
  obtain ⟨N,hsub,hn,hcl,hi,hmax⟩ := component M hn hcl
  have H := hmax (range (fun y => j (s y))) (isPreconnected_range (j.continuous.comp s.continuous)) ⟨q 0 0,(congrArg j hs).trans hj.1⟩ (range_subset_iff.mpr fun y => hm (s y) (cs y))
  have HL := hmax (range l) (isPreconnected_range l.continuous) ⟨0,h0⟩ (range_subset_iff.mpr fun t => (ht t).choose)
  let L : C(I,N) := ⟨fun t => ⟨l t, HL (mem_range_self _)⟩,l.continuous.subtype_mk _⟩
  let R : C(N,T) := ⟨fun z => p ⟨z.val, hsub z.property⟩, p.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  obtain ⟨S,hS⟩ := loopDescent L (Subtype.ext (h0.trans h1.symm)) R (fun t => (ht t).choose_spec)
  exact circle_retract S R hS (hyp G (q 0 0) j hj N hn hcl hi (embed _ j hj N s r hs hr eli fun y => H (mem_range_self y)))
end OMA.Build

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339252.main) := by
  intro h
  exact Build.refuteCube fun G _ _ _ x j hj N hn hc hi he => @h _ G _ _ Build.cubeConnected Build.cubeCW.some x _ _ _ j hj N hn hc hi he Build.cubeRat 1 (by decide)