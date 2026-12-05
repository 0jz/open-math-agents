import OMAStatements.S_mo_209608

noncomputable section
open OMA.S_mo_209608 Filter Set Topology TopologicalSpace
namespace HCProof
abbrev K := HilbertCube
abbrev E := RealContinuousMaps
abbrev D := E →L[ℝ] ℝ
abbrev W := WeakSpace ℝ E
def P := E
instance : TopologicalSpace P := pointwiseTopology
abbrev H := P ≃ₜ W
def pt (f : P) : E := f
def pmap (f : E) : P := f
def hval (e : H) (f : E) : E := e (pmap f)
def ctrl (e : H) {k : ℕ} (a : Fin k → K) (m b : ℕ) (d : D) :=
  ∀ f : E, (∀ i, |f (a i)| < 1 / (m + 1 : ℝ)) → |d (hval e f)| ≤ b
def piece (e : H) (k m b : ℕ) : Set D := {d | ∃ a : Fin k → K, ctrl e a m b d}
lemma wev (d : D) : Continuous (fun w : W => d ((toWeakSpace ℝ E).symm w)) := WeakBilin.eval_continuous _ _

lemma cylinder {X I : Type} (v : X → I → ℝ) (x : X) {s : Set X}
    (hs : s ∈ @nhds X (induced v inferInstance) x) :
    ∃ (k m : ℕ) (a : Fin k → I), ∀ y, (∀ i, |v y (a i) - v x (a i)| < 1 / (m + 1 : ℝ)) → y ∈ s := by
  classical
  rw [nhds_induced, nhds_pi] at hs
  obtain ⟨⟨J, r⟩, ⟨hj,hr⟩, h⟩ := ((hasBasis_pi (fun i : I => Metric.nhds_basis_ball (x := v x i))).comap v).mem_iff.mp hs
  letI := hj.fintype
  let a := (Fintype.equivFin J).symm
  have hp (i : J) := exists_nat_one_div_lt (hr i i.prop)
  choose u hu using hp
  let m := Finset.univ.sup u
  refine ⟨_,m,fun i => a i,fun y hy => h ?_⟩
  intro i hi
  let j : J := ⟨i,hi⟩
  have hz := hy (a.symm j)
  simp only [Equiv.apply_symm_apply] at hz
  apply Metric.mem_ball.mpr
  rw [Real.dist_eq]
  refine hz.trans_le (le_trans ?_ (hu j).le)
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right (Finset.le_sup (s := Finset.univ) (f := u) (Finset.mem_univ j)) 1

lemma coverP (e : H) (d : D) : ∃ k m b, d ∈ piece e k m b := by
  obtain ⟨b,hb⟩ := exists_nat_gt |d (hval e 0)|
  have C : Continuous (fun p : P => d (hval e (pt p))) := (wev d).comp e.continuous
  have hs := (isOpen_lt C.abs (continuous_const (y := (b : ℝ)))).mem_nhds (x := pmap 0) hb
  obtain ⟨k,m,a,ha⟩ := cylinder (fun (p : P) (i : K) => pt p i) (pmap 0) hs
  refine ⟨k,m,b,a,fun f hf => (ha (pmap f) ?_).le⟩
  simpa [pt,pmap] using hf

lemma closedRel (e : H) (k m b : ℕ) : IsClosed {p : (Fin k → K) × D | ctrl e p.1 m b p.2} := by
  unfold ctrl
  rw [setOf_forall]
  apply isClosed_iInter
  intro f
  have ho : IsOpen {p : (Fin k → K) × D | ∀ i, |f (p.1 i)| < 1 / (m + 1 : ℝ)} := by
    rw [setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((f.continuous.comp ((continuous_apply i).comp continuous_fst)).abs) continuous_const
  have hc : IsClosed {p : (Fin k → K) × D | |p.2 (hval e f)| ≤ b} := by
    apply isClosed_le _ continuous_const
    fun_prop
  convert ho.isClosed_compl.union hc using 1
  ext
  simp [imp_iff_not_or]
lemma closedP (e : H) (k m b : ℕ) : IsClosed (piece e k m b) := by
  convert isClosedMap_snd_of_compactSpace _ (closedRel e k m b) using 1
  ext d
  simp [piece, Set.mem_image]

def coord (i : ℕ) : E := ⟨fun x : K => (x i : ℝ), continuous_subtype_val.comp (continuous_apply i)⟩
lemma indep : LinearIndependent ℝ coord := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  let x : K := fun i => if i = j then 1 else 0
  have h := congrArg (fun (f : E) => f x) hg
  simpa [ContinuousMap.sum_apply, x, coord, Finset.sum_ite_eq', hj, apply_ite] using h
lemma kernels {k : ℕ} (a : Fin k → D) : ∃ v : E, v ≠ 0 ∧ ∀ i, a i v = 0 := by
  let L := LinearMap.pi (fun i => (a i).toLinearMap)
  by_contra! h
  have hi : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro v hv
    by_contra hn
    obtain ⟨i,hh⟩ := h v hn
    exact hh (congrFun hv i)))
  have hf := FiniteDimensional.of_injective L hi
  have hfin := indep.finite
  exact _root_.not_finite ℕ
lemma hyper (v : E) (hv : v ≠ 0) : Dense {d : D | d v ≠ 0} := by
  let S := LinearMap.ker (ContinuousLinearMap.apply ℝ ℝ v : D →L[ℝ] ℝ).toLinearMap
  change Dense (S : Set D)ᶜ
  rw [dense_iff_closure_eq,closure_compl]
  suffices interior (S : Set D) = ∅ by simp [this]
  rw [← not_nonempty_iff_eq_empty]
  intro h
  have ht := S.eq_top_of_nonempty_interior' h
  obtain ⟨g,hg,hgv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  have hm : g ∈ S := ht.symm ▸ Submodule.mem_top
  change g v = 0 at hm
  exact (norm_ne_zero_iff.mpr hv) (by simpa using hgv.symm.trans hm)
lemma fiber (e : H) {k : ℕ} (a : Fin k → K) (m b : ℕ) : Dense {d : D | ¬ ctrl e a m b d} := by
  let U : Set P := {p | ∀ i, |pt p (a i)| < 1 / (m + 1 : ℝ)}
  have ho : IsOpen U := by
    dsimp [U]
    rw [setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt _ continuous_const
    apply Continuous.abs
    exact (continuous_apply (a i)).comp (continuous_induced_dom (f := fun p : P => (pt p : K → ℝ)))
  let w := e (pmap 0)
  have hw : e.symm ⁻¹' U ∈ 𝓝 w := (ho.preimage e.symm.continuous).mem_nhds (by
    change e.symm (e (pmap 0)) ∈ U
    rw [e.symm_apply_apply]
    intro i
    change |(0 : ℝ)| < _
    rw [abs_zero]
    positivity)
  obtain ⟨l,j,t,ht⟩ := cylinder (fun (x : W) (v : D) => v ((toWeakSpace ℝ E).symm x)) w hw
  obtain ⟨v,hv,h⟩ := kernels t
  apply (hyper v hv).mono
  intro d hd hc
  have hy (c : ℝ) : |d (hval e 0) + c * d v| ≤ b := by
    let y : E := hval e 0 + c • v
    have hh : e.symm (toWeakSpace ℝ E y) ∈ U := ht _ (by
      intro i
      change |t i (hval e 0 + c • v) - t i (hval e 0)| < _
      simp [h]; positivity)
    have H := hc (pt (e.symm (toWeakSpace ℝ E y))) hh
    change |d ((toWeakSpace ℝ E).symm (e (e.symm (toWeakSpace ℝ E y))))| ≤ _ at H
    simpa [y] using H
  change d v ≠ 0 at hd
  have hz := hy (((b : ℝ) + 1 - d (hval e 0)) / d v)
  rw [div_mul_cancel₀ _ hd] at hz
  linarith [le_abs_self (d (hval e 0) + ((b : ℝ) + 1 - d (hval e 0)))]

lemma jointAux {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {y : ℕ → X} {x : X}
    (hy : ∀ v : StrongDual ℝ X, Tendsto (fun n => v (y n)) atTop (𝓝 (v x))) {u : ℕ → StrongDual ℝ X} {d : StrongDual ℝ X} (hu : Tendsto u atTop (𝓝 d)) : Tendsto (fun n => u n (y n)) atTop (𝓝 (d x)) := by
  let F := NormedSpace.inclusionInDoubleDualLi (E := X) ℝ
  obtain ⟨M,hM⟩ := banach_steinhaus (g := fun n => F (y n)) (fun v => by
    change ∃ C : ℝ, ∀ n, ‖v (y n)‖ ≤ C
    simpa only [bddAbove_def,forall_mem_range] using (hy v).norm.bddAbove_range)
  have hb (n) : ‖y n‖ ≤ M := (F.norm_map (y n)) ▸ hM n
  have hu' : Tendsto (fun n => ‖u n - d‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hu
  have h0 := squeeze_zero_norm (fun n => ((u n - d).le_opNorm (y n)).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))) (by simpa using hu'.mul_const M)
  simpa only [ContinuousLinearMap.sub_apply, sub_add_cancel, zero_add] using h0.add (hy d)
lemma joint (e : H) {g : ℕ → E} {f : E} (hp : ∀ x : K, Tendsto (fun n => g n x) atTop (𝓝 (f x))) {u : ℕ → D} {d : D} (hu : Tendsto u atTop (𝓝 d)) : Tendsto (fun n => u n (hval e (g n))) atTop (𝓝 (d (hval e f))) := by
  have hp' : Tendsto (fun n => pmap (g n)) atTop (𝓝 (pmap f)) := by
    rw [show 𝓝 (pmap f) = comap (fun (p : P) (x : K) => (show E from p) x) (𝓝 (fun x => f x)) from nhds_induced .., tendsto_comap_iff]
    exact tendsto_pi_nhds.mpr hp
  exact jointAux (X := E) (y := fun n => hval e (g n)) (x := hval e f) (fun v => ((wev v).comp e.continuous).continuousAt.tendsto.comp hp') hu

lemma cut {X : Type} [TopologicalSpace X] [MetrizableSpace X] {z : X} {y : ℕ → X} (hy : Tendsto y atTop (𝓝 z)) (hn : ∀ n, y n ≠ z) : ∃ u : ℕ → C(X,ℝ), (∀ n, u n (y n) = 0) ∧ (∀ n x, |u n x| ≤ 1) ∧ ∀ x, ∀ᶠ n in atTop, u n x = 1 := by
  letI := metrizableSpaceMetric X
  let u (n : ℕ) : C(X,ℝ) := ⟨fun x => min 1 (dist x (y n) / dist z (y n)), continuous_const.min ((continuous_id.dist continuous_const).div_const _)⟩
  refine ⟨u,fun n => by simp [u], fun n x => ?_, fun x => ?_⟩
  · change |min 1 _| ≤ 1
    rw [abs_of_nonneg (le_min zero_le_one (div_nonneg dist_nonneg dist_nonneg))]
    exact min_le_left ..
  · have hz (n) : 0 < dist z (y n) := dist_pos.mpr (hn n).symm
    by_cases he : x = z
    · subst x
      exact Eventually.of_forall fun n => by simp [u,(hz n).ne']
    · have ha : Tendsto (fun n => dist z (y n)) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := z)).dist hy
      have hb := (tendsto_const_nhds (x := x)).dist hy
      filter_upwards [ha.eventually_lt hb (dist_pos.mpr he)] with n hh
      change min _ _ = _
      exact min_eq_left ((one_le_div (hz n)).mpr hh.le)
lemma reduceP (e : H) {k m b : ℕ} {a : ℕ → Fin (k+1) → K} {z : Fin (k+1) → K} {u : ℕ → D} {d : D} (ha : Tendsto a atTop (𝓝 z)) (hu : Tendsto u atTop (𝓝 d)) (hc : ∀ n, ctrl e (a n) m b (u n)) (i : Fin (k+1)) (hi : ∀ n, a n i ≠ z i) : d ∈ piece e k m b := by
  obtain ⟨w,hw,hb,he⟩ := cut ((tendsto_pi_nhds.mp ha) i) hi
  refine ⟨z ∘ i.succAbove, fun f hf => ?_⟩
  let g (n : ℕ) := w n * f
  have hg (x : K) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he x] with n hn
    simp [g,hn]
  apply le_of_tendsto (joint e hg hu).abs
  have hh (j : Fin k) : ∀ᶠ n in atTop, |f (a n (i.succAbove j))| < 1 / (m + 1 : ℝ) :=
    ((f.continuous.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp ha) (i.succAbove j))).abs).eventually_lt_const (hf j)
  filter_upwards [eventually_all.mpr hh] with n hn
  apply hc n (g n)
  intro t
  by_cases ht : t = i
  · subst t; simp [g,hw]; positivity
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ht
    change |w n _ * f _| < _
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hb n _)) (hn j)

lemma pickSeq {X Y : Type} [TopologicalSpace Y] [PseudoMetrizableSpace Y] (R : X → Y → Prop) (hc : ∀ x, IsClosed {y | R x y}) (hd : ∀ x, Dense {y | ¬ R x y}) (d : Y) (h : d ∈ interior {y | ∃ x, R x y}) : ∃ (a : ℕ → X) (u : ℕ → Y), Function.Injective a ∧ Tendsto u atTop (𝓝 d) ∧ ∀ n, R (a n) (u n) := by
  classical
  letI := pseudoMetrizableSpacePseudoMetric Y
  have aux (l : List X) {s : Set Y} (ho : IsOpen s) (hn : s.Nonempty) : ∃ y ∈ s, ∀ x ∈ l, ¬ R x y := by
    induction l generalizing s with
    | nil => simpa [Set.Nonempty] using hn
    | cons x l ih =>
      let A := {y | R x y}ᶜ
      have hn' : (s ∩ A).Nonempty := (hd x).inter_open_nonempty s ho hn
      obtain ⟨y,⟨hy,hy'⟩,hl⟩ := ih (ho.inter (hc x).isOpen_compl) hn'
      exact ⟨y,hy,by simpa using And.intro hy' hl⟩
  have step (n : ℕ) (l : List X) : ∃ x : X, ∃ y : Y, x ∉ l ∧ dist y d < 1 / (n + 1 : ℝ) ∧ R x y := by
    obtain ⟨y,⟨hy,hv⟩,ht⟩ := aux l (Metric.isOpen_ball.inter (isOpen_interior (s := {y | ∃ x, R x y}))) ⟨d,Metric.mem_ball_self (by positivity : 0 < 1 / (n + 1 : ℝ)),h⟩
    obtain ⟨x,hx⟩ := interior_subset hv
    exact ⟨x,y,fun hh => ht x hh hx,hy,hx⟩
  choose next u hnext using step
  let L : ℕ → List X := Nat.rec [] (fun n l => next n l :: l)
  let a n := next n (L n)
  have hm {i j : ℕ} (hh : i < j) : a i ∈ L j := by
    induction j with
    | zero => omega
    | succ j ih =>
      change a i ∈ a j :: L j
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with h | rfl
      · exact List.mem_cons_of_mem _ (ih h)
      · simp
  refine ⟨a,fun n => u n (L n),?_ ,?_, fun n => (hnext n (L n)).2.2⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hnext j (L j)).1 (show a j ∈ L j by rw [← hij]; exact hm h)
    · exact (hnext i (L i)).1 (show a i ∈ L i by rw [hij]; exact hm h)
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hnext n (L n)).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat
lemma diffseq {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] {k : ℕ} (a : ℕ → Fin k → X) (ha : Function.Injective a) : ∃ (φ : ℕ → ℕ) (z : Fin k → X) (i : Fin k), StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 z) ∧ ∀ n, a (φ n) i ≠ z i := by
  obtain ⟨z,φ,hφ,hz⟩ := CompactSpace.tendsto_subseq a
  have hf : ∃ i, ∃ᶠ n in atTop, a (φ n) i ≠ z i := by
    by_contra! hh
    have he : ∀ᶠ n in atTop, a (φ n) = z := by filter_upwards [eventually_all.mpr hh] with n hn; exact funext hn
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    have h := ha ((hN N le_rfl).trans (hN (N+1) (by omega)).symm)
    exact (hφ (Nat.lt_succ_self N)).ne h
  obtain ⟨i,hi⟩ := hf
  obtain ⟨ψ,hψ,hp⟩ := extraction_of_frequently_atTop hi
  exact ⟨φ ∘ ψ,z,i,hφ.comp hψ,hz.comp hψ.tendsto_atTop,hp⟩

lemma newseq (e : H) {k m b : ℕ} {d : D} (hd : d ∈ interior (piece e k m b)) : ∃ (z : Fin k → K) (i : Fin k) (a : ℕ → Fin k → K) (u : ℕ → D), Tendsto a atTop (𝓝 z) ∧ Tendsto u atTop (𝓝 d) ∧ (∀ n, ctrl e (a n) m b (u n)) ∧ ∀ n, a n i ≠ z i := by
  letI : IsCompletelyPseudoMetrizableSpace D := ⟨inferInstance,rfl,by infer_instance⟩
  have hcl (a : Fin k → K) : IsClosed {y : D | ctrl e a m b y} :=
    (closedRel e k m b).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨a,u,ha,hu,hc⟩ := pickSeq (fun (a : Fin k → K) (v : D) => ctrl e a m b v) hcl (fun a => fiber e a m b) d hd
  obtain ⟨φ,z,i,hφ,hz,hi⟩ := diffseq a ha
  exact ⟨z,i,a ∘ φ,u ∘ φ,hz,hu.comp hφ.tendsto_atTop,fun n => hc (φ n),hi⟩
lemma emptyP (e : H) (k m b : ℕ) : interior (piece e k m b) = ∅ := by
  induction k with
  | zero =>
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨_,i,_⟩ := newseq e hd
    exact i.elim0
  | succ k ih =>
    have hs : interior (piece e (k+1) m b) ⊆ piece e k m b := by
      intro d hd
      obtain ⟨z,i,a,u,ha,hu,hc,hi⟩ := newseq e hd
      exact reduceP e ha hu hc i hi
    have ht := interior_maximal hs isOpen_interior
    simpa [ih] using ht
lemma finish (e : H) : False := by
  letI : IsCompletelyPseudoMetrizableSpace D := ⟨inferInstance,rfl,by infer_instance⟩
  let s (i : ℕ × ℕ × ℕ) := piece e i.1 i.2.1 i.2.2
  have hu : (⋃ i, s i) = univ := by
    apply eq_univ_of_forall
    intro d
    obtain ⟨k,m,b,h⟩ := coverP e d
    exact mem_iUnion.mpr ⟨(k,m,b), h⟩
  obtain ⟨i,hi⟩ := nonempty_interior_of_iUnion_of_closed (fun i : ℕ × ℕ × ℕ => closedP e i.1 i.2.1 i.2.2) hu
  simpa [emptyP] using hi
end HCProof

theorem OMA.solution : type_of% @OMA.S_mo_209608.main := by
  rintro ⟨e⟩
  exact HCProof.finish e