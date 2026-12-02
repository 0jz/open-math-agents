import OMAStatements.S_mo_110122

namespace OMA.TorusGrid

open Finset

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G]

abbrev Cochain (ι G : Type*) := Finset ι → G → ZMod 2
abbrev OneForm (ι G : Type*) := G → ι → ZMod 2

variable (e : ι → G)

-- A cube is indexed by its initial vertex and its set of directions.
def delta (f : Cochain ι G) : Cochain ι G :=
  fun S x => ∑ i ∈ S, (f (S.erase i) (x + e i) + f (S.erase i) x)

def left (a : OneForm ι G) (f : Cochain ι G) : Cochain ι G :=
  fun S x => ∑ i ∈ S, a x i * f (S.erase i) (x + e i)

def grad (p : G → ZMod 2) : OneForm ι G := fun x i => p (x + e i) + p x

def Flat (a : OneForm ι G) : Prop :=
  ∀ x i j, i ≠ j → a (x + e i) j + a x j = a (x + e j) i + a x i

lemma twice (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  have : (2 : ZMod 2) = 0 := by decide
  rw [this, zero_mul]

lemma delta_add (f g : Cochain ι G) : delta e (f + g) = delta e f + delta e g := by
  funext S x
  simp only [delta, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ac_rfl

lemma left_add (a : OneForm ι G) (f g : Cochain ι G) :
    left e a (f + g) = left e a f + left e a g := by
  funext S x
  simp [left, mul_add, sum_add_distrib]

lemma add_left (a b : OneForm ι G) (f : Cochain ι G) :
    left e (a + b) f = left e a f + left e b f := by
  funext S x
  simp [left, add_mul, sum_add_distrib]

def scale (p : G → ZMod 2) (f : Cochain ι G) : Cochain ι G := fun S x => p x * f S x

lemma gradient (p : G → ZMod 2) (f : Cochain ι G) :
    left e (grad e p) f = delta e (scale p f) + scale p (delta e f) := by
  funext S x
  simp only [left, grad, delta, scale, Pi.add_apply, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [add_mul, mul_add]
  rw [show ∀ a b c : ZMod 2, (a + b) + (c + b) = a + c from fun a b c => by
    calc (a+b)+(c+b) = (a+c)+(b+b) := by ac_rfl
         _ = _ := by rw [twice, add_zero]]

lemma flat_add (a b : OneForm ι G) (ha : Flat e a) (hb : Flat e b) : Flat e (a+b) := by
  intro x i j h
  simp only [Pi.add_apply]
  calc
    _ = (a (x + e i) j + a x j) + (b (x + e i) j + b x j) := by ac_rfl
    _ = (a (x + e j) i + a x i) + (b (x + e j) i + b x i) := by rw [ha x i j h, hb x i j h]
    _ = _ := by ac_rfl

lemma flat_grad (p : G → ZMod 2) : Flat e (grad e p) := by
  intro x i j _
  simp only [grad, add_assoc]
  rw [add_comm (e i) (e j)]
  ac_rfl

lemma symm_sum (S : Finset ι) (f : ι → ι → ZMod 2)
    (hf : ∀ i j, i ≠ j → f i j = f j i) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f i j = 0 := by
  calc
    _ = ∑ a ∈ S.sigma (fun i => S.erase i), f a.1 a.2 := Finset.sum_sigma' _ _ f
    _ = 0 := by
      apply Finset.sum_involution (fun a _ => ⟨a.2, a.1⟩)
      · intro a ha
        rw [hf _ _ (Finset.mem_erase.mp (Finset.mem_sigma.mp ha).2).1.symm, twice]
      · intro a ha _ h
        exact (Finset.mem_erase.mp (Finset.mem_sigma.mp ha).2).1 (congrArg Sigma.fst h)
      · intros
        rfl
      · intro a ha
        simp only [Finset.mem_sigma, Finset.mem_erase] at ha ⊢
        exact ⟨ha.2.2, ha.2.1.symm, ha.1⟩

lemma flip_sum (S : Finset ι) (f : ι → ι → ZMod 2) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f i j = ∑ i ∈ S, ∑ j ∈ S.erase i, f j i := by
  apply Finset.sum_comm'
  intro i j
  simp only [mem_erase]
  tauto

lemma commute (a : OneForm ι G) (ha : Flat e a) (f : Cochain ι G) :
    delta e (left e a f) = left e a (delta e f) := by
  funext S x
  have hx (i j : ι) : x + e i + e j = x + e j + e i := by ac_rfl
  have hm (i j : ι) : (S.erase i).erase j = (S.erase j).erase i := by
    ext k
    simp only [mem_erase]
    tauto
  have hB : (∑ i ∈ S, ∑ j ∈ S.erase i, a x j * f ((S.erase i).erase j) (x + e j)) =
      ∑ i ∈ S, ∑ j ∈ S.erase i, a x i * f ((S.erase i).erase j) (x + e i) := by
    rw [flip_sum S (fun i j => a x j * f ((S.erase i).erase j) (x + e j))]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hm j i]
  have hA : (∑ i ∈ S, ∑ j ∈ S.erase i,
      (a (x + e i) j + a x j) * f ((S.erase i).erase j) (x + e i + e j)) = 0 := by
    apply symm_sum
    intro i j hij
    rw [ha x i j hij, hm i j, hx i j]
  have hAC : (∑ i ∈ S, ∑ j ∈ S.erase i,
       a (x + e i) j * f ((S.erase i).erase j) (x + e i + e j)) =
      ∑ i ∈ S, ∑ j ∈ S.erase i, a x j * f ((S.erase i).erase j) (x + e i + e j) := by
    simp only [add_mul, sum_add_distrib] at hA
    have hc (u v : ZMod 2) (h : u + v = 0) : u = v := by
      calc u = u + (v + v) := by rw [twice, add_zero]
           _ = v := by rw [← add_assoc, h, zero_add]
    exact hc _ _ hA
  simp only [delta, left, sum_add_distrib, mul_add, mul_sum]
  rw [hB, hAC]
  congr 1
  rw [flip_sum S (fun i j => a x j * f ((S.erase i).erase j) (x + e i + e j))]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hm j i, hx j i]

lemma integral_delta [Fintype G] (f : Cochain ι G) (S : Finset ι) :
    ∑ x, delta e f S x = 0 := by
  simp only [delta]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [sum_add_distrib]
  have h : ∑ x, f (S.erase i) (x + e i) = ∑ x, f (S.erase i) x :=
    Equiv.sum_comp (Equiv.addRight (e i)) (f (S.erase i))
  rw [h, twice]

def unit : Cochain ι G := fun S _ => if S = ∅ then 1 else 0

lemma delta_unit : delta e unit = 0 := by
  funext S x
  simp [delta, unit, twice]

def eval (a : ι → OneForm ι G) : List ι → Cochain ι G
  | [] => unit
  | i :: l => left e (a i) (eval a l)

def base (i : ι) : OneForm ι G := fun _ j => if j = i then 1 else 0

lemma flat_base (i : ι) : Flat e (base i) := by
  intro x j k _
  simp [base, twice]

lemma delta_eval_base (l : List ι) : delta e (eval e base l) = 0 := by
  induction l with
  | nil => exact delta_unit e
  | cons i l ih =>
    simp only [eval, commute e _ (flat_base e i), ih]
    funext S x
    simp [left]

-- Adding a gradient to each coordinate cochain changes the product by a coboundary.
lemma exact_change (p : ι → G → ZMod 2) (l : List ι) :
    ∃ f, eval e (fun i => base i + grad e (p i)) l = eval e base l + delta e f := by
  induction l with
  | nil =>
    refine ⟨0, ?_⟩
    simp [eval, show delta e 0 = 0 from by funext S x; simp [delta]]
  | cons i l ih =>
    obtain ⟨f, hf⟩ := ih
    let a := base i + grad e (p i)
    refine ⟨scale (p i) (eval e base l) + left e a f, ?_⟩
    simp only [eval]
    change left e a (eval e (fun j => base j + grad e (p j)) l) = _
    rw [hf, left_add, ← commute e a (flat_add e _ _ (flat_base e i) (flat_grad e (p i))), delta_add]
    nth_rw 1 [show a = base i + grad e (p i) from rfl]
    rw [add_left, gradient, delta_eval_base]
    rw [show scale (p i) (0 : Cochain ι G) = 0 from by funext S x; simp [scale], add_zero, add_assoc]

lemma eval_base (l : List ι) (hl : l.Nodup) (x : G) : eval e base l l.toFinset x = 1 := by
  induction l generalizing x with
  | nil => simp [eval, unit]
  | cons i l ih =>
    have hn := (List.nodup_cons.mp hl).1
    have hE : ((i :: l).toFinset.erase i) = l.toFinset := by simp [hn]
    simp only [eval, left]
    rw [Finset.sum_eq_single i]
    · rw [hE]
      simp [base, ih (List.nodup_cons.mp hl).2]
    · intro j hj hji
      simp [base, hji]
    · simp

def shift (S : Finset ι) : G := ∑ i ∈ S, e i

lemma eval_zero (a : ι → OneForm ι G) (l : List ι) (S : Finset ι) (x : G) (i : ι)
    (hi : i ∈ l) (h : ∀ T ⊆ S, ∀ j ∈ S, j ∉ T → a i (x + shift e T) j = 0) :
    eval e a l S x = 0 := by
  induction l generalizing S x with
  | nil => cases hi
  | cons k l ih =>
    simp only [eval, left]
    apply sum_eq_zero
    intro j hj
    rcases List.mem_cons.mp hi with rfl | hmem
    · rw [show a i x j = 0 by simpa [shift] using h ∅ (empty_subset _) j hj (notMem_empty j), zero_mul]
    · rw [ih (S.erase j) (x + e j) hmem, mul_zero]
      intro T hT d hd hdT
      have hjT : j ∉ T := fun ht => (mem_erase.mp (hT ht)).1 rfl
      have hdi := mem_erase.mp hd
      have hsu : insert j T ⊆ S := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hj
        · exact (mem_erase.mp (hT hz)).2
      simpa only [shift, sum_insert hjT, add_assoc] using h (insert j T) hsu d hdi.2
        (by simpa only [mem_insert, not_or] using And.intro hdi.1 hdT)

lemma odd_grid (n k : ℕ) : ((Fintype.card (Fin n → ZMod (2*k+1))) : ZMod 2) = 1 := by
  have : NeZero (2*k+1) := ⟨by omega⟩
  have h : (2 : ZMod 2) = 0 := by decide
  simp [ZMod.card, h]

lemma small_odd (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, 1 / ((2*k+1 : ℕ) : ℝ) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k, (div_lt_iff₀ (by positivity)).2 ?_⟩
  have h := (div_lt_iff₀ hε).mp hk
  push_cast
  nlinarith

end OMA.TorusGrid

namespace OMA.TorusGeometry

open Set TopologicalSpace Function

abbrev Grid (n m : ℕ) := Fin n → ZMod m

def step {n m : ℕ} (i : Fin n) : Grid n m := Pi.single i 1

abbrev shift {n m : ℕ} (S : Finset (Fin n)) : Grid n m := TorusGrid.shift step S

noncomputable def q {n : ℕ} (r : Fin n → ℝ) : UnitAddTorus (Fin n) := fun j => (r j : UnitAddCircle)

noncomputable def qGrid {n m : ℕ} [NeZero m] (x : Grid n m) : UnitAddTorus (Fin n) := fun j => ZMod.toAddCircle (x j)

noncomputable def vertex {n m : ℕ} (x : Grid n m) (T : Finset (Fin n)) : Fin n → ℝ :=
  fun j => (x j).val / (m : ℝ) + if j ∈ T then 1 / (m : ℝ) else 0

lemma vertex_map {n m : ℕ} [NeZero m] (x : Grid n m) (T : Finset (Fin n)) :
    q (vertex x T) = qGrid (x + shift T) := by
  have hshift (j : Fin n) : shift (m := m) T j = if j ∈ T then 1 else 0 := by
    simp only [shift, TorusGrid.shift, Finset.sum_apply, step, Pi.single_apply]
    rw [Finset.sum_ite_eq]
  funext j
  change (↑(vertex x T j) : UnitAddCircle) = ZMod.toAddCircle (x j + shift T j)
  rw [map_add, hshift, ZMod.toAddCircle_apply]
  change ((↑((x j).val / (m : ℝ) + (if j ∈ T then 1 / (m : ℝ) else 0)) : UnitAddCircle)) = _
  rw [AddCircle.coe_add]
  by_cases h : j ∈ T
  · rw [if_pos h, if_pos h]
    simpa only [Nat.cast_one] using congrArg (fun z : UnitAddCircle => ↑((x j).val / (m : ℝ) : ℝ) + z) (ZMod.toAddCircle_natCast (N := m) 1).symm
  · simp [h]

lemma vertex_mem {n m : ℕ} [NeZero m] (x : Grid n m) :
    vertex x ∅ ∈ Icc (0 : Fin n → ℝ) 1 := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simpa [vertex] using (div_nonneg (Nat.cast_nonneg (α := ℝ) (x j).val) (Nat.cast_nonneg m))
  · simp only [vertex, Finset.notMem_empty, ↓reduceIte, add_zero, Pi.one_apply]
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg m)
    exact_mod_cast (ZMod.val_lt (x j)).le

lemma vertex_near {n m : ℕ} (x : Grid n m) (T : Finset (Fin n)) {ε : ℝ} (hε : 1 / (m : ℝ) < ε) :
    vertex x T ∈ Metric.ball (vertex x ∅) ε := by
  apply lt_of_le_of_lt _ hε
  apply (dist_pi_le_iff (by positivity : 0 ≤ 1/(m : ℝ))).2
  intro j
  simp only [Real.dist_eq, vertex, Finset.notMem_empty, ↓reduceIte, add_zero, add_sub_cancel_left]
  by_cases h : j ∈ T <;> simp [h]

lemma q_continuous (n : ℕ) : Continuous (@q n) :=
  continuous_pi fun j => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply j)

lemma exists_ball {n : ℕ} (U : Fin n → Opens (UnitAddTorus (Fin n))) (hU : IsOpenCover U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Icc (0 : Fin n → ℝ) 1,
      ∃ i, Metric.ball x ε ⊆ q ⁻¹' ↑(U i) := by
  have hv (i : Fin n) : IsOpen ((@q n) ⁻¹' ↑(U i)) := (U i).isOpen.preimage (q_continuous n)
  have hu : Icc (0 : Fin n → ℝ) 1 ⊆ ⋃ i, q ⁻¹' ↑(U i) := by
    intro x _
    obtain ⟨i, hi⟩ := hU.exists_mem (q x)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  exact lebesgue_number_lemma_of_metric isCompact_Icc hv hu

lemma lpc : LocallyPathConnectedSpace UnitAddCircle :=
  LocallyPathConnectedSpace.coinduced ((↑) : ℝ → UnitAddCircle)

lemma lift {n : ℕ} (U : Opens (UnitAddTorus (Fin n))) [SimplyConnectedSpace ↥U]
    (i : Fin n) : ∃ f : C(↥U, ℝ), ∀ x, (f x : UnitAddCircle) = x.val i := by
  have : LocallyPathConnectedSpace UnitAddCircle := lpc
  have : LocallyPathConnectedSpace (UnitAddTorus (Fin n)) := Pi.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥U := U.isOpen.locallyPathConnectedSpace
  let g : C(↥U, UnitAddCircle) := ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩
  let a : ↥U := Classical.choice (inferInstance : Nonempty ↥U)
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (g a)
  obtain ⟨f, ⟨_, hf⟩, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts g a b hb
  exact ⟨f, fun x => congrFun hf x⟩

lemma const_lift {n : ℕ} (U : Opens (UnitAddTorus (Fin n))) (i : Fin n)
    (f : C(↥U, ℝ)) (hf : ∀ z, (f z : UnitAddCircle) = z.val i)
    (s : Set (Fin n → ℝ)) (hs : IsPreconnected s) (h : s ⊆ q ⁻¹' ↑U) :
    ∀ x (hx : x ∈ s) y (hy : y ∈ s), f ⟨q x, h hx⟩ - x i = f ⟨q y, h hy⟩ - y i := by
  let g : ↥s → ℝ := fun x => f ⟨q x.val,h x.property⟩ - x.val i
  have cont : Continuous g := (f.continuous.comp ((q_continuous n).comp continuous_subtype_val |>.subtype_mk _)).sub ((continuous_apply i).comp continuous_subtype_val)
  have hzero (x : ↥s) : (g x : UnitAddCircle) = 0 := by
    calc
      _ = (f ⟨q x.val, h x.property⟩ : UnitAddCircle) - (x.val i : UnitAddCircle) :=
        AddCircle.coe_sub (p := (1 : ℝ)) _ _
      _ = 0 := (congrArg (fun z : UnitAddCircle => z - (x.val i : UnitAddCircle)) (hf ⟨q x.val,h x.property⟩)).trans (sub_self _)
  have hd : DiscreteTopology ↥(AddSubgroup.zmultiples (1 : ℝ)) := inferInstance
  have hdis : IsDiscrete (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) :=
    isDiscrete_iff_discreteTopology.mpr hd
  have maps : MapsTo g univ (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) :=
    fun z _ => (QuotientAddGroup.eq_zero_iff (g z)).mp (hzero z)
  have : PreconnectedSpace ↥s := Subtype.preconnectedSpace hs
  exact fun x hx y hy => isPreconnected_univ.constant_of_mapsTo hdis cont.continuousOn maps (mem_univ (⟨x,hx⟩ : ↥s)) (mem_univ (⟨y,hy⟩ : ↥s))

noncomputable def correction {n m : ℕ} [NeZero m] (U : Opens (UnitAddTorus (Fin n))) (f : C(↥U, ℝ)) (x : Grid n m) : ZMod 2 := by
  classical
  exact if h : qGrid x ∈ U then (⌊(m : ℝ) * f ⟨qGrid x,h⟩⌋ : ZMod 2) else 0

lemma correction_edge {n m : ℕ} [NeZero m] (U : Opens (UnitAddTorus (Fin n))) (i : Fin n)
    (f : C(↥U, ℝ)) (hf : ∀ z, (f z : UnitAddCircle) = z.val i)
    (x : Grid n m) {ε : ℝ} (hε : 1 / (m : ℝ) < ε)
    (h : Metric.ball (vertex x ∅) ε ⊆ q ⁻¹' ↑U)
    (T : Finset (Fin n)) (j : Fin n) (hj : j ∉ T) :
    correction U f (x + shift T + step j) = correction U f (x + shift T) + (if j = i then 1 else 0) := by
  classical
  have hshift : x + shift T + step j = x + shift (insert j T) := by
    simp only [shift, TorusGrid.shift, Finset.sum_insert hj]
    ac_rfl
  rw [hshift]
  have hT (S : Finset (Fin n)) : qGrid (x + shift S) ∈ U := by
    rw [← vertex_map]
    exact h (vertex_near x S hε)
  simp only [correction, dif_pos (hT T), dif_pos (hT (insert j T))]
  let F (S : Finset (Fin n)) : ℝ := f ⟨qGrid (x + shift S),hT S⟩
  change (⌊(m : ℝ) * F (insert j T)⌋ : ZMod 2) = ↑⌊(m : ℝ) * F T⌋ + _
  have hF (S : Finset (Fin n)) : F S = f ⟨q (vertex x S), h (vertex_near x S hε)⟩ :=
    congrArg f (Subtype.ext (vertex_map x S).symm)
  have hval : F (insert j T) - vertex x (insert j T) i = F T - vertex x T i := by
    rw [hF, hF]
    exact const_lift U i f hf _ (convex_ball _ _).isPreconnected h _ (vertex_near x (insert j T) hε) _ (vertex_near x T hε)
  let d : ℤ := if j = i then 1 else 0
  have hd : vertex x (insert j T) i = vertex x T i + (d : ℝ) / (m : ℝ) := by
    by_cases hj' : j = i
    · subst j
      simp [vertex, hj, d]
    · have hi : i ≠ j := Ne.symm hj'
      simp [vertex, Finset.mem_insert, hi, hj', d]
  have hF' : F (insert j T) = F T + (d : ℝ) / (m : ℝ) := by linarith
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hmul : (m : ℝ) * F (insert j T) = (m : ℝ) * F T + (d : ℝ) := by
    rw [hF', mul_add]
    field_simp
  rw [hmul, Int.floor_add_intCast, Int.cast_add]
  congr 1
  by_cases hj' : j = i <;> simp [hj', d]

lemma lower (n : ℕ) (U : Fin n → Opens (UnitAddTorus (Fin n))) (hU : IsOpenCover U)
    (hs : ∀ i, SimplyConnectedSpace ↥(U i)) : False := by
  classical
  have hfl (i : Fin n) : ∃ f : C(↥(U i), ℝ), ∀ x, (f x : UnitAddCircle) = x.val i := by
    have := hs i
    exact lift (U i) i
  choose f hf using hfl
  obtain ⟨ε, hε, hb⟩ := exists_ball U hU
  obtain ⟨k, hk⟩ := TorusGrid.small_odd ε hε
  let m := 2*k+1
  have : NeZero m := ⟨by dsimp [m]; omega⟩
  let p (i : Fin n) (x : Grid n m) := correction (U i) (f i) x
  let l := List.finRange n
  let a (i : Fin n) : TorusGrid.OneForm (Fin n) (Grid n m) := TorusGrid.base i + TorusGrid.grad step (p i)
  have h0 (x : Grid n m) : TorusGrid.eval step a l Finset.univ x = 0 := by
    obtain ⟨i, hi⟩ := hb (vertex x ∅) (vertex_mem x)
    apply TorusGrid.eval_zero step a l Finset.univ x i (by simp [l])
    intro T _ j _ hjT
    let b : ZMod 2 := if j = i then 1 else 0
    have hp : p i (x + shift T + step j) = p i (x + shift T) + b :=
      correction_edge (U i) i (f i) (hf i) x hk hi T j hjT
    change b + (p i (x + shift T + step j) + p i (x + shift T)) = 0
    rw [hp]
    calc
      _ = (b + b) + (p i (x + shift T) + p i (x + shift T)) := by ac_rfl
      _ = 0 := by rw [TorusGrid.twice, TorusGrid.twice, zero_add]
  obtain ⟨g, hg⟩ := TorusGrid.exact_change step p l
  have hi0 := TorusGrid.integral_delta step g (Finset.univ : Finset (Fin n))
  have h1 (x : Grid n m) : TorusGrid.eval step TorusGrid.base l Finset.univ x = 1 := by
    have hl : l.toFinset = Finset.univ := by ext i; simp [l]
    rw [← hl]
    exact TorusGrid.eval_base step l (List.nodup_finRange n) x
  have he (x : Grid n m) : 0 = 1 + TorusGrid.delta step g Finset.univ x := by
    change TorusGrid.eval step a l = _ at hg
    have hh := congrFun (congrFun hg (Finset.univ : Finset (Fin n))) x
    simpa only [Pi.add_apply, h0 x, h1 x] using hh
  have hcontra : (0 : ZMod 2) = 1 := calc
    0 = ∑ x : Grid n m, (0 : ZMod 2) := by simp
    _ = ∑ x : Grid n m, (1 + TorusGrid.delta step g Finset.univ x) :=
      Finset.sum_congr rfl fun x _ => he x
    _ = 1 := by
      rw [Finset.sum_add_distrib, hi0, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact TorusGrid.odd_grid n k
  exact zero_ne_one hcontra

lemma box {ι : Type*} (a : ℝ) : SimplyConnectedSpace (ι → ↥({(a : UnitAddCircle)}ᶜ : Set UnitAddCircle)) := by
  let e := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).toHomeomorphSourceTarget
  let s : Set (ι → ℝ) := Set.pi Set.univ fun _ => Ioo a (a+1)
  let g : ↥s ≃ₜ (ι → ↥(Ioo a (a+1))) :=
    { toFun := fun x j => ⟨x.val j, x.property j (Set.mem_univ j)⟩
      invFun := fun x => ⟨fun j => (x j).val, fun j _ => (x j).property⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := continuous_pi fun j => ((continuous_apply j).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).subtype_mk _ }
  have hc : Convex ℝ s := convex_pi fun _ _ => convex_Ioo _ _
  have hs : s.Nonempty := ⟨fun _ => a + 1 / 2, fun _ _ => ⟨by linarith, by linarith⟩⟩
  have : ContractibleSpace ↥s := hc.contractibleSpace hs
  exact ((Homeomorph.piCongrRight (fun _ : ι => e.symm)).trans g.symm).toHomotopyEquiv.simplyConnectedSpace

lemma upper (n : ℕ) :
    ∃ U : Fin (n + 1) → Opens (UnitAddTorus (Fin n)),
      IsOpenCover U ∧ ∀ i, SimplyConnectedSpace ↥(U i) := by
  classical
  let a : Fin (n + 1) → ℝ := fun i => i.val / (n + 1 : ℝ)
  have ha i : a i ∈ Ico (0 : ℝ) (0 + 1) := by
    have hi : (i.val : ℝ) < (n + 1 : ℝ) := by exact_mod_cast i.isLt
    constructor
    · exact div_nonneg (by positivity) (by positivity)
    · simpa using (div_lt_one (by positivity : (0 : ℝ) < n + 1)).2 hi
  have hinj : Injective fun i => (a i : UnitAddCircle) := by
    intro i j h
    have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico (ha i) (ha j)).mp h
    apply Fin.ext
    exact_mod_cast (div_left_inj' (by positivity : (n + 1 : ℝ) ≠ 0)).mp hh
  let V (i : Fin (n + 1)) : Set UnitAddCircle := {(a i : UnitAddCircle)}ᶜ
  let U (i : Fin (n + 1)) : Opens (UnitAddTorus (Fin n)) :=
    ⟨⋂ j : Fin n, (fun x : UnitAddTorus (Fin n) => x j) ⁻¹' V i,
      isOpen_iInter_of_finite fun j => isOpen_compl_singleton.preimage (continuous_apply j)⟩
  refine ⟨U, ?_, ?_⟩
  · apply IsOpenCover.of_sets
    apply eq_univ_of_forall
    intro x
    apply mem_iUnion.mpr
    have hcard : (Finset.univ.image x).card ≤ n := by simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := x)
    have hex : ∃ i, (a i : UnitAddCircle) ∉ Finset.univ.image x := by
      by_contra! h
      have hh := Finset.card_le_card (Finset.image_subset_iff.mpr fun i (_ : i ∈ (Finset.univ : Finset (Fin (n+1)))) => h i)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hh
      omega
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, mem_iInter.mpr fun j => ?_⟩
    exact fun hj => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
  · intro i
    have : SimplyConnectedSpace (Fin n → ↥(V i)) := box (a i)
    let e : ↥(U i) ≃ₜ (Fin n → ↥(V i)) :=
      { toFun := fun x j => ⟨x.val j, mem_iInter.mp x.property j⟩
        invFun := fun x => ⟨fun j => (x j).val, mem_iInter.mpr fun j => (x j).property⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        continuous_toFun := continuous_pi fun j => ((continuous_apply j).comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).subtype_mk _ }
    exact e.toHomotopyEquiv.simplyConnectedSpace

end OMA.TorusGeometry

theorem OMA.solution : type_of% @OMA.S_mo_110122.main := by
  intro n
  exact ⟨fun ⟨U, hU, hs⟩ => OMA.TorusGeometry.lower n U hU hs, OMA.TorusGeometry.upper n⟩
