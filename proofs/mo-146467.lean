import OMAStatements.S_mo_146467
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.RingTheory.Ideal.Maps

open Filter Set Topology Function
open scoped Pointwise Uniformity

namespace OMA.Mo146467

abbrev Row := ℕ →₀ ℤ
abbrev M := ℕ →₀ Row
abbrev R := TrivSqZeroExt ℤ M
abbrev Ix := Finset ℕ × (ℕ → ℕ)

def U (a : Ix) : Ideal R where
  carrier := {x | x.fst = 0 ∧ ∀ i j, i ∈ a.1 ∨ j < a.2 i → x.snd i j = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨by simp [hx,hy], fun i j h => by simp [hx' i j h, hy' i j h]⟩
  smul_mem' := by
    rintro x y ⟨hy,hy'⟩
    change (x*y).fst = 0 ∧ ∀ i j, i ∈ a.1 ∨ j < a.2 i → (x*y).snd i j = 0
    exact ⟨by simp [hy], fun i j h => by simp [hy, hy' i j h]⟩

abbrev B : RingFilterBasis R where
  sets := range (fun a => (U a : Set R))
  nonempty := ⟨_, ⟨(∅, fun _ => 0), rfl⟩⟩
  inter_sets := by
    classical
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨_, ⟨(a.1 ∪ b.1, fun i => max (a.2 i) (b.2 i)), rfl⟩, ?_⟩
    rintro x ⟨hx,h⟩
    exact ⟨⟨hx, fun i j hj => h i j (hj.imp (fun hi => Finset.mem_union_left _ hi)
      (fun hj' => lt_of_lt_of_le hj' (le_max_left _ _)))⟩,
      ⟨hx, fun i j hj => h i j (hj.imp (fun hi => Finset.mem_union_right _ hi)
      (fun hj' => lt_of_lt_of_le hj' (le_max_right _ _)))⟩⟩
  zero' := by rintro _ ⟨a,rfl⟩; exact (U a).zero_mem
  add' := by
    rintro _ ⟨a,rfl⟩
    refine ⟨_, ⟨a,rfl⟩, ?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (U a).add_mem hx hy
  neg' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_, ⟨a,rfl⟩, fun _ hx => (U a).neg_mem hx⟩
  conj' := by
    rintro x _ ⟨a,rfl⟩
    exact ⟨_, ⟨a,rfl⟩, fun y hy => by simpa [add_right_comm] using hy⟩
  mul' := by
    rintro _ ⟨a,rfl⟩
    refine ⟨_, ⟨a,rfl⟩, ?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (U a).mul_mem_left x hy
  mul_left' := by
    rintro x _ ⟨a,rfl⟩
    exact ⟨_, ⟨a,rfl⟩, fun _ hy => (U a).mul_mem_left x hy⟩
  mul_right' := by
    rintro x _ ⟨a,rfl⟩
    exact ⟨_, ⟨a,rfl⟩, fun _ hy => (U a).mul_mem_right x hy⟩

noncomputable instance : TopologicalSpace R := B.topology
instance : IsTopologicalRing R := B.isTopologicalRing

theorem base : (𝓝 (0 : R)).HasBasis (fun _ : Ix => True) (fun a => (U a : Set R)) := by
  refine B.toAddGroupFilterBasis.nhds_zero_hasBasis.to_hasBasis ?_ ?_
  · rintro _ ⟨a,rfl⟩
    exact ⟨a,trivial,Subset.rfl⟩
  · intro a _
    exact ⟨_, ⟨a,rfl⟩, Subset.rfl⟩

theorem linear : IsLinearTopology R R := IsLinearTopology.mk_of_hasBasis R (s := U) base

theorem haus : T2Space R := by
  apply (B.toAddGroupFilterBasis.t2Space_iff_sInter_subset rfl).2
  intro x hx
  have h (a : Ix) : x ∈ U a := mem_sInter.mp hx _ ⟨a,rfl⟩
  change x = 0
  apply TrivSqZeroExt.ext
  · exact (h (∅, fun _ => 0)).1
  · ext i j
    exact (h ({i}, fun _ => 0)).2 i j (Or.inl (Finset.mem_singleton_self i))

section
variable {A : Type*} [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

theorem cauchy_basis {ι : Type*} {W : ι → Set A}
    (b : (𝓝 (0 : A)).HasBasis (fun _ : ι => True) W) (F : Filter A) :
    @Cauchy A (IsTopologicalAddGroup.rightUniformSpace A) F ↔
    F.NeBot ∧ ∀ i, ∃ s ∈ F, ∀ x ∈ s, ∀ y ∈ s, y - x ∈ W i := by
  let := IsTopologicalAddGroup.rightUniformSpace A
  have hb := b.comap (fun p : A × A => p.2 + -p.1)
  rw [← uniformity_eq_comap_nhds_zero'] at hb
  simpa only [Set.mem_preimage, ← sub_eq_add_neg, true_implies] using (hb.cauchy_iff (f := F))

theorem lim_basis {ι : Type*} {W : ι → Set A}
    (b : (𝓝 (0 : A)).HasBasis (fun _ : ι => True) W) (F : Filter A) (x : A) :
    F ≤ 𝓝 x ↔ ∀ i, ∀ᶠ y in F, y - x ∈ W i := by
  have T : Tendsto (fun y : A => y - x) F (𝓝 0) ↔ F ≤ 𝓝 x := by
    constructor
    · intro h
      apply tendsto_id'.mp
      change Tendsto (fun y : A => y) F (𝓝 x)
      simpa using h.add_const x
    · intro h
      have hh : Tendsto (fun y : A => y) F (𝓝 x) := tendsto_id' |>.mpr h
      simpa using hh.sub_const x
  rw [← T, b.tendsto_right_iff]
  simp
end

theorem complete : @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R) := by
  classical
  let := IsTopologicalAddGroup.rightUniformSpace R
  refine ⟨fun {F} hF => ?_⟩
  obtain ⟨hne, h⟩ := (cauchy_basis base F).mp hF
  let := hne
  have constant {α : Type} (g : R → α) (a : Ix)
      (hg : ∀ x y : R, y - x ∈ U a → g y = g x) : ∃ c, ∀ᶠ x in F, g x = c := by
    obtain ⟨s, hs, hs'⟩ := h a
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hs
    exact ⟨g x, mem_of_superset hs (fun y hy => hg x y (hs' x hx y hy))⟩
  obtain ⟨c, hc⟩ := constant (fun x => x.fst) (∅, fun _ => 0) (fun x y hxy => by
    have := hxy.1
    simpa only [TrivSqZeroExt.fst_sub, sub_eq_zero] using this)
  have hrow (i : ℕ) : ∃ r : Row, ∀ᶠ x in F, x.snd i = r := by
    apply constant (fun x => x.snd i) ({i}, fun _ => 0)
    intro x y hxy
    apply Finsupp.ext
    intro j
    have := hxy.2 i j (Or.inl (Finset.mem_singleton_self i))
    simpa only [TrivSqZeroExt.snd_sub, Finsupp.sub_apply, sub_eq_zero] using this
  choose r hr using hrow
  have find (i : ℕ) : r i ≠ 0 → ∃ j, r i j ≠ 0 := by
    contrapose!
    intro hh
    exact Finsupp.ext (by simpa using hh)
  let k (i : ℕ) := if hi : r i ≠ 0 then (find i hi).choose else 0
  obtain ⟨s, hs, hs'⟩ := h (∅, fun i => k i + 1)
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hs
  have hfin (i : ℕ) (hi : r i ≠ 0) : i ∈ x.snd.support := by
    obtain ⟨y, hy, hy'⟩ := Filter.nonempty_of_mem (inter_mem hs (hr i))
    have he := (hs' x hx y hy).2 i (k i) (Or.inr (Nat.lt_succ_self _))
    simp only [TrivSqZeroExt.snd_sub, Finsupp.sub_apply, sub_eq_zero] at he
    rw [show y.snd i = r i from hy'] at he
    rw [Finsupp.mem_support_iff]
    intro hz
    have hne' : r i (k i) ≠ 0 := by simpa [k, hi] using (find i hi).choose_spec
    exact hne' (by simpa [hz] using he)
  let m : M := Finsupp.onFinset x.snd.support r (fun i hi => hfin i hi)
  have hm (i : ℕ) : m i = r i := Finsupp.onFinset_apply
  refine ⟨⟨c,m⟩, (lim_basis base F _).2 (fun a => ?_)⟩
  obtain ⟨t, ht, ht'⟩ := h a
  filter_upwards [ht, hc] with y hy hyc
  refine ⟨?_, ?_⟩
  · change y.fst - c = 0
    exact sub_eq_zero.mpr hyc
  · intro i j hcut
    obtain ⟨z, hz, hz'⟩ := Filter.nonempty_of_mem (inter_mem ht (hr i))
    have he := (ht' z hz y hy).2 i j hcut
    change y.snd i j - m i j = 0
    rw [hm, ← (show z.snd i = r i from hz')]
    simpa only [TrivSqZeroExt.snd_sub, Finsupp.sub_apply] using he

noncomputable def collapse : M →ₗ[ℤ] Row := Finsupp.lsum ℤ (fun _ : ℕ => LinearMap.id)

@[simp] theorem collapse_single (i : ℕ) (r : Row) : collapse (Finsupp.single i r) = r := by
  simp [collapse]

theorem collapse_zero_col (m : M) (j : ℕ) (h : ∀ i, m i j = 0) : collapse m j = 0 := by
  classical
  simp [collapse, Finsupp.lsum_apply, Finsupp.sum, Finsupp.finsetSum_apply, h]

abbrev S := TrivSqZeroExt ℤ Row

noncomputable def f : R →+* S where
  toFun x := ⟨x.fst, collapse x.snd⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change collapse (x.snd + y.snd) = collapse x.snd + collapse y.snd
      exact map_add _ _ _
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · simp only [TrivSqZeroExt.snd_mul]
      change collapse (x.fst • y.snd + MulOpposite.op y.fst • x.snd) =
        x.fst • collapse y.snd + MulOpposite.op y.fst • collapse x.snd
      simp

noncomputable def pack (i : ℕ) (r : Row) : R := ⟨0,Finsupp.single i r⟩

@[simp] theorem f_pack (i : ℕ) (r : Row) : f (pack i r) = ⟨0,r⟩ := by
  change (⟨0, collapse (Finsupp.single i r)⟩ : S) = ⟨0,r⟩
  rw [collapse_single]

noncomputable def I : Ideal R := RingHom.ker f

theorem mem_I (x : R) : x ∈ I ↔ f x = 0 := RingHom.mem_ker

abbrev Q := R ⧸ I
noncomputable def q : R →+* Q := Ideal.Quotient.mk I
noncomputable def g : Q →+* S := Ideal.Quotient.lift I f (fun x h => (mem_I x).mp h)

@[simp] theorem g_q (x : R) : g (q x) = f x := rfl

theorem qbase : (𝓝 (0 : Q)).HasBasis (fun _ : Ix => True) (fun a => q '' (U a : Set R)) := by
  have h := (QuotientRing.isOpenQuotientMap_mk I).map_nhds_eq (0 : R)
  change Filter.map q (𝓝 0) = 𝓝 (q 0) at h
  rw [map_zero] at h
  rw [← h]
  exact base.map q

theorem cut_col (x : R) (j : ℕ) (hx : x ∈ U (∅, fun _ => j+1)) : (f x).snd j = 0 :=
  collapse_zero_col x.snd j (fun i => hx.2 i j (Or.inr (Nat.lt_succ_self _)))

theorem closedI : IsClosed (I : Set R) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hfr : ∃ᶠ y in 𝓝 x, y ∈ (I : Set R) := mem_closure_iff_frequently.mp hx
  have hev := (lim_basis base (𝓝 x) x).mp le_rfl
  apply (mem_I x).mpr
  apply TrivSqZeroExt.ext
  · obtain ⟨y, hy, hIy⟩ := (hfr.and_eventually (hev (∅, fun _ => 0))).exists
    have hz : f y = 0 := (mem_I y).mp hy
    have hh : y.fst - x.fst = 0 := hIy.1
    have h0 : y.fst = 0 := congrArg TrivSqZeroExt.fst hz
    change x.fst = 0
    exact (sub_eq_zero.mp hh).symm.trans h0
  · apply Finsupp.ext
    intro j
    obtain ⟨y, hy, hIy⟩ := (hfr.and_eventually (hev (∅, fun _ => j+1))).exists
    have hz : f y = 0 := (mem_I y).mp hy
    have hh := cut_col (y-x) j hIy
    simpa [map_sub, hz] using hh

noncomputable def start (n : ℕ) : Row :=
  Finsupp.onFinset (Finset.range n) (fun j => if j < n then 1 else 0) (by
    intro j h
    by_contra h'
    exact h (if_neg (fun hlt => h' (Finset.mem_range.mpr hlt))))

@[simp] theorem start_apply (n j : ℕ) : start n j = if j < n then 1 else 0 :=
  Finsupp.onFinset_apply

noncomputable def seq (n : ℕ) : Q := q (pack 0 (start n))

theorem qpack (i : ℕ) (r : Row) : q (pack i r) = q (pack 0 r) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (mem_I _).mpr
  rw [map_sub, f_pack, f_pack]
  exact sub_self (⟨0,r⟩ : S)

theorem seq_cauchy : @Cauchy Q (IsTopologicalAddGroup.rightUniformSpace Q) (Filter.map seq atTop) := by
  apply (cauchy_basis qbase _).mpr
  refine ⟨inferInstance, fun a => ?_⟩
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset a.1
  refine ⟨seq '' Set.Ici (a.2 i), ?_, ?_⟩
  · exact Filter.image_mem_map (Ici_mem_atTop _)
  · rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    refine ⟨pack i (start n) - pack i (start m), ?_, ?_⟩
    · refine ⟨by rfl, fun k j hj => ?_⟩
      by_cases hki : k = i
      · subst k
        have hj' : j < a.2 i := hj.resolve_left hi
        have hmn : j < m := lt_of_lt_of_le hj' hm
        have hnn : j < n := lt_of_lt_of_le hj' hn
        change (Finsupp.single i (start n) - Finsupp.single i (start m)) i j = 0
        simp [hmn, hnn]
      · change (Finsupp.single i (start n) - Finsupp.single i (start m)) k j = 0
        simp [Finsupp.single_eq_of_ne hki]
    · simp [seq, qpack]

theorem incomplete : ¬ @CompleteSpace Q (IsTopologicalAddGroup.rightUniformSpace Q) := by
  let := IsTopologicalAddGroup.rightUniformSpace Q
  intro h
  obtain ⟨z, hz⟩ := @CompleteSpace.complete Q _ h _ seq_cauchy
  have hl := (lim_basis qbase _ z).mp hz
  have all (j : ℕ) : (g z).snd j = 1 := by
    have he : ∀ᶠ n : ℕ in atTop, seq n - z ∈ q '' (U (∅, fun _ => j+1) : Set R) := hl (∅, fun _ => j+1)
    have hj : ∀ᶠ n : ℕ in atTop, j < n := eventually_gt_atTop j
    obtain ⟨n, hn, hlt⟩ := (he.and hj).exists
    obtain ⟨x, hx, hqx⟩ := hn
    have hc := cut_col x j hx
    have hg := congrArg (fun y : Q => (g y).snd j) hqx
    change (f x).snd j = (g (seq n - z)).snd j at hg
    rw [hc] at hg
    simp only [map_sub, seq, g_q, f_pack] at hg
    change 0 = start n j - (g z).snd j at hg
    rw [start_apply, if_pos hlt] at hg
    exact (sub_eq_zero.mp hg.symm).symm
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (g z).snd.support
  exact one_ne_zero ((all j).symm.trans (Finsupp.notMem_support_iff.mp hj))

end OMA.Mo146467

theorem OMA.solution : type_of% @OMA.S_mo_146467.main := by
  open OMA.Mo146467 in
  exact ⟨R, inferInstance, inferInstance, inferInstance, linear, haus, I, complete, closedI, incomplete⟩
