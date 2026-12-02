import OMAStatements.S_mo_349151
import Mathlib

namespace OMA.W229

universe u

abbrev Z (I : Type u) : Type u := I × ℕ → ZMod 2

def A (I : Type u) (n : ℕ) : Set (Z I) :=
  {x | ∀ s : Finset (I × ℕ), (∀ j ∈ s, x j = 1) → s.card ≤ n}

def B (I : Type u) : Set (Z I) :=
  {x | ∀ i j : I × ℕ, x i = 1 → x j = 1 → i.1 = j.1}

def C (I : Type u) : ℕ → Set (Z I)
  | 0 => B I
  | (n + 1) => A I n

def XS (I : Type u) : Set (Z I) := ⋃ n, C I n

theorem isClosed_A (I : Type u) (n : ℕ) : IsClosed (A I n) := by
  have : A I n = ⋂ s : Finset (I × ℕ), {x : Z I | (∀ j ∈ s, x j = 1) → s.card ≤ n} := by
    ext x; simp [A]
  rw [this]
  refine isClosed_iInter fun s => ?_
  by_cases h : s.card ≤ n
  · have : {x : Z I | (∀ j ∈ s, x j = 1) → s.card ≤ n} = Set.univ := by
      ext x; simp [h]
    rw [this]; exact isClosed_univ
  · have ho : IsOpen {x : Z I | ∀ j ∈ s, x j = 1} := by
      have : {x : Z I | ∀ j ∈ s, x j = 1} = ⋂ j ∈ s, (fun x : Z I => x j) ⁻¹' {1} := by
        ext x; simp
      rw [this]
      exact isOpen_biInter_finset fun j _ => (isOpen_discrete _).preimage (continuous_apply j)
    have : {x : Z I | (∀ j ∈ s, x j = 1) → s.card ≤ n} = {x : Z I | ∀ j ∈ s, x j = 1}ᶜ := by
      ext x
      constructor
      · intro hx hx2; exact h (hx hx2)
      · intro hx hx2; exact absurd hx2 hx
    rw [this]; exact ho.isClosed_compl

theorem isClosed_B (I : Type u) : IsClosed (B I) := by
  have : B I = ⋂ i : I × ℕ, ⋂ j : I × ℕ, {x : Z I | x i = 1 → x j = 1 → i.1 = j.1} := by
    ext x; simp [B]
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have hc : Continuous (fun x : Z I => (x i, x j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact (isClosed_discrete {q : ZMod 2 × ZMod 2 | q.1 = 1 → q.2 = 1 → i.1 = j.1}).preimage hc

theorem isClosed_C (I : Type u) (n : ℕ) : IsClosed (C I n) := by
  cases n with
  | zero => exact isClosed_B I
  | succ n => exact isClosed_A I n

theorem lindelof (I : Type u) : LindelofSpace ↥(XS I) := by
  rw [← isLindelof_iff_lindelofSpace]
  exact isLindelof_iUnion fun n => (isClosed_C I n).isCompact.isLindelof

theorem meets (I : Type u) (U : Set (Z I)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, y ∈ XS I := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, v, hv, hsub⟩ := isOpen_pi_iff.1 hU x hx
  refine ⟨fun j => if j ∈ s then x j else 0, ?_, ?_⟩
  · apply hsub
    intro j hj
    have hj' : j ∈ s := hj
    simp only [if_pos hj']
    exact (hv j hj').2
  · refine Set.mem_iUnion.2 ⟨s.card + 1, ?_⟩
    show _ ∈ A I s.card
    intro t ht
    apply Finset.card_le_card
    intro j hj
    by_contra hjs
    have := ht j hj
    simp only [if_neg hjs] at this
    exact absurd this (by decide)

theorem ccc (I : Type u) : OMA.S_mo_349151.CCC ↥(XS I) := by
  intro 𝒰 h𝒰 hdisj
  let : MeasurableSpace (Z I) := borel _
  have : BorelSpace (Z I) := ⟨rfl⟩
  let μ : MeasureTheory.Measure (Z I) := MeasureTheory.Measure.addHaar
  have hch : ∀ U : 𝒰, ∃ V : Set (Z I), IsOpen V ∧ Subtype.val ⁻¹' V = U.1 :=
    fun U => isOpen_induced_iff.1 (h𝒰 U U.2).1
  choose V hVo hVeq using hch
  have hd : Pairwise (fun U U' : 𝒰 => MeasureTheory.AEDisjoint μ (V U) (V U')) := by
    intro U U' hne
    apply Disjoint.aedisjoint
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hcon
    obtain ⟨y, hy, hyX⟩ := meets I _ ((hVo U).inter (hVo U')) (Set.nonempty_iff_ne_empty.2 hcon)
    have h1 : (⟨y, hyX⟩ : ↥(XS I)) ∈ U.1 := by rw [← hVeq U]; exact hy.1
    have h2 : (⟨y, hyX⟩ : ↥(XS I)) ∈ U'.1 := by rw [← hVeq U']; exact hy.2
    have := hdisj U.2 U'.2 (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.1 this h1 h2
  have hc := MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := μ) (As := V)
    (fun U => (hVo U).measurableSet.nullMeasurableSet) hd
  have hall : {U : 𝒰 | 0 < μ (V U)} = Set.univ := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨p, hp⟩ := (h𝒰 U U.2).2
    refine (hVo U).measure_pos μ ⟨p.1, ?_⟩
    have : p ∈ Subtype.val ⁻¹' V U := by rw [hVeq U]; exact hp
    exact this
  rw [hall] at hc
  exact Set.countable_coe_iff.1 (Set.countable_univ_iff.1 hc)

def Gs (I : Type u) (a : I) : Set ↥(XS I) := {p | ∀ n : ℕ, p.1 (a, n) = 1}

theorem Gs_gdelta (I : Type u) (a : I) : IsGδ (Gs I a) := by
  have : Gs I a = ⋂ n : ℕ, {p : ↥(XS I) | p.1 (a, n) = 1} := by
    ext p; simp [Gs]
  rw [this]
  refine IsGδ.iInter_of_isOpen fun n => ?_
  have hc : Continuous (fun p : ↥(XS I) => p.1 (a, n)) :=
    (continuous_apply (a, n)).comp continuous_subtype_val
  exact (isOpen_discrete ({1} : Set (ZMod 2))).preimage hc

theorem Gs_nonempty (I : Type u) (a : I) : (Gs I a).Nonempty := by
  classical
  refine ⟨⟨fun j => if j.1 = a then 1 else 0, Set.mem_iUnion.2 ⟨0, ?_⟩⟩, ?_⟩
  · show _ ∈ B I
    intro i j hi hj
    have hi' : i.1 = a := by
      by_contra h; simp only [if_neg h] at hi; exact absurd hi (by decide)
    have hj' : j.1 = a := by
      by_contra h; simp only [if_neg h] at hj; exact absurd hj (by decide)
    rw [hi', hj']
  · intro n
    simp

theorem Gs_disjoint (I : Type u) (a b : I) (hab : a ≠ b) : Disjoint (Gs I a) (Gs I b) := by
  classical
  rw [Set.disjoint_left]
  intro p ha hb
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 p.2
  cases n with
  | zero => exact hab (hn (a, 0) (b, 0) (ha 0) (hb 0))
  | succ n =>
    have hn' : p.1 ∈ A I n := hn
    have := hn' ((Finset.range (n + 1)).image (fun k => (a, k))) (by
      intro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hj
      exact ha k)
    rw [Finset.card_image_of_injective _ (fun k l h => (Prod.mk.inj h).2), Finset.card_range] at this
    omega

theorem Gs_injective (I : Type u) : Function.Injective (Gs I) := by
  intro a b hab
  by_contra hne
  have hd := Gs_disjoint I a b hne
  rw [hab] at hd
  obtain ⟨p, hp⟩ := Gs_nonempty I b
  exact Set.disjoint_left.1 hd hp hp

theorem aux : ∀ κ : Cardinal.{u},
      ∃ (X : Type u) (_ : TopologicalSpace X),
        LindelofSpace X ∧ T3Space X ∧ OMA.S_mo_349151.CCC X ∧
        ∃ 𝒞 : Set (Set X),
          (∀ U ∈ 𝒞, @IsOpen X (OMA.S_mo_349151.gdeltaTopology X) U ∧ U.Nonempty) ∧
          𝒞.PairwiseDisjoint id ∧ κ < Cardinal.mk 𝒞 := by
  intro κ
  refine ⟨↥(XS (Set κ.out)), inferInstance, lindelof _, inferInstance, ccc _,
    Set.range (Gs (Set κ.out)), ?_, ?_, ?_⟩
  · rintro U ⟨a, rfl⟩
    exact ⟨TopologicalSpace.isOpen_generateFrom_of_mem (Gs_gdelta _ a), Gs_nonempty _ a⟩
  · rintro U ⟨a, rfl⟩ V ⟨b, rfl⟩ hne
    exact Gs_disjoint _ a b (fun h => hne (by rw [h]))
  · rw [Cardinal.mk_range_eq _ (Gs_injective _), Cardinal.mk_set, Cardinal.mk_out]
    exact Cardinal.cantor κ

end OMA.W229

theorem OMA.solution : type_of% @OMA.S_mo_349151.main := OMA.W229.aux
