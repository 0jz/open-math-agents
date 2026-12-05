import OMAStatements.S_mo_28079
import Mathlib

open MeasureTheory Metric Set
open scoped Pointwise

namespace MO28079

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- the sphere measure, pushed forward to the ambient space -/
noncomputable def nu : Measure E3 :=
  Measure.map Subtype.val ((volume : Measure E3).toSphere)

lemma nu_apply (C : Set E3) (hC : MeasurableSet C) :
    nu C = (volume : Measure E3).toSphere (Subtype.val ⁻¹' C) :=
  Measure.map_apply measurable_subtype_coe hC

lemma nu_eq (C : Set E3) (hC : MeasurableSet C) :
    nu C = 3 * volume (Ioo (0:ℝ) 1 • (sphere (0:E3) 1 ∩ C)) := by
  rw [nu_apply C hC, Measure.toSphere_apply' _ (measurable_subtype_coe hC),
    Subtype.image_preimage_coe]
  simp

lemma cone_preimage (g : E3 ≃ₗᵢ[ℝ] E3) (C : Set E3) :
    Ioo (0:ℝ) 1 • (sphere (0:E3) 1 ∩ g ⁻¹' C)
      = g ⁻¹' (Ioo (0:ℝ) 1 • (sphere (0:E3) 1 ∩ C)) := by
  ext y
  simp only [Set.mem_smul, Set.mem_preimage, Set.mem_inter_iff, mem_sphere_iff_norm, sub_zero]
  constructor
  · rintro ⟨r, hr, x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨r, hr, g x, ⟨by simpa using hx1, hx2⟩, by simp⟩
  · rintro ⟨r, hr, z, ⟨hz1, hz2⟩, h⟩
    refine ⟨r, hr, g.symm z, ⟨by simpa using hz1, by simpa using hz2⟩, ?_⟩
    apply g.injective
    simp [h]

lemma nu_preimage (g : E3 ≃ₗᵢ[ℝ] E3) (C : Set E3) (hC : MeasurableSet C) :
    nu (g ⁻¹' C) = nu C := by
  rw [nu_eq _ (g.continuous.measurable hC), nu_eq _ hC, cone_preimage]
  congr 1
  exact (g.measurePreserving).measure_preimage_emb g.toHomeomorph.measurableEmbedding _

lemma nu_plane (c : Fin 3 → ℝ) (hc : c 0 ≠ 0) :
    nu {x : E3 | ∑ k, x k * c k = 0} = 0 := by
  have hcl : MeasurableSet {x : E3 | ∑ k, x k * c k = 0} := by
    apply IsClosed.measurableSet
    exact isClosed_eq (by fun_prop) continuous_const
  rw [nu_eq _ hcl]
  set ℓ : E3 →ₗ[ℝ] ℝ := (innerSL ℝ (WithLp.toLp 2 c : E3)).toLinearMap with hℓ
  have hmem : ∀ x : E3, ℓ x = ∑ k, x k * c k := by
    intro x
    simp [hℓ, PiLp.inner_apply]
  have hsub : Ioo (0:ℝ) 1 • (sphere (0:E3) 1 ∩ {x : E3 | ∑ k, x k * c k = 0})
      ⊆ (LinearMap.ker ℓ : Set E3) := by
    rintro y ⟨r, hr, x, ⟨hx1, hx2⟩, rfl⟩
    have hx2' : ∑ k, x k * c k = 0 := hx2
    show r • x ∈ LinearMap.ker ℓ
    rw [LinearMap.mem_ker, map_smul, hmem, hx2']
    simp
  have hne : LinearMap.ker ℓ ≠ ⊤ := by
    intro h
    have : (EuclideanSpace.single 0 1 : E3) ∈ LinearMap.ker ℓ := by rw [h]; trivial
    rw [LinearMap.mem_ker, hmem] at this
    simp at this
    exact hc this
  have h0 : volume (LinearMap.ker ℓ : Set E3) = 0 := Measure.addHaar_submodule _ _ hne
  have := measure_mono_null hsub h0
  simp [this]

/-- open half spaces with a sign-vector normal -/
def Uc (s : Fin 3 → Bool) : Set E3 :=
  {x : E3 | 0 < ∑ k : Fin 3, x k * (if s k then (1:ℝ) else -1)}

lemma Uc_meas (s : Fin 3 → Bool) : MeasurableSet (Uc s) :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet

def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_true : sg true = 1 := by simp [sg]
lemma sg_false : sg false = -1 := by simp [sg]

/-- signed permutation matrices as linear isometries -/
noncomputable def SP3 (p0 p1 p2 : Fin 3) (hp : Function.Bijective ![p0, p1, p2])
    (b0 b1 b2 : Bool) : E3 ≃ₗᵢ[ℝ] E3 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ofBijective ![p0, p1, p2] hp).symm).trans
    (LinearIsometryEquiv.piLpCongrRight 2
      (fun k => if ![b0, b1, b2] k then LinearIsometryEquiv.refl ℝ ℝ
        else LinearIsometryEquiv.neg ℝ))

lemma SP3_0 (p0 p1 p2 : Fin 3) (hp : Function.Bijective ![p0, p1, p2])
    (b0 b1 b2 : Bool) (x : E3) : (SP3 p0 p1 p2 hp b0 b1 b2 x) 0 = sg b0 * x p0 := by
  cases b0 <;> simp [SP3, sg]

lemma SP3_1 (p0 p1 p2 : Fin 3) (hp : Function.Bijective ![p0, p1, p2])
    (b0 b1 b2 : Bool) (x : E3) : (SP3 p0 p1 p2 hp b0 b1 b2 x) 1 = sg b1 * x p1 := by
  cases b1 <;> simp [SP3, sg]

lemma SP3_2 (p0 p1 p2 : Fin 3) (hp : Function.Bijective ![p0, p1, p2])
    (b0 b1 b2 : Bool) (x : E3) : (SP3 p0 p1 p2 hp b0 b1 b2 x) 2 = sg b2 * x p2 := by
  cases b2 <;> simp [SP3, sg]

lemma three (C : Set E3) (hC : MeasurableSet C) (g1 g2 : E3 ≃ₗᵢ[ℝ] E3)
    (h1 : Disjoint C (g1 ⁻¹' C)) (h2 : Disjoint C (g2 ⁻¹' C))
    (h3 : Disjoint (g1 ⁻¹' C) (g2 ⁻¹' C)) : 3 * nu C ≤ nu univ := by
  have hm1 : MeasurableSet (g1 ⁻¹' C) := g1.continuous.measurable hC
  have hm2 : MeasurableSet (g2 ⁻¹' C) := g2.continuous.measurable hC
  have hd : Disjoint (C ∪ g1 ⁻¹' C) (g2 ⁻¹' C) := Disjoint.union_left h2 h3
  have h : nu (C ∪ g1 ⁻¹' C ∪ g2 ⁻¹' C) = nu C + nu C + nu C := by
    rw [measure_union hd hm2, measure_union h1 hm1, nu_preimage g1 C hC, nu_preimage g2 C hC]
  calc 3 * nu C = nu C + nu C + nu C := by ring
    _ = nu (C ∪ g1 ⁻¹' C ∪ g2 ⁻¹' C) := h.symm
    _ ≤ nu univ := measure_mono (subset_univ _)

lemma nu_half (s : Fin 3 → Bool) : nu univ ≤ 2 * nu (Uc s) := by
  have hneg : nu ((LinearIsometryEquiv.neg ℝ (E := E3)) ⁻¹' Uc s) = nu (Uc s) :=
    nu_preimage _ _ (Uc_meas s)
  have hP : nu {x : E3 | ∑ k, x k * (if s k then (1:ℝ) else -1) = 0} = 0 :=
    nu_plane (fun k => if s k then (1:ℝ) else -1) (by split_ifs <;> norm_num)
  have hcov : (univ : Set E3) ⊆ Uc s ∪ {x : E3 | ∑ k, x k * (if s k then (1:ℝ) else -1) = 0}
      ∪ (LinearIsometryEquiv.neg ℝ (E := E3)) ⁻¹' Uc s := by
    intro x _
    rcases lt_trichotomy (∑ k, x k * (if s k then (1:ℝ) else -1)) 0 with h | h | h
    · right
      show 0 < ∑ k : Fin 3, (LinearIsometryEquiv.neg ℝ (E := E3) x) k * (if s k then (1:ℝ) else -1)
      have : ∑ k : Fin 3, (LinearIsometryEquiv.neg ℝ (E := E3) x) k * (if s k then (1:ℝ) else -1)
          = - ∑ k, x k * (if s k then (1:ℝ) else -1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs <;> simp
      rw [this]; linarith
    · left; right; exact h
    · left; left; exact h
  calc nu univ ≤ nu (Uc s ∪ {x : E3 | ∑ k, x k * (if s k then (1:ℝ) else -1) = 0}
      ∪ (LinearIsometryEquiv.neg ℝ (E := E3)) ⁻¹' Uc s) := measure_mono hcov
    _ ≤ nu (Uc s) + nu {x : E3 | ∑ k, x k * (if s k then (1:ℝ) else -1) = 0}
        + nu ((LinearIsometryEquiv.neg ℝ (E := E3)) ⁻¹' Uc s) :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ = 2 * nu (Uc s) := by rw [hP, hneg]; ring


lemma nu_pair_top (t : Fin 3 → Bool) (ht : t ≠ fun _ => true) :
    3 * nu (Uc (fun _ => true) ∩ Uc t) ≤ nu univ := by
  have hm : MeasurableSet (Uc (fun _ => true) ∩ Uc t) := (Uc_meas _).inter (Uc_meas _)
  rcases h0 : t 0 with _ | _ <;> rcases h1 : t 1 with _ | _ <;> rcases h2 : t 2 with _ | _
  · -- FFF
    refine three _ hm (SP3 0 1 2 (by decide) true true true) (SP3 0 1 2 (by decide) true true true)
      ?_ ?_ ?_ <;>
    · refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
      simp only [Uc, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, SP3_0, SP3_1, SP3_2,
        Fin.sum_univ_three, h0, h1, h2, sg_true, Bool.false_eq_true, ↓reduceIte]
        at hx hx'
      linarith [hx.1, hx.2, hx'.1, hx'.2]
  · -- FFT
    refine three _ hm (SP3 0 1 2 (by decide) true false false)
      (SP3 2 1 0 (by decide) true false true) ?_ ?_ ?_ <;>
    · refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
      simp only [Uc, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, SP3_0, SP3_1, SP3_2,
        Fin.sum_univ_three, h0, h1, h2, sg_true, sg_false, Bool.false_eq_true, ↓reduceIte]
        at hx hx'
      linarith [hx.1, hx.2, hx'.1, hx'.2]
  · -- FTF
    refine three _ hm (SP3 0 1 2 (by decide) false false true)
      (SP3 0 2 1 (by decide) false true true) ?_ ?_ ?_ <;>
    · refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
      simp only [Uc, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, SP3_0, SP3_1, SP3_2,
        Fin.sum_univ_three, h0, h1, h2, sg_true, sg_false, Bool.false_eq_true, ↓reduceIte]
        at hx hx'
      linarith [hx.1, hx.2, hx'.1, hx'.2]
  · -- FTT
    refine three _ hm (SP3 2 1 0 (by decide) true false true)
      (SP3 1 2 0 (by decide) true false false) ?_ ?_ ?_ <;>
    · refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
      simp only [Uc, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, SP3_0, SP3_1, SP3_2,
        Fin.sum_univ_three, h0, h1, h2, sg_true, sg_false, Bool.false_eq_true, ↓reduceIte]
        at hx hx'
      linarith [hx.1, hx.2, hx'.1, hx'.2]
  · -- TFF
    refine three _ hm (SP3 0 1 2 (by decide) false true false)
      (SP3 1 0 2 (by decide) true true false) ?_ ?_ ?_ <;>
    · refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
      simp only [Uc, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, SP3_0, SP3_1, SP3_2,
        Fin.sum_univ_three, h0, h1, h2, sg_true, sg_false, Bool.false_eq_true, ↓reduceIte]
        at hx hx'
      linarith [hx.1, hx.2, hx'.1, hx'.2]
  · -- TFT
    refine three _ hm (SP3 2 0 1 (by decide) false true true)
      (SP3 0 2 1 (by decide) false true false) ?_ ?_ ?_ <;>
    · refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
      simp only [Uc, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, SP3_0, SP3_1, SP3_2,
        Fin.sum_univ_three, h0, h1, h2, sg_true, sg_false, Bool.false_eq_true, ↓reduceIte]
        at hx hx'
      linarith [hx.1, hx.2, hx'.1, hx'.2]
  · -- TTF
    refine three _ hm (SP3 0 2 1 (by decide) false true true)
      (SP3 1 2 0 (by decide) false false true) ?_ ?_ ?_ <;>
    · refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
      simp only [Uc, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, SP3_0, SP3_1, SP3_2,
        Fin.sum_univ_three, h0, h1, h2, sg_true, sg_false, Bool.false_eq_true, ↓reduceIte]
        at hx hx'
      linarith [hx.1, hx.2, hx'.1, hx'.2]
  · -- TTT
    exfalso
    apply ht
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2

lemma flip_aux (a b : Bool) (y : ℝ) :
    sg a * y * (if (a == b) = true then (1:ℝ) else -1) = y * (if b = true then (1:ℝ) else -1) := by
  cases a <;> cases b <;> simp [sg]

lemma Uc_flip (s t : Fin 3 → Bool) :
    (SP3 0 1 2 (by decide) (s 0) (s 1) (s 2)) ⁻¹' Uc (fun k => s k == t k) = Uc t := by
  ext x
  have hk : ∀ k : Fin 3, (SP3 0 1 2 (by decide) (s 0) (s 1) (s 2) x) k
      * (if (s k == t k) = true then (1:ℝ) else -1) = x k * (if t k = true then (1:ℝ) else -1) := by
    intro k
    have : (SP3 0 1 2 (by decide) (s 0) (s 1) (s 2) x) k = sg (s k) * x k := by
      fin_cases k
      · exact SP3_0 _ _ _ _ _ _ _ _
      · exact SP3_1 _ _ _ _ _ _ _ _
      · exact SP3_2 _ _ _ _ _ _ _ _
    rw [this]
    exact flip_aux (s k) (t k) (x k)
  show (0 < ∑ k : Fin 3, (SP3 0 1 2 (by decide) (s 0) (s 1) (s 2) x) k
      * (if (s k == t k) = true then (1:ℝ) else -1))
    ↔ (0 < ∑ k : Fin 3, x k * (if t k = true then (1:ℝ) else -1))
  rw [Finset.sum_congr rfl (fun k _ => hk k)]

lemma nu_pair (s s' : Fin 3 → Bool) (h : s ≠ s') : 3 * nu (Uc s ∩ Uc s') ≤ nu univ := by
  have key : Uc s ∩ Uc s' = (SP3 0 1 2 (by decide) (s 0) (s 1) (s 2)) ⁻¹'
      (Uc (fun k => s k == s k) ∩ Uc (fun k => s k == s' k)) := by
    rw [preimage_inter, Uc_flip, Uc_flip]
  have htop : (fun k => s k == s k) = fun _ => true := by
    funext k
    simp
  rw [key, nu_preimage _ _ ((Uc_meas _).inter (Uc_meas _)), htop]
  apply nu_pair_top
  intro h'
  apply h
  funext k
  have := congrFun h' k
  simpa using this


lemma bonf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {ι : Type*}
    [DecidableEq ι] (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (a c : ℝ) (F : Finset ι)
    (ha : ∀ i ∈ F, a ≤ μ.real (A i))
    (hc : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → μ.real (A i ∩ A j) ≤ c) :
    (F.card : ℝ) * a - (F.card.choose 2 : ℝ) * c ≤ μ.real (⋃ i ∈ F, A i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert s F hs ih =>
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hs]
    have hB : MeasurableSet (⋃ i ∈ F, A i) := Finset.measurableSet_biUnion _ (fun i _ => hA i)
    have h1 := measureReal_union_add_inter (μ := μ) (s := A s) hB (measure_ne_top _ _)
      (measure_ne_top _ _)
    have h2 : μ.real (A s ∩ ⋃ i ∈ F, A i) ≤ F.card * c := by
      rw [Set.inter_iUnion₂]
      calc μ.real (⋃ i ∈ F, A s ∩ A i) ≤ ∑ i ∈ F, μ.real (A s ∩ A i) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _i ∈ F, c := Finset.sum_le_sum (fun i hi =>
            hc s (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
              (by rintro rfl; exact hs hi))
        _ = F.card * c := by simp
    have h3 := ha s (Finset.mem_insert_self _ _)
    have h4 : (F.card + 1).choose 2 = F.card + F.card.choose 2 := by
      rw [Nat.choose_succ_succ' F.card 1, Nat.choose_one_right]
    rw [h4]
    push_cast
    linarith

abbrev S2 := sphere (0 : E3) 1

noncomputable abbrev sig : Measure S2 := (volume : Measure E3).toSphere

def U (s : Fin 3 → Bool) : Set S2 := Subtype.val ⁻¹' Uc s

lemma U_meas (s : Fin 3 → Bool) : MeasurableSet (U s) := measurable_subtype_coe (Uc_meas s)

lemma sig_half (s : Fin 3 → Bool) : sig univ ≤ 2 * sig (U s) := by
  have h := nu_half s
  rw [nu_apply _ MeasurableSet.univ, nu_apply _ (Uc_meas s)] at h
  exact h

lemma sig_pair (s s' : Fin 3 → Bool) (hne : s ≠ s') : 3 * sig (U s ∩ U s') ≤ sig univ := by
  have h := nu_pair s s' hne
  rw [nu_apply _ MeasurableSet.univ, nu_apply _ ((Uc_meas s).inter (Uc_meas s'))] at h
  exact h

lemma m_pos : 0 < (sig univ).toReal := by
  apply ENNReal.toReal_pos
  · exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  · exact measure_ne_top _ _

lemma sig_half_real (s : Fin 3 → Bool) : (sig univ).toReal / 2 ≤ (sig (U s)).toReal := by
  have h := ENNReal.toReal_mono (by finiteness) (sig_half s)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  linarith

lemma sig_pair_real (s s' : Fin 3 → Bool) (hne : s ≠ s') :
    (sig (U s ∩ U s')).toReal ≤ (sig univ).toReal / 3 := by
  have h := ENNReal.toReal_mono (by finiteness) (sig_pair s s' hne)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  linarith

/-- the product events -/
def P (s : Fin 3 → Bool) : Set (Fin 7 → S2) := Set.univ.pi (fun _ : Fin 7 => U s)

lemma P_meas (s : Fin 3 → Bool) : MeasurableSet (P s) :=
  MeasurableSet.univ_pi (fun _ => U_meas s)

lemma mu_P (s : Fin 3 → Bool) :
    (Measure.pi (fun _ : Fin 7 => sig)).real (P s) = ((sig (U s)).toReal) ^ 7 := by
  unfold P
  rw [measureReal_def, Measure.pi_pi]
  simp

lemma mu_PP (s s' : Fin 3 → Bool) :
    (Measure.pi (fun _ : Fin 7 => sig)).real (P s ∩ P s') = ((sig (U s ∩ U s')).toReal) ^ 7 := by
  unfold P
  rw [← Set.pi_inter_distrib, measureReal_def, Measure.pi_pi]
  simp

lemma mu_univ :
    ((Measure.pi (fun _ : Fin 7 => sig)) Set.univ).toReal = ((sig univ).toReal) ^ 7 := by
  rw [Measure.pi_univ]
  simp

lemma key : (8:ℝ) / 128 - 28 / 2187 ≤
    ((Measure.pi (fun _ : Fin 7 => sig))
      {x : Fin 7 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ∃ s : Fin 3 → Bool, ∀ j : Fin 7,
          0 ≤ ∑ k : Fin 3, (x j : EuclideanSpace ℝ (Fin 3)) k * (if s k then (1 : ℝ) else -1)}).toReal
      / ((Measure.pi (fun _ : Fin 7 => sig)) Set.univ).toReal := by
  have hm := m_pos
  set m := (sig univ).toReal with hmdef
  have hb := bonf (Measure.pi (fun _ : Fin 7 => sig)) P P_meas ((m / 2) ^ 7) ((m / 3) ^ 7)
    Finset.univ
    (fun s _ => by
      rw [mu_P]
      exact pow_le_pow_left₀ (by positivity) (sig_half_real s) 7)
    (fun s _ s' _ hne => by
      rw [mu_PP]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (sig_pair_real s s' hne) 7)
  have hcard : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by
    simp
  have hch : Nat.choose 8 2 = 28 := by decide
  rw [hcard, hch] at hb
  have hsub : (⋃ s ∈ (Finset.univ : Finset (Fin 3 → Bool)), P s) ⊆
      {x : Fin 7 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ∃ s : Fin 3 → Bool, ∀ j : Fin 7,
          0 ≤ ∑ k : Fin 3, (x j : EuclideanSpace ℝ (Fin 3)) k * (if s k then (1 : ℝ) else -1)} := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hx
    obtain ⟨s, hs⟩ := hx
    refine ⟨s, fun j => ?_⟩
    have hj : x j ∈ U s := hs j (Set.mem_univ j)
    exact le_of_lt hj
  have hmono := measureReal_mono (μ := Measure.pi (fun _ : Fin 7 => sig)) hsub
  rw [measureReal_def, measureReal_def] at hmono
  rw [measureReal_def] at hb
  rw [mu_univ, le_div_iff₀ (pow_pos hm 7)]
  have e : ((8:ℝ) / 128 - 28 / 2187) * m ^ 7 = (8:ℝ) * (m / 2) ^ 7 - 28 * (m / 3) ^ 7 := by ring
  rw [e]
  push_cast at hb
  linarith

lemma sphere_lb : (8:ℝ) / 128 - 28 / 2187 ≤ OMA.S_mo_28079.sphereProb 3 7 := by
  unfold OMA.S_mo_28079.sphereProb
  exact key

lemma string_ub : OMA.S_mo_28079.stringProb 3 7 ≤ 6 / 128 := by
  unfold OMA.S_mo_28079.stringProb
  have hcard : Nat.card {f : Fin 7 → Fin 3 → Bool // ∃ k : Fin 3, ∀ i j : Fin 7, f i k = f j k}
      ≤ 6 * 2 ^ 14 := by
    classical
    let φ : {f : Fin 7 → Fin 3 → Bool // ∃ k : Fin 3, ∀ i j : Fin 7, f i k = f j k} →
        Fin 3 × Bool × (Fin 7 → Fin 2 → Bool) :=
      fun f => (Classical.choose f.2, f.1 0 (Classical.choose f.2),
        fun i j => f.1 i ((Classical.choose f.2).succAbove j))
    have hφ : Function.Injective φ := by
      intro f g hfg
      simp only [φ, Prod.mk.injEq] at hfg
      obtain ⟨hk, hb, hr⟩ := hfg
      have hf := Classical.choose_spec f.2
      have hg := Classical.choose_spec g.2
      apply Subtype.ext
      funext i l
      by_cases hl : l = Classical.choose f.2
      · rw [hl, hf i 0, hb, hk, hg 0 i]
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hl
        have h1 := congrFun (congrFun hr i) j
        rw [← hj]
        rw [hk] at h1 ⊢
        rw [hk] at hj
        exact h1
    have h := Nat.card_le_card_of_injective φ hφ
    have e : Nat.card (Fin 3 × Bool × (Fin 7 → Fin 2 → Bool)) = 6 * 2 ^ 14 := by
      simp [Nat.card_eq_fintype_card]
    rw [e] at h
    exact h
  have hcard' : (Nat.card {f : Fin 7 → Fin 3 → Bool // ∃ k : Fin 3, ∀ i j : Fin 7, f i k = f j k} : ℝ)
      ≤ 6 * 2 ^ 14 := by exact_mod_cast hcard
  have aux : ∀ N : ℝ, N ≤ 6 * 2 ^ 14 → N / 2 ^ (3 * 7) ≤ 6 / 128 := by
    intro N hN
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_num at hN ⊢
    linarith
  exact aux _ hcard'

end MO28079

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_28079.main) := by
  intro h
  have h1 := h 3 7 (by norm_num)
  have h2 := MO28079.sphere_lb
  have h3 := MO28079.string_ub
  rw [h1] at h2
  norm_num at h2 h3
  linarith
