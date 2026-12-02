import OMAStatements.S_mo_492698
import Mathlib

namespace OMA.W239

open OMA.S_mo_492698

def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma sg_pos (b : Bool) : 0 < sg b ↔ b = true := by cases b <;> simp [sg]

noncomputable def gmap (b : Bool × Bool) (u : ℝ × ℝ) : V :=
  ⟨(sg b.1 * Real.exp u.1, sg b.2 * Real.exp u.2, sg b.1 * sg b.2 * Real.exp (-u.1 - u.2)), by
    simp only [V, Set.mem_ofPred_eq]
    have h1 := sg_sq b.1
    have h2 := sg_sq b.2
    have h3 : Real.exp u.1 * Real.exp u.2 * Real.exp (-u.1 - u.2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; simp
    linear_combination (sg b.2 * sg b.2 * (Real.exp u.1 * Real.exp u.2 * Real.exp (-u.1 - u.2))) * h1
      + (Real.exp u.1 * Real.exp u.2 * Real.exp (-u.1 - u.2)) * h2 + h3⟩

lemma gmap_cont (b : Bool × Bool) : Continuous (gmap b) := by
  apply Continuous.subtype_mk
  fun_prop

lemma ne_x (v : V) : v.1.1 ≠ 0 := by
  intro h; have := v.2; simp only [V, Set.mem_ofPred_eq, h] at this; norm_num at this

lemma ne_y (v : V) : v.1.2.1 ≠ 0 := by
  intro h; have := v.2; simp only [V, Set.mem_ofPred_eq, h] at this; norm_num at this

lemma clopen_x : IsClopen {v : V | 0 < v.1.1} := by
  constructor
  · have : {v : V | 0 < v.1.1} = {v : V | 0 ≤ v.1.1} := by
      ext v; simp only [Set.mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (ne_x v).symm⟩
    rw [this]
    exact isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)
  · exact isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)

lemma clopen_y : IsClopen {v : V | 0 < v.1.2.1} := by
  constructor
  · have : {v : V | 0 < v.1.2.1} = {v : V | 0 ≤ v.1.2.1} := by
      ext v; simp only [Set.mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (ne_y v).symm⟩
    rw [this]
    exact isClosed_le continuous_const
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  · exact isOpen_lt continuous_const
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

lemma comp_iff {s : Set V} (hs : IsClopen s) (v w : V) (h : w ∈ connectedComponent v) :
    (v ∈ s ↔ w ∈ s) := by
  by_cases hv : v ∈ s
  · exact ⟨fun _ => hs.connectedComponent_subset hv h, fun _ => hv⟩
  · have := hs.compl.connectedComponent_subset hv h
    exact ⟨fun h' => absurd h' hv, fun h' => absurd h' this⟩

lemma gmap_mem (v : V) :
    v = gmap (decide (0 < v.1.1), decide (0 < v.1.2.1))
      (Real.log |v.1.1|, Real.log |v.1.2.1|) := by
  obtain ⟨⟨x, y, z⟩, h⟩ := v
  simp only [V, Set.mem_ofPred_eq] at h
  have hx : x ≠ 0 := by rintro rfl; norm_num at h
  have hy : y ≠ 0 := by rintro rfl; norm_num at h
  have ex : Real.exp (Real.log |x|) = |x| := Real.exp_log (abs_pos.2 hx)
  have ey : Real.exp (Real.log |y|) = |y| := Real.exp_log (abs_pos.2 hy)
  have ez : Real.exp (-Real.log |x| - Real.log |y|) = (|x| * |y|)⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg, ex, ey, mul_inv]
  apply Subtype.ext
  simp only [gmap, ex, ey, ez]
  have hz : z = (x * y)⁻¹ := by
    field_simp
    linear_combination h
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy' <;>
    simp [sg, abs_of_neg, abs_of_pos, hx', hy', not_lt.2 hx'.le, not_lt.2 hy'.le, hz, mul_comm]

end OMA.W239

open OMA.W239 in
theorem OMA.solution : type_of% @OMA.S_mo_492698.main := by
  have key : Function.Bijective
      (fun b : Bool × Bool => (ConnectedComponents.mk (gmap b (0, 0)))) := by
    constructor
    · intro b b' hbb
      simp only at hbb
      have hm := ConnectedComponents.coe_eq_coe'.1 hbb
      have h1 := comp_iff clopen_x _ _ hm
      have h2 := comp_iff clopen_y _ _ hm
      simp only [Set.mem_ofPred_eq, gmap, Real.exp_zero, mul_one, sg_pos] at h1 h2
      rcases b with ⟨b1, b2⟩
      rcases b' with ⟨b1', b2'⟩
      simp only at h1 h2
      cases b1 <;> cases b2 <;> cases b1' <;> cases b2' <;> simp_all
    · intro c
      obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe c
      refine ⟨(decide (0 < v.1.1), decide (0 < v.1.2.1)), ?_⟩
      simp only
      apply ConnectedComponents.coe_eq_coe'.2
      have hc := (isConnected_range (gmap_cont
        (decide (0 < v.1.1), decide (0 < v.1.2.1)))).isPreconnected
      have hv : v ∈ Set.range (gmap (decide (0 < v.1.1), decide (0 < v.1.2.1))) :=
        ⟨_, (gmap_mem v).symm⟩
      exact hc.subset_connectedComponent hv ⟨_, rfl⟩
  rw [← Nat.card_eq_of_bijective _ key]
  simp

