import OMAStatements.S_mo_494956
import Mathlib

namespace OMA.S_mo_494956

open scoped BigOperators

section AW

variable {E : Type*} [DivisionRing E]

/-- Artin-Whaples type independence: if z is linearly independent over the center,
then the maps x |-> a i * x * z i are independent over E. -/
lemma w_aw {ι : Type*} [DecidableEq ι] (z : ι → E)
    (hz : LinearIndependent (Subring.center E) z) :
    ∀ (s : Finset ι) (a : ι → E), (∀ x : E, ∑ i ∈ s, a i * x * z i = 0) → ∀ i ∈ s, a i = 0 := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro a h i₀ hi₀
  by_contra ha
  set c : ι → E := fun i => (a i₀)⁻¹ * a i with hc
  have hc1 : c i₀ = 1 := by simp [hc, ha]
  have h' : ∀ x : E, ∑ i ∈ s, c i * x * z i = 0 := by
    intro x
    have := congrArg (fun t => (a i₀)⁻¹ * t) (h x)
    simp only [mul_zero, Finset.mul_sum] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hc, mul_assoc]
  have hcomm : ∀ y : E, ∀ i ∈ s, c i * y = y * c i := by
    intro y
    have hd : ∀ i ∈ s.erase i₀, c i * y - y * c i = 0 := by
      apply ih (s.erase i₀) (Finset.erase_ssubset hi₀) (fun i => c i * y - y * c i)
      intro x
      have e1 := h' (y * x)
      have e2 := congrArg (fun t => y * t) (h' x)
      simp only [mul_zero, Finset.mul_sum] at e2
      have e3 : ∑ i ∈ s, (c i * y - y * c i) * x * z i = 0 := by
        have : ∑ i ∈ s, (c i * y - y * c i) * x * z i =
            ∑ i ∈ s, c i * (y * x) * z i - ∑ i ∈ s, y * (c i * x * z i) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          noncomm_ring
        rw [this, e1, e2, sub_zero]
      rw [← Finset.sum_erase_add _ _ hi₀, hc1] at e3
      simpa using e3
    intro i hi
    by_cases hii : i = i₀
    · rw [hii, hc1, one_mul, mul_one]
    · exact sub_eq_zero.1 (hd i (Finset.mem_erase.2 ⟨hii, hi⟩))
  have hcen : ∀ i ∈ s, c i ∈ Subring.center E := fun i hi =>
    Subring.mem_center_iff.2 (fun g => (hcomm g i hi).symm)
  have hsum : ∑ i ∈ s, c i * z i = 0 := by simpa using h' 1
  rw [linearIndependent_iff'] at hz
  let g : ι → Subring.center E := fun i => if hi : i ∈ s then ⟨c i, hcen i hi⟩ else 0
  have hg := hz s g (by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [g, hi, Subring.smul_def]) i₀ hi₀
  have : c i₀ = 0 := by simpa [g, hi₀] using congrArg Subtype.val hg
  rw [hc1] at this
  exact one_ne_zero this

lemma w_bound (K : Subfield E) (hK : IsMulCommutative K) [Module.Finite K E] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (z : ι → E) (hz : LinearIndependent (Subring.center E) z) :
    Fintype.card ι ≤ Module.finrank K E * Module.finrank K E := by
  classical
  set n := Module.finrank K E with hn
  let bs := Module.finBasis K E
  let Θ : (ι → K) →ₗ[K] (Fin n → E) :=
    { toFun := fun k j => ∑ i, (k i : E) * bs j * z i
      map_add' := by
        intro k l
        funext j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c k
        funext j
        simp [Finset.mul_sum, mul_assoc, Subfield.smul_def] }
  have hinj : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro k hk
    have hx : ∀ x : E, ∑ i, (k i : E) * x * z i = 0 := by
      intro x
      rw [← bs.sum_repr x]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      have hj : ∑ i, (k i : E) * bs j * z i = 0 := congrFun hk j
      have : ∑ i, (k i : E) * (bs.repr x j • bs j) * z i =
          (bs.repr x j : E) * ∑ i, (k i : E) * bs j * z i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hc : (k i : E) * (bs.repr x j : E) = (bs.repr x j : E) * (k i : E) :=
          congrArg Subtype.val (hK.is_comm.comm (k i) (bs.repr x j))
        rw [Subfield.smul_def, smul_eq_mul, ← mul_assoc, hc]
        simp only [mul_assoc]
      rw [this, hj, mul_zero]
    funext i
    exact Subtype.ext (w_aw z hz Finset.univ (fun i => (k i : E)) hx i (Finset.mem_univ _))
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype] at this
  simpa using this

lemma w_fin (N : ℕ)
    (H : ∀ s : Finset E, LinearIndependent (Subring.center E) (fun i : s => (i : E)) →
      s.card ≤ N) : Module.Finite (Subring.center E) E := by
  rw [← Module.rank_lt_aleph0_iff]
  exact lt_of_le_of_lt (rank_le H) (Cardinal.natCast_lt_aleph0 (n := N))

lemma w_op {ι : Type*} (z : ι → E) (hz : LinearIndependent (Subring.center E) z) :
    LinearIndependent (Subring.center Eᵐᵒᵖ) (fun i => MulOpposite.op (z i)) := by
  rw [linearIndependent_iff'] at hz ⊢
  intro t g hg i hi
  have hcen : ∀ i, MulOpposite.unop (g i : Eᵐᵒᵖ) ∈ Subring.center E := by
    intro i
    rw [Subring.mem_center_iff]
    intro y
    have := congrArg MulOpposite.unop
      (Subring.mem_center_iff.1 (g i).2 (MulOpposite.op y))
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at this
    exact this.symm
  let g' : ι → Subring.center E := fun i => ⟨MulOpposite.unop (g i : Eᵐᵒᵖ), hcen i⟩
  have hg' : ∑ i ∈ t, g' i • z i = 0 := by
    have := congrArg MulOpposite.unop hg
    rw [Finset.unop_sum, MulOpposite.unop_zero] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro j _
    have hc := Subring.mem_center_iff.1 (hcen j) (z j)
    simp only [Subring.smul_def, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, g']
    exact hc.symm
  have h0 := congrArg Subtype.val (hz t g' hg' i hi)
  apply Subtype.ext
  apply MulOpposite.unop_injective
  simpa [g'] using h0

end AW

end OMA.S_mo_494956

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_494956.main) := by
  intro h
  obtain ⟨b, hb, D, d, F, hF, hcase, hnot⟩ := h
  have hK : IsMulCommutative F := hF.prop
  apply hnot
  rcases hcase with ⟨hfin, -⟩ | ⟨hfin, -⟩
  · refine OMA.S_mo_494956.w_fin (Module.finrank F D * Module.finrank F D) ?_
    intro s hs
    classical
    simpa using OMA.S_mo_494956.w_bound F hK (fun i : s => (i : D)) hs
  · have hK' : IsMulCommutative (OMA.S_mo_494956.oppositeSubfield F) := by
      refine ⟨⟨fun a c => ?_⟩⟩
      apply Subtype.ext
      have ha : MulOpposite.unop (a : Dᵐᵒᵖ) ∈ F := a.2
      have hc : MulOpposite.unop (c : Dᵐᵒᵖ) ∈ F := c.2
      have := congrArg Subtype.val (hK.is_comm.comm ⟨_, ha⟩ ⟨_, hc⟩)
      apply MulOpposite.unop_injective
      simp only [Subfield.coe_mul, MulOpposite.unop_mul] at this ⊢
      exact this.symm
    refine OMA.S_mo_494956.w_fin (Module.finrank (OMA.S_mo_494956.oppositeSubfield F) Dᵐᵒᵖ *
      Module.finrank (OMA.S_mo_494956.oppositeSubfield F) Dᵐᵒᵖ) ?_
    intro s hs
    classical
    simpa using OMA.S_mo_494956.w_bound (OMA.S_mo_494956.oppositeSubfield F) hK'
      (fun i : s => MulOpposite.op (i : D)) (OMA.S_mo_494956.w_op _ hs)
