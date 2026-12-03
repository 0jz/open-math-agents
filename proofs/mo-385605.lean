import OMAStatements.S_mo_385605
import Mathlib

namespace OMA.W265

open MeasureTheory Matrix

theorem cross {Ω : Type} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] (d x : Ω → ℝ) (hd : StronglyMeasurable[m] d) (hd2 : MemLp d 2 P)
    (hx : MemLp x 2 P) : ∫ ω, d ω * (x ω - (P[x | m]) ω) ∂P = 0 := by
  have hc : MemLp (P[x | m]) 2 P := hx.condExp one_le_two
  have i1 : Integrable (d * x) P := hd2.integrable_mul hx
  have i2 : Integrable (d * P[x | m]) P := hd2.integrable_mul hc
  have h1 : ∫ ω, (d * x) ω ∂P = ∫ ω, (d * P[x | m]) ω ∂P := by
    rw [← integral_condExp hm (f := d * x)]
    exact integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_left hd i1 (hx.integrable one_le_two))
  have h2 : (fun ω => d ω * (x ω - (P[x | m]) ω)) = fun ω => (d * x) ω - (d * P[x | m]) ω := by
    funext ω
    simp [mul_sub]
  rw [h2, integral_sub i1 i2, h1, sub_self]

theorem main_aux {Ω : Type} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (x h : Fin n → Ω → ℝ) (hx : ∀ i, MemLp (x i) 2 P)
    (hh : ∀ i, StronglyMeasurable[m] (h i)) (hh2 : ∀ i, MemLp (h i) 2 P) :
    ((Matrix.of fun i j => ∫ ω, (x i ω - h i ω) * (x j ω - h j ω) ∂P)
      - (Matrix.of fun i j => ∫ ω, (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω) ∂P)
        : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
  have hc : ∀ i, MemLp (P[x i | m]) 2 P := fun i => (hx i).condExp one_le_two
  let d : Fin n → Ω → ℝ := fun i => P[x i | m] - h i
  let e : Fin n → Ω → ℝ := fun i => x i - P[x i | m]
  have hd : ∀ i, StronglyMeasurable[m] (d i) := fun i => stronglyMeasurable_condExp.sub (hh i)
  have hd2 : ∀ i, MemLp (d i) 2 P := fun i => (hc i).sub (hh2 i)
  have he2 : ∀ i, MemLp (e i) 2 P := fun i => (hx i).sub (hc i)
  have hdd : ∀ i j, Integrable (d i * d j) P := fun i j => (hd2 i).integrable_mul (hd2 j)
  have key : ((Matrix.of fun i j => ∫ ω, (x i ω - h i ω) * (x j ω - h j ω) ∂P)
      - (Matrix.of fun i j => ∫ ω, (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω) ∂P)
        : Matrix (Fin n) (Fin n) ℝ) = Matrix.of fun i j => ∫ ω, (d i * d j) ω ∂P := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.of_apply]
    have c1 : ∫ ω, d j ω * (x i ω - (P[x i | m]) ω) ∂P = 0 :=
      cross hm P (d j) (x i) (hd j) (hd2 j) (hx i)
    have c2 : ∫ ω, d i ω * (x j ω - (P[x j | m]) ω) ∂P = 0 :=
      cross hm P (d i) (x j) (hd i) (hd2 i) (hx j)
    have i1 : Integrable (d j * e i) P := (hd2 j).integrable_mul (he2 i)
    have i2 : Integrable (d i * e j) P := (hd2 i).integrable_mul (he2 j)
    have i3 : Integrable (e i * e j) P := (he2 i).integrable_mul (he2 j)
    have e1 : (fun ω => (x i ω - h i ω) * (x j ω - h j ω)) =
        fun ω => (((e i * e j) ω + (d j * e i) ω) + (d i * e j) ω) + (d i * d j) ω := by
      funext ω
      simp only [Pi.mul_apply, Pi.sub_apply, d, e]
      ring
    have e2 : (fun ω => (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω)) =
        fun ω => (e i * e j) ω := by
      funext ω
      simp only [Pi.mul_apply, Pi.sub_apply, e]
    have c1' : ∫ ω, (d j * e i) ω ∂P = 0 := c1
    have c2' : ∫ ω, (d i * e j) ω ∂P = 0 := c2
    have I1 : Integrable (fun ω => (e i * e j) ω + (d j * e i) ω) P := i3.add i1
    have I2 : Integrable (fun ω => (e i * e j) ω + (d j * e i) ω + (d i * e j) ω) P := I1.add i2
    rw [e1, e2, integral_add I2 (hdd i j), integral_add I1 i2,
      integral_add i3 i1, c1', c2']
    ring
  rw [key]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    congr 1
    funext ω
    simp only [Pi.mul_apply]
    ring
  · intro v
    have hsq : star v ⬝ᵥ ((Matrix.of fun i j => ∫ ω, (d i * d j) ω ∂P) *ᵥ v)
        = ∫ ω, (∑ i, v i * d i ω) ^ 2 ∂P := by
      have e3 : (fun ω => (∑ i, v i * d i ω) ^ 2) =
          fun ω => ∑ i, ∑ j, v i * ((d i * d j) ω * v j) := by
        funext ω
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.mul_apply]
        ring
      rw [e3, integral_finsetSum]
      · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul, integral_mul_const]
        · intro j _
          exact ((hdd i j).mul_const _).const_mul _
      · intro i _
        refine integrable_finsetSum _ fun j _ => ?_
        exact ((hdd i j).mul_const _).const_mul _
    rw [hsq]
    exact integral_nonneg fun ω => sq_nonneg _

end OMA.W265

theorem OMA.solution : type_of% @OMA.S_mo_385605.main := by
  intro n p Ω mΩ P _ x Y g hx hY hg hg2
  exact OMA.W265.main_aux hY.comap_le P x (fun i ω => g i (Y ω)) hx
    (fun i => ((hg i).comp (comap_measurable Y)).stronglyMeasurable) hg2
