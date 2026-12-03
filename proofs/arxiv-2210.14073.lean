import OMAStatements.S_arxiv_2210_14073
import Mathlib
open scoped BigOperators Topology
open MeasureTheory Filter

private lemma bounds (b a : ℝ) (hb : 1 < b) (ha : 0 < a) (n : ℕ) :
    let I := ((a + n) ^ (1-b) - a ^ (1-b)) / (1-b)
    I ≤ ∑ i ∈ Finset.range n, (a + i) ^ (-b) ∧
    (∑ i ∈ Finset.range n, (a + ((i+1 : ℕ) : ℝ)) ^ (-b)) ≤ I := by
  have hm : AntitoneOn (fun x : ℝ => x ^ (-b)) (Set.Icc a (a+n)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hx.1) hxy (by linarith)
  have he := integral_rpow (a := a) (b := a+n) (r := -b) (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    simp [not_le.mpr ha]⟩)
  rw [show -b+1 = 1-b by ring] at he
  exact ⟨he ▸ hm.integral_le_sum, he ▸ hm.sum_le_integral⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14073.main := by
  intro b hb
  refine ⟨1 + 1/(b-1), by positivity, ?_⟩
  intro k
  let a : ℝ := (k : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  let f (n : ℕ) := (a+n)^(-b)
  have hs0 := Real.summable_nat_rpow.mpr (show -b < -1 by linarith)
  have hs : Summable f := by
    simpa only [f, a, Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc] using (summable_nat_add_iff (k+1)).2 hs0
  have ht : Tendsto (fun n : ℕ => a+(n : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 (fun r => ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge (r - a)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hz := (tendsto_rpow_neg_atTop (show 0 < b-1 by linarith)).comp ht
  have hl : Tendsto (fun n : ℕ => ((a+n)^(1-b)-a^(1-b))/(1-b)) atTop (𝓝 (a^(1-b)/(b-1))) := by
    have hh := (hz.sub_const (a^(1-b))).div_const (1-b)
    convert hh using 1 <;> simp [Function.comp_def]
    field_simp
    ring
    grind
  have h1 := le_of_tendsto_of_tendsto' hl hs.hasSum.tendsto_sum_nat (fun n => (bounds b a hb ha n).1)
  have hs' := (summable_nat_add_iff 1).2 hs
  have h2 := le_of_tendsto_of_tendsto' hs'.hasSum.tendsto_sum_nat hl (fun n => (bounds b a hb ha n).2)
  have he : (∑' j : ℕ, 1 / (((j+k+1 : ℕ) : ℝ)^b)) = ∑' n, f n := by
    apply tsum_congr
    intro n
    dsimp [f,a]
    rw [Real.rpow_neg (by positivity)]
    simp [one_div, add_comm, add_left_comm, add_assoc]
  dsimp only
  rw [he]
  change _ * a ^ _ ≤ _ ∧ _ ≤ _ * a ^ _
  constructor
  · linarith only [h1, show a^(1-b)/(b-1) = 1/(b-1)*a^(1-b) by ring]
  · rw [hs.tsum_eq_zero_add]
    have hf : f 0 ≤ a^(1-b) := by
      simp only [f, Nat.cast_zero, add_zero]
      apply Real.rpow_le_rpow_of_exponent_le
      · dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
      · linarith
    linarith only [h2,hf, show (1+1/(b-1))*a^(1-b) = a^(1-b)+a^(1-b)/(b-1) by ring]
