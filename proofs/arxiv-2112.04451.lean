import OMAStatements.S_arxiv_2112_04451
import Mathlib
open OMA.S_arxiv_2112_04451
private lemma mass (d : List Bool → ℝ) (hd : IsMartingale d) (n : ℕ) (s : List Bool) : ∑ t : Fin n → Bool, d (s ++ List.ofFn t) = (2:ℝ)^n * d s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n+1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := by intro p; simp
        right_inv := by intro f; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    rw [← e.sum_comp (fun t => d (s ++ List.ofFn t)), Fintype.sum_prod_type]
    change (∑ b : Bool, ∑ t : Fin n → Bool, d (s ++ List.ofFn (Fin.cons b t))) = _
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have h (b : Bool) (t : Fin n → Bool) : s ++ b :: List.ofFn t = (s ++ [b]) ++ List.ofFn t := by simp
    simp_rw [h, ih]
    rw [Fintype.sum_bool, pow_succ, mul_assoc, hd.2]
    ring

private lemma sizeBound (δ : ℚ) (k : ℕ) (h : 1 < δ) : (k:ℝ) ≤ (2:ℝ)^(len δ k) * (1 - 1/(δ:ℝ)) := by
  have hp : 0 < δ := by linarith
  have ha : 0 < 1 - 1/δ := sub_pos.mpr ((div_lt_one hp).mpr h)
  have hc : ((k:ℚ)+1)/(1-1/δ) ≤ (len δ k : ℚ) := Nat.le_ceil _
  have hm := (div_le_iff₀ ha).mp hc
  have he : len δ k ≤ 2^(len δ k) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have he' : (len δ k : ℚ) ≤ (2:ℚ)^(len δ k) := by exact_mod_cast he
  have hh : (k:ℚ) ≤ (2:ℚ)^(len δ k)*(1-1/δ) := by linarith [mul_le_mul_of_nonneg_right he' ha.le]
  exact_mod_cast hh

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := by
  intro δ k d s hδ hk hd hs
  classical
  let n := len δ k
  let G := Finset.univ.filter fun t : Fin n → Bool => d (s ++ List.ofFn t) < (δ:ℝ)*d s
  let B := Finset.univ \ G
  change k ≤ G.card
  have hB : (B.card:ℝ) * ((δ:ℝ)*d s) ≤ (2:ℝ)^n*d s := by
    rw [← mass d hd]
    calc
      _ = ∑ t ∈ B, (δ:ℝ)*d s := by simp
      _ ≤ ∑ t ∈ B, d (s ++ List.ofFn t) := by
        apply Finset.sum_le_sum
        intro t ht
        simpa [B,G,not_lt] using ht
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => hd.1 _)
  rw [← mul_assoc] at hB
  have hb := le_of_mul_le_mul_right hB hs
  have hp : 0 < (δ:ℝ) := by exact_mod_cast (show 0 < δ by linarith)
  have hb' := (le_div_iff₀ hp).mpr hb
  have hc : B.card + G.card = 2^n := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)]
    simp
  have hc' : (B.card:ℝ) + G.card = (2:ℝ)^n := by exact_mod_cast hc
  have hl := sizeBound δ k hδ
  change (k:ℝ) ≤ (2:ℝ)^n * _ at hl
  have : (k:ℝ) ≤ G.card := by rw [mul_sub, mul_one, mul_one_div] at hl; linarith
  exact_mod_cast this
