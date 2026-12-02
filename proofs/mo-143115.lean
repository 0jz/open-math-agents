import OMAStatements.S_mo_143115
import Mathlib

namespace OMA.W262
open OMA.S_mo_143115

def P {n : ℕ} (e : Edge n) : Prop := e.1.1.val = 0 ∧ e.1.2.val = 1

instance {n : ℕ} (e : Edge n) : Decidable (P e) := by unfold P; infer_instance

def G0 (n : ℕ) (b : Bool) (e : Edge n) : Bool := b && decide (P e)

noncomputable def w0 (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

noncomputable def p0 (n : ℕ) (q : ℝ) (e : Edge n) : ℝ := if P e then q else 0

lemma P_unique {n : ℕ} (e e' : Edge n) (h : P e) (h' : P e') : e = e' := by
  obtain ⟨⟨a, b⟩, hab⟩ := e
  obtain ⟨⟨a', b'⟩, hab'⟩ := e'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  simp only at h1 h2 h1' h2'
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext; simp only; omega
  · apply Fin.ext; simp only; omega

lemma law (n : ℕ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    IsIndependentBernoulliLaw Bool (w0 q) (G0 n) (p0 n q) := by
  unfold IsIndependentBernoulliLaw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b; cases b <;> simp [w0] <;> linarith
  · simp [w0]
  · intro e; unfold p0; split_ifs <;> constructor <;> linarith
  · intro S
    rw [Fintype.sum_bool]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [w0]
    · have hf : ¬ (∀ e ∈ S, G0 n false e = true) := by
        obtain ⟨e, he⟩ := hS; intro h; simpa [G0] using h e he
      rw [if_neg hf, add_zero]
      by_cases hall : ∀ e ∈ S, P e
      · have ht : ∀ e ∈ S, G0 n true e = true := by
          intro e he; simp [G0, hall e he]
        rw [if_pos ht]
        obtain ⟨e, he⟩ := hS
        have hSe : S = {e} := Finset.eq_singleton_iff_unique_mem.2
          ⟨he, fun x hx => P_unique _ _ (hall x hx) (hall e he)⟩
        rw [hSe, Finset.prod_singleton]; simp [p0, hall e he, w0]
      · have ht : ¬ ∀ e ∈ S, G0 n true e = true := by
          intro h; apply hall; intro e he; simpa [G0] using h e he
        rw [if_neg ht]
        push_neg at hall; obtain ⟨e, he, hPe⟩ := hall
        exact (Finset.prod_eq_zero he (by simp [p0, hPe])).symm

lemma Hd_false (n : ℕ) : Hd (G0 n false) 1 = 0 := by
  simp [Hd, walkLevel, adj, G0]

lemma Hd_true_pos (n : ℕ) (hn : 3 ≤ n) : 0 < Hd (G0 n true) 1 := by
  simp only [Hd, Finset.Icc_self, Finset.sum_singleton]
  have nonneg : ∀ j : Fin n, 0 ≤ walkLevel (G0 n true) 1 j := by
    intro j; simp only [walkLevel]; split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (by split_ifs <;> norm_num)
        (by split_ifs <;> norm_num))
  have h1 : 1 ≤ walkLevel (G0 n true) 1 ⟨1, by omega⟩ := by
    simp only [walkLevel]
    rw [if_neg (by simp)]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg ?_ ?_)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
    · simp [adj, G0, P]
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  calc (0:ℝ) < 1 := one_pos
    _ ≤ walkLevel (G0 n true) 1 ⟨1, by omega⟩ := h1
    _ ≤ _ := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ _)

lemma tail_ge (n : ℕ) (hn : 3 ≤ n) (c q : ℝ) (hc : 0 < c) (hq0 : 0 < q)
    (hlog : 0 < Real.log (n : ℝ)) (hlt : c * q * Real.log (n : ℝ) < 1) :
    q ≤ TailHd Bool (w0 q) (G0 n) 1 c := by
  have hH := Hd_true_pos n hn
  have hM : MeanHd Bool (w0 q) (G0 n) 1 = q * Hd (G0 n true) 1 := by
    simp [MeanHd, Fintype.sum_bool, Hd_false, w0]
  unfold TailHd
  rw [Fintype.sum_bool, hM, Hd_false]
  have h1 : c * (q * Hd (G0 n true) 1) * Real.log (n : ℝ) < Hd (G0 n true) 1 := by
    calc c * (q * Hd (G0 n true) 1) * Real.log (n : ℝ)
        = (c * q * Real.log (n : ℝ)) * Hd (G0 n true) 1 := by ring
      _ < 1 * Hd (G0 n true) 1 := mul_lt_mul_of_pos_right hlt hH
      _ = Hd (G0 n true) 1 := one_mul _
  rw [if_pos h1]
  have h2 : ¬ (c * (q * Hd (G0 n true) 1) * Real.log (n : ℝ) < 0) := not_lt.2 (by positivity)
  rw [if_neg h2]; simp [w0]

lemma key (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') :
    ∃ n : ℕ, 3 ≤ n ∧ 2 * c' ≤ n ∧ c * (2 * c' / n) * Real.log n < 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * c ^ 2 * c' ^ 2 + 2 * c' + 3)
  have hcc : 0 ≤ 16 * c ^ 2 * c' ^ 2 := by positivity
  refine ⟨n, ?_, ?_, ?_⟩
  · have : (3:ℝ) < n := by linarith
    exact_mod_cast this.le
  · linarith
  · have hn0 : (0:ℝ) < n := by linarith
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have hlog : Real.log n ≤ 2 * Real.sqrt n := by
      have := Real.log_le_sub_one_of_pos hs
      rw [Real.log_sqrt hn0.le] at this; linarith
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have h4 : 4 * c * c' < Real.sqrt n := by
      by_contra hcon; push_neg at hcon
      have : (n:ℝ) ≤ (4 * c * c') ^ 2 := by rw [← hsq]; nlinarith
      nlinarith
    rw [show c * (2 * c' / n) * Real.log n = (2 * c * c' * Real.log n) / n by field_simp,
      div_lt_one hn0]
    calc 2 * c * c' * Real.log n ≤ 2 * c * c' * (2 * Real.sqrt n) := by gcongr
      _ = 4 * c * c' * Real.sqrt n := by ring
      _ < Real.sqrt n * Real.sqrt n := mul_lt_mul_of_pos_right h4 hs
      _ = n := hsq

end OMA.W262

open OMA.W262 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143115.main) := by
  rintro ⟨c, c', hc, hc', h⟩
  obtain ⟨n, hn3, hn2, hlt⟩ := key c c' hc hc'
  have hn3' : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0:ℝ) < n := by linarith
  have hlog : (1:ℝ) ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]
    have := Real.exp_one_lt_d9
    linarith
  have hq0 : 0 < 2 * c' / n := by positivity
  have hq1 : 2 * c' / n ≤ 1 := by rw [div_le_one hnpos]; exact hn2
  have h1 := h n hn3 1 le_rfl (by simpa using hlog) Bool (w0 (2 * c' / n)) (G0 n) (p0 n (2 * c' / n))
    (law n _ hq0.le hq1)
  have h2 := tail_ge n hn3 c (2 * c' / n) hc hq0 (by linarith) hlt
  have h3 : c' / n < 2 * c' / n := by
    apply div_lt_div_of_pos_right _ hnpos; linarith
  linarith
