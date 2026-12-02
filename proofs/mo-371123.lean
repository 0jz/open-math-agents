import OMAStatements.S_mo_371123
import Mathlib

namespace OMA.W246b
open OMA.S_mo_371123 Set

theorem run_det (A : Strategy) (g : Input) : ∀ (n m : ℕ) (tr : Transcript) (o o' : Option I),
    run A g n tr = some o → run A g m tr = some o' → o = o' := by
  intro n
  induction n with
  | zero =>
    intro m tr o o' h h'
    rcases hA : A tr with q | out
    · simp [run, hA] at h
    · cases m <;> simp [run, hA] at h h' <;> rw [← h, ← h']
  | succ n ih =>
    intro m tr o o' h h'
    rcases hA : A tr with q | out
    · cases m with
      | zero => simp [run, hA] at h'
      | succ m =>
        simp only [run, hA] at h h'
        exact ih m _ o o' h h'
    · cases m <;> simp [run, hA] at h h' <;> rw [← h, ← h']

def pt : Query → I
  | .forward x => x
  | .inverse y => y

theorem resp_fix (g : Input) (q : Query) (h : g.eval (pt q) = pt q) :
    response g q = some (pt q) := by
  cases q with
  | forward x => simp only [response, pt] at *; rw [h]
  | inverse y =>
    simp only [response, pt] at *
    split_ifs with hex
    · congr 1
      apply g.increasing.injective
      rw [Classical.choose_spec hex, h]
    · exact absurd ⟨y, h⟩ hex

def g0 : Input := ⟨id, continuous_id, strictMono_id⟩

theorem key (A : Strategy) : ∀ (n : ℕ) (tr : Transcript) (out : Option I),
    run A g0 n tr = some out → ∃ F : Finset ℝ, ∀ g : Input,
      (∀ x : I, (x : ℝ) ∈ F → g.eval x = x) → run A g n tr = some out := by
  intro n
  induction n with
  | zero =>
    intro tr out h
    rcases hA : A tr with q | o
    · simp [run, hA] at h
    · refine ⟨∅, fun g _ => ?_⟩
      simp only [run, hA] at h ⊢
      exact h
  | succ n ih =>
    intro tr out h
    rcases hA : A tr with q | o
    · simp only [run, hA] at h
      rw [resp_fix g0 q rfl] at h
      obtain ⟨F, hF⟩ := ih _ out h
      refine ⟨insert ((pt q : I) : ℝ) F, fun g hg => ?_⟩
      simp only [run, hA]
      rw [resp_fix g q (hg _ (Finset.mem_insert_self _ _))]
      exact hF g (fun x hx => hg x (Finset.mem_insert_of_mem hx))
    · refine ⟨∅, fun g _ => ?_⟩
      simp only [run, hA] at h ⊢
      exact h

noncomputable def hf (a b x : ℝ) : ℝ := x + max 0 ((x - a) * (b - x))

theorem hf_of_nonpos {a b x : ℝ} (h : (x - a) * (b - x) ≤ 0) : hf a b x = x := by
  simp [hf, max_eq_left h]

theorem hf_of_pos {a b x : ℝ} (h : 0 ≤ (x - a) * (b - x)) :
    hf a b x = x + (x - a) * (b - x) := by
  simp [hf, max_eq_right h]

theorem hf_ge (a b x : ℝ) : x ≤ hf a b x := by
  unfold hf; linarith [le_max_left 0 ((x - a) * (b - x))]

theorem pos_iff {a b x : ℝ} (hab : a < b) (h : 0 < (x - a) * (b - x)) : a < x ∧ x < b := by
  constructor <;> by_contra hc <;> rw [not_lt] at hc
  · have := mul_nonneg (sub_nonneg.2 hc) (by linarith : (0:ℝ) ≤ b - x)
    nlinarith
  · have := mul_nonneg (sub_nonneg.2 hc) (by linarith : (0:ℝ) ≤ x - a)
    nlinarith

theorem hf_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) {x y : ℝ} (hxy : x < y) :
    hf a b x < hf a b y := by
  rcases le_or_gt ((x - a) * (b - x)) 0 with hx | hx
  · rw [hf_of_nonpos hx]; exact lt_of_lt_of_le hxy (hf_ge a b y)
  · obtain ⟨hx1, hx2⟩ := pos_iff hab hx
    rw [hf_of_pos hx.le]
    rcases le_or_gt ((y - a) * (b - y)) 0 with hy | hy
    · rw [hf_of_nonpos hy]
      have hyb : b ≤ y := by
        by_contra hc
        rw [not_le] at hc
        have : 0 < (y - a) * (b - y) := mul_pos (by linarith) (by linarith)
        linarith
      have : 0 < (1 - (x - a)) * (b - x) := mul_pos (by linarith) (by linarith)
      nlinarith
    · obtain ⟨hy1, hy2⟩ := pos_iff hab hy
      rw [hf_of_pos hy.le]
      have : 0 < (y - x) * (1 + a + b - x - y) := mul_pos (by linarith) (by linarith)
      nlinarith

theorem hf_le_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) {x : ℝ} (hx : x ≤ 1) :
    hf a b x ≤ 1 := by
  rcases hx.lt_or_eq with h | h
  · have h1 := hf_mono ha hab hb h
    have h2 : hf a b 1 = 1 := hf_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    linarith
  · rw [h]; exact (hf_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))).le

noncomputable def g1 (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) : Input where
  eval := fun x => ⟨hf a b x, le_trans x.2.1 (hf_ge a b x), hf_le_one ha hab hb x.2.2⟩
  continuous_eval := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.add (continuous_const.max
      ((continuous_subtype_val.sub continuous_const).mul
        (continuous_const.sub continuous_subtype_val)))
  increasing := fun x y hxy => by
    show hf a b x < hf a b y
    exact hf_mono ha hab hb hxy

theorem perturb (F : Finset ℝ) : ∃ g : Input, (∀ x : I, (x : ℝ) ∈ F → g.eval x = x) ∧
    ∃ x, IsWitness g (1 / 2) (1 / 2) x := by
  have hinf : (Ioo (0 : ℝ) (1 / 2) \ (F : Set ℝ)).Infinite :=
    (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 2)).sdiff F.finite_toSet
  obtain ⟨c, hc⟩ := hinf.nonempty
  have hop : IsOpen (Ioo (0 : ℝ) (1 / 2) \ (F : Set ℝ)) :=
    isOpen_Ioo.sdiff F.finite_toSet.isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop c hc
  have hin : ∀ x : ℝ, |x - c| < ε → x ∈ Ioo (0 : ℝ) (1 / 2) \ (F : Set ℝ) := fun x hx =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hx)
  have h1 := hin (c - ε / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h2 := hin (c + ε / 2) (by rw [abs_lt]; constructor <;> linarith)
  have ha : 0 ≤ c - ε / 2 := h1.1.1.le
  have hb : c + ε / 2 ≤ 1 / 2 := h2.1.2.le
  have hab : c - ε / 2 < c + ε / 2 := by linarith
  refine ⟨g1 _ _ ha hab hb, ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    show hf _ _ (x : ℝ) = x
    apply hf_of_nonpos
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨p1, p2⟩ := pos_iff hab hcon
    exact (hin x (by rw [abs_lt]; constructor <;> linarith)).2 hx
  · have hc0 : 0 < c := by linarith
    have hc1 : c < 1 / 2 := by linarith
    refine ⟨⟨c, hc0.le, by linarith⟩, ⟨by constructor <;> simp <;> linarith, ?_⟩⟩
    show hf _ _ (c + 1 / 2) - hf _ _ c < 1 / 2
    rw [hf_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)),
      hf_of_pos (mul_nonneg (by linarith) (by linarith))]
    have : 0 < (c - (c - ε / 2)) * (c + ε / 2 - c) := mul_pos (by linarith) (by linarith)
    linarith

end OMA.W246b

open OMA.S_mo_371123 OMA.W246b Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371123.main) := by
  intro H
  obtain ⟨A, hA⟩ := H (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨n, out, hrun, hcor⟩ := hA g0
  cases out with
  | some x =>
    obtain ⟨hx, h⟩ := hcor
    have h' : ((x : ℝ) + 1 / 2) - (x : ℝ) < 1 / 2 := h
    linarith
  | none =>
    obtain ⟨F, hF⟩ := key A n [] none hrun
    obtain ⟨g, hg, x, hw⟩ := perturb F
    have hr := hF g hg
    obtain ⟨m, out', hrun', hcor'⟩ := hA g
    have : none = out' := run_det A g n m [] none out' hr hrun'
    subst this
    exact hcor' x hw
