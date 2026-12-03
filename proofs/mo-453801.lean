import OMAStatements.S_mo_453801
import Mathlib

namespace OMA.W266

open OMA.S_mo_453801

lemma ent_ineq {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hne : y ≠ x) :
    Real.negMulLog y < Real.negMulLog x - (Real.log x + 1) * (y - x) := by
  unfold Real.negMulLog
  rcases hy.eq_or_lt with h | h
  · subst h; simp; linarith
  · have h1 : x / y ≠ 1 := by
      intro h'; apply hne; field_simp at h'; linarith
    have h2 := Real.log_lt_sub_one_of_pos (div_pos hx h) h1
    rw [Real.log_div hx.ne' h.ne'] at h2
    have h3 : y * (Real.log x - Real.log y) < y * (x / y - 1) := mul_lt_mul_of_pos_left h2 h
    have h4 : y * (x / y - 1) = x - y := by field_simp
    linarith

lemma prod4_lt {x1 x2 x3 x4 y1 y2 y3 y4 : ℝ} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (h4 : 0 ≤ x4) (l1 : x1 < y1) (l2 : x2 < y2) (l3 : x3 < y3) (l4 : x4 < y4) :
    x1 * x2 * x3 * x4 < y1 * y2 * y3 * y4 := by
  have A : x1 * x2 < y1 * y2 := mul_lt_mul'' l1 l2 h1 h2
  have B : x1 * x2 * x3 < y1 * y2 * y3 := mul_lt_mul'' A l3 (mul_nonneg h1 h2) h3
  exact mul_lt_mul'' B l4 (mul_nonneg (mul_nonneg h1 h2) h3) h4

lemma max4 (a b c d : ℝ) : max (max a b) (max c d) = a ∨ max (max a b) (max c d) = b ∨
    max (max a b) (max c d) = c ∨ max (max a b) (max c d) = d := by
  rcases max_choice (max a b) (max c d) with h | h <;> rw [h]
  · rcases max_choice a b with h | h <;> simp [h]
  · rcases max_choice c d with h | h <;> simp [h]

lemma min4 (a b c d : ℝ) : min (min a b) (min c d) = a ∨ min (min a b) (min c d) = b ∨
    min (min a b) (min c d) = c ∨ min (min a b) (min c d) = d := by
  rcases min_choice (min a b) (min c d) with h | h <;> rw [h]
  · rcases min_choice a b with h | h <;> simp [h]
  · rcases min_choice c d with h | h <;> simp [h]

def EP (a1 a2 a3 a4 t : ℝ) : ℝ := (a1 + t) * (a2 + t) * (a3 + t) * (a4 + t)
def OP (b1 b2 b3 b4 t : ℝ) : ℝ := (b1 - t) * (b2 - t) * (b3 - t) * (b4 - t)
noncomputable def HH (a1 a2 a3 a4 b1 b2 b3 b4 t : ℝ) : ℝ :=
  Real.negMulLog (a1 + t) + Real.negMulLog (a2 + t) + Real.negMulLog (a3 + t) +
    Real.negMulLog (a4 + t) + Real.negMulLog (b1 - t) + Real.negMulLog (b2 - t) +
    Real.negMulLog (b3 - t) + Real.negMulLog (b4 - t)

lemma log4 {x1 x2 x3 x4 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) :
    Real.log (x1 * x2 * x3 * x4) = Real.log x1 + Real.log x2 + Real.log x3 + Real.log x4 := by
  rw [Real.log_mul (by positivity) h4.ne', Real.log_mul (by positivity) h3.ne',
    Real.log_mul h1.ne' h2.ne']

set_option maxHeartbeats 1000000 in
lemma core (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ)
    (hle : max (max (-a1) (-a2)) (max (-a3) (-a4)) ≤ min (min b1 b2) (min b3 b4)) :
    ∃ t ∈ Set.Icc (max (max (-a1) (-a2)) (max (-a3) (-a4))) (min (min b1 b2) (min b3 b4)),
      EP a1 a2 a3 a4 t = OP b1 b2 b3 b4 t ∧
      (∀ s ∈ Set.Icc (max (max (-a1) (-a2)) (max (-a3) (-a4))) (min (min b1 b2) (min b3 b4)),
        EP a1 a2 a3 a4 s = OP b1 b2 b3 b4 s → s = t) ∧
      ∀ s ∈ Set.Icc (max (max (-a1) (-a2)) (max (-a3) (-a4))) (min (min b1 b2) (min b3 b4)),
        s ≠ t → HH a1 a2 a3 a4 b1 b2 b3 b4 s < HH a1 a2 a3 a4 b1 b2 b3 b4 t := by
  have hm4 := max4 (-a1) (-a2) (-a3) (-a4)
  have hn4 := min4 b1 b2 b3 b4
  have L1 : -a1 ≤ max (max (-a1) (-a2)) (max (-a3) (-a4)) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have L2 : -a2 ≤ max (max (-a1) (-a2)) (max (-a3) (-a4)) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have L3 : -a3 ≤ max (max (-a1) (-a2)) (max (-a3) (-a4)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have L4 : -a4 ≤ max (max (-a1) (-a2)) (max (-a3) (-a4)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have U1 : min (min b1 b2) (min b3 b4) ≤ b1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have U2 : min (min b1 b2) (min b3 b4) ≤ b2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have U3 : min (min b1 b2) (min b3 b4) ≤ b3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have U4 : min (min b1 b2) (min b3 b4) ≤ b4 := le_trans (min_le_right _ _) (min_le_right _ _)
  generalize max (max (-a1) (-a2)) (max (-a3) (-a4)) = lo at *
  generalize min (min b1 b2) (min b3 b4) = up at *
  have uniq : ∀ s t, lo ≤ s → t ≤ up → s < t → EP a1 a2 a3 a4 s = OP b1 b2 b3 b4 s →
      EP a1 a2 a3 a4 t = OP b1 b2 b3 b4 t → False := by
    intro s t hs ht hst e1 e2
    have A : EP a1 a2 a3 a4 s < EP a1 a2 a3 a4 t :=
      prod4_lt (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
    have B : OP b1 b2 b3 b4 t < OP b1 b2 b3 b4 s :=
      prod4_lt (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have hc : ContinuousOn (fun t => EP a1 a2 a3 a4 t - OP b1 b2 b3 b4 t) (Set.Icc lo up) := by
    unfold EP OP; fun_prop
  have h0 : EP a1 a2 a3 a4 lo - OP b1 b2 b3 b4 lo ≤ 0 := by
    have hO : 0 ≤ OP b1 b2 b3 b4 lo := by
      unfold OP
      have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ b1 - lo)
        (by linarith : 0 ≤ b2 - lo)) (by linarith : 0 ≤ b3 - lo)) (by linarith : 0 ≤ b4 - lo)
      exact this
    have hE : EP a1 a2 a3 a4 lo = 0 := by
      unfold EP
      rcases hm4 with h | h | h | h
      · have : a1 + lo = 0 := by rw [h]; ring
        rw [this]; ring
      · have : a2 + lo = 0 := by rw [h]; ring
        rw [this]; ring
      · have : a3 + lo = 0 := by rw [h]; ring
        rw [this]; ring
      · have : a4 + lo = 0 := by rw [h]; ring
        rw [this]; ring
    linarith
  have h1 : 0 ≤ EP a1 a2 a3 a4 up - OP b1 b2 b3 b4 up := by
    have hE : 0 ≤ EP a1 a2 a3 a4 up := by
      unfold EP
      have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ a1 + up)
        (by linarith : 0 ≤ a2 + up)) (by linarith : 0 ≤ a3 + up)) (by linarith : 0 ≤ a4 + up)
      exact this
    have hO : OP b1 b2 b3 b4 up = 0 := by
      unfold OP
      rcases hn4 with h | h | h | h
      · have : b1 - up = 0 := by rw [h]; ring
        rw [this]; ring
      · have : b2 - up = 0 := by rw [h]; ring
        rw [this]; ring
      · have : b3 - up = 0 := by rw [h]; ring
        rw [this]; ring
      · have : b4 - up = 0 := by rw [h]; ring
        rw [this]; ring
    linarith
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hle hc ⟨h0, h1⟩
  have hte' : EP a1 a2 a3 a4 t = OP b1 b2 b3 b4 t := by
    have : EP a1 a2 a3 a4 t - OP b1 b2 b3 b4 t = 0 := hte
    linarith
  refine ⟨t, ht, hte', ?_, ?_⟩
  · intro s hs hse
    rcases lt_trichotomy s t with h | h | h
    · exact (uniq s t hs.1 ht.2 h hse hte').elim
    · exact h
    · exact (uniq t s ht.1 hs.2 h hte' hse).elim
  · intro s hs hst
    have hlu : lo < up := by
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso; apply hst
        have := hs.1; have := hs.2; have := ht.1; have := ht.2
        linarith
    have hEt : EP a1 a2 a3 a4 t ≠ 0 := by
      intro hz
      have hz2 : OP b1 b2 b3 b4 t = 0 := by rw [← hte']; exact hz
      have c1 : t ≤ lo := by
        unfold EP at hz
        simp only [mul_eq_zero] at hz
        rcases hz with ((h | h) | h) | h <;> linarith
      have c2 : up ≤ t := by
        unfold OP at hz2
        simp only [mul_eq_zero] at hz2
        rcases hz2 with ((h | h) | h) | h <;> linarith
      linarith
    have hOt : OP b1 b2 b3 b4 t ≠ 0 := by rw [← hte']; exact hEt
    have pa1 : 0 < a1 + t := lt_of_le_of_ne (by linarith [ht.1]) (fun h => hEt (by unfold EP; rw [← h]; ring))
    have pa2 : 0 < a2 + t := lt_of_le_of_ne (by linarith [ht.1]) (fun h => hEt (by unfold EP; rw [← h]; ring))
    have pa3 : 0 < a3 + t := lt_of_le_of_ne (by linarith [ht.1]) (fun h => hEt (by unfold EP; rw [← h]; ring))
    have pa4 : 0 < a4 + t := lt_of_le_of_ne (by linarith [ht.1]) (fun h => hEt (by unfold EP; rw [← h]; ring))
    have pb1 : 0 < b1 - t := lt_of_le_of_ne (by linarith [ht.2]) (fun h => hOt (by unfold OP; rw [← h]; ring))
    have pb2 : 0 < b2 - t := lt_of_le_of_ne (by linarith [ht.2]) (fun h => hOt (by unfold OP; rw [← h]; ring))
    have pb3 : 0 < b3 - t := lt_of_le_of_ne (by linarith [ht.2]) (fun h => hOt (by unfold OP; rw [← h]; ring))
    have pb4 : 0 < b4 - t := lt_of_le_of_ne (by linarith [ht.2]) (fun h => hOt (by unfold OP; rw [← h]; ring))
    have hlog : Real.log (a1 + t) + Real.log (a2 + t) + Real.log (a3 + t) + Real.log (a4 + t) =
        Real.log (b1 - t) + Real.log (b2 - t) + Real.log (b3 - t) + Real.log (b4 - t) := by
      rw [← log4 pa1 pa2 pa3 pa4, ← log4 pb1 pb2 pb3 pb4]
      exact congrArg Real.log hte'
    have i1 := ent_ineq pa1 (by linarith [hs.1] : 0 ≤ a1 + s) (by intro h; apply hst; linarith)
    have i2 := ent_ineq pa2 (by linarith [hs.1] : 0 ≤ a2 + s) (by intro h; apply hst; linarith)
    have i3 := ent_ineq pa3 (by linarith [hs.1] : 0 ≤ a3 + s) (by intro h; apply hst; linarith)
    have i4 := ent_ineq pa4 (by linarith [hs.1] : 0 ≤ a4 + s) (by intro h; apply hst; linarith)
    have j1 := ent_ineq pb1 (by linarith [hs.2] : 0 ≤ b1 - s) (by intro h; apply hst; linarith)
    have j2 := ent_ineq pb2 (by linarith [hs.2] : 0 ≤ b2 - s) (by intro h; apply hst; linarith)
    have j3 := ent_ineq pb3 (by linarith [hs.2] : 0 ≤ b3 - s) (by intro h; apply hst; linarith)
    have j4 := ent_ineq pb4 (by linarith [hs.2] : 0 ≤ b4 - s) (by intro h; apply hst; linarith)
    have key : (Real.log (a1 + t) + Real.log (a2 + t) + Real.log (a3 + t) + Real.log (a4 + t))
        * (s - t) = (Real.log (b1 - t) + Real.log (b2 - t) + Real.log (b3 - t)
          + Real.log (b4 - t)) * (s - t) := by rw [hlog]
    unfold HH
    linarith

lemma g_eq {g : Table} {p q r : PairTable} (h : HasMarginals g p q r) :
    g = shift (signed p q r) (g false false false) := by
  have e1 := h.1 false false; have e2 := h.1 false true
  have e3 := h.1 true false; have e4 := h.1 true true
  have e5 := h.2.1 false false; have e6 := h.2.1 false true
  have e7 := h.2.1 true false; have e8 := h.2.1 true true
  have e9 := h.2.2 false false; have e10 := h.2.2 false true
  have e11 := h.2.2 true false; have e12 := h.2.2 true true
  funext x y z
  cases x <;> cases y <;> cases z <;> simp [shift, signed] <;> linarith

lemma marg_signed {g : Table} {p q r : PairTable} (h : HasMarginals g p q r) :
    HasMarginals (signed p q r) p q r := by
  have e1 := h.1 false false; have e2 := h.1 false true
  have e3 := h.1 true false; have e4 := h.1 true true
  have e5 := h.2.1 false false; have e6 := h.2.1 false true
  have e7 := h.2.1 true false; have e8 := h.2.1 true true
  have e9 := h.2.2 false false; have e10 := h.2.2 false true
  have e11 := h.2.2 true false; have e12 := h.2.2 true true
  refine ⟨?_, ?_, ?_⟩ <;> intro x y <;> cases x <;> cases y <;> simp [signed] <;> linarith

lemma marg_shift {f : Table} {p q r : PairTable} (h : HasMarginals f p q r) (t : ℝ) :
    HasMarginals (shift f t) p q r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x y => ?_, fun x z => ?_, fun y z => ?_⟩
  · have := h1 x y
    cases x <;> cases y <;> simp [shift] <;> linarith
  · have := h2 x z
    cases x <;> cases z <;> simp [shift] <;> linarith
  · have := h3 y z
    cases y <;> cases z <;> simp [shift] <;> linarith

lemma lower_bd (f : Table) : -f false false false ≤ lower f ∧ -f false true true ≤ lower f ∧
    -f true false true ≤ lower f ∧ -f true true false ≤ lower f :=
  ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩

lemma upper_bd (f : Table) : upper f ≤ f false false true ∧ upper f ≤ f false true false ∧
    upper f ≤ f true false false ∧ upper f ≤ f true true true :=
  ⟨le_trans (min_le_left _ _) (min_le_left _ _), le_trans (min_le_left _ _) (min_le_right _ _),
    le_trans (min_le_right _ _) (min_le_left _ _), le_trans (min_le_right _ _) (min_le_right _ _)⟩

lemma joint_shift {f : Table} {p q r : PairTable} (h : HasMarginals f p q r) (hp : IsPairLaw p)
    (t : ℝ) (ht : t ∈ Set.Icc (lower f) (upper f)) : IsJointLaw (shift f t) := by
  obtain ⟨l1, l2, l3, l4⟩ := lower_bd f
  obtain ⟨u1, u2, u3, u4⟩ := upper_bd f
  obtain ⟨ht1, ht2⟩ := ht
  have e1 := h.1 false false; have e2 := h.1 false true
  have e3 := h.1 true false; have e4 := h.1 true true
  have hs := hp.2
  refine ⟨?_, ?_⟩
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [shift] <;> linarith
  · simp [shift]; linarith

lemma mem_Icc {g : Table} {p q r : PairTable} (hg : IsJointLaw g) (h : HasMarginals g p q r) :
    g false false false ∈ Set.Icc (lower (signed p q r)) (upper (signed p q r)) := by
  have e := g_eq h
  have n := hg.1
  have n1 := n false false false; have n2 := n false true true
  have n3 := n true false true; have n4 := n true true false
  have n5 := n false false true; have n6 := n false true false
  have n7 := n true false false; have n8 := n true true true
  have c1 := congrFun (congrFun (congrFun e false) false) false
  have c2 := congrFun (congrFun (congrFun e false) true) true
  have c3 := congrFun (congrFun (congrFun e true) false) true
  have c4 := congrFun (congrFun (congrFun e true) true) false
  have c5 := congrFun (congrFun (congrFun e false) false) true
  have c6 := congrFun (congrFun (congrFun e false) true) false
  have c7 := congrFun (congrFun (congrFun e true) false) false
  have c8 := congrFun (congrFun (congrFun e true) true) true
  simp only [shift, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, if_true,
    if_false, Bool.false_eq_true, Bool.false_xor, Bool.true_xor] at c1 c2 c3 c4 c5 c6 c7 c8
  constructor
  · unfold lower
    exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  · unfold upper
    exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

lemma EPeq (f : Table) (t : ℝ) : evenProduct (shift f t) =
    EP (f false false false) (f false true true) (f true false true) (f true true false) t := by
  simp [evenProduct, EP, shift]

lemma OPeq (f : Table) (t : ℝ) : oddProduct (shift f t) =
    OP (f false false true) (f false true false) (f true false false) (f true true true) t := by
  simp [oddProduct, OP, shift, sub_eq_add_neg]

lemma Heq (f : Table) (t : ℝ) : entropy (shift f t) =
    HH (f false false false) (f false true true) (f true false true) (f true true false)
      (f false false true) (f false true false) (f true false false) (f true true true) t := by
  simp [entropy, HH, shift, sub_eq_add_neg]

theorem aux (p q r : PairTable) (hp : IsPairLaw p) :
    ((∃ g : Table, IsJointLaw g ∧ HasMarginals g p q r) ↔
      HasMarginals (signed p q r) p q r ∧ lower (signed p q r) ≤ upper (signed p q r)) ∧
    (HasMarginals (signed p q r) p q r → lower (signed p q r) ≤ upper (signed p q r) →
      ∃ t : ℝ, t ∈ Set.Icc (lower (signed p q r)) (upper (signed p q r)) ∧
        evenProduct (shift (signed p q r) t) = oddProduct (shift (signed p q r) t) ∧
        (∀ s ∈ Set.Icc (lower (signed p q r)) (upper (signed p q r)),
          evenProduct (shift (signed p q r) s) = oddProduct (shift (signed p q r) s) → s = t) ∧
        IsJointLaw (shift (signed p q r) t) ∧ HasMarginals (shift (signed p q r) t) p q r ∧
        ∀ g : Table, IsJointLaw g → HasMarginals g p q r →
          g ≠ shift (signed p q r) t → entropy g < entropy (shift (signed p q r) t)) := by
  constructor
  · constructor
    · rintro ⟨g, hg, hm⟩
      exact ⟨marg_signed hm, (mem_Icc hg hm).1.trans (mem_Icc hg hm).2⟩
    · rintro ⟨hm, hle⟩
      exact ⟨shift _ (lower _), joint_shift hm hp _ ⟨le_rfl, hle⟩, marg_shift hm _⟩
  · intro hm hle
    obtain ⟨t, ht, heq, huniq, hent⟩ := core _ _ _ _ _ _ _ _ hle
    refine ⟨t, ht, ?_, ?_, joint_shift hm hp t ht, marg_shift hm t, ?_⟩
    · rw [EPeq, OPeq]; exact heq
    · intro s hs h
      rw [EPeq, OPeq] at h
      exact huniq s hs h
    · intro g hg hmg hne
      have e := g_eq hmg
      have hs := mem_Icc hg hmg
      have hst : g false false false ≠ t := by
        intro h'; apply hne; rw [← h']; exact e
      have := hent _ hs hst
      have e2 : entropy g = entropy (shift (signed p q r) (g false false false)) :=
        congrArg entropy e
      rw [e2, Heq, Heq]; exact this

end OMA.W266

theorem OMA.solution : type_of% @OMA.S_mo_453801.main := by
  intro p q r hp _ _
  exact OMA.W266.aux p q r hp
