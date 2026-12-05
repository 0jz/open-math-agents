import OMAStatements.S_mo_245214

open MeasureTheory Set Filter Function
open scoped Topology ENNReal

namespace OMA.Mo245214

abbrev C := AddCircle (1 : ℝ)

noncomputable def a : C := (↑(Real.sqrt 2) : AddCircle (1 : ℝ))

theorem a_denseZ : DenseRange (fun n : ℤ => n • a) := by
  apply (AddCircle.denseRange_zsmul_coe_iff (a := Real.sqrt 2) (p := 1)).2
  simpa using irrational_sqrt_two

noncomputable def rot (x : C) : C := x + a

theorem rot_ergodic : Ergodic rot volume :=
  AddCircle.ergodic_add_right.mpr (AddCircle.denseRange_zsmul_iff.mp a_denseZ)

theorem rot_iter (n : ℕ) (x : C) : rot^[n] x = x + n • a := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, rot, succ_nsmul, add_assoc]

noncomputable def A : Set C := (Metric.closedBall (0 : C) (1/4))ᶜ

theorem A_measurable : MeasurableSet A :=
  Metric.isClosed_closedBall.measurableSet.compl

theorem A_pos : 0 < (volume : Measure C) A := by
  have hb : (volume : Measure C) (Metric.closedBall 0 (1/4)) < 1 := by
    rw [AddCircle.volume_closedBall]
    norm_num
  unfold A
  rw [measure_compl Metric.isClosed_closedBall.measurableSet hb.ne_top,
    AddCircle.measure_univ]
  norm_num
  exact hb

theorem exists_hit (x : C) (b : ℕ) :
    ∃ n : ℕ, b ≤ n ∧ x + n • a ∈ Metric.ball 0 (1/4) := by
  let c : C := x + b • a
  have hn : (Metric.ball (-c) (1/4)).Nonempty := ⟨-c, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨m, hm⟩ := DenseRange.exists_mem_open (denseRange_zsmul_iff_nsmul.mp a_denseZ)
    Metric.isOpen_ball hn
  refine ⟨b + m, by omega, ?_⟩
  change m • a ∈ Metric.ball (-c) (1/4) at hm
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm (m • a) c] at hm
  simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, add_nsmul, ← add_assoc, c] using hm

noncomputable def next (b : ℕ) (x : C) : ℕ := by
  classical
  exact Nat.find (exists_hit x b)

theorem next_spec (b : ℕ) (x : C) :
    b ≤ next b x ∧ x + next b x • a ∈ Metric.ball 0 (1/4) := by
  classical
  exact Nat.find_spec (exists_hit x b)

theorem next_measurable {b : C → ℕ} (hb : Measurable b) :
    Measurable (fun x => next (b x) x) := by
  classical
  unfold next
  apply Measurable.find (f := fun n _ => n)
    (p := fun n x => b x ≤ n ∧ x + n • a ∈ Metric.ball 0 (1/4))
  · intro n
    exact measurable_const
  · intro n
    have h1 : MeasurableSet (b ⁻¹' Iic n) := hb (Set.to_countable (Iic n)).measurableSet
    have h2 : MeasurableSet ((fun x : C => x + n • a) ⁻¹' Metric.ball 0 (1/4)) :=
      (measurable_id.add measurable_const) Metric.isOpen_ball.measurableSet
    exact h1.inter h2

noncomputable def times : ℕ → C → ℕ
  | 0 => next 2
  | k + 1 => fun x => next (times k x + 1) x

theorem times_step (k : ℕ) (x : C) : times k x < times (k+1) x :=
  (next_spec (times k x + 1) x).1

theorem times_lo (k : ℕ) (x : C) : 2 ≤ times k x := by
  induction k with
  | zero => exact (next_spec 2 x).1
  | succ k ih => exact ih.trans (times_step k x).le

theorem times_measurable (k : ℕ) : Measurable (times k) := by
  induction k with
  | zero => exact next_measurable measurable_const
  | succ k ih => exact next_measurable (ih.add measurable_const)

theorem times_avoid (k : ℕ) (x : C) : rot^[times k x] x ∉ A := by
  rw [rot_iter]
  have hh : x + times k x • a ∈ Metric.ball 0 (1/4) := by
    cases k with
    | zero => exact (next_spec 2 x).2
    | succ k => exact (next_spec (times k x + 1) x).2
  exact fun hm => hm (Metric.ball_subset_closedBall hh)

end OMA.Mo245214

open OMA.Mo245214

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245214.main) := by
  intro h
  letI : IsProbabilityMeasure (volume : Measure C) := by
    constructor
    rw [AddCircle.measure_univ]
    norm_num
  have hpos := h C volume rot C (fun j => rot^[j]) times A rot_ergodic
    (fun j => rot_ergodic.toMeasurePreserving.measurable.iterate j)
    (fun j x => iterate_succ_apply rot j x) times_measurable
    (fun k x => (by omega : 1 ≤ 2).trans (times_lo k x)) times_step
    (by
      intro k x y he
      have hxy := he 1 (by omega) (lt_of_lt_of_le (by omega : 1 < 2) (times_lo k x))
      have heq : x = y := add_right_cancel (by simpa [rot] using hxy : x + a = y + a)
      rw [heq]) A_measurable A_pos
  have hempty (k : ℕ) : {x : C | rot^[times k x] x ∈ A} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (times_avoid k)
  simp [hempty, limsup_const] at hpos
