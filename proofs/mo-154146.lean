import OMAStatements.S_mo_154146

namespace OMA.S_mo_154146
open Matrix
open scoped Matrix

abbrev Vec := Fin 2 → ℝ

theorem oma_inj (M : Mat) (h : M.det ≠ 0) : Function.Injective M.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))

theorem oma_zero {q : ℝ} {A : ℝ → Mat} {u : ℝ → Vec}
    (h : (1 - A 0).det ≠ 0) (hu : Solves q A u) : u 0 = 0 := by
  apply oma_inj (1 - A 0) h
  have he : A 0 *ᵥ u 0 = u 0 := by simpa using hu 0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, he, sub_self, Matrix.mulVec_zero]

theorem oma_reps (q : ℝ) (hq : q ≠ 0) :
    ∃ R : Set ℝ, (∀ r ∈ R, r ≠ 0) ∧
      (∀ x : ℝ, x ≠ 0 → ∃! r : R, ∃ n : ℤ, x = q ^ n * (r : ℝ)) := by
  classical
  let S : Setoid {x : ℝ // x ≠ 0} := {
    r := fun x y => ∃ n : ℤ, x.val = q ^ n * y.val
    iseqv := by
      refine ⟨fun x => ⟨0, by simp⟩, ?_, ?_⟩
      · intro x y h
        rcases h with ⟨n, hn⟩
        refine ⟨-n, ?_⟩
        rw [hn, ← mul_assoc, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, one_mul]
      · intro x y z hxy hyz
        rcases hxy with ⟨n, hn⟩
        rcases hyz with ⟨m, hm⟩
        exact ⟨n + m, by rw [hn, hm, zpow_add₀ hq, mul_assoc]⟩ }
  let R : Set ℝ := Set.range (fun c : Quotient S => (Quotient.out c).val)
  refine ⟨R, ?_, ?_⟩
  · rintro r ⟨c, rfl⟩
    exact (Quotient.out c).property
  · intro x hx
    let c : Quotient S := Quotient.mk S ⟨x, hx⟩
    have hc : Quotient.mk S (Quotient.out c) = Quotient.mk S ⟨x, hx⟩ := Quotient.out_eq c
    refine ⟨⟨(Quotient.out c).val, ⟨c, rfl⟩⟩, Quotient.exact hc.symm, ?_⟩
    rintro ⟨r, d, hd⟩ hr
    apply Subtype.ext
    change r = (Quotient.out c).val
    change (Quotient.out d).val = r at hd
    have hrel : S.r ⟨x, hx⟩ (Quotient.out d) := by
      change ∃ n : ℤ, x = q ^ n * (Quotient.out d).val
      rw [hd]
      exact hr
    have heq : c = d := (Quotient.sound hrel).trans (Quotient.out_eq d)
    rw [heq, hd]

def oma_forward (q : ℝ) (A : ℝ → Mat) (r : ℝ) (k : ℕ) : Mat :=
  (List.range k).foldl (fun P i => A (q ^ i * r) * P) 1

@[simp] theorem oma_forward_zero (q : ℝ) (A : ℝ → Mat) (r : ℝ) :
    oma_forward q A r 0 = 1 := rfl

theorem oma_forward_succ (q : ℝ) (A : ℝ → Mat) (r : ℝ) (k : ℕ) :
    oma_forward q A r (k + 1) = A (q ^ k * r) * oma_forward q A r k := by
  simp [oma_forward, List.range_succ, List.foldl_append]

theorem oma_forward_shift (q : ℝ) (A : ℝ → Mat) (r : ℝ) (k : ℕ) :
    oma_forward q A r (k + 1) = oma_forward q A (q * r) k * A r := by
  induction k with
  | zero => simp [oma_forward_succ]
  | succ k ih =>
    rw [oma_forward_succ q A r (k + 1), ih, oma_forward_succ q A (q * r) k, pow_succ, mul_assoc, mul_assoc]

theorem oma_forward_det {q : ℝ} (hq : q ≠ 0) {A : ℝ → Mat}
    (hd : ∀ x : ℝ, x ≠ 0 → (A x).det ≠ 0) {r : ℝ} (hr : r ≠ 0) (k : ℕ) :
    (oma_forward q A r k).det ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [oma_forward_succ, Matrix.det_mul]
    exact mul_ne_zero (hd _ (mul_ne_zero (pow_ne_zero _ hq) hr)) ih

theorem oma_step (q : ℝ) (hq : q ≠ 0) (r : ℝ) (n : ℤ) :
    q ^ (n + 1) * r = q * (q ^ n * r) := by
  rw [zpow_add₀ hq, zpow_one, mul_comm (q ^ n) q, mul_assoc]

theorem oma_tpos (q : ℝ) (A : ℝ → Mat) (r : ℝ) (k : ℕ) :
    orbitTransport q A r (k : ℤ) = oma_forward q A r k := by
  simp [orbitTransport, oma_forward]

theorem oma_tneg (q : ℝ) (A : ℝ → Mat) (r : ℝ) (k : ℕ) :
    orbitTransport q A r (-(k : ℤ)) = (oma_forward q A (q ^ (-(k : ℤ)) * r) k)⁻¹ := by
  cases k with
  | zero => simp [orbitTransport]
  | succ k =>
    have h : ¬ 0 ≤ -(↑(k + 1) : ℤ) := by omega
    rw [orbitTransport, if_neg h]
    simp [oma_forward]

theorem oma_tstep {q : ℝ} (hq : q ≠ 0) {A : ℝ → Mat}
    (hd : ∀ x : ℝ, x ≠ 0 → (A x).det ≠ 0) {r : ℝ} (hr : r ≠ 0) (n : ℤ) :
    orbitTransport q A r (n + 1) = A (q ^ n * r) * orbitTransport q A r n := by
  cases n with
  | ofNat k =>
    change orbitTransport q A r ((k : ℤ) + 1) =
      A (q ^ (k : ℤ) * r) * orbitTransport q A r (k : ℤ)
    rw [← Int.natCast_succ, oma_tpos, oma_tpos, zpow_natCast, oma_forward_succ]
  | negSucc k =>
    have hprev : Int.negSucc k = -(↑(k + 1) : ℤ) := by omega
    have hnext : Int.negSucc k + 1 = -(k : ℤ) := by omega
    let y := q ^ (Int.negSucc k) * r
    let B := oma_forward q A (q * y) k
    have hy : y ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) hr
    have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr (oma_forward_det hq hd (mul_ne_zero hq hy) k)
    have hBA : IsUnit (B * A y).det := by
      rw [Matrix.det_mul]
      exact hB.mul (isUnit_iff_ne_zero.mpr (hd _ hy))
    have he : q ^ (-(k : ℤ)) * r = q * y := by rw [← hnext, oma_step q hq]
    rw [hnext, oma_tneg, he]
    conv_rhs => rw [hprev, oma_tneg, oma_forward_shift]
    change B⁻¹ = A y * (B * A y)⁻¹
    calc
      B⁻¹ = B⁻¹ * ((B * A y) * (B * A y)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hBA, mul_one]
      _ = A y * (B * A y)⁻¹ := by rw [← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ hB, one_mul]

theorem oma_seq_unique {q : ℝ} (hq : q ≠ 0) {A : ℝ → Mat}
    (hd : ∀ x : ℝ, x ≠ 0 → (A x).det ≠ 0) {r : ℝ} (hr : r ≠ 0) {u w : ℤ → Vec}
    (hu : ∀ n : ℤ, A (q ^ n * r) *ᵥ u n = u (n + 1))
    (hw : ∀ n : ℤ, A (q ^ n * r) *ᵥ w n = w (n + 1)) (h0 : u 0 = w 0) (n : ℤ) : u n = w n := by
  induction n using Int.induction_on with
  | zero => exact h0
  | succ k ih => rw [← hu, ← hw, ih]
  | pred k ih =>
    let n := -(k : ℤ) - 1
    change u n = w n
    have hn : n + 1 = -(k : ℤ) := by dsimp [n]; omega
    apply oma_inj (A (q ^ n * r)) (hd _ (mul_ne_zero (zpow_ne_zero _ hq) hr))
    rw [hu, hw, hn]
    exact ih

theorem oma_vecstep {q : ℝ} (hq : q ≠ 0) {A : ℝ → Mat}
    (hd : ∀ x : ℝ, x ≠ 0 → (A x).det ≠ 0) {r : ℝ} (hr : r ≠ 0) (v : Vec) (n : ℤ) :
    A (q ^ n * r) *ᵥ ((orbitTransport q A r n) *ᵥ v) = (orbitTransport q A r (n + 1)) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, oma_tstep hq hd hr]

@[simp] theorem oma_tzero (q : ℝ) (A : ℝ → Mat) (r : ℝ) : orbitTransport q A r 0 = 1 :=
  oma_tpos q A r 0

theorem oma_consistent {q : ℝ} (hq : q ≠ 0) (hlt : q < 1) {A : ℝ → Mat}
    (hd : ∀ x : ℝ, x ≠ 0 → (A x).det ≠ 0) {r : ℝ} (hr : r ≠ 0) {v : Vec}
    (hv : q = -1 → (A (-r) * A r) *ᵥ v = v) {m n : ℤ} (hmn : q ^ m * r = q ^ n * r) :
    orbitTransport q A r m *ᵥ v = orbitTransport q A r n *ᵥ v := by
  by_cases hq1 : q = -1
  · subst q
    classical
    let w : ℤ → Vec := fun k => if (-1 : ℝ) ^ k * r = r then v else A r *ᵥ v
    have hne : -r ≠ r := by intro h; apply hr; linarith
    have hw (k : ℤ) : A ((-1 : ℝ) ^ k * r) *ᵥ w k = w (k + 1) := by
      have hp : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 :=
        (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (abs_neg_one_zpow k)
      have hp' : (-1 : ℝ) ^ k * r = r ∨ (-1 : ℝ) ^ k * r = -r := by
        rcases hp with hp | hp <;> simp [hp]
      dsimp [w]
      rw [oma_step _ hq]
      rcases hp' with hp' | hp' <;> rw [hp']
      · simp [hne]
      · have hh : (-1 : ℝ) * -r = r := by ring
        rw [if_neg hne, if_pos hh, Matrix.mulVec_mulVec]
        exact hv rfl
    have H (k : ℤ) : orbitTransport (-1) A r k *ᵥ v = w k :=
      oma_seq_unique hq hd hr (oma_vecstep hq hd hr v) hw (by simp [w]) k
    rw [H, H]
    change (if (-1 : ℝ) ^ m * r = r then v else A r *ᵥ v) =
      (if (-1 : ℝ) ^ n * r = r then v else A r *ᵥ v)
    rw [hmn]
  · have ha : |q| ≠ 1 := by
      intro ha
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with h | h
      · exact (ne_of_lt hlt) h
      · exact hq1 h
    have hpow : |q| ^ m = |q| ^ n := by
      simpa only [abs_zpow] using congrArg abs (mul_right_cancel₀ hr hmn)
    rw [zpow_right_injective₀ (abs_pos.mpr hq) ha hpow]

end OMA.S_mo_154146

open OMA.S_mo_154146
open scoped Matrix

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_154146.main := by
  classical
  intro q hlt A _ _ hd hzero _
  constructor
  · rintro rfl u
    constructor
    · intro hu
      funext x
      change u x = 0
      have hz := oma_zero hzero hu
      by_cases hx : x = 0
      · simpa only [hx] using hz
      · apply oma_inj (A x) (hd x hx)
        simpa [hz] using hu x
    · rintro rfl x
      exact Matrix.mulVec_zero _
  · intro hq
    obtain ⟨R, hr, hcov⟩ := oma_reps q hq
    refine ⟨R, hr, hcov, ?_⟩
    let S := {u : ℝ → Vec // Solves q A u}
    let D := {v : R → Vec // q = -1 → ∀ r : R, (A (-(r : ℝ)) * A (r : ℝ)) *ᵥ v r = v r}
    let rep (x : ℝ) (hx : x ≠ 0) : R := (hcov x hx).exists.choose
    have rep_spec (x : ℝ) (hx : x ≠ 0) : ∃ n : ℤ, x = q ^ n * (rep x hx : ℝ) :=
      (hcov x hx).exists.choose_spec
    let idx (x : ℝ) (hx : x ≠ 0) : ℤ := (rep_spec x hx).choose
    have idx_spec (x : ℝ) (hx : x ≠ 0) : x = q ^ (idx x hx) * (rep x hx : ℝ) :=
      (rep_spec x hx).choose_spec
    let extend (v : D) (x : ℝ) : Vec :=
      if hx : x = 0 then 0 else orbitTransport q A (rep x hx : ℝ) (idx x hx) *ᵥ v.val (rep x hx)
    have hExt (v : D) (r : R) (n : ℤ) :
        extend v (q ^ n * (r : ℝ)) = orbitTransport q A (r : ℝ) n *ᵥ v.val r := by
      let x := q ^ n * (r : ℝ)
      change extend v x = _
      have hx : x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (hr r r.property)
      have hrep : rep x hx = r := (hcov x hx).unique (rep_spec x hx) ⟨n, rfl⟩
      have he := idx_spec x hx
      rw [hrep] at he
      unfold extend
      rw [dif_neg hx, hrep]
      exact oma_consistent hq hlt hd (hr r r.property) (fun h => v.property h r) he.symm
    have hSol (v : D) : Solves q A (extend v) := by
      intro x
      by_cases hx : x = 0
      · subst x
        simp [extend]
      · obtain ⟨r, k, hk⟩ := (hcov x hx).exists
        rw [hk, ← oma_step q hq, hExt, hExt]
        exact oma_vecstep hq hd (hr r r.property) (v.val r) k
    let restrict (u : S) : D := ⟨fun r => u.val (r : ℝ), by
      intro h r
      have he (x : ℝ) : q * x = -x := by rw [h, neg_one_mul]
      have h1 : A (r : ℝ) *ᵥ u.val (r : ℝ) = u.val (-(r : ℝ)) := by
        rw [← he]; exact u.property _
      have h2 : A (-(r : ℝ)) *ᵥ u.val (-(r : ℝ)) = u.val (r : ℝ) := by
        simpa only [he, neg_neg] using u.property (-(r : ℝ))
      change (A (-(r : ℝ)) * A (r : ℝ)) *ᵥ u.val (r : ℝ) = u.val (r : ℝ)
      rw [← Matrix.mulVec_mulVec, h1, h2]⟩
    let e : S ≃ D := {
      toFun := restrict
      invFun := fun v => ⟨extend v, hSol v⟩
      left_inv := by
        intro u
        apply Subtype.ext
        funext x
        change extend (restrict u) x = u.val x
        by_cases hx : x = 0
        · subst x
          simpa [extend] using (oma_zero hzero u.property).symm
        · obtain ⟨r, n, hn⟩ := (hcov x hx).exists
          rw [hn, hExt]
          change orbitTransport q A (r : ℝ) n *ᵥ u.val (r : ℝ) = u.val (q ^ n * (r : ℝ))
          refine oma_seq_unique (w := fun k : ℤ => u.val (q ^ k * (r : ℝ)))
            hq hd (hr r r.property) (oma_vecstep hq hd (hr r r.property) _) ?_ (by simp) n
          intro k
          change A (q ^ k * (r : ℝ)) *ᵥ u.val (q ^ k * (r : ℝ)) = u.val (q ^ (k + 1) * (r : ℝ))
          rw [oma_step q hq]
          exact u.property _
      right_inv := by
        intro v
        apply Subtype.ext
        funext r
        change extend v (r : ℝ) = v.val r
        simpa using hExt v r 0 }
    refine ⟨e, fun _ _ => rfl, fun v => ⟨?_, hExt v⟩⟩
    change extend v 0 = 0
    simp [extend]
