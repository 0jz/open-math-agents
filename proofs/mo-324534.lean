import OMAStatements.S_mo_324534
import Mathlib
open OMA.S_mo_324534 Matrix

private lemma entry (n w : ℕ) (hw : w ≤ n) (i j : Fin n) : cyclicBand n w i j = ∑ t ∈ Finset.range w, (if (i.val+t)%n = j.val then (1:ℤ) else 0) := by
  classical
  change (if ∃ t < w, _ then _ else _) = _
  split_ifs with h
  · obtain ⟨t, ht, he⟩ := h
    rw [Finset.sum_eq_single t, if_pos he]
    · intro b hb hbt
      apply if_neg
      intro e
      have eq : i.val + b ≡ i.val + t [MOD n] := e.trans he.symm
      have eb := Nat.ModEq.add_left_cancel' i.val eq
      change b % n = t % n at eb
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hb) hw), Nat.mod_eq_of_lt (lt_of_lt_of_le ht hw)] at eb
      exact hbt eb
    · simp [ht]
  · symm
    apply Finset.sum_eq_zero
    intro t ht
    exact if_neg (fun e => h ⟨t, Finset.mem_range.mp ht, e⟩)

private lemma tele (f : ℕ → ℤ) (i w : ℕ) : (∑ t ∈ Finset.range w, (f (i+t) - f (i+t+1))) = f i - f (i+w) := by
  induction w with
  | zero => simp
  | succ w ih => rw [Finset.sum_range_succ, ih]; change f i - f (i+w) + (f (i+w) - f (i+w+1)) = f i - f (i+w+1); ring

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw hn hg
  let d := Nat.gcd n w
  have hd : 1 < d := hg
  have hn0 : 0 < n := by omega
  let f := fun k : ℕ => ((k % d : ℕ) : ℤ)
  let v := fun j : Fin n => f j.val - f (j.val+1)
  have wrap (k : ℕ) : f (k%n) - f (k%n+1) = f k - f (k+1) := by
    have e : k%n ≡ k [MOD d] := Nat.mod_mod_of_dvd k (Nat.gcd_dvd_left n w)
    have e' := e.add_right 1
    simp only [f, show (k%n)%d = k%d from e, show (k%n+1)%d = (k+1)%d from e']
  have hz : (cyclicBand n w).mulVec v = 0 := by
    funext i
    change (∑ j, cyclicBand n w i j * v j) = 0
    simp_rw [entry n w hn, Finset.sum_mul]
    rw [Finset.sum_comm]
    have step (t : ℕ) : (∑ j : Fin n, (if (i.val+t)%n = j.val then (1:ℤ) else 0) * v j) = f (i.val+t) - f (i.val+t+1) := by
      let a : Fin n := ⟨(i.val+t)%n, Nat.mod_lt _ hn0⟩
      change (∑ j : Fin n, (if a.val = j.val then (1:ℤ) else 0) * v j) = _
      simp only [Fin.val_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact wrap _
    simp_rw [step]
    rw [tele]
    have e : (i.val+w)%d = i.val%d := by rw [Nat.add_mod, show w%d = 0 from Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right n w), Nat.add_zero, Nat.mod_mod]
    simp only [f, e, sub_self]
  by_contra h
  have hv := Matrix.eq_zero_of_mulVec_eq_zero h hz
  have hh := congrFun hv (⟨0, hn0⟩ : Fin n)
  change ((0 % d : ℕ) : ℤ) - ((1 % d : ℕ) : ℤ) = 0 at hh
  rw [Nat.zero_mod, Nat.mod_eq_of_lt hd] at hh
  norm_num at hh
