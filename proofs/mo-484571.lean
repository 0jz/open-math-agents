import OMAStatements.S_mo_484571
import Mathlib

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma table : ∀ r : Fin 210, ¬ 2 ∣ r.val + 1 → ¬ 3 ∣ r.val + 1 → (∑ n ∈ Finset.Icc (1 : ℕ) 24, (n : ZMod 4900) ^ (2 * (r.val + 1))) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma cycle (n : ℕ) (hn : n ∈ Finset.Icc 1 24) : (n : ZMod 4900)^422 = (n : ZMod 4900)^2 := by
  have hh : ∀ i : Fin 25, (i.val : ZMod 4900)^422 = (i.val : ZMod 4900)^2 := by decide
  exact hh ⟨n, by have := (Finset.mem_Icc.mp hn).2; omega⟩

private lemma reducePow (n : ℕ) (hn : n ∈ Finset.Icc 1 24) (r k : ℕ) : (n : ZMod 4900)^(2*(r+1+210*k)) = (n : ZMod 4900)^(2*(r+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(r+1+210*(k+1)) = 422 + (2*r+420*k) by ring, pow_add, cycle n hn, ← pow_add]
    convert ih using 2 <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  constructor
  · norm_num [Finset.sum_Icc_succ_top]
  intro p hp hgt
  let r := (p-1)%210
  let k := (p-1)/210
  have he : p = r+1+210*k := by dsimp [r,k]; omega
  have h2 := hp.dvd_iff_eq (a := 2) (by decide)
  have h3 := hp.dvd_iff_eq (a := 3) (by decide)
  apply (ZMod.natCast_eq_zero_iff _ 4900).mp
  push_cast
  rw [he]
  exact (Finset.sum_congr rfl (fun n hn => reducePow n hn r k)).trans (table ⟨r, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega))
