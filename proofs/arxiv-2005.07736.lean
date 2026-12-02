import OMAStatements.S_arxiv_2005_07736

open OMA.S_arxiv_2005_07736

namespace MirrorRefute

abbrev V := Fin 4 → ℤ
abbrev G := (Matrix (Fin 4) (Fin 4) ℤ)ˣ
abbrev A := monodromyZero
abbrev B := monodromyOne

def act (g : G) (v : V) : V := g.val.mulVec v

theorem act_mul (g h : G) (v : V) : act (g * h) v = act g (act h v) := by
  unfold act
  rw [Matrix.mulVec_mulVec]
  rfl

theorem act_one (v : V) : act 1 v = v := Matrix.one_mulVec _

theorem stepA (v : V) : act A v = ![v 0 + 5*v 2, v 0 + v 1 + 5*v 2 - 5*v 3, v 2-v 3, v 3] := by
  funext i
  fin_cases i <;> simp [act, monodromyZero, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem stepAi (v : V) : act A⁻¹ v = ![v 0 - 5*v 2 - 5*v 3, -v 0 + v 1 + 5*v 3, v 2+v 3, v 3] := by
  funext i
  fin_cases i <;> simp [act, monodromyZero, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem stepB (v : V) : act B v = ![v 0, v 1, v 2, v 3+v 1] := by
  funext i
  fin_cases i <;> simp [act, monodromyOne, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_comm]

theorem stepBi (v : V) : act B⁻¹ v = ![v 0, v 1, v 2, v 3-v 1] := by
  funext i
  fin_cases i <;> simp [act, monodromyOne, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_neg_add]

theorem bpow (n : ℕ) (v : V) : act (B ^ n) v = ![v 0, v 1, v 2, v 3 + (n : ℤ)*v 1] := by
  induction n with
  | zero =>
    rw [pow_zero, act_one]
    funext i
    fin_cases i <;> simp
  | succ n ih => rw [pow_succ', act_mul, ih, stepB]; simp; ring_nf

def s : V := ![0, 0, 0, 1]
def v : V := ![-10, -20, -2, 1]

def prop (x : V) : Prop := 5 ∣ x 0 ∧ 5 ∣ x 1 ∧ 5 ∣ x 3 - 1 ∧ 25 ∣ 2*x 0 + 5*x 2*(x 2+1)

theorem invA (x : V) (h : prop x) : prop (act A x) := by
  rcases h with ⟨ha, hb, hd, hf⟩
  simp [prop, stepA]
  refine ⟨?_, ?_, hd, ?_⟩
  · omega
  · omega
  · obtain ⟨k, hk⟩ := hd
    obtain ⟨l, hl⟩ := hf
    refine ⟨l + k*(x 3 - 2*x 2), ?_⟩
    linear_combination hl + 5*(x 3 - 2*x 2)*hk

theorem invAi (x : V) (h : prop x) : prop (act A⁻¹ x) := by
  rcases h with ⟨ha, hb, hd, hf⟩
  simp [prop, stepAi]
  refine ⟨?_, ?_, hd, ?_⟩
  · omega
  · omega
  · obtain ⟨k, hk⟩ := hd
    obtain ⟨l, hl⟩ := hf
    refine ⟨l + k*(x 3 + 2*x 2), ?_⟩
    linear_combination hl + 5*(x 3 + 2*x 2)*hk

theorem invB (x : V) (h : prop x) : prop (act B x) := by
  rcases h with ⟨ha, hb, hd, hf⟩
  simp [prop, stepB]
  exact ⟨ha, hb, by omega, hf⟩

theorem invBi (x : V) (h : prop x) : prop (act B⁻¹ x) := by
  rcases h with ⟨ha, hb, hd, hf⟩
  simp [prop, stepBi]
  exact ⟨ha, hb, by omega, hf⟩

theorem allinv {g : G} (hg : g ∈ monodromy) : prop (act g s) := by
  change g ∈ Subgroup.closure ({A, B} : Set G) at hg
  induction hg using Subgroup.closure_induction_left with
  | one => rw [act_one]; unfold prop; decide
  | mul_left g hg h _ ih =>
    rw [act_mul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact invA _ ih
    · exact invB _ ih
  | inv_mul_cancel g hg h _ ih =>
    rw [act_mul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact invAi _ ih
    · exact invBi _ ih

theorem notOrbit : v ∉ integralOrbit s := by
  rintro ⟨g, hg, he⟩
  have hh := allinv hg
  change act g s = v at he
  rw [he] at hh
  unfold prop at hh
  exact (by decide : ¬ (25 : ℤ) ∣ 2*v 0 + 5*v 2*(v 2+1)) hh.2.2.2

theorem memA : A ∈ monodromy := Subgroup.subset_closure (by simp)
theorem memB : B ∈ monodromy := Subgroup.subset_closure (by simp)

def word (n m : ℕ) : G := A * (A * (B^m * (A⁻¹ * (B^n * A⁻¹))))

theorem memWord (n m : ℕ) : word n m ∈ monodromy :=
  monodromy.mul_mem memA (monodromy.mul_mem memA (monodromy.mul_mem
    (monodromy.pow_mem memB _) (monodromy.mul_mem (monodromy.inv_mem memA)
    (monodromy.mul_mem (monodromy.pow_mem memB _) (monodromy.inv_mem memA)))))

theorem wordAct (n m : ℕ) :
    let u : ℤ := 5*(n : ℤ)
    let t : ℤ := 5*(m : ℤ)
    act (word n m) s = ![-5*(3+u)*t, -5*u-15*(3+u)*t, -u-2*(3+u)*t, 1+u+(3+u)*t] := by
  dsimp
  simp [word, act_mul, stepA, stepAi, bpow, s]
  ring_nf
  simp

theorem localOrbit (p : ℕ) (hp : Nat.Prime p) : reduceMod p v ∈ reduceMod p '' integralOrbit s := by
  by_cases h : p = 5
  · subst p
    refine ⟨act (A*A) s, ⟨A*A, monodromy.mul_mem memA memA, rfl⟩, ?_⟩
    funext i
    fin_cases i <;> decide
  · let : Fact p.Prime := ⟨hp⟩
    have five : (5 : ZMod p) ≠ 0 := by
      intro e
      have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp e
      rcases (Nat.dvd_prime Nat.prime_five).mp hd with rfl | rfl
      · exact (by decide : ¬ Nat.Prime 1) hp
      · exact h rfl
    obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (-(2 : ZMod p) / 5)
    obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective ((2 : ZMod p) / 5)
    have hn' : (5 : ZMod p) * n = -2 := by rw [hn, mul_comm, div_mul_cancel₀ _ five]
    have hm' : (5 : ZMod p) * m = 2 := by rw [hm, mul_comm, div_mul_cancel₀ _ five]
    refine ⟨act (word n m) s, ⟨word n m, memWord n m, rfl⟩, ?_⟩
    rw [wordAct]
    funext i
    fin_cases i <;> simp [reduceMod, v, hn', hm'] <;> ring

end MirrorRefute

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2005_07736.main) := by
  intro h
  open MirrorRefute in
  exact notOrbit ((h s (by simp [s, startingClasses]) v).mpr localOrbit)
