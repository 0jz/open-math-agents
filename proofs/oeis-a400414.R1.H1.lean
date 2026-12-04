import OMAReductions.R_oeis_a400414_R1

-- Step oeis-a400414.R1.H1: hypothesis H1 of reduction oeis-a400414.R1
-- Each of the 13 steps advance p = q is checked: the prime count below p by kernel computation,
-- and q is the least prime above the bound. Then the iterates are evaluated.

namespace OMAHelp_a400414
open OMA.S_oeis_a400414

lemma sInf_next (b q : ℕ) (hq : q.Prime) (hb : b < q) (hmin : ∀ r < q, b < r → ¬ r.Prime) :
    sInf {r : ℕ | r.Prime ∧ b < r} = q := by
  apply le_antisymm (Nat.sInf_le (show q ∈ {r : ℕ | r.Prime ∧ b < r} from ⟨hq, hb⟩))
  apply le_csInf ⟨q, show q ∈ {r : ℕ | r.Prime ∧ b < r} from ⟨hq, hb⟩⟩
  rintro r ⟨hr1, hr2⟩
  by_contra h
  exact hmin r (by omega) hr2 hr1

lemma step (p c q : ℕ) (hc : Nat.count Nat.Prime p = c) (hq : q.Prime)
    (hb : (if Odd (c + 1) then 2 * p else p / 2) < q)
    (hmin : ∀ r < q, (if Odd (c + 1) then 2 * p else p / 2) < r → ¬ r.Prime) :
    advance p = q := by
  have key := sInf_next _ q hq hb hmin
  rw [← hc] at key
  unfold advance
  convert key

lemma s11 : advance 11 = 23 :=
  step 11 4 23 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s23 : advance 23 = 47 :=
  step 23 8 47 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s47 : advance 47 = 97 :=
  step 47 14 97 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s97 : advance 97 = 197 :=
  step 97 24 197 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s197 : advance 197 = 397 :=
  step 197 44 397 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s397 : advance 397 = 199 :=
  step 397 77 199 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s199 : advance 199 = 101 :=
  step 199 45 101 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s101 : advance 101 = 53 :=
  step 101 25 53 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s53 : advance 53 = 29 :=
  step 53 15 29 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s29 : advance 29 = 17 :=
  step 29 9 17 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s17 : advance 17 = 37 :=
  step 17 6 37 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s37 : advance 37 = 19 :=
  step 37 11 19 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

lemma s19 : advance 19 = 11 :=
  step 19 7 11 (by decide +kernel) (by norm_num) (by decide) (by decide +kernel)

end OMAHelp_a400414

open OMA.S_oeis_a400414 OMAHelp_a400414 in
theorem OMA.solution : OMA.R_oeis_a400414_R1.H1 := by
  show advance^[13] 11 = 11 ∧
    (Finset.range 13).image (fun k => advance^[k] 11) = cycle
  refine ⟨by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s11, s23, s47, s97, s197, s397, s199, s101, s53, s29, s17, s37, s19], ?_⟩
  simp only [Finset.range_add_one, Finset.range_zero, Finset.image_insert, Finset.image_empty,
    Function.iterate_succ_apply', Function.iterate_zero_apply, s11, s23, s47, s97, s197, s397, s199, s101, s53, s29, s17, s37, s19]
  decide
