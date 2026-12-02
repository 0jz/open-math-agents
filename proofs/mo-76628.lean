import OMAStatements.S_mo_76628
import Mathlib

open Zsqrtd

private lemma smallnorm {d : ℕ} (hd : 5 ≤ d) (x : ℤ√(-(d : ℤ))) (h : x.norm ≤ 2) : x.norm = 0 ∨ x.norm = 1 := by
  rcases x with ⟨a,b⟩
  change a*a - - (d:ℤ)*b*b ≤ 2 at h
  change a*a - - (d:ℤ)*b*b = 0 ∨ a*a - - (d:ℤ)*b*b = 1
  have hb : b = 0 := by
    by_contra hn
    have : 1 ≤ b*b := by nlinarith [sq_nonneg b, mul_self_pos.mpr hn]
    nlinarith [mul_nonneg (show 0 ≤ (d:ℤ)-5 by omega) (show 0 ≤ b*b-1 by omega), sq_nonneg a]
  subst b
  simp at *
  have : -1 ≤ a ∧ a ≤ 1 := by constructor <;> by_contra! hh <;> first | nlinarith [mul_nonneg (show 0 ≤ -a-2 by omega) (show 0 ≤ -a+2 by omega)] | nlinarith [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega)]
  obtain ⟨hal,har⟩ := this
  interval_cases a <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd hm inst uf
  let R := ℤ√(-(d:ℤ))
  have h2 : (2:R).norm = 4 := by change (2:ℤ)*2 - _*0*0 = 4; ring
  have irr : Irreducible (2:R) := by
    constructor
    · intro hu
      have h := Zsqrtd.norm_eq_one_iff.mpr hu
      rw [h2] at h
      contradiction
    · intro a b hab
      have hh := congrArg Zsqrtd.norm hab
      rw [h2, Zsqrtd.norm_mul] at hh
      have ha := Zsqrtd.norm_nonneg (show -(d:ℤ) ≤ 0 by omega) a
      have hb := Zsqrtd.norm_nonneg (show -(d:ℤ) ≤ 0 by omega) b
      have hs : a.norm ≤ 2 ∨ b.norm ≤ 2 := by by_contra! hn; nlinarith [mul_nonneg (show 0 ≤ a.norm-3 by omega) (show 0 ≤ b.norm-3 by omega)]
      rcases hs with h|h
      · rcases smallnorm (by omega) a h with hz|ho
        · simp [hz] at hh
        · left; exact Zsqrtd.norm_eq_one_iff.mp (by simp [ho])
      · rcases smallnorm (by omega) b h with hz|ho
        · simp [hz] at hh
        · right; exact Zsqrtd.norm_eq_one_iff.mp (by simp [ho])
  let x : R := ⟨1,1⟩
  let y : R := ⟨1,-1⟩
  have hh : (2:R) ∣ x*y := by
    use ⟨((d:ℤ)+1)/2,0⟩
    apply Zsqrtd.ext
    · change 1*1 + _*1*(-1) = 2*_ + _*0*0
      simp
      omega
    · change 1*(-1)+1*1 = 2*0+0*_
      ring
  rcases irr.prime.dvd_or_dvd hh with ⟨z,h⟩|⟨z,h⟩ <;> have hh := congrArg Zsqrtd.re h <;> change 1 = 2*z.re + _*0*z.im at hh <;> simp at hh <;> omega
