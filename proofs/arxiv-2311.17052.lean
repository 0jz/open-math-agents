import OMAStatements.S_arxiv_2311_17052
import Mathlib
open OMA.S_arxiv_2311_17052

private lemma speed (l z : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) : v l z = l/(1-z)+1/z := by
  obtain ⟨h,k⟩ := hz
  have e : L (-z) = -(z-1)⁻¹ := by
    unfold L
    simp_rw [← Real.exp_add, show ∀ x : ℝ, - -z*x + -x = (z-1)*x by intro x; ring]
    rw [integral_exp_mul_Ioi (by linarith : z-1 < 0)]
    simp
    field_simp
  rw [v,e]
  field_simp
  ring
  field_simp
  grind

private lemma ident (l s z : ℝ) (hs : s^2=l) (hz : z ∈ Set.Ioo (0:ℝ) 1) : (v l z-(1+s)^2)*(z*(1-z))=((1+s)*z-1)^2 := by
  rw [speed l z hz, ← hs]
  field_simp [ne_of_gt hz.1, ne_of_gt (sub_pos.mpr hz.2)]
  <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro l hl
  let s := Real.sqrt l
  have hs : s^2=l := Real.sq_sqrt hl.le
  have hp : 0<s := Real.sqrt_pos.2 hl
  have hk : 0<1+s := by linarith
  let m := (1+s)^2
  let b := 1/(1+s)
  have hb : b ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos one_pos hk, (div_lt_one hk).2 (by linarith)⟩
  have iffmin (z : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) : v l z=m ↔ z=b := by
    have H := ident l s z hs hz
    have P := mul_pos hz.1 (sub_pos.mpr hz.2)
    constructor
    · intro h
      apply (eq_div_iff hk.ne').2
      change v l z=(1+s)^2 at h
      rw [h,sub_self,zero_mul] at H
      nlinarith [sq_eq_zero_iff.mp H.symm]
    · rintro rfl
      have E : (1+s)*b=1 := by dsimp [b]; field_simp
      rw [E] at H
      dsimp [m]
      nlinarith
  refine ⟨speed l, ⟨⟨b,hb,(iffmin b hb).2 rfl⟩, ?_⟩, iffmin, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have H := ident l s z hs hz
    have P := mul_pos hz.1 (sub_pos.mpr hz.2)
    change (1+s)^2 ≤ v l z
    apply sub_nonneg.mp
    apply (mul_nonneg_iff_of_pos_right P).mp
    rw [H]; positivity
  · intro w hw
    change m ≤ w at hw
    let A := 1+w-l
    let D := Real.sqrt (A^2-4*w)
    have hw0 : 0<w := lt_of_lt_of_le (sq_pos_of_pos hk) hw
    have ha : 2*(1+s) ≤ A := by dsimp [A,m] at *; linarith
    have delta : A^2-4*w = (w-m)^2+4*s*(w-m) := by dsimp [A,m]; rw [← hs]; ring
    have pd := mul_nonneg (by positivity : 0≤4*s) (sub_nonneg.mpr hw)
    have hd : D^2=A^2-4*w := Real.sq_sqrt (by rw [delta]; positivity)
    have dn : 0≤D := Real.sqrt_nonneg _
    have big : w-m ≤ D := by nlinarith [sq_nonneg (D+(w-m))]
    have pos : 0<A+D := by linarith
    have inv : zetaInv l w = 2/(A+D) := by
      change (A-D)/(2*w)=_
      apply (div_eq_div_iff (by positivity) pos.ne').2
      nlinarith
    rw [inv]
    refine ⟨⟨div_pos (by norm_num) pos, (div_le_div_iff₀ pos hk).2 (by linarith)⟩, ?_⟩
    intro z hz
    have H := speed l z ⟨hz.1, lt_of_le_of_lt hz.2 hb.2⟩
    have q : v l z=w ↔ w*z^2-A*z+1=0 := by
      rw [H]; dsimp [A]; field_simp [hz.1.ne', (sub_pos.mpr (lt_of_le_of_lt hz.2 hb.2)).ne']; constructor <;> intro h <;> nlinarith
    rw [q,eq_div_iff pos.ne']
    have bd := (le_div_iff₀ hk).1 hz.2
    have small : A-D ≤ 2*(1+s) := by dsimp [A,m] at *; linarith
    have fac : (z*(A+D)-2)*(z*(A-D)-2)=4*(w*z^2-A*z+1) := by linear_combination -z^2*hd
    constructor
    · intro h
      rw [h,mul_zero,mul_eq_zero] at fac
      rcases fac with f|f
      · linarith
      · have e : A-D=2*(1+s) := by
          apply le_antisymm small
          by_contra! hh
          nlinarith [mul_pos hz.1 (sub_pos.mpr hh)]
        have de : D=w-m := by dsimp [A,m] at e ⊢; nlinarith
        have eq0 : 4*s*(w-m)=0 := by linarith [show D^2=(w-m)^2 by rw [de]]
        have wm := (mul_eq_zero.mp eq0).resolve_left (by positivity)
        rw [de,wm,sub_zero] at f
        rw [de,wm,add_zero]; linarith
    · intro h; rw [h] at fac; linarith
