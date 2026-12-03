import OMAStatements.S_mo_235072
import Mathlib
open OMA.S_mo_235072

private lemma transform (f : Frac → Frac) (h : ∀ a b, f (mediant a b) = mediant (f a) (f b)) (w : List Bool) (a b : Frac) : descend w (f a) (f b) = f (descend w a b) := by
  induction w generalizing a b with
  | nil => exact (h a b).symm
  | cons i w ih => cases i <;> simp only [descend, ← h, ih]

private def good (p : Frac) := 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ 0 < p.2

private lemma bounds (w : List Bool) : 0 < dyadic w ∧ dyadic w < 1 := by
  induction w with
  | nil => norm_num [dyadic]
  | cons i w ih => cases i <;> simp only [dyadic] <;> constructor <;> linarith

private lemma cover (n k : ℕ) (hk : k < 2^n) : ∃ w, dyadic w = ((2*k+1 : ℕ) : ℚ) / 2^(n+1) := by
  induction n generalizing k with
  | zero => have : k = 0 := by simpa using hk
            subst k; exact ⟨[], by norm_num [dyadic]⟩
  | succ n ih =>
    rw [pow_succ] at hk
    by_cases h : k < 2^n
    · obtain ⟨w, hw⟩ := ih k h
      exact ⟨false :: w, by rw [dyadic, hw, pow_succ _ (n+1)]; ring⟩
    · let j := k - 2^n
      have hj : j < 2^n := by dsimp [j]; omega
      have he : k = j + 2^n := by dsimp [j]; omega
      obtain ⟨w, hw⟩ := ih j hj
      refine ⟨true :: w, ?_⟩
      rw [dyadic, hw, he]; push_cast; simp only [pow_succ]; field_simp; ring

private lemma medgood {a b : Frac} (ha : good a) (hb : good b) : good (mediant a b) := by
  simp only [good, mediant] at *
  omega

private lemma injD : Function.Injective dyadic := by
  intro a
  induction a with
  | nil => intro b h; cases b with
           | nil => rfl
           | cons j b => have := bounds b; cases j <;> simp only [dyadic] at h <;> exfalso <;> linarith
  | cons i a ih =>
    intro b h
    have := bounds a
    cases b with
    | nil => cases i <;> simp only [dyadic] at h <;> exfalso <;> linarith
    | cons j b =>
      have := bounds b
      cases i <;> cases j <;> simp only [dyadic] at h <;> first | exact congrArg _ (ih (by linarith)) | exfalso; linarith

private lemma dg (w : List Bool) {a b : Frac} (ha : good a) (hb : good b) : good (descend w a b) := by
  induction w generalizing a b with
  | nil => exact medgood ha hb
  | cons i w ih => cases i <;> first | exact ih ha (medgood ha hb) | exact ih (medgood ha hb) hb

theorem OMA.solution : type_of% @OMA.S_mo_235072.main := by
  refine ⟨by norm_num [box, descend, value, mediant], ?_, ?_, injD, cover⟩
  all_goals intro w
  all_goals let p := descend w (0,1) (1,1)
  all_goals have hp : good p := dg w (by norm_num [good]) (by norm_num [good])
  all_goals obtain ⟨h1,h2,h3⟩ := hp
  all_goals have hd : (0:ℚ) < p.2 := by exact_mod_cast h3
  all_goals have hn : (0:ℚ) ≤ p.1 := by exact_mod_cast h1
  all_goals have hb : (p.1:ℚ) ≤ p.2 := by exact_mod_cast h2
  · let f : Frac → Frac := fun x => (x.1,x.1+x.2)
    have t := transform f (by intros; ext <;> simp [f, mediant] <;> ring) w (0,1) (1,1)
    change value (descend w (f (0,1)) (f (1,1))) = value p / (1 + value p)
    rw [t]; change (p.1:ℚ) / ((p.1+p.2:ℤ):ℚ) = _
    simp only [value, Int.cast_add]; field_simp <;> nlinarith
  · let f : Frac → Frac := fun x => (x.2,2*x.2-x.1)
    have t := transform f (by intros; ext <;> simp [f, mediant] <;> ring) w (0,1) (1,1)
    change value (descend w (f (0,1)) (f (1,1))) = 1 / (2 - value p)
    rw [t]; change (p.2:ℚ) / ((2*p.2-p.1:ℤ):ℚ) = _
    push_cast; unfold value; field_simp <;> nlinarith
