import OMAStatements.S_arxiv_2605_30823
import Mathlib
open Matrix OMA.S_arxiv_2605_30823

private lemma scalarBound {a k v L : ℝ} (h : ∀ t : ℝ, L ≤ a*t^2-2*k*t+v) : 0 < a ∨ a = 0 ∧ k = 0 := by
  by_cases ha : 0 < a
  · exact Or.inl ha
  push_neg at ha
  have H (t : ℝ) : L ≤ a*t^2+v := by have := h t; have := h (-t); linarith
  have hv := H 0
  have az : a = 0 := by
    by_contra hn
    let t := (v-L+1)/(-a)+1
    have ht : 1 ≤ t := by dsimp [t]; have : 0 ≤ (v-L+1)/(-a) := div_nonneg (by linarith) (by linarith); linarith
    have he : (-a)*(t-1) = v-L+1 := by dsimp [t]; field_simp; ring
    nlinarith [H t, mul_nonneg (neg_nonneg.mpr ha) (show 0 ≤ t^2-(t-1) by nlinarith [sq_nonneg (t-1)])]
  refine Or.inr ⟨az, ?_⟩
  by_contra hn
  have he := h ((v-L+1)/(2*k)); rw [az] at he
  have E : 2*k*((v-L+1)/(2*k))=v-L+1 := by field_simp
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30823.main := by
  intro n A hA b d hd c
  dsimp only
  let B := A⁻¹ *ᵥ b
  let D := A⁻¹ *ᵥ d
  let a := b ⬝ᵥ B
  let e := b ⬝ᵥ D
  let g := d ⬝ᵥ D
  let u := 1-a+e^2/g
  change 0 < g ∧ (BddBelow _ ↔ (0 < u ∨ u = 0 ∧ e*c=0)) ∧ _
  have hg : 0 < g := by simpa [g,D, dotProduct_comm] using hA.inv.dotProduct_mulVec_pos hd
  have AB : A *ᵥ B = b := by simp [B, mulVec_mulVec, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  have AD : A *ᵥ D = d := by simp [D, mulVec_mulVec, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  have symm (x y : Fin n → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]; rw [show A.transpose = A from by ext i j; simpa using hA.isHermitian.apply i j] 
  have de : d ⬝ᵥ B = e := by simpa [e,AB,AD,dotProduct_comm] using symm B D
  let X (t : ℝ) := t • B + ((c-t*e)/g) • D
  let P (t : ℝ) := u*t^2-2*(e*c/g)*t+c^2/g
  have hx (t) : d ⬝ᵥ X t = c := by simp [X,dotProduct_add,dotProduct_smul,de,← show d ⬝ᵥ D = g from rfl,smul_eq_mul]; change t*e+(c-t*e)/g*g=c; field_simp; ring
  have ident (x : Fin n → ℝ) (h : d ⬝ᵥ x = c) (t : ℝ) : q A b x + (t-b ⬝ᵥ x)^2 = P t + (x-X t) ⬝ᵥ A *ᵥ (x-X t) := by
    have cross := symm x (X t)
    simp only [sub_mulVec, mulVec_sub, sub_dotProduct, dotProduct_sub] 
    rw [← cross]
    simp only [X, mulVec_add, mulVec_smul, AB, AD, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm x b,dotProduct_comm x d,h]
    simp only [dotProduct_comm B b, dotProduct_comm D b, dotProduct_comm B d, dotProduct_comm D d,de,← show a = b ⬝ᵥ B from rfl,← show e = b ⬝ᵥ D from rfl,← show g = d ⬝ᵥ D from rfl,P,u,q]
    field_simp; ring
  have upper (t) : q A b (X t) ≤ P t := by have H := ident (X t) (hx t) t; simp at H; nlinarith [sq_nonneg (t-b ⬝ᵥ X t)]
  have least (s m : ℝ) (hs : P s = m) (hm : ∀ t, m ≤ P t) : IsLeast (values A b d c) m := by
    have low (x) (h : d ⬝ᵥ x = c) : m ≤ q A b x := by
      have H := ident x h (b ⬝ᵥ x); simp only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at H
      have N := hA.posSemidef.dotProduct_mulVec_nonneg (x-X (b ⬝ᵥ x)); rw [star_trivial] at N; linarith [hm (b ⬝ᵥ x)]
    exact ⟨⟨X s,hx s,le_antisymm ((upper s).trans_eq hs) (low _ (hx s))⟩,by rintro _ ⟨x,h,rfl⟩; exact low x h⟩
  have pos (hu : 0<u) : IsLeast (values A b d c) (c^2*(1-a)/(g*(1-a)+e^2)) := by
    have eqn : g*(1-a)+e^2=g*u := by dsimp [u]; field_simp <;> ring
    rw [eqn]; apply least (e*c/g/u)
    · dsimp [P]; field_simp; dsimp [u]; field_simp; ring
    · intro t
      calc
        _ ≤ c^2*(1-a)/(g*u) + u*(t-e*c/g/u)^2 := le_add_of_nonneg_right (mul_nonneg hu.le (sq_nonneg _))
        _ = _ := by dsimp [P]; field_simp; dsimp [u]; field_simp; ring
  have zero (h : u=0 ∧ e*c=0) := least 0 (c^2/g) (by simp [P]) (by intro t; simp [P,h.1,h.2])
  refine ⟨hg,⟨?_,?_⟩,pos,zero⟩
  · rintro ⟨L,hL⟩; have H := scalarBound (fun t => (hL (show q A b (X t) ∈ values A b d c from ⟨_,hx t,rfl⟩)).trans (upper t)); simpa [hg.ne'] using H
  · rintro (h|h); exact (pos h).bddBelow; exact (zero h).bddBelow
