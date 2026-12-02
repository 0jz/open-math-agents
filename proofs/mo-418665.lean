import OMAStatements.S_mo_418665
import Mathlib
open OMA.S_mo_418665 MvPolynomial
private noncomputable def f : MvPolynomial (Fin 3) K := X 0 ^ 4 + C RatFunc.X * X 1 ^ 4 + C (RatFunc.X ^ 2) * X 2 ^ 4
private theorem tx : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero
private theorem bound {a b c : K} (h : a+b+c=0) (ha : a ≠ 0) :
    (b ≠ 0 ∧ a.intDegree ≤ b.intDegree) ∨ (c ≠ 0 ∧ a.intDegree ≤ c.intDegree) := by
  have he : b+c = -a := by linear_combination h
  have hn : b+c ≠ 0 := by simpa [he] using ha
  by_cases hc : c = 0
  · subst c
    simp only [add_zero] at he hn
    left
    exact ⟨hn, by simp [he, RatFunc.intDegree_neg]⟩
  by_cases hb : b = 0
  · subst b
    simp only [zero_add] at he
    right
    exact ⟨hc, by simp [he, RatFunc.intDegree_neg]⟩
  have hh := RatFunc.intDegree_add_le hc hn
  rw [he, RatFunc.intDegree_neg] at hh
  rcases le_max_iff.mp hh with hh | hh
  · exact Or.inl ⟨hb,hh⟩
  · exact Or.inr ⟨hc,hh⟩
private theorem deg4 {a : K} (ha : a ≠ 0) : (a^4).intDegree = 4*a.intDegree := by
  simp [pow_succ, RatFunc.intDegree_mul, ha, mul_ne_zero]; ring
set_option maxHeartbeats 300000 in
theorem OMA.solution : type_of% @OMA.S_mo_418665.main := by
  classical
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · have h0 := (isHomogeneous_X (R := K) (0 : Fin 3)).pow 4
    have h1 := (isHomogeneous_C (Fin 3) (RatFunc.X : K)).mul ((isHomogeneous_X (R := K) (1 : Fin 3)).pow 4)
    have h2 := (isHomogeneous_C (Fin 3) ((RatFunc.X : K)^2)).mul ((isHomogeneous_X (R := K) (2 : Fin 3)).pow 4)
    exact (h0.add h1).add h2 
  · intro h
    have := congrArg (eval (![1,0,0] : Fin 3 → K)) h
    simpa [f] using this
  · intro p hp _
    by_contra! h
    apply hp
    funext i
    have hh := h i
    have ht : algebraMap K (AlgebraicClosure K) RatFunc.X ≠ 0 := (map_ne_zero _).2 tx |> id
    fin_cases i <;> simp [f, pderiv_pow, pderiv_mul, ht] at hh <;> simpa using hh
  · intro p h
    simp [f] at h
    let a := p 0 ^ 4
    let b := RatFunc.X * p 1 ^ 4
    let c := RatFunc.X ^ 2 * p 2 ^ 4
    change a+b+c=0 at h
    have A (ha : a ≠ 0) : a.intDegree = 4*(p 0).intDegree := deg4 (by simpa [a] using ha)
    have B (hb : b ≠ 0) : b.intDegree = 1+4*(p 1).intDegree := by
      have hp : p 1 ≠ 0 := by simpa [b, tx] using hb
      simp [b, RatFunc.intDegree_mul, tx, pow_ne_zero _ hp, deg4 hp, RatFunc.intDegree_X]
    have Cc (hc : c ≠ 0) : c.intDegree = 2+4*(p 2).intDegree := by
      have hp : p 2 ≠ 0 := by simpa [c, tx] using hc
      rw [show c = RatFunc.X ^ 2 * p 2 ^ 4 from rfl, RatFunc.intDegree_mul (pow_ne_zero 2 tx) (pow_ne_zero 4 hp), deg4 hp, pow_two, RatFunc.intDegree_mul tx tx, RatFunc.intDegree_X]; norm_num
    have u := bound h
    have v := bound (a := b) (b := c) (c := a) (by linear_combination h)
    have w := bound (a := c) (b := a) (c := b) (by linear_combination h)
    have hz : a = 0 ∧ b = 0 ∧ c = 0 := by
      have ab (ha : a ≠ 0) (hb : b ≠ 0) : a.intDegree ≠ b.intDegree := by rw [A ha, B hb]; omega
      have bc (hb : b ≠ 0) (hc : c ≠ 0) : b.intDegree ≠ c.intDegree := by rw [B hb, Cc hc]; omega
      have ca (hc : c ≠ 0) (ha : a ≠ 0) : c.intDegree ≠ a.intDegree := by rw [Cc hc, A ha]; omega
      grind only
    simpa [a,b,c,tx, _root_.funext_iff, Fin.forall_fin_succ] using hz
