import OMAStatements.S_mo_389979

namespace OMA.ChebCounter
open Polynomial S_mo_389979
open scoped BigOperators

noncomputable def hp (a b d : ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => C a * X + C b
  | n+2 => 2 * (C a * X + C b) * hp a b d (n+1) - C (d^2) * hp a b d n

lemma hp_map (a b d : ℤ) (hd : (d : ℝ) ≠ 0) (k : ℕ) :
    (hp a b d k).map (Int.castRingHom ℝ) = C ((d : ℝ)^k) *
      (Chebyshev.T ℝ (k : ℤ)).comp (C ((a : ℝ)/d)*X + C ((b : ℝ)/d)) := by
  let l : Polynomial ℝ := C ((a : ℝ)/d)*X + C ((b : ℝ)/d)
  have hl : C (d : ℝ) * l = C (a : ℝ)*X + C (b : ℝ) := by
    dsimp [l]
    rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul]
    congr 2 <;> field_simp
  change (hp a b d k).map (Int.castRingHom ℝ) = C ((d : ℝ)^k) * (Chebyshev.T ℝ (k : ℤ)).comp l
  induction k using Nat.twoStepInduction with
  | zero => simp [hp]
  | one => simpa [hp] using hl.symm
  | more n hn hn1 =>
    simp only [hp, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
      map_C, map_X, hn, hn1, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      Chebyshev.T_add_two, sub_comp, mul_comp, X_comp, ofNat_comp]
    have hnum : (2 : Polynomial ℤ).map (Int.castRingHom ℝ) = 2 := by simp
    rw [hnum]
    change 2 * (C (a:ℝ)*X+C (b:ℝ)) * (C ((d:ℝ)^(n+1)) * _) -
      C (((d^2 : ℤ) : ℝ)) * (C ((d:ℝ)^n) * _) = _
    rw [← hl, Int.cast_pow, pow_succ (d:ℝ) n, pow_add (d:ℝ) n 2]
    simp only [map_mul, map_pow]
    ring

lemma diff_eq (A B c : ℝ) (k : ℕ) :
    let l : Polynomial ℝ := C A * X + C B
    let p := C c * (Chebyshev.T ℝ (k : ℤ)).comp l
    let p' := derivative p
    let p'' := derivative p'
    C (1-B^2)*p'' - C (2*A*B)*(X*p'') - C (A^2)*(X*(X*p'')) -
      C (A*B)*p' - C (A^2)*(X*p') + C (A^2*(k:ℝ)^2)*p = 0 := by
  dsimp only
  let l : Polynomial ℝ := C A * X + C B
  let T := Chebyshev.T ℝ (k : ℤ)
  have hl : derivative l = C A := by simp [l, derivative_add]
  have h := congrArg (fun p : Polynomial ℝ => p.comp l)
      (Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (k : ℤ))
  change ((1-X^2)*derivative (derivative T)).comp l =
    (X*derivative T - ((k:ℤ):Polynomial ℝ)^2*T).comp l at h
  simp only [mul_comp, sub_comp, pow_comp, one_comp, X_comp, intCast_comp] at h
  change _ * derivative (derivative (C c * T.comp l)) - _ - _ - _ - _ + _ = 0
  have h1 : derivative (C c * T.comp l) = C c * ((derivative T).comp l * C A) := by
    rw [derivative_C_mul, derivative_comp, hl, mul_comm (C A)]
  have h2 : derivative (derivative (C c * T.comp l)) =
      C c * (((derivative (derivative T)).comp l * C A) * C A) := by
    rw [h1, derivative_C_mul, mul_comm ((derivative T).comp l), derivative_C_mul,
      derivative_comp, hl]
    ring
  rw [h2,h1]
  simp only [map_sub, map_one, map_pow, map_mul, map_ofNat, Int.cast_natCast] at *
  dsimp only [l] at h ⊢
  have hk : (↑k : Polynomial ℝ) = C (k : ℝ) := by simp
  rw [hk] at h
  linear_combination (C c * C A^2) * h

lemma coeff_Xd (p : Polynomial ℝ) (j : ℕ) : (X * derivative p).coeff j = p.coeff j * j := by
  cases j <;> simp [coeff_X_mul, coeff_derivative]

lemma coeff_XXdd (p : Polynomial ℝ) (j : ℕ) :
    (X * (X * derivative (derivative p))).coeff j = p.coeff j * j * ((j:ℝ)-1) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul, coeff_Xd, coeff_derivative]
    push_cast
    ring

lemma hp_rec (a b d : ℤ) (ha : a ≠ 0) (hd : (d : ℝ) ≠ 0) (k j : ℕ) (hj : j < k) :
    let p := hp a b d k
    let J : ℤ := j
    let K : ℤ := k
    (a*b*(J+1)*(2*J+1)*p.coeff (j+1) - (d*d-b*b)*(J+2)*(J+1)*p.coeff (j+2)) /
      (a*a*(K*K-J*J)) = p.coeff j := by
  let p := hp a b d k
  let q := p.map (Int.castRingHom ℝ)
  have h := diff_eq ((a:ℝ)/d) ((b:ℝ)/d) ((d:ℝ)^k) k
  have hm := hp_map a b d hd k
  change q = _ at hm
  dsimp only at h
  rw [← hm] at h
  have hh := congrArg (fun r : Polynomial ℝ => r.coeff j) h
  change (_ : Polynomial ℝ).coeff j = (0 : Polynomial ℝ).coeff j at hh
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero, coeff_Xd,
    coeff_XXdd, coeff_derivative, Nat.cast_add, Nat.cast_one] at hh
  have hx (i : ℕ) : q.coeff i = (p.coeff i : ℝ) := by simp [q, coeff_map]
  simp only [hx] at hh
  dsimp only
  have hK : (0:ℤ) < (k:ℤ)*(k:ℤ) - (j:ℤ)*(j:ℤ) := by
    have hj' : (j:ℤ) < (k:ℤ) := by exact_mod_cast hj
    have hsum : (0:ℤ) < (k:ℤ)+(j:ℤ) := by omega
    nlinarith [mul_pos (sub_pos.mpr hj') hsum]
  have hden : a*a*((k:ℤ)*(k:ℤ)-(j:ℤ)*(j:ℤ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha ha) (ne_of_gt hK)
  apply Int.ediv_eq_of_eq_mul_right hden
  apply Int.cast_injective (α := ℝ)
  push_cast
  field_simp [hd] at hh
  linear_combination -hh

lemma hp_top (a b d : ℤ) (ha : a ≠ 0) (hd : (d : ℝ) ≠ 0) (k : ℕ) :
    (hp a b d k).natDegree ≤ k ∧ (hp a b d k).coeff k = 2^(k-1)*a^k := by
  let l : Polynomial ℝ := C ((a : ℝ)/d)*X + C ((b : ℝ)/d)
  let p := hp a b d k
  have haR : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  have hl : l.natDegree = 1 := by
    dsimp [l]
    rw [natDegree_add_C, natDegree_C_mul_X _ (div_ne_zero haR hd)]
  have hll : l.leadingCoeff = (a:ℝ)/d := by
    simp [leadingCoeff, hl, l, coeff_add]
  have hm := hp_map a b d hd k
  change p.map (Int.castRingHom ℝ) = C ((d:ℝ)^k)*(Chebyshev.T ℝ (k:ℤ)).comp l at hm
  have hln : l.natDegree ≠ 0 := by simp [hl]
  have hdeg : (p.map (Int.castRingHom ℝ)).natDegree = k := by
    rw [hm, natDegree_C_mul (pow_ne_zero _ hd), natDegree_comp, hl]
    simp
  constructor
  · change p.natDegree ≤ k
    apply (natDegree_le_iff_coeff_eq_zero).2
    intro i hi
    have hh : (p.map (Int.castRingHom ℝ)).coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt (hdeg ▸ hi)
    rw [coeff_map] at hh
    change (p.coeff i : ℝ) = 0 at hh
    exact_mod_cast hh
  · apply Int.cast_injective (α := ℝ)
    push_cast
    have ht := congrArg (fun q : Polynomial ℝ => q.coeff k) hm
    change ((p.map (Int.castRingHom ℝ)).coeff k) = _ at ht
    rw [coeff_map, coeff_C_mul] at ht
    change (p.coeff k : ℝ) = _ at ht
    have htc := coeff_comp_degree_mul_degree (p := Chebyshev.T ℝ (k:ℤ)) hln
    simp only [Chebyshev.natDegree_T, Int.natAbs_natCast, hl, mul_one,
      Chebyshev.leadingCoeff_T, hll] at htc
    change (p.coeff k : ℝ) = _
    rw [ht, htc, div_pow]
    field_simp

def calcAux (a b d : ℤ) (k : ℕ) : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ × ℤ
  | 0, _, _, s, t => (s,t)
  | j+1, x, y, s, t =>
    let J : ℤ := j
    let K : ℤ := k
    let z := (a*b*(J+1)*(2*J+1)*x - (d*d-b*b)*(J+2)*(J+1)*y) /
      (a*a*(K*K-J*J))
    calcAux a b d k j z x (s + abs z) (t + z)

def sums (a b d : ℤ) (k : ℕ) : ℤ × ℤ :=
  let top := 2^(k-1)*a^k
  calcAux a b d k k top 0 (abs top) top

lemma aux_spec (a b d : ℤ) (ha : a ≠ 0) (hd : (d : ℝ) ≠ 0) (k j : ℕ) (hj : j ≤ k)
    (s t : ℤ) :
    let p := hp a b d k
    calcAux a b d k j (p.coeff j) (p.coeff (j+1)) s t =
      (s + ∑ i ∈ Finset.range j, |p.coeff i|, t + ∑ i ∈ Finset.range j, p.coeff i) := by
  induction j generalizing s t with
  | zero => simp [calcAux]
  | succ j ih =>
    dsimp only
    rw [calcAux]
    have h := hp_rec a b d ha hd k j (by omega)
    dsimp only at h
    rw [h, ih (by omega), Finset.sum_range_succ, Finset.sum_range_succ]
    congr 1 <;> ring

lemma sums_spec (a b d : ℤ) (ha : a ≠ 0) (hd : (d : ℝ) ≠ 0) (k : ℕ) :
    let p := hp a b d k
    sums a b d k = (∑ i ∈ Finset.range (k+1), |p.coeff i|, ∑ i ∈ Finset.range (k+1), p.coeff i) := by
  have h := hp_top a b d ha hd k
  have hz : (hp a b d k).coeff (k+1) = 0 := coeff_eq_zero_of_natDegree_lt (by have := h.1; omega)
  dsimp only [sums]
  rw [← h.2, ← hz, aux_spec a b d ha hd k k le_rfl, Finset.sum_range_succ, Finset.sum_range_succ]
  congr 1 <;> ring

lemma norm_scale (c : ℝ) (p : Polynomial ℝ) :
    coefficientNorm (C c * p) = |c| * coefficientNorm p := by
  unfold coefficientNorm
  rw [sum_over_range' _ (fun _ => abs_zero) (p.natDegree+1)
    (Nat.lt_succ_of_le (natDegree_C_mul_le _ _)), sum_over_range _ (fun _ => abs_zero)]
  simp only [coeff_C_mul, abs_mul, Finset.mul_sum]

lemma norm_computed (a b d : ℤ) (ha : a ≠ 0) (hd : 0 < (d : ℝ)) (k : ℕ)
    (ρ ε : ℝ) (hl : C (2/(ρ+ε))*(X+C ε)-1 = (C ((a:ℝ)/d)*X+C ((b:ℝ)/d) : Polynomial ℝ)) :
    coefficientNorm (shiftedChebyshev ρ ε k) =
      ((sums a b d k).1 : ℝ) / |((sums a b d k).2 : ℝ)| := by
  let p := hp a b d k
  let q := (Chebyshev.T ℝ (k:ℤ)).comp (C ((a:ℝ)/d)*X+C ((b:ℝ)/d))
  let r := p.map (Int.castRingHom ℝ)
  have hm : r = C ((d:ℝ)^k) * q := hp_map a b d (ne_of_gt hd) k
  have hn : r.natDegree ≤ k := by
    apply (natDegree_le_iff_coeff_eq_zero).2
    intro n hn
    have hpdeg : p.natDegree ≤ k := (hp_top a b d ha (ne_of_gt hd) k).1
    have hzero : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpdeg hn)
    simp [r, coeff_map, hzero]
  have h1 : coefficientNorm r = ((sums a b d k).1 : ℝ) := by
    rw [sums_spec a b d ha (ne_of_gt hd) k]
    unfold coefficientNorm
    rw [sum_over_range' _ (fun _ => abs_zero) (k+1) (by omega)]
    push_cast
    simp [r, p, coeff_map]
  have h2 : r.eval 1 = ((sums a b d k).2 : ℝ) := by
    rw [sums_spec a b d ha (ne_of_gt hd) k, eval_eq_sum_range' (by omega : r.natDegree < k+1)]
    push_cast
    simp [r, p, coeff_map]
  unfold shiftedChebyshev
  rw [hl]
  change coefficientNorm (|q.eval 1|⁻¹ • q) = _
  rw [← C_mul', norm_scale, abs_inv, abs_abs, ← h1, ← h2, hm, norm_scale, eval_mul, eval_C,
    abs_mul, abs_of_pos (pow_pos hd k)]
  by_cases hq : |q.eval 1| = 0
  · simp [hq]
  · have hz : (d:ℝ)^k ≠ 0 := pow_ne_zero _ (ne_of_gt hd)
    field_simp

abbrev vals (u : ℤ) := sums (5*(100000+u)) (-4*u) 400000 2000

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
lemma certificate : let a := vals 116; let b := vals 117
    b.1 * |a.2| < a.1 * |b.2| ∧ a.2 ≠ 0 ∧ b.2 ≠ 0 := by
  decide

lemma instance_value (u : ℤ) (hu : 0 ≤ u) :
    coefficientNorm (shiftedChebyshev (4/5) ((4/5)*((100000-(u:ℝ))/(100000+(u:ℝ)))) 2000) =
      ((vals u).1 : ℝ) / |((vals u).2 : ℝ)| := by
  have huR : (0:ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : (100000:ℝ)+(u:ℝ) ≠ 0 := by positivity
  apply norm_computed _ _ _ (by omega) (by norm_num)
  push_cast
  have he : (4/5:ℝ) + 4/5 * ((100000-(u:ℝ))/(100000+(u:ℝ))) = 160000 / (100000+(u:ℝ)) := by
    field_simp
    <;> ring
  rw [he, mul_add, ← C_mul, ← C_1, add_sub_assoc, ← map_sub]
  have hA : (2:ℝ) / (160000 / (100000+(u:ℝ))) = 5*(100000+(u:ℝ))/400000 := by field_simp <;> ring
  rw [hA]
  congr 1
  congr 1
  field_simp
  <;> ring

end OMA.ChebCounter

open OMA.ChebCounter OMA.S_mo_389979 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389979.main) := by
  intro h
  let x : ℝ := (4/5)*((100000-((117:ℤ):ℝ))/(100000+((117:ℤ):ℝ)))
  let y : ℝ := (4/5)*((100000-((116:ℤ):ℝ))/(100000+((116:ℤ):ℝ)))
  have hxy : x ≤ y := by norm_num [x,y]
  have hx : x ∈ Set.Icc (0:ℝ) (4/5) := by norm_num [x, Set.mem_Icc]
  have hy : y ∈ Set.Icc (0:ℝ) (4/5) := by norm_num [y, Set.mem_Icc]
  have hf := h (4/5) (by norm_num) (by norm_num) 2000 (by norm_num) hx hy hxy
  change coefficientNorm (shiftedChebyshev (4/5) y 2000) ≤ coefficientNorm (shiftedChebyshev (4/5) x 2000) at hf
  have h116 := instance_value 116 (by decide)
  have h117 := instance_value 117 (by decide)
  change coefficientNorm (shiftedChebyshev (4/5) y 2000) = _ at h116
  change coefficientNorm (shiftedChebyshev (4/5) x 2000) = _ at h117
  rw [h116, h117] at hf
  have hc := certificate
  rcases hc with ⟨hlt,ha,hb⟩
  have ht : (((vals 117).1 : ℝ) * |((vals 116).2 : ℝ)|) <
      (((vals 116).1 : ℝ) * |((vals 117).2 : ℝ)|) := by exact_mod_cast hlt
  have ha' : (0:ℝ) < |((vals 116).2 : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have hb' : (0:ℝ) < |((vals 117).2 : ℝ)| := abs_pos.mpr (by exact_mod_cast hb)
  exact (not_lt_of_ge hf) ((div_lt_div_iff₀ hb' ha').mpr ht)