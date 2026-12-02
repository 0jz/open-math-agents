import OMAStatements.S_arxiv_2111_07595

open Finset Polynomial
namespace OMA.A2111

variable {R S : Type*} [CommRing R] [CommRing S]

def u (x y t j : R) : R := (x+2*j)*((1+2*j)^2-y)*(4*j-t)
def v (x y t j : R) : R := 4*(j+1)*((x+3+4*j)^2-y)*(2+x+t+2*j)
def vprev (x y t j : R) : R := 4*j*((x-1+4*j)^2-y)*(x+t+2*j)
def F (x t j : R) : R := (x+t+2*j)*(x+t+2*j-2)

def U (x y t : R) (k : ℕ) : R := ∏ j ∈ range k, u x y t (j : R)
def H (x y t : R) (k : ℕ) : R := ∏ j ∈ range k, v x y t (j : R)
def N (x y t : R) : ℕ → R
  | 0 => x
  | k+1 => N x y t k * v x y t (k : R) + (x+6*(↑k+1))*U x y t (k+1)

lemma U_succ (x y t : R) (k : ℕ) : U x y t (k+1) = U x y t k * u x y t (k : R) := prod_range_succ _ _
lemma H_succ (x y t : R) (k : ℕ) : H x y t (k+1) = H x y t k * v x y t (k : R) := prod_range_succ _ _

lemma map_N (f : R →+* S) (x y t : R) (k : ℕ) :
    f (N x y t k) = N (f x) (f y) (f t) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [N, ih, U, u, v, map_prod, map_ofNat]

lemma map_H (f : R →+* S) (x y t : R) (k : ℕ) : f (H x y t k) = H (f x) (f y) (f t) k := by
  simp [H, v, map_prod, map_ofNat]

lemma evalN (a : R) (x y t : R[X]) (k : ℕ) : (N x y t k).eval a = N (x.eval a) (y.eval a) (t.eval a) k :=
  map_N (evalRingHom a) x y t k

lemma U_shift (x y t : R) (k : ℕ) : t * U x y (t-4) k = (t-4*(k : R))*U x y t k := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    push_cast
    simp only [U_succ, u]
    linear_combination ((x+2*(k:R))*((1+2*(k:R))^2-y)*(4*(k:R)-(t-4))) * ih

lemma H_shift (x y t : R) (k : ℕ) : F x t (k : R)*H x y (t-4) k = F x t 0 *H x y t k := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    push_cast
    simp only [H_succ, v, F] at *
    linear_combination (4*((k:R)+1)*((x+3+4*(k:R))^2-y)*(2+x+t+2*(k:R))) * ih

lemma basic (x y t j : R) :
    t*((x+t-1)^2-y)*(x+6*j)+u x y t j-vprev x y t j =
      (t-4*j)*F x t j*(x+6*j) := by
  unfold u vprev F
  ring

lemma N_shift (x y t : R) (k : ℕ) :
    t*((x+t-1)^2-y)*N x y t k - t*F x t (k : R)*N x y (t-4) k = -U x y t (k+1) := by
  induction k with
  | zero =>
    have b := basic x y t 0
    simp [vprev] at b
    simp [N, U]
    linear_combination b
  | succ k ih =>
    simp only [N, Nat.cast_succ] at ⊢
    have hh := U_shift x y t (k+1)
    push_cast at hh
    have b := basic x y t ((k:R)+1)
    have hv : vprev x y t ((k:R)+1) = v x y t (k:R) := by unfold vprev v; ring
    rw [hv] at b
    simp only [U_succ x y t (k+1), Nat.cast_succ]
    have eqv : F x t ((k:R)+1) * v x y (t-4) (k:R) = F x t (k:R) * v x y t (k:R) := by unfold F v; ring
    linear_combination v x y t (k:R) * ih + U x y t (k+1) * b - F x t ((k:R)+1) * (x+6*((k:R)+1)) * hh - t * N x y (t-4) k * eqv

lemma U_kill (x y t : R) {j k : ℕ} (hj : j < k) (h : u x y t (j:R) = 0) : U x y t k = 0 :=
  prod_eq_zero (mem_range.mpr hj) h

lemma N_zero_init (x y : R) (k : ℕ) : N x y 0 k = x * H x y 0 k := by
  induction k with
  | zero => simp [N, H]
  | succ k ih =>
    rw [N, H_succ, ih, U_kill x y 0 (j := 0) (by omega) (by simp [u]), mul_zero, add_zero, mul_assoc]

lemma poly_four (P : ℚ[X]) (h : ∀ n : ℕ, P.eval (4 * (n:ℚ)) = 0) : P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (f := fun n : ℕ => (4:ℚ)*(n:ℚ)) (by intro a b e; exact_mod_cast (show (a:ℚ) = (b:ℚ) by linarith)))
  rintro _ ⟨n,rfl⟩
  exact h n

lemma eval_N (x y a : R) (k : ℕ) : (N (C x) (C y) X k).eval a = N x y a k := by
  simp only [evalN,eval_C,eval_X]

lemma shift_four (x y : ℚ) (k n : ℕ) (h : U x y (4*((n:ℚ)+1)) (k+1) = 0) :
    ((x+4*((n:ℚ)+1)-1)^2-y)*N x y (4*((n:ℚ)+1)) k = F x (4*((n:ℚ)+1)) k * N x y (4*(n:ℚ)) k := by
  have hh := N_shift x y (4*((n:ℚ)+1)) k
  rw [h, neg_zero, sub_eq_zero] at hh
  have he : 4*((n:ℚ)+1)-4 = 4*(n:ℚ) := by ring
  rw [he] at hh
  apply mul_left_cancel₀ (show (4*((n:ℚ)+1)) ≠ 0 by positivity)
  simpa only [mul_assoc] using hh

lemma root_x (p k j : ℕ) (hj : j < k) (he : p = 2*j+3)
    (y : ℚ) (hd : ∀ n : ℕ, (4*((n:ℚ)+1)-(p:ℚ))^2-y ≠ 0) (t : ℚ) : N (1-(p:ℚ)) y t k = 0 := by
  have hkill (a : ℚ) : U (1-(p:ℚ)) y a (k+1) = 0 := by
    apply U_kill _ _ _ (j := j+1) (by omega)
    have hq : (p:ℚ) = 2*(j:ℚ)+3 := by exact_mod_cast he
    simp only [u, Nat.cast_succ]
    rw [show (1:ℚ)-p+2*((j:ℚ)+1) = 0 by linarith]
    simp
  have hn (n : ℕ) : N (1-(p:ℚ)) y (4*(n:ℚ)) k = 0 := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, N_zero_init]
      have hq : (p:ℚ) = 2*(j:ℚ)+3 := by exact_mod_cast he
      have hv : v (1-(p:ℚ)) y 0 (j:ℚ) = 0 := by
        unfold v
        rw [show (2:ℚ)+(1-(p:ℚ))+0+2*j = 0 by linarith, mul_zero]
      rw [show H (1-(p:ℚ)) y 0 k = 0 from prod_eq_zero (mem_range.mpr hj) hv, mul_zero]
    | succ n ih =>
      have hstep := shift_four (1-(p:ℚ)) y k n (hkill _)
      rw [ih, mul_zero, mul_eq_zero] at hstep
      have heq : (1-(p:ℚ))+4*((n:ℚ)+1)-1 = 4*((n:ℚ)+1)-(p:ℚ) := by ring
      rw [heq] at hstep
      exact_mod_cast hstep.resolve_left (hd n)
  have hpoly := poly_four (N (C (1-(p:ℚ))) (C y) X k) (fun n => by rw [eval_N, hn])
  rw [← eval_N, hpoly, eval_zero]

lemma root_x_specs (p k j : ℕ) (hj : j < k) (he : p = 2*j+3) (t : ℚ) :
    N (1-(p:ℚ)) 0 t k = 0 ∧ N (1-(p:ℚ)) ((p:ℚ)^2) t k = 0 := by
  constructor
  · apply root_x p k j hj he
    intro n h
    have hh : (4*((n:ℚ)+1)-(p:ℚ))^2 = 0 := by linarith
    have hh' : 4*((n:ℚ)+1) = (p:ℚ) := by
      have := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hh
      linarith
    have hn : 4*(n+1) = p := by exact_mod_cast hh'
    omega
  · apply root_x p k j hj he
    intro n h
    have hh : (4*((n:ℚ)+1))*(4*((n:ℚ)+1)-2*(p:ℚ)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hh with hh | hh
    · exact (show 4*((n:ℚ)+1) ≠ 0 by positivity) hh
    · have hh' : 4*((n:ℚ)+1) = 2*(p:ℚ) := by linarith
      have hn : 4*(n+1) = 2*p := by exact_mod_cast hh'
      omega

def Q (p t : R) (k : ℕ) : R := ∏ j ∈ range k, (t+p-2-4*(j:R))

lemma eval_Q (p t : R) (k : ℕ) : (Q (C p) X k).eval t = Q p t k := by
  change (evalRingHom t) (Q (C p) X k) = _
  simp [Q, map_prod, map_sub, map_add, map_mul, map_ofNat]

lemma Q_step (p t : R) (k : ℕ) (hp : p = 2*(k:R)+1) :
    (t-p)*Q p t k = (t+p-2)*Q p (t-4) k := by
  have h1 := prod_range_succ (fun j : ℕ => t+p-2-4*(j:R)) k
  have h2 := prod_range_succ' (fun j : ℕ => t+p-2-4*(j:R)) k
  rw [h2] at h1
  simp only [Nat.cast_succ, Nat.cast_zero] at h1
  simp only [Q]
  rw [show (∏ j ∈ range k, (t-4+p-2-4*(j:R))) = ∏ j ∈ range k, (t+p-2-4*((j:R)+1)) from prod_congr rfl (fun _ _ => by ring)]
  rw [show t+p-2-4*(k:R) = t-p by rw [hp]; ring] at h1
  simpa only [mul_zero, zero_mul, sub_zero, mul_comm] using h1.symm

lemma four_ne (p n : ℕ) (hp : p % 2 = 1) : ((4:ℚ)*n)^2 - (p:ℚ)^2 ≠ 0 := by
  intro h
  have he : ((4:ℚ)*n-p)*((4:ℚ)*n+p) = 0 := by linear_combination h
  rcases mul_eq_zero.mp he with e | e
  · have ee : 4*n = p := by exact_mod_cast (show (4:ℚ)*n = p by linarith)
    omega
  · have hq : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hn : (0:ℚ) ≤ n := by positivity
    linarith

lemma root_y (p l k r : ℕ) (hp : p = 2*l+1) (hr : p = 4*r+3) (hl : l ≤ k) :
    N (1:ℚ) ((p:ℚ)^2) (-1) k = 0 := by
  have hpq : (p:ℚ) = 2*(l:ℚ)+1 := by exact_mod_cast hp
  have hrq : (p:ℚ) = 4*(r:ℚ)+3 := by exact_mod_cast hr
  have hkill (t : ℚ) {j : ℕ} (h : l < j) : U 1 ((p:ℚ)^2) t j = 0 := by
    apply U_kill _ _ _ (j := l) h
    unfold u
    rw [show 1+2*(l:ℚ) = p by linarith, sub_self, mul_zero, zero_mul]
  suffices hs : N (1:ℚ) ((p:ℚ)^2) (-1) l = 0 by
    induction k, hl using Nat.le_induction with
    | base => exact hs
    | succ k hk ih => rw [N, ih, hkill _ (by omega), zero_mul, mul_zero, add_zero]
  let G := N (1:ℚ) ((p:ℚ)^2) 0 l
  let B := Q (p:ℚ) 0 l
  have hb : B ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _ h
    have ev : (p:ℚ) = 2+4*(j:ℚ) := by linarith
    have en : p = 2+4*j := by exact_mod_cast ev
    omega
  have hn (n : ℕ) : B * N (1:ℚ) ((p:ℚ)^2) (4*(n:ℚ)) l = G * Q (p:ℚ) (4*(n:ℚ)) l := by
    induction n with
    | zero => simp [G,B,mul_comm]
    | succ n ih =>
      push_cast
      let t : ℚ := 4*((n:ℚ)+1)
      change B * N 1 ((p:ℚ)^2) t l = G * Q (p:ℚ) t l
      have hne := four_ne p (n+1) (by omega)
      push_cast at hne
      change t^2-(p:ℚ)^2 ≠ 0 at hne
      have hnp : t+(p:ℚ) ≠ 0 := by
        intro h
        apply hne
        linear_combination (t-(p:ℚ))*h
      have hnm : t-(p:ℚ) ≠ 0 := by
        intro h
        apply hne
        linear_combination (t+(p:ℚ))*h
      have step := shift_four 1 ((p:ℚ)^2) l n (hkill _ (by omega))
      change ((1+t-1)^2-(p:ℚ)^2)*N 1 ((p:ℚ)^2) t l = F 1 t l * N 1 ((p:ℚ)^2) (4*(n:ℚ)) l at step
      have st : (t-(p:ℚ))*N 1 ((p:ℚ)^2) t l = (t+(p:ℚ)-2)*N 1 ((p:ℚ)^2) (4*(n:ℚ)) l := by
        apply mul_left_cancel₀ hnp
        unfold F at step
        rw [hpq] at step ⊢
        linear_combination step
      have qt := Q_step (p:ℚ) t l hpq
      rw [show t-4 = 4*(n:ℚ) by dsimp [t]; ring] at qt
      apply mul_left_cancel₀ hnm
      linear_combination B*st - G*qt + (t+(p:ℚ)-2)*ih
  have hpol := poly_four (C B * N (C 1) (C ((p:ℚ)^2)) X l - C G * Q (C (p:ℚ)) X l) (fun n => by
    simp only [eval_sub, eval_mul, eval_C, eval_N, eval_Q, sub_eq_zero]
    exact hn n)
  have hpol' := congrArg (Polynomial.eval (-1:ℚ)) hpol
  have hq : Q (p:ℚ) (-1) l = 0 := by
    apply prod_eq_zero (mem_range.mpr (show r < l by omega))
    linarith
  simp only [eval_sub,eval_mul,eval_C,eval_N,eval_Q,eval_zero,hq,mul_zero,sub_zero,mul_eq_zero,or_iff_right hb] at hpol'
  exact hpol'

def P (y : R) (n : ℕ) : R := ∏ i ∈ range n, ((4*((i:R)+1))^2-y)
def E (n : ℕ) : R := ∏ i ∈ range n, F 1 (4*((i:R)+1)) 0
lemma map_P (f : R →+* S) (y : R) (n : ℕ) : f (P y n) = P (f y) n := by simp [P, map_prod, map_ofNat]
lemma map_E (f : R →+* S) (n : ℕ) : f (E n : R) = (E n : S) := by simp [E, F, map_prod, map_ofNat]

lemma H_ne (p : ℕ) (hp : p % 2 = 1) (y : ℚ) (hy : y = 0 ∨ y = (p:ℚ)^2) (t : ℚ) (ht : 0 ≤ t) (k : ℕ) : H 1 y t k ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have h1 : (4:ℚ)*(i+1) ≠ 0 := by positivity
  have h2 : (2:ℚ)+1+t+2*i ≠ 0 := by positivity
  have h3 : (1+3+4*(i:ℚ))^2-y ≠ 0 := by
    rw [show (1:ℚ)+3+4*i = 4*((i:ℚ)+1) by ring]
    rcases hy with rfl | rfl
    · simpa using pow_ne_zero 2 h1
    · simpa only [Nat.cast_succ] using four_ne p (i+1) hp
  exact mul_ne_zero (mul_ne_zero h1 h3) h2

lemma closed (y : ℚ) (n k : ℕ) (hk : n ≤ k) (hne : ∀ i : ℕ, H (1:ℚ) y (4*(i:ℚ)) k ≠ 0) :
    P y n * N 1 y (4*(n:ℚ)) k = E n * H 1 y (4*(n:ℚ)) k := by
  induction n with
  | zero => simp [P, E, N_zero_init]
  | succ n ih =>
    specialize ih (by omega)
    have hU : U 1 y (4*((n:ℚ)+1)) (k+1) = 0 := by
      apply U_kill _ _ _ (j := n+1) (by omega)
      simp [u]
    have st := shift_four 1 y k n hU
    have hh := H_shift 1 y (4*((n:ℚ)+1)) k
    rw [show 4*((n:ℚ)+1)-4 = 4*(n:ℚ) by ring] at hh
    apply mul_left_cancel₀ (hne n)
    rw [show P y (n+1) = P y n * ((4*((n:ℚ)+1))^2-y) from prod_range_succ _ _,
      show E (R:=ℚ) (n+1) = E n * F 1 (4*((n:ℚ)+1)) 0 from prod_range_succ _ _]
    push_cast
    rw [show (1:ℚ)+4*((n:ℚ)+1)-1 = 4*((n:ℚ)+1) by ring] at st
    linear_combination H 1 y (4*(n:ℚ)) k * P y n * st + F 1 (4*((n:ℚ)+1)) k * H 1 y (4*(n:ℚ)) k * ih + E n * H 1 y (4*(n:ℚ)) k * hh

lemma mixed (x0 x1 y0 y1 t0 t1 : ℤ) (k : ℕ)
    (hh : ∀ y ∈ ({y0,y1} : Set ℤ), ∀ t ∈ ({t0,t1} : Set ℤ), N x1 y t k = 0) :
    (x0-x1)*(y0-y1)*(t0-t1) ∣ (N x0 y0 t0 k - N x0 y0 t1 k) - (N x0 y1 t0 k - N x0 y1 t1 k) := by
  let f : ℤ[X][X][X] := N (C (C X)) (C X) X k
  obtain ⟨g, hg⟩ := sub_dvd_eval_sub (C (C t0)) (C (C t1)) f
  obtain ⟨h, he⟩ := sub_dvd_eval_sub (C y0) (C y1) g
  obtain ⟨z, hz⟩ := sub_dvd_eval_sub x0 x1 h
  have aux (x : ℤ) : (N x y0 t0 k - N x y0 t1 k) - (N x y1 t0 k - N x y1 t1 k) =
      (t0-t1)*(y0-y1)*h.eval x := by
    have hgt (y : ℤ) : N x y t0 k - N x y t1 k = (t0-t1)*(g.eval (C y)).eval x := by
      have hn (t : ℤ) : ((f.eval (C (C t))).eval (C y)).eval x = N x y t k := by
        simp only [f,evalN,eval_C,eval_X]
      have Hgt := congrArg (fun A : ℤ[X][X] => (A.eval (C y)).eval x) hg
      simpa only [eval_sub, eval_mul, eval_C, hn] using Hgt
    have Hhe := congrArg (Polynomial.eval x) he
    simp only [eval_sub, eval_mul, eval_C] at Hhe
    rw [hgt y0, hgt y1]
    linear_combination (t0-t1)*Hhe
  have hx := aux x1
  simp only [hh y0 (by simp) t0 (by simp), hh y0 (by simp) t1 (by simp), hh y1 (by simp) t0 (by simp), hh y1 (by simp) t1 (by simp), sub_self] at hx
  use z
  rw [aux x0]
  linear_combination (t0-t1)*(y0-y1)*hz - hx

lemma unit_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) (hf : ∀ i < n, IsUnit (f i)) : IsUnit (∏ i ∈ range n, f i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ]; exact (ih (fun i hi => hf i (by omega))).mul (hf n (by omega))
lemma unit_small (p a : ℕ) (hp : Nat.Prime p) (ha : 0 < a) (hap : a < p) : IsUnit (a : ZMod (p^4)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4)).mpr (fun h => (not_le_of_gt hap) (Nat.le_of_dvd ha h))

lemma unit_P (p n : ℕ) (hp : Nat.Prime p) (hp3 : 2 < p) (hn : n < p) : IsUnit (P (0:ZMod (p^4)) n) := by
  apply unit_range
  intro i hi
  rw [sub_zero, show (4:ZMod (p^4)) = 2^2 by ring, ← Nat.cast_succ]
  exact (((unit_small p 2 hp (by decide) hp3).pow 2).mul (unit_small p (i+1) hp (by omega) (by omega))).pow 2

lemma E_dvd (p n r : ℕ) (hp : p = 4*r+3) (hn : n = 3*r+2) : (p:ℤ)^2 ∣ (E n : ℤ) := by
  have hpz : (p:ℤ) = 4*(r:ℤ)+3 := by exact_mod_cast hp
  have he : (E n : ℤ) = (∏ i ∈ range n, (4*((i:ℤ)+1)+1)) * (∏ i ∈ range n, (4*((i:ℤ)+1)-1)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    unfold F
    ring
  rw [he, pow_two]
  apply mul_dvd_mul
  · have hd := dvd_prod_of_mem (f := fun i : ℕ => 4*((i:ℤ)+1)+1) (mem_range.mpr (show 3*r+1 < n by omega))
    have eq : 4*(3*(r:ℤ)+1+1)+1 = (p:ℤ)*3 := by linarith
    dsimp at hd
    rw [eq] at hd
    exact dvd_trans (dvd_mul_right _ _) hd
  · have hd := dvd_prod_of_mem (f := fun i : ℕ => 4*((i:ℤ)+1)-1) (mem_range.mpr (show r < n by omega))
    have eq : 4*((r:ℤ)+1)-1 = (p:ℤ) := by linarith
    rwa [eq] at hd

lemma compare_aux (z e p0 p1 n0 n1 h0 h1 : R)
    (hz : z*z=0) (he : z ∣ e) (hp : IsUnit p0)
    (hd : z ∣ p1-p0) (hh : z ∣ h1-h0)
    (e0 : p0*n0=e*h0) (e1 : p1*n1=e*h1) : n0=n1 := by
  obtain ⟨c,hc⟩ := he
  obtain ⟨d,hd⟩ := hd
  obtain ⟨f,hf⟩ := hh
  have hzn : z*n1 = 0 := by
    apply hp.mul_left_cancel
    linear_combination z*e1 - z*n1*hd + (c*h1-d*n1)*hz + z*h1*hc
  apply hp.mul_left_cancel
  linear_combination e0 - e1 + n1*hd + d*hzn - e*hf - z*f*hc - (c*f)*hz

lemma comp_mod (p k n : ℕ) (hp : Nat.Prime p) (hpodd : p % 2 = 1) (hp3 : 2 < p) (hn : n < p) (hk : n ≤ k) (he : (p:ℤ)^2 ∣ (E n : ℤ)) :
    N (1:ZMod (p^4)) 0 (4*(n:ZMod (p^4))) k = N 1 ((p:ZMod (p^4))^2) (4*(n:ZMod (p^4))) k := by
  let M := ZMod (p^4)
  have cz (y : ℤ) (hy : y = 0 ∨ y = (p:ℤ)^2) : P y n * N 1 y (4*(n:ℤ)) k = E n * H 1 y (4*(n:ℤ)) k := by
    apply Int.cast_injective (α := ℚ)
    change (Int.castRingHom ℚ) _ = (Int.castRingHom ℚ) _
    simp only [map_mul, map_P, map_N, map_H, map_E, map_one, map_ofNat, map_natCast, Int.coe_castRingHom]
    apply closed _ _ _ hk
    intro i
    apply H_ne p hpodd _ _ _ (by positivity)
    rcases hy with rfl | rfl <;> simp
  let t : M := 4*(n:M)
  have cM (y : ℤ) (hy : y = 0 ∨ y = (p:ℤ)^2) : P (y:M) n * N 1 (y:M) t k = E n * H 1 (y:M) t k := by
    have h := congrArg (Int.castRingHom M) (cz y hy)
    simpa only [t, map_mul, map_P, map_N, map_H, map_E, map_one, map_ofNat, map_natCast, Int.coe_castRingHom] using h
  apply compare_aux ((p:M)^2) (E n) (P 0 n) (P ((p:M)^2) n) _ _ (H 1 0 t k) (H 1 ((p:M)^2) t k)
  · rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_self]
  · obtain ⟨a,ha⟩ := he
    refine ⟨(a:M), ?_⟩
    simpa only [map_E, map_mul, map_pow, map_natCast, Int.coe_castRingHom] using congrArg (Int.castRingHom M) ha
  · exact unit_P p n hp hp3 hn
  · have evalP (a : M) : (P (X : M[X]) n).eval a = P a n := by
      change (evalRingHom a) (P (X : M[X]) n) = _
      rw [map_P, coe_evalRingHom, eval_X]
    simpa only [evalP, sub_zero] using sub_dvd_eval_sub ((p:M)^2) 0 (P (X : M[X]) n)
  · have evalH (a : M) : (H (C 1) X (C t) k).eval a = H 1 a t k := by simpa using map_H (evalRingHom a) (C 1) X (C t) k
    simpa only [evalH, sub_zero] using sub_dvd_eval_sub ((p:M)^2) 0 (H (C 1) X (C t) k)
  · simpa using cM 0 (Or.inl rfl)
  · simpa using cM ((p:ℤ)^2) (Or.inr rfl)

lemma mod_zero (p r : ℕ) (hp : Nat.Prime p) (hr : p = 4*r+3) : N (1:ZMod (p^4)) 0 (-1) (p-1) = 0 := by
  let k := p-1
  let n := 3*r+2
  let M := ZMod (p^4)
  have hp4 : (p:M)^4 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hx (y : ℤ) (hy : y ∈ ({0,(p:ℤ)^2} : Set ℤ)) (t : ℤ) (_ : t ∈ ({-1,4*(n:ℤ)} : Set ℤ)) : N (1-(p:ℤ)) y t k = 0 := by
    apply Int.cast_injective (α := ℚ)
    change (Int.castRingHom ℚ) _ = (Int.castRingHom ℚ) 0
    simp only [map_N,map_sub,map_one,map_zero,map_natCast,Int.coe_castRingHom]
    have h := root_x_specs p k (2*r) (by dsimp [k]; omega) (by omega) (t:ℚ)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · simpa using h.1
    · simpa using h.2
  obtain ⟨b,hb⟩ := mixed 1 (1-(p:ℤ)) 0 ((p:ℤ)^2) (-1) (4*(n:ℤ)) k hx
  have hmul : (1-(1-(p:ℤ)))*(0-(p:ℤ)^2)*(-1-4*(n:ℤ)) = 3*(p:ℤ)^4 := by
    have h : 4*(n:ℤ)+1 = 3*(p:ℤ) := by
      have hn : 4*n+1 = 3*p := by dsimp [n]; omega
      exact_mod_cast hn
    linear_combination (p:ℤ)^3*h
  rw [hmul] at hb
  have hbm := congrArg (Int.castRingHom M) hb
  simp only [map_N,map_sub,map_neg,map_mul,map_pow,map_natCast,map_ofNat,map_one,map_zero,Int.coe_castRingHom,hp4,mul_zero,zero_mul] at hbm
  have hcmp := comp_mod p k n hp (by omega) (by omega) (by dsimp [n]; omega) (by dsimp [k,n]; omega) (E_dvd p n r hr rfl)
  have hyq := root_y p (2*r+1) k r (by omega) hr (by dsimp [k]; omega)
  have hyz : N (1:ℤ) ((p:ℤ)^2) (-1) k = 0 := by
    apply Int.cast_injective (α := ℚ)
    change (Int.castRingHom ℚ) _ = (Int.castRingHom ℚ) 0
    simpa only [map_N,map_one,map_pow,map_natCast,map_neg,map_zero,Int.coe_castRingHom] using hyq
  have hym := congrArg (Int.castRingHom M) hyz
  simp only [map_N,map_one,map_pow,map_natCast,map_neg,map_zero] at hym
  change N (1:M) ((p:M)^2) (-1) k = 0 at hym
  change N (1:M) 0 (-1) k = 0
  linear_combination hbm + hcmp + hym

lemma vbase (j : R) : v 1 0 (-1) j = 128*(j+1)^4 := by unfold v; ring
lemma Hunit (p k : ℕ) (hp : Nat.Prime p) (hp3 : 2 < p) (hk : k < p) : IsUnit (H (1:ZMod (p^4)) 0 (-1) k) := by
  apply unit_range
  intro i hi
  rw [vbase, ← Nat.cast_succ, show (128 : ZMod (p^4)) = 2^7 by ring]
  exact ((unit_small p 2 hp (by decide) hp3).pow 7).mul ((unit_small p (i+1) hp (by omega) (by omega)).pow 4)

noncomputable def aTerm (k : ℕ) : ℚ :=
  (Polynomial.eval (1 / 2) (ascPochhammer ℚ k)) ^ 3 * Polynomial.eval (1 / 4) (ascPochhammer ℚ k) /
      ((Nat.factorial k : ℚ) ^ 4 * (4 : ℚ) ^ k)

lemma aTerm_step (k : ℕ) : aTerm (k+1) * v (1:ℚ) 0 (-1) k = aTerm k * u (1:ℚ) 0 (-1) k := by
  unfold aTerm u
  rw [vbase, ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (4:ℚ)]
  have h1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 : (k:ℚ)+1 ≠ 0 := by positivity
  have h3 : (4:ℚ)^k ≠ 0 := by positivity
  field_simp
  ring

lemma aTerm_H (k : ℕ) : aTerm k * H (1:ℚ) 0 (-1) k = U (1:ℚ) 0 (-1) k := by
  induction k with
  | zero => simp [aTerm, H, U]
  | succ k ih =>
    rw [H_succ, U_succ]
    linear_combination H (1:ℚ) 0 (-1) k * aTerm_step k + u (1:ℚ) 0 (-1) k * ih

lemma source_eq (k : ℕ) : OMA.S_arxiv_2111_07595.truncatedSum (k+1) * H (1:ℚ) 0 (-1) k = N (1:ℚ) 0 (-1) k := by
  induction k with
  | zero => norm_num [OMA.S_arxiv_2111_07595.truncatedSum, Finset.sum_range_succ, H, N]
  | succ k ih =>
    rw [H_succ, N]
    have ha : OMA.S_arxiv_2111_07595.truncatedSum (k+1+1) = OMA.S_arxiv_2111_07595.truncatedSum (k+1) + (1+6*((k:ℚ)+1))*aTerm (k+1) := by
      unfold OMA.S_arxiv_2111_07595.truncatedSum
      rw [sum_range_succ]
      unfold aTerm
      push_cast
      ring
    rw [ha]
    have ht := aTerm_H (k+1)
    rw [H_succ] at ht
    linear_combination v (1:ℚ) 0 (-1) k * ih + (1+6*((k:ℚ)+1))*ht

lemma finish (p : ℕ) (q : ℚ) (A B : ℤ) (hp : Nat.Prime p) (hne : B ≠ 0)
    (hq : q * (B:ℚ) = (A:ℚ)) (hA : (A:ZMod (p^4)) = 0) (hB : IsUnit (B:ZMod (p^4))) :
    (p:ℤ)^4 ∣ q.num ∧ Nat.Coprime q.den p := by
  have hq' : q = Rat.divInt A B := by rw [← Rat.intCast_div_eq_divInt, eq_div_iff (by exact_mod_cast hne)]; exact hq
  have hd := Rat.den_dvd A B
  rw [← hq'] at hd
  have hdu : IsUnit (q.den : ZMod (p^4)) := by
    apply isUnit_of_dvd_unit _ hB
    obtain ⟨c,hc⟩ := hd
    refine ⟨(c : ZMod (p^4)), ?_⟩
    simpa only [map_mul, map_natCast, Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod (p^4))) hc
  refine ⟨?_, (hp.coprime_iff_not_dvd.mpr ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4)).mp hdu)).symm⟩
  have hd0 : (q.den:ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he := (Rat.divInt_eq_divInt_iff hd0 hne).mp (q.num_divInt_den.trans hq')
  have hz := congrArg (Int.castRingHom (ZMod (p^4))) he
  simp only [map_mul, Int.coe_castRingHom, hA, zero_mul] at hz
  have hnum : (q.num : ZMod (p^4)) = 0 := hB.mul_right_cancel (hz.trans (zero_mul _).symm)
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd q.num (p^4)).mp hnum

end OMA.A2111

open OMA.A2111

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07595.main := by
  intro p hp hm
  have hr : p = 4*(p/4)+3 := by change p % 4 = 3 at hm; omega
  let k := p-1
  have hk : k+1 = p := by dsimp [k]; omega
  let M := ZMod (p^4)
  let A : ℤ := N 1 0 (-1) k
  let B : ℤ := H 1 0 (-1) k
  have hA (T : Type) [CommRing T] : (A:T) = N 1 0 (-1) k := by
    change (Int.castRingHom T) (N 1 0 (-1) k) = _
    rw [map_N,map_one,map_zero,map_neg,map_one]
  have hB (T : Type) [CommRing T] : (B:T) = H 1 0 (-1) k := by
    change (Int.castRingHom T) (H 1 0 (-1) k) = _
    rw [map_H,map_one,map_zero,map_neg,map_one]
  have hbpos : (0:ℚ) < H 1 0 (-1) k := by
    apply prod_pos
    intro i _
    rw [vbase]
    positivity
  apply finish p (OMA.S_arxiv_2111_07595.truncatedSum p) A B hp
  · intro h
    have hh := hB ℚ
    rw [h, Int.cast_zero] at hh
    exact (ne_of_gt hbpos) hh.symm
  · rw [hA ℚ,hB ℚ,← hk]
    exact source_eq k
  · rw [hA M]
    exact mod_zero p (p/4) hp hr
  · rw [hB M]
    exact Hunit p k hp (by omega) (by dsimp [k]; omega)