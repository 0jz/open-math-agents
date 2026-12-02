import OMAReductions.R_oeis_a088677_R1

/-!
# All-odd collisions of two sixth-power sums

Write h=c-a and k=b-d. When h/k is a rational fifth power, a centered
expansion bounds both starting points in terms of the gaps alone.
Twelve modular residue tables eliminate (h,k)=(64,2) over the full range.
For other ratios, the signed gaps must have the same dyadic valuation and
a pair of unit bases can be constrained modulo 243.
-/

namespace A088677Arch

/-- When the two gap sizes are in the ratio (q/p)^5, a collision bounds
the smaller doubled midpoint. In particular each fixed such gap pair
requires only a finite search. -/
theorem fifth_ratio_bounds (a d h k p q : ℤ)
    (ha : 0 < a) (hd : 0 < d) (hk : 0 < k) (hkh : k < h)
    (hp : 0 < p) (hpq : p < q) (hr : p^5*h = q^5*k)
    (he : a^6 + (d+k)^6 = (a+h)^6 + d^6) :
    2*a+h < q*h^2 ∧ q*(2*a+h) < p*(2*d+k) ∧ p*(2*d+k) < 2*q*(a+h) := by
  let F := fun x g : ℤ => 3*x^5 + 10*x^3*g^2 + 3*x*g^4
  let x := 2*a+h
  let y := 2*d+k
  have hh : 0 < h := lt_trans hk hkh
  have hq : 0 < q := lt_trans hp hpq
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by dsimp [y]; omega
  have he0 : h*F x h = k*F y k := by
    dsimp [F,x,y]
    linear_combination -16 * he
  have hc : k*(q^5*F x h) = k*(p^5*F y k) := by
    linear_combination p^5 * he0 - (F x h) * hr
  have hcancel := mul_left_cancel₀ hk.ne' hc
  have hscale (s u v : ℤ) : F (s*u) (s*v) = s^5*F u v := by dsimp [F]; ring
  have heq : F (q*x) (q*h) = F (p*y) (p*k) := by simpa only [hscale] using hcancel
  let X := q*x
  let Y := p*y
  let H := q*h
  let K := p*k
  change F X H = F Y K at heq
  have hX : 0 < X := mul_pos hq hx
  have hY : 0 < Y := mul_pos hp hy
  have hK : 0 < K := mul_pos hp hk
  have hH : 0 < H := mul_pos hq hh
  have hKH : K < H := by
    dsimp [K,H]
    exact lt_trans (mul_lt_mul_of_pos_left hkh hp) (mul_lt_mul_of_pos_right hpq hh)
  have hXY : X < Y := by
    by_contra! hYX
    have ltG : F Y K < F Y H := by
      dsimp [F]
      have h2 : K^2 < H^2 := by gcongr
      have h4 : K^4 ≤ H^4 := by gcongr
      nlinarith only [mul_pos (show 0 < Y^3 by positivity) (sub_pos.mpr h2),
        mul_nonneg hY.le (sub_nonneg.mpr h4)]
    have leX : F Y H ≤ F X H := by dsimp [F]; gcongr
    exact (lt_of_lt_of_le ltG leX).ne heq.symm
  have hbase : 3*Y^5 ≤ F Y K := by
    dsimp [F]
    linarith only [show 0 ≤ 10*Y^3*K^2 by positivity, show 0 ≤ 3*Y*K^4 by positivity]
  have hupper : Y < X+H := by
    by_contra! hlarge
    have hm : 3*(X+H)^5 ≤ 3*Y^5 := by gcongr
    have ht : F X H < 3*(X+H)^5 := by
      dsimp [F]
      nlinarith only [show 0 < X^4*H by positivity, show 0 < X^3*H^2 by positivity,
        show 0 < X^2*H^3 by positivity, show 0 < X*H^4 by positivity, show 0 < H^5 by positivity]
    exact (lt_of_lt_of_le ht (le_trans hm hbase)).ne heq
  have hsmall : X < H^2 := by
    by_contra! hb
    have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ X^3 by positivity)
    have h2 : H^4 ≤ X^2 := by
      rw [show H^4 = (H^2)^2 by ring]
      gcongr
    have h3 := mul_le_mul_of_nonneg_left h2 hX.le
    have h4 : F X H < 3*(X+1)^5 := by
      dsimp [F]
      nlinarith only [h1,h3,hX, sq_nonneg X, show 0 ≤ X^3 by positivity,
        show 0 ≤ X^4 by positivity]
    have h5 : 3*(X+1)^5 ≤ 3*Y^5 := by
      have : X+1 ≤ Y := by omega
      gcongr
    exact (lt_of_lt_of_le h4 (le_trans h5 hbase)).ne heq
  change q*(2*a+h) < (q*h)^2 at hsmall
  refine ⟨?_, hXY, ?_⟩
  · by_contra! h
    nlinarith only [hsmall, mul_nonneg hq.le (sub_nonneg.mpr h)]
  · change p*(2*d+k) < q*(2*a+h)+q*h at hupper
    linarith only [hupper, show q*(2*a+h)+q*h = 2*q*(a+h) by ring]

end A088677Arch

namespace A088677AllOdd

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- With the two gaps fixed, the shorter-gap difference lies in a short
list of residues for each modulus. The tables are verified on all residues,
and every admissible starting point fails at least one modulus. -/
theorem bounded_fixed_gaps {a d : ℕ} (ha : Odd a) (hbound : a < 4096) :
    a^6+(d+2)^6 ≠ (a+64)^6+d^6 := by
  let inc (n h : ℕ) := (n+h)^6-n^6
  let masks : List (ℕ × ℕ) := [
    (59, 0x6faf8d492b1f5f7), (17, 0x77b9), (101, 0x1fbb8d235f489e44beb12c777f),
    (83, 0x4922fc52fffff4a3f4493), (71, 0x59bb2acf7ef354dd9b), (79, 0x7ba556de13c87b6aa5df),
    (103, 0x4f9da7599fe17e87f99ae5b9f3), (107, 0x38f6d7baa0bae675d055deb6f1d), (23, 0x5fa5fb),
    (97, 0x398735b37fdb6ffb36b38671), (29, 0x1cdedecf), (73, 0x1ebc3d66b7b59af0f5f)]
  have split (n h : ℕ) : (n+h)^6 = n^6+inc n h := by
    have hle : n^6 ≤ (n+h)^6 := Nat.pow_le_pow_left (Nat.le_add_right n h) 6
    dsimp [inc]
    omega
  have periodic (n h m : ℕ) : inc (n%m) h ≡ inc n h [MOD m] := by
    have hmod := Nat.mod_modEq n m
    have hs := (hmod.add_right h).pow 6
    rw [split (n%m) h, split n h] at hs
    exact (hmod.pow 6).add_left_cancel hs
  have valid : masks.all (fun f => decide (0 < f.1) &&
      (List.range f.1).all (fun j => f.2.testBit (inc j 2 % f.1))) = true := by
    decide
  have covered : (List.range 2048).all (fun k => masks.any
      (fun f => !f.2.testBit (inc (2*k+1) 64 % f.1))) = true := by
    decide
  obtain ⟨k, hk⟩ := ha
  have hindex : k ∈ List.range 2048 := List.mem_range.mpr (by omega)
  have hb := List.all_eq_true.mp covered k hindex
  obtain ⟨f, hf, hbad⟩ := List.any_eq_true.mp hb
  have hcert := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid f hf)
  have hm : 0 < f.1 := of_decide_eq_true hcert.1
  have hgood := List.all_eq_true.mp hcert.2 (d%f.1) (List.mem_range.mpr (Nat.mod_lt d hm))
  intro he
  rw [split d 2, split a 64] at he
  have hinc : inc a 64 = inc d 2 := by omega
  have hr := periodic d 2 f.1
  change inc (d%f.1) 2 % f.1 = inc d 2 % f.1 at hr
  rw [hr, ← hinc, hk] at hgood
  simp [hgood] at hbad

end A088677AllOdd

namespace A088677AllOdd

/-- At an odd base a shift divisible by four contributes precisely one
additional factor of two on taking sixth powers. -/
private theorem sixth_gap_factor {x y : ℤ} (hx : Odd x) (h4 : 4 ∣ y-x) :
    ∃ u : ℤ, Odd u ∧ y^6-x^6 = 2*((y-x)*u) := by
  obtain ⟨j, hj⟩ := h4
  have hy : y = x+4*j := by omega
  have hxo := Int.odd_iff.mp hx
  have hyo : Odd y := Int.odd_iff.mpr (by omega)
  have hmid : Odd (x+2*j) := Int.odd_iff.mpr (by omega)
  have hfac : Odd (y^4+y^2*x^2+x^4) :=
    (hyo.pow.add_odd (hyo.pow.mul hx.pow)).add_odd hx.pow
  refine ⟨(x+2*j)*(y^4+y^2*x^2+x^4), hmid.mul hfac, ?_⟩
  rw [hy]
  ring

private theorem balanced_odd_cofactors {a c d b : ℤ} (ha : Odd a) (hd : Odd d)
    (hl : 4 ∣ c-a) (hr : 4 ∣ b-d) (he : a^6+b^6=c^6+d^6) :
    ∃ u v : ℤ, Odd u ∧ Odd v ∧ (c-a)*u = (b-d)*v := by
  obtain ⟨u, hu, hf⟩ := sixth_gap_factor ha hl
  obtain ⟨v, hv, hg⟩ := sixth_gap_factor hd hr
  refine ⟨u, v, hu, hv, mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) ?_⟩
  rw [← hf, ← hg]
  linear_combination -he

/-- A collision at two odd bases with shifts divisible by four forces the
same powers of two to divide the two shifts. Applies to signed bases as well. -/
theorem balanced_dyadic_gaps {a c d b : ℤ} (ha : Odd a) (hd : Odd d)
    (hl : 4 ∣ c-a) (hr : 4 ∣ b-d) (he : a^6+b^6=c^6+d^6) (r : ℕ) :
    (2:ℤ)^r ∣ c-a ↔ (2:ℤ)^r ∣ b-d := by
  obtain ⟨u, v, hu, hv, h⟩ := balanced_odd_cofactors ha hd hl hr he
  have hcu := (Int.isCoprime_two_left.mpr hu).pow_left (m := r)
  have hcv := (Int.isCoprime_two_left.mpr hv).pow_left (m := r)
  constructor
  · intro hl'
    apply hcv.dvd_of_dvd_mul_right
    rw [← h]
    exact dvd_mul_of_dvd_left hl' _
  · intro hr'
    apply hcu.dvd_of_dvd_mul_right
    rw [h]
    exact dvd_mul_of_dvd_left hr' _

/-- If an integral ratio of the gaps exists and the denominator is a
nonzero multiple of four, the ratio must be odd. -/
theorem integral_gap_ratio_odd {a c d b q : ℤ} (ha : Odd a) (hd : Odd d)
    (hbd : b ≠ d) (hr : 4 ∣ b-d) (hq : c-a=q*(b-d))
    (he : a^6+b^6=c^6+d^6) : Odd q := by
  have hl : 4 ∣ c-a := hq ▸ dvd_mul_of_dvd_right hr q
  obtain ⟨u, v, _, hv, h⟩ := balanced_odd_cofactors ha hd hl hr he
  rw [hq] at h
  have hz : q*u=v := mul_left_cancel₀ (sub_ne_zero.mpr hbd)
    (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h)
  exact (Int.odd_mul.mp (hz ▸ hv)).1

private theorem choose_signed_base {x y : ℤ} (hx : Odd x) (hy : Odd y) :
    ∃ X : ℤ, Odd X ∧ 4 ∣ y-X ∧ X^6=x^6 ∧
      (if 4 ∣ y-x then y-x else y+x) = y-X := by
  by_cases h : 4 ∣ y-x
  · exact ⟨x, hx, h, rfl, if_pos h⟩
  · refine ⟨-x, by simpa using hx, ?_, by ring, by simp [h]⟩
    have hx' := Int.odd_iff.mp hx
    have hy' := Int.odd_iff.mp hy
    omega

/-- Choose the unique sum or difference divisible by four in each pair.
The two selected signed gaps have identical divisibility by every power of two. -/
theorem signed_gap_profile {a c d b : ℤ} (ha : Odd a) (hc : Odd c) (hd : Odd d)
    (hb : Odd b) (he : a^6+b^6=c^6+d^6) (r : ℕ) :
    ((2:ℤ)^r ∣ (if 4 ∣ c-a then c-a else c+a)) ↔
      ((2:ℤ)^r ∣ (if 4 ∣ b-d then b-d else b+d)) := by
  obtain ⟨A, hA, hl, hA6, hL⟩ := choose_signed_base ha hc
  obtain ⟨D, hD, hr, hD6, hR⟩ := choose_signed_base hd hb
  rw [hL, hR]
  apply balanced_dyadic_gaps hA hD hl hr _ r
  simpa only [hA6, hD6] using he

end A088677AllOdd

namespace A088677Three

private lemma sixth_mod_three (n : ℕ) : n^6 % 3 = if 3 ∣ n then 0 else 1 := by
  rw [Nat.pow_mod]
  simp only [Nat.dvd_iff_mod_eq_zero]
  have hn := Nat.mod_lt n (by decide : 0 < 3)
  generalize n % 3 = r at *
  interval_cases r <;> decide

/-- The numbers of bases divisible by three in the two representations agree. -/
theorem equal_three_counts {a b c d : ℕ} (he : a^6+b^6 = c^6+d^6) :
    (if 3 ∣ a then 1 else 0 : ℕ) + (if 3 ∣ b then 1 else 0) =
    (if 3 ∣ c then 1 else 0 : ℕ) + (if 3 ∣ d then 1 else 0) := by
  have h := congrArg (· % 3) he
  change (a^6+b^6) % 3 = (c^6+d^6) % 3 at h
  rw [Nat.add_mod, Nat.add_mod (c^6), sixth_mod_three, sixth_mod_three,
    sixth_mod_three, sixth_mod_three] at h
  split_ifs at * <;> omega

/-- For units agreeing modulo three, the exponent six contributes exactly
one extra factor of three to every difference. -/
theorem lift_sixth_three (x y : ℤ) (k : ℕ) (hxy : 3 ∣ x-y) (hu : ¬3 ∣ x) :
    (3 : ℤ)^(k+1) ∣ x^6-y^6 ↔ (3 : ℤ)^k ∣ x-y := by
  have h6 : emultiplicity (3 : ℕ) 6 = (1 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (k := 1) (by decide) (by decide)
  have h := Int.emultiplicity_pow_sub_pow (p := 3) (by decide) (by decide) hxy hu 6
  change emultiplicity (3 : ℤ) (x^6-y^6) =
    emultiplicity (3 : ℤ) (x-y) + emultiplicity (3 : ℕ) 6 at h
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, h, h6, Nat.cast_add,
    Nat.cast_one]
  exact ENat.add_le_add_iff_right (by simp)

/-- Two pairs of units aligned modulo three must have gaps with the same
three-adic divisibility at every exponent. Individual signs may be changed
before applying the lemma, since the sixth power is even. -/
theorem unit_gap_profile {u w v z : ℤ} (hu : ¬3 ∣ u) (hz : ¬3 ∣ z)
    (huw : 3 ∣ u-w) (hzv : 3 ∣ z-v) (he : u^6+v^6 = w^6+z^6) (r : ℕ) :
    (3 : ℤ)^r ∣ u-w ↔ (3 : ℤ)^r ∣ z-v := by
  rw [← lift_sixth_three u w r huw hu, ← lift_sixth_three z v r hzv hz]
  rw [show u^6-w^6 = z^6-v^6 by linarith]

/-- Once the sign is fixed modulo three, every common power of three in the
two complementary bases lifts the same sign to the stated modulus. -/
theorem fixed_three_sign {u w v z : ℤ} (hu : ¬3 ∣ u) (hw : ¬3 ∣ w)
    (he : u^6+v^6 = w^6+z^6) :
    (∀ t : ℕ, 1 ≤ t → (3 : ℤ)^t ∣ v → (3 : ℤ)^t ∣ z → (3 : ℤ)^(6*t-1) ∣ u-w) ∨
    (∀ t : ℕ, 1 ≤ t → (3 : ℤ)^t ∣ v → (3 : ℤ)^t ∣ z → (3 : ℤ)^(6*t-1) ∣ u+w) := by
  have hl (t : ℕ) (hv : (3 : ℤ)^t ∣ v) (hz : (3 : ℤ)^t ∣ z) :
      (3 : ℤ)^(6*t) ∣ u^6-w^6 := by
    rw [show u^6-w^6 = z^6-v^6 by linarith, Nat.mul_comm 6 t, pow_mul]
    exact dvd_sub (pow_dvd_pow_of_dvd hz 6) (pow_dvd_pow_of_dvd hv 6)
  by_cases hg : 3 ∣ u-w
  · left
    intro t ht hv hz
    apply (lift_sixth_three u w _ hg hu).mp
    simpa only [show 6*t-1+1 = 6*t by omega] using hl t hv hz
  · right
    have hg' : 3 ∣ u - (-w) := by
      have ru : u % 3 = 1 ∨ u % 3 = 2 := by omega
      have rw' : w % 3 = 1 ∨ w % 3 = 2 := by omega
      rcases ru with ru | ru <;> rcases rw' with rw' | rw' <;> omega
    intro t ht hv hz
    rw [← sub_neg_eq_add]
    apply (lift_sixth_three u (-w) _ hg' hu).mp
    simpa only [show 6*t-1+1 = 6*t by omega, show (-w)^6 = w^6 by ring] using hl t hv hz

private lemma orient_unit (x y : ℕ)
    (hone : (if 3 ∣ x then 1 else 0 : ℕ) + (if 3 ∣ y then 1 else 0) = 1) :
    let u := if 3 ∣ x then y else x
    let v := if 3 ∣ x then x else y
    ¬3 ∣ u ∧ 3 ∣ v ∧ u^6+v^6 = x^6+y^6 := by
  by_cases hx : 3 ∣ x <;> by_cases hy : 3 ∣ y <;> simp_all [Nat.add_comm]

/-- In a primitive collision, both representations contain the same number
of multiples of three. If either left base is a multiple of three, the
two complementary units agree up to sign modulo 243. -/
theorem ternary_filter {a b c d : ℕ} (hg : Nat.gcd (Nat.gcd a c) (Nat.gcd d b) = 1)
    (he : a^6+b^6 = c^6+d^6) :
    ((if 3 ∣ a then 1 else 0 : ℕ) + (if 3 ∣ b then 1 else 0) =
     (if 3 ∣ c then 1 else 0 : ℕ) + (if 3 ∣ d then 1 else 0)) ∧
    ((3 ∣ a ∨ 3 ∣ b) →
      let u := if 3 ∣ a then b else a
      let w := if 3 ∣ c then d else c
      u ≡ w [MOD 243] ∨ 243 ∣ u+w) := by
  have hcount := equal_three_counts he
  refine ⟨hcount, ?_⟩
  intro hor
  have hn : ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c ∧ 3 ∣ d) := by
    rintro ⟨ha, hb, hc, hd⟩
    have hh := Nat.dvd_gcd (Nat.dvd_gcd ha hc) (Nat.dvd_gcd hd hb)
    rw [hg] at hh
    omega
  have hleft : (if 3 ∣ a then 1 else 0 : ℕ) + (if 3 ∣ b then 1 else 0) = 1 := by
    by_cases ha : 3 ∣ a <;> by_cases hb : 3 ∣ b <;>
      by_cases hc : 3 ∣ c <;> by_cases hd : 3 ∣ d <;> simp_all
  let u := if 3 ∣ a then b else a
  let v := if 3 ∣ a then a else b
  let w := if 3 ∣ c then d else c
  let z := if 3 ∣ c then c else d
  obtain ⟨hu,hv,hp⟩ : ¬3 ∣ u ∧ 3 ∣ v ∧ u^6+v^6 = a^6+b^6 := orient_unit a b hleft
  obtain ⟨hw,hz,hq⟩ : ¬3 ∣ w ∧ 3 ∣ z ∧ w^6+z^6 = c^6+d^6 :=
    orient_unit c d (hcount.symm.trans hleft)
  have hi : (u : ℤ)^6+(v : ℤ)^6 = (w : ℤ)^6+(z : ℤ)^6 := by
    exact_mod_cast hp.trans (he.trans hq.symm)
  have hvi : (3 : ℤ)^1 ∣ (v : ℤ) := by exact_mod_cast (show 3^1 ∣ v by simpa using hv)
  have hzi : (3 : ℤ)^1 ∣ (z : ℤ) := by exact_mod_cast (show 3^1 ∣ z by simpa using hz)
  rcases fixed_three_sign (by exact_mod_cast hu) (by exact_mod_cast hw) hi with hs | hs
  · left
    exact (Nat.modEq_of_dvd (n := 243) (a := w) (b := u) (hs 1 (by decide) hvi hzi)).symm
  · right
    have hh : (243 : ℤ) ∣ (u : ℤ) + (w : ℤ) := hs 1 (by decide) hvi hzi
    exact_mod_cast hh

end A088677Three

namespace OMA.R_oeis_a088677_R1_H1_R1

theorem fifth_ratio_bounds_nat (a d h k p q : ℕ)
    (ha : 0 < a) (hd : 0 < d) (hk : 0 < k) (hkh : k < h)
    (hp : 0 < p) (hpq : p < q) (hr : p^5*h = q^5*k)
    (he : a^6+(d+k)^6 = (a+h)^6+d^6) :
    2*a+h < q*h^2 ∧ q*(2*a+h) < p*(2*d+k) ∧ p*(2*d+k) < 2*q*(a+h) := by
  have hZ := A088677Arch.fifth_ratio_bounds a d h k p q
    (by exact_mod_cast ha) (by exact_mod_cast hd) (by exact_mod_cast hk)
    (by exact_mod_cast hkh) (by exact_mod_cast hp) (by exact_mod_cast hpq)
    (by exact_mod_cast hr) (by exact_mod_cast he)
  exact_mod_cast hZ

/-- The gaps 64 and 2 are excluded at every positive starting point with odd a. -/
theorem fixed_gaps_64_2 {a d : ℕ} (ha : 0 < a) (hao : Odd a) (hd : 0 < d) :
    a^6+(d+2)^6 ≠ (a+64)^6+d^6 := by
  intro he
  have hb := (fifth_ratio_bounds_nat a d 64 2 1 2 ha hd (by decide) (by decide)
    (by decide) (by decide) (by decide) he).1
  norm_num at hb
  exact A088677AllOdd.bounded_fixed_gaps hao (by omega) he

/-- For each fixed pair of gaps in a rational fifth-power ratio both midpoints
are bounded. The gap pair (64,2) has been excluded for all positive bases. -/
def H1 : Prop :=
  ∀ a d h k : ℕ, 0 < a → a+h < d → 0 < k → k+2 ≤ h →
    Nat.gcd (Nat.gcd a (a+h)) (Nat.gcd d (d+k)) = 1 →
    Odd a → Odd (a+h) → Odd d → Odd (d+k) →
    ∀ p q : ℕ, 0 < p → p < q → Nat.Coprime p q → p^5*h = q^5*k →
    2*a+h < q*h^2 → q*(2*a+h) < p*(2*d+k) → p*(2*d+k) < 2*q*(a+h) →
    ¬ (h=64 ∧ k=2) → a^6+(d+k)^6 ≠ (a+h)^6+d^6

/-- For other gap ratios impose the exact signed-gap profile at two
and the necessary conditions at three. -/
def H2 : Prop :=
  ∀ a d h k : ℕ, 0 < a → a+h < d → 0 < k → k+2 ≤ h →
    Nat.gcd (Nat.gcd a (a+h)) (Nat.gcd d (d+k)) = 1 →
    Odd a → Odd (a+h) → Odd d → Odd (d+k) →
    (∀ p q : ℕ, 0 < p → p < q → Nat.Coprime p q → p^5*h ≠ q^5*k) →
    (∀ r : ℕ, (2:ℤ)^r ∣ (if 4 ∣ (h:ℤ) then (h:ℤ) else 2*(a:ℤ)+h) ↔
      (2:ℤ)^r ∣ (if 4 ∣ (k:ℤ) then (k:ℤ) else 2*(d:ℤ)+k)) →
    ((if 3 ∣ a then 1 else 0 : ℕ) + (if 3 ∣ d+k then 1 else 0) =
      (if 3 ∣ a+h then 1 else 0 : ℕ) + (if 3 ∣ d then 1 else 0)) →
    ((3 ∣ a ∨ 3 ∣ d+k) →
      let u := if 3 ∣ a then d+k else a
      let w := if 3 ∣ a+h then d else a+h
      u ≡ w [MOD 243] ∨ 243 ∣ u+w) →
    a^6+(d+k)^6 ≠ (a+h)^6+d^6

theorem main : H1 → H2 → OMA.R_oeis_a088677_R1.H1 := by
  intro hpow hother a c d b ha hac hcd hdb hg hgap hao hco hdo hbo he
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hac.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdb.le
  have hk : 0 < k := by omega
  have hd : 0 < d := by omega
  have hh : k+2 ≤ h := by omega
  have oa := Nat.odd_iff.mpr hao
  have oc := Nat.odd_iff.mpr hco
  have od := Nat.odd_iff.mpr hdo
  have ob := Nat.odd_iff.mpr hbo
  by_cases hr : ∃ p q : ℕ, 0 < p ∧ p < q ∧ Nat.Coprime p q ∧ p^5*h = q^5*k
  · obtain ⟨p,q,hp,hpq,hcop,hr⟩ := hr
    obtain ⟨hb,hl,hu⟩ := fifth_ratio_bounds_nat a d h k p q ha hd hk (by omega) hp hpq hr he
    have hne : ¬ (h=64 ∧ k=2) := by
      rintro ⟨rfl,rfl⟩
      exact fixed_gaps_64_2 ha oa hd he
    exact hpow a d h k ha hcd hk hh hg oa oc od ob p q hp hpq hcop hr hb hl hu hne he
  · have signed (r : ℕ) :
        (2:ℤ)^r ∣ (if 4 ∣ (h:ℤ) then (h:ℤ) else 2*(a:ℤ)+h) ↔
        (2:ℤ)^r ∣ (if 4 ∣ (k:ℤ) then (k:ℤ) else 2*(d:ℤ)+k) := by
      have s := A088677AllOdd.signed_gap_profile
        (a := (a:ℤ)) (c := (a:ℤ)+h) (d := (d:ℤ)) (b := (d:ℤ)+k)
        (by exact_mod_cast oa) (by exact_mod_cast oc) (by exact_mod_cast od)
        (by exact_mod_cast ob) (by exact_mod_cast he) r
      simpa only [add_sub_cancel_left, show (a:ℤ)+h+a = 2*a+h by ring,
        show (d:ℤ)+k+d = 2*d+k by ring] using s
    obtain ⟨count, units⟩ := A088677Three.ternary_filter hg he
    exact hother a d h k ha hcd hk hh hg oa oc od ob
      (fun p q hp hpq hcop eq => hr ⟨p,q,hp,hpq,hcop,eq⟩) signed count units he

end OMA.R_oeis_a088677_R1_H1_R1
