import OMAStatements.S_arxiv_2003_05205
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace TA
open Polynomial HahnSeries LaurentSeries RatFunc
variable {k : Type} [Field k]

abbrev B (i : ℤ) (x : LaurentSeries k) : Prop := (i : WithTop ℤ) ≤ x.orderTop
lemma biff (i : ℤ) (x : LaurentSeries k) : B i x ↔ ∀ j : ℤ, j < i → x.coeff j = 0 := by
  constructor
  · intro h j hj
    exact coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hj) h)
  · intro h
    by_cases hx : x = 0
    · simp [hx, B]
    · rw [B, ← order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]
      by_contra! hh
      exact (leadingCoeff_ne_zero.mpr hx) (by rw [leadingCoeff_eq]; exact h _ hh)
lemma ba {i : ℤ} {x y : LaurentSeries k} (hx : B i x) (hy : B i y) : B i (x+y) := by
  rw [biff] at *
  intro j hj
  simp [hx j hj, hy j hj]
lemma bm {i j : ℤ} {x y : LaurentSeries k} (hx : B i x) (hy : B j y) : B (i+j) (x*y) := by
  exact (WithTop.coe_add i j).ge.trans ((add_le_add hx hy).trans (orderTop_mul x y).ge)
lemma bw {i j : ℤ} {x : LaurentSeries k} (h : i ≤ j) (hx : B j x) : B i x :=
  (WithTop.coe_le_coe.mpr h).trans hx
lemma bp {i : ℤ} {x : LaurentSeries k} (hx : B i x) (n : ℕ) : B (n*i) (x^n) := by
  induction n with
  | zero => simp [B]
  | succ n ih =>
    convert bm ih hx using 1
    · push_cast; ring
    · exact pow_succ x n
noncomputable abbrev t (k : Type) [Field k] : LaurentSeries k := HahnSeries.single 1 1
lemma bt : B 1 (t k) := by rw [B, t, orderTop_single one_ne_zero]
lemma bi (x : LaurentSeries k) (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h := orderTop_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, ← order_eq_orderTop_of_ne_zero hx, ← order_eq_orderTop_of_ne_zero (inv_ne_zero hx)] at h
  have h' : (0 : WithTop ℤ) = ↑(x.order + x⁻¹.order) := by simpa using h
  have hh : (0 : ℤ) = x.order + x⁻¹.order := WithTop.coe_eq_coe.mp h'
  omega
lemma b_ord (x : LaurentSeries k) : B x.order x := by
  by_cases hx : x = 0
  · simp [B, hx]
  · rw [B, ← order_eq_orderTop_of_ne_zero hx]
lemma twozero [CharP k 2] : (2 : LaurentSeries k) = 0 := by
  have h : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hh := congrArg (algebraMap k (LaurentSeries k)) h
  rw [map_ofNat, map_zero] at hh
  exact hh
lemma step [CharP k 2] (binary : ∀ b : k, b = 0 ∨ b = 1) (x : LaurentSeries k) (i : ℤ) (hx : B i x) :
    B (i+1) x ∨ B (i+1) (x + HahnSeries.single i (1:k)) := by
  rcases binary (x.coeff i) with h|h
  · left; rw [biff]; intro j hj
    by_cases e : j = i
    · simpa [e] using h
    · exact (biff _ _).mp hx j (by omega)
  · right; rw [biff]; intro j hj
    by_cases e : j = i
    · subst j
      have ht : (2 : k) = 0 := CharP.cast_eq_zero k 2
      simpa [h, one_add_one_eq_two] using ht
    · simp [HahnSeries.coeff_single_of_ne e, (biff _ _).mp hx j (by omega)]

def cubA {R : Type} [CommRing R] (t x : R) : R := t*x^3 + x^2 + (t+1)*x + t
def cubB {R : Type} [CommRing R] (t x : R) : R := t*x^3 + (t+1)*x^2 + x + t
def test {R : Type} [CommRing R] (t x : R) : R := (x^2+x)^3 * cubA t x * cubB t x

-- The test polynomial vanishes to order at least eight in the zero residue disk.
lemma loc [CharP k 2] (binary : ∀ b : k, b = 0 ∨ b = 1) (x : LaurentSeries k) (hx : B 1 x) : B 8 (test (t k) x) := by
  have hA : cubA (t k) x = (x+t k) + x*(x+t k) + t k*x^3 := by unfold cubA; ring
  have hB : cubB (t k) x = (x+t k) + x^2 + t k*x^2 + t k*x^3 := by unfold cubB; ring
  have hq : B 2 (x^2) := by simpa using bp hx 2
  have h3 : B 3 (t k*x^2) := by simpa using bm bt hq
  have h4 : B 4 (t k*x^3) := by simpa using bm bt (bp hx 3)
  have h1 : B 1 (x+t k) := ba hx bt
  have h2 : B 2 (x*(x+t k)) := by simpa using bm hx h1
  rcases step binary x 1 hx with hz|hw
  · have hs : B 2 (x^2+x) := ba hq hz
    have hc := ba (ba h1 (bw (by decide : (1:ℤ) ≤ 2) h2)) (bw (by decide : (1:ℤ) ≤ 4) h4)
    have hd := ba (ba (ba h1 (bw (by decide : (1:ℤ) ≤ 2) hq)) (bw (by decide : (1:ℤ) ≤ 3) h3)) (bw (by decide : (1:ℤ) ≤ 4) h4)
    rw [test, hA, hB]
    simpa using bm (bm (bp hs 3) hc) hd
  · have hs : B 1 (x^2+x) := ba (bw (by decide : (1:ℤ) ≤ 2) hq) hx
    have h2' : B 3 (x*(x+t k)) := by simpa using bm hx hw
    have hc := ba (ba hw h2) (bw (by decide : (2:ℤ) ≤ 4) h4)
    have hd := ba (ba (ba hw hq) (bw (by decide : (2:ℤ) ≤ 3) h3)) (bw (by decide : (2:ℤ) ≤ 4) h4)
    rcases step binary _ 2 hw with h0|h1'
    · have hc' := ba (ba h0 h2') (bw (by decide : (3:ℤ) ≤ 4) h4)
      rw [test, hA, hB]
      simpa using bm (bm (bp hs 3) hc') hd
    · have hs2 : HahnSeries.single (2:ℤ) (1:k) = (t k)^2 := RatFunc.single_one_eq_pow 2
      rw [hs2] at h1'
      have he : cubB (t k) x = (x+t k+(t k)^2) + (x+t k)^2 + t k*x^2 + t k*x^3 := by
        rw [hB]
        linear_combination -((t k)^2 + x*t k) * (twozero (k := k))
      have hq' : B 3 ((x+t k)^2) := bw (by decide : (3:ℤ) ≤ (2:ℤ)*2) (bp hw 2)
      have hd' := ba (ba (ba h1' hq') h3) (bw (by decide : (3:ℤ) ≤ 4) h4)
      rw [test, hA, he]
      simpa using bm (bm (bp hs 3) hc) hd'

lemma test_trans [CharP k 2] (x : LaurentSeries k) : test (t k) (x+1) = test (t k) x := by
  have h1 : (x+1)^2+(x+1) = x^2+x := by linear_combination (x+1)*twozero (k := k)
  have h2 : cubA (t k) (x+1) = cubB (t k) x := by
    unfold cubA cubB
    linear_combination (1 + t k + x + 2*t k*x + t k*x^2)*twozero (k := k)
  have h3 : cubB (t k) (x+1) = cubA (t k) x := by
    unfold cubA cubB
    linear_combination (1 + t k + x + 2*t k*x + 2*t k*x^2)*twozero (k := k)
  simp only [test, h1, h2, h3]
  ring
lemma test_inv (x : LaurentSeries k) (hx : x ≠ 0) : test (t k) x = x^15 * test (t k) x⁻¹ := by
  unfold test cubA cubB
  field_simp
  ring

noncomputable def e (x : LaurentSeries k) : ℤ := min 0 x.order

lemma all_loc [CharP k 2] (binary : ∀ b : k, b = 0 ∨ b = 1) (x : LaurentSeries k) : B (8+15*e x) (test (t k) x) := by
  by_cases h : x.order < 0
  · have hx : x ≠ 0 := by intro hx; subst x; simp at h
    have hi : B 1 x⁻¹ := bw (by rw [bi x hx]; omega) (b_ord x⁻¹)
    rw [e, min_eq_right h.le, test_inv x hx]
    convert bm (bp (b_ord x) 15) (loc binary _ hi) using 1 <;> ring
  · have h0 := bw (le_of_not_gt h) (b_ord x)
    rw [e, min_eq_left (le_of_not_gt h), mul_zero, add_zero]
    rcases step binary x 0 h0 with hx|hx
    · exact loc binary x hx
    · rw [← test_trans x]
      apply loc binary
      simpa using hx

lemma polyCoeff (p : Polynomial k) (i : ℤ) :
    (algebraMap (Polynomial k) (LaurentSeries k) p).coeff i = if i < 0 then 0 else p.coeff i.natAbs := by
  change ((HahnSeries.ofPowerSeries ℤ k) (p : PowerSeries k)).coeff i = _
  rw [PowerSeries.coeff_coe, Polynomial.coeff_coe]
lemma bpoly (p : Polynomial k) : B 0 (algebraMap (Polynomial k) (LaurentSeries k) p) := by
  rw [biff]
  intro j hj
  rw [polyCoeff, if_pos hj]
lemma deg_lt (p : Polynomial k) (n : ℕ) (hp : p.natDegree ≤ n)
    (h : B ((n : ℤ)+1) (algebraMap (Polynomial k) (LaurentSeries k) p)) : p = 0 := by
  ext i
  simp only [Polynomial.coeff_zero]
  by_cases hi : i ≤ n
  · have hh : (i : ℤ) < (n : ℤ) + 1 := by omega
    simpa only [polyCoeff, Int.natCast_nonneg, not_lt.mpr, if_false, Int.natAbs_natCast] using (biff _ _).mp h i hh
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

noncomputable def ps (x : LaurentSeries k) : PowerSeries k := PowerSeries.mk fun n => x.coeff (n : ℤ)
lemma emb_ps (x : LaurentSeries k) (hx : B 0 x) : (ps x : LaurentSeries k) = x := by
  ext j
  rw [PowerSeries.coeff_coe]
  split_ifs with hj
  · exact ((biff _ _).mp hx _ hj).symm
  · simp only [ps, PowerSeries.coeff_mk]
    congr 1
    omega
lemma ps_one : ps (1 : LaurentSeries k) = 1 := by
  ext i
  simp [ps, PowerSeries.coeff_one]
noncomputable def sc (x : LaurentSeries k) : LaurentSeries k := if x.order < 0 then x⁻¹ else 1
lemma scB (x : LaurentSeries k) : B (-e x) (sc x) := by
  by_cases h : x.order < 0
  · have hx : x ≠ 0 := by intro hx; subst x; simp at h
    simpa [sc, e, h, min_eq_right h.le, bi x hx] using b_ord x⁻¹
  · simp [sc, e, h, min_eq_left (le_of_not_gt h), B]
lemma sc0 (x : LaurentSeries k) : B 0 (sc x) := bw (by simp [e]) (scB x)
lemma sc_mul0 (x : LaurentSeries k) : B 0 (sc x*x) := by
  by_cases h : x.order < 0
  · have hx : x ≠ 0 := by intro hx; subst x; simp at h
    simp [sc, h, inv_mul_cancel₀ hx, B]
  · simp only [sc, if_neg h, one_mul]
    exact bw (le_of_not_gt h) (b_ord x)
noncomputable def nf (x : LaurentSeries k) : Polynomial (PowerSeries k) :=
  Polynomial.C (ps (sc x)) * Polynomial.X - Polynomial.C (ps (sc x*x))
lemma nf_map (x : LaurentSeries k) : (nf x).map (HahnSeries.ofPowerSeries ℤ k) =
    Polynomial.C (sc x) * (Polynomial.X - Polynomial.C x) := by
  simp only [nf, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  change Polynomial.C (↑(ps (sc x)) : LaurentSeries k) * Polynomial.X - Polynomial.C (↑(ps (sc x*x)) : LaurentSeries k) = _
  rw [emb_ps _ (sc0 x), emb_ps _ (sc_mul0 x), mul_sub, ← Polynomial.C_mul]
lemma sc_residue (x : LaurentSeries k) : (nf x).map PowerSeries.constantCoeff ≠ 0 := by
  intro H
  by_cases h : x.order < 0
  · have hx : x ≠ 0 := by intro hx; subst x; simp at h
    have H0 := congrArg (fun P : Polynomial k => P.coeff 0) H
    simp [nf, sc, h, inv_mul_cancel₀ hx, ps_one] at H0
  · have H1 := congrArg (fun P : Polynomial k => P.coeff 1) H
    simp [nf, sc, h, ps_one] at H1
lemma prodB (s : Multiset (LaurentSeries k)) (w : LaurentSeries k → ℤ) (f : LaurentSeries k → LaurentSeries k)
    (h : ∀ x ∈ s, B (w x) (f x)) : B (s.map w).sum (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [B]
  | cons a s ih =>
    simpa using bm (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
lemma normalized (s : Multiset (LaurentSeries k)) :
    (s.map nf).prod.map (HahnSeries.ofPowerSeries ℤ k) =
    Polynomial.C (s.map sc).prod * (s.map fun x => Polynomial.X - Polynomial.C x).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, nf_map, ih, Polynomial.C_mul]
    ac_rfl
lemma nonzero_residue (s : Multiset (LaurentSeries k)) : (s.map nf).prod.map PowerSeries.constantCoeff ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul]
    exact mul_ne_zero (sc_residue x) ih

-- Normalizing the linear factors accounts for the orders of all the poles.
set_option maxHeartbeats 2000000 in
lemma lc_bound (P : Polynomial (LaurentSeries k)) (hP : P.Splits) (hi : ∀ i, B 0 (P.coeff i)) :
    B (-(P.roots.map e).sum) P.leadingCoeff := by
  classical
  let s := P.roots
  let N := (s.map nf).prod
  obtain ⟨i, hi'⟩ : ∃ i, (N.map PowerSeries.constantCoeff).coeff i ≠ 0 := by
    by_contra! H
    apply nonzero_residue s
    ext j
    simpa only [Polynomial.coeff_zero] using H j
  have hN : ((N.map (HahnSeries.ofPowerSeries ℤ k)).coeff i).orderTop = 0 := by
    rw [Polynomial.coeff_map]
    change ((↑(N.coeff i) : LaurentSeries k)).orderTop = 0
    apply le_antisymm
    · apply orderTop_le_of_coeff_ne_zero (g := (0:ℤ))
      simpa [PowerSeries.coeff_coe, Polynomial.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] using hi'
    · change B 0 (↑(N.coeff i) : LaurentSeries k)
      rw [biff]
      intro j hj
      simp [PowerSeries.coeff_coe, hj]
  have heq : Polynomial.C (s.map sc).prod * P = Polynomial.C P.leadingCoeff * N.map (HahnSeries.ofPowerSeries ℤ k) := by
    calc
      _ = Polynomial.C (s.map sc).prod * (Polynomial.C P.leadingCoeff * (s.map fun x => Polynomial.X - Polynomial.C x).prod) := congrArg (fun Q => Polynomial.C (s.map sc).prod * Q) hP.eq_prod_roots
      _ = _ := by rw [show N.map (HahnSeries.ofPowerSeries ℤ k) = _ from normalized s]; ac_rfl
  have heq' : (s.map sc).prod * P.coeff i = P.leadingCoeff * (N.map (HahnSeries.ofPowerSeries ℤ k)).coeff i := by
    simpa only [Polynomial.coeff_C_mul] using congrArg (fun Q : Polynomial (LaurentSeries k) => Q.coeff i) heq
  have hb := bm (prodB s (fun x => -e x) sc (fun x _ => scB x)) (hi i)
  rw [heq', B, orderTop_mul, hN, add_zero, add_zero] at hb
  have hm : ∀ s : Multiset (LaurentSeries k), (s.map fun x => -e x).sum = -(s.map e).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih => simp [ih, add_comm]
  rwa [hm] at hb

lemma resbound (F G : Polynomial (Polynomial k)) (m n r s : ℕ)
    (hf : ∀ i, (F.coeff i).natDegree ≤ r) (hg : ∀ i, (G.coeff i).natDegree ≤ s) :
    (F.resultant G m n).natDegree ≤ m*s+n*r := by
  classical
  let w : Fin (m+n) → ℕ := Fin.addCases (fun _ => s) (fun _ => r)
  have hw (i j : Fin (m+n)) : ((F.sylvester G m n) i j).natDegree ≤ w j := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [Polynomial.sylvester, Matrix.of_apply, w, Fin.addCases_left] using
        (show (if (i:ℕ) ∈ Set.Icc (j:ℕ) ((j:ℕ)+n) then G.coeff ((i:ℕ)-(j:ℕ)) else 0).natDegree ≤ s by split <;> simp [hg])
    · simpa only [Polynomial.sylvester, Matrix.of_apply, w, Fin.addCases_right] using
        (show (if (i:ℕ) ∈ Set.Icc (j:ℕ) ((j:ℕ)+m) then F.coeff ((i:ℕ)-(j:ℕ)) else 0).natDegree ≤ r by split <;> simp [hf])
  have hsum : ∑ j, w j = m*s+n*r := by rw [Fin.sum_univ_add]; simp [w]
  rw [← hsum, Polynomial.resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  apply (natDegree_smul_le ..).trans
  have aux (u : Finset (Fin (m+n))) : (∏ i ∈ u, (F.sylvester G m n) (σ i) i).natDegree ≤ ∑ i ∈ u, w i := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hw _ _) ih)
  exact aux Finset.univ

noncomputable def GA (k : Type) [Field k] : Polynomial (Polynomial k) := monomial 3 Polynomial.X + monomial 2 1 + monomial 1 (Polynomial.X+1) + monomial 0 Polynomial.X
noncomputable def GB (k : Type) [Field k] : Polynomial (Polynomial k) := monomial 3 Polynomial.X + monomial 2 (Polynomial.X+1) + monomial 1 1 + monomial 0 Polynomial.X
noncomputable def G (k : Type) [Field k] : Polynomial (Polynomial k) := (monomial 2 1 + monomial 1 1)^3 * GA k * GB k
lemma G_eq : G k = test (Polynomial.C (Polynomial.X : Polynomial k)) Polynomial.X := by
  simp only [G, GA, GB, test, cubA, cubB, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, pow_one, pow_zero, one_mul, mul_one, map_add]
  ring
lemma degG : (G k).natDegree ≤ 15 := by
  rw [G_eq]
  unfold test cubA cubB
  compute_degree <;> decide
lemma coeffG : ∀ i, ((G k).coeff i).natDegree ≤ 2 := by
  have cm (j n : ℕ) (p : Polynomial k) (hp : p.natDegree ≤ n) : ∀ i, ((monomial j p).coeff i).natDegree ≤ n := by
    intro i; simp [Polynomial.coeff_monomial]; split <;> simp [hp]
  have ca (n : ℕ) {p q : Polynomial (Polynomial k)} (hp : ∀ i, (p.coeff i).natDegree ≤ n) (hq : ∀ i, (q.coeff i).natDegree ≤ n) : ∀ i, ((p+q).coeff i).natDegree ≤ n := by
    intro i; rw [Polynomial.coeff_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (hp i) (hq i))
  have cp {a b : ℕ} {p q : Polynomial (Polynomial k)} (hp : ∀ i, (p.coeff i).natDegree ≤ a) (hq : ∀ i, (q.coeff i).natDegree ≤ b) : ∀ i, ((p*q).coeff i).natDegree ≤ a+b := by
    intro i; rw [Polynomial.coeff_mul]; apply Polynomial.natDegree_sum_le_of_forall_le; intro j _
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp _) (hq _))
  have hl := ca 0 (cm 2 0 1 (by simp)) (cm 1 0 1 (by simp))
  have hl' : ∀ i, ((((monomial 2 1 + monomial 1 1 : Polynomial (Polynomial k)))^3).coeff i).natDegree ≤ 0 := by
    simpa [pow_succ] using cp (cp hl hl) hl
  have hX : (Polynomial.X : Polynomial k).natDegree ≤ 1 := by simp
  have hX1 : ((Polynomial.X : Polynomial k)+1).natDegree ≤ 1 := by compute_degree
  unfold G GA GB
  exact cp (cp hl' (ca 1 (ca 1 (ca 1 (cm 3 1 _ hX) (cm 2 1 1 (by simp))) (cm 1 1 _ hX1)) (cm 0 1 _ hX))) (ca 1 (ca 1 (ca 1 (cm 3 1 _ hX) (cm 2 1 _ hX1)) (cm 1 1 1 (by simp))) (cm 0 1 _ hX))
lemma neG : G k ≠ 0 := by
  unfold G GA GB
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) ?_) ?_
  · intro h
    have hh := congrArg (fun z : Polynomial (Polynomial k) => z.coeff 2) h
    norm_num [Polynomial.coeff_add, Polynomial.coeff_monomial] at hh
  · intro h
    have hh := congrArg (fun z : Polynomial (Polynomial k) => z.coeff 3) h
    norm_num [Polynomial.coeff_add, Polynomial.coeff_monomial] at hh
  · intro h
    have hh := congrArg (fun z : Polynomial (Polynomial k) => z.coeff 3) h
    norm_num [Polynomial.coeff_add, Polynomial.coeff_monomial] at hh
lemma evalG (x : LaurentSeries k) : ((G k).map (algebraMap (Polynomial k) (LaurentSeries k))).eval x = test (t k) x := by
  have ht : algebraMap (Polynomial k) (LaurentSeries k) Polynomial.X = t k := by
    change HahnSeries.ofPowerSeries ℤ k ((Polynomial.X : Polynomial k) : PowerSeries k) = _
    rw [Polynomial.coe_X, PowerSeries.coe_X]
  simp [G_eq, test, cubA, cubB, ht]
lemma inj1 : Function.Injective (algebraMap (Polynomial k) (RatFunc k)) := IsFractionRing.injective _ _
lemma inj2 : Function.Injective (algebraMap (Polynomial k) (LaurentSeries k)) := by
  rw [IsScalarTower.algebraMap_eq (Polynomial k) (RatFunc k) (LaurentSeries k)]
  exact (algebraMap (RatFunc k) (LaurentSeries k)).injective.comp inj1
lemma map_as_sum (p : Polynomial (RatFunc k)) : p.map (algebraMap (RatFunc k) (LaurentSeries k)) =
    p.sum (fun i c => Polynomial.monomial i (↑c : LaurentSeries k)) := by
  simp only [Polynomial.map, Polynomial.eval₂_eq_sum, RingHom.comp_apply, Polynomial.C_mul_X_pow_eq_monomial]
lemma issplit (a : AlgebraicClosure (RatFunc k)) (h : OMA.S_arxiv_2003_05205.IsTotallyTAdic a)
    (F : Polynomial (Polynomial k)) (c : RatFunc k)
    (H : F.map (algebraMap (Polynomial k) (RatFunc k)) = Polynomial.C c * minpoly (RatFunc k) a) :
    (F.map (algebraMap (Polynomial k) (LaurentSeries k))).Splits := by
  unfold OMA.S_arxiv_2003_05205.IsTotallyTAdic at h
  rw [← map_as_sum] at h
  have hh := congrArg (Polynomial.map (algebraMap (RatFunc k) (LaurentSeries k))) H
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_mul, Polynomial.map_C] at hh
  rw [hh]
  exact (Polynomial.Splits.C _).mul h

-- The lower bound on resultant order exceeds its upper bound on degree.
set_option maxHeartbeats 2000000 in
lemma resvanish [CharP k 2] (binary : ∀ b : k, b = 0 ∨ b = 1) (F : Polynomial (Polynomial k))
    (d r : ℕ) (hd : F.natDegree = d) (hr : d = 3*r) (hd0 : 0 < d)
    (bound : ∀ i, (F.coeff i).natDegree ≤ r)
    (hl : (F.map (algebraMap (Polynomial k) (LaurentSeries k))).Splits) :
    F.resultant (G k) d 15 = 0 := by
  classical
  let j := algebraMap (Polynomial k) (LaurentSeries k)
  let P := F.map j
  let Q := (G k).map j
  have hP : P.natDegree = d := (Polynomial.natDegree_map_eq_of_injective inj2 F).trans hd
  have hQ : Q.natDegree ≤ 15 := (Polynomial.natDegree_map_le ..).trans degG
  have hCard : P.roots.card = d := hl.natDegree_eq_card_roots.symm.trans hP
  have h0 : ∀ i, B 0 (P.coeff i) := by intro i; rw [Polynomial.coeff_map]; exact bpoly _
  have hc := lc_bound P hl h0
  have hh := prodB P.roots (fun x => 8+15*e x) Q.eval (fun x _ => by rw [show Q.eval x = _ from evalG x]; exact all_loc binary x)
  have hweights : ∀ s : Multiset (LaurentSeries k), (s.map fun x => 8+15*e x).sum = 8*(s.card:ℤ)+15*(s.map e).sum := by
    intro s; induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, ih]; ring
  rw [hweights, hCard] at hh
  have hres := bm (bp hc 15) hh
  rw [← Polynomial.resultant_eq_prod_eval P Q 15 hQ hl, hP, Polynomial.resultant_map_map] at hres
  have hg : ((15:ℕ):ℤ) * -(Multiset.map e P.roots).sum + (8 * (d:ℤ) + 15 * (Multiset.map e P.roots).sum) = 8*(d:ℤ) := by ring
  rw [hg] at hres
  apply deg_lt _ _ (resbound F (G k) d 15 r 2 bound coeffG)
  exact bw (by push_cast; omega) hres

set_option maxHeartbeats 2000000 in
lemma rootfromres (a : AlgebraicClosure (RatFunc k)) (F : Polynomial (Polynomial k))
    (c : RatFunc k) (hc : c ≠ 0)
    (hP : F.map (algebraMap (Polynomial k) (RatFunc k)) = Polynomial.C c * minpoly (RatFunc k) a)
    (hS : (F.map (algebraMap (Polynomial k) (LaurentSeries k))).Splits)
    (hres : F.resultant (G k) F.natDegree 15 = 0) :
    Polynomial.aeval a ((G k).map (algebraMap (Polynomial k) (RatFunc k))) = 0 := by
  let j := algebraMap (Polynomial k) (LaurentSeries k)
  let P := F.map j
  let Q := (G k).map j
  have hP' : P.natDegree = F.natDegree := Polynomial.natDegree_map_eq_of_injective inj2 F
  have hQ' : Q.natDegree ≤ 15 := (Polynomial.natDegree_map_le ..).trans degG
  have hPn : P ≠ 0 := by
    intro hh
    have hf : F = 0 := Polynomial.map_injective j inj2 (hh.trans (Polynomial.map_zero j).symm)
    have hM := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := RatFunc k) a))
    apply hM
    rw [← hP, hf, Polynomial.map_zero]
  have hr : P.resultant Q P.natDegree 15 = 0 := by
    rw [hP']
    change (F.map j).resultant ((G k).map j) F.natDegree 15 = 0
    rw [Polynomial.resultant_map_map, hres, map_zero]
  rw [Polynomial.resultant_eq_prod_eval P Q 15 hQ' hS] at hr
  have hp0 := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hPn))
  have hr' : P.resultant Q = 0 := by
    rw [Polynomial.resultant_eq_prod_eval P Q _ le_rfl hS, hp0, mul_zero]
  let j' := algebraMap (Polynomial k) (RatFunc k)
  have degR (U : Polynomial (Polynomial k)) : (U.map j').natDegree = U.natDegree := Polynomial.natDegree_map_eq_of_injective inj1 U
  have degL (U : Polynomial (Polynomial k)) : (U.map j).natDegree = U.natDegree := Polynomial.natDegree_map_eq_of_injective inj2 U
  have hrat : (F.map j').resultant ((G k).map j') = 0 := by
    apply (algebraMap (RatFunc k) (LaurentSeries k)).injective
    rw [map_zero, ← Polynomial.resultant_map_map, Polynomial.map_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, degR, degR]
    change P.resultant Q F.natDegree (G k).natDegree = 0
    rw [← degL F, ← degL (G k)]
    exact hr'
  change (F.map (algebraMap (Polynomial k) (RatFunc k))).resultant ((G k).map j') = 0 at hrat
  rw [hP, Polynomial.resultant_eq_zero_iff] at hrat
  by_contra H
  have hm := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := RatFunc k) a)
  have hcop : IsCoprime (minpoly (RatFunc k) a) ((G k).map j') := hm.coprime_iff_not_dvd.mpr (fun hd => H (minpoly.dvd_iff.mp hd))
  have hunit : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  exact hrat.2 ((isCoprime_mul_unit_left_left hunit _ _).mpr hcop)

lemma binz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
lemma binary [Fact (Nat.Prime 2)] (x : GaloisField 2 1) : x = 0 ∨ x = 1 := by
  let f := GaloisField.equivZmodP 2
  rcases binz (f x) with h|h
  · exact Or.inl (f.injective (h.trans f.map_zero.symm))
  · exact Or.inr (f.injective (h.trans f.map_one.symm))
end TA

open LaurentSeries RatFunc in
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_05205.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi := h 2 1 (by decide)
  norm_num at hi
  let k := GaloisField 2 1
  let g := (TA.G k).map (algebraMap (Polynomial k) (RatFunc k))
  apply hi
  refine (g.rootSet_finite (AlgebraicClosure (RatFunc k))).subset ?_
  intro a ha
  rcases ha with ⟨ht, F, c, _, hc, heq, hh⟩
  let d := F.natDegree
  let r := F.support.sup fun i => (F.coeff i).natDegree
  change (r : ℝ)/(d : ℝ) = 1/3 at hh
  have hd0 : 0 < d := by
    by_contra! H
    have hd : d = 0 := by omega
    norm_num [hd] at hh
  have hdr : d = 3*r := by
    have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    have h' := (div_eq_iff hdR).mp hh
    have he : (d:ℝ) = (3:ℝ)*(r:ℝ) := by linarith
    exact_mod_cast he
  have bound (i : ℕ) : (F.coeff i).natDegree ≤ r := by
    by_cases h : i ∈ F.support
    · exact Finset.le_sup (f := fun j => (F.coeff j).natDegree) h
    · simp [Polynomial.notMem_support_iff.mp h]
  have hs := TA.issplit a ht F c heq
  have hr := TA.resvanish TA.binary F d r rfl hdr hd0 bound hs
  have hgn : g ≠ 0 := by
    intro h0
    exact TA.neG (Polynomial.map_injective (algebraMap (Polynomial k) (RatFunc k)) TA.inj1 (h0.trans (Polynomial.map_zero _).symm))
  exact Polynomial.mem_rootSet.mpr ⟨hgn, TA.rootfromres a F c hc heq hs hr⟩
