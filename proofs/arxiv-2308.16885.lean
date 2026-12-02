import OMAStatements.S_arxiv_2308_16885

open scoped BigOperators Topology
open Filter Finset

namespace OMA.SpaceProof
abbrev QP := ℚ × ℚ
abbrev ZP := ℤ × ℤ
abbrev V := QP →₀ ℝ

structure Good (e : ℝ) (C : QP → ℝ) : Prop where
  bound : ∀ x, C x ∈ Set.Icc (-1 : ℝ) 1
  symm : ∀ x, C (-x) = C x
  pos : ∀ (ι : Type) (s : Finset ι) (x : ι → QP) (a : ι → ℝ),
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * C (x i - x j)
  neg : ∀ x : QP, x.1 * x.2 = 1 → C x ≤ -e

noncomputable def K (C : QP → ℝ) : LinearMap.BilinForm ℝ V :=
  Finsupp.linearCombination ℝ (fun x => Finsupp.linearCombination ℝ (fun y => C (x-y)))
noncomputable def sb (x : QP) : V := Finsupp.single x 1
@[simp] lemma K_sb (C : QP → ℝ) (x y : QP) : K C (sb x) (sb y) = C (x-y) := by
  simp [K, sb, Finsupp.linearCombination_single]
lemma K_exp (C : QP → ℝ) (v w : V) :
    K C v w = ∑ x ∈ v.support, ∑ y ∈ w.support, v x * w y * C (x-y) := by
  simp only [K, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
lemma K_sums {ι κ : Type} (C : QP → ℝ) (S : Finset ι) (T : Finset κ)
    (x : ι → QP) (y : κ → QP) (a : ι → ℝ) (b : κ → ℝ) :
    K C (∑ i ∈ S, a i • sb (x i)) (∑ j ∈ T, b j • sb (y j)) =
      ∑ i ∈ S, ∑ j ∈ T, a i * b j * C (x i - y j) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    K_sb, smul_eq_mul, mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]
lemma K_pos {e : ℝ} {C : QP → ℝ} (h : Good e C) (v : V) : 0 ≤ K C v v := by
  rw [K_exp]
  exact h.pos _ _ _ _
lemma K_symm {e : ℝ} {C : QP → ℝ} (h : Good e C) (v w : V) : K C v w = K C w v := by
  rw [K_exp, K_exp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm (w x), ← h.symm (x - y), neg_sub]
lemma K_sq {e : ℝ} {C : QP → ℝ} (h : Good e C) (x : QP) (v : V) :
    (K C (sb x) v)^2 ≤ K C v v := by
  have h' := (K C).apply_mul_apply_le_of_forall_zero_le (K_pos h) (sb x) v
  rw [K_symm h v (sb x), ← pow_two, K_sb, sub_self] at h'
  exact h'.trans (by simpa using mul_le_mul_of_nonneg_right (h.bound 0).2 (K_pos h v))

-- On a vertical fiber the constant off-diagonal part cancels for zero total weight.
lemma fiber_est {ι : Type} (T : Finset ι) (f : ι → ℚ) (w : ι → ℝ) {e b : ℝ} {C : QP → ℝ}
    (h : Good e C) (hv : ∀ y : ℚ, y ≠ 0 → C (0,y) = b) (hb : b ∈ Set.Icc (-1 : ℝ) 1)
    (hw : ∀ i ∈ T, |w i| ≤ 1) (hz : ∑ i ∈ T, w i = 0)
    (M : ℕ) (hm : ∀ q, (T.filter (fun i => f i = q)).card ≤ M) (s : ℚ) :
    (∑ i ∈ T, w i * C (s, f i))^2 ≤ 2 * M * T.card := by
  classical
  let v := ∑ i ∈ T, w i • sb (0, -f i)
  have hv1 : K C (sb (s,0)) v = ∑ i ∈ T, w i * C (s, f i) := by simp [v]
  apply (by rw [← hv1]; exact K_sq h (s,0) v : _ ≤ K C v v).trans
  rw [show K C v v = _ from K_sums C T T (fun i => (0,-f i)) (fun i => (0,-f i)) w w]
  simp only [Prod.mk_sub_mk, sub_self, neg_sub_neg]
  have h3 : |C 0 - b| ≤ 2 := abs_le.mpr ⟨by linarith [(h.bound 0).1, hb.2], by linarith [(h.bound 0).2, hb.1]⟩
  calc
    _ = ∑ i ∈ T, ∑ j ∈ T, (if f j = f i then w i * w j * (C 0 - b) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      have hz' : ∑ j ∈ T, w i * w j * b = 0 := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hz, mul_zero, zero_mul]
      calc
        _ = (∑ j ∈ T, w i * w j * C (0, f j - f i)) - (∑ j ∈ T, w i * w j * b) := by
          rw [hz', sub_zero]
        _ = _ := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hij : f j = f i
          · simp only [hij, sub_self, if_true, Prod.mk_zero_zero]
            ring
          · rw [hv _ (sub_ne_zero.mpr hij), if_neg hij, sub_self]
    _ ≤ ∑ i ∈ T, (2 * M : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_filter]
      calc
        _ ≤ ∑ j ∈ T.filter (fun j => f j = f i), (2:ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have h1 := hw i hi
          have h2 := hw j (Finset.mem_filter.mp hj).1
          calc
            _ ≤ |w i * w j * (C 0 - b)| := le_abs_self _
            _ ≤ 2 := by
              rw [abs_mul, abs_mul]
              have hh : |w i| * |w j| * |C 0-b| ≤ 1*1*2 := by gcongr
              norm_num at hh ⊢
              exact hh
        _ ≤ 2 * M := by
          have h' : ((T.filter fun j => f j = f i).card : ℝ) ≤ M := by exact_mod_cast hm (f i)
          simp only [Finset.sum_const, nsmul_eq_mul]
          linarith
    _ = _ := by simp [mul_comm]

lemma recdiff_inj {a u v u' v' : ℚ} (ha : a < 0) (hu : 0 < u) (hv : 0 < v)
    (hu' : 0 < u') (hv' : 0 < v') (hs : u-v = u'-v') (hs0 : u-v ≠ 0)
    (b c : Bool) (he : (if b then 1 else a)/u - (if c then 1 else a)/v =
      (if b then 1 else a)/u' - (if c then 1 else a)/v') : u = u' := by
  have aux : ∀ (x y x' y' : ℚ), 0 < x → 0 < y → 0 < x' → 0 < y' →
      x - y = x' - y' → x - y ≠ 0 → x < x' →
      (if b then 1 else a)/x - (if c then 1 else a)/y ≠
      (if b then 1 else a)/x' - (if c then 1 else a)/y' := by
    intro x y x' y' hx hy hx' hy' hs hs0 hlt
    have hlt' : y < y' := by linarith
    have hix : (1:ℚ)/x' < 1/x := one_div_lt_one_div_of_lt hx hlt
    have hiy : (1:ℚ)/y' < 1/y := one_div_lt_one_div_of_lt hy hlt'
    have hprod : x*y < x'*y' := mul_lt_mul hlt hlt'.le hy hx'.le
    cases b <;> cases c <;> simp only [Bool.false_eq_true, if_false, if_true]
    · intro he'
      have h₁ : a/x - a/y = (a*(y-x))/(x*y) := by field_simp
      have h₂ : a/x' - a/y' = (a*(y-x))/(x'*y') := by
        rw [show y-x = y'-x' by linarith]
        field_simp
      rw [h₁, h₂] at he'
      have hn : a*(y-x) ≠ 0 := mul_ne_zero ha.ne (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hs0)))
      have he₁ := (div_eq_div_iff (mul_ne_zero hx.ne' hy.ne') (mul_ne_zero hx'.ne' hy'.ne')).mp he'
      exact hprod.ne (mul_left_cancel₀ hn he₁.symm)
    · intro he'
      have hc := mul_lt_mul_of_neg_left hix ha
      rw [mul_one_div, mul_one_div] at hc
      linarith
    · intro he'
      have hc := mul_lt_mul_of_neg_left hiy ha
      rw [mul_one_div, mul_one_div] at hc
      linarith
    · intro he'
      have h₁ : 1/x - 1/y = (y-x)/(x*y) := by field_simp
      have h₂ : 1/x' - 1/y' = (y-x)/(x'*y') := by
        rw [show y-x = y'-x' by linarith]
        field_simp
      have hn : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hs0))
      rw [h₁, h₂] at he'
      have he₁ := (div_eq_div_iff (mul_ne_zero hx.ne' hy.ne') (mul_ne_zero hx'.ne' hy'.ne')).mp he'
      exact hprod.ne (mul_left_cancel₀ hn he₁.symm)
  rcases lt_trichotomy u u' with h | h | h
  · exact (aux u v u' v' hu hv hu' hv' hs hs0 h he).elim
  · exact h
  · exact (aux u' v' u v hu' hv' hu hv hs.symm (hs ▸ hs0) h he.symm).elim

def sc (r : ℚ) (x : QP) : QP := (r*x.1, x.2/r)
def Inv (r : ℚ) (C : QP → ℝ) : Prop := ∀ x, C (sc r x) = C x

def wt (b : Bool) : ℝ := if b then 1 else -1

-- Compare the two hyperbolas by subtracting their sums of kernel vectors.
set_option maxHeartbeats 1200000 in
lemma discrete {e : ℝ} {C : QP → ℝ} (h : Good e C) (hinv : ∀ r, r ≠ 0 → Inv r C)
    {a : ℚ} (ha : a < 0) : C (1,1) = C (1,a) := by
  classical
  have cy (y : ℚ) (hy : y ≠ 0) : C (0,y) = C (0,1) := by
    simpa [sc, hy] using (hinv y hy (0,y)).symm
  have ci (t : ℚ) (b : Bool) (ht : 0 < t) : C (t,(if b then 1 else a)/t) = C (1,if b then 1 else a) := by
    simpa [sc] using hinv t ht.ne' (1,if b then 1 else a)
  by_contra hne
  have hpos : 0 < (C (1,1) - C (1,a))^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_nat_gt (32 / (C (1,1)-C (1,a))^2)
  have hmpos : (0:ℝ) < m := (by positivity : 0 ≤ 32 / (C (1,1)-C (1,a))^2).trans_lt hm
  let N := m*m
  let t (i : Fin N) : ℚ := (i.val:ℚ)+1
  have tp (i : Fin N) : 0 < t i := by dsimp [t]; positivity
  have ti : Function.Injective t := by
    intro i j hh
    apply Fin.ext
    exact_mod_cast (add_right_cancel hh : (i.val:ℚ) = j.val)
  let x (i : Fin N × Bool) : QP := (t i.1, (if i.2 then 1 else a)/t i.1)
  let w (i : Fin N × Bool) : ℝ := wt i.2
  let v := ∑ i, w i • sb (x i)
  have hv : K C (sb 0) v = (N:ℝ)*(C (1,1)-C (1,a)) := by
    have ci' (i : Fin N × Bool) : C (x i) = C (1,if i.2 then 1 else a) := ci _ _ (tp i.1)
    rw [K_symm h]
    simp only [v, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      K_sb, sub_zero, ci', Fintype.sum_prod_type]
    simp [w, wt, sub_eq_add_neg, add_comm]
    ring
  let shift (i : (Fin N × Bool) × (Fin N × Bool)) : ℤ := (i.1.1.val:ℤ) - i.2.1.val
  let J : Finset ℤ := Icc (-(N:ℤ)) (N:ℤ)
  let T (s : ℤ) := univ.filter (fun i => shift i = s)
  let f (i : (Fin N × Bool) × (Fin N × Bool)) : ℚ := (x i.1).2 - (x i.2).2
  let W (i : (Fin N × Bool) × (Fin N × Bool)) : ℝ := w i.1 * w i.2
  have Wabs (i : (Fin N × Bool) × (Fin N × Bool)) : |W i| = 1 := by
    obtain ⟨⟨i,b⟩,⟨j,c⟩⟩ := i
    cases b <;> cases c <;> norm_num [W, w, wt]
  have hshift (i : (Fin N × Bool) × (Fin N × Bool)) (s : ℤ) (hi : i ∈ T s) :
      t i.1.1 - t i.2.1 = (s:ℚ) := by
    have he := (mem_filter.mp hi).2
    change (i.1.1.val:ℤ) - i.2.1.val = s at he
    have hq : (i.1.1.val:ℚ) - i.2.1.val = (s:ℚ) := by exact_mod_cast he
    dsimp [t]
    linarith
  have hcard (s : ℤ) : (T s).card ≤ 4*N := by
    have hh := Finset.card_le_card_of_injOn (s := T s) (t := (univ : Finset (Fin N × Bool × Bool)))
      (fun i => (i.1.1, i.1.2, i.2.2)) (by simp)
      (by
        rintro ⟨⟨i,b⟩,⟨j,c⟩⟩ hi ⟨⟨i',b'⟩,⟨j',c'⟩⟩ hj hh
        simp only [Prod.mk.injEq] at hh
        rcases hh with ⟨rfl,rfl,rfl⟩
        have h₁ := hshift _ _ hi
        have h₂ := hshift _ _ hj
        have : t j = t j' := by linarith
        rw [ti this])
    simpa [Nat.mul_comm, Nat.mul_assoc] using hh
  have hmass (s : ℤ) : ∑ i ∈ T s, W i = 0 := by
    let flip (i : (Fin N × Bool) × (Fin N × Bool)) := ((i.1.1, !i.1.2),i.2)
    have hflip : Function.Involutive flip := by rintro ⟨⟨i,b⟩,⟨j,c⟩⟩; simp [flip]
    have hT : (T s).image flip = T s := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        simpa [T, shift, flip] using hj
      · intro hi
        exact mem_image.mpr ⟨flip i, by simpa [T, shift, flip] using hi, hflip i⟩
    have hn : ∀ i, W (flip i) = - W i := by
      rintro ⟨⟨i,b⟩,⟨j,c⟩⟩
      cases b <;> cases c <;> norm_num [W, w, wt, flip]
    have hh := sum_image (s := T s) (f := W) (g := flip) (fun i _ j _ h => hflip.injective h)
    rw [hT] at hh
    simp only [hn, sum_neg_distrib] at hh
    linarith
  have hmult (s : ℤ) (hs : s ≠ 0) (q : ℚ) : ((T s).filter (fun i => f i = q)).card ≤ 4 := by
    have hh := Finset.card_le_card_of_injOn (s := (T s).filter (fun i => f i = q))
      (t := (univ : Finset (Bool × Bool))) (fun i => (i.1.2, i.2.2)) (by simp)
      (by
        rintro ⟨⟨i,b⟩,⟨j,c⟩⟩ hi ⟨⟨i',b'⟩,⟨j',c'⟩⟩ hj hh
        simp only [Prod.mk.injEq] at hh
        rcases hh with ⟨rfl,rfl⟩
        have hi' := mem_filter.mp hi
        have hj' := mem_filter.mp hj
        have he₁ := hshift _ _ hi'.1
        have he₂ := hshift _ _ hj'.1
        have hn : t i - t j ≠ 0 := by rw [he₁]; exact_mod_cast hs
        have hh := recdiff_inj ha (tp i) (tp j) (tp i') (tp j') (he₁.trans he₂.symm) hn b c (hi'.2.trans hj'.2.symm)
        have hh' : t j = t j' := by linarith
        rw [ti hh, ti hh'])
    simpa using hh
  let F (s : ℤ) := ∑ i ∈ T s, W i * C ((s:ℚ), f i)
  have hF (s : ℤ) (hs : s ≠ 0) : F s ≤ 8*m := by
    have hh := fiber_est (T s) f W h cy (h.bound (0,1)) (fun i _ => (Wabs i).le) (hmass s) 4 (hmult s hs) (s:ℚ)
    have hk : ((T s).card : ℝ) ≤ 4*N := by exact_mod_cast hcard s
    push_cast [N] at hk
    change (F s)^2 ≤ _ at hh
    norm_num at hh
    have hh' : (F s)^2 ≤ (8*(m:ℝ))^2 := by nlinarith only [hh,hk]
    exact le_of_abs_le (by simpa [abs_of_nonneg (by positivity : 0 ≤ 8*(m:ℝ))] using (sq_le_sq.mp hh'))
  have hF0 : F 0 ≤ 4*N := by
    calc
      _ ≤ ∑ _ ∈ T 0, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        calc
          _ ≤ |W i * C ((0:ℤ), f i)| := le_abs_self _
          _ ≤ _ := by rw [abs_mul,Wabs,one_mul]; exact abs_le.mpr (h.bound _)
      _ ≤ _ := by simp only [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard 0
  have hJ : J.card = 2*N+1 := by simp [J, Int.card_Icc]; omega
  have hzero : (0:ℤ) ∈ J := by simp [J]
  have hvv : K C v v ≤ 4*N + (2*N:ℝ)*(8*m) := by
    let g (i : (Fin N × Bool) × (Fin N × Bool)) := W i * C (x i.1 - x i.2)
    have he : K C v v = ∑ i, g i := by
      rw [show K C v v = _ from K_sums C univ univ x x w w]
      simp only [g, W, Fintype.sum_prod_type]
    have hmJ : ∀ i ∈ (univ : Finset ((Fin N × Bool) × (Fin N × Bool))), shift i ∈ J := by
      intro i _
      have h1 := i.1.1.isLt
      have h2 := i.2.1.isLt
      simp only [J, shift, Finset.mem_Icc]
      omega
    rw [he, ← Finset.sum_fiberwise_of_maps_to (g := shift) hmJ g]
    have hs : ∀ s ∈ J, ∑ i ∈ T s, g i = F s := by
      intro s hs
      apply sum_congr rfl
      intro i hi
      have h' := hshift i s hi
      simp [g, f, x, ← h', Prod.mk_sub_mk]
    rw [sum_congr rfl hs, ← Finset.sum_erase_add _ _ hzero]
    have hx : (J.erase 0).card = 2*N := by rw [card_erase_of_mem hzero,hJ]; omega
    have hhh : (∑ z ∈ J.erase 0, F z) ≤ (2*N:ℝ)*(8*m) := by
      simpa [hx] using (sum_le_sum (s := J.erase 0) (fun z hz => hF z (mem_erase.mp hz).1))
    linarith
  have hfin := (K_sq h 0 v).trans hvv
  rw [hv] at hfin
  push_cast [N] at hfin
  have hmul := (div_lt_iff₀ hpos).mp hm
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero] at hmpos
    exact (lt_irrefl _ hmpos)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  nlinarith only [hfin, mul_lt_mul_of_pos_left hmul (pow_pos hmpos 3),
    mul_le_mul_of_nonneg_left hm1 (sq_nonneg (m:ℝ)), pow_pos hmpos 3]

lemma inv_impossible {e : ℝ} {C : QP → ℝ} (he : 0 < e) (h : Good e C)
    (hi : ∀ r, r ≠ 0 → Inv r C) : False := by
  classical
  have hneg (x : QP) (hx : x.1*x.2 < 0) : C x ≤ -e := by
    have hn : x.1 ≠ 0 := by intro h0; simp [h0] at hx
    have hsc : sc x.1 (1,x.1*x.2) = x := by
      ext <;> simp [sc, hn]
    rw [← hsc, hi _ hn, ← discrete h hi hx]
    exact h.neg (1,1) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
  let S := range (n+1)
  let p (i : ℕ) : QP := ((i:ℚ), -(i:ℚ))
  have hf (i j : ℕ) (hij : i ≠ j) : C (p i-p j) ≤ -e := by
    apply hneg
    have hq : (i:ℚ)-(j:ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
    simp only [p, Prod.fst_sub, Prod.snd_sub]
    nlinarith [sq_pos_of_ne_zero hq]
  have hr := h.pos ℕ S p (fun _ => 1)
  simp only [one_mul] at hr
  have hk (i : ℕ) (hi' : i ∈ S) : (∑ j ∈ S, C (p i-p j)) ≤ 1 - n*e := by
    rw [← Finset.sum_erase_add _ _ hi', sub_self]
    have hx : (S.erase i).card = n := by rw [card_erase_of_mem hi']; simp [S]
    have hh := sum_le_sum (s := S.erase i) (fun j hj => hf i j (mem_erase.mp hj).1.symm)
    simp only [sum_const, hx, nsmul_eq_mul, mul_neg] at hh
    linarith [(h.bound 0).2]
  have hh := sum_le_sum hk
  have he' := (div_lt_iff₀ he).mp hn
  have hh' : (∑ i ∈ S, (1 - n*e : ℝ)) < 0 := by
    simp only [sum_const,S,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

lemma ulim {α : Type} (u : Ultrafilter α) {f : α → ℝ} {a b : ℝ}
    (h : ∀ᶠ x in (u : Filter α), f x ∈ Set.Icc a b) :
    Tendsto f (u : Filter α) (𝓝 ((u : Filter α).limUnder f)) := by
  apply tendsto_nhds_limUnder
  exact (isCompact_Icc.ultrafilter_le_nhds' (Ultrafilter.map f u) h).imp (fun _ hx => hx.2)
lemma sc_comm (r t : ℚ) (x : QP) : sc r (sc t x) = sc (r*t) x := by
  ext <;> simp [sc, mul_assoc, div_div, mul_comm r t]
  ring
lemma gdsc {e : ℝ} {C : QP → ℝ} (h : Good e C) {r : ℚ} (hr : r ≠ 0) : Good e (C ∘ sc r) := by
  constructor
  · exact fun x => h.bound _
  · intro x
    simpa [sc, mul_neg, neg_div] using h.symm (sc r x)
  · intro ι s x a
    simpa [sc, mul_sub, sub_div] using h.pos ι s (fun i => sc r (x i)) a
  · intro x hx
    apply h.neg
    change (r*x.1)*(x.2/r) = 1
    calc
      _ = r*(x.1*x.2)/r := by ring
      _ = 1 := by simp [hx,hr]
lemma gdavg {e : ℝ} {C : ℕ → QP → ℝ} (h : ∀ k, Good e (C k)) (n : ℕ) :
    Good e (fun x => (∑ k ∈ range (n+1), C k x) / (n+1 : ℝ)) := by
  have hn : (0:ℝ) < n+1 := by positivity
  constructor
  · intro x
    have h₁ := sum_le_sum (s := range (n+1)) (fun k _ => ((h k).bound x).1)
    have h₂ := sum_le_sum (s := range (n+1)) (fun k _ => ((h k).bound x).2)
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h₁ h₂
    exact ⟨(le_div_iff₀ hn).mpr (by linarith), (div_le_iff₀ hn).mpr (by linarith)⟩
  · intro x
    simp only [(h _).symm]
  · intro ι s x a
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    apply div_nonneg _ hn.le
    simp_rw [Finset.sum_comm (s := s) (t := range (n+1))]
    exact sum_nonneg fun k _ => (h k).pos ι s x a
  · intro x hx
    apply (div_le_iff₀ hn).mpr
    have h₁ := sum_le_sum (s := range (n+1)) (fun k _ => (h k).neg x hx)
    simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm (n+1:ℝ)] using h₁
lemma gdlim {α : Type} {u : Filter α} [u.NeBot] {C : α → QP → ℝ} {D : QP → ℝ}
    {e : ℝ} (h : ∀ᶠ t in u, Good e (C t)) (hd : ∀ x, Tendsto (fun t => C t x) u (𝓝 (D x))) :
    Good e D := by
  constructor
  · intro x
    exact isClosed_Icc.mem_of_tendsto (hd x) (h.mono fun t ht => ht.bound x)
  · intro x
    exact tendsto_nhds_unique_of_eventuallyEq (hd (-x)) (hd x) (h.mono fun t ht => ht.symm x)
  · intro ι s x a
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hd (x i - x j)))
      (h.mono fun t ht => ht.pos ι s x a)
  · intro x hx
    exact le_of_tendsto (hd x) (h.mono fun t ht => ht.neg x hx)
lemma makeInv {e : ℝ} {C : QP → ℝ} (h : Good e C) {r : ℚ} (hr : r ≠ 0) :
    ∃ D, Good e D ∧ Inv r D ∧ ∀ t, Inv t C → Inv t D := by
  let u := Filter.hyperfilter ℕ
  let f (n : ℕ) (x : QP) := (∑ k ∈ range (n+1), C (sc (r^k) x)) / (n+1 : ℝ)
  have hf (n : ℕ) : Good e (f n) := gdavg (fun k => gdsc h (pow_ne_zero k hr)) n
  let D (x : QP) := (u : Filter ℕ).limUnder (fun n => f n x)
  have hd (x : QP) : Tendsto (fun n => f n x) (u : Filter ℕ) (𝓝 (D x)) := ulim u (Eventually.of_forall fun n => (hf n).bound x)
  refine ⟨D, gdlim (Eventually.of_forall hf) hd, ?_, ?_⟩
  · intro x
    have hc (n : ℕ) : f n (sc r x) - f n x = (C (sc (r^(n+1)) x) - C x)/(n+1 : ℝ) := by
      simp only [f, sc_comm, ← pow_succ, ← sub_div]
      congr 1
      have h1 := sum_range_succ' (fun k : ℕ => C (sc (r^k) x)) (n+1)
      have h2 := sum_range_succ (fun k : ℕ => C (sc (r^k) x)) (n+1)
      have h3 : sc 1 x = x := by ext <;> simp [sc]
      simp only [pow_zero,h3] at h1
      linarith
    have hb (n : ℕ) : |f n (sc r x) - f n x| ≤ (2:ℝ)/(n+1 : ℝ) := by
      rw [hc, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact abs_le.mpr ⟨by linarith [(h.bound (sc (r^(n+1)) x)).1, (h.bound x).2],
        by linarith [(h.bound (sc (r^(n+1)) x)).2, (h.bound x).1]⟩
    have hb' : Tendsto (fun n : ℕ => (2:ℝ)/(n+1 : ℝ)) (u : Filter ℕ) (𝓝 0) := by
      apply Tendsto.mono_left _ Nat.hyperfilter_le_atTop
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop)
    have hz := le_of_tendsto_of_tendsto ((hd (sc r x)).sub (hd x) |>.abs) hb' (Eventually.of_forall hb)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)
  · intro t ht x
    apply tendsto_nhds_unique_of_eventuallyEq (hd (sc t x)) (hd x)
    apply Eventually.of_forall
    intro n
    dsimp only [f]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [sc_comm, mul_comm, ← sc_comm, ht]
lemma allInv {e : ℝ} {C : QP → ℝ} (h : Good e C) :
    ∃ D, Good e D ∧ ∀ r : ℚ, r ≠ 0 → Inv r D := by
  classical
  have aux (s : Finset ℚ) : ∃ D, Good e D ∧ ∀ r ∈ s, r ≠ 0 → Inv r D := by
    induction s using Finset.induction_on with
    | empty => exact ⟨C, h, by simp⟩
    | @insert r s _ ih =>
      obtain ⟨D,hD,hinv⟩ := ih
      by_cases hr : r = 0
      · subst r
        exact ⟨D, hD, by simpa using hinv⟩
      · obtain ⟨E,hE,her,het⟩ := makeInv hD hr
        refine ⟨E,hE,?_⟩
        intro t ht ht0
        rcases mem_insert.mp ht with he | he
        · simpa [he] using her
        · exact het t (hinv t he ht0)
  choose f hf hfinv using aux
  let u := Ultrafilter.of (atTop : Filter (Finset ℚ))
  let D (x : QP) := (u : Filter (Finset ℚ)).limUnder (fun s => f s x)
  have hd (x : QP) : Tendsto (fun s => f s x) (u : Filter (Finset ℚ)) (𝓝 (D x)) := ulim u (Eventually.of_forall fun s => (hf s).bound x)
  refine ⟨D, gdlim (Eventually.of_forall hf) hd, ?_⟩
  intro r hr x
  apply tendsto_nhds_unique_of_eventuallyEq (hd (sc r x)) (hd x)
  apply (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ({r} : Finset ℚ)] with s hs
  exact hfinv s r (hs (mem_singleton_self r)) hr x

noncomputable def box (n : ℕ) : Finset ZP := (Icc (-(n:ℤ)) n) ×ˢ (Icc (-(n:ℤ)) n)
lemma boxcard (n : ℕ) : (box n).card = (2*n+1)^2 := by
  have h : (Icc (-(n:ℤ)) n).card = 2*n+1 := by simp [Int.card_Icc]; omega
  simp [box, h, pow_two]
noncomputable def crop (A : Set ZP) (n : ℕ) : Finset ZP := by
  classical
  exact (box n).filter (fun z => z ∈ A)
lemma crop_mem {A : Set ZP} {n : ℕ} {z : ZP} (h : z ∈ crop A n) : z ∈ box n ∧ z ∈ A := by
  classical
  simpa [crop] using h
lemma cropcard (A : Set ZP) (n : ℕ) :
    (crop A n).card = (A ∩ Set.prod (Set.Icc (-(n:ℤ)) n) (Set.Icc (-(n:ℤ)) n)).ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  change z ∈ crop A n ↔ z ∈ A ∧ ((-(n:ℤ) ≤ z.1 ∧ z.1 ≤ n) ∧ (-(n:ℤ) ≤ z.2 ∧ z.2 ≤ n))
  simp only [crop, Finset.mem_filter, box, Finset.mem_product, Finset.mem_Icc]
  tauto
lemma big_crop {A : Set ZP} {δ : ℝ} (h : δ < OMA.S_arxiv_2308_16885.upperBoxDensity A) (L : ℕ) :
    ∃ n ≥ L, δ < ((crop A n).card : ℝ)/(2*(n:ℝ)+1)^2 := by
  by_contra! hc
  suffices OMA.S_arxiv_2308_16885.upperBoxDensity A ≤ δ by linarith
  unfold OMA.S_arxiv_2308_16885.upperBoxDensity
  apply limsup_le_of_le
  · exact isCoboundedUnder_le_of_le atTop (fun n => by dsimp; positivity)
  · filter_upwards [eventually_ge_atTop L] with n hn
    simpa only [cropcard] using hc n hn

def decod (d : ℤ) (q : QP) : QP := ((d:ℚ)*(q.1+q.2), (d:ℚ)*(q.1-q.2))
def zRat (p : ZP) : QP := ((p.1:ℚ), (p.2:ℚ))
def enc (d : ℤ) (p : ZP) : QP := (((p.1:ℚ)+(p.2:ℚ))/(2*(d:ℚ)), ((p.1:ℚ)-(p.2:ℚ))/(2*(d:ℚ)))
lemma decod_enc {d : ℤ} (hd : d ≠ 0) (p : ZP) : decod d (enc d p) = zRat p := by
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  ext <;> simp only [decod, enc, zRat] <;> field_simp <;> ring
lemma decod_sub (d : ℤ) (x y : QP) : decod d (x-y) = decod d x - decod d y := by
  ext <;> simp [decod] <;> ring
lemma decod_inj {d : ℤ} (hd : d ≠ 0) : Function.Injective (decod d) := by
  intro x y h
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have h1 := mul_left_cancel₀ hd' (congrArg Prod.fst h)
  have h2 := mul_left_cancel₀ hd' (congrArg Prod.snd h)
  exact Prod.ext (by linarith) (by linarith)
lemma encEmb {d : ℤ} (hd : d ≠ 0) : Function.Injective (enc d) := by
  intro p q hpq
  have hh := congrArg (decod d) hpq
  rw [decod_enc hd,decod_enc hd] at hh
  have h1 : (p.1:ℚ) = (q.1:ℚ) := congrArg Prod.fst hh
  have h2 : (p.2:ℚ) = (q.2:ℚ) := congrArg Prod.snd hh
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
lemma scale_int (S : Finset QP) : ∃ d : ℤ, 0 < d ∧ ∀ x ∈ S, ∃ z : ZP, decod d x = zRat z := by
  classical
  let dd (x : QP) := (x.1+x.2).den * (x.1-x.2).den
  let d := ∏ x ∈ S, dd x
  have hd : 0 < d := Finset.prod_pos (fun x _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _))
  refine ⟨d, by exact_mod_cast hd, ?_⟩
  intro x hx
  have hdd : dd x ∣ d := Finset.dvd_prod_of_mem _ hx
  have aux (q : ℚ) (hq : q.den ∣ d) : ∃ k : ℤ, (d:ℚ)*q = (k:ℚ) := by
    obtain ⟨k,hk⟩ := hq
    refine ⟨(k:ℤ)*q.num, ?_⟩
    have h₁ : (q.den:ℚ)*q = q.num := by
      have hn : (q.den:ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos q).ne'
      rw [mul_comm]
      exact (eq_div_iff hn).mp (Rat.num_div_den q).symm
    rw [hk]
    push_cast
    rw [mul_comm (q.den:ℚ), mul_assoc, h₁]
  obtain ⟨u,hu⟩ := aux (x.1+x.2) ((dvd_mul_right _ _).trans hdd)
  obtain ⟨v,hv⟩ := aux (x.1-x.2) ((dvd_mul_left _ _).trans hdd)
  exact ⟨(u,v), Prod.ext hu hv⟩
noncomputable def tr (B : Finset QP) (x : QP) : Finset QP := B.map (Equiv.addRight (-x)).toEmbedding
@[simp] lemma mem_tr {B : Finset QP} {x z : QP} : z ∈ tr B x ↔ z+x ∈ B := by
  rw [tr, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    change a + -x = z at h
    rw [← h]
    simpa using ha
  · intro h
    exact ⟨z+x, h, by change (z+x)+(-x)=z; simp⟩
@[simp] lemma card_tr (B : Finset QP) (x : QP) : (tr B x).card = B.card := by simp [tr]
noncomputable def co (B : Finset QP) (x : QP) : ℝ := ((B ∩ tr B x).card : ℝ)/B.card
lemma co_eq (B : Finset QP) (x y : QP) : co B (x-y) = ((tr B y ∩ tr B x).card : ℝ)/B.card := by
  have h : tr B y ∩ tr B x = tr (B ∩ tr B (x-y)) y := by
    ext z
    simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  simp [co, h]
lemma co_symm (B : Finset QP) (x : QP) : co B (-x) = co B x := by
  have h := co_eq B 0 x
  rw [Finset.inter_comm] at h
  simpa using h.trans (co_eq B x 0).symm
lemma co_range (B : Finset QP) (x : QP) : co B x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold co
    positivity
  · unfold co
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast card_le_card (inter_subset_left (s₁ := B) (s₂ := tr B x))

set_option maxHeartbeats 600000 in
lemma scaled_crop {δ : ℝ} (hδ : 0 < δ) (S : Finset QP)
    (hf : ∀ d : ℤ, 0 < d → ∃ A : Set ZP, δ < OMA.S_arxiv_2308_16885.upperBoxDensity A ∧
      ∀ p ∈ A, ∀ q ∈ A, (p.1-q.1)^2 - (p.2-q.2)^2 ≠ (2*d)^2) :
    ∃ B T : Finset QP, B.Nonempty ∧ δ/4 ≤ (B.card:ℝ)/T.card ∧
      (∀ x ∈ S, tr B x ⊆ T) ∧ (∀ x : QP, x.1*x.2=1 → co B x=0) := by
  classical
  obtain ⟨d,hd,hS⟩ := scale_int S
  obtain ⟨A,hA,ha⟩ := hf d hd
  choose z hz using hS
  let L := ∑ x ∈ S.attach, ((z x.1 x.2).1.natAbs + (z x.1 x.2).2.natAbs)
  obtain ⟨n,hn,hnA⟩ := big_crop hA L
  let E : ZP ↪ QP := ⟨enc d, encEmb hd.ne'⟩
  let B := (crop A n).map E
  let T := (box (2*n)).map E
  have hnA' := (lt_div_iff₀ (by positivity : 0 < (2*(n:ℝ)+1)^2)).mp hnA
  have hpos : (0:ℝ) < (crop A n).card := lt_trans (by positivity) hnA'
  refine ⟨B,T,?_,?_,?_,?_⟩
  · apply card_pos.mp
    simp only [B,card_map]
    exact_mod_cast hpos
  · simp only [B,T,card_map,boxcard,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    apply (le_div_iff₀ (by positivity)).mpr
    have hle : (2*(2*(n:ℝ))+1)^2 ≤ 4*(2*(n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hh := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ δ/4)
    linarith
  · intro x hx y hy
    obtain ⟨p,hp,heq⟩ := Finset.mem_map.mp (mem_tr.mp hy)
    have he : y = E (p-z x hx) := by
      have hy' : y = E p - x := by rw [heq]; abel
      rw [hy']
      apply decod_inj hd.ne'
      rw [decod_sub, hz x hx]
      change decod d (enc d p) - _ = decod d (enc d (p-z x hx))
      simp only [decod_enc hd.ne']
      ext <;> simp [zRat]
    rw [he]
    apply Finset.mem_map.mpr
    refine ⟨_,?_,rfl⟩
    have hL : (z x hx).1.natAbs + (z x hx).2.natAbs ≤ L :=
      single_le_sum (f := fun x : ↥S => (z x.1 x.2).1.natAbs + (z x.1 x.2).2.natAbs)
        (fun _ _ => Nat.zero_le _) (mem_attach _ ⟨x,hx⟩)
    have hp' := (crop_mem hp).1
    simp only [box, Finset.mem_product, Finset.mem_Icc] at hp' ⊢
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hp'
    simp only [Prod.fst_sub, Prod.snd_sub, Nat.cast_mul, Nat.cast_ofNat]
    have h5 := Int.le_natAbs (a := (z x hx).1)
    have h6 := Int.le_natAbs (a := -(z x hx).1)
    have h7 := Int.le_natAbs (a := (z x hx).2)
    have h8 := Int.le_natAbs (a := -(z x hx).2)
    rw [Int.natAbs_neg] at h6 h8
    omega
  · intro x hx
    suffices B ∩ tr B x = ∅ by simp [co,this]
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨p,hp,hp'⟩ := Finset.mem_map.mp (mem_inter.mp hy).1
    obtain ⟨q,hq,hq'⟩ := Finset.mem_map.mp (mem_tr.mp (mem_inter.mp hy).2)
    have hpq : enc d q - enc d p = x := by
      change enc d p = y at hp'
      change enc d q = y+x at hq'
      rw [hq',hp']
      abel
    have hh := congrArg (decod d) hpq
    rw [decod_sub,decod_enc hd.ne',decod_enc hd.ne'] at hh
    have hf := congrArg Prod.fst hh
    have hg := congrArg Prod.snd hh
    simp only [Prod.fst_sub, Prod.snd_sub, decod, zRat] at hf hg
    apply ha q (crop_mem hq).2 p (crop_mem hp).2
    have ho : ((q.1:ℚ)-(p.1:ℚ))^2 - ((q.2:ℚ)-(p.2:ℚ))^2 = (2*(d:ℚ))^2 := by
      rw [hf,hg]
      linear_combination 4*(d:ℚ)^2 * hx
    exact_mod_cast ho

lemma quad (B T : Finset QP) (hB : B.Nonempty) {e : ℝ} (he : e ≤ (B.card : ℝ)/T.card)
    {ι : Type} (s : Finset ι) (x : ι → QP) (a : ι → ℝ) (ht : ∀ i ∈ s, tr B (x i) ⊆ T) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * (co B (x i - x j) - e) := by
  classical
  let g (z : QP) (i : ι) : ℝ := if z ∈ tr B (x i) then a i else 0
  have hcard (i : ι) (hi : i ∈ s) : ∑ z ∈ T, g z i = B.card * a i := by
    have hf : T.filter (fun z => z ∈ tr B (x i)) = tr B (x i) := by
      ext z
      exact ⟨fun hz => (mem_filter.mp hz).2, fun hz => mem_filter.mpr ⟨ht i hi hz, hz⟩⟩
    simp only [g, ← sum_filter, hf, sum_const, card_tr, nsmul_eq_mul]
  have hprod (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      ∑ z ∈ T, g z i * g z j = (tr B (x j) ∩ tr B (x i)).card * (a i * a j) := by
    have hf : T.filter (fun z => z ∈ tr B (x j) ∩ tr B (x i)) = tr B (x j) ∩ tr B (x i) := by
      ext z
      exact ⟨fun hz => (mem_filter.mp hz).2, fun hz => mem_filter.mpr ⟨ht j hj (mem_inter.mp hz).1, hz⟩⟩
    calc
      _ = ∑ z ∈ T, if z ∈ tr B (x j) ∩ tr B (x i) then (a i * a j) else 0 := by
        apply sum_congr rfl
        intro z _
        by_cases h₁ : z ∈ tr B (x i) <;> by_cases h₂ : z ∈ tr B (x j) <;> simp [-mem_tr, g, h₁, h₂]
      _ = _ := by rw [← sum_filter, hf]; simp
  let S := ∑ i ∈ s, a i
  let G (z : QP) := ∑ i ∈ s, g z i
  have hG : ∑ z ∈ T, G z = B.card * S := by
    simp only [G, S, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl hcard
  have hpp : ∑ i ∈ s, ∑ j ∈ s, a i * a j * co B (x i - x j) = (∑ z ∈ T, G z ^ 2)/B.card := by
    simp only [G, pow_two, mul_sum, sum_mul]
    rw [Finset.sum_comm (s := T) (t := s), sum_div]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro j hj
    rw [co_eq, hprod j i hj hi, Finset.inter_comm (tr B (x i)) (tr B (x j))]
    ring
  by_cases hs : s.Nonempty
  · have hTT : (0:ℝ) < T.card := by
      obtain ⟨i, hi⟩ := hs
      obtain ⟨z,hz⟩ := hB
      have : z-x i ∈ tr B (x i) := by simpa using hz
      exact_mod_cast (card_pos.mpr ⟨_, ht i hi this⟩)
    have hh : (∑ z ∈ T, G z)^2 ≤ T.card * ∑ z ∈ T, G z^2 := sq_sum_le_card_mul_sum_sq
    rw [hG] at hh
    have hmid : (B.card : ℝ)/T.card * S^2 ≤ (∑ z ∈ T, G z^2)/B.card := by
      apply (le_div_iff₀ (by exact_mod_cast hB.card_pos)).mpr
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply (div_le_iff₀ hTT).mpr
      nlinarith only [hh]
    have hww : ∑ i ∈ s, ∑ j ∈ s, a i * a j * e = e*S^2 := by simp [S, pow_two, mul_sum, mul_comm]
    simp only [mul_sub, sum_sub_distrib, hpp, hww]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right he (sq_nonneg S)).trans hmid)
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp

lemma exists_good {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hf : ∀ d : ℤ, 0 < d → ∃ A : Set ZP, δ < OMA.S_arxiv_2308_16885.upperBoxDensity A ∧
      ∀ p ∈ A, ∀ q ∈ A, (p.1-q.1)^2 - (p.2-q.2)^2 ≠ (2*d)^2) : ∃ C, Good (δ/4) C := by
  classical
  choose B T hB hBT hT hzero using fun S => scaled_crop hδ S hf
  let u := Ultrafilter.of (atTop : Filter (Finset QP))
  let f (S : Finset QP) (x : QP) := co (B S) x - δ/4
  let C (x : QP) := (u : Filter (Finset QP)).limUnder (fun S => f S x)
  have hbound (S : Finset QP) (x : QP) : f S x ∈ Set.Icc (-1:ℝ) 1 := by
    exact ⟨by dsimp [f]; linarith [(co_range (B S) x).1], by dsimp [f]; linarith [(co_range (B S) x).2]⟩
  have hc (x : QP) : Tendsto (fun S => f S x) (u : Filter (Finset QP)) (𝓝 (C x)) := ulim u (Eventually.of_forall fun S => hbound S x)
  refine ⟨C, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun x => isClosed_Icc.mem_of_tendsto (hc x) (Eventually.of_forall fun S => hbound S x)
  · intro x
    exact tendsto_nhds_unique_of_eventuallyEq (hc (-x)) (hc x) (Eventually.of_forall fun S => by simp [f,co_symm])
  · intro ι s x a
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hc (x i - x j)))
    apply (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop (s.image x)] with S hS
    exact quad _ _ (hB S) (hBT S) s x a (fun i hi => hT S _ (hS (mem_image_of_mem _ hi)))
  · intro x hx
    apply le_of_tendsto (hc x)
    exact Eventually.of_forall fun S => by simp [f,hzero S x hx]
end OMA.SpaceProof

open OMA.SpaceProof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_16885.main := by
  intro ε hε
  by_contra! hc
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hf (d : ℤ) (hd : 0 < d) : ∃ A : Set ZP, δ < OMA.S_arxiv_2308_16885.upperBoxDensity A ∧
      ∀ p ∈ A, ∀ q ∈ A, (p.1-q.1)^2 - (p.2-q.2)^2 ≠ (2*d)^2 := by
    obtain ⟨A,hA,hAp⟩ := hc (2*d) (by positivity)
    refine ⟨A,(min_le_left ε 1).trans_lt hA,?_⟩
    intro p hp q hq
    exact hAp p q hp hq
  obtain ⟨C,hC⟩ := exists_good hδ (min_le_right ε 1) hf
  obtain ⟨D,hD,hI⟩ := allInv hC
  exact inv_impossible (by positivity) hD hI
