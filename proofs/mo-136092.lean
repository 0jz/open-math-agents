import OMAStatements.S_mo_136092

open Filter Matrix
open scoped Topology
open OMA.S_mo_136092

namespace OMA.M136092

abbrev q0 : BinaryForm := (0,1,0)

lemma eval_bin (a b c : ℤ) (v : Fin 2 → ℤ) :
    form ℤ (a,b,c) v = a*(v 0)^2+b*(v 0)*(v 1)+c*(v 1)^2 := by
  change Matrix.toLinearMap₂' ℤ (!![a,b;0,c]) v v = _
  rw [Matrix.toLinearMap₂'_apply]
  simp [Fin.sum_univ_two]
  ring

set_option maxHeartbeats 1000000 in
lemma compose {q r s : BinaryForm} (hqr : ProperEquivalent ℤ q r)
    (hrs : ProperEquivalent ℤ r s) : ProperEquivalent ℤ q s := by
  obtain ⟨A,hA⟩ := hqr
  obtain ⟨B,hB⟩ := hrs
  refine ⟨B*A, fun v => ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
  exact (hA v).trans (hB ((A : Matrix (Fin 2) (Fin 2) ℤ).mulVec v))

lemma symm {q r : BinaryForm} (hqr : ProperEquivalent ℤ q r) : ProperEquivalent ℤ r q := by
  obtain ⟨A,hA⟩ := hqr
  refine ⟨A⁻¹, fun v => ?_⟩
  rw [hA, Matrix.mulVec_mulVec]
  have h : (A : Matrix (Fin 2) (Fin 2) ℤ) * (↑(A⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    change (↑(A*A⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) = _
    simp
  rw [h, Matrix.one_mulVec]

lemma basis_of_disc (a b c : ℤ) (hd : b^2-4*a*c = 1) :
    ∃ u v s t : ℤ, u*t-v*s = 1 ∧ a*u^2+b*u*v+c*v^2 = 0 := by
  by_cases ha : a = 0
  · refine ⟨1,0,0,1,by norm_num,by simp [ha]⟩
  let i : ℤ := 1-b
  let j : ℤ := 2*a
  have hj : j ≠ 0 := mul_ne_zero (by decide) ha
  let g := i.gcd j
  have hg : 0 < g := Nat.pos_of_ne_zero (fun hz => hj ((Int.gcd_eq_zero_iff.mp hz).2))
  let u := i / (g : ℤ)
  let v := j / (g : ℤ)
  have hu : u * (g : ℤ) = i := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hv : v * (g : ℤ) = j := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have huv : u.gcd v = 1 := Int.gcd_div_gcd_div_gcd hg
  have hbez := Int.gcd_eq_gcd_ab u v
  rw [huv, Nat.cast_one] at hbez
  refine ⟨u,v,-(u.gcdB v),u.gcdA v,by linarith,?_⟩
  have h0 : a*i^2 + b*i*j + c*j^2 = 0 := by
    dsimp [i,j]
    linear_combination -a * hd
  have h1 : (a*u^2+b*u*v+c*v^2)* (g : ℤ)^2 = 0 := by
    calc
      _ = a*(u*(g : ℤ))^2+b*(u*(g : ℤ))*(v*(g : ℤ))+c*(v*(g : ℤ))^2 := by ring
      _ = 0 := by rw [hu,hv,h0]
  exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ (by exact_mod_cast hg.ne'))

lemma eq_xy (q : BinaryForm) (hd : discriminant q = 1) : ProperEquivalent ℤ q0 q := by
  rcases q with ⟨a,b,c⟩
  change b^2-4*a*c = 1 at hd
  obtain ⟨u,v,s,t,hdet,hzero⟩ := basis_of_disc a b c hd
  let B := 2*a*u*s + b*(u*t+v*s) + 2*c*v*t
  let C := a*s^2 + b*s*t + c*t^2
  have he (x y : ℤ) :
      a*(u*x+s*y)^2+b*(u*x+s*y)*(v*x+t*y)+c*(v*x+t*y)^2 = B*x*y+C*y^2 := by
    dsimp [B,C]
    linear_combination x^2 * hzero
  have hB : B^2 = 1 := by
    calc
      B^2 = (b^2-4*a*c)*(u*t-v*s)^2 + 4*(a*u^2+b*u*v+c*v^2)*C := by dsimp [B,C]; ring
      _ = 1 := by simp [hd,hdet,hzero]
  have hsign : B = 1 ∨ B = -1 := by
    have hz : (B-1)*(B+1)=0 := by linear_combination hB
    rcases mul_eq_zero.mp hz with h | h <;> omega
  rcases hsign with h | h
  · refine ⟨⟨!![u,s-u*C;v,t-v*C], by rw [Matrix.det_fin_two]; simp; linear_combination hdet⟩, fun w => ?_⟩
    have hh := he (w 0 - C*w 1) (w 1)
    rw [h] at hh
    rw [eval_bin,eval_bin]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -hh
  · refine ⟨⟨!![u*C+s,-u;v*C+t,-v], by rw [Matrix.det_fin_two]; simp; linear_combination hdet⟩, fun w => ?_⟩
    have hh := he (-w 1+C*w 0) (w 0)
    rw [h] at hh
    rw [eval_bin,eval_bin]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -hh

lemma one_class : OneClassPerGenus 1 := by
  intro q r _ _ hq hr _
  exact compose (symm (eq_xy q hq)) (eq_xy r hr)

@[simp] lemma eval_xy (x y : ℤ) : form ℤ q0 ![x,y] = x*y := by
  simp [eval_bin]

lemma box_mem (B : ℕ) (x y : ℤ) : (x,y) ∈ box B ↔ x.natAbs ≤ B ∧ y.natAbs ≤ B := by
  simp only [box, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
  omega

lemma max_xy (B : ℕ) : boxMaximum q0 B = B^2 := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := (box_mem B x y).mp h
    rw [eval_xy,Int.natAbs_mul,pow_two]
    exact Nat.mul_le_mul hx hy
  · have h : ((B : ℤ),(B : ℤ)) ∈ box B := by simp [box_mem]
    have hh := Finset.le_sup (f := fun v : ℤ × ℤ => (form ℤ q0 ![v.1,v.2]).natAbs) h
    simpa [Int.natAbs_mul, pow_two, boxMaximum] using hh

lemma rep_xy (N : ℕ) : representedPrimes q0 N = Nat.primesLE N := by
  classical
  ext p
  simp only [representedPrimes, Finset.mem_filter]
  exact ⟨And.left, fun h => ⟨h,p,1,by simp⟩⟩

lemma boxed_le (B N : ℕ) : boxedPrimes q0 B N ⊆ Nat.primesLE B := by
  classical
  intro p hp
  obtain ⟨hp,⟨x,y⟩,hv,he⟩ := Finset.mem_filter.mp hp
  rw [eval_xy] at he
  have hab := congrArg Int.natAbs he
  simp only [Int.natAbs_natCast, Int.natAbs_mul] at hab
  have hp' := (Nat.mem_primesLE.mp hp).2
  have hpx : x.natAbs ∣ p := ⟨y.natAbs, hab⟩
  have ⟨hx,hy⟩ := (box_mem B x y).mp hv
  rcases hp'.eq_one_or_self_of_dvd _ hpx with h | h
  · rw [h,one_mul] at hab
    exact Nat.mem_primesLE.mpr ⟨hab ▸ hy,hp'⟩
  · exact Nat.mem_primesLE.mpr ⟨h ▸ hx,hp'⟩

lemma lower_pi (k : ℕ) : k ≤ Nat.primeCounting (2^k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (2^k) (by positivity)
    have hsub : Nat.primesLE (2^k) ⊆ Nat.primesLE (2^(k+1)) := Nat.primesLE_mono (by rw [pow_succ]; omega)
    have hpIn : p ∈ Nat.primesLE (2^(k+1)) := Nat.mem_primesLE.mpr ⟨by rw [pow_succ]; omega,hp⟩
    have hpNot : p ∉ Nat.primesLE (2^k) := fun h => (not_le_of_gt h₁) (Nat.mem_primesLE.mp h).1
    have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun h => hpNot (h ▸ hpIn)⟩)
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc
    omega

lemma no_pi (h : Tendsto (fun B : ℕ => ((boxedPrimes q0 B (boxMaximum q0 B)).card : ℝ) /
    Nat.primeCounting (boxMaximum q0 B)) atTop (𝓝 1)) : False := by
  have he : ∀ᶠ B : ℕ in atTop, (2/3 : ℝ) < (Nat.primeCounting B : ℝ) / Nat.primeCounting (B^2) := by
    filter_upwards [h.eventually (Ioi_mem_nhds (show (2/3 : ℝ) < 1 by norm_num))] with B hB
    have hcard := Finset.card_le_card (boxed_le B (boxMaximum q0 B))
    rw [Nat.primesLE_card_eq_primeCounting] at hcard
    rw [max_xy] at hB hcard
    exact hB.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  let m := max M 2
  have hm : 2 ≤ m := le_max_right _ _
  have hmM : M ≤ m := le_max_left _ _
  have hstep (B : ℕ) (hB : m ≤ B) : (Nat.primeCounting (B^2) : ℝ) ≤ (3/2 : ℝ) * Nat.primeCounting B := by
    have hpos : (0 : ℝ) < Nat.primeCounting (B^2) := by
      have htwo : 2 ≤ B^2 := by rw [pow_two]; exact (hm.trans hB).trans (Nat.le_mul_of_pos_right _ (by omega))
      have h1 : 1 ≤ Nat.primeCounting (B^2) := (lower_pi 1).trans (Nat.monotone_primeCounting htwo)
      exact_mod_cast (show 0 < Nat.primeCounting (B^2) by omega)
    have hh := (lt_div_iff₀ hpos).mp (hM B (hmM.trans hB))
    linarith
  have hupper (k : ℕ) : (Nat.primeCounting (m^(2^k)) : ℝ) ≤ (3/2 : ℝ)^k * Nat.primeCounting m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (2 : ℕ), pow_mul, pow_succ (3/2 : ℝ)]
      have hk : 0 < (2 : ℕ)^k := by positivity
      have hm' : m ≤ m^(2^k) := by simpa using (Nat.pow_le_pow_right (by omega : 0 < m) hk)
      calc
        _ ≤ (3/2 : ℝ) * Nat.primeCounting (m^(2^k)) := hstep _ hm'
        _ ≤ _ := by
          rw [mul_comm ((3/2 : ℝ)^k) (3/2),mul_assoc]
          exact mul_le_mul_of_nonneg_left ih (by norm_num)
  have hlower (k : ℕ) : (2 : ℝ)^k ≤ Nat.primeCounting (m^(2^k)) := by
    exact_mod_cast ((lower_pi (2^k)).trans (Nat.monotone_primeCounting (Nat.pow_le_pow_left hm _)))
  have hle (k : ℕ) : 1 ≤ (3/4 : ℝ)^k * Nat.primeCounting m := by
    have hh := (hlower k).trans (hupper k)
    have hp : 0 < (2 : ℝ)^k := by positivity
    have hh' := (le_div_iff₀ hp).mpr (show 1 * (2 : ℝ)^k ≤ _ by simpa using hh)
    rw [mul_div_right_comm, ← div_pow] at hh'
    norm_num at hh' ⊢
    exact hh'
  have ht : Tendsto (fun k : ℕ => (3/4 : ℝ)^k * Nat.primeCounting m) atTop (𝓝 (0 * Nat.primeCounting m)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at ht
  have hbad : (1 : ℝ) ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hle)
  norm_num at hbad

lemma rep_limit : Tendsto (fun N : ℕ => ((representedPrimes q0 N).card : ℝ) /
    Nat.primeCounting N) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  rw [rep_xy, Nat.primesLE_card_eq_primeCounting, div_self]
  exact_mod_cast (show Nat.primeCounting N ≠ 0 from fun h => by
    have := Nat.primeCounting_eq_zero_iff.mp h
    omega)

end OMA.M136092

open OMA.M136092

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136092.main) := by
  intro h
  obtain ⟨L,hbox,hrep⟩ := h q0 1 (by decide) (by decide) (by unfold Primitive; decide) one_class
  have hL : L = 1 := tendsto_nhds_unique hrep rep_limit
  subst L
  exact no_pi hbox