import OMAReductions.R_oeis_a275345_R3
import Mathlib

/-!
# Comparison of spectral radii by ordered-factorization counts

A strict divisor-chain polynomial gives an explicit Perron root equation.
At a positive argument it is a geometric weighted sum of the numbers of
ordered factorizations with a fixed number of slots. Termwise domination
with one strict term therefore forces distinct radii. Two applications are
strict increase on proper multiples and strict increase when one exponent
is transferred from a larger prime exponent to a smaller one.
-/

namespace DivisorSpectrum
open ArithmeticFunction Polynomial
open scoped zeta

/-- Ordered factorizations with `k+1` slots, expressed in prime exponents. -/
def count (s : Multiset ℕ) (k : ℕ) : ℕ :=
  (s.map (fun e => (e+k).choose k)).prod

theorem zeta_power_prime {p : ℕ} (hp : p.Prime) (k e : ℕ) :
    (ζ ^ (k+1)) (p^e) = (e+k).choose k := by
  induction k generalizing e with
  | zero => simp [zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    rw [pow_succ _ (k+1), mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simpa [ih, Nat.add_assoc] using Nat.sum_range_add_choose e k

def sig (n : ℕ) : Multiset ℕ := n.primeFactors.val.map n.factorization

theorem zeta_power (n : ℕ) (hn : n ≠ 0) (k : ℕ) : (ζ^(k+1)) n = count (sig n) k := by
  rw [(isMultiplicative_zeta.pow (k := k+1)).multiplicative_factorization _ hn]
  unfold count sig
  rw [Multiset.map_map]
  exact Finset.prod_congr n.support_factorization (fun _ h => zeta_power_prime (Nat.prime_of_mem_primeFactors h) _ _)

private theorem count_pos (s : Multiset ℕ) (k : ℕ) : 0 < count s k := by
  induction s using Multiset.induction_on with
  | empty => simp [count]
  | cons e s ih => simpa only [count,Multiset.map_cons,Multiset.prod_cons] using Nat.mul_pos (Nat.choose_pos (Nat.le_add_left k e)) ih

private theorem count_pad (s : Multiset ℕ) (a k : ℕ) :
    count (s + Multiset.replicate a 0) k = count s k := by simp [count]

end DivisorSpectrum



namespace DivisorChains
open Matrix Polynomial
noncomputable section

/-- A chain of strict divisors ending at `n` contributes `X` for each step. -/
def chains (n : ℕ) : ℕ[X] := (if n=1 then 1 else 0) + X *
  ∑ d ∈ n.properDivisors.attach, chains d.val
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.property).2

theorem chains_eq (n : ℕ) : chains n = (if n=1 then 1 else 0) + X * ∑ d ∈ n.properDivisors, chains d := by
  rw [chains,Finset.sum_attach]

@[simp] theorem chains_one : chains 1 = 1 := by rw [chains_eq]; simp

private theorem eval_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ[X]) :
    p.eval₂ (Nat.castRingHom ℝ) x ≤ p.eval₂ (Nat.castRingHom ℝ) y := by
  rw [eval₂_eq_sum,eval₂_eq_sum]; apply Finset.sum_le_sum
  intro i _; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (Nat.cast_nonneg _)

private theorem eval_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℕ[X]) :
    0 ≤ p.eval₂ (Nat.castRingHom ℝ) x := by
  rw [eval₂_eq_sum]; apply Finset.sum_nonneg; intro i _; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

private theorem lower {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1<n) :
    x ≤ (chains n).eval₂ (Nat.castRingHom ℝ) x := by
  rw [chains_eq,if_neg hn.ne',zero_add,eval₂_mul,eval₂_X,eval₂_finsetSum]
  calc
    x = x * (chains 1).eval₂ (Nat.castRingHom ℝ) x := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => eval_nonneg hx (chains i))
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)) hx

private theorem chain_dvd_lt {m n : ℕ} (hm : 1 < m) (hd : m ∣ n) (hmn : m < n) {x : ℝ} (hx : 0<x) :
    (chains m).eval₂ (Nat.castRingHom ℝ) x < (chains n).eval₂ (Nat.castRingHom ℝ) x := by
  have sub : m.properDivisors ⊆ n.properDivisors := by
    intro d dh; obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp dh; exact Nat.mem_properDivisors.mpr ⟨dv.trans hd,lt.trans hmn⟩
  have ins : insert m m.properDivisors ⊆ n.properDivisors := Finset.insert_subset (Nat.mem_properDivisors.mpr ⟨hd,hmn⟩) sub
  have neq : m ∉ m.properDivisors := by simp [Nat.mem_properDivisors]
  let F (i : ℕ) := (chains i).eval₂ (Nat.castRingHom ℝ) x
  have hpos : 0 < F m := lt_of_lt_of_le hx (lower hx.le hm)
  have le := Finset.sum_le_sum_of_subset_of_nonneg ins (f:=F) (fun d _ _ => eval_nonneg hx.le (chains d))
  rw [Finset.sum_insert neq] at le
  rw [chains_eq m,chains_eq n,if_neg hm.ne',if_neg (hm.trans hmn).ne',zero_add,zero_add,eval₂_mul,eval₂_mul,eval₂_X,eval₂_finsetSum,eval₂_finsetSum]
  apply mul_lt_mul_of_pos_left _ hx
  change (∑ d ∈ m.properDivisors,F d) < ∑ d ∈ n.properDivisors,F d
  linarith

end
end DivisorChains
namespace DivisorChains
open Matrix Polynomial
noncomputable section

abbrev G {K : Type*} [CommSemiring K] (n : ℕ) (y : K) := (chains n).eval₂ (Nat.castRingHom K) y

def B (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if j.val + 1 = n then (if i.val = 0 then 1 else 0)
  else if j.val + 1 ∣ i.val + 1 then 1 else 0

private def Cmat (n : ℕ) (z : ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun i j =>
  (if i=j then z-1 else 0) - (if j.val+1 ∈ (i.val+1).properDivisors then 1 else 0)
private def atom {n : ℕ} (a i : Fin (n+1)) : ℂ := if i=a then 1 else 0

private theorem rec_finite {n : ℕ} (i : Fin (n+1)) (y : ℂ) :
    G (i.val+1) y = atom 0 i + y*∑ j : Fin (n+1), (if j.val+1 ∈ (i.val+1).properDivisors then G (j.val+1) y else 0) := by
  have ss : (∑ j : Fin (n+1), if j.val+1 ∈ (i.val+1).properDivisors then G (j.val+1) y else 0) = ∑ d ∈ (i.val+1).properDivisors,G d y := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun (j : Fin (n+1)) _ => j.val+1)
    · intro j hj; simpa using hj
    · intro a _ b _ hab; apply Fin.ext; omega
    · intro a ha
      obtain ⟨hd,hlt⟩ := Nat.mem_properDivisors.mp ha
      have ha' := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
      refine ⟨⟨a-1,by omega⟩,?_,by dsimp; omega⟩
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      change a-1+1 ∈ (i.val+1).properDivisors; rwa [Nat.sub_add_cancel ha']
    · intro _ _; rfl
  rw [ss]; unfold G; rw [chains_eq (i.val+1),eval₂_add,eval₂_mul,eval₂_X,eval₂_finsetSum]
  by_cases h : i=0
  · subst i; simp [atom]
  · have hi : i.val ≠ 0 := fun h' => h (Fin.ext h'); simp [atom,h,hi]

private theorem resolvent {n : ℕ} (z : ℂ) (hz : z ≠ 1) :
    Cmat n z *ᵥ (fun i => G (i.val+1) (z-1)⁻¹) = (z-1) • atom 0 := by
  funext i
  simp only [mulVec, dotProduct,Cmat, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true,Pi.smul_apply,smul_eq_mul]
  rw [rec_finite i (z-1)⁻¹]
  field_simp [sub_ne_zero.mpr hz]; ring

private theorem last_col {n : ℕ} (z : ℂ) : Cmat n z *ᵥ atom (Fin.last n) = (z-1) • atom (Fin.last n) := by
  funext i
  simp only [mulVec,dotProduct,atom,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Pi.smul_apply,smul_eq_mul,Cmat]
  have nh : ¬ (Fin.last n).val+1 ∈ (i.val+1).properDivisors := by
    intro h; have hh := (Nat.mem_properDivisors.mp h).2; change n+1 < i.val+1 at hh; omega
  rw [if_neg nh]; split_ifs <;> simp

private theorem det_base (n : ℕ) (z : ℂ) : (Cmat n z).det = (z-1)^(n+1) := by
  have low : (Cmat n z).IsLowerTriangular := by
    intro i j h
    have hne : i ≠ j := ne_of_lt h
    have hd : ¬ j.val+1 ∈ (i.val+1).properDivisors := by intro hf; have := (Nat.mem_properDivisors.mp hf).2; change i.val < j.val at h; omega
    simp [Cmat,hne,hd]
  rw [det_of_isLowerTriangular _ low]; simp [Cmat,Nat.mem_properDivisors]

private theorem pencil (n : ℕ) (z : ℂ) : Matrix.scalar (Fin (n+1)) z - B (n+1) =
    (Cmat n z).updateCol (Fin.last n) (fun i => z*atom (Fin.last n) i - atom 0 i) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.updateCol_apply]
  by_cases hj : j=Fin.last n
  · subst j
    have hz : i = 0 ↔ i.val = 0 := ⟨fun h => h ▸ rfl,fun h => Fin.ext h⟩
    by_cases h : i=Fin.last n <;> by_cases he : i.val=0 <;> simp [B,atom,h,he,hz]
  · have hv : j.val ≠ n := fun h => hj (Fin.ext h)
    rw [if_neg hj]
    by_cases he : i=j
    · subst i; simp [B,hv,Cmat,Nat.mem_properDivisors]
    · have hp : j.val+1 ∈ (i.val+1).properDivisors ↔ j.val+1 ∣ i.val+1 := by
        rw [Nat.mem_properDivisors]; refine ⟨And.left,fun hd => ⟨hd,?_⟩⟩
        have := Nat.le_of_dvd (Nat.succ_pos _) hd
        have hne : i.val ≠ j.val := fun h => he (Fin.ext h); omega
      simp [B,hv,Cmat,he,hp]

/-- The non-unit eigenvalues satisfy the ordered-factorization equation. -/
theorem root_eq (n : ℕ) (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    z ∈ spectrum ℂ (B n) ↔ z = G n (z-1)⁻¹ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let j := Fin.last n
  let v : Fin (n+1) → ℂ := z • atom j - (fun i => G (i.val+1) (z-1)⁻¹)
  have hv : Cmat n z *ᵥ v = (z-1) • (fun i => z*atom j i - atom 0 i) := by
    rw [show v = _ from rfl, mulVec_sub, mulVec_smul, resolvent z hz,last_col]
    ext i; simp [Pi.smul_apply,smul_eq_mul]; ring
  have hc : (fun k => ∑ i, v i • Cmat n z k i) = Cmat n z *ᵥ v := by
    funext k; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
  have eq := det_updateCol_sum (Cmat n z) j v
  rw [hc,hv,det_updateCol_smul,det_base] at eq
  rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly,pencil]
  change ((Cmat n z).updateCol j _).det = 0 ↔ _
  have hnon := sub_ne_zero.mpr hz
  rw [← mul_right_inj' hnon,mul_zero]
  change (z-1) * ((Cmat n z).updateCol j (fun i => z*atom j i - atom 0 i)).det = 0 ↔ _
  rw [eq, smul_eq_mul,mul_eq_zero,or_iff_left (pow_ne_zero _ hnon)]
  simp [v, j, atom, smul_eq_mul,sub_eq_zero]

end
end DivisorChains
namespace DivisorChains
open Matrix Polynomial
open scoped NNReal ENNReal
noncomputable section

private theorem root_exists {n : ℕ} (hn : 1<n) : ∃ r : ℝ, 0<r ∧ G n r = 1+r⁻¹ := by
  let f : ℝ → ℝ := fun x => x*G n x - (1+x)
  have hc : Continuous f := (continuous_id.mul ((chains n).continuous_eval₂ (Nat.castRingHom ℝ))).sub (continuous_const.add continuous_id)
  have hhi := lower (by norm_num : (0:ℝ) ≤ 2) hn
  have range : (0:ℝ) ∈ Set.Ioo (f 0) (f 2) := by change _ < _ ∧ _ < _; dsimp [f,G] at *; constructor <;> linarith
  obtain ⟨r,⟨hr,_⟩,eq⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 2) hc.continuousOn range
  refine ⟨r,hr,?_⟩; dsimp [f] at eq; field_simp; linarith

private theorem norm_G (n : ℕ) (z : ℂ) : ‖G n z‖ ≤ G n ‖z‖ := by
  unfold G; rw [eval₂_eq_sum,eval₂_eq_sum]
  apply le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => ?_))
  simp [norm_pow]

private theorem ofReal_G (n : ℕ) (x : ℝ) : (↑(G n x) : ℂ) = G n (x:ℂ) := by
  unfold G; rw [eval₂_eq_sum,eval₂_eq_sum]; simp [Polynomial.sum]

theorem real_radius {n : ℕ} (hn : 1<n) {r : ℝ} (hr : 0<r) (eq : G n r=1+r⁻¹) :
    spectralRadius ℂ (B n) = ENNReal.ofReal (1+r⁻¹) := by
  let L : ℝ := 1+r⁻¹
  have hl : 1<L := by dsimp [L]; linarith [inv_pos.mpr hr]
  have ir : (((L:ℂ)-1)⁻¹) = (r:ℂ) := by simp [L]
  have hmem : (L:ℂ) ∈ spectrum ℂ (B n) := by
    rw [root_eq _ (by omega) (by exact_mod_cast hl.ne'),ir, ← ofReal_G]
    exact congrArg Complex.ofReal eq.symm
  have hnorm : (‖(L:ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal L := by
    change ‖(L:ℂ)‖ₑ = _; rw [← ofReal_norm]; simp [abs_of_pos (by linarith : 0<L)]
  apply le_antisymm _ (hnorm ▸ (le_iSup_of_le (L:ℂ) (le_iSup_of_le hmem le_rfl) : _ ≤ spectralRadius ℂ (B n)))
  refine iSup_le (fun z => iSup_le (fun hz => ?_))
  change ‖z‖ₑ ≤ _; rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
  by_contra! hbig
  have hz1 : z ≠ 1 := by rintro rfl; simp at hbig; linarith
  have hs := norm_sub_norm_le z (1:ℂ); rw [norm_one] at hs
  have hs' : r⁻¹ < ‖z-1‖ := by linarith
  have hnormlt : ‖(z-1)⁻¹‖ ≤ r := by
    rw [norm_inv]; exact ((inv_lt_comm₀ (lt_trans (inv_pos.mpr hr) hs') hr).mpr hs').le
  have eqz := (root_eq n (by omega) hz1).mp hz
  have bound := (norm_G n (z-1)⁻¹).trans (eval_le (norm_nonneg _) hnormlt (chains n))
  change ‖G n (z-1)⁻¹‖ ≤ G n r at bound
  rw [← eqz,eq] at bound; linarith

private theorem radius_one : (spectralRadius ℂ (B 1)).toReal = 1 := by
  have hm : B 1 = 1 := by ext i j; fin_cases i; fin_cases j; norm_num [B,Matrix.one_apply]
  rw [hm]; simp [spectrum.spectralRadius_one]

/-- Properly increasing the size along divisibility strictly increases the radius. -/
theorem strict_dvd {m n : ℕ} (hm : 0 < m) (hd : m ∣ n) (hmn : m < n) :
    (spectralRadius ℂ (B m)).toReal < (spectralRadius ℂ (B n)).toReal := by
  have hn : 1<n := by omega
  obtain ⟨s,hs,es⟩ := root_exists hn
  rw [real_radius hn hs es,ENNReal.toReal_ofReal (by positivity)]
  rcases (show m = 1 ∨ 1 < m by omega) with rfl|hm'
  · rw [radius_one]; linarith [inv_pos.mpr hs]
  obtain ⟨r,hr,er⟩ := root_exists hm'
  rw [real_radius hm' hr er,ENNReal.toReal_ofReal (by positivity)]
  by_contra! le
  have hrs : r ≤ s := (inv_le_inv₀ hs hr).mp (by linarith)
  have hlt : G m r < G n r := chain_dvd_lt hm' hd hmn hr
  have hle : G n r ≤ G n s := eval_le hr.le hrs (chains n)
  linarith

end
end DivisorChains

namespace DivisorChains
open ArithmeticFunction Polynomial Filter
open scoped zeta Topology
noncomputable section

private theorem polynomial_bound (s : Multiset ℕ) : ∃ C d : ℕ, ∀ k : ℕ, 1 ≤ k → DivisorSpectrum.count s k ≤ C*k^d := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,0,fun _ _ => by simp [DivisorSpectrum.count]⟩
  | cons e s ih =>
    obtain ⟨C,d,h⟩ := ih
    refine ⟨(e+1)^e*C,e+d,?_⟩
    intro k hk
    have big : e+k ≤ (e+1)*k := by
      have := Nat.mul_le_mul_left e hk; simpa [add_mul] using Nat.add_le_add_right this k
    have hchoose : (e+k).choose k ≤ (e+1)^e*k^e := by
      rw [← Nat.choose_symm_add (a:=e) (b:=k),← mul_pow]; exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left big _)
    simpa [DivisorSpectrum.count,pow_add,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul hchoose (h k hk)

set_option maxHeartbeats 1400000 in
private theorem summable_counts {n : ℕ} (hn : 0<n) {z : ℝ} (hz : 0<z) (hz1 : z<1) :
    Summable fun k : ℕ => (((ζ^k) n : ℕ) : ℝ) * z^k := by
  obtain ⟨C,d,bound⟩ := polynomial_bound (DivisorSpectrum.sig n)
  have big : (fun k : ℕ => (((ζ^k) n : ℕ):ℝ)) =O[atTop] (fun k : ℕ => ((k^d:ℕ):ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (C:ℝ)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    rw [DivisorSpectrum.zeta_power n hn.ne' k]
    simp only [Real.norm_eq_abs,Nat.abs_cast]
    exact_mod_cast (bound k (by omega)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : k ≤ k+1) d))
  exact (summable_norm_mul_geometric_of_norm_lt_one (k:=d) (u:=fun k => (ζ^k) n)
    (by simpa [Real.norm_eq_abs,abs_of_pos hz] using hz1) big).of_norm

private def W (n : ℕ) (z : ℝ) := ∑' k : ℕ, (((ζ^k) n : ℕ):ℝ)*z^k

private theorem resolvent_sum {n : ℕ} (hn : 0<n) {z : ℝ} (hz : 0<z) (hz1 : z<1) :
    (1-z)*W n z = (if n=1 then 1 else 0)+ z * ∑ d ∈ n.properDivisors, W d z := by
  have each (d : ℕ) (hd : d ∈ n.divisors) := @summable_counts d (Nat.pos_of_mem_divisors hd) z hz hz1
  have shift : W n z = ((if n=1 then 1 else 0) : ℝ) + z * ∑ d ∈ n.divisors,W d z := by
    unfold W
    rw [(summable_counts hn hz hz1).tsum_eq_zero_add]
    simp only [pow_zero,mul_one,one_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    congr 1
    have tail (k : ℕ) : (((ζ^(k+1)) n : ℕ):ℝ) * z^(k+1) = z * ∑ d ∈ n.divisors,(((ζ^k) d : ℕ):ℝ)*z^k := by
      rw [pow_succ ζ,mul_zeta_apply,Nat.cast_sum,← Finset.sum_mul,pow_succ]; ring
    simp_rw [tail]
    rw [tsum_mul_left]; congr 1
    exact Summable.tsum_finsetSum (fun d hd => each d hd)
  rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at shift
  linarith

/-- The nonnegative divisor-chain polynomial is a positive weighted sum of
    the ordinary ordered-factorization counts at every positive argument. -/
theorem factorization_transform {n : ℕ} (hn : 0<n) {z : ℝ} (hz : 0<z) (hz1 : z<1) :
    G n (z/(1-z)) = (1-z)*W n z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [resolvent_sum hn hz hz1]
    unfold G; rw [chains_eq,eval₂_add,eval₂_mul,eval₂_X,eval₂_finsetSum]
    have step {d : ℕ} (hd : d∈n.properDivisors) : (chains d).eval₂ (Nat.castRingHom ℝ) (z/(1-z)) = (1-z)*W d z :=
      ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)
    rw [Finset.sum_congr rfl (fun d hd => step hd),← Finset.mul_sum,← mul_assoc,div_mul_cancel₀ _ (by linarith)]
    by_cases h : n=1 <;> simp [h]

/-- Termwise domination of all factorization counts, with one strict term,
    gives strict spectral separation. -/
theorem strict_counts {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (le : ∀ k : ℕ, (ζ^k) m ≤ (ζ^k) n) (lt : ∃ k : ℕ, (ζ^k) m < (ζ^k) n) :
    (spectralRadius ℂ (B m)).toReal < (spectralRadius ℂ (B n)).toReal := by
  have poly (x : ℝ) (hx : 0<x) : G m x < G n x := by
    let z := x/(1+x)
    have hz : 0<z := by dsimp [z]; positivity
    have hz1 : z<1 := (div_lt_one (by linarith)).mpr (by linarith)
    have heq : z/(1-z)=x := by dsimp [z]; field_simp; ring
    rw [← heq,factorization_transform (by omega : 0 < m) hz hz1,factorization_transform (by omega : 0<n) hz hz1]
    apply mul_lt_mul_of_pos_left _ (by linarith)
    obtain ⟨k,hk⟩ := lt
    apply Summable.tsum_lt_tsum (i:=k) _ _ (summable_counts (by omega) hz hz1) (summable_counts (by omega) hz hz1)
    · intro s; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le s)) (pow_nonneg hz.le _)
    · exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) (pow_pos hz _)
  obtain ⟨r,hr,er⟩ := root_exists hm
  obtain ⟨s,hs,es⟩ := root_exists hn
  rw [real_radius hm hr er,real_radius hn hs es,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  by_contra! hle
  have hrs : r ≤ s := (inv_le_inv₀ hs hr).mp (by linarith)
  have hlt := poly r hr
  have hmono : G n r ≤ G n s := eval_le hr.le hrs (chains n)
  linarith

end
end DivisorChains

namespace DivisorChains
open ArithmeticFunction
open scoped zeta

private theorem zeta_positive (n : ℕ) (hn : 0<n) (k : ℕ) : 0 < (ζ^(k+1)) n := by
  rw [DivisorSpectrum.zeta_power _ hn.ne']; exact DivisorSpectrum.count_pos _ _

private theorem zeta_one (k : ℕ) : (ζ^(k+1)) 1 = 1 := by
  rw [DivisorSpectrum.zeta_power]; simp [DivisorSpectrum.count,DivisorSpectrum.sig]; decide

/-- The order criterion only needs factorizations with at least one slot. -/
theorem strict_positive_counts {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (le : ∀ k : ℕ, (ζ^(k+1)) m ≤ (ζ^(k+1)) n) (lt : ∃ k : ℕ, (ζ^(k+1)) m < (ζ^(k+1)) n) :
    (spectralRadius ℂ (B m)).toReal < (spectralRadius ℂ (B n)).toReal := by
  obtain ⟨k,hk⟩ := lt
  have hn' : 1 < n := by
    by_contra! h
    have h' : n=1 := by omega
    rw [h',zeta_one] at hk
    have := zeta_positive m hm k
    omega
  by_cases hm' : m=1
  · subst m; obtain ⟨s,hs,es⟩ := root_exists hn'; rw [radius_one,real_radius hn' hs es,ENNReal.toReal_ofReal (by positivity)]; linarith [inv_pos.mpr hs]
  · apply strict_counts (by omega) hn' _ ⟨k+1,hk⟩
    intro i; cases i with
    | zero => simp [one_apply,hm',hn'.ne']
    | succ i => exact le i

private theorem choose_step (a k : ℕ) : (a+1+k).choose k * (a+1) = (a+k).choose k * (a+k+1) := by
  simpa [Nat.add_right_comm a 1 k,show a+k+1-k=a+1 by omega] using (Nat.choose_mul_succ_eq (a+k) k).symm

private theorem balance_choose {a b k : ℕ} (hab : b ≤ a) (hk : 0<k) :
    (a+2+k).choose k * (b+k).choose k < (a+1+k).choose k * (b+1+k).choose k := by
  let A := (a+1+k).choose k
  let B := (b+k).choose k
  have ha : (a+2+k).choose k * (a+2) = A*(a+1+k+1) := choose_step (a+1) k
  have hb : (b+1+k).choose k * (b+1) = B*(b+k+1) := choose_step b k
  have pos : 0<A*B := Nat.mul_pos (Nat.choose_pos (by omega : k ≤ a+1+k)) (Nat.choose_pos (by omega : k ≤ b+k))
  have strict : (a+1+k+1)*(b+1) < (b+k+1)*(a+2) := by nlinarith [Nat.mul_le_mul_right k hab]
  apply lt_of_mul_lt_mul_right (a := (a+2)*(b+1)) _ (Nat.zero_le _)
  calc
    _ = ((a+2+k).choose k*(a+2))*(B*(b+1)) := by ring
    _ = A*B*((a+1+k+1)*(b+1)) := by rw [ha]; ring
    _ < A*B*((b+k+1)*(a+2)) := Nat.mul_lt_mul_of_pos_left strict pos
    _ = A*((b+1+k).choose k*(b+1))*(a+2) := by rw [hb]; ring
    _ = _ := by ring

/-- Moving one unit from an exponent at least two larger than another to the
    smaller exponent strictly increases all counts with at least two slots. -/
theorem balancing_counts (s : Multiset ℕ) {a b k : ℕ} (hab : b ≤ a) (hk : 0<k) :
    DivisorSpectrum.count ((a+2) ::ₘ b ::ₘ s) k < DivisorSpectrum.count ((a+1) ::ₘ (b+1) ::ₘ s) k := by
  simpa only [DivisorSpectrum.count,Multiset.map_cons,Multiset.prod_cons,← Nat.mul_assoc] using
    Nat.mul_lt_mul_of_pos_right (balance_choose hab hk) (DivisorSpectrum.count_pos s k)

/-- A balancing transfer between prime exponents strictly increases the radius.
    Appending zero exponents handles a transfer that introduces a fresh prime. -/
theorem balancing_radius {m n a b : ℕ} (hm : 0 < m) (hn : 0 < n) (s : Multiset ℕ)
    (hab : b ≤ a) {u v : ℕ}
    (sm : DivisorSpectrum.sig m + Multiset.replicate u 0 = (a+2) ::ₘ b ::ₘ s)
    (sn : DivisorSpectrum.sig n + Multiset.replicate v 0 = (a+1) ::ₘ (b+1) ::ₘ s) :
    (spectralRadius ℂ (B m)).toReal < (spectralRadius ℂ (B n)).toReal := by
  have comp (k : ℕ) (hk : 0<k) : (ζ^(k+1)) m < (ζ^(k+1)) n := by
    rw [DivisorSpectrum.zeta_power _ hm.ne', DivisorSpectrum.zeta_power _ hn.ne', ← DivisorSpectrum.count_pad (DivisorSpectrum.sig m) u,← DivisorSpectrum.count_pad (DivisorSpectrum.sig n) v,sm,sn]
    exact balancing_counts s hab hk
  apply strict_positive_counts hm hn _ ⟨1,comp 1 (by decide)⟩
  intro k; cases k with
  | zero => simp [zeta_apply_ne hm.ne',zeta_apply_ne hn.ne']
  | succ k => exact (comp _ (Nat.succ_pos k)).le

end DivisorChains

theorem OMA.solution : OMA.R_oeis_a275345_R3.H4 := fun _ _ hm hn _ le lt => DivisorChains.strict_positive_counts hm hn le lt
