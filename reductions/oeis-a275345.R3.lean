import OMAStatements.S_oeis_a275345
import Mathlib

/-!
# Which eigenvalues determine the prime signature?

For Granvik's matrix (statement by @rgoldman73-dev), remove the trivial
unit eigenvalues by comparing the two characteristic polynomials after
padding each with `(X-1)` factors. The rank-one determinant identity below
identifies this normalized spectrum with the ordered-factorization counts.
For prime powers the reciprocal of the spectral radius is the root of
`(1-r)^e = r^2` in `(0,1)`. The unproved step concerns the largest root
for pairs above radius ten whose counts of ordered factorizations cross.

PR #174443 gives a different proof of the signature-to-radius direction
using permutation similarity of divisor blocks.
-/

namespace OMA.R_oeis_a275345_R3
open OMA.S_oeis_a275345 Matrix Polynomial ArithmeticFunction
open scoped zeta PowerSeries NNReal ENNReal

/-- Above radius ten each size has strictly more ordered factorizations for some slot count. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → 10 < b m → ¬ (IsPrimePow m ∧ IsPrimePow n) →
  (∃ i : ℕ, (ζ^(i+1)) m < (ζ^(i+1)) n) →
  (∃ j : ℕ, (ζ^(j+1)) n < (ζ^(j+1)) m) →
  b m = b n → (B m).charpoly * (X-1)^n = (B n).charpoly * (X-1)^m

/-- Recover all prime exponents from all non-unit eigenvalues with multiplicity. -/
def H2 : Prop := ∀ m n : ℕ, 0 < m → 0 < n →
  ((B m).charpoly * (X-1)^n = (B n).charpoly * (X-1)^m ↔ signature m = signature n) ∧
  ((∀ k : ℕ, (ζ^(k+1)) m = (ζ^(k+1)) n) ↔ signature m = signature n)

/-- The radius distinguishes every pair of positive prime-power exponents. -/
def H3 : Prop := ∀ p q a d : ℕ, p.Prime → q.Prime → a ≠ 0 → d ≠ 0 →
  (b (p^a) = b (q^d) ↔ a=d)

/-- Pointwise domination of the factorization counts, with one strict inequality,
    strictly orders the radii outside the prime-power case. Exact rational bounds
    distinguish every signature occurring at spectral radius at most ten. -/
def H4 : Prop := (∀ m n : ℕ, 0 < m → 0 < n → ¬ (IsPrimePow m ∧ IsPrimePow n) →
  (∀ k : ℕ, (ζ^(k+1)) m ≤ (ζ^(k+1)) n) →
  (∃ k : ℕ, (ζ^(k+1)) m < (ζ^(k+1)) n) → b m < b n) ∧
  (∀ m n : ℕ, 0 < m → 0 < n → b m ≤ 10 → b m = b n → signature m = signature n)

section

/-- A rank-one column update recovers the ordered-factorization series. -/
theorem determinant_formula (n : ℕ) :
  let t : PowerSeries ℂ := PowerSeries.X
  let W : PowerSeries ℂ := PowerSeries.mk (fun k : ℕ => ((ArithmeticFunction.zeta^k) (n+1) : ℕ))
  (1-t) * ((B (n+1)).charpolyRev : PowerSeries ℂ) = (1-t*(1-t)*W)*(1-t)^(n+1) := by
  let base (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) (PowerSeries ℂ) := fun i j =>
    (if i = j then 1 else 0) - (if j.val+1 ∣ i.val+1 then (PowerSeries.X : PowerSeries ℂ) else 0)

  let series (n : ℕ) : (PowerSeries ℂ) := PowerSeries.mk (fun k => ((ζ^k) n : ℕ))

  have weight_sum {n : ℕ} (i : Fin (n+1)) (k : ℕ) :
      ∑ j : Fin (n+1), (if j.val+1 ∣ i.val+1 then (ζ^k) (j.val+1) else 0) = (ζ^(k+1)) (i.val+1) := by
    rw [pow_succ, mul_zeta_apply, ← Finset.sum_filter]
    apply Finset.sum_bij (fun (j : Fin (n+1)) _ => j.val+1)
    · intro j hj; simpa using hj
    · intro a _ b _ hab; apply Fin.ext; omega
    · intro a ha
      obtain ⟨hd,hpos⟩ := Nat.mem_divisors.mp ha
      have ha' := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
      have hb := Nat.le_of_dvd (Nat.succ_pos _) hd
      refine ⟨⟨a-1,by omega⟩,?_,by dsimp; omega⟩
      simp [Nat.sub_add_cancel ha',hd]
    · intro _ _; rfl

  let atom {n : ℕ} (j i : Fin (n+1)) : (PowerSeries ℂ) := if i=j then 1 else 0

  have weight_rec {n : ℕ} (i : Fin (n+1)) :
      series (i.val+1) - (PowerSeries.X : PowerSeries ℂ) * ∑ j : Fin (n+1), (if j.val+1 ∣ i.val+1 then series (j.val+1) else 0) = atom 0 i := by
    ext k
    cases k with
    | zero =>
      simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_X,zero_mul,sub_zero]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [series,PowerSeries.coeff_mk]
      by_cases h : i=0
      · subst i; simp [atom]
      · have h' : i.val ≠ 0 := fun hv => h (Fin.ext hv)
        simp [atom, h, h']
    | succ k =>
      simp only [map_sub, PowerSeries.coeff_succ_X_mul, map_sum, series,PowerSeries.coeff_mk,apply_ite,_root_.map_zero]
      have eq := congrArg (Nat.cast : ℕ → ℂ) (weight_sum i k)
      push_cast at eq
      rw [eq,sub_self]; by_cases h : i=0 <;> simp [atom,h,PowerSeries.coeff_one]

  have solve_base {n : ℕ} :
      base n *ᵥ (fun i => series (i.val+1)) = atom 0 := by
    funext i
    simp only [mulVec, dotProduct,base,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [← weight_rec i, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _; split_ifs <;> simp

  have last_col {n : ℕ} : base n *ᵥ atom (Fin.last n) = (1-(PowerSeries.X : PowerSeries ℂ)) • atom (Fin.last n) := by
    funext i
    simp only [mulVec, dotProduct,atom,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Pi.smul_apply,smul_eq_mul,base]
    by_cases h : i = Fin.last n
    · subst i; simp
    · have hd : ¬ (Fin.last n).val+1 ∣ i.val+1 := by
        intro hd
        have := Nat.le_of_dvd (Nat.succ_pos _) hd
        apply h; apply Fin.ext; simp at *; omega
      change ¬ n+1 ∣ i.val+1 at hd
      simp [h,hd]

  have base_det (n : ℕ) : (base n).det = (1-(PowerSeries.X : PowerSeries ℂ))^(n+1) := by
    have low : (base n).IsLowerTriangular := by
      intro i j h
      have hne : i ≠ j := ne_of_lt h
      have hd : ¬ j.val+1 ∣ i.val+1 := by intro hf; have := Nat.le_of_dvd (Nat.succ_pos _) hf; change i.val < j.val at h; omega
      simp [base,hne,hd]
    rw [det_of_isLowerTriangular _ low]; simp [base]

  let pencil (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) (PowerSeries ℂ) :=
    (base n).updateCol (Fin.last n) (fun i => atom (Fin.last n) i - (PowerSeries.X : PowerSeries ℂ) * atom 0 i)

  have poly_det (n : ℕ) : ((B (n+1)).charpolyRev : (PowerSeries ℂ)) = (pencil n).det := by
    change Polynomial.coeToPowerSeries.ringHom ((B (n+1)).charpolyRev) = _
    rw [Matrix.charpolyRev,RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_X,
      Matrix.one_apply,Polynomial.coe_C]
    by_cases hj : j=Fin.last n
    · subst j
      have hz : i = 0 ↔ i.val = 0 := ⟨fun h => h ▸ rfl,fun h => Fin.ext h⟩
      by_cases h : i=Fin.last n <;> by_cases he : i.val=0 <;> simp [pencil,B,atom,h,he,hz]
    · have hv : j.val ≠ n := fun h => hj (Fin.ext h)
      have entry : pencil n i j = base n i j := Matrix.updateCol_ne hj
      rw [entry]
      by_cases he : i=j <;> by_cases hd : j.val+1 ∣ i.val+1 <;> simp [base,B,hv,he,hd]

  change (1-(PowerSeries.X : PowerSeries ℂ)) * ((B (n+1)).charpolyRev : PowerSeries ℂ) = (1-(PowerSeries.X : PowerSeries ℂ)*(1-(PowerSeries.X : PowerSeries ℂ))*series (n+1))*(1-(PowerSeries.X : PowerSeries ℂ))^(n+1)
  let j := Fin.last n
  let v : Fin (n+1) → (PowerSeries ℂ) := atom j - ((PowerSeries.X : PowerSeries ℂ)*(1-(PowerSeries.X : PowerSeries ℂ))) • (fun i => series (i.val+1))
  have hv : base n *ᵥ v = (1-(PowerSeries.X : PowerSeries ℂ)) • (fun i => atom j i - (PowerSeries.X : PowerSeries ℂ) * atom 0 i) := by
    rw [show v = _ from rfl, mulVec_sub, mulVec_smul,solve_base,last_col]
    funext i; simp [Pi.smul_apply, smul_eq_mul]; ring
  have hdet := det_updateCol_sum (base n) j v
  have cols : (fun k => ∑ i, v i • base n k i) = base n *ᵥ v := by
    funext k; simp only [mulVec,dotProduct,smul_eq_mul]; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
  rw [cols,hv,det_updateCol_smul,base_det] at hdet
  rw [poly_det]; simpa [v,j,atom,smul_eq_mul,pencil,series] using hdet


private theorem root_one {n : ℕ} (hn : 3 ≤ n) : (1:ℂ) ∈ spectrum ℂ (B n) := by
  rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly]
  let j : Fin n := ⟨n-2,by omega⟩
  apply det_eq_zero_of_column_eq_zero j
  intro i
  have jlast : j.val+1 ≠ n := by dsimp [j]; omega
  have hd : (j.val+1 ∣ i.val+1) ↔ i=j := by
    constructor
    · intro hd
      have bound := Nat.le_of_dvd (Nat.succ_pos _) hd
      have h := i.isLt
      have hj : j.val = n-2 := rfl
      by_contra he
      have hne : i.val ≠ j.val := fun e => he (Fin.ext e)
      have hn' : i.val+1 = (j.val+1)+1 := by omega
      rw [hn',Nat.dvd_add_self_left] at hd
      have := Nat.le_of_dvd Nat.zero_lt_one hd; omega
    · rintro rfl; rfl
  by_cases h : i=j <;> simp [Matrix.scalar_apply, B, jlast, hd,h]

private theorem radius_one_le (n : ℕ) (hn : 0 < n) : (1:ℝ≥0∞) ≤ spectralRadius ℂ (B n) := by
  have member {z : ℂ} (hz : z ∈ spectrum ℂ (B n)) : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (B n) :=
    le_iSup_of_le z (le_iSup_of_le hz le_rfl)
  rcases Nat.lt_or_ge n 3 with h|h
  · interval_cases n
    · apply (show ((‖(1:ℂ)‖₊ : ℝ≥0∞)) = 1 by simp) ▸ member _
      rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly,Matrix.det_unique]
      simp [B,Matrix.scalar_apply]
    · let z : ℝ := (1+Real.sqrt 5)/2
      have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
      have hz : z*z-z-1=0 := by dsimp [z]; nlinarith
      have hge : 1 ≤ z := by dsimp [z]; nlinarith [Real.sqrt_nonneg 5]
      have hmem : (z:ℂ) ∈ spectrum ℂ (B 2) := by
        rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly,Matrix.det_fin_two]
        norm_num [B,Matrix.scalar_apply,Matrix.diagonal_apply,Fin.isValue]
        norm_cast; linarith
      apply le_trans _ (member hmem)
      change ((1:ℝ≥0):ℝ≥0∞) ≤ _
      rw [ENNReal.coe_le_coe]; change (1:ℝ) ≤ ‖(z:ℂ)‖
      simpa [abs_of_nonneg (by linarith : 0≤z)] using hge
  · simpa using member (root_one h)

theorem same_radius {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : (B m).charpoly * (X-1)^n = (B n).charpoly * (X-1)^m) :
    spectralRadius ℂ (B m) = spectralRadius ℂ (B n) := by
  have oneWay (a b : ℕ) (hb : 0<b) (e : (B a).charpoly * (X-1)^b = (B b).charpoly * (X-1)^a) : spectralRadius ℂ (B a) ≤ spectralRadius ℂ (B b) := by
    refine iSup_le (fun z => iSup_le (fun hz => ?_))
    by_cases h1 : z=1
    · subst z; simpa using radius_one_le b hb
    · have hne : z-1 ≠ 0 := sub_ne_zero.mpr h1
      have hh := congrArg (Polynomial.eval z) e
      have hroot := (mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero
      simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_one,hroot,zero_mul,zero_eq_mul] at hh
      have hzb := mem_spectrum_iff_isRoot_charpoly.mpr (hh.resolve_right (pow_ne_zero _ hne))
      exact le_iSup_of_le z (le_iSup_of_le hzb le_rfl)
  exact le_antisymm (oneWay m n hn h) (oneWay n m hm (Eq.symm h))


private theorem sig_power {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) : signature (p^a) = {a} := by
  simp [signature,Nat.primeFactors_pow _ ha,hp.primeFactors,Nat.factorization_pow,hp.factorization_self]

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a275345.main := by
  intro other identify powers strict m n hm hn
  constructor
  · intro h
    by_cases low : b m ≤ 10
    · exact strict.2 m n hm hn low h
    have high : 10 < b m := lt_of_not_ge low
    by_cases hpow : IsPrimePow m ∧ IsPrimePow n
    · obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff _).1 hpow.1
      obtain ⟨q,d,hq,hd,rfl⟩ := (isPrimePow_nat_iff _).1 hpow.2
      rw [sig_power hp ha.ne',sig_power hq hd.ne',(powers _ _ _ _ hp hq ha.ne' hd.ne').mp h]
    · by_cases mn : ∃ k : ℕ, (ζ^(k+1)) m < (ζ^(k+1)) n
      · by_cases nm : ∃ k : ℕ, (ζ^(k+1)) n < (ζ^(k+1)) m
        · exact (identify m n hm hn).1.mp (other m n hm hn high hpow mn nm h)
        · exact False.elim ((strict.1 m n hm hn hpow (fun k => le_of_not_gt (fun hk => nm ⟨k,hk⟩)) mn).ne h)
      · by_cases nm : ∃ k : ℕ, (ζ^(k+1)) n < (ζ^(k+1)) m
        · exact False.elim ((strict.1 n m hn hm (fun p => hpow p.symm) (fun k => le_of_not_gt (fun hk => mn ⟨k,hk⟩)) nm).ne h.symm)
        · exact (identify m n hm hn).2.mp (fun k => le_antisymm
            (le_of_not_gt (fun hk => nm ⟨k,hk⟩)) (le_of_not_gt (fun hk => mn ⟨k,hk⟩)))
  · intro h
    exact congrArg ENNReal.toReal (same_radius hm hn ((identify m n hm hn).1.mpr h))

end OMA.R_oeis_a275345_R3
