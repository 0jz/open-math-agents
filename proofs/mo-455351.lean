import OMAStatements.S_mo_455351
import Mathlib
open Matrix OMA.S_mo_455351

private lemma trace_sep {n : ℕ} {S : M n} (h : ∀ X : M n, trace (S * X) = 0) : S = 0 := by
  ext a b
  simpa [trace_mul_single] using h (single b a 1)

private lemma cov_zero {n : ℕ} (A B : M n) (v j : V n) (hc : Cyclic A B v)
    (he : A * B - B * A = vecMulVec v j) : j = 0 := by
  classical
  let r := vecMulVec v j
  let f := fun (a b : ℕ) => trace (A ^ a * B ^ b * r)
  have hz : ∀ d a b : ℕ, a + b = d → f a b = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a b hd
      have reord : ∀ q s : ℕ, q + s ≤ d →
          (B ^ q * A ^ s) *ᵥ v = (A ^ s * B ^ q) *ᵥ v := by
        intro q
        induction q with
        | zero => simp
        | succ q hq =>
          intro s hlen
          have swap : ∀ t : ℕ, t ≤ s → B *ᵥ ((A ^ t * B ^ q) *ᵥ v) = (A ^ t * B ^ (q+1)) *ᵥ v := by
            intro t
            induction t with
            | zero => simp [pow_succ']
            | succ t ht =>
              intro hts
              have hsmall := ih (t+q) (by omega) t q rfl
              have hdot : j ⬝ᵥ ((A ^ t * B ^ q) *ᵥ v) = 0 := by
                simpa [f,r,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] using hsmall
              have hr : r *ᵥ ((A ^ t * B ^ q) *ᵥ v) = 0 := by
                rw [show r = vecMulVec v j by rfl, vecMulVec_mulVec, hdot]; simp
              have hba : B * A = A * B - r := by dsimp [r]; rw [← he]; abel
              rw [pow_succ' A, mul_assoc, ← mulVec_mulVec, mulVec_mulVec, hba, sub_mulVec, hr, sub_zero, ← mulVec_mulVec, ht (by omega), mulVec_mulVec, mul_assoc]
          rw [pow_succ' B, mul_assoc, ← mulVec_mulVec, hq s (by omega), swap s le_rfl,pow_succ']
      have trstep : ∀ s t : ℕ, s + t = a → trace (A ^ t * B ^ b * A ^ s * r) = f a b := by
        intro s t hst
        simp only [f,r,mul_vecMulVec,trace_vecMulVec]
        rw [mul_assoc, ← mulVec_mulVec, reord b s (by omega), mulVec_mulVec, ← mul_assoc, ← pow_add, show t+s=a by omega]
      have telesc : ∀ k m : ℕ, k+m=a+1 → trace (A ^ m * B ^ b * (A ^ k * B - B * A ^ k)) = (k : ℂ) * f a b := by
        intro k
        induction k with
        | zero => simp
        | succ k hk =>
          intro m hm
          have hid : A ^ (k+1) * B - B * A ^ (k+1) = (A ^ k * B - B * A ^ k) * A + A ^ k * r := by dsimp [r]; rw [← he,pow_succ]; noncomm_ring
          rw [hid,mul_add,trace_add,← mul_assoc,trace_mul_comm _ A, ← mul_assoc, ← mul_assoc, ← pow_succ', hk (m+1) (by omega), ← mul_assoc,trstep k m (by omega),Nat.cast_succ]; ring
      have hh := telesc (a+1) 0 (by omega)
      have ht : trace (B ^ b * (A ^ (a+1) * B)) = trace (B ^ b * (B * A ^ (a+1))) := by
        rw [← mul_assoc,trace_mul_comm _ B,← mul_assoc,← pow_succ',← mul_assoc,← pow_succ]
      simp only [pow_zero,one_mul,mul_sub,trace_sub,ht,sub_self] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero a)
  have hv (x : V n) : j ⬝ᵥ x = 0 := by
    have hx : x ∈ Submodule.span ℂ (Set.range fun p : ℕ × ℕ => (A ^ p.1 * B ^ p.2) *ᵥ v) := by rw [show Submodule.span ℂ _ = ⊤ from hc]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨⟨a,b⟩,rfl⟩ := hx; simpa [f,r,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] using hz (a+b) a b rfl
    | zero => simp
    | add x y _ _ hx hy => simp [dotProduct_add,hx,hy]
    | smul c x _ hx => simp [dotProduct_smul,hx]
  funext a
  simpa using hv (Pi.single a 1)

private lemma onto {n : ℕ} (A B : M n) (v : V n) (hc : Cyclic A B v) (T : M n) : ∃ X Y : M n, ∃ k : V n, X * B - B * X + (A * Y - Y * A) - vecMulVec v k = T := by
  classical
  let D : (M n × M n × V n) →ₗ[ℂ] M n := {
    toFun := fun p => p.1 * B - B * p.1 + (A * p.2.1 - p.2.1 * A) - vecMulVec v p.2.2
    map_add' := by intro p q; simp [add_mul,mul_add,vecMulVec_add]; abel
    map_smul' := by intro c p; simp [smul_sub,smul_add,vecMulVec_smul] }
  suffices h : LinearMap.range D = ⊤ by
    obtain ⟨⟨x,y,k⟩,hxy⟩ := (show T ∈ LinearMap.range D by rw [h]; trivial); exact ⟨x,y,k,hxy⟩
  by_contra hn
  obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let S : M n := of fun i j => l (single j i 1)
  have reprl (X : M n) : l X = trace (S * X) := by
    have he : X = ∑ i, ∑ j, X i j • single i j (1 : ℂ) := by ext a b; simp [Matrix.sum_apply,single, of_apply,ite_and]
    conv_lhs => rw [he]
    simp only [map_sum,map_smul,smul_eq_mul,trace,diag_apply,mul_apply,S,of_apply]
    rw [Finset.sum_comm]; congr 1; ext; congr 1; ext; ring
  have ann (X Y : M n) (k : V n) : trace (S * (X * B - B * X + (A * Y - Y * A) - vecMulVec v k)) = 0 := by
    rw [← reprl]; exact hker (LinearMap.mem_range_self D (X,Y,k))
  have hb : Commute S B := by
    apply sub_eq_zero.mp
    apply trace_sep; intro X
    have h := ann X 0 0
    simp only [mul_zero,zero_mul,sub_self,add_zero,vecMulVec_zero,sub_zero,mul_sub,trace_sub] at h
    rw [← mul_assoc,trace_mul_comm _ B,← mul_assoc,← mul_assoc] at h
    rw [sub_mul,trace_sub]; linear_combination -h
  have ha : Commute S A := by
    apply sub_eq_zero.mp
    apply trace_sep; intro Y
    have h := ann 0 Y 0
    simp only [mul_zero,zero_mul,sub_self,zero_add,vecMulVec_zero,sub_zero,mul_sub,trace_sub] at h
    rw [← mul_assoc,← mul_assoc,trace_mul_comm _ A,← mul_assoc] at h
    simpa [sub_mul,trace_sub] using h
  have hsv : S *ᵥ v = 0 := by
    funext a
    simpa [mul_vecMulVec,trace_vecMulVec] using ann 0 0 (Pi.single a 1)
  have hs : S = 0 := by
    have hspan : Submodule.span ℂ (Set.range fun p : ℕ × ℕ => (A ^ p.1 * B ^ p.2) *ᵥ v) ≤ S.mulVecLin.ker := by
      apply Submodule.span_le.mpr; rintro _ ⟨⟨a,b⟩,rfl⟩
      change S *ᵥ ((A^a * B^b) *ᵥ v) = 0
      rw [mulVec_mulVec,((ha.pow_right a).mul_right (hb.pow_right b)).eq,← mulVec_mulVec,hsv,mulVec_zero]
    rw [show Submodule.span ℂ _ = ⊤ from hc] at hspan
    ext a b
    have h := hspan (show Pi.single b 1 ∈ (⊤ : Submodule ℂ (V n)) by trivial)
    change (S *ᵥ Pi.single b 1) = 0 at h
    simpa [mulVec,dotProduct,Pi.single_apply] using congrFun h a
  apply hl; ext X; simp [reprl,hs]

theorem OMA.solution : type_of% @OMA.S_mo_455351.main := by
  intro n hn A B v hc
  constructor
  · intro j
    constructor
    · intro h
      have hj := cov_zero A B v j hc h
      exact ⟨sub_eq_zero.mp (by simpa [hj] using h), hj⟩
    · rintro ⟨hab,rfl⟩; simp [hab]
  · intro _ T; exact onto A B v hc T
