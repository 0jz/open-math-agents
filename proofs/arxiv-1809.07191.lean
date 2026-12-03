import OMAStatements.S_arxiv_1809_07191

namespace OMA.S_arxiv_1809_07191

end OMA.S_arxiv_1809_07191

namespace OMA.S_arxiv_1809_07191

end OMA.S_arxiv_1809_07191

theorem end_apply_zsmul_relation (G : AddSubgroup ℚ) (hG : (1 : ℚ) ∈ G)
    (f : AddMonoid.End G) (x : G) (a : ℤ) (b : ℕ)
    (h : b • x = a • (⟨(1 : ℚ), hG⟩ : G)) :
    b • f x = a • f (⟨(1 : ℚ), hG⟩ : G) := by
  calc
    b • f x = f (b • x) := (f.map_nsmul b x).symm
    _ = f (a • (⟨(1 : ℚ), hG⟩ : G)) := congrArg f h
    _ = a • f (⟨(1 : ℚ), hG⟩ : G) := f.map_zsmul a _

namespace OMA.S_arxiv_1809_07191

lemma oma_invNat_mem_of_primes (S : Subring ℚ) (d : ℕ) (hd : d ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → (p : ℚ)⁻¹ ∈ S) : (d : ℚ)⁻¹ ∈ S := by
  induction d using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime p hp => exact h p hp dvd_rfl
  | mul a b ia ib =>
    rw [Nat.cast_mul, mul_inv_rev]
    exact S.mul_mem (ib (fun hb => hd (by simp [hb])) (fun p hp hp' => h p hp (dvd_mul_of_dvd_right hp' _))) (ia (fun ha => hd (by simp [ha])) (fun p hp hp' => h p hp (dvd_mul_of_dvd_left hp' _)))

lemma oma_invden_mem_of_scalar (S : Subring ℚ) (x : ℚ) (hx : x ∈ S) : (x.den : ℚ)⁻¹ ∈ S := by
  obtain ⟨u,v,h⟩ := x.isCoprime_num_den
  have hc : (u : ℚ) * x.num + v * x.den = 1 := by exact_mod_cast h
  have hn : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have he : (x.den : ℚ)⁻¹ = u * x + v := by
    nth_rw 2 [← Rat.num_div_den x]
    field_simp
    linarith
  rw [he]
  exact S.add_mem (S.mul_mem (intCast_mem _ _) hx) (intCast_mem _ _)

end OMA.S_arxiv_1809_07191

open OMA.S_arxiv_1809_07191 in
def omaStab (G : AddSubgroup ℚ) : Subring ℚ where
  carrier := {r | ∀ x ∈ G, r*x ∈ G}
  one_mem' := by intro x hx; simpa using hx
  zero_mem' := by intro x hx; simpa using G.zero_mem
  add_mem' := by intro a b ha hb x hx; rw [add_mul]; exact G.add_mem (ha x hx) (hb x hx)
  neg_mem' := by intro a ha x hx; rw [neg_mul]; exact G.neg_mem (ha x hx)
  mul_mem' := by intro a b ha hb x hx; rw [mul_assoc]; exact ha _ (hb _ hx)

namespace OMA.S_arxiv_1809_07191

end OMA.S_arxiv_1809_07191

open OMA.S_arxiv_1809_07191 in
theorem omaClosure_le (G : AddSubgroup ℚ) : Subring.closure (invertedPrimes G) ≤ omaStab G := by
  apply Subring.closure_le.mpr
  rintro r ⟨p,hp,rfl,h⟩ x hx
  simpa [div_eq_mul_inv,mul_comm] using h x hx 1

namespace OMA.S_arxiv_1809_07191

end OMA.S_arxiv_1809_07191

def omaStabEnd (G : AddSubgroup ℚ) : omaStab G →+* AddMonoid.End G where
  toFun r := AddMonoidHom.mk' (fun x => ⟨(r:ℚ)*(x:ℚ),r.property _ x.property⟩) (by intro a b; apply Subtype.ext; exact mul_add _ _ _)
  map_one' := by ext x; change 1 * (x:ℚ) = (x:ℚ); simp
  map_zero' := by ext x; change 0 * (x:ℚ) = 0; simp
  map_add' := by intro a b; ext x; exact add_mul _ _ _
  map_mul' := by intro a b; ext x; exact mul_assoc _ _ _

namespace OMA.S_arxiv_1809_07191

end OMA.S_arxiv_1809_07191

theorem omaStab_inj (G : AddSubgroup ℚ) (hG : (1:ℚ) ∈ G) : Function.Injective (omaStabEnd G) := by
  intro a b h
  apply Subtype.ext
  have h' := congrArg (fun f : AddMonoid.End G => (f ⟨1,hG⟩ : ℚ)) h
  change (a:ℚ)*1 = (b:ℚ)*1 at h'
  simpa only [mul_one] using h'

theorem omaEndScalar (G : AddSubgroup ℚ) (hG : (1:ℚ) ∈ G) (f : AddMonoid.End G) (x : G) : (f x : ℚ) = (f ⟨1,hG⟩ : ℚ)*(x:ℚ) := by
  let t := (x:ℚ)
  have hd : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have ht := (div_eq_iff hd).mp (Rat.num_div_den t)
  have hr : t.den • x = t.num • (⟨1,hG⟩ : G) := by
    apply Subtype.ext
    change t.den • t = t.num • (1:ℚ)
    rw [nsmul_eq_mul,zsmul_eq_mul,mul_one,mul_comm,← ht]
  have hf := congrArg (fun z : G => (z:ℚ)) (end_apply_zsmul_relation G hG f x t.num t.den hr)
  change t.den • (f x : ℚ) = t.num • (f ⟨1,hG⟩ : ℚ) at hf
  rw [nsmul_eq_mul,zsmul_eq_mul,ht] at hf
  apply mul_right_cancel₀ hd
  change (f x:ℚ) * (t.den:ℚ) = (f ⟨1,hG⟩:ℚ)*t*(t.den:ℚ)
  linear_combination hf

namespace OMA.S_arxiv_1809_07191

lemma oma_invprime_mem_of_invden (S : Subring ℚ) (p d : ℕ) (hd : d ≠ 0) (hp : p ∣ d) (h : (d : ℚ)⁻¹ ∈ S) : (p : ℚ)⁻¹ ∈ S := by
  obtain ⟨k,rfl⟩ := hp
  have hk : k ≠ 0 := fun e => hd (by simp [e])
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have := S.mul_mem (natCast_mem S k) h
  simpa [Nat.cast_mul, mul_inv_rev, ← mul_assoc, hk'] using this

lemma oma_invprime_gen (G : AddSubgroup ℚ) (p : ℕ) (hp : p.Prime) (h : (p : ℚ)⁻¹ ∈ omaStab G) : (p : ℚ)⁻¹ ∈ invertedPrimes G := by
  refine ⟨p,hp,rfl,?_⟩
  intro x hx n
  have H := (omaStab G).pow_mem h n
  change ∀ y ∈ G, ((p : ℚ)⁻¹)^n * y ∈ G at H
  simpa [div_eq_mul_inv, mul_comm, inv_pow] using H x hx

lemma pred_proposition_5_2 : ∀ G : AddSubgroup ℚ, (1:ℚ) ∈ G → omaStab G ≤ Subring.closure (invertedPrimes G) := by
  intro G _ x hx
  have H := oma_invden_mem_of_scalar (omaStab G) x hx
  have D := oma_invNat_mem_of_primes (Subring.closure (invertedPrimes G)) x.den x.den_nz (fun p hp hpd => Subring.subset_closure (oma_invprime_gen G p hp (oma_invprime_mem_of_invden _ _ _ x.den_nz hpd H)))
  nth_rw 1 [← Rat.num_div_den x]
  rw [div_eq_mul_inv]
  exact Subring.mul_mem _ (intCast_mem _ _) D

lemma omaStab_eq_closure (G : AddSubgroup ℚ) (hG : (1:ℚ) ∈ G) :
    omaStab G = Subring.closure (invertedPrimes G) := by
  apply le_antisymm
  · exact pred_proposition_5_2 G hG
  · exact omaClosure_le G

lemma omaSurjFinal (G : AddSubgroup ℚ) (hG : (1:ℚ) ∈ G) : Function.Surjective (omaStabEnd G) := by
  intro f
  have hr : (f ⟨1,hG⟩ : ℚ) ∈ omaStab G := by
    intro x hx
    exact (omaEndScalar G hG f ⟨x,hx⟩) ▸ (f ⟨x,hx⟩).property
  refine ⟨⟨_,hr⟩, ?_⟩
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change (f ⟨1,hG⟩ : ℚ) * (x:ℚ) = (f x : ℚ)
  exact (omaEndScalar G hG f x).symm

end OMA.S_arxiv_1809_07191

open OMA.S_arxiv_1809_07191 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_07191.main := by
  intro G hG
  rw [← omaStab_eq_closure G hG]
  exact ⟨RingEquiv.ofBijective (omaStabEnd G) ⟨omaStab_inj G hG, omaSurjFinal G hG⟩⟩
