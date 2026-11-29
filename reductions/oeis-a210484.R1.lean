import OMAStatements.S_oeis_a210484

-- Reduction oeis-a210484.R1. Credit: @minimumnz
namespace OMA.R_oeis_a210484_R1
open OMA.S_oeis_a210484

private theorem heron_param (m n : ℕ) :
    area ((n*(m+n))^2+(m*n)^2) ((m*(m+n))^2+(m*n)^2)
      ((m*(m+n))^2+(n*(m+n))^2) =
      ((m*n*(m+n))^2*(m^2+m*n+n^2) : ℕ) := by
  unfold area semi
  push_cast
  rw [← Real.sqrt_sq (by positivity : 0 ≤ ((m:ℝ)*n*(m+n))^2*(m^2+m*n+n^2))]
  congr 1
  ring

private theorem parameters_unique {a b c d : ℕ} (hba : b ≤ a) (hdc : d ≤ c)
    (hu : a*b*(a+b) = c*d*(c+d)) (hv : a^2+a*b+b^2 = c^2+c*d+d^2) :
    a = c ∧ b = d := by
  zify at hu hv hba hdc ⊢
  let s : ℤ := a+b
  let t : ℤ := c+d
  have hp : (s-t)*(s^2+s*t+t^2-((a:ℤ)^2+a*b+b^2)) = 0 := by
    dsimp [s,t]
    linear_combination hu + ((c:ℤ)+d)*hv
  have hs : s=t := by
    rcases mul_eq_zero.mp hp with h|h
    · omega
    · dsimp [s,t] at h ⊢
      nlinarith [mul_nonneg (show 0 ≤ (a:ℤ) by positivity) (show 0 ≤ (b:ℤ) by positivity),
        mul_nonneg (show 0 ≤ (a:ℤ)+b by positivity) (show 0 ≤ (c:ℤ)+d by positivity),
        sq_nonneg ((c:ℤ)+d)]
  change (a:ℤ)+b = c+d at hs
  have hprod : (a:ℤ)*b = c*d := by linear_combination (((a:ℤ)+b)+(c+d))*hs - hv
  have hroot : ((a:ℤ)-c)*(a-d)=0 := by linear_combination (a:ℤ)*hs - hprod
  rcases mul_eq_zero.mp hroot with h|h <;> omega

private theorem collision_prime {u v w z : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hz : v < z) (eq : u^2*v = w^2*z) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ p^2 ∣ z := by
  have hz0 : z ≠ 0 := by omega
  have hnot : ¬ z.factorization ≤ v.factorization := by
    intro h
    exact (not_le_of_gt hz) (Nat.le_of_dvd hv ((Nat.factorization_le_iff_dvd hz0 hv.ne').mp h))
  obtain ⟨p,hlt⟩ : ∃ p, v.factorization p < z.factorization p := by
    by_contra! h
    exact hnot h
  have mem {a : ℕ} (h : 0 < a.factorization p) : p ∈ a.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hp := Nat.prime_of_mem_primeFactors (mem (show 0 < z.factorization p by omega))
  have h := congrArg (fun k : ℕ => k.factorization p) eq
  simp only [Nat.factorization_mul (pow_ne_zero 2 hu.ne') hv.ne',
    Nat.factorization_mul (pow_ne_zero 2 hw.ne') hz0, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  refine ⟨p,hp,?_,(hp.pow_dvd_iff_le_factorization hz0).2 (by omega)⟩
  exact Nat.dvd_of_mem_primeFactors (mem (by omega : 0 < u.factorization p))

private theorem norm_prime {m n p : ℕ} (co : m.Coprime n) (hp : p.Prime)
    (hd : p^2 ∣ m^2+m*n+n^2) : p % 3 = 1 := by
  have hd1 : p ∣ m^2+m*n+n^2 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
  have hp3 : p ≠ 3 := by
    rintro rfl
    have finite : ∀ a b : Fin 9, 9 ∣ a.val^2+a.val*b.val+b.val^2 →
        3 ∣ a.val ∧ 3 ∣ b.val := by decide
    have hmod : m^2+m*n+n^2 ≡ (m%9)^2+(m%9)*(n%9)+(n%9)^2 [MOD 9] :=
      ((Nat.mod_modEq m 9).symm.pow 2 |>.add ((Nat.mod_modEq m 9).symm.mul
        (Nat.mod_modEq n 9).symm)).add ((Nat.mod_modEq n 9).symm.pow 2)
    have ⟨h1,h2⟩ := finite ⟨m%9,Nat.mod_lt _ (by decide)⟩ ⟨n%9,Nat.mod_lt _ (by decide)⟩
      (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
    have hg : 3 ∣ m.gcd n := Nat.dvd_gcd (by change 3 ∣ m%9 at h1; omega)
      (by change 3 ∣ n%9 at h2; omega)
    rw [co] at hg
    omega
  let : Fact p.Prime := ⟨hp⟩
  have heq : (m:ZMod p)^2+m*n+n^2=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (m^2+m*n+n^2) p).2 hd1
  have hn : (n:ZMod p) ≠ 0 := by
    intro h
    have hm : (m:ZMod p) = 0 := by simpa [h] using heq
    have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff m p).mp hm) ((ZMod.natCast_eq_zero_iff n p).mp h)
    rw [co] at hg
    exact hp.not_dvd_one hg
  let x : ZMod p := m/n
  have hx : x^2+x+1 = 0 := by dsimp [x]; field_simp; linear_combination heq
  have hx1 : x ≠ 1 := by
    intro h
    have h3 : ((3:ℕ) : ZMod p) = 0 := by rw [h] at hx; linear_combination hx
    rcases (Nat.dvd_prime Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h3) with hh|hh
    · exact hp.ne_one hh
    · exact hp3 hh
  have hx3 : x^3=1 := by linear_combination (x-1)*hx
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx3
  have ho : orderOf x = 3 := ((Nat.dvd_prime Nat.prime_three).mp
    (orderOf_dvd_of_pow_eq_one hx3)).resolve_left (fun h => hx1 (orderOf_eq_one_iff.mp h))
  have hd3 := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at hd3
  have := hp.two_le
  omega

/-- Jackson's parametrization of all primitive integer Soddyian triangles. -/
def H1 : Prop := ∀ a b c : ℕ, IsPrimSoddyian a b c → ∃ m n : ℕ,
  0 < n ∧ n ≤ m ∧ m.Coprime n ∧ a = (n*(m+n))^2+(m*n)^2 ∧
  b = (m*(m+n))^2+(m*n)^2 ∧ c = (m*(m+n))^2+(n*(m+n))^2

/-- Only ordered pairs of different norms with this cross-divisibility can collide. -/
def H2 : Prop := ∀ a b c d p : ℕ, 0 < b → b ≤ a → a.Coprime b →
  0 < d → d ≤ c → c.Coprime d → a^2+a*b+b^2 < c^2+c*d+d^2 →
  p.Prime → p % 3 = 1 → p ∣ a*b*(a+b) → p^2 ∣ c^2+c*d+d^2 →
  (a*b*(a+b))^2*(a^2+a*b+b^2) ≠ (c*d*(c+d))^2*(c^2+c*d+d^2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210484.main := by
  intro param distinct a b c a' b' c' h h' he
  obtain ⟨i,j,hj,hji,hco,rfl,rfl,rfl⟩ := param a b c h
  obtain ⟨k,l,hl,hlk,hco',rfl,rfl,rfl⟩ := param a' b' c' h'
  rw [heron_param,heron_param] at he
  have eq : (i*j*(i+j))^2*(i^2+i*j+j^2) = (k*l*(k+l))^2*(k^2+k*l+l^2) := by exact_mod_cast he
  have hi : 0 < i := by omega
  have hk : 0 < k := by omega
  rcases lt_trichotomy (i^2+i*j+j^2) (k^2+k*l+l^2) with hv|hv|hv
  · obtain ⟨p,hp,hd,hs⟩ := collision_prime (by positivity) (by positivity) (by positivity) hv eq
    exact (distinct i j k l p hj hji hco hl hlk hco' hv hp (norm_prime hco' hp hs) hd hs eq).elim
  · have hsq : (i*j*(i+j))^2 = (k*l*(k+l))^2 := by
      rw [hv] at eq
      exact Nat.eq_of_mul_eq_mul_right (by positivity) eq
    obtain ⟨rfl,rfl⟩ := parameters_unique hji hlk ((pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hsq) hv
    exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨p,hp,hd,hs⟩ := collision_prime (by positivity) (by positivity) (by positivity) hv eq.symm
    exact (distinct k l i j p hl hlk hco' hj hji hco hv hp (norm_prime hco hp hs) hd hs eq.symm).elim

end OMA.R_oeis_a210484_R1
