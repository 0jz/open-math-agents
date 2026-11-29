import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5
import Mathlib

/-! Reduce the rough-exponent count to large full-order primes and high multiplicities at smaller recipient primes.
The latter are measured against the whole source exponent.
The middle range has at most `2 * h^2 * J^2` sources for every fixed power `h`.
The separation estimate uses a count of small products in the units modulo an odd prime power. -/

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R5.H3.R2
-- Credit: @jaredsaintaubin
-- uses note #228570
-- uses note #228571
-- uses note #228573
-- uses note #468700

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2
open Polynomial
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5 (cyclo_order double_cyclo_dvd)

/-- A witness whose full-order recipient primes all exceed a chosen power. -/
def H1 : Prop :=
  ∀ J : ℕ, ∃ b M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E P : Finset ℕ, E.card ≤ J →
    (∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      (∃ l ∈ (n.factorization p).primeFactors, M + 2 < l ∧
        (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → l ^ b < r)) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → r ∈ E)) → P.card ≤ C

/-- A single full-order recipient divides the successor with multiplicity larger than a power
of the whole source exponent. A corresponding power of that recipient lies below the source prime. -/
def H2 : Prop :=
  ∀ J : ℕ, ∃ b M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E P : Finset ℕ, E.card ≤ J →
    (∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      (∃ l ∈ (n.factorization p).primeFactors, M + 2 < l ∧
        (∃ r : ℕ, r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
          orderOf (p : ZMod r) = 2 * n.factorization p ∧ (n.factorization p) ^ b < (p ^ n.factorization p + 1).factorization r ∧
            r ^ ((n.factorization p) ^ b) < p)) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → r ∈ E)) → P.card ≤ C

-- The next two lemmas are from @futurum-dev in the merged sibling reduction R4.
theorem other_index_prime {z N p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r≠p)
    (hN : N≠0) (hpz : ¬p∣z) (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) (hrN : r∣N) :
    r<p := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := Nat.dvd_ordCompl_of_dvd_not_dvd (p:=p) hrN
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
  rw [← cyclo_order hp hN hd] at hv
  have hpm : orderOf (z : ZMod p) ∣ p-1 := ZMod.orderOf_dvd_card_sub_one
    (mt (CharP.cast_eq_zero_iff _ _ _).1 hpz)
  have le := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) (hv.trans hpm)
  omega

theorem exceptional_once {z N p : ℕ} (hz : 1<z) (hN : 0<N)
    (hp : p.Prime) (ho : Odd p) (hpN : p∣N)
    (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) :
    ((eval (z:ℤ) (cyclotomic N ℤ)).natAbs).factorization p ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let k := N/p
  have keq : k*p=N := Nat.div_mul_cancel hpN
  have hk : 0<k := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
  have hklt : k<N := by rw [←keq]; exact lt_mul_of_one_lt_right hk hp.one_lt
  have hkdiv : k∣N := keq ▸ dvd_mul_right k p
  let x := z^k
  have hx : 1<x := one_lt_pow₀ hz hk.ne'
  have horder : orderOf (z:ZMod p) ∣ k := by
    rw [cyclo_order hp hN.ne' hd,← Nat.ordCompl_div_of_dvd hp hpN]
    exact Nat.ordCompl_dvd _ _
  have hxg : (x:ZMod p)=1 := by simpa [x] using (orderOf_dvd_iff_pow_eq_one.mp horder)
  have hsub : p∣x-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hx.le,Nat.cast_one,hxg,sub_self])
  have hxn : ¬ p∣x := fun h => by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact one_ne_zero (hxg ▸ this)
  have val := padicValNat.pow_sub_pow ho hx hsub hxn (n:=p) hp.ne_zero
  rw [one_pow,padicValNat_self] at val
  have D := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨hkdiv,hklt⟩)
  have E := map_dvd (evalRingHom (z:ℤ)) D
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at E
  have ex1 : (z:ℤ)^k-1=((x-1:ℕ):ℤ) := by rw [Nat.cast_sub hx.le]; push_cast; rfl
  have ex2 : (z:ℤ)^N-1=((x^p-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (one_le_pow₀ hx.le),Nat.cast_one,←keq,pow_mul]
    push_cast
    rfl
  rw [ex1,ex2] at E
  have dd := Int.natAbs_dvd_natAbs.mpr E
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at dd
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have vpos : V≠0 := by
    have le := sub_one_lt_natAbs_cyclotomic_eval (n:=N) (q:=z) (by omega : 1<N) (by omega)
    change z-1<V at le; omega
  have xn : x^p-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hp.ne_zero)
  have g := (Nat.factorization_le_iff_dvd (mul_ne_zero (Nat.sub_ne_zero_of_lt hx) vpos) xn).mpr dd p
  rw [Nat.factorization_mul (Nat.sub_ne_zero_of_lt hx) vpos,Finsupp.add_apply] at g
  rw [Nat.factorization_def _ hp,Nat.factorization_def (x^p-1) hp,val] at g
  change V.factorization p ≤ 1
  omega

theorem oddCapacity {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (qp : q.Prime) (q2 : q≠2) :
    (∑p∈n.primeFactors,(p^n.factorization p+1).factorization q)=n.factorization q := by
  let a (p : ℕ):=p^n.factorization p+1
  obtain ⟨nz,prod⟩:=sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod nz.ne'] at prod
  have eq : (∏p∈n.primeFactors,a p)=2*n := by simpa only [a,Nat.add_comm 1] using prod
  have notdvd : ¬q∣2 := fun h=>q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)
  change (∑p∈n.primeFactors,(a p).factorization q)=_
  rw [←Nat.factorization_prod_apply (fun p (_ : p∈n.primeFactors)=>by dsimp [a]; omega),eq,
    Nat.factorization_mul (by decide) nz.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd notdvd,zero_add]

theorem valueDvd {p e : ℕ} (pp : 1<p) (ep : 0<e) : (eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs∣p^e+1 :=
  double_cyclo_dvd ep pp

theorem valuePos {p e : ℕ} (pp : 1<p) (ep : 0<e) : 0<(eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs :=
  Nat.pos_of_dvd_of_pos (valueDvd pp ep) (Nat.succ_pos _)

theorem imprimitiveOnce {p e r : ℕ} (pp:p.Prime) (p2:p≠2) (e2:2≤e) (rp:r.Prime)
    (ix:r∣2*e) : ((eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs).factorization r≤1 := by
  by_cases dv:r∣(eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs
  · by_cases r2:r=2
    · subst r
      have even : Even e := by
        by_contra neg
        have od := Nat.not_even_iff_odd.mp neg
        obtain ⟨l,lp,ld⟩:=Nat.exists_prime_and_dvd (by omega : e≠1)
        have l2 : l≠2 := fun h=>od.not_two_dvd_nat (h ▸ ld)
        have bad:=other_index_prime Nat.prime_two lp l2 (by positivity : 2*e≠0)
          (pp.odd_of_ne_two p2).not_two_dvd_nat dv (ld.trans (dvd_mul_left e 2))
        exact (Nat.not_lt.mpr lp.two_le) bad
      obtain ⟨k,hk⟩:=even
      have not4 : ¬4∣p^e+1 := by
        intro h
        have z:((p^e+1:ℕ):ZMod 4)=0 := (ZMod.natCast_eq_zero_iff ..).mpr h
        rw [hk,pow_add] at z
        push_cast at z
        have sq : ∀u : ZMod 4,u*u+1≠0 := by decide
        exact sq _ z
      have no : ¬2^2∣(eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs := fun h=>not4 (h.trans (valueDvd pp.one_lt (by omega)))
      have h:=mt (Nat.prime_two.pow_dvd_iff_le_factorization (valuePos pp.one_lt (by omega)).ne').mpr no
      omega
    · exact exceptional_once pp.one_lt (by positivity : 0<2*e) rp (rp.odd_of_ne_two r2) ix dv
  · rw [Nat.factorization_eq_zero_of_not_dvd dv]
    exact Nat.zero_le _

theorem largestMem {N : ℕ} (non : N.primeFactors.Nonempty) : (N.primeFactors.sup id)∈N.primeFactors := by
  obtain ⟨l,lm,m⟩:=N.primeFactors.exists_max_image id non
  have eq : (N.primeFactors.sup id)=l := le_antisymm (Finset.sup_le (fun q hq=>m q hq)) (Finset.le_sup (f:=id) lm)
  exact eq ▸ lm

theorem maxImprimitive {p e r : ℕ} (pp:p.Prime) (e2:2≤e) (rp:r.Prime)
    (ix:r∣2*e) (dv:r∣(eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs) : r=((2 * e).primeFactors.sup id) := by
  have nz : 2*e≠0 := by positivity
  have sup := dv.trans (valueDvd pp.one_lt (by omega))
  have no:¬r∣p := fun h=>rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self _ (by omega : e≠0)))).mp sup)
  apply le_antisymm (Finset.le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨rp,ix,nz⟩))
  apply Finset.sup_le
  intro q hq
  by_cases eq:q=r
  · exact eq.le
  · exact (other_index_prime rp (Nat.prime_of_mem_primeFactors hq) eq nz no dv (Nat.dvd_of_mem_primeFactors hq)).le

theorem primitiveMaxBudget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P E : Finset ℕ)
    (ps:P⊆(n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1))) (closed : ∀p∈P,∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → r∈E) :
    (∏p∈P,(eval (p : ℤ) (cyclotomic (2 * n.factorization p) ℤ)).natAbs) ∣
      (∏p∈P,((2 * n.factorization p).primeFactors.sup id))*(∏r∈E∩(n.primeFactors.erase 2),r^(n.factorization r)) := by
  classical
  let T:=E∩(n.primeFactors.erase 2)
  let f (p : ℕ):=(eval (p : ℤ) (cyclotomic (2 * n.factorization p) ℤ)).natAbs
  let W:=∏p∈P,f p
  let I:=∏p∈P,((2 * n.factorization p).primeFactors.sup id)
  let Z:=∏r∈T,r^(n.factorization r)
  have data' (p : ℕ) (hp:p∈P) : p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ 2≤n.factorization p := by
    obtain ⟨mem,p2,er⟩:=Finset.mem_filter.mp (ps hp)
    have pp:=Nat.prime_of_mem_primeFactors mem
    have ep:=pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    exact ⟨mem,pp,p2,by omega⟩
  have fp (p : ℕ) (hp:p∈P) : 0<f p := valuePos (data' p hp).2.1.one_lt (by have:=(data' p hp).2.2.2; omega)
  have ip (p : ℕ) (hp:p∈P) : 0< ((2 * n.factorization p).primeFactors.sup id) := by
    have h:=(data' p hp).2.2.2
    have hm : 2∈(2*n.factorization p).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,by positivity⟩
    exact lt_of_lt_of_le (by decide : 0<2) (Finset.le_sup (f:=id) hm)
  have wp : 0<W := Finset.prod_pos fp
  have iz : 0<I := Finset.prod_pos ip
  have zp : 0<Z := Finset.prod_pos (fun r hr=>pow_pos (Nat.prime_of_mem_primeFactors
    (Finset.mem_erase.mp (Finset.mem_inter.mp hr).2).2).pos _)
  change W∣I*Z
  rw [←Nat.factorization_le_iff_dvd wp.ne' (Nat.mul_pos iz zp).ne']
  intro r
  rw [Nat.factorization_mul iz.ne' zp.ne',Finsupp.add_apply]
  by_cases rp:r.Prime
  · by_cases rt:r∈T
    · obtain ⟨_,r2,rn⟩:=show r∈E ∧ r≠2 ∧ r∈n.primeFactors from
        ⟨(Finset.mem_inter.mp rt).1,Finset.mem_erase.mp (Finset.mem_inter.mp rt).2⟩
      have y : W.factorization r ≤ n.factorization r := by
        dsimp only [W]
        rw [Nat.factorization_prod_apply (fun p hp=>(fp p hp).ne'),←oddCapacity hn rp r2]
        apply (Finset.sum_le_sum (g:=fun p=>(p^n.factorization p+1).factorization r) (fun p hp=>?_)).trans
          (Finset.sum_le_sum_of_subset (show P⊆n.primeFactors from fun p hp=>(data' p hp).1))
        have d:=(data' p hp)
        exact (Nat.factorization_le_iff_dvd (fp p hp).ne' (Nat.succ_ne_zero _)).mpr (valueDvd d.2.1.one_lt (by omega)) r
      have hz : r^(n.factorization r)∣Z := Finset.dvd_prod_of_mem (fun x=>x^(n.factorization x)) rt
      have b:=(rp.pow_dvd_iff_le_factorization zp.ne').mp hz
      omega
    · have point (p : ℕ) (hp:p∈P) : (f p).factorization r≤(((2 * n.factorization p).primeFactors.sup id)).factorization r := by
        by_cases dv:r∣f p
        · obtain ⟨pm,pp,p2,pe⟩:=data' p hp
          have ix : r∣2*n.factorization p := by
            by_contra nd
            have r2 : r≠2 := fun h=>nd (h ▸ dvd_mul_right ..)
            have suc:=dv.trans (valueDvd pp.one_lt (by omega : 0<n.factorization p))
            have cc:=oddCapacity hn rp r2
            have pos : 0<(p^n.factorization p+1).factorization r := rp.factorization_pos_of_dvd (Nat.succ_ne_zero _) suc
            have w:=(Finset.single_le_sum (f:=fun a : ℕ=>(a^n.factorization a+1).factorization r) (fun _ _=>Nat.zero_le _) pm)
            rw [cc] at w
            have rn : r∈n.primeFactors := by
              rw [←Nat.support_factorization,Finsupp.mem_support_iff]
              exact (pos.trans_le w).ne'
            have ord:=cyclo_order rp (by omega : 2*n.factorization p≠0) dv
            rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ rp).mpr (Or.inr nd)] at ord
            exact rt (Finset.mem_inter.mpr ⟨closed p hp r ⟨rn,r2,suc,ord⟩,Finset.mem_erase.mpr ⟨r2,rn⟩⟩)
          have m:=maxImprimitive pp pe rp ix dv
          rw [←m,rp.factorization_self]
          exact imprimitiveOnce pp p2 pe rp ix
        · rw [Nat.factorization_eq_zero_of_not_dvd dv]
          exact Nat.zero_le _
      have y : W.factorization r≤I.factorization r := by
        dsimp only [W,I]
        rw [Nat.factorization_prod_apply (fun p hp=>(fp p hp).ne'),Nat.factorization_prod_apply (fun p hp=>(ip p hp).ne')]
        exact Finset.sum_le_sum point
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ rp]
    exact Nat.zero_le _

theorem sqLeFourTwo (r : ℕ) : r^2≤4*2^(r-1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    by_cases low:r≤2
    · interval_cases r <;> decide
    · have h : (r+1)^2≤2*r^2 := by nlinarith only [show 3≤r by omega,Nat.zero_le ((r-3)*(r-3)),Nat.mul_le_mul_left r (show 3≤r by omega)]
      have eq : r-1+1=r := by omega
      calc
        (r+1)^2 ≤ 2*r^2 := h
        _ ≤ 2*(4*2^(r-1)) := Nat.mul_le_mul_left _ ih
        _ = 4*2^((r+1)-1) := by simp only [Nat.add_sub_cancel]; nth_rw 2 [←eq]; rw [pow_succ]; ring

theorem indexCost {p e : ℕ} (p3 : 3≤p) (ep : 0<e) :
    (((2 * e).primeFactors.sup id))^2≤4*(p-1)^(2*e).totient := by
  let N:=2*e
  have nz : N≠0 := by dsimp [N]; positivity
  have two : 2∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,nz⟩
  have mem:=largestMem ⟨2,two⟩
  have pr:=Nat.prime_of_mem_primeFactors mem
  have dv:=Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors mem)
  rw [Nat.totient_prime pr] at dv
  have low:=Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero nz)) dv
  have powers : 2^((N.primeFactors.sup id)-1)≤(p-1)^N.totient :=
    (Nat.pow_le_pow_right (by decide : 0<2) low).trans (Nat.pow_le_pow_left (by omega) _)
  exact (sqLeFourTwo ((N.primeFactors.sup id))).trans (Nat.mul_le_mul_left 4 powers)

private theorem readLeft {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (a b : ℕ) :
    (p^a*q^b).factorization p=a := by
  rw [Nat.factorization_mul (pow_pos pp.pos _).ne' (pow_pos qp.pos _).ne',Finsupp.add_apply,
    Nat.factorization_pow_self pp,qp.factorization_pow,Finsupp.single_apply,if_neg ne.symm,add_zero]

/-- The residue classes of the small products are distinct roots in a cyclic unit group. -/
theorem mixedBox {p q r k e f a b : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (rp : r.Prime) (r2 : r≠2) (ep : 0<e) (fp : 0<f) (kp : 0<k)
    (pd : r^k∣p^e+1) (qd : r^k∣q^f+1) (room : 2*e.lcm f < (a+1)*(b+1)) :
    r^k ≤ p^a*q^b := by
  classical
  by_contra! small
  let M := r^k
  let : NeZero M := ⟨(pow_pos rp.pos k).ne'⟩
  let : IsCyclic (ZMod M)ˣ := ZMod.isCyclic_units_of_prime_pow r rp r2 k
  have rm : r∣M := dvd_pow_self _ kp.ne'
  have cop (x t : ℕ) (tp : 0<t) (d : M∣x^t+1) : x.Coprime M := by
    have no : ¬r∣x := fun h=>rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self _ tp.ne'))).mp (rm.trans d))
    exact (rp.coprime_iff_not_dvd.mpr no).symm.pow_right _
  let u := ZMod.unitOfCoprime p (cop p e ep pd)
  let v := ZMod.unitOfCoprime q (cop q f fp qd)
  have root (x t : ℕ) (tp : 0<t) (d : M∣x^t+1) : (ZMod.unitOfCoprime x (cop x t tp d))^(2*t)=1 := by
    apply Units.ext
    have h := (ZMod.natCast_eq_zero_iff ..).mpr d
    change ((x^t+1:ℕ):ZMod M)=0 at h
    push_cast at h ⊢
    have neg : (x:ZMod M)^t = -1 := eq_neg_of_add_eq_zero_left h
    rw [ZMod.coe_unitOfCoprime,mul_comm,pow_mul,neg]
    norm_num
  let N := 2*e.lcm f
  have up : u^N=1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one (root p e ep pd)).trans (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_left e f)))
  have vp : v^N=1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one (root q f fp qd)).trans (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_right e f)))
  let S := Finset.range (a+1) ×ˢ Finset.range (b+1)
  let T := Finset.univ.filter (fun z : (ZMod M)ˣ=>z^N=1)
  let zmap := fun ij : ℕ×ℕ=>u^ij.1*v^ij.2
  have inc : Set.MapsTo zmap S T := by
    intro ij _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    dsimp only [zmap]
    rw [mul_pow,←pow_mul,←pow_mul,mul_comm ij.1,mul_comm ij.2,pow_mul u N ij.1,pow_mul v N ij.2,
      up,vp,one_pow,one_pow,one_mul]
  have bound (ij : ℕ×ℕ) (hi : ij∈S) : p^ij.1*q^ij.2 < M := by
    obtain ⟨i,j⟩ := Finset.mem_product.mp hi
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right pp.pos (Nat.le_of_lt_succ (Finset.mem_range.mp i)))
      (Nat.pow_le_pow_right qp.pos (Nat.le_of_lt_succ (Finset.mem_range.mp j)))).trans_lt small
  have inj : Set.InjOn zmap (S:Set (ℕ×ℕ)) := by
    intro x hx y hy he
    have z := congrArg Units.val he
    change ↑(u^x.1*v^x.2) = (↑(u^y.1*v^y.2):ZMod M) at z
    simp only [u,v,Units.val_mul,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,←Nat.cast_pow,←Nat.cast_mul] at z
    have mo := (ZMod.natCast_eq_natCast_iff ..).mp z
    change (p^x.1*q^x.2)%M=(p^y.1*q^y.2)%M at mo
    rw [Nat.mod_eq_of_lt (bound x hx),Nat.mod_eq_of_lt (bound y hy)] at mo
    apply Prod.ext
    · exact (readLeft pp qp ne ..).symm.trans ((congrArg (fun t : ℕ=>t.factorization p) mo).trans (readLeft pp qp ne ..))
    · rw [mul_comm (p^x.1),mul_comm (p^y.1)] at mo
      exact (readLeft qp pp ne.symm ..).symm.trans ((congrArg (fun t : ℕ=>t.factorization q) mo).trans (readLeft qp pp ne.symm ..))
  have count := Finset.card_le_card_of_injOn zmap inc inj
  have cap : T.card≤N := IsCyclic.card_pow_eq_one_le (by dsimp [N]; positivity)
  exact (Nat.not_le.mpr room) (by simpa [S] using count.trans cap)

theorem heavyRecipient {n p G J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mem : p∈(n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1)))
    (E : Finset ℕ) (cap : E.card ≤ J) (closed : ∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → r∈E)
    (density : n.factorization p ≤ G*(2*n.factorization p).totient) :
    ∃r∈E, r.Prime ∧ r≠2 ∧ ∃k : ℕ, 0<k ∧ r^k∣p^(n.factorization p)+1 ∧
      p^(n.factorization p)≤(r^k)^(8*G*J) := by
  classical
  let e := n.factorization p
  let I := ((2 * e).primeFactors.sup id)
  let V := (eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs
  let T := E∩n.primeFactors.erase 2
  let Z := ∏r∈T,r^(n.factorization r)
  let W := V.gcd Z
  let t := (2*e).totient
  let basePower := (p-1)^t
  obtain ⟨pn,p2,er⟩ := Finset.mem_filter.mp mem
  have pp := Nat.prime_of_mem_primeFactors pn
  have ep : 0<e := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pn)
  have e2 : 2≤e := by change e≠1 at er; omega
  have p3 : 3≤p := by have := pp.two_le; omega
  have nz : 0<2*e := by omega
  have tp : 0<t := Nat.totient_pos.mpr nz
  have t2 : 2≤t := by
    obtain ⟨i,hi⟩ := Nat.totient_even (by omega : 2 < 2*e)
    change t=i+i at hi
    omega
  have x4 : 4≤basePower := (Nat.pow_le_pow_left (by omega : 2≤p-1) 2).trans (Nat.pow_le_pow_right (by omega) t2)
  have cost : I^2≤4*basePower := indexCost p3 ep
  have growth : basePower<V := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=p) (by omega : 1<2*e) (by omega)
  have zp : 0<Z := Finset.prod_pos fun r hr=>pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_inter.mp hr).2).2).pos _
  have vp : 0<V := (Nat.zero_le _).trans_lt growth
  have wp : 0<W := Nat.gcd_pos_of_pos_left _ vp
  have loc := primitiveMaxBudget hn {p} E (Finset.singleton_subset_iff.mpr mem) (by simpa using closed)
  simp only [Finset.prod_singleton] at loc
  have bounded : V∣I*W := dvd_mul_gcd_of_dvd_mul loc
  have ip : 0<I := by
    have two : 2∈(2*e).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,nz.ne'⟩
    exact lt_of_lt_of_le (by decide : 0<2) (Finset.le_sup (f:=id) two)
  have le := Nat.le_of_dvd (Nat.mul_pos ip wp) bounded
  have xlt : basePower<4*W^2 := by
    have sq := Nat.pow_lt_pow_left (growth.trans_le le) (by decide : 2≠0)
    rw [mul_pow] at sq
    have c := Nat.mul_le_mul_right (W^2) cost
    by_contra! bad
    have d := Nat.mul_le_mul_left basePower bad
    nlinarith only [sq,c,d]
  have wlarge : 1<W := by
    by_contra! tiny
    have eq : W=1 := by omega
    rw [eq] at xlt
    omega
  have xpow : basePower≤W^4 := by
    apply xlt.le.trans
    rw [show W^4=W^2*W^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2≤W) 2)
  have support : W.primeFactors ⊆ T := by
    intro r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have dz : r∣Z := (Nat.dvd_of_mem_primeFactors hr).trans (Nat.gcd_dvd_right V Z)
    obtain ⟨s,hs,sd⟩ := (Prime.dvd_finsetProd_iff rp.prime _).mp dz
    have sp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_inter.mp hs).2).2
    exact (show r=s from (Nat.prime_dvd_prime_iff_eq rp sp).mp (rp.dvd_of_dvd_pow sd)) ▸ hs
  have sz : W.primeFactors.card ≤ J := (Finset.card_le_card (support.trans Finset.inter_subset_left)).trans cap
  have minmem : W.minFac∈W.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,wp.ne'⟩
  obtain ⟨r,hr,top⟩ := W.primeFactors.exists_max_image (fun r=>r^W.factorization r) ⟨_,minmem⟩
  let k := W.factorization r
  have rp := Nat.prime_of_mem_primeFactors hr
  have kp : 0<k := rp.factorization_pos_of_dvd wp.ne' (Nat.dvd_of_mem_primeFactors hr)
  have wtop : W≤(r^k)^J := calc
    W = ∏s∈W.primeFactors,s^W.factorization s := Nat.prod_primeFactors_pow_factorization wp.ne'
    _ ≤ ∏_s∈W.primeFactors,r^k := Finset.prod_le_prod' top
    _ ≤ _ := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right (pow_pos rp.pos _) sz
  have sd := (rp.pow_dvd_iff_le_factorization wp.ne').mpr (le_refl k)
  refine ⟨r,(Finset.mem_inter.mp (support hr)).1,rp,(Finset.mem_erase.mp (Finset.mem_inter.mp (support hr)).2).1,
    k,kp,(sd.trans (Nat.gcd_dvd_left V Z)).trans (valueDvd pp.one_lt ep),?_⟩
  have pb : p≤(p-1)^2 := by
    have eq : p=p-1+1 := by omega
    nlinarith [Nat.mul_le_mul (by omega : 2≤p-1) (show p-1≤p-1 from le_rfl)]
  change p^e≤_
  calc
    p^e ≤ ((p-1)^2)^(G*t) := (Nat.pow_le_pow_left pb e).trans (Nat.pow_le_pow_right (pow_pos (by omega : 0<p-1) 2) density)
    _ = basePower^(2*G) := by dsimp [basePower]; rw [←pow_mul,←pow_mul]; congr 1; ring
    _ ≤ (W^4)^(2*G) := Nat.pow_le_pow_left xpow _
    _ ≤ (((r^k)^J)^4)^(2*G) := Nat.pow_le_pow_left (Nat.pow_le_pow_left wtop _) _
    _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; ring

theorem asymmetricGcd {p q r k e f L M : ℕ} (pp : p.Prime) (qp : q.Prime) (diff : p≠q)
    (rp : r.Prime) (r2 : r≠2) (ep : 0<e) (fp : 0<f) (kp : 0<k)
    (pd : r^k∣p^e+1) (qd : r^k∣q^f+1) (pm : p^e≤(r^k)^L) (qm : q^f≤(r^k)^M) :
    e.gcd f < 2*(2*L+1)*(2*M+1) := by
  let c := 2*L+1
  let h := 2*M+1
  let a := e/c
  let b := f/h
  have cp : 0<c := Nat.succ_pos _
  have hp : 0<h := Nat.succ_pos _
  have ea : e < (a+1)*c := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self _)
  have fb : f < (b+1)*h := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  by_contra! big
  have prod : e*f < (a+1)*(b+1)*(c*h) := calc
    e*f < ((a+1)*c)*f := Nat.mul_lt_mul_of_pos_right ea fp
    _ ≤ ((a+1)*c)*((b+1)*h) := Nat.mul_le_mul_left _ fb.le
    _ = _ := by ring
  have low := Nat.mul_le_mul_right (e.lcm f) big
  change 2*c*h*e.lcm f ≤ _ at low
  rw [Nat.gcd_mul_lcm] at low
  have room : 2*e.lcm f < (a+1)*(b+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c*h)
    nlinarith only [prod,low]
  have clash := mixedBox pp qp diff rp r2 ep fp kp pd qd room
  have left : (p^a)^(c*h) ≤ (r^k)^(L*h) := by
    rw [pow_mul (p^a) c h,pow_mul (r^k) L h,←pow_mul p a c]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right pp.pos (Nat.div_mul_le_self ..)).trans pm) _
  have right : (q^b)^(c*h) ≤ (r^k)^(M*c) := by
    rw [Nat.mul_comm c h,pow_mul (q^b) h c,pow_mul (r^k) M c,←pow_mul q b h]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right qp.pos (Nat.div_mul_le_self ..)).trans qm) _
  have combined := (Nat.pow_le_pow_left clash (c*h))
  rw [mul_pow] at combined
  have mid := combined.trans (Nat.mul_le_mul left right)
  rw [←pow_add] at mid
  have ex : L*h+M*c < c*h := by dsimp [c,h]; nlinarith
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (Nat.one_lt_pow kp.ne' rp.one_lt) ex)) mid

theorem valuationGap {p q r i j e f H D : ℕ} (pp : p.Prime) (qp : q.Prime) (diff : p≠q)
    (rp : r.Prime) (r2 : r≠2) (ep : 0<e) (fp : 0<f) (ip : 0 < i) (jp : 0<j)
    (pd : r^i∣p^e+1) (qd : r^j∣q^f+1) (pm : p^e≤(r^i)^H) (qm : q^f≤(r^j)^H)
    (ij : i≤D*j) (ji : j≤D*i) : e.gcd f < 2*(2*H+1)*(2*(D*H)+1) := by
  rcases le_total i j with le|le
  · apply asymmetricGcd pp qp diff rp r2 ep fp ip pd ((pow_dvd_pow _ le).trans qd) pm
    exact qm.trans (by rw [←pow_mul,←pow_mul]; apply Nat.pow_le_pow_right rp.pos;
                       simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_right H ji)
  · rw [Nat.gcd_comm]
    apply asymmetricGcd qp pp diff.symm rp r2 fp ep jp qd ((pow_dvd_pow _ le).trans pd) qm
    exact pm.trans (by rw [←pow_mul,←pow_mul]; apply Nat.pow_le_pow_right rp.pos;
                       simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_right H ij)

private theorem products (S : Finset ℕ) (two : ∀p∈S,2≤p) :
    (∏p∈S,p) ≤ (S.card+1)*(∏p∈S,(p-1)) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S gt ih =>
    have ps := two p (Finset.mem_insert_self ..)
    have no : p∉S := fun hp=>(lt_irrefl p) (gt p hp)
    have base := ih (fun x hx=>two x (Finset.mem_insert_of_mem hx))
    have sub : S⊆Finset.Ico 2 p := fun x hx=>
      Finset.mem_Ico.mpr ⟨two x (Finset.mem_insert_of_mem hx),gt x hx⟩
    have count := Finset.card_le_card sub
    rw [Nat.card_Ico] at count
    have e : p-1+1=p := by omega
    have step : p*(S.card+1) ≤ (S.card+1+1)*(p-1) := by
      rw [←e] at count ⊢
      simp only [Nat.add_sub_cancel] at count ⊢
      nlinarith only [show S.card+1≤p-1 by omega]
    rw [Finset.card_insert_of_notMem no,Finset.prod_insert no,Finset.prod_insert no]
    exact (Nat.mul_le_mul_left p base).trans (by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (∏x∈S,(x-1)) step)

theorem totientLoss {m : ℕ} (mp : 0 < m) : m≤(Nat.log 2 m+1)*m.totient := by
  let S := m.primeFactors
  have prime (q : ℕ) (hq : q∈S) := Nat.prime_of_mem_primeFactors hq
  have rad := Nat.le_of_dvd mp (Nat.prod_primeFactors_dvd m)
  have a := Finset.prod_le_prod' (s:=S) (f:=fun _=>2) (g:=id) (fun q hq=>(prime q hq).two_le)
  rw [Finset.prod_const] at a
  have low : 2^S.card ≤ m := a.trans rad
  have count := Nat.le_log_of_pow_le (by decide : 1<2) low
  have fact := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
  rw [Nat.totient_eq_div_primeFactors_mul]
  calc
    m = (m/(∏q∈S,q))*(∏q∈S,q) := fact.symm
    _ ≤ (m/(∏q∈S,q))*((S.card+1)*(∏q∈S,(q-1))) :=
      Nat.mul_le_mul_left _ (products S (fun q hq=>(prime q hq).two_le))
    _ ≤ _ := by
      change _ ≤ (Nat.log 2 m+1)*((m/(∏q∈S,q))*(∏q∈S,(q-1)))
      rw [Nat.mul_left_comm (Nat.log 2 m+1)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right count 1))

theorem rankAtLocalDepth {n G J D B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (db : 1<D)
    (P E : Finset ℕ) (mem : P⊆(n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1))) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → r∈E)
    (density : ∀p∈P, n.factorization p ≤ G*(2*n.factorization p).totient)
    (depth : ∀p∈P,∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → (p ^ n.factorization p + 1).factorization r < D^B)
    (shared : ∀p∈P,∀q∈P,p≠q → 2*(2*(8*G*J)+1)*(2*(D*(8*G*J))+1) ≤
        (n.factorization p).gcd (n.factorization q)) :
    P.card ≤ E.card*B := by
  classical
  let e := fun p=>n.factorization p
  let H := 8*G*J
  have pick (p : ℕ) (hp : p∈P) : ∃r k : ℕ,r∈E ∧ r.Prime ∧ r≠2 ∧
      0<k ∧ r^k∣p^(e p)+1 ∧ p^(e p)≤(r^k)^H ∧ k<D^B := by
    let targets := E.filter (fun r => (r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p))
    have covers (r : ℕ) (hr : (r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p)) : r ∈ targets :=
      Finset.mem_filter.mpr ⟨closed p hp r hr, hr⟩
    have cardTargets : targets.card ≤ J := (Finset.card_filter_le ..).trans cap
    obtain ⟨r, hr, rp, nt, k, kp, dv, sz⟩ :=
      heavyRecipient hn (mem hp) targets cardTargets covers (density p hp)
    obtain ⟨inE, edge⟩ := Finset.mem_filter.mp hr
    have count := (rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp dv
    exact ⟨r,k,inE,rp,nt,kp,dv,sz,count.trans_lt (depth p hp r edge)⟩
  choose! r k spec using pick
  let tag := fun p=> (r p,Nat.log D (k p))
  have maps : Set.MapsTo tag P ((E ×ˢ Finset.range B : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨(spec p hp).1,Finset.mem_range.mpr (Nat.log_lt_of_lt_pow (spec p hp).2.2.2.1.ne' (spec p hp).2.2.2.2.2.2)⟩
  have comparable {i j : ℕ} (ip : 0 < i) (jp : 0<j) (same : Nat.log D i=Nat.log D j) : i≤D*j := by
    have hi := Nat.lt_pow_succ_log_self db i
    rw [pow_succ',same] at hi
    exact hi.le.trans (Nat.mul_le_mul_left D (Nat.pow_log_le_self D jp.ne'))
  have inj : Set.InjOn tag P := by
    intro p hp q hq eq
    have same : r p=r q := congrArg Prod.fst eq
    have bin : Nat.log D (k p)=Nat.log D (k q) := congrArg Prod.snd eq
    by_contra diff
    obtain ⟨_,rp,nt,ip,pd,pm,_⟩ := spec p hp
    obtain ⟨_,_,_,jp,qd,qm,_⟩ := spec q hq
    rw [←same] at qd qm
    have prime (x : ℕ) (hx : x∈P) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1
    have pos (x : ℕ) (hx : x∈P) := (prime x hx).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1)
    exact (Nat.not_le_of_lt (valuationGap (prime p hp) (prime q hq) diff rp nt (pos p hp)
      (pos q hq) ip jp pd qd pm qm (comparable ip jp bin) (comparable jp ip bin.symm))) (shared p hp q hq diff)
  simpa using Finset.card_le_card_of_injOn (t:=E ×ˢ Finset.range B) tag maps inj

private theorem margin (t : ℕ) (lt : 64≤t) : 4*(16*(2*t+4)*t+1)^2 ≤ 2^t := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le lt
  clear lt
  induction z with
  | zero => decide
  | succ z ih =>
    rw [show 64+(z+1)=(64+z)+1 by omega,pow_succ (2:ℕ)]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    ring_nf
    omega

theorem manyLocalBins {n J t h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp' : 0<h)
    (P E : Finset ℕ) (mem : P⊆(n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1))) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → r∈E)
    (src : ∀p∈P,n.factorization p<4^((t+1)*h))
    (rec : ∀p∈P,∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → (p ^ n.factorization p + 1).factorization r < 4^((t+1)*h))
    (shared : ∀p∈P,∀q∈P,p≠q → 2*(16*(2*t+4)*(h*J)+1)*(2^(t+1)*(16*(2*t+4)*(h*J))+1) ≤
        (n.factorization p).gcd (n.factorization q)) : P.card≤(2*h)*E.card := by
  let D := 2^(t+1)
  have db : 1<D := Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)
  have sq : D^(2*h)=4^((t+1)*h) := by
    have base : D^2=4^(t+1) := by dsimp [D]; rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    rw [pow_mul,base,pow_mul]
  rw [Nat.mul_comm]
  apply rankAtLocalDepth (G:=h*(2*t+4)) (J:=J) hn db P E mem cap closed _ (fun p hp r edge => sq ▸ rec p hp r edge) _
  · intro p hp
    let e := n.factorization p
    have pm := (Finset.mem_filter.mp (mem hp)).1
    have ep : 0<e := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors pm)
    have pos : 0<2*e := by omega
    have lim := Nat.mul_lt_mul_of_pos_left (src p hp) (by decide : 0<2)
    have powEq : 2*4^((t+1)*h)=2^(2*((t+1)*h)+1) := by rw [pow_succ' (2:ℕ) (2*((t+1)*h)),pow_mul (2:ℕ) 2 ((t+1)*h)]; norm_num
    rw [powEq] at lim
    have logBound := Nat.log_lt_of_lt_pow pos.ne' lim
    exact (show e≤2*e by omega).trans ((totientLoss pos).trans
      (Nat.mul_le_mul_right _ (by change Nat.log 2 (2*e) < _ at logBound; nlinarith : Nat.log 2 (2*e)+1≤h*(2*t+4))))
  · intro p hp q hq ne
    apply le_trans _ (shared p hp q hq ne)
    dsimp [D]
    ring_nf
    omega

/-- If all source exponents and local recipient multiplicities are at most d^h, any collection whose
exponents have pairwise gcd at least d has at most 2h sources per permitted recipient.
The source primes and their relative sizes are unrestricted. -/
theorem polynomialLocalDepthRank {n J d h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hh : 0<h)
    (P E : Finset ℕ) (mem : P⊆(n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1))) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → r∈E)
    (src : ∀p∈P,n.factorization p≤d^h) (rec : ∀p∈P,∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → (p ^ n.factorization p + 1).factorization r ≤ d^h)
    (common : ∀p∈P,∀q∈P,p≠q → d≤(n.factorization p).gcd (n.factorization q))
    (large : 4^(max 64 (h*J)) ≤ d) : P.card≤(2*h)*E.card := by
  let t := Nat.log 4 d
  have lo : max 64 (h*J)≤t := Nat.le_log_of_pow_le (by decide) large
  have dp : d≠0 := (lt_of_lt_of_le (pow_pos (by decide : 0<4) _) large).ne'
  have base : 4^t ≤ d := Nat.pow_log_le_self 4 dp
  have high := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<4) d) hh.ne'
  change d^h<(4^(t+1))^h at high
  rw [←pow_mul] at high
  apply manyLocalBins hn hh P E mem cap closed (fun p hp=>(src p hp).trans_lt high)
    (fun p hp r edge => (rec p hp r edge).trans_lt high) _
  intro p hp q hq ne
  apply le_trans _ (base.trans (common p hp q hq ne))
  let b := 16*(2*t+4)*(h*J)
  have jt : h*J≤t := le_trans (le_max_right ..) lo
  have coeff : 4*(b+1)^2 ≤ 2^t := by
    apply le_trans _ (margin t ((le_max_left ..).trans lo))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ jt) 1) 2)
  have pos : 1≤2^t := Nat.one_le_pow' _ _
  change 2*(b+1)*(2^(t+1)*b+1) ≤ 4^t
  calc
    _ ≤ 4*(b+1)^2*2^t := by rw [pow_succ']; nlinarith only [Nat.mul_le_mul_left (b+1) pos]
    _ ≤ 2^t*2^t := Nat.mul_le_mul_right _ coeff
    _ = 4^t := by rw [←Nat.mul_pow]

private theorem orderDvdPred {n p r : ℕ} (edge : (r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p)) :
    2*n.factorization p ∣ r-1 := by
  have rp := Nat.prime_of_mem_primeFactors edge.1
  let : Fact r.Prime := ⟨rp⟩
  have ep : n.factorization p≠0 := by
    intro z
    have dv := edge.2.2.1
    rw [z,pow_zero] at dv
    exact edge.2.1 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
  have nr : ¬r∣p := fun h=>rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self p ep))).mp edge.2.2.1)
  rw [←edge.2.2.2]
  exact ZMod.orderOf_dvd_card_sub_one (fun z=>nr ((ZMod.natCast_eq_zero_iff ..).mp z))

/-- Only h large distinct prime divisors can each have h-th power at least r. -/
private theorem fewLabels {r h : ℕ} (rp : r.Prime) :
    (((r-1).primeFactors.filter (fun l=>r≤l^h)).card)≤h := by
  let F := (r-1).primeFactors.filter (fun l=>r≤l^h)
  change F.card≤h
  by_cases non : F.Nonempty
  · let a := F.min' non
    have m := F.min'_mem non
    have ap := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp m).1
    have low : a^F.card ≤ ∏x∈F,x := by
      simpa using Finset.prod_le_prod' (s:=F) (f:=fun _=>a) (g:=id) (fun x hx=>F.min'_le x hx)
    have dv := (Finset.prod_dvd_prod_of_subset F (r-1).primeFactors id (Finset.filter_subset ..)).trans
      (Nat.prod_primeFactors_dvd (r-1))
    have lim := Nat.le_of_dvd (show 0<r-1 by have:=rp.two_le; omega) dv
    have upper : r≤a^h := (Finset.mem_filter.mp m).2
    exact (Nat.pow_lt_pow_iff_right ap.one_lt).mp (low.trans_lt (lim.trans_lt (by have := rp.pos; omega : r-1<a^h))) |>.le
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]

/-- If each source exponent has a large prime factor l, one full-order recipient is
at most l^h, and every full-order recipient divides the source successor with multiplicity at most l^h, then the total
number of sources is bounded uniformly, even when the witnesses l differ. -/
theorem polynomialLocalCount {n J h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hh : 0<h)
    (P E : Finset ℕ) (mem : P⊆(n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1))) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → r∈E)
    (witness : ∀p∈P,∃l∈(n.factorization p).primeFactors,
      4^(max 64 (h*J)) ≤ l ∧ (∃r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) ∧ r≤l^h) ∧
      ∀s,(s ∈ n.primeFactors ∧ s ≠ 2 ∧ s ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod s) = 2 * n.factorization p) → (p ^ n.factorization p + 1).factorization s ≤ l^h) :
    P.card≤2*h^2*J^2 := by
  classical
  choose! label data using witness
  let U := P.image label
  let F := fun r : ℕ=>(r-1).primeFactors.filter (fun l=>r≤l^h)
  let T := E∩n.primeFactors
  have cover : U⊆T.biUnion F := by
    intro l hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨ml,_,⟨r,edge,small⟩,_⟩ := data p hp
    have dr := ((Nat.dvd_of_mem_primeFactors ml).trans (dvd_mul_left _ 2)).trans (orderDvdPred edge)
    have rp := Nat.prime_of_mem_primeFactors edge.1
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_inter.mpr ⟨closed p hp r edge,edge.1⟩,Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors ml,dr,by have:=rp.two_le; omega⟩,small⟩⟩
  have cu : U.card ≤ J*h := calc
    _ ≤ (T.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑r∈T,(F r).card := Finset.card_biUnion_le
    _ ≤ ∑_r∈T,h := Finset.sum_le_sum (fun r hr=>fewLabels (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hr).2))
    _ ≤ _ := by simp only [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_left).trans cap)
  have fiber (l : ℕ) (hl : l∈U) : (P.filter (fun p=>label p=l)).card ≤ (2*h)*J := by
    obtain ⟨p₀,h₀,eq₀⟩ := Finset.mem_image.mp hl
    let Q := P.filter (fun p=>label p=l)
    have sub : Q⊆P := Finset.filter_subset _ _
    have seen (p : ℕ) (hp : p∈Q) : l∈(n.factorization p).primeFactors ∧
        (∃r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) ∧ r≤l^h) ∧ ∀s,(s ∈ n.primeFactors ∧ s ≠ 2 ∧ s ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod s) = 2 * n.factorization p) → (p ^ n.factorization p + 1).factorization s ≤ l^h := by
      obtain ⟨ml,_,sm,sh⟩ := data p (sub hp)
      rw [←(Finset.mem_filter.mp hp).2]
      exact ⟨ml,sm,sh⟩
    apply (polynomialLocalDepthRank (h:=h) (d:=l) hn hh Q E (sub.trans mem) cap ?_ ?_ ?_ ?_ ?_).trans
      (Nat.mul_le_mul_left _ cap)
    · intro p hp r ed
      exact closed p (sub hp) r ed
    · intro p hp
      obtain ⟨r,ed,sm⟩ := (seen p hp).2.1
      have rp := Nat.prime_of_mem_primeFactors ed.1
      have le := Nat.le_of_dvd (show 0<r-1 by have:=rp.two_le; omega) (orderDvdPred ed)
      omega
    · intro p hp r edge
      exact (seen p hp).2.2 r edge
    · intro p hp q hq _
      have de := Nat.dvd_of_mem_primeFactors (seen p hp).1
      have df := Nat.dvd_of_mem_primeFactors (seen q hq).1
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (seen p hp).1).2.2))
        (Nat.dvd_gcd de df)
    · exact eq₀ ▸ (data p₀ h₀).2.1
  have counted := Finset.sum_le_sum fiber
  have partition := Finset.sum_fiberwise_of_maps_to (s:=P) (t:=U) (g:=label)
    (fun p hp=>Finset.mem_image_of_mem label hp) (fun _ : ℕ=>1)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at partition counted
  rw [partition] at counted
  apply counted.trans ((Nat.mul_le_mul_right _ cu).trans_eq ?_)
  ring

/-- A valuation larger than the square of the source exponent bound forces
the source prime above a high power of its recipient. -/
theorem sourceAboveRecipient {p r e t : ℕ} (rp : r.Prime) (rOdd : r ≠ 2) (bounded : e ≤ t)
    (deep : t^2 < (p^e+1).factorization r) : r^t < p := by
  by_contra! small
  have dv := (rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (p^e))).mpr
    (show t^2+1 ≤ (p^e+1).factorization r by omega)
  have lower := Nat.le_of_dvd (Nat.succ_pos _) dv
  have upper : p^e ≤ r^(t^2) := by
    apply (Nat.pow_le_pow_left small e).trans
    rw [←pow_mul, pow_two]
    exact Nat.pow_le_pow_right rp.pos (Nat.mul_le_mul_left _ bounded)
  rw [pow_succ] at lower
  have three : 3 ≤ r := by have := rp.two_le; omega
  have mult := Nat.mul_le_mul_left (r^(t^2)) three
  have one : 0 < r^(t^2) := pow_pos rp.pos _
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H3 := by
  classical
  intro largePrimes largePowers J
  obtain ⟨b₁, M₁, C₁, h₁⟩ := largePrimes J
  obtain ⟨b₂, M₂, C₂, h₂⟩ := largePowers J
  let h := max 1 (max b₁ b₂)
  let lift := h * (b₂ + 1)
  let depthPower := 2 * lift
  let M := max (max M₁ M₂) (4 ^ max 64 (depthPower * J))
  refine ⟨M, C₁ + C₂ + 2 * depthPower^2 * J^2, ?_⟩
  intro n hn hs E P cap source
  have labels (p : ℕ) (hp : p ∈ P) := (source p hp).2.2.2.1
  choose! label data using labels
  let A := P.filter (fun p => ∀ r, (r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → (label p)^h < r)
  let B := (P \ A).filter (fun p => ∃ r, (r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) ∧ (label p)^depthPower < (p ^ n.factorization p + 1).factorization r)
  let Q := (P \ A) \ B
  have aSub : A ⊆ P := Finset.filter_subset ..
  have bSub : B ⊆ P \ A := Finset.filter_subset ..
  have qSub : Q ⊆ P \ A := Finset.sdiff_subset
  have leftPow (p : ℕ) (hp : p ∈ P) (b : ℕ) (hb : b ≤ h) :
      (label p)^b ≤ (label p)^h :=
    Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (data p hp).1).pos hb
  have hPos : 0 < h := by dsimp [h]; omega
  have hLift : h ≤ lift := by
    dsimp [lift]; rw [Nat.mul_add, Nat.mul_one]; omega
  have powLe (p : ℕ) (hp : p ∈ P) : (label p)^h ≤ (label p)^depthPower :=
    Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (data p hp).1).pos (by dsimp [depthPower]; omega)
  have aCount : A.card ≤ C₁ := by
    apply h₁ n hn hs E A cap
    intro p hp
    have hpP := aSub hp
    rcases source p hpP with ⟨pn, oddp, rep, _, closed⟩
    refine ⟨pn, oddp, rep, ⟨label p, (data p hpP).1, ?_, ?_⟩, closed⟩
    · have := (data p hpP).2
      dsimp [M] at this
      omega
    · intro r hr oddr dvd ord
      exact (leftPow p hpP b₁ (by dsimp [h]; omega)).trans_lt
        ((Finset.mem_filter.mp hp).2 r ⟨hr, oddr, dvd, ord⟩)
  have bCount : B.card ≤ C₂ := by
    apply h₂ n hn hs E B cap
    intro p hp
    have hpP := (Finset.mem_sdiff.mp (bSub hp)).1
    rcases source p hpP with ⟨pn, oddp, rep, _, closed⟩
    obtain ⟨r, edge, large⟩ := (Finset.mem_filter.mp hp).2
    have small : ∃ s, (s ∈ n.primeFactors ∧ s ≠ 2 ∧ s ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod s) = 2 * n.factorization p) ∧ s ≤ (label p)^h := by
      by_contra! none
      exact (Finset.mem_sdiff.mp (bSub hp)).2 (Finset.mem_filter.mpr ⟨hpP, none⟩)
    obtain ⟨s, es, ringBound⟩ := small
    have sp := Nat.prime_of_mem_primeFactors es.1
    have eBound : n.factorization p ≤ (label p)^h := by
      have div := Nat.le_of_dvd (show 0 < s - 1 by have := sp.two_le; omega) (orderDvdPred es)
      omega
    have lp := (Nat.prime_of_mem_primeFactors (data p hpP).1).pos
    have powerEq : ((label p)^lift)^2 = (label p)^depthPower := by
      rw [←pow_mul]; simp [depthPower, Nat.mul_comm]
    have rp := Nat.prime_of_mem_primeFactors edge.1
    have eLift := eBound.trans (Nat.pow_le_pow_right lp hLift)
    have rise := sourceAboveRecipient rp edge.2.1 eLift (powerEq ▸ large)
    have lePower : (n.factorization p)^b₂ ≤ (label p)^lift := calc
      _ ≤ ((label p)^h)^b₂ := Nat.pow_le_pow_left eBound _
      _ ≤ _ := by
        rw [←pow_mul]
        exact Nat.pow_le_pow_right lp (Nat.mul_le_mul_left h (by omega))
    have liftDepth : (label p)^lift ≤ (label p)^depthPower :=
      Nat.pow_le_pow_right lp (by dsimp [depthPower]; omega)
    refine ⟨pn, oddp, rep, ⟨label p, (data p hpP).1, ?_, r, edge.1, edge.2.1,
      edge.2.2.1, edge.2.2.2, (lePower.trans liftDepth).trans_lt large,
      (Nat.pow_le_pow_right rp.pos lePower).trans_lt rise⟩, closed⟩
    have := (data p hpP).2
    dsimp [M] at this
    omega
  have qCount : Q.card ≤ 2 * depthPower^2 * J^2 := by
    refine polynomialLocalCount hn (show 0 < depthPower by dsimp [depthPower]; omega) Q E ?_ cap ?_ ?_
    · intro p hp
      rcases source p (Finset.mem_sdiff.mp (qSub hp)).1 with ⟨pn, oddp, rep, _⟩
      exact Finset.mem_filter.mpr ⟨pn, oddp, rep⟩
    · intro p hp r edge
      exact (source p (Finset.mem_sdiff.mp (qSub hp)).1).2.2.2.2 r edge.1 edge.2.1 edge.2.2.1 edge.2.2.2
    · intro p hp
      have hpPA := qSub hp
      have hpP := (Finset.mem_sdiff.mp hpPA).1
      refine ⟨label p, (data p hpP).1, ?_, ?_, ?_⟩
      · have := (data p hpP).2
        dsimp [M] at this
        omega
      · by_contra! none
        exact (Finset.mem_sdiff.mp hpPA).2 (Finset.mem_filter.mpr ⟨hpP, fun r edge => (powLe p hpP).trans_lt (none r edge)⟩)
      · intro r edge
        by_contra! big
        exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpPA, r, edge, big⟩)
  have ca := Finset.card_sdiff_add_card_eq_card aSub
  have cb := Finset.card_sdiff_add_card_eq_card bSub
  change Q.card + B.card = (P \ A).card at cb
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2
