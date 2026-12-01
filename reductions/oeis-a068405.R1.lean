import OMAStatements.S_oeis_a068405

-- A068405, credited to @vick33, applying the Goldston–Graham–Pintz–Yıldırım Basic Theorem.
namespace OMA.R_oeis_a068405_R1
/-- The published E₂ Basic Theorem specialized to the three indicated forms. -/
def H1 : Prop :=
  let E := fun n : ℕ => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p ≠ q ∧ n=p*q
  (∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬p ∣ (5*t+4)*(6*t+5)*(20*t+17)) →
  ∀ N : ℕ, ∃ t > N, (E (5*t+4) ∧ E (6*t+5)) ∨
    (E (6*t+5) ∧ E (20*t+17)) ∨ (E (5*t+4) ∧ E (20*t+17))

/-- Admissibility of the explicit triple. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬p ∣ (5*t+4)*(6*t+5)*(20*t+17)

theorem admissibility_proved : H2 := by
  intro p hp
  by_cases h : p ∣ 340
  · refine ⟨3, fun hd => hp.ne_one (Nat.dvd_one.mp ?_)⟩
    exact (show Nat.gcd 340 (33649) = 1 by decide) ▸ Nat.dvd_gcd h hd
  · exact ⟨0,h⟩

private theorem coprime_sixty {p : ℕ} (hp : p.Prime) (h : 5 < p) : p.Coprime 60 := by
  have h2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have h3 := (Nat.coprime_primes hp (show Nat.Prime 3 by decide)).mpr (by omega)
  have h5 := (Nat.coprime_primes hp (show Nat.Prime 5 by decide)).mpr (by omega)
  exact ((h2.mul_right h2).mul_right h3).mul_right h5

theorem rough_facts {n : ℕ} (hn : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p ≠ q ∧ n=p*q)) :
    Squarefree n ∧ n.primeFactors.card=2 ∧ n.Coprime 60 ∧ 1 < n := by
  obtain ⟨p,q,hp,hq,hp5,hq5,hpq,rfl⟩ := hn
  have hc := (Nat.coprime_primes hp hq).mpr hpq
  refine ⟨(Nat.squarefree_mul hc).mpr ⟨hp.prime.squarefree,hq.prime.squarefree⟩, ?_,
    (coprime_sixty hp hp5).mul_left (coprime_sixty hq hq5),by nlinarith⟩
  rw [hc.primeFactors_mul,Finset.card_union_of_disjoint hc.disjoint_primeFactors,
    hp.primeFactors,hq.primeFactors]
  simp

private theorem scale_facts {a x : ℕ} (hx : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p ≠ q ∧ x=p*q)) (ha : a ∣ 60) :
    (a*x).primeFactors.card=a.primeFactors.card+2 ∧
    (Squarefree a → Squarefree (a*x)) := by
  obtain ⟨hs,hc,h60,_⟩ := rough_facts hx
  have hax := Nat.Coprime.of_dvd_left ha h60.symm
  exact ⟨by rw [hax.primeFactors_mul,Finset.card_union_of_disjoint hax.disjoint_primeFactors,hc],
    fun h => (Nat.squarefree_mul hax).mpr ⟨h,hs⟩⟩

private theorem witness {a b x y : ℕ} (hx : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p ≠ q ∧ x=p*q)) (hy : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p ≠ q ∧ y=p*q))
    (ha : a ∣ 60) (hb : b ∣ 60) (hs : Squarefree b) (hcard : a.primeFactors.card=b.primeFactors.card+1)
    (hid : a*x+1=b*y) : a*x ∈ OMA.S_oeis_a068405.a068405Set := by
  have hL := scale_facts hx ha
  have hR := scale_facts hy hb
  change Squarefree (a*x+1) ∧ 1 < a*x+1 ∧ ¬(a*x+1).Prime ∧
    (a*x).primeFactors.card=(a*x+1).primeFactors.card+1
  rw [hid]
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb (by decide)
  have hypos := (rough_facts hy).2.2.2
  refine ⟨hR.2 hs,by nlinarith,?_,by omega⟩
  intro hp
  have hh := hp.primeFactors
  have hh' : (b*y).primeFactors.card=1 := by rw [hh]; simp
  omega

theorem pair_witness (t : ℕ) :
  let E := fun n : ℕ => (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p ≠ q ∧ n=p*q)
  (E (5*t+4) ∧ E (6*t+5) ∨ E (6*t+5) ∧ E (20*t+17) ∨ E (5*t+4) ∧ E (20*t+17)) →
  ∃ k > t, k ∈ OMA.S_oeis_a068405.a068405Set := by
  dsimp only
  intro h
  rcases h with ⟨ha,hb⟩ | ⟨hb,hc⟩ | ⟨ha,hc⟩
  · refine ⟨6*(5*t+4), by omega, witness ha hb (b:=5) (by decide) (by decide) (show Nat.Prime 5 by decide).prime.squarefree (by decide +kernel) ?_⟩
    omega
  · refine ⟨10*(6*t+5), by omega, witness hb hc (b:=3) (by decide) (by decide) (show Nat.Prime 3 by decide).prime.squarefree (by decide +kernel) ?_⟩
    omega
  · refine ⟨4*(5*t+4), by omega, witness ha hc (b:=1) (by decide) (by decide) (by norm_num) (by decide +kernel) ?_⟩
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068405.main := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t,ht,ht'⟩ := h1 h2 N
  obtain ⟨k,hk,hk'⟩ := pair_witness t ht'
  exact ⟨k,hk',ht.trans hk⟩

theorem infinitude_of_basic_theorem (h : H1) : OMA.S_oeis_a068405.a068405Set.Infinite :=
  main h admissibility_proved

end OMA.R_oeis_a068405_R1
