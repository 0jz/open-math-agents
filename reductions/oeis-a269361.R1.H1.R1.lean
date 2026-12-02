import OMAReductions.R_oeis_a269361_R1

/-!
Reduce descent in the fibbinary-product graph to connectivity at primes.
An odd dilation of a two-edge path admits another two-edge path: repeat its
two legal binary products in separated blocks whose place-value sum is
divisible by the dilation. This transports root paths multiplicatively.
Multiplying an odd number by 3 when it is 3 modulo 4 gives a vertex in the
root class. Factorization then reduces connectivity to the two prime cases.
-/
namespace OMA.R_oeis_a269361_R1_H1_R1

open OMA.S_oeis_a269361

private theorem separated {lo hi s : ℕ} (hlo : IsFibbinary lo) (hhi : IsFibbinary hi)
    (hsize : lo < 2^s) : IsFibbinary (2^(s+1)*hi + lo) := by
  have hlt : lo < 2^(s+1) :=
    hsize.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  intro i
  simp only [Nat.testBit_two_pow_mul_add _ hlt]
  rcases lt_trichotomy i s with h | h | h
  · simpa only [if_pos (show i < s+1 by omega), if_pos (show i+1 < s+1 by omega)] using hlo i
  · subst i
    simp [Nat.testBit_lt_two_pow hsize]
  · simpa only [if_neg (show ¬ i < s+1 by omega), if_neg (show ¬ i+1 < s+1 by omega),
      show i+1-(s+1) = i-(s+1)+1 by omega] using hhi (i-(s+1))

/-- A multiple of each odd divisor repeats both given legal blocks without overlap. -/
private theorem common_copies (x y d : ℕ) (hx : IsFibbinary x) (hy : IsFibbinary y) (hd : Odd d) :
    ∃ q : ℕ, 0 < q ∧ IsFibbinary ((d*q)*x) ∧ IsFibbinary ((d*q)*y) := by
  let s := max x y
  let r : ℕ → ℕ := Nat.rec 0 (fun _ a => 2^(s+1)*a+1)
  have zero : r 0 = 0 := rfl
  have step (n : ℕ) : r (n+1) = 2^(s+1)*r n+1 := rfl
  have add (i j : ℕ) : r (i+j) = r i + (2^(s+1))^i * r j := by
    induction i with
    | zero => simp [zero]
    | succ i ih => rw [Nat.succ_add, step, step, ih, pow_succ]; ring
  obtain ⟨i,j,hij,he⟩ := (Set.finite_Iio d).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => r k % d) (fun _ => Nat.mod_lt _ hd.pos)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hij
  have same : r i ≡ r (i+(k+1)) [MOD d] := by simpa [Nat.ModEq, Nat.add_assoc] using he
  rw [add] at same
  have dv := same.dvd'
  simp only [Nat.add_sub_cancel_left] at dv
  obtain ⟨q, hq⟩ := ((hd.coprime_two_right.pow_right (s+1)).pow_right i).dvd_of_dvd_mul_left dv
  have hqpos : 0 < q := by
    have hr : 0 < r (k+1) := by rw [step]; omega
    rw [hq] at hr
    exact Nat.pos_of_mul_pos_left hr
  have copies (b : ℕ) (hf : IsFibbinary b) (hsize : b < 2^s) (n : ℕ) : IsFibbinary (r n*b) := by
    induction n with
    | zero => intro i; simp [zero]
    | succ n ih =>
      simpa only [step, add_mul, one_mul, mul_assoc] using separated hf ih hsize
  have bound := Nat.lt_pow_self (n := s) (by decide : 1 < 2)
  exact ⟨q, hqpos, hq ▸ copies x hx ((le_max_left _ _).trans_lt bound) (k+1),
    hq ▸ copies y hy ((le_max_right _ _).trans_lt bound) (k+1)⟩

/-- The path from 1 to a vertex lifts to a path from any odd factor to the scaled vertex. -/
private theorem scale {d y : ℕ} (hd : Odd d)
    (h : Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) 1 y) :
    Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) d (d*y) := by
  let E (u v : ℕ) := 0 < v ∧ IsFibbinary (u*v)
  let P := Relation.ReflTransGen E
  have bridge {u t v : ℕ} (hut : E u t) (htv : E t v) : ∃ w, E (d*u) w ∧ E w (d*v) := by
    obtain ⟨q,hq,hleft,hright⟩ := common_copies (u*t) (t*v) d hut.2 htv.2 hd
    refine ⟨t*q, ⟨Nat.mul_pos hut.1 hq, ?_⟩, ⟨Nat.mul_pos hd.pos htv.1, ?_⟩⟩
    · simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hleft
    · simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hright
  have one : E 1 1 := ⟨by decide, FibGraph.fibOfMask (by decide)⟩
  change P 1 y at h
  suffices result : 0 < y ∧ P d (d*y) ∧ ∀ z, E y z → P d (d*z) from result.2.1
  induction h with
  | refl =>
    refine ⟨by decide, by simpa only [Nat.mul_one] using (Relation.ReflTransGen.refl : P d d),
      fun z hz => ?_⟩
    obtain ⟨w,hw,he⟩ := bridge one hz
    simpa only [Nat.mul_one] using (Relation.ReflTransGen.single hw).tail he
  | tail _ he ih =>
    refine ⟨he.1, ih.2.2 _ he, fun z hz => ?_⟩
    obtain ⟨w,hw,he'⟩ := bridge he hz
    exact (ih.2.1.tail hw).tail he'

/-- Every prime 1 modulo 4 belongs to the component of 1. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%4 = 1 →
    Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) 1 p

/-- Three times every prime 3 modulo 4 belongs to the component of 1. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%4 = 3 →
    Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) 1 (3*p)

theorem main : H1 → H2 → OMA.R_oeis_a269361_R1.H1 := by
  intro hp1 hp3
  let E (u v : ℕ) := 0 < v ∧ IsFibbinary (u*v)
  let P := Relation.ReflTransGen E
  let c (n : ℕ) := if n%4 = 1 then n else 3*n
  have residues {n : ℕ} (ho : Odd n) : n%4 = 1 ∨ n%4 = 3 := by obtain ⟨t,ht⟩ := ho; omega
  have odd_c {n : ℕ} (ho : Odd n) : Odd (c n) := by
    dsimp only [c]; split
    · exact ho
    · exact (show Odd 3 by decide).mul ho
  have reverse {a b : ℕ} (ha : 0 < a) (h : P a b) : 0 < b ∧ P b a := by
    induction h with
    | refl => exact ⟨ha, .refl⟩
    | tail _ edge ih =>
      refine ⟨edge.1, (Relation.ReflTransGen.single ?_).trans ih.2⟩
      exact ⟨ih.1, by simpa only [Nat.mul_comm] using edge.2⟩
  have nine : P 1 9 := Relation.ReflTransGen.single ⟨by decide, FibGraph.fibOfMask (by decide)⟩
  have product {a b : ℕ} (ha : Odd a) (hb : Odd b) (pa : P 1 (c a)) (pb : P 1 (c b)) :
      P 1 (c (a*b)) := by
    have prodPath := pa.trans (scale (odd_c ha) pb)
    rcases residues ha with ha1 | ha3 <;> rcases residues hb with hb1 | hb3
    · simpa [c, Nat.mul_mod a b, ha1, hb1] using prodPath
    · simpa [c, Nat.mul_mod a b, ha1, hb3, Nat.mul_left_comm] using prodPath
    · simpa [c, Nat.mul_mod a b, ha3, hb1, Nat.mul_assoc] using prodPath
    · have pn : P 1 ((a*b)*9) := by
        convert prodPath using 1
        simp [c, ha3, hb3]
        ring
      have back := reverse (Nat.mul_pos ha.pos hb.pos) (scale (ha.mul hb) nine)
      simpa [c, Nat.mul_mod a b, ha3, hb3] using pn.trans back.2
  have all_odd (n : ℕ) : Odd n → P 1 (c n) := by
    refine Nat.recOnMul (motive := fun t => Odd t → P 1 (c t)) ?_ ?_ ?_ ?_ n
    · simp
    · intro _; exact .refl
    · intro p hp ho
      rcases residues ho with h | h
      · simpa [c, h] using hp1 p hp h
      · simpa [c, h] using hp3 p hp h
    · intro a b pa pb hab
      obtain ⟨ha,hb⟩ := Nat.odd_mul.mp hab
      exact product ha hb (pa ha) (pb hb)
  intro y hy hclass _
  have ho : Odd y := ⟨y/2, by omega⟩
  refine ⟨1, by decide, by omega, by simp [oddPart], ?_⟩
  simpa only [c, if_pos hclass] using all_odd y ho

end OMA.R_oeis_a269361_R1_H1_R1
