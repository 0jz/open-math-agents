import OMAStatements.S_mo_380902
import Mathlib
open Matrix Finset Filter OMA.S_mo_380902
private lemma pnonneg {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℝ) (h : ∀ i j, 0 ≤ B i j) (m : ℕ) (i j : I) : 0 ≤ (B^m) i j := by
  induction m generalizing i j with
  | zero => simp [Matrix.one_apply]; split <;> norm_num
  | succ m ih => rw [pow_succ, Matrix.mul_apply]; exact sum_nonneg fun k _ => mul_nonneg (ih i k) (h k j)
private lemma stepBound {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℝ) (h : ∀ i j, 0 ≤ B i j) (g t : ℝ) (hg : 0 ≤ g) (ht : g < t) (y : I → ℝ) (hy : ∃ i, 0 < y i) (hs : ∀ i, t*y i ≤ (B.mulVec y) i) (hc : ∀ᶠ k : ℕ in atTop, (B^(2*k)).trace ≤ g^(2*k)) : False := by
  classical
  obtain ⟨K,hK⟩ := eventually_atTop.1 hc
  have hp (m : ℕ) (i : I) : t^m * y i ≤ ((B^m).mulVec y) i := by
    induction m generalizing i with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' B, ← Matrix.mulVec_mulVec, pow_succ t]
      calc
        t^m*t*y i ≤ t^m * (B.mulVec y) i := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hs i) (pow_nonneg (by linarith) _)
        _ = ∑ j, B i j * (t^m * y j) := by simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; apply sum_congr rfl; intros; ring
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (h i j)
  obtain ⟨m,hm⟩ : ∃ m : ℕ, K ≤ m ∧ (Fintype.card I : ℝ)*g^(2*m) < t^(2*m) := by
    let a := (g+t)/2
    have ha : 0 < a := by dsimp [a]; linarith
    have hat : 1 < t/a := (one_lt_div ha).2 (by dsimp [a]; linarith)
    obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (Fintype.card I : ℝ) hat
    refine ⟨q+K, by omega, ?_⟩
    have hq' := hq.trans_le (pow_le_pow_right₀ hat.le (show q ≤ 2*(q+K) by omega))
    rw [div_pow, lt_div_iff₀ (pow_pos ha _)] at hq'
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg (show g ≤ a by dsimp [a]; linarith) _) (by positivity)) hq'
  let P := {i : I // 0 < y i}
  let R (i j : P) := ∃ k : ℕ, K ≤ k ∧ g^(2*k)*y i < (B^(2*k)) i j*y j
  have next (i : P) : ∃ j, R i j := by
    by_contra! hn
    have hb (j : I) : (B^(2*m)) i j*y j ≤ g^(2*m)*y i := by
      by_cases hj : 0 < y j
      · exact le_of_not_gt fun h' => hn ⟨j,hj⟩ ⟨m,hm.1,h'⟩
      · exact (mul_nonpos_of_nonneg_of_nonpos (pnonneg B h _ _ _) (le_of_not_gt hj)).trans (mul_nonneg (pow_nonneg hg _) i.2.le)
    have hsum := (hp (2*m) i).trans (sum_le_sum fun j _ => hb j)
    simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
    nlinarith [mul_lt_mul_of_pos_right hm.2 i.2]
  have trans {i j l : P} (hij : R i j) (hjl : R j l) : R i l := by
    obtain ⟨a,ha,hab⟩ := hij
    obtain ⟨b,hb,hbc⟩ := hjl
    have hpij : 0 < (B^(2*a)) i j := by by_contra! hn; nlinarith [mul_nonpos_of_nonpos_of_nonneg hn j.2.le, mul_nonneg (pow_nonneg hg (2*a)) i.2.le]
    refine ⟨a+b, by omega, ?_⟩
    rw [Nat.mul_add, pow_add, pow_add, Matrix.mul_apply]
    have hle := single_le_sum (s := (univ : Finset I)) (f := fun u => (B^(2*a)) i u * (B^(2*b)) u l) (fun u _ => mul_nonneg (pnonneg B h _ _ _) (pnonneg B h _ _ _)) (mem_univ (j:I))
    nlinarith [mul_le_mul_of_nonneg_right hle l.2.le, mul_lt_mul_of_pos_left hbc hpij, mul_le_mul_of_nonneg_right hab.le (pow_nonneg hg (2*b))]
  let f (i : P) := (next i).choose
  obtain ⟨i,hi⟩ := hy
  let s (n : ℕ) := f^[n] (⟨i,hi⟩ : P)
  have hstep (k : ℕ) : R (s k) (s (k+1)) := by simpa [s,Function.iterate_succ_apply'] using (next (s k)).choose_spec
  have chain {a b : ℕ} (hab : a < b) : R (s a) (s b) := by
    induction b with
    | zero => omega
    | succ b ih => rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with h'|rfl
                   · exact trans (ih h') (hstep b)
                   · exact hstep _
  obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite s
  have loop : R (s a) (s a) := by
    rcases lt_or_gt_of_ne hab with hl|hl
    · simpa only [← he] using chain hl
    · simpa only [← he] using chain hl
  obtain ⟨k,hk,hbad⟩ := loop
  have hle := single_le_sum (s := (univ : Finset I)) (f := fun u => (B^(2*k)) u u) (fun u _ => pnonneg B h _ _ _) (mem_univ ((s a):I))
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (hle.trans (hK k hk)) (s a).2.le)) hbad

private lemma applyB {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (y : Fin n × Fin n → ℝ) (u v : Fin n) (hu : G.Adj u v) : ((hashimoto G).mulVec y) (u,v) = ∑ w ∈ (G.neighborFinset v).erase u, y (v,w) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hashimoto, Matrix.of_apply, hu, true_and, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single v]
  · simp only [true_and, eq_self]
    rw [← Finset.sum_filter]; congr 1; ext w; simp [and_comm, eq_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_380902.main := by
  intro n D G inst hD hd g hg hc e x hx he
  classical
  let r := max g (Real.sqrt (D-1 : ℝ))
  change |e| ≤ r + ((D:ℝ)-1)/r
  by_contra! hbad
  have hq : 1 ≤ (D:ℝ)-1 := by exact_mod_cast (show (1:ℤ) ≤ (D:ℤ)-1 by omega)
  have hr : 1 ≤ r := le_trans (by simpa using Real.sqrt_le_sqrt hq) (le_max_right _ _)
  let t := (|e| + r - ((D:ℝ)-1)/r)/2
  have hrt : r < t := by dsimp [t]; linarith
  have ht : 0 < t := by linarith
  have het : t + ((D:ℝ)-1)/t ≤ |e| := by
    have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ (D:ℝ)-1) (by linarith : 0 < r) hrt.le
    have hdef : 2*t = |e| + r - ((D:ℝ)-1)/r := by dsimp [t]; ring
    linarith
  let z (v : Fin n) := |x v|
  have hz (v : Fin n) : |e| * z v ≤ ∑ w ∈ G.neighborFinset v, z w := by
    have hv := congrFun he v
    rw [SimpleGraph.adjMatrix_mulVec_apply] at hv
    rw [show |e| * z v = |(e • x) v| by simp [z,abs_mul], ← hv]
    exact abs_sum_le_sum_abs _ _
  let y (p : Fin n × Fin n) := if G.Adj p.1 p.2 then z p.2 - z p.1/t else 0
  have hy : ∃ p, 0 < y p := by
    obtain ⟨a,ha⟩ : ∃ a, x a ≠ 0 := by contrapose! hx; exact funext hx
    obtain ⟨v,_,hv⟩ := exists_max_image univ z ⟨a,mem_univ _⟩
    have hvp : 0 < z v := (abs_pos.mpr ha).trans_le (hv a (mem_univ _))
    obtain ⟨u,hu⟩ : (G.neighborFinset v).Nonempty := by
      by_contra! hem
      have h := hz v
      rw [hem, sum_empty] at h
      have hep : 0 < |e| := by have := div_nonneg (by linarith : 0 ≤ (D:ℝ)-1) ht.le; linarith
      exact (mul_pos hep hvp).not_ge h
    refine ⟨(u,v), ?_⟩
    have adj := ((G.mem_neighborFinset v u).1 hu).symm
    simp only [y,adj,if_true,sub_pos,div_lt_iff₀ ht]
    nlinarith [hv u (mem_univ _),mul_pos (show 0 < t-1 by linarith) hvp]
  apply stepBound (hashimoto G) (fun i j => by simp [hashimoto]; split <;> norm_num) g t hg ((le_max_left _ _ : g ≤ r).trans_lt hrt) y hy _ hc
  rintro ⟨u,v⟩
  by_cases huv : G.Adj u v
  · rw [applyB G y u v huv]
    have hm := (G.mem_neighborFinset v u).2 huv.symm
    let S := (G.neighborFinset v).erase u
    have hs : ∑ w ∈ S, y (v,w) = (∑ w ∈ S, z w) - S.card*(z v/t) := by
      rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
      apply sum_congr rfl
      intro w hw
      simp [y,(G.mem_neighborFinset v w).1 (mem_of_mem_erase hw)]
    rw [hs]
    have hsum := sum_erase_add (G.neighborFinset v) z hm
    have hcard : (S.card : ℝ) ≤ (D:ℝ)-1 := by
      have : S.card+1 = G.degree v := by simpa [S] using Finset.card_erase_add_one hm
      exact_mod_cast (show (S.card:ℤ) ≤ (D:ℤ)-1 by have := hd v; omega)
    have h1 := mul_le_mul_of_nonneg_right hcard (div_nonneg (abs_nonneg (x v)) ht.le)
    have h2 := mul_le_mul_of_nonneg_right het (abs_nonneg (x v))
    change (∑ w ∈ S,z w) + z u = _ at hsum
    change (_ + _) * z v ≤ |e| * z v at h2
    change _ * (z v/t) ≤ (D-1 : ℝ)*(z v/t) at h1
    simp only [y, huv, if_true]
    have hcancel : t*(z u/t) = z u := by field_simp
    simp only [div_eq_mul_inv] at h1 h2 hcancel ⊢
    nlinarith [hz v]
  · simp [y, huv, Matrix.mulVec, dotProduct, hashimoto]
