import OMAStatements.S_mo_356093
import Mathlib

namespace OMA.W278E

open Finset

variable {n m : ℕ} (ends : Fin m → Fin n × Fin n) (a b : Fin n)

def C (T : Finset (Fin m)) (u v : Fin n) : Prop := OMA.S_mo_356093.ConnectedBy ends T u v

lemma conn_mono {T T' : Finset (Fin m)} (h : T ⊆ T') {u v : Fin n} (hc : C ends T u v) :
    C ends T' u v := by
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨e, he, h'⟩ := hst
    exact ih.tail ⟨e, h he, h'⟩

lemma conn_symm {T : Finset (Fin m)} {u v : Fin n} (hc : C ends T u v) : C ends T v u := by
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨f, hf, hf'⟩ := hst
    exact Relation.ReflTransGen.head ⟨f, hf, hf'.symm⟩ ih

lemma conn_insert_of {T : Finset (Fin m)} {e : Fin m} (hx : C ends T (ends e).1 (ends e).2)
    {u v : Fin n} (hc : C ends (insert e T) u v) : C ends T u v := by
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨f, hf, hf'⟩ := hst
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rcases hf' with h | h
      · simp only [h] at hx; exact ih.trans hx
      · simp only [h] at hx; exact ih.trans (conn_symm ends hx)
    · exact ih.tail ⟨f, hf, hf'⟩

open Classical in
noncomputable def cnt (O S : Finset (Fin m)) : ℕ :=
  (S.filter fun f => C ends (O ∪ S) a b ∧ ¬ C ends ((O ∪ S).erase f) a b).card

open Classical in
noncomputable def ind (T : Finset (Fin m)) : ℝ := if C ends T a b then 1 else 0

noncomputable def Fv (O R : Finset (Fin m)) : ℝ :=
  (∑ S ∈ R.powerset, (cnt ends a b O S : ℝ)) / 2 ^ R.card

noncomputable def Pv (O R : Finset (Fin m)) : ℝ :=
  (∑ S ∈ R.powerset, ind ends a b (O ∪ S)) / 2 ^ R.card

open Classical in
noncomputable def reps (O : Finset (Fin m)) : ℕ :=
  (univ.filter fun v : Fin n => ∀ u < v, ¬ C ends O u v).card

lemma cnt_insert (O S : Finset (Fin m)) (e : Fin m) (heO : e ∉ O) (heS : e ∉ S) :
    (cnt ends a b O (insert e S) : ℝ) =
      ind ends a b (insert e (O ∪ S)) - ind ends a b (O ∪ S) + cnt ends a b (insert e O) S := by
  classical
  have h1 : O ∪ insert e S = insert e (O ∪ S) := Finset.union_insert _ _ _
  have h2 : insert e O ∪ S = insert e (O ∪ S) := Finset.insert_union _ _ _
  have heT : e ∉ O ∪ S := by simp [heO, heS]
  have h3 : (insert e (O ∪ S)).erase e = O ∪ S := Finset.erase_insert heT
  unfold cnt ind
  rw [h1, h2, Finset.filter_insert, h3]
  have hmono : C ends (O ∪ S) a b → C ends (insert e (O ∪ S)) a b :=
    conn_mono ends (Finset.subset_insert _ _)
  have hnot : e ∉ S.filter fun f => C ends (insert e (O ∪ S)) a b ∧
      ¬ C ends ((insert e (O ∪ S)).erase f) a b := fun h => heS (Finset.mem_filter.mp h).1
  by_cases hA : C ends (insert e (O ∪ S)) a b <;> by_cases hB : C ends (O ∪ S) a b
  · simp [hA, hB]
  · rw [if_pos ⟨hA, hB⟩, Finset.card_insert_of_notMem hnot, if_pos hA, if_neg hB]
    push_cast; ring
  · exact absurd (hmono hB) hA
  · simp [hA, hB]

lemma rec_F (O R : Finset (Fin m)) (e : Fin m) (heO : e ∉ O) (heR : e ∉ R) :
    Fv ends a b O (insert e R) =
      (Fv ends a b O R + Fv ends a b (insert e O) R + Pv ends a b (insert e O) R
        - Pv ends a b O R) / 2 := by
  unfold Fv Pv
  rw [Finset.sum_powerset_insert heR, Finset.card_insert_of_notMem heR, pow_succ]
  have : ∑ S ∈ R.powerset, (cnt ends a b O (insert e S) : ℝ) =
      ∑ S ∈ R.powerset, (ind ends a b (insert e O ∪ S) - ind ends a b (O ∪ S)
        + cnt ends a b (insert e O) S) := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [cnt_insert ends a b O S e heO (fun h => heR (Finset.mem_powerset.mp hS h)),
      Finset.insert_union]
  rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  field_simp
  ring

lemma rec_P (O R : Finset (Fin m)) (e : Fin m) (heR : e ∉ R) :
    Pv ends a b O (insert e R) = (Pv ends a b O R + Pv ends a b (insert e O) R) / 2 := by
  unfold Pv
  rw [Finset.sum_powerset_insert heR, Finset.card_insert_of_notMem heR, pow_succ]
  have : ∑ S ∈ R.powerset, ind ends a b (O ∪ insert e S) =
      ∑ S ∈ R.powerset, ind ends a b (insert e O ∪ S) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.union_insert, Finset.insert_union]
  rw [this]
  field_simp

lemma ind_nonneg (T : Finset (Fin m)) : 0 ≤ ind ends a b T := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le (T : Finset (Fin m)) : ind ends a b T ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma Pv_nonneg (O R : Finset (Fin m)) : 0 ≤ Pv ends a b O R := by
  unfold Pv
  exact div_nonneg (Finset.sum_nonneg fun S _ => ind_nonneg ends a b _) (by positivity)

lemma Pv_le (O R : Finset (Fin m)) : Pv ends a b O R ≤ 1 := by
  unfold Pv
  rw [div_le_one (by positivity)]
  calc ∑ S ∈ R.powerset, ind ends a b (O ∪ S) ≤ ∑ S ∈ R.powerset, (1 : ℝ) :=
        Finset.sum_le_sum fun S _ => ind_le ends a b _
    _ = 2 ^ R.card := by simp [Finset.card_powerset]

lemma Fv_zero (O R : Finset (Fin m)) (hd : Disjoint O R)
    (h : ∀ f ∈ R, C ends O (ends f).1 (ends f).2) : Fv ends a b O R = 0 := by
  classical
  unfold Fv
  apply div_eq_zero_iff.mpr; left
  apply Finset.sum_eq_zero
  intro S hS
  have hSR := Finset.mem_powerset.mp hS
  unfold cnt
  norm_cast
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro f hf ⟨hc, hnc⟩
  apply hnc
  have hfO : f ∉ O := fun h' => Finset.disjoint_left.mp hd h' (hSR hf)
  have hsub : O ⊆ (O ∪ S).erase f := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h' => hfO (h' ▸ hx), Finset.mem_union_left _ hx⟩
  apply conn_insert_of ends (conn_mono ends hsub (h f (hSR hf)))
  rw [Finset.insert_erase (Finset.mem_union_right _ hf)]
  exact hc

noncomputable def rmin (O : Finset (Fin m)) (x : Fin n) : Fin n := by
  classical
  exact (univ.filter fun u => C ends O u x).min' ⟨x, by simp; exact Relation.ReflTransGen.refl⟩

lemma rmin_conn (O : Finset (Fin m)) (x : Fin n) : C ends O (rmin ends O x) x := by
  classical
  unfold rmin
  have := Finset.min'_mem (univ.filter fun u => C ends O u x)
    ⟨x, by simp; exact Relation.ReflTransGen.refl⟩
  convert (Finset.mem_filter.mp this).2

lemma rmin_le (O : Finset (Fin m)) (x u : Fin n) (h : C ends O u x) : rmin ends O x ≤ u := by
  classical
  unfold rmin
  convert Finset.min'_le (univ.filter fun u => C ends O u x) u (by simp [h])

lemma reps_aux (O : Finset (Fin m)) (e : Fin m) (x y : Fin n)
    (hxy : C ends (insert e O) x y) (_hn : ¬ C ends O x y)
    (hlt : rmin ends O x < rmin ends O y) : reps ends (insert e O) < reps ends O := by
  classical
  unfold reps
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨rmin ends O y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u hu hc
      have := rmin_le ends O y u ((hc).trans (rmin_conn ends O y))
      exact absurd hu (not_lt.mpr this)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
      refine ⟨rmin ends O x, hlt, ?_⟩
      have h1 := conn_mono ends (Finset.subset_insert e O) (rmin_conn ends O x)
      have h2 := conn_mono ends (Finset.subset_insert e O) (rmin_conn ends O y)
      exact (h1.trans hxy).trans (conn_symm ends h2)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro u hu hc
    exact hv u hu (conn_mono ends (Finset.subset_insert e O) hc)

lemma reps_lt (O : Finset (Fin m)) (e : Fin m) (hn : ¬ C ends O (ends e).1 (ends e).2) :
    reps ends (insert e O) < reps ends O := by
  set x := (ends e).1
  set y := (ends e).2
  have hxy : C ends (insert e O) x y :=
    Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self _ _, Or.inl rfl⟩
  rcases lt_trichotomy (rmin ends O x) (rmin ends O y) with h | h | h
  · exact reps_aux ends O e x y hxy hn h
  · exfalso; apply hn
    have h1 := rmin_conn ends O x
    have h2 := rmin_conn ends O y
    rw [h] at h1
    exact (conn_symm ends h1).trans h2
  · exact reps_aux ends O e y x (conn_symm ends hxy) (fun h' => hn (conn_symm ends h')) h

lemma alg (L K u v : ℝ) (hL : 0 < L) (hK : L ≤ K) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (K * (1 + 2 * u - u ^ 2) + (K - 1 / L) * (1 + 2 * v - v ^ 2) + v - u) / 2 ≤
      K * (1 + 2 * ((u + v) / 2) - ((u + v) / 2) ^ 2) := by
  have hhv : 1 ≤ 1 + 2 * v - v ^ 2 := by nlinarith
  have key : (v - u) / 2 ≤ L * ((v - u) / 2) ^ 2 + 1 / (2 * L) := by
    have e0 : L * ((v - u) / 2) ^ 2 + 1 / (2 * L) - (v - u) / 2 =
        ((L * ((v - u) / 2) - 1) ^ 2 + (L * ((v - u) / 2)) ^ 2) / (2 * L) := by
      field_simp; ring
    have : 0 ≤ ((L * ((v - u) / 2) - 1) ^ 2 + (L * ((v - u) / 2)) ^ 2) / (2 * L) := by
      positivity
    linarith
  have hd : 0 ≤ (K - L) * ((v - u) / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have e1 : 1 / L * (1 + 2 * v - v ^ 2) ≥ 1 / L := by
    have : 0 < 1 / L := by positivity
    nlinarith
  have e2 : 1 / (2 * L) = 1 / L / 2 := by field_simp
  nlinarith

lemma main_ind (L : ℝ) (hL : 0 < L) (R : Finset (Fin m)) :
    ∀ (O : Finset (Fin m)), Disjoint O R → ∀ k : ℕ, reps ends O ≤ k →
      Fv ends a b O R ≤ ((k : ℝ) / L + L) *
        (1 + 2 * Pv ends a b O R - (Pv ends a b O R) ^ 2) := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
  intro O hd k hk
  have hP0 := Pv_nonneg ends a b O R
  have hP1 := Pv_le ends a b O R
  have hφ : 0 ≤ ((k : ℝ) / L + L) * (1 + 2 * Pv ends a b O R - (Pv ends a b O R) ^ 2) := by
    apply mul_nonneg (by positivity); nlinarith
  by_cases hex : ∃ e ∈ R, ¬ C ends O (ends e).1 (ends e).2
  · obtain ⟨e, heR, hne⟩ := hex
    have heO : e ∉ O := fun h => Finset.disjoint_left.mp hd h heR
    set R' := R.erase e
    have hR : R = insert e R' := (Finset.insert_erase heR).symm
    have heR' : e ∉ R' := Finset.notMem_erase e R
    have hss : R' ⊂ R := Finset.erase_ssubset heR
    have hlt := reps_lt ends O e hne
    have hk1 : 1 ≤ k := by omega
    have hd1 : Disjoint O R' := Finset.disjoint_of_subset_right (Finset.erase_subset e R) hd
    have hd2 : Disjoint (insert e O) R' := by
      rw [Finset.disjoint_insert_left]; exact ⟨heR', hd1⟩
    have i1 := ih R' hss O hd1 k hk
    have i2 := ih R' hss (insert e O) hd2 (k - 1) (by omega)
    rw [hR, rec_F ends a b O R' e heO heR', rec_P ends a b O R' e heR']
    have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]; simp
    rw [hc] at i2
    have hv0 := Pv_nonneg ends a b (insert e O) R'
    have hv1 := Pv_le ends a b (insert e O) R'
    have hu0 := Pv_nonneg ends a b O R'
    have hu1 := Pv_le ends a b O R'
    have hA := alg L ((k : ℝ) / L + L) (Pv ends a b O R') (Pv ends a b (insert e O) R') hL
      (by have : 0 ≤ (k : ℝ) / L := by positivity
          linarith) hv0 hv1
    have hK' : ((k : ℝ) - 1) / L + L = ((k : ℝ) / L + L) - 1 / L := by ring
    rw [hK'] at i2
    linarith
  · push Not at hex
    rw [Fv_zero ends a b O R hd hex]
    exact hφ

end OMA.W278E

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_356093.main := by
  refine ⟨fun n => 4 * Real.sqrt n, ?_, ?_⟩
  · have h1 : Tendsto (fun n : ℕ => 4 * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 4
      simpa using this
    apply h1.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hpos
    rw [mul_div_assoc, Real.sqrt_div_self', one_div]
  · intro n m ends a b
    classical
    have hn : 0 < n := Fin.pos a
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : 0 < Real.sqrt n := Real.sqrt_pos.mpr hpos
    have hmain := OMA.W278E.main_ind ends a b (Real.sqrt n) hL Finset.univ ∅
      (Finset.disjoint_empty_left _) n (by
        unfold OMA.W278E.reps
        exact (Finset.card_filter_le _ _).trans (by simp))
    have hP0 := OMA.W278E.Pv_nonneg ends a b ∅ Finset.univ
    have hP1 := OMA.W278E.Pv_le ends a b ∅ Finset.univ
    have heq : OMA.S_mo_356093.expectedBridgeCount ends a b =
        OMA.W278E.Fv ends a b ∅ Finset.univ := by
      unfold OMA.S_mo_356093.expectedBridgeCount OMA.W278E.Fv
      rw [Finset.card_univ, Fintype.card_fin]
      congr 1
      apply Finset.sum_congr rfl
      intro S _
      unfold OMA.S_mo_356093.bridgeCount OMA.W278E.cnt OMA.W278E.C
      simp only [Finset.empty_union]
    rw [heq]
    refine hmain.trans ?_
    have hdiv : (n : ℝ) / Real.sqrt n = Real.sqrt n := Real.div_sqrt
    rw [hdiv]
    have hpp : 1 + 2 * OMA.W278E.Pv ends a b ∅ Finset.univ -
        (OMA.W278E.Pv ends a b ∅ Finset.univ) ^ 2 ≤ 2 := by nlinarith
    nlinarith
