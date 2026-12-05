import OMAStatements.S_arxiv_2010_15830
import Mathlib

/-! Last-exit decomposition: `P_y(hit A) = ∑ x ∈ A, G(y,x) * P_x(escape A)`, obtained from the Markov
property and transience. With the symmetry of the Green function the cross-term becomes
`2d * ∑ y ∈ B, P_y(hit A) * P_y(escape B)`, which is monotone in `A`; the same identity without
symmetry gives monotonicity in `B`. -/

namespace OMA.Aux_arxiv_2010_15830

open MeasureTheory OMA.S_arxiv_2010_15830
open scoped ENNReal

lemma measurable_notMem_at {d : ℕ} (A : Finset (Site d)) (k : ℕ) :
    MeasurableSet {p : Path d | p k ∉ A} := by
  have h : Measurable (fun p : Path d => p k) := measurable_pi_apply k
  have hA : MeasurableSet ((A : Set (Site d))ᶜ) := A.measurableSet.compl
  exact h hA

lemma measurable_escape {d : ℕ} (A : Finset (Site d)) : MeasurableSet (escape A) := by
  have h : escape A = ⋂ n : ℕ, {p : Path d | p (n + 1) ∉ A} := by
    ext p
    simp [escape]
  rw [h]
  exact MeasurableSet.iInter fun n => measurable_notMem_at A (n + 1)

/-- The last visit to `A` happens at time `n`, at the site `x`. -/
def lastAt {d : ℕ} (A : Finset (Site d)) (n : ℕ) (x : Site d) : Set (Path d) :=
  {p | p n = x ∧ (fun j => p (n + j)) ∈ escape A}

lemma mem_lastAt {d : ℕ} (A : Finset (Site d)) (n : ℕ) (x : Site d) (p : Path d) :
    p ∈ lastAt A n x ↔ p n = x ∧ ∀ j : ℕ, p (n + (j + 1)) ∉ A := Iff.rfl

lemma measurable_lastAt {d : ℕ} (A : Finset (Site d)) (n : ℕ) (x : Site d) :
    MeasurableSet (lastAt A n x) := by
  have h1 : MeasurableSet {p : Path d | p n = x} := by
    have h : Measurable (fun p : Path d => p n) := measurable_pi_apply n
    exact h (measurableSet_singleton x)
  have h2 : MeasurableSet (⋂ j : ℕ, {p : Path d | p (n + (j + 1)) ∉ A}) :=
    MeasurableSet.iInter fun j => measurable_notMem_at A _
  have h : lastAt A n x
      = {p : Path d | p n = x} ∩ ⋂ j : ℕ, {p : Path d | p (n + (j + 1)) ∉ A} := by
    ext p
    simp [mem_lastAt]
  rw [h]
  exact h1.inter h2

lemma last_exit {d : ℕ} (X : Walk d) (y : Site d) (A : Finset (Site d)) :
    X.law y (hit A) = ∑ x ∈ A, green X y x * X.law x (escape A) := by
  have hmarkov : ∀ n x,
      X.law y (lastAt A n x) = X.law y (atSite n x) * X.law x (escape A) :=
    fun n x => X.markov y x n (escape A) (measurable_escape A)
  have hF : ∀ n, X.law y (⋃ x ∈ A, lastAt A n x) = ∑ x ∈ A, X.law y (lastAt A n x) := by
    intro n
    apply measure_biUnion_finset
    · intro x _ x' _ hne
      refine Set.disjoint_left.mpr ?_
      intro p hp hp'
      exact hne (hp.1.symm.trans hp'.1)
    · intro x _
      exact measurable_lastAt A n x
  have hdisj : Pairwise (Function.onFun Disjoint fun n => ⋃ x ∈ A, lastAt A n x) := by
    intro n m hnm
    refine Set.disjoint_left.mpr ?_
    intro p hp hp'
    simp only [Set.mem_iUnion, exists_prop] at hp hp'
    obtain ⟨x, hx, hpx⟩ := hp
    obtain ⟨x', hx', hpx'⟩ := hp'
    rw [mem_lastAt] at hpx hpx'
    rcases lt_or_gt_of_ne hnm with h | h
    · have h3 := hpx.2 (m - n - 1)
      have e : n + (m - n - 1 + 1) = m := by omega
      rw [e, hpx'.1] at h3
      exact h3 hx'
    · have h3 := hpx'.2 (n - m - 1)
      have e : m + (n - m - 1 + 1) = n := by omega
      rw [e, hpx.1] at h3
      exact h3 hx
  have hmeas : ∀ n, MeasurableSet (⋃ x ∈ A, lastAt A n x) := fun n =>
    Finset.measurableSet_biUnion A fun x _ => measurable_lastAt A n x
  have hU : X.law y (⋃ n, ⋃ x ∈ A, lastAt A n x)
      = ∑' n, X.law y (⋃ x ∈ A, lastAt A n x) :=
    measure_iUnion hdisj hmeas
  have hae : hit A =ᵐ[X.law y] ⋃ n, ⋃ x ∈ A, lastAt A n x := by
    refine Filter.eventuallyEq_set.mpr ?_
    filter_upwards [X.transient y A] with p hp
    constructor
    · intro hhit
      obtain ⟨n0, hn0⟩ := hhit
      obtain ⟨N, hN⟩ := hp
      classical
      have hn0N : n0 ≤ N := by
        by_contra hc
        exact hN n0 (not_le.mp hc) hn0
      have hmA : p (Nat.findGreatest (fun n => p n ∈ A) N) ∈ A :=
        Nat.findGreatest_spec (P := fun n => p n ∈ A) hn0N hn0
      refine Set.mem_iUnion.mpr ⟨Nat.findGreatest (fun n => p n ∈ A) N,
        Set.mem_iUnion₂.mpr ⟨p (Nat.findGreatest (fun n => p n ∈ A) N), hmA, ?_⟩⟩
      rw [mem_lastAt]
      refine ⟨rfl, fun j hj => ?_⟩
      by_cases hle : Nat.findGreatest (fun n => p n ∈ A) N + (j + 1) ≤ N
      · exact Nat.findGreatest_is_greatest (P := fun n => p n ∈ A) (by omega) hle hj
      · exact hN _ (not_le.mp hle) hj
    · intro h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.mp hn
      rw [mem_lastAt] at hpx
      exact ⟨n, by rw [hpx.1]; exact hx⟩
  rw [measure_congr hae, hU]
  simp_rw [hF, hmarkov]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.tsum_mul_right]
  rfl

lemma crossTerm_eq_left {d : ℕ} (X : Walk d) (hs : ∀ x y, green X x y = green X y x)
    (A B : Finset (Site d)) :
    crossTerm X A B
      = (2 * (d : ℝ≥0∞)) * ∑ y ∈ B, X.law y (hit A) * X.law y (escape B) := by
  unfold crossTerm
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [last_exit, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hs x y]
  ring

lemma crossTerm_eq_right {d : ℕ} (X : Walk d) (A B : Finset (Site d)) :
    crossTerm X A B
      = (2 * (d : ℝ≥0∞)) * ∑ x ∈ A, X.law x (escape A) * X.law x (hit B) := by
  unfold crossTerm
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [last_exit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma hit_mono {d : ℕ} (X : Walk d) (z : Site d) {S T : Finset (Site d)} (h : S ⊆ T) :
    X.law z (hit S) ≤ X.law z (hit T) := by
  apply measure_mono
  intro p hp
  obtain ⟨n, hn⟩ := hp
  exact ⟨n, h hn⟩

lemma crossTerm_ne_top {d : ℕ} (X : Walk d) (hfin : ∀ x y, green X x y ≠ ⊤)
    (A B : Finset (Site d)) : crossTerm X A B ≠ ⊤ := by
  unfold crossTerm
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) ?_
  refine ENNReal.sum_ne_top.mpr fun x _ => ENNReal.sum_ne_top.mpr fun y _ => ?_
  haveI := X.probability x
  haveI := X.probability y
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (hfin x y))
    (measure_ne_top _ _)

end OMA.Aux_arxiv_2010_15830

open OMA.S_arxiv_2010_15830 OMA.Aux_arxiv_2010_15830

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_15830.main := by
  intro d X hs hfin A A' B B' hA hB
  have h1 : crossTerm X A B ≤ crossTerm X A' B := by
    rw [crossTerm_eq_left X hs, crossTerm_eq_left X hs]
    refine mul_le_mul_right (Finset.sum_le_sum fun y _ => ?_) _
    exact mul_le_mul_left (hit_mono X y hA) _
  have h2 : crossTerm X A' B ≤ crossTerm X A' B' := by
    rw [crossTerm_eq_right, crossTerm_eq_right]
    refine mul_le_mul_right (Finset.sum_le_sum fun x _ => ?_) _
    exact mul_le_mul_right (hit_mono X x hB) _
  exact ENNReal.toReal_mono (crossTerm_ne_top X hfin A' B') (h1.trans h2)
