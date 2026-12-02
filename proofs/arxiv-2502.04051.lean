import OMAStatements.S_arxiv_2502_04051
import Mathlib

namespace OMA.W201P2

open Finset
open scoped Nat

variable {V : Type} [AddCommGroup V] [Module ℚ V]

noncomputable def E (f : Module.End ℚ V) (K : ℕ) : Module.End ℚ V :=
  ∑ i ∈ range K, (i ! : ℚ)⁻¹ • f ^ i

theorem pow_vanish (f : Module.End ℚ V) (y : V) (a : ℕ) (h : (f ^ a) y = 0) (m : ℕ)
    (hm : a ≤ m) : (f ^ m) y = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add, Module.End.mul_apply, h, map_zero]

theorem localExp_eq (f : Module.End ℚ V) (y : V) (K : ℕ) (h : (f ^ K) y = 0) :
    OMA.S_arxiv_2502_04051.localExp f y = E f K y := by
  unfold OMA.S_arxiv_2502_04051.localExp E
  rw [finsum_eq_sum_of_support_subset (s := range K)]
  · rw [LinearMap.sum_apply]
    rfl
  · intro j hj
    simp only [Function.mem_support] at hj
    simp only [coe_range, Set.mem_Iio]
    by_contra hc
    push Not at hc
    exact hj (by rw [pow_vanish f y K h j hc, smul_zero])

theorem van (f g : Module.End ℚ V) (hc : Commute f g) (x : V) (a b : ℕ)
    (ha : (f ^ a) x = 0) (hb : (g ^ b) x = 0) (i j : ℕ) (hij : a ≤ i ∨ b ≤ j) :
    (f ^ i * g ^ j) x = 0 := by
  rcases hij with h | h
  · rw [((hc.pow_pow i j)).eq, Module.End.mul_apply, pow_vanish f x a ha i h, map_zero]
  · rw [Module.End.mul_apply, pow_vanish g x b hb j h, map_zero]

theorem add_pow_vanish (f g : Module.End ℚ V) (hc : Commute f g) (x : V) (a b : ℕ)
    (ha : (f ^ a) x = 0) (hb : (g ^ b) x = 0) (n : ℕ) (hn : a + b ≤ n) :
    ((f + g) ^ n) x = 0 := by
  rw [hc.add_pow n, LinearMap.sum_apply]
  refine sum_eq_zero fun m hm => ?_
  rw [((Nat.cast_commute (n.choose m) (f ^ m * g ^ (n - m))).eq).symm, Module.End.mul_apply,
    van f g hc x a b ha hb m (n - m) (by omega), map_zero]

theorem s1 (a b : Module.End ℚ V) (h₁ : Commute a b) (N : ℕ) :
    ∑ i ∈ range (2 * N + 1), (i ! : ℚ)⁻¹ • (a + b) ^ i =
      ∑ ij ∈ range (2 * N + 1) ×ˢ range (2 * N + 1) with ij.1 + ij.2 ≤ 2 * N,
            ((ij.1 ! : ℚ)⁻¹ * (ij.2 ! : ℚ)⁻¹) • (a ^ ij.1 * b ^ ij.2) := by
  set R2N := range (2 * N + 1) with hR2N
  calc ∑ i ∈ R2N, (i ! : ℚ)⁻¹ • (a + b) ^ i
        = ∑ i ∈ R2N, (i ! : ℚ)⁻¹ • ∑ j ∈ range (i + 1), a ^ j * b ^ (i - j) * i.choose j := ?_
      _ = ∑ i ∈ R2N, (∑ j ∈ range (i + 1),
            ((j ! : ℚ)⁻¹ * ((i - j) ! : ℚ)⁻¹) • (a ^ j * b ^ (i - j))) := ?_
      _ = ∑ ij ∈ R2N ×ˢ R2N with ij.1 + ij.2 ≤ 2 * N,
            ((ij.1 ! : ℚ)⁻¹ * (ij.2 ! : ℚ)⁻¹) • (a ^ ij.1 * b ^ ij.2) := ?_
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [Commute.add_pow h₁ i]
  · simp_rw [smul_sum]
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
    simp only [mem_range] at hi hj
    replace hj := Nat.le_of_lt_succ hj
    suffices (i ! : ℚ)⁻¹ * (i.choose j) = ((j ! : ℚ)⁻¹ * ((i - j)! : ℚ)⁻¹) by
      rw [← Nat.cast_commute (i.choose j), ← this, ← mul_smul_comm, ← nsmul_eq_mul,
        mul_smul, ← smul_assoc, smul_comm, smul_assoc]
      norm_cast
    rw [Nat.choose_eq_factorial_div_factorial hj,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hj) (by positivity)]
    simp [field]
  · rw [hR2N, sum_sigma']
    apply sum_bij (fun ⟨i, j⟩ _ ↦ (j, i - j))
    · simp only [mem_sigma, mem_range, mem_filter, mem_product, and_imp]
      lia
    · simp only [mem_sigma, mem_range, Prod.mk.injEq, and_imp]
      rintro ⟨x₁, y₁⟩ - h₁ ⟨x₂, y₂⟩ - h₂ h₃ h₄
      simp_all
      lia
    · simp only [mem_filter, mem_product, mem_range, mem_sigma, exists_prop, Sigma.exists,
        and_imp, Prod.forall, Prod.mk.injEq]
      exact fun x y _ _ _ ↦ ⟨x + y, x, by lia⟩
    · simp only [mem_sigma, mem_range, implies_true]

theorem s2 (a b : Module.End ℚ V) (N : ℕ) :
    (∑ i ∈ range (N + 1), (i ! : ℚ)⁻¹ • a ^ i) * ∑ i ∈ range (N + 1), (i ! : ℚ)⁻¹ • b ^ i
      = ∑ ij ∈ range (N + 1) ×ˢ range (N + 1),
          ((ij.1 ! : ℚ)⁻¹ * (ij.2 ! : ℚ)⁻¹) • (a ^ ij.1 * b ^ ij.2) := by
  set RN := range (N + 1)
  calc (∑ i ∈ RN, (i ! : ℚ)⁻¹ • a ^ i) * ∑ i ∈ RN, (i ! : ℚ)⁻¹ • b ^ i
        = ∑ i ∈ RN, ∑ j ∈ RN, ((i ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) • (a ^ i * b ^ j) := ?_
      _ = ∑ ij ∈ RN ×ˢ RN, ((ij.1 ! : ℚ)⁻¹ * (ij.2 ! : ℚ)⁻¹) • (a ^ ij.1 * b ^ ij.2) := ?_
  · rw [sum_mul_sum]
    refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  · rw [sum_product]

theorem key (f g : Module.End ℚ V) (hc : Commute f g) (x : V) (N : ℕ)
    (ha : (f ^ (N + 1)) x = 0) (hb : (g ^ (N + 1)) x = 0) :
    E (f + g) (2 * N + 1) x = (E f (N + 1) * E g (N + 1)) x := by
  unfold E
  rw [s1 f g hc N, s2 f g N, LinearMap.sum_apply, LinearMap.sum_apply]
  symm
  apply sum_subset
  · intro ij hij
    simp only [mem_product, mem_range] at hij
    simp only [mem_filter, mem_product, mem_range]
    omega
  · intro ij _ hn
    simp only [mem_product, mem_range, not_and_or, not_lt] at hn
    rw [LinearMap.smul_apply, van f g hc x (N + 1) (N + 1) ha hb ij.1 ij.2 hn, smul_zero]

theorem LN_add (f g : Module.End ℚ V) (hc : Commute f g)
    (hf : OMA.S_arxiv_2502_04051.LocallyNilpotent f)
    (hg : OMA.S_arxiv_2502_04051.LocallyNilpotent g) :
    OMA.S_arxiv_2502_04051.LocallyNilpotent (f + g) := by
  intro x
  obtain ⟨a, ha⟩ := hf x
  obtain ⟨b, hb⟩ := hg x
  exact ⟨a + b, add_pow_vanish f g hc x a b ha hb (a + b) le_rfl⟩

theorem exp_add (f g : Module.End ℚ V) (hc : Commute f g)
    (hf : OMA.S_arxiv_2502_04051.LocallyNilpotent f)
    (hg : OMA.S_arxiv_2502_04051.LocallyNilpotent g) (x : V) :
    OMA.S_arxiv_2502_04051.localExp (f + g) x =
      OMA.S_arxiv_2502_04051.localExp f (OMA.S_arxiv_2502_04051.localExp g x) := by
  obtain ⟨a, ha⟩ := hf x
  obtain ⟨b, hb⟩ := hg x
  set N := a + b
  have ha' : (f ^ (N + 1)) x = 0 := pow_vanish f x a ha _ (by omega)
  have hb' : (g ^ (N + 1)) x = 0 := pow_vanish g x b hb _ (by omega)
  rw [localExp_eq g x (N + 1) hb']
  have hcomm : Commute (f ^ (N + 1)) (E g (N + 1)) := by
    unfold E
    exact Commute.sum_right _ _ _ fun i _ => ((hc.pow_pow _ _)).smul_right _
  rw [localExp_eq f (E g (N + 1) x) (N + 1) (by
    rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, ha', map_zero])]
  rw [localExp_eq (f + g) x (2 * N + 1)
    (add_pow_vanish f g hc x a b ha hb _ (by omega))]
  rw [key f g hc x N ha' hb', Module.End.mul_apply]

end OMA.W201P2

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04051.main := by
  intro V _ _ maps
  induction maps with
  | nil =>
    intro _ _
    refine ⟨fun x => ⟨1, by simp⟩, fun x => ?_⟩
    rw [OMA.W201P2.localExp_eq _ x 1 (by simp)]
    simp [OMA.W201P2.E]
  | cons f rest ih =>
    intro hp hl
    rw [List.pairwise_cons] at hp
    have hrest := ih hp.2 (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    have hc : Commute f rest.sum := Commute.list_sum_right _ _ hp.1
    have hf := hl f List.mem_cons_self
    rw [List.sum_cons]
    refine ⟨OMA.W201P2.LN_add f _ hc hf hrest.1, fun x => ?_⟩
    rw [OMA.W201P2.exp_add f _ hc hf hrest.1, hrest.2, List.foldr_cons]
