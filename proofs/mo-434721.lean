import OMAStatements.S_mo_434721

namespace OMA.Sol434721
open OMA.S_mo_434721

theorem bound {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) : ∀ i ≤ r, a i ≤ 2 ^ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [h.1]; simp
    obtain ⟨j, k, hkj, hji, hsum⟩ := h.2.2.2 i hpos hi
    have hj := ih j hji (by omega)
    have hk := ih k (by omega) (by omega)
    have h1 : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ k ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    omega

theorem n_le {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) : n ≤ 2 ^ r := by
  rw [← h.2.1]; exact bound h r le_rfl

theorem log_le {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) : Nat.log 2 n ≤ r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have := n_le h
  have hlt : n < 2 ^ (r + 1) := by rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow hn.ne' hlt
  omega

theorem triv (n : ℕ) (hn : 1 ≤ n) : IsAddChain n (n - 1) (fun i => i + 1) := by
  refine ⟨rfl, by simp; omega, fun i _ => by show i + 1 < i + 1 + 1; omega,
    fun i hi _ => ⟨i - 1, 0, by omega, by omega, by simp; omega⟩⟩

theorem pow_chain (e : ℕ) : IsAddChain (2 ^ e) e (fun i => 2 ^ i) := by
  refine ⟨by simp, rfl, fun i _ => Nat.pow_lt_pow_right (by norm_num) (by omega),
    fun i hi _ => ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩⟩
  simp only
  rw [← two_mul, ← pow_succ']; congr 1; omega

theorem two_chain (e f : ℕ) (hfe : f < e) :
    IsAddChain (2 ^ e + 2 ^ f) (e + 1) (fun i => if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f) := by
  refine ⟨by simp, by simp, fun i hi => ?_, fun i hi hie => ?_⟩
  · by_cases h : i + 1 ≤ e
    · simp only [show i ≤ e by omega, h, if_true]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · have hie : i = e := by omega
      subst hie
      simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false]
      have : 0 < 2 ^ f := Nat.pow_pos (by norm_num)
      omega
  · by_cases h : i ≤ e
    · refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
      simp only [h, show i - 1 ≤ e by omega, if_true]
      rw [← two_mul, ← pow_succ']; congr 1; omega
    · refine ⟨e, f, hfe.le, by omega, ?_⟩
      simp only [h, if_false, le_refl, if_true, hfe.le]

end OMA.Sol434721

open OMA.S_mo_434721 OMA.Sol434721 in
theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  refine ⟨fun n r a h => log_le h, fun n hn => ?_, fun e f hfe => ?_⟩
  · have hne : {r | ∃ a, IsAddChain n r a}.Nonempty := ⟨n - 1, _, triv n hn⟩
    obtain ⟨a, ha⟩ := Nat.sInf_mem hne
    constructor
    · intro hL
      refine ⟨Nat.log 2 n, ?_⟩
      have h1 := n_le ha
      rw [show chainLength n = sInf {r | ∃ a, IsAddChain n r a} from rfl] at hL
      rw [hL] at h1
      have h2 := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      omega
    · rintro ⟨e, rfl⟩
      apply le_antisymm
      · rw [Nat.log_pow (by norm_num)]
        exact Nat.sInf_le ⟨_, pow_chain e⟩
      · exact log_le ha
  · have hlog : Nat.log 2 (2 ^ e + 2 ^ f) = e := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · exact Nat.le_add_right _ _
      · have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hfe
        rw [pow_succ]; omega
    rw [hlog]
    have hne : {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a}.Nonempty := ⟨e + 1, _, two_chain e f hfe⟩
    apply le_antisymm
    · exact Nat.sInf_le ⟨_, two_chain e f hfe⟩
    · obtain ⟨a, ha⟩ := Nat.sInf_mem hne
      have h1 := n_le ha
      show e + 1 ≤ sInf {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a}
      by_contra hc
      push Not at hc
      have h2 : 2 ^ sInf {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a} ≤ 2 ^ e :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 0 < 2 ^ f := Nat.pow_pos (by norm_num)
      omega
