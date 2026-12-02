import OMAStatements.S_mo_182455

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_182455

def growthLen (j : ℕ) : ℕ := 2 ^ (2 ^ (j + 2) : ℕ)

def growthWord (w : List Bool) : Prop :=
  ∃ j : ℕ, w.length = growthLen j ∧ w[j+1]? = some false ∧
    ∀ i < j + 1, w[i]? = some true

def growthOmega (a : BinarySequence) : Set (List Bool) :=
  {w | a 0 = false ∧ growthWord w}

def growthRoot : BinarySequence := fun _ => false

lemma growth_len_succ (j : ℕ) : growthLen (j+1) = growthLen j * growthLen j := by
  unfold growthLen
  rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ (2 : ℕ) (j+2), pow_mul, pow_two]

lemma growth_len_large (j : ℕ) : 8 * (j + 2) ≤ growthLen j := by
  induction j with
  | zero => norm_num [growthLen]
  | succ j ih =>
    rw [growth_len_succ]
    nlinarith

lemma growth_len_mono : StrictMono growthLen := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [growth_len_succ]
  have := growth_len_large j
  nlinarith

lemma growth_get (w : List Bool) (a : BinarySequence) (i : ℕ) (b : Bool)
    (h : w[i]? = some b) : prepend w a i = b := by
  induction w generalizing i with
  | nil => simp at h
  | cons c w ih =>
    cases i with
    | zero =>
      change c = b
      simpa using h
    | succ i => exact ih i (by simpa using h)

lemma growth_start {w : List Bool} (h : growthWord w) (a : BinarySequence) :
    prepend w a 0 = true := by
  obtain ⟨j, _, _, h⟩ := h
  exact growth_get w a 0 true (h 0 (by omega))

lemma growth_same {w v : List Bool} (hw : growthWord w) (hv : growthWord v)
    (a b : BinarySequence) (e : prepend w a = prepend v b) : w = v := by
  obtain ⟨j, hj, hjf, hjt⟩ := hw
  obtain ⟨k, hk, hkf, hkt⟩ := hv
  have hnj : ¬ j < k := by
    intro h
    have he := congrFun e (j+1)
    rw [growth_get w a _ _ hjf, growth_get v b _ _ (hkt _ (by omega))] at he
    contradiction
  have hnk : ¬ k < j := by
    intro h
    have he := congrFun e (k+1)
    rw [growth_get w a _ _ (hjt _ (by omega)), growth_get v b _ _ hkf] at he
    contradiction
  have hlen : w.length = v.length := by rw [hj, hk, show j = k by omega]
  apply List.ext_getElem hlen
  intro i hiw hiv
  have he := congrFun e i
  rw [growth_get w a i w[i] (List.getElem?_eq_getElem hiw),
    growth_get v b i v[i] (List.getElem?_eq_getElem hiv)] at he
  exact he

lemma growth_hyp : ∀ a, (growthOmega a).Countable ∧ [] ∉ growthOmega a ∧
        (growthOmega a).PairwiseDisjoint (fun w => Set.range (prepend w)) := by
  intro a
  refine ⟨Set.to_countable _, ?_, ?_⟩
  · rintro ⟨_, j, hj, _, _⟩
    have := growth_len_large j
    simp only [List.length_nil] at hj
    omega
  · intro w hw v hv hne
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨b, rfl⟩ ⟨c, hc⟩
    exact hne (growth_same hw.2 hv.2 b c hc.symm)

lemma growth_cont : ∀ n : ℕ, ∃ m : ℕ, ∀ a b : BinarySequence,
        (∀ i : ℕ, i < m → a i = b i) →
        {w : List Bool | w ∈ growthOmega a ∧ w.length ≤ n} =
          {w : List Bool | w ∈ growthOmega b ∧ w.length ≤ n} := by
  intro n
  refine ⟨1, ?_⟩
  intro a b h
  ext w
  simp [growthOmega, h 0 (by omega)]

lemma growth_dirac : MeasurePreserving (fun (a : BinarySequence) (i : ℕ) => a (i + 1))
    (Measure.dirac growthRoot) (Measure.dirac growthRoot) := by
  have hm : Measurable (fun (a : BinarySequence) (i : ℕ) => a (i+1)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (i+1))
  refine ⟨hm, ?_⟩
  exact Measure.map_dirac' hm growthRoot

lemma growth_path (p : List (List Bool)) (h : legalPath growthOmega growthRoot p) :
    p = [] ∨ ∃ w, growthWord w ∧ p = [w] := by
  cases p with
  | nil => exact Or.inl rfl
  | cons w ws =>
    have hw : growthWord w := h.1.2
    cases ws with
    | nil => exact Or.inr ⟨w, hw, rfl⟩
    | cons v vs =>
      have he : prepend w growthRoot 0 = false := h.2.1.1
      rw [growth_start hw] at he
      contradiction

def growthPaths (n : ℕ) : Set (List (List Bool)) :=
  {p | legalPath growthOmega growthRoot p ∧ (p.map List.length).sum < n}

def growthCode (n : ℕ) (p : List (List Bool)) (i : Fin n) : Option Bool :=
  (p.headD [])[i.val]?

lemma growth_inj (n : ℕ) : Set.InjOn (growthCode n) (growthPaths n) := by
  intro p hp q hq e
  change legalPath growthOmega growthRoot p ∧ _ at hp
  change legalPath growthOmega growthRoot q ∧ _ at hq
  rcases growth_path p hp.1 with rfl | ⟨w, hw, rfl⟩ <;>
    rcases growth_path q hq.1 with rfl | ⟨v, hv, rfl⟩
  · rfl
  · have hvn : v.length < n := by simpa using hq.2
    have hn : 0 < n := by omega
    obtain ⟨j, _, _, hj⟩ := hv
    have he := congrFun e ⟨0, hn⟩
    change none = v[0]? at he
    rw [hj 0 (by omega)] at he
    contradiction
  · have hwn : w.length < n := by simpa using hp.2
    have hn : 0 < n := by omega
    obtain ⟨j, _, _, hj⟩ := hw
    have he := congrFun e ⟨0, hn⟩
    change w[0]? = none at he
    rw [hj 0 (by omega)] at he
    contradiction
  · have hwn : w.length < n := by simpa using hp.2
    have hvn : v.length < n := by simpa using hq.2
    congr 1
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun e ⟨i,hi⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

lemma growth_finite (n : ℕ) : (growthPaths n).Finite := by
  exact Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) (growth_inj n)
    (Set.toFinite (Set.univ : Set (Fin n → Option Bool)))

lemma growth_card (n : ℕ) : (growthPaths n).ncard ≤ 4^n := by
  classical
  have h := Set.ncard_le_ncard_of_injOn (t := Set.univ) (growthCode n)
    (fun _ _ => Set.mem_univ _) (growth_inj n)
  have hh : (Set.univ : Set (Fin n → Option Bool)).ncard = 3^n := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    simp [Nat.add_comm]
  rw [hh] at h
  exact h.trans (Nat.pow_le_pow_left (by omega) _)

lemma growth_card_low (j : ℕ) : vertexCount growthOmega growthRoot (growthLen (j+1)) ≤
    4^(growthLen j+1) := by
  change (growthPaths (growthLen (j+1))).ncard ≤ _
  apply le_trans _ (growth_card (growthLen j+1))
  apply Set.ncard_le_ncard _ (growth_finite _)
  intro p hp
  change legalPath growthOmega growthRoot p ∧ _ at hp ⊢
  refine ⟨hp.1, ?_⟩
  rcases growth_path p hp.1 with rfl | ⟨w, ⟨i, hi, _, _⟩, rfl⟩
  · simp
  · have e : w.length < growthLen (j+1) := by simpa using hp.2
    have hle : i ≤ j := by
      by_contra! h
      exact (not_lt_of_ge (growth_len_mono.monotone (show j+1 ≤ i by omega))) (hi ▸ e)
    simpa [hi] using Nat.lt_succ_of_le (growth_len_mono.monotone hle)

def growthTail (j : ℕ) : ℕ := growthLen j - (j+2)

def growthBuild (j : ℕ) (f : Fin (growthTail j) → Bool) : List Bool :=
  List.replicate (j+1) true ++ (false :: List.ofFn f)

lemma growth_build_length (j : ℕ) (f : Fin (growthTail j) → Bool) :
    (growthBuild j f).length = growthLen j := by
  have := growth_len_large j
  have hlen : (List.ofFn f).length = growthTail j := by simp
  unfold growthBuild
  rw [List.length_append, List.length_replicate, List.length_cons, hlen]
  unfold growthTail
  omega

lemma growth_build_word (j : ℕ) (f : Fin (growthTail j) → Bool) : growthWord (growthBuild j f) := by
  refine ⟨j, growth_build_length j f, ?_, ?_⟩
  · unfold growthBuild
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
    rfl
  · intro i hi
    unfold growthBuild
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi]

lemma growth_card_high (j : ℕ) : 2^(growthTail j) ≤
    vertexCount growthOmega growthRoot (growthLen j + 1) := by
  classical
  let f : (Fin (growthTail j) → Bool) → List (List Bool) := fun x => [growthBuild j x]
  have hinj : Function.Injective f := by
    intro x y h
    have he : growthBuild j x = growthBuild j y := List.cons.inj h |>.1
    unfold growthBuild at he
    have he' := List.append_cancel_left he
    exact List.ofFn_injective (List.cons.inj he').2
  have h := Set.ncard_le_ncard_of_injOn (s := Set.univ) (t := growthPaths (growthLen j+1)) f
    (fun x _ => by
      change [growthBuild j x] ∈ growthPaths (growthLen j+1)
      refine ⟨⟨⟨rfl, growth_build_word j x⟩, trivial⟩, ?_⟩
      simp [growth_build_length]) hinj.injOn (growth_finite _)
  change _ ≤ (growthPaths (growthLen j+1)).ncard
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using h

lemma growth_pos {n : ℕ} (hn : 0 < n) : 0 < vertexCount growthOmega growthRoot n := by
  change 0 < (growthPaths n).ncard
  apply (Set.ncard_pos (growth_finite n)).2
  exact ⟨[], trivial, hn⟩

noncomputable def growthRate (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * Real.log (vertexCount growthOmega growthRoot n : ℝ)

lemma growth_rate_high (j : ℕ) : Real.log 2 / 2 ≤ growthRate (growthLen j + 1) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : (2:ℝ)^growthTail j ≤ (vertexCount growthOmega growthRoot (growthLen j+1) : ℝ) := by
    exact_mod_cast growth_card_high j
  have hl := Real.log_le_log (by positivity) hcast
  rw [Real.log_pow] at hl
  have hnat : growthLen j + 1 ≤ 2 * growthTail j := by
    have := growth_len_large j
    unfold growthTail
    omega
  have hreal : ((growthLen j + 1 : ℕ) : ℝ) ≤ 2 * (growthTail j : ℝ) := by
    exact_mod_cast hnat
  unfold growthRate
  rw [one_div, ← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_right hreal hc.le]

lemma growth_rate_low (j : ℕ) : growthRate (growthLen (j+1)) ≤ Real.log 2 / 4 := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : (vertexCount growthOmega growthRoot (growthLen (j+1)) : ℝ) ≤ (4:ℝ)^(growthLen j+1) := by
    exact_mod_cast growth_card_low j
  have hpl : 0 < growthLen (j+1) := by have := growth_len_large (j+1); omega
  have hp : (0:ℝ) < (vertexCount growthOmega growthRoot (growthLen (j+1)) : ℝ) := by
    exact_mod_cast growth_pos hpl
  have hl := Real.log_le_log hp hcast
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_pow, hlog4] at hl
  have hm : (16:ℝ) ≤ (growthLen j : ℝ) := by
    exact_mod_cast (show 16 ≤ growthLen j by have := growth_len_large j; omega)
  have hgap : 8 * ((growthLen j + 1 : ℕ) : ℝ) ≤ (growthLen (j+1) : ℝ) := by
    rw [growth_len_succ]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ (growthLen j : ℝ) by positivity)]
  unfold growthRate
  rw [one_div, ← div_eq_inv_mul]
  apply (div_le_iff₀ (by exact_mod_cast hpl)).2
  nlinarith [mul_le_mul_of_nonneg_right hgap hc.le]

end OMA.S_mo_182455

open OMA.S_mo_182455

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182455.main) := by
  intro h
  have he := h growthOmega growth_hyp growth_cont (Measure.dirac growthRoot) growth_dirac
  rw [ae_dirac_eq] at he
  obtain ⟨L, hL⟩ := Filter.eventually_pure.mp he
  change Tendsto (fun k : ℕ => growthRate (k+1)) atTop (𝓝 L) at hL
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hL (Real.log 2 / 16) (by positivity)
  have hj₁ : j ≤ growthLen j := by have := growth_len_large j; omega
  have hlen := growth_len_large (j+1)
  have hj₂ : j ≤ growthLen (j+1) - 1 := by omega
  have ha := hj _ hj₁
  have hb := hj _ hj₂
  change dist (growthRate (growthLen j+1)) L < _ at ha
  change dist (growthRate ((growthLen (j+1)-1)+1)) L < _ at hb
  rw [Nat.sub_add_cancel (by omega : 1 ≤ growthLen (j+1))] at hb
  rw [Real.dist_eq, abs_lt] at ha hb
  linarith [ha.2, hb.1, growth_rate_high j, growth_rate_low j]