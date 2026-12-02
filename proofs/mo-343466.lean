import OMAStatements.S_mo_343466

open OMA.S_mo_343466
open Filter Topology

noncomputable section

private def shiftedFilt (k L : ℝ) : Submodule ℚ (ℕ →₀ ℚ) :=
  Finsupp.supported ℚ ℚ { n : ℕ | (n : ℝ) + k ≤ L }

private lemma finite_shiftedFilt {k L : ℝ} (hk : 1 ≤ k) : Module.Finite ℚ (shiftedFilt k L) := by
  have hfin : Set.Finite { n : ℕ | (n : ℝ) + k ≤ L } :=
    (Set.finite_Iic (Nat.floor L)).subset fun n hn => by
      simp only [Set.mem_ofPred_eq] at hn
      simp only [Set.mem_Iic]
      exact Nat.le_floor (by linarith)
  have : Finite { n : ℕ | (n : ℝ) + k ≤ L } := hfin.to_subtype
  exact Module.Finite.equiv (Finsupp.supportedEquivFinsupp { n : ℕ | (n : ℝ) + k ≤ L }).symm

open Classical in
private lemma finrank_gr_shifted {k L : ℝ} (hk : 1 ≤ k) :
    Module.finrank ℚ (shiftedFilt k L ⧸
      (⨆ K : {K : ℝ // 0 ≤ K ∧ K < L}, shiftedFilt k K.1).comap (shiftedFilt k L).subtype) =
    if ∃ m : ℕ, (m : ℝ) + k = L then 1 else 0 := by
  set ltSub : Submodule ℚ (ℕ →₀ ℚ) := ⨆ K : {K : ℝ // 0 ≤ K ∧ K < L}, shiftedFilt k K.1
  have hlt_iff : ∀ f : ℕ →₀ ℚ, f ∈ ltSub ↔ ∀ n ∈ f.support, (n : ℝ) + k < L := by
    intro f; constructor
    · intro hf
      have hle : ltSub ≤ Finsupp.supported ℚ ℚ { n : ℕ | (n : ℝ) + k < L } :=
        iSup_le fun K => Finsupp.supported_mono fun n hn => lt_of_le_of_lt hn K.2.2
      exact (Finsupp.mem_supported ℚ _).mp (hle hf)
    · intro hsupp
      rw [← Finsupp.sum_single f]
      refine Submodule.sum_mem _ fun n hn => ?_
      refine Submodule.mem_iSup_of_mem ⟨(n : ℝ) + k, by positivity, hsupp n hn⟩ ?_
      dsimp only [shiftedFilt]; rw [Finsupp.mem_supported]
      intro j hj
      have hj' := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      simp [hj']
  split_ifs with hex
  · obtain ⟨m, hm⟩ := hex
    let ev : shiftedFilt k L →ₗ[ℚ] ℚ :=
      { toFun := fun f => f.1 m
        map_add' := fun f g => rfl
        map_smul' := fun r f => rfl }
    have hker : LinearMap.ker ev = ltSub.comap (shiftedFilt k L).subtype := by
      ext f
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, hlt_iff]
      change f.1 m = 0 ↔ ∀ n ∈ f.1.support, (n : ℝ) + k < L
      constructor
      · intro hm0 n hn
        refine lt_of_le_of_ne ((Finsupp.mem_supported ℚ _).mp f.2 hn) fun heq => ?_
        have hnm : n = m := Nat.cast_injective (by linarith : (n : ℝ) = (m : ℝ))
        exact (Finsupp.mem_support_iff.mp (hnm ▸ hn)) hm0
      · intro hlt
        by_contra hm0
        exact (hlt m (Finsupp.mem_support_iff.mpr hm0)).ne hm
    have hsurj : Function.Surjective ev := fun q => by
      refine ⟨⟨Finsupp.single m q, (Finsupp.mem_supported ℚ _).mpr fun j hj => ?_⟩, ?_⟩
      · have hj' := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
        simp [hj', hm]
      · dsimp [ev]; exact Finsupp.single_eq_same
    have e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (ev.quotKerEquivOfSurjective hsurj)
    rw [e.finrank_eq, Module.finrank_self]
  · have htop : ltSub.comap (shiftedFilt k L).subtype = ⊤ := by
      rw [eq_top_iff]
      intro f _
      rw [Submodule.mem_comap, Submodule.coe_subtype, hlt_iff]
      intro n hn
      have hle : (n : ℝ) + k ≤ L := (Finsupp.mem_supported ℚ _).mp f.2 hn
      exact lt_of_le_of_ne hle fun heq => hex ⟨n, heq⟩
    have hzero : ∀ x : shiftedFilt k L ⧸ ltSub.comap (shiftedFilt k L).subtype, x = 0 := fun x =>
      Quotient.inductionOn' x fun y => (Submodule.Quotient.mk_eq_zero _).mpr (htop ▸ Submodule.mem_top)
    have : Subsingleton (shiftedFilt k L ⧸ ltSub.comap (shiftedFilt k L).subtype) :=
      ⟨fun a b => (hzero a).trans (hzero b).symm⟩
    exact Module.finrank_zero_of_subsingleton

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343466.main) := by
  intro hmain
  let C : Z2Complex ℚ :=
    { C0 := Fin 0 → ℚ, C1 := Fin 0 → ℚ, d0 := 0, d1 := 0, d1_comp_d0 := rfl, d0_comp_d1 := rfl }
  let F : RPlusFiltration C :=
    { F0 := fun _ => ⊥, F1 := fun _ => ⊥, mono0 := fun _ _ => le_rfl, mono1 := fun _ _ => le_rfl,
      sub0 := fun _ _ => by simp, sub1 := fun _ _ => by simp,
      proper0 := fun _ _ => inferInstance, proper1 := fun _ _ => inferInstance,
      exhaustive0 := fun x => ⟨0, le_rfl, Subsingleton.elim x 0 ▸ Submodule.zero_mem _⟩,
      exhaustive1 := fun y => ⟨0, le_rfl, Subsingleton.elim y 0 ▸ Submodule.zero_mem _⟩ }
  let C' : Z2Complex ℚ :=
    { C0 := ℕ →₀ ℚ, C1 := ℕ →₀ ℚ, d0 := LinearMap.id, d1 := 0,
      d1_comp_d0 := rfl, d0_comp_d1 := LinearMap.comp_zero _ }
  let F' : RPlusFiltration C' :=
    { F0 := shiftedFilt 2, F1 := shiftedFilt 1,
      mono0 := fun _ hLK => Finsupp.supported_mono fun n hn => le_trans hn hLK,
      mono1 := fun _ hLK => Finsupp.supported_mono fun n hn => le_trans hn hLK,
      sub0 := fun L _ => by
        rw [Submodule.map_id]
        exact Finsupp.supported_mono fun n (hn : (n : ℝ) + 2 ≤ L) => (by linarith : (n : ℝ) + 1 ≤ L)
      sub1 := fun L _ => by simp [C'],
      proper0 := fun _ _ => finite_shiftedFilt (by norm_num),
      proper1 := fun _ _ => finite_shiftedFilt (by norm_num),
      exhaustive0 := fun x => by
        refine ⟨(x.support.sup id : ℕ) + 2, by positivity, (Finsupp.mem_supported ℚ _).mpr fun n hn => ?_⟩
        simp only [Set.mem_ofPred_eq]
        have : n ≤ x.support.sup id := Finset.le_sup (f := id) hn
        have : (n : ℝ) ≤ (x.support.sup id : ℕ) := by exact_mod_cast this
        linarith
      exhaustive1 := fun y => by
        refine ⟨(y.support.sup id : ℕ) + 1, by positivity, (Finsupp.mem_supported ℚ _).mpr fun n hn => ?_⟩
        simp only [Set.mem_ofPred_eq]
        have : n ≤ y.support.sup id := Finset.le_sup (f := id) hn
        have : (n : ℝ) ≤ (y.support.sup id : ℕ) := by exact_mod_cast this
        linarith }
  have hcomm : Commensurate F F' := by
    refine ⟨2, 0, 0, 0, 0, 0, 0, 0, LinearMap.id, by norm_num, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact LinearMap.ext fun x => Subsingleton.elim _ _
    · exact LinearMap.ext fun x => Subsingleton.elim _ _
    · simp [C']
    · simp [C']
    · intro L _; constructor <;> simp
    · intro L _; constructor <;> simp
    · intro L _; constructor <;> simp
    · intro L hL
      refine ⟨by simp, ?_⟩
      rw [Submodule.map_id]
      exact Finsupp.supported_mono fun n hn => by
        simp only [Set.mem_ofPred_eq] at hn ⊢
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
  have hregF : HasRegEuler F 0 := by
    refine ⟨0, 0, (differentiable_const (0 : ℂ)).differentiableOn.analyticOnNhd isOpen_univ |>.meromorphicOn,
      fun s _ => ?_, tendsto_const_nhds⟩
    have hgr : ∀ L : Set.Ici (0 : ℝ), grEuler F L.1 = 0 := fun L => by
      dsimp only [grEuler, F]; exact sub_self _
    simp [zeta, hgr]
  have hregF' : HasRegEuler F' (-1) := by
    refine ⟨fun s => -Complex.exp (-s), 0,
      ((differentiable_id.neg.cexp.neg).differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn,
      fun s _ => ?_, ?_⟩
    · have hgr : ∀ L : Set.Ici (0 : ℝ), L ≠ ⟨1, by norm_num⟩ → grEuler F' L.1 = 0 := by
        rintro ⟨L, hL⟩ hne
        have hL1 : L ≠ 1 := fun h => hne (Subtype.ext h)
        dsimp only [grEuler, F']
        rw [finrank_gr_shifted (by norm_num : (1 : ℝ) ≤ 2),
          finrank_gr_shifted (by norm_num : (1 : ℝ) ≤ 1)]
        by_cases h2 : ∃ m : ℕ, (m : ℝ) + 2 = L
        · obtain ⟨m, hm⟩ := h2
          have h1 : ∃ k : ℕ, (k : ℝ) + 1 = L := ⟨m + 1, by push_cast; linarith⟩
          rw [if_pos (⟨m, hm⟩ : ∃ m : ℕ, (m : ℝ) + 2 = L), if_pos h1]; norm_num
        · have h1 : ¬ ∃ k : ℕ, (k : ℝ) + 1 = L := by
            rintro ⟨k, hk⟩
            cases k with
            | zero => apply hL1; simpa using hk.symm
            | succ m => exact h2 ⟨m, by push_cast at hk ⊢; linarith⟩
          rw [if_neg h2, if_neg h1]; norm_num
      have hgr1 : grEuler F' 1 = -1 := by
        dsimp only [grEuler, F']
        rw [finrank_gr_shifted (by norm_num : (1 : ℝ) ≤ 2),
          finrank_gr_shifted (by norm_num : (1 : ℝ) ≤ 1)]
        have h2 : ¬ ∃ m : ℕ, (m : ℝ) + 2 = 1 := by
          rintro ⟨m, hm⟩
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith
        have h1 : ∃ k : ℕ, (k : ℝ) + 1 = 1 := ⟨0, by norm_num⟩
        rw [if_neg h2, if_pos h1]; norm_num
      rw [zeta, tsum_eq_single ⟨1, by norm_num⟩ fun L hL => by simp [hgr L hL]]
      simp [hgr1]
    · have hcont : ContinuousAt (fun s : ℂ => -Complex.exp (-s)) 0 :=
        continuous_neg.continuousAt.comp (Complex.continuous_exp.continuousAt.comp continuous_neg.continuousAt)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq := hmain ℚ C C' F F' hcomm 0 (-1) hregF hregF'
  norm_num at heq

end
