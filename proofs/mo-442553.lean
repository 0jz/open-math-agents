import OMAStatements.S_mo_442553

open OMA.S_mo_442553 Set Filter Topology

private noncomputable def compactHomeo {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    Quotient (quasicomponentSetoid X) ≃ₜ ProDiscrete X := by
  have hcont : Continuous (canonical (X := X)) := by
    refine Continuous.quotient_lift ?_ _
    refine Continuous.subtype_mk (continuous_pi fun Q => Q.proj_continuous) _
  have hinj : Function.Injective (canonical (X := X)) := by
    intro a b hab
    induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
    apply Quotient.sound
    intro U hU
    let Q := DiscreteQuotient.ofIsClopen hU
    have hq := congrFun (congrArg Subtype.val hab) Q
    change Q.proj x = Q.proj y at hq
    exact Quotient.eq''.mp hq
  have hsurj : Function.Surjective (canonical (X := X)) := by
    intro a
    let F : DiscreteQuotient X → Set X := fun Q => Q.proj ⁻¹' {a.1 Q}
    have hF_closed : ∀ Q, IsClosed (F Q) := fun Q => (Q.isClopen_preimage {a.1 Q}).isClosed
    have hF_compact : ∀ Q, IsCompact (F Q) := fun Q => (hF_closed Q).isCompact
    have hF_ne : ∀ Q, (F Q).Nonempty := fun Q => by
      obtain ⟨x, hx⟩ := Q.proj_surjective (a.1 Q)
      exact ⟨x, hx⟩
    have hF_dir : Directed (· ⊇ ·) F := by
      intro A B
      refine ⟨A ⊓ B, ?_, ?_⟩
      · intro x hx
        change A.proj x = a.1 A
        rw [← DiscreteQuotient.ofLE_proj (inf_le_left : A ⊓ B ≤ A) x,
          ← a.2 (A ⊓ B) A inf_le_left]
        exact congrArg (DiscreteQuotient.ofLE inf_le_left) hx
      · intro x hx
        change B.proj x = a.1 B
        rw [← DiscreteQuotient.ofLE_proj (inf_le_right : A ⊓ B ≤ B) x,
          ← a.2 (A ⊓ B) B inf_le_right]
        exact congrArg (DiscreteQuotient.ofLE inf_le_right) hx
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F hF_dir hF_ne hF_compact hF_closed
    refine ⟨Quotient.mk (quasicomponentSetoid X) x, Subtype.ext (funext fun Q => ?_)⟩
    exact Set.mem_iInter.mp hx Q
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective canonical ⟨hinj, hsurj⟩) hcont

private noncomputable def X_ex : Type :=
  Shrink.{0} (Set.Iio (Ordinal.omega 1 : Ordinal.{0}))

private noncomputable def e_ex : X_ex ≃ Set.Iio (Ordinal.omega 1 : Ordinal.{0}) :=
  (equivShrink _).symm

private noncomputable instance : LinearOrder X_ex :=
  LinearOrder.lift' e_ex e_ex.injective

private noncomputable instance : TopologicalSpace X_ex := Preorder.topology X_ex

private instance : OrderTopology X_ex := ⟨rfl⟩

private lemma omega_one_isSuccLimit : Order.IsSuccLimit (Ordinal.omega 1 : Ordinal.{0}) :=
  Cardinal.isSuccLimit_omega 1

private lemma succX_spec (x : X_ex) :
    ∃ x' : X_ex, x < x' ∧ ∀ y : X_ex, y ≤ x ↔ y < x' := by
  let x' : X_ex := e_ex.symm ⟨Order.succ (e_ex x).1, omega_one_isSuccLimit.succ_lt (e_ex x).2⟩
  refine ⟨x', ?_, fun y => ?_⟩
  · change (e_ex x).1 < (e_ex x').1
    simp [x']
  · change (e_ex y).1 ≤ (e_ex x).1 ↔ (e_ex y).1 < (e_ex x').1
    simp [x']

private lemma isClopen_Iic_X (x : X_ex) : IsClopen (Set.Iic x) := by
  obtain ⟨x', _, hx'⟩ := succX_spec x
  have heq : Set.Iic x = Set.Iio x' := Set.ext hx'
  refine ⟨isClosed_Iic, ?_⟩
  rw [heq]
  exact isOpen_Iio

private noncomputable def supX (y : ℕ → X_ex) : X_ex :=
  e_ex.symm ⟨⨆ n, (e_ex (y n)).1, Ordinal.iSup_lt_omega_one fun n => (e_ex (y n)).2⟩

private lemma isLUB_supX (y : ℕ → X_ex) : IsLUB (Set.range y) (supX y) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    change (e_ex (y n)).1 ≤ (e_ex (supX y)).1
    simp only [supX, Equiv.apply_symm_apply]
    exact Ordinal.le_iSup (fun m => (e_ex (y m)).1) n
  · intro u hu
    change (e_ex (supX y)).1 ≤ (e_ex u).1
    simp only [supX, Equiv.apply_symm_apply]
    exact ciSup_le' fun n => hu ⟨n, rfl⟩

private lemma stabilize_on_seq (Q : DiscreteQuotient X_ex) (y : ℕ → X_ex) (hy : Monotone y) :
    ∃ N : ℕ, ∀ n ≥ N, Q.proj (y n) = Q.proj (supX y) := by
  have htend : Tendsto y atTop (nhds (supX y)) := tendsto_atTop_isLUB hy (isLUB_supX y)
  have htendQ : Tendsto (fun n => Q.proj (y n)) atTop (nhds (Q.proj (supX y))) :=
    (Q.proj_continuous.continuousAt.tendsto).comp htend
  rw [nhds_discrete, tendsto_pure] at htendQ
  exact htendQ.exists_forall_of_atTop

private lemma exists_unique_unbounded_fiber (Q : DiscreteQuotient X_ex) :
    ∃! c : Q, ∀ x₀ : X_ex, ∃ x ≥ x₀, Q.proj x = c := by
  have hex : ∃ c : Q, ∀ x₀ : X_ex, ∃ x ≥ x₀, Q.proj x = c := by
    by_contra hnone
    push Not at hnone
    choose bound hbound using hnone
    let x₀ : X_ex := e_ex.symm ⟨0, omega_one_isSuccLimit.pos⟩
    let step : X_ex → X_ex := fun cur =>
      let M := max cur (bound (Q.proj cur))
      e_ex.symm ⟨Order.succ (e_ex M).1, omega_one_isSuccLimit.succ_lt (e_ex M).2⟩
    let y : ℕ → X_ex := Nat.rec x₀ (fun _ prev => step prev)
    have hy_gt : ∀ n, y n < y (n + 1) ∧ bound (Q.proj (y n)) < y (n + 1) := by
      intro n
      let M := max (y n) (bound (Q.proj (y n)))
      have hM_lt : M < y (n + 1) := by
        change (e_ex M).1 < (e_ex (step (y n))).1
        simp [step, M]
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hM_lt,
        lt_of_le_of_lt (le_max_right _ _) hM_lt⟩
    have hy_mono : Monotone y := monotone_nat_of_le_succ fun n => (hy_gt n).1.le
    obtain ⟨N, hN⟩ := stabilize_on_seq Q y hy_mono
    have hsame : Q.proj (y (N + 1)) = Q.proj (y N) :=
      (hN (N + 1) (Nat.le_succ N)).trans (hN N le_rfl).symm
    have hdiff : Q.proj (y (N + 1)) ≠ Q.proj (y N) :=
      hbound (Q.proj (y N)) (y (N + 1)) (hy_gt N).2.le
    exact hdiff hsame
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, hc, fun c' hc' => ?_⟩
  let x₀ : X_ex := e_ex.symm ⟨0, omega_one_isSuccLimit.pos⟩
  let y : ℕ → X_ex := Nat.rec
    (Classical.choose (hc x₀))
    (fun n prev =>
      let prev' := e_ex.symm ⟨Order.succ (e_ex prev).1, omega_one_isSuccLimit.succ_lt (e_ex prev).2⟩
      if n % 2 = 0 then Classical.choose (hc' prev') else Classical.choose (hc prev'))
  have hy_mono : Monotone y := monotone_nat_of_le_succ fun n => by
    change y n ≤ _
    let prev' := e_ex.symm ⟨Order.succ (e_ex (y n)).1, omega_one_isSuccLimit.succ_lt (e_ex (y n)).2⟩
    have hlt : y n ≤ prev' := by
      change (e_ex (y n)).1 ≤ (e_ex prev').1
      simp [prev']
    dsimp only [y]
    split_ifs with h
    · exact hlt.trans (Classical.choose_spec (hc' prev')).1
    · exact hlt.trans (Classical.choose_spec (hc prev')).1
  have hy_even : ∀ m, Q.proj (y (2 * m)) = c := fun m => by
    cases m with
    | zero => exact (Classical.choose_spec (hc x₀)).2
    | succ m =>
      have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
      change Q.proj (if (2 * m + 1) % 2 = 0 then _ else _) = c
      rw [if_neg hodd]
      exact (Classical.choose_spec (hc _)).2
  have hy_odd : ∀ m, Q.proj (y (2 * m + 1)) = c' := fun m => by
    have heven : (2 * m) % 2 = 0 := by omega
    change Q.proj (if (2 * m) % 2 = 0 then _ else _) = c'
    rw [if_pos heven]
    exact (Classical.choose_spec (hc' _)).2
  obtain ⟨N, hN⟩ := stabilize_on_seq Q y hy_mono
  have h1 := hy_even N ▸ hN (2 * N) (by omega)
  have h2 := hy_odd N ▸ hN (2 * N + 1) (by omega)
  exact h2.trans h1.symm

theorem OMA.solution : type_of% @OMA.S_mo_442553.main := by
  refine ⟨fun X _ _ => ⟨compactHomeo, rfl⟩, ?_⟩
  refine ⟨X_ex, inferInstance, fun hsurj => ?_⟩
  let c : (Q : DiscreteQuotient X_ex) → Q := fun Q =>
    Classical.choose (exists_unique_unbounded_fiber Q).exists
  have hc_spec : ∀ Q : DiscreteQuotient X_ex, ∀ x₀ : X_ex, ∃ x ≥ x₀, Q.proj x = c Q :=
    fun Q => Classical.choose_spec (exists_unique_unbounded_fiber Q).exists
  have hcompat : ∀ (A B : DiscreteQuotient X_ex) (h : A ≤ B),
      DiscreteQuotient.ofLE h (c A) = c B := by
    intro A B h
    have hB : ∀ x₀ : X_ex, ∃ x ≥ x₀, B.proj x = DiscreteQuotient.ofLE h (c A) := by
      intro x₀
      obtain ⟨x, hx, hAx⟩ := hc_spec A x₀
      exact ⟨x, hx, by rw [← DiscreteQuotient.ofLE_proj h x, hAx]⟩
    exact (exists_unique_unbounded_fiber B).unique hB (hc_spec B)
  let a : ProDiscrete X_ex := ⟨c, hcompat⟩
  obtain ⟨q, hq⟩ := hsurj a
  induction q using Quotient.inductionOn with | h x =>
  obtain ⟨x', hxx', hx'⟩ := succX_spec x
  let Q := DiscreteQuotient.ofIsClopen (isClopen_Iic_X x)
  have hQeq : Q.proj x = c Q := congrFun (congrArg Subtype.val hq) Q
  obtain ⟨y, hyx', hyQ⟩ := hc_spec Q x'
  have hy_mem : y ∈ Set.Iic x := by
    have heq : Q.proj y = Q.proj x := hyQ.trans hQeq.symm
    have hrel := Quotient.eq''.mp heq
    exact (hrel.mpr (Set.mem_Iic.mpr le_rfl))
  exact absurd (lt_of_lt_of_le hxx' hyx') (not_lt_of_ge hy_mem)
