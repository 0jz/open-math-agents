import OMAStatements.S_mo_415983

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_415983.main := by
  classical
  intro n m V hm h1
  set P := Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)) with hP
  set E := extremePoints ℝ P with hE
  -- minimal separating coordinate sets have exactly `m` elements
  have sep_card : ∀ S : Finset (Fin n),
      (∀ v ∈ V, (∀ i ∈ S, v i = 0) → v = 0) →
      ∃ S' ⊆ S, S'.card = m ∧ ∀ v ∈ V, (∀ i ∈ S', v i = 0) → v = 0 := by
    intro S hS
    obtain ⟨S', hS'mem, hmin⟩ := Finset.exists_min_image
      (S.powerset.filter (fun T => ∀ v ∈ V, (∀ i ∈ T, v i = 0) → v = 0)) Finset.card
      ⟨S, by simp only [Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_refl _, hS⟩⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS'mem
    obtain ⟨hsub, hsep⟩ := hS'mem
    refine ⟨S', hsub, le_antisymm ?_ ?_, hsep⟩
    · have hw : ∀ i ∈ S', ∃ w ∈ V, (∀ j ∈ S'.erase i, w j = 0) ∧ w i ≠ 0 := by
        intro i hi
        by_contra hcon
        push Not at hcon
        have hsep' : ∀ v ∈ V, (∀ j ∈ S'.erase i, v j = 0) → v = 0 := by
          intro v hv hz
          have hvi := hcon v hv hz
          apply hsep v hv
          intro j hj
          by_cases hji : j = i
          · rw [hji]; exact hvi
          · exact hz j (Finset.mem_erase.2 ⟨hji, hj⟩)
        have := hmin (S'.erase i) (by
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨(Finset.erase_subset _ _).trans hsub, hsep'⟩)
        have := Finset.card_erase_lt_of_mem hi
        omega
      choose! w hwV hw0 hwi using hw
      have hli : LinearIndependent ℝ (fun i : S' => (⟨w i, hwV i i.2⟩ : V)) := by
        rw [linearIndependent_iff']
        intro s g hg i hi
        have := congrArg (fun u : V => (u : Fin n → ℝ) i) hg
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at this
        rw [Finset.sum_eq_single i] at this
        · exact (mul_eq_zero.1 this).resolve_right (hwi i i.2)
        · intro j _ hji
          rw [hw0 j j.2 i (Finset.mem_erase.2 ⟨fun h => hji (Subtype.ext h).symm, i.2⟩),
            mul_zero]
        · intro h; exact absurd hi h
      have := hli.fintype_card_le_finrank
      simpa [hm] using this
    · let π : V →ₗ[ℝ] (S' → ℝ) :=
        { toFun := fun v i => (v : Fin n → ℝ) i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      have hinj : Function.Injective π := by
        intro a b hab
        have : (a : Fin n → ℝ) - b = 0 := hsep _ (V.sub_mem a.2 b.2) (fun i hi => by
          have := congrFun hab ⟨i, hi⟩
          simp only [π, LinearMap.coe_mk, AddHom.coe_mk] at this
          simp [this])
        exact Subtype.ext (sub_eq_zero.1 this)
      have := LinearMap.finrank_le_finrank_of_injective hinj
      simpa [hm] using this
  -- extreme points: the boundary coordinates separate V
  have step1 : ∀ x ∈ E, ∀ v ∈ V,
      (∀ i ∈ Finset.univ.filter (fun i => x i = 0 ∨ x i = 1), v i = 0) → v = 0 := by
    intro x hx v hv hvA
    rw [hE, mem_extremePoints] at hx
    obtain ⟨hxP, hxext⟩ := hx
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, (0 ≤ x i + ε * v i ∧ x i + ε * v i ≤ 1) ∧
        (0 ≤ x i - ε * v i ∧ x i - ε * v i ≤ 1) := by
      rw [Filter.eventually_all]
      intro i
      have hx0 : 0 ≤ x i := hxP.1.1 i
      have hx1 : x i ≤ 1 := hxP.1.2 i
      by_cases hi : x i = 0 ∨ x i = 1
      · have : v i = 0 := hvA i (by simp [hi])
        filter_upwards with ε
        simp [this, hx0, hx1]
      · push Not at hi
        have h0 : 0 < x i := lt_of_le_of_ne hx0 (Ne.symm hi.1)
        have h1' : x i < 1 := lt_of_le_of_ne hx1 hi.2
        have hc1 : Tendsto (fun ε : ℝ => x i + ε * v i) (𝓝 0) (𝓝 (x i)) := by
          have hcont : Continuous (fun ε : ℝ => x i + ε * v i) := by fun_prop
          exact hcont.tendsto' 0 (x i) (by simp)
        have hc2 : Tendsto (fun ε : ℝ => x i - ε * v i) (𝓝 0) (𝓝 (x i)) := by
          have hcont : Continuous (fun ε : ℝ => x i - ε * v i) := by fun_prop
          exact hcont.tendsto' 0 (x i) (by simp)
        filter_upwards [hc1.eventually (Ioo_mem_nhds h0 h1'),
          hc2.eventually (Ioo_mem_nhds h0 h1')] with ε e1 e2
        exact ⟨⟨e1.1.le, e1.2.le⟩, ⟨e2.1.le, e2.2.le⟩⟩
    obtain ⟨ε, hε, hεpos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hp : x + ε • v ∈ P := ⟨⟨fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; exact (hε i).1.1,
      fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]; exact (hε i).1.2⟩,
      V.add_mem hxP.2 (V.smul_mem ε hv)⟩
    have hq : x - ε • v ∈ P := ⟨⟨fun i => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; exact (hε i).2.1,
      fun i => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]; exact (hε i).2.2⟩,
      V.sub_mem hxP.2 (V.smul_mem ε hv)⟩
    have hseg : x ∈ openSegment ℝ (x + ε • v) (x - ε • v) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring⟩
    have h := (hxext _ hp _ hq hseg).1
    have h' : ε • v = 0 := by
      have := congrArg (fun z => z - x) h
      simpa using this
    exact (smul_eq_zero.1 h').resolve_left (ne_of_gt hεpos)
  -- the finite index set of (S, T) codes
  let Q : Finset (Σ _ : Finset (Fin n), Finset (Fin n)) :=
    (Finset.univ.powersetCard m).sigma (fun S => (S.powerset.erase ∅).erase S)
  have hQcard : Q.card = n.choose m * (2 ^ m - 2) := by
    simp only [Q]
    rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => 2 ^ m - 2), Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have : S = ∅ := Finset.card_eq_zero.1 hS.2
      subst this
      simp
    · have hne : S ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.1 (Finset.card_pos.1 (hS.2 ▸ hpos))
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, Finset.mem_powerset_self S⟩),
        Finset.card_erase_of_mem (Finset.empty_mem_powerset S), Finset.card_powerset, hS.2,
        Nat.sub_sub]
  -- coding relation
  have hex : ∀ x, x ∈ E ∧ x ≠ 0 ∧ x ≠ 1 → ∃ ST : (Σ _ : Finset (Fin n), Finset (Fin n)),
      ST ∈ Q ∧ (∀ v ∈ V, (∀ i ∈ ST.1, v i = 0) → v = 0) ∧
        ∀ i ∈ ST.1, (x i = 0 ∨ x i = 1) ∧ (x i = 1 ↔ i ∈ ST.2) := by
    rintro x ⟨hx, hx0, hx1⟩
    have hxV : x ∈ V := by
      rw [hE] at hx; exact hx.1.2
    obtain ⟨S, hSA, hScard, hSsep⟩ := sep_card _ (step1 x hx)
    have hA : ∀ i ∈ S, x i = 0 ∨ x i = 1 := fun i hi => (Finset.mem_filter.1 (hSA hi)).2
    refine ⟨⟨S, S.filter (fun i => x i = 1)⟩, ?_, hSsep, fun i hi => ⟨hA i hi, by
      simp [hi]⟩⟩
    simp only [Q, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_erase,
      Finset.mem_powerset]
    refine ⟨⟨Finset.subset_univ _, hScard⟩, ?_, ?_, Finset.filter_subset _ _⟩
    · intro hT
      apply hx1
      have := hSsep (x - 1) (V.sub_mem hxV h1) (fun i hi => by
        have : i ∈ S.filter (fun i => x i = 1) := by rw [hT]; exact hi
        simp only [Finset.mem_filter] at this
        simp [this.2])
      exact sub_eq_zero.1 this
    · intro hT
      apply hx0
      apply hSsep x hxV
      intro i hi
      rcases hA i hi with h | h
      · exact h
      · have : i ∈ S.filter (fun i => x i = 1) := Finset.mem_filter.2 ⟨hi, h⟩
        rw [hT] at this
        simp at this
  classical
  let f : (Fin n → ℝ) → (Σ _ : Finset (Fin n), Finset (Fin n)) := fun x =>
    if h : x ∈ E ∧ x ≠ 0 ∧ x ≠ 1 then Classical.choose (hex x h) else ⟨∅, ∅⟩
  have hf : ∀ x (h : x ∈ E ∧ x ≠ 0 ∧ x ≠ 1), f x = Classical.choose (hex x h) := by
    intro x h; simp only [f, dif_pos h]
  have hmem : ∀ x, x ∈ E \ {0, 1} → x ∈ E ∧ x ≠ 0 ∧ x ≠ 1 := by
    intro x hx
    simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  have hmaps : MapsTo f (E \ {0, 1}) (Q : Set _) := by
    intro x hx
    have h := hmem x hx
    rw [hf x h]
    exact (Classical.choose_spec (hex x h)).1
  have hinj : InjOn f (E \ {0, 1}) := by
    intro x hx y hy hxy
    have hx' := hmem x hx
    have hy' := hmem y hy
    have sx := Classical.choose_spec (hex x hx')
    have sy := Classical.choose_spec (hex y hy')
    rw [← hf x hx'] at sx
    rw [← hf y hy', ← hxy] at sy
    have hxV : x ∈ V := by have := hx'.1; rw [hE] at this; exact this.1.2
    have hyV : y ∈ V := by have := hy'.1; rw [hE] at this; exact this.1.2
    have := sx.2.1 (x - y) (V.sub_mem hxV hyV) (fun i hi => by
      obtain ⟨ax, bx⟩ := sx.2.2 i hi
      obtain ⟨ay, by'⟩ := sy.2.2 i hi
      have : x i = y i := by
        by_cases hT : i ∈ (f x).2
        · rw [bx.2 hT, by'.2 hT]
        · have hx1 : x i ≠ 1 := fun h => hT (bx.1 h)
          have hy1 : y i ≠ 1 := fun h => hT (by'.1 h)
          rw [ax.resolve_right hx1, ay.resolve_right hy1]
      simp [this])
    exact sub_eq_zero.1 this
  have h01 : ({0, 1} : Set (Fin n → ℝ)).encard ≤ 2 := by
    refine (encard_insert_le _ _).trans ?_
    rw [encard_singleton]
    norm_num
  have hEQ : (E \ {0, 1}).encard ≤ Q.card := by
    refine (encard_le_encard_of_injOn hmaps hinj).trans ?_
    rw [encard_coe_eq_coe_finsetCard]
  calc E.encard ≤ ({0, 1} ∪ (E \ {0, 1})).encard := by
        apply encard_le_encard
        rw [union_sdiff_self]
        exact subset_union_right
    _ ≤ ({0, 1} : Set (Fin n → ℝ)).encard + (E \ {0, 1}).encard := encard_union_le _ _
    _ ≤ 2 + (Q.card : ℕ∞) := add_le_add h01 hEQ
    _ = ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by
        rw [hQcard]; norm_cast
