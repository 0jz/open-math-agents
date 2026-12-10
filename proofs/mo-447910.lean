import OMAStatements.S_mo_447910

namespace Sik

section BA
variable {γ : Type*} [BooleanAlgebra γ]

lemma ext_x {u v : γ} (x : γ) (h1 : u ⊓ x = v ⊓ x) (h2 : u ⊓ xᶜ = v ⊓ xᶜ) : u = v := by
  rw [← sup_inf_inf_compl (x := u) (y := x), ← sup_inf_inf_compl (x := v) (y := x), h1, h2]

lemma L1 (a b x : γ) : (a ⊓ x ⊔ b ⊓ xᶜ) ⊓ x = a ⊓ x := by
  rw [inf_sup_right, inf_assoc, inf_idem, inf_assoc, compl_inf_self, inf_bot_eq, sup_bot_eq]

lemma L2 (a b x : γ) : (a ⊓ x ⊔ b ⊓ xᶜ) ⊓ xᶜ = b ⊓ xᶜ := by
  rw [inf_sup_right, inf_assoc, inf_compl_self, inf_bot_eq, bot_sup_eq, inf_assoc, inf_idem]

lemma L3 (y x : γ) : yᶜ ⊓ x = (y ⊓ x)ᶜ ⊓ x := by
  rw [compl_inf, inf_sup_right, compl_inf_self, sup_bot_eq]

lemma I1 (a b a' b' x : γ) :
    (a ⊓ x ⊔ b ⊓ xᶜ) ⊓ (a' ⊓ x ⊔ b' ⊓ xᶜ) = (a ⊓ a') ⊓ x ⊔ (b ⊓ b') ⊓ xᶜ := by
  apply ext_x x
  · rw [L1, inf_inf_distrib_right, L1, L1, ← inf_inf_distrib_right]
  · rw [L2, inf_inf_distrib_right, L2, L2, ← inf_inf_distrib_right]

lemma I2 (a b x : γ) : (a ⊓ x ⊔ b ⊓ xᶜ)ᶜ = aᶜ ⊓ x ⊔ bᶜ ⊓ xᶜ := by
  apply ext_x x
  · rw [L1, L3, L1, ← L3]
  · rw [L2, L3, L2, ← L3]

lemma I3 (a x : γ) : a = a ⊓ x ⊔ a ⊓ xᶜ := (sup_inf_inf_compl (x := a) (y := x)).symm

lemma icb {a b : γ} : a ⊓ bᶜ = ⊥ ↔ a ≤ b := by rw [← disjoint_iff, disjoint_compl_right_iff]

lemma lcb {a b : γ} : a ≤ bᶜ ↔ a ⊓ b = ⊥ := le_compl_iff_disjoint_right.trans disjoint_iff

end BA

variable {α β : Type*} [BooleanAlgebra α] [BooleanAlgebra β]

structure Good (S : Set (α × β)) : Prop where
  bot : ((⊥ : α), (⊥ : β)) ∈ S
  inf : ∀ p ∈ S, ∀ q ∈ S, p ⊓ q ∈ S
  compl : ∀ p ∈ S, pᶜ ∈ S
  func : ∀ p ∈ S, p.1 = ⊥ → p.2 = ⊥

lemma Good.uniq {S : Set (α × β)} (hS : Good S) {a : α} {y y' : β}
    (h : (a, y) ∈ S) (h' : (a, y') ∈ S) : y = y' := by
  have k : ∀ y y' : β, (a, y) ∈ S → (a, y') ∈ S → y ≤ y' := by
    intro y y' h h'
    have := hS.func _ (hS.inf _ h _ (hS.compl _ h')) (by simp)
    simpa [icb] using this
  exact le_antisymm (k _ _ h h') (k _ _ h' h)

lemma Good.sup {S : Set (α × β)} (hS : Good S) {p q : α × β} (hp : p ∈ S) (hq : q ∈ S) :
    p ⊔ q ∈ S := by
  have := hS.compl _ (hS.inf _ (hS.compl _ hp) _ (hS.compl _ hq))
  simpa [compl_inf] using this

lemma Good.top {S : Set (α × β)} (hS : Good S) : ((⊤ : α), (⊤ : β)) ∈ S := by
  have := hS.compl _ hS.bot
  rwa [show ((⊥ : α), (⊥ : β))ᶜ = ((⊤ : α), (⊤ : β)) from Prod.ext (by simp [fst_compl]) (by simp [snd_compl])] at this

lemma chain_good (c : Set (Set (α × β))) (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    (hg : ∀ S ∈ c, Good S) : Good (⋃₀ c) := by
  obtain ⟨S0, hS0⟩ := hne
  refine ⟨⟨S0, hS0, (hg S0 hS0).bot⟩, ?_, ?_, ?_⟩
  · rintro p ⟨S, hS, hp⟩ q ⟨T, hT, hq⟩
    rcases hc.total hS hT with h | h
    · exact ⟨T, hT, (hg T hT).inf _ (h hp) _ hq⟩
    · exact ⟨S, hS, (hg S hS).inf _ hp _ (h hq)⟩
  · rintro p ⟨S, hS, hp⟩
    exact ⟨S, hS, (hg S hS).compl _ hp⟩
  · rintro p ⟨S, hS, hp⟩ h
    exact (hg S hS).func _ hp h

lemma ext_step (hlub : ∀ T : Set β, ∃ c, IsLUB T c) (S : Set (α × β)) (hS : Good S) (x : α) :
    ∃ S', Good S' ∧ S ⊆ S' ∧ ∃ y, (x, y) ∈ S' := by
  obtain ⟨c, hc⟩ := hlub {b | ∃ a, a ≤ x ∧ (a, b) ∈ S}
  let S' : Set (α × β) := {p | ∃ d1 e1 d2 e2, (d1, e1) ∈ S ∧ (d2, e2) ∈ S ∧
      p = (d1 ⊓ x ⊔ d2 ⊓ xᶜ, e1 ⊓ c ⊔ e2 ⊓ cᶜ)}
  refine ⟨S', ⟨?_, ?_, ?_, ?_⟩, ?_, c, ?_⟩
  · exact ⟨⊥, ⊥, ⊥, ⊥, hS.bot, hS.bot, by simp⟩
  · rintro p ⟨d1, e1, d2, e2, h1, h2, rfl⟩ q ⟨d1', e1', d2', e2', h1', h2', rfl⟩
    refine ⟨d1 ⊓ d1', e1 ⊓ e1', d2 ⊓ d2', e2 ⊓ e2', hS.inf _ h1 _ h1', hS.inf _ h2 _ h2', ?_⟩
    ext <;> simp [I1]
  · rintro p ⟨d1, e1, d2, e2, h1, h2, rfl⟩
    refine ⟨d1ᶜ, e1ᶜ, d2ᶜ, e2ᶜ, hS.compl _ h1, hS.compl _ h2, ?_⟩
    ext <;> simp only [fst_compl, snd_compl, I2]
  · rintro p ⟨d1, e1, d2, e2, h1, h2, rfl⟩ h0
    simp only [sup_eq_bot_iff] at h0 ⊢
    obtain ⟨h0a, h0b⟩ := h0
    constructor
    · -- e1 ⊓ c = ⊥
      have hub : c ≤ e1ᶜ := by
        apply hc.2
        rintro b ⟨a, hax, hab⟩
        have := hS.func _ (hS.inf _ hab _ h1) (by
          show a ⊓ d1 = ⊥
          apply le_bot_iff.mp
          calc a ⊓ d1 ≤ x ⊓ d1 := inf_le_inf_right _ hax
            _ = ⊥ := by rw [inf_comm]; exact h0a)
        simpa [← lcb] using this
      rw [inf_comm]; exact lcb.mp hub
    · have hle : d2 ≤ x := by
        rw [← icb]; exact h0b
      have : e2 ≤ c := hc.1 ⟨d2, hle, h2⟩
      rw [icb]; exact this
  · rintro ⟨d, e⟩ h
    exact ⟨d, e, d, e, h, h, by simp [← I3]⟩
  · refine ⟨⊤, ⊤, ⊥, ⊥, hS.top, hS.bot, by simp⟩

theorem sikorski (hlub : ∀ T : Set β, ∃ c, IsLUB T c) (S0 : Set (α × β)) (h0 : Good S0) :
    ∃ g : BoundedLatticeHom α β, ∀ p ∈ S0, g p.1 = p.2 := by
  classical
  obtain ⟨M, hM0, hMmax⟩ := zorn_subset_nonempty {S : Set (α × β) | Good S}
    (fun c hcS hc hne => ⟨⋃₀ c, chain_good c hc hne hcS, fun s hs => Set.subset_sUnion_of_mem hs⟩)
    S0 h0
  have hM : Good M := hMmax.prop
  have dom : ∀ x : α, ∃ y, (x, y) ∈ M := by
    intro x
    obtain ⟨S', hS', hsub, y, hy⟩ := ext_step hlub M hM x
    exact ⟨y, hMmax.eq_of_subset hS' hsub ▸ hy⟩
  choose g hg using dom
  have hgu : ∀ a y, (a, y) ∈ M → g a = y := fun a y h => hM.uniq (hg a) h
  refine ⟨{ toFun := g, map_sup' := ?_, map_inf' := ?_, map_top' := ?_, map_bot' := ?_ }, ?_⟩
  · intro a b; exact hgu _ _ (hM.sup (hg a) (hg b))
  · intro a b; exact hgu _ _ (hM.inf _ (hg a) _ (hg b))
  · exact hgu _ _ hM.top
  · exact hgu _ _ hM.bot
  · rintro ⟨a, b⟩ h; exact hgu _ _ (hM0 h)

end Sik

namespace G447
open MeasureTheory Filter Set OMA.S_mo_447910
noncomputable section

noncomputable instance gBA {γ : Type*} (l : Filter γ) : BooleanAlgebra (Germ l Prop) where
  __ := (inferInstance : DistribLattice (Germ l Prop))
  __ := (inferInstance : BoundedOrder (Germ l Prop))
  compl := Germ.map Not
  inf_compl_le_bot := by
    intro x
    refine Germ.inductionOn x fun f => ?_
    show ((fun y => f y ⊓ ¬ f y : γ → Prop) : Germ l Prop) ≤ ((fun _ => (⊥ : Prop) : γ → Prop) : Germ l Prop)
    exact Germ.coe_le.2 (Eventually.of_forall fun y hy => hy.2 hy.1)
  top_le_sup_compl := by
    intro x
    refine Germ.inductionOn x fun f => ?_
    show ((fun _ => (⊤ : Prop) : γ → Prop) : Germ l Prop) ≤ ((fun y => f y ⊔ ¬ f y : γ → Prop) : Germ l Prop)
    exact Germ.coe_le.2 (Eventually.of_forall fun y _ => Classical.em (f y))

abbrev GA := Germ (ae μ) Prop

def gm (s : Set ℝ) : GA := ((fun x => x ∈ s : ℝ → Prop) : GA)

lemma gm_le {s t : Set ℝ} : gm s ≤ gm t ↔ s ≤ᵐ[μ] t := Germ.coe_le
lemma gm_eq {s t : Set ℝ} : gm s = gm t ↔ s =ᵐ[μ] t := Germ.coe_eq
lemma gm_inf (s t : Set ℝ) : gm (s ∩ t) = gm s ⊓ gm t := rfl
lemma gm_sup (s t : Set ℝ) : gm (s ∪ t) = gm s ⊔ gm t := rfl
lemma gm_compl (s : Set ℝ) : gm sᶜ = (gm s)ᶜ := rfl
lemma gm_empty : gm ∅ = ⊥ := rfl
lemma gm_univ : gm univ = ⊤ := rfl
lemma gm_eq_bot {s : Set ℝ} : gm s = ⊥ ↔ μ s = 0 := by
  rw [← gm_empty, gm_eq, ae_eq_empty]

def MB : BooleanSubalgebra GA where
  carrier := {g | ∃ s, MeasurableSet s ∧ g = gm s}
  supClosed' := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩; exact ⟨s ∪ t, hs.union ht, rfl⟩
  infClosed' := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩; exact ⟨s ∩ t, hs.inter ht, rfl⟩
  compl_mem' := by
    rintro _ ⟨s, hs, rfl⟩; exact ⟨sᶜ, hs.compl, rfl⟩
  bot_mem' := ⟨∅, MeasurableSet.empty, rfl⟩

lemma mb_lub (T : Set MB) : ∃ c : MB, IsLUB T c := by
  classical
  let R : Set (Set ℝ) := {s | MeasurableSet s ∧ ∃ t ∈ T, (t : GA) = gm s}
  let F : Set ENNReal := {m | ∃ C ⊆ R, C.Countable ∧ m = μ (⋃₀ C)}
  have hFne : F.Nonempty := by
    refine ⟨μ (⋃₀ (∅ : Set (Set ℝ))), ?_⟩
    exact ⟨∅, empty_subset _, countable_empty, rfl⟩
  obtain ⟨u, -, hu, huF⟩ := exists_seq_tendsto_sSup hFne (OrderTop.bddAbove F)
  choose C hCR hCc hCu using huF
  let Cs := ⋃ n, C n
  have hCsR : Cs ⊆ R := iUnion_subset hCR
  have hCsc : Cs.Countable := countable_iUnion hCc
  have hmeas : MeasurableSet (⋃₀ Cs) := MeasurableSet.sUnion hCsc (fun s hs => (hCsR hs).1)
  have hmax : μ (⋃₀ Cs) = sSup F := by
    apply le_antisymm (le_sSup (by simp only [F, Set.mem_setOf_eq]; exact ⟨Cs, hCsR, hCsc, rfl⟩))
    apply le_of_tendsto' hu
    intro n; rw [hCu n]; exact measure_mono (sUnion_mono (subset_iUnion C n))
  refine ⟨⟨gm (⋃₀ Cs), ⋃₀ Cs, hmeas, rfl⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, hts⟩ := t.2
    have hsR : s ∈ R := ⟨hs, t, ht, hts⟩
    have h1 : μ (⋃₀ insert s Cs) ≤ μ (⋃₀ Cs) :=
      hmax ▸ le_sSup (by simp only [F, Set.mem_setOf_eq]; exact ⟨insert s Cs, insert_subset hsR hCsR, hCsc.insert s, rfl⟩)
    show (t : GA) ≤ gm (⋃₀ Cs)
    rw [hts, gm_le, ae_le_set]
    rw [sUnion_insert, ← sdiff_union_self, measure_union disjoint_sdiff_left hmeas] at h1
    have h2 : μ (s \ ⋃₀ Cs) + μ (⋃₀ Cs) ≤ 0 + μ (⋃₀ Cs) := by simpa using h1
    exact le_zero_iff.mp (ENNReal.le_of_add_le_add_right (measure_ne_top μ _) h2)
  · intro v hv
    obtain ⟨w, hw, hvw⟩ := v.2
    show gm (⋃₀ Cs) ≤ (v : GA)
    rw [hvw, gm_le, ae_le_set]
    apply measure_mono_null (t := ⋃ c ∈ Cs, c \ w)
    · intro x ⟨⟨c, hc, hxc⟩, hxw⟩
      exact mem_biUnion hc ⟨hxc, hxw⟩
    · refine (measure_biUnion_null_iff hCsc).2 fun c hc => ?_
      obtain ⟨-, t, ht, htc⟩ := hCsR hc
      have : (t : GA) ≤ (v : GA) := hv ht
      rw [htc, hvw, gm_le, ae_le_set] at this
      exact this

lemma exO : ∃ O : Set ℝ, IsOpen O ∧ Dense O ∧ volume O < 1 / 2 := by
  obtain ⟨U, hsub, hopen, hlt⟩ := Set.exists_isOpen_lt_of_lt (μ := volume) (range ((↑) : ℚ → ℝ)) (1 / 2)
    (by rw [(countable_range _).measure_zero volume]; norm_num)
  exact ⟨U, hopen, Rat.denseRange_cast.mono hsub, hlt⟩

def O : Set ℝ := Classical.choose exO
lemma O_open : IsOpen O := (Classical.choose_spec exO).1
lemma O_dense : Dense O := (Classical.choose_spec exO).2.1
lemma O_vol : volume O < 1 / 2 := (Classical.choose_spec exO).2.2
def E : Set ℝ := Oᶜ
lemma E_meas : MeasurableSet E := O_open.measurableSet.compl

lemma muE : μ E ≠ 0 := by
  intro h0
  rw [Measure.restrict_apply E_meas] at h0
  have h1 : volume (Icc (0:ℝ) 1) ≤ volume (E ∩ Icc 0 1) + volume O := by
    calc volume (Icc (0:ℝ) 1) ≤ volume (E ∩ Icc 0 1 ∪ O) := measure_mono (by
          intro x hx; by_cases hO : x ∈ O
          · exact Or.inr hO
          · exact Or.inl ⟨hO, hx⟩)
      _ ≤ _ := measure_union_le _ _
  rw [h0, zero_add, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h1
  exact absurd (lt_of_le_of_lt h1 O_vol) (not_lt.2 ENNReal.half_le_self)

lemma mu_Ioo : μ = volume.restrict (Ioo 0 1) := (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm

lemma key {U : Set ℝ} (hU : μ (frontier U) = 0) (h : μ (U ∩ O) = 0) : μ U = 0 := by
  by_contra hne
  have hint : μ (interior U) ≠ 0 := by
    intro h0
    apply hne
    apply measure_mono_null (t := interior U ∪ frontier U)
    · intro x hx; rw [← closure_eq_interior_union_frontier]; exact subset_closure hx
    · exact measure_union_null h0 hU
  have hW : (interior U ∩ Ioo 0 1).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    apply hint
    rw [mu_Ioo, Measure.restrict_apply isOpen_interior.measurableSet, he, measure_empty]
  have hWo : IsOpen (interior U ∩ Ioo 0 1) := isOpen_interior.inter isOpen_Ioo
  have hne2 := O_dense.inter_open_nonempty _ hWo hW
  have hpos := (hWo.inter O_open).measure_ne_zero volume hne2
  apply hpos
  apply le_zero_iff.mp
  calc volume (interior U ∩ Ioo 0 1 ∩ O) ≤ volume ((U ∩ O) ∩ Ioo 0 1) := measure_mono (by
        rintro x ⟨⟨hx1, hx2⟩, hx3⟩; exact ⟨⟨interior_subset hx1, hx3⟩, hx2⟩)
    _ ≤ (volume.restrict (Ioo 0 1)) (U ∩ O) := Measure.le_restrict_apply _ _
    _ = 0 := by rw [← mu_Ioo]; exact h

lemma gm_interior {U : Set ℝ} (hU : μ (frontier U) = 0) : gm U = gm (interior U) := by
  rw [gm_eq, ae_eq_set]
  constructor
  · apply measure_mono_null _ hU
    intro x ⟨hx, hx'⟩; exact ⟨subset_closure hx, hx'⟩
  · rw [sdiff_eq_empty.2 interior_subset, measure_empty]

def mbOf (U : Set ℝ) (hU : μ (frontier U) = 0) : MB :=
  ⟨gm U, interior U, isOpen_interior.measurableSet, gm_interior hU⟩

def S0 : Set (GA × MB) :=
  {p | ∃ U V : Set ℝ, ∃ hU : μ (frontier U) = 0, (V = ∅ ∨ V = univ) ∧
    p = (gm (U ∩ O ∪ V ∩ E), mbOf U hU)}

lemma S0_good : Sik.Good S0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨∅, ∅, by simp, Or.inl rfl, ?_⟩
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show ⊥ = gm (∅ ∩ O ∪ ∅ ∩ E); simp [gm_empty]
    · rfl
  · rintro p ⟨U, V, hU, hV, rfl⟩ q ⟨U', V', hU', hV', rfl⟩
    have hUU : μ (frontier (U ∩ U')) = 0 := by
      apply measure_mono_null (frontier_inter_subset U U')
      apply measure_union_null
      · exact measure_mono_null inter_subset_left hU
      · exact measure_mono_null inter_subset_right hU'
    refine ⟨U ∩ U', V ∩ V', hUU, ?_, ?_⟩
    · rcases hV with rfl | rfl <;> rcases hV' with rfl | rfl <;> simp
    · refine Prod.ext ?_ (Subtype.ext rfl)
      show gm (U ∩ O ∪ V ∩ E) ⊓ gm (U' ∩ O ∪ V' ∩ E) = gm (U ∩ U' ∩ O ∪ V ∩ V' ∩ E)
      rw [← gm_inf]; congr 1
      ext x; simp only [E, mem_inter_iff, mem_union, mem_compl_iff]; tauto
  · rintro p ⟨U, V, hU, hV, rfl⟩
    refine ⟨Uᶜ, Vᶜ, by rwa [frontier_compl], ?_, ?_⟩
    · rcases hV with rfl | rfl <;> simp
    · refine Prod.ext ?_ (Subtype.ext rfl)
      show (gm (U ∩ O ∪ V ∩ E))ᶜ = gm (Uᶜ ∩ O ∪ Vᶜ ∩ E)
      rw [← gm_compl]; congr 1
      ext x; simp only [E, mem_inter_iff, mem_union, mem_compl_iff]; tauto
  · rintro p ⟨U, V, hU, hV, rfl⟩ h0
    have h1 : μ (U ∩ O ∪ V ∩ E) = 0 := gm_eq_bot.1 h0
    have h2 : μ U = 0 := key hU (measure_mono_null subset_union_left h1)
    exact Subtype.ext (gm_eq_bot.2 h2)

lemma hh_exists : ∃ g : BoundedLatticeHom GA MB, ∀ p ∈ S0, g p.1 = p.2 :=
  Sik.sikorski mb_lub S0 S0_good

noncomputable def hh : BoundedLatticeHom GA MB := Classical.choose hh_exists
lemma hh_S0 : ∀ p ∈ S0, hh p.1 = p.2 := Classical.choose_spec hh_exists

def Hs (A : Set ℝ) : Set ℝ := Classical.choose (hh (gm A)).2
lemma Hs_meas (A : Set ℝ) : MeasurableSet (Hs A) := (Classical.choose_spec (hh (gm A)).2).1
lemma Hs_spec (A : Set ℝ) : ((hh (gm A) : MB) : GA) = gm (Hs A) :=
  (Classical.choose_spec (hh (gm A)).2).2

lemma Hs_mono {A B : Set ℝ} (hAB : A ≤ᵐ[μ] B) : Hs A ≤ᵐ[μ] Hs B := by
  rw [← gm_le, ← Hs_spec, ← Hs_spec]
  exact OrderHomClass.mono hh (gm_le.2 hAB)

lemma Hs_inter (A B : Set ℝ) : (Hs (A ∩ B) : Set ℝ) =ᵐ[μ] (Hs A ∩ Hs B : Set ℝ) := by
  rw [← gm_eq, gm_inf, ← Hs_spec, ← Hs_spec, ← Hs_spec, gm_inf, InfHomClass.map_inf]; rfl

lemma Hs_union (A B : Set ℝ) : (Hs (A ∪ B) : Set ℝ) =ᵐ[μ] (Hs A ∪ Hs B : Set ℝ) := by
  rw [← gm_eq, gm_sup, ← Hs_spec, ← Hs_spec, ← Hs_spec, gm_sup, SupHomClass.map_sup]; rfl

lemma Hs_compl (A : Set ℝ) : (Hs Aᶜ : Set ℝ) =ᵐ[μ] ((Hs A)ᶜ : Set ℝ) := by
  rw [← gm_eq, gm_compl, ← Hs_spec, ← Hs_spec, gm_compl, map_compl']; rfl

lemma Hs_null {A : Set ℝ} (hA : μ A = 0) : μ (Hs A) = 0 := by
  rw [← gm_eq_bot, ← Hs_spec, gm_eq_bot.2 hA, BotHomClass.map_bot]; rfl

lemma Hs_full {A : Set ℝ} (hA : μ Aᶜ = 0) : μ ((Hs A)ᶜ : Set ℝ) = 0 := by
  rw [← measure_congr (Hs_compl A)]; exact Hs_null hA

lemma Hs_E : μ (Hs E) = 0 := by
  have := hh_S0 (gm (∅ ∩ O ∪ univ ∩ E), mbOf ∅ (by simp)) ⟨∅, univ, by simp, Or.inr rfl, rfl⟩
  have e : ∅ ∩ O ∪ univ ∩ E = E := by simp
  rw [e] at this
  rw [← gm_eq_bot, ← Hs_spec]
  simp only at this
  rw [this]; rfl

lemma frontier_Ioo_null (p q : ℝ) : μ (frontier (Ioo p q)) = 0 := by
  apply measure_mono_null (t := {p, q})
  · intro x hx
    rw [frontier, isOpen_Ioo.interior_eq] at hx
    have h1 : x ∈ Icc p q := closure_minimal Ioo_subset_Icc_self isClosed_Icc hx.1
    have h2 := hx.2
    simp only [mem_Ioo, not_and_or, not_lt] at h2
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases h2 with h | h
    · left; exact le_antisymm h h1.1
    · right; exact le_antisymm h1.2 h
  · exact (Set.toFinite _).measure_zero μ

lemma Hs_Ioo (p q : ℝ) : (Hs (Ioo p q ∩ O)ᶜ : Set ℝ) =ᵐ[μ] ((Ioo p q)ᶜ : Set ℝ) := by
  have hU : μ (frontier (Ioo p q)ᶜ) = 0 := by rw [frontier_compl]; exact frontier_Ioo_null p q
  have := hh_S0 (gm ((Ioo p q)ᶜ ∩ O ∪ univ ∩ E), mbOf _ hU) ⟨_, univ, hU, Or.inr rfl, rfl⟩
  have e : (Ioo p q)ᶜ ∩ O ∪ univ ∩ E = (Ioo p q ∩ O)ᶜ := by
    ext x; simp only [E, mem_inter_iff, mem_union, mem_compl_iff, mem_univ, true_and]; tauto
  rw [e] at this
  rw [← gm_eq, ← Hs_spec]
  simp only at this
  rw [this]; rfl

lemma Rprop (A V : Set ℝ) (hV : IsOpen V) (hAV : μ (A ∩ V) = 0) : μ (Hs A ∩ V) = 0 := by
  apply measure_mono_null (t := ⋃ pq : ℚ × ℚ, ⋃ (_ : Ioo (pq.1 : ℝ) pq.2 ⊆ V), Hs A ∩ Ioo (pq.1 : ℝ) pq.2)
  · rintro x ⟨hxA, hxV⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x hxV
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    refine mem_iUnion.2 ⟨(p, q), mem_iUnion.2 ⟨?_, hxA, hp2, hq1⟩⟩
    intro y ⟨hy1, hy2⟩
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> push_cast at * <;> linarith
  · refine measure_iUnion_null fun pq => measure_iUnion_null fun hsub => ?_
    have h1 : A ≤ᵐ[μ] ((Ioo (pq.1 : ℝ) pq.2 ∩ O)ᶜ : Set ℝ) := by
      rw [ae_le_set, sdiff_compl]
      refine measure_mono_null ?_ hAV
      rintro x ⟨hx, hx2, -⟩
      exact ⟨hx, hsub hx2⟩
    have h2 := (Hs_mono h1).trans (Hs_Ioo _ _).le
    rw [ae_le_set, sdiff_compl] at h2
    exact h2

end
end G447

namespace G447
open MeasureTheory Filter Set OMA.S_mo_447910
noncomputable section

def clampK (K q : ℝ) : ℝ := max (min q K) (-K)

open scoped Classical in
def term (a : ℝ → ℝ) (K : ℝ) (x : ℝ) (q : ℚ) : ℝ :=
  if x ∈ Hs {y | (q : ℝ) < a y} then clampK K q else -K

def piR (a : ℝ → ℝ) (K : ℝ) (x : ℝ) : ℝ := ⨆ q : ℚ, term a K x q

lemma piR_meas (a : ℝ → ℝ) (K : ℝ) : Measurable (piR a K) := by
  apply Measurable.iSup
  intro q
  show Measurable fun x => term a K x q
  unfold term
  exact Measurable.ite (Hs_meas _) measurable_const measurable_const

lemma term_le (a : ℝ → ℝ) {K : ℝ} (x : ℝ) (q : ℚ) (hK : 0 ≤ K) : term a K x q ≤ K := by
  unfold term clampK
  split_ifs
  · exact max_le (min_le_right _ _) (by linarith)
  · linarith

lemma term_ge (a : ℝ → ℝ) (K : ℝ) (x : ℝ) (q : ℚ) : -K ≤ term a K x q := by
  unfold term clampK
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma bdd (a : ℝ → ℝ) {K : ℝ} (x : ℝ) (hK : 0 ≤ K) : BddAbove (range (term a K x)) :=
  ⟨K, by rintro _ ⟨q, rfl⟩; exact term_le a x q hK⟩

lemma abs_piR_le (a : ℝ → ℝ) {K : ℝ} (x : ℝ) (hK : 0 ≤ K) : |piR a K x| ≤ K := by
  rw [abs_le]
  constructor
  · exact (term_ge a K x 0).trans (le_ciSup (bdd a x hK) 0)
  · exact ciSup_le fun q => term_le a x q hK

lemma box {a : ℝ → ℝ} {K : ℝ} (ha : ∀ᵐ y ∂μ, |a y| ≤ K) (α β : ℝ) :
    ∀ᵐ x ∂μ, x ∈ Hs {y | a y ∈ Icc α β} → piR a K x ∈ Icc α β := by
  by_cases h0 : μ {y | a y ∈ Icc α β} = 0
  · have := Hs_null h0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx h
    exact absurd h hx
  obtain ⟨y, hy1, hy2⟩ : ∃ y, a y ∈ Icc α β ∧ |a y| ≤ K := by
    by_contra hc
    push_neg at hc
    apply h0
    apply measure_mono_null _ (ae_iff.1 ha)
    intro y hy
    simp only [mem_setOf_eq, not_le]
    exact hc y hy
  have hK : 0 ≤ K := (abs_nonneg _).trans hy2
  have hαK : α ≤ K := hy1.1.trans ((le_abs_self _).trans hy2)
  have hβK : -K ≤ β := (abs_le.1 hy2).1.trans hy1.2
  have h1 : ∀ᵐ x ∂μ, ∀ q : ℚ, (q:ℝ) < α → x ∈ Hs {y | a y ∈ Icc α β} →
      x ∈ Hs {y | (q:ℝ) < a y} := by
    rw [ae_all_iff]; intro q
    by_cases hq : (q:ℝ) < α
    · have := Hs_mono (A := {y | a y ∈ Icc α β}) (B := {y | (q:ℝ) < a y})
        (Eventually.of_forall fun y hy => lt_of_lt_of_le hq hy.1)
      filter_upwards [this] with x hx _ hx2
      exact hx hx2
    · exact Eventually.of_forall fun x h => absurd h hq
  have h2 : ∀ᵐ x ∂μ, ∀ q : ℚ, β < (q:ℝ) →
      ¬ (x ∈ Hs {y | a y ∈ Icc α β} ∧ x ∈ Hs {y | (q:ℝ) < a y}) := by
    rw [ae_all_iff]; intro q
    by_cases hq : β < (q:ℝ)
    · have e : {y | a y ∈ Icc α β} ∩ {y | (q:ℝ) < a y} = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_setOf_eq, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith [h1.2]
      have hn := Hs_null (A := {y | a y ∈ Icc α β} ∩ {y | (q:ℝ) < a y}) (by rw [e]; simp)
      have hn2 : μ (Hs {y | a y ∈ Icc α β} ∩ Hs {y | (q:ℝ) < a y} : Set ℝ) = 0 := by
        rw [← measure_congr (Hs_inter _ _)]; exact hn
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn2] with x hx _ hx2
      exact hx hx2
    · exact Eventually.of_forall fun x h => absurd h hq
  filter_upwards [h1, h2] with x hx1 hx2 hx
  constructor
  · apply le_of_forall_rat_lt_imp_le
    intro q hq
    have hmem := hx1 q hq hx
    calc (q:ℝ) ≤ clampK K q := by
          unfold clampK; exact le_max_of_le_left (le_min le_rfl (by linarith))
      _ = term a K x q := by unfold term; rw [if_pos hmem]
      _ ≤ piR a K x := le_ciSup (bdd a x hK) q
  · apply ciSup_le
    intro q
    show term a K x q ≤ β
    unfold term
    split_ifs with hmem
    · have : (q:ℝ) ≤ β := by
        by_contra hc; push_neg at hc; exact hx2 q hc ⟨hx, hmem⟩
      unfold clampK; exact max_le ((min_le_left _ _).trans this) hβK
    · exact hβK

lemma Hs_biUnion {ι : Type*} (s : Finset ι) (A : ι → Set ℝ) :
    (Hs (⋃ i ∈ s, A i) : Set ℝ) =ᵐ[μ] (⋃ i ∈ s, Hs (A i) : Set ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact ae_eq_empty.2 (Hs_null measure_empty)
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
    exact (Hs_union _ _).trans (EventuallyEq.rfl.union ih)

lemma Hs_full_ae {A : Set ℝ} (hA : ∀ᵐ y ∂μ, y ∈ A) : ∀ᵐ x ∂μ, x ∈ Hs A := by
  have : μ Aᶜ = 0 := by rw [ae_iff] at hA; exact hA
  have h2 := Hs_full this
  rw [measure_eq_zero_iff_ae_notMem] at h2
  filter_upwards [h2] with x hx
  simpa using hx

def Ik (n : ℕ) (k : ℤ) : Set ℝ := Icc ((k:ℝ) / (n+1)) (((k:ℝ) + 1) / (n+1))

lemma mem_Ik_floor (n : ℕ) (t : ℝ) : t ∈ Ik n ⌊t * (n+1)⌋ := by
  have hn : (0:ℝ) < n + 1 := by positivity
  constructor
  · rw [div_le_iff₀ hn]; exact Int.floor_le _
  · rw [le_div_iff₀ hn]; exact (Int.lt_floor_add_one _).le

lemma Ik_close {n : ℕ} {k : ℤ} {t : ℝ} (ht : t ∈ Ik n k) :
    |t - (k:ℝ) / (n+1)| ≤ 1 / (n+1) := by
  have hn : (0:ℝ) < n + 1 := by positivity
  obtain ⟨h1, h2⟩ := ht
  have : 0 < 1/((n:ℝ)+1) := by positivity
  rw [abs_le]; constructor
  · linarith
  · have : ((k:ℝ) + 1) / (n+1) = (k:ℝ) / (n+1) + 1 / (n+1) := by ring
    linarith

lemma floor_range {n : ℕ} {t K : ℝ} (hK : |t| ≤ K) :
    ⌊t * (n+1)⌋ ∈ Finset.Icc (-⌈(K + 1) * (n+1)⌉) ⌈(K + 1) * (n+1)⌉ := by
  have hn : (0:ℝ) < n + 1 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 hK
  rw [Finset.mem_Icc]
  have hc := Int.le_ceil ((K + 1) * (n+1))
  constructor
  · rw [Int.le_floor]; push_cast; nlinarith
  · have h3 : ((⌊t * (n+1)⌋ : ℤ) : ℝ) ≤ ((⌈(K + 1) * (n+1)⌉ : ℤ) : ℝ) :=
      (Int.floor_le _).trans (by nlinarith)
    exact_mod_cast h3

lemma delta_le_one (n : ℕ) : 1 / ((n:ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]

lemma close_bound {t s K δ : ℝ} (h1 : |t| ≤ K) (h2 : |t - s| ≤ δ) (hδ : δ ≤ 1) : |s| ≤ K + 2 := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

def Jk (F : ℝ → ℝ → ℝ) (L : ℝ) (n : ℕ) (kl : ℤ × ℤ) : Set ℝ :=
  Icc (F ((kl.1:ℝ)/(n+1)) ((kl.2:ℝ)/(n+1)) - 2 * L * (1/(n+1)))
      (F ((kl.1:ℝ)/(n+1)) ((kl.2:ℝ)/(n+1)) + 2 * L * (1/(n+1)))

lemma lemP {a b c : ℝ → ℝ} {Ka Kb Kc : ℝ} (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb)
    (ha : ∀ᵐ y ∂μ, |a y| ≤ Ka) (hb : ∀ᵐ y ∂μ, |b y| ≤ Kb) (hcK : ∀ᵐ y ∂μ, |c y| ≤ Kc)
    (F : ℝ → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ x y x' y', |x| ≤ Ka + 2 → |y| ≤ Kb + 2 → |x'| ≤ Ka + 2 → |y'| ≤ Kb + 2 →
       |F x y - F x' y'| ≤ L * (|x - x'| + |y - y'|))
    (hc : ∀ᵐ y ∂μ, c y = F (a y) (b y)) :
    ∀ᵐ x ∂μ, piR c Kc x = F (piR a Ka x) (piR b Kb x) := by
  classical
  let A : ℕ → ℤ × ℤ → Set ℝ := fun n kl => {y | a y ∈ Ik n kl.1} ∩ {y | b y ∈ Ik n kl.2}
  let S : ℕ → Finset (ℤ × ℤ) := fun n =>
    Finset.Icc (-⌈(Ka + Kb + 1) * (n+1)⌉) ⌈(Ka + Kb + 1) * (n+1)⌉ ×ˢ
      Finset.Icc (-⌈(Ka + Kb + 1) * (n+1)⌉) ⌈(Ka + Kb + 1) * (n+1)⌉
  have hcov : ∀ᵐ x ∂μ, ∀ n : ℕ, ∃ kl ∈ S n, x ∈ Hs (A n kl) := by
    rw [ae_all_iff]; intro n
    have h1 : ∀ᵐ y ∂μ, y ∈ ⋃ kl ∈ S n, A n kl := by
      filter_upwards [ha, hb] with y hya hyb
      refine mem_iUnion₂.2 ⟨(⌊a y * (n+1)⌋, ⌊b y * (n+1)⌋), ?_, mem_Ik_floor n _, mem_Ik_floor n _⟩
      rw [Finset.mem_product]
      exact ⟨floor_range (K := Ka + Kb) (by linarith), floor_range (K := Ka + Kb) (by linarith)⟩
    have h2 := Hs_full_ae h1
    filter_upwards [h2, Hs_biUnion (S n) (A n)] with x hx hx2
    have hx3 : x ∈ ⋃ kl ∈ S n, Hs (A n kl) := cast hx2 hx
    obtain ⟨kl, hkl, hx'⟩ := mem_iUnion₂.1 hx3
    exact ⟨kl, hkl, hx'⟩
  have hsub : ∀ᵐ x ∂μ, ∀ n : ℕ, ∀ kl : ℤ × ℤ, x ∈ Hs (A n kl) →
      x ∈ Hs {y | a y ∈ Ik n kl.1} ∧ x ∈ Hs {y | b y ∈ Ik n kl.2} ∧
        x ∈ Hs {y | c y ∈ Jk F L n kl} := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro kl
    have e1 := Hs_mono (A := A n kl) (B := {y | a y ∈ Ik n kl.1})
      (Eventually.of_forall fun y hy => hy.1)
    have e2 := Hs_mono (A := A n kl) (B := {y | b y ∈ Ik n kl.2})
      (Eventually.of_forall fun y hy => hy.2)
    have e3 := Hs_mono (A := A n kl) (B := {y | c y ∈ Jk F L n kl}) (by
      filter_upwards [ha, hb, hc] with y hya hyb hyc hy
      obtain ⟨hy1, hy2⟩ := hy
      have d1 := Ik_close hy1
      have d2 := Ik_close hy2
      have hδ := delta_le_one n
      have hk := close_bound hya d1 hδ
      have hl := close_bound hyb d2 hδ
      have := hF (a y) (b y) _ _ (by linarith) (by linarith) hk hl
      have m1 : L * (|a y - ↑kl.1 / (↑n + 1)| + |b y - ↑kl.2 / (↑n + 1)|) ≤
          L * (2 * (1 / ((n:ℝ) + 1))) := mul_le_mul_of_nonneg_left (by linarith) hL
      obtain ⟨f1, f2⟩ := abs_le.1 this
      show c y ∈ Jk F L n kl
      rw [hyc]
      constructor <;> linarith)
    filter_upwards [e1, e2, e3] with x h1 h2 h3 hx
    exact ⟨h1 hx, h2 hx, h3 hx⟩
  have hba : ∀ᵐ x ∂μ, ∀ n : ℕ, ∀ k : ℤ, x ∈ Hs {y | a y ∈ Ik n k} → piR a Ka x ∈ Ik n k := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k; exact box ha _ _
  have hbb : ∀ᵐ x ∂μ, ∀ n : ℕ, ∀ k : ℤ, x ∈ Hs {y | b y ∈ Ik n k} → piR b Kb x ∈ Ik n k := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k; exact box hb _ _
  have hbc : ∀ᵐ x ∂μ, ∀ n : ℕ, ∀ kl : ℤ × ℤ, x ∈ Hs {y | c y ∈ Jk F L n kl} →
      piR c Kc x ∈ Jk F L n kl := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro kl; exact box hcK _ _
  filter_upwards [hcov, hsub, hba, hbb, hbc] with x hcov hsub hba hbb hbc
  have hbound : ∀ n : ℕ, |piR c Kc x - F (piR a Ka x) (piR b Kb x)| ≤ 4 * L * (1 / ((n:ℝ)+1)) := by
    intro n
    obtain ⟨kl, -, hx⟩ := hcov n
    obtain ⟨h1, h2, h3⟩ := hsub n kl hx
    have pa := hba n kl.1 h1
    have pb := hbb n kl.2 h2
    have pc := hbc n kl h3
    have d1 := Ik_close pa
    have d2 := Ik_close pb
    have hδ := delta_le_one n
    have qa := abs_piR_le a x hKa
    have qb := abs_piR_le b x hKb
    have hk := close_bound qa d1 hδ
    have hl := close_bound qb d2 hδ
    have := hF (piR a Ka x) (piR b Kb x) _ _ (by linarith) (by linarith) hk hl
    have m1 : L * (|piR a Ka x - ↑kl.1 / (↑n + 1)| + |piR b Kb x - ↑kl.2 / (↑n + 1)|) ≤
        L * (2 * (1 / ((n:ℝ) + 1))) := mul_le_mul_of_nonneg_left (by linarith) hL
    obtain ⟨f1, f2⟩ := abs_le.1 this
    obtain ⟨p1, p2⟩ := pc
    exact abs_le.2 ⟨by linarith, by linarith⟩
  by_contra hne
  have hpos : 0 < |piR c Kc x - F (piR a Ka x) (piR b Kb x)| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * L / |piR c Kc x - F (piR a Ka x) (piR b Kb x)|)
  have h4 := hbound n
  rw [div_lt_iff₀ hpos] at hn
  have h5 : 4 * L * (1 / ((n:ℝ)+1)) < |piR c Kc x - F (piR a Ka x) (piR b Kb x)| := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

lemma lemCont {a ψ : ℝ → ℝ} {K : ℝ} (ha : ∀ᵐ y ∂μ, |a y| ≤ K) (hψ : Continuous ψ)
    (haψ : a =ᵐ[μ] ψ) : piR a K =ᵐ[μ] ψ := by
  have hin : ∀ᵐ x ∂μ, ∀ αβ : ℚ × ℚ, ψ x ∈ Ioo (αβ.1 : ℝ) αβ.2 →
      x ∈ Hs {y | a y ∈ Icc (αβ.1 : ℝ) αβ.2} := by
    rw [ae_all_iff]; intro αβ
    have hV : IsOpen (ψ ⁻¹' Ioo (αβ.1 : ℝ) αβ.2) := hψ.isOpen_preimage _ isOpen_Ioo
    have hAV : μ ({y | a y ∈ Icc (αβ.1 : ℝ) αβ.2}ᶜ ∩ ψ ⁻¹' Ioo (αβ.1 : ℝ) αβ.2) = 0 := by
      apply measure_mono_null _ (ae_iff.1 haψ)
      intro y ⟨hy1, hy2⟩ hy3
      exact hy1 (show a y ∈ Icc (αβ.1 : ℝ) αβ.2 by rw [hy3]; exact Ioo_subset_Icc_self hy2)
    have h1 := Rprop _ _ hV hAV
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, Hs_compl {y | a y ∈ Icc (αβ.1 : ℝ) αβ.2}]
      with x hx hcx hψx
    by_contra hnot
    have : x ∈ Hs {y | a y ∈ Icc (αβ.1 : ℝ) αβ.2}ᶜ := cast hcx.symm hnot
    exact hx ⟨this, hψx⟩
  have hbx : ∀ᵐ x ∂μ, ∀ αβ : ℚ × ℚ, x ∈ Hs {y | a y ∈ Icc (αβ.1 : ℝ) αβ.2} →
      piR a K x ∈ Icc (αβ.1 : ℝ) αβ.2 := by
    rw [ae_all_iff]; intro αβ; exact box ha _ _
  filter_upwards [hin, hbx] with x hin hbx
  have key : ∀ α β : ℚ, (α:ℝ) < ψ x → ψ x < β → piR a K x ∈ Icc (α:ℝ) β :=
    fun α β h1 h2 => hbx (α, β) (hin (α, β) ⟨h1, h2⟩)
  obtain ⟨α0, hα0⟩ := exists_rat_lt (ψ x)
  obtain ⟨β0, hβ0⟩ := exists_rat_gt (ψ x)
  apply le_antisymm
  · apply le_of_forall_lt_rat_imp_le
    intro q hq
    exact (key α0 q hα0 hq).2
  · apply le_of_forall_rat_lt_imp_le
    intro q hq
    exact (key q β0 hq hβ0).1

lemma lemZ {a : ℝ → ℝ} {K : ℝ} (ha : ∀ᵐ y ∂μ, |a y| ≤ K) (h : ∀ᵐ y ∂μ, y ∉ E → a y = 0) :
    piR a K =ᵐ[μ] 0 := by
  have h1 : ({y | a y ∈ Icc (0:ℝ) 0}ᶜ : Set ℝ) ≤ᵐ[μ] E := by
    filter_upwards [h] with y hy hy2
    by_contra hyE
    exact hy2 (by simp [hy hyE])
  have h2 : μ (Hs {y | a y ∈ Icc (0:ℝ) 0}ᶜ) = 0 := by
    have := Hs_mono h1
    rw [ae_le_set] at this
    exact measure_mono_null_ae (by
      rw [ae_le_set]; exact this) Hs_E
  have h3 : μ ((Hs {y | a y ∈ Icc (0:ℝ) 0})ᶜ : Set ℝ) = 0 := by
    rw [← measure_congr (Hs_compl _)]; exact h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3, box ha 0 0] with x hx hb
  have : x ∈ Hs {y | a y ∈ Icc (0:ℝ) 0} := by simpa using hx
  have := hb this
  simp only [mem_Icc] at this
  show piR a K x = 0
  linarith [this.1, this.2]

end
end G447

namespace G447
open MeasureTheory Filter Set OMA.S_mo_447910 Complex
noncomputable section

abbrev LL := Lp ℂ ⊤ μ

lemma ae_bound (f : LL) : ∀ᵐ y ∂μ, ‖(f : ℝ → ℂ) y‖ ≤ ‖f‖ := by
  have hfin : eLpNorm (f : ℝ → ℂ) ⊤ μ ≠ ⊤ := Lp.eLpNorm_ne_top f
  filter_upwards [ae_le_eLpNormEssSup (f := (f : ℝ → ℂ)) (μ := μ)] with y hy
  have h2 : ‖(f : ℝ → ℂ) y‖ₑ ≤ eLpNorm (f : ℝ → ℂ) ⊤ μ := by rwa [eLpNorm_exponent_top]
  calc ‖(f : ℝ → ℂ) y‖ = ‖(f : ℝ → ℂ) y‖ₑ.toReal := (toReal_enorm _).symm
    _ ≤ (eLpNorm (f : ℝ → ℂ) ⊤ μ).toReal := ENNReal.toReal_mono hfin h2
    _ = ‖f‖ := (Lp.norm_def f).symm

lemma hre (f : LL) : ∀ᵐ y ∂μ, |((f : ℝ → ℂ) y).re| ≤ ‖f‖ := by
  filter_upwards [ae_bound f] with y hy; exact (abs_re_le_norm _).trans hy

lemma him (f : LL) : ∀ᵐ y ∂μ, |((f : ℝ → ℂ) y).im| ≤ ‖f‖ := by
  filter_upwards [ae_bound f] with y hy; exact (abs_im_le_norm _).trans hy

def pi0 (f : LL) (x : ℝ) : ℂ :=
  (piR (fun y => ((f : ℝ → ℂ) y).re) ‖f‖ x : ℂ) + (piR (fun y => ((f : ℝ → ℂ) y).im) ‖f‖ x : ℂ) * I

lemma pi0_memLp (f : LL) : MemLp (pi0 f) ⊤ μ := by
  refine memLp_top_of_bound ?_ (2 * ‖f‖) (Eventually.of_forall fun x => ?_)
  · exact ((Complex.measurable_ofReal.comp (piR_meas _ _)).add
      ((Complex.measurable_ofReal.comp (piR_meas _ _)).mul_const I)).aestronglyMeasurable
  · unfold pi0
    have h1 := abs_piR_le (fun y => ((f : ℝ → ℂ) y).re) x (norm_nonneg f)
    have h2 := abs_piR_le (fun y => ((f : ℝ → ℂ) y).im) x (norm_nonneg f)
    calc _ ≤ ‖(piR (fun y => ((f : ℝ → ℂ) y).re) ‖f‖ x : ℂ)‖ +
          ‖(piR (fun y => ((f : ℝ → ℂ) y).im) ‖f‖ x : ℂ) * I‖ := norm_add_le _ _
      _ = |piR (fun y => ((f : ℝ → ℂ) y).re) ‖f‖ x| + |piR (fun y => ((f : ℝ → ℂ) y).im) ‖f‖ x| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * ‖f‖ := by linarith

def piL (f : LL) : LL := (pi0_memLp f).toLp (pi0 f)

lemma piL_ae (f : LL) : (piL f : ℝ → ℂ) =ᵐ[μ] pi0 f := MemLp.coeFn_toLp _

lemma lipLin (p q : ℝ) (x y x' y' : ℝ) :
    |(p * x + q * y) - (p * x' + q * y')| ≤ (|p| + |q|) * (|x - x'| + |y - y'|) := by
  rw [show (p * x + q * y) - (p * x' + q * y') = p * (x - x') + q * (y - y') by ring]
  calc _ ≤ |p * (x - x')| + |q * (y - y')| := abs_add_le _ _
    _ = |p| * |x - x'| + |q| * |y - y'| := by rw [abs_mul, abs_mul]
    _ ≤ (|p| + |q|) * (|x - x'| + |y - y'|) := by
      have := abs_nonneg p; have := abs_nonneg q; have := abs_nonneg (x - x')
      have := abs_nonneg (y - y'); nlinarith

lemma lipMul (Ka Kb : ℝ) (x y x' y' : ℝ) (hx : |x| ≤ Ka + 2) (hy' : |y'| ≤ Kb + 2) :
    |x * y - x' * y'| ≤ (Ka + Kb + 4) * (|x - x'| + |y - y'|) := by
  rw [show x * y - x' * y' = x * (y - y') + y' * (x - x') by ring]
  calc _ ≤ |x * (y - y')| + |y' * (x - x')| := abs_add_le _ _
    _ = |x| * |y - y'| + |y'| * |x - x'| := by rw [abs_mul, abs_mul]
    _ ≤ (Ka + Kb + 4) * (|x - x'| + |y - y'|) := by
      have := abs_nonneg x; have := abs_nonneg y'; have := abs_nonneg (x - x')
      have := abs_nonneg (y - y'); nlinarith

/-- linear combination case of lemP -/
lemma lemLin {a b c : ℝ → ℝ} {Ka Kb Kc : ℝ} (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb)
    (ha : ∀ᵐ y ∂μ, |a y| ≤ Ka) (hb : ∀ᵐ y ∂μ, |b y| ≤ Kb) (hcK : ∀ᵐ y ∂μ, |c y| ≤ Kc)
    (p q : ℝ) (hc : ∀ᵐ y ∂μ, c y = p * a y + q * b y) :
    ∀ᵐ x ∂μ, piR c Kc x = p * piR a Ka x + q * piR b Kb x :=
  lemP hKa hKb ha hb hcK (fun x y => p * x + q * y) (|p| + |q|) (by positivity)
    (fun x y x' y' _ _ _ _ => lipLin p q x y x' y') hc

lemma lemMul {a b c : ℝ → ℝ} {Ka Kb Kc : ℝ} (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb)
    (ha : ∀ᵐ y ∂μ, |a y| ≤ Ka) (hb : ∀ᵐ y ∂μ, |b y| ≤ Kb) (hcK : ∀ᵐ y ∂μ, |c y| ≤ Kc)
    (hc : ∀ᵐ y ∂μ, c y = a y * b y) :
    ∀ᵐ x ∂μ, piR c Kc x = piR a Ka x * piR b Kb x :=
  lemP hKa hKb ha hb hcK (fun x y => x * y) (Ka + Kb + 4) (by linarith)
    (fun x y x' y' hx _ _ hy' => lipMul Ka Kb x y x' y' hx hy') hc

lemma piL_add (f g : LL) : piL (f + g) = piL f + piL g := by
  apply Lp.ext
  filter_upwards [piL_ae (f + g), piL_ae f, piL_ae g, Lp.coeFn_add (piL f) (piL g),
    lemLin (norm_nonneg f) (norm_nonneg g) (hre f) (hre g) (hre (f + g)) 1 1
      (by filter_upwards [Lp.coeFn_add f g] with y hy; beta_reduce; rw [hy]; simp),
    lemLin (norm_nonneg f) (norm_nonneg g) (him f) (him g) (him (f + g)) 1 1
      (by filter_upwards [Lp.coeFn_add f g] with y hy; beta_reduce; rw [hy]; simp)]
    with x h1 h2 h3 h4 h5 h6
  rw [h4, Pi.add_apply, h1, h2, h3]
  unfold pi0
  rw [h5, h6]
  push_cast; ring

lemma piL_smul (c : ℂ) (f : LL) : piL (c • f) = c • piL f := by
  apply Lp.ext
  filter_upwards [piL_ae (c • f), piL_ae f, Lp.coeFn_smul c (piL f),
    lemLin (norm_nonneg f) (norm_nonneg f) (hre f) (him f) (hre (c • f)) c.re (-c.im)
      (by filter_upwards [Lp.coeFn_smul c f] with y hy; simp [hy]; ring),
    lemLin (norm_nonneg f) (norm_nonneg f) (hre f) (him f) (him (c • f)) c.im c.re
      (by filter_upwards [Lp.coeFn_smul c f] with y hy; simp [hy]; ring)]
    with x h1 h2 h3 h5 h6
  rw [h3, Pi.smul_apply, h1, h2]
  unfold pi0
  rw [h5, h6]
  apply Complex.ext <;> simp <;> ring

lemma piL_star (f : LL) : piL (star f) = star (piL f) := by
  apply Lp.ext
  filter_upwards [piL_ae (star f), piL_ae f, Lp.coeFn_star (piL f),
    lemLin (norm_nonneg f) (norm_nonneg f) (hre f) (him f) (hre (star f)) 1 0
      (by filter_upwards [Lp.coeFn_star f] with y hy; simp [hy]),
    lemLin (norm_nonneg f) (norm_nonneg f) (hre f) (him f) (him (star f)) 0 (-1)
      (by filter_upwards [Lp.coeFn_star f] with y hy; simp [hy])]
    with x h1 h2 h3 h5 h6
  rw [h3, Pi.star_apply, h1, h2]
  unfold pi0
  rw [h5, h6]
  apply Complex.ext <;> simp

lemma piL_mul (f g h : LL) (hfg : (h : ℝ →ₘ[μ] ℂ) = (f : ℝ →ₘ[μ] ℂ) * (g : ℝ →ₘ[μ] ℂ)) :
    (piL h : ℝ →ₘ[μ] ℂ) = (piL f : ℝ →ₘ[μ] ℂ) * (piL g : ℝ →ₘ[μ] ℂ) := by
  have hh : ∀ᵐ y ∂μ, (h : ℝ → ℂ) y = (f : ℝ → ℂ) y * (g : ℝ → ℂ) y := by
    have := AEEqFun.ext_iff.1 hfg
    filter_upwards [this, AEEqFun.coeFn_mul (f : ℝ →ₘ[μ] ℂ) (g : ℝ →ₘ[μ] ℂ)] with y h1 h2
    exact h1.trans h2
  have bnd : ∀ (u v : ℝ → ℝ) (Ku Kv : ℝ), (∀ᵐ y ∂μ, |u y| ≤ Ku) → (∀ᵐ y ∂μ, |v y| ≤ Kv) →
      ∀ᵐ y ∂μ, |u y * v y| ≤ Ku * Kv := by
    intro u v Ku Kv hu hv
    filter_upwards [hu, hv] with y h1 h2
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have nf := norm_nonneg f
  have ng := norm_nonneg g
  let rf := fun y => ((f : ℝ → ℂ) y).re
  let jf := fun y => ((f : ℝ → ℂ) y).im
  let rg := fun y => ((g : ℝ → ℂ) y).re
  let jg := fun y => ((g : ℝ → ℂ) y).im
  have m1 := lemMul (c := fun y => rf y * rg y) (Kc := ‖f‖ * ‖g‖) nf ng (hre f) (hre g)
    (bnd _ _ _ _ (hre f) (hre g)) (Eventually.of_forall fun y => rfl)
  have m2 := lemMul (c := fun y => jf y * jg y) (Kc := ‖f‖ * ‖g‖) nf ng (him f) (him g)
    (bnd _ _ _ _ (him f) (him g)) (Eventually.of_forall fun y => rfl)
  have m3 := lemMul (c := fun y => rf y * jg y) (Kc := ‖f‖ * ‖g‖) nf ng (hre f) (him g)
    (bnd _ _ _ _ (hre f) (him g)) (Eventually.of_forall fun y => rfl)
  have m4 := lemMul (c := fun y => jf y * rg y) (Kc := ‖f‖ * ‖g‖) nf ng (him f) (hre g)
    (bnd _ _ _ _ (him f) (hre g)) (Eventually.of_forall fun y => rfl)
  have nn : 0 ≤ ‖f‖ * ‖g‖ := mul_nonneg nf ng
  have l1 := lemLin (c := fun y => ((h : ℝ → ℂ) y).re) (Kc := ‖h‖) nn nn
    (bnd _ _ _ _ (hre f) (hre g)) (bnd _ _ _ _ (him f) (him g)) (hre h) 1 (-1)
    (by filter_upwards [hh] with y hy; simp only [hy, Complex.mul_re, rf, rg, jf, jg]; ring)
  have l2 := lemLin (c := fun y => ((h : ℝ → ℂ) y).im) (Kc := ‖h‖) nn nn
    (bnd _ _ _ _ (hre f) (him g)) (bnd _ _ _ _ (him f) (hre g)) (him h) 1 1
    (by filter_upwards [hh] with y hy; simp only [hy, Complex.mul_im, rf, rg, jf, jg]; ring)
  apply AEEqFun.ext
  filter_upwards [piL_ae h, piL_ae f, piL_ae g,
    AEEqFun.coeFn_mul (piL f : ℝ →ₘ[μ] ℂ) (piL g : ℝ →ₘ[μ] ℂ), m1, m2, m3, m4, l1, l2]
    with x h1 h2 h3 h4 e1 e2 e3 e4 e5 e6
  rw [h4, Pi.mul_apply]
  change (piL h : ℝ → ℂ) x = (piL f : ℝ → ℂ) x * (piL g : ℝ → ℂ) x
  rw [h1, h2, h3]
  unfold pi0
  rw [e5, e6, e1, e2, e3, e4]
  apply Complex.ext <;> simp <;> ring

lemma piL_cont (f : LL) (hf : ∃ φ : ℝ → ℂ, Continuous φ ∧ ⇑f =ᵐ[μ] φ) : piL f = f := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  have c1 := lemCont (hre f) (Complex.continuous_re.comp hφ)
    (by filter_upwards [hfφ] with y hy; simp [hy])
  have c2 := lemCont (him f) (Complex.continuous_im.comp hφ)
    (by filter_upwards [hfφ] with y hy; simp [hy])
  apply Lp.ext
  filter_upwards [piL_ae f, c1, c2, hfφ] with x h1 h2 h3 h4
  rw [h1, h4]
  unfold pi0
  rw [h2, h3]
  simp

lemma piL_ne : piL (indicatorConstLp ⊤ E_meas (measure_ne_top μ E) (1 : ℂ)) ≠
    indicatorConstLp ⊤ E_meas (measure_ne_top μ E) (1 : ℂ) := by
  set f0 := indicatorConstLp ⊤ E_meas (measure_ne_top μ E) (1 : ℂ) with hf0
  intro heq
  have hz : ∀ᵐ y ∂μ, y ∉ E → (f0 : ℝ → ℂ) y = 0 := by
    filter_upwards [indicatorConstLp_coeFn (p := ⊤) (hs := E_meas) (hμs := measure_ne_top μ E)
      (c := (1:ℂ))] with y hy hyE
    rw [hf0, hy, Set.indicator_of_notMem hyE]
  have z1 := lemZ (hre f0) (by filter_upwards [hz] with y hy hyE; simp [hy hyE])
  have z2 := lemZ (him f0) (by filter_upwards [hz] with y hy hyE; simp [hy hyE])
  have h0 : f0 = 0 := by
    rw [← heq]
    apply Lp.ext
    filter_upwards [piL_ae f0, z1, z2, Lp.coeFn_zero ℂ ⊤ μ] with x h1 h2 h3 h4
    rw [h1, h4]
    unfold pi0
    rw [h2, h3]
    simp
  have hn := norm_indicatorConstLp_top (hs := E_meas) (hμs := measure_ne_top μ E) (c := (1:ℂ)) muE
  rw [← hf0, h0, norm_zero, norm_one] at hn
  exact zero_ne_one hn

def piLin : LL →ₗ[ℂ] LL where
  toFun := piL
  map_add' := piL_add
  map_smul' := piL_smul

end
end G447

theorem OMA.solution : type_of% @OMA.S_mo_447910.main := by
  refine ⟨G447.piLin, G447.piL_star, G447.piL_mul, G447.piL_cont, ?_⟩
  intro h
  exact G447.piL_ne (by
    have := congrArg (fun T : G447.LL →ₗ[ℂ] G447.LL =>
      T (MeasureTheory.indicatorConstLp ⊤ G447.E_meas (MeasureTheory.measure_ne_top _ G447.E) (1 : ℂ))) h
    exact this)
