import OMAStatements.S_mo_323527

open Set Topology TopologicalSpace OMA.S_mo_323527
namespace OMA.CantorFanProof

abbrev Base := ↥cantorSet
abbrev Seg := ↥unitInterval
abbrev Fan := CantorFan
noncomputable abbrev bits := cantorSetHomeomorphNatToBool
abbrev proj : Base × Seg → Fan := Quotient.mk collapseApex

theorem proj_surj : Function.Surjective proj := fun z => Quotient.exists_rep z

theorem proj_eq {p q : Base × Seg} (h : proj p = proj q) : p = q ∨ (AtApex p ∧ AtApex q) :=
  Quotient.exact h

theorem proj_open_iff (s : Set Fan) : IsOpen s ↔ IsOpen (proj ⁻¹' s) := Iff.rfl

theorem proj_cont : Continuous proj := ⟨fun s hs => (proj_open_iff s).mp hs⟩

theorem cont_fan {α : Type*} [TopologicalSpace α] (f : Fan → α) (h : Continuous (f ∘ proj)) : Continuous f := by
  constructor
  intro s hs
  exact (proj_open_iff _).2 (h.isOpen_preimage s hs)

def height : Fan → ℝ := Quotient.lift (fun p : Base × Seg => (p.2 : ℝ)) (by
  intro a b h
  change a = b ∨ (AtApex a ∧ AtApex b) at h
  rcases h with rfl | h
  · rfl
  · exact h.1.trans h.2.symm)

@[simp] theorem height_proj (p : Base × Seg) : height (proj p) = (p.2 : ℝ) := rfl

theorem height_cont : Continuous height := cont_fan _ (continuous_subtype_val.comp continuous_snd)

def topSeg : Seg := ⟨1, by constructor <;> norm_num⟩
def zeroSeg : Seg := ⟨0, by constructor <;> norm_num⟩
noncomputable def apex : Fan := proj (bits.symm (fun _ => false), topSeg)

@[simp] theorem height_apex : height apex = 1 := rfl

theorem proj_apex (p : Base × Seg) (h : (p.2 : ℝ) = 1) : proj p = apex :=
  Quotient.sound (Or.inr ⟨h, rfl⟩)

theorem zeroSeg_ne : zeroSeg ≠ topSeg := by
  intro h
  have he := congrArg Subtype.val h
  norm_num [zeroSeg, topSeg] at he

def sector (D : Set Base) : Set Fan := proj '' (D ×ˢ ({topSeg}ᶜ : Set Seg))

@[simp] theorem sector_proj {D : Set Base} {c : Base} {t : Seg} :
    proj (c, t) ∈ sector D ↔ c ∈ D ∧ t ≠ topSeg := by
  constructor
  · rintro ⟨⟨d, u⟩, ⟨hd, hu⟩, he⟩
    rcases proj_eq he with hh | hh
    · cases hh
      exact ⟨hd, hu⟩
    · exact (hu (Subtype.ext hh.1)).elim
  · rintro ⟨hc, ht⟩
    exact ⟨(c, t), ⟨hc, ht⟩, rfl⟩

theorem sector_open {D : Set Base} (hD : IsOpen D) : IsOpen (sector D) := by
  apply (proj_open_iff _).2
  have he : proj ⁻¹' (sector D) = D ×ˢ ({topSeg}ᶜ : Set Seg) := by
    ext ⟨c, t⟩
    exact sector_proj
  rw [he]
  exact hD.prod isClosed_singleton.isOpen_compl

noncomputable def cone (D : Set Base) : Set Fan := insert apex (sector D)

noncomputable def cut (D : Set Base) : Fan → Fan := by
  classical
  exact Quotient.lift (fun p : Base × Seg => if p.1 ∈ D then proj p else apex) (by
    intro p q h
    change p = q ∨ (AtApex p ∧ AtApex q) at h
    rcases h with he | he
    · rw [he]
    · simp [proj_apex p he.1, proj_apex q he.2])

theorem cut_proj (D : Set Base) (p : Base × Seg) :
    cut D (proj p) = @ite Fan (p.1 ∈ D) (Classical.propDecidable _) (proj p) apex := rfl

theorem cut_cont {D : Set Base} (hD : IsClopen D) : Continuous (cut D) := by
  classical
  apply cont_fan
  have hh : IsClopen (Prod.fst ⁻¹' D : Set (Base × Seg)) := hD.preimage continuous_fst
  have hf : frontier (Prod.fst ⁻¹' D : Set (Base × Seg)) = ∅ := by
    rw [frontier, hh.1.closure_eq, hh.2.interior_eq, sdiff_self]
  have h := proj_cont.piecewise (s := Prod.fst ⁻¹' D) (g := fun _ => apex)
    (by simp [hf]) continuous_const
  have he : cut D ∘ proj = (Prod.fst ⁻¹' D).piecewise proj (fun _ => apex) := by
    funext p
    change cut D (proj p) = _
    rw [cut_proj]
    rfl
  rwa [he]

theorem cut_apex (D : Set Base) : cut D apex = apex := by
  classical
  unfold apex at ⊢
  rw [cut_proj]
  split_ifs <;> rfl

theorem cone_pc {X : Set Fan} (hX : IsPreconnected X) (hv : apex ∈ X) {D : Set Base}
    (hD : IsClopen D) : IsPreconnected (X ∩ cone D) := by
  classical
  have he : cut D '' X = X ∩ cone D := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨⟨c,t⟩, rfl⟩ := proj_surj p
      rw [cut_proj]
      split_ifs with h
      · by_cases ht : t = topSeg
        · subst t
          rw [proj_apex (c, topSeg) rfl]
          exact ⟨hv, mem_insert _ _⟩
        · exact ⟨hp, mem_insert_of_mem _ (sector_proj.2 ⟨h, ht⟩)⟩
      · exact ⟨hv, mem_insert _ _⟩
    · rintro ⟨hz, h | hs⟩
      · subst z
        exact ⟨apex, hv, cut_apex _⟩
      · obtain ⟨⟨c,t⟩, rfl⟩ := proj_surj z
        exact ⟨proj (c,t), hz, by rw [cut_proj, if_pos (sector_proj.1 hs).1]⟩
  rw [← he]
  exact hX.image _ (cut_cont hD).continuousOn

theorem cantor_clopen (c : Base) {U : Set Base} (hU : IsOpen U) (hc : c ∈ U) :
    ∃ D : Set Base, IsClopen D ∧ c ∈ D ∧ D ⊆ U := by
  have hV : IsOpen (bits.symm ⁻¹' U) := hU.preimage bits.symm.continuous
  have hm : bits c ∈ bits.symm ⁻¹' U := by simpa using hc
  obtain ⟨I, u, hu, hs⟩ := isOpen_pi_iff.mp hV (bits c) hm
  have hlo : IsOpen ((↑I : Set ℕ).pi u) := isOpen_set_pi I.finite_toSet (fun i hi => (hu i hi).1)
  have hlc : IsClosed ((↑I : Set ℕ).pi u) := isClosed_set_pi (fun _ _ => isClosed_discrete _)
  refine ⟨bits ⁻¹' ((↑I : Set ℕ).pi u), ⟨hlc.preimage bits.continuous, hlo.preimage bits.continuous⟩,
    fun i hi => (hu i hi).2, ?_⟩
  intro d hd
  have := hs hd
  simpa using this

def shell (c : Base) (n : ℕ) : Set Base := bits ⁻¹'
  ((↑(Finset.range (n + 1)) : Set ℕ).pi (fun i => {if i = n then !(bits c i) else bits c i}))

theorem shell_open (c : Base) (n : ℕ) : IsOpen (shell c n) := by
  apply IsOpen.preimage bits.continuous
  exact isOpen_set_pi (Finset.range (n + 1)).finite_toSet (fun _ _ => isOpen_discrete _)

theorem shell_spec {c d : Base} {n : ℕ} (hd : d ∈ shell c n) :
    bits d n = !(bits c n) ∧ ∀ i < n, bits d i = bits c i := by
  change ∀ i ∈ (↑(Finset.range (n + 1)) : Set ℕ), _ at hd
  refine ⟨?_, ?_⟩
  · simpa using hd n (Finset.mem_range.mpr (by omega))
  · intro i hi
    simpa [Nat.ne_of_lt hi] using hd i (Finset.mem_range.mpr (by omega))

theorem shell_diff {c d : Base} {m n : ℕ} (hm : d ∈ shell c m) (hn : d ∈ shell c n) : m = n := by
  have h {j k : ℕ} (hj : d ∈ shell c j) (hk : d ∈ shell c k) (hlt : j < k) : False := by
    have he := (shell_spec hj).1.symm.trans ((shell_spec hk).2 j hlt)
    cases bits c j <;> simp_all
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact (h hm hn hlt).elim
  · exact heq
  · exact (h hn hm hgt).elim

def side (c : Base) (b : ℕ) : Set Base := ⋃ n : ℕ, shell c (2 * n + b)

theorem side_open (c : Base) (b : ℕ) : IsOpen (side c b) := isOpen_iUnion (fun _ => shell_open _ _)

theorem sides_disj (c : Base) : Disjoint (side c 0) (side c 1) := by
  refine Set.disjoint_left.2 ?_
  intro d h₀ h₁
  obtain ⟨j, hj⟩ := mem_iUnion.1 h₀
  obtain ⟨k, hk⟩ := mem_iUnion.1 h₁
  have := shell_diff hj hk
  omega

theorem side_closure (c : Base) (b : ℕ) : c ∈ closure (side c b) := by
  apply mem_closure_iff.2
  intro U hU hc
  have hV : IsOpen (bits.symm ⁻¹' U) := hU.preimage bits.symm.continuous
  have hm : bits c ∈ bits.symm ⁻¹' U := by simpa using hc
  obtain ⟨I, u, hu, hs⟩ := isOpen_pi_iff.mp hV (bits c) hm
  obtain ⟨k, hk⟩ := Finset.exists_nat_subset_range I
  let j := 2 * k + b
  let f := Function.update (bits c) j (!(bits c j))
  have hf : f ∈ (↑I : Set ℕ).pi u := by
    intro i hi
    have hlt : i < k := Finset.mem_range.1 (hk hi)
    have hne : i ≠ j := by dsimp [j]; omega
    simpa [f, hne] using (hu i hi).2
  refine ⟨bits.symm f, hs hf, mem_iUnion.2 ⟨k, ?_⟩⟩
  change bits (bits.symm f) ∈ (↑(Finset.range (j + 1)) : Set ℕ).pi _
  rw [bits.apply_symm_apply]
  intro i hi
  change f i ∈ ({if i = j then !(bits c i) else bits c i} : Set Bool)
  by_cases he : i = j
  · subst i; simp [f]
  · simp [f, he]

theorem wing_pc {X : Set Fan} (hX : IsPreconnected X) (hv : apex ∈ X) {D : Set Base}
    (hD : IsOpen D) : IsPreconnected (X ∩ cone D) := by
  apply isPreconnected_of_forall apex
  intro z hz
  rcases hz.2 with he | hzD
  · subst z
    exact ⟨{apex}, singleton_subset_iff.2 hz, mem_singleton _, mem_singleton _, isPreconnected_singleton⟩
  · obtain ⟨⟨c,t⟩, rfl⟩ := proj_surj z
    obtain ⟨hc, ht⟩ := sector_proj.1 hzD
    obtain ⟨E, hE, hcE, hED⟩ := cantor_clopen c hD hc
    refine ⟨X ∩ cone E, ?_, ⟨hv, mem_insert _ _⟩,
      ⟨hz.1, mem_insert_of_mem _ (sector_proj.2 ⟨hcE, ht⟩)⟩, cone_pc hX hv hE⟩
    exact inter_subset_inter_right X (insert_subset_insert (image_mono (prod_mono hED Subset.rfl)))

theorem apex_mem {X : Set Fan} (hd : Dense X) (hc : IsPreconnected X) : apex ∈ X := by
  classical
  let D : Set Base := bits ⁻¹' ((fun f : ℕ → Bool => f 0) ⁻¹' {false})
  have hF : IsClopen ({false} : Set Bool) := ⟨isClosed_singleton, isOpen_discrete _⟩
  have hD : IsClopen D := hF.preimage ((continuous_apply 0).comp bits.continuous)
  have h₀ : bits.symm (fun _ => false) ∈ D := by simp [D]
  have h₁ : bits.symm (fun _ => true) ∈ Dᶜ := by simp [D]
  have hn₀ : (sector D).Nonempty := ⟨_, sector_proj.2 ⟨h₀, zeroSeg_ne⟩⟩
  have hn₁ : (sector Dᶜ).Nonempty := ⟨_, sector_proj.2 ⟨h₁, zeroSeg_ne⟩⟩
  have ho₀ := sector_open hD.2
  have ho₁ := sector_open hD.1.isOpen_compl
  by_contra hv
  have hcover : X ⊆ sector D ∪ sector Dᶜ := by
    intro z hz
    obtain ⟨⟨c,t⟩, rfl⟩ := proj_surj z
    have ht' : t ≠ topSeg := by
      rintro rfl
      exact hv (proj_apex (c, topSeg) rfl ▸ hz)
    by_cases hh : c ∈ D
    · exact Or.inl (sector_proj.2 ⟨hh, ht'⟩)
    · exact Or.inr (sector_proj.2 ⟨hh, ht'⟩)
  obtain ⟨z, hz₁, hzX⟩ := hd.inter_open_nonempty _ ho₀ hn₀
  obtain ⟨w, hw₁, hwX⟩ := hd.inter_open_nonempty _ ho₁ hn₁
  obtain ⟨u, _, hu₀, hu₁⟩ := hc _ _ ho₀ ho₁ hcover ⟨z, hzX, hz₁⟩ ⟨w, hwX, hw₁⟩
  obtain ⟨⟨c,t⟩, rfl⟩ := proj_surj u
  exact (sector_proj.1 hu₁).1 (sector_proj.1 hu₀).1

theorem wing_closure {X : Set Fan} (hd : Dense X) {D : Set Base} (hD : IsOpen D) {c : Base}
    (hc : c ∈ closure D) {t : Seg} (ht : t ≠ topSeg) : proj (c,t) ∈ closure (X ∩ cone D) := by
  apply mem_closure_iff.2
  intro W hW hz
  have hf : Continuous (fun d : Base => proj (d,t)) := proj_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨d, hdW, hdD⟩ := mem_closure_iff.1 hc ((fun d => proj (d,t)) ⁻¹' W) (hW.preimage hf) hz
  obtain ⟨p, hp, hpX⟩ := hd.inter_open_nonempty _ (hW.inter (sector_open hD))
    ⟨proj (d,t), hdW, sector_proj.2 ⟨hdD, ht⟩⟩
  exact ⟨p, hp.1, hpX, mem_insert_of_mem _ hp.2⟩

end OMA.CantorFanProof

open OMA.CantorFanProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323527.main) := by
  classical
  rintro ⟨X, hc, hd, hi⟩
  have hv := apex_mem hd hc.2
  obtain ⟨z, hz, hzX⟩ := hd.inter_open_nonempty _ (sector_open (D := univ) isOpen_univ)
    ⟨proj (bits.symm (fun _ => false), zeroSeg), sector_proj.2 ⟨mem_univ _, zeroSeg_ne⟩⟩
  obtain ⟨⟨c,t⟩, rfl⟩ := proj_surj z
  have ht := (sector_proj.1 hz).2
  let z := proj (c,t)
  let A (b : ℕ) := X ∩ cone (side c b)
  have hsub (b : ℕ) : insert z (A b) ⊆ X := insert_subset hzX inter_subset_left
  have hpc (b : ℕ) : IsPreconnected (insert z (A b)) :=
    (wing_pc hc.2 hv (side_open c b)).subset_closure (subset_insert _ _)
      (insert_subset (wing_closure hd (side_open c b) (side_closure c b) ht) subset_closure)
  have hcon (b : ℕ) : IsConnected (insert z (A b)) := ⟨⟨z, mem_insert _ _⟩, hpc b⟩
  have h := hi _ _ (hsub 0) (hsub 1) (hcon 0) (hcon 1)
  have he : insert z (A 0) ∩ insert z (A 1) = ({z, apex} : Set Fan) := by
    ext w
    constructor
    · rintro ⟨hw₀, hw₁⟩
      rcases hw₀ with rfl | hw₀
      · exact mem_insert _ _
      rcases hw₁ with rfl | hw₁
      · exact mem_insert _ _
      rcases hw₀.2 with rfl | hw₀'
      · exact mem_insert_of_mem _ (mem_singleton _)
      rcases hw₁.2 with rfl | hw₁'
      · exact mem_insert_of_mem _ (mem_singleton _)
      obtain ⟨⟨d,u⟩, rfl⟩ := proj_surj w
      exact ((Set.disjoint_left.1 (sides_disj c)) (sector_proj.1 hw₀').1 (sector_proj.1 hw₁').1).elim
    · rintro (rfl | hw)
      · exact ⟨mem_insert _ _, mem_insert _ _⟩
      have hwa : w = apex := hw
      subst w
      exact ⟨mem_insert_of_mem _ ⟨hv, mem_insert _ _⟩, mem_insert_of_mem _ ⟨hv, mem_insert _ _⟩⟩
  rw [he] at h
  have himage := h.image height height_cont.continuousOn
  have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun hh => ht (Subtype.ext hh))
  have hr : height z ∈ height '' ({z, apex} : Set Fan) := mem_image_of_mem _ (mem_insert _ _)
  have hs : (1 : ℝ) ∈ height '' ({z, apex} : Set Fan) :=
    ⟨apex, mem_insert_of_mem _ (mem_singleton _), height_apex⟩
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hlt
  obtain ⟨p, hp, hm⟩ := himage.Icc_subset hr hs (show m ∈ Icc (height z) 1 from ⟨hm₁.le, hm₂.le⟩)
  rcases hp with rfl | hp
  · exact (ne_of_lt hm₁) hm
  · have hpa : p = apex := hp
    subst p
    exact (ne_of_gt hm₂) (height_apex.symm.trans hm)
