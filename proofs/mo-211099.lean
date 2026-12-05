import OMAStatements.S_mo_211099

open Set Topology Filter

namespace OMA.WapAux

lemma seq_limit {X : Type*} [TopologicalSpace X] [CompactSpace X] (x : ℕ → X) :
    ∃ p : X, ∃ u : Ultrafilter ℕ, (↑u : Filter ℕ) ≤ atTop ∧ Tendsto x (↑u : Filter ℕ) (𝓝 p) := by
  obtain ⟨p, -, hp⟩ := (isCompact_univ : IsCompact (univ : Set X)).exists_mapClusterPt
    (u := x) (f := atTop) (by simp)
  exact ⟨p, mapClusterPt_iff_ultrafilter.mp hp⟩

lemma witnesses {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace B] (F : A → B → ℝ)
    (ha : ∀ b, Continuous (fun a => F a b)) (hb : ∀ a, Continuous (F a))
    {δ : ℝ} (hδ : 0 < δ)
    (hf : ¬ ∃ U : Set A, IsOpen U ∧ U.Nonempty ∧
      ∀ a a' b, a ∈ U → a' ∈ U → dist (F a b) (F a' b) ≤ 5 * δ)
    (Q : Finset A) (U : Set A) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ a ∈ U, ∃ b c, (∀ q ∈ Q, dist (F q b) (F q c) < δ) ∧
      2 * δ < dist (F a b) (F a c) := by
  classical
  by_contra h
  have hbound (a : A) (hua : a ∈ U) (b c : B)
      (hbc : ∀ q ∈ Q, dist (F q b) (F q c) < δ) :
      dist (F a b) (F a c) ≤ 2 * δ :=
    le_of_not_gt fun hlt => h ⟨a, hua, b, c, hbc, hlt⟩
  let V (b : B) : Set B := ⋂ q ∈ Q, {c | dist (F q b) (F q c) < δ}
  have hVo (b : B) : IsOpen (V b) := by
    apply isOpen_biInter_finset
    intro q hq
    exact isOpen_lt (continuous_const.dist (hb q)) continuous_const
  have hVV : (univ : Set B) ⊆ ⋃ b, V b := by
    intro b _
    exact mem_iUnion.mpr ⟨b, by simp [V, hδ]⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover V hVo hVV
  obtain ⟨a₀, ha₀⟩ := hn
  let W : Set A := U ∩ ⋂ b ∈ T, {a | dist (F a b) (F a₀ b) < δ / 2}
  have hWo : IsOpen W := ho.inter (isOpen_biInter_finset fun b _ =>
    isOpen_lt ((ha b).dist continuous_const) continuous_const)
  have haW : a₀ ∈ W := by simp [W, ha₀, hδ]
  apply hf
  refine ⟨W, hWo, ⟨a₀, haW⟩, ?_⟩
  intro a a' c hwa hwa'
  obtain ⟨b, hbc⟩ := mem_iUnion.mp (hT (mem_univ c))
  obtain ⟨hbT, hbc⟩ := mem_iUnion.mp hbc
  have hclose : ∀ q ∈ Q, dist (F q b) (F q c) < δ := by simpa [V] using hbc
  have h₁ := hbound a hwa.1 b c hclose
  have h₂ := hbound a' hwa'.1 b c hclose
  have h₃ : dist (F a b) (F a₀ b) < δ / 2 := mem_iInter₂.mp hwa.2 b hbT
  have h₄ : dist (F a' b) (F a₀ b) < δ / 2 := mem_iInter₂.mp hwa'.2 b hbT
  have h₅ := dist_triangle (F a c) (F a b) (F a' c)
  have h₆ := dist_triangle (F a b) (F a₀ b) (F a' c)
  have h₇ := dist_triangle (F a₀ b) (F a' b) (F a' c)
  rw [dist_comm (F a c) (F a b)] at h₅
  rw [dist_comm (F a₀ b) (F a' b)] at h₇
  linarith

lemma patch {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [Nonempty A] [CompactSpace B] (F : A → B → ℝ)
    (ha : ∀ b, Continuous (fun a => F a b)) (hb : ∀ a, Continuous (F a))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set A, IsOpen U ∧ U.Nonempty ∧
      ∀ a a' b, a ∈ U → a' ∈ U → dist (F a b) (F a' b) ≤ 5 * δ := by
  classical
  by_contra hf
  let S := {s : Finset A × Set A // IsOpen s.2 ∧ s.2.Nonempty}
  choose a ham b c hclose hfar using fun s : S =>
    witnesses F ha hb hδ hf s.val.1 s.val.2 s.prop.1 s.prop.2
  let next (s : S) : S :=
    ⟨(insert (a s) s.val.1, s.val.2 ∩ {x | 2 * δ < dist (F x (b s)) (F x (c s))}),
      s.prop.1.inter (isOpen_lt continuous_const ((ha (b s)).dist (ha (c s)))),
      ⟨a s, ham s, hfar s⟩⟩
  let s : ℕ → S := fun n => Nat.rec ⟨(∅, univ), isOpen_univ, univ_nonempty⟩
    (fun _ r => next r) n
  let x (n : ℕ) := a (s n)
  let y (n : ℕ) := b (s n)
  let z (n : ℕ) := c (s n)
  have hQ : Monotone (fun n => (s n).val.1) := monotone_nat_of_le_succ fun n => by
    change (s n).val.1 ⊆ insert (x n) (s n).val.1
    exact Finset.subset_insert _ _
  have hU : Antitone (fun n => (s n).val.2) := antitone_nat_of_succ_le fun n => by
    exact inter_subset_left
  have hxclose (i j : ℕ) (hij : i < j) : dist (F (x i) (y j)) (F (x i) (z j)) < δ := by
    apply hclose (s j)
    apply hQ (Nat.succ_le_of_lt hij)
    change x i ∈ insert (x i) (s i).val.1
    exact Finset.mem_insert_self _ _
  have hxfar (i j : ℕ) (hij : i < j) : 2 * δ < dist (F (x j) (y i)) (F (x j) (z i)) := by
    have hm : x j ∈ (s (i+1)).val.2 := hU (Nat.succ_le_of_lt hij) (ham (s j))
    exact hm.2
  obtain ⟨p, u, hu, hp⟩ := seq_limit x
  obtain ⟨⟨q,r⟩, v, hv, hqr⟩ := seq_limit (fun n => (y n, z n))
  have hq : Tendsto y (↑v : Filter ℕ) (𝓝 q) := (continuous_fst.tendsto _).comp hqr
  have hr : Tendsto z (↑v : Filter ℕ) (𝓝 r) := (continuous_snd.tendsto _).comp hqr
  have hlim (t : A) : Tendsto (fun n => dist (F t (y n)) (F t (z n)))
      (↑v : Filter ℕ) (𝓝 (dist (F t q) (F t r))) :=
    ((hb t).tendsto _ |>.comp hq).dist ((hb t).tendsto _ |>.comp hr)
  have hc₁ (i : ℕ) : dist (F (x i) q) (F (x i) r) ≤ δ :=
    le_of_tendsto (hlim (x i)) <| ((eventually_gt_atTop i).filter_mono hv).mono
      fun j hij => (hxclose i j hij).le
  have hc₂ : dist (F p q) (F p r) ≤ δ :=
    le_of_tendsto (((ha q).dist (ha r)).tendsto p |>.comp hp) (Eventually.of_forall hc₁)
  have hf₁ (i : ℕ) : 2 * δ ≤ dist (F p (y i)) (F p (z i)) :=
    ge_of_tendsto (((ha (y i)).dist (ha (z i))).tendsto p |>.comp hp) <|
      ((eventually_gt_atTop i).filter_mono hu).mono fun j hij => (hxfar i j hij).le
  have hf₂ : 2 * δ ≤ dist (F p q) (F p r) := ge_of_tendsto (hlim p) (Eventually.of_forall hf₁)
  linarith

lemma finish {G X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    {p : X → X} (hp : p ∈ S_mo_211099.envelopingSemigroup G X)
    (aux : ∀ f : C(X, ℝ), ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      ∀ a b (q : S_mo_211099.envelopingSemigroup G X), a ∈ U → b ∈ U →
        dist (f (q.val a)) (f (q.val b)) ≤ 5 * (1 / 10 : ℝ)) :
    Function.Injective p := by
  intro x y hxy
  by_contra hn
  obtain ⟨f, hfx, hfy, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y)) (by simpa using hn)
  obtain ⟨U, hU, hUn, hsmall⟩ := aux f
  obtain ⟨g, hg⟩ := hU.exists_smul_mem G (p x) hUn
  let A (g : G) (x : X) := g • x
  have htrans : (fun z => g • p z) ∈ closure (range A) := by
    refine map_mem_closure (f := fun (q : X → X) z => g • q z) ?_ hp ?_
    · refine continuous_pi fun z => ?_
      exact (continuous_const_smul g).comp
        (continuous_apply z : Continuous (fun (q : X → X) => q z))
    · intro q hq
      obtain ⟨h, rfl⟩ := hq
      exact ⟨g * h, funext fun z => mul_smul g h z⟩
  let W : Set (X → X) := (fun q => q x) ⁻¹' U ∩ (fun q => q y) ⁻¹' U
  have hW : IsOpen W := (hU.preimage (continuous_apply x)).inter
    (hU.preimage (continuous_apply y))
  have hgW : (fun z => g • p z) ∈ W := ⟨hg, by change g • p y ∈ U; rw [← hxy]; exact hg⟩
  obtain ⟨w, hwW, hwA⟩ := (mem_closure_iff.mp htrans) W hW hgW
  obtain ⟨k, rfl⟩ := hwA
  have hkx : k • x ∈ U := hwW.1
  have hky : k • y ∈ U := hwW.2
  have hlim := hsmall (k • x) (k • y)
    ⟨A k⁻¹, subset_closure (mem_range_self _)⟩ hkx hky
  have hx0 : f x = 0 := hfx (mem_singleton x)
  have hy1 : f y = 1 := hfy (mem_singleton y)
  change dist (f (k⁻¹ • (k • x))) (f (k⁻¹ • (k • y))) ≤ 5 * (1 / 10 : ℝ) at hlim
  norm_num [hx0, hy1, Real.dist_eq] at hlim

end OMA.WapAux

theorem OMA.solution : type_of% @OMA.S_mo_211099.main := by
  intro G X _ _ _ _ _ _ hm hw x y hne p hp
  letI : MulAction.IsMinimal G X := ⟨hm⟩
  letI : Nonempty X := ⟨x⟩
  have hinj : Function.Injective p := by
    apply OMA.WapAux.finish hp
    intro f
    let E := OMA.S_mo_211099.envelopingSemigroup G X
    have : CompactSpace E := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    let F (a : X) (q : E) := f (q.val a)
    have ha (q : E) : Continuous fun a => F a q := f.continuous.comp (hw q.val q.prop)
    have hb (a : X) : Continuous (F a) :=
      f.continuous.comp ((continuous_apply a).comp continuous_subtype_val)
    exact OMA.WapAux.patch F ha hb (δ := 1 / 10) (by norm_num)
  exact fun h => hne (hinj h)