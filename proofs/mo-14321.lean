import OMAStatements.S_mo_14321

open Set Filter unitInterval Topology

namespace OMA.S_mo_14321

abbrev sqEquiv := WithLp.homeomorphProd 2 I I

instance : CompactSpace UnitSquare := sqEquiv.symm.surjective.compactSpace sqEquiv.symm.continuous

instance : ConnectedSpace UnitSquare := sqEquiv.symm.surjective.connectedSpace sqEquiv.symm.continuous

lemma mem_code (d : Fin 2 → UnitSquare → UnitSquare) (b : ℕ → Fin 2) (p : UnitSquare)
    (h : IsCodeLimit d b p) : p ∈ codedAttractor d :=
  ⟨⟨Real.ofDigits b, Real.ofDigits_nonneg b, Real.ofDigits_le_one b⟩, b, rfl, h⟩

variable (d : Fin 2 → UnitSquare → UnitSquare)

def levels : ℕ → Set UnitSquare
  | 0 => univ
  | n + 1 => ⋃ i, d i '' levels n

lemma levels_anti : Antitone (levels d) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact subset_univ _
  | succ n ih => exact iUnion_mono (fun i => image_mono ih)

lemma levels_closed (hc : ∀ i, Continuous (d i)) (n : ℕ) : IsClosed (levels d n) := by
  induction n with
  | zero => exact isClosed_univ
  | succ n ih =>
    exact isClosed_iUnion_of_finite fun i => (ih.isCompact.image (hc i)).isClosed

lemma image_nested (s : ℕ → Set UnitSquare) (hs : Antitone s) (hc : ∀ n, IsClosed (s n))
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] {f : UnitSquare → Y} (hf : Continuous f) :
    f '' (⋂ n, s n) = ⋂ n, f '' s n := by
  apply Subset.antisymm
  · exact subset_iInter fun n => image_mono (iInter_subset _ n)
  intro x hx
  let t : ℕ → Set UnitSquare := fun n => s n ∩ f ⁻¹' {x}
  have ht : ∀ n, IsClosed (t n) := fun n => (hc n).inter (isClosed_singleton.preimage hf)
  have hn : ∀ n, (t n).Nonempty := by
    intro n
    obtain ⟨y, hy, e⟩ := (mem_iInter.mp hx) n
    exact ⟨y, hy, e⟩
  obtain ⟨y, hy⟩ : (⋂ n, t n).Nonempty := by
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
      (fun n => inter_subset_inter_left _ (hs (Nat.le_succ n))) hn (ht 0).isCompact ht
  exact ⟨y, mem_iInter.mpr (fun n => (mem_iInter.mp hy n).1), (mem_iInter.mp hy 0).2⟩

abbrev limSet := ⋂ n, levels d n

lemma limSet_fixed (hc : ∀ i, Continuous (d i)) : limSet d = ⋃ i, d i '' limSet d := by
  have he : (⋃ i, d i '' limSet d) = ⋃ i, ⋂ n, d i '' levels d n :=
    iUnion_congr fun i => image_nested (levels d) (levels_anti d) (levels_closed d hc) (hc i)
  have he₂ := iInter_iUnion_of_antitone (s := fun (i : Fin 2) (n : ℕ) => d i '' levels d n)
    (fun _ _ _ h => image_mono (levels_anti d h))
  rw [he, ← he₂]
  change (⋂ n, levels d n) = ⋂ n, levels d (n+1)
  ext x
  simp only [mem_iInter]
  exact ⟨fun h n => h (n+1), fun h n => levels_anti d (Nat.le_succ n) (h n)⟩

abbrev word (b : ℕ → Fin 2) (n : ℕ) (z : UnitSquare) :=
  Fin.foldr n (fun i => d (b i.val)) z

lemma word_succ (b : ℕ → Fin 2) (n : ℕ) (z : UnitSquare) :
    word d b (n+1) z = d (b 0) (word d (fun k => b (k+1)) n z) := by
  rw [word, Fin.foldr_succ]
  rfl

lemma word_mem (b : ℕ → Fin 2) (n : ℕ) (z : UnitSquare) : word d b n z ∈ levels d n := by
  induction n generalizing b with
  | zero => exact mem_univ _
  | succ n ih =>
    rw [word_succ]
    exact mem_iUnion.mpr ⟨b 0, mem_image_of_mem _ (ih _)⟩

lemma code_subset (hc : ∀ i, Continuous (d i)) : codedAttractor d ⊆ limSet d := by
  rintro p ⟨t, b, _, hb⟩
  apply mem_iInter.mpr
  intro m
  exact (levels_closed d hc m).mem_of_tendsto (hb (WithLp.toLp 2 (0, 0))) <|
    (eventually_ge_atTop m).mono fun n hn => levels_anti d hn (word_mem d b n _)

lemma word_dist (r : NNReal) (hr : ∀ i, LipschitzWith r (d i))
    (b : ℕ → Fin 2) (n : ℕ) (z w : UnitSquare) :
    dist (word d b n z) (word d b n w) ≤ (r : ℝ)^n * dist z w := by
  induction n generalizing b with
  | zero => simp [word]
  | succ n ih =>
    rw [word_succ, word_succ, pow_succ']
    exact ((hr _).dist_le_mul _ _).trans <| by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih _) r.2

def follow {X : Type*} (g : X → X) : ℕ → X → X
  | 0, x => x
  | n+1, x => follow g n (g x)

lemma word_follow {X : Type*} (g : X → X) (dig : X → Fin 2) (v : X → UnitSquare)
    (h : ∀ x, d (dig x) (v (g x)) = v x) (n : ℕ) (x : X) :
    word d (fun k => dig (follow g k x)) n (v (follow g n x)) = v x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [word_succ]
    change d (dig x) (word d (fun k => dig (follow g k (g x))) n (v (follow g n (g x)))) = v x
    rw [ih, h]

lemma attractor_eq (r : NNReal) (hr : r < 1) (hl : ∀ i, LipschitzWith r (d i)) :
    codedAttractor d = limSet d := by
  classical
  have hc : ∀ i, Continuous (d i) := fun i => (hl i).continuous
  apply Subset.antisymm (code_subset d hc)
  have hex : ∀ x : limSet d, ∃ i : Fin 2, ∃ y : limSet d, d i y.val = x.val := by
    intro x
    have hx : x.val ∈ ⋃ i, d i '' limSet d :=
      Eq.mp (congrArg (fun s : Set UnitSquare => x.val ∈ s) (limSet_fixed d hc)) x.property
    obtain ⟨i, y, hy, eq⟩ := mem_iUnion.mp hx
    exact ⟨i, ⟨y, hy⟩, eq⟩
  choose dig g hg using hex
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ : IsCompact (univ : Set UnitSquare)).isBounded
  intro p hp
  let x : limSet d := ⟨p, hp⟩
  let b : ℕ → Fin 2 := fun k => dig (follow g k x)
  apply mem_code d b p
  intro z
  apply Metric.tendsto_atTop.mpr
  intro e he
  have ht : Tendsto (fun n : ℕ => (r : ℝ)^n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.2 (show (r : ℝ) < 1 from hr)).mul_const C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (hN n hn)⟩
  change dist (word d b n z) p ≤ (r : ℝ)^n * C
  have hw : word d b n (follow g n x).val = p := word_follow d g dig Subtype.val hg n x
  rw [← hw]
  exact (word_dist d r hl b n z _).trans (mul_le_mul_of_nonneg_left (hC (mem_univ _) (mem_univ _)) (pow_nonneg r.2 _))

lemma union_two {X : Type*} (S : Fin 2 → Set X) : (⋃ i, S i) = S 0 ∪ S 1 := by
  ext x
  rw [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

lemma levels_preconnected (hc : ∀ i, Continuous (d i))
    (ho : (d 0 '' limSet d ∩ d 1 '' limSet d).Nonempty) (n : ℕ) :
    IsPreconnected (levels d n) := by
  induction n with
  | zero => exact isPreconnected_univ
  | succ n ih =>
    change IsPreconnected (⋃ i, d i '' levels d n)
    rw [union_two]
    have hsub : ∀ i : Fin 2, d i '' limSet d ⊆ d i '' levels d n :=
      fun _ => image_mono (iInter_subset _ n)
    exact IsPreconnected.union' (ho.mono (inter_subset_inter (hsub 0) (hsub 1)))
      (ih.image _ (hc 0).continuousOn) (ih.image _ (hc 1).continuousOn)

lemma endpoints_onto (hc : ∀ i, Continuous (d i))
    (ho : (d 0 '' limSet d ∩ d 1 '' limSet d).Nonempty)
    {π : UnitSquare → I} (hp : Continuous π)
    (h0 : 0 ∈ π '' limSet d) (h1 : 1 ∈ π '' limSet d) (a : I) : a ∈ π '' limSet d := by
  rw [image_nested (levels d) (levels_anti d) (levels_closed d hc) hp]
  apply mem_iInter.mpr
  intro n
  have hsub : π '' limSet d ⊆ π '' levels d n := image_mono (iInter_subset _ n)
  exact ((levels_preconnected d hc ho n).image π hp.continuousOn).Icc_subset
    (hsub h0) (hsub h1) ⟨a.property.1, a.property.2⟩

lemma sep_inj {K : Set UnitSquare} {π : UnitSquare → I} (h : EndpointSeparation K π) :
    InjOn π K := by
  intro x hx y hy he
  by_contra hne
  obtain ⟨δ, hδ, hb⟩ := h.2.2 (dist x y) (dist_pos.mpr hne)
  have hh := hb x hx y hy le_rfl
  rw [he, dist_self] at hh
  exact (not_le_of_gt hδ) hh

lemma sep_of_inj {K : Set UnitSquare} (hK : IsCompact K) {π : UnitSquare → I}
    (hp : Continuous π) (hi : InjOn π K) (hs : ∀ a : I, a ∈ π '' K) :
    EndpointSeparation K π := by
  refine ⟨hs 0, hs 1, ?_⟩
  intro ε hε
  let S : Set (UnitSquare × UnitSquare) := (K ×ˢ K) ∩ {p | ε ≤ dist p.1 p.2}
  have hS : IsCompact S := (hK.prod hK).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hf : Continuous (fun p : UnitSquare × UnitSquare => dist (π p.1) (π p.2)) :=
    (hp.comp continuous_fst).dist (hp.comp continuous_snd)
  obtain ⟨δ, hδ, hb⟩ := hS.exists_forall_le' hf.continuousOn (a := 0) (by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
    apply dist_pos.mpr
    intro eq
    have exy : x = y := hi hx hy eq
    change ε ≤ dist x y at hxy
    rw [exy, dist_self] at hxy
    exact (not_le_of_gt hε) hxy)
  exact ⟨δ, hδ, fun x hx y hy hxy => hb (x, y) ⟨⟨hx, hy⟩, hxy⟩⟩

lemma overlap_of_projection (hc : ∀ i, Continuous (d i))
    (hi : InjOn WithLp.fst (limSet d)) (hs : ∀ a : I, a ∈ WithLp.fst '' limSet d) :
    (d 0 '' limSet d ∩ d 1 '' limSet d).Nonempty := by
  have hK : IsCompact (limSet d) := (isClosed_iInter (levels_closed d hc)).isCompact
  have hfix : limSet d = d 0 '' limSet d ∪ d 1 '' limSet d := (limSet_fixed d hc).trans (union_two _)
  let π : UnitSquare → I := WithLp.fst
  let A := π '' (d 0 '' limSet d)
  let B := π '' (d 1 '' limSet d)
  have hπ : Continuous π := WithLp.continuous_fst 2 I I
  have hA : IsClosed A := ((hK.image (hc 0)).image hπ).isClosed
  have hB : IsClosed B := ((hK.image (hc 1)).image hπ).isClosed
  have hcover : (univ : Set I) ⊆ A ∪ B := by
    intro a _
    have ha : a ∈ π '' limSet d := hs a
    have hue : π '' limSet d = A ∪ B := (congrArg (fun s => π '' s) hfix).trans (image_union _ _ _)
    exact hue ▸ ha
  obtain ⟨z, hz, _⟩ := hs 0
  have hAN : A.Nonempty := ⟨π (d 0 z), mem_image_of_mem _ (mem_image_of_mem _ hz)⟩
  have hBN : B.Nonempty := ⟨π (d 1 z), mem_image_of_mem _ (mem_image_of_mem _ hz)⟩
  obtain ⟨_, _, ⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_univ : IsPreconnected (univ : Set I))
      A B hA hB hcover (by simpa using hAN) (by simpa using hBN)
  have hl : d 0 '' limSet d ⊆ limSet d := fun _ h => hfix.symm ▸ Or.inl h
  have hr : d 1 '' limSet d ⊆ limSet d := fun _ h => hfix.symm ▸ Or.inr h
  have exy : x = y := hi (hl hx) (hr hy) (ex.trans ey.symm)
  exact ⟨x, hx, exy.symm ▸ hy⟩

lemma graph_iff (K : Set UnitSquare) :
    (∃ f : I → I, Function.Bijective f ∧ WithLp.ofLp '' K = range (fun x : I => (x, f x))) ↔
    (InjOn WithLp.fst K ∧ (∀ a : I, a ∈ WithLp.fst '' K)) ∧
      (InjOn WithLp.snd K ∧ (∀ a : I, a ∈ WithLp.snd '' K)) := by
  classical
  constructor
  · rintro ⟨f, hf, he⟩
    have hpoint (p : UnitSquare) (hp : p ∈ K) : p.snd = f p.fst := by
      obtain ⟨x, hx⟩ := he ▸ mem_image_of_mem WithLp.ofLp hp
      have hxf : x = p.fst := congrArg Prod.fst hx
      exact (congrArg Prod.snd hx).symm.trans (congrArg f hxf)
    have hhit (a : I) : ∃ p ∈ K, p.fst = a ∧ p.snd = f a := by
      have ha : (a, f a) ∈ WithLp.ofLp '' K := he.symm ▸ mem_range_self a
      obtain ⟨p, hp, e⟩ := ha
      exact ⟨p, hp, congrArg Prod.fst e, congrArg Prod.snd e⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro x hx y hy e
      exact sqEquiv.injective (Prod.ext e ((hpoint x hx).trans ((congrArg f e).trans (hpoint y hy).symm)))
    · intro a
      obtain ⟨p, hp, h, _⟩ := hhit a
      exact ⟨p, hp, h⟩
    · intro x hx y hy e
      exact sqEquiv.injective (Prod.ext (hf.1 ((hpoint x hx).symm.trans (e.trans (hpoint y hy)))) e)
    · intro a
      obtain ⟨x, e⟩ := hf.2 a
      obtain ⟨p, hp, _, hp'⟩ := hhit x
      exact ⟨p, hp, hp'.trans e⟩
  · rintro ⟨⟨hfi, hfs⟩, ⟨hsi, hss⟩⟩
    change ∀ a : I, ∃ p ∈ K, p.fst = a at hfs
    choose g hg eg using hfs
    let f : I → I := fun a => (g a).snd
    have hpoint (p : UnitSquare) (hp : p ∈ K) : g p.fst = p := hfi (hg _) hp (eg _)
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro a b h
      exact (eg a).symm.trans ((congrArg WithLp.fst (hsi (hg a) (hg b) h)).trans (eg b))
    · intro a
      obtain ⟨p, hp, e⟩ := hss a
      exact ⟨p.fst, (congrArg WithLp.snd (hpoint p hp)).trans e⟩
    · apply Subset.antisymm
      · rintro _ ⟨p, hp, rfl⟩
        have hval : f p.fst = p.snd := congrArg (fun q : UnitSquare => q.snd) (hpoint p hp)
        exact ⟨p.fst, Prod.ext rfl hval⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨g a, hg a, Prod.ext (eg a) rfl⟩

end OMA.S_mo_14321

open OMA.S_mo_14321

theorem OMA.solution : type_of% @OMA.S_mo_14321.main := by
  intro d hd
  dsimp only
  obtain ⟨r₀, h₀⟩ := hd 0
  obtain ⟨r₁, h₁⟩ := hd 1
  let r := max r₀ r₁
  have hr : r < 1 := max_lt h₀.1 h₁.1
  have hl : ∀ i, LipschitzWith r (d i) := by
    intro i
    fin_cases i
    · exact LipschitzWith.weaken h₀.2 (le_max_left _ _)
    · exact LipschitzWith.weaken h₁.2 (le_max_right _ _)
  have hc : ∀ i, Continuous (d i) := fun i => (hl i).continuous
  rw [attractor_eq d r hr hl, graph_iff]
  have hK : IsCompact (limSet d) := (isClosed_iInter (levels_closed d hc)).isCompact
  have hcf := WithLp.continuous_fst 2 I I
  have hcs := WithLp.continuous_snd 2 I I
  constructor
  · rintro ⟨⟨hfi, hfs⟩, ⟨hsi, hss⟩⟩
    exact ⟨overlap_of_projection d hc hfi hfs, sep_of_inj hK hcf hfi hfs, sep_of_inj hK hcs hsi hss⟩
  · rintro ⟨ho, hf, hs⟩
    exact ⟨⟨sep_inj hf, endpoints_onto d hc ho hcf hf.1 hf.2.1⟩,
      ⟨sep_inj hs, endpoints_onto d hc ho hcs hs.1 hs.2.1⟩⟩
