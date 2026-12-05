import OMAStatements.S_mo_49533

open Set Filter Topology unitInterval OMA.S_mo_49533
universe u
namespace CylCounter

section Basis
variable {X : Type*} (N : X → ℕ → Set X)

abbrev seqTop (hmono : ∀ x, Antitone (N x)) : TopologicalSpace X where
  IsOpen s := ∀ x ∈ s, ∃ n, N x n ⊆ s
  isOpen_univ := fun _ _ => ⟨0, subset_univ _⟩
  isOpen_inter := by
    rintro s t hs ht x ⟨hx, hy⟩
    obtain ⟨n, hn⟩ := hs x hx
    obtain ⟨m, hm⟩ := ht x hy
    exact ⟨max n m, fun _ hz => ⟨hn (hmono x (le_max_left _ _) hz), hm (hmono x (le_max_right _ _) hz)⟩⟩
  isOpen_sUnion := by
    rintro s hs x hx
    rcases mem_sUnion.mp hx with ⟨t, ht, hxt⟩
    obtain ⟨n, hn⟩ := hs t ht x hxt
    exact ⟨n, hn.trans (subset_sUnion_of_mem ht)⟩

variable {N} {hmono : ∀ x, Antitone (N x)}

lemma nb_basis (hx : ∀ x n, x ∈ N x n)
    (ho : ∀ x n, @IsOpen X (seqTop N hmono) (N x n)) (x : X) :
    (@nhds X (seqTop N hmono) x).HasBasis (fun _ : ℕ => True) (N x) := by
  letI := seqTop N hmono
  refine ⟨fun s => ?_⟩
  constructor
  · intro hs
    obtain ⟨t, hts, hto, hxt⟩ := mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := hto x hxt
    exact ⟨n, trivial, hn.trans hts⟩
  · rintro ⟨n, -, hn⟩
    exact mem_of_superset ((ho x n).mem_nhds (hx x n)) hn

lemma basis_first {X : Type*} [TopologicalSpace X] {N : X → ℕ → Set X}
    (h : ∀ x, (𝓝 x).HasBasis (fun _ : ℕ => True) (N x)) : FirstCountableTopology X :=
  ⟨fun x => (h x).isCountablyGenerated⟩
end Basis

inductive B : Type u
  | up : ℕ → B
  | dn : ℕ → B
  | line : ℕ → B
  | hub : B

open B

def bn : B.{u} → ℕ → Set B.{u}
  | up n, _ => {x | x = up n}
  | dn n, _ => {x | x = up n ∨ x = dn n}
  | line k, m => {x | match x with | up n => m ≤ n | line j => j = k | _ => False}
  | hub, m => {x | match x with | up n | dn n | line n => m ≤ n | hub => True}

lemma bn_mono (x : B.{u}) : Antitone (bn x) := by
  intro n m h y hy
  cases x <;> cases y <;> simp_all [bn] <;> omega

instance : TopologicalSpace B.{u} := seqTop bn bn_mono

lemma bn_self (x : B.{u}) (n : ℕ) : x ∈ bn x n := by
  cases x <;> simp [bn]

lemma bn_open (x : B.{u}) (n : ℕ) : IsOpen (bn x n) := by
  change ∀ y ∈ bn x n, ∃ m, bn y m ⊆ bn x n
  intro y hy
  refine ⟨n, ?_⟩
  intro z hz
  cases x <;> cases y <;> cases z <;> simp_all [bn]

lemma b_basis (x : B.{u}) : (𝓝 x).HasBasis (fun _ : ℕ => True) (bn x) :=
  nb_basis (hmono := bn_mono) bn_self bn_open x

instance : FirstCountableTopology B.{u} := basis_first b_basis

inductive Z : Type u
  | pt : ℕ → ℕ → Z
  | star : Z

def zn : Z.{u} → ℕ → Set Z.{u}
  | Z.pt n j, _ => {x | match x with | Z.pt m k => m = n ∧ k ≤ j | Z.star => False}
  | Z.star, m => {x | match x with | Z.pt n _ => m ≤ n | Z.star => True}

lemma zn_mono (x : Z.{u}) : Antitone (zn x) := by
  intro n m h y hy
  cases x <;> cases y <;> simp_all [zn] <;> omega

instance : TopologicalSpace Z.{u} := seqTop zn zn_mono

lemma zn_self (x : Z.{u}) (n : ℕ) : x ∈ zn x n := by
  cases x <;> simp [zn]

lemma zn_open (x : Z.{u}) (n : ℕ) : IsOpen (zn x n) := by
  change ∀ y ∈ zn x n, ∃ m, zn y m ⊆ zn x n
  intro y hy
  refine ⟨n, ?_⟩
  intro z hz
  cases x <;> cases y <;> cases z <;> simp_all [zn] <;> omega

lemma z_basis (x : Z.{u}) : (𝓝 x).HasBasis (fun _ : ℕ => True) (zn x) :=
  nb_basis (hmono := zn_mono) zn_self zn_open x

instance : FirstCountableTopology Z.{u} := basis_first z_basis

abbrev E := {b : B.{u} // b ≠ hub}
def p : E.{u} → B.{u} := Subtype.val

lemma bpair_closed (n : ℕ) : IsClosed (bn (dn n : B.{u}) 0) := by
  apply isOpen_compl_iff.mp
  change ∀ x ∈ (bn (dn n : B.{u}) 0)ᶜ, ∃ m, bn x m ⊆ (bn (dn n : B.{u}) 0)ᶜ
  intro x hx
  refine ⟨n+1, ?_⟩
  intro y hy
  cases x <;> cases y <;> simp_all [bn] <;> omega

lemma bline_closed (n : ℕ) : IsClosed ({line n} : Set B.{u}) := by
  apply isOpen_compl_iff.mp
  change ∀ x ∈ ({line n} : Set B.{u})ᶜ, ∃ m, bn x m ⊆ ({line n} : Set B.{u})ᶜ
  intro x hx
  refine ⟨n+1, ?_⟩
  intro y hy
  cases x <;> cases y <;> simp_all [bn] <;> omega

lemma bdn_closed (n : ℕ) : IsClosed ({dn n} : Set B.{u}) := by
  apply isOpen_compl_iff.mp
  change ∀ x ∈ ({dn n} : Set B.{u})ᶜ, ∃ m, bn x m ⊆ ({dn n} : Set B.{u})ᶜ
  intro x hx
  refine ⟨n+1, ?_⟩
  intro y hy
  cases x <;> cases y <;> simp_all [bn] <;> omega

lemma path_stays (f : C(I, B.{u})) (h : f 0 ≠ hub) (t : I) : f t ≠ hub := by
  intro ht
  have hp (n : ℕ) (s : I) : f s ∉ bn (dn n) 0 := by
    intro hs
    have hc : IsClopen (f ⁻¹' bn (dn n) 0) :=
      ⟨(bpair_closed n).preimage f.continuous, (bn_open (dn n) 0).preimage f.continuous⟩
    rcases isClopen_iff.mp hc with he | hu
    · have hs' : s ∈ f ⁻¹' bn (dn n) 0 := hs
      rw [he] at hs'
      exact hs'
    · have hh : t ∈ f ⁻¹' bn (dn n) 0 := hu.symm ▸ mem_univ t
      change f t ∈ bn (dn n) 0 at hh
      simp [ht, bn] at hh
  have hup (s : I) (n : ℕ) : f s ≠ up n := fun he => hp n s (by simp [he, bn])
  have hdn (s : I) (n : ℕ) : f s ≠ dn n := fun he => hp n s (by simp [he, bn])
  obtain ⟨k, hk⟩ : ∃ k, f 0 = line k := by
    cases he : f 0 with
    | up n => exact (hup 0 n he).elim
    | dn n => exact (hdn 0 n he).elim
    | hub => exact (h he).elim
    | line k => exact ⟨k, rfl⟩
  have he : f ⁻¹' bn (line k) 0 = f ⁻¹' {line k} := by
    ext s
    change (f s ∈ bn (line k) 0) ↔ f s ∈ ({line k} : Set B)
    cases hh : f s with
    | up n => exact (hup s n hh).elim
    | dn n => exact (hdn s n hh).elim
    | line n => simp [bn]
    | hub => simp [bn]
  have ho : IsOpen (f ⁻¹' {line k}) := he ▸ (bn_open (line k) 0).preimage f.continuous
  rcases isClopen_iff.mp (show IsClopen (f ⁻¹' {line k}) from ⟨(bline_closed k).preimage f.continuous, ho⟩) with he' | he'
  · have hk' : (0 : I) ∈ f ⁻¹' {line k} := hk
    rw [he'] at hk'
    exact hk'
  · have hh : t ∈ f ⁻¹' {line k} := he'.symm ▸ mem_univ t
    change f t = line k at hh
    rw [ht] at hh
    cases hh

lemma rect {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    {U : Set X} {V : Set Y} (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 y) : U ×ˢ V ∈ 𝓝 (x,y) := by
  rw [nhds_prod_eq]
  exact prod_mem_prod hU hV

noncomputable def r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
lemma rpos (n : ℕ) : 0 < r n := by unfold r; positivity
lemma rle (n : ℕ) : r n ≤ 1 := by
  unfold r
  rw [div_le_iff₀ (by positivity)]
  simp
lemma rmono : Antitone r := by
  intro a b h
  unfold r
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
lemma rlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def hom : Z.{u} × I → B.{u}
  | (Z.star, _) => hub
  | (Z.pt n j, t) => if (t : ℝ) < r j then up n else dn n

lemma hom_cont : Continuous (hom : Z.{u} × I → B.{u}) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨z,t⟩
  change Tendsto hom (𝓝 (z,t)) (𝓝 (hom (z,t)))
  apply (b_basis (hom (z,t))).tendsto_right_iff.mpr
  intro m _
  cases z with
  | star =>
    apply mem_of_superset (rect ((zn_open _ m).mem_nhds (zn_self Z.star m)) univ_mem)
    rintro ⟨z',t'⟩ ⟨hz',-⟩
    change hom (z',t') ∈ bn hub m
    cases z' with
    | star => simp [hom, bn]
    | pt n j =>
      have hn : m ≤ n := hz'
      by_cases hh : (t' : ℝ) < r j <;> simp [hom, bn, hh, hn]
  | pt n j =>
    by_cases ht : (t : ℝ) < r j
    · have ht' : Subtype.val ⁻¹' Iio (r j) ∈ 𝓝 t :=
        (isOpen_Iio.preimage continuous_subtype_val).mem_nhds ht
      apply mem_of_superset (rect ((zn_open _ 0).mem_nhds (zn_self (Z.pt n j) 0)) ht')
      rintro ⟨z',t'⟩ ⟨hz',ht'⟩
      change hom (z',t') ∈ bn (hom (Z.pt n j,t)) m
      cases z' with
      | star => exact False.elim hz'
      | pt n' j' =>
        have ⟨he,hj⟩ : n' = n ∧ j' ≤ j := hz'
        have hh : (t' : ℝ) < r j' := (show (t' : ℝ) < r j from ht').trans_le (rmono hj)
        simp [hom, ht, hh, he, bn]
    · apply mem_of_superset (rect ((zn_open _ 0).mem_nhds (zn_self (Z.pt n j) 0)) univ_mem)
      rintro ⟨z',t'⟩ ⟨hz',-⟩
      change hom (z',t') ∈ bn (hom (Z.pt n j,t)) m
      cases z' with
      | star => exact False.elim hz'
      | pt n' j' =>
        have ⟨he,_⟩ : n' = n ∧ j' ≤ j := hz'
        by_cases hh : (t' : ℝ) < r j' <;> simp [hom, ht, hh, he, bn]

abbrev M := MappingCylinder (p : E.{u} → B.{u})
def arm (e : E.{u}) (t : I) : M.{u} := Quot.mk _ (Sum.inl (e,t))
def tip (b : B.{u}) : M.{u} := Quot.mk _ (Sum.inr b)

lemma arm_end (e : E.{u}) : arm e 1 = tip (p e) := Quot.sound ⟨e,rfl,rfl⟩
lemma arm_cont : Continuous (fun x : E.{u} × I => arm x.1 x.2) :=
  continuous_quot_mk.comp continuous_inl
lemma tip_cont : Continuous (tip : B.{u} → M.{u}) :=
  continuous_quot_mk.comp continuous_inr

def eu (n : ℕ) : E.{u} := ⟨up n, by simp⟩
def el (k : ℕ) : E.{u} := ⟨line k, by simp⟩
noncomputable def hgt (n : ℕ) : I := ⟨1-r n, by constructor <;> linarith [rpos n,rle n]⟩
lemma hgt_ne (n : ℕ) : hgt n ≠ 1 := by
  intro h
  have h' := congrArg Subtype.val h
  change 1-r n = (1 : ℝ) at h'
  linarith [rpos n]
lemma hgt_lim : Tendsto hgt atTop (𝓝 1) := by
  apply tendsto_subtype_rng.mpr
  simpa [hgt] using (tendsto_const_nhds (x := (1 : ℝ))).sub rlim

lemma eu_lim (k : ℕ) : Tendsto (eu : ℕ → E.{u}) atTop (𝓝 (el k)) := by
  apply tendsto_subtype_rng.mpr
  apply (b_basis (line k)).tendsto_right_iff.mpr
  intro j _
  exact eventually_atTop.mpr ⟨j, fun n hn => by simpa [eu,bn] using hn⟩

noncomputable def init : Z.{u} → M.{u}
  | Z.pt n _ => arm (eu n) (hgt n)
  | Z.star => tip hub

lemma init_cont : Continuous (init : Z.{u} → M.{u}) := by
  apply continuous_def.mpr
  intro U hU
  change ∀ z ∈ init ⁻¹' U, ∃ n, zn z n ⊆ init ⁻¹' U
  intro z hz
  change init z ∈ U at hz
  cases z with
  | pt n j =>
    refine ⟨0, ?_⟩
    intro y hy
    cases y with
    | star => exact hy.elim
    | pt m k =>
      have hm : m = n := (show m = n ∧ k ≤ j from hy).1
      subst m
      exact hz
  | star =>
    obtain ⟨k,-,hk⟩ := (b_basis (hub : B.{u})).mem_iff.mp
      ((hU.preimage tip_cont).mem_nhds (show tip hub ∈ U from hz))
    have hU' : arm (el k) 1 ∈ U := by
      rw [arm_end]
      exact hk (by simp [p,el,bn])
    have ht : Tendsto (fun n => arm (eu n) (hgt n) : ℕ → M.{u}) atTop (𝓝 (arm (el k) 1)) :=
      (arm_cont.tendsto (el k,1)).comp ((eu_lim k).prodMk_nhds hgt_lim)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (hU.mem_nhds hU'))
    refine ⟨N, ?_⟩
    intro y hy
    cases y with
    | star => exact hz
    | pt n j => exact hN n hy

def height : M.{u} → I := Quot.lift (Sum.elim Prod.snd fun _ => 1) (by
  rintro a b ⟨e,rfl,rfl⟩
  rfl)

lemma height_cont : Continuous (height : M.{u} → I) := by
  unfold height
  apply continuous_quot_lift
  exact Continuous.sumElim continuous_snd continuous_const

def bad (v : ℕ → I) : Set M.{u} :=
  {w | ∃ n, cylinderProjection p w = dn n ∧ height w = v n}

lemma bad_closed (v : ℕ → I) (hv : ∀ n, v n ≠ 1) : IsClosed (bad v : Set M.{u}) := by
  apply (isQuotientMap_quot_mk (r := cylinderRel (p : E.{u} → B.{u}))).isCoinducing.isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  constructor
  · let F (n : ℕ) : Set (E.{u} × I) := {x | p x.1 = dn n ∧ x.2 = v n}
    have he : Sum.inl ⁻¹' (Quot.mk (cylinderRel p) ⁻¹' bad v) = ⋃ n, F n := by
      ext x
      rw [mem_iUnion]
      rfl
    rw [he]
    have hc : Continuous (fun x : E.{u} × I => p x.1) := continuous_subtype_val.comp continuous_fst
    have hl : LocallyFinite F := by
      intro x
      refine ⟨(fun y : E.{u} × I => p y.1) ⁻¹' bn (p x.1) 0,
        hc.continuousAt.preimage_mem_nhds ((bn_open _ _).mem_nhds (bn_self _ _)), ?_⟩
      rcases x with ⟨⟨b,hb⟩,t⟩
      have hb' : b ≠ hub := hb
      cases b with
      | hub => exact (hb' rfl).elim
      | up k =>
        apply finite_empty.subset
        rintro n ⟨y,hy,hy'⟩
        change p y.1 = dn n ∧ y.2 = v n at hy
        change p y.1 ∈ bn (up k) 0 at hy'
        simp [hy.1,bn] at hy'
      | line k =>
        apply finite_empty.subset
        rintro n ⟨y,hy,hy'⟩
        change p y.1 = dn n ∧ y.2 = v n at hy
        change p y.1 ∈ bn (line k) 0 at hy'
        simp [hy.1,bn] at hy'
      | dn k =>
        apply (finite_singleton k).subset
        rintro n ⟨y,hy,hy'⟩
        change p y.1 = dn n ∧ y.2 = v n at hy
        change p y.1 ∈ bn (dn k) 0 at hy'
        simpa [hy.1,bn] using hy'
    exact hl.isClosed_iUnion fun n => ((bdn_closed n).preimage hc).inter
      (isClosed_singleton.preimage continuous_snd)
  · suffices hh : (Sum.inr ⁻¹' (Quot.mk (cylinderRel p) ⁻¹' bad v) : Set B.{u}) = ∅ by
      rw [hh]
      exact isClosed_empty
    ext b
    constructor
    · rintro ⟨n, -, hn⟩
      exact hv n hn.symm
    · exact False.elim

noncomputable def tim (j : ℕ) : I := ⟨r j, (rpos j).le,rle j⟩
lemma tim_lim : Tendsto tim atTop (𝓝 0) := tendsto_subtype_rng.mpr rlim

lemma same_height (K : C(Z.{u} × I, M.{u})) (n j : ℕ) (t : I) :
    height (K (Z.pt n 0,t)) = height (K (Z.pt n j,t)) := by
  have hs : Z.pt n 0 ⤳ (Z.pt n j : Z.{u}) :=
    (z_basis _).specializes_iff.mpr fun _ _ => by simp [zn]
  exact ((hs.prod specializes_rfl).map (height_cont.comp K.continuous)).eq

lemma q_not : ¬ IsHurewiczFibration (fun Z : TopCat.{u} => CompactlyGeneratedSpace Z)
    (cylinderProjection (p : E.{u} → B.{u})) := by
  intro h
  obtain ⟨K,hK,hKH⟩ := h.2 (TopCat.of Z.{u}) inferInstance ⟨init,init_cont⟩ ⟨hom,hom_cont⟩ (by
    intro z
    cases z with
    | star => rfl
    | pt n j =>
      change up n = hom (Z.pt n j,0)
      simp [hom, rpos])
  change ∀ z : Z.{u}, K (z,0) = init z at hK
  change ∀ (z : Z.{u}) (t : I), cylinderProjection p (K (z,t)) = hom (z,t) at hKH
  have hk0 (n : ℕ) : height (K (Z.pt n 0,0)) = hgt n := by rw [hK]; rfl
  have hex (n : ℕ) : ∃ j, n ≤ j ∧ height (K (Z.pt n j,tim j)) ≠ 1 := by
    have ht := ((height_cont.comp K.continuous).tendsto (Z.pt n 0, (0 : I))).comp
      ((tendsto_const_nhds (x := Z.pt n 0)).prodMk_nhds tim_lim)
    change Tendsto (fun j => height (K (Z.pt n 0,tim j))) atTop (𝓝 (height (K (Z.pt n 0,0)))) at ht
    rw [hk0 n] at ht
    have hn : ({1} : Set I)ᶜ ∈ 𝓝 (hgt n) := isClosed_singleton.isOpen_compl.mem_nhds (hgt_ne n)
    obtain ⟨j,hj⟩ := eventually_atTop.mp (ht.eventually hn)
    refine ⟨max j n, le_max_right _ _, ?_⟩
    rw [← same_height K]
    exact hj _ (le_max_left _ _)
  choose j hj hv using hex
  let v (n : ℕ) := height (K (Z.pt n (j n),tim (j n)))
  have htJ : Tendsto j atTop atTop := tendsto_atTop.mpr fun n =>
    eventually_atTop.mpr ⟨n,fun m hm => hm.trans (hj m)⟩
  have hZ : Tendsto (fun n => Z.pt n (j n)) atTop (𝓝 (Z.star : Z.{u})) := by
    apply (z_basis Z.star).tendsto_right_iff.mpr
    intro n _
    exact eventually_atTop.mpr ⟨n,fun m hm => hm⟩
  have hKt := (K.continuous.tendsto (Z.star,0)).comp (hZ.prodMk_nhds (tim_lim.comp htJ))
  have hm : K (Z.star,0) ∈ (bad v : Set M.{u}) := (bad_closed v hv).mem_of_tendsto hKt
    (Eventually.of_forall fun n => by
      refine ⟨n, ?_, rfl⟩
      change cylinderProjection p (K (Z.pt n (j n),tim (j n))) = dn n
      rw [hKH]
      simp [hom, tim])
  rw [hK] at hm
  obtain ⟨n,hn,-⟩ := hm
  change hub = dn n at hn
  cases hn

section Surj
variable {Y : Type u} (b₀ : Y)
abbrev ES := {b : Y // b ≠ b₀}
def ps : ES b₀ ⊕ Y → Y := Sum.elim Subtype.val id

lemma ps_surj : Function.Surjective (ps b₀) := fun b => ⟨Sum.inr b,rfl⟩

abbrev MS := MappingCylinder (Subtype.val : ES b₀ → Y)
abbrev NS := MappingCylinder (ps b₀)

def inc : MS b₀ → NS b₀ := Quot.lift
    (Sum.elim (fun x : ES b₀ × I => Quot.mk _ (Sum.inl (Sum.inl x.1,x.2)))
      (fun b => Quot.mk _ (Sum.inr b))) (by
        rintro a b ⟨e,rfl,rfl⟩
        exact Quot.sound ⟨Sum.inl e,rfl,rfl⟩)

def back : NS b₀ → MS b₀ := Quot.lift
    (Sum.elim (fun x : (ES b₀ ⊕ Y) × I =>
      Sum.elim (fun e => Quot.mk _ (Sum.inl (e,x.2))) (fun b => Quot.mk _ (Sum.inr b)) x.1)
      (fun b => Quot.mk _ (Sum.inr b))) (by
        rintro a b ⟨e,rfl,rfl⟩
        cases e with
        | inl e => exact Quot.sound ⟨e,rfl,rfl⟩
        | inr b => rfl)

lemma inc_proj (x : MS b₀) : cylinderProjection (ps b₀) (inc b₀ x) = cylinderProjection Subtype.val x := by
  refine Quot.inductionOn x ?_
  rintro (⟨e,t⟩ | b) <;> rfl

lemma back_proj (x : NS b₀) : cylinderProjection Subtype.val (back b₀ x) = cylinderProjection (ps b₀) x := by
  refine Quot.inductionOn x ?_
  rintro (⟨e,t⟩ | b)
  · cases e <;> rfl
  · rfl

lemma back_inc (x : MS b₀) : back b₀ (inc b₀ x) = x := by
  refine Quot.inductionOn x ?_
  rintro (⟨e,t⟩ | b) <;> rfl

variable [TopologicalSpace Y]

lemma ps_fib (stay : ∀ f : C(I,Y), f 0 ≠ b₀ → ∀ t : I, f t ≠ b₀)
    (P : TopCat.{u} → Prop) : IsHurewiczFibration P (ps b₀) := by
  classical
  refine ⟨continuous_subtype_val.sumElim continuous_id, ?_⟩
  intro X _ g H h
  let U : Set (X × I) := (fun x => g x.1) ⁻¹' range Sum.inl
  have ho : IsOpen U := isOpen_range_inl.preimage (g.continuous.comp continuous_fst)
  have hc : IsClosed U := isClosed_range_inl.preimage (g.continuous.comp continuous_fst)
  have memE (x : X × I) (hx : x ∈ U) : H x ≠ b₀ := by
    obtain ⟨e,he⟩ : ∃ e : ES b₀, Sum.inl e = g x.1 := hx
    have hf := stay ⟨fun t => H (x.1,t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    apply hf _ x.2
    change H (x.1,0) ≠ b₀
    rw [← h x.1, ← he]
    exact e.2
  let K (x : X × I) : ES b₀ ⊕ Y := if hx : x ∈ U then Sum.inl ⟨H x,memE x hx⟩ else Sum.inr (H x)
  have hcont : Continuous K := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · apply ContinuousWithinAt.continuousAt _ (ho.mem_nhds hx)
      have hOn : ContinuousOn K U := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        have heq : (fun y : U => K y) = fun y : U => Sum.inl (⟨H y, memE y y.2⟩ : ES b₀) := by
          funext y
          simp [K, y.2]
        change Continuous (fun y : U => K y)
        rw [heq]
        exact continuous_inl.comp ((H.continuous.comp continuous_subtype_val).subtype_mk _)
      exact hOn x hx
    · apply ContinuousWithinAt.continuousAt _ (hc.isOpen_compl.mem_nhds hx)
      have hOn : ContinuousOn K Uᶜ := (continuous_inr.comp H.continuous).continuousOn.congr (fun y hy => by
        have hy' : y ∉ U := hy
        simp [K, hy'])
      exact hOn x hx
  refine ⟨⟨K,hcont⟩, ?_, ?_⟩
  · intro z
    change K (z,0) = g z
    cases hg : g z with
    | inl e =>
      have hu : (z,0) ∈ U := ⟨e,hg.symm⟩
      simp only [K,dif_pos hu,Sum.inl.injEq]
      apply Subtype.ext
      simpa [hg,ps] using (h z).symm
    | inr b =>
      have hu : (z,0) ∉ U := by
        rintro ⟨e,he⟩
        change Sum.inl e = g z at he
        rw [hg] at he
        cases he
      simpa [K,hu,hg,ps] using (h z).symm
  · intro z t
    change ps b₀ (K (z,t)) = H (z,t)
    unfold K
    split <;> rfl

lemma inc_cont : Continuous (inc b₀) := by
  unfold inc
  apply continuous_quot_lift
  apply Continuous.sumElim
  · exact continuous_quot_mk.comp (continuous_inl.comp ((continuous_inl.comp continuous_fst).prodMk continuous_snd))
  · exact continuous_quot_mk.comp continuous_inr

lemma back_cont : Continuous (back b₀) := by
  unfold back
  apply continuous_quot_lift
  apply Continuous.sumElim
  · let F : (ES b₀ × I) ⊕ (Y × I) → MS b₀ :=
      Sum.elim (fun x => Quot.mk _ (Sum.inl x)) (fun x => Quot.mk _ (Sum.inr x.1))
    have hF : Continuous F := (continuous_quot_mk.comp continuous_inl).sumElim
      (continuous_quot_mk.comp (continuous_inr.comp continuous_fst))
    have ht := hF.comp (Homeomorph.sumProdDistrib : ((ES b₀ ⊕ Y) × I) ≃ₜ ((ES b₀ × I) ⊕ (Y × I))).continuous
    apply ht.congr
    rintro ⟨e,t⟩
    cases e <;> rfl
  · exact continuous_quot_mk.comp continuous_inr

lemma retract_fib (P : TopCat.{u} → Prop)
    (h : IsHurewiczFibration P (cylinderProjection (ps b₀))) :
    IsHurewiczFibration P (cylinderProjection (Subtype.val : ES b₀ → Y)) := by
  refine ⟨?_, ?_⟩
  · exact (h.1.comp (inc_cont b₀)).congr (inc_proj b₀)
  · intro X hX g H h0
    obtain ⟨K,hK,hP⟩ := h.2 X hX ⟨(inc b₀) ∘ g, (inc_cont b₀).comp g.continuous⟩ H (fun z =>
      (inc_proj b₀ (g z)).trans (h0 z))
    refine ⟨⟨(back b₀) ∘ K,(back_cont b₀).comp K.continuous⟩, ?_, ?_⟩
    · intro z
      change back b₀ (K (z,0)) = g z
      rw [hK]
      exact back_inc b₀ (g z)
    · exact fun z t => (back_proj b₀ (K (z,t))).trans (hP z t)
end Surj

lemma cg_sum {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y] : CompactlyGeneratedSpace (X ⊕ Y) := by
  apply compactlyGeneratedSpace_of_isClosed
  intro s h
  apply isClosed_sum_iff.mpr
  exact ⟨CompactlyGeneratedSpace.isClosed' (fun A _ _ _ f hf => h A (Sum.inl ∘ f) (continuous_inl.comp hf)),
    CompactlyGeneratedSpace.isClosed' (fun A _ _ _ f hf => h A (Sum.inr ∘ f) (continuous_inr.comp hf))⟩

lemma counter (h : ∀ (A D : TopCat.{u}) (f : A → D),
    CompactlyGeneratedSpace A → CompactlyGeneratedSpace D →
    IsHurewiczFibration (fun X => CompactlyGeneratedSpace X) f →
    IsHurewiczFibration (fun X => CompactlyGeneratedSpace X) (cylinderProjection f)) : False := by
  apply q_not.{u}
  apply retract_fib (hub : B.{u})
  exact h (TopCat.of (E.{u} ⊕ B.{u})) (TopCat.of B.{u}) (ps hub)
    (cg_sum (X := E.{u}) (Y := B.{u})) inferInstance (ps_fib hub path_stays _)
end CylCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_49533.main) := by
  intro h
  exact CylCounter.counter h.2