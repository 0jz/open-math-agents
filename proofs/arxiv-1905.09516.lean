import OMAStatements.S_arxiv_1905_09516

open Set Filter MeasureTheory Function ExpGrowth
open scoped Pointwise Topology ENNReal

namespace OMA.EntropyAddition

def traj {G : Type*} (f : G → G) (U : Set G) (n : ℕ) : Set G := {x | ∀ i < n, f^[i] x ∈ U}

lemma traj_repr {G : Type*} (f : G → G) (U : Set G) (n : ℕ) :
    traj f U n = ⋂ i : Fin n, f^[i.val] ⁻¹' U := by ext x; simp [traj, Fin.forall_iff]

lemma traj_subset {G : Type*} (f : G → G) {U : Set G} {n : ℕ} (hn : 0 < n) : traj f U n ⊆ U :=
  fun _ hx => hx 0 hn

section
variable {G : Type*} [AddCommGroup G]

lemma iter_sub (f : G →+ G) (n : ℕ) (x y : G) : f^[n] (x - y) = f^[n] x - f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

lemma iter_zero (f : G →+ G) (n : ℕ) : f^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_zero]

lemma traj_sub (f : G →+ G) {U V W : Set G} {n : ℕ} (h : U - V ⊆ W)
    {x y : G} (hx : x ∈ traj f U n) (hy : y ∈ traj f V n) : x - y ∈ traj f W n := by
  intro i hi
  rw [iter_sub]
  exact h (Set.sub_mem_sub (hx i hi) (hy i hi))

lemma traj_diff (f : G →+ G) {U V W : Set G} (h : U - V ⊆ W) (n : ℕ) :
    traj f U n - traj f V n ⊆ traj f W n := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact traj_sub f h hx hy

def tr (a : G) (S : Set G) : Set G := (fun y => y - a) ⁻¹' S

lemma tr_add_subset {K S : Set G} {a : G} (ha : a ∈ K) : tr a S ⊆ K + S := by
  intro y hy
  have h : y - a ∈ S := hy
  simpa only [show a + (y - a) = y by abel] using Set.add_mem_add ha h

lemma tr_disjoint {x y : G} {S : Set G} : Disjoint (tr x S) (tr y S) ↔ x - y ∉ S - S := by
  rw [Set.disjoint_left]
  constructor
  · intro h hd
    rcases Set.mem_sub.mp hd with ⟨a, ha, b, hb, e⟩
    apply h (a := x + b)
    · change x + b - x ∈ S
      simpa only [add_sub_cancel_left] using hb
    · change x + b - y ∈ S
      rwa [show x + b - y = (x - y) + b by abel, ← e, sub_add_cancel]
  · intro h z hz hz'
    change z - x ∈ S at hz
    change z - y ∈ S at hz'
    apply h
    convert Set.sub_mem_sub hz' hz using 1
    abel
end

lemma traj_closed {G : Type*} [TopologicalSpace G] {f : G → G}
    (hf : Continuous f) {U : Set G} (hU : IsClosed U) (n : ℕ) :
    IsClosed (traj f U n) := by
  rw [traj_repr]
  exact isClosed_iInter fun i => hU.preimage (hf.iterate _)

lemma traj_open {G : Type*} [TopologicalSpace G] {f : G → G}
    (hf : Continuous f) {U : Set G} (hU : IsOpen U) (n : ℕ) :
    IsOpen (traj f U n) := by
  rw [traj_repr]
  exact isOpen_iInter_of_finite fun i => hU.preimage (hf.iterate _)

lemma traj_compact {G : Type*} [TopologicalSpace G] [T2Space G] {f : G → G}
    (hf : Continuous f) {U : Set G} (hU : IsCompact U) {n : ℕ} (hn : 0 < n) : IsCompact (traj f U n) :=
  hU.of_isClosed_subset (traj_closed hf hU.isClosed n) (traj_subset f hn)

lemma traj_mem {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {f : G →+ G} (hf : Continuous f) {U : Set G} (hU : U ∈ 𝓝 (0 : G))
    (n : ℕ) : traj f U n ∈ 𝓝 (0 : G) := by
  rw [traj_repr, Filter.iInter_mem]
  intro i
  have hh : ContinuousAt (f^[i.val]) (0 : G) := (hf.iterate _).continuousAt
  apply hh.preimage_mem_nhds
  simpa only [iter_zero] using hU

lemma smaller {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] {U : Set G} (hU : U ∈ 𝓝 (0 : G)) :
    ∃ V : Set G, IsCompact V ∧ V ∈ 𝓝 (0 : G) ∧ V - V ⊆ U := by
  have h : (fun p : G × G => p.1 - p.2) ⁻¹' U ∈ 𝓝 ((0 : G), (0 : G)) := by
    apply (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds
    simpa using hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at h
  obtain ⟨S, hs, T, ht, hp⟩ := h
  obtain ⟨V, hv, hvst, hc⟩ := local_compact_nhds (inter_mem hs ht)
  exact ⟨V, hc, hv, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hx
    exact @hp (a,b) ⟨(hvst ha).1, (hvst hb).2⟩⟩

lemma pos_volume {G : Type*} [Zero G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) [μ.IsOpenPosMeasure] {S : Set G} (hS : S ∈ 𝓝 (0 : G)) : μ S ≠ 0 := by
  have hp : 0 < μ (interior S) := isOpen_interior.measure_pos μ ⟨0, mem_interior_iff_mem_nhds.mpr hS⟩
  exact (hp.trans_le (measure_mono interior_subset)).ne'

section
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

lemma tr_measure (a : G) (S : Set G) : μ (tr a S) = μ S := by simp [tr, sub_eq_add_neg]

lemma cover_volume {I : Type*} [Fintype I] {K S : Set G} (c : I → G)
    (h : K ⊆ ⋃ i, tr (c i) S) : μ K ≤ (Fintype.card I : ℝ≥0∞) * μ S := by
  calc
    μ K ≤ μ (⋃ i, tr (c i) S) := measure_mono h
    _ ≤ ∑ i, μ (tr (c i) S) := measure_iUnion_fintype_le μ _
    _ = _ := by simp [tr_measure, nsmul_eq_mul]

lemma pack_volume {I : Type*} [Fintype I] {K S : Set G} (c : I → G)
    (hc : ∀ i, c i ∈ K) (hd : Pairwise (Disjoint on fun i => tr (c i) S))
    (hS : MeasurableSet S) : (Fintype.card I : ℝ≥0∞) * μ S ≤ μ (K + S) := by
  have hm (i : I) : MeasurableSet (tr (c i) S) := hS.preimage (measurable_id.sub_const _)
  calc
    _ = ∑ i, μ (tr (c i) S) := by simp [tr_measure, nsmul_eq_mul]
    _ = μ (⋃ i, tr (c i) S) := by rw [measure_iUnion hd hm, tsum_fintype]
    _ ≤ μ (K + S) := measure_mono (iUnion_subset fun i => tr_add_subset (hc i))

lemma exists_packing [T2Space G] {K S : Set G} (hK : IsCompact K) (hS : IsCompact S)
    (hs₀ : S ∈ 𝓝 (0 : G)) :
    ∃ (d : ℕ) (c : Fin d → G), (∀ i, c i ∈ K) ∧
      Pairwise (Disjoint on fun i => tr (c i) S) ∧ K ⊆ ⋃ i, tr (c i) (S - S) ∧
      (d : ℝ≥0∞) * μ S ≤ μ (K + S) := by
  classical
  let P : ℕ → Prop := fun d => ∃ c : Fin d → G, (∀ i, c i ∈ K) ∧
    Pairwise (Disjoint on fun i => tr (c i) S)
  let M := ⌈μ.real (K + S) / μ.real S⌉₊
  have hv {d : ℕ} {c : Fin d → G} (hc : ∀ i, c i ∈ K)
      (hd : Pairwise (Disjoint on fun i => tr (c i) S)) : (d : ℝ≥0∞) * μ S ≤ μ (K + S) := by
    simpa using pack_volume μ c hc hd hS.isClosed.measurableSet
  have hs : 0 < μ.real S := ENNReal.toReal_pos (pos_volume μ hs₀) hS.measure_ne_top
  have bd (d : ℕ) (h : P d) : d ≤ M := by
    obtain ⟨c, hc, hd⟩ := h
    have hh := ENNReal.toReal_mono (hK.add hS).measure_ne_top (hv hc hd)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hh
    exact_mod_cast ((le_div_iff₀ hs).2 hh).trans (Nat.le_ceil _)
  have h₀ : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let d := Nat.findGreatest P M
  obtain ⟨c, hc, hd⟩ := show P d from Nat.findGreatest_spec (Nat.zero_le _) h₀
  refine ⟨d, c, hc, hd, ?_, hv hc hd⟩
  intro x hx
  by_contra hn
  have hx' (i : Fin d) : Disjoint (tr x S) (tr (c i) S) := tr_disjoint.mpr
    (fun h => hn (Set.mem_iUnion.mpr ⟨i, h⟩))
  have he : P (d+1) := by
    refine ⟨Fin.cases x c, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using hc j
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (by simp) (fun j _ => ?_) j
        simpa only [Function.onFun, Fin.cases_zero, Fin.cases_succ] using hx' j
      · refine Fin.cases (fun _ => ?_) (fun j => ?_) j
        · simpa only [Function.onFun, Fin.cases_zero, Fin.cases_succ] using (hx' i).symm
        · intro hij
          simpa only [Function.onFun, Fin.cases_succ] using hd (fun e => hij (congrArg Fin.succ e))
  exact (Nat.not_succ_le_self d) (Nat.le_findGreatest (bd _ he) he)

lemma cluster_volume {S U : Set G} {f : G →+ G} {n d : ℕ} (l : S → Fin d)
    (hl : ∀ x y, l x = l y → x.val-y.val ∈ traj f U n) : μ S ≤ (d : ℝ≥0∞) * μ (traj f U n) := by
  classical
  let c (i : Fin d) : G := if h : ∃ x : S, l x = i then h.choose.val else 0
  simpa only [Fintype.card_fin] using cover_volume μ c (K := S) (S := traj f U n) (by
    intro x hx
    let xx : S := ⟨x,hx⟩
    have h : ∃ y : S, l y = l xx := ⟨xx,rfl⟩
    refine Set.mem_iUnion.mpr ⟨l xx, ?_⟩
    change x - c (l xx) ∈ traj f U n
    rw [show c (l xx) = h.choose.val from dif_pos h]
    exact hl xx h.choose h.choose_spec.symm)
end

lemma cluster_ind {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    (f : G →+ G) (p : G →+ Q) (g : Q →+ Q) (hs : Semiconj p f g)
    {m d q n : ℕ} {S K U V : Set G} {W : Set Q}
    (hinit : S - S ⊆ K) (hstep : f '' U ⊆ K) (hV : V - V ⊆ U)
    (c : Fin d → G) (hcover : ∀ x ∈ K, p x ∈ W → ∃ i, x - c i ∈ traj f V m)
    (lab : S → Fin q) (hl : ∀ x y, lab x = lab y → p (x.val - y.val) ∈ traj g W n)
    (k : ℕ) (hk : ∀ i < k, i * m < n) :
    ∃ l : S → Fin (q * d^k), ∀ x y, l x = l y →
      lab x = lab y ∧ x.val-y.val ∈ traj f U (k*m) := by
  classical
  induction k with
  | zero =>
    refine ⟨fun x => Fin.cast (by simp) (lab x), fun x y h => ⟨?_, by simp [traj]⟩⟩
    apply Fin.ext
    have hh := congrArg Fin.val h
    exact hh
  | succ k ih =>
    rcases ih (fun i hi => hk i (by omega)) with ⟨l, hl'⟩
    let r (i : Fin (q*d^k)) : G := if h : ∃ x : S, l x = i then h.choose.val else 0
    have hex (x : S) : ∃ i, f^[k*m] (x.val-r (l x)) - c i ∈ traj f V m := by
      have hh : ∃ y : S, l y = l x := ⟨x,rfl⟩
      rw [show r (l x) = hh.choose.val from dif_pos hh]
      have hxy := hl' x hh.choose hh.choose_spec.symm
      apply hcover
      · by_cases h0 : k*m = 0
        · simpa only [h0, iterate_zero_apply] using hinit (Set.sub_mem_sub x.property hh.choose.property)
        · have hlt : k*m-1 < k*m := by omega
          have hEq : k*m = (k*m-1)+1 := by omega
          nth_rw 1 [hEq]
          rw [Function.iterate_succ_apply']
          exact hstep ⟨_, hxy.2 _ hlt, rfl⟩
      · rw [hs.iterate_right _ _]
        exact hl x hh.choose hxy.1 _ (hk k (Nat.lt_succ_self _))
    choose b hb using hex
    let e : Fin (q*d^k) × Fin d ≃ Fin (q*d^(k+1)) :=
      finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_assoc]))
    refine ⟨fun x => e (l x, b x), fun x y he => ?_⟩
    have he' := e.injective he
    have el : l x = l y := congrArg Prod.fst he'
    have eb : b x = b y := congrArg Prod.snd he'
    have hxy := hl' x y el
    refine ⟨hxy.1, ?_⟩
    have ht' := hb y
    rw [← el, ← eb] at ht'
    intro i hi
    by_cases hi' : i < k*m
    · exact hxy.2 i hi'
    · have hi'' : i - k*m < m := by rw [Nat.succ_mul] at hi; omega
      have hsub := hV (Set.sub_mem_sub (hb x _ hi'') (ht' _ hi''))
      rw [← iter_sub, show (f^[k*m] (x.val-r (l x)) - c (b x)) -
         (f^[k*m] (y.val-r (l x)) - c (b x)) = f^[k*m] (x.val-y.val) by
           simp only [iter_sub]; abel] at hsub
      rw [← iterate_add_apply, show i - k*m + k*m = i by omega] at hsub
      exact hsub

lemma cover_fibre {G A Q : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup Q]
    [TopologicalSpace G] [TopologicalSpace Q] [T2Space Q] [IsTopologicalAddGroup G]
    (f : G →+ G) (a : A →+ A) (p : G →+ Q) (j : A →+ G)
    (hf : Continuous f) (hp : Continuous p) (hj : Semiconj j a f)
    (hex : ∀ x, p x = 0 ↔ ∃ y, j y = x)
    {K V : Set G} {m d : ℕ} (hK : IsCompact K) (hV : IsOpen V)
    {B : Set A} (hB : j '' (B - B) ⊆ V)
    (c : Fin d → A) (hc : j ⁻¹' K ⊆ ⋃ i, tr (c i) (traj a B m - traj a B m)) :
    ∃ W ∈ 𝓝 (0 : Q), ∀ x ∈ K, p x ∈ W → ∃ i, x - j (c i) ∈ traj f V m := by
  let O := ⋃ i, tr (j (c i)) (traj f V m)
  have ho : IsOpen O := isOpen_iUnion fun i =>
    (traj_open hf hV _).preimage (continuous_id.sub continuous_const)
  have key (x : G) (hx : x ∈ K) (hpx : p x = 0) : x ∈ O := by
    obtain ⟨y, rfl⟩ := (hex x).1 hpx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc hx)
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change j y - j (c i) ∈ traj f V m
    rw [← map_sub]
    have hh : y - c i ∈ traj a (B - B) m := traj_diff a Subset.rfl m hi
    intro t ht
    rw [← hj.iterate_right _ _]
    exact hB ⟨_, hh t ht, rfl⟩
  have hcl : IsClosed (p '' (K \ O)) := ((hK.diff ho).image hp).isClosed
  have h0 : (0 : Q) ∈ (p '' (K \ O))ᶜ := by
    rintro ⟨x, hx, hpx⟩
    exact hx.2 (key x hx.1 hpx)
  refine ⟨_, hcl.isOpen_compl.mem_nhds h0, fun x hx hw => ?_⟩
  have hx' : x ∈ O := by by_contra hh; exact hw ⟨x, ⟨hx, hh⟩, rfl⟩
  exact Set.mem_iUnion.mp hx'

lemma product_pack {G A Q : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup Q]
    (f : G →+ G) (a : A →+ A) (g : Q →+ Q) (p : G →+ Q) (j : A →+ G)
    (hp : Semiconj p f g) (hj : Semiconj j a f) (hpj : ∀ y, p (j y) = 0)
    {U K : Set G} {A₀ A₁ : Set A} {B : Set Q} {n d e : ℕ}
    (hu : p '' U ⊆ B) (hjU : j ⁻¹' (U - U) ⊆ A₁)
    (c : Fin d → A) (b : Fin e → Q) (lift : Fin e → G)
    (hc : ∀ i, c i ∈ A₀) (hl : ∀ i, lift i ∈ K) (hl' : ∀ i, p (lift i) = b i)
    (hd : Pairwise fun i j => c i - c j ∉ traj a A₁ n - traj a A₁ n)
    (he : Pairwise fun i j => b i - b j ∉ traj g B n - traj g B n) (ha₀ : 0 ∈ traj a A₁ n) :
    ∃ z : Fin e × Fin d → G, (∀ i, z i ∈ K + j '' A₀) ∧
      Pairwise fun i j => z i - z j ∉ traj f U n - traj f U n := by
  let z : Fin e × Fin d → G := fun i => lift i.1 + j (c i.2)
  refine ⟨z, fun i => Set.add_mem_add (hl _) ⟨_, hc _, rfl⟩, ?_⟩
  intro i l hne heq
  obtain ⟨x, hx, y, hy, hv⟩ := Set.mem_sub.mp heq
  have hpz (i : Fin e × Fin d) : p (z i) = b i.1 := by simp [z, hpj, hl']
  have hpU (x : G) (hx : x ∈ traj f U n) : p x ∈ traj g B n := by
    intro t ht
    rw [← hp.iterate_right _ _]
    exact hu ⟨_, hx t ht, rfl⟩
  have hfst : i.1 = l.1 := by
    by_contra ne
    apply he ne
    have h := Set.sub_mem_sub (hpU x hx) (hpU y hy)
    rwa [← map_sub, hv, map_sub, hpz i, hpz l] at h
  apply hd (show i.2 ≠ l.2 from fun h => hne (Prod.ext hfst h))
  have hh : j (c i.2 - c l.2) = x - y := by
    rw [hv, map_sub]
    dsimp [z]
    rw [hfst]
    abel
  apply Set.sub_mem_sub (b := 0) _ ha₀ |> (by simpa only [sub_zero] using ·)
  intro t ht
  apply hjU
  change j (a^[t] (c i.2 - c l.2)) ∈ U - U
  rw [hj.iterate_right _ _, hh, iter_sub]
  exact Set.sub_mem_sub (hx t ht) (hy t ht)

lemma vol_cover {m c d : ℝ≥0∞} (h0 : m ≠ 0) (ht : m ≠ ⊤) (h : c ≤ d*m) : c*m⁻¹ ≤ d := by
  calc
    c*m⁻¹ ≤ (d*m)*m⁻¹ := by gcongr
    _ = d := by rw [mul_assoc, ENNReal.mul_inv_cancel h0 ht, mul_one]

lemma vol_bound {m c d : ℝ≥0∞} (h0 : m ≠ 0) (ht : m ≠ ⊤) (h : c*m ≤ d) : c ≤ d*m⁻¹ := by
  calc
    c = (c*m)*m⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel h0 ht, mul_one]
    _ ≤ _ := by gcongr

lemma agg_bound {a b r s t v : ℝ≥0∞} {k : ℕ} (ha : a ≠ 0) (ha' : a ≠ ⊤)
    (hr : r ≠ 0) (hr' : r ≠ ⊤) (hb : b ≠ 0) (hb' : b ≠ ⊤)
    (h₁ : a ≤ t*v^k*r) (h₂ : t*b ≤ s) : r⁻¹ ≤ (s*a⁻¹) * b⁻¹ * v^k := by
  have har := vol_cover hr hr' h₁
  have hbv := vol_bound hb hb' h₂
  have htv : t*v^k ≤ s*b⁻¹*v^k := by gcongr
  calc
    r⁻¹ = a⁻¹ * (a * r⁻¹) := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha ha', one_mul]
    _ ≤ a⁻¹ * (s * b⁻¹ * v^k) := by gcongr 1; exact har.trans htv
    _ = _ := by ac_rfl

lemma mul_time_growth {u : ℕ → ℝ≥0∞} (hu : Monotone u) {m : ℕ} (hm : 0 < m) :
    expGrowthSup (u ∘ fun n => n*m) = (m : EReal) * expGrowthSup u := by
  have ht : Tendsto (fun n : ℕ => (↑(n*m) : EReal) / ↑n) atTop (𝓝 (m : EReal)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← EReal.coe_natCast, ← EReal.coe_natCast, ← EReal.coe_natCast, ← EReal.coe_div]
    congr 1
    push_cast
    field_simp
  exact hu.expGrowthSup_comp ht (by exact_mod_cast hm.ne') (by exact EReal.coe_ne_top (m : ℝ))

lemma growth_const_mul {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ⊤) :
    expGrowthSup ((fun _ => c) * u) = expGrowthSup u := by
  apply le_antisymm
  · simpa only [expGrowthSup_const h0 ht, zero_add] using
      (expGrowthSup_mul_le (u := fun _ => c) (v := u)
        (Or.inl (by simp [expGrowthSup_const h0 ht])) (Or.inl (by simp [expGrowthSup_const h0 ht])))
  · simpa only [expGrowthInf_const h0 ht, zero_add] using
      (le_expGrowthSup_mul' (u := fun _ => c) (v := u))

lemma growth_const_mul_inf {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ⊤) :
    expGrowthInf ((fun _ => c) * u) = expGrowthInf u := by
  apply le_antisymm
  · simpa only [expGrowthSup_const h0 ht, zero_add] using
      (expGrowthInf_mul_le (u := fun _ => c) (v := u)
        (Or.inl (by simp [expGrowthSup_const h0 ht])) (Or.inl (by simp [expGrowthSup_const h0 ht])))
  · simpa only [expGrowthInf_const h0 ht, zero_add] using (le_expGrowthInf_mul (u := fun _ => c) (v := u))

lemma gSup_nn {u : ℕ → ℝ≥0∞} (hu : Monotone u) (h0 : u 0 ≠ 0) (ht : u 0 ≠ ⊤) :
    0 ≤ expGrowthSup u := by
  rw [← expGrowthSup_const h0 ht]
  exact expGrowthSup_monotone fun n => hu (Nat.zero_le n)

lemma gInf_nn {u : ℕ → ℝ≥0∞} (hu : Monotone u) (h0 : u 0 ≠ 0) (ht : u 0 ≠ ⊤) :
    0 ≤ expGrowthInf u := by
  rw [← expGrowthInf_const h0 ht]
  exact expGrowthInf_monotone fun n => hu (Nat.zero_le n)

lemma growth_transfer {s q : EReal} (hq : 0 ≤ q) (u : ℕ → ℝ≥0∞) (hi : 0 ≤ expGrowthInf u)
    (h : ∀ m : ℕ, 0 < m → (m : EReal)*s ≤ (m : EReal)*q + (u m).log) : s ≤ q + expGrowthInf u := by
  by_cases hqtop : q = ⊤
  · rw [hqtop, EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot (by simp) hi)]
    exact le_top
  lift q to ℝ using ⟨hqtop, ne_bot_of_le_ne_bot (by simp) hq⟩
  by_contra! hs
  obtain ⟨t, ht, ht'⟩ := EReal.lt_iff_exists_real_btwn.mp hs
  have hq' : ((t-q : ℝ) : EReal) ≤ expGrowthInf u := by
    apply (le_expGrowthInf_iff).2
    intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hmul : (m : EReal) * (t : EReal) ≤ (m : EReal)*(q : EReal) + (u m).log :=
      (mul_le_mul_of_nonneg_left ht'.le (by exact_mod_cast Nat.zero_le m)).trans (h m hm)
    have hsub : ((m : EReal) * ((t-q : ℝ) : EReal)) ≤ (u m).log := by
      rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul] at hmul
      rw [← EReal.coe_natCast, ← EReal.coe_mul, mul_sub, EReal.coe_sub]
      exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
        (Or.inl (EReal.coe_ne_top _))).2 (by simpa [add_comm] using hmul)
    change (b * (m : EReal)).exp ≤ u m
    rw [← ENNReal.exp_log (u m)]
    apply EReal.expOrderIso.monotone
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hb.le (by exact_mod_cast Nat.zero_le m)).trans hsub
  have hh := add_le_add_left hq' (q : EReal)
  exact ht.not_ge (by simpa only [← EReal.coe_add, sub_add_cancel, add_comm (expGrowthInf u)] using hh)

lemma rate_bound {u w : ℕ → ℝ≥0∞} (hu : Monotone u) (hw : Monotone w)
    (hw0 : w 0 ≠ 0) (hw' : w 0 ≠ ⊤) {c v : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (hv : v ≠ 0) {m : ℕ} (hm : 0 < m) (hmul : ∀ k > 0, u (k*m) ≤ c * w (k*m) * v^k) :
    (m : EReal)*expGrowthSup u ≤ (m : EReal)*expGrowthSup w + v.log := by
  have hh : expGrowthSup (u ∘ fun k => k*m) ≤
      expGrowthSup ((fun _ => c) * ((w ∘ fun k => k*m) * fun k => v^k)) := by
    apply expGrowthSup_eventually_monotone
    filter_upwards [eventually_gt_atTop 0] with n hn
    change u (n*m) ≤ c * (w (n*m) * v^n)
    simpa only [mul_assoc] using hmul n hn
  rw [mul_time_growth hu hm, growth_const_mul hc hc'] at hh
  refine hh.trans ?_
  have h1 : expGrowthSup (w ∘ fun k => k*m) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp) (gSup_nn (hw.comp (by intro x y h; exact Nat.mul_le_mul_right m h))
      (by simpa using hw0) (by simpa using hw'))
  have h2 : expGrowthSup (fun k => v^k) ≠ ⊥ := by
    rw [expGrowthSup_pow]
    exact fun h => hv (ENNReal.log_injective (h.trans ENNReal.log_zero.symm))
  refine (expGrowthSup_mul_le (Or.inl h1) (Or.inr h2)).trans_eq ?_
  rw [mul_time_growth hw hm, expGrowthSup_pow]

lemma prod_lower {u v w : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : c ≠ 0) (hc' : c ≠ ⊤) (h : ∀ n > 0, u n * v n ≤ c * w n) :
    expGrowthSup u + expGrowthInf v ≤ expGrowthSup w := by
  refine le_expGrowthSup_mul.trans ?_
  rw [← growth_const_mul (u := w) hc hc']
  apply expGrowthSup_eventually_monotone
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact h n hn

lemma map_sup_nn {ι : Type*} (r : ι → EReal) (hr : ∀ i, 0 ≤ r i) :
    (⨆ i, r i).toENNReal = ⨆ i, (r i).toENNReal := by
  apply le_antisymm
  · have hall : (⨆ i, r i) ≤ ((⨆ i, (r i).toENNReal : ℝ≥0∞) : EReal) := by
      apply iSup_le
      intro i
      rw [← EReal.coe_toENNReal (hr i)]
      exact_mod_cast le_iSup (fun i => (r i).toENNReal) i
    simpa using EReal.toENNReal_le_toENNReal hall
  · exact iSup_le (fun i => EReal.toENNReal_le_toENNReal (le_iSup r i))

abbrev CN (G : Type*) [AddCommGroup G] [TopologicalSpace G] := {U : Set G // IsCompact U ∧ U ∈ 𝓝 (0 : G)}

instance {G : Type*} [AddCommGroup G] [TopologicalSpace G] [LocallyCompactSpace G] : Nonempty (CN G) := by
  obtain ⟨U,hU0,_,hUc⟩ := local_compact_nhds (univ_mem : (univ : Set G) ∈ 𝓝 0)
  exact ⟨⟨U,hUc,hU0⟩⟩

noncomputable def volSeq {G : Type*} [MeasurableSpace G] (μ : Measure G) (f : G → G)
    (U : Set G) (n : ℕ) : ℝ≥0∞ := (μ (traj f U (max n 1)))⁻¹

lemma volSeq_at {G : Type*} [MeasurableSpace G] (μ : Measure G) (f : G → G)
    (U : Set G) {n : ℕ} (hn : 0 < n) : volSeq μ f U n = (μ (traj f U n))⁻¹ := by
  simp only [volSeq, max_eq_left (Nat.succ_le_of_lt hn)]

lemma volSeq_mono {G : Type*} [MeasurableSpace G] (μ : Measure G) (f : G → G) (U : Set G) :
    Monotone (volSeq μ f U) := by
  intro m n h
  apply ENNReal.inv_le_inv.mpr
  exact measure_mono (fun x hx i hi => hx i (hi.trans_le (max_le_max_right 1 h)))

lemma volSeq_pos {G : Type*} [AddCommGroup G] [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] {f : G →+ G}
    (hf : Continuous f) (U : CN G) (n : ℕ) : volSeq μ f U n ≠ 0 ∧ volSeq μ f U n ≠ ⊤ := by
  have hc := traj_compact hf U.property.1 (n := max n 1) (by omega)
  exact ⟨ENNReal.inv_ne_zero.mpr hc.measure_ne_top,
    ENNReal.inv_ne_top.mpr (pos_volume μ (traj_mem hf U.property.2 _))⟩

lemma volSeq_growth {G : Type*} [MeasurableSpace G] (μ : Measure G) (f : G → G) (U : Set G)
    (hc : ∀ n > 0, μ (traj f U n) ≠ 0 ∧ μ (traj f U n) ≠ ⊤) :
    expGrowthSup (volSeq μ f U) =
    limsup (fun n : ℕ => ((-Real.log (μ (traj f U (n+1))).toReal / ((n+1 : ℕ) : ℝ) : ℝ) : EReal)) atTop := by
  unfold expGrowthSup
  rw [← Filter.limsup_nat_add _ 1]
  apply congrArg (fun g : ℕ → EReal => limsup g atTop)
  funext n
  have hh := hc (n+1) (Nat.succ_pos _)
  change (volSeq μ f U (n+1)).log / (↑(n+1) : EReal) = _
  rw [volSeq_at μ f U (Nat.succ_pos n), ENNReal.log_inv, ENNReal.log_pos_real hh.1 hh.2,
    ← EReal.coe_neg, ← EReal.coe_natCast, ← EReal.coe_div]

section
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

noncomputable def entSup (μ : Measure G) (f : G → G) : EReal := ⨆ U : CN G, expGrowthSup (volSeq μ f U)
noncomputable def entInf (μ : Measure G) (f : G → G) : EReal := ⨆ U : CN G, expGrowthInf (volSeq μ f U)

variable [T2Space G] (μ : Measure G) [μ.IsAddHaarMeasure] {f : G →+ G}

lemma sup_nn (hf : Continuous f) (U : CN G) : 0 ≤ expGrowthSup (volSeq μ f U) :=
  gSup_nn (volSeq_mono μ f U) (volSeq_pos μ hf U 0).1 (volSeq_pos μ hf U 0).2

lemma inf_nn (hf : Continuous f) (U : CN G) : 0 ≤ expGrowthInf (volSeq μ f U) :=
  gInf_nn (volSeq_mono μ f U) (volSeq_pos μ hf U 0).1 (volSeq_pos μ hf U 0).2

lemma sup_nn_global [LocallyCompactSpace G] (hf : Continuous f) : 0 ≤ entSup μ f := by
  let U : CN G := Classical.choice inferInstance
  exact (sup_nn μ hf U).trans (le_iSup (fun X : CN G => expGrowthSup (volSeq μ f X)) U)

lemma inf_nn_global [LocallyCompactSpace G] (hf : Continuous f) : 0 ≤ entInf μ f := by
  let U : CN G := Classical.choice inferInstance
  exact (inf_nn μ hf U).trans (le_iSup (fun X : CN G => expGrowthInf (volSeq μ f X)) U)
end

section
variable {G A Q : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup Q]
variable [TopologicalSpace G] [TopologicalSpace A] [TopologicalSpace Q]
variable [T2Space G] [T2Space A] [T2Space Q]
variable [IsTopologicalAddGroup G] [IsTopologicalAddGroup A] [IsTopologicalAddGroup Q]
variable [LocallyCompactSpace G] [LocallyCompactSpace A] [LocallyCompactSpace Q]
variable [MeasurableSpace G] [MeasurableSpace A] [MeasurableSpace Q]
variable [BorelSpace G] [BorelSpace A] [BorelSpace Q]
variable (μ : Measure G) (ν : Measure A) (η : Measure Q)
variable [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [η.IsAddHaarMeasure]
variable {f : G →+ G} {a : A →+ A} {g : Q →+ Q} {j : A →+ G} {p : G →+ Q}

set_option maxHeartbeats 2500000 in
lemma upper (hf : Continuous f) (ha : Continuous a) (hg : Continuous g)
    (hj : Topology.IsClosedEmbedding j) (hp : Continuous p)
    (hja : Semiconj j a f) (hpg : Semiconj p f g) (hex : ∀ x, p x = 0 ↔ ∃ y, j y = x) :
    entSup μ f ≤ entSup η g + entInf ν a := by
  classical
  apply iSup_le
  intro U
  obtain ⟨V, _, hV0, hVU⟩ := smaller U.property.2
  let K : Set G := (U.val - U.val) ∪ f '' U.val
  have hKu : IsCompact (U.val - U.val) := by
    rw [sub_eq_add_neg]; exact U.property.1.add U.property.1.neg
  have hK : IsCompact K := hKu.union (U.property.1.image hf)
  let M : Set A := j ⁻¹' K
  have hM : IsCompact M := hj.isCompact_preimage hK
  have hV : j ⁻¹' interior V ∈ 𝓝 (0 : A) := by
    apply hj.continuous.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV0)
  obtain ⟨B, hBc, hB0, hBj⟩ := smaller hV
  let Y : CN A := ⟨B,hBc,hB0⟩
  let C : ℝ≥0∞ := max 1 (ν (M + B))
  have hC : C ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hC' : C ≠ ⊤ := by exact max_lt (by simp) (hM.add hBc).measure_lt_top |>.ne
  refine (growth_transfer (sup_nn_global η hg) ((fun _ => C) * volSeq ν a B) (by
    rw [growth_const_mul_inf hC hC']; exact inf_nn ν ha Y) ?_).trans ?_
  · intro m hm
    obtain ⟨d,c,_,_,hc,hvol⟩ := exists_packing ν hM (traj_compact ha hBc hm) (traj_mem ha hB0 m)
    obtain ⟨W,hW,hcov⟩ := cover_fibre f a p j hf hp hja hex hK isOpen_interior
      (by rintro _ ⟨y,hy,rfl⟩; exact hBj hy) c hc
    obtain ⟨D,_,hD0,hDW⟩ := smaller hW
    obtain ⟨E,hEc,hE0,hED⟩ := smaller hD0
    let Z : CN Q := ⟨E,hEc,hE0⟩
    let Cq : ℝ≥0∞ := max 1 (η (p '' U.val + E))
    have hCq : Cq ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    have hCq' : Cq ≠ ⊤ := by exact max_lt (by simp) ((U.property.1.image hp).add hEc).measure_lt_top |>.ne
    have hU0 := pos_volume μ U.property.2
    have hU1 : μ U.val ≠ ⊤ := U.property.1.measure_ne_top
    have hd : d ≠ 0 := by
      intro hz
      have hx : (0 : G) ∈ K := Or.inl (by simpa using Set.sub_mem_sub (mem_of_mem_nhds U.property.2) (mem_of_mem_nhds U.property.2))
      obtain ⟨i,_⟩ := hcov 0 hx (by simpa using mem_of_mem_nhds hW)
      simpa [hz] using i.isLt
    have hvol' : (d : ℝ≥0∞) ≤ C * volSeq ν a B m := by
      rw [volSeq_at ν a B hm]
      apply vol_bound (pos_volume ν (traj_mem ha hB0 m)) (traj_compact ha hBc hm).measure_ne_top
      exact hvol.trans ((measure_mono (add_subset_add Subset.rfl (traj_subset a hm))).trans (le_max_right 1 _))
    have hk' (k : ℕ) (hk : 0 < k) : volSeq μ f U (k*m) ≤ (Cq * (μ U.val)⁻¹) *
        volSeq η g E (k*m) * (d : ℝ≥0∞)^k := by
      let n := k*m
      have hn : 0 < n := Nat.mul_pos hk hm
      obtain ⟨e,b,_,_,hb,hbvol⟩ := exists_packing η (U.property.1.image hp)
        (traj_compact hg hEc hn) (traj_mem hg hE0 n)
      have hcode (x : U.val) : ∃ i, p x.val - b i ∈ traj g D n := by
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hb ⟨x.val,x.property,rfl⟩)
        exact ⟨i, traj_diff g hED n hi⟩
      choose lab hLab using hcode
      have hh (x y : U.val) (he : lab x = lab y) : p (x.val-y.val) ∈ traj g W n := by
        have h := hLab y
        rw [← he] at h
        have hh' := traj_sub g hDW (hLab x) h
        rwa [sub_sub_sub_cancel_right, ← map_sub] at hh'
      obtain ⟨l,hl⟩ := cluster_ind f p g hpg (subset_union_left : U.val - U.val ⊆ K)
        (subset_union_right : f '' U.val ⊆ K) ((sub_subset_sub interior_subset interior_subset).trans hVU)
        (fun i => j (c i)) hcov lab hh k (fun i hi => Nat.mul_lt_mul_of_pos_right hi hm)
      have hvG : μ U.val ≤ (e : ℝ≥0∞) * (d : ℝ≥0∞)^k * μ (traj f U n) := by
        simpa only [Nat.cast_mul, Nat.cast_pow] using cluster_volume μ l (fun x y h => (hl x y h).2)
      have hvQ : (e : ℝ≥0∞) * η (traj g E n) ≤ Cq := hbvol.trans
        ((measure_mono (add_subset_add Subset.rfl (traj_subset g hn))).trans (le_max_right 1 _))
      rw [volSeq_at μ f U hn, volSeq_at η g E hn]
      exact agg_bound hU0 hU1 (pos_volume μ (traj_mem hf U.property.2 n))
        (traj_compact hf U.property.1 hn).measure_ne_top (pos_volume η (traj_mem hg hE0 n))
        (traj_compact hg hEc hn).measure_ne_top hvG hvQ
    have hE := volSeq_pos η hg Z 0
    have hr := rate_bound (volSeq_mono μ f U) (volSeq_mono η g E) hE.1 hE.2
      (mul_ne_zero hCq (ENNReal.inv_ne_zero.mpr hU1)) (ENNReal.mul_ne_top hCq' (ENNReal.inv_ne_top.mpr hU0))
      (v := (d : ℝ≥0∞)) (by exact_mod_cast hd) hm hk'
    exact hr.trans (add_le_add (mul_le_mul_of_nonneg_left
      (le_iSup (fun U : CN Q => expGrowthSup (volSeq η g U)) Z) (by exact_mod_cast Nat.zero_le m))
      (ENNReal.log_strictMono.monotone hvol'))
  · rw [growth_const_mul_inf hC hC']
    exact add_le_add (le_refl _) (le_iSup (fun U : CN A => expGrowthInf (volSeq ν a U)) Y)

set_option maxHeartbeats 2500000 in
lemma lower (hf : Continuous f) (ha : Continuous a) (hg : Continuous g)
    (hj : Topology.IsClosedEmbedding j) (hp : Continuous p) (hpo : IsOpenMap p)
    (hja : Semiconj j a f) (hpg : Semiconj p f g) (hpj : ∀ y, p (j y) = 0) :
    (entSup η g).toENNReal + (entInf ν a).toENNReal ≤ (entSup μ f).toENNReal := by
  classical
  unfold entSup entInf
  rw [map_sup_nn _ (sup_nn η hg), map_sup_nn _ (inf_nn ν ha)]
  apply ENNReal.iSup_add_iSup_le
  intro B A
  obtain ⟨V,hVc,hV0,hVA⟩ := smaller A.property.2
  obtain ⟨W,hWc,hW0,hWB⟩ := smaller B.property.2
  have hJ := hV0
  rw [hj.isEmbedding.isInducing.nhds_eq_comap, map_zero, Filter.mem_comap] at hJ
  obtain ⟨J,hJ0,hJV⟩ := hJ
  obtain ⟨T,_,hT0,hTJ⟩ := smaller hJ0
  have hW' : p ⁻¹' W ∈ 𝓝 (0 : G) := hp.continuousAt.preimage_mem_nhds (by simpa using hW0)
  obtain ⟨U,hU0,hUT,hUc⟩ := local_compact_nhds (inter_mem hT0 hW')
  let X : CN G := ⟨U,hUc,hU0⟩
  have hUj : j ⁻¹' (U - U) ⊆ V := (preimage_mono
    ((sub_subset_sub (hUT.trans inter_subset_left) (hUT.trans inter_subset_left)).trans hTJ)).trans hJV
  have hUp : p '' U ⊆ W := Set.image_subset_iff.mpr (hUT.trans inter_subset_right)
  let S := p '' U
  have hSc : IsCompact S := hUc.image hp
  have hS0 : S ∈ 𝓝 (0 : Q) := by simpa [S] using hpo.image_mem_nhds hU0
  let L : ℝ≥0∞ := η S * ν V
  have hL : L ≠ 0 := mul_ne_zero (pos_volume η hS0) (pos_volume ν hV0)
  have hL' : L ≠ ⊤ := ENNReal.mul_ne_top hSc.measure_ne_top hVc.measure_ne_top
  let C : ℝ≥0∞ := max 1 (μ ((U + j '' V) + U))
  have hC : C ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hC' : C ≠ ⊤ := by exact max_lt (by simp) ((hUc.add (hVc.image hj.continuous)).add hUc).measure_lt_top |>.ne
  have hRate : expGrowthSup (volSeq η g B) + expGrowthInf (volSeq ν a A) ≤ expGrowthSup (volSeq μ f X) := by
    apply prod_lower (c := C*L⁻¹) (mul_ne_zero hC (ENNReal.inv_ne_zero.mpr hL'))
      (ENNReal.mul_ne_top hC' (ENNReal.inv_ne_top.mpr hL))
    intro n hn
    obtain ⟨d,c,hc,hd,hcov,_⟩ := exists_packing ν hVc (traj_compact ha hVc hn) (traj_mem ha hV0 n)
    obtain ⟨e,b,hb,he,hbow,_⟩ := exists_packing η hSc (traj_compact hg hWc hn) (traj_mem hg hW0 n)
    have hbl (i : Fin e) : ∃ x ∈ U, p x = b i := hb i
    choose l hl hl' using hbl
    obtain ⟨z,hz,hzne⟩ := product_pack f a g p j hpg hja hpj hUp hUj c b l hc hl hl'
      (fun i j hh => tr_disjoint.mp (hd hh)) (fun i j hh => tr_disjoint.mp (he hh))
      (mem_of_mem_nhds (traj_mem ha hV0 n))
    have hzvol := pack_volume μ z hz (fun i j h => tr_disjoint.mpr (hzne h))
      (traj_compact hf hUc hn).isClosed.measurableSet
    have huv : (e : ℝ≥0∞) * (d : ℝ≥0∞) * μ (traj f U n) ≤ C := by
      have h := hzvol.trans ((measure_mono (add_subset_add Subset.rfl (traj_subset f hn))).trans (le_max_right 1 _))
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using h
    have hav : ν V ≤ (d : ℝ≥0∞) * ν (traj a A n) := by
      simpa only [Fintype.card_fin] using cover_volume ν c
        (hcov.trans (iUnion_mono fun i => preimage_mono (traj_diff a hVA n)))
    have hbv : η S ≤ (e : ℝ≥0∞) * η (traj g B n) := by
      simpa only [Fintype.card_fin] using cover_volume η b
        (hbow.trans (iUnion_mono fun i => preimage_mono (traj_diff g hWB n)))
    rw [volSeq_at η g B hn, volSeq_at ν a A hn, volSeq_at μ f X hn]
    have r₁ := vol_cover (pos_volume ν (traj_mem ha A.property.2 n))
      (traj_compact ha A.property.1 hn).measure_ne_top hav
    have r₂ := vol_cover (pos_volume η (traj_mem hg B.property.2 n))
      (traj_compact hg B.property.1 hn).measure_ne_top hbv
    have r₃ := vol_bound (pos_volume μ (traj_mem hf hU0 n)) (traj_compact hf hUc hn).measure_ne_top huv
    have r₄ : ((η (traj g B n))⁻¹ * (ν (traj a A n))⁻¹) * L ≤ C * (μ (traj f U n))⁻¹ := by
      calc
        _ = (η S * (η (traj g B n))⁻¹) * (ν V * (ν (traj a A n))⁻¹) := by unfold L; ac_rfl
        _ ≤ (e : ℝ≥0∞) * (d : ℝ≥0∞) := by gcongr
        _ ≤ _ := r₃
    exact (vol_bound hL hL' r₄).trans_eq (by change _ = C * L⁻¹ * (μ (traj f U n))⁻¹; ac_rfl)
  rw [← EReal.toENNReal_add (sup_nn η hg B) (inf_nn ν ha A)]
  exact EReal.toENNReal_le_toENNReal (hRate.trans (le_iSup (fun U : CN G => expGrowthSup (volSeq μ f U)) X))
end

lemma inf_eq_sup {G : Type*} [AddCommGroup G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] {f : G →+ G} (hf : Continuous f) : entInf μ f = entSup μ f := by
  apply le_antisymm
  · exact iSup_mono fun _ => expGrowthInf_le_expGrowthSup
  let : MeasurableSpace PUnit.{1} := borel _
  let : BorelSpace PUnit.{1} := ⟨rfl⟩
  let η : Measure PUnit.{1} := Measure.addHaar
  let p : G →+ PUnit.{1} := 0
  let g : PUnit.{1} →+ PUnit.{1} := 0
  have hg : Continuous g := continuous_const
  have h0 : entSup η g = 0 := by
    refine le_antisymm (iSup_le fun U => ?_) (sup_nn_global η hg)
    have hU (x : PUnit.{1}) : x ∈ U.val := by
      rw [Subsingleton.elim x 0]; exact mem_of_mem_nhds U.property.2
    have H (n : ℕ) : traj g U n = U.val := by ext x; exact iff_of_true (fun _ _ => hU _) (hU x)
    have hseq : volSeq η g U = fun _ => (η U.val)⁻¹ := by
      funext n; simp only [volSeq, H]
    rw [hseq, expGrowthSup_const (ENNReal.inv_ne_zero.mpr U.property.1.measure_ne_top)
      (ENNReal.inv_ne_top.mpr (pos_volume η U.property.2))]
  have hh := upper μ μ η hf hf (g := g) (p := p) (j := AddMonoidHom.id G)
    hg Topology.IsClosedEmbedding.id continuous_const (fun _ => rfl)
    (fun _ => rfl) (fun x => ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩)
  simpa only [h0, zero_add] using hh

lemma original_eq {G : Type*} [AddCommGroup G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] {f : G →+ G} (hf : Continuous f) :
    OMA.S_arxiv_1905_09516.haarTopologicalEntropy f =
    (letI : MeasurableSpace G := borel G
     letI : BorelSpace G := ⟨rfl⟩
     entSup (Measure.addHaar : Measure G) f |>.toENNReal) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.addHaar
  change _ = (entSup μ f).toENNReal
  unfold entSup
  rw [map_sup_nn _ (sup_nn μ hf)]
  unfold OMA.S_arxiv_1905_09516.haarTopologicalEntropy
  apply congrArg iSup
  funext U
  rw [volSeq_growth μ f U (fun n hn => ⟨pos_volume μ (traj_mem hf U.property.2 n),
    (traj_compact hf U.property.1 hn).measure_ne_top⟩)]
  simp only [traj_repr] <;> rfl
end OMA.EntropyAddition

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ φ hφ H hH hφH
  let : Fact (IsClosed (H : Set G)) := ⟨hH⟩
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let a : H →+ H := φ.restrict hφH
  let p := QuotientAddGroup.mk' H
  let g := QuotientAddGroup.map H H φ hφH
  have ha : Continuous a := (hφ.comp continuous_subtype_val).subtype_mk _
  have hp : Continuous p := QuotientAddGroup.continuous_mk
  have hpo : IsOpenMap p := QuotientAddGroup.isOpenMap_coe
  have hg : Continuous g := (QuotientAddGroup.isQuotientMap_mk (N := H)).continuous_iff.mpr (hp.comp hφ)
  have hex (x : G) : p x = 0 ↔ ∃ y : H, H.subtype y = x := by
    change ((x : G ⧸ H) = 0) ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
  have hja : Semiconj H.subtype a φ := fun _ => rfl
  have hpg : Semiconj p φ g := fun _ => rfl
  change OMA.S_arxiv_1905_09516.haarTopologicalEntropy φ =
    OMA.S_arxiv_1905_09516.haarTopologicalEntropy a + OMA.S_arxiv_1905_09516.haarTopologicalEntropy g
  rw [EntropyAddition.original_eq hφ, EntropyAddition.original_eq ha, EntropyAddition.original_eq hg]
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let μ : Measure G := Measure.addHaar
  let ν : Measure H := Measure.addHaar
  let η : Measure (G ⧸ H) := Measure.addHaar
  change (EntropyAddition.entSup μ φ).toENNReal =
    (EntropyAddition.entSup ν a).toENNReal + (EntropyAddition.entSup η g).toENNReal
  rw [← EntropyAddition.inf_eq_sup ν ha, add_comm]
  apply le_antisymm
  · rw [← EReal.toENNReal_add (EntropyAddition.sup_nn_global η hg) (EntropyAddition.inf_nn_global ν ha)]
    exact EReal.toENNReal_le_toENNReal (EntropyAddition.upper μ ν η hφ ha hg
      hH.isClosedEmbedding_subtypeVal hp hja hpg hex)
  · exact EntropyAddition.lower μ ν η hφ ha hg hH.isClosedEmbedding_subtypeVal hp hpo hja hpg
      (fun y => (hex _).2 ⟨y,rfl⟩)