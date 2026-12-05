import OMAStatements.S_mo_145386

open Filter MeasureTheory ProbabilityTheory SimpleGraph OMA.S_mo_145386
open scoped ENNReal BigOperators
namespace FirstMoment
variable {n k m d : ℕ} {W : Type}
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Edge (n : ℕ) := Sym2 (Fin n)
abbrev Giant {n} (G : Graph n) := G.induce (giantVerts G)
abbrev Good {n} (C L : ℝ) (g : Graph n × Graph n) := HasDistanceBounds (Giant g.1) (Giant g.2) C L ∧ HasDistanceBounds (Giant g.2) (Giant g.1) C L

def Tail (p : unitInterval) (n : ℕ) := ∀ (s : Finset (Edge n)), (∀ e ∈ s, ¬e.IsDiag) →
    ∀ z r : ℝ, 0 < z → 0 < r → (binomialRandom (Fin n) p).real {G : Graph n | r ≤ z ^ ((s : Set _) ∩ G.edgeSet).ncard} ≤ Real.exp (s.card * (p : ℝ) * (z-1)) / r
lemma cylinder (p : unitInterval) (s : Finset (Edge n)) (t : Edge n → Set Prop) :
    (binomialRandom (Fin n) p).real {G : Graph n | ∀ e ∈ s, (e ∈ G.edgeSet) ∈ t e} ≤
      ∏ e ∈ s, (bernoulliMeasure (¬e.IsDiag) False p).real (t e) := by
  classical
  simp only [measureReal_def, binomialRandom_apply]
  let μ := fun e : Edge n => bernoulliMeasure (¬e.IsDiag) False p
  have hsub : (fun (G : Graph n) e => e ∈ G.edgeSet) '' {G : Graph n | ∀ e ∈ s, (e ∈ G.edgeSet) ∈ t e} ⊆ Set.pi (↑s : Set _) t := by
    rintro f ⟨G, hG, rfl⟩ e he; exact hG e he
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := Measure.infinitePi μ) hsub)
  rw [Measure.infinitePi_pi μ (fun i hi => (Set.toFinite _).measurableSet)] at hh
  simpa only [μ, ENNReal.toReal_prod, bernoulliMeasure_def] using hh
lemma exactly_edges (p : unitInterval) (s u : Finset (Edge n)) (hu : u ⊆ s) (hs : ∀ e ∈ s, ¬e.IsDiag) :
    (binomialRandom (Fin n) p).real {G : Graph n | ∀ e ∈ s, (e ∈ G.edgeSet) = (e ∈ u)} ≤ (p : ℝ)^u.card * (1-p : ℝ)^(s.card-u.card) := by
  classical
  refine (cylinder p s (fun e => {e ∈ u})).trans_eq ?_
  calc
    _ = ∏ e ∈ s, (if e ∈ u then (p : ℝ) else 1-p) := by
      apply Finset.prod_congr rfl
      intro e he; by_cases h : e ∈ u <;> simp [hs e he, h]
    _ = _ := by
      rw [Finset.prod_ite]
      have h₁ : s.filter (· ∈ u) = u := by ext x; simp; grind
      have h₂ : s.filter (fun e => e ∉ u) = s \ u := by ext x; simp
      simp [h₁, h₂, Finset.card_sdiff_of_subset hu]
lemma tail (p : unitInterval) : Tail p n := by
  classical
  intro s hs z r hz hr
  let μ := binomialRandom (Fin n) p
  let E := fun u : Finset (Edge n) => {G : Graph n | ∀ e ∈ s, (e ∈ G.edgeSet) = (e ∈ u)}
  let U := s.powerset.filter (fun u => r ≤ z^u.card)
  have sub : {G : Graph n | r ≤ z ^ ((s : Set _) ∩ G.edgeSet).ncard} ⊆ ⋃ u ∈ U, E u := by
    intro G h
    let u := s.filter (· ∈ G.edgeSet)
    have he : (u : Set _) = ↑s ∩ G.edgeSet := by ext; simp [u]
    have hcard : ((s : Set _) ∩ G.edgeSet).ncard = u.card := by simp only [← he, Set.ncard_coe_finset]
    have hu : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..), hcard ▸ h⟩
    refine Set.mem_iUnion₂.mpr ⟨u, hu, ?_⟩; intro e h; simp [u, h]
  have first := (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le U E)
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm]; refine (mul_le_mul_of_nonneg_left first hr.le).trans ?_; rw [Finset.mul_sum]
  have hp := p.2.1
  have hq := sub_nonneg.mpr p.2.2
  calc
    _ ≤ ∑ u ∈ U, (z*p : ℝ)^u.card * (1-p : ℝ)^(s.card-u.card) := by
      apply Finset.sum_le_sum
      intro u hu; obtain ⟨hsu, hh⟩ := Finset.mem_filter.mp hu
      rw [mul_pow, mul_assoc]
      exact mul_le_mul hh (exactly_edges p s u (Finset.mem_powerset.mp hsu) hs) (measureReal_nonneg) (pow_nonneg hz.le _)
    _ ≤ ∑ u ∈ s.powerset, (z*p : ℝ)^u.card * (1-p : ℝ)^(s.card-u.card) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..); intros; positivity
    _ = (z*p + (1-p) : ℝ)^s.card := Finset.sum_pow_mul_eq_add_pow ..
    _ ≤ Real.exp ((s.card : ℝ)*(p : ℝ)*(z-1)) := by
      rw [mul_assoc, Real.exp_nat_mul]; apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp ((p : ℝ)*(z-1))]
lemma union_bound {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] [Fintype ι]
    (E : ι → Set α) {U : Set α} {r : ℝ} (hU : ∀ x ∈ U, ∃ i, x ∈ E i) (h : ∀ i, μ.real (E i) ≤ r) : μ.real U ≤ Fintype.card ι * r := by
  classical
  have hh : U ⊆ ⋃ i ∈ (Finset.univ : Finset ι), E i := by
    intro x hx; obtain ⟨i,hi⟩ := hU x hx; exact Set.mem_iUnion₂.mpr ⟨i,by simp,hi⟩
  refine (measureReal_mono hh (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

lemma degree_prob (p : unitInterval) (hp : (p:ℝ) = 1024/n) (hn : 0<n) :
    (binomialRandom (Fin n) p).real {G : Graph n | ∃ x, k < (G.neighborSet x).ncard} ≤ n * (Real.exp 1024 / 2^k) := by
  classical
  conv_rhs => lhs; rw [← Fintype.card_fin n]
  refine union_bound (binomialRandom (Fin n) p) (fun x => {G : Graph n | k < (G.neighborSet x).ncard}) (fun G h => h) ?_
  intro x
  let T := (Finset.univ.erase x).image (fun y => s(x,y))
  have hT : T.card ≤ n := Finset.card_image_le.trans (by simpa using (Finset.card_le_univ (Finset.univ.erase x)))
  have hTs : ∀ e ∈ T, ¬e.IsDiag := by
    rintro e he; obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he; simpa using (Finset.ne_of_mem_erase hy).symm
  have hh' := tail p T hTs 2 (2^k) (by norm_num) (by positivity)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hh'.trans ?_)
  · intro G hx; change (2:ℝ)^k ≤ 2 ^ ((T : Set _) ∩ G.edgeSet).ncard
    apply pow_le_pow_right₀ (by norm_num); refine (le_of_lt hx).trans ?_
    rw [← Set.ncard_image_of_injective (s := G.neighborSet x) (f := fun y => s(x,y)) (fun _ _ => Sym2.congr_right.mp)]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨y,hy,rfl⟩; refine ⟨Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨?_,by simp⟩,rfl⟩,hy⟩; exact (show G.Adj x y from hy).ne.symm
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr; rw [hp]; norm_num; refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (by positivity)).trans ?_; rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
lemma family_prob {ι : Type*} [Fintype ι] (S : ι → Set (Edge n)) (hs : ∀ i, ∀ e ∈ S i, ¬e.IsDiag)
    (p : unitInterval) (B z : ℕ) (hz : 1 ≤ z) :
    (binomialRandom (Fin n) p).real {G : Graph n | ∃ i, (S i).ncard ≤ n*B ∧ 4*n ≤ (S i ∩ G.edgeSet).ncard} ≤ Fintype.card ι * (Real.exp ((n*B:ℕ)*(p:ℝ)*((z:ℝ)-1))/(z:ℝ)^(4*n)) := by
  classical
  refine union_bound (binomialRandom (Fin n) p) (fun i => {G : Graph n | (S i).ncard ≤ n*B ∧ 4*n ≤ (S i ∩ G.edgeSet).ncard}) (fun G h => h) ?_
  intro i
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  by_cases h : (S i).ncard ≤ n*B
  · have hh' := tail p (S i).toFinset (fun e he => hs i e (Set.mem_toFinset.mp he)) z ((z:ℝ)^(4*n)) (by linarith) (pow_pos (by linarith) _)
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hh'.trans ?_)
    · intro G hG; simp only [Set.mem_setOf_eq, Set.coe_toFinset]; exact pow_le_pow_right₀ hz' hG.2
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr; apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply mul_le_mul_of_nonneg_right _ p.2.1; rw [← Set.ncard_eq_toFinset_card']; exact_mod_cast h
  · simp [h]; positivity

def cross (s t : Finset (Fin n)) := (s ×ˢ t).image (fun p => s(p.1,p.2))
lemma cross_card (s t : Finset (Fin n)) (h : Disjoint s t) : (cross s t).card = s.card*t.card := by
  rw [cross, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain he | he := Sym2.eq_iff.mp he
  · exact Prod.ext he.1 he.2
  · exact (Finset.disjoint_left.mp h (Finset.mem_product.mp hab).1 (he.1 ▸ (Finset.mem_product.mp hcd).2)).elim
lemma cross_simple {s t : Finset (Fin n)} (hst : Disjoint s t) : ∀ e ∈ cross s t, ¬e.IsDiag := by
  intro e he; obtain ⟨⟨a,b⟩, h, rfl⟩ := Finset.mem_image.mp he
  simpa using (show a ≠ b by rintro rfl; exact Finset.disjoint_left.mp hst (Finset.mem_product.mp h).1 (Finset.mem_product.mp h).2)
def Robust (G : Graph n) (m : ℕ) : Prop := ∀ (s t : Finset (Fin n)), Disjoint s t → m ≤ s.card → m ≤ t.card → 4*n ≤ ((cross s t : Set _) ∩ G.edgeSet).ncard
lemma robust_prob (p : unitInterval) (hn : 8*m=n) (hn' : 2 ≤ n) (hp : (p : ℝ)=1024/n) :
    (binomialRandom (Fin n) p).real {G : Graph n | ¬Robust G m} ≤ 1/8 := by
  classical
  let E := fun q : Finset (Fin n) × Finset (Fin n) => {G : Graph n | Disjoint q.1 q.2 ∧ m ≤ q.1.card ∧ m ≤ q.2.card ∧ ((cross q.1 q.2 : Set _) ∩ G.edgeSet).ncard < 4*n}
  have h := union_bound (binomialRandom (Fin n) p) E (U := {G | ¬Robust G m}) (r := Real.exp (-(8:ℝ)*n) / (1/2)^(4*n)) (by
    intro G h; change ¬ ∀ _ _, _ → _ → _ → _ at h; push_neg at h; obtain ⟨s,t,ht⟩ := h; exact ⟨(s,t),ht⟩) (by
    rintro ⟨s,t⟩
    by_cases h : Disjoint s t ∧ m ≤ s.card ∧ m ≤ t.card
    · obtain ⟨hd,hs,ht⟩ := h
      have hh' := tail p (cross s t) (cross_simple hd) (1/2) ((1/2)^(4*n)) (by norm_num) (by positivity)
      refine (measureReal_mono (s₁ := E (s,t)) ?_ (measure_ne_top _ _)).trans (hh'.trans ?_)
      · intro G hG; exact pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hG.2.2.2.le
      · apply div_le_div_of_nonneg_right _ (by positivity); apply Real.exp_le_exp.mpr
        rw [cross_card s t hd, Nat.cast_mul, hp]
        have hnpos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
        have hst : (m:ℝ)*m ≤ (s.card:ℝ)*t.card := by exact_mod_cast Nat.mul_le_mul hs ht
        have hnm : (n:ℝ)=8*m := by exact_mod_cast hn.symm
        field_simp; rw [hnm] at *; nlinarith
    · have he : E (s,t) = ∅ := by ext; simp [E]; tauto
      rw [he]; simp; positivity)
  simp only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  refine h.trans ?_
  have h₁ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h₂ : Real.exp (-(8:ℝ)*n) = ((Real.exp 1)^8)⁻¹ ^ n := by
    rw [← Real.exp_nat_mul 1 8, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h₃ : (2*2:ℝ) * (((Real.exp 1)^8)⁻¹ / (1/2)^4) ≤ 1/4 := by
    have h' : (2:ℝ)^8 ≤ (Real.exp 1)^8 := by gcongr
    field_simp; nlinarith
  rw [h₂, pow_mul, ← div_pow, ← mul_pow, ← mul_pow]
  calc
    _ ≤ (1/4:ℝ)^n := pow_le_pow_left₀ (by positivity) h₃ _
    _ ≤ (1/4:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn'
    _ ≤ _ := by norm_num

lemma giant_is_comp (G : Graph n) [Nonempty (Fin n)] : ∃ v : Fin n, giantVerts G = (G.connectedComponentMk v).supp ∧ ∀ w : Fin n, (G.connectedComponentMk w).supp.ncard ≤ (giantVerts G).ncard := by
  classical
  let k := fun x : Fin n => (G.connectedComponentMk x).supp.ncard
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ k Finset.univ_nonempty
  let U := Finset.univ.filter (fun w => k w = k v)
  have hn : U.Nonempty := ⟨v, by simp [U]⟩
  let w := U.min' hn
  have hw : k w = k v := (Finset.mem_filter.mp (U.min'_mem hn)).2
  have hmax (u) : k u ≤ k w := hw ▸ hv u (Finset.mem_univ _)
  have hmin (u) (hu : k u = k w) : w ≤ u := U.min'_le _ (by simp [U, hu, hw])
  refine ⟨w, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨u, h₁, h₂, hx⟩
      have hu : k u = k w := le_antisymm (hmax _) (h₁ _)
      rwa [le_antisymm (h₂ w hu.symm) (hmin u hu)] at hx
    · intro hx; exact ⟨w, hmax, hmin, hx⟩
  · intro u
    refine (hmax u).trans (Set.ncard_le_ncard ?_); intro x hx; exact ⟨w,hmax,hmin,hx⟩
lemma giant_halves (G : Graph n) (hm : 0 < m) (hn : 8*m = n) (hr : Robust G m)
    (hmax : ∀ w, (G.connectedComponentMk w).supp.ncard ≤ (giantVerts G).ncard) :
    ∃ s t : Finset (Fin n), Disjoint s t ∧ m ≤ s.card ∧ m ≤ t.card ∧ ↑s ⊆ giantVerts G ∧ ↑t ⊆ giantVerts G := by
  classical
  let S := (giantVerts G).toFinset
  suffices hsize : 2*m ≤ S.card by
    obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq (show m ≤ S.card by omega)
    exact ⟨s, S \ s, Finset.disjoint_sdiff, hs.ge, by rw [Finset.card_sdiff_of_subset hsub]; omega, fun x hx => Set.mem_toFinset.mp (hsub hx), fun x hx => Set.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1⟩
  by_contra! hg
  let closed := fun s : Finset (Fin n) => ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s
  let F := Finset.univ.filter (fun s : Finset (Fin n) => closed s ∧ s.card ≤ 4*m)
  obtain ⟨s, hF, hMax⟩ := F.exists_max_image Finset.card (show F.Nonempty from ⟨∅, by simp [F, closed]⟩)
  obtain ⟨hc,hcsize⟩ := (Finset.mem_filter.mp hF).2
  have htc : m ≤ sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have hs : m ≤ s.card := by
    by_contra! hsmall
    have ht : sᶜ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x,hx⟩ := ht
    let c := G.connectedComponentMk x
    let u := c.supp.toFinset
    have hucard : u.card < 2*m := by
      have hi := hmax x
      simpa only [u, ← Set.ncard_eq_toFinset_card'] using lt_of_le_of_lt hi (by simpa only [S, ← Set.ncard_eq_toFinset_card'] using hg)
    have hF' : s ∪ u ∈ F := by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_, by have := Finset.card_union_le s u; omega⟩
      intro a ha b hab; rcases Finset.mem_union.mp ha with ha|ha
      · exact Finset.mem_union_left _ (hc a ha b hab)
      · exact Finset.mem_union_right _ (Set.mem_toFinset.mpr (c.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp ha) hab))
    have hlt : s.card < (s ∪ u).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => ?_⟩
      have hxu : x ∈ s ∪ u := Finset.mem_union_right _ (Set.mem_toFinset.mpr (show x ∈ c.supp from rfl))
      exact (Finset.mem_compl.mp hx) (heq ▸ hxu)
    exact hlt.not_ge (hMax _ hF')
  have h := hr s sᶜ (Finset.disjoint_left.mpr (fun _ hx hxc => Finset.mem_compl.mp hxc hx)) hs htc
  have he : (↑(cross s sᶜ) : Set _) ∩ G.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨he, hg⟩; obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_compl.mp (Finset.mem_product.mp hab).2) (hc a (Finset.mem_product.mp hab).1 b hg)
  rw [he, Set.ncard_empty] at h; omega

def Near (G : Graph n) (r : ℕ) (x : Fin n) : Set (Fin n) := {y | ∃ p : G.Walk x y, p.length ≤ r}
lemma near_card {G : Graph n} (h : ∀ v, (G.neighborSet v).ncard ≤ k) (r : ℕ) (x : Fin n) :
    (Near G r x).ncard ≤ (k+1)^r := by
  classical
  induction r generalizing x with
  | zero =>
    have he : Near G 0 x ⊆ {x} := by rintro y ⟨p,hp⟩; cases p <;> simp_all
    simpa using Set.ncard_le_ncard he
  | succ r ih =>
    let S := (G.neighborSet x).toFinset
    let B := fun y => (Near G r y).toFinset
    have he : (Near G (r+1) x).toFinset ⊆ insert x (S.biUnion B) := by
      intro y hy; obtain ⟨p,hp⟩ := Set.mem_toFinset.mp hy
      cases p with
      | nil => simp
      | @cons a b c hab p =>
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨_, Set.mem_toFinset.mpr hab, Set.mem_toFinset.mpr ⟨p, by simpa using hp⟩⟩
    rw [Set.ncard_eq_toFinset_card']
    refine (Finset.card_le_card he).trans ((Finset.card_insert_le ..).trans ?_)
    have hU := (Finset.card_biUnion_le (s := S) (t := B))
    have hsum := Finset.sum_le_sum (s := S) (fun i _ => show (B i).card ≤ (k+1)^r by simpa only [B, ← Set.ncard_eq_toFinset_card'] using ih i)
    have hs : S.card ≤ k := by simpa only [S, ← Set.ncard_eq_toFinset_card'] using h x
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    have hpos : 0 < (k+1)^r := by positivity
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_right ((k+1)^r) hs]
def Row (f : Fin n → Option W) (D : W → W → Prop) (x : Fin n) : Set (Fin n) := {y | x ≠ y ∧ ∃ a b, f x = some a ∧ f y = some b ∧ D a b}
def Allowed (f : Fin n → Option W) (D : W → W → Prop) : Set (Edge n) := {e | ∃ x y, e = s(x,y) ∧ y ∈ Row f D x}
lemma allowed_card {f : Fin n → Option W} {D : W → W → Prop} (h : ∀ x, (Row f D x).ncard ≤ m) : (Allowed f D).ncard ≤ n*m := by
  classical
  let E := fun x => (Row f D x).toFinset.image (fun y => s(x,y))
  have sub : (Allowed f D).toFinset ⊆ Finset.univ.biUnion E := by
    intro e he; obtain ⟨x,y,rfl,hy⟩ := Set.mem_toFinset.mp he
    exact Finset.mem_biUnion.mpr ⟨x, by simp, Finset.mem_image.mpr ⟨y,Set.mem_toFinset.mpr hy,rfl⟩⟩
  rw [Set.ncard_eq_toFinset_card']
  refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le ..).trans ?_)
  have H : ∀ x, (E x).card ≤ m := fun x => Finset.card_image_le.trans (by simpa only [← Set.ncard_eq_toFinset_card'] using h x)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => H i)
def Close (H : SimpleGraph W) (R : ℝ) (x y : W) : Prop := (H.dist x y : ℝ) ≤ R
lemma certificate {C L : ℝ} (hC : 1 ≤ C) (hd : C*(C+2*L) ≤ d)
    {G : Graph n} {H : SimpleGraph W} (hconn : (G.induce (giantVerts G)).Connected)
    (h : HasDistanceBounds (G.induce (giantVerts G)) H C L) (hdeg : ∀ v, (G.neighborSet v).ncard ≤ k)
    (s t : Finset (Fin n)) (hs : ↑s ⊆ giantVerts G) (ht : ↑t ⊆ giantVerts G)
    (hst : 4*n ≤ ((cross s t : Set _) ∩ G.edgeSet).ncard) :
    ∃ f : Fin n → Option W, (Allowed f (Close H (C+L))).ncard ≤ n*(k+1)^d ∧ 4*n ≤ (Allowed f (Close H (C+L)) ∩ G.edgeSet).ncard := by
  classical
  obtain ⟨g,hg⟩ := h
  let f := fun x => if hx : x ∈ giantVerts G then some (g ⟨x,hx⟩) else none
  refine ⟨f,allowed_card (fun x => ?_), hst.trans (Set.ncard_le_ncard ?_)⟩
  · refine (Set.ncard_le_ncard (t := Near G d x) ?_).trans (near_card hdeg d x)
    rintro y ⟨_,a,b,hx,hy,hab⟩
    by_cases h₁ : x ∈ giantVerts G <;> simp [f,h₁] at hx
    by_cases h₂ : y ∈ giantVerts G <;> simp [f,h₂] at hy
    subst a; subst b
    let u : giantVerts G := ⟨x,h₁⟩
    let v : giantVerts G := ⟨y,h₂⟩
    have hh := (hg u v).1
    change (H.dist (g u) (g v) : ℝ) ≤ C+L at hab
    have hh' : (((G.induce (giantVerts G)).dist u v : ℕ) : ℝ) / C ≤ C+2*L := by linarith [show (1 / C) * ((G.induce (giantVerts G)).dist u v : ℝ) = ((G.induce (giantVerts G)).dist u v : ℝ) / C by ring]
    have hdist : (G.induce (giantVerts G)).dist u v ≤ d := by
      exact_mod_cast (calc (((G.induce (giantVerts G)).dist u v : ℕ) : ℝ) ≤ (C+2*L)*C := (div_le_iff₀ (by linarith)).mp hh'
                       _ ≤ (d : ℝ) := by linarith only [hd])
    obtain ⟨p,hp⟩ := hconn.exists_walk_length_eq_dist u v
    let φ := (Embedding.induce (G := G) (giantVerts G)).toHom
    exact ⟨p.map φ,(Walk.length_map φ p).le.trans (hp.le.trans hdist)⟩
  · rintro e ⟨he,heG⟩; refine ⟨?_,heG⟩
    obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp he
    have hx := hs (Finset.mem_product.mp h).1
    have hy := ht (Finset.mem_product.mp h).2
    let u : giantVerts G := ⟨x,hx⟩
    let v : giantVerts G := ⟨y,hy⟩
    have ha : (G.induce (giantVerts G)).Adj u v := heG
    have hd₁ := dist_eq_one_iff_adj.mpr ha
    exact ⟨x,y,rfl,(show G.Adj x y from heG).ne,g u,g v,by simp [f,hx,u],by simp [f,hy,v],by simpa [Close,hd₁] using (hg u v).2⟩

lemma map_arith (n B z : ℕ) (hn : 16 ≤ n) (hz : n ≤ z^2) (hB : 1024*B*z ≤ n) (hz' : 1 ≤ z) :
    (n+1:ℝ)^n * (Real.exp ((n*B:ℕ)*(1024 / (n:ℝ))*((z:ℝ)-1)) / (z:ℝ)^(4*n)) ≤ 1/8 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have h₁ : ((n*B:ℕ):ℝ)*(1024 / (n:ℝ))*((z:ℝ)-1) ≤ n := by
    have ha : (1024:ℝ)*B*z ≤ n := by exact_mod_cast hB
    push_cast
    have hb : (n:ℝ)*B*(1024 / n) = 1024*B := by field_simp
    rw [hb]; nlinarith [show (0:ℝ) ≤ B by positivity]
  have h₂ : Real.exp ((n*B:ℕ)*(1024 / (n:ℝ))*((z:ℝ)-1)) ≤ 3^n := by
    refine (Real.exp_le_exp.mpr h₁).trans ?_
    rw [← mul_one (n:ℝ), Real.exp_nat_mul]; apply pow_le_pow_left₀ (Real.exp_pos _).le; exact Real.exp_one_lt_d9.le.trans (by norm_num)
  calc
    _ ≤ (n+1:ℝ)^n * (3^n / (z:ℝ)^(4*n)) := by gcongr
    _ = (((n+1:ℝ)*3) / (z:ℝ)^4)^n := by rw [pow_mul, div_pow, mul_pow]; ring
    _ ≤ (1/4:ℝ)^n := by
      apply pow_le_pow_left₀ (by positivity)
      have hh : n*n ≤ z^4 := by calc
        _ ≤ z^2*z^2 := Nat.mul_le_mul hz hz
        _ = _ := by ring
      have hh' : (n:ℝ)*n ≤ (z:ℝ)^4 := by exact_mod_cast hh
      have hn16 : (16:ℝ) ≤ n := by exact_mod_cast hn
      apply (div_le_iff₀ (by exact pow_pos (by exact_mod_cast (show 0 < z by omega)) _)).mpr; nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) - 16 by linarith) (show 0 ≤ (n:ℝ) by positivity)]
    _ ≤ (1/4:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ _ := by norm_num
lemma parameters (N d : ℕ) : ∃ k z n m : ℕ, N ≤ n ∧ 1024 ≤ n ∧ 8*m = n ∧ n ≤ z^2 ∧ 1024*(k+1)^d*z ≤ n ∧ 1 ≤ z ∧ (n:ℝ) * (Real.exp 1024 / 2^k) ≤ 1/8 := by
  let A := 1024*(N+1)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (d*2) (by norm_num : 1 < (2:ℝ))
  have hc := ht.const_mul ((A:ℝ)^2 * 2^(d*2) * Real.exp 1024)
  simp only [mul_zero] at hc
  obtain ⟨k,hk,hku⟩ := ((eventually_ge_atTop 1).and (hc.eventually_lt_const (by norm_num : (0:ℝ) < 1/8))).exists
  let B := (k+1)^d
  let z := A*B
  let n := z^2
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 1024 ≤ A := by dsimp [A]; omega
  have hz : A ≤ z := Nat.le_mul_of_pos_right _ hB
  have hN : N ≤ A := by dsimp [A]; omega
  have hzn : z ≤ n := by rw [show n=z*z by exact pow_two z]; exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨k,z,n,128*(N+1)*B*z,hN.trans (hz.trans hzn),hA.trans (hz.trans hzn),?_,le_rfl,?_,by omega,?_⟩
  · dsimp only [n,z,A]; ring
  · change 1024*B*z ≤ z^2; rw [pow_two]; exact Nat.mul_le_mul_right z (Nat.mul_le_mul_right B hA)
  · have hh : ((k:ℝ)+1)^d ≤ ((2:ℝ)*k)^d := by gcongr; exact_mod_cast (by omega : k+1 ≤ 2*k)
    refine le_trans ?_ hku.le
    dsimp only [n,z,B]; push_cast
    calc
      _ ≤ ((A:ℝ) * ((2:ℝ)*k)^d)^2 * (Real.exp 1024 / 2^k) := by gcongr
      _ = _ := by simp only [pow_mul, mul_pow]; ring

lemma bound {z : ℕ} {C L : ℝ} (hC : 1 ≤ C) (hd : C*(C+2*L) ≤ d) (hn : 1024 ≤ n) (hm : 8*m=n) (hz : n ≤ z^2) (hB : 1024*(k+1)^d*z ≤ n) (hz' : 1 ≤ z) (hh : (n:ℝ) * (Real.exp 1024 / 2^k) ≤ 1/8) (p : unitInterval) (hp : (p:ℝ)=1024/n) (H : Graph n) :
    (binomialRandom (Fin n) p).real ((fun G => (G,H)) ⁻¹' {g | Good C L g}) ≤ 3/8 := by
  classical
  let B := (k+1)^d
  let S := fun f : Fin n → Option (giantVerts H) => Allowed f (Close (Giant H) (C+L))
  let U := {G : Graph n | ∃ i, (S i).ncard ≤ n*B ∧ 4*n ≤ (S i ∩ G.edgeSet).ncard}
  have hprob := family_prob S (by rintro f e ⟨x,y,rfl,hxy⟩; simpa using hxy.1) p B z hz'
  have hcard : Fintype.card (giantVerts H) ≤ n := by simpa using Fintype.card_subtype_le (fun x => x ∈ giantVerts H)
  rw [hp, Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hprob
  have harith := map_arith n B z (by omega) hz hB hz'
  have hU : (binomialRandom (Fin n) p).real U ≤ 1/8 := hprob.trans (le_trans (by gcongr) harith)
  let A := {G : Graph n | ¬Robust G m}
  let D := {G : Graph n | ∃ x, k < (G.neighborSet x).ncard}
  have hrob := robust_prob p hm (by omega) hp
  have hdeg := (degree_prob p hp (by omega)).trans hh
  have hsub : ((fun G => (G,H)) ⁻¹' {g | Good C L g}) ⊆ A ∪ D ∪ U := by
    intro G hg; by_cases hr : Robust G m
    · by_cases hgd : ∀ x, (G.neighborSet x).ncard ≤ k
      · haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        obtain ⟨v,hv,hmax⟩ := giant_is_comp G
        obtain ⟨s,t,hdis,hsc,htc,hs,ht⟩ := giant_halves G (by omega) hm hr hmax
        have hconn : (G.induce (giantVerts G)).Connected := hv ▸ (G.connectedComponentMk v).connected_toSimpleGraph
        exact Or.inr (certificate hC hd hconn hg.1 hgd s t hs ht (hr s t hdis hsc htc))
      · push_neg at hgd; exact Or.inl (Or.inr hgd)
    · exact Or.inl (Or.inl hr)
  have hu := (measureReal_mono (μ := binomialRandom (Fin n) p) hsub (measure_ne_top _ _)).trans (measureReal_union_le ..)
  have hu' := measureReal_union_le (μ := binomialRandom (Fin n) p) A D
  linarith
lemma product_small {n : ℕ} (μ : Measure (Graph n)) [IsProbabilityMeasure μ] (S : Set (Graph n × Graph n)) (a : ℝ) (ha : 0 ≤ a)
    (hs : ∀ H, μ.real ((fun G => (G,H)) ⁻¹' S) ≤ a) : (μ.prod μ).real S ≤ a := by
  classical
  letI : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun G => measurableEmbedding_edgeSet.measurableSet_image.mp ((Set.toFinite _).measurableSet)⟩
  have hms := (Set.toFinite S).measurableSet
  apply (ENNReal.toReal_le_of_le_ofReal ha); rw [Measure.prod_apply_symm hms]
  have h := lintegral_mono (μ := μ) (g := fun _ => ENNReal.ofReal a) (fun H => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ha).mpr (hs H))
  simpa using h
end FirstMoment
open FirstMoment

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145386.main) := by
  intro h
  obtain ⟨C,L,hC,hL,ht⟩ := h 1024 (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_const_lt (by norm_num : (1/2:ℝ)<1))
  obtain ⟨d,hd⟩ := exists_nat_ge (C*(C+2*L))
  obtain ⟨k,z,n,m,hn,hn',hm,hz,hB,hz',hh⟩ := parameters N d
  let p := Set.projIcc (0:ℝ) 1 zero_le_one (1024/n)
  have hp : (p:ℝ) = 1024/n := by
    have hnpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have hmem : (1024/(n:ℝ)) ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hnpos).mpr (by exact_mod_cast hn')⟩
    simp only [p, Set.projIcc_of_mem zero_le_one hmem]
  have hsm := product_small (binomialRandom (Fin n) p) {g | Good C L g} (3/8) (by norm_num) (FirstMoment.bound hC hd hn' hm hz hB hz' hh p hp)
  have hg := hN n hn
  change (1/2:ℝ) < ((binomialRandom (Fin n) p).prod (binomialRandom (Fin n) p)).real {g | Good C L g} at hg
  linarith