import OMAStatements.S_arxiv_1811_01800

open OMA.S_arxiv_1811_01800 Filter
open scoped BigOperators Topology

namespace OMA

lemma expSumLe (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    (∑ j ∈ Finset.range N, x ^ j / (j.factorial : ℝ)) ≤ Real.exp x := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at h
  exact (h.summable.sum_le_tsum _ (fun i _ => by positivity)).trans_eq h.tsum_eq

lemma tailHalf {D : ℕ} (hD : 2 ≤ D) {x : ℝ} (hx : 3*(D:ℝ) ≤ x) :
    (1/2:ℝ) ≤ poissonTail D x := by
  have hn : 0 ≤ x := le_trans (by positivity) hx
  have hh : (∑ j ∈ Finset.range D, x ^ j / (j.factorial : ℝ)) ≤
       (2:ℝ)^D * Real.exp (x/2) := by
    calc
      _ ≤ ∑ j ∈ Finset.range D, (2:ℝ)^D * ((x/2)^j / (j.factorial:ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ D := (Finset.mem_range.mp hj).le
        calc
          _ = (2:ℝ)^j * ((x/2)^j / (j.factorial:ℝ)) := by
            rw [← mul_div_assoc, ← mul_pow, show (2:ℝ)*(x/2) = x by ring]
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj') (by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (expSumLe _ (by positivity) _) (by positivity)
  have h2 : (2:ℝ)^D ≤ Real.exp (D:ℝ) := by
    conv_rhs => rw [show (D:ℝ) = (D:ℝ)*1 by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    linarith [Real.add_one_le_exp 1]
  have h3 : Real.exp (-x) * ((2:ℝ)^D * Real.exp (x/2)) ≤ 1/2 := by
    calc
      _ ≤ Real.exp (-x) * (Real.exp (D:ℝ) * Real.exp (x/2)) := by gcongr
      _ = Real.exp ((D:ℝ) - x/2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-1) := by
        have hD' : (2:ℝ) ≤ D := by exact_mod_cast hD
        exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<1/2)]
        norm_num
        linarith [Real.add_one_le_exp 1]
  unfold poissonTail
  linarith [((mul_le_mul_of_nonneg_left hh (Real.exp_nonneg (-x))).trans h3)]

lemma tailFixed {D : ℕ} (hD : 2 ≤ D) {c : ℝ} (hc : 6*(D:ℝ) ≤ c) :
    ∃ p ∈ Set.Ioc (0 : ℝ) 1, p = poissonTail D (c * p) := by
  let f := fun p : ℝ => poissonTail D (c*p)-p
  have hf : Continuous f := by unfold f poissonTail; fun_prop
  have ha : 0 ≤ f (1/2) := by
    have h := tailHalf hD (x := c*(1/2)) (by linarith)
    dsimp [f]; linarith
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  have hb : f 1 ≤ 0 := by
    dsimp [f, poissonTail]
    have hs : 0 ≤ Real.exp (-(c*1)) * ∑ j ∈ Finset.range D, (c*1)^j / (j.factorial:ℝ) := by positivity
    linarith
  obtain ⟨p,hp,hz⟩ := intermediate_value_Icc' (show (1/2:ℝ) ≤ 1 by norm_num) hf.continuousOn ⟨hb,ha⟩
  exact ⟨p,⟨by linarith [hp.1], hp.2⟩, by dsimp [f] at hz; linarith⟩

lemma critBound {D : ℕ} (hD : 2 ≤ D) : criticalDensity D ≤ 6*(D:ℝ) := by
  apply csSup_le
  · refine ⟨1/2, by norm_num, ?_⟩
    rintro ⟨p,hp,h⟩
    have hp' : 0 < p := hp.1
    have hs : 1 ≤ ∑ j ∈ Finset.range D, ((1/2:ℝ)*p)^j / (j.factorial:ℝ) := by
      have hh := Finset.single_le_sum (f := fun j => ((1/2:ℝ)*p)^j / (j.factorial:ℝ))
        (fun j (_ : j ∈ Finset.range D) => by positivity) (Finset.mem_range.mpr (show 0 < D by omega))
      simpa using hh
    have hx := mul_le_mul_of_nonneg_left hs (Real.exp_nonneg (-((1/2:ℝ)*p)))
    have hg := Real.add_one_le_exp (-((1/2:ℝ)*p))
    unfold poissonTail at h
    linarith only [h, hp', hg, hx]
  · rintro c ⟨_,hh⟩
    exact le_of_not_gt fun hc => hh (tailFixed hD hc.le)

section

variable {E : Type} [Fintype E] [DecidableEq E]

lemma fin_disjoint_compl (S : Finset E) : Disjoint S Sᶜ :=
  Finset.disjoint_left.mpr fun _ h1 h2 => Finset.mem_compl.mp h2 h1

def mass (p : ℝ) (R G : Finset E) : ℝ :=
  if R ⊆ G then p ^ (G \ R).card * (1-p) ^ Gᶜ.card else 0

lemma mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (R G : Finset E) :
    0 ≤ mass p R G := by unfold mass; split_ifs <;> positivity

lemma mass_null {n : ℕ} (p : ℝ) (G : Graph n) : mass p ∅ G = nullMass p G := by
  simp [mass, nullMass, Finset.card_compl]

lemma mass_cond {D h n : ℕ} (p : ℝ) (f : Planting D h n) (G : Graph n) :
    mass p (plantedEdges f) G = conditionalMass p f G := by
  simp [mass, conditionalMass, Finset.card_compl]

noncomputable def avg (p : ℝ) (R : Finset E) (S : Finset (Finset E)) : ℝ :=
  ∑ G ∈ S, mass p R G

lemma mass_moment (p a : ℝ) (R P T : Finset E) (hd : Disjoint P T)
    (hr : Disjoint R T) (hp : Disjoint R P) :
    (∑ G : Finset E, (if P ⊆ G then mass p R G * a ^ (G ∩ T).card else 0)) =
       p ^ P.card * (1 + p*(a-1)) ^ T.card := by
  classical
  let f : E → ℝ := fun e => (if e ∈ R then 1 else p) * (if e ∈ T then a else 1)
  let g : E → ℝ := fun e => if e ∈ R ∪ P then 0 else 1-p
  have hprod (G : Finset E) : (∏ e ∈ G, f e) * ∏ e ∈ Gᶜ, g e =
      if P ⊆ G then mass p R G * a ^ (G ∩ T).card else 0 := by
    by_cases H : R ∪ P ⊆ G
    · obtain ⟨hR,hP⟩ := Finset.union_subset_iff.mp H
      have hG : ∀ e ∈ Gᶜ, g e = 1-p := fun e he => if_neg (fun he' => Finset.mem_compl.mp he (H he'))
      have hF : (G.filter fun e => e ∉ R) = G \ R := by ext e; simp
      have fprod : (∏ e ∈ G, f e) = p^(G \ R).card * a^(G ∩ T).card := by
        dsimp only [f]
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_ite, Finset.prod_const, one_pow, one_mul, mul_one, hF, Finset.filter_mem_eq_inter]
      rw [fprod, Finset.prod_congr rfl hG, Finset.prod_const, if_pos hP, mass, if_pos hR]
      ring
    · have hg : ∃ e ∈ R ∪ P, e ∉ G := by simpa [Finset.subset_iff] using H
      obtain ⟨e,he,hG⟩ := hg
      rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hG) (show g e = 0 from if_pos he), mul_zero]
      by_cases hP : P ⊆ G
      · have hR : ¬ R ⊆ G := fun hR => H (Finset.union_subset hR hP)
        simp [hP,mass,hR]
      · simp [hP]
  simp_rw [← hprod]
  rw [← Fintype.prod_add]
  have hfg (e : E) : f e + g e = (if e ∈ P then p else 1) * (if e ∈ T then 1 + p*(a-1) else 1) := by
    by_cases he : e ∈ R
    · simp [f,g,he, fun ht => Finset.disjoint_left.mp hr he ht, fun hP => Finset.disjoint_left.mp hp he hP]
    by_cases hP : e ∈ P
    · simp [f,g,he,hP, fun ht => Finset.disjoint_left.mp hd hP ht]
    by_cases ht : e ∈ T <;> simp [f,g,he,hP,ht] <;> ring
  simp_rw [hfg]
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_const]

lemma markov {p t x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (R P T : Finset E)
    (hd : Disjoint P T) (hr : Disjoint R T) (hP : Disjoint R P) (S : Finset (Finset E))
    (hs : ∀ G ∈ S, P ⊆ G ∧ t*x ≤ t*((G ∩ T).card:ℝ)) :
      avg p R S ≤ p^P.card * Real.exp ((T.card:ℝ)*p*(Real.exp t-1)-t*x) := by
  classical
  have hh : avg p R S * Real.exp (t*x) ≤ p^P.card * (1+p*(Real.exp t-1))^T.card := by
    rw [← mass_moment p (Real.exp t) R P T hd hr hP, avg, Finset.sum_mul]
    calc
      _ ≤ ∑ G ∈ S, (if P ⊆ G then mass p R G * Real.exp t ^ (G ∩ T).card else 0) := by
        apply Finset.sum_le_sum
        intro G hG
        rw [if_pos (hs G hG).1, ← Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hs G hG).2])) (mass_nonneg hp hp' R G)
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro G _ _
        split_ifs <;> first | exact le_rfl | exact mul_nonneg (mass_nonneg hp hp' R G) (by positivity)
  have hb : (1+p*(Real.exp t-1))^T.card ≤ Real.exp ((T.card:ℝ)*p*(Real.exp t-1)) := by
    rw [mul_assoc, Real.exp_nat_mul]
    apply pow_le_pow_left₀ _ (by simpa only [add_comm] using Real.add_one_le_exp (p*(Real.exp t-1)))
    nlinarith [mul_nonneg hp (Real.exp_nonneg t)]
  apply (le_div_iff₀ (Real.exp_pos (t*x))).2 at hh
  apply hh.trans
  rw [Real.exp_sub, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (pow_nonneg hp _)) (by positivity)

lemma avg_total (p : ℝ) (R : Finset E) (S : Finset (Finset E)) : avg p R S + avg p R Sᶜ = 1 := by
  have h : (∑ G : Finset E, mass p R G) = 1 := by
    simpa using mass_moment p 1 R ∅ ∅ (by simp) (by simp) (by simp)
  unfold avg
  rw [← Finset.sum_union (fin_disjoint_compl S), Finset.union_compl]
  exact h

lemma avg_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (R : Finset E) (S B : Finset (Finset E))
    (h : ∀ G ∈ S, R ⊆ G → G ∈ B) : avg p R S ≤ avg p R B := by
  classical
  have he : avg p R S = avg p R (S.filter fun G => R ⊆ G) := by
    unfold avg
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro G _
    by_cases hh : R ⊆ G <;> simp [hh, mass]
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun G hG => h G (Finset.mem_filter.mp hG).1 (Finset.mem_filter.mp hG).2)
    (fun G _ _ => mass_nonneg hp hp' R G)

lemma avg_union {F : Type} [Fintype F] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (R : Finset E)
    (A : F → Finset (Finset E)) : avg p R (Finset.univ.biUnion A) ≤ ∑ f, avg p R (A f) := by
  classical
  have he (S : Finset (Finset E)) : avg p R S = ∑ G : Finset E, if G ∈ S then mass p R G else 0 := by
    unfold avg
    rw [← Finset.sum_filter]
    congr 1
    ext G
    simp
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro G _
  have hn (f : F) : 0 ≤ (if G ∈ A f then mass p R G else 0) := by
    split_ifs <;> first | exact le_rfl | exact mass_nonneg hp hp' R G
  by_cases h : G ∈ Finset.univ.biUnion A
  · rw [if_pos h]
    obtain ⟨f,hf,hm⟩ := Finset.mem_biUnion.mp h
    have hh := Finset.single_le_sum (fun f (_ : f ∈ Finset.univ) => hn f) hf
    rwa [if_pos hm] at hh
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun f _ => hn f)

end

lemma test_lower {D h n : ℕ} {c : ℝ} (hn : treeSize D h ≤ n) (S : Finset (Graph n))
    (hq : avg (c/n) ∅ S ≤ 1/4)
    (hp : ∀ f : Planting D h n, avg (c/n) (plantedEdges f) Sᶜ ≤ 1/4) :
      1/4 ≤ detectionDistance D h n c := by
  classical
  let p : ℝ := c/n
  let F := Planting D h n
  have : Nonempty F := ⟨Fin.castLEEmb hn⟩
  have hcard : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have ha : (3/4:ℝ) ≤ ∑ G ∈ S, alternativeMass D h p G := by
    have he : (∑ G ∈ S, alternativeMass D h p G) = (∑ f : F, avg p (plantedEdges f) S) / (Fintype.card F : ℝ) := by
      simp only [alternativeMass, div_eq_mul_inv, ← Finset.sum_mul, avg, mass_cond]
      rw [Finset.sum_comm]
    rw [he, le_div_iff₀ hcard]
    calc
      _ = ∑ _f : F, (3/4:ℝ) := by simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro f _
        linarith [avg_total p (plantedEdges f) S, hp f]
  change 1/4 ≤ (∑ G : Graph n, |alternativeMass D h p G - nullMass p G|) / 2
  have hb : ∑ G ∈ S, (alternativeMass D h p G - nullMass p G) ≤
      ∑ G : Graph n, |alternativeMass D h p G - nullMass p G| := by
    exact (Finset.sum_le_sum fun G (_ : G ∈ S) => le_abs_self _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => abs_nonneg _))
  rw [Finset.sum_sub_distrib, ← show avg p ∅ S = ∑ G ∈ S, nullMass p G by simp [avg, mass_null]] at hb
  linarith

def edge {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  if h' : u < v then ⟨(u,v),h'⟩ else ⟨(v,u), lt_of_le_of_ne (le_of_not_gt h') (Ne.symm h)⟩

lemma edge_or {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    ((edge u v h).val.1 = u ∧ (edge u v h).val.2 = v) ∨
    ((edge u v h).val.1 = v ∧ (edge u v h).val.2 = u) := by
  unfold edge
  split <;> simp

lemma edge_eq {n : ℕ} {u v : Fin n} {h : u ≠ v} {e : Edge n} :
    edge u v h = e ↔ (u = e.val.1 ∧ v = e.val.2) ∨ (u = e.val.2 ∧ v = e.val.1) := by
  constructor
  · rintro rfl
    rcases edge_or u v h with h | h
    · exact Or.inl ⟨h.1.symm,h.2.symm⟩
    · exact Or.inr ⟨h.2.symm,h.1.symm⟩
  · obtain ⟨⟨a,b⟩,hab⟩ := e
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · simp [edge,hab]
    · simp [edge, not_lt_of_ge hab.le]

lemma edge_eq_edge {n : ℕ} {u v a b : Fin n} {h : u ≠ v} {ha : a ≠ b}
    (he : edge u v h = edge a b ha) : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have he' := edge_eq.mp he
  rcases edge_or a b ha with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] at he'
  · exact he'
  · exact he'.symm

noncomputable def cut {n : ℕ} (U W : Finset (Fin n)) : Graph n := by
  classical
  exact Finset.univ.filter fun e => (e.val.1 ∈ U ∧ e.val.2 ∈ W) ∨ (e.val.2 ∈ U ∧ e.val.1 ∈ W)

lemma mem_cut {n : ℕ} {U W : Finset (Fin n)} {e : Edge n} :
    e ∈ cut U W ↔ (e.val.1 ∈ U ∧ e.val.2 ∈ W) ∨ (e.val.2 ∈ U ∧ e.val.1 ∈ W) := by
  classical simp [cut]

lemma edge_cut {n : ℕ} {U W : Finset (Fin n)} {u v : Fin n} {h : u ≠ v} :
    edge u v h ∈ cut U W ↔ (u ∈ U ∧ v ∈ W) ∨ (v ∈ U ∧ u ∈ W) := by
  rw [mem_cut]
  rcases edge_or u v h with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · rw [hu,hv]
  · rw [hu,hv, or_comm]

lemma cut_card {n : ℕ} {U W : Finset (Fin n)} (hd : Disjoint U W) : (cut U W).card = U.card * W.card := by
  classical
  rw [← Finset.card_product]
  have hne (uv : Fin n × Fin n) (h : uv ∈ U ×ˢ W) : uv.1 ≠ uv.2 := by
    intro he
    have hm := Finset.mem_product.mp h
    exact Finset.disjoint_left.mp hd hm.1 (he ▸ hm.2)
  symm
  apply Finset.card_bij (fun uv h => edge uv.1 uv.2 (hne uv h))
  · intro uv h
    exact edge_cut.mpr (Or.inl (Finset.mem_product.mp h))
  · intro uv hu ab ha he
    rcases edge_eq_edge he with hh | hh
    · exact Prod.ext hh.1 hh.2
    · exact (Finset.disjoint_left.mp hd (Finset.mem_product.mp hu).1 (hh.1 ▸ (Finset.mem_product.mp ha).2)).elim
  · intro e he
    rcases mem_cut.mp he with h | h
    · exact ⟨e.val, Finset.mem_product.mpr h, edge_eq.mpr (Or.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨e.val.swap, Finset.mem_product.mpr h, edge_eq.mpr (Or.inr ⟨rfl,rfl⟩)⟩

def verts {n m : ℕ} (f : Fin m ↪ Fin n) : Finset (Fin n) := Finset.univ.map f

@[simp] lemma mem_verts {n m : ℕ} (f : Fin m ↪ Fin n) (v : Fin n) :
    v ∈ verts f ↔ ∃ i, f i = v := by simp [verts]

@[simp] lemma verts_card {n m : ℕ} (f : Fin m ↪ Fin n) : (verts f).card = m := by simp [verts]

lemma consecutive_ne {n k : ℕ} (f : Fin (k+1) ↪ Fin n) (i : Fin k) : f i.castSucc ≠ f i.succ := by
  intro h
  have he := congrArg Fin.val (f.injective h)
  simp at he

noncomputable def path {n k : ℕ} (f : Fin (k+1) ↪ Fin n) : Graph n := by
  classical
  exact Finset.univ.image fun i : Fin k => edge (f i.castSucc) (f i.succ) (consecutive_ne f i)

lemma path_card {n k : ℕ} (f : Fin (k+1) ↪ Fin n) : (path f).card = k := by
  classical
  unfold path
  rw [Finset.card_image_of_injective]
  · simp
  intro i j he
  rcases edge_eq_edge he with h | h
  · exact Fin.ext (congrArg (fun x : Fin (k+1) => x.val) (f.injective h.1))
  · have h₁ := congrArg Fin.val (f.injective h.1)
    have h₂ := congrArg Fin.val (f.injective h.2)
    simp at h₁ h₂
    omega

noncomputable def extCut {n m : ℕ} (f : Fin m ↪ Fin n) : Graph n := cut (verts f) (verts f)ᶜ

lemma path_cut {n k : ℕ} (f : Fin (k+1) ↪ Fin n) : Disjoint (path f) (extCut f) := by
  classical
  rw [Finset.disjoint_left]
  intro e he hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  have h₁ : f i.castSucc ∈ verts f := (mem_verts _ _).mpr ⟨_,rfl⟩
  have h₂ : f i.succ ∈ verts f := (mem_verts _ _).mpr ⟨_,rfl⟩
  change _ ∈ cut (verts f) (verts f)ᶜ at hc
  simp only [edge_cut,Finset.mem_compl,h₁,h₂,not_true_eq_false,and_false,or_self] at hc

def beginLevel (D i : ℕ) := ∑ j ∈ Finset.range i, D^j

lemma begin_add (D i : ℕ) : beginLevel D (i+1) = beginLevel D i + D^i := Finset.sum_range_succ _ _

lemma begin_succ (D i : ℕ) : beginLevel D (i+1) = D * beginLevel D i + 1 := by
  induction i with
  | zero => simp [beginLevel]
  | succ i ih =>
    calc
      _ = beginLevel D (i+1) + D^(i+1) := begin_add D (i+1)
      _ = D * beginLevel D i + 1 + D^(i+1) := congrArg (· + D^(i+1)) ih
      _ = _ := by rw [begin_add D i, pow_succ]; ring

lemma begin_mono (D : ℕ) (hD : 0 < D) : StrictMono (beginLevel D) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [begin_add]
  have hp : 0 < D^i := by positivity
  omega

def axis {D k : ℕ} (hD : 0 < D) : Fin (k+1) ↪ Fin (treeSize D (k+1)) where
  toFun i := ⟨beginLevel D i, begin_mono D hD (by omega)⟩
  inj' i j e := Fin.ext ((begin_mono D hD).injective (congrArg Fin.val e))

lemma tooth_lt {D k : ℕ} (hD : 2 ≤ D) (i : Fin (k+1)) (j : Fin (D-1)) :
    beginLevel D (i.val+1) + j.val+1 < beginLevel D (i.val+2) := by
  have hp : D ≤ D^(i.val+1) := by
    simpa using (pow_le_pow_right' (show 1 ≤ D by omega) (show 1 ≤ i.val+1 by omega))
  calc
    _ < beginLevel D (i.val+1) + D^(i.val+1) := by omega
    _ = _ := (begin_add D (i.val+1)).symm

def tooth {D k : ℕ} (hD : 2 ≤ D) (i : Fin (k+1)) (j : Fin (D-1)) : Fin (treeSize D (k+1)) :=
  ⟨beginLevel D (i.val+1) + j.val+1, lt_of_lt_of_le (tooth_lt hD i j)
    ((begin_mono D (by omega)).monotone (show i.val + 2 ≤ k+2 by omega))⟩

lemma tooth_ne_axis {D k : ℕ} (hD : 2 ≤ D) (i l : Fin (k+1)) (j : Fin (D-1)) :
    tooth hD i j ≠ axis (by omega) l := by
  intro e
  have he := congrArg Fin.val e
  change beginLevel D (i.val+1) + j.val+1 = beginLevel D l.val at he
  have hm := (begin_mono D (by omega : 0 < D)).monotone
  by_cases hh : l.val ≤ i.val+1
  · have := hm hh
    omega
  · have hv := hm (show i.val+2 ≤ l.val by omega)
    have hlt := tooth_lt hD i j
    omega

lemma parent_bounds {D K : ℕ} {i j : Fin K} (hD : 0 < D)
    (h1 : D*i.val < j.val) (h2 : j.val ≤ D*i.val+D) : parentOf D i j := by
  refine ⟨by omega, ?_⟩
  symm
  apply (Nat.div_eq_iff hD).mpr
  rw [Nat.mul_comm i.val D]
  omega

lemma mk_planted {D h n : ℕ} (f : Planting D h n) {i j : Fin (treeSize D h)}
    (hp : parentOf D i j) (he : f i ≠ f j) : edge (f i) (f j) he ∈ plantedEdges f := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i,j,hp,?_⟩
  exact edge_eq.mp rfl

lemma planted_inside {D h n : ℕ} (f : Planting D h n) {e : Edge n} (he : e ∈ plantedEdges f) :
    e.val.1 ∈ verts f ∧ e.val.2 ∈ verts f := by
  classical
  obtain ⟨_,i,j,_,hf | hf⟩ := Finset.mem_filter.mp he
  · exact ⟨(mem_verts _ _).mpr ⟨i,hf.1⟩, (mem_verts _ _).mpr ⟨j,hf.2⟩⟩
  · exact ⟨(mem_verts _ _).mpr ⟨j,hf.2⟩, (mem_verts _ _).mpr ⟨i,hf.1⟩⟩

def axisPlace {D k n : ℕ} (hD : 2 ≤ D) (f : Planting D (k+1) n) : Fin (k+1) ↪ Fin n :=
  (axis (by omega)).trans f

lemma axis_sub {D k n : ℕ} (hD : 2 ≤ D) (f : Planting D (k+1) n) : verts (axisPlace hD f) ⊆ verts f := by
  intro v hv
  obtain ⟨i,rfl⟩ := (mem_verts _ v).mp hv
  exact (mem_verts f _).mpr ⟨axis (by omega) i, rfl⟩

lemma path_planted {D k n : ℕ} (hD : 2 ≤ D) (f : Planting D (k+1) n) :
    path (axisPlace hD f) ⊆ plantedEdges f := by
  classical
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  apply mk_planted
  apply parent_bounds (by omega)
  · change D * beginLevel D i.val < beginLevel D (i.val+1)
    rw [begin_succ]
    omega
  · change beginLevel D (i.val+1) ≤ D * beginLevel D i.val + D
    rw [begin_succ]
    omega

set_option maxHeartbeats 1000000 in
lemma plant_comb {D k n : ℕ} (hD : 2 ≤ D) (f : Planting D (k+1) n) (G : Graph n)
    (hG : plantedEdges f ⊆ G) :
    let a := axisPlace hD f
    (G ∩ cut (verts a) (verts f)ᶜ).card + (k+1)*(D-1) ≤ (G ∩ extCut a).card := by
  classical
  let a := axisPlace hD f
  change (G ∩ cut (verts a) (verts f)ᶜ).card + (k+1)*(D-1) ≤ (G ∩ extCut a).card
  have hb (i : Fin (k+1)) (j : Fin (D-1)) : f (tooth hD i j) ∉ verts a := by
    intro h
    obtain ⟨l,hl⟩ := (mem_verts a _).mp h
    exact tooth_ne_axis hD i l j (f.injective hl.symm)
  have ain (i : Fin (k+1)) : a i ∈ verts a := (mem_verts a _).mpr ⟨i,rfl⟩
  let b := fun ij : Fin (k+1) × Fin (D-1) => edge (a ij.1) (f (tooth hD ij.1 ij.2))
    (fun e => hb ij.1 ij.2 (e ▸ ain ij.1))
  let B := Finset.univ.image b
  let C := cut (verts a) (verts f)ᶜ
  have hsub : verts a ⊆ verts f := axis_sub hD f
  have hbcard : B.card = (k+1)*(D-1) := by
    unfold B
    rw [Finset.card_image_of_injective]
    · simp
    intro ⟨i,j⟩ ⟨l,j'⟩ hh
    rcases edge_eq_edge hh with h | h
    · have hil : i = l := a.injective h.1
      subst l
      have hj := congrArg Fin.val (f.injective h.2 : tooth hD i j = tooth hD i j')
      change beginLevel D (i.val+1) + j.val+1 = beginLevel D (i.val+1)+j'.val+1 at hj
      have he : j = j' := Fin.ext (by omega)
      subst j'
      rfl
    · exact (hb l j' (h.1 ▸ ain i)).elim
  have hBg : B ⊆ plantedEdges f := by
    intro e he
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp he
    apply mk_planted
    apply parent_bounds (by omega)
    · change D * beginLevel D i.val < beginLevel D (i.val+1) + j.val+1
      rw [begin_succ]
      omega
    · change beginLevel D (i.val+1) + j.val+1 ≤ D * beginLevel D i.val + D
      rw [begin_succ]
      omega
  have hd : Disjoint (G ∩ C) B := by
    rw [Finset.disjoint_left]
    intro e he he'
    have h := planted_inside f (hBg he')
    rcases mem_cut.mp (Finset.mem_inter.mp he).2 with hc | hc
    · exact Finset.mem_compl.mp hc.2 h.2
    · exact Finset.mem_compl.mp hc.2 h.1
  have he : (G ∩ C) ∪ B ⊆ G ∩ extCut a := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨hg,hc⟩ := Finset.mem_inter.mp he
      refine Finset.mem_inter.mpr ⟨hg,mem_cut.mpr ?_⟩
      rcases mem_cut.mp hc with h | h
      · exact Or.inl ⟨h.1,Finset.mem_compl.mpr (fun hx => Finset.mem_compl.mp h.2 (hsub hx))⟩
      · exact Or.inr ⟨h.1,Finset.mem_compl.mpr (fun hx => Finset.mem_compl.mp h.2 (hsub hx))⟩
    · refine Finset.mem_inter.mpr ⟨hG (hBg he), ?_⟩
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp he
      exact edge_cut.mpr (Or.inl ⟨ain i, Finset.mem_compl.mpr (hb i j)⟩)
  have hh := Finset.card_le_card he
  rw [Finset.card_union_of_disjoint hd, hbcard] at hh
  exact hh

abbrev cd : ℕ := 2^24
abbrev cb : ℕ := 2^100
abbrev rate : ℝ := 8*(cd : ℝ)

lemma exp_up : Real.exp (1/32 : ℝ) - 1 ≤ 1/32 + 1/1024 := by
  have h := Real.exp_le_two_add_div_two_sub (x := (1/32 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

lemma exp_down : Real.exp (-(1/32) : ℝ) - 1 ≤ -(1/32) + 1/1024 := by
  have h := Real.add_one_le_exp (1/32 : ℝ)
  rw [Real.exp_neg]
  have hi := (inv_le_inv₀ (Real.exp_pos (1/32)) (by norm_num : 0 < (1/32 : ℝ) + 1)).mpr h
  norm_num at hi ⊢
  linarith

lemma null_exp {n m T : ℕ} (hn : rate ≤ n) (ht : T ≤ m*n) :
    (T : ℝ) * (rate / n) * (Real.exp (1/32:ℝ)-1) - 1/32*((17/2:ℝ)*cd*m) ≤ -(cd:ℝ)/128*m := by
  have h0 : 0 < (n : ℝ) := (by norm_num [rate, cd] : 0 < rate).trans_le hn
  have ht' : (T : ℝ) * (rate / n) ≤ (m : ℝ)*rate := by
    rw [← mul_div_assoc, div_le_iff₀ h0]
    have h' : (T : ℝ) ≤ (m : ℝ)*n := by exact_mod_cast ht
    calc
      _ ≤ ((m : ℝ)*n)*rate := mul_le_mul_of_nonneg_right h' (by positivity)
      _ = _ := by ring
  have h := mul_le_mul ht' exp_up (by linarith [Real.one_le_exp (by norm_num : 0 ≤ (1/32:ℝ))]) (by positivity)
  dsimp only [rate] at h
  linarith

lemma plant_exp {n m K : ℕ} (hn : rate ≤ n) (hK : (K : ℝ) ≤ (n : ℝ)/100) :
    (m : ℝ) * ((n : ℝ)-K) * (rate/n) * (Real.exp (-(1/32):ℝ)-1) -
        (-(1/32))*(((15/2:ℝ)*cd+1)*m) ≤ -(cd:ℝ)/1024*m := by
  have h0 : 0 < (n : ℝ) := (by norm_num [rate, cd] : 0 < rate).trans_le hn
  have ht' : (m : ℝ)*rate*(99/100) ≤ (m : ℝ)*((n : ℝ)-K) * (rate / n) := by
    rw [← mul_div_assoc ((m:ℝ)*((n:ℝ)-K)) rate n, le_div_iff₀ h0]
    calc
      _ = ((99/100)*(n : ℝ)) * ((m : ℝ)*rate) := by ring
      _ ≤ ((n : ℝ)-K) * ((m : ℝ)*rate) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hx : 0 ≤ (m : ℝ)*((n : ℝ)-K)*(rate/n) := le_trans (by positivity) ht'
  have hb := mul_le_mul_of_nonneg_left exp_down hx
  have hc := mul_le_mul_of_nonpos_right ht' (by norm_num : -(1/32:ℝ)+1/1024 ≤ 0)
  have hd : (cd : ℝ) * (m : ℝ) ≥ 100 * m := by
    apply mul_le_mul_of_nonneg_right (by norm_num [cd]) (by positivity)
  dsimp only [rate] at hc
  linarith

lemma null_scale {n m : ℕ} (hn : rate ≤ n) (hm : 1 ≤ m) (hup : n ≤ (cb^2)^m) :
    (n : ℝ) ^ m * (rate/n)^(m-1) * Real.exp (-(cd : ℝ)/128*m) ≤ (1/4 : ℝ)^m := by
  rw [div_pow]
  have h0 : 0 < (n : ℝ) := (by norm_num [rate, cd] : 0 < rate).trans_le hn
  have hh : (n : ℝ)^m = n^(m-1)*n := by
    conv_lhs => rw [show m = m-1+1 by omega, pow_succ]
  rw [hh]
  have hcancel : (n : ℝ)^(m-1)*n*(rate^(m-1)/(n : ℝ)^(m-1)) = (n : ℝ)*rate^(m-1) := by field_simp
  rw [hcancel, show -(cd : ℝ)/128*m = (m : ℝ)*(-(cd:ℝ)/128) by ring, Real.exp_nat_mul]
  have hC : (n : ℝ) ≤ ((cb : ℝ)^2)^m := by exact_mod_cast hup
  have hR : rate^(m-1) ≤ rate^m := by
    conv_rhs => rw [show m = m-1+1 by omega, pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by norm_num [rate, cd])
  calc
    _ ≤ ((cb : ℝ)^2)^m * rate^m * Real.exp (-(cd : ℝ)/128)^m := by gcongr
    _ = (((cb : ℝ)^2)*rate*Real.exp (-(cd : ℝ)/128))^m := by simp only [mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      have hE : Real.exp (-(cd : ℝ)/128) ≤ (1/2:ℝ)^230 := by
        calc
          _ ≤ Real.exp (-230 : ℝ) := Real.exp_le_exp.mpr (by norm_num [cd])
          _ = (Real.exp 1)⁻¹ ^ 230 := by rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
          _ ≤ _ := by
            apply pow_le_pow_left₀ (by positivity)
            rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<1/2)]
            norm_num
            linarith [Real.add_one_le_exp 1]
      calc
        _ ≤ ((cb:ℝ)^2)*rate*(1/2:ℝ)^230 := mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ _ := by norm_num [cb, cd, rate]

lemma plant_scale (m : ℕ) (hm : 1 ≤ m) : Real.exp (-(cd:ℝ)/1024*m) ≤ 1/4 := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr (by norm_num [cd]; linarith)
    _ ≤ _ := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<1/4)]
      norm_num
      linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

set_option maxHeartbeats 1500000 in
lemma separation {n k : ℕ} (hn : rate ≤ n) (hu : n ≤ (cb^2)^(k+1))
    (hK : (treeSize cd (k+1) : ℝ) ≤ (n : ℝ)/100) : 1/4 ≤ detectionDistance cd (k+1) n rate := by
  classical
  let F := Fin (k+1) ↪ Fin n
  let : Fintype F := Fintype.ofFinite _
  let A := fun f : F => Finset.univ.filter fun G : Graph n =>
    path f ⊆ G ∧ (17/2:ℝ)*cd*((k+1:ℕ):ℝ) ≤ ((G ∩ extCut f).card:ℝ)
  let S := Finset.univ.biUnion A
  let p : ℝ := rate/n
  have hnn : 0 ≤ (n : ℝ) := by positivity
  have h0 : 0 < (n : ℝ) := (by norm_num [rate, cd] : 0 < rate).trans_le hn
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p ≤ 1 := (div_le_one h0).mpr hn
  have hk : treeSize cd (k+1) ≤ n := by
    have hh : (treeSize cd (k+1):ℝ) ≤ (n : ℝ) := hK.trans (by linarith)
    exact_mod_cast hh
  have hc : Fintype.card F ≤ n^(k+1) := by
    convert Fintype.card_le_of_injective (fun f : F => (f : Fin (k+1) → Fin n)) DFunLike.coe_injective using 1
    simp
  apply test_lower hk S
  · let q := p^k * Real.exp (-(cd:ℝ)/128*((k+1:ℕ):ℝ))
    have hq : 0 ≤ q := mul_nonneg (pow_nonneg hp _) (Real.exp_nonneg _)
    have one (f : F) : avg p ∅ (A f) ≤ q := by
      have hb := markov (t := (1/32:ℝ)) hp hp' ∅ (path f) (extCut f) (path_cut f) (by simp) (by simp) (A f)
        (x := (17/2:ℝ)*cd*((k+1:ℕ):ℝ)) (fun G hG =>
          let hf := (Finset.mem_filter.mp hG).2
          ⟨hf.1, mul_le_mul_of_nonneg_left hf.2 (by norm_num)⟩)
      rw [path_card] at hb
      have hT : (extCut f).card ≤ (k+1)*n := by
        unfold extCut
        rw [cut_card (fin_disjoint_compl (verts f)), verts_card]
        apply Nat.mul_le_mul_left
        simpa using Finset.card_le_univ (s := (verts f)ᶜ)
      exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (null_exp hn hT)) (pow_nonneg hp _))
    calc
      _ ≤ ∑ f : F, avg p ∅ (A f) := avg_union hp hp' ∅ A
      _ ≤ ∑ _f : F, q := Finset.sum_le_sum fun f _ => one f
      _ = (Fintype.card F : ℝ) * q := by simp
      _ ≤ (n : ℝ)^(k+1)*q := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hq
      _ ≤ (1/4 : ℝ)^(k+1) := by simpa only [q,p,mul_assoc,Nat.add_sub_cancel] using null_scale hn (by omega : 1 ≤ k+1) hu
      _ ≤ 1/4 := by rw [pow_succ, mul_comm]; exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  · intro f
    have hD : 2 ≤ cd := by norm_num [cd]
    let a := axisPlace hD f
    let C := cut (verts a) (verts f)ᶜ
    let x := ((15/2:ℝ)*cd+1)*((k+1:ℕ):ℝ)
    let B := Finset.univ.filter fun G : Graph n => ((G ∩ C).card:ℝ) ≤ x
    have hdis : Disjoint (verts a) (verts f)ᶜ := by
      rw [Finset.disjoint_left]
      exact fun v hv hw => Finset.mem_compl.mp hw (axis_sub hD f hv)
    have hR : Disjoint (plantedEdges f) C := by
      rw [Finset.disjoint_left]
      intro e he hc
      have hi := planted_inside f he
      rcases mem_cut.mp hc with h | h
      · exact Finset.mem_compl.mp h.2 hi.2
      · exact Finset.mem_compl.mp h.2 hi.1
    have hsub : ∀ G ∈ Sᶜ, plantedEdges f ⊆ G → G ∈ B := by
      intro G hG hPlant
      have ht := plant_comb hD f G hPlant
      have hno : G ∉ A a := fun ha => Finset.mem_compl.mp hG (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,ha⟩)
      have ht' : ((G ∩ extCut a).card : ℝ) < (17/2:ℝ)*cd*((k+1:ℕ):ℝ) :=
        lt_of_not_ge (fun hh => hno (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(path_planted hD f).trans hPlant,hh⟩))
      have htr : ((G ∩ C).card : ℝ) + ((k+1:ℕ):ℝ)*((cd : ℝ)-1) ≤ ((G ∩ extCut a).card : ℝ) := by
        have hd : 1 ≤ cd := by norm_num [cd]
        exact_mod_cast ht
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change ((G ∩ C).card : ℝ) ≤ x
      calc
        _ ≤ _ := le_sub_iff_add_le.mpr htr
        _ ≤ _ := sub_le_sub_right ht'.le _
        _ = _ := by dsimp [x]; ring
    apply (avg_mono hp hp' (plantedEdges f) Sᶜ B hsub).trans
    have hb := markov (t := -(1/32:ℝ)) (x := x) hp hp' (plantedEdges f) ∅ C (by simp) hR (by simp) B
      (fun G hG => ⟨by simp, mul_le_mul_of_nonpos_left (Finset.mem_filter.mp hG).2 (by norm_num)⟩)
    have hC : C.card = (k+1)*(n-treeSize cd (k+1)) := by
      dsimp [C]
      rw [cut_card hdis, verts_card, Finset.card_compl, verts_card, Fintype.card_fin]
    rw [Finset.card_empty, pow_zero, one_mul, hC, Nat.cast_mul, Nat.cast_sub hk] at hb
    exact hb.trans ((Real.exp_le_exp.mpr (plant_exp hn hK)).trans (plant_scale (k+1) (by omega)))

def depth (n : ℕ) := Nat.log cb n

lemma tree_le (D : ℕ) (h : ℕ) (hD : 2 ≤ D) : treeSize D h ≤ (2 * D)^h := by
  induction h with
  | zero => simp [treeSize]
  | succ h ih =>
    rw [treeSize, Finset.sum_range_succ, ← treeSize]
    rw [pow_succ (2 * D), pow_succ D]
    have hr := pow_le_pow_left' (show D ≤ 2 * D by omega) h
    nlinarith

lemma depth_top : Tendsto depth atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (cb^b)] with n hn
  exact Nat.le_log_of_pow_le (by norm_num [cb]) hn

lemma depth_le {n : ℕ} (hn : 0 < n) : cb ^ depth n ≤ n := Nat.pow_le_of_le_log (Nat.ne_of_gt hn) le_rfl

lemma depth_upper (n : ℕ) : n < cb ^ (depth n + 1) := Nat.lt_pow_succ_log_self (by norm_num [cb]) _

lemma depth_sqrt {n : ℕ} (hn : 0 < n) : ((2 * (cd : ℝ)) ^ depth n)^2 ≤ Real.sqrt n := by
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  calc
    _ = ((2 * (cd : ℝ)) ^ 4) ^ depth n := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; omega
    _ ≤ _ := by
      have hh := depth_le hn
      norm_num [cd, cb] at hh ⊢
      exact_mod_cast hh

lemma depth_small : Tendsto (fun n : ℕ => (treeSize cd (depth n) : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  have hb : Tendsto (fun k : ℕ => (1 / (2 * (cd : ℝ)))^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num [cd])
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (hb.comp depth_top)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  calc
    _ ≤ (2 * (cd : ℝ))^depth n / ((2 * (cd : ℝ))^depth n)^2 := by
      apply div_le_div₀ (by positivity) _ (by positivity) (depth_sqrt (by omega))
      exact_mod_cast tree_le cd (depth n) (by norm_num [cd])
    _ = _ := by
      dsimp only [Function.comp_apply]
      rw [div_pow]
      field_simp
      simp

lemma depth_sublinear : Tendsto (fun n : ℕ => (treeSize cd (depth n) : ℝ) / n) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ depth_small
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith⟩

lemma size_bound : ∀ᶠ n in atTop, (treeSize cd (depth n) : ℝ) ≤ (n : ℝ)/100 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.1 depth_sublinear).2 _ (by norm_num : (0:ℝ) < 1/100)] with n hn hh
  have h0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := (div_lt_iff₀ h0).1 hh
  linarith

lemma sizes : ∀ᶠ n in atTop, treeSize cd (depth n) ≤ n := by
  filter_upwards [size_bound] with n hn
  have hnn : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hh : (treeSize cd (depth n) : ℝ) ≤ (n : ℝ) := hn.trans (by linarith)
  exact_mod_cast hh

lemma pow_bound {b m : ℕ} (hb : 0 < b) (hm : 1 ≤ m) : b^(m+1) ≤ (b^2)^m := by
  have he : m + 1 ≤ 2 * m := by omega
  simpa only [pow_mul] using (Nat.pow_le_pow_right hb he)

lemma eventually_bounds : ∀ᶠ (n : ℕ) in atTop, rate ≤ (n : ℝ) ∧ 1 ≤ depth n ∧ n ≤ (cb^2)^depth n := by
  filter_upwards [eventually_ge_atTop (8*cd : ℕ), (tendsto_atTop.1 depth_top) 1] with n hn hm
  have hn' : ((8*cd : ℕ) : ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr hn
  have hr : rate ≤ (n:ℝ) := by simpa only [rate,Nat.cast_mul,Nat.cast_ofNat] using hn'
  exact ⟨hr, hm, (depth_upper n).le.trans (pow_bound (Nat.two_pow_pos 100) hm)⟩

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1811_01800.main) := by
  intro h
  have hcrit : criticalDensity OMA.cd < OMA.rate := (OMA.critBound (by norm_num [OMA.cd])).trans_lt (by norm_num [OMA.rate, OMA.cd])
  have hl : Tendsto (fun n : ℕ => detectionDistance OMA.cd (OMA.depth n) n OMA.rate) atTop (𝓝 0) :=
    (h OMA.cd OMA.rate OMA.depth (by norm_num [OMA.cd]) (by norm_num [OMA.rate, OMA.cd]) hcrit OMA.sizes).1 OMA.depth_small
  have hbad : ∀ᶠ n in atTop, detectionDistance OMA.cd (OMA.depth n) n OMA.rate < 1/4 :=
    (tendsto_order.1 hl).2 _ (by norm_num : (0 : ℝ) < 1/4)
  have hh : ∀ᶠ (n : ℕ) in atTop, False := by
    filter_upwards [OMA.eventually_bounds, OMA.size_bound, hbad] with n hn hK hd
    rcases hn with ⟨hr, hk, hu⟩
    have he : OMA.depth n - 1 + 1 = OMA.depth n := by omega
    have hU : n ≤ (OMA.cb^2)^(OMA.depth n-1+1) := by rwa [he]
    have hT : (treeSize OMA.cd (OMA.depth n-1+1) : ℝ) ≤ (n:ℝ)/100 := by rwa [he]
    have hc := OMA.separation hr hU hT
    rw [he] at hc
    exact (not_lt_of_ge hc) hd
  obtain ⟨_, hf⟩ := Filter.Eventually.exists hh
  exact hf