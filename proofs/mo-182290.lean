import OMAStatements.S_mo_182290

open OMA.S_mo_182290 Filter MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Topology NNReal

namespace OMA.RatioGraph

noncomputable abbrev Law {n : ℕ} (p : unitInterval) := SimpleGraph.binomialRandom (Fin n) p

def coords {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : Prop := e ∈ G.edgeSet

lemma mcoords {n : ℕ} : Measurable (@coords n) := by
  apply measurable_pi_lambda
  intro e
  refine Sym2.inductionOn e ?_
  intro i j
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp SimpleGraph.measurable_adj)

noncomputable abbrev ELaw {n : ℕ} (p : unitInterval) (e : Sym2 (Fin n)) := bernoulliMeasure (¬e.IsDiag) False p

lemma coordLaw (n : ℕ) (p : unitInterval) :
    Measure.map coords (Law (n := n) p) = Measure.infinitePi (ELaw (n := n) p) := by
  have hs : Measurable (fun (f : Sym2 (Fin n) → Prop) => {e | f e}) := measurable_id
  change Measure.map coords (SimpleGraph.binomialRandom (Fin n) p) = _
  rw [SimpleGraph.binomialRandom_eq_map, setBernoulli_eq_map, Measure.map_map mcoords SimpleGraph.measurable_fromEdgeSet]
  rw [Measure.map_map (mcoords.comp SimpleGraph.measurable_fromEdgeSet) hs]
  change Measure.map _ (Measure.infinitePi (ELaw p)) = _
  conv_rhs => rw [← Measure.map_id (μ := Measure.infinitePi (ELaw p))]
  apply Measure.map_congr
  have hd (e : Sym2 (Fin n)) : ∀ᵐ f : Sym2 (Fin n) → Prop ∂(Measure.infinitePi (ELaw p)), e.IsDiag → ¬ f e := by
    by_cases he : e.IsDiag
    · have hm := Measure.infinitePi_map_eval (μ := ELaw p) e
      have hh : ∀ᵐ x : Prop ∂(ELaw p e), ¬ x := by simp [ELaw, he, bernoulliMeasure_self_eq_dirac]
      rw [← hm] at hh
      have hm' : AEMeasurable (fun f : Sym2 (Fin n) → Prop => f e) (Measure.infinitePi (ELaw p)) := (measurable_pi_apply e).aemeasurable
      have hh' := (ae_map_iff hm' (p := fun x : Prop => ¬ x) (Set.to_countable _).measurableSet).mp hh
      exact hh'.mono (fun _ hx _ => hx)
    · exact ae_of_all _ (fun _ ht => (he ht).elim)
  filter_upwards [ae_all_iff.mpr hd] with f hf
  funext e
  apply propext
  change e ∈ (SimpleGraph.fromEdgeSet {i | f i}).edgeSet ↔ f e
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, fun ht => hf e ht h⟩⟩

lemma lawProj {n : ℕ} (p : unitInterval) {ι : Type*} (f : ι → Sym2 (Fin n)) (hf : Function.Injective f) :
    Measure.map (fun G i => coords G (f i)) (Law p) = Measure.infinitePi (fun i => ELaw p (f i)) := by
  rw [← Measure.map_infinitePi_infinitePi_of_inj (P := ELaw p) hf, ← coordLaw, Measure.map_map]
  · rfl
  · exact measurable_pi_lambda _ (fun i => measurable_pi_apply (f i))
  · exact mcoords

instance finiteMeas {n : ℕ} : MeasurableSingletonClass (SimpleGraph (Fin n)) := by
  constructor
  intro G
  have he : coords ⁻¹' {coords G} = {G} := by
    ext H
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => SimpleGraph.edgeSet_injective h, fun h => congrArg coords h⟩
  rw [← he]
  exact mcoords (measurableSet_singleton _)

lemma pairLaw {n : ℕ} (p : unitInterval) {ι : Type*} (f : ι × Bool → Sym2 (Fin n)) (hf : Function.Injective f) :
    Measure.map (fun G i b => coords G (f (i,b))) (Law p) =
      Measure.infinitePi (fun i => Measure.infinitePi (fun b => ELaw p (f (i,b)))) := by
  rw [← Measure.infinitePi_map_curry (fun i b => ELaw p (f (i,b))), ← lawProj p f hf, Measure.map_map]
  · rfl
  · exact (MeasurableEquiv.curry ι Bool Prop).measurable
  · exact measurable_of_countable _

lemma indFromLaw {n : ℕ} (p : unitInterval) {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (f : ι → SimpleGraph (Fin n) → E) (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (h : Measure.map (fun G i => f i G) (Law p) = Measure.infinitePi ν) :
    iIndepFun f (Law p) ∧ ∀ i, Measure.map (f i) (Law p) = ν i := by
  have hm (i : ι) : Measure.map (f i) (Law p) = ν i := by
    rw [← Measure.infinitePi_map_eval (μ := ν) i, ← h,
      Measure.map_map (measurable_pi_apply i) (measurable_of_countable _)]
    rfl
  exact ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_of_countable (f i))).2 (by simpa only [hm] using h), hm⟩

noncomputable def enc (a : Prop) : ℝ := by classical exact if a then 1 else 0
noncomputable def edgeH {n : ℕ} (p : unitInterval) (e : Sym2 (Fin n)) (G : SimpleGraph (Fin n)) : ℝ := enc (coords G e) - p
noncomputable def H {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ := X G i j - p

lemma H_eq {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n)) (i j : Fin n) : H p G i j = edgeH p s(i,j) G := by
  classical
  simp [H, edgeH, enc, coords, X, SimpleGraph.adjMatrix_apply, SimpleGraph.mem_edgeSet]

lemma Habs {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n)) (i j : Fin n) : |H p G i j| ≤ 1 := by
  classical
  rw [H_eq]
  unfold edgeH enc
  split <;> apply abs_le.mpr <;> constructor <;> linarith [p.2.1, p.2.2]

lemma rowInd {n : ℕ} (p : unitInterval) (i : Fin n) : iIndepFun (fun j G => H p G i j) (Law p) := by
  have hi : Function.Injective (fun j : Fin n => s(i,j)) := by
    intro a b h
    rcases Sym2.eq_iff.mp h with h|h
    · exact h.2
    · exact h.2.trans h.1
  have hh := indFromLaw p (fun j G => coords G s(i,j)) (fun j => ELaw p s(i,j)) (lawProj p _ hi)
  simp_rw [H_eq]
  exact hh.1.comp (fun _ a => enc a - (p:ℝ)) (fun _ => measurable_of_countable _)

abbrev Outside {n : ℕ} (i j : Fin n) := {k : Fin n // k ≠ i ∧ k ≠ j}
def pairE {n : ℕ} (i j : Fin n) (k : Outside i j × Bool) : Sym2 (Fin n) := s((if k.2 then i else j), k.1.val)

lemma pairE_inj {n : ℕ} {i j : Fin n} (hij : i ≠ j) : Function.Injective (pairE i j) := by
  rintro ⟨⟨k,hk⟩,a⟩ ⟨⟨l,hl⟩,b⟩ he
  change s((if a then i else j), k) = s((if b then i else j), l) at he
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,_⟩
  · subst l
    cases a <;> cases b <;> simp_all
  · cases a
    · exact (hl.2 (by simpa using h₁.symm)).elim
    · exact (hl.1 (by simpa using h₁.symm)).elim

lemma pairInd {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) (f : ℝ → ℝ → ℝ) :
    iIndepFun (fun (k : Outside i j) G => f (H p G i k) (H p G j k)) (Law p) := by
  have hh := indFromLaw p (fun (k : Outside i j) G b => coords G (pairE i j (k,b)))
    (fun k => Measure.infinitePi (fun b => ELaw p (pairE i j (k,b)))) (pairLaw p _ (pairE_inj hij))
  simp_rw [H_eq]
  exact hh.1.comp (fun _ g => f (enc (g true) - p) (enc (g false) - p)) (fun _ => measurable_of_countable _)

lemma edgeMean {n : ℕ} (p : unitInterval) (e : Sym2 (Fin n)) (he : ¬ e.IsDiag) (f : ℝ → ℝ) :
    (∫ G, f (edgeH p e G) ∂Law p) = (p:ℝ) * f (1-p) + (1-(p:ℝ)) * f (-p) := by
  have h := (indFromLaw p (fun e G => coords G e) (ELaw p) (coordLaw n p)).2 e
  have hm : Measurable (fun G => coords G e) := measurable_of_countable _
  let g : Prop → ℝ := fun a => f (enc a - p)
  have hg : Measurable g := measurable_of_countable _
  change (∫ G, g (coords G e) ∂Law p) = _
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, h]
  simp [g, ELaw, he, integral_bernoulliMeasure, enc, smul_eq_mul]

lemma hMean {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) : ∫ G, H p G i j ∂Law p = 0 := by
  simp_rw [H_eq]
  have he : ¬ (s(i,j) : Sym2 (Fin n)).IsDiag := by simpa using hij
  calc
    _ = (p:ℝ)*(1-p)+(1-(p:ℝ))*(-(p:ℝ)) := edgeMean p s(i,j) he id
    _ = _ := by ring

lemma hSecond {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    ∫ G, (H p G i j)^2 ∂Law p = (p:ℝ)*(1-(p:ℝ)) := by
  simp_rw [H_eq]
  have he : ¬ (s(i,j) : Sym2 (Fin n)).IsDiag := by simpa using hij
  calc
    _ = (p:ℝ)*(1-p)^2+(1-(p:ℝ))*(-(p:ℝ))^2 := edgeMean p s(i,j) he (fun x => x^2)
    _ = _ := by ring

lemma hCross {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) (k : Outside i j) :
    (∫ G, H p G i k * H p G j k ∂Law p) = 0 := by
  have hh := (indFromLaw p (fun e G => coords G e) (ELaw p) (coordLaw n p)).1
  have he : (s(i,k.val) : Sym2 (Fin n)) ≠ s(j,k.val) := by
    intro he
    rcases Sym2.eq_iff.mp he with h|h
    · exact hij h.1
    · exact k.2.1 h.1.symm
  have hi := (hh.indepFun he).comp (measurable_of_countable (fun a : Prop => enc a - p)) (measurable_of_countable (fun a : Prop => enc a - p))
  change IndepFun (edgeH p s(i,k.val)) (edgeH p s(j,k.val)) (Law p) at hi
  simp_rw [H_eq]
  rw [IndepFun.integral_fun_mul_eq_mul_integral hi (measurable_of_countable _).aestronglyMeasurable (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [← H_eq]
  rw [hMean p k.2.1.symm, zero_mul]

noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ := ∑ j, X G i j
noncomputable def vol {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := ∑ i, deg G i
noncomputable def moment {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := ∑ i, deg G i ^ 2

lemma xsymm {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : X G i j = X G j i := by
  classical
  simp only [X, SimpleGraph.adjMatrix_apply]
  rw [G.adj_comm]

lemma xdiag {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : X G i i = 0 := by
  classical
  simp [X, SimpleGraph.adjMatrix_apply]

lemma xval {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : X G i j = 0 ∨ X G i j = 1 := by
  classical
  simp only [X, SimpleGraph.adjMatrix_apply]
  split <;> simp

lemma xn {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : 0 ≤ X G i j := by
  rcases xval G i j with h|h <;> rw [h] <;> norm_num

lemma xl {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : X G i j ≤ 1 := by
  rcases xval G i j with h|h <;> rw [h] <;> norm_num

lemma column {n : ℕ} (G : SimpleGraph (Fin n)) (j : Fin n) : ∑ i, X G i j = deg G j := by
  apply sum_congr rfl
  intro i _
  exact xsymm G i j

lemma common_eq {n : ℕ} (G : SimpleGraph (Fin n)) : commonTerm G = moment G ^ 2 := by
  classical
  have hm (i : Fin n) : (deg G i)^2 = ∑ j, ∑ k, X G i j * X G i k := by
    simp only [deg, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
  simp only [commonTerm, moment, hm, pow_two, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  ring

lemma A_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    A n G = vol G * (∑ i, ∑ j, X G i j * deg G i * deg G j) - moment G ^ 2 := by
  classical
  rw [A, common_eq]
  congr 1
  symm
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← column G j]
  simp only [deg, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [vol,deg,sum_mul]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  ring

lemma B_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    B n G = vol G * (∑ i, deg G i * (deg G i)^2) - moment G ^ 2 := by
  classical
  rw [B, common_eq]
  congr 1
  symm
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [deg, pow_two, sum_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [vol,deg,sum_mul]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  ring

lemma dn {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : 0 ≤ deg G i := sum_nonneg (fun j _ => xn G i j)
lemma dl {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : deg G i ≤ n := by
  simpa [deg] using sum_le_sum (s := univ) (fun j _ => xl G i j)
lemma vn {n : ℕ} (G : SimpleGraph (Fin n)) : 0 ≤ vol G := sum_nonneg (fun i _ => dn G i)
lemma Bl {n : ℕ} (G : SimpleGraph (Fin n)) : B n G ≤ (n:ℝ)^6 := by
  rw [B_eq]
  have hv : vol G ≤ (n:ℝ)^2 := by
    calc
      vol G ≤ ∑ _ : Fin n, (n:ℝ) := sum_le_sum (fun i _ => dl G i)
      _ = _ := by simp; ring
  have hs : (∑ i, deg G i * deg G i ^ 2) ≤ (n:ℝ)^4 := by
    calc
      _ ≤ ∑ _ : Fin n, (n:ℝ)^3 := by
        apply sum_le_sum
        intro i _
        rw [show (n:ℝ)^3 = n * (n:ℝ)^2 by ring]
        gcongr <;> first | exact dl G i | exact dn G i
      _ = _ := by simp; ring
  calc
    _ ≤ vol G * (∑ i, deg G i * deg G i ^ 2) := sub_le_self _ (sq_nonneg _)
    _ ≤ (n:ℝ)^2 * (n:ℝ)^4 := by gcongr; exact sum_nonneg (fun i _ => mul_nonneg (dn G i) (sq_nonneg _))
    _ = _ := by ring

noncomputable def r {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ := deg G i - moment G / vol G

lemma deg_r {n : ℕ} (G : SimpleGraph (Fin n)) (h : vol G ≠ 0) : ∑ i, deg G i * r G i = 0 := by
  simp only [r, mul_sub, sum_sub_distrib, ← sum_mul, ← pow_two]
  change moment G - vol G * (moment G / vol G) = 0
  field_simp
  ring

lemma B_r {n : ℕ} (G : SimpleGraph (Fin n)) (h : vol G ≠ 0) :
    B n G = vol G * ∑ i, deg G i * (r G i)^2 := by
  rw [B_eq]
  let m := moment G / vol G
  change _ = _ * ∑ i, deg G i * (deg G i - m)^2
  simp_rw [show ∀ d : ℝ, d * (d - m)^2 = d * d^2 - (2*m)*d^2 + m^2*d by intro d; ring,
    sum_add_distrib, sum_sub_distrib, ← mul_sum,
    show (∑ i, deg G i ^ 2) = moment G from rfl, show (∑ i, deg G i) = vol G from rfl]
  dsimp [m]
  field_simp
  ring

lemma A_r {n : ℕ} (G : SimpleGraph (Fin n)) (h : vol G ≠ 0) :
    A n G = vol G * ∑ i, ∑ j, X G i j * r G i * r G j := by
  rw [A_eq]
  let m := moment G / vol G
  change _ = _ * ∑ i, ∑ j, X G i j * (deg G i - m) * (deg G j - m)
  have eq (x a b : ℝ) : x * (a-m) * (b-m) = x*a*b - (m*a)*x - (m*b)*x + m^2*x := by ring
  simp_rw [eq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hj (j : Fin n) : ∑ i, (m * deg G j) * X G i j = m * deg G j ^ 2 := by
    rw [← mul_sum, column]
    ring
  have hi (i : Fin n) : m * deg G i * (∑ j, X G i j) = m * deg G i ^ 2 := by
    change m * deg G i * deg G i = _
    ring
  rw [sum_comm (f := fun i j => (m * deg G j) * X G i j)]
  simp_rw [hj, hi, ← mul_sum,
    show (∑ i, deg G i ^ 2) = moment G from rfl,
    show ∀ i, (∑ j, X G i j) = deg G i from fun _ => rfl,
    show (∑ i, deg G i) = vol G from rfl]
  dsimp [m]
  field_simp
  ring

lemma absQ {ι : Type*} [Fintype ι] (x : ι → ι → ℝ) (u : ι → ℝ)
    (hx : ∀ i j, 0 ≤ x i j) (hs : ∀ i j, x i j = x j i) :
    |∑ i, ∑ j, x i j * u i * u j| ≤ ∑ i, (∑ j, x i j) * u i ^ 2 := by
  have hp (i j : ι) : |x i j * u i * u j| ≤ (x i j * u i ^ 2 + x i j * u j ^ 2) / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hx i j)]
    have h := mul_nonneg (hx i j) (sq_nonneg (|u i| - |u j|))
    nlinarith only [h, congrArg (fun q : ℝ => x i j * q) (sq_abs (u i)), congrArg (fun q : ℝ => x i j * q) (sq_abs (u j))]
  calc
    _ ≤ ∑ i, ∑ j, |x i j * u i * u j| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (x i j * u i ^ 2 + x i j * u j ^ 2) / 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => hp i j
    _ = _ := by
      simp_rw [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
      rw [sum_comm (f := fun i j => x i j * u j^2)]
      have h : (∑ j, ∑ i, x i j * u j^2) = ∑ i, (∑ j, x i j) * u i^2 := by
        apply sum_congr rfl
        intro j _
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by rw [hs i j]
      rw [h]
      simp_rw [← sum_mul]
      ring

lemma absAleB {n : ℕ} (G : SimpleGraph (Fin n)) : |A n G| ≤ B n G := by
  by_cases hv : vol G = 0
  · have hd (i : Fin n) : deg G i = 0 := by
      have h₁ : deg G i ≤ vol G := single_le_sum (f := deg G) (fun j _ => dn G j) (mem_univ i)
      rw [hv] at h₁
      exact le_antisymm h₁ (dn G i)
    simp [A_eq, B_eq, hv, moment, hd]
  · rw [A_r G hv, B_r G hv, abs_mul, abs_of_nonneg (vn G)]
    exact mul_le_mul_of_nonneg_left (absQ (X G) (r G) (xn G) (xsymm G)) (vn G)

lemma spectral_sum {n : ℕ} (u : Fin n → ℝ) (v : ℝ) :
    (∑ i, ∑ j, ((if i = j then (n:ℝ) else 0) + v) * |u i| * |u j|) =
     (n:ℝ)*(∑ i, (u i)^2) + v*(∑ i, |u i|)^2 := by
  simp only [add_mul, sum_add_distrib]
  have hdiag (i : Fin n) : (∑ j, (if i = j then (n:ℝ) else 0) * |u i| * |u j|) = n * (u i)^2 := by
    rw [sum_eq_single i]
    · simp [mul_assoc, ← pow_two, sq_abs]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hprod : (∑ i, ∑ j, v * |u i| * |u j|) = v * (∑ i, |u i|)^2 := by
    calc
      _ = ∑ i, (v * |u i|) * (∑ j, |u j|) := by simp only [mul_sum]
      _ = _ := by rw [← sum_mul, ← mul_sum]; ring
  rw [hprod]
  simp only [hdiag, ← mul_sum]

lemma spectral {n : ℕ} (h : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hn : (n:ℝ) ≤ δ^2 * (n:ℝ)^2 / 2)
    (hs : ∀ i j, h i j = h j i) (hb : ∀ i j, |h i j| ≤ 1)
    (hc : ∀ i j, i ≠ j → |∑ k, h i k * h j k| ≤ δ^2 * n / 2) :
    |∑ i, ∑ j, h i j * u i * u j| ≤ δ * n * ∑ i, (u i)^2 := by
  let U := ∑ i, (u i)^2
  let v (k : Fin n) := ∑ i, h k i * u i
  have hQ : (∑ i, ∑ j, h i j * u i * u j) = ∑ i, u i * v i := by
    apply sum_congr rfl
    intro i _
    rw [show v i = _ from rfl, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hv : (∑ k, (v k)^2) = ∑ i, ∑ j, (∑ k, h i k * h j k) * u i * u j := by
    simp only [v, pow_two, sum_mul, mul_sum]
    rw [sum_comm (f := fun k i => ∑ j, h k j * u j * (h k i * u i))]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [hs k i, hs k j]
    ring
  have hpoint (i j : Fin n) : (∑ k, h i k * h j k) * u i * u j ≤
      ((if i = j then (n:ℝ) else 0) + δ^2 * n / 2) * |u i| * |u j| := by
    have hbound : |∑ k, h i k * h j k| ≤ (if i = j then (n:ℝ) else 0) + δ^2 * n / 2 := by
      split_ifs with hij
      · have ha : |∑ k, h i k * h j k| ≤ n := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc
            _ ≤ ∑ _ : Fin n, (1:ℝ) := by
              apply sum_le_sum
              intro k _
              rw [abs_mul]
              exact mul_le_one₀ (hb i k) (abs_nonneg _) (hb j k)
            _ = _ := by simp
        linarith [show 0 ≤ δ^2 * (n:ℝ) / 2 by positivity]
      · simpa using hc i j hij
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
  have haux : (∑ i : Fin n, |u i|)^2 ≤ n * U := by
    simpa [U, sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => |u i|)
  have hv' : ∑ k, (v k)^2 ≤ (δ * n)^2 * U := by
    rw [hv]
    calc
      _ ≤ ∑ i, ∑ j, ((if i = j then (n:ℝ) else 0) + δ^2 * n / 2) * |u i| * |u j| :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hpoint i j
      _ = (n:ℝ)*U + (δ^2*n/2)*(∑ i, |u i|)^2 := spectral_sum u _
      _ ≤ _ := by
        have hu : 0 ≤ U := sum_nonneg (fun i _ => sq_nonneg _)
        have h₁ := mul_le_mul_of_nonneg_right hn hu
        have h₂ := mul_le_mul_of_nonneg_left haux (show 0 ≤ δ^2 * (n:ℝ) / 2 by positivity)
        nlinarith only [h₁,h₂]
  rw [hQ]
  have hz := sum_mul_sq_le_sq_mul_sq univ u v
  have h₁ : (∑ i, u i * v i)^2 ≤ (δ * n * U)^2 := by
    refine hz.trans ?_
    calc
      _ ≤ U * ((δ*n)^2 * U) := mul_le_mul_of_nonneg_left hv' (sum_nonneg fun i _ => sq_nonneg _)
      _ = _ := by ring
  exact abs_le_of_sq_le_sq h₁ (mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _))

def Bad {n : ℕ} (p : unitInterval) (δ : ℝ) : Set (SimpleGraph (Fin n)) :=
  {G | (∃ i, δ*(p:ℝ)*n < |deg G i - (p:ℝ)*n|) ∨
    ∃ i j, i ≠ j ∧ δ^2*n/2 < |∑ k, H p G i k * H p G j k|}

lemma goodDeg {n : ℕ} {p : unitInterval} (hp : 0 < (p:ℝ)) {δ : ℝ} (hδ : δ ≤ 1/2)
    {G : SimpleGraph (Fin n)} (hg : G ∉ Bad p δ) (i : Fin n) : (p:ℝ)*n/2 ≤ deg G i := by
  have hi : |deg G i - (p:ℝ)*n| ≤ δ*(p:ℝ)*n := le_of_not_gt (fun h => hg (Or.inl ⟨i,h⟩))
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ hp.le) (show (0:ℝ) ≤ n by positivity)
  linarith [abs_le.mp hi]

lemma goodCmp {n : ℕ} {p : unitInterval} (hp : 0 < (p:ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hn : 0 < n)
    (hnd : (n:ℝ) ≤ δ^2*(n:ℝ)^2/2)
    {G : SimpleGraph (Fin n)} (hg : G ∉ Bad p δ) : |A n G| ≤ (4*δ/(p:ℝ))*B n G := by
  have hS := spectral (H p G) (r G) δ hδ hnd (fun i j => by rw [H,H,xsymm G i j]) (Habs p G)
    (fun i j hij => le_of_not_gt (fun h => hg (Or.inr ⟨i,j,hij,h⟩)))
  let q : ℝ := (p:ℝ)*n
  have hq : 0 < q := by dsimp [q]; positivity
  have hv : 0 < vol G := by
    have h := sum_le_sum (s := univ) (fun i _ => goodDeg hp hδ' hg i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact lt_of_lt_of_le (show 0 < (n:ℝ)*((p:ℝ)*n/2) by positivity) h
  let U := ∑ i, (r G i)^2
  have hU : 0 ≤ U := sum_nonneg (fun i _ => sq_nonneg _)
  have hsum : (∑ i, (deg G i-q)*r G i) = -q * (∑ i, r G i) := by
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, deg_r G hv.ne']
    ring
  have hsquares : (∑ i, (deg G i-q)^2) ≤ (n:ℝ)*(δ*q)^2 := by
    calc
      _ ≤ ∑ _ : Fin n, (δ*q)^2 := by
        apply sum_le_sum
        intro i _
        have hi : |deg G i-q| ≤ δ*q := by
          rw [show δ*q = δ*(p:ℝ)*n by dsimp [q]; ring]
          exact le_of_not_gt (fun h => hg (Or.inl ⟨i,h⟩))
        rw [← sq_abs (deg G i-q)]
        gcongr
      _ = _ := by simp
  have hsumSq : (∑ i, r G i)^2 ≤ δ^2 * n * U := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i => deg G i-q) (r G)
    rw [hsum] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right hsquares hU)
    apply le_of_mul_le_mul_left _ (show 0<q^2 by positivity)
    convert h' using 1 <;> ring
  have hW : q/2 * U ≤ ∑ i, deg G i * (r G i)^2 := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (goodDeg hp hδ' hg i) (sq_nonneg _))
  have hX : (∑ i, ∑ j, X G i j * r G i * r G j) =
      (∑ i, ∑ j, H p G i j * r G i * r G j) + (p:ℝ) * (∑ i, r G i)^2 := by
    have he (i j : Fin n) : X G i j * r G i * r G j = H p G i j * r G i * r G j + (p:ℝ) * (r G i * r G j) := by unfold H; ring
    simp_rw [he, sum_add_distrib, ← mul_sum, ← sum_mul, ← pow_two]
  have hP : (p:ℝ)*(∑ i, r G i)^2 ≤ δ*n*U := by
    have hδs : δ^2 ≤ δ := by nlinarith [mul_nonneg hδ (show 0 ≤ 1-δ by linarith)]
    calc
      _ ≤ (p:ℝ)*(δ^2*n*U) := mul_le_mul_of_nonneg_left hsumSq hp.le
      _ ≤ 1*(δ*n*U) := by gcongr; exact p.2.2
      _ = _ := one_mul _
  rw [A_r G hv.ne', B_r G hv.ne', abs_mul, abs_of_nonneg hv.le, hX]
  have hb : |(∑ i, ∑ j, H p G i j * r G i * r G j) + (p:ℝ)*(∑ i, r G i)^2| ≤ 2*(δ*n*U) := by
    have h := abs_add_le (∑ i, ∑ j, H p G i j * r G i * r G j) ((p:ℝ)*(∑ i, r G i)^2)
    rw [abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)*(∑ i, r G i)^2)] at h
    linarith
  calc
    _ ≤ vol G * (2*(δ*n*U)) := mul_le_mul_of_nonneg_left hb hv.le
    _ = (4*δ/(p:ℝ))*(vol G*(q/2*U)) := by dsimp [q]; field_simp; ring
    _ ≤ _ := by gcongr

lemma strongLower {n : ℕ} {G : SimpleGraph (Fin n)} (i j : Fin n) (hd : ∀ k, 1 ≤ deg G k) :
    (deg G i - deg G j)^2 ≤ 4 * B n G := by
  have hv : 1 ≤ vol G := (hd i).trans (single_le_sum (f := deg G) (fun k _ => dn G k) (mem_univ i))
  let W := ∑ k, deg G k * (r G k)^2
  have hn (k : Fin n) : 0 ≤ deg G k * (r G k)^2 := mul_nonneg (dn G k) (sq_nonneg _)
  have hW : 0 ≤ W := sum_nonneg (fun k _ => hn k)
  have hr (k : Fin n) : (r G k)^2 ≤ W := by
    refine (le_mul_of_one_le_left (sq_nonneg _) (hd k)).trans ?_
    exact single_le_sum (fun a _ => hn a) (mem_univ k)
  have h : (deg G i - deg G j)^2 = (r G i - r G j)^2 := by unfold r; ring
  rw [h, B_r G (by linarith : vol G ≠ 0)]
  change _ ≤ 4*(vol G*W)
  have h₁ := le_mul_of_one_le_left hW hv
  nlinarith only [hr i, hr j, h₁, sq_nonneg (r G i + r G j)]

lemma tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ι → Ω → ℝ} (hI : iIndepFun F μ) (hM : ∀ i, Measurable (F i))
    (hF : ∀ i ω, |F i ω| ≤ 1) (hZ : ∀ i, ∫ ω, F i ω ∂μ = 0)
    {n : ℕ} (hn : Fintype.card ι ≤ n) (hnp : 0 < n)
    (t : ℝ) (ht : 0 < t) (htn : 4 ≤ t * n) (g : Ω → ℝ)
    (hg : ∀ ω, |g ω - ∑ i, F i ω| ≤ 2) :
    μ.real {ω | t * n < |g ω|} ≤ 2 * Real.exp (-(t/2)^2 * n / 2) := by
  have hS (i : ι) : HasSubgaussianMGF (F i) 1 μ := by
    convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hM i).aemeasurable
      (a := -1) (b := 1) (ae_of_all _ (fun ω => abs_le.mp (hF i ω))) (hZ i) using 1
    norm_num
  have hh : HasSubgaussianMGF (fun ω => ∑ i, F i ω) (Fintype.card ι : ℝ≥0) μ := by
    simpa using HasSubgaussianMGF.sum_of_iIndepFun hI (s := univ) (fun i _ => hS i)
  have hC : HasSubgaussianMGF (fun ω => ∑ i, F i ω) (n : ℝ≥0) μ := by
    refine ⟨hh.integrable_exp_mul, fun u => (hh.mgf_le u).trans ?_⟩
    push_cast
    have hn' : (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast hn
    gcongr
  let a := t / 2 * n
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he : -a^2 / (2 * ((n:ℝ≥0):ℝ)) = -(t/2)^2 * n / 2 := by
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hnp.ne'
    push_cast
    dsimp [a]
    field_simp
  calc
    _ ≤ μ.real ({ω | a ≤ ∑ i, F i ω} ∪ {ω | a ≤ -(∑ i, F i ω)}) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hw
      have hω : t*n < |g ω| := hw
      have ht' : a ≤ |∑ i, F i ω| := by
        have h := abs_add_le (g ω - ∑ i, F i ω) (∑ i, F i ω)
        rw [sub_add_cancel] at h
        dsimp [a]
        linarith [hg ω]
      exact (le_abs.mp ht').elim Or.inl Or.inr
    _ ≤ μ.real {ω | a ≤ ∑ i, F i ω} + μ.real {ω | a ≤ -(∑ i, F i ω)} := measureReal_union_le _ _
    _ ≤ _ := by
      have h₁ := hC.measure_ge_le ha
      have h₂ := hC.neg.measure_ge_le ha
      rw [he] at h₁ h₂
      exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma splitTwo {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    (∑ k, f k) = (∑ k : Outside i j, f k) + f j + f i := by
  classical
  have hf : (univ : Finset (Fin n)).filter (fun k => k ≠ i ∧ k ≠ j) = (univ.erase i).erase j := by
    ext k
    simp [and_comm]
  have hs : (univ : Finset (Fin n)).subtype (fun k => k ≠ i ∧ k ≠ j) = univ := by ext; simp
  rw [← hs, sum_subtype_eq_sum_filter, hf, sum_erase_add _ _ (by simp [Ne.symm hij]), sum_erase_add _ _ (mem_univ i)]

lemma rowTail {n : ℕ} (p : unitInterval) (i : Fin n) (hn : 0 < n) (t : ℝ) (ht : 0 < t) (htn : 4 ≤ t*n) :
    (Law p).real {G | t*n < |deg G i - (p:ℝ)*n|} ≤ 2 * Real.exp (-(t/2)^2*n/2) := by
  let F (j : Fin n) (G : SimpleGraph (Fin n)) := if j = i then (0:ℝ) else H p G i j
  have hi : iIndepFun F (Law p) := (rowInd p i).comp (fun j x => if j = i then 0 else x) (fun j => by
    by_cases hj : j = i
    · simpa only [if_pos hj] using (measurable_const : Measurable (fun _ : ℝ => (0:ℝ)))
    · simp only [if_neg hj]
      exact measurable_id)
  refine tail hi (fun _ => measurable_of_countable _) ?_ ?_ (by simp) hn t ht htn _ ?_
  · intro j G
    by_cases hj : j = i
    · simp [F,hj]
    · simpa [F,hj] using Habs p G i j
  · intro j
    by_cases hj : j = i
    · simp [F,hj]
    · simpa [F,hj] using hMean p (Ne.symm hj)
  · intro G
    have hsum : deg G i - (p:ℝ)*n = ∑ j, H p G i j := by
      simp [H, deg, sum_sub_distrib, mul_comm]
    have hf : (∑ j, H p G i j) - (∑ j, F j G) = H p G i i := by
      rw [← sum_sub_distrib, sum_eq_single i]
      · simp [F]
      · intro j _ hj
        simp [F,hj]
      · simp
    rw [hsum,hf]
    exact (Habs p G i i).trans (by norm_num)

lemma pairTail {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) (hn : 0 < n) (t : ℝ) (ht : 0 < t) (htn : 4 ≤ t*n) :
    (Law p).real {G | t*n < |∑ k, H p G i k * H p G j k|} ≤ 2 * Real.exp (-(t/2)^2*n/2) := by
  have hi := pairInd p hij (· * ·)
  have hb (G : SimpleGraph (Fin n)) (k : Fin n) : |H p G i k * H p G j k| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (Habs p G i k) (abs_nonneg _) (Habs p G j k)
  refine tail hi (fun _ => measurable_of_countable _) (fun k G => hb G k) (hCross p hij) ?_ hn t ht htn _ ?_
  · simpa using Fintype.card_le_of_injective (f := fun k : Outside i j => k.val) Subtype.val_injective
  · intro G
    rw [splitTwo hij (fun k => H p G i k * H p G j k)]
    rw [show ∀ a b c : ℝ, a+b+c-a=b+c by intro a b c; ring]
    exact (abs_add_le _ _).trans (by linarith [hb G j,hb G i])

noncomputable def tol (p : unitInterval) (δ : ℝ) := min (δ*(p:ℝ)) (δ^2/2)
noncomputable def decay (p : unitInterval) (δ : ℝ) := (tol p δ/2)^2/2

lemma badBound {n : ℕ} (p : unitInterval) (δ : ℝ) (hn : 0 < n) (ht : 0 < tol p δ) (htn : 4 ≤ tol p δ*n) :
    (Law (n := n) p).real (Bad p δ) ≤ 4*(n:ℝ)^2 * Real.exp (-(decay p δ*n)) := by
  let t := tol p δ
  let e := 2 * Real.exp (-(t/2)^2*n/2)
  let f (i : Fin n) : Set (SimpleGraph (Fin n)) := {G | δ*(p:ℝ)*n < |deg G i - (p:ℝ)*n|}
  let g (a : Fin n × Fin n) : Set (SimpleGraph (Fin n)) := {G | a.1 ≠ a.2 ∧ δ^2*n/2 < |∑ k, H p G a.1 k * H p G a.2 k|}
  have hb : Bad (n := n) p δ = (⋃ i, f i) ∪ (⋃ a, g a) := by
    ext G
    simp [Bad,f,g,Prod.exists]
  have hf (i : Fin n) : (Law p).real (f i) ≤ e := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (rowTail p i hn t ht htn)
    intro G hG
    change δ*(p:ℝ)*n < |deg G i - (p:ℝ)*n| at hG
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left (δ*(p:ℝ)) (δ^2/2)) (Nat.cast_nonneg n)) hG
  have hg (a : Fin n × Fin n) : (Law p).real (g a) ≤ e := by
    by_cases hne : a.1 ≠ a.2
    · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (pairTail p hne hn t ht htn)
      intro G hG
      change t*n < _
      have hh : _ < _ := hG.2
      have htn' := mul_le_mul_of_nonneg_right (min_le_right (δ*(p:ℝ)) (δ^2/2)) (Nat.cast_nonneg (α := ℝ) n)
      dsimp [t,tol]
      linarith
    · have h : g a = ∅ := by ext G; simp [g,hne]
      rw [h, measureReal_empty]
      dsimp [e]; positivity
  rw [hb]
  calc
    _ ≤ (Law p).real (⋃ i, f i) + (Law p).real (⋃ a, g a) := measureReal_union_le _ _
    _ ≤ (∑ _ : Fin n, e) + (∑ _ : Fin n × Fin n, e) := by
      exact add_le_add ((measureReal_iUnion_fintype_le f).trans (sum_le_sum fun i _ => hf i))
        ((measureReal_iUnion_fintype_le g).trans (sum_le_sum fun a _ => hg a))
    _ ≤ _ := by
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      have hh : (-(t/2)^2*n/2) = -(decay p δ*n) := by unfold decay; dsimp [t]; ring
      dsimp [e]
      rw [hh]
      have hnn : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)*Real.exp (-(decay p δ*n)) by positivity) (show 0 ≤ (n:ℝ)-1 by linarith)]

lemma squareSum {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ι → Ω → ℝ)
    (hI : iIndepFun F μ) (hZ : ∀ i, ∫ ω, F i ω ∂μ = 0) (hF : ∀ i ω, |F i ω| ≤ 2) (i : ι) :
    (∫ ω, (F i ω)^2 ∂μ) ≤ ∫ ω, (∑ k, F k ω)^2 ∂μ := by
  classical
  have hs (k : ι) : variance (F k) μ = ∫ ω, (F k ω)^2 ∂μ :=
    variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable (hZ k)
  have hl : ∀ k ∈ (univ : Finset ι), MemLp (F k) 2 μ := by
    intro k _
    exact MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2 (ae_of_all _ (by simpa [Real.norm_eq_abs] using hF k))
  have hv := IndepFun.variance_sum hl (fun i _ j _ h => hI.indepFun h)
  have hm : AEStronglyMeasurable (∑ k, F k) μ := (measurable_of_countable _).aestronglyMeasurable
  rw [← hs]
  exact (single_le_sum (f := fun k => variance (F k) μ) (fun _ _ => variance_nonneg _ _) (mem_univ i)).trans
    (hv.symm.le.trans (by simpa [Finset.sum_apply] using (variance_le_expectation_sq hm)))

lemma diffSecond {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) (l : Outside i j) :
    2*((p:ℝ)*(1-(p:ℝ))) ≤ ∫ G, (deg G i - deg G j)^2 ∂Law p := by
  let F (k : Outside i j) (G : SimpleGraph (Fin n)) := H p G i k - H p G j k
  have he (G : SimpleGraph (Fin n)) : deg G i - deg G j = ∑ k, F k G := by
    simp only [deg, ← sum_sub_distrib]
    rw [splitTwo hij]
    simp only [xdiag, xsymm G j i, F, H, sub_sub_sub_cancel_right]
    ring
  have hz (k : Outside i j) : ∫ G, F k G ∂Law p = 0 := by
    simp only [F]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, hMean p k.2.1.symm, hMean p k.2.2.symm, sub_self]
  have hb (k : Outside i j) (G : SimpleGraph (Fin n)) : |F k G| ≤ 2 := by
    have h := abs_sub_le (H p G i k) (0:ℝ) (H p G j k)
    simp only [sub_zero, zero_sub, abs_neg] at h
    exact h.trans (by linarith [Habs p G i k,Habs p G j k])
  have h2 : ∫ G, (F l G)^2 ∂Law p = 2*((p:ℝ)*(1-(p:ℝ))) := by
    simp only [F, sub_sq]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_sub Integrable.of_finite Integrable.of_finite]
    have hmul : (∫ G, 2 * H p G i l * H p G j l ∂Law p) = 0 := by
      simp_rw [mul_assoc, integral_const_mul, hCross p hij l, mul_zero]
    rw [hmul, hSecond p l.2.1.symm, hSecond p l.2.2.symm]
    ring
  simpa only [he, h2] using squareSum (Law p) F (pairInd p hij (· - ·)) hz hb l

lemma intInd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) (c : ℝ) :
    (∫ x, s.indicator (fun _ => c) x ∂μ) = c * μ.real s := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm]

lemma lowerMean {n : ℕ} (p : unitInterval) (s : Set (SimpleGraph (Fin n))) (f : SimpleGraph (Fin n) → ℝ) (c : ℝ)
    (hf : ∀ G, f G ≤ (n:ℝ)^2) (hf' : ∀ G ∉ s, f G ≤ 4 * B n G)
    (hc : 2*c ≤ ∫ G, f G ∂Law p) (hs : (n:ℝ)^2 * (Law p).real s ≤ c) : c/4 ≤ mean n p (B n) := by
  classical
  have hm : MeasurableSet s := s.to_countable.measurableSet
  have h : ∀ G, f G ≤ 4 * B n G + s.indicator (fun _ => (n:ℝ)^2) G := by
    intro G
    by_cases hGs : G ∈ s
    · simp only [Set.indicator_of_mem hGs]
      linarith [hf G, (abs_nonneg _).trans (absAleB G)]
    · simp only [Set.indicator_of_notMem hGs, add_zero]
      exact hf' G hGs
  have h' := integral_mono (μ := Law p) (Integrable.of_finite (f := f)) Integrable.of_finite h
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, intInd _ hm] at h'
  change _ ≤ 4 * mean n p (B n) + _ at h'
  linarith

lemma probLower {n : ℕ} (p : unitInterval) : mean n p (B n) ≤ (n:ℝ)^6 * (Law p).real (nonzeroEvent n) := by
  have hm : MeasurableSet (nonzeroEvent n) := (nonzeroEvent n).to_countable.measurableSet
  rw [← intInd _ hm]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro G
  by_cases h : G ∈ nonzeroEvent n
  · simpa [Set.indicator_of_mem h] using Bl G
  · have hh : B n G = 0 := by simpa [nonzeroEvent] using h
    simp [hh, Set.indicator_of_notMem h]

lemma estMean {n : ℕ} (p : unitInterval) (s : Set (SimpleGraph (Fin n))) (c : ℝ) (hc : 0 ≤ c)
    (hgood : ∀ G ∉ s, |A n G| ≤ c * B n G) :
    |mean n p (A n)| ≤ c * mean n p (B n) + (n:ℝ)^6 * (Law p).real s := by
  classical
  have hm : MeasurableSet s := s.to_countable.measurableSet
  have h : ∀ G, |A n G| ≤ c * B n G + s.indicator (fun _ => (n:ℝ)^6) G := by
    intro G
    by_cases hGs : G ∈ s
    · simp only [Set.indicator_of_mem hGs]
      linarith [absAleB G, Bl G, mul_nonneg hc ((abs_nonneg _).trans (absAleB G))]
    · simp only [Set.indicator_of_notMem hGs, add_zero]
      exact hgood G hGs
  have h' := integral_mono (μ := Law p) Integrable.of_finite Integrable.of_finite h
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, intInd _ hm] at h'
  exact (abs_integral_le_integral_abs (f := A n)).trans h'

lemma estCond {n : ℕ} (p : unitInterval) (s : Set (SimpleGraph (Fin n))) (c : ℝ) (hc : 0 ≤ c)
    (hgood : ∀ G ∉ s, |A n G| ≤ c * B n G)
    (hPr : 0 < (Law p).real (nonzeroEvent n)) :
    |conditionalRatioMean n p| ≤ c + (Law p).real s / (Law p).real (nonzeroEvent n) := by
  classical
  let μ := Law (n := n) p
  let E := nonzeroEvent n
  let ν := ProbabilityTheory.cond μ E
  have hE : MeasurableSet E := E.to_countable.measurableSet
  have hs : MeasurableSet s := s.to_countable.measurableSet
  have hμ : μ E ≠ 0 := by
    intro he
    change 0 < (μ E).toReal at hPr
    rw [he, ENNReal.toReal_zero] at hPr
    exact lt_irrefl _ hPr
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hμ
  have h : ∀ G, |A n G / B n G| ≤ c + s.indicator (fun _ => (1:ℝ)) G := by
    intro G
    by_cases hB : B n G = 0
    · simp only [hB, div_zero, abs_zero]
      exact add_nonneg hc (Set.indicator_nonneg (fun _ _ => zero_le_one) G)
    have hB' : 0 < B n G := lt_of_le_of_ne ((abs_nonneg _).trans (absAleB G)) (Ne.symm hB)
    rw [abs_div, abs_of_nonneg hB'.le, div_le_iff₀ hB']
    by_cases hGs : G ∈ s
    · simp only [Set.indicator_of_mem hGs]
      linarith [absAleB G, mul_nonneg hc hB'.le]
    · simp only [Set.indicator_of_notMem hGs, add_zero]
      exact hgood G hGs
  have h' := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite h
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, intInd _ hs] at h'
  simp only [probReal_univ, one_smul, one_mul] at h'
  have hreal : ν.real s ≤ μ.real s / μ.real E := by
    unfold ν Measure.real
    rw [cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (measureReal_mono Set.inter_subset_right) (by positivity)
  exact (abs_integral_le_integral_abs (f := fun G => A n G / B n G)).trans (h'.trans (add_le_add le_rfl hreal))

lemma powExp (c : ℝ) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * Real.exp (-(c*n))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hh := h.const_mul (c^k)⁻¹
  simp only [mul_zero, Function.comp_def, mul_pow] at hh
  simpa only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul] using hh

lemma eventuallyGe (v a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, v ≤ a*n :=
  (tendsto_atTop.1 (tendsto_natCast_atTop_atTop.const_mul_atTop ha)) v

lemma badVanish (p : unitInterval) (hp : 0 < (p:ℝ)) (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * (Law p).real (Bad (n := n) p δ)) atTop (𝓝 0) := by
  have ht : 0 < tol p δ := lt_min (by positivity) (by positivity)
  have hc : 0 < decay p δ := by unfold decay; positivity
  have h := (powExp _ hc (k+2)).const_mul (4:ℝ)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ h
  filter_upwards [eventuallyGe 4 _ ht, eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hb := badBound p δ (by omega : 0 < n) ht hn
  calc
    _ ≤ (n:ℝ)^k * (4*(n:ℝ)^2 * Real.exp (-(decay p δ*n))) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma meanPos (p : unitInterval) (hp : 0 < (p:ℝ)) (hq : (p:ℝ) < 1) :
    ∀ᶠ n : ℕ in atTop, (p:ℝ)*(1-(p:ℝ))/4 ≤ mean n p (B n) := by
  let c : ℝ := (p:ℝ)*(1-(p:ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have hbad := (badVanish p hp (1/2) (by norm_num) 2).eventually (eventually_lt_nhds hc)
  filter_upwards [hbad, eventuallyGe 2 (p:ℝ) hp, eventually_ge_atTop (3:ℕ)] with n hb hn hn'
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun he => by have := congrArg Fin.val he; simp [i,j] at this
  let l : Outside i j := ⟨⟨2, by omega⟩, by constructor <;> intro he <;> have := congrArg Fin.val he <;> simp [i,j] at this⟩
  refine lowerMean p (Bad p (1/2)) (fun G => (deg G i - deg G j)^2) c ?_ ?_ (diffSecond p hij l) hb.le
  · intro G
    rw [← sq_abs (deg G i - deg G j)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [dn G i, dl G j], by linarith [dl G i,dn G j]⟩
  · intro G hG
    exact strongLower i j (fun k => (show 1 ≤ (p:ℝ)*n/2 by linarith).trans (goodDeg hp le_rfl hG k))

end OMA.RatioGraph

open OMA.RatioGraph

theorem OMA.solution : type_of% @OMA.S_mo_182290.main := by
  intro p hp hq
  let C : ℝ := (p:ℝ)*(1-(p:ℝ))/4
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : ∀ᶠ n : ℕ in atTop, C ≤ mean n p (B n) := meanPos p hp hq
  have hP (n : ℕ) (h : C ≤ mean n p (B n)) : 0 < (Law p).real (nonzeroEvent n) := by
    by_contra! hh
    have hm := probLower (n := n) p
    have hz : (Law p).real (nonzeroEvent n) = 0 := le_antisymm hh ENNReal.toReal_nonneg
    rw [hz, mul_zero] at hm
    linarith
  constructor
  · filter_upwards [hL] with n hn
    refine ⟨?_, (lt_of_lt_of_le hC hn).ne'⟩
    exact ENNReal.toReal_pos_iff.mp (hP n hn) |>.1
  · apply Metric.tendsto_nhds.2
    intro ε hε
    let δ : ℝ := min (1/2) (ε*(p:ℝ)/32)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ' : δ ≤ 1/2 := min_le_left _ _
    have hsmall : 4*δ/(p:ℝ) ≤ ε/8 := by
      apply (div_le_iff₀ hp).2
      have h : δ ≤ ε*(p:ℝ)/32 := min_le_right _ _
      linarith
    have hbad := (badVanish p hp δ hδ 6).eventually (eventually_lt_nhds (show (0:ℝ) < ε*C/8 by positivity))
    have hnd := eventuallyGe 2 (δ^2) (by positivity)
    filter_upwards [hL, hbad, hnd, eventually_ge_atTop (1:ℕ)] with n hBn hb hd hn
    have hBm : 0 < mean n p (B n) := hC.trans_le hBn
    have hPr := hP n hBn
    let s := Bad (n := n) p δ
    have hgood (G : SimpleGraph (Fin n)) (hg : G ∉ s) : |A n G| ≤ (4*δ/(p:ℝ))*B n G := by
      apply goodCmp hp hδ.le hδ' (by omega) _ hg
      have hx := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)
      nlinarith only [hx]
    have hM := estMean p s _ (show 0 ≤ 4*δ/(p:ℝ) by positivity) hgood
    have hQ := estCond p s _ (show 0 ≤ 4*δ/(p:ℝ) by positivity) hgood hPr
    change (n:ℝ)^6 * (Law p).real s < ε*C/8 at hb
    have hQ' : (Law p).real s / (Law p).real (nonzeroEvent n) < ε/8 := by
      apply (div_lt_iff₀ hPr).2
      have hm : C ≤ (n:ℝ)^6 * (Law p).real (nonzeroEvent n) := hBn.trans (probLower (n := n) p)
      have hn6 : (0:ℝ) < (n:ℝ)^6 := by positivity
      have hh : (n:ℝ)^6 * (Law p).real s < (n:ℝ)^6 * (ε/8 * (Law p).real (nonzeroEvent n)) := by
        have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ ε/8 by positivity)
        nlinarith only [hh,hb]
      exact lt_of_mul_lt_mul_left hh hn6.le
    have hM' : |mean n p (A n) / mean n p (B n)| ≤ ε/4 := by
      rw [abs_div, abs_of_pos hBm, div_le_iff₀ hBm]
      have h := mul_le_mul_of_nonneg_right hsmall hBm.le
      have h' := mul_le_mul_of_nonneg_left hBn (show 0 ≤ ε/8 by positivity)
      nlinarith only [hM, h, h', hb]
    rw [Real.dist_eq, sub_zero]
    exact (abs_sub _ _).trans_lt (by linarith [hQ, hQ', hsmall, hM'])
