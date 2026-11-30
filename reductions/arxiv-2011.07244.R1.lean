import OMAStatements.S_arxiv_2011_07244

namespace OMA.R_arxiv_2011_07244_R1

open OMA.S_arxiv_2011_07244

/- The model of radius r is Bogosel's equilateral curved three-cap body
   (arXiv:2610.36382, Section 2.2). Each cap is the intersection of all
   closed unit disks containing both the central r-disk and its apex.
   The three unit directions u have pairwise chord length √3. -/

/-- Compare a body at its own inradius to the equally spaced three caps. -/
def H1 : Prop :=
  ∀ K : Set Plane, IsUnitWidthBody K → ∀ p : ℝ, 1 ≤ p →
    ∃ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) ∧
      (∀ i j, i ≠ j → dist (u i) (u j) = Real.sqrt 3) ∧
      let r := inradius K
      firstEigenvalue K p ≤ firstEigenvalue
        (⋃ i : Fin 3, {x : Plane | ∀ c : Plane,
          Metric.closedBall 0 r ⊆ Metric.closedBall c 1 →
          (1 - r) • u i ∈ Metric.closedBall c 1 → x ∈ Metric.closedBall c 1}) p

/-- Compare the equilateral three-cap models across the admissible radii. -/
def H2 : Prop :=
  ∀ r : ℝ, 1 - 1 / Real.sqrt 3 ≤ r → r ≤ 1 / 2 →
    ∀ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) →
      (∀ i j, i ≠ j → dist (u i) (u j) = Real.sqrt 3) →
      ∀ v : Fin 3 → Plane, (∀ i j, i ≠ j → dist (v i) (v j) = 1) →
        ∀ p : ℝ, 1 ≤ p → firstEigenvalue
          (⋃ i : Fin 3, {x : Plane | ∀ c : Plane,
            Metric.closedBall 0 r ⊆ Metric.closedBall c 1 →
            (1 - r) • u i ∈ Metric.closedBall c 1 → x ∈ Metric.closedBall c 1}) p
          ≤ firstEigenvalue (reuleaux v) p

open Set Metric

theorem support_range {K : Set Plane} (hK : IsUnitWidthBody K) {u : Plane} (hu : ‖u‖ = 1) :
    ∃ a ∈ K, ∃ b ∈ K, inner ℝ u b - inner ℝ u a = 1 ∧
      ∀ z ∈ K, inner ℝ u a ≤ inner ℝ u z ∧ inner ℝ u z ≤ inner ℝ u b := by
  let S := (fun x : Plane => inner ℝ u x) '' K
  have hc : IsCompact S := hK.1.image (continuous_const.inner continuous_id)
  have hn : S.Nonempty := (hK.2.2.1.mono interior_subset).image _
  obtain ⟨a, ha, hmin⟩ := hc.sInf_mem hn
  obtain ⟨b, hb, hmax⟩ := hc.sSup_mem hn
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · simpa only [hmin, hmax] using (show sSup S - sInf S = 1 from hK.2.2.2 u hu)
  · intro z hz
    exact ⟨hmin.trans_le (csInf_le hc.bddBelow ⟨z,hz,rfl⟩),
      (le_csSup hc.bddAbove ⟨z,hz,rfl⟩).trans_eq hmax.symm⟩

theorem dist_le_one {K : Set Plane} (hK : IsUnitWidthBody K) {x y : Plane}
    (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ 1 := by
  by_cases h : x = y
  · simp [h]
  let u := ‖x-y‖⁻¹ • (x-y)
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
  obtain ⟨a, ha, b, hb, hab, he⟩ := support_range hK hu
  have heq : inner ℝ u x - inner ℝ u y = ‖x-y‖ := by
    rw [← inner_sub_right, show u = _ from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; field_simp
  rw [dist_eq_norm]
  linarith [(he x hx).2, (he y hy).1]

theorem mem_of_dist_le_one {K : Set Plane} (hK : IsUnitWidthBody K) {x : Plane}
    (hx : ∀ y ∈ K, dist x y ≤ 1) : x ∈ K := by
  by_contra hn
  obtain ⟨q,hq,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (hK.2.2.1.mono interior_subset) hK.1.isComplete hK.2.1 x
  have hp : 0 < ‖x-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hn (e ▸ hq)))
  let u := ‖x-q‖⁻¹ • (x-q)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
  obtain ⟨a,ha,b,hb,hab,hr⟩ := support_range hK hu
  have hpq := (norm_eq_iInf_iff_real_inner_le_zero hK.2.1 hq).mp hmin b hb
  have hqb : inner ℝ u b ≤ inner ℝ u q := by
    have : inner ℝ u (b-q) ≤ 0 := by
      rw [show u = _ from rfl, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hpq
    simpa [inner_sub_right] using this
  have hxq : inner ℝ u x - inner ℝ u q = ‖x-q‖ := by
    rw [← inner_sub_right, show u = _ from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; field_simp
  have hxa := real_inner_le_norm u (x-a)
  rw [hu, one_mul, inner_sub_right, ← dist_eq_norm] at hxa
  linarith [hx a ha]

theorem admissible_radius_le_half {K : Set Plane} (hK : IsUnitWidthBody K)
    {r : ℝ} (hr : 0 ≤ r) {c : Plane} (hc : closedBall c r ⊆ K) : r ≤ 1 / 2 := by
  let e : Plane := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hA : c + r • e ∈ closedBall c r := by
    simp [Metric.mem_closedBall, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hr]
  have hB : c - r • e ∈ closedBall c r := by
    simp [Metric.mem_closedBall, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hr]
  have hab := dist_le_one hK (hc hA) (hc hB)
  rw [dist_eq_norm, show c + r • e - (c - r • e) = (2*r) • e by module,
    norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hab
  linarith

theorem inradius_le_half {K : Set Plane} (hK : IsUnitWidthBody K) : inradius K ≤ 1 / 2 := by
  obtain ⟨x,hx⟩ := hK.2.2.1.mono interior_subset
  apply csSup_le
  · exact ⟨0, le_rfl, x, by simpa using hx⟩
  · rintro r ⟨hr,c,hc⟩
    exact admissible_radius_le_half hK hr hc

theorem ball_complement {K : Set Plane} (hK : IsUnitWidthBody K) {c : Plane} {R : ℝ}
    (hc : ∀ y ∈ K, dist c y ≤ R) : closedBall c (1-R) ⊆ K := by
  intro x hx
  apply mem_of_dist_le_one hK
  intro y hy
  have hxc : dist x c ≤ 1-R := hx
  linarith [dist_triangle x c y, hc y hy]

theorem norm_sub_square (x y : Plane) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*inner ℝ x y := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_left, inner_sub_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]
  ring

theorem jung_norm_bound {z : Plane} (hz : 3 * ‖z‖^2 ≤ 1) : ‖z‖ ≤ 1/Real.sqrt 3 := by
  have hs : 0 < Real.sqrt 3 := by positivity
  have he : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply (le_div_iff₀ hs).2
  have hh : (‖z‖ * Real.sqrt 3)^2 ≤ 1 := by rwa [mul_pow, he, mul_comm]
  nlinarith [sq_nonneg (‖z‖ * Real.sqrt 3 - 1), norm_nonneg z]

theorem three_points_longest (x y : Plane)
    (hx : ‖x‖ ≤ ‖x-y‖) (hy : ‖y‖ ≤ ‖x-y‖) (hxy : ‖x-y‖ ≤ 1) :
    ∃ w : Plane, ‖w‖ ≤ 1/Real.sqrt 3 ∧
      ‖w-x‖ ≤ 1/Real.sqrt 3 ∧ ‖w-y‖ ≤ 1/Real.sqrt 3 := by
  let a := ‖x‖^2
  let b := ‖y‖^2
  let j := inner ℝ x y
  let c := ‖x-y‖^2
  have habc : c = a+b-2*j := norm_sub_square _ _
  have hax : a ≤ c := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hby : b ≤ c := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hc : c ≤ 1 := by simpa [c] using (pow_le_pow_left₀ (norm_nonneg _) hxy 2)
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hsym : inner ℝ y x = inner ℝ x y := real_inner_comm _ _
  by_cases h : j ≤ 0
  · let w := (1/2 : ℝ) • (x + y)
    have hw : ‖w‖^2 = (a+b+2*j)/4 := by
      change ‖(1/2 : ℝ) • (x+y)‖^2 = _
      rw [norm_smul, show ‖(1/2 : ℝ)‖ = 1/2 by norm_num, mul_pow,
        ← real_inner_self_eq_norm_sq (x+y), inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hsym]
      dsimp only [a,b,j]; ring
    have hA : w-x = (-1/2 : ℝ) • (x-y) := by dsimp only [w]; module
    have hB : w-y = (1/2 : ℝ) • (x-y) := by dsimp only [w]; module
    refine ⟨w, jung_norm_bound (by linarith), jung_norm_bound ?_, jung_norm_bound ?_⟩
    · rw [hA,norm_smul,show ‖(-1/2 : ℝ)‖ = 1/2 by norm_num, mul_pow]
      change 3*((1/2)^2*c) ≤ 1
      linarith
    · rw [hB,norm_smul,show ‖(1/2 : ℝ)‖ = 1/2 by norm_num, mul_pow]
      change 3*((1/2)^2*c) ≤ 1
      linarith
  · have hj : 0 < j := lt_of_not_ge h
    have hja : 2*j ≤ a := by linarith
    have hjb : 2*j ≤ b := by linarith
    have hprod : 4*j^2 ≤ a*b := by
      nlinarith [mul_le_mul hja hjb (by linarith : 0 ≤ 2*j) ha]
    let D := a*b-j^2
    have hD : 0 < D := by dsimp [D]; nlinarith [sq_pos_of_pos hj]
    let s := b*(a-j)/(2*D)
    let t := a*(b-j)/(2*D)
    let w := s • x + t • y
    have hwx : inner ℝ w x = a / 2 := by
      simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hsym]
      change s*a+t*j=a/2
      dsimp only [s,t]; field_simp [hD.ne']; dsimp [D]; ring
    have hwy : inner ℝ w y = b / 2 := by
      simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      change s*j+t*b=b/2
      dsimp only [s,t]; field_simp [hD.ne']; dsimp [D]; ring
    have hw : ‖w‖^2 = a*b*c/(4*D) := by
      rw [← real_inner_self_eq_norm_sq]
      calc
        inner ℝ w w = s * inner ℝ w x + t * inner ℝ w y := by
          change inner ℝ w (s • x + t • y) = _
          rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
        _ = a*b*c/(4*D) := by
          rw [hwx,hwy,habc]; dsimp only [s,t]; field_simp [hD.ne']; ring
    have hw' : 3 * ‖w‖^2 ≤ 1 := by
      rw [hw, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hc (mul_nonneg ha hb)
      dsimp only [D]; linarith
    have h1 : ‖w-x‖^2 = ‖w‖^2 := by rw [norm_sub_square,hwx]; change _ + a - 2*(a/2) = _; ring
    have h2 : ‖w-y‖^2 = ‖w‖^2 := by rw [norm_sub_square,hwy]; change _ + b - 2*(b/2) = _; ring
    exact ⟨w, jung_norm_bound hw', jung_norm_bound (by simpa only [h1] using hw'),
      jung_norm_bound (by simpa only [h2] using hw')⟩

theorem ordered_triangle (o a b : Plane)
    (ha : dist a o ≤ dist a b) (hb : dist b o ≤ dist a b) (hab : dist a b ≤ 1) :
    ∃ w : Plane, dist w o ≤ 1/Real.sqrt 3 ∧ dist w a ≤ 1/Real.sqrt 3 ∧
      dist w b ≤ 1/Real.sqrt 3 := by
  have he : a-o-(b-o)=a-b := by abel
  rw [dist_eq_norm] at ha hb hab
  obtain ⟨w,hwo,hwa,hwb⟩ := three_points_longest (a-o) (b-o)
    (by simpa only [he,dist_eq_norm] using ha) (by simpa only [he,dist_eq_norm] using hb)
    (by rwa [he])
  use w+o
  simpa only [dist_eq_norm, add_sub_cancel_right, show w+o-a=w-(a-o) by abel,
    show w+o-b=w-(b-o) by abel] using And.intro hwo (And.intro hwa hwb)

theorem jung_three_points (a b c : Plane) (hab : dist a b ≤ 1)
    (hbc : dist b c ≤ 1) (hca : dist c a ≤ 1) :
    ∃ w : Plane, dist w a ≤ 1/Real.sqrt 3 ∧ dist w b ≤ 1/Real.sqrt 3 ∧
      dist w c ≤ 1/Real.sqrt 3 := by
  by_cases ha : dist a b ≤ dist b c
  · by_cases hc : dist c a ≤ dist b c
    · exact ordered_triangle a b c (by rwa [dist_comm b a]) hc hbc
    · obtain ⟨w,hw1,hw2,hw3⟩ := ordered_triangle b c a
        (by rw [dist_comm c b]; linarith) (by linarith) hca
      exact ⟨w,hw3,hw1,hw2⟩
  · by_cases hc : dist c a ≤ dist a b
    · obtain ⟨w,hw1,hw2,hw3⟩ := ordered_triangle c a b
        (by rwa [dist_comm a c]) (by linarith) hab
      exact ⟨w,hw2,hw3,hw1⟩
    · obtain ⟨w,hw1,hw2,hw3⟩ := ordered_triangle b c a
        (by rw [dist_comm c b]; linarith) (by linarith) hca
      exact ⟨w,hw3,hw1,hw2⟩

lemma planar_ball_of_triples (K : Set Plane) (hK : K.Nonempty) (R : ℝ)
    (h : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K,
      ∃ w : Plane, dist w a ≤ R ∧ dist w b ≤ R ∧ dist w c ≤ R) :
    ∃ w : Plane, ∀ a ∈ K, dist w a ≤ R := by
  classical
  obtain ⟨q, hq⟩ := hK
  let F (a : K) := Metric.closedBall (a : Plane) R
  have hinter : (⋂ a : K, F a).Nonempty := by
    apply Convex.helly_theorem_compact' (𝕜 := ℝ)
      (fun a : K => convex_closedBall (a : Plane) R)
      (fun a : K => isCompact_closedBall (a : Plane) R)
    intro I hI
    have hcard : I.card ≤ 3 := by simpa [Plane] using hI
    have hcover : ∃ a b c : K, ∀ i ∈ I, i = a ∨ i = b ∨ i = c := by
      have hc : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · obtain rfl := Finset.card_eq_zero.mp h0
        exact ⟨⟨q, hq⟩, ⟨q, hq⟩, ⟨q, hq⟩, by simp⟩
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨a, a, a, by simp⟩
      · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
        exact ⟨a, b, b, by simp⟩
      · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp h3
        exact ⟨a, b, c, by simp⟩
    obtain ⟨a, b, c, hcover⟩ := hcover
    obtain ⟨w, ha, hb, hc⟩ := h a a.property b b.property c c.property
    refine ⟨w, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
    rcases hcover i hi with rfl | rfl | rfl
    exacts [ha, hb, hc]
  obtain ⟨w, hw⟩ := hinter
  exact ⟨w, fun a ha => Set.mem_iInter.mp hw ⟨a, ha⟩⟩

theorem sharp_inradius_bounds {K : Set Plane} (hK : IsUnitWidthBody K) :
    1 - 1 / Real.sqrt 3 ≤ inradius K ∧ inradius K ≤ 1 / 2 := by
  obtain ⟨w,hw⟩ := planar_ball_of_triples K (hK.2.2.1.mono interior_subset) (1/Real.sqrt 3)
    (fun a ha b hb c hc => jung_three_points a b c (dist_le_one hK ha hb)
      (dist_le_one hK hb hc) (dist_le_one hK hc ha))
  refine ⟨le_csSup ?_ ?_, inradius_le_half hK⟩
  · exact ⟨1/2, fun r ⟨hr,c,hc⟩ => admissible_radius_le_half hK hr hc⟩
  · have hs : 1 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).2 hs), w, ball_complement hK hw⟩

lemma triangle_variance (x a b c : Plane) :
    dist x a ^ 2 + dist x b ^ 2 + dist x c ^ 2 =
      3 * dist x ((1 / 3 : ℝ) • (a + b + c)) ^ 2 +
      (dist a b ^ 2 + dist a c ^ 2 + dist b c ^ 2) / 3 := by
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_right, real_inner_smul_right, real_inner_comm]
  ring

lemma radius_add_dist_le_of_subset {x z : Plane} {r R : ℝ} (hr : 0 ≤ r)
    (h : 0 < dist x z) (hs : Metric.closedBall x r ⊆ Metric.closedBall z R) :
    r + dist x z ≤ R := by
  let t := r / dist x z
  have ht : 0 ≤ t := div_nonneg hr h.le
  have ht' : t * ‖x - z‖ = r := by
    rw [← dist_eq_norm]
    exact div_mul_cancel₀ _ h.ne'
  let y := x + t • (x - z)
  have hy : y ∈ Metric.closedBall x r := by
    change dist (x + t • (x - z)) x ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ht, ht']
  have hyz : y - z = (1 + t) • (x - z) := by
    dsimp [y]
    rw [add_smul, one_smul]
    abel
  have hdist : dist y z = r + dist x z := by
    rw [dist_eq_norm, hyz, norm_smul_of_nonneg (by linarith : 0 ≤ 1 + t), add_mul, one_mul,
      ht', add_comm, ← dist_eq_norm]
  rw [← hdist]
  exact hs hy

lemma equilateral_inradius (v : Fin 3 → Plane)
    (hv : ∀ i j, i ≠ j → dist (v i) (v j) = 1) :
    inradius (reuleaux v) = 1 - 1 / Real.sqrt 3 := by
  let d := 1 / Real.sqrt 3
  have hd : 0 < d := by dsimp [d]; positivity
  have hd2 : d ^ 2 = 1 / 3 := by
    dsimp [d]
    norm_num [div_pow, Real.sq_sqrt]
  have h01 := hv 0 1 (by decide)
  have h02 := hv 0 2 (by decide)
  have h12 := hv 1 2 (by decide)
  let g := (1 / 3 : ℝ) • (v 0 + v 1 + v 2)
  have hsum (x : Plane) : dist x (v 0) ^ 2 + dist x (v 1) ^ 2 + dist x (v 2) ^ 2 =
      3 * dist x g ^ 2 + 1 := by
    have h := triangle_variance x (v 0) (v 1) (v 2)
    rw [h01, h02, h12] at h
    norm_num [g] at h ⊢
    exact h
  have hg (i : Fin 3) : dist g (v i) = d := by
    have h := hsum (v i)
    have hn : 0 ≤ dist (v i) g := dist_nonneg
    rw [dist_comm g (v i)]
    fin_cases i <;>
      simp_all only [Fin.isValue, Fin.reduceFinMk, dist_self,
        dist_comm (v 1) (v 0), dist_comm (v 2) (v 0), dist_comm (v 2) (v 1),
        one_pow] <;> nlinarith only [h, hd2, hd, hn]
  have hfar (x : Plane) : ∃ i, d ≤ dist x (v i) := by
    by_contra! small
    have hs (i : Fin 3) : dist x (v i) ^ 2 < d ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr (small i))
        (add_pos_of_pos_of_nonneg hd (dist_nonneg (x := x) (y := v i)))]
    linarith [hs 0, hs 1, hs 2, hsum x, sq_nonneg (dist x g)]
  let radii := {r : ℝ | 0 ≤ r ∧ ∃ x : Plane, Metric.closedBall x r ⊆ reuleaux v}
  have hmem : 1 - d ∈ radii := by
    refine ⟨by nlinarith only [hd2, hd], g, ?_⟩
    intro x hx
    refine Set.mem_iInter.mpr fun i => ?_
    apply Metric.closedBall_subset_closedBall' (x := g) (y := v i) _ hx
    rw [hg i]
    linarith
  have hub : ∀ r ∈ radii, r ≤ 1 - d := by
    rintro r ⟨hr, x, hx⟩
    obtain ⟨i, hi⟩ := hfar x
    have hsub : Metric.closedBall x r ⊆ Metric.closedBall (v i) 1 := by
      intro y hy
      exact Set.mem_iInter.mp (hx hy) i
    linarith [radius_add_dist_le_of_subset hr (hd.trans_le hi) hsub]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2011_07244.main := by
  intro h1 h2 v hv K hK
  obtain ⟨hlo, hhi⟩ := sharp_inradius_bounds hK
  constructor
  · intro p hp
    obtain ⟨u, hu, hside, hcap⟩ := h1 K hK p hp
    exact hcap.trans (h2 (inradius K) hlo hhi u hu hside v hv p hp)
  · rw [equilateral_inradius v hv]
    have hs : 1 < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hpos : 0 < 1 - 1 / Real.sqrt 3 :=
      sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < Real.sqrt 3)).2 (by linarith))
    exact inv_anti₀ hpos hlo

end OMA.R_arxiv_2011_07244_R1
