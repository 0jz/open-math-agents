import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2

-- Reduction Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1 of step Erdos23.erdos_23.variants.n5.R3.H2.R2.H2
-- Credit: @Jwolf52

/-! Split the low-degree step by the edge count m. Let A = 2m be the ordered
edge count. Proved here:
* m at most 60 (edge_piece). Pick an edge xy with d(x)+d(y) at least 4m/25.
  Colour N(x) against N(y); both are independent sets. Extend to a colouring
  with fewest monochromatic edges among those that keep this pattern. Single
  flips and the flip of all outside vertices give the random-cut bound
  (m - e(N(x) u N(y)))/2, and e(N(x) u N(y)) is at least d(x)+d(y)-1.
  Degrees are integers and the loss is an integer (mono_even), which gives m = 59, 60.
* m equal to 123 or 124 (dense_edge). The degree sequence forces a large
  degree sum over some neighbourhood (integer arithmetic on squared degrees).
* m at least 125 (dense). Colour one neighbourhood against the rest. Summed over
  all vertices these cuts lose 25 A minus twice the sum of squared degrees.
  Cauchy-Schwarz gives the bound m - 4 m^2 / n^2 of Erdos, Faudree, Pach and
  Spencer.
* at most 596 closed five-walks, any m (few_c5). Ball cut around x: put x and
  the vertices at distance two on one side, N(x) on the other. Inside the ball
  only edges of the distance-two layer are lost, and each closes a five-walk
  through x. Averaging over x and Cauchy-Schwarz close the case.
Open, for graphs with at least 597 closed five-walks (60 five-cycles): H1 (61 to 99 edges) and H2 (100 to 122 edges), split at 100 edges, the
high-density threshold of Balogh, Clemen and Lidicky at this order. -/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    121 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 199 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    200 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 245 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

lemma same_add_other (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) (u : Fin 25) :
    (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
      (∑ v, if G.Adj u v ∧ f u ≠ f v then 1 else 0 : ℕ) =
      ∑ v, if G.Adj u v then 1 else 0 := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : G.Adj u v <;> by_cases e : f u = f v <;> simp [h, e]

lemma erase_key (u : Fin 25) (w : Fin 25 → Fin 25 → ℕ)
    (sym : ∀ i j, w i j = w j i) (diag : w u u = 0) :
    (∑ i, ∑ j, w i j) =
      (∑ i ∈ univ.erase u, ∑ j ∈ univ.erase u, w i j) + 2 * (∑ j ∈ univ.erase u, w u j) := by
  have hu : u ∈ (univ : Finset (Fin 25)) := mem_univ u
  conv_lhs => rw [← insert_erase hu]
  simp only [sum_insert (notMem_erase u univ), diag, zero_add, sum_add_distrib]
  have swap : (∑ i ∈ univ.erase u, w i u) = ∑ i ∈ univ.erase u, w u i :=
    sum_congr rfl (fun i _ => sym i u)
  omega

/-- Split the ordered monochromatic sum at the vertex `u`. -/
lemma split_at (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) (u : Fin 25) :
    (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0 : ℕ) =
      (∑ i ∈ univ.erase u, ∑ j ∈ univ.erase u,
        if G.Adj i j ∧ f i = f j then 1 else 0) +
      2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) := by
  rw [erase_key u (fun i j => if G.Adj i j ∧ f i = f j then 1 else 0)
    (fun i j => by simp only [G.adj_comm i j, @eq_comm _ (f i)])
    (if_neg (fun h => G.loopless.irrefl u h.1))]
  have row : (∑ j ∈ univ.erase u, if G.Adj u j ∧ f u = f j then 1 else 0 : ℕ) =
      ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 := by
    rw [← add_sum_erase univ _ (mem_univ u), if_neg (fun h => G.loopless.irrefl u h.1), zero_add]
  rw [row]

/-- A colouring with fewest monochromatic pairs keeps at most half of the edges
at each vertex inside its own class. -/
lemma local_opt (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) (u : Fin 25)
    (hmin : (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0 : ℕ) ≤
        ∑ i, ∑ j, if G.Adj i j ∧ (Function.update f u (!f u)) i =
          (Function.update f u (!f u)) j then 1 else 0) :
    2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
      ∑ v, if G.Adj u v then 1 else 0 := by
  set g := Function.update f u (!f u) with hg
  have hgu : g u = !f u := by simp [hg]
  have hgo : ∀ v, v ≠ u → g v = f v := fun v hv => by simp [hg, hv]
  have inner : (∑ i ∈ univ.erase u, ∑ j ∈ univ.erase u,
        if G.Adj i j ∧ g i = g j then 1 else 0 : ℕ) =
      ∑ i ∈ univ.erase u, ∑ j ∈ univ.erase u,
        if G.Adj i j ∧ f i = f j then 1 else 0 := by
    apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
    rw [hgo i (ne_of_mem_erase hi), hgo j (ne_of_mem_erase hj)]
  have sg : (∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) =
      ∑ v, if G.Adj u v ∧ f u ≠ f v then 1 else 0 := by
    apply sum_congr rfl
    intro v _
    by_cases hv : v = u
    · subst hv; simp
    · rw [hgu, hgo v hv]
      by_cases e : f u = f v <;> cases hfu : f u <;> simp_all
  have h1 := split_at G f u
  have h2 := split_at G g u
  have h3 := hmin
  have h4 := same_add_other G f u
  rw [inner, sg] at h2
  omega

/-- Sparse range: at most 50 edges. -/
theorem sparse (G : SimpleGraph (Fin 25))
    (h : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 100) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨f, -, hf⟩ := exists_min_image (univ : Finset (Fin 25 → Bool))
    (fun g => (∑ u, ∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 : ℕ))
    ⟨fun _ => true, mem_univ _⟩
  refine ⟨f, ?_⟩
  have hmin := fun g => hf g (mem_univ g)
  have : 2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
    rw [mul_sum]
    exact sum_le_sum (fun u _ => local_opt G f u (hmin _))
  omega

/-- Neighbourhood colouring identity in a triangle-free graph. -/
lemma nbhd_identity (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (x : Fin 25) :
    (∑ u, ∑ v, if G.Adj u v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0 : ℕ) +
      2 * (∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 : ℕ)
      = ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  have tri : ∀ a b, G.Adj x a → G.Adj x b → G.Adj a b → False := by
    intro a b ha hb hab
    exact ht {x, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)
  have pt : ∀ a b, (if G.Adj a b ∧ decide (G.Adj x a) = decide (G.Adj x b) then 1 else 0)
      + ((if G.Adj x a then (if G.Adj a b then 1 else 0) else 0)
        + (if G.Adj x b then (if G.Adj a b then 1 else 0) else 0))
      = (if G.Adj a b then 1 else 0 : ℕ) := by
    intro a b
    by_cases hab : G.Adj a b
    · by_cases ha : G.Adj x a <;> by_cases hb : G.Adj x b
      · exact (tri a b ha hb hab).elim
      all_goals simp [hab, ha, hb]
    · simp [hab]
  have s1 : (∑ a, ∑ b, if G.Adj x a then (if G.Adj a b then 1 else 0) else 0 : ℕ)
      = ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 := by
    apply sum_congr rfl; intro a _
    by_cases ha : G.Adj x a <;> simp [ha]
  have s2 : (∑ a, ∑ b, if G.Adj x b then (if G.Adj a b then 1 else 0) else 0 : ℕ)
      = ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro b _
    by_cases hb : G.Adj x b
    · simp only [hb, if_true]
      apply sum_congr rfl; intro a _
      simp [G.adj_comm]
    · simp [hb]
  have split : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) =
      (∑ u, ∑ v, if G.Adj u v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0) +
      ((∑ a, ∑ b, if G.Adj x a then (if G.Adj a b then 1 else 0) else 0 : ℕ) +
        (∑ a, ∑ b, if G.Adj x b then (if G.Adj a b then 1 else 0) else 0 : ℕ)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro a _
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro b _
    exact (pt a b).symm
  rw [split, s1, s2]
  ring

lemma sum_nbhd (G : SimpleGraph (Fin 25)) :
    (∑ x, ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 : ℕ) =
      ∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2 := by
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  rw [sq, sum_mul]
  apply sum_congr rfl; intro x _
  by_cases h : G.Adj x a
  · simp [h, G.adj_comm a x]
  · simp [h, G.adj_comm a x]

/-- Dense range: at least 125 edges. -/
theorem dense (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (h : 250 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ)) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  by_contra hno
  simp only [not_exists, not_le] at hno
  set A := (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) with hA
  set d := fun a => (∑ v, if G.Adj a v then 1 else 0 : ℕ) with hd
  have big : ∀ x, 51 ≤ (∑ u, ∑ v,
      if G.Adj u v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0 : ℕ) :=
    fun x => hno (fun v => decide (G.Adj x v))
  have tot : 25 * 51 ≤ ∑ x, (∑ u, ∑ v,
      if G.Adj u v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0 : ℕ) := by
    have := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin 25))) => big x)
    simpa using this
  have id : (∑ x, (∑ u, ∑ v,
      if G.Adj u v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0 : ℕ)) +
      2 * ∑ a, d a ^ 2 = 25 * A := by
    rw [hd, ← sum_nbhd, mul_sum, ← sum_add_distrib]
    rw [show 25 * A = ∑ _x : Fin 25, A by simp]
    exact sum_congr rfl (fun x _ => nbhd_identity G ht x)
  have cs : (∑ a, d a) ^ 2 ≤ 25 * ∑ a, d a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 25))) (f := d)
    simpa using this
  have sd : (∑ a, d a) = A := rfl
  rw [sd] at cs
  nlinarith

/-- Ordered edge counts by position relative to a vertex set `P`. -/
lemma adj_split (G : SimpleGraph (Fin 25)) (P : Finset (Fin 25)) :
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) =
      (∑ u, ∑ v, if u ∈ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
      2 * (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v then 1 else 0 : ℕ) := by
  have swap : (∑ u, ∑ v, if u ∈ P ∧ v ∉ P ∧ G.Adj u v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> simp [hu, hv, G.adj_comm]
  have expand : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) =
      (∑ u, ∑ v, if u ∈ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∈ P ∧ v ∉ P ∧ G.Adj u v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v then 1 else 0 : ℕ) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro u _
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> simp [hu, hv]
  rw [expand, swap]
  ring

/-- Monochromatic ordered pairs of a colouring that is proper inside `P`. -/
lemma mono_split (G : SimpleGraph (Fin 25)) (P : Finset (Fin 25)) (f : Fin 25 → Bool)
    (hf : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → f u ≠ f v) :
    (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) =
      2 * (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) := by
  have swap : (∑ u, ∑ v, if u ∈ P ∧ v ∉ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> simp [hu, hv, G.adj_comm, eq_comm]
  rw [two_mul]
  nth_rewrite 2 [← swap]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro u _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro v _
  by_cases hu : u ∈ P <;> by_cases hv : v ∈ P
  · have : ¬ (G.Adj u v ∧ f u = f v) := fun h => hf u hu v hv h.1 h.2
    simp [hu, hv, this]
  all_goals simp [hu, hv]

/-- Fix a colouring on `P` that is proper inside `P`. Some extension loses at most
half of the ordered edges that are not inside `P`. -/
theorem piece_bound (G : SimpleGraph (Fin 25)) (P : Finset (Fin 25)) (c : Fin 25 → Bool)
    (hc : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → c u ≠ c v) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if u ∈ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) ≤
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
  obtain ⟨f, hfC, hmin⟩ := exists_min_image
    (univ.filter (fun f : Fin 25 → Bool => ∀ u ∈ P, f u = c u))
    (fun g => (∑ u, ∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 : ℕ))
    ⟨c, by simp⟩
  have hfP : ∀ u ∈ P, f u = c u := (mem_filter.mp hfC).2
  have proper : ∀ g : Fin 25 → Bool, (∀ u ∈ P, g u = c u) →
      ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → g u ≠ g v := by
    intro g hg u hu v hv h
    rw [hg u hu, hg v hv]; exact hc u hu v hv h
  refine ⟨f, ?_⟩
  -- the flip of every vertex outside `P`
  set g := fun v => if v ∈ P then f v else !f v with hg
  have hgC : ∀ u ∈ P, g u = c u := fun u hu => by simp [hg, hu, hfP u hu]
  have hfg := hmin g (mem_filter.mpr ⟨mem_univ _, hgC⟩)
  have sf := mono_split G P f (proper f hfP)
  have sg := mono_split G P g (proper g hgC)
  have aflip : (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> by_cases h : G.Adj u v <;>
      simp [hg, hu, hv, h] <;> cases f u <;> cases f v <;> simp
  have bflip : (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 := by
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> simp [hg, hu, hv]
  -- single flips outside `P`
  have single : ∀ u, u ∉ P →
      2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
        ∑ v, if G.Adj u v then 1 else 0 := by
    intro u hu
    apply local_opt G f u
    apply hmin
    refine mem_filter.mpr ⟨mem_univ _, fun w hw => ?_⟩
    have : w ≠ u := fun e => hu (e ▸ hw)
    simp [this, hfP w hw]
  have sumS : (∑ u, if u ∉ P then 2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) else 0 : ℕ)
      ≤ ∑ u, if u ∉ P then (∑ v, if G.Adj u v then 1 else 0) else 0 := by
    apply sum_le_sum; intro u _
    by_cases hu : u ∈ P
    · simp [hu]
    · simp only [hu, not_false_eq_true, if_true]; exact single u hu
  have lhs : (∑ u, if u ∉ P then 2 * (∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) else 0 : ℕ)
      = 2 * ((∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ)) := by
    rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]
    by_cases hu : u ∈ P
    · simp [hu]
    · rw [if_pos hu]
      refine congrArg (fun t => 2 * t) (sum_congr rfl (fun v _ => ?_))
      by_cases hv : v ∈ P <;> simp [hu, hv]
  have rhs : (∑ u, if u ∉ P then (∑ v, if G.Adj u v then 1 else 0) else 0 : ℕ)
      = (∑ u, ∑ v, if u ∉ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0 : ℕ) +
        (∑ u, ∑ v, if u ∉ P ∧ v ∉ P ∧ G.Adj u v then 1 else 0 : ℕ) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]
    by_cases hu : u ∈ P
    · simp [hu]
    · rw [if_pos hu]
      apply sum_congr rfl; intro v _
      by_cases hv : v ∈ P <;> simp [hu, hv]
  have tot := adj_split G P
  rw [lhs, rhs] at sumS
  omega

/-- An ordered edge with large degree sum. -/
lemma heavy_edge (G : SimpleGraph (Fin 25)) (hpos : 1 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ)) :
    ∃ x y, G.Adj x y ∧ 2 * (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤
      25 * ((∑ v, if G.Adj x v then 1 else 0 : ℕ) + (∑ v, if G.Adj y v then 1 else 0 : ℕ)) := by
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  obtain ⟨d, hd⟩ : ∃ d : Fin 25 → ℕ, ∀ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) = d a :=
    ⟨_, fun _ => rfl⟩
  simp only [hd] at hno hpos
  obtain ⟨A, hA⟩ : ∃ A, (∑ a, d a) = A := ⟨_, rfl⟩
  rw [hA] at hno hpos
  have pt : ∀ x y, (if G.Adj x y then 25 * (d x + d y) else 0) ≤
      (if G.Adj x y then 2 * A - 1 else 0) := by
    intro x y
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos h]; have := hno x y h; omega
    · rw [if_neg h, if_neg h]
  have up : (∑ x, ∑ y, if G.Adj x y then 25 * (d x + d y) else 0) ≤
      ∑ x, ∑ y, if G.Adj x y then 2 * A - 1 else 0 :=
    sum_le_sum (fun x _ => sum_le_sum (fun y _ => pt x y))
  have r1 : (∑ x, ∑ y, if G.Adj x y then 2 * A - 1 else 0) = (2 * A - 1) * A := by
    rw [show (2 * A - 1) * A = (2 * A - 1) * ∑ a, d a from by rw [hA], mul_sum]
    apply sum_congr rfl; intro x _
    rw [← hd x, mul_sum]; apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero]
  have e1 : (∑ x, ∑ y, if G.Adj x y then d x else 0) = ∑ a, d a ^ 2 := by
    apply sum_congr rfl; intro x _
    rw [sq]; nth_rewrite 2 [← hd x]
    rw [sum_mul]; apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos h, one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  have e2 : (∑ x, ∑ y, if G.Adj x y then d y else 0) = ∑ a, d a ^ 2 := by
    rw [sum_comm, ← e1]; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  have r2 : (∑ x, ∑ y, if G.Adj x y then 25 * (d x + d y) else 0) =
      50 * ∑ a, d a ^ 2 := by
    have : ∀ x y, (if G.Adj x y then 25 * (d x + d y) else 0) =
        25 * (if G.Adj x y then d x else 0) + 25 * (if G.Adj x y then d y else 0) := by
      intro x y
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h, if_pos h, mul_add]
      · rw [if_neg h, if_neg h, if_neg h]
    simp_rw [this, sum_add_distrib, ← mul_sum, e1, e2]
    ring
  have cs : (∑ a, d a) ^ 2 ≤ 25 * ∑ a, d a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 25))) (f := d)
    simpa using this
  rw [hA] at cs
  rw [r1, r2] at up
  have h3 : 2 * A ^ 2 ≤ (2 * A - 1) * A := by nlinarith
  have h4 : (2 * A - 1) * A + A = 2 * A ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, A = k + 1 := ⟨A - 1, by omega⟩
    subst hk; rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
  omega

/-- The ordered monochromatic count is even: it is twice an edge count. -/
lemma mono_even (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) :
    ∃ k, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) = 2 * k := by
  let M : SimpleGraph (Fin 25) := {
    Adj := fun u v => G.Adj u v ∧ f u = f v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  refine ⟨M.edgeFinset.card, ?_⟩
  rw [← OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum M]

/-- Up to 60 edges: colour the two neighbourhoods of a heavy edge apart. -/
theorem edge_piece (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (h1 : 1 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ))
    (h2 : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 120) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨x, y, hxy, heavy⟩ := heavy_edge G h1
  have tri : ∀ z a b, G.Adj z a → G.Adj z b → G.Adj a b → False := fun z a b ha hb hab =>
    ht {z, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)
  set P := univ.filter (fun v => G.Adj x v ∨ G.Adj y v) with hP
  have hc : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → decide (G.Adj x u) ≠ decide (G.Adj x v) := by
    intro u hu v hv h
    simp only [hP, mem_filter, mem_univ, true_and] at hu hv
    by_cases a : G.Adj x u <;> by_cases b : G.Adj x v
    · exact (tri x u v a b h).elim
    · simp [a, b]
    · simp [a, b]
    · exact (tri y u v (hu.resolve_left a) (hv.resolve_left b) h).elim
  obtain ⟨f, hf⟩ := piece_bound G P _ hc
  refine ⟨f, ?_⟩
  have pt : ∀ u v, (if G.Adj u v ∧ u = x then 1 else 0 : ℕ) + (if G.Adj u v ∧ u = y then 1 else 0)
      + (if G.Adj u v ∧ v = x then 1 else 0) + (if G.Adj u v ∧ v = y then 1 else 0) ≤
      (if u ∈ P ∧ v ∈ P ∧ G.Adj u v then 1 else 0) + (if u = x ∧ v = y then 1 else 0)
        + (if u = y ∧ v = x then 1 else 0) := by
    intro u v
    have hyx := hxy.symm
    have nxy : x ≠ y := hxy.ne
    by_cases h : G.Adj u v
    · have uP : u = x ∨ u = y → u ∈ P := by
        rintro (rfl | rfl) <;> simp [hP, hxy, hyx]
      by_cases ux : u = x
      · subst ux
        have vP : v ∈ P := by simp [hP, h]
        have vne : v ≠ u := (G.ne_of_adj h).symm
        by_cases vy : v = y
        · subst vy; simp [h, uP, vP, nxy, nxy.symm]
        · simp [h, uP, vP, nxy, vne, vy]
      by_cases uy : u = y
      · subst uy
        have vP : v ∈ P := by simp [hP, h]
        have vne : v ≠ u := (G.ne_of_adj h).symm
        by_cases vx : v = x
        · subst vx; simp [h, uP, vP, ux, vne, nxy, Ne.symm nxy]
        · simp [h, vP, ux, vne, vx, uP]
      · by_cases vx : v = x
        · subst vx
          have uP' : u ∈ P := by simp [hP, h.symm]
          have vP : v ∈ P := by simp [hP, hyx]
          simp [h, uP', vP, ux, uy, nxy, Ne.symm nxy]
        · by_cases vy : v = y
          · subst vy
            have uP' : u ∈ P := by simp [hP, h.symm]
            have vP : v ∈ P := by simp [hP, hxy]
            simp [h, uP', vP, ux, uy, vx, nxy, Ne.symm nxy]
          · simp [h, ux, uy, vx, vy]
    · simp [h]
  have sum_pt := sum_le_sum (fun u (_ : u ∈ univ) => sum_le_sum (fun v (_ : v ∈ univ) => pt u v))
  simp only [sum_add_distrib] at sum_pt
  have c1 : ∀ z, (∑ u, ∑ v, if G.Adj u v ∧ u = z then 1 else 0 : ℕ) =
      ∑ v, if G.Adj z v then 1 else 0 := by
    intro z
    rw [sum_eq_single z]
    · apply sum_congr rfl; intro v _; simp
    · intro u _ hu; apply sum_eq_zero; intro v _; simp [hu]
    · simp
  have c2 : ∀ z, (∑ u, ∑ v, if G.Adj u v ∧ v = z then 1 else 0 : ℕ) =
      ∑ v, if G.Adj z v then 1 else 0 := by
    intro z
    rw [← c1 z, sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    simp [G.adj_comm]
  have c3 : ∀ a b : Fin 25, (∑ u, ∑ v, if u = a ∧ v = b then 1 else 0 : ℕ) = 1 := by
    intro a b
    rw [sum_eq_single a]
    · simp
    · intro u _ hu; simp [hu]
    · simp
  rw [c1, c1, c2, c2, c3, c3] at sum_pt
  obtain ⟨k, hk⟩ := mono_even G f
  omega

/-- Degree arithmetic for 123 and 124 edges. Here `d` are the degrees and
`s x` is the degree sum over the neighbourhood of `x`. -/
lemma degree_arith (d s : Fin 25 → ℕ) (A : ℕ) (hd : ∑ x, d x = A)
    (hs : ∑ x, s x = ∑ x, d x ^ 2)
    (hsd : ∀ M, (∀ a, d a ≤ M) → ∀ x, s x ≤ M * d x) (hA : A = 246 ∨ A = 248) :
    ∃ x, A ≤ 2 * s x + 50 := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hk : ∑ x, ((d x : ℤ) - 10) = (A : ℤ) - 250 := by
    rw [sum_sub_distrib]; simp; exact_mod_cast hd
  have hsq : (∑ x, ((d x : ℤ)) ^ 2) =
      (∑ x, ((d x : ℤ) - 10) ^ 2) + 20 * (∑ x, ((d x : ℤ) - 10)) + 2500 := by
    have : ∀ x, ((d x : ℤ)) ^ 2 = ((d x : ℤ) - 10) ^ 2 + 20 * ((d x : ℤ) - 10) + 100 :=
      fun x => by ring
    rw [sum_congr rfl (fun x _ => this x), sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp
  have hsZ : (∑ x, (s x : ℤ)) = ∑ x, ((d x : ℤ)) ^ 2 := by exact_mod_cast hs
  have low : (∑ x, -((d x : ℤ) - 10)) ≤ ∑ x, ((d x : ℤ) - 10) ^ 2 :=
    sum_le_sum (fun x _ => by nlinarith)
  rw [sum_neg_distrib] at low
  rcases hA with rfl | rfl
  · have s97 : ∀ x, s x ≤ 97 := fun x => by have := h x; omega
    have up : (∑ x, (s x : ℤ)) ≤ ∑ _x : Fin 25, (97 : ℤ) :=
      sum_le_sum (fun x _ => by exact_mod_cast s97 x)
    simp at up
    have d10 : ∀ a, d a ≤ 10 := by
      intro y
      by_contra hy
      have big : (∑ x, (-((d x : ℤ) - 10) + if x = y then 2 else 0)) ≤
          ∑ x, ((d x : ℤ) - 10) ^ 2 := by
        apply sum_le_sum
        intro x _
        by_cases e : x = y
        · subst e; simp only [if_true]; nlinarith
        · simp only [e, if_false, add_zero]; nlinarith
      rw [sum_add_distrib, sum_neg_distrib, sum_ite_eq' univ y] at big
      simp at big
      push_cast at hk
      linarith
    have per : ∀ x, (s x : ℤ) ≤ 97 + 7 * ((d x : ℤ) - 10) := by
      intro x
      have a1 := hsd 10 d10 x
      have a2 := s97 x
      have a3 := d10 x
      have : s x + 70 ≤ 97 + 7 * d x := by omega
      omega
    have up2 : (∑ x, (s x : ℤ)) ≤ ∑ x, (97 + 7 * ((d x : ℤ) - 10)) := sum_le_sum (fun x _ => per x)
    rw [sum_add_distrib, ← mul_sum] at up2
    simp at up2
    push_cast at hk
    have hdZ : (∑ x, (d x : ℤ)) = 246 := by exact_mod_cast hd
    linarith
  · have s98 : ∀ x, s x ≤ 98 := fun x => by have := h x; omega
    have up : (∑ x, (s x : ℤ)) ≤ ∑ _x : Fin 25, (98 : ℤ) :=
      sum_le_sum (fun x _ => by exact_mod_cast s98 x)
    simp at up
    push_cast at hk
    linarith

/-- 123 and 124 edges: some neighbourhood cut loses at most 25 edges. -/
theorem dense_edge (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 246 ∨
      (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 248) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨x, hx⟩ := degree_arith (fun a => (∑ v, if G.Adj a v then 1 else 0 : ℕ))
    (fun x => ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0 : ℕ) else 0)
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) rfl (sum_nbhd G)
    (fun M hM x => by
      calc (∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0 : ℕ) else 0)
          ≤ ∑ a, (if G.Adj x a then M else 0) :=
            sum_le_sum (fun a _ => by
              by_cases e : G.Adj x a
              · rw [if_pos e, if_pos e]; exact hM a
              · simp [e])
        _ = M * (∑ v, if G.Adj x v then 1 else 0 : ℕ) := by rw [mul_sum]; exact sum_congr rfl (fun a _ => by
              by_cases e : G.Adj x a <;> simp [e]))
    hA
  refine ⟨fun v => decide (G.Adj x v), ?_⟩
  have := nbhd_identity G ht x
  beta_reduce at hx ⊢
  omega

-- The ball, partition and five-walk lemmas below were written by a helper agent
-- in this session and checked here.
/-- Flip the colours on part `j`. The change of the monochromatic count is twice
the change of the monochromatic count on the edges that leave part `j`. -/
lemma flip_part (G : SimpleGraph (Fin 25)) (p : Fin 25 → Fin 25) (j : Fin 25)
    (f g : Fin 25 → Bool) (hg : ∀ v, g v = if p v = j then !f v else f v) :
    (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
      2 * (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) =
    (∑ u, ∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) +
      2 * (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) := by
  have tr : ∀ h : Fin 25 → Bool,
      (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ h u = h v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if p v = j ∧ p u ≠ j ∧ G.Adj u v ∧ h u = h v then 1 else 0 := by
    intro h
    rw [sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    simp only [G.adj_comm v u, @eq_comm _ (h v) (h u)]
  have key : ∀ u v, ((if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
      ((if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ g u = g v then 1 else 0) +
      (if p v = j ∧ p u ≠ j ∧ G.Adj u v ∧ g u = g v then 1 else 0))) =
      (if G.Adj u v ∧ g u = g v then 1 else 0) +
      ((if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v then 1 else 0) +
      (if p v = j ∧ p u ≠ j ∧ G.Adj u v ∧ f u = f v then 1 else 0)) := by
    intro u v
    rw [hg u, hg v]
    by_cases a : p u = j <;> by_cases b : p v = j <;> by_cases e : G.Adj u v <;>
      cases f u <;> cases f v <;> simp [a, b, e]
  have total := sum_congr rfl (fun u (_ : u ∈ (univ : Finset (Fin 25))) =>
    sum_congr rfl (fun v (_ : v ∈ (univ : Finset (Fin 25))) => key u v))
  simp only [sum_add_distrib] at total
  rw [two_mul, two_mul]
  nth_rewrite 2 [tr g]
  nth_rewrite 2 [tr f]
  omega

/-- The edges that leave part `j` are monochromatic for `f` or for the flip `g`. -/
lemma flip_sum (G : SimpleGraph (Fin 25)) (p : Fin 25 → Fin 25) (j : Fin 25)
    (f g : Fin 25 → Bool) (hg : ∀ v, g v = if p v = j then !f v else f v) :
    (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) =
    ∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 := by
  rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
  rw [hg u, hg v]
  by_cases a : p u = j <;> by_cases b : p v = j <;> by_cases e : G.Adj u v <;>
    cases f u <;> cases f v <;> simp [a, b, e]

/-- Partition lemma for any colouring `c` of the parts. The edges inside parts
that `c` makes monochromatic count twice. -/
theorem part_bound_gen (G : SimpleGraph (Fin 25)) (p : Fin 25 → Fin 25) (c : Fin 25 → Bool) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
      (∑ u, ∑ v, if G.Adj u v ∧ p u ≠ p v then 1 else 0 : ℕ) +
        2 * (∑ u, ∑ v, if G.Adj u v ∧ p u = p v ∧ c u = c v then 1 else 0 : ℕ) := by
  obtain ⟨s, -, hmin⟩ := exists_min_image (univ : Finset (Fin 25 → Bool))
    (fun s => (∑ u, ∑ v, if G.Adj u v ∧ xor (c u) (s (p u)) = xor (c v) (s (p v))
      then 1 else 0 : ℕ))
    ⟨fun _ => true, mem_univ _⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin 25 → Bool, f = fun v => xor (c v) (s (p v)) := ⟨_, rfl⟩
  refine ⟨f, ?_⟩
  have opt : ∀ (g t : Fin 25 → Bool), (∀ v, g v = xor (c v) (t (p v))) →
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤
        ∑ u, ∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 := by
    intro g t ht
    have : g = fun v => xor (c v) (t (p v)) := funext ht
    subst this
    rw [hf]
    exact hmin t (mem_univ t)
  have same : ∀ u v, p u = p v → (f u = f v ↔ c u = c v) := by
    intro u v h
    rw [hf]
    simp only [h]
    cases c u <;> cases c v <;> cases s (p v) <;> simp
  have loc : ∀ j, 2 * (∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v
        then 1 else 0 : ℕ) ≤
      ∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 := by
    intro j
    obtain ⟨g, hg⟩ : ∃ g : Fin 25 → Bool, ∀ v, g v = if p v = j then !f v else f v :=
      ⟨_, fun _ => rfl⟩
    have h1 := flip_part G p j f g hg
    have h2 := flip_sum G p j f g hg
    have h3 := opt g (Function.update s j (!s j)) (fun v => by
      rw [hg v]
      by_cases h : p v = j
      · rw [if_pos h]; simp only [hf]; rw [h, Function.update_self]
        cases c v <;> cases s j <;> rfl
      · rw [if_neg h]; simp only [hf]; rw [Function.update_of_ne h])
    omega
  have eqM : (∑ j, ∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v ∧ f u = f v
      then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if G.Adj u v ∧ p u = p v ∧ c u = c v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 := by
    rw [sum_comm, ← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [sum_comm, ← sum_add_distrib]; apply sum_congr rfl; intro v _
    rw [sum_eq_single (p u)]
    · by_cases e : G.Adj u v
      · by_cases h : p u = p v
        · have := same u v h
          by_cases hc : c u = c v
          · have hf' : f u = f v := this.mpr hc
            simp [e, h, hc, hf']
          · have hf' : f u ≠ f v := fun k => hc (this.mp k)
            simp [e, h, hc, hf']
        · simp [e, h, Ne.symm h]
      · simp [e]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have eqC : (∑ j, ∑ u, ∑ v, if p u = j ∧ p v ≠ j ∧ G.Adj u v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v ∧ p u ≠ p v then 1 else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro u _
    rw [sum_comm]; apply sum_congr rfl; intro v _
    rw [sum_eq_single (p u)]
    · by_cases e : G.Adj u v
      · by_cases h : p u = p v
        · simp [e, h]
        · simp [e, h, Ne.symm h]
      · simp [e]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have tot := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 25))) => loc j)
  rw [← mul_sum, eqC] at tot
  omega

/-- Radius-two ball cut with local optimisation. `x` and the vertices at distance
two get one colour, `N(x)` the other. Each lost edge inside the ball closes a
five-walk through `x`. -/
theorem ball_bound (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (x : Fin 25) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) +
        2 * (∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 : ℕ) ≤
      (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) +
        ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x
          then 1 else 0 := by
  have tri : ∀ z a b, G.Adj z a → G.Adj z b → G.Adj a b → False := fun z a b ha hb hab =>
    ht {z, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)
  obtain ⟨p, hp⟩ : ∃ p : Fin 25 → Fin 25, ∀ v, p v =
      if (v = x ∨ G.Adj x v ∨ ∃ a, G.Adj x a ∧ G.Adj a v) then x else v := ⟨_, fun _ => rfl⟩
  have pin : ∀ u v, G.Adj u v → p u = p v →
      (u = x ∨ G.Adj x u ∨ ∃ a, G.Adj x a ∧ G.Adj a u) ∧
      (v = x ∨ G.Adj x v ∨ ∃ a, G.Adj x a ∧ G.Adj a v) := by
    intro u v e h
    rw [hp u, hp v] at h
    by_cases a : (u = x ∨ G.Adj x u ∨ ∃ a, G.Adj x a ∧ G.Adj a u) <;>
      by_cases b : (v = x ∨ G.Adj x v ∨ ∃ a, G.Adj x a ∧ G.Adj a v)
    · exact ⟨a, b⟩
    · rw [if_pos a, if_neg b] at h; exact (b (Or.inl h.symm)).elim
    · rw [if_neg a, if_pos b] at h; exact (a (Or.inl h)).elim
    · rw [if_neg a, if_neg b] at h; exact (G.ne_of_adj e h).elim
  obtain ⟨f, hf⟩ := part_bound_gen G p (fun v => decide (G.Adj x v))
  refine ⟨f, ?_⟩
  have split : (∑ u, ∑ v, if G.Adj u v ∧ p u ≠ p v then 1 else 0 : ℕ) +
      (∑ u, ∑ v, if G.Adj u v ∧ p u = p v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if G.Adj u v then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
    by_cases e : G.Adj u v <;> by_cases h : p u = p v <;> simp [e, h]
  have pt1 : ∀ u v, (if G.Adj x u ∧ G.Adj u v then 1 else 0 : ℕ) +
      (if G.Adj x v ∧ G.Adj u v then 1 else 0) +
      (if G.Adj u v ∧ p u = p v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0) ≤
      (if G.Adj u v ∧ p u = p v then 1 else 0) := by
    intro u v
    by_cases e : G.Adj u v
    · by_cases a : G.Adj x u
      · have b : ¬ G.Adj x v := fun b => tri x u v a b e
        have h : p u = p v := by
          rw [hp u, hp v, if_pos (Or.inr (Or.inl a)), if_pos (Or.inr (Or.inr ⟨u, a, e⟩))]
        simp [e, a, b, h]
      · by_cases b : G.Adj x v
        · have h : p u = p v := by
            rw [hp u, hp v, if_pos (Or.inr (Or.inl b)),
              if_pos (Or.inr (Or.inr ⟨v, b, e.symm⟩))]
          simp [e, a, b, h]
        · by_cases h : p u = p v <;> simp [e, a, b, h]
    · simp [e]
  have pt2 : ∀ u v,
      (if G.Adj u v ∧ p u = p v ∧ decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0 : ℕ) ≤
      ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x
          then 1 else 0 := by
    intro u v
    by_cases k : G.Adj u v ∧ p u = p v ∧ decide (G.Adj x u) = decide (G.Adj x v)
    · rw [if_pos k]
      obtain ⟨e, h, cc⟩ := k
      obtain ⟨hu, hv⟩ := pin u v e h
      have nu : ¬ G.Adj x u := fun a => by
        have : G.Adj x v := by simpa [a] using cc
        exact tri x u v a this e
      have nv : ¬ G.Adj x v := fun b => by
        have : G.Adj x u := by simpa [b] using cc
        exact tri x u v this b e
      have ux : u ≠ x := fun h' => nv (h' ▸ e)
      have vx : v ≠ x := fun h' => nu (h' ▸ e.symm)
      obtain ⟨w, hw1, hw2⟩ : ∃ a, G.Adj x a ∧ G.Adj a u := by
        rcases hu with h' | h' | h'
        · exact (ux h').elim
        · exact (nu h').elim
        · exact h'
      obtain ⟨z, hz1, hz2⟩ : ∃ a, G.Adj x a ∧ G.Adj a v := by
        rcases hv with h' | h' | h'
        · exact (vx h').elim
        · exact (nv h').elim
        · exact h'
      have k1 : (if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x
          then 1 else 0 : ℕ) = 1 := if_pos ⟨hw1, hw2, e, hz2.symm, hz1.symm⟩
      have s1 := single_le_sum (f := fun z => (if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧
          G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ z)
      have s2 := single_le_sum (f := fun w => (∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧
          G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ w)
      exact (k1.symm.trans_le s1).trans s2
    · rw [if_neg k]; exact Nat.zero_le _
  have S1 := sum_le_sum (fun u (_ : u ∈ (univ : Finset (Fin 25))) =>
    sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin 25))) => pt1 u v))
  have S2 := sum_le_sum (fun u (_ : u ∈ (univ : Finset (Fin 25))) =>
    sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin 25))) => pt2 u v))
  simp only [sum_add_distrib] at S1
  have e1 : (∑ u, ∑ v, if G.Adj x u ∧ G.Adj u v then 1 else 0 : ℕ) =
      ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 := by
    apply sum_congr rfl; intro u _
    by_cases a : G.Adj x u
    · rw [if_pos a]; apply sum_congr rfl; intro v _; simp [a]
    · rw [if_neg a]; apply sum_eq_zero; intro v _; simp [a]
  have e2 : (∑ u, ∑ v, if G.Adj x v ∧ G.Adj u v then 1 else 0 : ℕ) =
      ∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 := by
    rw [← e1, sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    simp [G.adj_comm]
  rw [e1, e2] at S1
  omega

/-- Few closed five-walks. `W5` counts closed walks of length five; in a
triangle-free graph it is ten times the number of five-cycles. -/
theorem five_walk (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (h : 25 * (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) +
      (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x
          then 1 else 0 : ℕ) <
      2 * (∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2) + 2550) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  by_contra hno
  simp only [not_exists, not_le] at hno
  obtain ⟨s, hs⟩ : ∃ s : Fin 25 → ℕ, ∀ x,
      (∑ a, if G.Adj x a then (∑ v, if G.Adj a v then 1 else 0) else 0 : ℕ) = s x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin 25 → ℕ, ∀ x,
      (∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x
          then 1 else 0 : ℕ) = W x := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = A := ⟨_, rfl⟩
  have each : ∀ x, 2 * s x + 102 ≤ A + W x := by
    intro x
    obtain ⟨f, hf⟩ := ball_bound G ht x
    have := hno f
    rw [hs x, hW x, hA] at hf
    omega
  have tot := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin 25))) => each x)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at tot
  have hS : ∑ x, s x = ∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2 := by
    rw [← sum_nbhd G]; exact sum_congr rfl (fun x _ => (hs x).symm)
  have hW5 : (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧
      G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) = ∑ x, W x :=
    sum_congr rfl (fun x _ => hW x)
  rw [hW5, ← hS, hA] at h
  omega

/-- Few closed five-walks, degree-free form: `625 A + 25 W5 < 2 A^2 + 63750`. -/
theorem five_walk' (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (h : 625 * (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) +
      25 * (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧
          G.Adj z x then 1 else 0 : ℕ) <
      2 * (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ^ 2 + 63750) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  apply five_walk G ht
  obtain ⟨d, hd⟩ : ∃ d : Fin 25 → ℕ, ∀ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) = d a :=
    ⟨_, fun _ => rfl⟩
  have hA : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = ∑ a, d a :=
    sum_congr rfl (fun a _ => hd a)
  have hS : (∑ a, (∑ v, if G.Adj a v then 1 else 0 : ℕ) ^ 2) = ∑ a, d a ^ 2 :=
    sum_congr rfl (fun a _ => by rw [hd a])
  have cs : (∑ a, d a) ^ 2 ≤ 25 * ∑ a, d a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 25))) (f := d)
    simpa using this
  rw [hA] at h ⊢
  rw [hS]
  obtain ⟨Q, hQ⟩ : ∃ Q, (∑ a, d a) ^ 2 = Q := ⟨_, rfl⟩
  rw [hQ] at h cs
  omega
/-- At most 596 closed five-walks (at most 59 five-cycles): some colouring loses at
most 25 edges, for every edge count. -/
theorem few_c5 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hw : (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) ≤ 596) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  apply five_walk' G ht
  generalize (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = A
  generalize (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) = W at hw ⊢
  have k : (0 : ℤ) ≤ (4 * (A : ℤ) - 625) ^ 2 := sq_nonneg _
  have : 625 * (A : ℤ) + 25 * (W : ℤ) < 2 * (A : ℤ) ^ 2 + 63750 := by
    have : (W : ℤ) ≤ 596 := by exact_mod_cast hw
    nlinarith
  exact_mod_cast this

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2.H2 := by
  intro h1 h2 G ht hdeg hfive
  by_cases c5 : 597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ)
  swap
  · exact few_c5 G ht (by omega)
  have even := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum G
  by_cases a : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 100
  · exact sparse G a
  by_cases a' : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 120
  · exact edge_piece G ht (by omega) a'
  by_cases b : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 199
  · exact h1 G ht hdeg hfive c5 (by omega) b
  by_cases c : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 245
  · exact h2 G ht hdeg hfive c5 (by omega) c
  by_cases e : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 249
  · exact dense_edge G ht (by omega)
  · exact dense G ht (by omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1
