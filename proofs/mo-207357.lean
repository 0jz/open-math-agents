import OMAStatements.S_mo_207357

open OMA.S_mo_207357 Finset
namespace OMA.GridStripes

abbrev V := Fin 147 × Fin 7 × Fin 147

def xn (v : V) : ℕ := 7 * v.1.val + v.2.1.val
def yn (v : V) : ℕ := 7 * v.2.2.val + v.2.1.val

noncomputable def p (v : V) : ℝ × ℝ := ((xn v : ℝ) / 4, (yn v : ℝ) / 4)

lemma coord_inj {v w : V} (hx : xn v = xn w) (hy : yn v = yn w) : v = w := by
  rcases v with ⟨a,b,c⟩
  rcases w with ⟨d,e,f⟩
  dsimp [xn, yn] at hx hy
  have hb := b.isLt
  have he := e.isLt
  have h₁ : a.val = d.val := by omega
  have h₂ : b.val = e.val := by omega
  have h₃ : c.val = f.val := by omega
  exact Prod.ext (Fin.ext h₁) (Prod.ext (Fin.ext h₂) (Fin.ext h₃))

lemma p_inj : Function.Injective p := by
  intro v w h
  apply coord_inj
  · have hh := congrArg Prod.fst h
    change (xn v : ℝ) / 4 = (xn w : ℝ) / 4 at hh
    exact_mod_cast (show (xn v : ℝ) = xn w by linarith)
  · have hh := congrArg Prod.snd h
    change (yn v : ℝ) / 4 = (yn w : ℝ) / 4 at hh
    exact_mod_cast (show (yn v : ℝ) = yn w by linarith)

lemma offset (x y : ℕ) : ∃ i j : ℕ, i ≤ 3 ∧ j ≤ 3 ∧ (x+i)%7 = (y+j)%7 := by
  let d := (y%7 + 7 - x%7)%7
  have hd : d = (y%7 + 7 - x%7)%7 := rfl
  by_cases h : d ≤ 3
  · exact ⟨d, 0, h, by omega, by omega⟩
  · exact ⟨0, 7-d, by omega, by omega, by omega⟩

lemma scaled (a : ℝ) (ha : 0 ≤ a) (hA : a+1 ≤ 257) (i : ℕ) (hi : i ≤ 3) :
    let x := ⌊4*a⌋₊ + 1 + i
    x ≤ 1028 ∧ (x : ℝ) / 4 ∈ Set.Icc a (a+1) := by
  dsimp only
  have hl := Nat.lt_floor_add_one (4*a)
  have hu := Nat.floor_le (show 0 ≤ 4*a by positivity)
  have hir : (i : ℝ) ≤ 3 := by exact_mod_cast hi
  have hiz : (0 : ℝ) ≤ i := by positivity
  have ht : (↑(⌊4*a⌋₊ + 1 + i) : ℝ) ≤ 4*(a+1) := by push_cast; linarith
  refine ⟨?_, ⟨?_, by linarith⟩⟩
  · exact_mod_cast (show (↑(⌊4*a⌋₊ + 1 + i) : ℝ) ≤ 1028 by linarith)
  · push_cast
    linarith

lemma cover (G : SimpleGraph V) : meetsSquares p G 257 := by
  intro a b ha hA hb hB
  norm_num at hA hB
  obtain ⟨i,j,hi,hj,hm⟩ := offset (⌊4*a⌋₊+1) (⌊4*b⌋₊+1)
  let x := ⌊4*a⌋₊+1+i
  let y := ⌊4*b⌋₊+1+j
  obtain ⟨hx,hxa⟩ := scaled a ha hA i hi
  obtain ⟨hy,hyb⟩ := scaled b hb hB j hj
  change x ≤ 1028 at hx
  change y ≤ 1028 at hy
  change x%7 = y%7 at hm
  let v : V := (⟨x/7, by omega⟩, ⟨x%7, by omega⟩, ⟨y/7, by omega⟩)
  have ex : xn v = x := by dsimp [xn,v]; omega
  have ey : yn v = y := by dsimp [yn,v]; rw [hm]; omega
  exact ⟨p v, by simpa only [p,ex] using hxa, by simpa only [p,ey] using hyb, Or.inl ⟨v,rfl⟩⟩

lemma minimal {W : Type} [Fintype W] (q : W → ℝ × ℝ) (G : SimpleGraph W) (hG : G.IsTree) :
    ∃ H : SimpleGraph W, H.IsTree ∧ (∀ J : SimpleGraph W, J.IsTree → treeLength q H ≤ treeLength q J) := by
  exact Set.exists_min_image {J : SimpleGraph W | J.IsTree} (treeLength q) (Set.toFinite _) ⟨G,hG⟩

def root : V := (0,0,0)
def predFin {n : ℕ} (x : Fin n) : Fin n := ⟨x.val - 1, by have := x.isLt; omega⟩

def parent (v : V) : V :=
  if v.2.1.val ≠ 0 then (v.1, predFin v.2.1, v.2.2)
  else if v.1.val ≠ 0 ∧ v.2.2.val ≠ 0 then (predFin v.1, 6, predFin v.2.2)
  else if v.1.val ≠ 0 then (predFin v.1, 0, v.2.2)
  else (v.1, 0, predFin v.2.2)

lemma steps (v : V) (hv : v ≠ root) :
    (xn v = xn (parent v)+1 ∧ yn v = yn (parent v)+1) ∨
    (v.2.2 = 0 ∧ xn v = xn (parent v)+7 ∧ yn v = yn (parent v)) ∨
    (v.1 = 0 ∧ xn v = xn (parent v) ∧ yn v = yn (parent v)+7) := by
  have hroot : ¬ (v.1.val = 0 ∧ v.2.1.val = 0 ∧ v.2.2.val = 0) := by
    rintro ⟨ha,hb,hc⟩
    exact hv (Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Fin.ext hc)))
  unfold parent
  split_ifs with hb hac ha
  · left
    dsimp [xn,yn,predFin]
    omega
  · left
    dsimp [xn,yn,predFin]
    omega
  · right; left
    refine ⟨Fin.ext (by change v.2.2.val = 0; omega), ?_⟩
    dsimp [xn,yn,predFin]
    omega
  · right; right
    refine ⟨Fin.ext (by change v.1.val = 0; omega), ?_⟩
    dsimp [xn,yn,predFin]
    omega

def rank (v : V) : ℕ := xn v + yn v

lemma rank_lt {v : V} (hv : v ≠ root) : rank (parent v) < rank v := by
  unfold rank
  rcases steps v hv with h | h | h <;> omega

def E (v : V) : Sym2 V := s(parent v, v)

def verts : Finset V := univ.erase root

@[simp] lemma mem_verts {v : V} : v ∈ verts ↔ v ≠ root := by
  simp [verts]

noncomputable def edges : Finset (Sym2 V) := verts.image E

noncomputable def graph : SimpleGraph V := SimpleGraph.fromEdgeSet (edges : Set (Sym2 V))

set_option maxRecDepth 4000 in
lemma conn : graph.Connected := by
  have reach (n : ℕ) : ∀ v : V, rank v = n → graph.Reachable root v := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hr
      by_cases hv : v = root
      · subst v; exact SimpleGraph.Reachable.refl _
      have ht := rank_lt hv
      have ha : graph.Adj (parent v) v := by
        apply (SimpleGraph.fromEdgeSet_adj _).2
        constructor
        · change E v ∈ edges
          unfold edges
          exact mem_image.mpr ⟨v, mem_verts.mpr hv, rfl⟩
        · exact fun h => (ne_of_lt ht) (congrArg rank h)
      exact (ih (rank (parent v)) (hr ▸ ht) (parent v) rfl).trans ha.reachable
  exact ⟨fun u v => (reach (rank u) u rfl).symm.trans (reach (rank v) v rfl)⟩

set_option maxRecDepth 4000 in
lemma E_inj {u v : V} (hu : u ∈ verts) (hv : v ∈ verts) (h : E u = E v) : u = v := by
  have hu' := rank_lt ((mem_verts (v := u)).mp hu)
  have hv' := rank_lt ((mem_verts (v := v)).mp hv)
  rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h,h'⟩
  · exact h
  · rw [h] at hu'
    rw [← h'] at hv'
    omega

lemma edge_nonneg {W : Type} (q : W → ℝ × ℝ) (e : Sym2 W) : 0 ≤ edgeLength q e := by
  induction e using Sym2.ind with
  | h u v => exact Real.sqrt_nonneg _

noncomputable def cost (v : V) : ℝ :=
  9/25 + (if v.1 = 0 then 7/4 else 0) + (if v.2.2 = 0 then 7/4 else 0)

lemma cost_nonneg (v : V) : 0 ≤ cost v := by
  unfold cost
  split_ifs <;> norm_num

lemma edge_cost (v : V) (hv : v ≠ root) : edgeLength p (E v) ≤ cost v := by
  change Real.sqrt (((xn (parent v) : ℝ)/4 - (xn v : ℝ)/4)^2 +
    ((yn (parent v) : ℝ)/4 - (yn v : ℝ)/4)^2) ≤ cost v
  rcases steps v hv with ⟨hx,hy⟩ | ⟨hc,hx,hy⟩ | ⟨ha,hx,hy⟩
  · have hxr : (xn v : ℝ) = (xn (parent v) : ℝ)+1 := by exact_mod_cast hx
    have hyr : (yn v : ℝ) = (yn (parent v) : ℝ)+1 := by exact_mod_cast hy
    have hh : Real.sqrt (1/8 : ℝ) ≤ 9/25 := by
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/8)
      nlinarith [Real.sqrt_nonneg (1/8 : ℝ)]
    have hr : ((xn (parent v) : ℝ)/4 - (xn v : ℝ)/4)^2 +
        ((yn (parent v) : ℝ)/4 - (yn v : ℝ)/4)^2 = 1/8 := by rw [hxr,hyr]; ring
    rw [hr]
    exact le_trans hh (by unfold cost; split_ifs <;> norm_num)
  · have hxr : (xn v : ℝ) = (xn (parent v) : ℝ)+7 := by exact_mod_cast hx
    have hyr : (yn v : ℝ) = (yn (parent v) : ℝ) := by exact_mod_cast hy
    have hr : ((xn (parent v) : ℝ)/4 - (xn v : ℝ)/4)^2 +
        ((yn (parent v) : ℝ)/4 - (yn v : ℝ)/4)^2 = (7/4)^2 := by rw [hxr,hyr]; ring
    rw [hr, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7/4)]
    unfold cost
    rw [if_pos hc]
    split_ifs <;> norm_num
  · have hxr : (xn v : ℝ) = (xn (parent v) : ℝ) := by exact_mod_cast hx
    have hyr : (yn v : ℝ) = (yn (parent v) : ℝ)+7 := by exact_mod_cast hy
    have hr : ((xn (parent v) : ℝ)/4 - (xn v : ℝ)/4)^2 +
        ((yn (parent v) : ℝ)/4 - (yn v : ℝ)/4)^2 = (7/4)^2 := by rw [hxr,hyr]; ring
    rw [hr, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7/4)]
    unfold cost
    rw [if_pos ha]
    split_ifs <;> norm_num

set_option maxRecDepth 4000 in
lemma sum_cost : (∑ v : V, cost v) ≤ 58100 := by
  have h₁ : (∑ _ : V, (9/25 : ℝ)) = (147*7*147 : ℝ)*(9/25) := by
    simp [Fintype.card_prod, mul_assoc] <;> norm_num
  have h₂ : (∑ v : V, if v.1 = 0 then (7/4 : ℝ) else 0) = 7203/4 := by
    rw [Fintype.sum_prod_type_right]
    simp [Fintype.card_prod] <;> norm_num
  have h₃ : (∑ v : V, if v.2.2 = 0 then (7/4 : ℝ) else 0) = 7203/4 := by
    simp [Fintype.sum_prod_type] <;> norm_num
  simp only [cost, sum_add_distrib, h₁, h₂, h₃]
  norm_num

set_option maxRecDepth 4000 in
lemma length_bound (T : SimpleGraph V) (hT : T ≤ graph) : treeLength p T ≤ 58100 := by
  classical
  unfold treeLength
  have he : T.edgeFinset ⊆ edges := by
    intro e h
    have hh : e ∈ graph.edgeSet := SimpleGraph.edgeSet_mono hT (SimpleGraph.mem_edgeFinset.mp h)
    rw [graph, SimpleGraph.edgeSet_fromEdgeSet] at hh
    exact hh.1
  calc
    _ ≤ ∑ e ∈ edges, edgeLength p e := sum_le_sum_of_subset_of_nonneg he (fun e _ _ => edge_nonneg p e)
    _ = ∑ v ∈ verts, edgeLength p (E v) := by
      unfold edges
      exact sum_image (fun _ hu _ hv h => E_inj hu hv h)
    _ ≤ ∑ v ∈ verts, cost v := sum_le_sum (fun v hv => edge_cost v (mem_verts.mp hv))
    _ ≤ ∑ v : V, cost v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => cost_nonneg v)
    _ ≤ _ := sum_cost

end OMA.GridStripes

open OMA.GridStripes

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207357.main) := by
  intro h
  obtain ⟨T,hT,ht⟩ := conn.exists_isTree_le
  obtain ⟨H,hh,hm⟩ := minimal p T ht
  have hlen := (hm T ht).trans (length_bound T hT)
  have had : treeLength p H ∈ admissibleLengths (2^8+1) :=
    ⟨V, inferInstance, p, H, p_inj, hh, hm, cover H, rfl⟩
  have hlow := (h 8).2 had
  norm_num at hlow
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hh₃ : 17/10 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  linarith
