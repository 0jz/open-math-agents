import OMAStatements.S_mo_163235

namespace OMA.PF
open S_mo_163235 Finset Polynomial
open scoped BigOperators

abbrev Cells := Finset (ℕ × ℕ)
def Down (s : Cells) : Prop := ∀ ⦃x y u v : ℕ⦄, (x,y) ∈ s → u ≤ x → v ≤ y → (u,v) ∈ s
def Fits (n : ℕ) (s : Cells) : Prop := ∀ ⦃x y : ℕ⦄, (x,y) ∈ s → x+y+2 ≤ n
abbrev Shape (n : ℕ) := {s : Cells // Down s ∧ Fits n s}
def tri (n : ℕ) := n.choose 2
def board (n : ℕ) : Cells := ((range n) ×ˢ (range n)).filter fun p => p.1+p.2+2 ≤ n
@[simp] lemma mem_board {n x y : ℕ} : (x,y) ∈ board n ↔ x+y+2 ≤ n := by
  simp [board]; omega

noncomputable instance (n : ℕ) : Fintype (Shape n) := by
  classical
  apply Fintype.ofFinset ((board n).powerset.filter Down)
  intro s
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨h,hd⟩
    exact ⟨hd, fun _ _ hp => mem_board.mp (h hp)⟩
  · rintro ⟨hd,h⟩
    refine ⟨?_,hd⟩
    rintro ⟨x,y⟩ hp
    exact mem_board.mpr (h hp)

def rows (a : ℕ) (s : Cells) : Cells := (s.filter fun p => a ≤ p.1).image fun p => (p.1-a,p.2)
def cols (b : ℕ) (s : Cells) : Cells := (s.filter fun p => b ≤ p.2).image fun p => (p.1,p.2-b)
@[simp] lemma mem_rows {a x y : ℕ} {s : Cells} : (x,y) ∈ rows a s ↔ (x+a,y) ∈ s := by
  constructor
  · simp only [rows, mem_image, mem_filter, Prod.exists, Prod.mk.injEq]
    rintro ⟨u,v,⟨h,ha⟩,hu,rfl⟩
    rwa [show x+a=u by omega]
  · intro h
    exact mem_image.mpr ⟨(x+a,y),mem_filter.mpr ⟨h,by simp⟩,by simp⟩
@[simp] lemma mem_cols {b x y : ℕ} {s : Cells} : (x,y) ∈ cols b s ↔ (x,y+b) ∈ s := by
  constructor
  · simp only [cols, mem_image, mem_filter, Prod.exists, Prod.mk.injEq]
    rintro ⟨u,v,⟨h,hb⟩,rfl,hv⟩
    rwa [show y+b=v by omega]
  · intro h
    exact mem_image.mpr ⟨(x,y+b),mem_filter.mpr ⟨h,by simp⟩,by simp⟩
lemma down_rows {s : Cells} (h : Down s) (a : ℕ) : Down (rows a s) := by
  intro x y u v hp hu hv
  exact mem_rows.mpr (h (mem_rows.mp hp) (by omega) hv)
lemma down_cols {s : Cells} (h : Down s) (b : ℕ) : Down (cols b s) := by
  intro x y u v hp hu hv
  exact mem_cols.mpr (h (mem_cols.mp hp) hu (by omega))
lemma fits_rows {s : Cells} {a b : ℕ} (h : Fits (a+b) s) : Fits b (rows a s) := by
  intro x y hp
  have := h (mem_rows.mp hp)
  omega
lemma fits_cols {s : Cells} {a b : ℕ} (h : Fits (a+b) s) : Fits a (cols b s) := by
  intro x y hp
  have := h (mem_cols.mp hp)
  omega
lemma fits_empty {s : Cells} {n : ℕ} (h : Fits n s) (hn : n < 2) : s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ hp
  have := h hp
  omega
lemma fits_succ {s : Cells} {n : ℕ} (h : Fits n s) : Fits (n+1) s :=
  fun _ _ hp => (h hp).trans (Nat.le_succ _)

def Cut (s : Cells) (a b : ℕ) : Prop := ∀ ⦃x y : ℕ⦄, x < a → y < b → (x,y) ∈ s
lemma cut_corner {s : Cells} (h : Down s) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Cut s a b ↔ (a-1,b-1) ∈ s :=
  ⟨fun hc => hc (by omega) (by omega), fun hc _ _ hx hy => h hc (by omega) (by omega)⟩

def shiftR (a : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) := ⟨fun p => (p.1+a,p.2), by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp_all⟩
def shiftC (b : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) := ⟨fun p => (p.1,p.2+b), by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp_all⟩
@[simp] lemma mem_shiftR {a x y : ℕ} {v : Cells} : (x,y) ∈ v.map (shiftR a) ↔ a ≤ x ∧ (x-a,y) ∈ v := by
  simp only [mem_map, Prod.exists]
  change (∃ u z, (u,z) ∈ v ∧ (u+a,z) = (x,y)) ↔ _
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨u,z,h,hx,rfl⟩
    exact ⟨by omega, by rwa [show x-a=u by omega]⟩
  · rintro ⟨h,hp⟩
    exact ⟨x-a,y,hp,by omega,rfl⟩
@[simp] lemma mem_shiftC {b x y : ℕ} {u : Cells} : (x,y) ∈ u.map (shiftC b) ↔ b ≤ y ∧ (x,y-b) ∈ u := by
  simp only [mem_map, Prod.exists]
  change (∃ z v, (z,v) ∈ u ∧ (z,v+b) = (x,y)) ↔ _
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨z,v,h,rfl,hy⟩
    exact ⟨by omega, by rwa [show y-b=v by omega]⟩
  · rintro ⟨h,hp⟩
    exact ⟨x,y-b,hp,rfl,by omega⟩
def join (a b : ℕ) (u v : Cells) : Cells :=
  (((range a) ×ˢ (range b)) ∪ u.map (shiftC b)) ∪ v.map (shiftR a)
@[simp] lemma mem_join {a b x y : ℕ} {u v : Cells} : (x,y) ∈ join a b u v ↔
    (x < a ∧ y < b) ∨ (b ≤ y ∧ (x,y-b) ∈ u) ∨ (a ≤ x ∧ (x-a,y) ∈ v) := by
  simp only [join, mem_union, mem_product, mem_range, mem_shiftR, mem_shiftC, or_assoc]
lemma join_fits {a b : ℕ} {u v : Cells} (hu : Fits a u) (hv : Fits b v) : Fits (a+b) (join a b u v) := by
  intro x y hp
  rcases mem_join.mp hp with ⟨hx,hy⟩ | ⟨hy,h⟩ | ⟨hx,h⟩
  · omega
  · have := hu h; omega
  · have := hv h; omega
lemma join_down {a b : ℕ} {u v : Cells} (hu : Fits a u) (hv : Fits b v)
    (hdu : Down u) (hdv : Down v) : Down (join a b u v) := by
  intro x y z w hp hz hw
  apply mem_join.mpr
  rcases mem_join.mp hp with ⟨hx,hy⟩ | ⟨hy,h⟩ | ⟨hx,h⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · have := hu h
    by_cases e : b ≤ w
    · exact Or.inr (Or.inl ⟨e,hdu h hz (by omega)⟩)
    · exact Or.inl ⟨by omega,by omega⟩
  · have := hv h
    by_cases e : a ≤ z
    · exact Or.inr (Or.inr ⟨e,hdv h (by omega) hw⟩)
    · exact Or.inl ⟨by omega,by omega⟩
lemma join_cut (a b : ℕ) (u v : Cells) : Cut (join a b u v) a b :=
  fun _ _ hx hy => mem_join.mpr (Or.inl ⟨hx,hy⟩)
lemma join_cols {a b : ℕ} {u v : Cells} (hv : Fits b v) : cols b (join a b u v) = u := by
  ext ⟨x,y⟩
  simp only [mem_cols, mem_join, Nat.add_sub_cancel, Nat.le_add_left, true_and]
  constructor
  · rintro (⟨_,h⟩ | h | ⟨_,h⟩)
    · omega
    · exact h
    · have := hv h; omega
  · exact fun h => Or.inr (Or.inl h)
lemma join_rows {a b : ℕ} {u v : Cells} (hu : Fits a u) : rows a (join a b u v) = v := by
  ext ⟨x,y⟩
  simp only [mem_rows, mem_join, Nat.add_sub_cancel, Nat.le_add_left, true_and]
  constructor
  · rintro (⟨h,_⟩ | ⟨_,h⟩ | h)
    · omega
    · have := hu h; omega
    · exact h
  · exact fun h => Or.inr (Or.inr h)
lemma join_crop {a b : ℕ} {s : Cells} (hc : Cut s a b) : join a b (cols b s) (rows a s) = s := by
  ext ⟨x,y⟩
  simp only [mem_join, mem_cols, mem_rows]
  constructor
  · rintro (⟨hx,hy⟩ | ⟨hy,h⟩ | ⟨hx,h⟩)
    · exact hc hx hy
    · rwa [show y-b+b=y by omega] at h
    · rwa [show x-a+a=x by omega] at h
  · intro h
    by_cases hx : x < a <;> by_cases hy : y < b
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr (Or.inl ⟨by omega,by rwa [show y-b+b=y by omega]⟩)
    all_goals exact Or.inr (Or.inr ⟨by omega,by rwa [show x-a+a=x by omega]⟩)
lemma card_join {a b : ℕ} {u v : Cells} (hu : Fits a u) :
    (join a b u v).card = a*b + u.card + v.card := by
  unfold join
  rw [card_union_of_disjoint, card_union_of_disjoint]
  · simp
  · apply disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    simp only [mem_product,mem_range,mem_shiftC] at h1 h2
    omega
  · apply disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    simp only [mem_union,mem_product,mem_range,mem_shiftC,mem_shiftR] at h1 h2
    rcases h1 with h | h
    · omega
    · have := hu h.2; omega
lemma tri_succ (n : ℕ) : tri (n+1) = tri n + n := by
  cases n with
  | zero => decide
  | succ k =>
    change (k+1+1).choose (1+1) = (k+1).choose 2+(k+1)
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
lemma tri_add (a b : ℕ) : tri (a+b) = tri a + tri b + a*b := by
  induction b with
  | zero => simp [tri]
  | succ b ih => rw [← Nat.add_assoc, tri_succ, ih, tri_succ]; ring
lemma card_board (n : ℕ) : (board n).card = tri n := by
  induction n with
  | zero => simp [board,tri]
  | succ n ih =>
    have e : join 1 n ∅ (board n) = board (n+1) := by
      ext ⟨x,y⟩; simp; omega
    rw [← e, card_join (u:=∅) (by simp [Fits]), ih, tri_succ]
    simp [Nat.add_comm]
lemma card_fits {n : ℕ} {s : Cells} (h : Fits n s) : s.card ≤ tri n := by
  rw [← card_board]
  apply card_le_card
  rintro ⟨x,y⟩ hp
  exact mem_board.mpr (h hp)
lemma exp_join {a b : ℕ} {u v : Cells} (hu : Fits a u) (hv : Fits b v) :
    tri (a+b) - (join a b u v).card = (tri a-u.card)+(tri b-v.card) := by
  have h1 := card_fits hu
  have h2 := card_fits hv
  rw [tri_add,card_join hu]
  omega
lemma smaller_cut {s : Cells} {a b : ℕ} (hd : Down s) (hf : Fits (a+b) s) (ha : 0 < a) :
    Fits (a-1) (cols b s) ↔ ∀ d : ℕ, 0 < d → d < a → ¬ Cut s d (a+b-d) := by
  have hu := fits_cols hf
  constructor
  · intro h d hd0 hd1 hc
    have hx := (cut_corner hd hd0 (by omega)).mp hc
    have hy : (d-1,a-d-1) ∈ cols b s := mem_cols.mpr (by
      rwa [show a-d-1+b=a+b-d-1 by omega])
    have := h hy
    omega
  · intro h x y hp
    have hxy := hu hp
    by_contra! nh
    have hs := mem_cols.mp hp
    exact h (x+1) (by omega) (by omega) ((cut_corner hd (by omega) (by omega)).mpr (by
      rwa [show x+1-1=x by omega, show a+b-(x+1)-1=y+b by omega]))

noncomputable def joinShape (n : ℕ) (i : Fin (n+1)) (u : Shape i.val) (v : Shape (n-i.val)) : Shape (n+1) := by
  have hu := fits_succ u.property.2
  have he : i.val+1+(n-i.val)=n+1 := by omega
  refine ⟨join (i.val+1) (n-i.val) u.val v.val, join_down hu v.property.2 u.property.1 v.property.1, ?_⟩
  exact Eq.mp (congrArg (fun k => Fits k (join (i.val+1) (n-i.val) u.val v.val)) he) (join_fits hu v.property.2)
lemma least_cut (n : ℕ) (i : Fin (n+1)) (u : Shape i.val) (v : Shape (n-i.val)) :
    ∀ d : ℕ, 0 < d → d < i.val+1 → ¬ Cut (joinShape n i u v).val d (n+1-d) := by
  have hh : Fits (i.val+1+(n-i.val)) (joinShape n i u v).val := join_fits (fits_succ u.property.2) v.property.2
  intro d hd hd'
  have hc : Fits (i.val+1-1) (cols (n-i.val) (joinShape n i u v).val) := by
    change Fits i.val (cols (n-i.val) (join (i.val+1) (n-i.val) u.val v.val))
    rw [join_cols v.property.2]; exact u.property.2
  simpa only [show i.val+1+(n-i.val)=n+1 by omega] using
    (smaller_cut (joinShape n i u v).property.1 hh (by omega)).mp hc d hd hd'

noncomputable def shapeEquiv (n : ℕ) : (Σ i : Fin (n+1), Shape i.val × Shape (n-i.val)) ≃ Shape (n+1) := by
  classical
  apply Equiv.ofBijective (fun p => joinShape n p.1 p.2.1 p.2.2)
  constructor
  · rintro ⟨i,u,v⟩ ⟨j,u',v'⟩ h
    have he := congrArg Subtype.val h
    change join (i.val+1) (n-i.val) u.val v.val = join (j.val+1) (n-j.val) u'.val v'.val at he
    have hij : i=j := by
      apply Fin.ext
      by_contra! hh
      rcases lt_or_gt_of_ne hh with hh | hh
      · apply least_cut n j u' v' (i.val+1) (by omega) (by omega)
        change Cut (join (j.val+1) (n-j.val) u'.val v'.val) _ _
        rw [← he,show n+1-(i.val+1)=n-i.val by omega]
        exact join_cut ..
      · apply least_cut n i u v (j.val+1) (by omega) (by omega)
        change Cut (join (i.val+1) (n-i.val) u.val v.val) _ _
        rw [he,show n+1-(j.val+1)=n-j.val by omega]
        exact join_cut ..
    subst j
    have e1 : u=u' := Subtype.ext (by simpa only [join_cols v.property.2, join_cols v'.property.2] using congrArg (cols (n-i.val)) he)
    have e2 : v=v' := Subtype.ext (by simpa only [join_rows (fits_succ u.property.2), join_rows (fits_succ u'.property.2)] using congrArg (rows (i.val+1)) he)
    subst u'; subst v'; rfl
  · intro s
    let P := fun a : ℕ => 0 < a ∧ Cut s.val a (n+1-a)
    have hn : P (n+1) := ⟨by omega,by simp [Cut]⟩
    have hP : ∃ a, P a := ⟨n+1,hn⟩
    let a := Nat.find hP
    have ha : P a := Nat.find_spec hP
    have ha' : a ≤ n+1 := Nat.find_min' hP hn
    have ha0 := ha.1
    let i : Fin (n+1) := ⟨a-1,by omega⟩
    let b := n+1-a
    have e : a+b=n+1 := by dsimp [b]; omega
    have hf : Fits (a+b) s.val := by rw [e]; exact s.property.2
    have hu : Fits (a-1) (cols b s.val) := (smaller_cut s.property.1 hf ha.1).mpr (by
      intro d hd hd' hc
      exact Nat.find_min hP hd' ⟨hd,by rwa [e] at hc⟩)
    let u : Shape i.val := ⟨cols b s.val,down_cols s.property.1 _,hu⟩
    let v : Shape (n-i.val) := ⟨rows a s.val,down_rows s.property.1 _,by
      have hv := fits_rows hf
      simpa only [i,b,show n-(a-1)=n+1-a by omega] using hv⟩
    refine ⟨⟨i,u,v⟩,Subtype.ext ?_⟩
    change join (i.val+1) (n-i.val) (cols b s.val) (rows a s.val) = s.val
    rw [show i.val+1=a by dsimp [i]; omega,show n-i.val=b by dsimp [i,b]; omega]
    exact join_crop ha.2
lemma exp_equiv (n : ℕ) (i : Fin (n+1)) (u : Shape i.val) (v : Shape (n-i.val)) :
    tri (n+1) - ((shapeEquiv n) ⟨i,u,v⟩).val.card =
      (tri i.val-u.val.card) + (tri (n-i.val)-v.val.card) + i.val := by
  change tri (n+1) - (join (i.val+1) (n-i.val) u.val v.val).card = _
  rw [show tri (n+1)=tri (i.val+1+(n-i.val)) from congrArg tri (by omega),
    exp_join (fits_succ u.property.2) v.property.2,tri_succ]
  have := card_fits u.property.2
  omega

def mkY {s : Cells} (hd : Down s) : YoungDiagram := ⟨s, by
  rintro ⟨u,v⟩ ⟨x,y⟩ ⟨hu,hv⟩ hp
  exact hd hp hu hv⟩
def Box (l : List ℕ) (x y : ℕ) : Prop := ∃ h : x < l.length, y < l[x]
lemma box_cells {l : List ℕ} {x y : ℕ} : (x,y) ∈ YoungDiagram.cellsOfRowLens l ↔ Box l x y :=
  YoungDiagram.mem_cellsOfRowLens
lemma box_rows {s : Cells} (hd : Down s) {x y : ℕ} : Box (mkY hd).rowLens x y ↔ (x,y) ∈ s := by
  rw [← box_cells]
  have h := congrArg YoungDiagram.cells (YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := mkY hd))
  change YoungDiagram.cellsOfRowLens (mkY hd).rowLens = s at h
  rw [h]

def trim (b : ℕ) (l : List ℕ) := (l.map (· - b)).filter (· ≠ 0)
lemma trim_sorted (b : ℕ) {l : List ℕ} (hl : l.SortedGE) : (trim b l).SortedGE := by
  apply List.Pairwise.sortedGE
  have hm : (l.map (· - b)).Pairwise (· ≥ ·) := hl.pairwise.map _ (fun _ _ h => Nat.sub_le_sub_right h b)
  exact hm.filter _
lemma trim_pos (b : ℕ) (l : List ℕ) : ∀ z ∈ trim b l, 0 < z := by
  intro z hz
  have h : z ≠ 0 := by simpa using (List.mem_filter.mp hz).2
  omega
lemma box_trim (b : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (x y : ℕ) :
    Box (trim b l) x y ↔ Box l x (y+b) := by
  induction l generalizing x with
  | nil => simp [Box, trim]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    by_cases hb : b < a
    · have hne : a-b ≠ 0 := by omega
      have he : trim b (a::l) = (a-b) :: trim b l := by simp [trim, hne]
      rw [he]
      cases x with
      | zero => simp [Box]; omega
      | succ x => simpa [Box, Nat.succ_lt_succ_iff] using ih hl x
    · have hnil : trim b (a::l) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
        have ht' : t ≤ b := by
          rcases List.mem_cons.mp ht with rfl | ht
          · omega
          · exact (ha t ht).trans (by omega)
        simp [Nat.sub_eq_zero_of_le ht']
      rw [hnil]
      constructor
      · rintro ⟨hx,_⟩; simp at hx
      · rintro ⟨hx,hy⟩
        rcases List.mem_cons.mp (List.getElem_mem hx) with h | h
        · omega
        · have := ha _ h; omega
lemma box_drop (a : ℕ) (l : List ℕ) (x y : ℕ) : Box (l.drop a) x y ↔ Box l (x+a) y := by
  constructor
  · rintro ⟨hx,hy⟩
    simp only [List.length_drop] at hx
    exact ⟨by omega, by simpa [Nat.add_comm] using hy⟩
  · rintro ⟨hx,hy⟩
    refine ⟨by simp only [List.length_drop]; omega, ?_⟩
    simpa [Nat.add_comm] using hy
lemma lens_rows {s : Cells} (hd : Down s) (a : ℕ) :
    (mkY (down_rows hd a)).rowLens = (mkY hd).rowLens.drop a := by
  let l := (mkY hd).rowLens.drop a
  let t := YoungDiagram.ofRowLens l ((mkY hd).rowLens_sorted.pairwise.drop).sortedGE
  have e : mkY (down_rows hd a) = t := by
    apply YoungDiagram.ext
    ext ⟨x,y⟩
    change (x,y) ∈ rows a s ↔ (x,y) ∈ YoungDiagram.cellsOfRowLens l
    rw [mem_rows, box_cells, box_drop, box_rows hd]
  rw [e, YoungDiagram.rowLens_ofRowLens_eq_self]
  exact fun x hx => (mkY hd).pos_of_mem_rowLens x (List.mem_of_mem_drop hx)
lemma lens_cols {s : Cells} (hd : Down s) (b : ℕ) :
    (mkY (down_cols hd b)).rowLens = trim b (mkY hd).rowLens := by
  let l := trim b (mkY hd).rowLens
  let t := YoungDiagram.ofRowLens l (trim_sorted b (mkY hd).rowLens_sorted)
  have e : mkY (down_cols hd b) = t := by
    apply YoungDiagram.ext
    ext ⟨x,y⟩
    change (x,y) ∈ cols b s ↔ (x,y) ∈ YoungDiagram.cellsOfRowLens l
    rw [mem_cols, box_cells, box_trim b (mkY hd).rowLens_sorted.pairwise, box_rows hd]
  rw [e, YoungDiagram.rowLens_ofRowLens_eq_self (trim_pos b _)]
lemma lens_empty (hd : Down (∅ : Cells)) : (mkY hd).rowLens = [] := by
  have he : mkY hd = YoungDiagram.ofRowLens [] (List.Pairwise.sortedGE List.Pairwise.nil) := by
    apply YoungDiagram.ext
    rfl
  rw [he, YoungDiagram.rowLens_ofRowLens_eq_self (w:=[]) (by simp)]
lemma zip_mem {l : List ℕ} {w i : ℕ} : (w,i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = w := by
  simpa only [Nat.zero_add, List.getElem?_eq_some_iff] using
    (List.mk_add_mem_zipIdx_iff_getElem? (k:=0) (i:=i) (x:=w) (l:=l))
lemma zip_index {l : List ℕ} {p : ℕ × ℕ} (h : p ∈ l.zipIdx) :
    @List.idxOf _ (@instBEqOfDecidableEq _ inferInstance) p l.zipIdx = p.2 := by
  letI : BEq (ℕ × ℕ) := instBEqOfDecidableEq
  have hk := List.idxOf_lt_length_of_mem h
  calc
    _ = ((l.zipIdx)[l.zipIdx.idxOf p]'hk).2 := by simp only [List.getElem_zipIdx, Nat.zero_add]
    _ = _ := congrArg Prod.snd (List.getElem_idxOf hk)

def pick {s : Cells} (hd : Down s) : Option (ℕ × ℕ) :=
  (mkY hd).rowLens.zipIdx.argmax (fun p => p.1+p.2)
lemma pick_corner {s : Cells} {hd : Down s} {w i : ℕ} (h : pick hd = some (w,i)) :
    0 < w ∧ (i,w-1) ∈ s := by
  have hh : (w,i) ∈ (mkY hd).rowLens.zipIdx.argmax (fun p => p.1+p.2) := by
    change (w,i) ∈ pick hd
    simp [h]
  obtain ⟨hi,hw⟩ := zip_mem.mp (List.argmax_mem hh)
  have hp := (mkY hd).pos_of_mem_rowLens _ (List.getElem_mem hi)
  rw [hw] at hp
  exact ⟨hp,(box_rows hd).mp ⟨hi,by rw [hw]; omega⟩⟩
lemma pick_boundary {s : Cells} (hd : Down s) {i b : ℕ} (hb : 0 < b)
    (hf : Fits (i+1+b) s) (hc : Cut s (i+1) b)
    (hl : ∀ d : ℕ, 0 < d → d < i+1 → ¬ Cut s d (i+1+b-d)) : pick hd = some (b,i) := by
  have he : (i,b-1) ∈ s := hc (by omega) (by omega)
  obtain ⟨hi,hw⟩ := (box_rows hd).mpr he
  have hmax (x : ℕ) (hx : x < (mkY hd).rowLens.length) : (mkY hd).rowLens[x]+x ≤ b+i := by
    have hp := (mkY hd).pos_of_mem_rowLens _ (List.getElem_mem hx)
    have hbox : (x,(mkY hd).rowLens[x]-1) ∈ s := (box_rows hd).mp ⟨hx,by omega⟩
    have := hf hbox
    omega
  have hbi : (b,i) ∈ (mkY hd).rowLens.zipIdx := zip_mem.mpr ⟨hi,by have := hmax i hi; omega⟩
  apply List.argmax_eq_some_iff.mpr
  refine ⟨hbi, ?_, ?_⟩
  · rintro ⟨w,x⟩ hx
    obtain ⟨hx,hw⟩ := zip_mem.mp hx
    simpa only [hw] using hmax x hx
  · rintro ⟨w,x⟩ hx heq
    rw [zip_index hbi, zip_index hx]
    obtain ⟨hx,hw⟩ := zip_mem.mp hx
    have hm := hmax x hx
    rw [hw] at hm
    change b+i ≤ w+x at heq
    change i ≤ x
    by_contra! hxi
    have hwe : i+1+b-(x+1)=w := by omega
    apply hl (x+1) (by omega) (by omega)
    rw [hwe]
    have wp := (mkY hd).pos_of_mem_rowLens _ (List.getElem_mem hx)
    rw [hw] at wp
    apply (cut_corner hd (by omega) wp).mpr
    rw [Nat.add_sub_cancel]
    exact (box_rows hd).mp ⟨hx,by rw [hw]; omega⟩

lemma crop_lt {s : Cells} (hz : (0,0) ∈ s) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (rows a s).card < s.card ∧ (cols b s).card < s.card := by
  constructor
  · apply card_image_le.trans_lt
    apply card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun h => by
      have hh : (0,0) ∈ s.filter (fun p => a ≤ p.1) := h.symm ▸ hz
      exact (Nat.not_le_of_gt ha) (mem_filter.mp hh).2⟩
  · apply card_image_le.trans_lt
    apply card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun h => by
      have hh : (0,0) ∈ s.filter (fun p => b ≤ p.2) := h.symm ▸ hz
      exact (Nat.not_le_of_gt hb) (mem_filter.mp hh).2⟩

def value {s : Cells} (hd : Down s) : ℕ := partitionStatistic s.card (mkY hd).rowLens
lemma stat_step {s : Cells} {hd : Down s} {w i : ℕ} (h : pick hd = some (w,i)) (k : ℕ) :
    partitionStatistic (k+1) (mkY hd).rowLens =
      (i+1+w).choose (i+1) * partitionStatistic k (mkY (down_rows hd (i+1))).rowLens *
      partitionStatistic k (mkY (down_cols hd w)).rowLens := by
  rw [lens_rows hd, lens_cols hd]
  change (match pick hd with
    | none => 1
    | some (w,i) => (i+1+w).choose (i+1) * partitionStatistic k ((mkY hd).rowLens.drop (i+1)) *
        partitionStatistic k (trim w (mkY hd).rowLens)) = _
  rw [h]
lemma stat_empty (m : ℕ) : partitionStatistic m [] = 1 := by cases m <;> rfl
lemma value_empty (hd : Down (∅ : Cells)) : value hd = 1 := by
  rw [value, lens_empty, stat_empty]
lemma stat_agree (m k : ℕ) {s : Cells} (hd : Down s) (hm : s.card ≤ m) (hk : s.card ≤ k) :
    partitionStatistic m (mkY hd).rowLens = partitionStatistic k (mkY hd).rowLens := by
  induction m generalizing s k with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    subst s
    rw [lens_empty, stat_empty, stat_empty]
  | succ m ih =>
    cases k with
    | zero =>
      have he : s = ∅ := card_eq_zero.mp (by omega)
      subst s
      rw [lens_empty, stat_empty, stat_empty]
    | succ k =>
      cases hp : pick hd with
      | none =>
        have he : (mkY hd).rowLens = [] := by
          simpa only [pick, List.argmax_eq_none, List.zipIdx_eq_nil_iff] using hp
        rw [he, stat_empty, stat_empty]
      | some p =>
        obtain ⟨w,i⟩ := p
        obtain ⟨hw,hc⟩ := pick_corner hp
        have hz := hd hc (Nat.zero_le _) (Nat.zero_le _)
        obtain ⟨hr,hl⟩ := crop_lt (a:=i+1) hz (by omega) hw
        rw [stat_step hp m, stat_step hp k, ih k (down_rows hd (i+1)) (by omega) (by omega),
          ih k (down_cols hd w) (by omega) (by omega)]
lemma value_step {s : Cells} {hd : Down s} {w i : ℕ} (h : pick hd = some (w,i)) :
    value hd = (i+1+w).choose (i+1) * value (down_rows hd (i+1)) * value (down_cols hd w) := by
  obtain ⟨hw,hc⟩ := pick_corner h
  obtain ⟨hr,hl⟩ := crop_lt (a:=i+1) (hd hc (Nat.zero_le _) (Nat.zero_le _)) (by omega) hw
  unfold value
  rw [stat_agree s.card (s.card+1) hd (by omega) (by omega), stat_step h,
    stat_agree s.card (rows (i+1) s).card (down_rows hd (i+1)) (by omega) (by omega),
    stat_agree s.card (cols w s).card (down_cols hd w) (by omega) (by omega)]

abbrev R := Polynomial ℚ
noncomputable def norm (n : ℕ) {s : Cells} (hd : Down s) : ℚ := (value hd : ℚ) / (n.factorial : ℚ)
lemma norm_congr (n : ℕ) {s t : Cells} (hs : Down s) (ht : Down t) (h : s = t) : norm n hs = norm n ht := by
  subst t; rfl
lemma norm_empty (n : ℕ) {s : Cells} (hd : Down s) (h : s = ∅) : norm n hd = 1 / (n.factorial : ℚ) := by
  subst s
  rw [norm,value_empty,Nat.cast_one]
lemma norm_step {s : Cells} {hd : Down s} {i b : ℕ} (h : pick hd = some (b,i)) :
    norm (i+1+b) hd = norm (i+1) (down_cols hd b) * norm b (down_rows hd (i+1)) := by
  rw [norm, value_step h]
  unfold norm
  push_cast
  let a := i+1
  have he : ((a+b).choose a : ℚ) * (a.factorial : ℚ) * (b.factorial : ℚ) = ((a+b).factorial : ℚ) := by
    exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
      (Nat.choose_mul_factorial_mul_factorial (n:=a+b) (k:=a) (by omega)) :
      (a+b).choose a * a.factorial * b.factorial = (a+b).factorial)
  field_simp [Nat.factorial_ne_zero]
  linear_combination (value (down_rows hd a) : ℚ) * (value (down_cols hd b) : ℚ) * he
lemma norm_reduce (i : ℕ) {s : Cells} (hd : Down s) : norm (i+1) hd = (i+1 : ℚ)⁻¹ * norm i hd := by
  simp only [norm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hf : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hi : (i+1 : ℚ) ≠ 0 := by positivity
  field_simp [hf,hi]
set_option maxHeartbeats 1500000 in
lemma norm_join (n : ℕ) (i : Fin (n+1)) (u : Shape i.val) (v : Shape (n-i.val)) :
    norm (n+1) ((shapeEquiv n) ⟨i,u,v⟩).property.1 =
      (i.val+1 : ℚ)⁻¹ * norm i.val u.property.1 * norm (n-i.val) v.property.1 := by
  let a := i.val+1
  let b := n-i.val
  let s := joinShape n i u v
  have he : a+b=n+1 := by dsimp [a,b]; omega
  change norm (n+1) s.property.1 = _ * norm b v.property.1
  by_cases hb : b = 0
  · have hv : v.val = ∅ := fits_empty v.property.2 (by change b < 2; omega)
    have hs : s.val = u.val := by
      change join a b u.val v.val = u.val
      rw [hv,hb]
      ext ⟨x,y⟩; simp
    have hv' : norm b v.property.1 = 1 := by
      rw [norm_empty b v.property.1 hv,hb]; norm_num
    rw [hv', mul_one, ← norm_reduce]
    calc
      norm (n+1) s.property.1 = norm a s.property.1 := congrArg (fun k => norm k s.property.1) (by omega)
      _ = _ := norm_congr a _ _ hs
  · have h : pick s.property.1 = some (b,i.val) := by
      apply pick_boundary s.property.1 (by omega)
      · rw [he]; exact s.property.2
      · exact join_cut ..
      · rw [he]; exact least_cut n i u v
    have hc : cols b s.val = u.val := join_cols v.property.2
    have hr : rows a s.val = v.val := join_rows (fits_succ u.property.2)
    calc
      norm (n+1) s.property.1 = norm (a+b) s.property.1 := congrArg (fun k => norm k s.property.1) he.symm
      _ = norm a (down_cols s.property.1 b) * norm b (down_rows s.property.1 a) := norm_step h
      _ = norm a u.property.1 * norm b v.property.1 :=
        congrArg₂ (· * ·) (norm_congr a _ _ hc) (norm_congr b _ _ hr)
      _ = _ := congrArg (· * norm b v.property.1) (norm_reduce i.val u.property.1)

lemma convolve (A B : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (A*B) = ∑ i : Fin (m+1), PowerSeries.coeff i.val A * PowerSeries.coeff (m-i.val) B := by
  let w := fun i : ℕ => PowerSeries.coeff i A * PowerSeries.coeff (m-i) B
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)]
  exact (Fin.sum_univ_eq_sum_range w _).symm
noncomputable def integrateRoot (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun | 0 => 0 | k+1 => Polynomial.C ((k+1 : ℚ)⁻¹) * PowerSeries.coeff k F * X^k
lemma deriv_root (F : PowerSeries R) : PowerSeries.derivative R (integrateRoot F) = PowerSeries.rescale X F := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative]
  simp only [integrateRoot, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
  rw [show (n+1 : R) = C (n+1 : ℚ) by simp]
  calc
    _ = C ((n+1 : ℚ) * (n+1 : ℚ)⁻¹) * (PowerSeries.coeff n F * X^n) := by simp only [map_mul]; ring
    _ = _ := by rw [mul_inv_cancel₀ (by positivity), map_one, one_mul]; ring
lemma deriv_F (F : PowerSeries R) (h : F = 1 + integrateRoot F * F) :
    PowerSeries.derivative R F = F^2 * PowerSeries.rescale X F := by
  let T := integrateRoot F
  let D := PowerSeries.derivative R F
  have h0 : F - T*F = 1 := by rw [sub_eq_iff_eq_add]; exact h
  have h1 : D = PowerSeries.rescale X F * F + T*D := by
    have hh := congrArg (PowerSeries.derivative R) h
    change D = PowerSeries.derivative R (1 + T*F) at hh
    have hone : PowerSeries.derivative R (1 : PowerSeries R) = 0 := by
      apply PowerSeries.ext
      intro k
      simp
    rw [map_add, hone, zero_add] at hh
    have hp := PowerSeries.derivativeFun_mul T F
    change PowerSeries.derivative R (T*F) = T*D + F*PowerSeries.derivative R T at hp
    rw [hp, show PowerSeries.derivative R T = PowerSeries.rescale X F from deriv_root F] at hh
    simpa only [add_comm, mul_comm] using hh
  calc
    D = (F-T*F)*D := by rw [h0, one_mul]
    _ = F*(D-T*D) := by ring
    _ = F * (PowerSeries.rescale X F * F) := by rw [sub_eq_iff_eq_add.mpr h1]
    _ = _ := by ring
lemma ode_unique (F G : PowerSeries R) (h0 : PowerSeries.coeff 0 F = PowerSeries.coeff 0 G)
    (hf : PowerSeries.derivative R F = F^2 * PowerSeries.rescale X F)
    (hg : PowerSeries.derivative R G = G^2 * PowerSeries.rescale X G) : F = G := by
  apply PowerSeries.ext
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => exact h0
    | succ m =>
      apply mul_right_cancel₀ (show (m+1 : R) ≠ 0 by exact_mod_cast (Nat.succ_ne_zero m))
      rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative,hf,hg]
      simp only [pow_two, mul_assoc]
      rw [convolve, convolve]
      apply sum_congr rfl
      intro i _
      rw [ih i.val (by omega), convolve, convolve]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ih j.val (by omega), ih (m-i.val-j.val) (by omega)]

noncomputable def weight {n : ℕ} (s : Shape n) : R := C (norm n s.property.1) * X^(tri n-s.val.card)
noncomputable def F : PowerSeries R := PowerSeries.mk fun n => ∑ s : Shape n, weight s
lemma F_zero : PowerSeries.coeff 0 F = 1 := by
  have : Subsingleton (Shape 0) := ⟨fun a b => Subtype.ext ((fits_empty a.property.2 (by decide)).trans (fits_empty b.property.2 (by decide)).symm)⟩
  let e : Shape 0 := ⟨∅, by simp [Down], by simp [Fits]⟩
  rw [F,PowerSeries.coeff_mk,Fintype.sum_subsingleton _ e]
  simp [weight, e,norm,value_empty,tri]
lemma F_eq : F = 1 + integrateRoot F * F := by
  apply PowerSeries.ext
  intro m
  rw [map_add, PowerSeries.coeff_one, convolve, Fin.sum_univ_succ]
  cases m with
  | zero => simp [integrateRoot,F_zero]
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, integrateRoot, PowerSeries.coeff_mk, Fin.val_zero,
      zero_mul, zero_add, Fin.val_succ, Nat.add_sub_add_right]
    simp only [F, PowerSeries.coeff_mk]
    rw [← (shapeEquiv n).sum_comp (@weight (n+1)), Fintype.sum_sigma]
    apply sum_congr rfl
    intro i hi
    simp only [Fintype.sum_prod_type, mul_sum, sum_mul]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp only [weight, norm_join, exp_equiv, pow_add, map_mul]
    ring

lemma cell_size {s : Cells} (hd : Down s) {x y : ℕ} (hp : (x,y) ∈ s) : x+y+1 ≤ s.card := by
  let u := (range (x+1)) ×ˢ ({0} : Finset ℕ)
  let v := ({0} : Finset ℕ) ×ˢ ((range (y+1)).erase 0)
  have hs : u ∪ v ⊆ s := by
    rintro ⟨i,j⟩ h
    simp only [u,v,mem_union,mem_product,mem_range,mem_singleton,mem_erase] at h
    rcases h with ⟨hi,hj⟩ | ⟨hi,_,hj⟩ <;> exact hd hp (by omega) (by omega)
  have hdj : Disjoint u v := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h h'
    simp only [u,v,mem_product,mem_singleton,mem_erase] at h h'
    exact h'.2.1 h.2
  have h := card_le_card hs
  simp only [card_union_of_disjoint hdj,u,v,card_product,card_erase_of_mem (by simp : 0 ∈ range (y+1)),card_range,card_singleton,mul_one,one_mul,Nat.add_sub_cancel] at h
  omega
lemma fits_card {s : Cells} (h : Down s) : Fits (s.card+1) s := by
  intro x y hp
  have := cell_size h hp
  omega
noncomputable def partDiagram {n : ℕ} (p : Nat.Partition n) : YoungDiagram :=
  YoungDiagram.ofRowLens (p.parts.sort (· ≥ ·)) (Multiset.pairwise_sort _ _).sortedGE
lemma part_rowLens {n : ℕ} (p : Nat.Partition n) : (partDiagram p).rowLens = p.parts.sort (· ≥ ·) := by
  apply YoungDiagram.rowLens_ofRowLens_eq_self
  intro x hx
  exact p.parts_pos ((Multiset.mem_sort _).mp hx)
lemma yd_sum (μ : YoungDiagram) : μ.rowLens.sum = μ.card := by
  have hf : ∀ c ∈ μ.cells, c.1 ∈ Finset.range (μ.colLen 0) := by
    intro c hc
    rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen]
    exact μ.up_left_mem (le_refl _) (Nat.zero_le _) hc
  have hr : ∀ i ∈ Finset.range (μ.colLen 0), ({c ∈ μ.cells | c.1 = i}).card = μ.rowLen i := by
    intro i _hi
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row]
  rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise hf, Finset.sum_congr rfl hr,
    YoungDiagram.rowLens, Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range,
    Multiset.map_coe, Multiset.sum_coe]
lemma part_card {n : ℕ} (p : Nat.Partition n) : (partDiagram p).cells.card = n := by
  change (partDiagram p).card = n
  rw [← yd_sum,part_rowLens]
  change (↑(p.parts.sort (· ≥ ·)) : Multiset ℕ).sum = n
  rw [Multiset.sort_eq,p.parts_sum]
lemma part_down {n : ℕ} (p : Nat.Partition n) : Down (partDiagram p).cells :=
  fun _ _ _ _ h hu hv => (partDiagram p).isLowerSet ⟨hu,hv⟩ h
noncomputable def partEquiv (n : ℕ) : Nat.Partition n ≃ {s : Shape (n+1) // s.val.card=n} := by
  let forward (p : Nat.Partition n) : {s : Shape (n+1) // s.val.card=n} :=
    ⟨⟨(partDiagram p).cells,part_down p,by simpa only [part_card] using fits_card (part_down p)⟩,part_card p⟩
  let yd (s : {s : Shape (n+1) // s.val.card=n}) : YoungDiagram := mkY s.val.property.1
  let back (s : {s : Shape (n+1) // s.val.card=n}) : Nat.Partition n :=
    ⟨(yd s).rowLens,fun hx => (yd s).pos_of_mem_rowLens _ (by simpa using hx),by
      change (yd s).rowLens.sum = n
      rw [yd_sum]; exact s.property⟩
  refine ⟨forward,back,?_ ,?_⟩
  · intro p
    ext k
    change Multiset.count k (↑(partDiagram p).rowLens) = _
    rw [part_rowLens,Multiset.sort_eq]
  · intro s
    apply Subtype.ext
    apply Subtype.ext
    have he : partDiagram (back s) = yd s := by
      apply YoungDiagram.equivListRowLens.injective
      apply Subtype.ext
      change (partDiagram (back s)).rowLens = (yd s).rowLens
      rw [part_rowLens]
      change (↑(yd s).rowLens : Multiset ℕ).sort (· ≥ ·) = (yd s).rowLens
      rw [Multiset.coe_sort,List.mergeSort_eq_self _ (yd s).rowLens_sorted.pairwise]
    exact congrArg YoungDiagram.cells he
lemma part_value (n : ℕ) (p : Nat.Partition n) : value ((partEquiv n) p).val.property.1 =
    partitionStatistic n (p.parts.sort (· ≥ ·)) := by
  change partitionStatistic (partDiagram p).cells.card (partDiagram p).rowLens = _
  rw [part_card,part_rowLens]

lemma finish (g : PowerSeries R) (h0 : PowerSeries.constantCoeff g = 1)
    (hg : PowerSeries.derivative R g = g^2 * PowerSeries.rescale X g) (n : ℕ) (_hn : 0 < n) :
    (PowerSeries.coeff (n+1) g).coeff ((n-1)*n/2) * ((n+1).factorial : ℚ) =
      ∑ p : Nat.Partition n, (partitionStatistic n (p.parts.sort (· ≥ ·)) : ℚ) := by
  classical
  have he : F = g := ode_unique F g (by rw [F_zero,PowerSeries.coeff_zero_eq_constantCoeff,h0]) (deriv_F F F_eq) hg
  rw [← he, show (n-1)*n/2=tri n by rw [tri,Nat.choose_two_right,Nat.mul_comm]]
  simp only [F,PowerSeries.coeff_mk,weight,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  have hcond (s : Shape (n+1)) : tri n = tri (n+1)-s.val.card ↔ s.val.card=n := by
    have hs := card_fits s.property.2
    rw [tri_succ] at hs ⊢
    omega
  simp only [hcond, mul_ite, mul_one, mul_zero, ← sum_filter]
  have hsub : (∑ s ∈ (univ : Finset (Shape (n+1))).filter (fun s => s.val.card=n), norm (n+1) s.property.1) =
      ∑ s : {s : Shape (n+1) // s.val.card=n}, norm (n+1) s.val.property.1 :=
    sum_subtype _ (fun s => by simp) _
  rw [hsub, ← (partEquiv n).sum_comp, sum_mul]
  apply sum_congr rfl
  intro p _
  rw [norm, part_value, div_mul_cancel₀ _ (by positivity)]
end OMA.PF

theorem OMA.solution : type_of% @OMA.S_mo_163235.main := by
  exact OMA.PF.finish