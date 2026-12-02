import OMAStatements.S_mo_159600

namespace OMA.S_mo_159600
open scoped BigOperators

lemma tileBits_inj (k : ℕ) : Function.Injective (fun (t : Fin (2^k)) (d : Fin k) => t.val.testBit d.val) := by
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact congrFun h ⟨i,hi⟩
  · have ha : a.val < 2^i := a.isLt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hb : b.val < 2^i := b.isLt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

lemma tileBits_bij (k : ℕ) : Function.Bijective (fun (t : Fin (2^k)) (d : Fin k) => t.val.testBit d.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨tileBits_inj k, by simp⟩

abbrev Small := Fin 16 → Fin 16
def tileBit4 (t : Fin 16) (d : ℕ) : Bool := t.val.testBit d
def prevBit (l : List (Fin 16)) (i d : ℕ) : Bool := (l[i]?.map fun t => tileBit4 t d).getD false
def geom4 (l : List (Fin 16)) (t : Fin 16) : Bool :=
  (tileBit4 t 0 == prevBit l 3 1) &&
  (tileBit4 t 2 == (if l.length % 4 = 0 then false else prevBit l 0 3)) &&
  (l.length < 12 || !(tileBit4 t 1)) &&
  (l.length % 4 != 3 || !(tileBit4 t 3))
def legal (l : List (Fin 16)) (t : Fin 16) : Bool := !(l.contains t) && geom4 l t

def Good4 : List (Fin 16) → Prop
  | [] => True
  | t::l => legal l t = true ∧ Good4 l

lemma good4_iff (l : List (Fin 16)) : Good4 l ↔ l.Nodup ∧ ∀ i : Fin l.length,
    geom4 (l.drop (i.val+1)) l[i.val] = true := by
  induction l with
  | nil => simp [Good4]
  | cons t l ih =>
    have hn : (!l.contains t) = true ↔ t ∉ l := by simp
    rw [Good4, ih, List.nodup_cons]
    simp only [legal, Bool.and_eq_true, hn, List.length_cons, Fin.forall_fin_succ]
    change (((t ∉ l) ∧ geom4 l t = true) ∧ l.Nodup ∧
      (∀ i : Fin l.length, geom4 (l.drop (i.val+1)) l[i.val] = true)) ↔
      ((t ∉ l ∧ l.Nodup) ∧ geom4 l t = true ∧
      (∀ i : Fin l.length, geom4 (l.drop (i.val+1)) l[i.val] = true))
    tauto

def smallIndex : Cell 4 ≃ Fin 16 where
  toFun p := ⟨15 - (4*p.1.val + p.2.val), by omega⟩
  invFun i := (⟨(15-i.val)/4, by omega⟩, ⟨(15-i.val)%4, by omega⟩)
  left_inv := by
    rintro ⟨r,c⟩
    have hr := r.isLt
    have hc := c.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv := by
    intro i
    have hi := i.isLt
    apply Fin.ext
    dsimp
    omega

def flip4 (d : Fin 4) : Fin 4 := ⟨opposite d.val, by fin_cases d <;> decide⟩
def across4 (i : Fin 16) (d : Fin 4) : Option (Fin 16 × Fin 4) :=
  (neighbor (smallIndex.symm i) d.val).map fun q => (smallIndex q, flip4 d)
def nthBack (i : Fin 16) (j : ℕ) : Option (Fin 16) :=
  if h : i.val + 1 + j < 16 then some ⟨i.val + 1 + j,h⟩ else none

lemma lookup4 (f : Small) (i : Fin 16) (j d : ℕ) :
    prevBit ((List.ofFn f).drop (i.val+1)) j d = ((nthBack i j).map fun q => tileBit4 (f q) d).getD false := by
  simp only [prevBit, List.getElem?_drop, List.getElem?_ofFn, nthBack]
  split <;> rfl

lemma offsets4 : ∀ i : Fin 16,
    across4 i 0 = (nthBack i 3).map (fun j => (j, 1)) ∧
    across4 i 2 = (if (15-i.val)%4 = 0 then none else (nthBack i 0).map (fun j => (j, 3))) ∧
    (across4 i 1).isSome = decide (15-i.val < 12) ∧
    (across4 i 3).isSome = ((15-i.val)%4 != 3) := by decide +kernel

lemma reverses4 : ∀ i : Fin 16,
    ((across4 i 1).all fun j => j.2 == 0 && across4 j.1 0 == some (i,1)) = true ∧
    ((across4 i 3).all fun j => j.2 == 2 && across4 j.1 2 == some (i,3)) = true := by decide +kernel

def match4 (f : Small) (i : Fin 16) (d : Fin 4) : Bool :=
  ((across4 i d).map fun j => tileBit4 (f j.1) j.2.val).getD false

def spec4 (f : Small) (i : Fin 16) : Prop :=
  tileBit4 (f i) 0 = match4 f i 0 ∧ tileBit4 (f i) 2 = match4 f i 2 ∧
  ((across4 i 1).isSome = true ∨ tileBit4 (f i) 1 = false) ∧
  ((across4 i 3).isSome = true ∨ tileBit4 (f i) 3 = false)

lemma geom4_spec (f : Small) (i : Fin 16) :
    geom4 ((List.ofFn f).drop (i.val+1)) (f i) = true ↔ spec4 f i := by
  have hl : ((List.ofFn f).drop (i.val+1)).length = 15-i.val := by
    simp only [List.length_drop, List.length_ofFn]; omega
  rcases offsets4 i with ⟨h0,h2,h1,h3⟩
  unfold geom4 spec4 match4
  rw [lookup4, lookup4, hl, h0, h2, h1, h3]
  split_ifs <;> simp [Option.map_map, Function.comp_def, and_assoc]

lemma spec4_match (f : Small) : (∀ i, spec4 f i) ↔
    ∀ i (d : Fin 4), tileBit4 (f i) d.val = match4 f i d := by
  constructor
  · intro h i d
    have h1 : tileBit4 (f i) 1 = match4 f i 1 := by
      have hr := (reverses4 i).1
      cases hh : across4 i 1 with
      | none => simpa [match4, hh] using (h i).2.2.1
      | some j =>
        obtain ⟨j,e⟩ := j
        obtain ⟨rfl, hj⟩ : e = 0 ∧ across4 j 0 = some (i,1) := by simpa [hh] using hr
        simpa [match4, hh, hj, eq_comm] using (h j).1
    have h3 : tileBit4 (f i) 3 = match4 f i 3 := by
      have hr := (reverses4 i).2
      cases hh : across4 i 3 with
      | none => simpa [match4, hh] using (h i).2.2.2
      | some j =>
        obtain ⟨j,e⟩ := j
        obtain ⟨rfl, hj⟩ : e = 2 ∧ across4 j 2 = some (i,3) := by simpa [hh] using hr
        simpa [match4, hh, hj, eq_comm] using (h j).2.1
    fin_cases d
    · exact (h i).1
    · exact h1
    · exact (h i).2.1
    · exact h3
  · intro h i
    refine ⟨h i 0, h i 2, ?_, ?_⟩
    · cases hh : across4 i 1
      · simpa [match4, hh] using h i 1
      · simp
    · cases hh : across4 i 3
      · simpa [match4, hh] using h i 3
      · simp

lemma geometry_solution4 (f : Small) :
    (∀ i (d : Fin 4), tileBit4 (f i) d.val = match4 f i d) ↔
    (∀ (p : Cell 4) (d : Fin 4), tileBit4 (f (smallIndex p)) d.val = true ↔
      ∃ (q : Cell 4) (e : Fin 4), neighbor p d.val = some q ∧
        e.val = opposite d.val ∧ tileBit4 (f (smallIndex q)) e.val = true) := by
  have hr : (∀ i (d : Fin 4), tileBit4 (f i) d.val = match4 f i d) ↔
      (∀ (p : Cell 4) (d : Fin 4), tileBit4 (f (smallIndex p)) d.val = match4 f (smallIndex p) d) := by
    exact ⟨fun h p => h (smallIndex p), fun h i => by simpa only [Equiv.apply_symm_apply] using h (smallIndex.symm i)⟩
  rw [hr]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro d
  have he (e : Fin 4) : e.val = opposite d.val ↔ e = flip4 d := by
    change e.val = (flip4 d).val ↔ _
    exact Fin.ext_iff.symm
  unfold match4 across4
  rw [smallIndex.symm_apply_apply]
  cases hn : neighbor p d.val with
  | none => cases tileBit4 (f (smallIndex p)) d.val <;> simp
  | some q =>
    cases tileBit4 (f (smallIndex p)) d.val <;> cases tileBit4 (f (smallIndex q)) (flip4 d).val <;> simp_all [he]

lemma good4_ofFn (f : Small) : Good4 (List.ofFn f) ↔
    Function.Injective f ∧ ∀ i (d : Fin 4), tileBit4 (f i) d.val = match4 f i d := by
  rw [good4_iff, ← spec4_match, List.nodup_ofFn]
  apply and_congr_right
  intro _
  constructor
  · intro h i
    have hh := h ⟨i.val, by simp⟩
    exact (geom4_spec f i).mp (by simpa only [List.getElem_ofFn] using hh)
  · intro h i
    let j : Fin 16 := ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
    simpa only [List.getElem_ofFn] using (geom4_spec f j).mpr (h j)

def search4 : ℕ → List (Fin 16) → List (List (Fin 16))
  | 0, l => [l]
  | k+1, l => (List.finRange 16).flatMap fun t => if legal l t then search4 k (t::l) else []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma search4_result : (search4 16 []).length = 652 := by decide +kernel

lemma good4_suffix (front back : List (Fin 16)) (h : Good4 (front ++ back)) : Good4 back := by
  induction front with
  | nil => exact h
  | cons t ts ih => exact ih h.2

lemma search4_mem (k : ℕ) (l out : List (Fin 16)) (hl : Good4 l) :
    out ∈ search4 k l ↔ ∃ front : List (Fin 16), front.length = k ∧ out = front ++ l ∧ Good4 out := by
  induction k generalizing l with
  | zero => simp [search4]; aesop
  | succ k ih =>
    simp only [search4, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨t, ht⟩
      by_cases ht' : legal l t = true
      · simp only [ht', if_true] at ht
        obtain ⟨f, hf, he, hg⟩ := (ih (t::l) ⟨ht',hl⟩).mp ht
        exact ⟨f ++ [t], by simp [hf], by simpa using he, hg⟩
      · simp [ht'] at ht
    · rintro ⟨f,hf,rfl,hg⟩
      obtain ⟨ts,t,rfl⟩ : ∃ ts t, f = ts ++ [t] := by
        revert hf
        induction f using List.reverseRecOn with
        | nil => simp
        | append_singleton l a _ => exact fun _ => ⟨l,a,rfl⟩
      have hh : Good4 (t::l) := good4_suffix ts (t::l) (by simpa using hg)
      refine ⟨t, ?_⟩
      simp only [hh.1, if_true]
      apply (ih (t::l) hh).mpr
      exact ⟨ts, by simpa using hf, by simp, hg⟩

lemma search4_ends (k : ℕ) (l out : List (Fin 16)) (h : out ∈ search4 k l) : out.drop k = l := by
  induction k generalizing l with
  | zero => simpa [search4] using h
  | succ k ih =>
    simp only [search4, List.mem_flatMap] at h
    obtain ⟨t,_,h⟩ := h
    split at h
    · rw [← List.drop_drop, ih _ h]; rfl
    · simp at h

lemma search4_nodup (k : ℕ) (l : List (Fin 16)) : (search4 k l).Nodup := by
  induction k generalizing l with
  | zero => simp [search4]
  | succ k ih =>
    rw [search4, List.nodup_flatMap]
    constructor
    · intro t _
      split <;> simp [ih]
    · apply List.Nodup.pairwise_of_forall_ne (List.nodup_finRange _)
      intro a _ b _ hab
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro out ha hb
      by_cases hA : legal l a = true
      · by_cases hB : legal l b = true
        · simp only [hA, hB, if_true] at ha hb
          have he := (search4_ends _ _ _ ha).symm.trans (search4_ends _ _ _ hb)
          exact hab (List.cons.inj he).1
        · simp [hB] at hb
      · simp [hA] at ha

lemma search4_full (out : List (Fin 16)) : out ∈ search4 16 [] ↔ out.length = 16 ∧ Good4 out := by
  rw [search4_mem 16 [] out trivial]
  simp

lemma small_count : solutionCount 4 4 = 652 := by
  classical
  let e : Fin 16 ≃ (Fin 4 → Bool) := Equiv.ofBijective _ (tileBits_bij 4)
  let e' := Equiv.arrowCongr smallIndex.symm e
  have hs (f : Small) : Good4 (List.ofFn f) ↔ IsSolution (e' f) := by
    rw [good4_ofFn, geometry_solution4]
    apply and_congr_left'
    change Function.Injective f ↔ Function.Bijective (e ∘ f ∘ smallIndex)
    rw [Fintype.bijective_iff_injective_and_card]
    have hc : Fintype.card (Cell 4) = Fintype.card (Fin 4 → Bool) := by simp
    simp only [hc, and_true]
    refine ⟨fun h => e.injective.comp (h.comp smallIndex.injective), ?_⟩
    intro h a b hab
    apply smallIndex.symm.injective
    apply h
    change e (f (smallIndex (smallIndex.symm a))) = e (f (smallIndex (smallIndex.symm b)))
    simp only [Equiv.apply_symm_apply, hab]
  unfold solutionCount
  let l := search4 16 []
  have he : {f : Small // Good4 (List.ofFn f)} ≃ ↥l.toFinset := by
    let g (f : {f : Small // Good4 (List.ofFn f)}) : ↥l.toFinset :=
      ⟨List.ofFn f.val, List.mem_toFinset.mpr ((search4_full _).mpr ⟨List.length_ofFn, f.property⟩)⟩
    apply Equiv.ofBijective g
    constructor
    · intro a b hab
      apply Subtype.ext
      exact List.ofFn_injective (congrArg Subtype.val hab)
    · intro a
      obtain ⟨hl,hg⟩ := (search4_full a.val).mp (List.mem_toFinset.mp a.property)
      let f : Small := fun i => a.val[i.val]'(by rw [hl]; exact i.isLt)
      have hf : List.ofFn f = a.val := by
        conv_rhs => rw [← List.ofFn_getElem (xs := a.val)]
        exact List.ofFn_congr hl.symm _
      exact ⟨⟨f,hf ▸ hg⟩, Subtype.ext hf⟩
  calc
    _ = Fintype.card ↥l.toFinset := Fintype.card_congr ((e'.subtypeEquiv hs).symm.trans he)
    _ = l.length := by rw [Fintype.card_coe, List.toFinset_card_of_nodup (search4_nodup 16 [])]
    _ = 652 := search4_result

abbrev Edge := Cell 16 × Fin 8
abbrev Layout := Cell 16 → Fin 256

def flip8 (d : Fin 8) : Fin 8 := ⟨opposite d.val, by fin_cases d <;> decide⟩
def across (i : Edge) : Option Edge := (neighbor i.1 i.2.val).map fun q => (q, flip8 i.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma across_check : ∀ r c : Fin 16, ∀ d : Fin 8,
    ((across ((r,c),d)).all fun j => across j == some ((r,c),d)) = true := by decide +kernel

lemma across_symm {i j : Edge} (h : across i = some j) : across j = some i := by
  obtain ⟨⟨r,c⟩,d⟩ := i
  simpa [h] using across_check r c d

def revEdge (i : Edge) : Edge := (across i).getD i

lemma revEdge_inv : Function.Involutive revEdge := by
  intro i
  unfold revEdge
  cases h : across i with
  | none => simp [h]
  | some j => simp [across_symm h]

def edgeEqv : Edge ≃ Fin 2048 :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def slotEqv : Fin 256 ⊕ Edge ≃ Fin 2304 :=
  (Equiv.sumCongr (Equiv.refl _) edgeEqv).trans finSumFinEquiv

lemma slot_right (i : Edge) : (slotEqv (.inr i)).val =
    256 + 8 * (16 * i.1.1.val + i.1.2.val) + i.2.val := by
  change 256 + (i.2.val + 8 * (i.1.2.val + 16 * i.1.1.val)) = _
  ring

lemma slot_left (t : Fin 256) : (slotEqv (.inl t)).val = t.val := rfl

lemma local_match (b : Cell 16 → Fin 8 → Bool) (i : Edge) :
    (b i.1 i.2 = true ↔ ∃ (q : Cell 16) (e : Fin 8), neighbor i.1 i.2.val = some q ∧
      e.val = opposite i.2.val ∧ b q e = true) ↔
      b i.1 i.2 = ((across i).map (fun j => b j.1 j.2)).getD false := by
  have he (e : Fin 8) : e.val = opposite i.2.val ↔ e = flip8 i.2 := by
    change e.val = (flip8 i.2).val ↔ _
    exact Fin.ext_iff.symm
  cases h : neighbor i.1 i.2.val with
  | none => cases b i.1 i.2 <;> simp [across, h]
  | some q =>
    cases b i.1 i.2 <;> cases b q (flip8 i.2) <;> simp_all [across, he]

def slotW (p : Cell 16) (d : ℕ) : ℕ := 257 ^ (256 + 8 * (16 * p.1.val + p.2.val) + d)
def bitVal (t : Fin 256) (d : Fin 8) : ℕ := if Nat.testBit t.val d.val then 1 else 0
def tileW (p : Cell 16) (t : Fin 256) : ℕ :=
  257 ^ t.val + ∑ d : Fin 8,
    match neighbor p d.val with
    | none => (bitVal t d + 1) * slotW p d.val
    | some q => bitVal t d * slotW p d.val + (1 - bitVal t d) * slotW q (opposite d.val)
def edgeBit (f : Layout) (i : Edge) : ℕ := bitVal (f i.1) i.2
def extra (f : Layout) (i : Edge) : ℕ := if (across i).isSome then 1 - edgeBit f i else 1
def placeW (i : Edge) : ℕ := slotW i.1 i.2.val

def coef (f : Layout) : Fin 256 ⊕ Edge → ℕ
  | .inl t => ∑ p : Cell 16, if f p = t then 1 else 0
  | .inr i => edgeBit f i + extra f (revEdge i)

lemma tileW_split (f : Layout) (p : Cell 16) : tileW p (f p) =
    257 ^ (f p).val + ∑ d : Fin 8, (edgeBit f (p,d) * placeW (p,d) +
        extra f (p,d) * placeW (revEdge (p,d))) := by
  unfold tileW
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  cases h : neighbor p d.val <;> simp [revEdge, extra, across, h, edgeBit, placeW, flip8, add_mul]

lemma digit_limit (f : Layout) (j : Fin 256 ⊕ Edge) : coef f j < 257 := by
  cases j with
  | inl t =>
    calc
      coef f (.inl t) ≤ ∑ _ : Cell 16, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro p _
        split <;> omega
      _ < 257 := by simp
  | inr i =>
    have ha : edgeBit f i ≤ 1 := by unfold edgeBit bitVal; split <;> omega
    have hb : extra f (revEdge i) ≤ 1 := by unfold extra; split <;> omega
    change edgeBit f i + extra f (revEdge i) < 257
    omega

lemma weight_sum (f : Layout) : (∑ p, tileW p (f p)) =
    ∑ j, coef f j * (257 : ℕ) ^ (slotEqv j).val := by
  have hInventory : (∑ p : Cell 16, 257 ^ (f p).val) =
      ∑ t : Fin 256, (∑ p : Cell 16, if f p = t then 1 else 0) * 257^t.val := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Fintype.sum_eq_single (f p)]
    · simp only [if_true, one_mul]
    · intro t ht
      rw [if_neg (Ne.symm ht), zero_mul]
  have hExtra : (∑ i : Edge, extra f i * placeW (revEdge i)) =
      ∑ i : Edge, extra f (revEdge i) * placeW i := by
    refine Fintype.sum_equiv (revEdge_inv.toPerm revEdge) _ _ ?_
    intro i
    change extra f i * placeW (revEdge i) = extra f (revEdge (revEdge i)) * placeW (revEdge i)
    rw [revEdge_inv]
  simp_rw [tileW_split, Finset.sum_add_distrib]
  rw [← Fintype.sum_prod_type (fun i : Edge => edgeBit f i * placeW i),
      ← Fintype.sum_prod_type (fun i : Edge => extra f i * placeW (revEdge i)), Fintype.sum_sum_type]
  simp only [coef, slot_left, slot_right, add_mul, Finset.sum_add_distrib]
  change _ = (∑ t : Fin 256, (∑ p : Cell 16, if f p = t then 1 else 0) * 257^t.val) +
    ((∑ i : Edge, edgeBit f i * placeW i) + ∑ i : Edge, extra f (revEdge i) * placeW i)
  rw [hInventory, hExtra]

def targetW : ℕ := ∑ j : Fin 2304, 257 ^ j.val
def totalW (f : Layout) : ℕ := ∑ p, tileW p (f p)

lemma target_iff (f : Layout) : totalW f = targetW ↔ ∀ j, coef f j = 1 := by
  let a : Fin 2304 → Fin 257 := fun j => ⟨coef f (slotEqv.symm j), digit_limit f _⟩
  let b : Fin 2304 → Fin 257 := fun _ => 1
  have ha : totalW f = (finFunctionFinEquiv a).val := by
    rw [totalW, weight_sum, finFunctionFinEquiv_apply, ← slotEqv.sum_comp]
    simp [a]
  have hb : targetW = (finFunctionFinEquiv b).val := by
    rw [finFunctionFinEquiv_apply]
    simp only [targetW, b, Fin.val_one, one_mul]
  rw [ha,hb, ← Fin.ext_iff, finFunctionFinEquiv.injective.eq_iff]
  constructor
  · intro h j
    have h' := congrArg Fin.val (congrFun h (slotEqv j))
    simpa [a,b] using h'
  · intro h
    funext j
    exact Fin.ext (h (slotEqv.symm j))

lemma sum_indicator_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ a : α, if P a then 1 else 0) = Fintype.card {a // P a} := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

lemma inventory_iff {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    (∀ t, (∑ p : α, if f p = t then 1 else 0) = 1) ↔ Function.Bijective f := by
  simp_rw [sum_indicator_card, Fintype.card_eq_one_iff]
  constructor
  · intro h
    constructor
    · intro a b hab
      obtain ⟨c,hc⟩ := h (f b)
      exact congrArg Subtype.val ((hc ⟨a,hab⟩).trans (hc ⟨b,rfl⟩).symm)
    · intro t
      obtain ⟨c,_⟩ := h t
      exact ⟨c.val,c.property⟩
  · intro h t
    obtain ⟨c,rfl⟩ := h.2 t
    exact ⟨⟨c,rfl⟩, fun a => Subtype.ext (h.1 a.property)⟩

def bits8 (f : Layout) (p : Cell 16) (d : Fin 8) : Bool := (f p).val.testBit d.val

lemma coef_edge_match (f : Layout) (i : Edge) : coef f (.inr i) = 1 ↔
    bits8 f i.1 i.2 = ((across i).map (fun j => bits8 f j.1 j.2)).getD false := by
  change edgeBit f i + extra f (revEdge i) = 1 ↔ _
  have hbit (i : Edge) : edgeBit f i = if bits8 f i.1 i.2 then 1 else 0 := rfl
  cases hi : across i with
  | none =>
    cases h : bits8 f i.1 i.2 <;> simp [revEdge, extra, hi, hbit, h]
  | some j =>
    have hj := across_symm hi
    cases ha : bits8 f i.1 i.2 <;> cases hb : bits8 f j.1 j.2 <;>
      simp [revEdge, extra, hi, hj, hbit, ha, hb]

lemma target_solution (f : Layout) : totalW f = targetW ↔ IsSolution (bits8 f) := by
  rw [target_iff, Sum.forall, IsSolution]
  apply and_congr
  · change (∀ t, (∑ p : Cell 16, if f p = t then 1 else 0) = 1) ↔ Function.Bijective (bits8 f)
    rw [inventory_iff]
    change Function.Bijective f ↔ Function.Bijective ((fun (t : Fin 256) (d : Fin 8) => t.val.testBit d.val) ∘ f)
    exact ⟨fun h => (tileBits_bij 8).comp h, fun h => h.of_comp_left (tileBits_bij 8).injective⟩
  · simp only [coef_edge_match, ← local_match, Prod.forall]

lemma extraction {α : Type*} [Fintype α] (x : α → ℕ) (B t : ℕ)
    (hb : 0 < B) (hc : Fintype.card α < B) :
    ((∑ a : α, B ^ x a) / B ^ t) % B = (∑ a : α, if x a = t then 1 else 0) := by
  let L := ∑ a : α, if x a < t then B ^ x a else 0
  let C := ∑ a : α, if x a = t then 1 else 0
  let H := ∑ a : α, if t < x a then B ^ (x a - (t+1)) else 0
  have hL : L < B^t := by
    cases t with
    | zero => simp [L]
    | succ t =>
      calc
        L ≤ ∑ _ : α, B^t := by
          apply Finset.sum_le_sum
          intro a _
          split_ifs with h
          · exact Nat.pow_le_pow_right hb (by omega)
          · exact Nat.zero_le _
        _ = Fintype.card α * B^t := by simp
        _ < B^(t+1) := by
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_right hc (pow_pos hb _)
  have hC : C < B := by
    refine lt_of_le_of_lt ?_ hc
    calc
      C ≤ ∑ _ : α, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro a _
        split <;> omega
      _ = Fintype.card α := by simp
  have he : (∑ a : α, B ^ x a) = L + B^t * C + B^(t+1) * H := by
    dsimp only [L,C,H]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rcases lt_trichotomy (x a) t with h|h|h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_ge h.le, ← pow_add,
        Nat.add_sub_of_le (show t+1 ≤ x a by omega)]
  rw [he, pow_succ, mul_assoc, add_assoc, ← Nat.mul_add, Nat.add_mul_div_left _ _ (pow_pos hb _), Nat.div_eq_of_lt hL]
  simpa only [zero_add, Nat.add_mul_mod_self_left] using Nat.mod_eq_of_lt hC

lemma diagonal_count : solutionCount 16 8 = diagonalCountValue := by
  classical
  let B : ℕ := 2^2049
  have hb : 0 < B := pow_pos (by omega) _
  have hc : Fintype.card Layout < B := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    change 256^(16*16) < 2^2049
    decide +kernel
  change solutionCount 16 8 = ((∏ p : Cell 16, ∑ t : Fin 256, B^tileW p t) / B^targetW) % B
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  change _ = ((∑ f : Layout, B^totalW f) / B^targetW) % B
  rw [extraction totalW B targetW hb hc, sum_indicator_card]
  unfold solutionCount
  apply Fintype.card_congr
  symm
  let e : Fin 256 ≃ (Fin 8 → Bool) := Equiv.ofBijective _ (tileBits_bij 8)
  exact (Equiv.arrowCongr (Equiv.refl (Cell 16)) e).subtypeEquiv (fun f => target_solution f)

end OMA.S_mo_159600

theorem OMA.solution : type_of% @OMA.S_mo_159600.main := by
  exact ⟨OMA.S_mo_159600.small_count, OMA.S_mo_159600.diagonal_count⟩
