import OMAStatements.S_mo_162852

namespace OMA.S_mo_162852

abbrev DRel {n : ℕ} (a b : Configuration n) := b ∈ dropOptions a
abbrev Run {n : ℕ} := Relation.ReflTransGen (Step (n := n))
abbrev DStar {n : ℕ} := Relation.ReflTransGen (DRel (n := n))

theorem dCases {n : ℕ} {a b : Configuration n} (h : DRel a b) :
    ∃ c hd l r, a = (c::hd,l,r) ∧ (b = (hd,l++[c],r) ∨ b = (hd,l,r++[c])) := by
  rcases a with ⟨_ | ⟨c,hand⟩, l, r⟩
  · simp [DRel, dropOptions] at h
  · exact ⟨c,hand,l,r,rfl, by simpa [DRel, dropOptions] using h⟩

theorem dlen {n : ℕ} {a b : Configuration n} (h : DRel a b) : b.1.length + 1 = a.1.length := by
  obtain ⟨c,hd,l,r,rfl,rfl | rfl⟩ := dCases h <;> rfl

theorem dmono {n : ℕ} {a b : Configuration n} (h : DStar a b) : b.1.length ≤ a.1.length := by
  induction h with
  | refl => rfl
  | tail _ hd ih => have := dlen hd; omega

theorem closSound {n d : ℕ} {S : Finset (Configuration n)} {b : Configuration n}
    (hb : b ∈ dropClosure d S) : ∃ a ∈ S, DStar a b := by
  induction d generalizing b with
  | zero => exact ⟨b,hb,.refl⟩
  | succ d ih =>
    simp only [dropClosure, Finset.mem_union, Finset.mem_biUnion] at hb
    obtain h | ⟨c,h,hcb⟩ := hb
    · exact ih h
    · obtain ⟨a,ha,hac⟩ := ih h
      exact ⟨a,ha,hac.tail hcb⟩

theorem closBase {n d : ℕ} {S : Finset (Configuration n)} : S ⊆ dropClosure d S := by
  induction d with
  | zero => exact fun _ h => h
  | succ d ih => exact fun _ h => Finset.mem_union_left _ (ih h)

theorem closComplete {n d : ℕ} {S : Finset (Configuration n)} {a b : Configuration n}
    (h : DStar a b) (ha : a ∈ S) (hd : a.1.length ≤ b.1.length + d) :
    b ∈ dropClosure d S := by
  induction h generalizing d with
  | refl => exact closBase ha
  | @tail c b h hcb ih =>
    have hh := dlen hcb
    have hm := dmono h
    cases d with
    | zero => omega
    | succ d =>
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,ih (by omega),hcb⟩)

theorem dropLift {n k : ℕ} {a b : Configuration n} (h : DStar a b) : Run (a,k) (b,k) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (Or.inl ⟨hs,rfl⟩)

theorem rowSound {n k : ℕ} {b : Configuration n} (hb : b ∈ pickupRows n k) :
    ∃ j ≤ k, Run (initial n,0) (b,j) := by
  induction k generalizing b with
  | zero =>
    obtain ⟨a,ha,h⟩ := closSound hb
    have : a = initial n := Finset.mem_singleton.mp ha
    subst a
    exact ⟨0,le_rfl,dropLift h⟩
  | succ k ih =>
    obtain ⟨a,ha,h⟩ := closSound hb
    simp only [Finset.mem_union, Finset.mem_biUnion] at ha
    obtain ha | ⟨c,hc,hca⟩ := ha
    · obtain ⟨j,hj,hr⟩ := ih ha
      exact ⟨j,by omega, hr.trans (dropLift h)⟩
    · obtain ⟨j,hj,hr⟩ := ih hc
      exact ⟨j+1,by omega, (hr.tail (Or.inr ⟨hca,rfl⟩)).trans (dropLift h)⟩

def mass {n : ℕ} (a : Configuration n) := a.1.length + a.2.1.length + a.2.2.length

theorem massStep {n : ℕ} {a b : Configuration n × ℕ} (h : Step a b) : mass b.1 = mass a.1 := by
  rcases a with ⟨⟨hand,l,r⟩,k⟩
  rcases h with ⟨h,_⟩ | ⟨h,_⟩
  · cases hand with
    | nil => simp [dropOptions] at h
    | cons c hand =>
      simp only [dropOptions, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with hb | hb <;> rw [hb] <;> simp [mass] <;> omega
  · simp only [pickupOptions, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨i,_,hb⟩ | ⟨i,_,hb⟩
    · rw [← hb]; simp only [mass, List.length_append]
      have hh := congrArg List.length (List.take_append_drop i l)
      simp only [List.length_append] at hh
      omega
    · rw [← hb]; simp only [mass, List.length_append]
      have hh := congrArg List.length (List.take_append_drop i r)
      simp only [List.length_append] at hh
      omega

theorem runMass {n : ℕ} {a : Configuration n × ℕ} (h : Run (initial n,0) a) : mass a.1 = n := by
  induction h with
  | refl => simp [mass,initial,coins]
  | tail _ he ih => exact (massStep he).trans ih

theorem handBound {n j : ℕ} {a : Configuration n} (h : Run (initial n,0) (a,j)) : a.1.length ≤ n := by
  have hm : mass a = n := runMass h
  unfold mass at hm
  omega

theorem rowDrop {n k : ℕ} {a b : Configuration n} (ha : a ∈ pickupRows n k) (hd : DRel a b) :
    b ∈ pickupRows n k := by
  have aux : ∀ {S : Finset (Configuration n)}, pickupRows n k = dropClosure n S → b ∈ pickupRows n k := by
    intro S he
    rw [he] at ha ⊢
    obtain ⟨c,hc,hca⟩ := closSound ha
    obtain ⟨j,_,hr⟩ := rowSound (he ▸ (closBase (d := n) hc))
    have := handBound hr
    exact closComplete (hca.tail hd) hc (by omega)
  cases k <;> exact aux rfl

theorem rowMono {n k : ℕ} : pickupRows n k ⊆ pickupRows n (k+1) := by
  intro b hb
  exact closBase (Finset.mem_union_left _ hb)

theorem rowComplete {n : ℕ} {a : Configuration n × ℕ} (hr : Run (initial n,0) a) :
    a.1 ∈ pickupRows n a.2 := by
  induction hr with
  | refl => exact closBase (Finset.mem_singleton_self _)
  | @tail c b _ hs ih =>
    obtain ⟨hd,h⟩ | ⟨hp,h⟩ := hs
    · rw [h]; exact rowDrop ih hd
    · rw [h]; exact closBase (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c.1,ih,hp⟩))

theorem stepD {n k : ℕ} {a b : Configuration n} (h : DRel a b) :
    Run (a,k) (b,k) := .single (Or.inl ⟨h,rfl⟩)

theorem stepP {n k : ℕ} {a b : Configuration n} (h : b ∈ pickupOptions a) :
    Run (a,k) (b,k+1) := .single (Or.inr ⟨h,rfl⟩)

theorem dl {n : ℕ} (c : Fin n) (h l r : Stack n) : DRel (c::h,l,r) (h,l++[c],r) := by
  simp [DRel, dropOptions]

theorem dr {n : ℕ} (c : Fin n) (h l r : Stack n) : DRel (c::h,l,r) (h,l,r++[c]) := by
  simp [DRel, dropOptions]

theorem pl {n : ℕ} {h l r : Stack n} {i : ℕ} (hi : i < l.length) :
    (l.drop i ++ h, l.take i, r) ∈ pickupOptions (h,l,r) := by
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)

theorem pr {n : ℕ} {h l r : Stack n} {i : ℕ} (hi : i < r.length) :
    (r.drop i ++ h, l, r.take i) ∈ pickupOptions (h,l,r) := by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)

theorem dropLeft {n k : ℕ} (p h l r : Stack n) : Run ((p++h,l,r),k) ((h,l++p,r),k) := by
  induction p generalizing l with
  | nil => simpa using (Relation.ReflTransGen.refl : Run ((h,l,r),k) ((h,l,r),k))
  | cons c p ih =>
    simpa [List.append_assoc] using (stepD (dl c (p++h) l r)).trans (ih (l++[c]))

theorem transfer {n k : ℕ} (l r : Stack n) :
    Run (([],l,r),k) (([],[],r++l.reverse), k+l.length) := by
  induction l using List.reverseRecOn generalizing r k with
  | nil => simp; exact .refl
  | append_singleton l c ih =>
    have hp := pl (h := ([] : Stack n)) (l := l++[c]) (r := r) (i := l.length) (by simp)
    have h₁ : Run (([],l++[c],r),k) (([c],l,r),k+1) := stepP (by simpa using hp)
    have h₂ := stepD (k := k+1) (dr c [] l r)
    simpa [List.reverse_append, List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using
      h₁.trans (h₂.trans (ih (k := k+1) (r++[c])))

theorem stackBound {n : ℕ} (l : Stack n) (c : Fin n) :
    Run ((l++[c],[],[]),0) (([c]++l.reverse,[],[]),l.length+1) := by
  have h₁ : Run ((l++[c],[],[]),0) (([c],l,[]),0) := by
    simpa using dropLeft (k := 0) l [c] [] []
  have h₂ := stepD (k := 0) (dr c [] l [])
  have h₃ := transfer (k := 0) l [c]
  have h₄ : Run (([],[],[c]++l.reverse),0+l.length) (([c]++l.reverse,[],[]),0+l.length+1) :=
    stepP (by simpa using (pr (h := ([] : Stack n)) (l := []) (r := [c]++l.reverse) (i := 0) (by simp)))
  simpa using h₁.trans (h₂.trans (h₃.trans h₄))

theorem boundRun (n : ℕ) : n ∈ pickupCounts n := by
  have aux (p : Stack n) : Run ((p,[],[]),0) ((p.reverse,[],[]),p.length) := by
    induction p using List.reverseRecOn with
    | nil => exact .refl
    | append_singleton l c ih => simpa [List.reverse_append] using stackBound l c
  simpa [pickupCounts, initial, goal, coins] using aux (coins n)

theorem answerLeast (n : ℕ) : IsLeast (pickupCounts n) (reversalAnswer n) := by
  classical
  have hex : ∃ k, k ∈ pickupCounts n := ⟨n,boundRun n⟩
  let m := Nat.find hex
  have hm : m ∈ pickupCounts n := Nat.find_spec hex
  have hmin (j : ℕ) (hj : j ∈ pickupCounts n) : m ≤ j := Nat.find_min' hex hj
  have hmn := hmin n (boundRun n)
  have hmono : Monotone (pickupRows n) := monotone_nat_of_le_succ (fun _ => rowMono)
  have hx : ((Finset.range n).filter (fun k => goal n ∉ pickupRows n k)) = Finset.range m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_,hn⟩
      by_contra! h
      exact hn (hmono h (rowComplete hm))
    · intro h
      refine ⟨h.trans_le hmn, ?_⟩
      intro hz
      obtain ⟨j,hjk,hj⟩ := rowSound hz
      exact (not_le_of_gt h) ((hmin j hj).trans hjk)
  rw [reversalAnswer, hx, Finset.card_range]
  exact ⟨hm, fun _ hj => hmin _ hj⟩

abbrev C7 := Configuration 7

def asc : Stack 7 → Bool
  | a::b::l => a.val < b.val && asc (b::l)
  | _ => true

def invP (a : C7) : List C7 :=
  let (h,l,r) := a
  (List.range h.length).flatMap fun i =>
    [(h.drop (i+1),l ++ h.take (i+1),r), (h.drop (i+1),l,r ++ h.take (i+1))]

def invD : ℕ → C7 → List C7
  | 0, a => [a]
  | f+1, a@(h,l,r) => a ::
      ((match l.getLast? with | none => [] | some c => invD f (c::h,l.dropLast,r)) ++
       (match r.getLast? with | none => [] | some c => invD f (c::h,l,r.dropLast)))

def good0 (a : C7) : Bool := asc (a.2.1 ++ a.1) && asc (a.2.2 ++ a.1)

def sD : ℕ → C7 → Bool
  | 0, a => good0 a || (invP a).any good0
  | f+1, a@(h,l,r) => (asc h) && (good0 a || (invP a).any good0 ||
      (match l.getLast? with | none => false | some c => sD f (c::h,l.dropLast,r)) ||
      (match r.getLast? with | none => false | some c => sD f (c::h,l,r.dropLast)))

def good1 (a : C7) : Bool := asc a.1 && (asc a.2.1 || asc a.2.2) && sD 7 a

def atMost : ℕ → C7 → Bool
  | 0, a => good1 a
  | f+1, a => good1 a || (invD 7 a).any (fun b => (invP b).any (atMost f))

theorem invDComplete {a b : C7} {f : ℕ} (h : DStar a b) (hf : a.1.length ≤ b.1.length + f) :
    a ∈ invD f b := by
  induction h generalizing f with
  | refl => rcases a with ⟨hd,l,r⟩; cases f <;> simp [invD]
  | @tail c b hac hcb ih =>
    have hm := dmono hac
    have hl := dlen hcb
    cases f with
    | zero => omega
    | succ f =>
      have hi := ih (f := f) (by omega)
      obtain ⟨x,hd,l,r,rfl,rfl | rfl⟩ := dCases hcb
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (by simpa [List.getLast?_concat] using hi))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa [List.getLast?_concat] using hi))

theorem invPComplete {a b : C7} (h : b ∈ pickupOptions a) : a ∈ invP b := by
  rcases a with ⟨hd,l,r⟩
  simp only [pickupOptions, Finset.mem_union, Finset.mem_image, Finset.mem_range] at h
  obtain ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ := h
  · have hp : 0 < (l.drop i).length := by simp [List.length_drop, hi]
    have he : (l.drop i).length - 1 + 1 = (l.drop i).length := by omega
    apply List.mem_flatMap.mpr
    refine ⟨(l.drop i).length - 1, ?_, ?_⟩
    · simp only [List.mem_range, List.length_append]; omega
    · rw [he, List.drop_left, List.take_left, List.take_append_drop]
      simp
  · have hp : 0 < (r.drop i).length := by simp [List.length_drop, hi]
    have he : (r.drop i).length - 1 + 1 = (r.drop i).length := by omega
    apply List.mem_flatMap.mpr
    refine ⟨(r.drop i).length - 1, ?_, ?_⟩
    · simp only [List.mem_range, List.length_append]; omega
    · rw [he, List.drop_left, List.take_left, List.take_append_drop]
      simp

abbrev Ordered (l : Stack 7) := l.Pairwise (fun a b => a.val < b.val)

theorem ascIff (l : Stack 7) : asc l = true ↔ Ordered l := by
  induction l with
  | nil => simp [asc, Ordered]
  | cons a l ih =>
    cases l with
    | nil => simp [asc, Ordered]
    | cons b l =>
      rw [asc, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hab,hb⟩
        apply List.Pairwise.cons _ hb
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hab
        · exact hab.trans ((List.pairwise_cons.mp hb).1 y hy)
      · intro h
        obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
        exact ⟨ha b (by simp), hb⟩

abbrev ordL (a : C7) := Ordered (a.2.1 ++ a.1)
abbrev ordR (a : C7) := Ordered (a.2.2 ++ a.1)
abbrev keep (a : C7) := ordL a ∨ ordR a

theorem omitOrd (l h : Stack 7) (c : Fin 7) (ho : Ordered (l ++ c::h)) : Ordered (l ++ h) :=
  ho.sublist ((List.Sublist.cons c (List.Sublist.refl h)).append_left l)

theorem ordDropL {a b : C7} (hd : DRel a b) (ho : ordL a) : ordL b := by
  obtain ⟨c,h,l,r,rfl,rfl | rfl⟩ := dCases hd
  · simpa [ordL, List.append_assoc] using ho
  · exact omitOrd l h c ho

theorem ordDropR {a b : C7} (hd : DRel a b) (ho : ordR a) : ordR b := by
  obtain ⟨c,h,l,r,rfl,rfl | rfl⟩ := dCases hd
  · exact omitOrd r h c ho
  · simpa [ordR, List.append_assoc] using ho

theorem ordDropStar {a b : C7} (hd : DStar a b) (ho : keep a) : keep b := by
  induction hd with
  | refl => exact ho
  | tail _ hs ih => exact ih.elim (fun hl => Or.inl (ordDropL hs hl)) (fun hr => Or.inr (ordDropR hs hr))

theorem keepHand {a : C7} (h : keep a) : asc a.1 = true := by
  apply (ascIff _).2
  exact h.elim (fun hl => (List.pairwise_append.mp hl).2.1) (fun hr => (List.pairwise_append.mp hr).2.1)

theorem keepTable {a : C7} (h : keep a) : (asc a.2.1 || asc a.2.2) = true := by
  rcases h with hl | hr
  · have hh := (ascIff _).2 (List.pairwise_append.mp hl).1
    rw [hh, Bool.true_or]
  · have hh := (ascIff _).2 (List.pairwise_append.mp hr).1
    rw [hh, Bool.or_true]

theorem good0Drop {a : C7} (hd : DStar (initial 7) a) : good0 a = true := by
  have hc : Ordered (coins 7) := List.pairwise_ofFn.mpr (by intro i j hh; exact hh)
  unfold good0
  rw [Bool.and_eq_true]
  induction hd with
  | refl => exact ⟨(ascIff _).2 hc, (ascIff _).2 hc⟩
  | tail _ hs ih => exact ⟨(ascIff _).2 (ordDropL hs ((ascIff _).1 ih.1)),
      (ascIff _).2 (ordDropR hs ((ascIff _).1 ih.2))⟩

theorem keepZero {a : C7} (ha : good0 a = true) : keep a := by
  rw [good0, Bool.and_eq_true] at ha
  exact Or.inl ((ascIff _).1 ha.1)

theorem keepPick {a b : C7} (ha : good0 a = true) (hp : b ∈ pickupOptions a) : keep b := by
  rcases a with ⟨h,l,r⟩
  rw [good0, Bool.and_eq_true] at ha
  obtain ⟨hl,hr⟩ := ha
  simp only [pickupOptions, Finset.mem_union, Finset.mem_image] at hp
  obtain ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ := hp
  · left
    simpa only [ordL, ← List.append_assoc, List.take_append_drop] using (ascIff _).1 hl
  · right
    simpa only [ordR, ← List.append_assoc, List.take_append_drop] using (ascIff _).1 hr

theorem sDComplete {a b : C7} {f : ℕ} (hd : DStar a b) (hf : a.1.length ≤ b.1.length + f)
    (ha : keep a) (hs : (good0 a || (invP a).any good0) = true) : sD f b = true := by
  induction hd generalizing f with
  | refl =>
    have hh := keepHand ha
    rcases a with ⟨h,l,r⟩
    cases f with
    | zero => exact hs
    | succ f => simpa only [sD, hs, Bool.true_or, Bool.and_true] using hh
  | @tail c b hac hcb ih =>
    have hm := dmono hac
    have hl := dlen hcb
    have hh := keepHand (ordDropStar (hac.tail hcb) ha)
    cases f with
    | zero => omega
    | succ f =>
      have hi := ih (f := f) (by omega)
      obtain ⟨x,h,l,r,rfl,rfl | rfl⟩ := dCases hcb
      · simpa only [sD, List.getLast?_concat, List.dropLast_concat, hi, Bool.or_true, Bool.true_or, Bool.and_true] using hh
      · simpa only [sD, List.getLast?_concat, List.dropLast_concat, hi, Bool.or_true, Bool.and_true] using hh

theorem lastSplit {n : ℕ} {x : Configuration n × ℕ} (hr : Run (initial n,0) x) :
    (x.2 = 0 ∧ DStar (initial n) x.1) ∨
    ∃ (a b : Configuration n) (j : ℕ), Run (initial n,0) (a,j) ∧
      b ∈ pickupOptions a ∧ x.2 = j+1 ∧ DStar b x.1 := by
  induction hr with
  | refl => exact Or.inl ⟨rfl,.refl⟩
  | @tail y z hy hs ih =>
    obtain ⟨hd,hz⟩ | ⟨hp,hz⟩ := hs
    · obtain ⟨hk,hd'⟩ | ⟨a,b,k,ha,hp,hk,hd'⟩ := ih
      · exact Or.inl ⟨hz.trans hk, hd'.tail hd⟩
      · exact Or.inr ⟨a,b,k,ha,hp,hz.trans hk,hd'.tail hd⟩
    · exact Or.inr ⟨y.1,z.1,y.2,hy,hp,hz,.refl⟩

theorem zeroGood {a : C7} (h : Run (initial 7,0) (a,0)) : good0 a = true := by
  obtain ⟨_,hd⟩ | ⟨c,b,j,_,_,hj,_⟩ := lastSplit h
  · exact good0Drop hd
  · change 0 = j+1 at hj
    omega

theorem good1OfTail {a b : C7} (hd : DStar a b) (hlen : a.1.length ≤ 7) (ha : keep a)
    (ht : (good0 a || (invP a).any good0) = true) : good1 b = true := by
  have hb := ordDropStar hd ha
  have hs := sDComplete (f := 7) hd (by omega) ha ht
  unfold good1
  rw [keepHand hb, keepTable hb, hs]; rfl

theorem good1Complete {a : C7} {k : ℕ} (hr : Run (initial 7,0) (a,k)) (hk : k ≤ 1) : good1 a = true := by
  obtain ⟨_,hd⟩ | ⟨c,b,j,hc,hp,hj,hd⟩ := lastSplit hr
  · have hh := good0Drop hd
    exact good1OfTail .refl (handBound hr) (keepZero hh) (by rw [hh, Bool.true_or])
  · change k = j+1 at hj
    have hj0 : j = 0 := by omega
    subst j
    have h0 := zeroGood hc
    apply good1OfTail hd (handBound (hc.tail (Or.inr ⟨hp,rfl⟩))) (keepPick h0 hp)
    have hv : (invP b).any good0 = true := List.any_eq_true.mpr ⟨c,invPComplete hp,h0⟩
    rw [hv, Bool.or_true]

theorem atMostComplete {a : C7} {k f : ℕ} (hr : Run (initial 7,0) (a,k)) (hk : k ≤ f+1) :
    atMost f a = true := by
  induction f generalizing a k with
  | zero => exact good1Complete hr hk
  | succ f ih =>
    by_cases h : k ≤ 1
    · rw [atMost, good1Complete hr h, Bool.true_or]
    obtain ⟨hh,_⟩ | ⟨c,b,j,hc,hp,hj,hd⟩ := lastSplit hr
    · change k = 0 at hh
      omega
    · change k = j+1 at hj
      have hl := handBound (hc.tail (Or.inr ⟨hp,rfl⟩))
      have hb := invDComplete (f := 7) hd (by omega)
      have hv : (invD 7 a).any (fun b => (invP b).any (atMost f)) = true :=
        List.any_eq_true.mpr ⟨b,hb,List.any_eq_true.mpr ⟨c,invPComplete hp,ih hc (by omega)⟩⟩
      rw [atMost, hv, Bool.or_true]

def side (j : ℕ) (left : Bool) : C7 :=
  let h := (coins 7).reverse
  if left then (h.drop j,h.take j,[]) else (h.drop j,[],h.take j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem computed1 : atMost 2 (side 1 true) = false ∧ atMost 2 (side 1 false) = false := by
  constructor <;> exact rfl
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem computed2 : atMost 2 (side 2 true) = false ∧ atMost 2 (side 2 false) = false := by
  constructor <;> exact rfl
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem computed3 : atMost 2 (side 3 true) = false ∧ atMost 2 (side 3 false) = false := by
  constructor <;> exact rfl
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem computed4 : atMost 2 (side 4 true) = false ∧ atMost 2 (side 4 false) = false := by
  constructor <;> exact rfl
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem computed5 : atMost 2 (side 5 true) = false ∧ atMost 2 (side 5 false) = false := by
  constructor <;> exact rfl
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem computed6 : atMost 2 (side 6 true) = false ∧ atMost 2 (side 6 false) = false := by
  constructor <;> exact rfl
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem computed7 : atMost 2 (side 7 true) = false ∧ atMost 2 (side 7 false) = false := by
  constructor <;> exact rfl

theorem computed (j : ℕ) (hj : j < 7) (s : Bool) : atMost 2 (side (j+1) s) = false := by
  interval_cases j <;> cases s
  · exact computed1.2
  · exact computed1.1
  · exact computed2.2
  · exact computed2.1
  · exact computed3.2
  · exact computed3.1
  · exact computed4.2
  · exact computed4.1
  · exact computed5.2
  · exact computed5.1
  · exact computed6.2
  · exact computed6.1
  · exact computed7.2
  · exact computed7.1

theorem noFour {k : ℕ} (hr : k ∈ pickupCounts 7) (hk : k ≤ 4) : False := by
  change Run (initial 7,0) (goal 7,k) at hr
  obtain ⟨_,hd⟩ | ⟨c,b,j,hc,hp,hj,hd⟩ := lastSplit hr
  · have h := good0Drop hd
    have hf : good0 (goal 7) = false := rfl
    rw [hf] at h
    contradiction
  · change k = j+1 at hj
    have hl := handBound (hc.tail (Or.inr ⟨hp,rfl⟩))
    have hb := invDComplete (f := 7) hd (by omega)
    have he : b = goal 7 := List.mem_singleton.mp (show b ∈ [goal 7] from hb)
    subst b
    have hh := atMostComplete (f := 2) hc (by omega)
    have hp' := invPComplete hp
    change c ∈ (List.range (coins 7).reverse.length).flatMap
      (fun i => [side (i+1) true, side (i+1) false]) at hp'
    obtain ⟨i,hi,hc'⟩ := List.mem_flatMap.mp hp'
    have hi' : i < 7 := by simpa [coins] using List.mem_range.mp hi
    have hc'' : c = side (i+1) true ∨ c = side (i+1) false := by simpa using hc'
    rcases hc'' with rfl | rfl <;> rw [computed i hi' _] at hh <;> contradiction

inductive PlayMove where
  | dl | dr | pl | pr

def makeMove (a : C7 × ℕ) (m : PlayMove) : C7 × ℕ :=
  let ((h,l,r),k) := a
  match m with
  | .dl => match h with
    | [] => a
    | c::h => ((h,l++[c],r),k)
  | .dr => match h with
    | [] => a
    | c::h => ((h,l,r++[c]),k)
  | .pl => match l with
    | [] => a
    | c::l => (((c::l)++h,[],r),k+1)
  | .pr => match r with
    | [] => a
    | c::r => (((c::r)++h,l,[]),k+1)

theorem moveValid (a : C7 × ℕ) (m : PlayMove) : Run a (makeMove a m) := by
  rcases a with ⟨⟨h,l,r⟩,k⟩
  cases m with
  | dl => cases h with
    | nil => exact .refl
    | cons c h => exact .single (Or.inl ⟨by simp [makeMove,dropOptions],rfl⟩)
  | dr => cases h with
    | nil => exact .refl
    | cons c h => exact .single (Or.inl ⟨by simp [makeMove,dropOptions],rfl⟩)
  | pl => cases l with
    | nil => exact .refl
    | cons c l =>
      apply Relation.ReflTransGen.single
      refine Or.inr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,?_,rfl⟩),rfl⟩
      simp
  | pr => cases r with
    | nil => exact .refl
    | cons c r =>
      apply Relation.ReflTransGen.single
      refine Or.inr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0,?_,rfl⟩),rfl⟩
      simp

theorem playValid (a : C7 × ℕ) (ms : List PlayMove) : Run a (ms.foldl makeMove a) := by
  induction ms generalizing a with
  | nil => exact .refl
  | cons m ms ih => exact (moveValid a m).trans (ih (makeMove a m))

theorem fiveRun : 5 ∈ pickupCounts 7 := by
  exact playValid (initial 7,0)
    [.dr,.dl,.dr,.dl,.dr,.dr,.dl,.pr,
     .dl,.dr,.dr,.dl,.pl,
     .dr,.dr,.dl,.dr,.dl,.pr,
     .dr,.dl,.dr,.dl,.dr,.pr,
     .dl,.dl,.dl,.pl]

end OMA.S_mo_162852

open OMA.S_mo_162852
theorem OMA.solution : type_of% @OMA.S_mo_162852.main := by
  refine ⟨answerLeast, le_antisymm ((answerLeast 7).2 fiveRun) ?_⟩
  by_contra! h
  exact noFour (answerLeast 7).1 (by omega)
