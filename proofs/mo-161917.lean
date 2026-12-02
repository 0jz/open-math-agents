import OMAStatements.S_mo_161917

namespace OMA.S_mo_161917
open Finset

def Step {α : Type*} (x y : α → Bool) (e : α) : Prop := ∀ k, (x k ≠ y k) ↔ k = e

def AxisOK {n d : ℕ} (c : ℕ) (g : Fin n → Fin d → Bool) : Prop :=
  Function.Injective g ∧ ∀ i j, Nat.dist i.val j.val ≤ c → hammingDist (g i) (g j) = Nat.dist i.val j.val

lemma step_iff {α : Type*} [Fintype α] [DecidableEq α] {x y : α → Bool} :
    hammingDist x y = 1 ↔ ∃ e, Step x y e := by
  classical
  unfold hammingDist
  simp only [Finset.card_eq_one]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun k => ?_⟩
    have hk := Finset.ext_iff.mp he k
    simpa using hk
  · rintro ⟨e, he⟩
    exact ⟨e, by ext k; simpa using he k⟩

lemma step_same {α : Type*} {a b c : α → Bool} {x y : α}
    (hx : Step a b x) (hy : Step a c y) (h : x = y) : b = c := by
  subst y
  funext k
  have h := (hx k).trans (hy k).symm
  cases ha : a k <;> cases hb : b k <;> cases hc : c k <;> simp_all

lemma square_steps {α : Type*} {a b c d : α → Bool} {x y z w : α}
    (hx : Step a b x) (hy : Step a c y) (hz : Step b d z) (hw : Step c d w)
    (hbc : b ≠ c) (had : a ≠ d) : x = w ∧ y = z ∧ x ≠ y := by
  have hs : x ≠ y := fun h => hbc (step_same hx hy h)
  have hzx : x ≠ z := fun h => had (step_same (fun k => ne_comm.trans (hx k)) hz h)
  have hwy : y ≠ w := fun h => had (step_same (fun k => ne_comm.trans (hy k)) hw h)
  refine ⟨?_, ?_, hs⟩
  · have h1 := (hx x).mpr rfl
    have h2 : a x = c x := not_not.mp fun H => hs ((hy x).mp H)
    have h3 : b x = d x := not_not.mp fun H => hzx ((hz x).mp H)
    exact (hw x).mp (by rwa [← h2, ← h3])
  · have h1 := (hy y).mpr rfl
    have h2 : a y = b y := not_not.mp fun H => hs ((hx y).mp H).symm
    have h3 : c y = d y := not_not.mp fun H => hwy ((hw y).mp H)
    exact (hz y).mp (by rwa [← h2, ← h3])

lemma project_dist {d : ℕ} (s : Finset (Fin d)) {x y : Fin d → Bool}
    (h : ∀ k, x k ≠ y k → k ∈ s) :
    hammingDist (fun i => x ((s.equivFin.symm i).val)) (fun i => y ((s.equivFin.symm i).val)) =
      hammingDist x y := by
  classical
  unfold hammingDist
  apply Finset.card_bij (fun i _ => (s.equivFin.symm i).val)
  · intro i hi
    simpa using hi
  · intro i hi j hj he
    exact s.equivFin.symm.injective (Subtype.ext he)
  · intro k hk
    have hxy : x k ≠ y k := by simpa using hk
    refine ⟨s.equivFin ⟨k, h k hxy⟩, ?_, by simp⟩
    simpa using hxy

lemma project_axis {n d c : ℕ} (g : ℕ → Fin d → Bool) (s : Finset (Fin d))
    (ha : AxisOK c (fun i : Fin n => g i.val))
    (he : ∀ i, i + 1 < n → ∃ k ∈ s, Step (g i) (g (i + 1)) k) :
    ∃ f : Fin n → Fin s.card → Bool, AxisOK c f := by
  classical
  have hbase (k : Fin d) (hk : k ∉ s) : ∀ i, i < n → g i k = g 0 k := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      obtain ⟨e, es, ee⟩ := he i hi
      by_contra hn
      have hh : g i k ≠ g (i + 1) k := by rw [ih (by omega)]; exact Ne.symm hn
      exact hk ((ee k).mp hh ▸ es)
  have hmem (i j : Fin n) (k : Fin d) (h : g i.val k ≠ g j.val k) : k ∈ s := by
    by_contra hk
    exact h ((hbase k hk _ i.isLt).trans (hbase k hk _ j.isLt).symm)
  refine ⟨fun i k => g i.val (s.equivFin.symm k).val, ?_, ?_⟩
  · intro i j hij
    apply ha.1
    apply hammingDist_eq_zero.mp
    change hammingDist (g i.val) (g j.val) = 0
    rw [← project_dist s (hmem i j)]
    exact hammingDist_eq_zero.mpr hij
  · intro i j hij
    change hammingDist (fun k => g i.val (s.equivFin.symm k).val) (fun k => g j.val (s.equivFin.symm k).val) = _
    rw [project_dist s (hmem i j)]
    exact ha.2 i j hij

lemma grid_split {n m d c : ℕ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    {f : Fin n × Fin m → Fin d → Bool} (hf : ValidLabeling (c : ℤ) f) :
    ∃ d₁ d₂, d₁ + d₂ ≤ d ∧
      (∃ g : Fin n → Fin d₁ → Bool, AxisOK c g) ∧
      (∃ g : Fin m → Fin d₂ → Bool, AxisOK c g) := by
  classical
  let g (i j : ℕ) := if hi : i < n then if hj : j < m then f (⟨i, hi⟩, ⟨j, hj⟩) else fun _ => false else fun _ => false
  have geq (i j : ℕ) (hi : i < n) (hj : j < m) : g i j = f (⟨i, hi⟩, ⟨j, hj⟩) := by simp [g, hi, hj]
  have gx (i j : ℕ) (hi : i + 1 < n) (hj : j < m) : ∃ x, Step (g i j) (g (i+1) j) x := by
    apply step_iff.mp
    rw [geq _ _ (by omega) hj, geq _ _ hi hj]
    have hd : i.dist (i+1) = 1 := by simp [Nat.dist_eq_sub_of_le]
    simpa [hd] using (hf.2 (⟨i, by omega⟩, ⟨j,hj⟩) (⟨i+1,hi⟩,⟨j,hj⟩) (by simpa [hd] using (show 1 ≤ c by omega)))
  have gy (i j : ℕ) (hi : i < n) (hj : j + 1 < m) : ∃ y, Step (g i j) (g i (j+1)) y := by
    apply step_iff.mp
    rw [geq _ _ hi (by omega), geq _ _ hi hj]
    have hd : j.dist (j+1) = 1 := by simp [Nat.dist_eq_sub_of_le]
    simpa [hd] using (hf.2 (⟨i,hi⟩, ⟨j,by omega⟩) (⟨i,hi⟩,⟨j+1,hj⟩) (by simpa [hd] using (show 1 ≤ c by omega)))
  choose x hx using gx
  choose y hy using gy
  have sq (i j : ℕ) (hi : i+1 < n) (hj : j+1 < m) :
      x i j hi (by omega) = x i (j+1) hi hj ∧ y i j (by omega) hj = y (i+1) j hi hj ∧
      x i j hi (by omega) ≠ y i j (by omega) hj := by
    refine square_steps (hx i j hi (by omega)) (hy i j (by omega) hj) (hy (i+1) j hi hj)
      (hx i (j+1) hi hj) ?_ ?_
    · rw [geq _ _ hi (by omega), geq _ _ (by omega) hj]
      intro he
      have h := congrArg (fun p : Fin n × Fin m => p.1.val) (hf.1 he)
      dsimp at h
      omega
    · rw [geq _ _ (by omega) (by omega), geq _ _ hi hj]
      intro he
      have h := congrArg (fun p : Fin n × Fin m => p.1.val) (hf.1 he)
      dsimp at h
      omega
  have tx (i : ℕ) (hi : i+1 < n) : ∀ j (hj : j < m), x i j hi hj = x i 0 hi hm := by
    intro j
    induction j with
    | zero => intros; rfl
    | succ j ih => intro hj; exact (sq i j hi hj).1.symm.trans (ih (by omega))
  have ty (j : ℕ) (hj : j+1 < m) : ∀ i (hi : i < n), y i j hi hj = y 0 j hn hj := by
    intro i
    induction i with
    | zero => intros; rfl
    | succ i ih => intro hi; exact (sq i j hi hj).2.1.symm.trans (ih (by omega))
  let bx (i : Fin (n-1)) := x i.val 0 (by have := i.isLt; omega) hm
  let byy (j : Fin (m-1)) := y 0 j.val hn (by have := j.isLt; omega)
  let s := Finset.univ.image bx
  let t := Finset.univ.image byy
  have hst : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    have hi' : i.val + 1 < n := by have := i.isLt; omega
    have hj' : j.val + 1 < m := by have := j.isLt; omega
    apply (sq i.val j.val hi' hj').2.2
    exact (tx _ hi' _ (by omega)).trans (hi.trans (hj.symm.trans (ty _ hj' _ (by omega)).symm))
  refine ⟨s.card, t.card, ?_, project_axis (fun i => g i 0) s ?_ ?_, project_axis (g 0) t ?_ ?_⟩
  · rw [← Finset.card_disjUnion _ _ hst]
    simpa using Finset.card_le_univ (s.disjUnion t hst)
  · refine ⟨?_, ?_⟩
    · intro i j hij
      change g i.val 0 = g j.val 0 at hij
      rw [geq _ _ i.isLt hm, geq _ _ j.isLt hm] at hij
      exact congrArg Prod.fst (hf.1 hij)
    · intro i j hij
      change hammingDist (g i.val 0) (g j.val 0) = _
      rw [geq _ _ i.isLt hm, geq _ _ j.isLt hm]
      simpa using hf.2 (i, ⟨0,hm⟩) (j,⟨0,hm⟩) (by simpa using hij)
  · intro i hi
    exact ⟨bx ⟨i, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, hx i 0 hi hm⟩
  · refine ⟨?_, ?_⟩
    · intro i j hij
      change g 0 i.val = g 0 j.val at hij
      rw [geq _ _ hn i.isLt, geq _ _ hn j.isLt] at hij
      exact congrArg Prod.snd (hf.1 hij)
    · intro i j hij
      change hammingDist (g 0 i.val) (g 0 j.val) = _
      rw [geq _ _ hn i.isLt, geq _ _ hn j.isLt]
      simpa using hf.2 (⟨0,hn⟩, i) (⟨0,hn⟩, j) (by simpa using hij)
  · intro j hj
    exact ⟨byy ⟨j, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, hy 0 j hn hj⟩

lemma interval_subset {α : Type*} [DecidableEq α] (v : ℕ → α → Bool) (e : ℕ → α)
    {i j : ℕ} (hij : i ≤ j) (hs : ∀ k ∈ Ico i j, Step (v k) (v (k+1)) (e k))
    (a : α) (ha : v i a ≠ v j a) : a ∈ (Ico i j).image e := by
  induction j, hij using Nat.le_induction with
  | base => exact (ha rfl).elim
  | succ j hj ih =>
    rw [mem_image]
    by_cases h : v i a = v j a
    · exact ⟨j, mem_Ico.mpr ⟨hj, by omega⟩, ((hs j (mem_Ico.mpr ⟨hj, by omega⟩) a).mp (h ▸ ha)).symm⟩
    · obtain ⟨k, hk, he⟩ := mem_image.mp (ih (fun k hk => hs k (by simp only [mem_Ico] at *; omega)) h)
      exact ⟨k, by simp only [mem_Ico] at *; omega, he⟩

lemma interval_eq {α : Type*} [DecidableEq α] (v : ℕ → α → Bool) (e : ℕ → α)
    {i j : ℕ} (hij : i ≤ j) (hs : ∀ k ∈ Ico i j, Step (v k) (v (k+1)) (e k))
    (he : Set.InjOn e ↑(Ico i j)) (a : α) : (v i a ≠ v j a) ↔ a ∈ (Ico i j).image e := by
  refine ⟨interval_subset v e hij hs a, ?_⟩
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hsub : Ico i j ⊆ Ico i (j+1) := fun k hk => by simp only [mem_Ico] at *; omega
    have hmem : j ∈ Ico i (j+1) := mem_Ico.mpr ⟨hj, by omega⟩
    have ih' := ih (fun k hk => hs k (hsub hk)) (fun k hk l hl => he (hsub hk) (hsub hl))
    intro ha
    obtain ⟨k, hk, hka⟩ := mem_image.mp ha
    by_cases h : k = j
    · subst k
      have hv : v i a = v j a := by
        by_contra hv
        obtain ⟨l, hl, hla⟩ := mem_image.mp (interval_subset v e hj (fun k hk => hs k (hsub hk)) a hv)
        have hlj := he (hsub hl) hmem (hla.trans hka.symm)
        simp only [mem_Ico] at hl
        omega
      rw [hv]
      exact (hs j hmem a).mpr hka.symm
    · have hk' : k ∈ Ico i j := by simp only [mem_Ico] at *; omega
      have hv : v j a = v (j+1) a := by
        by_contra hv
        exact h (he hk hmem (hka.trans ((hs j hmem a).mp hv)))
      rw [← hv]
      exact ih' (mem_image.mpr ⟨k, hk', hka⟩)

lemma interval_dist {α : Type*} [DecidableEq α] [Fintype α] (v : ℕ → α → Bool) (e : ℕ → α)
    {i j : ℕ} (hij : i ≤ j) (hs : ∀ k ∈ Ico i j, Step (v k) (v (k+1)) (e k)) :
    hammingDist (v i) (v j) = j-i ↔ Set.InjOn e ↑(Ico i j) := by
  constructor
  · intro h
    apply Finset.injOn_of_card_image_eq
    apply le_antisymm Finset.card_image_le
    rw [Nat.card_Ico, ← h]
    exact card_mono (fun a ha => interval_subset v e hij hs a (mem_filter.mp ha).2)
  · intro he
    have h : (univ.filter fun a => v i a ≠ v j a) = (Ico i j).image e := by
      ext a
      simpa using interval_eq v e hij hs he a
    rw [hammingDist, h, card_image_of_injOn he, Nat.card_Ico]

lemma clog_count {α : Type*} [Fintype α] {d : ℕ} {g : α → Fin d → Bool}
    (h : Function.Injective g) : Nat.clog 2 (Fintype.card α) ≤ d := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective g h

lemma encode_inj {d : ℕ} {x y : ℕ} (hx : x < 2^d) (hy : y < 2^d)
    (h : ∀ k : Fin d, x.testBit k.val = y.testBit k.val) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · exact h ⟨k,hk⟩
  · have hle : 2^d ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hle), Nat.testBit_lt_two_pow (hy.trans_le hle)]

lemma xor_steps {d b v w : ℕ} (hb : b < d) (h : w = v ^^^ 2^b) :
    Step (fun k : Fin d => v.testBit k.val) (fun k : Fin d => w.testBit k.val) ⟨b,hb⟩ := by
  intro k
  change (v.testBit k.val ≠ w.testBit k.val) ↔ _
  rw [h, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hh : b = k.val
  · have he : k = ⟨b,hb⟩ := Fin.ext hh.symm
    rw [show (decide (b = k.val) : Bool) = true from decide_eq_true hh]
    constructor
    · exact fun _ => he
    · intro _
      cases v.testBit k.val <;> simp
  · have he : k ≠ ⟨b,hb⟩ := fun h => hh (congrArg Fin.val h).symm
    simp [hh, he]

lemma ofBits_step {d : ℕ} {v w : Fin d → Bool} {b : Fin d} (h : Step v w b) :
    Nat.ofBits w = Nat.ofBits v ^^^ 2^b.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hk : k < d
  · rw [Nat.testBit_ofBits_lt _ _ hk, Nat.testBit_ofBits_lt _ _ hk]
    have hh := h ⟨k,hk⟩
    by_cases he : b.val = k
    · have e : (⟨k,hk⟩ : Fin d) = b := Fin.ext he.symm
      simp [e] at hh
      simp only [he, decide_true]
      cases hv : v b <;> cases hw : w b <;> simp_all
    · have hne : (⟨k,hk⟩ : Fin d) ≠ b := fun e => he (congrArg Fin.val e).symm
      simp [hne] at hh
      simp [he, hh]
  · have he : b.val ≠ k := by have := b.isLt; omega
    simp [Nat.testBit_ofBits_ge _ _ (by omega : d ≤ k), he]

structure PathSpec (d c t v : ℕ) (seen : Finset ℕ) (r : List ℕ) (p e : ℕ → ℕ) : Prop where
  start : p 0 = v
  avoid : ∀ i, 0 < i → i ≤ t → p i ∉ seen
  unique : ∀ i j, i ≤ t → j ≤ t → p i = p j → i = j
  edge : ∀ i, i < t → e i < d ∧ p (i+1) = p i ^^^ 2^(e i)
  sep : ∀ i j, i < j → j < t → j-i < c → e i ≠ e j
  recent : ∀ i, i < t → e i ∉ r.take (c-1-i)

lemma recent_shift {c i b : ℕ} (r : List ℕ) :
    (((b :: r).take (c-1)).take (c-1-i)) = (b :: r).take (c-1-i) := by
  rw [List.take_take, min_eq_left (by omega)]

lemma spec_cons {d c t v b : ℕ} {seen : Finset ℕ} {r : List ℕ} {p e : ℕ → ℕ}
    (hv : v ∈ seen) (hb : b < d) (hr : b ∉ r) (hw : v ^^^ 2^b ∉ seen)
    (hp : p 0 = v) (he : e 0 = b)
    (s : PathSpec d c t (v ^^^ 2^b) (insert (v ^^^ 2^b) seen) ((b :: r).take (c-1))
      (fun i => p (i+1)) (fun i => e (i+1))) : PathSpec d c (t+1) v seen r p e := by
  have hav (i : ℕ) (hi : i ≤ t) : p (i+1) ∉ seen := by
    cases i with
    | zero => simpa only [s.start] using hw
    | succ i => exact fun h => s.avoid (i+1) (by omega) hi (mem_insert_of_mem h)
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi ht
    cases i with
    | zero => omega
    | succ i => exact hav i (by omega)
  · intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact (hav j (by omega) (hij ▸ (hp ▸ hv))).elim
    | succ i =>
      cases j with
      | zero => exact (hav i (by omega) (hij.symm ▸ (hp ▸ hv))).elim
      | succ j => exact congrArg Nat.succ (s.unique i j (by omega) (by omega) hij)
  · intro i hi
    cases i with
    | zero => exact ⟨he.symm ▸ hb, by rw [hp, he]; exact s.start⟩
    | succ i => exact s.edge i (by omega)
  · intro i j hij hj hgap
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        have h := s.recent j (by omega)
        rw [recent_shift] at h
        have heq : c - 1 - j = (c-1-(j+1))+1 := by omega
        rw [heq, List.take_succ_cons, List.mem_cons, not_or] at h
        exact fun h' => h.1 (h'.symm.trans he)
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact s.sep i j (by omega) (by omega) (by omega)
  · intro i hi h
    cases i with
    | zero => exact hr (he ▸ List.mem_of_mem_take h)
    | succ i =>
      have h' := s.recent i (by omega)
      rw [recent_shift] at h'
      by_cases hh : c-1-(i+1) = 0
      · simp [hh] at h
      · have heq : c - 1 - i = (c - 1 - (i+1)) + 1 := by omega
        rw [heq, List.take_succ_cons] at h'
        exact h' (List.mem_cons_of_mem _ h)

lemma spec_tail {d c t v : ℕ} {seen : Finset ℕ} {r : List ℕ} {p e : ℕ → ℕ}
    (s : PathSpec d c (t+1) v seen r p e) :
    PathSpec d c t (v ^^^ 2^(e 0)) (insert (v ^^^ 2^(e 0)) seen) ((e 0 :: r).take (c-1))
      (fun i => p (i+1)) (fun i => e (i+1)) := by
  have h1 : p 1 = v ^^^ 2^(e 0) := by rw [← s.start]; exact (s.edge 0 (by omega)).2
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hti
    simp only [mem_insert, not_or, ← h1]
    exact ⟨fun h => by have := s.unique (i+1) 1 (by omega) (by omega) h; omega,
      s.avoid (i+1) (by omega) (by omega)⟩
  · intro i j hi hj h
    have := s.unique (i+1) (j+1) (by omega) (by omega) h
    omega
  · intro i hi
    exact s.edge (i+1) (by omega)
  · intro i j hij hj hg
    exact s.sep (i+1) (j+1) (by omega) (by omega) (by omega)
  · intro i hi
    rw [recent_shift]
    by_cases h : c-1-i = 0
    · simp [h]
    · have heq : c - 1 - i = (c - 1 - (i+1)) + 1 := by omega
      rw [heq, List.take_succ_cons, List.mem_cons, not_or]
      exact ⟨(s.sep 0 (i+1) (by omega) (by omega) (by omega)).symm, s.recent (i+1) (by omega)⟩

lemma path_sound (d c t v : ℕ) (seen : Finset ℕ) (r l : List ℕ)
    (hv : v ∈ seen) (h : axisPath d c t v seen r = some l) :
    ∃ e, PathSpec d c t v seen r (fun i => (l[i]?).getD 0) e := by
  induction t generalizing v seen r l with
  | zero =>
    simp [axisPath] at h
    subst l
    exact ⟨fun _ => 0, ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩⟩
  | succ t ih =>
    rw [axisPath, List.findSome?_eq_some_iff] at h
    obtain ⟨l₁, b, l₂, hl, h, _⟩ := h
    have hb : b < d := List.mem_range.mp (by rw [hl]; simp)
    dsimp at h
    by_cases hr : b ∈ r ∨ v ^^^ 2^b ∈ seen
    · simp [hr] at h
    · simp only [if_neg hr, not_or] at *
      generalize hg : axisPath d c t (v ^^^ 2^b) (insert (v ^^^ 2^b) seen) ((b :: r).take (c-1)) = o at h
      cases o with
      | none => simp at h
      | some l' =>
        simp at h
        subst l
        obtain ⟨e, he⟩ := ih _ _ _ _ (mem_insert_self _ _) hg
        exact ⟨(fun | 0 => b | i+1 => e i), spec_cons hv hb hr.1 hr.2 rfl rfl he⟩

lemma path_complete (d c t v : ℕ) (seen : Finset ℕ) (r : List ℕ)
    (p e : ℕ → ℕ) (hr : r.length ≤ c-1) (s : PathSpec d c t v seen r p e) :
    axisPath d c t v seen r ≠ none := by
  induction t generalizing v seen r p e with
  | zero => simp [axisPath]
  | succ t ih =>
    intro h
    rw [axisPath, List.findSome?_eq_none_iff] at h
    have hbr : e 0 ∉ r := by simpa [List.take_of_length_le hr] using s.recent 0 (by omega)
    have hws : v.xor (2^(e 0)) ∉ seen := by
      change v ^^^ 2^(e 0) ∉ seen
      rw [← s.start, ← (s.edge 0 (by omega)).2]
      exact s.avoid 1 (by omega) (by omega)
    specialize h (e 0) (List.mem_range.mpr (s.edge 0 (by omega)).1)
    simp only [hbr, hws, or_self, ↓reduceIte, Option.map_eq_none_iff] at h
    exact ih _ _ _ _ _ (by simp) (spec_tail s) h

lemma path_mono {d D c t : ℕ} (hd : d ≤ D) (h : axisPath d c t 0 {0} [] ≠ none) :
    axisPath D c t 0 {0} [] ≠ none := by
  cases hh : axisPath d c t 0 {0} [] with
  | none => exact (h hh).elim
  | some l =>
    obtain ⟨e, he⟩ := path_sound d c t 0 {0} [] l (by simp) hh
    exact path_complete D c t 0 {0} [] (fun i => (l[i]?).getD 0) e (by simp)
      ⟨he.start, he.avoid, he.unique, fun i hi => ⟨(he.edge i hi).1.trans_le hd, (he.edge i hi).2⟩,
        he.sep, he.recent⟩

lemma mask_edge (i : ℕ) : 2^(i+1)-1 = (2^i-1) ^^^ 2^i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : j < i <;> by_cases h' : i = j <;> by_cases h'' : j < i+1 <;> simp [h, h', h''] <;> omega

lemma full_path (c t : ℕ) : axisPath t c t 0 {0} [] ≠ none := by
  apply path_complete t c t 0 {0} [] (fun i => 2^i-1) id (by simp)
  refine ⟨rfl, ?_, ?_, fun i hi => ⟨hi, mask_edge i⟩, ?_, by simp⟩
  · intro i hi _
    have h : 2^0 < 2^i := Nat.pow_lt_pow_right (by decide) hi
    simp only [mem_singleton]
    omega
  · intro i j _ _ h
    have eq : 2^i = 2^j := by
      have hi : 0 < 2^i := by positivity
      have hj : 0 < 2^j := by positivity
      omega
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (ne_of_lt (Nat.pow_lt_pow_right (by decide) hij) eq).elim
    · exact hij
    · exact (ne_of_gt (Nat.pow_lt_pow_right (by decide) hij) eq).elim
  · intro i j hij _ _
    exact ne_of_lt hij

lemma dim_spec {n c : ℕ} (hn : 0 < n) (hc : ¬ c ≤ 2) :
    axisPath (axisDimension n c) c (n-1) 0 {0} [] ≠ none ∧
    ∀ d, max (Nat.clog 2 n) (min c (n-1)) ≤ d →
      axisPath d c (n-1) 0 {0} [] ≠ none → axisDimension n c ≤ d := by
  let lo := max (Nat.clog 2 n) (min c (n-1))
  let P (d : ℕ) := lo ≤ d ∧ axisPath d c (n-1) 0 {0} [] ≠ none
  have ht : P (n-1) := by
    refine ⟨max_le ?_ (min_le_right _ _), full_path c (n-1)⟩
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    have h : n-1 < 2^(n-1) := Nat.lt_two_pow_self
    omega
  have hex : ∃ d, P d := ⟨n-1, ht⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkt : k ≤ n-1 := Nat.find_min' hex ht
  have hs : ((range (n-1)).filter (fun d => lo ≤ d ∧ axisPath d c (n-1) 0 {0} [] = none)) = Ico lo k := by
    ext d
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨_, hd, hf⟩
      refine ⟨hd, ?_⟩
      by_contra! H
      exact path_mono H hk.2 hf
    · rintro ⟨hd, hdk⟩
      refine ⟨hdk.trans_le hkt, hd, ?_⟩
      by_contra h
      exact (Nat.find_min hex hdk) (show P d from ⟨hd, h⟩)
  have he : axisDimension n c = k := by
    rw [axisDimension, if_neg hc]
    change lo + ((range (n-1)).filter fun d => lo ≤ d ∧ axisPath d c (n-1) 0 {0} [] = none).card = k
    rw [hs, Nat.card_Ico]
    exact Nat.add_sub_of_le hk.1
  rw [he]
  exact ⟨hk.2, fun d h h' => Nat.find_min' hex (show P d from ⟨h,h'⟩)⟩

lemma axis_from_nat {n d c : ℕ} (p e : ℕ → ℕ)
    (hb : ∀ i, i < n → p i < 2^d)
    (hu : ∀ i j, i < n → j < n → p i = p j → i = j)
    (he : ∀ i, i+1 < n → e i < d ∧ p (i+1) = p i ^^^ 2^(e i))
    (hs : ∀ i j, i < j → j+1 < n → j-i < c → e i ≠ e j) :
    AxisOK c (fun (i : Fin n) (k : Fin d) => (p i.val).testBit k.val) := by
  classical
  let v (i : ℕ) (k : Fin d) := (p i).testBit k.val
  have hd : ∀ i j : Fin n, i.val ≤ j.val → j.val - i.val ≤ c →
      hammingDist (v i.val) (v j.val) = j.val - i.val := by
    intro i j hij hc
    by_cases hi : i = j
    · simp [hi]
    have hn : 1 < n := by
      have hne : i.val ≠ j.val := fun h => hi (Fin.ext h)
      have := j.isLt
      omega
    have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (he 0 hn).1
    let b (k : ℕ) : Fin d := if h : k+1<n then ⟨e k, (he k h).1⟩ else ⟨0,hd⟩
    apply (interval_dist v b hij ?_).2
    · intro k hk l hl hkl
      have hkj : k+1 < n := by have := j.isLt; simp only [mem_coe, mem_Ico] at hk; omega
      have hlj : l+1 < n := by have := j.isLt; simp only [mem_coe, mem_Ico] at hl; omega
      have heq : e k = e l := by simpa [b,hkj,hlj] using congrArg Fin.val hkl
      simp only [mem_coe, mem_Ico] at hk hl
      rcases lt_trichotomy k l with h | h | h
      · exact (hs k l h hlj (by omega) heq).elim
      · exact h
      · exact (hs l k h hkj (by omega) heq.symm).elim
    · intro k hk
      have hkn : k+1 < n := by have := j.isLt; simp only [mem_Ico] at hk; omega
      simpa only [b, dif_pos hkn] using xor_steps (he k hkn).1 (he k hkn).2
  refine ⟨?_, ?_⟩
  · intro i j h
    exact Fin.ext (hu _ _ i.isLt j.isLt (encode_inj (hb _ i.isLt) (hb _ j.isLt) (congrFun h)))
  · intro i j h
    change hammingDist (v i.val) (v j.val) = i.val.dist j.val
    rcases le_total i.val j.val with hij | hij
    · rw [Nat.dist_eq_sub_of_le hij] at h ⊢
      exact hd i j hij h
    · rw [Nat.dist_comm i.val j.val, Nat.dist_eq_sub_of_le hij] at h ⊢
      rw [hammingDist_comm]
      exact hd j i hij h

lemma axis_to_trace {n d c : ℕ} (hn : 0 < n) (hc : 0 < c)
    {g : Fin n → Fin d → Bool} (hg : AxisOK c g) :
    ∃ p e, PathSpec d c (n-1) 0 {0} [] p e := by
  classical
  by_cases h : n ≤ 1
  · exact ⟨fun _ => 0, fun _ => 0, ⟨rfl, by omega, by omega, by omega, by omega, by simp⟩⟩
  have hd : 0 < d := by
    have hh := clog_count hg.1
    simp only [Fintype.card_fin] at hh
    by_contra! hh'
    have he : d=0 := by omega
    subst d
    have hx := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).1 hh
    simp at hx
    omega
  let v (i : ℕ) := if hi : i<n then g ⟨i,hi⟩ else fun _ => false
  have hdist (i j : ℕ) (hij : i ≤ j) (hj : j<n) (hijc : j-i ≤ c) :
      hammingDist (v i) (v j) = j-i := by
    have hi : i<n := hij.trans_lt hj
    simpa [v, hi, hj, Nat.dist_eq_sub_of_le hij] using
      hg.2 ⟨i,hi⟩ ⟨j,hj⟩ (by simpa [Nat.dist_eq_sub_of_le hij] using hijc)
  have hx (i : ℕ) (hi : i < n-1) : ∃ b, Step (v i) (v (i+1)) b := by
    apply step_iff.mp
    simpa using hdist i (i+1) (by omega) (by omega) (by omega)
  choose b hb using hx
  let e (i : ℕ) : Fin d := if hi : i < n-1 then b i hi else ⟨0,hd⟩
  have hh (i : ℕ) (hi : i < n-1) : Step (v i) (v (i+1)) (e i) := by
    simpa [e, hi] using hb i hi
  let p (i : ℕ) := Nat.ofBits (v i) ^^^ Nat.ofBits (v 0)
  have hp : p 0 = 0 := by simp [p]
  have hu (i j : ℕ) (hi : i ≤ n-1) (hj : j ≤ n-1) (hij : p i = p j) : i=j := by
    have ht := congrArg (fun x : ℕ => x ^^^ Nat.ofBits (v 0)) hij
    simp only [p, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at ht
    have hv : v i = v j := by
      funext k
      simpa only [Nat.testBit_ofBits_lt _ _ k.isLt] using congrArg (fun x : ℕ => x.testBit k.val) ht
    have hi' : i<n := by omega
    have hj' : j<n := by omega
    simp only [v, dif_pos hi', dif_pos hj'] at hv
    exact congrArg Fin.val (hg.1 hv)
  refine ⟨p, fun i => (e i).val, ⟨hp, ?_, hu, ?_, ?_, by simp⟩⟩
  · intro i hi ht hm
    have hm' : p i = 0 := mem_singleton.mp hm
    have := hu i 0 ht (by omega) (hm'.trans hp.symm)
    omega
  · intro i hi
    refine ⟨(e i).isLt, ?_⟩
    dsimp only [p]
    rw [ofBits_step (hh i hi)]
    ac_rfl
  · intro i j hij hj hgap heq
    have hstep (k : ℕ) (hk : k ∈ Ico i (j+1)) : Step (v k) (v (k+1)) (e k) :=
      hh k (by simp only [mem_Ico] at hk; omega)
    have hI := (interval_dist v e (show i ≤ j+1 by omega) hstep).mp
      (hdist i (j+1) (by omega) (by omega) (by omega))
    have he := hI (show i ∈ Ico i (j+1) from mem_Ico.mpr ⟨le_rfl, by omega⟩)
      (show j ∈ Ico i (j+1) from mem_Ico.mpr ⟨by omega, by omega⟩) (Fin.ext heq)
    omega

def gray (x : ℕ) : ℕ := x ^^^ (x/2)

lemma gray_succ_bit (x k : ℕ) : (gray x).testBit (k+1) = (gray (x/2)).testBit k := by
  unfold gray
  rw [Nat.testBit_xor, Nat.testBit_xor]
  simp only [Nat.testBit_add_one]

lemma gray_low (x : ℕ) : (gray x).testBit 0 = (decide (x%2=1) ^^ decide (x/2%2=1)) := by
  unfold gray
  rw [Nat.testBit_xor]
  simp only [Nat.testBit_zero]

lemma gray_inj : Function.Injective gray := by
  have aux (z : ℕ) : ∀ x y : ℕ, x+y=z → gray x = gray y → x=y := by
    induction z using Nat.strong_induction_on with
    | h z ih =>
      intro x y hs he
      by_cases hz : z = 0
      · omega
      have hdiv : gray (x/2) = gray (y/2) := Nat.eq_of_testBit_eq fun k => by
        rw [← gray_succ_bit, ← gray_succ_bit, he]
      have h := ih (x/2+y/2) (by omega) (x/2) (y/2) rfl hdiv
      have hl := congrArg (fun a : ℕ => a.testBit 0) he
      rw [gray_low, gray_low, h] at hl
      have hm : (decide (x % 2 = 1) : Bool) = decide (y % 2 = 1) := by
        revert hl
        generalize (decide (x % 2 = 1) : Bool) = a
        generalize (decide (y % 2 = 1) : Bool) = b
        generalize (decide (y / 2 % 2 = 1) : Bool) = c
        decide +revert
      by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;> simp [hx, hy] at hm <;> omega
  exact fun x y h => aux (x+y) x y rfl h

lemma gray_edge (x : ℕ) : ∃ b : ℕ, gray (x+1) = gray x ^^^ 2^b := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x % 2 = 0
    · have hdiv : (x+1)/2 = x/2 := by omega
      have hodd : (x+1)%2 = 1 := by omega
      refine ⟨0, Nat.eq_of_testBit_eq fun k => ?_⟩
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      cases k with
      | zero => simp only [gray_low, hdiv, hodd, hx, decide_true]; cases (decide (x/2%2=1) : Bool) <;> decide
      | succ k => simp [gray_succ_bit, hdiv]
    · have hdiv : (x+1)/2 = x/2 + 1 := by omega
      have hodd : x%2 = 1 := by omega
      have heven : (x+1)%2 = 0 := by omega
      obtain ⟨b, hb⟩ := ih (x/2) (by omega)
      refine ⟨b+1, Nat.eq_of_testBit_eq fun k => ?_⟩
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      cases k with
      | zero =>
        rw [gray_low, gray_low, hdiv, hodd, heven]
        by_cases h : x/2%2=1
        · have hh : (x/2+1)%2=0 := by omega
          simp [h, hh]
        · have hh : (x/2+1)%2=1 := by omega
          simp [h, hh]
      | succ k => simp [gray_succ_bit, hdiv, hb, Nat.testBit_xor, Nat.testBit_two_pow]

lemma gray_lt {x d : ℕ} (h : x < 2^d) : gray x < 2^d :=
  Nat.bitwise_lt_two_pow h ((Nat.div_le_self _ _).trans_lt h)

lemma gray_axis_aux {n c : ℕ} (hc : c ≤ 2) :
    ∃ e : ℕ → ℕ, (∀ i, i < n → gray i < 2^(Nat.clog 2 n)) ∧
    (∀ i, i+1 < n → e i < Nat.clog 2 n ∧ gray (i+1) = gray i ^^^ 2^(e i)) ∧
    (∀ i j, i < j → j+1 < n → j-i < c → e i ≠ e j) := by
  classical
  choose e he using gray_edge
  have hpow : n ≤ 2^(Nat.clog 2 n) := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).1 le_rfl
  have hb (i : ℕ) (hi : i<n) : gray i < 2^(Nat.clog 2 n) := gray_lt (hi.trans_le hpow)
  refine ⟨e,hb,?_,?_⟩
  · intro i hi
    refine ⟨?_, he i⟩
    by_contra! h
    have hle : 2^(Nat.clog 2 n) ≤ 2^(e i) := Nat.pow_le_pow_right (by decide) h
    have h0 := Nat.testBit_lt_two_pow ((hb i (by omega)).trans_le hle)
    have h1 := Nat.testBit_lt_two_pow ((hb (i+1) hi).trans_le hle)
    rw [he i, Nat.testBit_xor, Nat.testBit_two_pow, h0] at h1
    simp at h1
  · intro i j hij hj hgap heq
    have h : j=i+1 := by omega
    subst j
    have hh : gray (i+1+1) = gray i := by
      rw [he (i+1), ← heq, he i, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have := gray_inj hh
    omega

lemma axis_ok_cast {n d e c : ℕ} (h : d = e) (f : Fin n → Fin d → Bool) :
    AxisOK c f ↔ AxisOK c (fun i k => f i (Fin.cast h.symm k)) := by
  subst e
  rfl

lemma axis_ok {n c : ℕ} (hn : 0 < n) :
    AxisOK c (fun (i : Fin n) (k : Fin (axisDimension n c)) => (axisVertex n c i).testBit k.val) := by
  by_cases hc : c ≤ 2
  · obtain ⟨e,hb,he,hs⟩ := gray_axis_aux (n := n) hc
    have hdim : axisDimension n c = Nat.clog 2 n := if_pos hc
    apply (axis_ok_cast hdim _).2
    simpa [axisVertex, hc, gray] using
      (axis_from_nat gray e hb (fun i j _ _ h => gray_inj h) he hs)
  · let d := axisDimension n c
    have h := (dim_spec hn hc).1
    cases hp : axisPath d c (n-1) 0 {0} [] with
    | none => exact (h hp).elim
    | some l =>
      obtain ⟨e,he⟩ := path_sound d c (n-1) 0 {0} [] l (by simp) hp
      let p (i : ℕ) := (l[i]?).getD 0
      have hb : ∀ i, i < n → p i < 2^d := by
        intro i
        induction i with
        | zero =>
          intro _
          rw [show p 0 = 0 from he.start]
          positivity
        | succ i ih =>
          intro hi
          have he' := he.edge i (by omega)
          rw [show p (i+1) = p i ^^^ 2^(e i) from he'.2]
          exact Nat.bitwise_lt_two_pow (ih (by omega)) (Nat.pow_lt_pow_right (by decide) he'.1)
      have H := axis_from_nat (n := n) (d := d) (c := c) p e hb
        (fun i j hi hj hij => he.unique i j (by omega) (by omega) hij)
        (fun i hi => he.edge i (by omega))
        (fun i j hij hj hg => he.sep i j hij (by omega) hg)
      change axisPath (axisDimension n c) c (n-1) 0 {0} [] = some l at hp
      simpa [p, axisVertex, hc, hp] using H

lemma axis_min {n d c : ℕ} (hn : 0 < n) (hc : 0 < c)
    {g : Fin n → Fin d → Bool} (hg : AxisOK c g) : axisDimension n c ≤ d := by
  have hcount : Nat.clog 2 n ≤ d := by simpa using clog_count hg.1
  by_cases h : c ≤ 2
  · simpa [axisDimension, h] using hcount
  let i : Fin n := ⟨0,hn⟩
  let j : Fin n := ⟨min c (n-1), (min_le_right _ _).trans_lt (by omega)⟩
  have hj : i.val.dist j.val = min c (n-1) := by simp [i, j, Nat.dist]
  have hdist := hg.2 i j (by rw [hj]; exact min_le_left _ _)
  rw [hj] at hdist
  have hmin : min c (n-1) ≤ d := by
    rw [← hdist]
    simpa using (hammingDist_le_card_fintype (x := g i) (y := g j))
  obtain ⟨p,e,he⟩ := axis_to_trace hn hc hg
  exact (dim_spec hn h).2 d (max_le hcount hmin) (path_complete d c (n-1) 0 {0} [] p e (by simp) he)

lemma hamming_sum {d e : ℕ} (x y : Fin (d+e) → Bool) :
    hammingDist x y = hammingDist (x ∘ Fin.castAdd e) (y ∘ Fin.castAdd e) +
      hammingDist (x ∘ Fin.natAdd d) (y ∘ Fin.natAdd d) := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_add]
  rfl

lemma valid_cast {n m L K : ℕ} (h : L = K) (C : ℤ) (f : Fin n × Fin m → Fin L → Bool) :
    ValidLabeling C f ↔ ValidLabeling C (fun a k => f a (Fin.cast h.symm k)) := by
  subst K
  rfl

lemma row_div (a b m : ℕ) (hm : 0 < m) (hb : b < m) : (a*m+b)/m=a := by
  rw [Nat.mul_comm a m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]

lemma zero_dist {x y : ℕ} (h : x.dist y = 0) : x=y := by
  unfold Nat.dist at h
  omega

lemma label_nonpos {n m : ℕ} {C : ℤ} (hC : C ≤ 0) : ValidLabeling C (answerLabel n m C) := by
  let D := Nat.clog 2 (n*m)
  have hL : answerLength n m C = D := by simp [answerLength,hC,D]
  apply (valid_cast hL C _).2
  have he (a : Fin n × Fin m) (k : Fin D) :
      answerLabel n m C a (Fin.cast hL.symm k) = (a.1.val*m + a.2.val).testBit k.val := by
    simp [answerLabel,hC]
  simp only [he]
  have hpow : n*m ≤ 2^D := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).1 le_rfl
  have hlt (a : Fin n × Fin m) : a.1.val*m + a.2.val < 2^D := by
    rw [Nat.mul_comm a.1.val m]
    exact (Nat.mul_add_lt_mul_of_lt_of_lt a.1.isLt a.2.isLt).trans_le hpow
  refine ⟨?_, ?_⟩
  · intro a b h
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) a.2.isLt
    have hh := encode_inj (hlt a) (hlt b) (congrFun h)
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · have h' := congrArg (fun k : ℕ => k / m) hh
      simpa only [row_div _ _ _ hm a.2.isLt, row_div _ _ _ hm b.2.isLt] using h'
    · have h' := congrArg (fun k : ℕ => k % m) hh
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt a.2.isLt, Nat.mod_eq_of_lt b.2.isLt] using h'
  · intro a b
    dsimp only
    intro hab
    have h0 : a.1.val.dist b.1.val = 0 := by omega
    have h1 : a.2.val.dist b.2.val = 0 := by omega
    have hh : a = b := Prod.ext (Fin.ext (zero_dist h0)) (Fin.ext (zero_dist h1))
    subst b
    simp

lemma label_pos {n m : ℕ} {C : ℤ} (hC : 0 < C)
    (hx : AxisOK C.toNat (fun (i : Fin n) (k : Fin (axisDimension n C.toNat)) => (axisVertex n C.toNat i).testBit k.val))
    (hy : AxisOK C.toNat (fun (i : Fin m) (k : Fin (axisDimension m C.toNat)) => (axisVertex m C.toNat i).testBit k.val)) :
    ValidLabeling C (answerLabel n m C) := by
  let d := axisDimension n C.toNat
  let e := axisDimension m C.toNat
  have hL : answerLength n m C = d+e := by simp [answerLength, not_le.mpr hC, d, e]
  apply (valid_cast hL C _).2
  let f (a : Fin n × Fin m) (k : Fin (d+e)) := answerLabel n m C a (Fin.cast hL.symm k)
  change ValidLabeling C f
  have fx (a : Fin n × Fin m) : f a ∘ Fin.castAdd e = fun k : Fin d => (axisVertex n C.toNat a.1).testBit k.val := by
    funext k
    have hk : k.val < axisDimension n C.toNat := k.isLt
    simp [f, answerLabel, not_le.mpr hC, hk]
  have fy (a : Fin n × Fin m) : f a ∘ Fin.natAdd d = fun k : Fin e => (axisVertex m C.toNat a.2).testBit k.val := by
    funext k
    have hk : ¬ (d+k.val < axisDimension n C.toNat) := by change ¬ d+k.val < d; omega
    simp [f, answerLabel, not_le.mpr hC, hk, d]
  refine ⟨?_, ?_⟩
  · intro a b h
    refine Prod.ext (hx.1 ?_) (hy.1 ?_)
    · exact (fx a).symm.trans (h ▸ fx b)
    · exact (fy a).symm.trans (h ▸ fy b)
  · intro a b
    dsimp only
    intro h
    have ha : a.1.val.dist b.1.val ≤ C.toNat := by omega
    have hb : a.2.val.dist b.2.val ≤ C.toNat := by omega
    rw [hamming_sum, fx, fx, fy, fy]
    exact congrArg₂ (· + ·) (hx.2 _ _ ha) (hy.2 _ _ hb)

end OMA.S_mo_161917

open OMA.S_mo_161917

theorem OMA.solution : type_of% @OMA.S_mo_161917.main := by
  intro n m hn hm C
  by_cases hC : C ≤ 0
  · refine ⟨label_nonpos hC, ?_⟩
    intro L f hf
    simpa [answerLength, hC] using clog_count hf.1
  · have hC' : (C.toNat : ℤ) = C := Int.toNat_of_nonneg (by omega)
    have hc : 0 < C.toNat := by omega
    refine ⟨label_pos (by omega) (axis_ok hn) (axis_ok hm), ?_⟩
    intro L f hf
    have hf' : ValidLabeling (C.toNat : ℤ) f := by rwa [hC']
    obtain ⟨d, e, hde, ⟨g, hg⟩, ⟨k, hk⟩⟩ := grid_split hn hm hc hf'
    rw [answerLength, if_neg hC]
    exact (Nat.add_le_add (axis_min hn hc hg) (axis_min hm hc hk)).trans hde