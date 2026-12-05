import OMAStatements.S_mo_203311

open OMA.S_mo_203311 Relation
namespace OMA.MO203311

universe u v
variable {V : Type u} {I : Type v}

def Out (X : Set V) (e : V × V) : Prop := e.1 ∈ X ∧ e.2 ∉ X

lemma crosses {R : Set (V × V)} {a b : V}
    (h : ReflTransGen (fun y z => (y,z) ∈ R) a b)
    (X : Set V) (ha : a ∈ X) (hb : b ∉ X) : ∃ e ∈ R, Out X e := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail b c _ he ih =>
    by_cases hm : b ∈ X
    · exact ⟨(b,c), he, hm, hb⟩
    · exact ih hm

lemma cutInj {A : Set (V × V)} {b s : I → V} {t : V} (h : PathSystem A b t)
    {X : Set V} (ht : t ∉ X) (hs : ∀ i, s i ∈ X → b i ∈ X) :
    ∃ f : {i // s i ∈ X} → {e // e ∈ A ∧ Out X e}, Function.Injective f := by
  obtain ⟨R, hR, hreach, hd⟩ := h
  choose f hf hout using fun i : {i // s i ∈ X} => crosses (hreach i.1) X (hs _ i.2) ht
  refine ⟨fun i => ⟨f i, hR i.1 (hf i), hout i⟩, ?_⟩
  intro i j h
  have he : f i = f j := congrArg Subtype.val h
  apply Subtype.ext
  by_contra hn
  exact Set.disjoint_left.mp (hd i.1 j.1 hn) (hf i) (he.symm ▸ hf j)

-- In a backward-rayless graph every nonempty induced subgraph has a vertex
-- with finitely many predecessors.
lemma exists_finite_pred {A : Set (V × V)}
    (hr : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, (f (n + 1), f n) ∈ A)
    (W : Set V) (hw : W.Nonempty) : ∃ x ∈ W, {y | y ∈ W ∧ (y,x) ∈ A}.Finite := by
  classical
  by_contra! hn
  let T := {p : Finset V × V // p.2 ∈ W ∧ p.2 ∈ p.1}
  have step (p : T) : ∃ q : T, p.1.1 ⊆ q.1.1 ∧ q.1.2 ∉ p.1.1 ∧ (q.1.2,p.1.2) ∈ A := by
    have hi : {y | y ∈ W ∧ (y,p.1.2) ∈ A}.Infinite := fun h => hn p.1.2 p.2.1 h
    obtain ⟨y, hy, hnew⟩ : ∃ y ∈ {y | y ∈ W ∧ (y,p.1.2) ∈ A}, y ∉ p.1.1 := by
      by_contra! h
      exact hi (p.1.1.finite_toSet.subset h)
    exact ⟨⟨(insert y p.1.1,y), hy.1, Finset.mem_insert_self _ _⟩,
      Finset.subset_insert _ _, hnew, hy.2⟩
  obtain ⟨x, hx⟩ := hw
  choose next hsub hnew hedge using step
  let p : ℕ → T := Nat.rec ⟨({x},x), hx, by simp⟩ (fun _ q => next q)
  have hm : Monotone (fun n => (p n).1.1) := monotone_nat_of_le_succ (fun n => hsub (p n))
  refine hr ⟨fun n => (p n).1.2, ?_, fun n => hedge (p n)⟩
  apply Function.Injective.of_lt_imp_ne
  intro i j hij heq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hmem := hm (show i ≤ j by omega) (p i).2.2
  exact hnew (p j) (heq ▸ hmem)

lemma finiteSources {A : Set (V × V)} {s : I → V} [Nontrivial V]
    (hr : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, (f (n + 1), f n) ∈ A)
    (hlocal : ∀ x : V, ∃ b : I → V, (∀ i, s i ≠ x → b i ≠ x) ∧ PathSystem A b x) :
    Finite I := by
  classical
  have hfin (x : V) (hf : {y | (y,x) ∈ A}.Finite) : {i | s i ≠ x}.Finite := by
    obtain ⟨b, hb, hp⟩ := hlocal x
    let X : Set V := {y | y ≠ x}
    obtain ⟨f, hfi⟩ := cutInj (s := s) hp (X := X) (by simp [X]) hb
    have endpoint (i : {i // s i ≠ x}) : (f i).1.2 = x := by
      have he := (f i).2.2.2
      simpa [X] using he
    let g (i : {i // s i ≠ x}) : {y // (y,x) ∈ A} :=
      ⟨(f i).1.1, endpoint i ▸ (f i).2.1⟩
    have hg : Function.Injective g := by
      intro i j h
      apply hfi
      apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val h) ((endpoint i).trans (endpoint j).symm)
    let _ : Finite {y // (y,x) ∈ A} := hf
    exact Finite.of_injective g hg
  obtain ⟨x, _, hx⟩ := exists_finite_pred hr Set.univ Set.univ_nonempty
  obtain ⟨y, hyx, hy⟩ := exists_finite_pred hr {z | z ≠ x} (exists_ne x)
  have hx' : {z | (z,x) ∈ A}.Finite := hx.subset (fun z hz => ⟨Set.mem_univ z, hz⟩)
  have hy' : {z | (z,y) ∈ A}.Finite := (hy.insert x).subset (by
    intro z hz
    by_cases h : z = x
    · exact Or.inl h
    · exact Or.inr ⟨h, hz⟩)
  have hz : (Set.univ : Set I).Finite := ((hfin x hx').union (hfin y hy')).subset (by
    intro i _
    by_cases h : s i = x
    · exact Or.inr (show s i ≠ y from h ▸ Ne.symm hyx)
    · exact Or.inl h)
  exact Set.finite_univ_iff.mp hz

inductive Trace (r : V → V → Prop) : List V → V → V → Prop
  | nil (a : V) : Trace r [a] a a
  | cons {l a b c} : r a b → Trace r l b c → a ∉ l → Trace r (a :: l) a c

lemma Trace.mem_start {r : V → V → Prop} {l a b} (h : Trace r l a b) : a ∈ l := by
  cases h <;> simp

lemma Trace.suffix {r : V → V → Prop} {l a b} (h : Trace r l a b)
    {x : V} (hx : x ∈ l) : ∃ l', Trace r l' x b := by
  induction h with
  | nil a =>
    have e : x = a := by simpa using hx
    subst x
    exact ⟨_, Trace.nil a⟩
  | @cons l a b c hab hbc hnot ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, Trace.cons hab hbc hnot⟩
    · exact ih hx

lemma trace_exists {r : V → V → Prop} {a b} (h : ReflTransGen r a b) :
    ∃ l, Trace r l a b := by
  classical
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨_, Trace.nil _⟩
  | @head a c hac hcb ih =>
    obtain ⟨l, hl⟩ := ih
    by_cases hm : a ∈ l
    · exact hl.suffix hm
    · exact ⟨_, Trace.cons hac hl hm⟩

-- A finite unit-capacity flow is a finset of used arcs. The flux pairs
-- its divergence with an arbitrary vertex weight.
def flux (F : Finset (V × V)) (w : V → ℤ) : ℤ :=
  ∑ e ∈ F, (w e.1 - w e.2)

def balance (s : I → V) (k : Finset I) (t : V) (w : V → ℤ) : ℤ :=
  ∑ i ∈ k, (w (s i) - w t)

def residual (A : Set (V × V)) (F : Finset (V × V)) (a b : V) : Prop :=
  ((a,b) ∈ A ∧ (a,b) ∉ F) ∨ (b,a) ∈ F

lemma augment {A : Set (V × V)} {F : Finset (V × V)} (hF : ∀ e ∈ F, e ∈ A)
    {l a b} (h : Trace (residual A F) l a b) :
    ∃ G : Finset (V × V), (∀ e ∈ G, e ∈ A) ∧
      (∀ w, flux G w = flux F w + (w a - w b)) ∧
      (∀ e, e.1 ∉ l ∨ e.2 ∉ l → (e ∈ G ↔ e ∈ F)) := by
  classical
  induction h with
  | nil a => exact ⟨F, hF, by simp, fun _ _ => Iff.rfl⟩
  | @cons l a b c hab hbc hnot ih =>
    obtain ⟨G, hGA, hbal, hsame⟩ := ih
    have hl (e : V × V) (he : e.1 ∉ a :: l ∨ e.2 ∉ a :: l) : e.1 ∉ l ∨ e.2 ∉ l :=
      he.imp (fun hn hm => hn (List.mem_cons_of_mem _ hm)) (fun hn hm => hn (List.mem_cons_of_mem _ hm))
    have hb : b ∈ a :: l := List.mem_cons_of_mem _ hbc.mem_start
    rcases hab with ⟨hab, hnotF⟩ | hback
    · have hnotG : (a,b) ∉ G := fun he => hnotF ((hsame (a,b) (Or.inl hnot)).mp he)
      refine ⟨insert (a,b) G, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hab
        · exact hGA e he
      · intro w
        have hh := hbal w
        simp only [flux, Finset.sum_insert hnotG] at hh ⊢
        omega
      · intro e he
        have hn : e ≠ (a,b) := by
          rintro rfl
          rcases he with h₁ | h₂
          · exact h₁ (by simp)
          · exact h₂ hb
        simpa [Finset.mem_insert, hn] using hsame e (hl e he)
    · have hg : (b,a) ∈ G := (hsame (b,a) (Or.inr hnot)).mpr hback
      refine ⟨G.erase (b,a), fun e he => hGA e (Finset.mem_of_mem_erase he), ?_, ?_⟩
      · intro w
        have hh := Finset.sum_erase_add G (fun e : V × V => w e.1 - w e.2) hg
        change flux (G.erase (b,a)) w + (w b - w a) = flux G w at hh
        have h' := hbal w
        omega
      · intro e he
        have hn : e ≠ (b,a) := by
          rintro rfl
          rcases he with h₁ | h₂
          · exact h₁ hb
          · exact h₂ (by simp)
        simpa [Finset.mem_erase, hn] using hsame e (hl e he)

lemma flux_cut (F : Finset (V × V)) (X : Set V)
    (hin : ∀ e ∈ F, e.2 ∈ X → e.1 ∈ X) :
    let _ := Classical.propDecidable
    flux F (fun x => if x ∈ X then 1 else 0) = ((F.filter (Out X)).card : ℤ) := by
  classical
  dsimp only
  unfold flux
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h₁ : e.1 ∈ X <;> by_cases h₂ : e.2 ∈ X
  · simp [Out, h₁, h₂]
  · simp [Out, h₁, h₂]
  · exact (h₁ (hin e he h₂)).elim
  · simp [Out, h₁, h₂]

lemma balance_cut (s : I → V) (k : Finset I) (t : V) (X : Set V) (ht : t ∉ X) :
    let _ := Classical.propDecidable
    balance s k t (fun x => if x ∈ X then 1 else 0) = ((k.filter (fun i => s i ∈ X)).card : ℤ) := by
  classical
  dsimp only
  unfold balance
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : s i ∈ X <;> simp [ht, hi]

lemma mono_cut {A : Set (V × V)} {s : I → V} (k : Finset I) (X : Set V) (F : Finset (V × V))
    (hcut : ∃ f : {i // s i ∈ X} → {e // e ∈ A ∧ Out X e}, Function.Injective f)
    (hout : ∀ e ∈ A, Out X e → e ∈ F) :
    let _ := Classical.propDecidable
    (k.filter (fun i => s i ∈ X)).card ≤ (F.filter (Out X)).card := by
  classical
  dsimp only
  obtain ⟨f, hf⟩ := hcut
  let lift (i : ↥(k.filter (fun i => s i ∈ X))) : {i // s i ∈ X} :=
    ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
  let g (i : ↥(k.filter (fun i => s i ∈ X))) : ↥(F.filter (Out X)) :=
    ⟨(f (lift i)).1, Finset.mem_filter.mpr ⟨hout _ (f (lift i)).2.1 (f (lift i)).2.2,
      (f (lift i)).2.2⟩⟩
  have hg : Function.Injective g := by
    intro i j h
    have he := congrArg Subtype.val h
    change (f (lift i)).1 = (f (lift j)).1 at he
    have hi := congrArg Subtype.val (hf (Subtype.ext he))
    exact Subtype.ext hi
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

lemma feasible {A : Set (V × V)} {s : I → V} {t : V}
    (hcut : ∀ X : Set V, t ∉ X →
      ∃ f : {i // s i ∈ X} → {e // e ∈ A ∧ Out X e}, Function.Injective f)
    (k : Finset I) : ∃ F : Finset (V × V), (∀ e ∈ F, e ∈ A) ∧
      ∀ w, flux F w = balance s k t w := by
  classical
  induction k using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [flux, balance]⟩
  | @insert i k hi ih =>
    obtain ⟨F, hF, hbal⟩ := ih
    let X : Set V := {x | ReflTransGen (residual A F) (s i) x}
    have ht : t ∈ X := by
      by_contra hn
      have hin (e : V × V) (he : e ∈ F) (hx : e.2 ∈ X) : e.1 ∈ X :=
        ReflTransGen.tail hx (Or.inr he)
      have hout (e : V × V) (he : e ∈ A) (hx : Out X e) : e ∈ F := by
        by_contra hno
        exact hx.2 (ReflTransGen.tail hx.1 (Or.inl ⟨he, hno⟩))
      let w (x : V) : ℤ := if x ∈ X then 1 else 0
      have hle : balance s (insert i k) t w ≤ flux F w := by
        rw [balance_cut s (insert i k) t X hn, flux_cut F X hin]
        exact_mod_cast mono_cut (insert i k) X F (hcut X hn) hout
      have hsi : s i ∈ X := ReflTransGen.refl
      have hw : w (s i) - w t = 1 := by simp [w, hsi, hn]
      have hnew : balance s (insert i k) t w = 1 + balance s k t w := by
        simp [balance, Finset.sum_insert hi, hw]
      have hh := hbal w
      omega
    obtain ⟨l, hl⟩ := trace_exists ht
    obtain ⟨G, hG, hb, _⟩ := augment hF hl
    refine ⟨G, hG, fun w => ?_⟩
    rw [hb w, hbal w]
    simp [balance, Finset.sum_insert hi, add_comm]

lemma reachable_in_flow {s : I → V} {t : V} {k : Finset I} {F : Finset (V × V)} {i : I}
    (hi : i ∈ k) (hbal : ∀ w, flux F w = balance s k t w) :
    ReflTransGen (fun a b => (a,b) ∈ F) (s i) t := by
  classical
  by_contra ht
  let X : Set V := {x | ReflTransGen (fun a b => (a,b) ∈ F) (s i) x}
  let w (x : V) : ℤ := if x ∈ X then 1 else 0
  have hn : flux F w ≤ 0 := by
    unfold flux
    apply Finset.sum_nonpos
    intro e he
    by_cases h₁ : e.1 ∈ X
    · have h₂ : e.2 ∈ X := ReflTransGen.tail h₁ he
      simp [w, h₁, h₂]
    · by_cases h₂ : e.2 ∈ X <;> simp [w, h₁, h₂]
  have hp : 0 < balance s k t w := by
    rw [balance_cut s k t X ht]
    have hc : 0 < (k.filter (fun j => s j ∈ X)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ReflTransGen.refl⟩⟩
    exact_mod_cast hc
  have hh := hbal w
  omega

lemma trace_flow {F : Finset (V × V)} {l a b} (h : Trace (fun x y => (x,y) ∈ F) l a b) :
    ∃ P : Finset (V × V), P ⊆ F ∧ ReflTransGen (fun x y => (x,y) ∈ P) a b ∧
      (∀ w, flux P w = w a - w b) ∧ (∀ e ∈ P, e.1 ∈ l) := by
  classical
  induction h with
  | nil a => exact ⟨∅, Finset.empty_subset _, .refl, by simp [flux], by simp⟩
  | @cons l a b c hab hbc hn ih =>
    obtain ⟨P, hP, hreach, hbal, hm⟩ := ih
    have ha : (a,b) ∉ P := fun he => hn (hm _ he)
    refine ⟨insert (a,b) P, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hab
      · exact hP he
    · apply ReflTransGen.head (Finset.mem_insert_self (a,b) P)
      have hinc : (fun x y : V => (x,y) ∈ P) ≤ (fun x y : V => (x,y) ∈ insert (a,b) P) :=
        fun _ _ he => Finset.mem_insert_of_mem he
      exact ReflTransGen.mono hinc b c hreach
    · intro w
      have hh := hbal w
      simp only [flux, Finset.sum_insert ha] at hh ⊢
      omega
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · simp
      · exact List.mem_cons_of_mem _ (hm e he)

lemma flow_paths {s : I → V} {t : V} (k : Finset I) (F : Finset (V × V))
    (hbal : ∀ w, flux F w = balance s k t w) :
    ∃ R : I → Set (V × V), (∀ i e, e ∈ R i → e ∈ F) ∧
      (∀ i ∈ k, ReflTransGen (fun a b => (a,b) ∈ R i) (s i) t) ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) := by
  classical
  induction k using Finset.induction_on generalizing F with
  | empty => exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | @insert i k hi ih =>
    obtain ⟨l, hl⟩ := trace_exists (reachable_in_flow (Finset.mem_insert_self i k) hbal)
    obtain ⟨P, hP, hr, hPf, _⟩ := trace_flow hl
    have hg (w : V → ℤ) : flux (F \ P) w = balance s k t w := by
      have hh := Finset.sum_sdiff (f := fun e : V × V => w e.1 - w e.2) hP
      change flux (F \ P) w + flux P w = flux F w at hh
      have hb := hbal w
      simp only [balance, Finset.sum_insert hi] at hb ⊢
      rw [hPf w] at hh
      omega
    obtain ⟨R, hRF, hRr, hRd⟩ := ih (F \ P) hg
    let R' (j : I) : Set (V × V) := if j = i then (P : Set (V × V)) else R j
    refine ⟨R', ?_, ?_, ?_⟩
    · intro j e he
      by_cases hj : j = i
      · exact hP (by simpa [R', hj] using he)
      · exact (Finset.mem_sdiff.mp (hRF j e (by simpa [R', hj] using he))).1
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hmem
      · simpa [R'] using hr
      · have hne : j ≠ i := fun e => hi (e ▸ hmem)
        simpa [R', hne] using hRr j hmem
    · intro j m hjm
      have hd (j : I) : Disjoint (P : Set (V × V)) (R j) :=
        Set.disjoint_left.mpr fun e he hj => (Finset.mem_sdiff.mp (hRF j e hj)).2 he
      by_cases hj : j = i
      · have hm : m ≠ i := fun he => hjm (hj.trans he.symm)
        simpa [R', hj, hm] using hd m
      · by_cases hm : m = i
        · simpa [R', hj, hm] using (hd j).symm
        · simpa [R', hj, hm] using hRd j m hjm

end OMA.MO203311

open OMA.MO203311 in
theorem OMA.solution : type_of% @OMA.S_mo_203311.main := by
  classical
  intro V I A s U hr hu ho t
  by_cases ht : t ∈ U
  · exact hu t ht
  by_cases hV : Subsingleton V
  · refine ⟨fun _ => ∅, by simp, fun i => ?_, by simp⟩
    rw [hV.elim (s i) t]
  let _ : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
  have hlocal (x : V) : ∃ b : I → V, (∀ i, s i ≠ x → b i ≠ x) ∧ PathSystem A b x := by
    by_cases hx : x ∈ U
    · exact ⟨s, fun _ h => h, hu x hx⟩
    obtain ⟨b, hb, hp⟩ := ho x hx
    refine ⟨b, fun i hi => ?_, hp⟩
    rcases hb i with he | hm
    · exact he.symm ▸ hi
    · intro he
      exact hx (he ▸ hm)
  let _ : Finite I := finiteSources hr hlocal
  let _ := Fintype.ofFinite I
  have hcut (X : Set V) (hn : t ∉ X) :
      ∃ f : {i // s i ∈ X} → {e // e ∈ A ∧ Out X e}, Function.Injective f := by
    by_cases h : ∃ u ∈ U, u ∉ X
    · obtain ⟨u, huU, huX⟩ := h
      exact cutInj (hu u huU) huX (fun _ hi => hi)
    · obtain ⟨b, hb, hp⟩ := ho t ht
      apply cutInj hp hn
      intro i hi
      rcases hb i with he | hm
      · exact he.symm ▸ hi
      · by_contra hnot
        exact h ⟨b i, hm, hnot⟩
  obtain ⟨F, hF, hbal⟩ := feasible hcut Finset.univ
  obtain ⟨R, hR, hreach, hd⟩ := flow_paths Finset.univ F hbal
  exact ⟨R, fun i e he => hF e (hR i e he), fun i => hreach i (Finset.mem_univ _), hd⟩
