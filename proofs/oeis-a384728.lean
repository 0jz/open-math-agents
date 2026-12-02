import OMAStatements.S_oeis_a384728
-- Credit: @vick33, with the original statement by Sudharsan Rajendiran.
namespace OMA.ShuffleFIFOLower
open OMA.S_oeis_a384728
abbrev Bit := Fin 2
abbrev Queue := List Bit
abbrev State := Finset Queue
def alternatingBit (p : ℕ) : Bit := ⟨p % 2, Nat.mod_lt _ (by decide)⟩
def alternating {n : ℕ} (i : Fin (2*n)) : Bit := alternatingBit i.val
def popTargets : Queue → State
  | [] => {[]}
  | b::q => insert (b::q)
      (if b = alternatingBit (q.length+1) then popTargets q else ∅)
def advance (K : ℕ) (S : State) (b : Bit) : State :=
  S.biUnion fun q => if q.length < K ∧ b = alternatingBit q.length then
    popTargets (q++[b]) else ∅
def initial : State := {[]}
def acceptsFrom (K : ℕ) (S : State) (u : List Bit) : Prop :=
  [] ∈ u.foldl (advance K) S
instance (K : ℕ) (S : State) (u : List Bit) : Decidable (acceptsFrom K S u) :=
  inferInstanceAs (Decidable ([] ∈ u.foldl (advance K) S))
private structure History (u v : List Bit) : Prop where
  trace : ∃ xs ys : List ℕ,
    xs.Pairwise (· < ·) ∧ ys.Pairwise (· < ·) ∧ xs.Disjoint ys ∧
    xs.map alternatingBit = u ∧ ys.map alternatingBit = v ∧
    (∀ x∈xs, x < u.length+v.length) ∧ (∀ y∈ys, y < u.length+v.length)
private theorem History.empty : History [] [] :=
  ⟨[],[],by simp⟩
private theorem History.swap {u v : List Bit} (h : History u v) : History v u := by
  obtain ⟨xs,ys,hx,hy,hdis,hux,hvy,hlx,hly⟩ := h.trace
  exact ⟨ys,xs,hy,hx,hdis.symm,hvy,hux,
    fun y hm => by simpa [add_comm] using hly y hm,
    fun x hm => by simpa [add_comm] using hlx x hm⟩
private theorem History.pushLeft {u v : List Bit} (h : History u v) :
    History (u++[alternatingBit (u.length+v.length)]) v := by
  obtain ⟨xs,ys,hx,hy,hdis,hux,hvy,hlx,hly⟩ := h.trace
  let t := u.length+v.length
  have sx : (xs++[t]).Pairwise (· < ·) := List.pairwise_append.mpr
    ⟨hx,by simp,fun x hm b hb => by simpa [List.mem_singleton.mp hb,t] using hlx x hm⟩
  have sd : (xs++[t]).Disjoint ys := by
    refine List.disjoint_left.mpr fun x hm hy => ?_
    rcases List.mem_append.mp hm with hm|hm
    · exact (List.disjoint_left.mp hdis hm) hy
    · have he := List.mem_singleton.mp hm
      have hh := hly x hy
      dsimp [t] at he
      omega
  refine ⟨xs++[t],ys,sx,hy,sd,by simp [hux,t],hvy,?_,?_⟩
  · intro x hx
    simp only [List.length_append,List.length_singleton]
    rcases List.mem_append.mp hx with hx|hx
    · have := hlx x hx
      omega
    · have he := List.mem_singleton.mp hx
      dsimp [t] at he
      omega
  · intro y hy
    simp only [List.length_append,List.length_singleton]
    have := hly y hy
    omega
private theorem History.pushRight {u v : List Bit} (h : History u v) :
    History u (v++[alternatingBit (u.length+v.length)]) := by
  simpa [add_comm] using h.swap.pushLeft.swap
private def Compatible (u q : List Bit) : Prop :=
  ∃ v, v++q=u ∧ History u v
private theorem bit_time {u v q : List Bit} (h : v++q=u) :
    alternatingBit (u.length+v.length) = alternatingBit q.length := by
  apply Fin.ext
  change (u.length+v.length)%2=q.length%2
  rw [← h,List.length_append]
  omega
private theorem compatible_push {u q : List Bit} {b : Bit}
    (h : Compatible u q) (hb : b = alternatingBit q.length) :
    Compatible (u++[b]) (q++[b]) := by
  obtain ⟨v,hv,hh⟩ := h
  refine ⟨v,by rw [← List.append_assoc,hv],?_⟩
  simpa only [bit_time hv,← hb] using hh.pushLeft
private theorem compatible_pop {u : List Bit} {q : Queue} {b : Bit}
    (h : Compatible u (b::q)) (hb : b = alternatingBit (q.length+1)) :
    Compatible u q := by
  obtain ⟨v,hv,hh⟩ := h
  refine ⟨v++[b],by simpa [List.append_assoc] using hv,?_⟩
  simpa only [bit_time hv,List.length_cons,← hb] using hh.pushRight
private theorem compatible_popTargets {u q r : List Bit} (h : Compatible u q)
    (hr : r∈popTargets q) : Compatible u r := by
  induction q with
  | nil =>
    have : r=[] := by simpa [popTargets] using hr
    exact this ▸ h
  | cons b q ih =>
    rw [popTargets,Finset.mem_insert] at hr
    rcases hr with rfl|hr
    · exact h
    · split at hr
      next hb => exact ih (compatible_pop h hb) hr
      next => exact (Finset.notMem_empty _ hr).elim
private theorem compatible_of_mem {K : ℕ} (u : List Bit) (q : Queue)
    (hq : q∈u.foldl (advance K) initial) : Compatible u q := by
  induction u using List.reverseRecOn generalizing q with
  | nil =>
    have : q=[] := by simpa [initial] using hq
    subst q
    exact ⟨[],rfl,History.empty⟩
  | append_singleton u b ih =>
    rw [List.foldl_append] at hq
    change q ∈ advance K (u.foldl (advance K) initial) b at hq
    obtain ⟨r,hr,hq⟩ := Finset.mem_biUnion.mp hq
    split at hq
    next hc => exact compatible_popTargets (compatible_push (ih _ hr) hc.2) hq
    next => exact (Finset.notMem_empty _ hq).elim
private theorem trace_embedding {n : ℕ} {u : Fin n → Bit} {xs : List ℕ}
    (hs : xs.Pairwise (· < ·)) (hu : xs.map alternatingBit = List.ofFn u)
    (hb : ∀ x∈xs, x < 2*n) :
    ∃ f : Fin n → Fin (2*n), StrictMono f ∧ (∀ i, (f i).val ∈ xs) ∧
      ∀ i, alternating (f i)=u i := by
  have hn : xs.length=n := by
    simpa using congrArg List.length hu
  let f (i : Fin n) : Fin (2*n) :=
    ⟨xs.get (Fin.cast hn.symm i), hb _ (List.get_mem _ _)⟩
  have fm (i : Fin n) : (f i).val ∈ xs := List.get_mem _ _
  refine ⟨f,?_,fm,?_⟩
  · intro i j hij
    exact (List.pairwise_iff_get.mp hs) _ _ hij
  · intro i
    have hi : i.val < (xs.map alternatingBit).length := by simp [hn]
    have h := List.getElem_of_eq hu hi
    simpa [f,alternating,List.get_eq_getElem] using h
theorem accepted_isRoot {K n : ℕ} {u : Fin n → Bit}
    (hu : acceptsFrom K initial (List.ofFn u)) : IsRoot alternating u := by
  obtain ⟨v,hv,hh⟩ := compatible_of_mem (List.ofFn u) [] hu
  rw [List.append_nil] at hv
  obtain ⟨xs,ys,hpx,hpy,hd,hx,hy,hbx,hby⟩ := (hv ▸ hh).trace
  have hbound : (List.ofFn u).length+(List.ofFn u).length=2*n := by simp; omega
  obtain ⟨f,hf,hfx,hfu⟩ := trace_embedding hpx hx (by simpa only [hbound] using hbx)
  obtain ⟨g,hg,hgy,hgu⟩ := trace_embedding hpy hy (by simpa only [hbound] using hby)
  let S := Finset.univ.image f
  let T := Finset.univ.image g
  have hS : S.card=n := by simp [S,Finset.card_image_of_injective _ hf.injective]
  have hT : T.card=n := by simp [T,Finset.card_image_of_injective _ hg.injective]
  have fm (i : Fin n) : f i∈S := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have gm (i : Fin n) : g i∈T := Finset.mem_image_of_mem g (Finset.mem_univ _)
  refine ⟨S,T,hS,hT,Finset.disjoint_left.mpr ?_,?_,?_⟩
  · intro y hy₁ hy₂
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hy₂
    exact (List.disjoint_left.mp hd (hfx i)) (he ▸ hgy j)
  · rw [← Finset.orderEmbOfFin_unique hS fm hf]
    exact hfu
  · rw [← Finset.orderEmbOfFin_unique hT gm hg]
    exact hgu
def language (K n : ℕ) (S : State) : Finset (Fin n → Bit) :=
  Finset.univ.filter fun u => acceptsFrom K S (List.ofFn u)
def acceptedCount (K n : ℕ) : ℕ := (language K n initial).card
theorem acceptedCount_le_numRoots (K n : ℕ) :
    acceptedCount K n ≤ numRoots (alternating (n:=n)) := by
  rw [acceptedCount,←Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro u hu
  exact accepted_isRoot (Finset.mem_filter.mp hu).2
def countFrom (K : ℕ) : ℕ → State → ℕ
  | 0,S => if []∈S then 1 else 0
  | n+1,S => countFrom K n (advance K S 0) + countFrom K n (advance K S 1)
private def consEmbedding (n : ℕ) (b : Bit) :
    (Fin n → Bit) ↪ (Fin (n+1) → Bit) where
  toFun := fun u => Fin.cons (α:=fun _ => Bit) b u
  inj' := fun _ _ h => funext fun i => by simpa using congrFun h i.succ
private theorem cons_mem_language (K n : ℕ) (S : State) (b : Bit) (u : Fin n → Bit) :
    consEmbedding n b u ∈ language K (n+1) S ↔
      u ∈ language K n (advance K S b) := by
  unfold language
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  change acceptsFrom K S (List.ofFn (Fin.cons (α:=fun _ => Bit) b u)) ↔
    acceptsFrom K (advance K S b) (List.ofFn u)
  simp only [acceptsFrom,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.foldl_cons]
private theorem language_succ (K n : ℕ) (S : State) :
    language K (n+1) S =
      (language K n (advance K S 0)).map (consEmbedding n 0) ∪
      (language K n (advance K S 1)).map (consEmbedding n 1) := by
  ext u
  rw [Finset.mem_union,Finset.mem_map,Finset.mem_map]
  constructor
  · intro hu
    let tail := fun i : Fin n => u i.succ
    have hc : consEmbedding n (u 0) tail = u := by
      exact Fin.cons_self_tail u
    rcases (by decide : ∀ b : Bit, b=0 ∨ b=1) (u 0) with h|h
    · rw [h] at hc
      exact Or.inl ⟨tail,(cons_mem_language ..).mp (hc ▸ hu),hc⟩
    · rw [h] at hc
      exact Or.inr ⟨tail,(cons_mem_language ..).mp (hc ▸ hu),hc⟩
  · rintro (⟨tail,h,he⟩|⟨tail,h,he⟩)
    · exact he ▸ (cons_mem_language ..).mpr h
    · exact he ▸ (cons_mem_language ..).mpr h
private theorem language_disjoint (K n : ℕ) (S : State) :
    Disjoint ((language K n (advance K S 0)).map (consEmbedding n 0))
      ((language K n (advance K S 1)).map (consEmbedding n 1)) := by
  refine Finset.disjoint_left.mpr fun w h₀ h₁ => ?_
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp h₀
  obtain ⟨v,_,he⟩ := Finset.mem_map.mp h₁
  have hh := congrFun he 0
  change Fin.cons (α:=fun _ => Bit) 1 v 0 = Fin.cons (α:=fun _ => Bit) 0 u 0 at hh
  rw [Fin.cons_zero,Fin.cons_zero] at hh
  exact (by decide : (1:Bit)≠0) hh
theorem countFrom_eq_card (K n : ℕ) (S : State) :
    countFrom K n S = (language K n S).card := by
  induction n generalizing S with
  | zero =>
    by_cases h : []∈S <;> simp [countFrom,language,acceptsFrom,h]
  | succ n ih =>
    rw [countFrom,language_succ,Finset.card_union_of_disjoint (language_disjoint K n S),
      Finset.card_map,Finset.card_map,ih,ih]
theorem countFrom_initial_le_numRoots (K n : ℕ) :
    countFrom K n initial ≤ numRoots (alternating (n:=n)) := by
  rw [countFrom_eq_card]
  exact acceptedCount_le_numRoots K n
private theorem advance_mono (K : ℕ) {S T : State} (h : S⊆T) (b : Bit) :
    advance K S b ⊆ advance K T b := by
  intro q hq
  obtain ⟨r,hr,hq⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_biUnion.mpr ⟨r,h hr,hq⟩
private theorem countFrom_mono (K n : ℕ) {S T : State} (h : S⊆T) :
    countFrom K n S ≤ countFrom K n T := by
  induction n generalizing S T with
  | zero =>
    by_cases hS : []∈S
    · simp [countFrom,hS,h hS]
    · simp [countFrom,hS]
  | succ n ih =>
    simp only [countFrom]
    exact Nat.add_le_add (ih (advance_mono K h 0)) (ih (advance_mono K h 1))
def graphCount {α : Type} (edge : α → Bit → Option α) (final : α → Bool) : ℕ → α → ℕ
  | 0,i => if final i then 1 else 0
  | n+1,i => ((edge i 0).elim 0 (graphCount edge final n)) +
    ((edge i 1).elim 0 (graphCount edge final n))
theorem graphCount_le_countFrom {α : Type} (K n : ℕ)
    (edge : α → Bit → Option α) (final : α → Bool) (queues : α → State)
    (edge_sound : ∀ i b j, edge i b=some j → queues j ⊆ advance K (queues i) b)
    (final_sound : ∀ i, final i=true → []∈queues i) (i : α) :
    graphCount edge final n i ≤ countFrom K n (queues i) := by
  induction n generalizing i with
  | zero =>
    by_cases h : final i=true
    · simp [graphCount,countFrom,h,final_sound i h]
    · simp [graphCount,h]
  | succ n ih =>
    have step (b : Bit) :
        (edge i b).elim 0 (graphCount edge final n) ≤ countFrom K n (advance K (queues i) b) := by
      cases h : edge i b with
      | none => exact Nat.zero_le _
      | some j => exact (ih j).trans (countFrom_mono K n (edge_sound i b j h))
    exact Nat.add_le_add (step 0) (step 1)
theorem graphCount_le_numRoots {α : Type} (K n : ℕ)
    (edge : α → Bit → Option α) (final : α → Bool) (queues : α → State)
    (edge_sound : ∀ i b j, edge i b=some j → queues j ⊆ advance K (queues i) b)
    (final_sound : ∀ i, final i=true → []∈queues i) (start : α)
    (initial_sound : queues start ⊆ initial) :
    graphCount edge final n start ≤ numRoots (alternating (n:=n)) :=
  (graphCount_le_countFrom K n edge final queues edge_sound final_sound start).trans
    ((countFrom_mono K n initial_sound).trans (countFrom_initial_le_numRoots K n))
def successorWeight {α : Type} (edge : α → Bit → Option α)
    (weight : α → ℕ) (i : α) : ℕ :=
  (edge i 0).elim 0 weight + (edge i 1).elim 0 weight
theorem scaled_graph_count_lower {α : Type} (edge : α → Bit → Option α)
    (final : α → Bool) (p q unit : ℕ) (weights : ℕ → α → ℕ)
    (base : ∀ i, weights 0 i ≤ if final i then unit else 0)
    (step : ∀ n i, p * weights (n+1) i ≤ q * successorWeight edge (weights n) i)
    (n : ℕ) (i : α) :
    p^n * weights n i ≤ unit * q^n * graphCount edge final n i := by
  induction n generalizing i with
  | zero =>
    have h := base i
    by_cases hfin : final i=true <;> simpa [graphCount,hfin] using h
  | succ n ih =>
    have edge_bound (b : Bit) :
        p^n * (edge i b).elim 0 (weights n) ≤
          unit*q^n * (edge i b).elim 0 (graphCount edge final n) := by
      cases h : edge i b with
      | none => simp
      | some j => exact ih j
    have sum_bound : p^n * successorWeight edge (weights n) i ≤
        unit*q^n * graphCount edge final (n+1) i := by
      simpa only [successorWeight,graphCount,mul_add] using
        Nat.add_le_add (edge_bound 0) (edge_bound 1)
    calc
      _ = p^n * (p * weights (n+1) i) := by rw [pow_succ,mul_assoc]
      _ ≤ p^n * (q * successorWeight edge (weights n) i) := Nat.mul_le_mul_left _ (step n i)
      _ = q * (p^n * successorWeight edge (weights n) i) := by ac_rfl
      _ ≤ q * (unit*q^n * graphCount edge final (n+1) i) :=
        Nat.mul_le_mul_left _ sum_bound
      _ = _ := by rw [pow_succ]; ac_rfl
theorem weighted_graph_le_numRoots {α : Type} (K n : ℕ)
    (edge : α → Bit → Option α) (final : α → Bool) (queues : α → State)
    (edge_sound : ∀ i b j, edge i b=some j → queues j ⊆ advance K (queues i) b)
    (final_sound : ∀ i, final i=true → []∈queues i) (start : α)
    (initial_sound : queues start ⊆ initial)
    (p q unit : ℕ) (hu : 0 < unit) (weights : ℕ → α → ℕ)
    (base : ∀ i, weights 0 i ≤ if final i then unit else 0)
    (step : ∀ m i, p * weights (m+1) i ≤ q * successorWeight edge (weights m) i)
    (enough : unit ≤ weights n start) :
    p^n ≤ q^n * numRoots (alternating (n:=n)) := by
  have h := scaled_graph_count_lower edge final p q unit weights base step n start
  have h' := (Nat.mul_le_mul_left (p^n) enough).trans h
  rw [mul_comm (p^n), mul_assoc unit] at h'
  exact (Nat.le_of_mul_le_mul_left h' hu).trans (Nat.mul_le_mul_left _
    (graphCount_le_numRoots K n edge final queues edge_sound final_sound start initial_sound))
def suffix (u : List Bit) (l : ℕ) : List Bit := u.drop (u.length-l)
def decodeWidths (u : List Bit) (M : Finset ℕ) : State :=
  M.image (suffix u)
private theorem suffix_zero (u : List Bit) : suffix u 0=[] := by simp [suffix]
private theorem suffix_length {u : List Bit} {l : ℕ} (h : l≤u.length) :
    (suffix u l).length=l := by
  simp only [suffix,List.length_drop]
  omega
private theorem suffix_push {u : List Bit} {l : ℕ} (h : l≤u.length) (b : Bit) :
    suffix (u++[b]) (l+1)=suffix u l++[b] := by
  unfold suffix
  simp only [List.length_append,List.length_singleton]
  rw [show u.length+1-(l+1)=u.length-l by omega,List.drop_append,
    show u.length-l-u.length=0 by omega,List.drop_zero]
private theorem suffix_pop {u : List Bit} {l : ℕ} (h : l+1≤u.length) :
    (suffix u (l+1)).tail=suffix u l := by
  simp only [suffix,List.tail_drop]
  congr 1
  omega
private theorem suffix_suffix {u : List Bit} {K l : ℕ} (h : l≤K) :
    suffix (suffix u K) l=suffix u l := by
  simp only [suffix,List.length_drop,List.drop_drop]
  congr 1
  omega
def popWidths (u : List Bit) : ℕ → Finset ℕ
  | 0 => {0}
  | l+1 => insert (l+1) (if (suffix u (l+1)).head?=some (alternatingBit (l+1))
      then popWidths u l else ∅)
private theorem popWidths_le (u : List Bit) {l r : ℕ} (h : r∈popWidths u l) : r≤l := by
  induction l with
  | zero =>
    have : r=0 := by simpa [popWidths] using h
    omega
  | succ l ih =>
    rw [popWidths,Finset.mem_insert] at h
    rcases h with rfl|h
    · exact le_rfl
    · split at h
      · exact (ih h).trans (Nat.le_succ _)
      · exact (Finset.notMem_empty _ h).elim
theorem decode_popWidths (u : List Bit) {l : ℕ} (hl : l≤u.length) :
    decodeWidths u (popWidths u l)=popTargets (suffix u l) := by
  induction l with
  | zero => simp [decodeWidths,popWidths,suffix_zero,popTargets]
  | succ l ih =>
    have hlen := suffix_length hl
    have hh := suffix_pop hl
    cases he : suffix u (l+1) with
    | nil => simp [he] at hlen
    | cons b q =>
      have hq : q.length=l := by simpa [he] using hlen
      have hs : suffix u l=q := by simpa [he] using hh.symm
      unfold decodeWidths at *
      rw [popWidths,Finset.image_insert,he,popTargets,hq]
      have hrec : Finset.image (suffix u) (popWidths u l)=popTargets q :=
        (ih (by omega)).trans (congrArg popTargets hs)
      by_cases hg : b=alternatingBit (l+1) <;> simp [hg,hrec]
def advanceWidths (K : ℕ) (u : List Bit) (M : Finset ℕ) (b : Bit) : Finset ℕ :=
  M.biUnion fun l => if l < K ∧ b=alternatingBit l then popWidths (u++[b]) (l+1) else ∅
theorem decode_advanceWidths (K : ℕ) (u : List Bit) (M : Finset ℕ) (b : Bit)
    (bounds : ∀ l∈M, l≤u.length) :
    decodeWidths (u++[b]) (advanceWidths K u M b) =
      advance K (decodeWidths u M) b := by
  unfold decodeWidths advanceWidths advance
  rw [Finset.biUnion_image,Finset.image_biUnion]
  apply Finset.biUnion_congr rfl
  intro l hl
  have hb := bounds l hl
  rw [suffix_length hb,←suffix_push hb b]
  split
  · exact decode_popWidths (u++[b]) (by simp; omega)
  · simp
theorem decode_compact_advance (K : ℕ) (u : List Bit) (M : Finset ℕ) (b : Bit)
    (bounds : ∀ l∈M, l≤u.length) :
    decodeWidths (suffix (u++[b]) K) (advanceWidths K u M b) =
      advance K (decodeWidths u M) b := by
  rw [←decode_advanceWidths K u M b bounds]
  unfold decodeWidths
  apply Finset.image_congr
  intro l hl
  obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hl
  split at hr
  next hc => exact suffix_suffix ((popWidths_le _ hr).trans (by omega))
  next => exact (Finset.notMem_empty _ hr).elim
theorem decode_accepted_iff_zero_width (u : List Bit) (M : Finset ℕ)
    (bounds : ∀ l∈M, l≤u.length) : []∈decodeWidths u M ↔ 0∈M := by
  constructor
  · intro hm
    obtain ⟨l,hl,he⟩ := Finset.mem_image.mp hm
    have hz := congrArg List.length he
    rw [suffix_length (bounds l hl),List.length_nil] at hz
    exact hz ▸ hl
  · intro hm
    exact Finset.mem_image.mpr ⟨0,hm,suffix_zero u⟩
def popMask (u : List Bit) : ℕ → Finset ℕ → Finset ℕ
  | 0,M => M
  | l+1,M => popMask u l
      (if l+1∈M ∧ (suffix u (l+1)).head?=some (alternatingBit (l+1))
        then insert l M else M)
private theorem active_mem_popWidths (u : List Bit) (l : ℕ) : l∈popWidths u l := by
  cases l <;> simp [popWidths]
theorem mem_popMask (u : List Bit) (K : ℕ) (M : Finset ℕ) (r : ℕ) :
    r∈popMask u K M ↔ r∈M ∨ ∃ l∈M, l≤K ∧ r∈popWidths u l := by
  induction K generalizing M with
  | zero =>
    simp only [popMask,nonpos_iff_eq_zero]
    constructor
    · exact Or.inl
    · rintro (hr|⟨l,hl,rfl,hr⟩)
      · exact hr
      · have : r=0 := by simpa [popWidths] using hr
        exact this ▸ hl
  | succ k ih =>
    by_cases h : k+1∈M ∧ (suffix u (k+1)).head?=some (alternatingBit (k+1))
    · have hpop : popWidths u (k+1)=insert (k+1) (popWidths u k) := by
        simp only [popWidths,if_pos h.2]
      simp only [popMask,if_pos h,ih,Finset.mem_insert]
      constructor
      · rintro ((he|hr)|⟨l,(he|hl),hle,hr⟩)
        · subst r
          exact Or.inr ⟨k+1,h.1,le_rfl,by
            rw [hpop]
            exact Finset.mem_insert_of_mem (active_mem_popWidths u k)⟩
        · exact Or.inl hr
        · subst l
          exact Or.inr ⟨k+1,h.1,le_rfl,by rw [hpop]; exact Finset.mem_insert_of_mem hr⟩
        · exact Or.inr ⟨l,hl,by omega,hr⟩
      · rintro (hr|⟨l,hl,hle,hr⟩)
        · exact Or.inl (Or.inr hr)
        · by_cases he : l=k+1
          · subst l
            rw [hpop,Finset.mem_insert] at hr
            rcases hr with rfl|hr
            · exact Or.inl (Or.inr h.1)
            · exact Or.inr ⟨k,Or.inl rfl,le_rfl,hr⟩
          · exact Or.inr ⟨l,Or.inr hl,by omega,hr⟩
    · simp only [popMask,if_neg h,ih]
      constructor
      · rintro (hr|⟨l,hl,hle,hr⟩)
        · exact Or.inl hr
        · exact Or.inr ⟨l,hl,by omega,hr⟩
      · rintro (hr|⟨l,hl,hle,hr⟩)
        · exact Or.inl hr
        · by_cases he : l=k+1
          · subst l
            have hn : ¬((suffix u (k+1)).head?=some (alternatingBit (k+1))) := fun hc => h ⟨hl,hc⟩
            have : r=k+1 := by simpa [popWidths,hn] using hr
            exact Or.inl (this ▸ hl)
          · exact Or.inr ⟨l,hl,by omega,hr⟩
private def pushedMask (K : ℕ) (M : Finset ℕ) (b : Bit) : Finset ℕ :=
  (M.filter fun l => l<K ∧ b=alternatingBit l).image (·+1)
theorem descending_advanceWidths (K : ℕ) (u : List Bit) (M : Finset ℕ) (b : Bit) :
    popMask (u++[b]) K (pushedMask K M b) = advanceWidths K u M b := by
  have pushes (r : ℕ) : r∈pushedMask K M b ↔
      ∃ l∈M, l<K ∧ b=alternatingBit l ∧ l+1=r := by
    simp [pushedMask,and_assoc]
  ext r
  constructor
  · intro hm
    rw [mem_popMask] at hm
    rcases hm with he|⟨d,hd,_,hr⟩
    · obtain ⟨l,hl,hk,hb,rfl⟩ := (pushes r).mp he
      apply Finset.mem_biUnion.mpr
      exact ⟨l,hl,by simpa only [if_pos (show l<K ∧ b=alternatingBit l from ⟨hk,hb⟩)] using active_mem_popWidths (u++[b]) (l+1)⟩
    · obtain ⟨l,hl,hk,hb,rfl⟩ := (pushes d).mp hd
      exact Finset.mem_biUnion.mpr ⟨l,hl,by simpa only [if_pos (show l<K ∧ b=alternatingBit l from ⟨hk,hb⟩)] using hr⟩
  · intro hr
    obtain ⟨l,hl,hh⟩ := Finset.mem_biUnion.mp hr
    split at hh
    next hc => exact (mem_popMask _ _ _ _).mpr (Or.inr
      ⟨l+1,(pushes _).mpr ⟨l,hl,hc.1,hc.2,rfl⟩,by omega,hh⟩)
    next => exact (Finset.notMem_empty _ hh).elim
structure WidthState where
  word : List Bit
  mask : Finset ℕ
namespace WidthState
def valid (S : WidthState) : Prop := ∀ l∈S.mask, l≤S.word.length
def initial : WidthState := ⟨[],{0}⟩
def advance (K : ℕ) (S : WidthState) (b : Bit) : WidthState :=
  let word := S.word++[b]
  let M := popMask word K (pushedMask K S.mask b)
  ⟨suffix word (M.sup id),M⟩
def decode (S : WidthState) : State := decodeWidths S.word S.mask
theorem initial_valid : initial.valid := by simp [initial,valid]
theorem decode_initial : initial.decode = OMA.ShuffleFIFOLower.initial := by
  simp [decode,decodeWidths,initial,OMA.ShuffleFIFOLower.initial,suffix_zero]
private theorem advance_bound (K : ℕ) {S : WidthState} (hv : S.valid) (b : Bit) :
    ∀ l∈(S.advance K b).mask, l ≤ (S.word++[b]).length := by
  intro l hl
  change l ∈ popMask (S.word++[b]) K (pushedMask K S.mask b) at hl
  rw [descending_advanceWidths] at hl
  obtain ⟨q,hq,hb⟩ := Finset.mem_biUnion.mp hl
  split at hb
  · have := hv q hq
    have := popWidths_le _ hb
    simp
    omega
  · exact (Finset.notMem_empty _ hb).elim
theorem advance_valid (K : ℕ) {S : WidthState} (hv : S.valid) (b : Bit) :
    (S.advance K b).valid := by
  let M := (S.advance K b).mask
  have hb : M.sup id ≤ (S.word++[b]).length := Finset.sup_le (advance_bound K hv b)
  intro l hl
  change l≤(suffix (S.word++[b]) (M.sup id)).length
  rw [suffix_length hb]
  exact Finset.le_sup (f:=id) hl
theorem decode_advance (K : ℕ) {S : WidthState} (hv : S.valid) (b : Bit) :
    (S.advance K b).decode = OMA.ShuffleFIFOLower.advance K S.decode b := by
  let M := (S.advance K b).mask
  change decodeWidths (suffix (S.word++[b]) (M.sup id)) M =
    OMA.ShuffleFIFOLower.advance K S.decode b
  have htrim : decodeWidths (suffix (S.word++[b]) (M.sup id)) M =
      decodeWidths (S.word++[b]) M := by
    unfold decodeWidths
    apply Finset.image_congr
    intro l hl
    exact suffix_suffix (Finset.le_sup (f:=id) hl)
  rw [htrim]
  change decodeWidths (S.word++[b]) (popMask (S.word++[b]) K (pushedMask K S.mask b)) =
    OMA.ShuffleFIFOLower.advance K S.decode b
  rw [descending_advanceWidths,decode_advanceWidths K S.word S.mask b hv]
  rfl
def countFrom (K : ℕ) : ℕ → WidthState → ℕ
  | 0,S => if 0∈S.mask then 1 else 0
  | n+1,S => countFrom K n (S.advance K 0) + countFrom K n (S.advance K 1)
theorem countFrom_eq (K n : ℕ) {S : WidthState} (hv : S.valid) :
    countFrom K n S = OMA.ShuffleFIFOLower.countFrom K n S.decode := by
  induction n generalizing S with
  | zero =>
    simp only [countFrom,OMA.ShuffleFIFOLower.countFrom,
      decode,decode_accepted_iff_zero_width _ _ hv]
  | succ n ih =>
    rw [countFrom,OMA.ShuffleFIFOLower.countFrom,ih (advance_valid K hv 0),
      ih (advance_valid K hv 1),decode_advance K hv 0,decode_advance K hv 1]
theorem initialCount_le_numRoots (K n : ℕ) :
    countFrom K n initial ≤ numRoots (alternating (n:=n)) := by
  rw [countFrom_eq K n initial_valid,decode_initial]
  exact countFrom_initial_le_numRoots K n
end WidthState
theorem reachable_final_of_rank {α : Type} (edge : α → Bit → Option α)
    (final live : α → Bool) (rank : α → ℕ)
    (progress : ∀ i, live i=true → final i=true ∨
      ∃ b j, edge i b=some j ∧ live j=true ∧ rank j<rank i)
    (i : α) (hi : live i=true) :
    ∃ d≤rank i, 0<graphCount edge final d i := by
  rcases progress i hi with hf|⟨b,j,he,hj,hlt⟩
  · exact ⟨0,Nat.zero_le _,by simp [graphCount,hf]⟩
  · obtain ⟨d,hd,hpos⟩ := reachable_final_of_rank edge final live rank progress j hj
    refine ⟨d+1,by omega,?_⟩
    rcases (by decide : ∀ b : Bit, b=0 ∨ b=1) b with rfl|rfl <;>
      simp only [graphCount,he,Option.elim_some] <;> omega
termination_by rank i
def windowCount {α : Type} (edge : α → Bit → Option α) (final : α → Bool)
    (M n : ℕ) (i : α) : ℕ :=
  ∑ d ∈ Finset.range (M+1), graphCount edge final (n+d) i
private theorem windowCount_succ {α : Type} (edge : α → Bit → Option α)
    (final : α → Bool) (M n : ℕ) (i : α) :
    windowCount edge final M (n+1) i = successorWeight edge (windowCount edge final M n) i := by
  have he (d : ℕ) : graphCount edge final (n+1+d) i =
      successorWeight edge (graphCount edge final (n+d)) i := by
    rw [show n+1+d=n+d+1 by omega]
    rfl
  simp only [windowCount,he,successorWeight,Finset.sum_add_distrib]
  cases edge i 0 <;> cases edge i 1 <;> simp [windowCount]
theorem stationary_graph_growth {α : Type}
    (edge : α → Bit → Option α) (final : α → Bool) (weight : α → ℕ)
    (p q U M : ℕ) (bounded : ∀ i, weight i≤U)
    (local_bound : ∀ i, p*weight i ≤ q*successorWeight edge weight i)
    (reach : ∀ i, 0<weight i → ∃ d≤M, 0<graphCount edge final d i)
    (n : ℕ) (i : α) :
    p^n * weight i ≤ U * q^n * windowCount edge final M n i := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero,one_mul,mul_one]
    by_cases h : weight i=0
    · simp [h]
    · obtain ⟨d,hd,hpos⟩ := reach i (by omega)
      have hd' : d ∈ Finset.range (M+1) := Finset.mem_range.mpr (by omega)
      have hsum : graphCount edge final d i ≤ windowCount edge final M 0 i := by
        simpa [windowCount] using
          (Finset.single_le_sum (f:=fun d => graphCount edge final d i) (fun _ _ => Nat.zero_le _) hd')
      exact (bounded i).trans (Nat.le_mul_of_pos_right _ (hpos.trans_le hsum))
  | succ n ih =>
    have edge_bound (b : Bit) :
        p^n * (edge i b).elim 0 weight ≤
          U*q^n * (edge i b).elim 0 (windowCount edge final M n) := by
      cases h : edge i b with
      | none => simp
      | some j => exact ih j
    have sum_bound : p^n * successorWeight edge weight i ≤
        U*q^n * windowCount edge final M (n+1) i := by
      simpa only [windowCount_succ,successorWeight,mul_add] using
        Nat.add_le_add (edge_bound 0) (edge_bound 1)
    calc
      _ = p^n*(p*weight i) := by rw [pow_succ,mul_assoc]
      _ ≤ p^n*(q*successorWeight edge weight i) := Nat.mul_le_mul_left _ (local_bound i)
      _ = q*(p^n*successorWeight edge weight i) := by ac_rfl
      _ ≤ q*(U*q^n*windowCount edge final M (n+1) i) := Nat.mul_le_mul_left _ sum_bound
      _ = _ := by rw [pow_succ]; ac_rfl
theorem stationary_root_growth {α : Type} (K : ℕ)
    (edge : α → Bit → Option α) (final live : α → Bool) (rank : α → ℕ)
    (queues : α → State)
    (edge_sound : ∀ i b j, edge i b=some j → queues j ⊆ advance K (queues i) b)
    (final_sound : ∀ i, final i=true → []∈queues i)
    (start : α) (initial_sound : queues start ⊆ initial)
    (weight : α → ℕ) (p q U M : ℕ) (bounded : ∀ i, weight i≤U)
    (local_bound : ∀ i, p*weight i ≤ q*successorWeight edge weight i)
    (rank_bound : ∀ i, 0<weight i → live i=true ∧ rank i≤M)
    (progress : ∀ i, live i=true → final i=true ∨
      ∃ b j, edge i b=some j ∧ live j=true ∧ rank j<rank i)
    (n : ℕ) :
    p^n * weight start ≤ U*q^n *
      ∑ d ∈ Finset.range (M+1), numRoots (alternating (n:=n+d)) := by
  have reach (i : α) (hi : 0<weight i) : ∃ d≤M, 0<graphCount edge final d i := by
    obtain ⟨hd,hM⟩ := rank_bound i hi
    obtain ⟨d,hdr,hpos⟩ := reachable_final_of_rank edge final live rank progress i hd
    exact ⟨d,hdr.trans hM,hpos⟩
  apply (stationary_graph_growth edge final weight p q U M bounded local_bound reach n start).trans
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum fun d _ =>
    graphCount_le_numRoots K (n+d) edge final queues edge_sound final_sound start initial_sound
end OMA.ShuffleFIFOLower
namespace OMA.ShuffleFIFOLower.Table
open OMA.S_oeis_a384728
structure Row where
  code : ℕ
  zero : ℕ
  one : ℕ
  weight : ℕ
  rankCode : ℕ
  deriving Inhabited
def unpack (K c : ℕ) : WidthState :=
  let M := (Finset.range (K+1)).filter (fun i => c.testBit i)
  let L := M.sup id
  ⟨(List.range L).map fun i => if c.testBit (K+1+(L-1-i)) then 1 else 0,M⟩
theorem unpack_valid (K c : ℕ) : (unpack K c).valid := by
  intro l hl
  simp only [unpack,List.length_map,List.length_range]
  exact Finset.le_sup (f:=id) hl
abbrev Rows (N : ℕ) := Fin N → Row
variable {N : ℕ} (T : Rows N)
def target (i : Fin N) (b : Bit) : Option (Fin N) :=
  let j := if b=0 then (T i).zero else (T i).one
  if h : j<N then some ⟨j,h⟩ else none
def width (K : ℕ) (i : Fin N) : WidthState := unpack K (T i).code
def weight (i : Fin N) : ℕ := (T i).weight
def final (K : ℕ) (i : Fin N) : Bool := decide (0∈(width T K i).mask)
def live (i : Fin N) : Bool := decide (0<(T i).rankCode)
def rank (i : Fin N) : ℕ := (T i).rankCode-1
def transitionOK (K : ℕ) (i : Fin N) (b : Bit) : Bool :=
  match target T i b with
  | none => true
  | some j =>
    let S := (width T K i).advance K b
    let V := width T K j
    decide (S.word=V.word ∧ S.mask=V.mask)
def lowerRankOK (i : Fin N) (b : Bit) : Bool :=
  match target T i b with
  | none => false
  | some j => live T j && decide (rank T j<rank T i)
def checkRow (K p q U M : ℕ) (i : Fin N) : Bool :=
  transitionOK T K i 0 && transitionOK T K i 1 &&
  decide (weight T i≤U) &&
  decide (p*weight T i ≤ q*successorWeight (target T) (weight T) i) &&
  decide (0<weight T i → live T i=true ∧ rank T i≤M) &&
  (!live T i || final T K i || lowerRankOK T i 0 || lowerRankOK T i 1)
private theorem before_decode {S V : WidthState}
    (hw : S.word=V.word) (hm : S.mask=V.mask) : S=V := by
  cases S
  cases V
  simp_all
private theorem target_ok {K : ℕ} {i j : Fin N} {b : Bit}
    (check : transitionOK T K i b=true) (ht : target T i b=some j) :
    (width T K j).decode ⊆ advance K (width T K i).decode b := by
  have check' : ((width T K i).advance K b).word=(width T K j).word ∧
      ((width T K i).advance K b).mask=(width T K j).mask := by
    simpa [transitionOK,ht] using check
  have hv : (width T K i).valid := unpack_valid K (T i).code
  rw [← WidthState.decode_advance K hv b,before_decode check'.1 check'.2]
private theorem lowerRank_ok {i : Fin N} {b : Bit}
    (h : lowerRankOK T i b=true) :
    ∃ j, target T i b=some j ∧ live T j=true ∧ rank T j<rank T i := by
  unfold lowerRankOK at h
  split at h
  next => contradiction
  next j htarget =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨j,htarget,h.1,h.2⟩
theorem checked_stationary_root_growth (K p q U M : ℕ) (start : Fin N)
    (initial_check : width T K start=WidthState.initial)
    (checks : ∀ i, checkRow T K p q U M i=true) (n : ℕ) :
    p^n * weight T start ≤ U*q^n *
      ∑ d ∈ Finset.range (M+1), numRoots (alternating (n:=n+d)) := by
  have checks' (i : Fin N) :
      transitionOK T K i 0=true ∧ transitionOK T K i 1=true ∧
      weight T i≤U ∧ p*weight T i≤q*successorWeight (target T) (weight T) i ∧
      (0<weight T i → live T i=true ∧ rank T i≤M) ∧
      (!live T i || final T K i || lowerRankOK T i 0 || lowerRankOK T i 1)=true := by
    have h := checks i
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at h
    tauto
  have edge_sound (i : Fin N) (b : Bit) (j : Fin N) (he : target T i b=some j) :
      (width T K j).decode ⊆ advance K (width T K i).decode b := by
    rcases (by decide : ∀ b : Bit, b=0 ∨ b=1) b with rfl|rfl
    · exact target_ok T (checks' i).1 he
    · exact target_ok T (checks' i).2.1 he
  have final_sound (i : Fin N) (hf : final T K i=true) : []∈(width T K i).decode :=
    (decode_accepted_iff_zero_width _ _ (unpack_valid K (T i).code)).mpr (of_decide_eq_true hf)
  have initial_sound : (width T K start).decode ⊆ initial := by
    rw [initial_check,WidthState.decode_initial]
  have progress (i : Fin N) (hl : live T i=true) : final T K i=true ∨
      ∃ b j, target T i b=some j ∧ live T j=true ∧ rank T j<rank T i := by
    have hp := (checks' i).2.2.2.2.2
    rw [hl,Bool.not_true,Bool.false_or] at hp
    simp only [Bool.or_eq_true] at hp
    rcases hp with (hf|h₀)|h₁
    · exact Or.inl hf
    · obtain ⟨j,hj,hjl,hjr⟩ := lowerRank_ok T h₀
      exact Or.inr ⟨0,j,hj,hjl,hjr⟩
    · obtain ⟨j,hj,hjl,hjr⟩ := lowerRank_ok T h₁
      exact Or.inr ⟨1,j,hj,hjl,hjr⟩
  exact stationary_root_growth K (target T) (final T K) (live T) (rank T)
    (fun i => (width T K i).decode) edge_sound final_sound start initial_sound
    (weight T) p q U M (fun i => (checks' i).2.2.1) (fun i => (checks' i).2.2.2.1)
    (fun i => (checks' i).2.2.2.2.1) progress n
end OMA.ShuffleFIFOLower.Table
namespace OMA.ShuffleStationaryCompare
private theorem powers_dominate {A D : ℕ} (hD : 0<D) (hAD : D<A) (C R : ℕ) :
    ∃ t≥R, C*D^t < A^t := by
  have lower (t : ℕ) : D^t*(D+t)≤D*A^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : D*(D+(t+1)) ≤ A*(D+t) := calc
        _ = D*(D+t)+D := by ring
        _ ≤ D*(D+t)+(D+t) := Nat.add_le_add_left (Nat.le_add_right D t) _
        _ = (D+1)*(D+t) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      calc
        _ = D^t*(D*(D+(t+1))) := by rw [pow_succ,mul_assoc]
        _ ≤ D^t*(A*(D+t)) := Nat.mul_le_mul_left _ hstep
        _ = A*(D^t*(D+t)) := by ac_rfl
        _ ≤ A*(D*A^t) := Nat.mul_le_mul_left _ ih
        _ = D*(A^t*A) := by ac_rfl
        _ = _ := by rw [pow_succ]
  let t := C*D+R
  have h := lower t
  have hscale : D*(D^t*(C+1)) ≤ D*A^t := calc
    _ = D^t*(D+C*D) := by ring
    _ ≤ D^t*(D+t) := Nat.mul_le_mul_left _ (by dsimp [t]; omega)
    _ ≤ _ := h
  have hpos : 0<D^t := pow_pos hD _
  refine ⟨t,by dsimp [t]; omega,?_⟩
  apply lt_of_lt_of_le _ (Nat.le_of_mul_le_mul_left hscale hD)
  rw [Nat.mul_add,mul_one,mul_comm (D^t) C]
  omega
theorem exists_block_from_window_growth (f : ℕ → ℕ) {p q U M w L B : ℕ}
    (hq : 0<q) (hw : 0<w) (hL : 0<L) (hB : 0<B)
    (rate : q^L * B < p^L)
    (growth : ∀ n : ℕ, p^n*w ≤ U*q^n * ∑ d ∈ Finset.range (M+1), f (n+d))
    (N : ℕ) :
    ∃ n ≥ N, B^((n+L-1)/L) < f n := by
  by_contra hnot
  have hcap (n : ℕ) (hn : N≤n) : f n ≤ B^((n+L-1)/L) := by
    exact Nat.le_of_not_gt (fun h => hnot ⟨n,hn,h⟩)
  let A := p^L
  let D := q^L*B
  let C := U*(M+1)*B^(M+1)
  have hD : 0<D := Nat.mul_pos (pow_pos hq _) hB
  obtain ⟨t,ht,hextra⟩ := powers_dominate hD rate C N
  have hsum : (∑ d ∈ Finset.range (M+1), f (L*t+d)) ≤ (M+1)*B^(t+M+1) := by
    calc
      _ ≤ ∑ _d ∈ Finset.range (M+1), B^(t+M+1) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd' : d≤M := by have := Finset.mem_range.mp hd; omega
        have hx : N ≤ L*t+d := ht.trans ((Nat.le_mul_of_pos_left t hL).trans (Nat.le_add_right _ _))
        apply (hcap _ hx).trans
        apply Nat.pow_le_pow_right hB
        have hnum : L*t+d+L-1 ≤ L*(t+M+1) := calc
          _ ≤ L*t+M+L := by omega
          _ ≤ L*t+L*M+L := Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.le_mul_of_pos_left M hL) _) _
          _ = _ := by ring
        exact (Nat.div_le_div_right hnum).trans_eq (Nat.mul_div_cancel_left _ hL)
      _ = _ := by simp
  have hmul : A^t*w≤C*D^t := calc
    _ = p^(L*t)*w := by rw [pow_mul]
    _ ≤ U*q^(L*t)*(∑ d ∈ Finset.range (M+1), f (L*t+d)) := growth _
    _ ≤ U*q^(L*t)*((M+1)*B^(t+M+1)) := Nat.mul_le_mul_left _ hsum
    _ = _ := by
      dsimp [C,D]
      rw [pow_mul,show t+M+1=t+(M+1) by omega,pow_add,mul_pow]
      ring
  exact (not_lt_of_ge ((Nat.le_mul_of_pos_right (A^t) hw).trans hmul)) hextra
theorem exists_power_gap_from_window_growth (f : ℕ → ℕ) {p q U M w L B : ℕ}
    (hq : 0<q) (hw : 0<w) (hL : 0<L) (hB : 0<B)
    (rate : q^L * B < p^L)
    (growth : ∀ n : ℕ, p^n*w ≤ U*q^n * ∑ d ∈ Finset.range (M+1), f (n+d))
    (N : ℕ) :
    ∃ n ≥ N, B^n < (f n)^L := by
  obtain ⟨n,hn,hh⟩ := exists_block_from_window_growth f hq hw hL hB rate growth N
  refine ⟨n,hn,?_⟩
  have hdiv := Nat.div_add_mod (n+L-1) L
  have hmod := Nat.mod_lt (n+L-1) hL
  have hm : n ≤ L*((n+L-1)/L) := by omega
  calc
    B^n ≤ B^(L*((n+L-1)/L)) := Nat.pow_le_pow_right hB hm
    _ = (B^((n+L-1)/L))^L := by rw [←pow_mul,mul_comm L]
    _ < (f n)^L := Nat.pow_lt_pow_left hh hL.ne'
end OMA.ShuffleStationaryCompare
namespace OMA.ShuffleFIFOLower.Table.Width15
open OMA.S_oeis_a384728 OMA.ShuffleFIFOLower OMA.ShuffleFIFOLower.Table
private structure Page where
  start : ℕ
  base : ℕ
  bits : ℕ
  keys : ℕ
  info : ℕ
private inductive Dir where
  | leaf (p : Page)
  | branch (split key : ℕ) (left right : Dir)
private def Dir.byIndex (i : ℕ) : Dir → Page
  | .leaf p => p
  | .branch m _ l r => if i < m then l.byIndex i else r.byIndex i
private def Dir.byCode (c : ℕ) : Dir → Page
  | .leaf p => p
  | .branch _ k l r => if c < k then l.byCode c else r.byCode c
private def Page.key (p : Page) (i : ℕ) : ℕ :=
  p.base + ((p.keys >>> (p.bits*i)) % (2^p.bits))
private def Page.search (p : Page) (c lo hi fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => 15208
  | t+1 =>
    if lo≥hi then 15208 else
    let m:=(lo+hi)/2
    let v:=p.key m
    if v=c then p.start+m else if c<v then p.search c lo m t else p.search c (m+1) hi t
private def popStep (v mask delta : ℕ) : ℕ := v ||| ((v &&& mask) >>> delta)
private def nextCode (c b : ℕ) : ℕ :=
  let tail:=2*(c >>> 16)+b
  let v:=((c &&& (if b=0 then 21845 else 10922)) <<< 1) % 65536
  let m:=65534 ^^^ (((tail <<< 1) ^^^ 43690) &&& 65534)
  let v:=popStep v m 1
  let m:=m &&& (m <<< 1)
  let v:=popStep v m 2
  let m:=m &&& (m <<< 2)
  let v:=popStep v m 4
  let m:=m &&& (m <<< 4)
  let v:=popStep v m 8
  if v=0 then 0 else (tail % 2^v.log2)*65536+v
private def g0 : Dir := (.branch 128 2621608 (.branch 64 1115648 (.branch 32 524328 (.leaf ⟨0,1,19,0xe02ffc017f800de01ffc00ff8007f0005d05ffa02ff4017e800f401ff800ff0007e0006b017f600bec005d8001a01ff400fe8007d00049017f200be4005c80030007f0003e0001c000080000,0xd025b57e49833c00979ab99d8075f1c00a7a379aec42d57d003818b9ddb055d1b03372d696f788d5fd00681599dc804821c0227a8d1ae4c2d19d014818e1dc3847fa126e⟩) (.leaf ⟨32,524328,20,0x9015890050801d8800588001070158700386ffe8601d86005860004505d850158500384ffe8401d84005840006305d830158300382ffec201d82005820002105d810158100380ffef001d80005800000,0x7aab9b6afa013034f3cf9641b18c66b589d80838e687ca3b01072bd970688e2f20af4a3e0ad036022e5382e2a11b8a041e76db120870019ea246c2e0d6bf401e06827854⟩)) (.branch 96 1835056 (.leaf ⟨64,1115648,20,0xa00009fb809fa708fc008fa808fa30800007fb807fa776fc006fa886fa806fa30600005fb805fa7c4fc004fa804fa3c400003fb803fa7f2fc002fa802fa3e200001fb801fa780fc000fa800fa3a00000,0xd00db58e49986f2c5338c0ee8a2240875c0db4484b8f12e94b944cde8071ab824cac796799e387698f36235a005aae055e775916036c029cb9e5c9581419dd9c5637c00d⟩) (.leaf ⟨96,1835056,20,0xb05d0b0150b002ca01d0a0070905d0901509002f801d080070705d07015070028601d060070505d05015050028401d0400703015030040201d02005020000105d01015010040001d00005e0005000000,0xd0093597c99faf32933d43d080d84c1acd81849e247602ce60e2f2340ad4f04fc0107ab79b4d7a019033dc04bad9d34036d3b8548ae806dabd44c9588970b271088c998b⟩))) (.branch 192 4063744 (.branch 160 3342404 (.leaf ⟨128,2621608,20,0xaff98a0758a0158a001290558900f0900d88ff98801588001070558700d86ffa8601586000450558500d84ffa840758401584000630558300d82ffac20758201582000210558100d80ffaf0015800000,0x32aec814527f22b5788f89b8610f8295d190ab9edb3205cc6205b1a38d487d2ee49d2e3291d2640ba9427159f3913cb86646e1809f1d90c4820f468360706d9e05f2785e⟩) (.leaf ⟨160,3342404,20,0xb006ca05bca013c9fffc901bc9006c805bc8013c7fffc701bc7006c605bc601536013c5fffc501c4501bc5006c405bc4013c3fffc301bc30078205bc2013c1fffc107bc101bc1007a005bc0013c00000,0x54bae40b58c34b55d80a7a6b67205ac6935af338c847d7f01f10ed19dc0d4c1c764d686322be7205ac6ae5b1038e247da2e48c2dd211c4240aa9404162fc0620f0344760⟩)) (.branch 224 5046752 (.leaf ⟨192,4063744,20,0xe0600e0000dfeeedfee0d0400cffe0c0600c0000bfeeab0400affe0a00009fee0904008ffe0800007fee0704006ffe0600005fee0504004ffe0400003fee0304002ffe0200001fee00ff800fe4000000,0x9028a517059064968728e973fa035076f1156bbd3ecdc1d03543da968095acfaf37335a93d1c4dac303213d2a6c06dcc3f02cc3ce770051eaa3d00e8193dc332c245902d⟩) (.leaf ⟨224,5046752,20,0xc0420c0017b0620b0028b0020aff10a0420a001c90620900208ff1c81620804208001f70620700206ff1e604206001850620500204ff1a4042040018300202ff182042020000100200ff0c0042000000,0x436886d9241b278904a3b22b81aa4a4cad78f699d5c7694f20a352305aae03dc771d1606b9588b92b01da3b998b01de9c26dbb81979e823203cc6bc71dc0ff19ca605c90⟩))))
private def g1 : Dir := (.branch 384 9570304 (.branch 320 7407104 (.branch 288 6625280 (.leaf ⟨256,5838848,20,0xbee00be9dfaf000aea20ae8c09ee009e9d89e9c08f0008ea208ea008e8c07ee007e9d86ea006e8c05ee005e9f04ea004e8f03ee003e9f02f0002ea0e2ea002e8f01ee001e9f00f0000ea000e8f000000,0x434306cc24192787c4559c09d4bd76787e905e1e1952876898c89199be8a42a312e0c0262d9b5a742aa2e6ab99342621d62c9b421f26ad9ab5c4d4578f299c4477e9109a⟩) (.leaf ⟨288,6625280,20,0xbe9c0aea00ae8c09ee009e9c08ea008e8c07ee007e9d06f0006ea2e6ea006e8c05ee005e9c04f0004ea004e8c0400003ee003e9d72f0002ea282ea002e8c01ee001e9c00f0000ea000e8cc0e8c000000,0x4c08345ee4531804b5b8c34f7d541cd5ce26884437858f083e64d2935654992af1e233420ee5e211886970dfcc831cf12a949d44d3bc7e0d19b108c423f0f068b19b1086⟩)) (.branch 352 8258048 (.leaf ⟨320,7407104,20,0xcfac0c0000bfbc0afc30afc00afac0a00009fbc08fc008fac0800007fbc06fc006fac0600005fbc04fc004fac0400003fbc0302002fc3e2fac0200001fbc41fbc0102000fc3a0fc000fac00001800000,0xa8eee01296bf49ad67877508b70096b6b869a62a339e44ea83170b84c9830096b70169e4aa6b9aa464c2c88690b5c132f8f26224fc19fd6219c2c6841c6267c0d4aec145⟩) (.leaf ⟨352,8258048,21,0xa00404c10025fef1200808820043fd8200100f040077fb0381801c0100d040067fb030180180100b040057fb0280201208008ff60400401c1000dfec0600802820013fd80801003040017fb00802001ff8000000,0x3c1bbd5d8de89036bc81eb1b5dc79ee5aa2f0bc82012968e5672f36c078cef0ef52336d940d5f405ad68b79c0bd260da010322d811397e60581c0177a8c74042c223803e⟩))) (.branch 448 11405312 (.branch 416 10551640 (.leaf ⟨384,9570304,20,0xdfaa0cfe00cf970bfa80afe00af970a00009fa8e9fa808fe008f970800007fa80710006fe006f9776f970600005fa885fa804fe004f97c400003fa80310002fe002f97f200001fa800fe000f97800000,0x819ee00c96e34d3f36b0d1351621862c9d4217358709ab4f26733a1c42190e4e1bf01d5b48310f13e944e6af99361de4e267ca795c1ad9034e302573c19397d4bdb30238⟩) (.leaf ⟨416,10551640,20,0xd0154c16a8c04a8bfff8b06a8b0156a16a8a04a89fffc91ea8906a890152816a8804a87ffff706a870150604a860004506a850148416a8404a840007306a830148204a820000106a810148004a800000,0x1f4bb8ca8b816474849b48acf9c5c85bd02370c01d8ea18241079959aeb436d102633c2bb58d899faf29f33d43cc2cd7a01b2c813e1e251cb885e5d811f1e0adea746d39⟩)) (.branch 480 12191744 (.leaf ⟨448,11405312,20,0xbfab0b1000afe17afe00af940a0008a00009fab08fe008f940800007fabc710006fe006f940600005fabe510004fe004f9444f940400003faba310002fe182fe002f940200001fab80fe000f95000000,0x1f75406083b4276f6534d1d91da0cc8afc633aadb05c5bc3f05718e96e648e7c9357162ec03f8efcc47593293a4d2856af11653706a1d492cdb210a3db8b17456c6ae2a1⟩) (.leaf ⟨480,12191744,20,0xef900e0000dfae0cfe00cf91ccf900c0000bfae0b1000afe60afe00af900a00009fae08fe008f9188f900800007fae06fe006f9005fae04fe004f9403fab02fe002f940200001fab00fe000f94000000,0x4b1e48418f6f2f2f026512899e22306b89889b1b71d0de49557907b9ee4a056c5eb4596748398f5e5122990c940bfee0fb611a54b9317d56bb9011b4d6db198d6cf2e28f⟩))))
private def g2 : Dir := (.branch 640 17368960 (.branch 576 14878232 (.branch 544 13959424 (.leaf ⟨512,13174368,20,0xb01a0afc9ea11a09ffa09faa49faa0901a08fc9a811a0800187ffa07faa0701a06fc985ffa05faa0501a04fc80411a03ffa03fab03faa0301a02fc8e2fc80211a01ffa01fab4101a00fc8a011a000000,0x49860b19201cc77be23b0993d526262c4488a39b8590f2495cf90839ed95c486d355807c96c7201ce775f23ac9942562662c72248d40374ef5a475749840ac1622946ded⟩) (.leaf ⟨544,13959424,20,0xe0500e0000d0720d0700d01c0c0500c0000b01c0a0500a0000901f0805008000070700701f0605006000050700501f04170040577405004000030708301f0205002000010700101fc017000050000000,0x58dbb0ab8ece8d05f4546b09be62c512e7b83e584655516c65a5ae4c047d37f6c6df5b31b8a9c7e19016d0eb39d9994c1e769d4619b197d6c2ae2ca1f48b8c5cb56446f8⟩)) (.branch 608 15794432 (.leaf ⟨576,14878232,20,0xd0220cfca8bffe8bfae8afca89ffe89fae8901e88fca87ffe87fae8701e86fca8611e86003f5fae850210501e84fca83ffe83fae8301e82fcb42fca8211e8200471ffe81fae810208101e80fca800000,0x59eac8a72e0f9611a5532318d96b2101104dc0b18716b6ce2521f21c05683b70a5e93bd6b420d15ace2d06978404687ad85a1f80a9073c0eba4a59c3b3cb41a917a25a84⟩) (.leaf ⟨608,15794432,21,0xb8140581a02a05014068098140481a022050100680680e030140180000b01c050280280001203808054040280200000e0380605003000014070080a0040000183800c070040a00200000838004070000a0000000,0x819d680e1e7a8f48481896c09e055fc01ba8e05c19ac1c74228b83dd834d51f8a82d70c4544ca64c5707cb084aa7f58ad2b4f6807aa6a21c52ad2848079a6bb5a4bb414f⟩))) (.branch 704 19923840 (.branch 672 18744192 (.leaf ⟨640,17368960,21,0xa00004c02025f81d2fc00900004402021f80101080800003c0201df800e00006804033f00182100c0000580402bf001400009008047e00200000df8006000027e00100000601002fc00100000402001f80000000,0x6b20443b457c884cb6b4abcad8d4b910d243dc483ad2b9ad61d79601ac01e6326c5a814a9e759cc01026e3cf23d5ee0693904b7245397024134956972c0c0824f202f524⟩) (.leaf ⟨672,18744192,21,0x8820040120200058f148078200387201c0900e002e70000345201a0800c1c80602403000a962900b0400502402800012080080480400101c5200e080060480300001410008090040020182000800002080000000,0x634638cdc7ffee4032e640000127c82c722490b8f24b97300ad3afc0a905e7ae6d73816d1ec89ad74f30c35b03ce94daf702ea3db53995e053e7ac77acec0cd700cad4c6⟩)) (.branch 736 20841392 (.leaf ⟨704,19923840,20,0xd0400c0480c0000b0400a0480a003091480904179040080488804808000070400604806003c514805040041c80404804003e40000314803040021c80204802003a200381148010418104000048000000,0x633dc04756c58c6fb71840ff8202821da43b6e9d936a00ea6126357b8d607f90e3f12df58000127902c832498c0370f008000049dc8b0d8586d11433712a1c4641f895ee⟩) (.leaf ⟨736,20841392,21,0x8821840114200078f145078218387141c08a0e003e70018345141a0860c1c50602283000e9628a0b0430502282800c12086080450400181c5140e086060450300181410c0808a040030182180800c0207a000000,0x635e38dd87f8ce44e2e4800001280c2c882493b90acb9fd00d43b320adcde82a6e1481851ed95aca8f32235bc3ceb8dacf02e73d31b9802052879d57aa8c0c56e0a6aa86⟩))))
private def g3 : Dir := (.branch 896 25757536 (.branch 832 23595048 (.branch 800 22808576 (.leaf ⟨768,22021112,20,0xbfff8b1408b03f8a1c08a04089fff891408903ff81c0880410804087fff8714087040461c08604086000455c08514085040741c084040840006314083040021c08204082000211408104000040800000,0x4d5c3515c9a8af0da333f0efcd0b321b6490359e1d9277a8ae469f1132b1e1ba66b61da53c30cd09016ab80739d9dc5810e4542e4ac0380ed282c0979f59b6c205c07a08⟩) (.leaf ⟨800,22808576,20,0xc0000bfbc0b1000affc0a1800a00009fbcc9fbc0910008ffdf81800800207fbc0710006ffd86ffc06180060020600005fbc0510004ffd8400003fbc02fff0200001fbf0110000fff0018000000e00000,0x49f522b11e34468cd0000210a4781c587542b386cc240ca786f4567407a8bd6e784490309e15d27808a8b88da9beaa423b128c5b1f34d355460d4512684c41d458fe83f1⟩)) (.branch 864 24387584 (.leaf ⟨832,23595048,20,0xc0016bfb98b0fd8aff9caff98a17d8a00129ffd89fb9890ff090fd88ff987ffd87fb986ff985ffd85fb9850fd84ffa8417d8400063ffd83fb9830fd82ff98217d81ffd81fb9810fd80ffaf017d800000,0x16b1269b9e4184a0133ff441b858b8836e4d6a9a9398150981468ad48a716e1ed389558ab52d49acb1075163520ee536ced44326773c368cc323be342bd86fd640c87883⟩) (.leaf ⟨864,24387584,21,0x9f4004f8c025ce011e8008f190478c021f0010e7607f4403f8c01dce00de8006f180339d815cf809e3c0473e01fa0c0fc7806e7c02f400178f009f0004e7c01f4000f8f005cf801e8000f1e003e0001cf8000000,0x9094c4bb5e65f11443603a926a22f46edf8198c4b1a056b20d7894abd35ec19d51cf5afa26b12844cb6b86987aa675e3a2a83570a4cc98d6e02d37b554fb50cc98e51070⟩))) (.branch 960 27402240 (.branch 928 26608444 (.leaf ⟨896,25757536,20,0xc10a0c001fb18a0b0120afba0a10a0a00189ffa0918a0901208fba0810a080018700a06fba05ffa0500a04fbcc4fba0410a040000301202fba0210a0200001ffa0118a010120100a00fba0010a000000,0x427d06af240ae782b4525c0730bd54780b90291e0c1147911af37c2c84ba25c4e36380b78fcc927e301cc2f39252a94a2301ae2f711e082409e77b949a322312232c6fbb⟩) (.leaf ⟨928,26608444,20,0xc0564c04c4bffc4b14c4b041ca04c49ffc4903c4804c47ffc4714c47043460544604c45ffc4514c4503c441cc4404c43fff43ffc4314c43043b304342054c205441ffc4114c4103c401cc4004c400000,0x3c2ca4fc1131111b137bb484c22590d282789ab15e1e3324df54204283d96af6f17c34400000107323c0f2c22287e037aa3a363c2f24e514aaef16b344e0000107f83c0c⟩)) (.branch 992 28181248 (.leaf ⟨960,27402240,20,0xaf800ae750a00009e8ae9e8009e3008f8008e700800007e8007e3006f8006e757600005e8a85e8005e3004f8004e700400003e8003e30c3e3002f8002e75f200001e8a01e3000f8000e7580e70000000,0x6a4a932a220ea2c2a417aa68f1a8704c21786d195ac76e085000dfb48160f10293fc44c7bc5e8d164000042010f070b046850c0dc7c8174f1008aad80e217b10f0fb2056⟩) (.leaf ⟨992,28181248,20,0xf0440e05b0e0000d0400c0500c0000b1500b0440a0500a0000904008050080000715007044061d00605be6000051500504445040041d00405ba405004000031518304402050020000104000050000000,0x5b39a6b6e844eb7426995aa5fde3aea8b070a5cc9716f32d3ae553db516c98a3106b1699a6871e3e049d033cfc41a0585a82e14cf91ab693132d14c9120adbfda6eca9fb⟩))))
private def g4 : Dir := (.branch 1152 35198976 (.branch 1088 31195904 (.branch 1056 30213904 (.leaf ⟨1024,29229824,20,0xf0400e05eee05e0e0000d1500d0414d0400c1d00c05eac0500c0000b1560b1500b0400a0500a00009041c90400805208050080000715607150070400605e060000504004050040000304001040000000,0x33998b2249262b4c478e692630ce63105f15d720971326a6a9f6057a6045a28b229d256ea89b8cccac0635a339aa5d813a96fc3da848a6d65f2d106912348676c19951ce⟩) (.leaf ⟨1056,30213904,20,0xdfff0d00f0cfbf0c10f0bfff0b01e0b00f0afbf09fff0900f08fbf0810f07fff0718f0701ee6fbf0610f05fff45fff0518f0501ea4fbf041168410f03fff0300f02fbf01fff0100f00fbf0010f000000,0x5b93b4c295242f1bf5400a3091c1f9321a5b6534cf152bed3cf25acc41945a16992778eb9265cce5710621676266ccd932c0d74be0344ee4500d363789db134de39e4983⟩)) (.branch 1120 32637696 (.leaf ⟨1088,31195904,21,0xa82004c10024000110400802e040140200000f040070280380001a2a00d04006028030000160800a05005000024540120800805c0400001c1000c0a006000028aac1410006080020000082000017c000a0000000,0xa0a8d8332a368b6124dbabc386838ab64a694baa091e326a7a170914c8e5a5f6f14362113c6414e768bc8992c30ba9c1f1322751974c5a2c19951cf5b2b26fb1e1df4222⟩) (.leaf ⟨1120,32637696,22,0x9c0a0260700940a02407008c540230280881c0210280801c01f0280740a01b0280681c0190280601c0170280540a0130280440a00b04002817009040020000070400141000400000c1000205c00800001040000170000000,0x43d9c8435ac50f2e079ab9b05e055ee5ed8141bd50f20b8e59a9057b956a041ef503d020bd197605b60b3a0b9582a2a2ed512ab0655456d6a869a7fa0f234a1135cd41f7⟩))) (.branch 1216 38475776 (.branch 1184 36898176 (.leaf ⟨1152,35198976,21,0xc840063c803000017ed80b790057b6029e401400009f6c04c20025e401200008f6c04420021e401000007f6c03bc801bdb00cf200600002fb6015e4009ed80479001fb600bdb003ed801790007b6001e40000000,0x9016a502e2304882e909531a7dc6d2e4842ef2c80d52880e4352ede40380ed12f43e3695c0c01ad56f32e79fe9b4c6061ee644815dbd56700f8d6468883b5a69e5ab10fe⟩) (.leaf ⟨1184,36898176,21,0xc00305c6a02e090161280b0030541202800c1304809094048018220901000607824038018180000a000048240200000e0900612803000b980000a091050480200000c1200425002000008d400412000250000000,0x2f66c047ceea2f4c937b340d79adcaf3837a271ba3e0654e661816b3d4dae14cc686808eb1c2dc66d01850e9b1dc60ec9ad08c639738e81c8e65cfb90172505e025a78a0⟩)) (.branch 1248 39519728 (.leaf ⟨1216,38475776,20,0xf0800ef200e4800e0000dedf7dedf0d0800cf208cf200c0000bedfcb0800af200a4800a00009edff908008f200800007edf8708006f200600005edf84f2003ede02f200200001ede0108000f20000000,0x789e19cb4000086630dee0ea1640b4788a4985b53d49ad4f14133bbbc474d39619b680a19de1dca2a5e78809c1de69e95c6f16819d31cedc79ee5012f27c80b528eae4dc⟩) (.leaf ⟨1248,39519728,20,0xdffe7dffd0d1a10d0438d0410c1210bffd0b1a10b0410a5a10a12109ffef91a1090430812107ffe87ffd071a107043070410612105ffd0504104000030410212102000011a101041e104100121000000,0xdf90e9e240aa78924991bc5a8d16c00004238800010c381b8d902b9e20203825ece3c48c8148f0d0930788cfa21ae4240b6fe69e03551c9b4f3023164ca10cdaab24dcc⟩))))
private def g5 : Dir := (.branch 1408 45096960 (.branch 1344 43194368 (.branch 1312 41552384 (.leaf ⟨1280,40441856,21,0x800003fb701de400dedc0679003000017db80b08005791f2800013db889edc04840023c8e91e40080018400001fb700de4005edc0279001000007dba030800179170bc800400001edc00840003c8000900000000,0x78eaaa2c5c2beb78f69f3353e89939302016b73c7c093f267cf98100b1a106ea6a57a006a61eda2c2b71969efb55f49adb3023163c20f79aa804cfb789c19a5000008635⟩) (.leaf ⟨1312,41552384,21,0xc7dbc6058030010170e00b7dbc5802029f6c140080987004bed8242c01200808870043ed8202c0100080787003bed81c0100cfb60600402c38015f6c0a008047db0200200df6c04fbc017de00800c01f78000000,0x2f71c0560f06ef4fe37a440d798d64e3b172929787a406a94977271179da025277877a621b6d2069cd66e79b5bd0f0da01032272fcc0b01ea0160895b3726b596e78d366⟩)) (.branch 1376 44179456 (.leaf ⟨1344,43194368,20,0xef2a0e0000ded58cf2a0bed70af280a00009ed70908008f28e8f280800007ed70708006f28064800600005ed775ed70508004f2884f280400003ed7c308002f28024800200001ed7f108000f28000000,0x3c13bd2e4da73032b5b8d34fcdab5c4d4498128b275085cd5a026ad3c5c0ce860000434d06fc4756f20603c4ca4ca1aac64d8778ba99f29e2b86a7d0d4c4059cf064e55b⟩) (.leaf ⟨1376,44179456,20,0xdeab8cf800ce550c0000beaacb4000af800ae550a00009eaae940008f8008e554800007eaaa740006f8006e557600005eaa84f8004e55c400003eaa0340002f8002e55f200001eaa00f8000e55800000,0x3db6313c96c68e16e1f4bb85acb606474848fe8acf9c2805ab923709cb784820f17c354e06d9e02b278546acb933f5e30667a878b89ab30365901703c48b948cbc9f014c⟩))) (.branch 1472 46926574 (.branch 1440 45946880 (.leaf ⟨1408,45096960,20,0xce540c0000beab0af800ae540a00009eab0940008f8178f8008e540800087eab06f8006e540600005eabc540004f8004e540400003eabe2f8002e5442e540200001eaba140000f8180f8000e54000000,0x5aee402a935b2c5ae5b3cb85a07dd500c00eb99d9e54d34764f457cb16396d82e1921f82b859cb550473e48f88b174ee8647593277a47b056af10b036f1a188d2cdb209f⟩) (.leaf ⟨1440,45946880,20,0xef2e0e0000ded14d0800cf2eac4800c0060bed00b0800af2e0a00009ed1c9ed00908008f2e08480080060800007ed00708006f2e0600005ed185ed00508004f2e0400003ed002f2e01ed400f2b000000,0x246e9dc248eae91d51582c429cdbae9641904b9edd1e5004c9c5103c4294d71310a036d8218a12b7520943dc940904bd82b2da90461ebca23ab21308134583a952a8c56b⟩)) (.branch 1504 47777024 (.leaf ⟨1472,46926574,20,0xc151ac0002b0d12afa12a1512a000e9551290d128fa12815128001070d126fa166fa12615126000c5551250d8a50d124fa12415124000a30d122fa12215121fff21551210d120fa220fa120151200000,0x3b45230cd8aecb69170c48fa9dc2ce5a01238ea479c58c4771a23ad18f7123ca2c4488529b7dd0cda9646904c1ed95c430d355804b96c70000076d423aa9931d616a2c72⟩) (.leaf ⟨1504,47777024,20,0xe0000d1b00d05ccd05c0c5b00c135fc1300c0000b1b20b05c0a1318a1300a000091b20905c08130080000705c060000505f0413004000031b00305f0213002000011b00105f005b00013770130000000,0x697fc02e07ad85a1f805a87370eb44a5f63b5122f44b4e8b115615a9d9d1151ac23898b144b52c216aa8b62e72d8d2015a9bfb631f2db69c2f83f20806007544ec38a682⟩))))
private def g6 : Dir := (.branch 1664 53412864 (.branch 1600 51577856 (.branch 1568 49874176 (.leaf ⟨1536,48699392,21,0x879603fb401de580e00006f6803420019e580c00005f6802c20015e580a00004f6802420e11e5807ed0037960180000bda0050800279601000007da003080017960092000400ae200000f6800420a01e58000000,0x992d5842553fac5055a9fc02693510e26369454026535dad21ca0a7c4796451f611a5532316d96bdb00a74dc0b163d6c34e1551f29402e43b42757553239de3115ace2a4⟩) (.leaf ⟨1568,49874176,21,0xc8d80641a03026017ff00b834057fc02a0d01413009ffb04ffc0260d01213008ffb0446c0220d01014807ff803c1a01bfe00d0680609802ffc0160d009ff604834014170080000305c0100000417000268000000,0x90399eaee23d12184818648245c95302152f29ac8952b1702072f5848198f36cf53d90aa40c026106f3ee88b1484b204f0e5ba811bd454ec1a341f9b0682a3d5501f5125⟩)) (.branch 1632 52568064 (.leaf ⟨1600,51577856,20,0xf07a0e1400e0000d0780c0000b0780a1400a0070a00009078e90780814008007071c0070780615806000050780414004007c4000031c003078025c0021580214002000011c0010780014000007800000,0x3d6a447c6430f029c8847b5405e4b64d0b50d68af45080cf26d26984421cd50687a75941a5755e4724d3a5112c4228d663108236562157d2919207c3d5cc08a0be28b25e⟩) (.leaf ⟨1632,52568064,20,0xc0000beb80b4000af800ae450a00009ebae9eb808f8008e454800007ebaa740006f9806e400600005eb804f8004e45c4e400400003eba03eb80340002f9802e400200001eb800f8000e4580e40000000,0x804396bf80000768b23a9ac20c58de48813b4991d1923302a5888479b59d2b83208b3d933c970996ca1da884b9ad64d6b3108836b82558a411c7b75812197a8d65792081⟩))) (.branch 1728 55247892 (.branch 1696 54204416 (.leaf ⟨1664,53412864,20,0xc0040c0000b1c00b07b0a1580a1400a000091c0090780814008000071c007078065c0061400600406000051c00507be5078041400400444004031c00307ba307b8215982158020000107800140000000,0x5b73b4ad601023fff3b4f2465585d800005304b8781a66100902d6100000ebd0474632302c24058f048b2495291cf0c928b09716170b0b8db7685e0596aa5719c39cd323⟩) (.leaf ⟨1696,54204416,20,0xf0800ef3eae4800e01e0dec00d0800cf3e0c0000bec1cbec00b0800af3e0a4800a01e0a00009ec00908008f3e0800007ec187ec00708006f3e0600005ec004f3e03ec002f380200001ec000f38000000,0x48c30ae8a21326df34b1048248f6f8f250264928916212e6ba988471b6c90cec954190471edb6048e5e925959c8204f59911f490be409938000c41e70fdb4b396c5ce21f⟩)) (.branch 1760 56039424 (.leaf ⟨1728,55247892,20,0xbffecb1becb07e8a5beca13ec9ffec91bec907ea813ec7fff07ffec71bec707e665bec615e4613ec5ffec51bec507e4413ec3ffec31bec307cc25bec213ec1fffc1ffec11bec107da107cc013ec00000,0x5af5386187bfae1672c7291af5230c2c573b5411d78c8aa918d162144244dbe8868a4ad448230f640e1df699c40238b61800003b4a11d5cc868b08a163c12000ed864756⟩) (.leaf ⟨1760,56039424,20,0xef3c0e4800e01dfe0000dec00d0820cf3c0c0018c0000bec00b0820af3c0a00009ec008f3c07ec006f3f0600005ec00508004f3f0400003ec00308002f3f024800201f7200001ec00108080f3f000000,0x2ccfc02ac391c74ba52c21dbf9179c5aee587430aa0edc08b7361114c4a2251961095539316bd6b5100aa4de6b18296c78e17c1f444030039d074da52f41db451810c566⟩))))
private def g7 : Dir := (.branch 1920 61544448 (.branch 1856 59704320 (.branch 1824 58067904 (.leaf ⟨1792,57019340,20,0xf0c34ef834e1434dfff4d0c34cf834c1434bfff4b0c34af834a146c9fff48f8347fff470c346f834614345fff450c344f834414343fff43543430e0b30c342f8342145c1fff410c340f8340143400000,0x629a2d49e01349b60713634a1601329bbd69105051223cb229cb0862adad8c14b5cc8053a71c58b84b5f870b20f8fa01601d557873a9748f0048bd17140b4b8e015c3d37⟩) (.leaf ⟨1824,58067904,21,0xbffb65ffd02e194170c40b7c2057fd02a194150c40a7c205053027fe8130da0986204be1023fe810f8407ffa03c3101df080dff4067c202ffd01000006f8403000013e1008000030e0017c200800001f08000000,0x1f39a4f00b4feb0a36114a948cb5e8b103610e1d9b512b46f4f608dcc56a25db00405250b06be61eb12c6a81a449cea2a160d1a11358341538aa835a892cc98ec208aae5⟩)) (.branch 1888 60558080 (.leaf ⟨1856,59704320,20,0xc1400c0000b1c00b0730b0700a1577a1570a000091c8891c8090700814008000071c007073c7070065c006157f614006000051c805070041478414004000031c80307002140020000107000001000000,0x712e34a9a013a3cf52c9586fec74b8c27b3bd9000014af2e2516955402907a005923804e86f44e7bea4d13b6a22c5cb538b120612b9db4915ccc21698b4c4b89e6c1103e⟩) (.leaf ⟨1888,60558080,20,0xef900e1500e0000d5500d0e57cf900c15a8c0000b0d00af900a1500a000ca00009550090e5f90d008f900815a08000070d5870d006f900615a06000050d004f900400002f9002000010d000f90000000,0x5aa0384e47abd00a60e84a95d8eff48a6a713134abe01483d0e2c8ac028439467316529e9e00d170c5cf558b1309b4ef6c8a4b6102cc54a2591801862bc38819a4e0b5a2⟩))) (.branch 1984 64291840 (.branch 1952 63054048 (.leaf ⟨1920,61544448,21,0xb79804bcc023d8010f3007f6003bcc01c0280e00006f60033cc017d800af3005000027b001210008f300400001fb000e10006f300300a0180000bd800508b8279800fb0005e600200000f6000420001e60000000,0x9116d453ec1a34227b0622a689512ee189a892cc972c208aab9627f2d37e01189af27129b498201169ac34c403467a826495f59120d83c55468c54f5a92c02713644c507⟩) (.leaf ⟨1952,63054048,21,0x8ff9047a8821ee410e3207ff903fa881dee40ee3207000c37a8819c640bea2057b902b8c813d4408f720471901ffc80fd4406f82037190180000bd4404e3201f5100bdc805c640200000f51003dce01c64000000,0x803d26749c43ad229803ca6971a3bb412688fcc8a030022c4d371093481169aae21b6908c01d9339a9803a09e25812453b10545a3ab465e81da95a8914d80002c0449539⟩)) (.branch 2016 66388992 (.leaf ⟨1984,64291840,21,0xf8380780003a0e0190700c00005c1c02c000150700a0a8050000260e01200008838040540200000f070070000341c0120e008000038380180000a0e004150020a00100000639e03070010000041c000280000000,0xa0e7e001e83c5514cb03ad0716c0e8a82e53c95438a6473c000621129cbea1c53258b80a4c856a29f60aaa111582f15276a7ec70b95433915c1321ab0672a6118880b435⟩) (.leaf ⟨2016,66388992,22,0xfc2803e1a00f47003d0a00f06803b0a00e4280381a00dc700370a00d8680351c00d4280341a00cc280310a00c06802f0a00b4280270a0094280241a008c280210a00806801f0a0074280170a0054280050700041c0000000,0x4a494058a407e948888dd48405c7f6e4b89024a530dc8d501123bd23d1a2059ef35a7a1040b8a052b1121797cc448241d2f30879b140a4a04d7209180ffd449ea2296083⟩))))
private def g8 : Dir := (.branch 2176 77860352 (.branch 2112 74190382 (.branch 2080 72879616 (.leaf ⟨2048,70524928,22,0x8bf8022000087b8021400083f802000007fb801efe00780001dee0073f801bee0067b8018fe006000017ee005bf8016000057b8014fe004fb8011ee0043f800fee0037b8007ee0017b8004fe000fb8001ee0003f80000000,0x6aa63c670d3b8f170355cc066cf1cae56a80c61e41de9db032f721b394e2407e94e77292c059cf14ef50681aa3cf31e8f903218153c04fdc77101b06863390a1c94f2041⟩) (.leaf ⟨2080,72879616,21,0xa00004c400242401200008a900444002024010000078800384801c0000d52006880030480180000b100050900280001220008000030000144000824004000e200000c400042400200000a9000440000240000000,0x416a356f1e32268b88826a1ada40c8955d78d1441350ab5104a4351c81952a1d02199030a53ba23d521016a383566620ea2bf4423e35755e32a6988882c21bea40d69539⟩)) (.branch 2144 76292096 (.leaf ⟨2112,74190382,22,0x800149fffd27c3f49e11d2780149d0fd26fff49a0052643f497ffd2580148fffd237ff48d0fd2300008bffd227ff4890fd2204748800101fff4870fd21847486000c17ff4850fea143f483ffd207ff4810fd200474800000,0x4aad25569cb03018f3cbbbd4c606aef3ed7a5440c8a0528f13869fe3c7558ba2e1146a473551a20e02cea41d5bc84620dc2bb641d79a95d81ced16a6a58b57ce20ea2c1a⟩) (.leaf ⟨2144,76292096,21,0xb7f00580002bdd414fe009f70047ba021fc01000007f7473fb801dfc00e00006f7403500019fc00c00005f7002bf801400009ee804a00023f801000007ee0037f00180000bdd004fe001f70007ba001fc0000000,0x72efc073cf4c6f54c819eb530dac81106a15fe210cdac86f1f335104412d0ea120604abe357f9e3f86ac278eb9b00603c67a62730640738f4d6f58781b5b91e5cb892049⟩))) (.branch 2240 80093184 (.branch 2208 78864384 (.leaf ⟨2176,77860352,20,0xf1000e1200e00bae00b8d5200d1018d1000c1200c0000b1000a1200a00ac952009100081200800ae80000752007100061200600aa552005100041200400003100021200200a015200110000120000000,0x3bf024a7058382c1c884a1b80d09ff20864ae83181dc4383fce71079710125642c46244038754b82e73fb1487bc84cd8b501e83d4ab5909e42c6ac179001b1e603f87aef⟩) (.leaf ⟨2208,78864384,21,0x9577048000237cc11be008600042b801f7c00ec0007577036f80195c00aaeb04df0023000115c007be00360001abac0c00005be172df0013002095c003be00160000abaf0400001be000600002baf815c0000000,0x35d444220db9884f99047a564e044d20833d814476a4150aa5f6314480cd6bf6c69971080ffba40761d9e3b729da1d4be2c67571288ff8dc40e5bc649518b1d890b80000⟩)) (.branch 2272 81092608 (.leaf ⟨2240,80093184,20,0xefe00e0000deefedee00d4000cfe00c0000beefabeef8b4000afe78afe00a00009ee008fe00800007eee0740006fe00600005eeee5eee0540004fe00400003eeea340002fe60200001ee000fe0000000,0x2d66249e058ea489300001deb125062c38161c44230dc2285269047a56f1c39f00832d7b00000ee96b0b6161f121540000779749380ae76211e6df39047a5701e4931098⟩) (.leaf ⟨2272,81092608,21,0x9570046f802180010aecc85760400001f7cbefbe00760103ab801b7c30dbe006601032bb0177c00aae00457781ef800d80006ae002df0013000095de0400001df3b8ef800580102ae000df0003000015df800000,0x52ca389da01703d6d2cf0480d439de75ad3b5829678b4b530163b4ea2cf18489701355463196a015ab615636fb888c7f49203b0eb39d964ed6aa5f2632fb88f87e70e201⟩))))
private def g9 : Dir := (.branch 2432 88350720 (.branch 2368 85987200 (.branch 2336 84483968 (.leaf ⟨2304,82321448,21,0xff7ac77bd639feb1bef58cf7ac57ba627dbb11ee9887f0c3fb761bdd30cfdd85ffec2fb7615fbb09ffd84f74c23f761000207edd82f74c13f7607ffb03ee981f6ec0bf7603ffb01ee9809fec03f8bc1fbb000000,0x819abcf51e909030e8143d43874004a9bb5416d41b955aec594804d2d601c4d500994ddfb490223cb407e55a6b199a014e9c765ad531939c3ba3efb901a876d4e70477d7⟩) (.leaf ⟨2336,84483968,21,0xa7800500002601012f00e97800480002201010f00082040400001e0100ef000700003402019e000c4080600002c02015e000a00004804023c001000006f00027800100000601002f000100000402001e00000000,0x6a44b583e20ec2be44247b5981e4246a67882c21e2640ec95936af43c870d61ef1e8362d407fcf3b4e5ee80f29e79dead90342722d39672409e953e72ad40664f202f524⟩)) (.branch 2400 87121920 (.leaf ⟨2368,85987200,21,0x8880c444002021010000078800384201c0058d5080688003042018005cc00005a8402c400142100a002a4a840244001021008000038800184200c004055080288001042008000031000108400800802200000000,0x370e214ba412e95ce6332b89cc7ffee2652e6424bb058dc4844711e172e4e8fa2a8179271b5ce04467b296b433c910d6e0f23536bdc08d8f6e0e63181009eb35eb0f032d⟩) (.leaf ⟨2400,87121920,21,0x957f046ff82180010afe07dff03abf8195f60bbf80560002abe0137f008c000457d8200000f7f2e7bf80360041abe00b7f004c000257de10000077f002c000157df0abe00400001bf800600002bee815f7000000,0x3d2e3974603e079d57a9a40c31550cc67b901aad8898df6e2571fefc80f83b4876dd3b3f298098d5ee28d1fe438974b7d692d916409212c0000780449688b0e05871109f⟩))) (.branch 2496 90443712 (.branch 2464 89464831 (.leaf ⟨2432,88350720,21,0x800003fbff9e8000efff87000037bfe9a8000cfff8600002fbfe15ffc0a00004f7f62500011ffc0800003f7f71fbf80e80006ffe03000017bfa8a80004ffe0200000fbf805ffc0200000f7f00500001ffc000000,0x3a560b019c4e25c953a698b01de46e6dab810d9e7ed8d2ce2971fe3389ecb92092f91642121d1c4be5cfe3a5c8adcde4ba6e0e811f9ed6dac3ef24f35b13c888dac30228⟩) (.leaf ⟨2464,89464831,20,0xe4001dffd9dffc1d0021d0001cefc1c4001bffd9b0001aefc19fff1900018eff1840017fff17000f700016eff1640015fff1500014eff1440013fff8300092eff1240011fffd100010effd0400100000,0x809097adcef167812494422a2e220c6fa2906ec48496bb8d2425517349689a122c20417a26ad9a4a84d4532668efcd06881b643c0e22b81a41c4cac32768ed28c96a16ab⟩)) (.branch 2528 91430848 (.leaf ⟨2496,90443712,20,0xe107ae1040e0000d5058d1000c1040c0000b1000a1040a000095040910108106e810408000075040710006104060000550405101741068410404000031000210402000c20000150401101f0106000000,0x160ca0aad35aa6a5a4c083442a4522b69a6941aac55a52a4d65161420b5136ced24e26771923c77c483300dfa9e1d125468ac43466a0c74781c5819419406cc0f0648acb⟩) (.leaf ⟨2528,91430848,21,0x980204bbd825de81240408ffd04403021de80fff40780203bbd01bff40af000500002401c11e00080000380201bc000c8080600002802013c000800003004017800090100400001007e078000101000000800000,0x88781b071495f10e6376fc0c8a24f702559057447cde7bf51815ae2269ee8442b6b86916aa675e22ea831707f4c96d6db4d279554fb493c98e42d1b4d373c4f093f067f5⟩))))
private def g10 : Dir := (.branch 2688 96997120 (.branch 2624 94642336 (.branch 2592 93720380 (.leaf ⟨2560,92741376,20,0xe4100e007fd0180cf000c4100c0078c0000b0180af000a4100a0078901008f00080000701006f02c6f0006410060060501804f00044100400604000030180301002f0002410020060101000f00000000,0x418186af0f0088a4c808997aa8ee92780c4521c43e4def920dc892cb8c32021c3f2749aa4043cbce4944e528ac041cbdc277d53bcaa491912cd10f337ddc836e258ef2c4⟩) (.leaf ⟨2592,93720380,20,0xdffc4d50c4d101cd0fc4c1164c10c4bffc4b50c4b101ca10c49ffc490fc4810c47ffc4750c471034611445ffc4550c450fc4410c43fff43ffc4350c43103b310342114c211441ffc410fc4010c400000,0x455e4043cbd3677ea3c27a4a89149710fb37bb483762466d2827877315e5e1f24df542172d5d40000686541678f020afb0a1290dea8e74cf0f80000529d9a20906143c0b⟩)) (.branch 2656 95625028 (.leaf ⟨2624,94642336,20,0xefe60e001adff60dee60d3f78cfea0bff60bee60afe609ff609ee6093f608feb08000e7ff607ee6073f606fe605ff605ee6053f604feb7400083ff603ee602fe601ff601ee6c1ee6013f600febf00000,0x33cf8b02504ce9aae355e26265a21d22415b44b49b5558ed28526660b00d05349b1369269311cc8463bad418f86fccf0f2929a452e9a261061e3c112b2aa0c74371e7883⟩) (.leaf ⟨2656,95625028,21,0x9ffec4ffef2601b92efbc9208e47fef2203390efbc7ffde3c02f1ddf78dffbc577de27fff1202d88efbc3ffde1c02f0ddf78640bc2fffe1402f09df783ffbc1805e0bbef0481781fffc080bd03bef00817800000,0x256ea871ccc94b472354ba5bf0f661229b59673435a448d217ea8dbad9cd35b742275ba134911545cf11c54583840664b8b7996952aacf9a4e24c731687a6b81e27849d0⟩))) (.branch 2752 99229696 (.branch 2720 97869824 (.leaf ⟨2688,96997120,20,0xd1000c11fec0000b5100b1004b1000a11faa1100a000095178910008110080000710006110060000551005101051000411ee411e040000351003101431000211ea211002000015160110000110000000,0x25b90b3893388f13124cb99cac598c81c94d271b1892f80d100914034d55e202c4eb78971260cce662c75248ead365e254498c33988ae39041a99c9357126045a207229d⟩) (.leaf ⟨2720,97869824,21,0xa578050000277e012c0009578046fc02180010af00800003efc01d8180eaf006df8033000195e00c00585df8022bc00f7e006c0f03578016fc00980004af00200000efc00581e02af000df8003000015e0000000,0x544e3c3f94f42e0e6991cb4bc1e1f6c42c787e29ced17253258615738322644e000098a9d473d6cac9ba5a1112dc9da470a9ba78892a00517bb321a5b65349595408d231⟩)) (.branch 2784 102064128 (.leaf ⟨2752,99229696,22,0xabf602a0200a7b0028fd80a008027ec009bf6023ec008bf6021ec0083f002000007fb001efd806fb201afd803fbc00eff002fbc00aff002803009ef0023fc00800c01fbc006ff000fbc002ff000803001ef0003fc0000000,0x36a040abe2450e6168141c48b9e9c720d772e24c23a03b1206e88f6bd019e6daf3a0a8abd437aa2acb5364d24d073da5089ab5a0f150512a368b6124d9a507156c94d1f3⟩) (.leaf ⟨2784,102064128,21,0xa610053000295801400009dec04b0002558011bc008600042b28215801000007dec03b0801d5800dbc006600032b00177b008ac003dec01ab000b78004c0002564012b00077b002ac000de000300001590000000,0x3b51a47290eed10cd374fc82f22586f2c488631af0547c710be374940c3e25b1027c9053449f5e9eb10ee6b3c38241e57710b1355f28e150fd7309c794fc42d4d6db10a8⟩))))
private def g11 : Dir := (.branch 2944 107880448 (.branch 2880 105909248 (.branch 2848 104598576 (.leaf ⟨2816,103488512,21,0x87800400001e0800ef0b07780038065dc0300d06086780030000160800af0bc5220028060120c008f000400c01c1800de0006018027800100000608002f0ac178000910004030010600078000110000030000000,0x785438c3a01a03f8149600745cebaa93da7081b8c4601d63f83806f974ed2820a46b3c45a5011483e883b984e38b1e01c03f8049c340390bc6c943e522440358bc507706⟩) (.leaf ⟨2848,104598576,21,0x987e8484f42401791ffd08a9e84446c202ba0fffd07a9e83c46c1e1fa0e15d06ffe8354f41a2360c13d05ffe82c3f41427a0a00b04ffe8254f4122360815d03ffe81c3f40c27a05ffd0288d807ff40222a000000,0x7173c03e07ea4930a807c1790d28eaa49e807017aecef027751446ac43a8def320d58981bcb5621c26beb523f44354dd490319897640a06416112837a1dc03ad8dced63c⟩)) (.branch 2912 106957824 (.leaf ⟨2880,105909248,20,0xf1000e1400e0000d5400d11f0c1600c0000b5400b1000a1400a00f095400911f7911f081608800007100061400600fc55400511ff416004000035400311f831000216002000015400111f80140000000,0x69113c3558a4ef0df26e5a0f816a760000341820a34780aa0d70deb8e5fcf06ea501340e20ab877de829f0cee1de1d12c500eb2f321dcd4ef34897288729bc7241a112e7⟩) (.leaf ⟨2912,106957824,20,0xe0000d5400d11c0c1600c0000b5400b1000a1400a00c0a000095400911d7911c08162881600800007100061400600cc600c055400511df4162040000311d8311c031000216202160020000111c000000,0x629e3c3b49b82838f5a9800000cf24821f1df815cb941da1be11cd41e0c1253ea4e941c1a835077c05783507c86e04f05aa4ea2f399dc6924cc78154945a929d10533066⟩))) (.branch 3008 110321664 (.branch 2976 109387104 (.leaf ⟨2944,107880448,21,0xb014057b0029f801400009f6004bf581fd800efdc06f60033f00180000bec0057ee027b0011f800800003f6601fb000e80006fdc03011f180800bd8004fdc027e001008007d8003400017ee007b0001f80000000,0x819144b0e050f20ae8938bcf776002b5d4b021b4a0de17ac49a545ad4131a544f0da55a9b11c5e1a84d0416b720aa169ba67b5414d20c9d699800004c36e002da46af0e0⟩) (.leaf ⟨2976,109387104,20,0xe0018dfea0d0520ceea0c42a0c0018b02a0aeea09fea0902a08eecc8eea0842a080000705206eea0642a0600005fea050520502a04eea0442a040000302a02eea01fea0102a00eec00eea0042a000000,0x2f599df94f0608a0d88789bdba41b312dd716dc03c47e3093ba807c179b92932a4c0807497b60f01877a04947a228221d46f68906a44ba1e5bb10e035e7a91ba21a86e95⟩)) (.branch 3040 111288992 (.leaf ⟨3008,110321664,20,0xec000eac00e0000dbd58cc000cac00bbc00ac000aac00a00009bd708c2808ac00800007bc006c0006ac306ac00600005bd775bd704c2884c2804ac003bc002c0002ac3c200001bd7f0c2800ac0000000,0x493e2252621ce6f049068c4b0da466f0df62a4bc3a49be483e25aa180000d07c828d1e0615b9941c81bd71c691e111253aa519343120adc781482800d721e0ad142700fc⟩) (.leaf ⟨3040,111288992,20,0xefaa0dfd60de960cf960bfd60be960b3d60afab0a000e9fd609e96093d608f9607fd607e96073d606fab7600085fd605e9604f9603fd603e96c3e96033d602fabf200001e96013d600fab80f96000000,0x4c26b442a438eb6756933aa6d5a5024bb515d9b836933ded24d259218dd0761e82800df41e1a5251e893f3434a0a0c782e571c414606e24f1068a60807717a9cf07e783e⟩))))
private def g12 : Dir := (.branch 3200 118561792 (.branch 3136 114515968 (.branch 3104 113598560 (.leaf ⟨3072,112287768,21,0x9de744b0b22557d11bbe885ff442afa1f79d0cabe85de942b0a61557d09bbe845ff422afa0fffd07bd2835ff41aafa0b77d04bfe8255f40fffa077a502c2a6155f407ffa037a581bbe80615102ffa0157d000000,0x4b9b9ecca4508b2da6853c879a426151b45b2426b668402b7056927aa525e22ea861707f4c8c56ea0d299551db49c096f62cc74ceabc4f092d8670315e0b03cd33646b30⟩) (.leaf ⟨3104,113598560,20,0xdbca4dbba0cc29acaba0c0018bbca0abfa0aaba09bba08bfa08aba07ffa07bcb07bca06c28e6c2806aba05ffa05bcb45bba04c28a4bfa04aba0400003bca02bfa02aba01bbbc1bba00bfc00aba000000,0x249d385f0594e998d369225ff9a20121e469aabc31d897cf11e249e99ac058e448dd5a4f3c468926a667815b2a0529321a6b794bf2b43fa448e4b1950bf19b5968ba6b49⟩)) (.branch 3168 115875840 (.leaf ⟨3136,114515968,21,0xa56004ef002580012ac009000046f402185810ac007de003b0001d5800e00586de802ab00137a008c2f0456001ef000d80006ac003000016f400985e04ac001de000b000055800200000de80030bf81580000000,0x990bb4bfde1f6c423787e29dc917a33258615ab8322642a000098b1546e16d829bfba1112de71a49ca98478892a0dd1867321a5b84b49a95396d249257d8b31932e4f122⟩) (.leaf ⟨3168,115875840,22,0x97b0024fc00900e023ec008bf0022000087b0020fc0077b001cfc00700e011ec0043f400dec0033f400c02c02fb000afd002bf000a02c027b0008fd0017b0004fd00100b003ec000bf0002000007b0001400003f40000000,0x7834ac8c12a5f405f5921b420643272154a02b483d3c0095157a892d45596b009a88a0e7b4a29a5149aeda0f15053ea356b6604dc0d06d56d10d202543abc3f94fa8e0e6⟩))) (.branch 3264 120790080 (.branch 3232 119872512 (.leaf ⟨3200,118561792,21,0x983c04bc0024000110400878004000019e060cf0006003830000160f1caf00050038280001209008f000400001c1e00de0006007c300001412009e00044580200000c1e005e0002007810000041e001e00000000,0x3d8cc8a5d659ed09e9128c861dcb15006625e8a8570564ef0c12548a8430cd50b38c59512552680be4ad550d519c9166ec6a8c4ac19e8d6446c5ee458e89e8ee44732184⟩) (.leaf ⟨3232,119872512,20,0xd07bad07b8cf000c4598c4580c0000af000a0000904008f000844008005080000707ae707806f000644006005460000507aa504004f0004458040000304002f0002005c20000104a00f0000458000000,0x16170b0b968266ca000002cc3a807cd3237855b1181e21c48e332ee8b1bc9102b43578811232ccb0e2a98406a25fa0d6689711687048a1c94b0a1da33882cf60d6649678⟩)) (.branch 3296 122100764 (.leaf ⟨3264,120790080,21,0x9ffe04c12825df81245a08ffe0441e821df80fffc0781e03bbf01bff80aefc04ffe0241d011df807ffc0381e01bbf00bff8050740277e00fff00607802efc0121e00800003ff801077e083a003bf000000800000,0x51229aba167f66ca84b401eb76450ab2b3684f488ae42f9702869672d4f2c05cd2b5784eb1005865aa513c80334cc1e160c459788192300cbb42c7824592d0888ef464d1⟩) (.leaf ⟨3296,122100764,20,0xdffe4d07e2cefe4c43e4bffe8bffe4b07deaefe4a45dc9ffe4903e48efe47ffe4703e46efe4643e45fff45ffe4507d2507c44efe4443e43fff83ffe4307ce303e42efe4245c41ffe4103e40efe400000,0x24f38b22d30b2f11124769979058ee98f6368ba5c39a1c12244699c3c2c588d0f10e24721970458f647295a2bbc42491c664d115ecc010131326d264bc1b43a245064a5b⟩))))
private def g13 : Dir := (.branch 3456 130882560 (.branch 3392 126968184 (.branch 3360 124395520 (.leaf ⟨3328,123035648,21,0xa5600500002778012c3c09560046f002180010ac00800003ef001d8780eac006de00330f0195800c01d85de0022b000f78006c3f03560016f000980004ac00200000ef000587e02ac000de000300001580000000,0x53ffbc39d4e628b9f98cfb4b8de1dcc3e77872a9b69174131e5615422d2e63ee86ab9894546316c0c9b95a0eeadaa9a418a872788029d8117a3319a5b1034881513cd202⟩) (.leaf ⟨3360,124395520,22,0x9bf0023ec008bf0022030087b0020fc00800001fec007d0581efc0073f071c00206fb001b41606bf001a03003fb000efc002fb000afc00280f009ec0023f000803c01fb0006fc000fb0002fc00080f001ec0003f00000000,0x98b4c0229847ea511a81cb0871c10331864303cc56800000000a81ca15f2619911f7a8abd4496a286b5614d99d068da50a9b93a0f150512a356b6314e1ed06d56c9cd1e3⟩)) (.branch 3424 128392192 (.leaf ⟨3392,126968184,21,0xa5f4452aa227fd113ba88960c44aaa22375110be88855443fff81f7510caa885dd442b0621555109ba8845f4422aa20f75106c1883554416ea2097d104aa881ff440eea20583102aa880dd440306201551000000,0x7864b0e31e190a65345b14c81584dae0a398f18000262a5701c69382d5ef4006d2a67860b0d3d852ea557a812b4aa9e196c3647861a972916013205612ba2b3e640e8691⟩) (.leaf ⟨3424,128392192,22,0x941c024f000900002307008bc002200007bc001e0000741c012f000480000ef000380000d070033c000c00002c1c00af000291500a00001bc00060000141c004f000100000304000bc000244000800001040003c00000000,0x5a6258059a42299b9a0b9d04f2c04540d190e45445ea24b51365a8526b3a824ed2604d50505492cdb4132a8a92d58935f7411e5ab2346554dd0f0c95347382d66380d2af⟩))) (.branch 3520 141305856 (.branch 3488 139077632 (.leaf ⟨3456,130882560,23,0xf7f401dfe8035fd0067fa00ce180197e8032860063fa00bff4017c3002efd005d0c00b7f4015fe8025fd0047fa0039e000700000c780018000019e000300000478000800000e0e001bc0003000005070009e00010000007800000000,0x7a5dbd0fa03b6e48c902ac062240a3117f724ec8175c89f013e7a1cbcfe221dcf347a86c54302e01b50c0a8605433aa17eb4454cdcd0525a4529a43a0b9d049b6002d204⟩) (.leaf ⟨3488,139077632,22,0x83b802000007ce001eee00780001cee00700001b38006bb801a000063b801800005bb8012ee004800010ee00400000f38003bb800e000033b800c00002ce000aee002800008ee002000006ee000bb8002000003b80000000,0x6ae0bc78a20d686ba9042bc76e20d710684353c822204ad208088d3b56762130d5da78f2c41e10def20906aa8bc7b5e3866a9c80f73958a03b4f49d729848145ca3b01a8⟩)) (.branch 3552 144975872 (.leaf ⟨3520,141305856,22,0xdbb80360000d3b8030ee00c00002eee00b80002d3800b3b802c0000abb802a0000a4e0028ee00a000026ee009800024ee0083b802000007bb801e000073b8018ee0033b8008ee002000006ee001800004ee0003b80000000,0x72ec408f9ea74d6268847358a5e4cf106843a3c820dac00f27179271af7204aee606811c3d5d9cb77205d72bd4078dea46f45a7906355222112f23f884330515abeb1090⟩) (.leaf ⟨3552,144975872,21,0xa9c0053b85e9dc0140008a00004bb802400011380087700400001e7000eee007000034e0019dc00c000057700280001270008ee00400001ce000ddc006000029c0013b800800002ee001000004e0001dc0000000,0x806007558edec7647000031ad5c5bce2992e26a4d5e0122782949a5442c10f13209f630838a85c54a5cc449b4b8974b91a750c79519b0da04c6d644794fbca28d8ab027c⟩))))
private def g14 : Dir := (.branch 3712 154937344 (.branch 3648 150017536 (.branch 3616 148252672 (.leaf ⟨3584,146417664,21,0xd9c006bb8034000193800c7700600002e70016ee00b000053b802800013380097700480002270010ee00800003ce001ddc00e00006770030000167000aee005000023b801000006ee00177000800001dc0000000,0x714916d0d2619007f3bf8a4c4e214a87c79052b8862012f007f3bcaac32a00f677dd49844429d0e8b20a37960c42c621408720904fc0a3a412f11a66317402a98d42e28f⟩) (.leaf ⟨3616,148252672,21,0xd001c5bb802c00014ee00a00004ce0025dcaf2ee00900144800021dc010000079c003bb97dddc00e00207000033b8619dc00c0020600002bb800ddc006000027700100000670002ee77177000800201dc0000000,0x88f2b19aa014ec6557129402e43b0675833b8780001c55b00b8805a872f8eb447679000016a1162f676740000309498d2900ad638eb8a9e01801d3e3a529da758d3ee2ca⟩)) (.branch 3680 153425792 (.leaf ⟨3648,150017536,22,0xcc480320180c4480300180b00602b1200a8060291200a12802801809c48026018094480244a009006023120088060211200800601c01806c4801a01806448018018050060080000100000312000800001120000010000000,0x8175399ce053ef59d6b3544269ad82f2b6883c21f7a413ed64879603ca40d9e70295730bc09b9eaf6e5d89035b96720412f5247a1e388018b2d009a7135402656b6cd1c6⟩) (.leaf ⟨3680,153425792,21,0xb00005442028910140017a00004c4222400011108082440400001e2100e48807000034420189100c0000588402800012210084880400001c4200c910060000288401122008000031080100000442000910000000,0x639cb8c22015e1d5d3b6e9d9358ddee3587199973592791007c3c23a4ee6213e8804904bb1a7dc66ee3422ee1a4f91c60a5dba3afc3cc64dc6102da6b70bcc31e5ec6e2e⟩))) (.branch 3776 158013376 (.branch 3744 156721152 (.leaf ⟨3712,154937344,21,0xd77fe680003270018efffc00005ce002ddff160000a9c0053bfe2800012efe09000044e0021dfc10000079c003bbf81c0000d3800677f03000015dfc0a000049c0023bf81000006efe03000013bf801df0000000,0x269019ad8cd1218673b3bb8da0bb60769479909b9fa05c0c6cf71bb38db4bb3e940671a417850ecc8f3433773c0c29ad00f322797c9b89205cee61d814a3d5458d6900ac⟩) (.leaf ⟨3744,156721152,21,0x9640048000236faf1b7c086414400001f6f80ec8007000036df7d99040c00005dbec2edf0159040a00004dbe0232000f6fe06c8003000016dfc09901c4c800200000edfc059000200000dbfb86dfc01901000000,0x330ca115037de39ce3c4180000d1888429422486dc0f0df00f32f531e0ccf0af10dd4436c83156d2ed34d69bb135bc58fea1a869b11366cccfc846d0dd68e8d4f0ecd303⟩)) (.branch 3808 159717216 (.leaf ⟨3776,158013376,21,0xc88605ffd02e20815ff40900004441c200000f104072420380001a2080c000058820292101400009107e42420200011000007107a38820192160c000051040200000c41004908020010088370441000908000000,0x8193409a2414511155b20268716e18d30f882aaa21dc1fcb75969bdb4d8c99822d628831127f0cfc42c5c41b71aad930ccd10a5b8834e25a79c4da7163520b51a6a84d38⟩) (.leaf ⟨3808,159717216,21,0xa000bd0004262251248a08ffd0444282091410001f78890392281c0030dffa0688903122817ff40b10a04ffd0244281091408000038890192280c00005ffa0288901122807ff40310a00ffd00442800914000000,0xddc0e864f0bc0000343ca0ff108021ae43c15c03acbd6678143c18443b1108320d87162403f201f65e764a3fc0380bdd478293bdcc43ad0ffb20da79514439621b06edf⟩))))
private def g15 : Dir := (.branch 3968 168962560 (.branch 3904 164112384 (.branch 3872 162357248 (.leaf ⟨3840,161046528,21,0x9dba84b22ba59001200008db8043200200000fb7577db803b22a1c0000db7006640030000176ebeac8a05000026dd6136e008c8a0400001edc00d90005b7002640010000076ee02c8801000006dc001900000000,0x26678b0a90534d34a2626195ad081c1bf01d0b1e2040000689542012107c37187880807397aecf0e678598875a20e641b0d22a7867bc3609bea840800001a17d0732a12b⟩) (.leaf ⟨3872,162357248,21,0xcdb8e66dc031904180060bdb805b2382b6e014c8009db803edd01d9160db7006640030000176e00ac8004db80232001000007b7403645f180000b6e885b7002645d132000800303b7001640006dc001900000000,0x254bc8094ccca6ada4b8f9ed4165c6d0d6b0102d9cd35b6b7426995bc4715160e1015bccb4eb9a7044c761699c418893a067891616a0b84d602987568872dbf9a6ecd3ae⟩)) (.branch 3936 165353216 (.leaf ⟨3904,164112384,21,0x9000044e0021de01000f077780380001a7000cef006007f2ce0015de08aef005007d280001270f08ef00400001bbc00c0000538002778813bc00801dc400e019c000bbc505de00200ea1000004e1801de0000000,0x69853c449509e8c245b8eb4cf1a6204b891685c4160932465491676401e4d9ba97ed688034c29e202f12e24bf19c1059124931882b9262ccdea2bae412e1abe92fe6d10a⟩) (.leaf ⟨3936,165353216,22,0xd7fa031fe80c44c02ffe80bc4c02dfe80a7fa01e0000680001911c0600001711c058000120000444701000003c4400e4900380000d1100300000b1100292400a0000244700800001c440064958180000200000447c000000,0x7aa1b966a40e2e55a8107bd40de84f90045abca69fda5089ae6a05aad95536eab691694bbc3f94fcae0e6697dbc3ede1f8a77e45e430ba9c19000009867ada7d37d8b776⟩))) (.branch 4032 172692960 (.branch 4000 170857856 (.leaf ⟨3968,168962560,21,0xe00006cd8035d701a0000c9b0063ae030000173600b75c05800029d7014000099b004bae02400010eb80800003bae015d700a0000475c0200000e6c006eb803000013ae008000033600175c00800001d70000000,0x71a938dd8bbca94277191176f0ed12f3473695c0be5ad26f329798e9b4c60612e631815abd565ac3b10a26b37bcb162104878e9055357e5e59ef2a0360bc0abdcbdb0283⟩) (.leaf ⟨4000,170857856,21,0xd8a40692a03400c191480c00305c5202c950160060a8a4050018262901200607000034520180000b14805254028005d4000091488400001c5200c95006000028a40112a008000031480125400800002290000000,0x3ba8bce84decd03546b5b3cdcde6946e8f8190b991e0598f536632a402b18da2e3218061874d8ede0764d637738e25c6ce5cfb4a0240244f0ca93f98861a1ff24170c660⟩)) (.branch 4064 174074368 (.leaf ⟨4032,172692960,21,0xa00084c5082494412001088a17445082094410001078a10392881c002ee001068a1431288180038b14205251028007d2284084a204000c1c5080c94406001828a101000006284024a20100000450800944000000,0x5b5fb4f01a80a4da7164ca86ada7de4dcc3396a133037b83a853c4534eb09ad4677733af066d8ef0ee3c92f3c1de69e7066f168197b1bf1c770e3b92f27a5171c7405ecd⟩) (.leaf ⟨4064,174074368,21,0x975e04800ea4000113618875e0400001dd780e000069b0033af418005cc000059b002baf014000093600475eba3af010005073600375e0180000a6c004ebdf200100cd8005d7b02ebc01001004d8001d78000000,0x33e78b1a106ea6aa74c3db44496e32d3df6a18135b458f0a19269f1133eccd2884ad0df90e9e0f1240000345b211c509401b8d3c4040418bd7c78813c34443e510cf20e4⟩))))
private def g16 : Dir := (.branch 4224 181081364 (.branch 4160 178530976 (.branch 4128 177149280 (.leaf ⟨4096,175314372,21,0xd8a5e6928f33ff39914bcc251e5ffe72e297964a3caffce5452f27ff39314bc9251e47fe7222978fff9c78a5e37fe713fff89146c3fffe1c50f0c94785fffc28a1e0ffff06287824a3c0fffe0451e80947800000,0x71cd38f28bc2e947c71c0979b4ef0ef38a36d940d05ac6af35779971b402062ee5d78159bd4016cdc9a2e5b9e34d9a20b0a8b1708a2de3da7ccd3d7264e0b5ba20ce49f9⟩) (.leaf ⟨4128,177149280,21,0xa25504fffe262a8124aa08fffc44550200020f152072550380041a2a5cd15206255030004162a40a4aa05000ba8004122a5084aa04000e1c5480c95406001f28a90112a8080030315201255008006022a4000000,0x71d197918f04ef375369ac0c716db8d3f36a2093510593aa1a16a0913568ce8684e20df88eadcf132d3e526c399f28cf821a983c1938f88bdb2783779d81bd12069ec672⟩)) (.branch 4192 179863560 (.leaf ⟨4160,178530976,21,0xa00084cd5825d5412001c89ab043aa820003cf356077552380069a6af0d35606755030006166ac0aeab05000624d5811d5608000e39ab01baad0c0014535602755b90002066ac02eabc1000004d5801d57e00000,0x457cb0f496d823f052bf091cf858ba755d23ac8ad5cda9e84484b369edb186beb6341f4b960588e902b3e2bdc91b84482067ab0db39e151a8064cfd33d419fac36587891⟩) (.leaf ⟨4192,179863560,21,0x8d5714381621bff1094f87d56c3b7fe1d2a28e94f86d56c3381619bff0c94f85d56c2b7fe152a20a94f84d56c237fe1129f07aad834a9c16aaa09bff0495381d5540b7fe052a701aaa807007837fe012a7000000,0x15829b5cd086c96413dba3c76c9938c0d735c49b4fd085095ba3dc9406bcbd68b2ce3d79445ae41ff0165b044aa455876ab5dc4d6cb0f716cf23eea0e6c1d3654d34770e⟩))) (.branch 4288 183440640 (.branch 4256 182260992 (.leaf ⟨4224,181081364,21,0x88aee412bb1fffd8f15dc725b1b92bb1bffd8d6af468aee312bb17ffd8b15e85257627ffb122bd484aec3fff81fffb0e2bcc64b643257617ffb0a2bc83ffec18ae6092bb03fff81ffec08aed045730095d800000,0x4dfdb10f56db43f200e721d2954d04770e4619b0f256d223ea72bbd91c7458c4753c23ad0000058886ddf422a25918f6cad3552d8e1d4748eaa646c163928b80ea5e4757⟩) (.leaf ⟨4256,182260992,21,0x88ae0412c0200000f15c072580380001a2b80c4b57625803000016d650b15c05258028000122b98915c0425afa12c010000076b2038ae0192c60c000056b2028ae0112c0080000315c0100000457c00960000000,0x5532310416bda9b8161e52d8687ca41d2d787f2991cf0a88ad67103b4bc07ad85a1f0e369d1894bec776c45e896771855c77204546b06d662c511ebb044aa9318840b634⟩)) (.branch 4320 185406464 (.leaf ⟨4288,183440640,21,0xe8b40712c037fec1b1680d264067fc0322d0171680b258057fc02a2d013ff6098b40380001a2b80c000058ae0292d0140000915c0400001c5700c96006000028ae0112c0080000315c01258008000022b8000000,0x4ab4c05e8bd6079b67a924844a04e4f3d4888fc82f203eae50c80a75820282e560a8546729e5ea24b3194b084aa7f58724b53f4d4438729a5089aed68d15053e438160da⟩) (.leaf ⟨4320,185406464,21,0x98bc0445e020980100070800003c5e39e2f00e4c0070038345e0189b00c000058bc0293001400f8a000048bc0213601098008000038bc0193000c00f06000028bc0113000800003178008bc0013000000c000000,0x80b135405e3764d0b50b80af4543eaf1be26981aa0d0e22b2834aeabc6c49a72c1aa35989b1c9077894b33d5cc0640be28b1d13d5dc45a24309027e724540628bca6b225⟩))))
private def g17 : Dir := (.branch 4480 191397928 (.branch 4416 189076480 (.branch 4384 187837368 (.leaf ⟨4352,186717184,21,0x826cc41360200000f178070000345e0189800c005058bd72c5e0149800a005448bd5213601098008000038bc0193000c00b86000028bd0145e0089b0044c00200000c5e00498002005810000045e800980000000,0x36f600001659e95c6697c16bf8e9fa47531637a8ae0e9e24746152c1b4a107fc95c03d933c710996cc09c35ac9ad64da6a83fe4ab11edd603345e9459569eb5222d5213f⟩) (.leaf ⟨4384,187837368,21,0x9001444d1221d0c10e848800143cd121dd090e00285ffe42cd1215d0909ffc849a2423a2211d0907fff839ae41ba120bff9053448274240fff20668902e888174240800183ff90134480744603a2200000400000,0x3db6c0674bd24b2b33d66445ae42710163620f3861da59cb62e70cd2db9da4343fff3b6e30bb14c120000698216b08e93a474632168b1e08f7891e8239e18fc4585c2c2e⟩)) (.branch 4448 190256128 (.leaf ⟨4416,189076480,21,0x88bfe41300200000f17fe72600380011c0000d17fa626fc31300180000b17f850000245f810980080010400001c5fb8c98006001428bf5113780898004000018bf0093000400382000008bf00137800980000000,0x1efe95b288da42c573a9011d68c4cc2c4236f4211192bc47b20698716c30ea0c475431328b1e0ea38475515d11b7dd087896213dbe3c6f4989cc15335d49b68908a49577⟩) (.leaf ⟨4448,190256128,21,0x88be041300200000f17cc78be039377dc9800e00006b610345f0189830c00005b6102c5f0149800a000048be0200000e2fe064c0030000145fc0898004000018bf80937dc49800200000b604045fc00980000000,0x45e8b881da5c63d372ccf87150e7e2a5b93bb622f38b4fac2a83b9022dcd8379312889465821d5466c3fb5af126f358846b6781f440729ce88ca6243b8723021878eb628⟩))) (.branch 4544 194543752 (.branch 4512 193290240 (.leaf ⟨4480,191397928,21,0xe49ec6eab63355b1493d89d5cc4a4f62357310e198849ec3eae61d27b0dab9866fec324f6175730adfd8549ec26ae611bfb0893d83d5cc1a4f60b57304dfd8249ec0eae605bfb0293d80d5cc0386bc127b000000,0x987ac4b1a24e760aba0b9d8341538aa835a892cc98ec208aae561dcad55136c0e1d36942a6ef5a34d4144914e5843156d6c4575b00a71c58804b6301f1f074654c0e7854⟩) (.leaf ⟨4512,193290240,21,0x96580480002368010cb3c865804005fe00000fb400790403b2c01c00f0db40069040332c0180000bb4005658026d041196588cb00400301ed000d9600600602da0014820099600401601da000b2c001960000000,0x52abb87a5a5543d002c9186e70e6bca4f83baca2c5cb4eac2573bb3a2b998355316989713cd807ce692eb2d29b08a54a225a86610e1db6d12b46f1a98ad44bb54934c160⟩)) (.branch 4576 195649879 (.leaf ⟨4544,194543752,21,0x86fbc424de200040faa7876fbc3a4de1b5508daa786706bb37de1926f0c00185d53c2b7f41526f0a00184d53c237de1126f07aa782d53c137de0926f03aa7816fbc0a4de0355501aa78070778383a0126f000000,0x7864a9670f0bc8a6a70fb34abc7a1c59150e329cbbd4ac6789145c3170a984da78274525b069662a511e062bc38699a4e0b57b70f8b4a9879ea592b0ded0e8ed84f67897⟩) (.leaf ⟨4576,195649879,21,0xe64d4effaa776553ac9a9c64d4cecaa6593531b2a9864d4bfffa5f6552ec9a96d954b326a57fd52bb2a9564d4a7faa5365528c9a93fff49ecaa4d93525b2a9264d48ffaa4765522c9a90ff5486caa41935200000,0x5a33b452681db229b9116d8346844f60c454d12a08ea24b325cb0822aae58748b5044d7938709a4c09ac34c05d04ca448360f1551a30f596a9c9b2261cd2d5a87abc1cc6⟩))))
private def g18 : Dir := (.branch 4736 207425536 (.branch 4672 204017664 (.branch 4640 199581952 (.leaf ⟨4608,197667584,21,0xe7480700003400014e900a00004ba4024000113600874804157c200000ee9007000034d4019d200c000059a802ba401400009350047480200000c0000535002748010000066a002e9001000004d8001d20000000,0xa8604c962642b60aaa111582f15276a782a86722b82643560ce54c230ccd689c99d270d1348a534b8d17aa09348a0189a6e19d69022d311c33ed2114ce6a5eaa8279229d⟩) (.leaf ⟨4640,199581952,23,0x859a0106c202066804005007f5e00fb3401ed8403ccd006f5e00d6c201a668030cd005ffe00bebc01766802db080599a009ec2012d84024cd001f66003b28006650007b3000d940016cc00265000400000766000b280006500000000,0x810d35a8de6b4f4209059c08c5cae302959820359f9e5f2f308885b4826203f6e54380ac39439c9950129b032d056a82db606da0e2d81a95048a73aa8604c8e58844a6df⟩)) (.branch 4704 206188032 (.leaf ⟨4672,204017664,22,0x815802000007c7801e0000747801c5000700001b1e0068078191e005000012018044780100000380000d1e00314000c0180300000b1e0028060091e0018000051e00114000401800c78002500008060011e0001580000000,0x7a834855e06a9304879e64444641eb032172bdc0a9e4092c6e571dc3c09e40a8e42880919743d626a94923c3ba522240a6e3fb8095177f1298701142eea1dfa9e8d120bc⟩) (.leaf ⟨4704,206188032,21,0x90007480002264010e3f0800003ce001dc400e000069900338ff19c400c000059c002cc8015c400a000049900238fe11c40080000399001b8800c00004e200200000cc8005c7c02e2001000004c8001c7c000000,0x15f928cc1e2ee4dae34d1a1bd9639c953378b0134fd431669fb3572a0bc526b2794f80a897a396328796f889ac856a04d32054721b40514bcc4b17a4a73c04e4bdc47906⟩))) (.branch 4800 210906752 (.branch 4768 208998848 (.leaf ⟨4736,207425536,21,0xc00005c78fae3c01601c4b00e05478eaa3c0145618a000048000223c0105000800e8400001e3c5ce5000700e03478018ac00c000058f0028070123c0085600400001c7800c038051e0008f00014000003e000000,0x506c0b3a1061249c5332d0aed906728653781fc4161a962f18326ad480cc5834f16f26771a3210d56b1e34aad1a2d90a9c869758daa5444f12294f16a483c5c09af4a14c⟩) (.leaf ⟨4768,208998848,21,0xe27206ff903638819fe40c8e20613902fff417fe40b8e605c7102c9c815ffa0a8e605151027fc8131c408ff2044710209c80ffe4078e2037fe81a39807fe40300001471007fd0031c700ff2004710009c8000000,0x88af4861e051120547229c05c8bc6ab2064a98254c202bc5e8e3cbbbd45a42eb034698273cf3e224320fe812fb943203cb104b5b9e3505d88d6c4bb882c352ade2ac4c86⟩)) (.branch 4832 212086272 (.leaf ⟨4800,210906752,21,0x898c0438b621c30100020798c03b8601bff00bff80598c02b8bc15c300a000e4ffc024c6011c5e08000039bc01b8600bff00531802717e138600800003ff8019bc00cc6005c3001ff80098c0038be01c30000000,0x80bc979a964b87a6088ab4861e02b2d4c378cc134a141942bfc50d2bc65c9a8c6a2043a82c8612aecf17026b52863cd5846ac23600a0d89283a7a6280c097be163787a6b⟩) (.leaf ⟨4832,212086272,21,0x8005f400001e6400ee344771a03802e9c0170d3818671003000015c400a000049900238d410015c80000399001b8d50c015453800299001388008000033200171ae0b8800401402000009c0004c8001c40000000,0x163b11d0522c2475231bc8b07058386d7b5933a56c9a5705a973a3311d3c588c46aa3a2711c78521e6c5a41c225344f524f183266e2844cd5826ac1363ca0e3929227aeb⟩))))
private def g19 : Dir := (.branch 4992 219615232 (.branch 4928 215834624 (.branch 4896 214707950 (.leaf ⟨4864,213193024,21,0xb8ed0593b02bffa951daaa2a904ffb02639811ffdc88ed04473020aa41054c07ff603c7301bff80d1da048e60213b00ffd8071cc032760180000bfd8051d7022a600ffb006398024ec00ff6004730009d8000000,0x2351246648e862b9d36b5ac9412b4c4c0e35d420fc0da88842d59082560d64ea7aef61c0b857da4f4b58670b72dacda39e3fee3b2eb0a954ae40000696c96a5ce8604743⟩) (.leaf ⟨4896,214707950,21,0x870893ffc49e6224ee21277089380009a6e24ce1125ff892cc4495c2249ff12498892388491c224800103ff891cc448dc42c6e21230006180028a6f1453712270890ffc485c2241ff12098890388881c42400000,0x69412d67dc30cb6da68ed8fee0ebaec29252f900001a57659b239be11c88c66a2c732404a46188e8c63a1161c0b0e0dae0844e5929a5695e140752348ae11cf8c7fc2c3e⟩)) (.branch 4960 217780480 (.leaf ⟨4928,215834624,21,0xe6760633803000017b000b670056c40299d810ce00800003ec401f6000ecec076700380001b6200ccec06032bb0180176000b20285670026c40119d808ce00403001ec000d9c00600002d880133b0019c0000000,0x54c83107dc26ed20d5ac034a29377ec45270b32d87da3409c765ad5385716ca03f0b0eda9d17584d0785452ca34b14b3c074463a96b09054b3c0000614ba2cf18740e170⟩) (.leaf ⟨4960,217780480,21,0xd8f40695a0349e019ff00c8f40613c02ffef17ff00b8f40593c02bfe0151e809ff804c7a0249e011ff608ff80447a0209e00fff6078f40395a01bfe00d1e805ff802c7a0149e009ff0048f401ffd80e3d0000000,0x35969b20d0868944e3d34c0604bdaeb1bb3d384457243090276902d3916a02e05e225903a54fa02ba5e753cbcbd49242a9026d9829bcf52223f20f4812bb943202980000⟩))) (.branch 5056 221974528 (.branch 5024 220794880 (.leaf ⟨4992,219615232,21,0x88fc0414002000b90000078fd03c7e01caf00e500070000347e018a000c0058600002c7e814a000a000048fc01c7e00ca0006007030000147e38a3f0045000200380c7e004af002000008fc0014000000f800000,0x3d92bc678996ca18d35b41ada0dae083fe4a871edce03185e8159399eb4622cb218780acb52c1e31a4ce050c78acb54686f19726959aa0d0f18b2384accbc5fc9a5ca207⟩) (.leaf ⟨5024,220794880,21,0x88fd8415e0200000f1f8072800380001a3f00c50006002030000163f7cb1f80528002801114008091fba48fdc215e610af008000038fc0180000a3f0045000200280c7eb84a0002005408fd5015e000a00000000,0x1fff9d9818540a587000034b64b55c743023a198c1c58ee467348bb91cf0c4922c3116189b6450894b2904ad9b4b28b5ee747523a98b1ace8344746154c9b59d07fc955f⟩)) (.branch 5088 223154192 (.leaf ⟨5056,221974528,21,0x90000447fba23fc1050008000a3c7fa9cafc0e500070000347f818a000c001c600002c7f814afc0a500050000247f810a00080018400001c7f80ca0006000028ff00c7e004a0002000008fc00140000008000000,0x319b0b1ec8cec742e23aa8ae60dbf084394ad59ed8de30e4c8951039ae04db0c84154a701ebda02f65e3d592e9e99e22af217c80acb0e75c2dcd28a5ad8b85fd6dc4d1e0⟩) (.leaf ⟨5088,223154192,21,0x98fd847ffc223fc104ff07fff83c7f81c9fe0dfff068ff0315f9d89fe0bfff05b7fc2c7f8149fe09fff048ff6213fc0fffe071fee327f817ffd0bffe051fea22bf4113fc07ffe031fe80fff8047f4009fe000000,0x8909581ad545cc3f15a9c26d75883ab5bb1ebd07091a2cca56d3b8722e51878eb56a1e6e956ac8c3e2c3f3a0d11d64c4d82c3136e6a10d12a627a99696f96bb8e83e4752⟩))))
private def g20 : Dir := (.branch 5248 230100992 (.branch 5184 227610624 (.branch 5152 225665024 (.leaf ⟨5120,224464896,21,0x90000447f020a0010000078fe0380001a3f80c5000600002c7f014a000a000048fe0215f5d000007702838fe0194000c000051fcc28fe0115f7c8a000400001b8100c7f004a030200000b810047f000a00000000,0x692b26da9a34541099148d83715648c4445ab1a70258800b5861ea8072914abe785445b63881da5643cc42c6806f796320a51d3bb622db4b676c27e3b9022c85836b30da⟩) (.leaf ⟨5152,225665024,21,0xe67806ec04359e59acf00d003066c00319e0180060bd8005c8202d9e0160760ad800533c0259e01200008d800433c01d9e009b000467e01ec000d9f80607c02d800133f00760002cfc01000006c00019f8000000,0x892cbcdb47d9092732d9c308514a2a5baa61029db6d13a46f1d98ad44b1d495ec1139851c49ee23e760aba0b7582b55344a831a877cc96ec1aeaaae61e52d33d360ee1ca⟩)) (.branch 5216 228753568 (.leaf ⟨5184,227610624,21,0x88f8041400200000f1f0068f8031400180000b1f005280028000123e6091f0042bbba15dc1000007708838f80194000c000051f3c28f80115dfc8a000400001b8400c7c004a0f0200000b840047c000a00000000,0x45683069661d1123362bcb851da4a8b57570eb34a10794a58750dea8e74d84b27897529db873da4d63cb02c1986d68e43ea48e3baca2b70b6d8c2363bb3a2af983433165⟩) (.leaf ⟨5216,228753568,21,0x9d7304b7d8251ec11ae6086fb0423d81f5cc0ee6a0747b036b98191ec0bae6056fb02a3d8135cc08df60447b01eb980dcd6e68f603000416b9809bec048f601d7360b9afc51ec0200000d730037ee011ec000000,0x55bcb0f25697a9b6f70e13490136769899a09948906c182aacb61fb2d3fd3754c3c05a8b0f3b8392ea5233c2f22bb9c3b8d2711e59870c949e0789145a6175a1849c7827⟩))) (.branch 5312 236334080 (.branch 5280 232087552 (.leaf ⟨5248,230100992,21,0xf0000747c038a001c0000d8f806940034000191f00b8f80594002c000151f00a280050000263e012570090000447c01e3e00e500070000347c018a030b1f0030000147c008000031f0012ba008000023e0000000,0x5a0e268f9c344d2124d63345ea81df22806275b8675a3e2b4d970cfb47f934729811a09e48a7568e4d149a068c8a6c00012246b055d089ec188aa5154585449664b96104⟩) (.leaf ⟨5280,232087552,23,0x800000fec001f66003ccc00699800d01600fd8001ecf00399e005ec000b678015b000299e00501c009d80012cf00219e00401c007d8000ecf00199e001ec0003678005b000099e00101c001d8000320f0059e0006c00006780000000,0x606a4c1ba2451122e88c880002c0cb41cfa0f1581b6838b606a544e29e86a1813239621629ceea18132589913d826e844560bc54dd2a006a1668ae0990d582c15410c34c⟩)) (.branch 5344 238431420 (.leaf ⟨5312,236334080,22,0x800001f35807b9001e0000739001c00006ce6018e4506002b1800005cd6016e4005800015358053900145600500001339804b900120000439171000a0400000f39803b9000e00003000006e400139000400000ce60000000,0x48dc96bb582d0a46b7019a907d0eaaf3311f4aa4aecb770c166522416c3182ba764343d71b71e61bf12c3265b1aee545f86dc19867c4b6224fb001d800928e150ea8a3b6⟩) (.leaf ⟨5344,238431420,21,0xdffa26ccd135c6899ff44c71aa6000c2ffe8973524b71a257fd12a6a494e344a2aa24ffd12672492e3448ffa2438d11ffe88f3344771a237fd117fe886e3842ffba138e107ffe83ff4419c6d8b8d101c70800000,0x44d9b05c2628112e779488f9a126145b9760d8a9278b6dac18c3b78a2448ddc3313e8981c007d48fcc104987144bb22506d2db6b1e351987dfc923c0e00400ede4d23eed⟩))))
private def g21 : Dir := (.branch 5504 246164480 (.branch 5440 243863552 (.branch 5408 241526239 (.leaf ⟨5376,240288256,21,0x94700480082354010dfd884700400081f5400baa0056f002a3801354008de00447001eabc0f54006e3f7371f81a3800c00105aa0026f00123800755f83aa00171ff8b780051c00200000d500037fe011c0000000,0x60e31e1f149d45c52702e1e195494ec527708d347cd6a76e1bc69120f1c8aef81bd71cbfb0798f120a50170d43483c78be57030d229c5754730771d44e416cbd83cc7733⟩) (.leaf ⟨5408,241526239,22,0x8b18860c6217fe885faa217b1885cc6215318853ffe1431884ffa213ea884ec62136a884cc6212fff848c6211fe8847aa211b18845fa2116a8844c6e11318843fff80fff843aa210c71242c62106a8840c6ed031b8400000,0x8974291b9820930cc8961c49c58934a7286238b840da36cb4dd7835ad3312db2c53c7090b47c96a60e1aa69048f14caf221be11cd430780f12aa4e978328ef80af061b81⟩)) (.branch 5472 244934007 (.leaf ⟨5440,243863552,21,0x82ab8400001ee510f1c0072800380001a3878d1c0062abfb1400180000b728058e002945e1400009728048e002140010000071c00300081470b0a380045160200000c70004a2c0200000b9400470000aac000000,0x1bb93081cf13ea51970d9b487078f455cc0d9fbc1a548127832453c1757183ce78374536305fa628712dd79688f8b527745d6a60e4a9300ba7cc1b93bc3a23c4dcf9313b⟩) (.leaf ⟨5472,244934007,21,0x8fd44c6aa2618d12fffe07d544bc74c5d8d12dfa896d544b31a5598d12bffe85fd44aeaa2563a52ac6894fdf0a6aa2523a528c6893fd449eaa24d8d124c6891fd448eaa2458d121fa890d544831ae418d1200000,0x61a62d11877f21c3e523a1e15d1348e1c069100f218af161be07836a9150f1288ac62ea7b07a8f05689a960b84c3da23b6c5497092347e56a86e1bc690f8f1e0aea41bdb⟩))) (.branch 5568 249965568 (.branch 5536 248057856 (.leaf ⟨5504,246164480,21,0xe0000680003272018e400c2b70600002e6a31656e0b000043900200000ee4007000034e5019c800c000057200280001268008e400400001cd000dc8006000029ca0139000800002e4001000004d0001c80000000,0x9123ad1752deb40b63dc948a1000007af290f35822a8403608e54aa2a01aa1bd3231b0522a92d86bab4074d2138691a3fe9a1c4bf95036e438f605854dab0df9686a9a5f⟩) (.leaf ⟨5536,248057856,21,0xe2a807000036380191c00a00004c70024000111c0082a80400001ee5e0f1c00700003470018a000c000058e002940014000091c0042a80200000e380051c00228001000006380025000100000470000aa0000000,0x5396d430264b13215b04dd088ac146a98653f0d42cd1867321ab0452a73d8632b3ad4cea385f1a3c099ed4bd6d031643c8c4be70c434725693ce17968ea265a92f3540d6⟩)) (.branch 5600 254051200 (.leaf ⟨5568,249965568,22,0xf80003d3458f15e83c0000db90034e400d0000333800c00002f3400bb9002e5780b80002d3478b15e02c0000a000b27346094d18245780900000ee400380000c00001b900060000139000400000ce4002e40008000000000,0x914b80000f58f22518811440916718b28359bb34352809679d6911b00000f3c922390000000000000790190a858196839f41e2b02ed06d6c0bea87553c5d426a642ec423⟩) (.leaf ⟨5600,254051200,22,0x9232023a88086a2020dc80823202000607ea201edc9876a2015a8805382011a88043720108c803ea200e8c8036a200ce08026a2008dc802232007a8801b720068c8016a2004e0801232003a88006a2000e08002320000000,0xa06748a0d67f6d10ca04a9e98e450a00009115b100585d8c459709eb45316844f02e5a09acb5588c0e14e68ae2d0d5c282d1634c0ea5baa8195228759ec2594e817c7b6a⟩))))
private def g22 : Dir := (.branch 5760 282474496 (.branch 5696 263000064 (.branch 5664 258302976 (.leaf ⟨5632,256467968,21,0xdd6006c7f035900191fc0c64004eb002590011ac0086400400001f5800f1ff07640036b00199000bfc005d6002b20013f8009ac00464001ff000f58006c800264000ff000758002c8000fe0006b0001900000000,0xa82322b3a63ca8a8b98fbd813a83bb6064543929c82a0788ae498cd580ed513cc29a597e26271c296d18a4c9c344aa81372244623438529a2f8b45770a4b461531b89749⟩) (.leaf ⟨5664,258302976,23,0x8d900116b002264004400008758010b2002064004000007f5800fb2001e640034c800680000c32001800002fac005d9000b32001264000fac001d90003320003d60006c8000b58001320002000003ac00063f800b200006400000000,0xa08f580694dd0a666a82e4c7018718a62aa82ecc81663c6c34f613db0d914b55505c9902cc81e62b16027a0d1d078ac09341b5b02329ffd4ded504645624c67d87cea6a1⟩)) (.branch 5728 279197696 (.leaf ⟨5696,263000064,24,0xf52800ef2800ed2800ec6800e92800e86800e72800e52800dd2800c72800c52800bf2800bd2800bc6800b92800b86800ad2800ac6800a92800a86800a72800a528009d28007d2800280000271c00251c001d1c00080000071c00051c00000000,0x80e7c42e1e4cf10867938bcae203c701ce80c7c42ba215510b878f1442322119108678f2c4269e3daf20a80cdc063202cf0112b00d504468277413bb00ad049e82a5601c⟩) (.leaf ⟨5728,279197696,22,0xc5000300000bd0002e0000b50002a0000a50002800009d00026000095000220000850001800005800015400048000114000400000f4000380000d40002800009400020000074000180000540001000002000005000000000,0x718ba4d060162934c886dc03260162b0fb8055a4cf621c110e6886940389c5a700fb7192b8c75272900c649c4443b5c5d0e32a49d538b90eb32f32b80f43ca7de61701fc⟩))) (.branch 5824 291076096 (.branch 5792 288192512 (.leaf ⟨5760,282474496,23,0xac0001550002a0000534000a400014000027a0004e000098000118000220000434000800000fd0001f00003c0000680000780000e00001600002800004d0000900001000001e8000380000600000600000800000d000010000000000,0x4a0db8f24ed78f3d7816d3cca1e74b02ea814fc4311e5a5109a79703cc66052b026e80d1c0322018f00dc7147c0389a10700e0806e341a9a0bf00e57174403b5a0aae312⟩) (.leaf ⟨5792,288192512,22,0xab0002a0000a30002800009b000260000930002400008b00020c000800001ec000780001cc000700001ac000630001800005b00014c0003b0000cc000300000ac008230000800001b0000600001300004000003000000000,0x4a0f34f88cfd868483ba4b9150eeeaf3eb811438e31c89c944072159dcfde82b030a79a1bceba05cf02948072b8c7201d4764d71b6b8fc527f900ab49f744361c698e403⟩)) (.branch 5856 293222400 (.leaf ⟨5824,291076096,22,0x800001ec030730001c00006b00f9ac0006800018c03a630001800186000014c0005000012c02e4800010c000400000ec000380000cc000300000ac0002800008c0002000004c0001000002c00e0b00002000003000000000,0x788bb8899a7c0d433167420d4de2782be141b71a9380000d3f36a5a8b069a886674142bda511de1dc849742b3a4fde0242941a888334ed5a8a22c0b41f8b515ccf5a8599⟩) (.leaf ⟨5856,293222400,22,0xbd0002e0000b50002c0000ad0002a0000a50002800009d0002400008d000220080850002000007d0001e0000750001c00006d0001a0000650001800005d0001400004d000120080450001000003d0000c00002d000000000,0x428025145e1a284564286250ba021e94468887bc3b9e1f284087868a0fc5429ab0e378652113109f493cf8089a4f8e221901228091a52aa020e939188834440e21f0d36d⟩))))
private def g23 : Dir := (.branch 6016 309164032 (.branch 5952 303839232 (.branch 5920 298858496 (.leaf ⟨5888,296368128,22,0x900002340008803ba200e0850002000ea800001f40607d0001e0000700081b40606d0001a000060000120000400000f40003802c0c00002d0000a00be280000940002002e874018180000400000d0000200ae05000000000,0x7880bc4b857fc465078950ad75041a6a9f000034428ccca6a970000342b1a1acf0f169c4bc472424ed4146a2d8b4060118f13c15f51ab69a21cd3de6a4a8b015a8706659⟩) (.leaf ⟨5920,298858496,23,0x94040125000230100454000880001080801d0100240000440000700300d0000194000300180580000aa0001400c0240180450160600000a00001280002003c0300000540000801fc1000001a0000200fa0400000501e00a000000000,0x797ec42c1e618f3578157c0a0e0332f0cd786226dd5a5c2f0fe5239bc3ede1f8a88c533a80001e1ded36078892a33da736d3cf166720921e2622c9540f09ae540000d100⟩)) (.branch 5984 306984960 (.leaf ⟨5952,303839232,22,0xbd0002e0200b50002c0000a8080294000a0000260200800001e0200750001c000068080194000600801800005d0001602005500012020045000100200400000f4000380800d4000300000a02002500008000018080000000,0x726e1e1dde993035e79d83d13a065502d68072b8dee01fcd08c71f3b91cd28a89454806325126220ae3b07242252052902e4353bc1bd0fa0600f35479fec0c3e057710d5⟩) (.leaf ⟨5984,306984960,22,0x8008b9f4000780801d4000700001b400068080194000600001740005808015400048080114000400839000003d0000e0200350000c00002d0000a0200250000800001d000060200150000400000808001400000080000000,0x1620b5500d02a86354a783c33509c0861c4a5440419292d10f969efb551c588e84336aac9a3210cc694c16a7a9a470d39678b0728a9e33de95d033a7207b9405295e94af⟩))) (.branch 6080 313800704 (.branch 6048 311916544 (.leaf ⟨6016,309164032,22,0xa30a02800009b000260000930a02400008b00020c280800001ec2807b0001e0000730a01c00006b00018c2806000016c000530a00cc200300000ac030230800800001b08f86c0001800004c23a1308004001803080000000,0x34c91a9f4f300e55b3cc83d3fa06bce3f97292a537d29bee4e23c5f3d312069cf39b7a1e40c8a0580d3c4788db88f1a898d4fa16912088de2402bf541ba9a95da890d57d⟩) (.leaf ⟨6048,311916544,21,0xe00006b0aeb58571a0018d0000630003000016c2acb0000530aba98001400009615548000218001000007615038000198000c000056150280001180006c28030000130a389800040000161400800001800000000,0x3ba18af4057a06de3424ca568989e43f562d818af88886c5ab913749aa70f33ad59734bc1ab30f3dee5233cbc3d2e60656d4136ad70b11505ccd5a0348021a692a30d563⟩)) (.branch 6112 315635712 (.leaf ⟨6080,313800704,21,0xda000680b8328001802eec01705d0002c05d554060aa00050000268001202e08a03045000200000f4000701703500014056094000400001d0000c0560540172a00011202080000340001015e0500000057c00000,0x16c38eda82c6222fe1dc2456da6dd7423825629e31e6b6d36d8218a12a5d016b3d7cc451153cec56b5accb16b87f241d73495c1dc394b18c58e1fc916aa058e04629⟩) (.leaf ⟨6112,315635712,21,0xc00005d0002c0599602c0aa02fd5000289041400009a00c49208240581140007017835000180000b4000501782501dd2800084808400001d0000c05f8540002017f10000068000202fa1017c0501e02800000000,0x52aac02887ac859f10e6e1d688eed8a5882d3a1dc811626c1b55546317396bd0c63e1fc607544e94a770e52f1315d87e3e5a01163911c1cee342c3b161d9b7dd09a49589⟩))))
private def g24 : Dir := (.branch 6272 325729216 (.branch 6208 322190208 (.branch 6176 320224128 (.leaf ⟨6144,317227048,22,0xb3e562cf7d8aedf62af7d8a6ed628f7d896ed624f7d88eed622f7d886ed620f95876ed61cf7d866ed611ba9843e060dba9833df60bb7d82bdf609ba9823df605ba9813df603ba980edf602f7d806ea600f82f03df6000000,0x36562157d291301833d5f44599c78301784a534058cf36cf52b79b84442a038ea972537daaa1d8a0ab532804626dd5a344aaf562db2707169c0c58f1f6a0768400007854⟩) (.leaf ⟨6176,320224128,21,0xe9e407000eb80071b3e18cfe4064f2030000173c80b001754f2028005533e0099e4047f2022790100020800003cf801e7900dfc8069e40300001679008000039e40180038a79004000019f0007f2002790000000,0x48f58aff857fc6dbb58ab00000b588768b161c9da4c55326d674232254e5e3066b6835b41b5c10ba8950580c21eb3e22c6d3fc78cf8a94de33a6a8a43b0ac675e2e26b3f⟩)) (.branch 6240 324106744 (.leaf ⟨6208,322190208,21,0xe9e406ff20367901a0060c9e406001bb000c173c80b003554f982a79013fc8099e4048018227cc113c807fe403cf201c00c0d3c805000024f200ff90073c803001814f8007f90033c801000004f2000007c00000,0x4345254f000005add3b4a0b1048df076c315ce9b7cd099e957178be1ae64db6486764a834060cf599116361c6b8551a362e1641fff9da79838600002d469d7a05876477b⟩) (.leaf ⟨6240,324106744,21,0xbffefdc18c2d7c115fe08a60ea5307227ffcf3fe08983144af8223fc4110628860e43ff821983f0bfe0855f0427f821183f07ffff3ff041c1840d7c105fe08261020ff8205840c2be080ff040308081840000000,0xeaa9e1514af700a21e9b965e8391c74ba3bb6295a8b5dc7720459c306f154e0c5af5adb318287d921ce83a231dc394b62c5661f221639458c446fc3b540b0e058706df4⟩))) (.branch 6336 330054400 (.branch 6304 328563071 (.leaf ⟨6272,325729216,22,0xacf102a44c0a7f10293cb8a113027ff409cf1023ff6c8ffd0233ca087fd0213ca0811301fff407cf681bff406cf1017ff40400000f3e00300000b3c4027f10093c4020000073c4010000033c400800001fc4004f10000000,0x39ef9dd6549ae5a9c3bb3a2ad5836c3e000000169fd49a65af43b6da2650de9ea47e60b07c009538aa8355572b14d16aa2e1d34ddeb469956d6c60a4e38ad4058b843e7a⟩) (.leaf ⟨6304,328563071,21,0xb5f40d7fa06983033ffd89ff40cc1ca657d031fe81860c6c30605fffc0ffe8178390bafa05bfdb2d0721660c0affa05183027fe81360c097fa04983624c1811fffc0fffc460e122be810ff408306f41830200000,0x5a3f3141c7b5c1d0900001e17949ab00921e83157f83946f0c83c48a9484b9ea7827454ab069589cce1a65a83b87c479dc58dd0dfd8e970f12ec1dc80478f3f8b1821bd1⟩)) (.branch 6368 333855488 (.leaf ⟨6336,330054400,22,0xe4f80360000b80002d3e00b117c2a0000a4f4027fd009cf4026000094f4022000084f402000007cf401e000074f801a000064f40160000380000d3e4028000093d002000007fd001cf4006000014f9002000004f40000000,0x5397cc4555350a7ec45702a7e58880b46d70d126b2da2f4c4d370cead355c33e9a3b4c01ad1d5a2932132550d2a25d5676c4fe4dbbad189c3849b434c402aaed8a9e9bb2⟩) (.leaf ⟨6368,333855488,23,0xa806014d0c02801804f43009c0601350c02601804b43009006011d0c02301804543008806010d0c02101804003007e8600f80c01e0180360300680600cd0c01801802f43005c0600b00c01201800c00000c000010000019f00000000,0x71bac0429c7c2e48c4a2ac03592899111771d73927528fee44f3bd23d1a2059ef35a7a1040b8a052b10e2797cc42ede610f3628149409ae0332000000002a21d4f24c422⟩))))
private def g25 : Dir := (.branch 6528 348749408 (.branch 6464 344866432 (.branch 6432 342195712 (.leaf ⟨6400,339492352,22,0xa0000274000980002540008800021400080003a000007d0001e0000750001c00006d0001a0000650001800005d0001600005500014000048000114000400000f4000380000d4000300000a00002500008000018000000000,0x4a58c05052939112e6a04b55cc57e8843e6ad71a6210da294d76a929a770d57278e572b11e41de9c3032f7207394c12956e51d3c53bd3ee06a8f3ac7a38c0c86054f00f5⟩) (.leaf ⟨6432,342195712,22,0xa000026c0809b000260000930202400008b00020c080800001ec0007302014c0005000012c030430001000003b00f8ec000380000cc03a330000c0018230000800001b00b860000130000400000b00002000003000000000,0x72d5254552a2ae5673cbbbd48e06aef3c27a4c40c8a0528d3aa788db0d69a85cd5231644a0d71e2822bb641b71a95da890d5ce160d35654d17086974a80bc3b909f28686⟩)) (.branch 6496 346963628 (.leaf ⟨6464,344866432,21,0xf9fc07800bbbff01d3f80e00156cfe033ff0193f80c00105cfe02bff0153f80a00104cfe023ff010000079fc0380039bff00d3f80600002cfe013ff0093f80400001cfe00bff0053f80200000cfe003ff0000000,0x2e200b11800005c1714879b168f52ad63635609b1e4f5dee5c43d31bd4ea067ad45c6b0d0aff1085cd61c351021c9d2a3cd5f335611b004f4c4e5f53d35bd5da06d6e42d⟩) (.leaf ⟨6496,346963628,21,0xd9faa67fd5327ea980034b9fda5cfd52bfea953f54a001a4cfd5200008f3f546ffaa34fd5180008b3f6b59faa2905713fea893f54400081cfd50c00245ff5429faa1000388001833f6c19faa07fd5027ea800000,0x438b2562de35e6b8e36e621be12ac7019a3d7dc45dd53f0c6285ae6b1a647fdc1d9e495f1dc394b80c6751ff196f1858ec816e3bf00b07058386e03427fa56698c0e3fce⟩))) (.branch 6592 353124224 (.branch 6560 350502400 (.leaf ⟨6528,348749408,21,0xcffdc640703180c17ffa0a60484ffe8257f411ffa08604840005dfff40f01a875fd037fe8198138bffa05604f2afe813ff408c09a4604c200060fff406bfa02ffd01302007ff402c08e1604007fe801811400000,0x2d2d1dc811678c1c25546319696bd0c6df1fd20759d252a770e52e63197c7e705acc163a91894ef582c38161c1b8450f189586000016bd8ee962c3e23139de5c573a6df3⟩) (.leaf ⟨6560,350502400,22,0x9d0602601809506024018088060214180800601e01805803015404048030114000400000f4000380300d400028030094000200300800001d0000600c015015c4422810000034000080330200c005017c1400001088000000,0x729c1e405ea25033579ce3d1be061d028754dda9c6555aec5945aae40249377ed1c655a6b199938ecb51063270fbec3b6a785452b8402a87ada59e00e779d6b4eed8a57a⟩)) (.branch 6624 355303296 (.leaf ⟨6592,353124224,22,0x8000b9f40007800a9d4000700001b4000680081940006000017400058008154000500001200004500010000e400000f4000380000d4000300000b40002800009400020000074000180000540001000002000005000000000,0x1637172e455026d733d913597cd6c06d7b3db539838f58ef56f8196b5081abd42be4421d358e4d4b8875c4a9535704d6006c5a3ceb3973cf3c8f55781a138ff5caf694e3⟩) (.leaf ⟨6624,355303296,21,0xd6030680183180c180060b6030580182980c140060960304300c200000ec000700003300c18002ec0000580442b0001400008c03c400001b00f8d8000600002601d1300e08003040000160000800001805800000,0x3da9357e4d6a46d613d2a396b4f39cf51a810daa87d8cf6b5f4637d8ff7c3b4892ad3b87297498d5e3fc82df58b2048cc27804161c0b0e0dc3887c54ad5319947ffe5cc8⟩))))
private def g26 : Dir := (.branch 6784 363429719 (.branch 6720 360480816 (.branch 6688 358842328 (.leaf ⟨6656,357138400,21,0xcfff064010317fc17fff8bfff05aff82c00214c010a00084c00ba58021200108600840005de0050ec0107000e3300718003eac01e5000c230069000306c01830000130030800002c00e160000800001801400000,0x3b839dc8115166fa24355c440d6b12aa2e26848aba1356c4d451df986d90ee1c8ae026560ed282d562c062e4a8b01cdb5679f2634b0ff18b9202c842343973f856e66e0e⟩) (.leaf ⟨6688,358842328,21,0xc5ff45fffa2d7fd15ffe8a5ff44fffa257fd11ffe88803342ffa1fffd8fffe8780313affa1bffd0cbfe85fff42affa13fff09005645ff41fffa0d7fd05ffff2802812ffa07ffd02bff41000384012017fd000000,0xa090ad859533aa83198a32d955553e4c721603269b893f067f5158da6b55302121625b232ac549aca2b404db3933b877c41bf53c2a22b10d19a3c0e0d981ddb115965eb7⟩)) (.branch 6752 362036992 (.leaf ⟨6720,360480816,21,0xb7fa45bfb42c00a15bed0a7fa453fb4277da12fed08df7e46fb421fe61000507df683bfcc1dfda0e00506df6833fcc19fda0bbed057f6826fbc137da08ff30400281efb40dfda05bed027f9806fe401ff2000000,0x2f551dba8eece8a4337be21a662220e30c1f93ac584bce4947c528a97b84eda476db44b31beed0d15127179621b01d49346edf818bc489204ab11a3791bd43856aba998b⟩) (.leaf ⟨6752,362036992,21,0xaa0005106a2800013400090006480002280bf041a0800003d0161e8000e41a070000350161a8000c0000500002501c108300800003a0001800c0c0000540772a03811062080000340001001e0501fc0830000000,0x1e17914ba68981e0880000371e7891455e17a6cee36782745259bdd90d29110f62bc937d5088cb57534328f020ae841bd500001e25d4a7668821e0586af0eeb28a4c⟩))) (.branch 6848 366706432 (.branch 6816 365199584 (.leaf ⟨6784,363429719,21,0xd5fd4e7fea717f534bfa99fff4cc056657f531ffa985fd4bfffa5fff52ebfa96ffd4b2fea57ffd2b016755fd4a7ffb53ff529016345fd49fffa4fff526bfa92ffd492fea47fff23015715fd487fea417f5200000,0x914dacb3a448d50e25b0626b66844eb6c655172a2c15161325c5b7aaacf898e62c5f4d7012740cf3e2b574d5726265313322415b1baab1c99982b3e4d899311c775a1bf3⟩) (.leaf ⟨6816,365199584,21,0xadf1053f882800213be2097f1046f8821fc410001e7df103bf891dfc40e001a6df1033f88177c40afe204df1023f8c11fc408000e3df101bf8d0dfc406000a2df1013f88077c402fe3c0ffa006f8801fc4000000,0x54dd2a00515c1321a5b1c2a81096e42c0d4ce21265dc3442c074d2725f0243e4d35562699260cce662c835a6212630ce622ad74ce4a6046453a48ce33b02d19d2df87a54⟩)) (.branch 6880 369851392 (.leaf ⟨6848,366706432,22,0xbaf402dfe80aaf6029fe807b0001ac000680001901c0630001800005c07016c0004b0001200004407010c000400000ec000380000cc000300000ac000280000901c0230000800001b00002c000080000101f003000000000,0x889abccbde49ef222a8695445169ec997ca0e7b4a1133e141e2a8da2d84934a541c55aeeaa2714f4332396978310894e768ab3992c30aba644f51665b2b26ada8444b6ab⟩) (.leaf ⟨6880,369851392,22,0x800602000007c1801ec000780601e0000730001c00006b0281ac00068060190600630001800005b000160180480601000003b0200ec000380600c00002b0200a01802418008c000200600706001b00006018008060000000,0x2f141d884ec8687b6374fa17022494f29135e0a8bf0dd250309896c4094224faf40b6b233ca20d57ca38543d9bc9b4d6da6d408157c46e9cbdb028388e1bcfedcb3501d8⟩))))
private def g27 : Dir := (.branch 7040 378700416 (.branch 6976 375225840 (.branch 6944 373914624 (.leaf ⟨6912,371997696,21,0xe00006d0003401c1a0000ca0f06118030000174000b000055078228301000307a0003802c1c0000d41976a0c02d0001401789418042300200000e8300646003000015060068000200ac1000005060008c0000000,0x893cbca88d7a4a465375240c8625c5025289063c8dd8dced593716c0fe0124ba1d17493838b707f065d3b4a02291a4ef4093f95210220edc58e3f7e595d978d9284ea444⟩) (.leaf ⟨6944,373914624,21,0x983004b0002400010c0f0800fbc007c1e0c10ec000700003303f1803feb0600560002807e14000090600460002007e1000006c000300001303b098000401e0183000b0000403c02000008300030000003c000000,0x421f2d3b8d0603c050deb80000f120a4ef340e0efbc33b8771d44b017990ed1c773344b81bc710ca511c071738fd4962005e434a2e29268bd76768e3b78a2354def28659⟩)) (.branch 7008 376847552 (.leaf ⟨6976,375225840,21,0xc5f085fff42e089d6be10affe854104297c213ffd08ff0842f841fffa0f041075f0837f84197da0cbe105fff3afff4160870abe104ff0822fb7117da07ffef382181af840bffd05043025f080fff4017c2000000,0x61b9934105ae0b4dd33daa0e316998986d0000313d09b8283e65a9819e4877de56da0df08e050f12aa4db41908ef80acf21b813c3e29368bce67865524ea20a589c04dcb⟩) (.leaf ⟨7008,376847552,21,0xdffa06d02e367e819ff40c9fa05ffdb2ffe81740a0b22e057fd02a814153f40a22e04ffd026814133f408ffa044fd01ffec0fff407a050391701bfe80d3f405ffa02d0280e820053f401ffa00d040027e8000000,0x45079bdb90d2f11c0716d8faa1645a5e6e4a5a2930cbdb077173bc3a23e0ded0865c89363ca9cd79ea46e374ac0c8a249302558900bc8dd6ba8d283624d2a2d5a544ab53⟩))) (.branch 7104 381779200 (.branch 7072 380124160 (.leaf ⟨7040,378700416,21,0xa7cc04ee632773012fadf9001046e6021f5b10f980800103ee601df5b0ef9806dcc02ee6015f5e0a00004dcc023e600f73607b98037d7b9bebc0c00105b98027cc00ee6f05f5fe200000dcc003ebe01f30000000,0x34348f044a7e01b893c4a22994bd4e77033c15a269cde0886578884b14109be4842e5a7c1a0f8780c53ee0deb80000f13ea50934310f02035c87832450897accede67837⟩) (.leaf ⟨7072,380124160,21,0xb000055050288d61400009a0004800022828114000800003d0001c0000d41406235f30000168288b40005235d2800012828094000400001d0000c0000541502235710000068000200000a0ab85000008d5000000,0xa86fad78935b742015b44aa69d50c2a8619918adb29553c4b7b162ea68f092d8670315aba6851309a984d90e3ad8d154364bb5159f2697496483b320df40ddb8f0ae899f⟩)) (.branch 7136 383138816 (.leaf ⟨7104,381779200,21,0xa00004c17fa57e0120004882fd42fc0200000fff0075f8037fc0197e00c0010600002c17b960bc0abf005000a27fc0120bd48bf00400001ffc00d7e005ff1c2819012fc0080000305e015f8007fc0017e0000000,0x257d8b1913396493a1622267952ffc97fe90f234d55897c493d33580b1c89234b49e249a999e0560a99654bf2a5f96448e49d633b02d1752e6e7b9291422cb6a43cd2130⟩) (.leaf ⟨7136,383138816,21,0xea080711b0380001b4100c00005d0402c8d8160000aa00050000268201340009000045000200000f410072360380001a8000c00005a080200000e8200646f0300001500008000034100123780800002800000000,0x694526bb683c5414fa8d5ad981370341b55b0eaa2fd4fa8a7d4990bb4bfd8846a77245e8cc961856b321598b1546e16d829bfba1112dc8153b6a8374619cc8696d28aa27⟩))))
private def g28 : Dir := (.branch 7296 393362432 (.branch 7232 389643264 (.branch 7200 388250624 (.leaf ⟨7168,385104896,22,0xbd0002e0000b50002a0030a501c294000a11e3a74070991202600009500023407c8912022000085000204780800001f4078791e01e000075000194000611e0174000580001540004500006000008000014100011b0000000,0x595e48946430ee58a25e88000057c849d9338c2ce31650649b733c72cdd92b0679d6911b17b90f3c9223990c22c8952ad2b24390c9c855241e9511aa8ab2d601351141cf⟩) (.leaf ⟨7200,388250624,21,0x9a0004800022808114000823df411e0200000f40447a020391ee9c8f70e00006a0002d000140000940504a000211eb908f00800003a02a1d0000c8f54600002a000100000680b8244a01000005000008f0000000,0x699831164918065da1641924c56844473c324a0b0d8586cb413596ab4c8d88c048e332ee8b1c89242b43524659961c548298274b88c8a1c930067a859ec259e0f6d52297⟩)) (.branch 7264 391414782 (.leaf ⟨7232,389643264,21,0xd600068001340001907fac6000600002d800160000a600050004280001307ee9600048005240001107ea86000400001d8000e001c6827033000180000b07e0560002800011800080000200000800001800000000,0x4c4b923b5c2962c094c9a25c3a4242d338623412390cb822c885a2b9238cc9a22b734c6ba5e0e450648a335a92cfed2d007a639142acace44560000696734ad58802c2ec⟩) (.leaf ⟨7264,391414782,21,0xe7c0166e00b1f0057ffc2bdc015be00ab70054f8029ffe14ee00a5f0051b80287c013fff09f7004ef8026ffe136e0099f0049b80247c011fffc8f70046f8022dc0113e0087ffe43b80217c0106e0081f00400000,0xa0a2546ad6c629b67a0daad7e95076a73145624c67da5c6c3e7536d22b3a63cac2a84545cc7de6251518c5b0326ae283bab64c545aa9d8115c9319a5af52a38893ce2c08⟩))) (.branch 7360 399784960 (.branch 7328 396657408 (.leaf ⟨7296,393362432,22,0xc8000314000c00002f4000ad000294000a0000274000950002400008d00022470088000214000811c02000007d0001b4000691c0194000600001740004d0000800001d0000400000d0000247c008000014000011f0000000,0x9902b09b663c73152693834a99869ec27b695530d914b948a4b9902b095d1479320798b4b08a54a22c21c98c34c56a61995157a892d450d6ac29a6ea0d1b4a1535ab41e2⟩) (.leaf ⟨7328,396657408,22,0xbbe402e0000b6e402cf900a3e4026f9009800025b90093e4020f90056e4014f90046e4010f900400000fb9003be400e000036e400cf90026e4008f9002000007b9001be4005b90013e4003b9000be4001b90003e40000000,0x6914a66ce82774126690234845326b413ba09e50346a22f5125a89b2d429343941276930267ca82a54132a8a92d5893479411e5aa029c454d1d31c06957b0e314ca68aad⟩)) (.branch 7392 408122880 (.leaf ⟨7360,399784960,23,0xfc9801f7d003e9d0079f600f27401dce803b260075f400ea7401c7d80389d0065f400c3ec0184e802c9d00573400abe80154e8028fb00513a008bec0107d80209d001600002a80004500003000005400004000005000002380000000,0x80ed444d5e6e6e4287298394760351112679ccbc9c5e87d206a71fcb9231c93b012c887d3cd01e488f23579093c871e3d150a6000000002a16750cea8572d0d5324f4111⟩) (.leaf ⟨7392,408122880,22,0xeae803a0000dfe8036ba00d800032bc80c800026ba008af0022000082e801eba006ae801a000062e8017fa005af0016ba005800012bc00480000aba002800007fa001af000600000fe8002bc000800001120002e80000000,0x903bb96ee038111927a91bc9cde8b510796a27b5521c09ee0408845b57d5c066f1df346ca87ed0d7485174353c4225ab3af1ea34d6a1bdde38a6a033587c07ba2252e562⟩))))
private def g29 : Dir := (.branch 7552 421408768 (.branch 7488 416428032 (.branch 7456 413937664 (.leaf ⟨7424,412186112,21,0xd000067e803224018ba00c00005fe802d74015fa00a5e5052e802800013120095d0047e802174010000065d003000015751c9fa0045e4022e801000005fa0025e40100000624002ba00100000448001740000000,0x2e6a1d350ea18857f3671a122e22a0f229357228a5cd9ff027c892cc07f22470f3f58845b589857f8f2163520289b50e8ef20235721b1e204af122f7303408e22466f576⟩) (.leaf ⟨7456,413937664,22,0x951802202e0851802000007d1801e5800780001d4600680b8194600451801000b03d0000e02b0380000d4617351800b4000280af094600216000800001d180065800180000546000d0000202ac0800001460001600000000,0x43e096bd8ef02c08a3be424c21459c874a35d421c958cc4d4ef712e0fe9124441d534a6ab89a07f645c7a49aba8cc0f046934a517ba1dfdc4843f874944973e126d2a316⟩)) (.branch 7520 418082816 (.leaf ⟨7488,416428032,21,0xc0160600002e8caf74600b2c1458000280599402c09a32fcd18024b041200008a30c41608200000c00005a3002803c128000802f0400001d19dccb010600002a000100bf068c0025800100000518000b00000000,0x1f6b2458c3b0074783bd6b82707a30577c0e5f1d380ecf2e0a239f69d9d1c0d10092634a34ca5c4f83f85882a874f8ed3ae0a4712d8fc88b6ba930c519b1df7d2626a319⟩) (.leaf ⟨7520,418082816,22,0xc81e030c000c00002ec380bb0002e0780b00002ac380a81e0291800a30002807809c60026c000981e022c000881e02000007b0001e07806b0e01a07803b0000ac2c02818008c0c01b0300606400b00002060003030000000,0x6b1638155e4c06a8c51a9a1e65e47e6b363679c0a5624c6e5eb813744991eabf208172d34076e2344f3e57927bcc7200f8aad762e0ad3996e80b3ef8048b1a696f54e232⟩))) (.branch 7616 424816640 (.branch 7584 423196544 (.leaf ⟨7552,421408768,21,0xca000600ef2e8f0165800b0000551e028b001400009a3c045000200759000007a3c0396001c0000d47806a00031600180000b47805a00028000128000803a0400001d1e00cb000600002a00010000068f0000000,0x714e0fe9cb9ac93c851d59e11d2772a37143fd389707f9c928f2ee1a4f9147025dba3ac69d7e10d826e3042af44a7de4f26b93516d1b8ba05d512b5811fc4a0de851108b⟩) (.leaf ⟨7584,423196544,21,0xc003c5fe202d71015f880a5e3652e202800c13108095c404801823f1011108085c40400181ff100eb8806fc4032f18197100c0060588402ae2013f1008b88040030100000571601f88005e1802e2000002e00000,0x373c217162540e27b1fc824710bb3e9406520a17850ebaa766443bf1bb810ba912c279359ae3947c06e1f8173c4ace04651283791bb1ad1a778e29e1fd8245343aba92ad⟩)) (.branch 7648 426342359 (.leaf ⟨7616,424816640,21,0xba3e05960a2c000154000a01e6500f0268fbf2582090000451f620b041000007a3e030000168fe0a580050000250001007e0747f73a3f8196020c000054000201fe0d1ffc4b000200000a3fc0500000b00000000,0x1bff1e20d488082441e02156d036e0786f52201771cf0aea3f2441db11d89ade83f15a3e99ce077fc1bad1b999e1d948aa67111dd70619cecee87cc2ed81d714ed2887e8⟩) (.leaf ⟨7648,426342359,22,0x8ae0a61ff8987fca6110a982e0a5fff2972eca5bff896ffca53ffe947e0a50b8293fffa4df82932efa4cb8292fffa4b10672c40a4ab82927ffa49102922e0a47ffe917e0a44b8290fffa4310290ae0a41f82902efa400000,0x607d97830edb477b951b1a1f8948106ec042f5ad705a482c41153e3b496955fcc2f826608b58906a6b4493381a0db968ae97950000312b49b4e83b95a5619b7c77d61bef⟩))))
private def g30 : Dir := (.branch 7808 438710272 (.branch 7744 432419584 (.branch 7712 430322444 (.leaf ⟨7680,428640384,21,0xcd54063bb7f000417a780b776c5bba02c00415a780a7740469e021dd00fa780773c036aac1b5500ceef76777830002174f00ae7804d55e23bbfd000007a7803777c180000b4f004ee800d55603bb801dd0000000,0x2afa86e30f100a4302ed99dc44f0b2a3d1440a3841ccef0d112411d8ef8cad1c1bb81ba79e17981a082a01df506b90f056a3fc2eea1e0c1479888171f1f179d8ecee94aa⟩) (.leaf ⟨7712,430322444,21,0xfa1fa7953d2e87e953cf49fe7a4d0fd2279e8ffff47fe7a3d10d1e87e8e55b272a7a37f3d1a87e8c54f45fe7a2d0fd1279e87fcf43a1fa1953d0bf9e853cf41fffa0ff3d068896343f412ace07f3d0279e800000,0x4b8fb42b16be8d25d620f29fb9a502ab3e61861326099302d3380462d13ccd6882e15a1c261d40000c47b267a20bd568f265b81dda1551037da39333c40a901105023bef⟩)) (.branch 7776 434992896 (.leaf ⟨7744,432419584,22,0x94f4023fd008d1002000007d10017440054f401400004ff4013440049540113d00400000f44003957f8dfd00351010d44003157e8c55002ff400b4400200000744001957805fd00151000455000ff4003440004f40000000,0x68ffb0d794fcac42c53bf2d8a1a498aa0b6155aa13dc1f8d23c552e12e8c5a16b3d024c91952459d881e159fa25fb5891867042498b4488cc46825c59d9a5fcc0000b441⟩) (.leaf ⟨7776,434992896,22,0xdffa0371300dae4035f900d2e4033fe80c2e402ffe80b7e402cb980b2e402bfe80a7e4028b9809ffa02713009ae4025fe80944c024b9008ffa020b9007ffa01df90072e401bfe8062e6017fe8022f000800001c470000000,0x370940c3e255f023c893ebd02e212ad61d792e9a9b546a8878e791f1ac30d9bb02af8914397b60507122e79fdc8225cb3501d888c8bcf5de49ef22200002d4c934feb5e2⟩))) (.branch 7872 441856252 (.branch 7840 440497632 (.leaf ⟨7808,438710272,21,0xba2c05800c2a8001400b0a00004d165e68b01140008005e3d1601cb400e00006a2c031680180000b45804a0002002b1000007458032d00180000a8b005400022d0010000068b0034000100000500000014000000,0x634ab51a9c5183f3a494787025299ee29c1fbd974a1282ea3ea3c2ba502d474a8806713a8fdb526aa5e174a2028f0cbbfc76e63b44a1c44dc2a8580894c3c9e0d6b8a2d8⟩) (.leaf ⟨7840,440497632,21,0xa000fcc508257441200188fd1044508217441000187fd103ae881bf440cbb0c65d1030000162840aba205000027e881228408ba20400001fe880d74405fa2025d8012e880800003142015d1007e8801744000000,0xcee1de1d11645e643b471de6911a06f0f432a44ab9c5503f5249461790d28eaa4182f5d9da38eea2884b37b6219662598f28b35d9a9014dd2b032a895cc092a2506f237⟩)) (.branch 7904 443428864 (.leaf ⟨7872,441856252,21,0xba262596412bfe0953f049ffe24ffc12689b7344c492c9647fc1227e08fffd07ffe23d138dcb248dff046a26e3513118b248bff045a2621ffc10e89e8659042ff8214fc107ffe8344fb12c8607fc1027e0800000,0x26d4a0f79693e66e01df5953e037c437723c492918d04d03be029e006e04f100a4662eed9dc28f0d0a435441d312549b9684335a4e99d44780a1bd73c45291dccd763bef⟩) (.leaf ⟨7904,443428864,21,0xea000716a0380001b4560da0006800032800180020c00005d1582cb50160000aa00050000268ac0f45c06a00030000168b809400040060200000e8b8065a3e32d00180000a8b8045a00200000d17002800000000,0x3b5a1de1d10026eae4303c4ac5e4dc6b4351f11b7c20645129a8119c49c5e46eb5ee692d310ad4ff0d27555a5b0c5499e22d6e4111ad164ce0283755a27a5ec80000c4ad⟩))))
private def g31 : Dir := (.branch 8064 451507456 (.branch 8000 448147456 (.branch 7968 446788952 (.leaf ⟨7936,445347168,21,0xafd5052ea82575412001088a9042ea81ff540ebad075d5038005dc0020d152865d502fea81575b8a001f48a9022ea81000307faa038a901aea80c00305faa025d500fea80575982baa0100000454801754000000,0x42fcc4521896e4dc142172d290cd863c042aa306f846ee47899524699b7478121ad43c1922508bd6a76ee3c1ba2538dea28691895238a0c7e1093552f24a525d483c5eaa⟩) (.leaf ⟨7968,446788952,21,0x9fff44c559a575511ffec8fd5444558a17550fffe87fd543aeaa1bf550cbaa85fffc2c5559575509faa845d541ffffcff5507155035d5417eaa0975684baa8200038c552057550200000fd540455201755000000,0x24e00b17531fa489461260ad5d31d097934bc9c830d6c68a8e324ee8acf93224494e1d0606f106ea87854443299aec781c53fa0db81e24512f65e7e3b731e09d110a6e39⟩)) (.branch 8032 449720320 (.leaf ⟨8000,448147456,21,0xba2885d1402cb5dd65ae0b0000551452a800145aeaa00004d140268001200008a00e41408200000f450072d70380001a8000c00005a280200000e8a8065ab03000015000080000345401a0000800002800000000,0x24409966458e448dd5a24921d145222b054c32a5d2d2e9720d8258719d81683096b13dc948885659d2167907fd42c16bb89ad9a078ad9e55122a7ad53d6cc41d6d82a968⟩) (.leaf ⟨8032,449720320,21,0xda0006800032800180000ba280596b02c000154000a00004d140200000f450072d78380001a8000c00005a280296bc14000094000400001d1400cb5fc600002a282116be880000345001a0000800002800000000,0x53a1cc569a5e0c3d6537522f46645ac2ae98da4c58aa2d4b64c4dfdd066d6e02a8d853c6a30ce631eb6915488125d858c498ab243d0b11131a297594bacc834da6aac46d⟩))) (.branch 8128 456225792 (.branch 8096 454520956 (.leaf ⟨8064,451507456,22,0xb42e02cbb00affc02b1680aaec029ff78a45a028bb009ffc023ff008c5a021fb0082ec01fff006ffc010bb00400000cbb00300000b15c02aec00a00002457008bb002000004bb00100000315c00aec001fb0002ec0000000,0x33c72cd452aca7ab990f697844f577223990c22c8952b16b1c49086c844a4179511a0000544756a8c9a88a0bb34a1135db4189a0a7d45856c0c9b81a0b2ad8e14fcaa743⟩) (.leaf ⟨8096,454520956,21,0xbffc25afe12c07a960384a8d99546c1297f09403d89ffc24c6cba57f09203848ffc242fe11fffc0f102475fc2380e11a3608cbf845ffc22afe11407086bfb4301fa146c487ffe83100415fc2080e102360800000,0x697c30fe490c464f316379220567f0484931be0a9612ef496ac4b56484e0962c67a859d1258b0f6eb221e5956c892e427ee5a026380af4496a2671859b52ca0d2baa4b96⟩)) (.branch 8160 457977856 (.leaf ⟨8128,456225792,21,0xd000a645fab1780180000bfe005af002bf83950ce0a5e0050000262fc12bc008fe0042f00200000c00004fe0022f001000005fc0025e0010010080000317be18bc00af000400882004008bdd045ee01780000000,0x24300ae893034970e4b87484e0955c6b5259e4a5944f6db22145959c85fa4270d2ce690d30f4d85d8d304621112120ca5e2c7824592cfa08e7863f116170b0b967b6b2cf⟩) (.leaf ⟨8160,457977856,21,0xca200616f030000174400b2de0580002a8801200008a200416fc200000f4000700003510018b7e0c00005a0002800012880085bfe400001d1010cb7f4600002a2001500008000034000100000510400b7dc00000,0x534fa2f3a63bac2a845b9cc7de6251513e5af426f3682ecb6815419a9c71181131395b142a16491c02c574c011219c5884986e4b6825b424142d30e62019217c58f0b410⟩))))
private def g32 : Dir := (.branch 8320 476279232 (.branch 8256 464876544 (.branch 8224 462719744 (.leaf ⟨8192,459681792,22,0xb80002d4400b16c02c0000ad100274400996c0254000900002344007d1001400004d1001000003d1000e5bc0380000d4400316f00c00002d1000800001d100065bc01800005400010000034400096f002000005000000000,0x9902b095d15cd320798b4b08a54a46c21c98ac4c56a61eb511aa892d450d6b1c9b60a0d1b4a15377b41e2a0a2546ad6cc69c71a0d9ad8d94f8ea6f245e8cc525a5c6c3b2⟩) (.leaf ⟨8224,462719744,22,0x800001fa5007ba401e0000769401ce9006694018e9006000017a5005b94015a50053a4014e5004e94012e5004694010e900400000fa5003b9400da50033a4008e9002000006e5001694004e9000b94001a50003a40000000,0x4d79503f1a4c09ac3a093d04caa244b5544d91504016ad4a6be5332299926160d2af61b3a98a1170d31a26136cc62662a4d2705ad134a998662c27b695530d194b608b17⟩)) (.branch 8288 473206272 (.leaf ⟨8256,464876544,23,0xfbfb01f46803bfe00771a00ebf801d2f0039fe006ffc00697800d000018000024bc0048000082f001000001f17003d7800780000e8b801cbc00380000600000b8b801600002a2e0052f000a000010000009780010000005e00000000,0x3bbfa522162a894c358ae482d6417920b3a85354302a18150b3a867542b9689c99d2a088b48a534b9413ba0933481169aad2114ce6d04ee827940eda87fd4496a26cb504⟩) (.leaf ⟨8288,473206272,22,0xb800029a2f0a38fc28e200a0003a6e3f097d0025a200938802400008b8ff21f4008688020e200800001fa2007b8fe1e0000768801ce200668bb18e3e06000016e3e05800015a2005388010e2001688001a20003880000000,0x4a77394f897f4000015fa130a8ce22b24c58e7254e495946757591f24ed4f1cb20cc2eca1e41e42dd215a1fa99795929ce5dea3c53c855242af20f578183c07d626a9492⟩))) (.branch 8384 480997716 (.branch 8352 479342592 (.leaf ⟨8320,476279232,22,0xb7f902abe40a7f90291c409ff9026be4097f9021fe405afc015fe804afc012000047f90111c7e42f901000043c71e8ebe402afc00a001027f90091c6e22f900800001c41006be4017f90051c400af9001fe4004710000000,0x90c3bc0cd640c955a58d5c85d242eb20fe6258311ad8e704bb000000b3a9e0be47fb15db3c189c7ea4c6400000b069e0c64b6a33422c93d63c6955d682a2c6d52a1c771a⟩) (.leaf ⟨8352,479342592,21,0xca000617aab0000174000b00005505728a541400009a0004978024000114000800003d000180060b41705a000297a39282e085280400001d0000cbc005417c229401000006800025e00100000505e00bd0000000,0x311e8a43d2bcc957890cc92ac8cf50b31e4a7d9ebbe4446b25c9106c861dc86c4ba750650aff09784674359642c8612af84af533e52ca2929007a629101977fcf4d7220a⟩)) (.branch 8416 483036906 (.leaf ⟨8384,480997716,21,0xf5f5677fab37ff91b118cd5f5667fab3239591feac7ff563afab1bfd58bfeac55f5627ffb13fd5891d6a48e5622fab0fffe07ffec38eb31c7590d7d585feac1ff560afab03fff81feac08ead0472b017d5800000,0x5974ac940915c6b89684c2c8412b26d27a68e7b0ccd854ad2d961c211fd4c7da2c76242e2cc908ea46379160e0b071663cb267695c30d88900e6301162312201666247cb⟩) (.leaf ⟨8416,483036906,21,0xeff8b6e845b5c22d9ff16bffeb4b845a3fe2d0e1167d08b3b8459bfe2cce1165d08b2b88595c22ca00144ff8b2684591c4348e21640008200038f422c6e1161d08b0b88985c42c200040fffb0684581c45400000,0x52ca382c18482a59e459e34a096c2ad1db619930a494be4d2bb61ab91f10c7ae2c752449acbfc8e8c63a1161c0b0e1662ab253705391cf8c7fc2c3e242ab41f88e862b9d⟩))))
private def g33 : Dir := (.branch 8576 493973504 (.branch 8512 490172416 (.branch 8480 488517680 (.leaf ⟨8448,485060608,22,0xd001c340000cc7e3b20070c44e030c000c00002f1f80b801f2d1380b30002c0000ac7e02ac000a801e291f80a300028000090000231f808800020c000800001c0000300000b1e00247b00400000c78002000003000000000,0x25afa863c57c84ba7352e2cbb964709593255d1ac0165a894d23ced48650bbba79e7910348611640e953e58d5c854242a920f46906ad601377ed1a05ad5346a985a0c268⟩) (.leaf ⟨8480,488517680,21,0xbffe85d0042e7fa165f8eaffe85500528bf1545f889ffe84cff4227fa0fffd07a0103cff41cbefcdffd06a01234ff418bef4bffd059fe827ff4128058853703ffe81cff40cbea05ffd029fe80fff4067fa000000,0x61be11fd4c7722c8159ad11cf058702c3859aa2ca41a594c3762405a850058dcb36923f9b82b4550296a04b02c868895186b605990256a8f6e1222b5939c884a430ee4a0⟩)) (.branch 8544 492056576 (.leaf ⟨8512,490172416,21,0xe00026c7feb58001a0000c6000600002d800160010b0000547fba9800140014a00004c7faa580012000086000400071e27c0ec00070000347f8198000c000056000280000c0000400001600008000023f0000000,0x24078b01d2e9e95d79063b4b7d86fc480831f60b21166ec480a705a0adcd2e34965390ce1297cd6f0b3244abf1e9724346b25d90ca80001a514d1e0619eb0a814c04d2d9⟩) (.leaf ⟨8544,492056576,21,0xd00006500030bf8180000ba000580002a800145fc0a00004d0002400011400082fe0400001e8000e5fc070000350001400009400042ff8200000e8000600002a000117fc08000034000100000500000bffc00000,0xa8872d5f136cf41105ac329a714c228ac4984034ac9868ea5cb4565cc28d84fc8a8b98b44c36aa124b5384d5b502816b76a6e85312a2b8260ecb56a538191e7c580c96ad⟩))) (.branch 8640 499871744 (.branch 8608 497119232 (.leaf ⟨8576,493973504,22,0xb00002b1f00a800028c000a0000271f009800024c00090000231f008b000220000847c020c000800001c00006c7c01a0000647c018c0006000014000023000080000130000400000c7f002c00008000011fc003000000000,0x692a2d5d5a508c2ee612ca94eda4d6c3015293a2932617cc2364521cc58262cac214528ab081512cd312c98ad4c28ea1c750efa874ad38534dd40d2692b26b5682db4109⟩) (.leaf ⟨8608,497119232,22,0xa47c028c000a000024000063000180000530001400004c7c012c00048000111f0043000100000330000c00002c7c00ac0002800008c00020000071f001b000060000130000400000c7c002c00008000011f0003000000000,0x4ce4d04ee827940d1a87fd4496a21ab4c14d7050321a4809aaea093d04caa1c6b5054d89d02f96a2ca60952e1a297660c4d271618a29635157930be61272292e628930e8⟩)) (.branch 8672 508201984 (.leaf ⟨8640,499871744,23,0xfd8001f80003d00006ec000d58001a8000348e00671c00c40001847003000005ec000bc0001680002900385000703d8000780000d00000ec0001c00002b000050000091f0011800020000038f8006c0000c000008000008f80000000,0x989ccc4fa61c50039801e305a148d6a41f60b32912182bb307c986fcc33c00000000a85354302a1815099a859d4271683899c4a035b4849349d40fea077b47c569b2d1fe⟩) (.leaf ⟨8672,508201984,22,0xab9002a0000a000022e4008800020e4007e9001ee400780001ba4006b9001a00006000012e4004800010e4003e9000ee400380000ce4002e9000ae4002800009a400239000800001e90006e4000b90002000003900000000,0x68db2d3756998d1f25a98348258442c1e05274b8131838ca4ea5253b47cd6a76d224611e307994a02d20f6123a8fb912c530f960f3225ca629b314060d8a9279831888d5⟩))))
private def g34 : Dir := (.branch 8832 558979072 (.branch 8768 518352896 (.branch 8736 514551808 (.leaf ⟨8704,512061440,22,0x930002400008b000220000830002000007c7001ec000780001cc000700001800005c700160000530001400004c700120000430001000003c7000ec000380000d1c00330000c000020000071c001800004c00010000000000,0x5273a938a60f2d2206143a930514c130fb60f54c3fe61ecd1f95aa1b487d84e0c207528cb487184fea4764509cc3f983ce8a0d98a94c50d8392a4c060dccc3da627730cc⟩) (.leaf ⟨8736,514551808,22,0xbb0002e0000ab0002a0000a470028c000a0000271c009b00026000088000211c00800001f1c007b0001e0000680000ec000380000ac00028000091c00230000800001c70006c0001800002c00008000011c0003000000000,0xa83cd42cea0e6b3ad4cb9500eda3c0998da039d0315a392b49e68ea2643680e740d6a05b54202a1bd50a55a03a6756809cd1ff4cd95018e81b750615a1aa67be808eb446⟩)) (.branch 8800 527052800 (.leaf ⟨8768,518352896,24,0x84000080000074c00074000070c0007000006f1c006ec0006e00006d1c006cc0006c0000680000671c00660000651c0064c0006400006000005000004f1c004d1c00480000471c00460000451c0044c00044000040000004c000040000000000,0xa8235411aa05f503ca815acbf130b3404968c5263da8131409b68be2d15da30a9899a04d5033a812ad14c5a112d04da2b8b43568b1a5fa2812f40caa05f54106a13550c0⟩) (.leaf ⟨8800,527052800,25,0xf19400784a003c0e001df2800ed940073ca003965001c92800e19400704a00380e001bf2800dd94006aca002fe50017b2800b794005aca002d25001632800b0940052ca002925001432800a09400501c0027e50013b28009594003aca000800000000000,0x7227390ae01a8f343797cc04b9c7e300dc7201b8f26015af319797b3ca42023f0118809738c5e01cd00e7806eb8c7601fce32a7172401d9e546f28a79273c70ea0595023⟩))) (.branch 8896 575756288 (.branch 8864 564746240 (.leaf ⟨8832,558979072,23,0xac0001500002900004c000094000120000230000440000840000f00001d0000280000480000880000e00001a0000329000600000b0000140000240000300000500000948001000001800002a4000400000690000800000a400000000,0x7891a143202d0f14a789228671e23284fa80b8405ea02b4f1746a19bc671a96ad443786d215ede28c856780c335145a8aef0da42ccb4f89e1ba68488073b915201c0f321⟩) (.leaf ⟨8864,564746240,24,0xa40000a20000a14800a000009c00009000008c00008a00008400008200008148008000007c00006c00004000003c00003000002c00002a00002800002400002200002000001c00001000000c00000a0000080000040000020000014800000000,0x7280b9372023ef4c97a2740509c8e700fe7242390d601c0f43e79febcac1e292f14878b534f3de2e6c0d778b83c5a5815ec09d78bcb516de30cc08d6a4ab50e1e1b48500⟩)) (.branch 8928 580296704 (.leaf ⟨8896,575756288,23,0x8800010d200210000414800800000f00001d0000394800700000d0000140000240000440000800060e00001a0000329000600000b0000140000240000300000500000948001000001800002a4000400000690000800000a400000000,0x353ec059dcab701587a7f39495c9c501297a623d0f1e2f0d4fa78c01a95daafad540789c218d5e234861c80b23551daab2f13c4331b53d5e28269cb80a1b94560270f4ae⟩) (.leaf ⟨8928,580296704,22,0x9000022b8178ae0022000882e002000007ae001e000072e001c00006ae0018b8006000016b8005800014b8005000012b8004800010b800400000eb800380000cb800300000ab8001ae0004b8001000002b80002e00000000,0x70b4075ccecf2764f62c738648b55091f13ba1a47b10c46c4f270b716c0d23fa5ab9396f1aa7202b2d59778c19ab3202e0e52380a63ce2dab5cd5a078b821a69aac6f175⟩))))
private def g35 : Dir := (.branch 9088 599349248 (.branch 9024 592093184 (.branch 8992 585848832 (.leaf ⟨8960,582703104,22,0xbd2002e0057b80002d4828b00002a005fa8000294820a0006274820880002000007d2001e0077752021c00006d2001a0000652001800005d20016000050000120000400000f4800380000c00002800008000008000000000,0x70aa87684eaea778c710387370eb4476a22d3a1d9d18b9cc63e70be07544ed14c57670c49680523ce771a48f2a19b5c30e76d43b84a47550bd6f1db4314406bd8ad6c5ae⟩) (.leaf ⟨8992,585848832,23,0xbc0001700002d0000580000a40001400002700c04c000094000120000230000440000840001000001fa4003e0000780000e80001c0000320000600000b80601600002a0000500000880001000000a000010000018010010000000000,0x43253c6f50ced01be70c3b8668ed3ce1583af42488d42ece14c3b459da4d233085b678e2217520372f1dc78ef21e9de362855f80d7c06aa0330c50570e5346898b6cc58f⟩)) (.branch 9056 595941376 (.leaf ⟨9024,592093184,22,0xbae002ab800a2e0026b9c08ae0020b800800001eb9d77ae001e002872e001ab9df6800818b8186000816b8004ae0010b800400000eb9f7380020cb800300000ab8002800008b8002000006b80012e0002b80002e00000000,0x70c6314d1c3a60000630531709c2c81d5578739e009c40e1c8e3b7f16bb8edc0c1bc62d7b1829c2f81ce83b68b1599c30c58e548c31daa1231a868a70ab9da50ed869186⟩) (.leaf ⟨9056,595941376,22,0xc00002e0000b00502800009800025480090055e400008d22a22000080057e000007d2281e0058752281c0000600001600005005dd401704800010017f400000f48803801e0d4880300000800601801805488010000000000,0x627f387093100c54f6283b84e43a1273bf3bfd387d8394673163c0196d2cef6cc1a570d3387c437f63a5c70f486f44e6bc76d42d4e1db49836c5a7f2d7a1d9b58236c160⟩))) (.branch 9152 614555136 (.branch 9120 609705472 (.leaf ⟨9088,599349248,24,0x9d48009c06009b48009a06009948009806009406009206009148009006008c06008006007c06007a06007406007206007148007006006c06005c06003000002c00002001001f48f01c00001a00001801001400001200001001000c0100000000,0x78ce1aae60336e56a80c63d3b5ca70e52580b3bd419e8f9015e7253c0485c970e46a80893d1a1e840f2a070a8b85094fd88ae06220386892aaae19d70cfa600d29e0e189⟩) (.leaf ⟨9120,609705472,23,0x8c00011000021a100420000800000fd0801f00003d4200780000ed0801d0000360000680000cd0801900002e0000440000780000e00001a00002c00005000009a100120000200000380000600000600000800000d080010000000000,0x6b203590de3e687506aff3c7f0d80301e3730640739eb0ee5c472c0c063dea62f4a878bc35519e342c0e76af9b56f1e32286b678a321a8e035ad5996aeabc6550df4d54c⟩)) (.branch 9184 617259008 (.leaf ⟨9152,614555136,22,0xa000026000090000220000700001a00006508018001760000174208580001542005000013420048000114200400000e0000350800c00002d0800a0000250800800001d080060000150800400000d08002000005080000000,0x438b3c6bd0df1019a631431a65c4201d9e3b729da1d8ceae2512de324a8cefc0929c43a43181dc4385c4049591705ce7f66c5a80f435909e42c6c7980fe3977e039ef54c⟩) (.leaf ⟨9184,617259008,22,0xeafe02abe00a2f8026be408af8020be00800001ebe577af801e002872f801abe5f6af801a002062f861800204af8010be00400000ebe77380020cbe00300000abe002800008be002000006be0012f8002be0002f80000000,0x7a4231651c3a2d1c6633331939c3ba1db539c11df5dc3b41cef3ad69dac0b4b4769d632d31b7dc4461d673b5ab197dc47c5acc493c1deb12506878c70a89dd2cef2e9270⟩))))
private def g36 : Dir := (.branch 9344 630808439 (.branch 9280 626434048 (.branch 9248 624123776 (.leaf ⟨9216,621371264,22,0xa5020280000980002540809000023408088000214080800001f4080780001d4080700001b4080680001940806000014000048000114080400000e0000350200c00002d0200a0000250200800001000002000005020000000,0x4968a1f158ccae2732e6424bb0b972747d36b9c088dad0cf24436bdc08d9cc6302017ac3b583dacc0f21243c4b57a1e4386c5a80ffb97ba03caf56c72ce3956a0332f524⟩) (.leaf ⟨9248,624123776,22,0x8801fe140808001e1f40807801e1d4080700181b40806801819408060018174080580181540805001813408048018114080400180f4080380180a00002000007408018005c60000150220400000d02002000005020000000,0xb559d2b0b92a74d336d5c086d8d2ce2972e4824be4b9fc74b93707408fdac3ef24f36b0c08a1cba301f07a9a319ed8df6e2570ed21d308ecfcc6af714696fad25b27804⟩)) (.branch 9312 628318148 (.leaf ⟨9280,626434048,21,0xe5fe07000eb57f818bfc0c00005aff42d7f816002ea5fe050000257faf2bfc09001442ff0200000ebfdf7001032ff6197f80c002055fe022ffc1000006bff03000712ffc0800002bff715ff808002017ff800000,0x423b0b0653020b69a6941935949aca2c2826771923c37ea37793c3a1a335063a1b303c1917adcef1678124430ad771a4844d09161013514c99a1b641b749e070995864ed⟩) (.leaf ⟨9312,628318148,22,0x97feb2540c48ffcf23403c87feee140bc7ffed1fff3c7d02f1dff3c6ffcf19ff9c6502f17ff9c5ffcf1740bc5d00f15ff3c4ffcf11ff9c4502f0fff3c27fff09406c1ffff07403c17fff03fffc0d00f01fffc0501e800000,0x1ce99e1f0d104830a0d5e1e010bd5477493c06220edc5205e724a2717b84efaa7795492321e95e4a86edf8191408516b889a7b5b5c348b55062b6da693c931c85a3649f8⟩))) (.branch 9408 635657984 (.branch 9376 632905472 (.leaf ⟨9344,630808439,21,0xeffc4f502277ff93b4147cffe6e7fe27282877ff89affc4d502267ffb33ff899a09bc7fe2628112fffe07ffc4bd04c5bff12d40895fff42d04a53ffc29ff894a0949ffe247fff23ff891a08487fe242811200000,0x5bccb4a9498e62d0f24e819e7c581298995b44b49b499984ccc16019311cc8461bf31c771e1e4d130830f0dc79e20cbd3677ea3c27a20e49bea661d42171a195059e1bd5⟩) (.leaf ⟨9376,632905472,22,0x900002341f088000214100800001f41f0780001d4100700001b41fe680011941fa60000160000500041400004d07b920014480001141ea45040100000380070d4120300000b41e0280000400400d06c02000005040000000,0x5b2b26e956e4ed2385400a2f756d94d25625b90b388932e2cc64be03c42893066733163a92630ce622b8e4106a604495ba664a4b7e1ecc1659cb6734d6dadd09a488a8b0⟩)) (.branch 9440 640376192 (.leaf ⟨9408,635657984,23,0x8ffa011d0c023a08045fd0087fa0107fa020a1803ffd0073fd00dff401aff4033fd0063fd00c50c017ff402f430053fd009ff4010ff401200002283804000007a0e00a00001283802000003a0800600000800000800000a0e0000000,0x3b831da8d239486b6793d9ba4a061f024c6b153c9a50f42f24736a040abdcbf1028372d2c06d9e5d6b5364d24bc2fd356ab6124d9a2d929a3e6a7a17873a9ced1724c2ae⟩) (.leaf ⟨9440,640376192,22,0xad0a02a007fa51202800789ffa027448097fa023fe8088018214480800181ffe807d1201f428077fa01bfe80680181944805ffa01200003ffa00e00172ffa00a0000251200800001d12005fe800ffa002000005120000000,0x415706770ef0e5e643b9a9de690f86e27c2f21a51d4bd7677813ba8a483d0ed0f27e375240c660490c68b71548745dc54e5d3b4a081e0612808a2a7712f178d9287c5e28⟩))))
private def g37 : Dir := (.branch 9600 653042368 (.branch 9536 648240472 (.branch 9504 646142976 (.leaf ⟨9472,643259392,22,0x9807024000088000200000780701d463e700701b46006800018000058070160000551801400004d1001201d748070114628400000e01df351880c01d82d1880a00001807c060000151800400000d1000201f705182000000,0x5aea348b98590d24926820b5b8cf6a83275972800009b82660341c799e49043e1be11cd41e0c1064e1b813c16979ccf02aa23226e599c4907c06830414686f5cf06e681c⟩) (.leaf ⟨9504,646142976,22,0x800001f46a07d1001e00006805c1a0000651a01800005d1001601775805c154688500001344004805fd146804005e1000003d1a00e0000300000a0160251a0080160200000746801d10006000010000020160051a0000000,0x3c1f9e0f924f887c726f919af907c4683e414686f5c71a47844343120adc35c8782b2f599df94f06088157138979b929325ed83c061de81251e876a793d9ba5606450247⟩)) (.branch 9568 650599452 (.leaf ⟨9536,648240472,22,0x8d0b221ffa8851621ffea867ffa1945585ffaa1742a857faa13fea84d0aa11ffe8451598fffec3ffaa0f456237faa0bfea82d0aa09fff827faa0945561ffaa0742a817fffc5fea81515403fea80d0aa02000705152000000,0x336b25cdcf664b2da5b2426b656e0ad24f5430add41a5324b7b1663925b0ce062bc14c26ad9d5a4ce4bb525da8aecc964863740df40e3a0f0d26869414186e24f1065ea7⟩) (.leaf ⟨9568,650599452,22,0x8fff92343e487ff91fffe4780391d46a46fff91600e457ff91546d44fff91343e44803911ffe4451b50fffe43d0f90e00e4351b88c00e82d1b789ffe41fff90600f4180390546d21003e03ffe40d1b38343e407ff9000000,0x5b44348094fa8d2ff53b922f45856ab6c15b60a6fed6f38d24e541baa0dd1866b709693512bec598c493a1653a5ff9e214493d33580b1c8926a667815b2a05292fca4b19⟩))) (.branch 9664 659727354 (.branch 9632 657236864 (.leaf ⟨9600,653042368,22,0xfae653eb940f803abdfd40f2e503ab99ce7f7838b940e003036b940c2e6c30b940c0033aeb9b0b7f702cb940aae6f29fdc0a2e502800c09ae6e2600c082e502000c07ae5008ba402000006ba401800000ba4002e50000000,0x24659961c553080d44b8892960ce2096783d8cacb3c97a20000159392a44cd50b2a2256a99c912b067a352f721e8ed6460952f5921ad6013510d28a4d76ad9816cc09b81⟩) (.leaf ⟨9632,657236864,22,0x92e2022b88082e2420b8808001b9eb8947ae201e006a72e201ab89c67f5818b8806001816b88042e200eb88032e200ab88022e3008b8802000f8800001ae3106b8c01800e86003812e2002b88002e3400b8800000b800000,0x4b873c3c491c882ac163d9238dc2922bd94bc19296cd5d096803d6eacacda59cd2b56196b4cc0918065da163c122c88ef464d116170b0b9661cf0eb24719977458de4881⟩)) (.branch 9696 664052480 (.leaf ⟨9664,659727354,23,0x81700cfffc19d5c0339ff0671700c8ae0190ffe320b8063fff8c6ae018cffe318b8062ff80c5ae018affe314b80625700c47ff1885c030fffc615700c27ffd845c0307fc060d700c17ffd825c0303fc0605700c08001005c05000000,0x612ba2b3d847ea511610e2d5853666d2854dc9ad8c5387ab64e68f1a9cc5173ed2e3536d22e8185508b4b5b0326e556d54d20c53b022f456c40d22024f38b22c91da2c77⟩) (.leaf ⟨9696,664052480,24,0x98b30096b30096050094b30090b30080b30040b9004000003eb9003e000038b90036b90036000020b9002000001eb9001e000018b90018000016b90015fd0014b90012b90010b9001000000eb90008b90006b90004b90002b90000b900000000,0x724eb913e027cf43979fc3ca81688a99b96914a690da408d2114cdcad429359cd2604d502d58935f6b56468caa9a39a55ea65345b1309b5a4e0d2a6614bb4aa94b948b00⟩))))
private def g38 : Dir := (.branch 9856 690313088 (.branch 9792 682972672 (.branch 9760 680220160 (.leaf ⟨9728,674452992,23,0xaea40158000290000460000840001000001d00003800006ea400d80001a0000320000600000a80001400002752004c00009000011a90022000042a400800000fa9001e0000340000600000ba90016000024000018000010000000000,0x80f1bd48de8b4f1926a91bc6d9ab9cd59578f121a5de2c0868680e5355cdab5cf1e54368b5495e3da6a9c80f73958a03b4f49d7298394760350f4bb7a1f405cdc9190133⟩) (.leaf ⟨9760,680220160,22,0xa54802800009d4802600009000023520088000215200800001f5200780001d5200700001b5200680001952006000017520058000120000400000f5200380000c00002d4800a0000254800800001d48006000008000000000,0x49ab9df992694875262e8b8a84b98893692e469d430d86d02636b1b3ca7cd8ab027c72e2408f9ea74d61a6b0e3c99d0e4ed5f379389af7204aee5f5811c3d5d9cb54e567⟩)) (.branch 9824 686118400 (.leaf ⟨9792,682972672,22,0xbd4882e0018b5488280000980002552009001de3520888000215200800001f5200780001d5200700001a0000600001600005548014000048000100000380000800001800005520010005c400000d48202000005480000000,0x3b3c96a10ece8c65a636fb8a9c3a7c769d632fb8b28b686930c3bdf24c4d0f24e1873baf9deb526108711790821bca03e0c5f56331b8a3c3aac76f63b23b19d5c5bc5c4d⟩) (.leaf ⟨9824,686118400,22,0xfd4803e0180f54803c0180e0060360180d5480340180c8060315200c00602f5200b80602d5200b00602801809806025520090060200180400000e0000300100800001800005520010015c400000d48a02000000017c00000,0x81753995e053ef59d6b2035a55e56c87b86b0ebcb00d9e702957300409b9eaf6e5c072c0c0825ea48f43c62b4b87456738c636630e389483b0675833b87b8840397c75a2⟩))) (.branch 9920 694769600 (.branch 9888 692672480 (.leaf ⟨9856,690313088,22,0x8d420220060854202000607d4201e0060754201c006060000160000554201400175000013508848000115080400000f5080380000d5080300000a0000254200800001d420060000154200400000d42002000005420000000,0x818535951e6446e248173b98020528f551633db1bedc6101d5d3b6e9d9358d5ee3582e6b24f20f00893b943e7b1a31c66e5dc349f2176e8ebf06e30816d35ae9e6186e2e⟩) (.leaf ⟨9888,692672480,21,0xfa82477ff83aa041bffffda82067ffe33ffc195040bfff0580042aa041400109a8174800422a041000177a814380071aa040c001f5a8102800612a040800183a810180000aa040400001a8100800002a04000000,0x3c419a31108521b703c3797a98f06678574436ada5da69a4d6f163f9366cccfc1bad3c3b13480cd6c18673b3b976c0ed286e7e817031af1c6ec5d9f4a0317850ecc86ee7⟩)) (.branch 9952 697128800 (.leaf ⟨9920,694769600,22,0x8d43021ffa087fd02150c0854101fff4077fd01bffa06d43019ff405000013507048000115040400000e0000354100c00002d41f8a00042800009507a20000060000154100400101000003506e0800001504000005c00000,0x4a3f97ba8f05277b949a321ff5e5446edf8193409a16c809a1c5b8634c3d510eb75969bd933045ac449fc42400b17130ccb71069c49369c9b4e2c6a269c1986437de725a⟩) (.leaf ⟨9952,697128800,21,0xea8506fffdf7ff41b5148cffd0654282fffff75140afffc57fe82aa281550a09ffd0400041fff40f51206ffd03542818002ec00105a89427fe812a1408001f3a890180060bff40551202a8500ffe803ff4000000,0x32b586fc0742c7881344aa1008371878802f5d9e1ccf0b293f0441c937d4ccf68408342fa0e6437703a193c2f1a1e507f81ae43c1597accf028783049c6a2105c5885e76⟩))))
private def g39 : Dir := (.branch 10112 710584832 (.branch 10048 705779072 (.branch 10016 701454080 (.leaf ⟨9984,699094784,22,0x880042200008547ba00014800001f51ea7d4401e0000700071b5120680001951e0600001200404546c1000003d4400e0000300000b5100280100951be200110800001d46e86000010000035100080140200000546b800000,0x24bf19c105912498b337a8aeb904b897f3254b999952e3e7b505971ad9cd35b6b7426995aa2c16f32d3ae263b0b4cc93a0843e1616a61d56dfcd37626679333c58544c4c⟩) (.leaf ⟨10016,701454080,22,0xf7fa03bfe80ed4c039fe80d7fa0260000954702400008d4701e0000754701c00006d4401a00006000016000055470140000380000d51f0300000b5100280000951f020000075100180000551fe100010351fa08000000000,0x72bdb94e2041ef5037a13ad5e534fef0bf4d732d95536eab691694ba9f95e1e2a77e45e430ba96d3e9bec5bbb34c29509e8c245b8eb4cf097122d0b24c90b3b12fdaf118⟩)) (.branch 10080 708269440 (.leaf ⟨10048,705779072,22,0x955202400008d52022000085520200000780001d5480700001b54806800019548060000175480580001554805000013548048000115480400000c00002800009548020000060000155200400000d52002000005520000000,0x71c4973ed2808781a49fca1f058c40e3522ef2a509cbb7876893695c0be5acbef3293698c0c25cc1d02b57aacb57a9ac72f2c543ae35705e59e6c178157b973e0506f543⟩) (.leaf ⟨10080,708269440,22,0x8801de154888001f1f54807801fdd54807001e1b54806801e19548060018175480580181554805001813548048018115480400180f5480380180d5480300180b5480280180600001000003548008005c2000005522000000,0xdee1e2289ad467770cdb1de1cbcf0779a378b40cbd8d78e3b82f27a5170bd9a775137b340d51acfaf3733747c0c85cc3f02cc7a9b318698d26e3210e9b1dbc0ec9ac6ae⟩))) (.branch 10176 714779264 (.branch 10144 712463808 (.leaf ⟨10112,710584832,21,0xe00006aaf034007d8abc4c55e06000ead57814abc0a00004aaf42557812002e855e0400001d57aeeabc07001432af0180000aabdf5001022af611578080020400001aaf00957e040000155f8080038157e000000,0x69f3132705adc49f942328b1a130f6b71969ef935b49ada2c78267d99a5037e43a783c491a2d908e21b8d3c4017af8f10278684a1fa219d6d7ed3c026d38b2649b98672d⟩) (.leaf ⟨10144,712463808,22,0x87fede1ffb0855321fffbc7d5301dffbf755301bffb86d53019ffb86553017ffa05d53015ffa05553013ffa04d53011ffa0455300fffa03d5300dffa0355300bffa02d53009ffa0180000554701000003544008000000000,0xdf88eadcf1324d8733e506a60f0645ed93c1b9bd12069ec63371cd1785d28f85e6d3bc39b6ca0682d5f979ab9b402062ee5ad8159bcdd56cdc9a2e5b9e34d995162b78f⟩)) (.branch 10208 716876464 (.leaf ⟨10176,714779264,21,0xf55607800c395581c003cd55606800fb155898003ab55605800e2955a14002c955684800ba155a90002a7556bb800a1955b8c00205556fa80081155b0800203556c180080955e04000015578080038155e000000,0x534d22be56d823f05239f0b1748eb22b574b369edb16c683e9723a40acf88dc224100db39e15099fa67a80d961e244bc8c7827369ac0c716db8d3f326a20b2749ab46743⟩) (.leaf ⟨10208,716876464,22,0x82a942000407aa941e004072a941c004c6aa941a004e62a9518004a5aa9416004852a941400304aa9812003e42a9910003a3aa940e003032a9b0c00302aa940a003022a9a0800301aa940400000aaa402000002aa4000000,0x5b6d0fc814d048c335b488fa9c8e3a2c6223ad0b1112c8c7b6569aa96c708eaa2c7223ab8ac152c827b74264e1ae252b747b922f5a1ebca808aa9155aee26b656cf23eea⟩))))
private def g40 : Dir := (.branch 10368 728673216 (.branch 10304 724347822 (.branch 10272 722250624 (.leaf ⟨10240,719104752,22,0xbaa5c2e0090b2a442a0090a2a4426a97077ff41caa1067ff418aa105fff416aa1057ff414aa1047ff410aa103fff40eaa1037ff40caa102fff40aaa1027ff709ffd022a8407ffd01aa8405ffd012a8402000002a84000000,0x2f581e6da4224f3d4905e38e8d519d704754fead4fd3510d2844d76d815d54c8b5ed4dc0ad8687ca4a647456b34bc07ad85a1f52fb22f45855c8a8da82d2a9316c689bfb⟩) (.leaf ⟨10272,722250624,21,0xf546a7800ab95101c0000d546e680083400018a880c00005aa362c004160000a5440480002151e10a880800073aa3c1c0000ca880600002aa3f1400008a880400001aa3e0c00004a8801000002a3801510000000,0x23a30a9612b807b26265b1ad64d6b295623dba97a50f5a87ad4a02eb54049a16c04f15e8934c0d506b2834aea934e4d66294b33d5c97c50f577218472451794d644a9569⟩)) (.branch 10336 726488080 (.leaf ⟨10304,724347822,22,0x800101ea8667800f1ca8527000c9aa86e6800c98a8526000c96a86a5800c94a85242a148fffd23aa248e000232a148bffd22aa1489ffd222a2488a8522000406a8961800304a8520fff482a85207ff480a8a202a14800000,0x163c11d54574496213dbe13138d75295773db697a48f599405a69672d8b96dce3fff617629825a6085ac223a3190b458f0473c16172cb3d2b8cd2f82d7f11d4d02662c6f⟩) (.leaf ⟨10336,726488080,21,0xffff87d5ec3bffe1d57b0dfff86d5ec33ffe1957bccabd85fffc2eaf615fff0aabd84fffc22afc0ffff07abf037ffc1aafc0bfff05abf027ffc12afd87fff03abf717ffd0aafd43fff01abf407ffc02afa000000,0x5b00a71c56c603e3e5303a2f45a5c63d372ccfa96e5179cc2a845b9cc4a15466b5e24de6ad9e07d10a62446042d8a07bfa46d2162b91d68588495e23d9034c38b6184754⟩))) (.branch 10432 734702336 (.branch 10400 731599872 (.leaf ⟨10368,728673216,22,0xaffdc2bff40aaa1029ff40a2a1027ff7c9ffd026a84097fd024a8408ffd022a8407ffdb1ea84077fd01ca8406ffd01aa8405ffd016a8403aa100ca840300000aa84022a100800001aa1006000012a100400000aa10000000,0x1e7a964ad84f6a55769550f400b246a4f8458bb095d15cd31691f39b08a54a22c21c44ad4c569493530f50000600a1538b5125c01caab956aa89b606942a6ef68288ab6b⟩) (.leaf ⟨10400,731599872,22,0xb80002b5700a8000220000800001f5700780001c00006d5c01a0000655c01800005d5c01600004d5c0120000455c01000003d5c00e0000355c00c00002d5c30a0000255c00800001d5c00600000d5c0020000055c0000000,0xa09e2d19e81db8025b0622a68aa24b8039555cad41135e4d2604d61d04c95468b54e4d912d5a87abca59c453534abc7a1ca56345c3309b51497315262bc349c16af6d2a6⟩)) (.branch 10464 740470272 (.leaf ⟨10432,734702336,23,0xa14d01400c02601804aa500940601229a024018042a680814d00aaa4011548020a9004000007aa400e00001aa90025520042a400800000ea900195200300000554800a00001152002000003548004000005520008000005480000000,0x6b1cbcbe5e610000080fdb8f8a02b0e3ca71c08000000000000541254301884550c0b055582f1527750cec00e2a611689c99d26914a6972824cc4d369022d311a42299cd⟩) (.leaf ⟨10464,740470272,22,0xb00002aa3e0a800028a3e0a000026a200980002400008a880220000828f8200000628e01800005000012a3804a880120000428e0100000300000aa3802800008a3802000006a200128e00400000a880020000028e0000000,0x721b1798929ce5ee23c834855e06a8f3cc907ac0c85c7f902a76349b8ee1c8505d0f589aa5248f034948871fd977f129865dd43bf5482f1acbef35a9059c08c5c7e90295⟩))))
private def g41 : Dir := (.branch 10624 752570624 (.branch 10560 748507504 (.branch 10528 745844286 (.leaf ⟨10496,743526400,22,0x880712201c08578e9d5e00700741b5e2e68070195e0060000175e0058070155e0050000135e0048070115e00357800c01f0300000b5e0e2807c095e0020000075e001807f060000157800400000d7800201f805780000000,0x24e2a1004576cd4b126ad0b06899dc68c858f1a5568ce6c854e58daa5444f12294f16a48135e942982bf226d71a68d639c9533269fd0050d3f693593ca797a38f2df215a⟩) (.leaf ⟨10528,745844286,22,0xa2870a800509a8cca6004292870a3ffc28a8cfa2004287ff0a0a1c27fff09ea33a780109dffc27287099ffc2628c898a1c26001096a3225801094a1c247ff090a1c23a8c886a38217ff084a20207ff080a38202870800000,0xaff09a8c6a20590c255d89ad46ac2356125074f4c45ef83d359e9ae430ee4532f1aac8192a605e8e3cbbc85d5e79f20fe71d1adcf1a82ec46b6a559321941b02ce8⟩)) (.branch 10592 750473536 (.leaf ⟨10560,748507504,21,0xeaea06ffa436b9219fe90cae485fff42ffd2175d4eaffea55752a7fd2135c908ff48457241fffc0ffe907ae9f37ff91aba74bfe905ae4827ffb12ba6095c903ff481d7240bffd055d302ae480ffa402b92000000,0x1ff730a954ae4d2d92d4b91d0cc6762c7623a90b07164ce95b2695c16a5c8e9e0000162311c78521e94d13d4913370d5826ac14a489ebacbcd47a603d304861da9864d28⟩) (.leaf ⟨10592,750473536,21,0xfaed877fb03ab981bfec0dae6067ff033fd8195dbecae605fff12fff8175dbabaedc57fb02ab98135cc08ffe847ff022bb5cfffd47aed537fb01ab980bffdc5aed027fb012b9807ffc03aed007fb002b98000000,0x1fdc30a494be4d2bb2cd911c88c66a2c73240491d1902142c38161c2c94d2b4a7523239f18ff8587c474315ceac9412b4c4c0e35d42c8412b06b2753d77b49e96b0cb6b3⟩))) (.branch 10688 758075392 (.branch 10656 756109312 (.leaf ⟨10624,752570624,22,0xcd7a031ff60c7fc0315e80bffd82f5e80b7fc02b5e80a7fc027ff607d7701b5d0067fc0195d0060000175dc04d740120000457701000003d7700dff00357400c00002d77009ff00257400800001d77001ff0005740000000,0x722d17889640e953e2f3a9e5e642a8f3d4907a38e8d5320c41f6906ad601a5149bbf62292d87d38ecb6501f85b09a14b28d2c52cf0309054b3cc297459e34a096b3eb6da⟩) (.leaf ⟨10656,756109312,21,0xeafc07001436bf5da0054cafd5600002ebf016005caafd0557e028000135f809002c457e822bf01000006afc03001c180000b5f8e50038257e010000075f803003e180000abf00400001afc00801e02bf0000000,0x2d7b91d4c58d64746154ca557cf64a4cb635b41ada12a1c7b732f409eb44f5a321876a5813381809e2b2d26959aa0d647095992697301d4d65a944e3d3497b5cf4e12184⟩)) (.branch 10720 760393720 (.leaf ⟨10688,758075392,22,0x88000215ff8800001f5fe0780041d5fee700051b5fea68000195fe060007175fe058000155fe050006135fe0480000e0000357e00c00402d7ec0a0000257e00800001d7e0060040157ef8400440d7ee820000057e0000000,0x4a989ea65a5be5aee23a90b1ec8eaa2b984ad59ed8c99126b814a701ebd8bc7a7a67a02d34a296b62b6e21fffb0a814b0ed2d92d5711d0c58ee473c1618aca412b66d2ca⟩) (.leaf ⟨10720,760393720,22,0x828021fffc87a8021bffc86a80219ffc86280217ffc85a80215ffc85280213ffd44fff212a00847ff210a0083fff20ea0082fffe0aa00827ffe08a0081fffe06a00817ffe04a0081000102a0080800180a00c00000800000,0x692b26daa8212ab245ab1a70256b0c3d5052afa2db1a5643cc42c682947516dac27e4590cc369545cb5384daead6ec7af4a56d45ca2d5a879ba461f161f91d6458622c31⟩))))
private def g42 : Dir := (.branch 10880 777080832 (.branch 10816 768167936 (.branch 10784 765243136 (.leaf ⟨10752,762621888,22,0x9a81025ff7097fd024a0408ffd022a04087fdf21ff40828101fff407a8101dff40728101aa05067fdb18a0405ffd016a04057fd014a04047fd010a0403ffd00dff402281006a0401800004a0400a81002000002810000000,0x69420f294b0eac259529db49ac79605833524722b71846c8abe98b2bc5707d90c214528ab081513a5315a5257cc28e24f711f3000068015534550efd0062aab9699e9b07⟩) (.leaf ⟨10784,765243136,22,0xa800028a100a0000260000828401ea100780001ca1006a8401a0000628401800005a84016000052840120000428401000003a8400e0000328400c00002a8400a000c228400800001a8400600001284002000002840000000,0x5a395034645372246b055d831154a35125c01caade5697a9b6f692026cee8264aacb5a7fa6ea96a2c3cee5291a2bb9a4e23cb3527822d31849c8ad09874315e5a4a8b575⟩)) (.branch 10848 774024192 (.leaf ⟨10816,768167936,23,0xa2b801357002600004b5c0092b80105700160000240000440000857c01000001d5f003800006d7c00caf80140000240000457c00800000e00001abe003000005af800a000012be002000002af8004000006be000800000af80000000,0x51c2a8eda60dd12288917446440001606db0352a272a180c42ca8604c962644f609bb05e2a6eaa166000055042d071347cd2124d63503bd89d6d1f15a6cb47f93473413c⟩) (.leaf ⟨10848,774024192,22,0xb29042c00ecaa9002a0000a29002800009a9002600009000022a400880002000006a91018a4406002c14a4405002f12a40048000100000329140c00ac2a9000a0000229000800001a90004a45c1002802a40008000000000,0x78970f9a18362a49e60c62244a627d1303523f4c38a25d91283696db51987dfcf13c1f76b05a148d6a41f78ae0fa5582cca44860aea1eba61be4cb635dccc33e25b1127d⟩))) (.branch 10944 782674956 (.branch 10912 779529216 (.leaf ⟨10880,777080832,22,0x90000235c00857001d5c00700001b5c0068000195cc0657001800005d700155ccc557301400004d700115c00357000c00002d7000a00002573c095c0020000075c0018000055cfc157000400000d70002000005700000000,0x68db2d3756998c53c68f92d4c1a4123c532bc8b078149d23be02bc1b071949d4a4a76293b47cd6a76d2241e3915df183cca50169078f17cae06a39844e43079913673140⟩) (.leaf ⟨10912,779529216,22,0xba9002e0000b29002c0000aa9002800009a900260000929002400309000022a4008800020a4008000f2000007a9001e0000729001c00006a90018002c5a900160000529001400004a9001000003a9000e000010000000000,0x522a22b1983d489a9000031525a3f2b543690f8f1e0aea4c207528cb487078f455cc5204a29e183ce8a6c98a18f8b58392a4c060dca23c66276a46e986644b0d8934c471⟩)) (.branch 10976 785600512 (.leaf ⟨10944,782674956,22,0xafffd2aa3f49fffd26a3f497ffd24a3f48fffd22a3f47fffd1ea3f477ffd1bfff45a8fd14a3f44fffd12a3f4428fd0ffff43a8fd0dfff4328fd0bfff42a8fd07fff41a8fd05fff4128fd03fff40a8fd01fff4028fd000000,0x4cf6d0315897cd1c95a4f3475132d540d65a2ed02da450921e6b0455823952a950ded005aa92d680e9a4268ffa687281b6a9b55a1aa697d688c3bf9523a22691a4403c86⟩) (.leaf ⟨10976,785600512,23,0xaeb8015800029ae00520000a2b8013d70023ae00435c00840001057001fae00375c004400007d7000d0000195c003000005d7000b0000135c002400004570007ae000a00001000001d70003000004000006b8000800000ae00000000,0x4c0ed032967b140be914bc89456718b376a025c88da44732150b032d078ac0bb41b5b02faa1d6a134c423a8604c962642b609bb051aa61aa166000054e7aceb533a8d1e0⟩))))
private def g43 : Dir := (.branch 11136 824883200 (.branch 11072 810989568 (.branch 11040 795257856 (.leaf ⟨11008,791367680,22,0xe8000395c00dd700320000c00002f5c00b80002b5c00a8000295c00a0000275c0098000235c0088000215c00800001f5c00780001b5c0068000195c005d7000f5c002d7000a000025700075c000d70002000005700000000,0xa8234c79663ef604eb0322a1caa078a89e597e26271a3149938a04db11a1a2f8b45768c2a6372819cb3fba04ac8a164456c401622cb45316844b413623034571686ad163⟩) (.leaf ⟨11040,795257856,24,0xec9a00ec0c00e69a00e49a00ce9a00c69a00c49a004ea4004c000046a40044a40044000042a4004000003ea4003e00003c00003400003000002ea4002e00002c00002400000ea4000e00000c000006a40006000004a40004000002a400000000,0x71e4c0631c772e3a071b3b8dd9c6440000a0a9000000000a6e8000030e300001320598f1b0d3d86c800009902cc81e62b16027a0d1d078ac09341b5b02329ffea08cc3e7⟩)) (.branch 11104 817543168 (.leaf ⟨11072,810989568,23,0xc000017a3802f00005c8e00b80001600002b4700560000a91c01500002847005000009c000132380260000468e00891c01100002047004000007c0000f23801e0000368e00691c00d00000b4700148e0028000012380020000000000,0x719297135272877e649c438ba0b98893aa2e469d665ac6cf29f80fe38f6e039ed61a6b0e3c99dabe6f27180f1b9066039ce40372b3c063dab9cd59578f1356b9e3caf1ed⟩) (.leaf ⟨11104,817543168,23,0xdd1001b80003647c06c0000d51001a80003447c0680000c11f01800002e00005a0000b11f01600002947c0508f80a00000ca380184700300000411c00800000e00001a8e00340000623800c0000128e00211c0040000004700000000,0x905e40b69ad74f3289059c0ba9ccaf029f6b4abcb49e5c102957300409b9c80ce58180d1b18d98c38e28f636fb8ba1c6245b4349a09def92698775f3bd6a4cf58cc6e2d3⟩))) (.branch 11200 831174656 (.branch 11168 827932672 (.leaf ⟨11136,824883200,22,0xb80002c8ffcb00002a8800a8000288ff8a00002400008a3f8220000823f82000007a2001e0000700001a880068000188fe060000108f80400000e8997300000a8f8028000088f80200000400000a3e0020000023e0000000,0x4a0f13480cfd891bc3ba4976c0eeeae38c2ecfa5100bc28773f9068c0c29e68720bd8173b8fae0528c6fb718e07575c6da5cd649fe1e01127dce34c2ee1a506cbb7476bc⟩) (.leaf ⟨11168,827932672,22,0x881f0217800800701d7800701f01c00006de0f9b7800681f11a07c065e0e99780055e001407d04de0b9207c045e001000003de000e07c035e000c00002de000a07c025e00057800101fc0400000de038207f005e00000000,0x5b8634db58be6d3e02660c80b459d0835324fe2120057c2836e69f99369c58344d3833a0ac3d5288e68c4424bac39d27ee78334a0d34ed49adf203816059366ccf5ab0f3⟩)) (.branch 11232 834320384 (.leaf ⟨11200,831174656,22,0xba2502c0000aa3d02a00bea23d12800ba90000228f508802ba08f00800001e8800780001c8f00700001a880068000188f0060000128f70423c0100000323c00c00002a2000a0000223c00800000a3d8020080023c0000000,0x6204b505098ec2d0124e80afa9a7bc4ccf160293130ccb2b0f44a289a25508acb0e74a171e1cd288c4df5342fa0fc4d0f2844c5865a4f3cf02893e32f3b252a8f0529391⟩) (.leaf ⟨11232,834320384,23,0xa00400ca3c0190060308f00600000ba2401700602a8900540180a00301047802000003d12007803c0e00001a8f003401fc680000c4782188f003001f460000094788128f002401dc423c50847801000ea200000323c7004780000000,0x80ccad95536eab6916970b0e5d48e6c35a5446299d56eecd36061e22a33da7364b8916672092093246575164aa078492fc65f915ff1262ccbe62b5d4106999c96e84d389⟩))))
private def g44 : Dir := (.branch 11392 850574008 (.branch 11328 845628864 (.branch 11296 843364352 (.leaf ⟨11264,839599488,22,0xe0018377480c00002f7480adca02a0000a7ea0297480a5ca02800009dd2023728088000217480800001f748077ea01d7280700001b748067ea019728060000177480400000f74802dca00972802000007748008000000000,0x71fe40b598d4ce37b71f3973ed624294544a2a1e0b92892e3b02ef2a5204bb7877839075c0c01acc6f354906f40c3dcc2b02bb6b243cbf5e61902af71f140a0dc794e381⟩) (.leaf ⟨11296,843364352,22,0x88080208800800001e8dc0780801a00006237c18880060083968df05808014880050000128dfc48080120000422001000003a37e0e0200380000c880028000088de020080068de0180800488001000002000002200000000,0x42702c3f9295078814a4b34f7c9b4e0000162393730d190b1004a60935a8d238691c49331e2c0bcf078cf3c67c844dc81e5e4f4a5797b34f0ef211481af3cec241eb032a⟩)) (.branch 11360 848512376 (.leaf ⟨11328,845628864,22,0xadd302b7240a7e9027724097fe825fa4095d3023ffa08dd3021fa407dc901dfa4075c901bffa05000013744047ea00f7240380000dfa4035d1f8c0004300000b747a1dc9006001015d1b8400000dd1001fa4005c90000000,0x3cc81e6424252e3f92f0bac5f529be5e6d3c5f48481e73720fe819138e8d6e78d3c461f2b5130993800001691127e508ca2bf56a24135b458824cfb340aac45929e068b6⟩) (.leaf ⟨11360,848512376,21,0xefd4475ca237f511b7288cffec65d4dafffb977532afd4455ca227ffc9375289b94447ea222e510fffe07ba943dca21bf510b72884fffc25d458ffff0775082fd4415ca2080008375081b94407ea202e51000000,0x58bd25689a3b459be23a40af888dc226e949971e67499fa697834bc24c28f3de5e463cbc1e5e2424ad41326a20b1149ab4690058cd254609b0e699234c924b2cf3005ed9⟩))) (.branch 11456 855292608 (.branch 11424 852706560 (.leaf ⟨11392,850574008,22,0x80010a000407a1521dfd486ff521a8a586a2921a0036622971800325a15215fd48522991400284a15211fd48422921000282a15209fd48222a207fff81a15205fd481215203fd480a2a202854808001808a8c00000800000,0x161d8b0ed62e0958939dc91d54c6c02c6223ab8adb562de958a25971adb56298952e59449ebe5a372b5995b3c8fe4983a4a58c68fb1678c8e7c0000163811d6457a02bd0⟩) (.leaf ⟨11424,852706560,22,0x8dcc021fb0085cc02000007dd701b7300680001975c0600001775c057ec0157300500001375c047ec0117300400000f75c027ec0097300200000775f017ec00573000fec00373000800001fb0005d7f81730000001000000,0x61d9b45ed6a64f14f4dbab0f716bda9c1c5b0d0fb518366a55578c8167c58330a58870af22c4da38ab5e85b6d0fe318392a5e268f2965888e3a61ae163911c1c8eb480e3⟩)) (.branch 11488 859093888 (.leaf ⟨11456,855292608,22,0xe22613800fae003e33fd40ca2643200eec22653000eaba1502dfd40b22672c00e0aa15029fd40a22502800c08a26c2200ce8226c208940800301c89bc700301a854067f5018894060030128940480301089a040030000000,0x239e0aff857fc744f23a98b0e48e8c2a9958a8a54e496926b68589b2541564f07acf26858a94c9a614012354512f38d67eb1064a44ac8c4f57cb1f84a53179f8f36ca972⟩) (.leaf ⟨11488,859093888,22,0x87f202088808212020007e7ff201e88847a2201e007a7801e1c84806ff2019fc80622241888806001b9688945801a9484804ff2012889c480181084803ff200e8880380180688801800001fc80022300088800000f800000,0x2bd391b48c3502c62237e11d68c5c02c38161c2c5712a78741c23aa18b3c5882475515ceac5bd2ae24ae135ccac4f92a0cb2763d6634ad4b31a73aa23a318d185876477b⟩))))
private def g45 : Dir := (.branch 11648 878886400 (.branch 11584 869090304 (.branch 11552 865289216 (.leaf ⟨11520,861356032,22,0xedec0377800d8100357b00d0100337b008def01f7800780001d7800701001b7bc05de0016040055ef01404004def012000045e001004003def00e000035e000c04002def006000015e000404000defc02000005e00000000,0x455a800018452a4d3610e22651538ac3e268b8ad545e28e9bbd620ead80538e2b6301f3d306614af6f1862cbd306094ad4c2a8459c346916b6cb6781f64b06994b62d1bc⟩) (.leaf ⟨11552,865289216,22,0xe5dc0380000dddc02777008dd0022000085dc02000007ddc01b7400680001977006000017770057f001574005000013770c4ddc011fc0045d001000003ddc00a000025dc00800001ddc00400000ddc001fc0005d00000000,0x5a6ab48453476aa1a61e32d41136eed2604da1b0ead6a9c9bb25ab50f6b982daa4d569578f418abfcc15c5290b09b5152ad2705a83b4a98b1baf1522c60b04f149aec257⟩)) (.branch 11616 875905408 (.leaf ⟨11584,869090304,23,0xcff8019de8032fec0657a00c2f4017ff602fbd005dfd80baf4016ff002cfec0597a00aff8015de802afec0557a009bfb0135e8024bd00477a008bfb0115e801ffec03dfd803aee0035dc004ba0007fc000ee8001800002bb80000000,0x5890a5154f034944c71d71768928fe5d773bd2482f1acbef35a9059c0b89c7e902956b1cbcbe5e611029271f1409adc794e3815443aa6a1868ed11a5a36b48a53596d204⟩) (.leaf ⟨11616,875905408,22,0xa5f202800709ffa0277c8e9801c257c808ffa0237c808801f21fe8085f201ffe807df201e007875f201bfe8065f201800605df2016006055f2013fe804df20117c803ffa00f7c80380180d7c8018000057c8005f20000000,0x6a049357142762bf426cb1a62162ac94d7268ca85d8d3b892b43c7297850f20f21137207177e129565e703c53c845206a8f3ac907ac0c85c7f902a76349b8dd5c7c25cc6⟩))) (.branch 11712 883736238 (.branch 11680 881672192 (.leaf ⟨11648,878886400,22,0xa8020288360a00202682009000022820088000208360620f01800005a0901400004a0f01282004800f9083c4420f010003a400000c00002a0f40a002e220f00800001a080060000120f00400000a080020000020f0000000,0x4a8a979d8f2ef212279e1483fa0644e3a35b91b4ea987cad42e2639a836059124809423b0aed906dcd44826a60b06899be68b858b5a5404d16c84f958a5252c4f11e949c⟩) (.leaf ⟨11680,881672192,21,0xf00aa75faab80001b7e00d00ae65fa832fc0180000bbf00580562afd4157e00a000045f802002e0f7e8e700b835fa0180000b7e00500be25fa012fc00800003bf001805e0afd0057e002000005f800002c000000,0x238f0a43d27607a95266e1ab04d58293873d7797948f4c67a639094b51709a502bfc26a31a8816334951e26b51ab08d58493393d3117b8cf4d67a6b9096390b4bc3cb184⟩)) (.branch 11744 886128640 (.leaf ⟨11712,883736238,22,0x8ffd4a1ff5282098a000407a0999e003c720549bff526a09b9a00326205497ff525a094960032420548fff523a0a48e0002320548bff522a05489ff52220a48800101a0a586000c1205483ff520a05481ff52020a8800000,0x4ac31cfcc8e7c2c3e23a18ae75635a958b25971ae396308956359429ebeda372b5cd5b598ffb983a4a5c068fb1682c8e862c7623a90b0716374959a68ed164c88e9e2c46⟩) (.leaf ⟨11744,886128640,22,0x90000237e0088040217ec075f801c01006dfb01a010065fb01800005df8016010055fb01400004df8012010045fb00c00002df800a010025fbc0800001df8006000015f8004010010000037efe08041017efa05fbe000000,0x68bdad571e2aa9bbf6204ad84538ecb6411f7db06cd4ae0f19f2cf0306614af4e165459e347156bd0b6c61fd2307254b98d1e52cb211c68c4062c7523a38b0e05870b1ad⟩))))
private def g46 : Dir := (.branch 11904 898973696 (.branch 11840 893829088 (.branch 11808 891633664 (.leaf ⟨11776,888585728,22,0xb80602c8258b00682c0180aa0802801809a09c26820098063a48270900602282008806020827c800601e8200780601c8278700601a8200600601682605a080160180520981401804a0801001803a0800c826010030000000,0x3db517968f58e7ac79094b5080998ca13f15f213450d4b8b1984a9513440d600934d3ceb178ccf3c9212971fe9766162fa94e32eef1e4064222f39c907a38e8d5376c3dc⟩) (.leaf ⟨11808,891633664,22,0x800001f7fe0780061d7fe060000177f8058010157fb050000137f8048000117f80400101000003dfef8e004435fee8d7fb8300000b7f8028000097f8020014077fae18015057faa10000037f8008017017fa005fe0000000,0x49d39e950bb1279ce68e4ad7d16d643fdf60e629749a3ec5923239b9891c59024746161c0b0e1639c95aa68f6965588ea22c6e23a18aa05281e7b2226609ad80d6c093db⟩)) (.branch 11872 895926220 (.leaf ⟨11840,893829088,21,0xffff07a0083bffc1c8020dfff06a00830002168020b000852008280021280209000842008200038e80207000f32009180034c001854010280061100408000034018180038900684000a140100800001007800000,0x58e028f491596c1e34545d40f5545cb3df4d5b2d0f077e6a40245702cfe876944477160311d20580e2c0749ea9e7c9a3ee591423a20b2108ea42b734a1e9ed4898ec6b52⟩) (.leaf ⟨11872,895926220,22,0xb7fcd2c8034affcd2a8034a201127ff609a00d25ff349200d23ff348a00d1fff347a00d1dff346ffcd13fff44a00d0ffff43a00d0dfff43200d0bfff42a00d07fff41a00d05fff41200d03fff40a00d01fff40200d000000,0x4526306d514875054697e8fc9d8346a51560caa259a621ca49aa815448922346a99db823aaa7d67409a6e68e226b56c09cab155a04a6d9d683a3be251fe22b11a40c3c0e⟩))) (.branch 11968 904609792 (.branch 11936 901201920 (.leaf ⟨11904,898973696,22,0x85fc02000007dfc01e000075fc01c000065fc01800005dfc016000055fc01400004dfc012000045fc31000003dfc00e000035fc00c000025fc00800001dfc006000015fcc057f0010000037f0008000017f3c05fc0000000,0x559f2ce8d35c0d1b64d5758139558eb3cc4d89acf64775aa3dc452eb47607822a3bc455e307111497504c62bcb47396aead1ed1e0415d09839aa53b68ea0f02d24c6a37b⟩) (.leaf ⟨11936,901201920,22,0xcdfc0320000bdfc02e0000b5fc02b7f00980002400008dfc0220000800001f7f00780001d7f00700001b7f0068000177f0058000157f0050000137f00480000f7f00380000d7f002dfc006000010000037f0008000000000,0x544e5c0b98845702d992c4c89f0045802854dd5c0c30062aa04599826711a3389a4eb023b134da310b4c468c7a672681ecb467b018c8a6e448d802bc0142a8bae08f8041⟩)) (.branch 12000 910508032 (.leaf ⟨11968,904609792,23,0xb2f8015df002900205000409ef9613001025be5e4a000092f8011df00220028437cac84000105f002000003f7c007c0000f5f001e002e3b7ca0740000e5f001bbe002f7c0056f800a800014be00277c003ef80028000010000000000,0x897144831a752d4e91fc034c3c7f06c1315234a9081a70a3f7e609729111824a87b6986fc492896a86bc19867c4b6224faa385517380002237511c3889a80003001f800c⟩) (.leaf ⟨12000,910508032,22,0x8df00217ccc85f302000007df001d7c0065f001800005df0016000055f3c157c0050000137c0048000117cfc45f001000003df000e000035f000c000028004097cec20000077c0018000057c0010000037c0005f00000000,0x526d8ef80acf2c17a526d2927589c0d1975a77346f0780a566360ca293bda3543bef2a07a8b9512c0c18344b854101a5be3f5260ae29269829888d59880c49e548cb30e2⟩))))
private def g47 : Dir := (.branch 12160 927809536 (.branch 12096 918993920 (.branch 12064 916110384 (.leaf ⟨12032,912867328,22,0xc00002f7c00b80002d7c3cb00002b7c00a8000297c00a000026001095f0b2400008df0022000085f0020000075f001c00006df00197c0045f000d7c00300000b7c0025f00057c0010000037c0008000017cc005f00000000,0x60d129425a36c3c08519d2284583088a0fa820b4b7c7d50c1735261b059511f130fe5237540aa24931201624d30dcda2d4b4dd5a66313d1a332b53068d40efbcadb4c18e⟩) (.leaf ⟨12064,916110384,22,0xaa0f429ffd09fff42283d0820f41fffd07a0f41c83d06fff41a83d067ff41883d05fff41683d04fff41283d047ff41083d03fff40e83d037ff40c83d02fff70a83d027ff40883d01fff403ffd00a0f401ffd0020f4000000,0xa05b48a1243cda00ad0052a69ee06da00f554f2cce13478d1974d0a580f15436b3564d2eacd787664a38544cfb46e47822a3704532b061d134ec50468cead3e1a36e3c06⟩)) (.branch 12128 922042368 (.leaf ⟨12096,918993920,22,0xb80002c00009a100260000921002400008a100220000800001e8400780001c00005a1001484005000012840048000108400400000e8400380000c8400300000a840020000068400180000484001000002840008000000000,0xa0e7d078ac0bb41b5b02faa2fea13532176211d430264b13215b04dd828553b750b0990d6802d544eb2f94ce5b460533cb6038625f345cd693cd1794cb2d0326448eb45d⟩) (.leaf ⟨12128,922042368,23,0xaef801580002abe00540000a6f80145f002800004f7c009af80115f0020be004000007ef800f5f001cbe003800006ef800d80001abe0034000066f800c5f001800002f7c005af80095f0010be002000003ef80075f000abe00000000,0x5a2bb451131af602b9141acfec000122859115b100588b2d11c5a112d04d88c0d12a5a1ab44b9304f40ca9143acf62817d22979128ace3166ec0000911b488e643260000⟩))) (.branch 12224 950448800 (.branch 12192 933411840 (.leaf ⟨12160,927809536,23,0x9af80125f00240000477c008af800f5f00140000277c004af800800000fbe001e00003af800700000dbe00197c003000005df000abe001000001c000035f000600000b7c0012f8002000003be000600000af8001000000be00000000,0x61a7b0d90000132059903cc618000141a3a0f158126836a0000541d80002633ec3e700004c79663ee0000d0052a2d72017319a54712c9e9312ed1494c9a0000188d0d13e⟩) (.leaf ⟨12192,933411840,25,0x80fa003ffd001f50ae0f9f48e7c42b83dfda01e90af8f3f68078fa003bfd001cfe800c7f4006242e030fd8016fe800b3f40058fa002bfd0014fe80030000014000004a1000240000100000054200028000011080008000002000000a1000040000000000,0x892cc48e09a522bfc26a31a90097e06ae48917c48ce2324a1fb339b2145d445ca23b8894c44d6224d413ba09d80002824f41520000504780000a71161c600002640b31e3⟩)) (.branch 12256 955560128 (.leaf ⟨12224,950448800,23,0x97fc411a39822ff10448e608800410000b1b4730348e606800a0c239818002e2e8d605bfac0aff5811feb02000402d1d40523a80a0008108ea02000383a35806feb00bfd60111d60200030346b005fd60091ac00ff5800475e000000,0x5ba0350b96f54d4571f6b0f461a6aad4cf1fc2b4e607e44c094519b28c65459c6ba869d63500c7f48d4441fd9302554660a2f769168fe1d8130a316604ba15fc96c86ae4⟩) (.leaf ⟨12256,955560128,23,0xa11e813ffd026ffa0488f808d1f01180bc22ffa0428f808405f9023d01fffa03dff40751f20e80bb1c47a037ff406d1e80d7fd01a47a033ff40651f38c80b81847a02fff405bfe8097fd010ffa01fff403bfe8057fd0004820000000,0x9855c4ace2506d32e69b78fec1229ad3a41fd3b03994756a37169168ff398154a381605121b06615f129f25b21ae4e614912b58941a8d4d457d1263893244689a598b4e6⟩))))
private def g48 : Dir := (.branch 12416 979714048 (.branch 12352 968142848 (.branch 12320 963294144 (.leaf ⟨12288,960933888,22,0x90000229000880002003cc800f01e9000780001c00006000016900058000149000500fc1400004a400120000424001003fc400000e9000380000c900030000089010200fb069000180000490001000002900008000000000,0x2aa7303a148803c042ada303794880a3f2623b3444568fad12e1dff14f0581d0a455688e0eeb8a522a1e243e6304450fd0d1fd1fc8304294828c0af43bf4c3022584a3e0⟩) (.leaf ⟨12320,963294144,23,0x8ff8810ff1021462041fc40811880fffd01ffe203e8c407bf880effd31dffa03a8c4073f880dff1017ffb82fff4057fef8aa31014fe2027fc4047fed87ff1007fe200bfc4015188027f1003fe2003fc4005188007f10004620000000,0x5a1c311eda206b47968850eed0aa88c0e752020efbcabeac0df521828f4477c6568e1df53032d47f8a3cc1f1f28d8d8822c2f8687c2d12568aec4ad688d2d2b1a2483beb⟩)) (.branch 12384 976924672 (.leaf ⟨12352,968142848,24,0x8290408200bc8090008000007e00007a90507a00ac78900078000076900076000072905c7200a07090007000006e00006600006200006000005e00005600003600002600002200002090002000001e0000160000060000020000009000000000,0x69d20fded81cca3ea51d2b48b47edac0e251e1b03610e224b6435ae4c292255f127d51aa28af62451122e88c8b0d798556c2bc68672cf4167e8b3b3620f30c31a1e0b44f⟩) (.leaf ⟨12384,976924672,22,0xa800028000090000229000880002090008003c2000007a4001e0000724001c00fc700001a900068000189000600001490105003b12900048000109000400000e9000300000a9000280000800000a4100090400002c000000,0x5233290d5892ad1115a4eb44b8780a90df6091291dda2383bef0000288b51164c1114468347f47ea4c10a520c30401109730c35202cc2b625731283699734dbc7e74928f⟩))) (.branch 12480 986529792 (.branch 12448 983216176 (.leaf ⟨12416,979714048,22,0xd5c00340000cdc00320000c5c0f317000c00002f7000b80002d7000a800429702ca00002770009800025700085c0015700045c001000003dc000d700025c000800001dc0006000015c300570001000003700005c33000000,0x2aa330489491ad1281e048000144ca89426089a2539a3fa3f086085290798204880151f1310ad862ad0f85a2cad13d895ad11a5a4fb449077d654f8608ea918c77c0c111⟩) (.leaf ⟨12448,983216176,22,0xc7ff4308fd0bfff42e8fd0afff42a8fd0a7ff427ffd07fff41bffd06a3f419ffd0623f417ffd04fff4128fd047ff4108fd03fff40e8fd037ff40c8fd02fff70a8fd027ff4088fd01fff403ffd00a3f401ffd0023f4000000,0x5a24b447530cb60355a0c580be444321675448aa5a164b098fd6897263a151c6b26f4c892c9d47418a28f4432b44ac781ca28444bdb0445110ac4b7688bad291a2543c04⟩)) (.branch 12512 992784384 (.leaf ⟨12480,986529792,23,0xbc000175c002cb800580000aee00155c0026b8004970008ee00115c001eb8002770004ae000800000fb8001e00003ae00065c000c00001770002ae000400000700000d700018000025c000400000770000c000015c0000b800000000,0x687d25de967456025910f4892d66d4b35190f6c88e6421b4176a0c4e006a82cb801d53f2b0f5ae057322d98da600830052a8d8b8182a441645a98ab6891a634588dad118⟩) (.leaf ⟨12512,992784384,23,0x812001000001f48003e0000780000e80001c48003800006c0000ba4001700002a0000512000a0000134800260000440000824001000001e90003c0000680000c00001600001c0000280000448000800000c000008000004800000000,0xd003d06cf400ea7c798a4b0ecb201131dd98fbe80295066a85958f2a6009a20e986e6201b43f56820d1024c0d2cf264429217e61e9b1089a1d0b3e859edb0fe5a1ecb3f8⟩))))
private def g49 : Dir := (.branch 12672 1118625792 (.branch 12608 1026994176 (.branch 12576 1017856000 (.leaf ⟨12544,997371904,25,0x9c00004d0000264000130000094000049000024400012000008c00003e00001d00000e400007100003800001b0000062000030000016000008400004000001d00000e000006800003200001800000a000004800002200001000000600000040000000000,0x4af32cc7a4447220d59642ca2a4407220a90ba2c93d6498b23e9066485ba42a94111a09dd04ee81f94127a08029af986cf31a298c4b0cc5868d32059903cc562834741e2⟩) (.leaf ⟨12576,1017856000,24,0x8a00008970008770008370008200008170008000007f70007b70007970007770006f70006b70006970006770005f70003f70002f70002b70002a00002970002770001f70000f70000b70000a0000097000077000037000020000017000000000,0x6853acd6966a8c37668582cda5a16696a05990488ae4424b2ee596a48652440d2150616830cc986aed080597facc5565d2c33361c23421d6648b31e61b1342316662d08e⟩)) (.branch 12640 1034727424 (.leaf ⟨12608,1026994176,23,0xe80001c00003700006c0000c80001800002f00005c0000a80000f80001e0000360000680000c00001700002c0000480000800000f48001e0000392000700000c00001690002c0000524000a00001000001c000030000020000000000,0x5304b0c52617d3144617730c06617d316098965034a82db4110534e30d1e61473168537429c0d62be96ad685a25d3d86fcd0b059bb342d12e34b32490d1c8655867ac37c⟩) (.leaf ⟨12640,1034727424,27,0x9fc60013e8c0027718004ea300097c60012b8c0025518003fe300077c6000eb8c001d51800126000023c000041800007f00000fa00001ec00003b800007500000e600001bc00002f800005700000aa000014c00002780000140000026000003c000002000000300000000000,0x396f3c60de2e0f175789c3c4f1e282f0da786d3c369e1bb4073a039d018d49cec287987fb09c184ff3152987b308858478c24798a6cc4e680d740fea09dd0322824f40be⟩))) (.branch 12736 1161486336 (.branch 12704 1151787008 (.leaf ⟨12672,1118625792,25,0xfc00007d80003dc0001ea0000f400007980003bc0001be0000d700006a800034c00019e00007f00002f800015c0000aa000054000029800013c00007e00001f00000b8000054000028000013000007800001c00000a00000400000180000040000000000,0x80fe4073de3e6f1fc80f1c073a031ef19178cabc67203190167709cb8591c2f8e18648c324635230c919870aab85f1c31291e748f2a4755c2d0e19248f8a47b1c2dc91fd⟩) (.leaf ⟨12704,1151787008,24,0x9000008e00008c00008800008600008400008000007e00007c00007400007000006e00006c00006400004400004200283e00203c00203400003200083000002e00002c00002400001400001000000e00000c0000080000060000040000000000,0x7146a4b6525a2e27349761d1f5e48902368100bc849e43901ff80f2c0665c3ba77d73b581da75c44676b5711f249e1250692707108389452546929c710e24ac8e7f6f216⟩)) (.branch 12768 1168302080 (.leaf ⟨12736,1161486336,23,0xc40101800002e00005a0000b0000148020280000400000780000e800f9d000038003a700000d00001900173000005c0000b0000150000280000480000880039000001e0000380000680000c000014000024000040000060000000000,0x421720b3d0614926e493725139248cd22d693c8b46e01342c194155b4a0c5850648f4951a0c752522928869210b080c99a929c32769d2b0e9a6e297497c9d2e5e49ee257⟩) (.leaf ⟨12768,1168302080,24,0xb00000aa0200a800009202009002008a02008800004a00c04800004200c04000c03800003400003200fe3200003000fa3000002a00ee2800ea2800002400201800001400001200be1000ba0c00000a00ae080000060000040000020000000000,0x4915251d5241e94104a02250f923949b3468f9a92ac0000d238692b0b38a00f42cc640e48b1d4571c820d332534911a54a2d0f1604b49b458066423494d20c3d252892a2⟩))))
private def g50 : Dir := (.branch 12928 1230825486 (.branch 12864 1200284416 (.branch 12832 1188618992 (.leaf ⟨12800,1179967488,24,0x8200008002fe7e02fa7802ee7602ea7200206600006200006002be5e02ba5a00005802ae5600005400005200005000004e00004802804600004200004000003e000038028036000020023e1e0200180200160000080200060000020000000000,0x69350b318594e2c7215b299b59a49ed29916638af05a4ce2bb331ba24a3d05069292493e20f89051a82b74937249b92932928f16b720c9d071e821f41f020a35055c9224⟩) (.leaf ⟨12832,1188618992,24,0x9400d091fd109000d08c00d08a00d081fd108001007dfd107c010e7a010a79fd107400fe7400f07200fa71fd106dfdf05c00ce5c00905a00ca5a00c85400be5400905200ba4dfdb041fd903dfd9013ffd011fd100bffd009ffd001fd10000000,0x4e1eb478d495aa4a245a5b483149aed22016458b1de00842c7b22448af660080682d163c11788585c2c2e16379172455306710335419c913702d202527500001a49ca53d⟩)) (.branch 12896 1221912576 (.leaf ⟨12864,1200284416,25,0xa4fe805201402800a013005009602804a81402500a012405009102804801402380a0119fd008c02804401402180a0109fd008402804001401c00a00d005006602803201401800a002a000014000008800003ffa001a00000c00000280000100000000000,0x498624c4d2610e28f716f24d5d2694e2a149b49d431e53f027c811f3c99de4e30257811c4078de3c4f1e578f6c076a03509ace4d5026beda32aa470432a290d9159e85fe⟩) (.leaf ⟨12896,1221912576,24,0x86000083f8008200007ff8007e00007a000078000076000073f8007200006ff8006e00006600006200006000005e00005a000058000056000053f8005200004ff8004e00004600004200003ff8003e0000360000160000060000020000000000,0x333f24b34cd6c76773b4a38dd9280c766481853cc8a05cf0294718438d61279093b9719ba4f90ebf102da798640baa053ef2b6796040a5604dd0209712938a9dc594930c⟩))) (.branch 12992 1245899264 (.branch 12960 1236985856 (.leaf ⟨12928,1230825486,23,0xb3ffe56002c2b005651fff2a0014137ffca5fbf949fff28fefe517ffca000393dfff273ffe4dfdfc9afff93000725bffe477ffc8cfff91800302fefe45800b0afff911fff220004037ffc85fbf909fff20fefe417ffc80fff9000000,0x69d70b4cc585ad3761615195ad27f88402497724fc10810839941fe24ab5271a947f49a334c3da6f62d6200000b17106dcd38916351986525e08429495a24f01a69a2c7f⟩) (.leaf ⟨12960,1236985856,24,0x8002007c02007a020079f8007802007402007202007002006df8006c020069f8006802006002005c020059f8005802005002003200c030000029f8c02800c02000001c00001a00fe19f8001800fa1800001200ee1000ea1000000c0020000000,0x7190b8e252808940449fcb8d49284e7689817cbcca6061302b57962bcb3e055f02838107a6dd5a52ea4e2000034c29a6782d0b00000b3b200f22c8915d720970cccad32b⟩)) (.branch 13024 1251270656 (.leaf ⟨12992,1245899264,23,0xa001013002025004048008088010107d80200040380000680000c800f98001d2c000054005ca000012fb0024000043ec00800000e00001a000e30000057d800a000011f600200000300000500000800000bec001000000fb00000000,0x3c1bb8e6928f8778779abc0c5e0566d36669f30b5b858d0d3df163c19a51293284714a28a50fda7802c993396a4c2cceee77873bcd38ee128b8775181aa3cdce064302cc⟩) (.leaf ⟨13024,1251270656,22,0xf82bebe0af8f00003a0ae0e02bbb60aead0000320ae0c00002e0ae0a82ac280000982ac240000882af200abe782ae9e0ab8700001a0aac602ab960aaa50000120aa0400000e0aa0282a0080a8e182a0040000082a0000000,0x16220b11128045b1c16390ac15280a6b8949fe1ebc9522ab4fe1f75293a87e0a2c5d15ab8ad5d28203e97159f09040f0a867a83c489e09da7e62c9d33a1a52f0cf947832⟩))))
private def g51 : Dir := (.branch 13184 1281814016 (.branch 13120 1265036224 (.branch 13088 1260841888 (.leaf ⟨13056,1255464960,23,0xa41701400002705c04a0b8090171d182e02105c04000007c1700e82e01c05c0360b80641700982b01105602000003c1580682b00c0560160ac0280000482b30905601000001c1580282bc040000060af0080000082bf00057f000000,0x35aca4f78f5a8d43513fd1aa0cd66293813d5db8f49296279b679b52a33953fab4a64d76aa99137023e52525c8f5b0e8c6a4ea4546aa9316a963f20529e8fa9c58c40000⟩) (.leaf ⟨13088,1260841888,22,0xf7d183c0020e001435f460d001431f460c00172e005eb7d182c005ab001629f460a001026004e9801024004a87d1820004077d181c00405000413ffe03fff80e001e37ff80c001a3000607ffe01800384000a07d18000000,0x5267a2dcd5466b51b1f442943c7bfa2c5722438b108588493dd2d860b1e000002ba24a021aea527c07acc1fff95fb8b5842c7822760b0b8585c5afe16378a96127b46b59⟩)) (.branch 13152 1270541056 (.leaf ⟨13120,1265036224,23,0x9ffe8137fd025ffa047ff408bfe810ffd020fa203fff4c7be880effd01bffa035ff4067fee0cffd017ffbe2fff405be880affd013ffb625ff4047fe807ffd00a00001000001be8803000004000006000008000007d10000006000000,0x555ca6bc93586aa344d910f57948983d0e524a2292dc36ad1c71e7a964ac7a005923522722b987ce6c18744ad29269538aaae55a62a6ef556d69c711f1f2937c7a6e599f⟩) (.leaf ⟨13152,1270541056,24,0xa80300a40300a2030ea003009c030099f5009803009403009203009003008c03008003007c03007a03007803007403007203007003006c03006003005c03003000002c00002000001c000019f5001800001400001200001000000c0000000000,0x4a2d34f8c503e69a334fda4b10f2dee3bf4a379e419e6fce33871d0a5065281ce36b4a1f1dfa9e652f2c57967aa091c274a93b54c22cff934b8e17c68c1a673568cea9a2⟩))) (.branch 13248 1294397312 (.branch 13216 1287843328 (.leaf ⟨13184,1281814016,23,0xa80161500002800004e00be980175200002300574400aa83e401000282000003df200780000e00001b0047340080600100c000016f9002c0000500000980001200402000002800004000007001f0c003a1000001800b820000000000,0x1ff716730b52e2c76160e16a5c588c290f49c21ab04d582938d3d3035054504a6a2035611ab09268a7a6b71e1a5284f2eef37169c0b501859d02bb66a010b068d1908492⟩) (.leaf ⟨13216,1287843328,23,0xc3e401800602e00c05a018eb003015006028f900500180980301280602400c0440180700180d00001800002c0000540000a00301200602000003001e0600000a00001200fe2400004003e88007c0c00001401dc2003a820070000000,0x49ef1eb45a806275535419acb526b47a7071dca5268f2f2f36a54c830e556922c3c05ad50fc2cb3c0a4c01fdc16008b3642c7322cd8b0e05870748d161f0ae74d750939b⟩)) (.branch 13280 1298456576 (.leaf ⟨13248,1294397312,22,0xf0010380070d7c20340070c7c2030007cb801fadf080b001eac0078a7c202800609801ba600609001aa1f080800181df08070018140030500001000003800f8e00003000e8c00382000006002e1000a81f08000008000000,0x4590aa8b9695a3d7a524e8f374587e447716188b0c527465aee163d912245730940035c0a4eb0f4ce3fff2c9816ab858ee448916188b0c4b5ee2c6b154ca4f6cd6d06b68⟩) (.leaf ⟨13280,1298456576,23,0xa01e01383c0250780480f008c1e01100002107864000007c1e00e83c01c0780360f306c1e00c83cf1907803000005c1e00a83cb140780260f00441e00583f00907e01000001c1f80283f00407e0060fc0080000083f30107e0000000,0x4db7a6ced55969baa1e772909c7966a44c4568386d5a38e3ca52c3a8f2c0b066a411455f0fb214a2a89d25257aa689555cb46d4db52ac9138123d50523d0f310b1a0a471⟩))))
private def g52 : Dir := (.branch 13440 1359673344 (.branch 13376 1320348672 (.branch 13344 1314581744 (.leaf ⟨13312,1303834368,24,0xa3fd009ffdfc9ffd009df1009bfd0097fdec95fd0093fd008ffd0083fdb083fd007ffdbc7dfd007bfd0077fdac75fd0073fd006ffda063fd005ffd003400003000002400002000001df1001c0000180000160000140000100000040000000000,0x2bbe0f17cae06a35544d98f9a1493c8912523f0fbf800003eed5235a907c7d2aa44843d71aee5470aa3b6544e310b15374aa0859f2a6b1989d6d1834d1cad1c954a2ab79⟩) (.leaf ⟨13344,1314581744,23,0xa7fe2147fc427ff884df31097fe3927cc423ff8843ff1083fe20fffd01fff883bff4c73e620dffc419ff9e31ff105ffe20affc40fff881bff1033fe205ffc409ff8811ff101fffa03ffc405ffee0bffd00ffe200ffc400ff88000000,0x54daa697c77f2a38f1e4328f691352e18c5aa18f1e0e4883c7a51d5a29b07c5aa4c04478a91b98934c4715a6ead3318a78b5301e2995e4477c057835253b8609a3383c72⟩)) (.branch 13408 1332145152 (.leaf ⟨13376,1320348672,24,0xa80000a40000a1f400a000009c00009a00009800009400008800008400008200008000007c00007a00007800007400006800006400003800003400002800002400002200002000001c00001a0000180000140000080000040000020000000000,0x54392a27965f2993862342d15d31b8b3fb6200b11656844b41362302d0d5303ab3d859c62cdd950eac42354c32a73d33a899ed625f2d27932d4b45d54aa2a92d34849a1c⟩) (.leaf ⟨13408,1332145152,25,0xc206005d03002e018016e0c00b606005903002a81801500c00a706005303002901801460c00a2060050030027c18013c0c009a06004c030025c18012c0c009206004103001e81800f00c0076060039030008800004000001a00000c00000080000000000,0x712938a9dc594930c4989a4c21c51ee2de49aba4d29c54293693accbca7e03f901cf7933bc9c603c701ce80c7bc789e3caf1ed80c64059d4dd0c38c61a7b0d914ffec3e7⟩))) (.branch 13504 1372387566 (.branch 13472 1365702656 (.leaf ⟨13440,1359673344,23,0xb40001600002a000052000ea40001400002700004c000094000120000220000420000800000f00001d0000380000600000b0000150000280000480000880001000001e0000380000680000c000010000018000028000040000000000,0x49cda4f01a69a2c0b41f899eb5277a67ec3ba49ddd5c6ec94063b9fbcc8a05cf0294718438d61279093b9719ba4f90ed7902da798640baa053ef2b6796040a5604dd01a3⟩) (.leaf ⟨13472,1365702656,23,0xc801d590000300010540000a000013802fa6005d4800008c015d100002100004000007c0000f00001b0040340000600000b8000160000260080480000500000800000e003e1c00003000e8600000800000c005c10000010000000000,0x15aea0834cccad32b69d70b40457d4d37616029996527f8840249eaa4fc10810839941fe24ded271a94aa49a334c3da6f62ce841a98af8506dcd389160d19d0527d48429⟩)) (.branch 13536 1380645376 (.leaf ⟨13504,1372387566,23,0xf7fe25e8044bbff89760112dc0225a8044b4008967ff12cc022588044b000895e0112b7fe2568044abff895601129c022528044a3ff894601127c02247fff48eff8917ffd22bffa437fc484ff890800100ffe241800302ff89000000,0x81af3ce0e065502d6719b38e81282e94174a05b8da52880778381803ccba061f02bb796abcb82055f028380cca6dd5a52ea4e2518134c29a6782cce41240b25503c2274d⟩) (.leaf ⟨13536,1380645376,23,0x9bfc013002024ff00480080880101080202000403c008073fc00e00201800002c000054007ca000e94000024000044005c800000eff001c000033fc00600000a000012000e20000037f8006000009fe0010000010000010000000000,0x4a5e1a648f300799071d8a525cf17cf36b819140b01a6ccd3e616910afd506ead3df16209a055293284714a28a50fda7802c473464251c0d23878b03c67b8f3d28ea7877⟩))))
private def g53 : Dir := (.branch 13696 1406860032 (.branch 13632 1395850170 (.branch 13600 1390344944 (.leaf ⟨13568,1385888384,23,0x83fb010001c1efec03c007c7400fce001e9afec03400606400dcc001a96fec02c006053fb00a001812001821fd8040006077f600e001e1a003e30007457f600a001612002e20005437f6006001009fd8010004010000010007000000,0x5aa58fe314a7a3f1f16390b0ed2a065b0e16310adb52a086b6d4a541ebe553ceb4fe1fc9293a87f242c7015e82546c7eac2be213749e674d2f079ef3cbc34fcc588a6900⟩) (.leaf ⟨13600,1390344944,23,0xa801914002427005f4c00ba93fa212002c24004845fd10880121000241f004f3c0090700120d7f441a00483000905c0120b00241400481bffd02fffa057f4409ffe80fffd01bffa02fff404fe8807ffdc0fffa017f4401ffe8000000,0x15ff16b1058722a994a5d9ada0d6d094833d67b4ff04ff46a8a359fa505cf57ce3c14a531e6d9e6e0a9725543ad29936eaaaf54e0e0fb5149723d643a31a93a91626aa8c⟩)) (.branch 13664 1400306624 (.leaf ⟨13632,1395850170,23,0x83f88d000019e00033a000670000cd7f119a000934000663f88cc000196001b29fc4650006c97f1192002122004443f88c8001010001f1dfc4638004c6800d0c001815fc4628004c47f1188001307fff60fff8c0fff1810002000000,0x5a62a6ef556d69c711f3d2937c7a6e74135267a2ce154e0b51b1f64a943c7c882c6222b68b0e0587094bd2d6e8b104573a94ed35cca5210f5983fff2bf716a3458762bfe⟩) (.leaf ⟨13664,1400306624,23,0xbffe8177f102dffa057ff40abfe814ffd027ffa043ff407ffe80f7fd01dffa037ff406bfe80cffd018fe202fff4c5bf880affd013ffa025ff4047fee08ffd00fffbe1fff403bf8806ffd00bffb615ff4027fe803ffd0020000000000,0x54fcacff93596e17c68ca268ed68eaaa1a559da6ddd3686aabb4dd90f6b948983d06524a22a55c36ad1ef1e771637479fc58c1522722ad47c00c19a44ca291f9538aaae5⟩))) (.branch 13760 1420885504 (.branch 13728 1415904768 (.leaf ⟨13696,1406860032,24,0x88030084030082030e8003007e03007c03007a03007803007403007203007003006c03006a03006803006003005c03005a03005803005403005203005003004c03004a03004803004003003c03003a03003803003003001000000c0000000000,0x4a1db4e8457e869884a3b1a770f1ca790771dc25170f14ef3738190c0a9dc642e3894a0224fe5c6a494273bd23cca605c502957962bcb3e0525026b80ccaa21dc274a9a8⟩) (.leaf ⟨13728,1415904768,23,0x9401592002ba30055440000840141000001f00503a008070011cd80201a0000320080600000b80201500402800804c0100880201000001e00802c00004800008001f1000001c00743800005000008002e0c000010000010000000000,0x1fe70b118521e7a9535609ebbcf4c6d3f315fe1a88129846ac23d311e9adc79e94b43cbbbce060645029469a634f245912835c15db20db9a7be2c1a345c2527508fc944e⟩)) (.branch 13792 1424948928 (.leaf ⟨13760,1420885504,22,0xf00303a00c0e00003600ccd8030340000c80302e00f0b00002a00f0a00002600fc9003fa400008803ea200f8800001e00e07003b9a00ea600001600e0500001200e03802c0c00002802c0800001802f0400be0802e800000,0x4e3b0fbed49a83d6d3a23293611678aa8c5aa58fe914a4e3f38163a9189458702c384a8196bd8587c2b9d4a839ae3929bc7afb54fc2d4c87fdca51e1ff18b1d858389522⟩) (.leaf ⟨13792,1424948928,23,0xa001e1380302600784a00c09001f91803fa2007d4400f88401810003b1f00773c00ea740180e00381b00603400e0600180b80339600602a00c0500180980301200602000c03c0180700300c00600c000010000017fd0020000000000,0x550fad5307fbea52b1fe40b20458702c384a8f8fffc58dc2a813d911ad80f6d47ac769dc0af90d4b894b935801e758f3c8e39a4a3e1e405e6aea9bb556bad33d377eab4d⟩))))
private def g54 : Dir := (.branch 13952 1454046208 (.branch 13888 1441988352 (.branch 13856 1435696896 (.leaf ⟨13824,1430454240,23,0x97fe9927fc823ff9043ff4083fe40fffc81bfff033ffe063ffc0bfff815fff029ffe04fffc097ff811fff621ffe03fffc0700040d00081800102c00205000709000f10001a1c00303000305000708000a0c000010000010000000000,0x1f93a945512cc6c079853cc1c9533aaa9f4d3726b55562a9b671df122b10781c8acb4545aa8b9356c3bf345700ed28580c2c073cf90ff1859082b733da91ad48f4a879ce⟩) (.leaf ⟨13856,1435696896,23,0xb000015000029000050000090000110000210000400000780000e80001c0000340000640000c0000140000240000440000800000e00001a0000300000580000a0006120000200000300000500000800300c00001000f010000000000,0x544e3108aa181509054dd2a81133889a4e6269ad3113392b467a06950255545cab3e4d7026ab9558e9b131dd6a297478228abc4525b15e56aea3c08529d8f02d14988a43⟩)) (.branch 13920 1448803568 (.leaf ⟨13888,1441988352,23,0xcffa0197f4031fefe61fd00bffa016ff7b2cfe8057fd00abfa014ff7828fe804ffd0093fa611ff6c23fe8043fdbc83fa00fff401dfed639fd006ffa00d7f4019fed031fd005ffa009ff6013fe8023fd8043fa007ff400bfe80000000,0x38fc293bc77de896044b80fd49493488d598771af4a61c7309a69588fe0161063f835234a90807efca44443db4c348d78312d8893e9aaf9470a6b6d98394470e226b6075⟩) (.leaf ⟨13920,1448803568,23,0x9bfe212ffc724ff8847ff1087fe2107fc41fffa03dff1077fe98e7fc41bff8833ff3c63fe20bffc415ff9829ff104ffe207ffc40dffe819ff102ffe204ffc408ff880fffd01ffe2037fc405ffee09ff100ffe200ffc400ff88000000,0x44cf8f04514ca89a762822d3e0780ca5091e0422845141e3ea85261a23e0d79f30cf984a3126956a6b4dd5a66313d16a603bef2b6d2936c77c0a4da524eb138169dc3c05⟩))) (.branch 14016 1466760192 (.branch 13984 1460861952 (.leaf ⟨13952,1454046208,23,0xc00001400002600004a0000900001100002100004000007c0000f00001d0000380000640000c00001700002c0000540000a0000120000220000400000780000e00001a0000300000400000600000a000010000010000010000000000,0x90c980002e0856075a0f15c17ac0daa8bfa848b108ea1813215b0592a76ea174aa274ce5a6795897cb49e4cb2d036568bb40d290f32a69d553c9a3c4d0a2a86d34ba3b32⟩) (.leaf ⟨13984,1460861952,23,0xb00001580002a0000520000a0000128000240000460000880001080002000003c0000740000e00001a0000320000600000a0000120000220000400000700000d00001800002c00005000009000010000010000010000010000000000,0x541dd41e187cf508298fbd821d516b508554712625d3268c4685a2ba635d67f740c09115b100588b2b4225a09b1181686a9827a061acf62452f225159c62cdda810f2239⟩)) (.branch 14048 1481961472 (.leaf ⟨14016,1466760192,24,0xe5f400e1f600ddf400c9f600bdf4007e00006e00006a00006800006600005e00004e00004a00004800004600004200004000003e00003a00003800003600002e00002a00002800002600001e00000e00000a0000080000060000020000000000,0x889ab8ee2224ce389000000000000000000000504ee82775117a89b580aa82a5702fb01229c458719507d98f1b0d3d86c9507b9903cc61ae07b5143b02ed078ae0bd606d⟩) (.leaf ⟨14048,1481961472,24,0x8202fc8000007e00007a02e07600007202e06800b06602b06600006202bc6000005e00005a02ac5a00005800005600005202a05000004e000048008e4602804202804000003e0000360000220200160200160000120200060200020200000000,0x1f9128cd94632588151671aea1a7403fa449110fec94660a2f71fc3cc089462c857f3572449662470282535201ab92245f123388c934f24d1b2a1fb423f1a6b4d4060000⟩))))
private def g55 : Dir := (.branch 14208 1518530560 (.branch 14144 1503981568 (.branch 14112 1498083328 (.leaf ⟨14080,1490744048,23,0xd801e1a7f4433fe8861fd40c001817ff442e006659fd10affa215002f28fe884ffd109bfa213002c24fe8847fd10800120fff441e004839fd106ffa20bff440dffe819fdd02ffba047f7407ffe80ffd1017ffb82fff400ff00000000,0x35c74c2be2506d25f1fd8000007f4ea3ab51b88ff39470286c198539ae4e256b1283354628d4cd66d126389324468955aeb4e65ba02dea87dac91631e8c1ce8da4ea3f85⟩) (.leaf ⟨14112,1498083328,23,0xb00001400cc2801804c033c94000120000220196400000780600c00001601e02a0000500000900001100002003c0400000780000e01e61a0000300000500000900001003f0200000380000601fe0a0000100000100fb010000000000,0x51e88ef8cad1c3bea51fe28f307c7ca36352043104555fcb4495a2bb12b569583beb2aa7291007808a44051f9311d968fa3bfe000029154775c87cc43f40fe414828877e⟩)) (.branch 14176 1513025536 (.leaf ⟨14144,1503981568,24,0x8800008600008200a08000007e00007600807600007200807000006e00006600004600004203003603003203003000002e00002a03002600002203001600001203001000000e00000a000008000006030006000004000002030c020300000000,0x51e1a1c44d6b912af893e9a9b546a86b0c9839448ba2322c35e62162a82d54b8b3d059fa312316766b441620f2acf9689eb438623dad1e47768554452020efbce36ca430⟩) (.leaf ⟨14176,1513025536,23,0x98000120030230000440000800000f80001e00603a0000700198d80001a00003000005c0000b003c1500002800fc4c0000900001000761e0000380000600380b00001400001c00603002c0600000800bc0c000010000000056000000,0x6215aad2d68b2b44f6256ad27c77d6a4631df029199486ac4955a4e8f01548ee3bef4459223407ea4a41844259aece61611283692f8fce961063f7b51f528e947edab0c0⟩))) (.branch 14272 1531375616 (.branch 14240 1524166656 (.leaf ⟨14208,1518530560,23,0xa80001480002800004c000094000120000220000420000800000e00001a0000320000600000b00001500002800004c000090003110000200000380000680000c0018160000280078480000800000c002c14000020000020010000000,0x5488262ad31a2c46d5a24a6195683140a490b3aa24552d098fd4c742a38d32243a0c44328f03912f68885625bad2907808a48d1e04a2509129c3f08520f22004d6873094⟩) (.leaf ⟨14240,1524166656,23,0xd80001a80003100005e0000b80001680002b0000540000a40001400002700004c00009400011800c2100003e0000780000e80001900002200003c0000700000d0000160000280000480000700000c000014000010000010000000000,0xa04d485f987a6c42259f42cf6d87f2b3f84bbd5809d6745221e9125b88ed66d4b35190f6c88e6421a0000c804e007283139014c00ea9f9587ad509598da600ad51b1702f⟩)) (.branch 14304 1538453504 (.leaf ⟨14272,1531375616,23,0xd0000198000320000600000bc0001700002a00005000009c000130000220000340000600000b80001600002800004c0000900001100002000003c0000700000b0000140000240000400000700000c000010000018000020000000000,0x504014d7cc36798d14c6258662c3469902cc81e62b1511aa8a1d068e83c5705ea0d9a9f1ee044c3b298eecc7df0040a833b8122a1653004986e6201ad0413034b3c9⟩) (.leaf ⟨14304,1538453504,24,0xf80000f40000f20000f00000ec0030e80000e40000e20000e00000d80000c800c0c400c0bc00c0b80000ac00f0a80000a40000a20000a000009c00ec980000780000380000280000240000220000200000180000080000040000020000000000,0x4af32cc7a4447220d70f82cb21651522039105485d18960c7387103ac93dc478b24c591f0000242dc3f5390aa482d4000150b3a857000028277413ba87fd44da81f94127⟩))))
private def g56 : Dir := (.branch 14464 1650117120 (.branch 14400 1574236160 (.branch 14368 1565454336 (.leaf ⟨14336,1554837504,24,0xa000009e00009a00009800009600008e00008a00008800008600008200008000007e00007a00007800007600006e00006a00006800006600005e00003e00002e00002a00002800002600001e00000e00000a0000080000060000020000000000,0x59bb25c6966480000000030cf586f8b35a59aa30dd966d296a05990501da4424b2ee596a00002440d2150616830cc986aeb2ff598aacba58666c38459922cc7986c4b331⟩) (.leaf ⟨14368,1565454336,24,0x8400007c00006c00006800006600006400006000005e00005c00005800005600005400004c00004800004600004400003c00002c00002800002600002400002000001e00001c00001800001600001400000c0000080000060000040000000000,0xa07f504eea1ff510da0645049c000000005304b0c5000013144617730c040001316098965438ea1d20000a0b6e404f003aa69c61a3dc08262d0a6e85381a5ab52e9ec37e⟩)) (.branch 14432 1599270912 (.leaf ⟨14400,1574236160,25,0xbb000055800022c00010600008100004000001fc0000f600007300003880001c00000de00006c00003580001a40000ce00006300003080001800000be00005b000025800010c00008200004000001f80000ec00005600000b00000180000040000000000,0x2a0835079a8398000280e74073a840542940001406300002939d850f30ff6138309fc00013152987b308858478c24700004c5366273307ca85354266a1380000⟩) (.leaf ⟨14432,1599270912,26,0xc0f6802ffd000bef6802f7d000bcf6802e3da00b4f6802c3da00a1f600283d80098f600257d80094f600247d80090f600223d80085f600213d80081f600203d8007ef6001e7d80078f6001dbd80070f600187d80060f600163d80006000000800000100000000000,0x348e444d5c79f112679c1b8e81e65cf2e0698534cf1a75c6659420120e6507f8d37b33a0a10a4cf5a67ec71bb38c21c6b0e337796038a9dc594e2de00000000000000000⟩))) (.branch 14528 1671875328 (.branch 14496 1659551744 (.leaf ⟨14464,1650117120,24,0x8c00cc8c00c081f8f08000f07c00fc79f60077f6007400e06ff6006c00e06000b05ff6005c00bc59f60057f6005400ac51f6004ff6004c00a041f88e4000803c008037f6002ff6001c000019f83e17f83a11f82e1000000c000001f80e000000,0x1eb21d18d6a963f8c1f8fa865543245b0e50bd9adb47f25105d1fc92866d43203f5650cba0b64d2f0285034801a64a22b1113769f30b49057ec2c41340aa11c4509c68c8⟩) (.leaf ⟨14496,1659551744,24,0xb00b30b00b00ac0b3cac0b00a40b2c8c0bc08a03c08803c08203c0800bc07c0bcc7203f0700bf06c0bfc6a0000680000640be06000005c0be0500bb04c0b80440b804000003c0b80300b802c0b800c0ac00a02c00802c00202c0000ac0000000,0x1e7715c9c79fc57192b99aab9567a6b6a05b940f9e87a6eb4061f648f911431ea1912d6ea85ecd7323fff2d4696b11429c6b6835451acfd550eb4a65ba02d3807da9104a⟩)) (.branch 14560 1688911872 (.leaf ⟨14528,1671875328,25,0x8001d03f7d401f7ea00f5f58e7a01c03c00e01dbea00ebf50071fa803400c01880600c3f5006001802d00c01600600abf50054018028fd4014006009003001a00000c000005bf0002bf80011fc0004000001bf0000bf80002fc000100000000018000000,0x3560c476a2388284f35101ab0a237911c688c934fa0d170a1db424f9a620d3b9118371dfc45b5e6fce3a154d42a7e566a8b5e55ac02aced6ccab62f5b460f6b87a0c5645⟩) (.leaf ⟨14560,1688911872,23,0xf40001e00003807c0700000d81f01a8000340000600000981d81280302400604200c0801d81000001e07663c0ec06401e0c03bc16077e2a0000500000903b81000001c0ee0201d604000006075e0a0000100000103ab010000000000,0x8903c47a0d4b8a27235804473e23b311a2556bace696ccab3b11f7d800007ada74465a030fe907e70a26d50e496bd943426b8e1ff7000007fc6a1ca50d28ff39436a83f0⟩))))
private def g57 : Dir := (.branch 14720 1738198016 (.branch 14656 1713818624 (.branch 14624 1703333632 (.leaf ⟨14592,1697042336,23,0xa7e0c14000826f8304bf0608fe0c117c1822001043f06083e0c10000b1ef8303bf0606fe0c0d7c181a002831f0606000b8b7c1815f83028004c4be0c08fc181000201bf0602800204000706f8300bf06010001817c1801f830000000,0x616aaaa7d65c0b2fe619caccc477c4000051388f03944e6a26d61852cbf877e6a2791da52144d0a703fc65171213f8d6a511e21fef8ff21459aa2a11fffa8769092c6b60⟩) (.leaf ⟨14624,1703333632,24,0x93fd008ffd8063f1006000005400005000004df1004bf10048000043f10040000033f1003000002df1002bf10027f10025f10024000023f10021f10020000c2000001df1001bf10014003014000010003c0df1000bf10008002c03f100000000,0x519d9ac7184dce22654dd2a811653cb2ca7148aca7da47ec2e8559f2cbe165dcc31c598a8eeb4a584a25a1e089c5d544e4a25c1e041562c7816a258512d8f33d4444a42a⟩)) (.branch 14688 1722597376 (.leaf ⟨14656,1713818624,24,0x84000083f40081f40080000c8000007df4007bf40074003074000070003c6df4006bf40068002c63f4006000005000004400c04400004000cc3400f03000fc2df4002bf4002800ec23f4002000001400b01000bc1000000800ac03f400000000,0x1d9914ae1446e3c112a5c289c144783c062a4e0f02144b2a25b1e28a88294814c4711df79557c77c03c051df7a889144543cfb50ff290387f003f83980f8f4a9435ea39a⟩) (.leaf ⟨14688,1722597376,24,0xea0c00be0c00ba0c00ae0c00aa0c00a80000a60000a20c009e00009a0c008e0c008a0c00820c007e00007a0c006e0c006a0c003e00003a0c002e0c002a0c00280000260000220c001e00001a0c000e00000a0c00080000060000020000000000,0x61b22a0ed87cea8b554712c8ad64b0c468591e2cfed8802c4597115ac81d67b0b38c59bb3097dc434a9db5513aca1d653ce280593d2d1758564aa9e595d2cad585b2b2cf⟩))) (.branch 14784 1766506496 (.branch 14752 1758380768 (.leaf ⟨14720,1738198016,25,0x97fa004afdb823fed611ff4008dfb5e467d0022fe80113f6ac89fa00447d0021fe8010bf6a083fa00407d239ffed00fbf6807cfa003dfd001dfe800dbf60067fb0033fd00197ec00bff6005dfb002dfd00167ec00aff4004dfb0003fd000180000000000,0x510f9ae947ee692061fc52898944643f494933a891d08e06a1c88e20a13cd3226a2988de4471a2324d3c934302876d08fc691a34b5c44d5c771112671c4b073d8718c34f⟩) (.leaf ⟨14752,1758380768,23,0xf00201cff483600686800dccbfa418ff483000665dfd20b7fa41600302afe9053fd209801412ff4824005045fd2087fa40eff4813fff025fde047fbc077f780dfff01bfd202fffd85fff806ff080c001010003817f4801fe90000000,0x35b3c47a07f603fa75166a8a847f9ca2b442a59adc2241b11ed3533a89f8d61f11d488eec4689555cb39a5b32acec47d7091631d1f9d18d680c3f6e1f85289b544aa5af6⟩)) (.branch 14816 1772797952 (.leaf ⟨14784,1766506496,23,0xbc0001700c32d0000580000a00661300cf250000480000880659000001e0180300000580780a8000140000240000440000800f00f00001c03cc340000600000a00001200002007e0380000601fe0a0000100000100fb010000000000,0x51718efc54600a2c01df18efa945c4a2c01e67a89f94846c2d5557f2cb8165fcc33959988efad461c3c04518728b598614b2fe1dff28c70775c85dc43070fe4145c485ca⟩) (.leaf ⟨14816,1772797952,24,0x9000b09000008c00bc8a00008800008400ac8200008000007c00a07800007000807000006c00806800006000004000003c03003003002c03002a00002800002403002000001c03001000000c03000a0000080000040000020000000300000000,0x1f87a48307eaca2cf514f8fced4570856b3528447a0d316a272350ac47062322c26e71182a7d55486b29e596538aa9653ed24a61742ac7565f0b2ee618e2cc54774e534e⟩))))
private def g58 : Dir := (.branch 14976 1822081024 (.branch 14912 1797177392 (.branch 14880 1788526640 (.leaf ⟨14848,1782759424,23,0xac00015000f29000050000098005928000240000440020700000d0030190000300000580000a80001400602800004c000090033110000200000380000680000c00781600002801f8480000800000c00ec14000020000020070000000,0x518f8f0110d9286f51f7528b810bfc6a1c61772abf165e2b2f3619cacc8c77ae53be51870efc14620a2f761952cc787804a3201df5a19cd0d543f64517321950d6e911e8⟩) (.leaf ⟨14880,1788526640,23,0xffffa1efff43cffe877ffd0dfffa15fff427ffe84bffd08fffa0ffff41dffe839ffd06fffa0cfff418ffe82fffd057ffa09fff40fffe81bffd033ffa05fff409ffe811ffd01fffa037ff405ffee09ffd00fffa00fff400ffe8000000,0x59582ca66810121bba022d81d54be6c2e7a84029a814d8096514b4530d4d66609646598cd01954cb6a6f34b47a5a514d0e96a01baa2183c77e686e64325b0ce9664c3bed⟩)) (.branch 14944 1804910592 (.leaf ⟨14912,1797177392,23,0xe7ffa1afff42dffe857ffd0abffa14fff427ffe84dffd097ffa11fff422ffe843ffd077ffa0dfff41affe833ffd05fffa0b7ff415ffe827ffd047ffa06fff40bffe815ffd027ffa03fff406ffe80bffd00fffa017ff401ffe8000000,0x98ca5414ae08f7042b02c581d6e0d9607152fc30b42a1095080531e299452bba96556183acc452c44b2e7a03f30bd98652b2f5597ab0c05660295b65967502468114c4e8⟩) (.leaf ⟨14944,1804910592,25,0x8100004000001fc0000f600007300603880301b40180d600006500783180001840000be00005d00762d800012c000056000023000010800007c000036000013000008800004000001e00000d000006000002c00001200000700000180000040000000000,0x591150196434d217463013203d8a0cb1f562e3ac7c563c3216e1e86c855000000000b80cdc056c099604ab81c5c10ac093604fb829581454a78c2a5a83ab0a1185215076⟩))) (.branch 15040 1843052544 (.branch 15008 1833615360 (.leaf ⟨14976,1822081024,24,0xac0000a000009c00009a00009800009400009200009000008c00008800008400308000007c00007800007000005000004000003c00003a00003800003000002000001c00001a00001800001400001200001000000c0000080000040030000000,0x594130a9985a2b2ac595730b3d6570954c593f501ad896cb26259254868a808ac252615030ae564e4b28d5936b0a7185b2b297594bb0af1654694c0593e501a9896cb23c⟩) (.leaf ⟨15008,1833615360,24,0x8c00008800008000007000006c00006a00006800006400006200006000005c00005800005000004c00004a00004800004000003000002c00002800002400002200002000001c00001800001000000c00000a0000080000040000020000000000,0xa84e503fa827750ffa884e005282459013c00aa938584f3505d6130b09aee02f314a9896640472023605ac80d600714a90c29ca831a95e94b0e951d4ae3b0b51658c95a4⟩)) (.branch 15072 1900987372 (.leaf ⟨15040,1843052544,26,0xd800ec35c03bcd500eb2f402e064000018000005f0000170000054000011000004000000fc00003e00000f000003800000dc00003600000d000003300000c800003000000bc00002e00000b0000024000008000001f000007800001c000005000000400000000000,0x1fd90fe9c7ac4588100000000000000000000000002a0f2000000000000000019011c009a904584380000610530852a08e000060e9b07a983e3314d989c8000000015099⟩) (.leaf ⟨15072,1900987372,25,0xadfe0a55ff0529ff8894bfc14a3fe0a50ff05277f8292bfcd493fe6a47ff35237f8290ffd0485fe0a41ff05207f828fffd007dfe0a26ffc5117fe2887ff1435ff8a19ffc50bffe285bfc1415ffea09fff503fffa81bfc1408000202ff0500ff828000000,0x498bac7058688b1b55890484f24234c53862d1b17e962f4c392588bac42a42403d2790873125d8dbac72062bc31f958bccb0f36303b1a558e02b0f661c92c3e961f03d27⟩))))
private def g59 : Dir := (.branch 15168 1968488448 (.branch 15136 1956298752 (.leaf ⟨15104,1923923968,25,0xf500007980003bc0001ce00c0e5006070803037c0001b200f0d700006a800034401d99e00007f00002f800015c0000aa000054000029800013c00007e00001f00000b8000054000028000013000007800001c00000a00000400000180000040000000000,0x58d2c8502423ac53862d1b17e962f4c39258b9ac58c7a4f210e60a9306298352c1b658acac5f162dcb14e60cc3073d83c0b16e58beac5b58380c1f158be2c5f983a4b181⟩) (.leaf ⟨15136,1956298752,24,0xb80000b40000b20000b00000ac0000a000009c00009a00009800009400009200009000008c00008400308000007c00005000004000003c00003a00003800003000002000001c00001a00001800001400001200001000000c0000040030000000,0x4a1a307ad63ce942258e03072983d2b1dc58eeb079963ce93ee58e230d11636cb1a860cc3073d83c0b1c258ea2c7058380c1f158ee2c77183a4b1e549c92c7058688b1b5⟩)) (.branch 15200 2041233408 (.leaf ⟨15168,1968488448,27,0x82c00010180002010000186000030400005d80000b1000015600002a400005180000a10000116000020c000040800007b0000086000010400001d8000033000006200000bc00001580000290000046000008400000f800001b00000160000024000001800000100000000000,0x606fb039d81d5900cc8066003b2022a31d60d8306818350c17d60ca3066ea07b702cb818d811ee06b7044b02828e4983bcc1cd60ea54162a09ca3d960f8a8ffd481293b1⟩) (.leaf ⟨15200,2041233408,25,0x8000003f00001e00000ec00006000002c00001580000000000,0x5120304a18244c128608930489824ec0d2⟩)))
private def directory : Dir := (.branch 7680 428640384 (.branch 3840 161046528 (.branch 1792 57019340 (.branch 768 22021112 (.branch 256 5838848 g0 (.branch 512 13174368 g1 g2)) (.branch 1280 40441856 (.branch 1024 29229824 g3 g4) (.branch 1536 48699392 g5 g6))) (.branch 2816 103488512 (.branch 2304 82321448 (.branch 2048 70524928 g7 g8) (.branch 2560 92741376 g9 g10)) (.branch 3328 123035648 (.branch 3072 112287768 g11 g12) (.branch 3584 146417664 g13 g14)))) (.branch 5632 256467968 (.branch 4608 197667584 (.branch 4096 175314372 g15 (.branch 4352 186717184 g16 g17)) (.branch 5120 224464896 (.branch 4864 213193024 g18 g19) (.branch 5376 240288256 g20 g21))) (.branch 6656 357138400 (.branch 6144 317227048 (.branch 5888 296368128 g22 g23) (.branch 6400 339492352 g24 g25)) (.branch 7168 385104896 (.branch 6912 371997696 g26 g27) (.branch 7424 412186112 g28 g29))))) (.branch 11520 861356032 (.branch 9472 643259392 (.branch 8448 485060608 (.branch 7936 445347168 g30 (.branch 8192 459681792 g31 g32)) (.branch 8960 582703104 (.branch 8704 512061440 g33 g34) (.branch 9216 621371264 g35 g36))) (.branch 10496 743526400 (.branch 9984 699094784 (.branch 9728 674452992 g37 g38) (.branch 10240 719104752 g39 g40)) (.branch 11008 791367680 (.branch 10752 762621888 g41 g42) (.branch 11264 839599488 g43 g44)))) (.branch 13312 1303834368 (.branch 12288 960933888 (.branch 11776 888585728 g45 (.branch 12032 912867328 g46 g47)) (.branch 12800 1179967488 (.branch 12544 997371904 g48 g49) (.branch 13056 1255464960 g50 g51))) (.branch 14336 1554837504 (.branch 13824 1430454240 (.branch 13568 1385888384 g52 g53) (.branch 14080 1490744048 g54 g55)) (.branch 14848 1782759424 (.branch 14592 1697042336 g56 g57) (.branch 15104 1923923968 g58 g59))))))
private def findCode (c : ℕ) : ℕ :=
  if c=0 then 15208 else
  let p:=directory.byCode c
  p.search c 0 (min 32 (15208-p.start)) 6
def table (i : Fin 15208) : Row :=
  let p:=directory.byIndex i.val
  let l:=i.val%32
  let code:=p.key l
  let info:=(p.info >>> (17*l)) % 131072
  ⟨code,findCode (nextCode code 0),findCode (nextCode code 1),info%4096,info/4096⟩
abbrev certified (i : Fin 15208) : Prop :=
  checkRow table 15 1640600 1000000 1000000 30 i = true
def pageCheck (page : ℕ) : Bool := (List.range 128).all fun j =>
  if h : page * 128 + j < 15208 then
    checkRow table 15 1640600 1000000 1000000 30 ⟨page * 128 + j,h⟩
  else true
set_option maxRecDepth 65536 in
theorem initial_ok : width table 15 0 = WidthState.initial := by rfl
set_option maxRecDepth 65536 in
theorem start_weight : weight table 0 = 622 := by rfl
def groupCheck (g : ℕ) : Bool :=
  (List.range 4).all fun k => if g * 4 + k < 119 then pageCheck (g * 4 + k) else true
end OMA.ShuffleFIFOLower.Table.Width15
namespace OMA.FastLower
open OMA.ShuffleFIFOLower OMA.ShuffleFIFOLower.Table
abbrev Bit2 := Fin 2
def digit (v k : ℕ) : Bit2 := if v.testBit k then 1 else 0
def pushNat (K c pm : ℕ) : ℕ := ((c % 2^K) &&& pm) <<< 1
def pushes (K : ℕ) (M : Finset ℕ) (b : Bit2) : Finset ℕ :=
  (M.filter fun l => l<K ∧ b=alternatingBit l).image (·+1)
def popNat (tail : ℕ) : ℕ → ℕ → ℕ
  | 0,m => m
  | l+1,m => popNat tail l (if m.testBit (l+1)=true ∧ digit tail l=alternatingBit (l+1)
                              then m ||| 2^l else m)
def peak : ℕ → ℕ → ℕ
  | 0,_ => 0
  | l+1,m => if m.testBit l then l else peak l m
def lowSet (n c : ℕ) := (Finset.range n).filter (fun i => c.testBit i)
theorem mem_low {n c i : ℕ} : i∈lowSet n c ↔ i<n ∧ c.testBit i=true := by simp [lowSet]
theorem peak_eq (n c : ℕ) : peak n c = (lowSet n c).sup id := by
  induction n with
  | zero => simp [peak,lowSet]
  | succ n ih =>
    by_cases h : c.testBit n=true
    · have eq : lowSet (n+1) c = insert n (lowSet n c) := by
        ext i
        simp only [mem_low,Finset.mem_insert]
        by_cases e : i=n <;> simp_all <;> omega
      rw [peak,if_pos h,eq,Finset.sup_insert]
      change n=max n ((lowSet n c).sup id)
      symm
      apply max_eq_left
      exact Finset.sup_le fun i hi => (mem_low.mp hi).1.le
    · have eq : lowSet (n+1) c = lowSet n c := by
        ext i
        simp only [mem_low]
        by_cases e : i=n <;> simp_all <;> omega
      simpa only [peak,if_neg h,eq] using ih
theorem push_test {K c pm : ℕ} {b : Bit2}
    (phase : ∀ l<K, pm.testBit l=true ↔ b=alternatingBit l) (r : ℕ) :
    r∈pushes K (lowSet (K+1) c) b ↔ (pushNat K c pm).testBit r=true := by
  simp only [pushes,Finset.mem_image,Finset.mem_filter,mem_low,pushNat]
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ.injEq,exists_eq_right,Nat.testBit_shiftLeft,Nat.succ_sub_one,
      Nat.testBit_and,Nat.testBit_mod_two_pow]
    by_cases h : r<K
    · have h' : r<K+1 := by omega
      simp [h,h',phase r h,and_left_comm,and_assoc]
    · simp [h]
theorem set_bit (m k i : ℕ) : (m ||| 2^k).testBit i = true ↔ i=k ∨ m.testBit i=true := by
  by_cases h : i=k
  · subst i
    simp [Nat.testBit_or,Nat.testBit_two_pow]
  · have h' : k≠i := Ne.symm h
    simp [Nat.testBit_or,Nat.testBit_two_pow,h,h']
theorem pop_correct (w : List Bit2) (tail K : ℕ) (T : Finset ℕ) (m : ℕ)
    (bits : ∀ i, i∈T ↔ m.testBit i=true)
    (bound : ∀ i∈T, i≤w.length)
    (heads : ∀ l, 0<l → l≤w.length → (suffix w l).head?=some (digit tail (l-1))) :
    (∀ i, i∈popMask w K T ↔ (popNat tail K m).testBit i=true) ∧
      ∀ i∈popMask w K T, i≤w.length := by
  induction K generalizing T m with
  | zero => exact ⟨bits,bound⟩
  | succ l ih =>
    have gate : (l+1∈T ∧ (suffix w (l+1)).head?=some (alternatingBit (l+1))) ↔
        (m.testBit (l+1)=true ∧ digit tail l=alternatingBit (l+1)) := by
      by_cases h : l+1∈T
      · have hb := (bits _).mp h
        have head := heads (l+1) (by omega) (bound _ h)
        simpa [h,hb,head]
      · constructor
        · intro z; exact (h z.1).elim
        · intro z; exact (h ((bits _).mpr z.1)).elim
    simp only [popMask,popNat]
    by_cases h : l+1∈T ∧ (suffix w (l+1)).head?=some (alternatingBit (l+1))
    · rw [if_pos h,if_pos (gate.mp h)]
      apply ih
      · intro i
        simpa only [Finset.mem_insert,set_bit,bits]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact Nat.le_trans (by omega) (bound _ h.1)
        · exact bound _ hi
    · rw [if_neg h,if_neg (fun z => h (gate.mpr z))]
      exact ih T m bits bound
end OMA.FastLower
namespace OMA.ShuffleFIFOLower.Table.Packed
open OMA.ShuffleFIFOLower
def packedBits (L x : ℕ) : List Bit :=
  (List.range L).map fun i => if x.testBit (L-1-i) then 1 else 0
@[simp] theorem packedBits_length (L x : ℕ) : (packedBits L x).length = L := by
  simp [packedBits]
private theorem get_packedBits {L x i : ℕ} (hi : i < L) :
    (packedBits L x)[i]? = some (if x.testBit (L-1-i) then 1 else 0) := by
  rw [packedBits,List.getElem?_map,List.getElem?_range hi]
  rfl
theorem packedBits_mod (L x : ℕ) : packedBits L (x % 2^L) = packedBits L x := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L
  · rw [get_packedBits hi,get_packedBits hi,Nat.testBit_mod_two_pow]
    simp [show L-1-i < L by omega]
  · have h := not_lt.mp hi
    rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by simpa using h)]
theorem packedBits_eq_of_mod {L x y : ℕ} (h : x % 2^L = y % 2^L) :
    packedBits L x = packedBits L y := by
  rw [← packedBits_mod L x, ← packedBits_mod L y, h]
theorem unpack_word_eq (K c : ℕ) :
    (unpack K c).word = packedBits (unpack K c).word.length (c >>> (K+1)) := by
  simp [unpack, packedBits, Nat.testBit_shiftRight]
private theorem appended_bit_zero (x : ℕ) (b : Bit) :
    (if (2*x+b.val).testBit 0 then 1 else 0 : Bit) = b := by
  have hb : b.val < 2 := b.isLt
  have h : (2*x+b.val)%2 = b.val := by omega
  rw [Nat.testBit_zero,h]
  fin_cases b <;> decide
theorem packedBits_append (L x : ℕ) (b : Bit) :
    packedBits (L+1) (2*x+b.val) = packedBits L x ++ [b] := by
  have d : (2*x+b.val)/2 = x := by
    have := b.isLt
    omega
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L
  · rw [get_packedBits (by omega),List.getElem?_append_left (by simpa using hi),get_packedBits hi]
    rw [show L+1-1-i = (L-1-i)+1 by omega,Nat.testBit_add_one,d]
  · by_cases eq : i = L
    · subst i
      rw [get_packedBits (by omega),List.getElem?_append_right (by simp)]
      rw [show L+1-1-L=0 by omega, show L-(packedBits L x).length=0 by simp,
        appended_bit_zero]
      rfl
    · have hlarge : L+1 ≤ i := by omega
      rw [List.getElem?_eq_none (by simpa using hlarge),
        List.getElem?_eq_none (by simpa using hlarge)]
theorem suffix_packedBits {L l x : ℕ} (hl : l ≤ L) :
    suffix (packedBits L x) l = packedBits l x := by
  apply List.ext_getElem?
  intro i
  have hlen : (suffix (packedBits L x) l).length = l := by
    simp [suffix]
    omega
  by_cases hi : i < l
  · rw [suffix,List.getElem?_drop,packedBits_length,
      get_packedBits (show L-l+i < L by omega),get_packedBits hi]
    rw [show L-1-(L-l+i)=l-1-i by omega]
  · have h := not_lt.mp hi
    rw [List.getElem?_eq_none (by rwa [hlen]), List.getElem?_eq_none (by simpa using h)]
theorem suffix_unpacked_append (K c : ℕ) (b : Bit) {l : ℕ}
    (hl : l ≤ (unpack K c).word.length+1) :
    suffix ((unpack K c).word++[b]) l = packedBits l (2*(c >>> (K+1))+b.val) := by
  conv_lhs => rw [unpack_word_eq K c, ← packedBits_append]
  exact suffix_packedBits hl
theorem unpacked_append_head_bit (K c : ℕ) (b : Bit) {l : ℕ}
    (hpos : 0 < l) (hl : l ≤ (unpack K c).word.length+1) :
    (suffix ((unpack K c).word++[b]) l).head? =
      some (if (2*(c >>> (K+1))+b.val).testBit (l-1) then 1 else 0 : Bit) := by
  rw [suffix_unpacked_append K c b hl,List.head?_eq_getElem?,get_packedBits hpos]
  simp
theorem suffix_eq_unpack_of_mod {K c d L : ℕ} (b : Bit)
    (hlen : (unpack K d).word.length = L)
    (hl : L ≤ (unpack K c).word.length+1)
    (he : (2*(c >>> (K+1))+b.val) % 2^L = (d >>> (K+1)) % 2^L) :
    suffix ((unpack K c).word++[b]) L = (unpack K d).word := by
  calc
    _ = packedBits L (2*(c >>> (K+1))+b.val) := suffix_unpacked_append K c b hl
    _ = packedBits L (d >>> (K+1)) := packedBits_eq_of_mod he
    _ = _ := by conv_rhs => rw [unpack_word_eq K d,hlen]
end OMA.ShuffleFIFOLower.Table.Packed
namespace OMA.FastLower
open OMA.ShuffleFIFOLower OMA.ShuffleFIFOLower.Table
open OMA.ShuffleFIFOLower.Table.Packed
def pushPhase (b : Bit) : ℕ := if b=0 then 21845 else 10922
private theorem pushPhase_sound (b : Bit) {l : ℕ} (hl : l < 15) :
    (pushPhase b).testBit l = true ↔ b = alternatingBit l := by
  have reduced : ∀ (i : Fin 15) (d : Bit), (pushPhase d).testBit i.val = true ↔
      d = alternatingBit i.val := by decide
  exact reduced ⟨l,hl⟩ b
def rawTransition (c d : ℕ) (b : Bit) : Bool :=
  let tail := 2*(c >>> 16)+b.val
  let L := peak 16 d
  decide (popNat tail 15 (pushNat 15 c (pushPhase b)) = d % 65536) &&
    decide (tail % 2^L = (d >>> 16) % 2^L)
set_option maxHeartbeats 1000000 in
theorem advance_of_rawTransition {c d : ℕ} {b : Bit} (h : rawTransition c d b = true) :
    (unpack 15 c).advance 15 b = unpack 15 d := by
  let tail := 2*(c >>> 16)+b.val
  let w := (unpack 15 c).word++[b]
  let T := pushes 15 (lowSet 16 c) b
  let M := popMask w 15 T
  have checked : popNat tail 15 (pushNat 15 c (pushPhase b)) = d % 65536 ∧
      tail % 2^(peak 16 d) = (d >>> 16) % 2^(peak 16 d) := by
    simpa only [rawTransition,Bool.and_eq_true,decide_eq_true_eq] using h
  have hb (i : ℕ) (hi : i ∈ T) : i ≤ w.length := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hj' : j∈(unpack 15 c).mask := (Finset.mem_filter.mp hj).1
    have hlen := unpack_valid 15 c j hj'
    simpa only [w,List.length_append,List.length_singleton] using Nat.succ_le_succ hlen
  have heads (l : ℕ) (hl : 0 < l) (hu : l ≤ w.length) :
      (suffix w l).head? = some (digit tail (l-1)) := by
    exact unpacked_append_head_bit 15 c b hl (by simpa only [w,List.length_append,List.length_singleton] using hu)
  have hw := pop_correct w tail 15 T (pushNat 15 c (pushPhase b))
    (push_test (fun _ hl => pushPhase_sound b hl)) hb heads
  have hm : M = lowSet 16 d := by
    ext i
    rw [show i∈M ↔ (popNat tail 15 (pushNat 15 c (pushPhase b))).testBit i = true from hw.1 i,
      checked.1,mem_low,show (65536 : ℕ) = 2^16 by decide,Nat.testBit_mod_two_pow]
    simp
  have hlen : (unpack 15 d).word.length = peak 16 d := by
    rw [peak_eq]
    simp [unpack,lowSet]
  have hbound : ∀ i∈M, i ≤ w.length := hw.2
  have hsle : M.sup id ≤ w.length := by
    exact Finset.sup_le (s:=M) (f:=id) hbound
  have hl : peak 16 d ≤ (unpack 15 c).word.length+1 := by
    rw [peak_eq,← hm,← show w.length = (unpack 15 c).word.length+1 by simp [w]]
    exact hsle
  have hs : suffix w (peak 16 d) = (unpack 15 d).word :=
    suffix_eq_unpack_of_mod b hlen hl checked.2
  have dm : lowSet 16 d = (unpack 15 d).mask := rfl
  change (⟨suffix w (M.sup id),M⟩ : WidthState) = unpack 15 d
  rw [hm,← peak_eq,hs,dm]
variable {N : ℕ} (T : Rows N)
def fastTransitionOK (i : Fin N) (b : Bit) : Bool :=
  match target T i b with
  | none => true
  | some j => rawTransition (T i).code (T j).code b
def fastFinal (i : Fin N) : Bool := (T i).code.testBit 0
def fastRow (p q U M : ℕ) (i : Fin N) : Bool :=
  fastTransitionOK T i 0 && fastTransitionOK T i 1 &&
  decide (weight T i≤U) &&
  decide (p*weight T i ≤ q*successorWeight (target T) (weight T) i) &&
  decide (0<weight T i → live T i=true ∧ rank T i≤M) &&
  (!live T i || fastFinal T i || lowerRankOK T i 0 || lowerRankOK T i 1)
private theorem fastTransitionOK_sound {i : Fin N} {b : Bit} (h : fastTransitionOK T i b = true) :
    transitionOK T 15 i b = true := by
  cases ht : target T i b with
  | none => simp [transitionOK,ht]
  | some j =>
    have hr : rawTransition (T i).code (T j).code b = true := by
      simpa only [fastTransitionOK,ht] using h
    have he := advance_of_rawTransition hr
    simp [transitionOK,ht,width,he]
private theorem fastFinal_eq (i : Fin N) : fastFinal T i = final T 15 i := by
  cases h : (T i).code.testBit 0 <;> simp [fastFinal,final,width,unpack,h]
theorem fastRow_sound {p q U M : ℕ} {i : Fin N} (h : fastRow T p q U M i = true) :
    checkRow T 15 p q U M i = true := by
  simp only [fastRow,Bool.and_eq_true,fastFinal_eq] at h
  simp only [checkRow,Bool.and_eq_true]
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,hu⟩,hw⟩,hr⟩,hp⟩ := h
  exact ⟨⟨⟨⟨⟨fastTransitionOK_sound T h0,fastTransitionOK_sound T h1⟩,hu⟩,hw⟩,hr⟩,hp⟩
end OMA.FastLower
namespace OMA.ShuffleFIFOLower.Table.Width15
open OMA.FastLower
def fastPageCheck (page : ℕ) : Bool := (List.range 128).all fun j =>
  if h : page * 128 + j < 15208 then
    fastRow table 1640600 1000000 1000000 30 ⟨page * 128 + j,h⟩
  else true
def fastGroupCheck (g : ℕ) : Bool :=
  (List.range 4).all fun k => if g * 4 + k < 119 then fastPageCheck (g * 4 + k) else true
end OMA.ShuffleFIFOLower.Table.Width15

section
namespace ShuffleBlocks
open OMA.S_oeis_a384728
theorem root_maps {length : ℕ} {word : Fin (2 * length) → Fin 2} {root : Fin length → Fin 2} :
    IsRoot word root ↔ ∃ first second : Fin length ↪o Fin (2 * length),
      (∀ left right, first left ≠ second right) ∧
      (∀ index, word (first index) = root index) ∧ (∀ index, word (second index) = root index) := by
  constructor
  · rintro ⟨front, back, frontCard, backCard, separate, firstFollows, secondFollows⟩
    refine ⟨front.orderEmbOfFin frontCard, back.orderEmbOfFin backCard, ?_, firstFollows, secondFollows⟩
    intro left right equal
    exact Finset.disjoint_left.mp separate (front.orderEmbOfFin_mem frontCard left)
      (equal ▸ back.orderEmbOfFin_mem backCard right)
  · rintro ⟨first, second, separate, firstFollows, secondFollows⟩
    let front := Finset.univ.map first.toEmbedding
    let back := Finset.univ.map second.toEmbedding
    have frontCard : front.card = length := by simp [front]
    have backCard : back.card = length := by simp [back]
    have firstEq : first = front.orderEmbOfFin frontCard := Finset.orderEmbOfFin_unique' frontCard
      (fun index => Finset.mem_map.mpr ⟨index, Finset.mem_univ _, rfl⟩)
    have secondEq : second = back.orderEmbOfFin backCard := Finset.orderEmbOfFin_unique' backCard
      (fun index => Finset.mem_map.mpr ⟨index, Finset.mem_univ _, rfl⟩)
    refine ⟨front, back, frontCard, backCard, Finset.disjoint_left.mpr ?_, firstEq ▸ firstFollows,
      secondEq ▸ secondFollows⟩
    intro point frontMem backMem
    obtain ⟨left, _, leftEq⟩ := Finset.mem_map.mp frontMem
    obtain ⟨right, _, rightEq⟩ := Finset.mem_map.mp backMem
    exact separate left right (leftEq.trans rightEq.symm)
def words {front back : ℕ} (first : Fin (2 * front) → Fin 2) (second : Fin (2 * back) → Fin 2) :
    Fin (2 * (front + back)) → Fin 2 := Fin.append first second ∘ Fin.cast (Nat.mul_add 2 front back)
def positions {front back : ℕ} (first : Fin front ↪o Fin (2 * front)) (second : Fin back ↪o Fin (2 * back)) :
    Fin (front + back) → Fin (2 * (front + back)) := Fin.append
      (fun index => Fin.cast (Nat.mul_add 2 front back).symm ((first index).castAdd (2 * back)))
      (fun index => Fin.cast (Nat.mul_add 2 front back).symm (Fin.natAdd (2 * front) (second index)))
theorem positions_strict {front back : ℕ} (first : Fin front ↪o Fin (2 * front))
    (second : Fin back ↪o Fin (2 * back)) : StrictMono (positions first second) := by
  intro early late order
  induction early using Fin.addCases <;> induction late using Fin.addCases <;>
    simp only [positions, Fin.append_left, Fin.append_right, Fin.lt_def, Fin.val_cast,
      Fin.val_castAdd, Fin.val_natAdd] at *
  · exact first.strictMono order
  · omega
  · omega
  · exact Nat.add_lt_add_left (second.strictMono (Nat.lt_of_add_lt_add_left order)) _
theorem positions_separate {front back : ℕ} {first other : Fin front ↪o Fin (2 * front)}
    {second last : Fin back ↪o Fin (2 * back)} (leftSep : ∀ left right, first left ≠ other right)
    (rightSep : ∀ left right, second left ≠ last right) :
    ∀ left right, positions first second left ≠ positions other last right := by
  intro left right equal
  induction left using Fin.addCases <;> induction right using Fin.addCases <;>
    have values := congrArg Fin.val equal <;> simp [positions] at values <;>
    first | exact leftSep _ _ values | exact rightSep _ _ values | exact leftSep _ _ (Fin.ext values) |
      exact rightSep _ _ (Fin.ext values) | omega
theorem positions_read {front back : ℕ} {first : Fin front ↪o Fin (2 * front)}
    {second : Fin back ↪o Fin (2 * back)} {left right rootLeft rootRight}
    (leftEq : ∀ index, left (first index) = rootLeft index)
    (rightEq : ∀ index, right (second index) = rootRight index) :
    ∀ index, words left right (positions first second index) = Fin.append rootLeft rootRight index := by
  intro index
  induction index using Fin.addCases <;> simp [words, positions, leftEq, rightEq]
theorem append_root {front back : ℕ} {first : Fin (2 * front) → Fin 2} {second : Fin (2 * back) → Fin 2}
    {rootLeft rootRight} (leftRoot : IsRoot first rootLeft) (rightRoot : IsRoot second rootRight) :
    IsRoot (words first second) (Fin.append rootLeft rootRight) := by
  obtain ⟨leftMap, otherLeft, leftSep, leftEq, otherLeftEq⟩ := root_maps.mp leftRoot
  obtain ⟨rightMap, otherRight, rightSep, rightEq, otherRightEq⟩ := root_maps.mp rightRoot
  exact root_maps.mpr ⟨OrderEmbedding.ofStrictMono _ (positions_strict leftMap rightMap),
    OrderEmbedding.ofStrictMono _ (positions_strict otherLeft otherRight), positions_separate leftSep rightSep,
    positions_read leftEq rightEq, positions_read otherLeftEq otherRightEq⟩
theorem count_append {front back : ℕ} (first : Fin (2 * front) → Fin 2) (second : Fin (2 * back) → Fin 2) :
    numRoots first * numRoots second ≤ numRoots (words first second) := by
  unfold numRoots
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn (fun pair => Fin.append pair.1 pair.2)
  · intro pair member
    exact append_root member.1 member.2
  · intro left _ right _ equal
    apply Prod.ext
    · funext index
      simpa only [Fin.append_left] using congrFun equal (Fin.castAdd back index)
    · funext index
      simpa only [Fin.append_right] using congrFun equal (Fin.natAdd front index)
theorem zero_count (length : ℕ) : 1 ≤ numRoots (fun _ : Fin (2 * length) => 0) := by
  let cast := (Fin.castOrderIso (two_mul length).symm).toOrderEmbedding
  let first := (Fin.castAddOrderEmb length).trans cast
  let second := (Fin.natAddOrderEmb length).trans cast
  have root : IsRoot (fun _ : Fin (2 * length) => 0) (fun _ => 0) := by
    refine root_maps.mpr ⟨first, second, ?_, fun _ => rfl, fun _ => rfl⟩
    intro left right equal
    have values := congrArg Fin.val equal
    change left.val = length + right.val at values
    omega
  unfold numRoots
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨_, root⟩
theorem block_bound {block : ℕ} (positive : 0 < block) (witness : Fin (2 * block) → Fin 2) (total : ℕ) :
    ∃ word : Fin (2 * total) → Fin 2, numRoots witness ^ (total / block) ≤ numRoots word := by
  induction total using Nat.strong_induction_on with
  | h total smaller =>
    by_cases short : total < block
    · exact ⟨fun _ => 0, by simpa [Nat.div_eq_of_lt short] using zero_count total⟩
    · obtain ⟨rest, bound⟩ := smaller (total - block) (by omega)
      have size : block + (total - block) = total := by omega
      have quotient : total / block = (total - block) / block + 1 := by
        calc total / block = ((total - block) + block) / block := by congr 1; omega
             _ = _ := Nat.add_div_right _ positive
      have combined : ∃ word : Fin (2 * (block + (total - block))) → Fin 2,
          numRoots witness ^ ((total - block) / block + 1) ≤ numRoots word := by
        refine ⟨words witness rest, ?_⟩
        rw [pow_succ, Nat.mul_comm]
        exact (Nat.mul_le_mul_left (numRoots witness) bound).trans (count_append witness rest)
      rw [size] at combined
      rwa [quotient]
end ShuffleBlocks
namespace ShuffleSeparation
open OMA.S_oeis_a384728
end ShuffleSeparation
namespace ShuffleSeparation
open OMA.S_oeis_a384728
end ShuffleSeparation
end
section
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
abbrev Bit := Fin 2
inductive Merge {α : Type*} : List α → List α → List α → Prop
  | nil : Merge [] [] []
  | left (a : α) {x y w} : Merge x y w → Merge (a::x) y (a::w)
  | right (a : α) {x y w} : Merge x y w → Merge x (a::y) (a::w)
theorem Merge.swap {α : Type*} {x y w : List α} (h : Merge x y w) : Merge y x w := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right a _ ih => exact .left a ih
private theorem filter_merge {α β : Type*} (p : α → Bool) (f : α → β) (l : List α) :
    Merge ((l.filter p).map f) ((l.filter (!p ·)).map f) (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases h : p a
    · simpa [List.filter_cons,h] using Merge.right (f a) ih
    · simpa [List.filter_cons,h] using Merge.left (f a) ih
private theorem positions_eq {N k : ℕ} (S : Finset (Fin N)) (h : S.card=k) :
    (List.finRange N).filter (fun i => decide (i∈S)) = List.ofFn (S.orderEmbOfFin h) := by
  apply List.SortedLT.eq_of_mem_iff
  · exact (List.sortedLT_finRange N).pairwise.filter _ |>.sortedLT
  · exact List.sortedLT_ofFn_iff.mpr (S.orderEmbOfFin h).strictMono
  · intro x
    simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_ofFn]
    change x∈S ↔ x∈Set.range (S.orderEmbOfFin h)
    rw [Finset.range_orderEmbOfFin]
    rfl
theorem root_merge {n : ℕ} {w : Fin (2*n) → Bit} {u : Fin n → Bit} (h : IsRoot w u) :
    Merge (List.ofFn u) (List.ofFn u) (List.ofFn w) := by
  obtain ⟨S,T,hS,hT,hd,hs,ht⟩ := h
  have hall : S∪T=Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hd,hS,hT,Fintype.card_fin]
    omega
  have hcomp (i : Fin (2*n)) : i∈T ↔ i∉S := by
    have hu : i∈S∪T := hall ▸ Finset.mem_univ _
    have hd' : i∈S → i∉T := fun hi => Finset.disjoint_left.mp hd hi
    simp only [Finset.mem_union] at hu
    tauto
  have pred : (fun i : Fin (2*n) => !(decide (i ∈ S))) = fun i => decide (i∈T) := by
    funext i; simp [hcomp]
  have hh := filter_merge (fun i : Fin (2*n) => decide (i∈S)) w (List.finRange _)
  rw [pred,positions_eq S hS,positions_eq T hT] at hh
  simpa [List.map_ofFn,← List.ofFn_eq_map,Function.comp_def,hs,ht] using hh
inductive Run {α : Type*} : List α → List α → List α → List α → Prop
  | stop (q) : Run [] q [] q
  | emit (a : α) {w q x r} : Run w (q++[a]) x r → Run (a::w) q (a::x) r
  | pop (a : α) {w q x r} : Run w q x r → Run (a::w) (a::q) x r
theorem merge_run {α : Type*} (w : List α) :
    ∀ x q, Merge x (q++x) w → Run w q x [] := by
  induction w with
  | nil =>
    intro x q h
    generalize hy : q++x=y at h
    cases h
    simp at hy
    exact hy ▸ Run.stop []
  | cons a w ih =>
    intro x q h
    generalize hy : q++x=y at h
    cases h with
    | left _ h' =>
      apply Run.emit
      apply ih
      simpa [←hy,List.append_assoc] using h'
    | right _ h' =>
      cases q with
      | nil =>
        simp only [List.nil_append] at hy
        subst x
        apply Run.emit
        apply ih
        simpa using h'.swap
      | cons b q =>
        simp only [List.cons_append,List.cons.injEq] at hy
        obtain ⟨rfl,rfl⟩ := hy
        exact Run.pop _ (ih _ _ h')
theorem root_run {n : ℕ} {w : Fin (2*n) → Bit} {u : Fin n → Bit} (h : IsRoot w u) :
    Run (List.ofFn w) [] (List.ofFn u) [] :=
  merge_run _ _ [] (root_merge h)
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
theorem Run.split {α : Type*} (w₁ w₂ : List α) {q x r : List α}
    (h : Run (w₁++w₂) q x r) :
    ∃ x₁ x₂ q', x=x₁++x₂ ∧ Run w₁ q x₁ q' ∧ Run w₂ q' x₂ r := by
  induction w₁ generalizing q x with
  | nil => exact ⟨[],x,q,rfl,.stop _,h⟩
  | cons a w₁ ih =>
    cases h with
    | emit _ hs =>
      obtain ⟨x₁,x₂,q',rfl,h₁,h₂⟩ := ih hs
      exact ⟨a::x₁,x₂,q',rfl,.emit _ h₁,h₂⟩
    | pop _ hs =>
      obtain ⟨x₁,x₂,q',rfl,h₁,h₂⟩ := ih hs
      exact ⟨x₁,x₂,q',rfl,.pop _ h₁,h₂⟩
theorem Run.block {α : Type*} {w q x r : List α} (h : Run w q x r) :
    ∃ y, Merge x y w ∧ q++x=y++r := by
  induction h with
  | stop q => exact ⟨[],.nil,by simp⟩
  | emit a _ ih =>
    obtain ⟨y,hy,eq⟩ := ih
    exact ⟨y,.left _ hy,by simpa [List.append_assoc] using eq⟩
  | pop a _ ih =>
    obtain ⟨y,hy,eq⟩ := ih
    exact ⟨a::y,.right _ hy,by simp [eq]⟩
theorem untouched {α : Type*} {q x y r : List α} (hs : y.length ≤ q.length) :
    q++x=y++r ↔ ∃ z, q=y++z ∧ r=z++x := by
  constructor
  · intro h
    rcases List.append_eq_append_iff.mp h with ⟨z,hy,hx⟩ | ⟨z,hq,hr⟩
    · have hlen := congrArg List.length hy
      simp only [List.length_append] at hlen
      have hz : z.length = 0 := by omega
      obtain rfl := List.length_eq_zero_iff.mp hz
      simp_all
    · exact ⟨z,hq,hr⟩
  · rintro ⟨z,rfl,rfl⟩
    simp [List.append_assoc]
theorem overlap {α : Type*} {q x y r : List α} (hs : q.length ≤ y.length) :
    q++x=y++r ↔ ∃ v, y=q++v ∧ x=v++r := by
  rw [eq_comm]
  exact untouched hs
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
def biparts : List Bit → Finset (List Bit × List Bit)
  | [] => {([],[])}
  | b::w => (biparts w).image (fun p => (b::p.1,p.2)) ∪
      (biparts w).image (fun p => (p.1,b::p.2))
theorem mem_biparts {w x y : List Bit} : (x,y)∈biparts w ↔ Merge x y w := by
  induction w generalizing x y with
  | nil => constructor
           · simp only [biparts,Finset.mem_singleton,Prod.mk.injEq]
             rintro ⟨rfl,rfl⟩; exact .nil
           · intro h; cases h; simp [biparts]
  | cons a w ih =>
    constructor
    · simp only [biparts,Finset.mem_union,Finset.mem_image]
      rintro (⟨⟨u,v⟩,hu,h⟩|⟨⟨u,v⟩,hu,h⟩)
      · cases h; exact .left _ (ih.mp hu)
      · cases h; exact .right _ (ih.mp hu)
    · intro h
      cases h with
      | left _ hy => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,ih.mpr hy,rfl⟩)
      | right _ hy => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ih.mpr hy,rfl⟩)
def options (w q : List Bit) : Finset (List Bit × List Bit) :=
  (biparts w).biUnion fun p =>
    let r := (q++p.1).drop p.2.length
    if q++p.1=p.2++r then {(p.1,r)} else ∅
theorem mem_options {w q x r : List Bit} :
    (x,r)∈options w q ↔ ∃ y, Merge x y w ∧ q++x=y++r := by
  constructor
  · intro hm
    obtain ⟨⟨x',y⟩,hp,hh⟩ := Finset.mem_biUnion.mp hm
    dsimp at hh
    split at hh
    next he =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hh)
      exact ⟨y,mem_biparts.mp hp,he⟩
    next => exact (Finset.notMem_empty _ hh).elim
  · rintro ⟨y,hm,he⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨(x,y),mem_biparts.mpr hm,?_⟩
    simp [he]
def endings : List (List Bit) → List Bit → List Bit → Finset (List Bit)
  | [],q,r => if q=r then {[]} else ∅
  | w::ws,q,r => (options w q).biUnion fun p =>
      (endings ws p.2 r).image (p.1++·)
def pathCount : List (List Bit) → List Bit → List Bit → ℕ
  | [],q,r => if q=r then 1 else 0
  | w::ws,q,r => ∑ p ∈ options w q, pathCount ws p.2 r
theorem mem_endings_of_run {blocks : List (List Bit)} {q x r : List Bit}
    (h : Run blocks.flatten q x r) : x∈endings blocks q r := by
  induction blocks generalizing q x with
  | nil => cases h; simp [endings]
  | cons w ws ih =>
    obtain ⟨x₁,x₂,q',rfl,h₁,h₂⟩ := Run.split w ws.flatten h
    exact Finset.mem_biUnion.mpr ⟨(x₁,q'),mem_options.mpr h₁.block,
      Finset.mem_image.mpr ⟨x₂,ih h₂,rfl⟩⟩
theorem endings_le_count (blocks : List (List Bit)) (q r : List Bit) :
    (endings blocks q r).card ≤ pathCount blocks q r := by
  induction blocks generalizing q with
  | nil => by_cases h : q=r <;> simp [endings,pathCount,h]
  | cons w ws ih =>
    exact (Finset.card_biUnion_le).trans <| Finset.sum_le_sum fun p _ =>
      Finset.card_image_le.trans (ih p.2)
theorem roots_le_count {n : ℕ} (w : Fin (2*n) → Bit) (blocks : List (List Bit))
    (hw : blocks.flatten=List.ofFn w) :
    numRoots w ≤ pathCount blocks [] [] := by
  classical
  have he : Set.ncard {u : Fin n → Bit | IsRoot w u} ≤
      (↑(endings blocks [] []) : Set (List Bit)).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun u => List.ofFn u)
    · intro u hu
      exact mem_endings_of_run (hw ▸ root_run hu)
    · exact List.ofFn_injective.injOn
  rw [Set.ncard_coe_finset] at he
  exact he.trans (endings_le_count blocks [] [])
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
noncomputable def squareMass (f : List Bit → ℝ) (d : ℕ) : ℝ :=
  ∑ v : Fin d → Bit, f (List.ofFn v)^2
noncomputable def step (w : List Bit) (f : List Bit → ℝ) (q : List Bit) : ℝ :=
  ∑ p ∈ options w q, f p.2
def BlockEstimate (w : List Bit) (C : ℝ) : Prop :=
  ∀ (f : List Bit → ℝ) (K : ℝ), 0 ≤ K → (∀ d, squareMass f d ≤ K^2) →
    ∀ d, squareMass (step w f) d ≤ (C*K)^2
theorem repeated_mass (w : List Bit) {C : ℝ} (hC : 0 ≤ C) (h : BlockEstimate w C) (k d : ℕ) :
    squareMass (fun q => (pathCount (List.replicate k w) q [] : ℝ)) d ≤ (C^k)^2 := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero => simp [squareMass,pathCount]
    | succ d => simp [squareMass,pathCount]
  | succ k ih =>
    have hh := h (fun q => (pathCount (List.replicate k w) q [] : ℝ)) (C^k)
      (pow_nonneg hC k) ih d
    have eq : (fun q => (pathCount (List.replicate (k+1) w) q [] : ℝ)) =
        step w (fun q => (pathCount (List.replicate k w) q [] : ℝ)) := by
      funext q; simp [List.replicate_succ,pathCount,step]
    rw [eq,pow_succ' C k]
    exact hh
theorem count_replicate (w : List Bit) {C : ℝ} (hC : 0 ≤ C) (h : BlockEstimate w C) (k : ℕ) :
    (pathCount (List.replicate k w) [] [] : ℝ) ≤ C^k := by
  have hh := repeated_mass w hC h k 0
  simp [squareMass] at hh
  have hpos : 0 ≤ C^k := pow_nonneg hC k
  nlinarith
theorem pre_append_even (m n : ℕ) (hm : Even m) :
    List.ofFn (pre (m+n)) = List.ofFn (pre m) ++ List.ofFn (pre n) := by
  obtain ⟨k,hk⟩ := hm
  apply List.ext_getElem
  · simp; omega
  · intro i hA hB
    by_cases h : i < 2*m
    · rw [List.getElem_append_left (show i < (List.ofFn (pre m)).length by simpa using h)]
      simp only [List.getElem_ofFn,pre]
    · have h' : (List.ofFn (pre m)).length ≤ i := by simp; omega
      rw [List.getElem_append_right h']
      simp only [List.getElem_ofFn,List.length_ofFn,pre]
      have hmod : (i-2*m)/2%2=i/2%2 := by omega
      rw [hmod]
theorem pre_repeat (m : ℕ) (hm : Even m) (k : ℕ) :
    (List.replicate k (List.ofFn (pre m))).flatten = List.ofFn (pre (m*k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,ih, Nat.mul_succ, Nat.add_comm,
      pre_append_even m (m*k) hm]
theorem root_multiple_bound (m : ℕ) (hm : Even m) (C : ℕ)
    (test : BlockEstimate (List.ofFn (pre m)) C) (k : ℕ) : a (m*k) ≤ C^k := by
  have h₁ := roots_le_count (pre (m*k)) _ (pre_repeat m hm k)
  have h₂ := count_replicate _ (Nat.cast_nonneg C) test k
  exact h₁.trans (by exact_mod_cast h₂)
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
private theorem constant_one (b : Bit) : 1 ≤ numRoots (n:=1) (fun _ => b) := by
  let f : Fin 1 ↪o Fin (2*1) := Fin.castAddOrderEmb 1
  let g : Fin 1 ↪o Fin (2*1) := Fin.natAddOrderEmb 1
  have hh : IsRoot (n:=1) (fun _ => b) (fun _ => b) := by
    refine ShuffleBlocks.root_maps.mpr ⟨f,g,?_,fun _ => rfl,fun _ => rfl⟩
    intro i j
    fin_cases i; fin_cases j; decide
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hh⟩
private theorem next_pair (n : ℕ) :
    pre (n+1)=ShuffleBlocks.words (pre n) (fun _ : Fin (2*1) => if n%2=0 then 0 else 1) := by
  funext i
  unfold ShuffleBlocks.words
  change pre (n+1) i = Fin.append (pre n) _ (Fin.cast _ i)
  by_cases h : i.val < 2*n
  · have eq : Fin.cast (Nat.mul_add 2 n 1) i =
        (⟨i.val,h⟩ : Fin (2*n)).castAdd (2*1) := Fin.ext rfl
    rw [eq,Fin.append_left]
    rfl
  · have hi := i.isLt
    have low : 2*n ≤ i.val := by omega
    let j : Fin (2*1) := ⟨i.val-2*n,by omega⟩
    have eq : Fin.cast (Nat.mul_add 2 n 1) i = Fin.natAdd (2*n) j := by
      apply Fin.ext; simp [j]; omega
    rw [eq,Fin.append_right]
    change (if i.val/2%2 = 0 then 0 else 1) = _
    have hi' : i.val/2=n := by omega
    rw [hi']
theorem monotone_a : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  let b : Bit := if n%2=0 then 0 else 1
  have h := ShuffleBlocks.count_append (pre n) (fun _ : Fin (2*1) => b)
  calc
    a n = numRoots (pre n)*1 := by simp [a]
    _ ≤ numRoots (pre n)*numRoots (fun _ : Fin (2*1) => b) :=
      Nat.mul_le_mul_left _ (constant_one b)
    _ ≤ a (n+1) := by simpa [a,next_pair,b] using h
theorem upper_all_14 (test : BlockEstimate (List.ofFn (pre 14)) 1023) :
    ∀ n : ℕ, a n ≤ 1023^((n+13)/14) := by
  intro n
  refine (monotone_a (show n ≤ 14*((n+13)/14) by omega)).trans ?_
  exact root_multiple_bound 14 (by decide) 1023 test _
end OMA.ShuffleUpper
end
section
noncomputable section
namespace OMA.ShuffleSchur
open Finset
variable {R C : Type*} [Fintype R] [Fintype C]
theorem weighted_schur (M : R → C → ℝ) (u : C → ℝ) (L : ℝ)
    (hM : ∀ i j, 0≤M i j) (hu : ∀ j, 0<u j)
    (test : ∀ j, ∑ i, M i j*(∑ k, M i k*u k) ≤ L^2*u j) (x : C → ℝ) :
    ∑ i, (∑ j, M i j*x j)^2 ≤ L^2*∑ j, (x j)^2 := by
  let row := fun i=>∑ j, M i j*u j
  let wt := fun j=>(x j)^2/u j
  have wp (j:C) : 0≤wt j := div_nonneg (sq_nonneg _) (hu j).le
  have rowBound (i:R) : (∑ j,M i j*x j)^2 ≤ row i * ∑ j,M i j*wt j := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    · exact fun j _=>mul_nonneg (hM i j) (hu j).le
    · exact fun j _=>mul_nonneg (hM i j) (wp j)
    · intro j _
      apply le_of_eq
      dsimp [wt]
      field_simp [(hu j).ne']
  calc ∑ i, (∑ j,M i j*x j)^2 ≤ ∑ i, row i * ∑ j,M i j*wt j := Finset.sum_le_sum (fun i _=>rowBound i)
       _ = ∑ j, (∑ i,M i j*row i)*wt j := by
         simp only [Finset.mul_sum,Finset.sum_mul]
         rw [Finset.sum_comm]
         congr 1
         ext j
         apply Finset.sum_congr rfl
         intro i _
         ring
       _ ≤ ∑ j,(L^2*u j)*wt j := Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (test j) (wp j))
       _ = L^2*∑ j,(x j)^2 := by
         rw [Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro j _
         dsimp [wt];field_simp [(hu j).ne']
end OMA.ShuffleSchur
end
end
section
noncomputable section
namespace OMA.ShuffleSchur
open Finset
variable {R C : Type*} [Fintype R] [Fintype C]
theorem transpose_bound (M:R→C→ℝ) (L:ℝ)
    (bound:∀ x:C→ℝ, ∑ r,(∑ c,M r c*x c)^2 ≤ L^2*∑ c,(x c)^2)
    (y:R→ℝ) : ∑ c,(∑ r,M r c*y r)^2 ≤ L^2*∑ r,(y r)^2 := by
  let z:=fun c=>∑ r,M r c*y r
  let az:=fun r=>∑ c,M r c*z c
  let S:=∑ c,(z c)^2
  have eq:S=∑ r,az r*y r := by
    change (∑ c,(z c)^2)=_
    simp only [az,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    calc (z c)^2 = (∑ r,M r c*y r)*z c := by rw [←pow_two]
         _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
  have cs:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ az y
  rw [←eq] at cs
  have prod:=mul_le_mul_of_nonneg_right (bound z) (show 0≤∑ r,(y r)^2 by positivity)
  change S≤_
  by_cases pos:0<S
  · have combined:S^2≤(L^2*S)*(∑ r,(y r)^2):=cs.trans prod
    apply le_of_mul_le_mul_left (a:=S) _ pos
    nlinarith only [combined]
  · have : 0≤L^2*∑ r,(y r)^2 := by positivity
    linarith
theorem sum_of_bounds {E:Type*} [Fintype E] (z:E→C→ℝ) (b:E→ℝ) (bp:∀e,0≤b e)
    (bound:∀e,∑ c,(z e c)^2≤(b e)^2) :
    ∑ c,(∑ e,z e c)^2 ≤ (∑ e,b e)^2 := by
  have pair (e f:E): (∑ c,z e c*z f c)≤b e*b f := by
    have cs:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (z e) (z f)
    have h:=mul_le_mul (bound e) (bound f) (show 0≤∑ c,(z f c)^2 by positivity) (sq_nonneg _)
    have squared: (∑ c,z e c*z f c)^2 ≤ (b e*b f)^2 := by simpa [mul_pow] using cs.trans h
    exact (abs_le_of_sq_le_sq' squared (mul_nonneg (bp e) (bp f))).2
  calc ∑ c,(∑ e,z e c)^2 = ∑ e,∑ f,∑ c,z e c*z f c := by
         simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
         rw [Finset.sum_comm]
         apply Finset.sum_congr rfl
         intro e _
         rw [Finset.sum_comm]
         simp only [mul_comm]
       _ ≤ ∑ e,∑ f,b e*b f := Finset.sum_le_sum (fun e _=>Finset.sum_le_sum (fun f _=>pair e f))
       _ = (∑ e,b e)^2 := by simp only [pow_two,Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]
theorem backward_blocks {E : Type*} [Fintype E] {Rows:E→Type*} [∀e,Fintype (Rows e)]
    (M:∀ e,Rows e→C→ℝ) (L:E→ℝ) (K:ℝ) (hp:∀e,0≤L e) (kp:0≤K)
    (bound:∀ e (x:C→ℝ), ∑ r,(∑ c,M e r c*x c)^2≤(L e)^2*∑ c,(x c)^2)
    (y:∀ e,Rows e→ℝ) (yb:∀ e,∑ r,(y e r)^2≤K^2) :
    ∑ c,(∑ e,∑ r,M e r c*y e r)^2 ≤ (∑ e,L e)^2*K^2 := by
  rw [←mul_pow,Finset.sum_mul]
  apply sum_of_bounds _ _ (fun e=>mul_nonneg (hp e) kp)
  intro e
  rw [mul_pow]
  exact (transpose_bound (M e) (L e) (bound e) (y e)).trans
    (mul_le_mul_of_nonneg_left (yb e) (sq_nonneg _))
end OMA.ShuffleSchur
end
end
section
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
abbrev Word (d : ℕ) := Fin d → Bit
theorem Merge.lengths {α : Type*} {x y w : List α} (h : Merge x y w) :
    x.length+y.length=w.length := by
  induction h with
  | nil => rfl
  | left _ _ ih => simp only [List.length_cons]; omega
  | right _ _ ih => simp only [List.length_cons]; omega
theorem option_lengths {w q x r : List Bit} (h : (x,r)∈options w q) :
    x.length≤w.length ∧ r.length=q.length+2*x.length-w.length := by
  obtain ⟨y,hM,he⟩ := mem_options.mp h
  have hh := congrArg List.length he
  simp only [List.length_append] at hh
  have hl := hM.lengths
  omega
def targetGap (w : List Bit) (d j : ℕ) := d+2*j-w.length
noncomputable def entry (w : List Bit) (d : ℕ) (j : Fin (w.length+1))
    (r : Word (targetGap w d j.val)) (q : Word d) : ℝ :=
  ∑ p ∈ options w (List.ofFn q),
    if p.1.length=j.val ∧ p.2=List.ofFn r then 1 else 0
private theorem sum_word_indicator (f : List Bit → ℝ) (r : List Bit) (e : ℕ) (he : r.length=e) :
    (∑ u : Word e, if r = List.ofFn u then f (List.ofFn u) else 0) = f r := by
  subst e
  classical
  have hh : List.ofFn r.get = r := List.ofFn_get _
  rw [Finset.sum_eq_single r.get]
  · simp [hh]
  · intro b _ hne
    have ne : r ≠ List.ofFn b := fun he => hne (List.ofFn_injective (he.symm.trans hh.symm))
    simp [ne]
  · simp
theorem step_by_gap (w : List Bit) (f : List Bit → ℝ) (d : ℕ) (q : Word d) :
    step w f (List.ofFn q) = ∑ j : Fin (w.length+1),
      ∑ r : Word (targetGap w d j.val), entry w d j r q*f (List.ofFn r) := by
  classical
  unfold step entry
  simp_rw [Finset.sum_mul]
  let one (j : Fin (w.length+1)) (r : Word (targetGap w d j.val))
      (p : List Bit × List Bit) : ℝ :=
    (if p.1.length=j.val ∧ p.2=List.ofFn r then 1 else 0)*f (List.ofFn r)
  change _ = ∑ j, ∑ r, ∑ p ∈ options w (List.ofFn q), one j r p
  have inner (j : Fin (w.length+1)) :
      (∑ r, ∑ p ∈ options w (List.ofFn q), one j r p) =
      ∑ p ∈ options w (List.ofFn q), ∑ r, one j r p := Finset.sum_comm
  simp_rw [inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have hh := option_lengths (show (p.1,p.2) ∈ options w (List.ofFn q) from hp)
  simp only [List.length_ofFn] at hh
  let j : Fin (w.length+1) := ⟨p.1.length,by omega⟩
  rw [Finset.sum_eq_single j]
  · dsimp [one,j]
    simpa only [true_and,ite_mul,one_mul,zero_mul,eq_self] using
      (sum_word_indicator f p.2 (targetGap w d p.1.length) hh.2).symm
  · intro b _ hne
    have h : p.1.length ≠ b.val := fun he => hne (Fin.ext he.symm)
    simp [one,h]
  · simp
theorem block_estimate_of_entries (w : List Bit) (C : ℝ) (hC : 0 ≤ C)
    (L : (d : ℕ) → Fin (w.length+1) → ℝ)
    (hp : ∀ d j, 0 ≤ L d j) (hs : ∀ d, ∑ j, L d j ≤ C)
    (hb : ∀ d j (x : Word d → ℝ),
      ∑ r, (∑ q, entry w d j r q*x q)^2 ≤ (L d j)^2*∑ q, (x q)^2) :
    BlockEstimate w C := by
  intro f K hK hf d
  let y (j : Fin (w.length+1)) (r : Word (targetGap w d j.val)) := f (List.ofFn r)
  have hy (j : Fin (w.length+1)) : ∑ r,(y j r)^2 ≤ K^2 := hf _
  have bound := OMA.ShuffleSchur.backward_blocks
    (Rows:=fun j : Fin (w.length+1) => Word (targetGap w d j.val))
    (entry w d) (L d) K (hp d) hK (hb d) y hy
  unfold squareMass
  simp_rw [step_by_gap]
  refine bound.trans ?_
  have hL : 0 ≤ ∑ j, L d j := Finset.sum_nonneg fun j _ => hp d j
  have ht := hs d
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg K)
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
noncomputable def listEntry (w : List Bit) (j : ℕ) (r q : List Bit) : ℝ :=
  ∑ p ∈ options w q, if p.1.length=j ∧ p.2=r then 1 else 0
def MatrixBound (w : List Bit) (d e j : ℕ) (L : ℝ) : Prop :=
  ∀ (v : Word d → ℝ), ∑ r : Word e,
    (∑ q, listEntry w j (List.ofFn r) (List.ofFn q)*v q)^2 ≤ L^2*∑ q, (v q)^2
noncomputable def pairEntry (w x y : List Bit) : ℝ := if (x,y)∈biparts w then 1 else 0
theorem far_listEntry (w x y z u : List Bit)
    (hlen : x.length+y.length=w.length) (hu : z.length=u.length) :
    listEntry w x.length (u++x) (y++z) =
      if z=u then pairEntry w x y else 0 := by
  classical
  let p₀ := (x,u++x)
  have imp (p : List Bit × List Bit) (hm : p ∈ options w (y++z))
      (hs : p.1.length=x.length ∧ p.2=u++x) :
      p=p₀ ∧ z=u ∧ (x,y)∈biparts w := by
    obtain ⟨v,hv,he⟩ := mem_options.mp hm
    have hvlen := hv.lengths
    rw [hs.2,List.append_assoc] at he
    obtain ⟨hy,hzx⟩ := List.append_inj he (by omega)
    obtain ⟨hz,hx⟩ := List.append_inj hzx hu
    exact ⟨Prod.ext hx hs.2,hz,mem_biparts.mpr (hy ▸ hx ▸ hv)⟩
  unfold listEntry
  by_cases hh : z=u ∧ (x,y)∈biparts w
  · have hm : p₀ ∈ options w (y++z) :=
      mem_options.mpr ⟨y,mem_biparts.mp hh.2,by simp [hh.1,List.append_assoc]⟩
    rw [Finset.sum_eq_single p₀]
    · simp [p₀,hh.1,hh.2,pairEntry]
    · intro p hp hne
      exact if_neg (fun hs => hne (imp p hp hs).1)
    · exact fun hn => False.elim (hn hm)
  · rw [Finset.sum_eq_zero]
    · by_cases he : z=u <;> simp_all [pairEntry]
    · intro p hp
      exact if_neg (fun hs => hh (imp p hp hs).2)
private theorem sum_appended (a b : ℕ) (f : Word (a+b) → ℝ) :
    ∑ t, f t = ∑ x : Word a, ∑ y : Word b, f (Fin.append x y) := by
  rw [← (Fin.appendEquiv (α:=Bit) a b).sum_comp f,Fintype.sum_prod_type]
  rfl
theorem far_matrix_bound (w : List Bit) (i j k : ℕ) (hw : i+j=w.length) (L : ℝ)
    (test : ∀ v : Word i → ℝ, ∑ x : Word j,
      (∑ y, pairEntry w (List.ofFn x) (List.ofFn y)*v y)^2 ≤ L^2*∑ y, (v y)^2) :
    MatrixBound w (i+k) (k+j) j L := by
  intro v
  have row (z : Word k) (x : Word j) :
      (∑ q, listEntry w j (List.ofFn (Fin.append z x)) (List.ofFn q)*v q) =
      ∑ y, pairEntry w (List.ofFn x) (List.ofFn y)*v (Fin.append y z) := by
    rw [sum_appended i k]
    apply Finset.sum_congr rfl
    intro y _
    have ef (u : Word k) :
        listEntry w j (List.ofFn (Fin.append z x)) (List.ofFn (Fin.append y u)) =
        if u=z then pairEntry w (List.ofFn x) (List.ofFn y) else 0 := by
      have hh := far_listEntry w (List.ofFn x) (List.ofFn y) (List.ofFn u) (List.ofFn z)
        (by simp; omega) (by simp)
      simpa only [List.length_ofFn,List.ofFn_fin_append,List.ofFn_inj] using hh
    simp_rw [ef,ite_mul,zero_mul]
    simp
  rw [sum_appended k j]
  simp_rw [row]
  calc
    _ ≤ ∑ z : Word k, L^2*∑ y : Word i, (v (Fin.append y z))^2 :=
      Finset.sum_le_sum fun z _ => test (fun y => v (Fin.append y z))
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_comm,sum_appended i k]
theorem finite_gap_test (w : List Bit) (C : ℝ) (hC : 0 ≤ C)
    (L : Fin (w.length+1) → Fin (w.length+1) → ℝ)
    (hp : ∀ d j, 0 ≤ L d j) (hs : ∀ d, ∑ j, L d j ≤ C)
    (short : ∀ d j, MatrixBound w d.val (targetGap w d.val j.val) j.val (L d j))
    (large : ∀ j (v : Word (w.length-j.val) → ℝ),
      ∑ x : Word j.val, (∑ y, pairEntry w (List.ofFn x) (List.ofFn y)*v y)^2 ≤
        (L ⟨w.length,by omega⟩ j)^2*∑ y, (v y)^2) :
    BlockEstimate w C := by
  let clip (d : ℕ) : Fin (w.length+1) := ⟨min d w.length,by omega⟩
  apply block_estimate_of_entries w C hC (fun d j => L (clip d) j)
    (fun d j => hp (clip d) j) (fun d => hs (clip d))
  intro d j
  change MatrixBound w d (targetGap w d j.val) j.val (L (clip d) j)
  by_cases hd : d≤w.length
  · have he : (clip d).val=d := Nat.min_eq_left hd
    simpa only [he] using short (clip d) j
  · let i := w.length-j.val
    let k := d-i
    have hj := j.isLt
    have hlen : i+j.val=w.length := by dsimp [i]; omega
    have hg : k+j.val=targetGap w d j.val := by dsimp [k,i,targetGap]; omega
    have hin : i+k=d := by dsimp [k,i]; omega
    have hc : clip d=⟨w.length,by omega⟩ := Fin.ext (Nat.min_eq_right (by omega))
    rw [hc]
    simpa only [hin,hg] using far_matrix_bound w i j.val k hlen
      (L ⟨w.length,by omega⟩ j) (large j)
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
theorem near_listEntry (w q r : List Bit) (j o : ℕ)
    (hlen : q.length+o+j=w.length) (hend : o+r.length=j) :
    listEntry w j r q = ∑ v : Word o, pairEntry w (List.ofFn v ++ r) (q ++ List.ofFn v) := by
  classical
  let src := (Finset.univ : Finset (Word o)).filter fun v =>
    (List.ofFn v ++ r, q ++ List.ofFn v) ∈ biparts w
  let dst := (options w q).filter fun p => p.1.length=j ∧ p.2=r
  let ins (v : Word o) : List Bit × List Bit := (List.ofFn v++r,r)
  have he : src.image ins = dst := by
    ext p
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      have hm := mem_biparts.mp (Finset.mem_filter.mp hv).2
      apply Finset.mem_filter.mpr
      exact ⟨mem_options.mpr ⟨_,hm,by simp [List.append_assoc]⟩,by simp [ins,hend]⟩
    · intro h
      obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp h
      obtain ⟨z,hz,hbal⟩ := mem_options.mp hp
      have hl := hz.lengths
      have hplen : p.1.length=j := hp'.1
      have hzlen : z.length=q.length+o := by omega
      obtain ⟨v,hzv,hxv⟩ := (overlap (by omega : q.length≤z.length)).mp hbal
      have hv : v.length=o := by
        have h := congrArg List.length hzv
        simp only [List.length_append] at h; omega
      let u : Word o := fun i => v.get (Fin.cast hv.symm i)
      have hul : List.ofFn u=v := by
        apply List.ext_getElem <;> simp [u,hv]
      apply Finset.mem_image.mpr
      refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · rw [hul,← hzv,← hp'.2,← hxv]
        exact mem_biparts.mpr hz
      · apply Prod.ext
        · dsimp [ins]; rw [hul,← hp'.2,← hxv]
        · exact hp'.2.symm
  have inj : Function.Injective ins := by
    intro a b hab
    apply List.ofFn_injective
    have hh := congrArg Prod.fst hab
    exact List.append_cancel_right (bs:=r) hh
  have hc : dst.card=src.card := by rw [← he,Finset.card_image_of_injective _ inj]
  change (∑ p ∈ options w q, if p.1.length=j ∧ p.2=r then 1 else 0) =
    ∑ v : Word o, if (List.ofFn v++r,q++List.ofFn v) ∈ biparts w then 1 else 0
  simpa only [Finset.sum_boole, nsmul_eq_mul, Nat.cast_ofNat, mul_one, src, dst]
    using (show (dst.card : ℝ)=src.card by exact_mod_cast hc)
theorem impossible_listEntry (w q r : List Bit) (j : ℕ) (h : q.length+2*j<w.length) :
    listEntry w j r q=0 := by
  unfold listEntry
  apply Finset.sum_eq_zero
  intro p hp
  apply if_neg
  rintro ⟨hh,_⟩
  obtain ⟨y,hM,he⟩ := mem_options.mp hp
  have hl := hM.lengths
  have hb := congrArg List.length he
  simp only [List.length_append] at hb
  omega
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
def natPair (w x y : List Bit) : ℕ := if (x,y)∈biparts w then 1 else 0
def IntegerSchur {R C : Type*} [Fintype R] [Fintype C]
    (M : R → C → ℕ) (weight scale : ℕ) : Prop :=
  ∃ u : C → ℕ, (∀ c, 0 < u c) ∧ ∀ c,
    scale^2 * (∑ r, M r c*(∑ b, M r b*u b)) ≤ weight^2*u c
theorem IntegerSchur.bound {R C : Type*} [Fintype R] [Fintype C]
    (M : R → C → ℕ) {weight scale : ℕ} (hs : 0 < scale)
    (test : IntegerSchur M weight scale) (x : C → ℝ) :
    ∑ r, (∑ c,(M r c : ℝ)*x c)^2 ≤ ((weight : ℝ)/scale)^2*∑ c,(x c)^2 := by
  obtain ⟨u,hpos,hb⟩ := test
  apply OMA.ShuffleSchur.weighted_schur (fun r c => (M r c : ℝ)) (fun c => (u c : ℝ))
    ((weight : ℝ)/scale) (fun _ _ => by positivity) (fun c => by exact_mod_cast hpos c)
  intro c
  have hh : (scale : ℝ)^2 * (∑ r, (M r c : ℝ)*(∑ b, (M r b : ℝ)*(u b : ℝ))) ≤
      (weight : ℝ)^2*(u c : ℝ) := by exact_mod_cast hb c
  have hp : (0 : ℝ)<scale := by exact_mod_cast hs
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hp),mul_comm]
  exact hh
def nearNat (w : List Bit) (o : ℕ) (r q : List Bit) : ℕ :=
  ∑ v : Word o, natPair w (List.ofFn v++r) (q++List.ofFn v)
structure BlockCertificate (w : List Bit) (scale cap : ℕ) where
  weight : Fin (w.length+1) → Fin (w.length+1) → ℕ
  row : ∀ d, ∑ j, weight d j ≤ cap*scale
  far : ∀ d j : Fin (w.length+1), w.length-j.val ≤ d.val →
    IntegerSchur (fun (x : Word j.val) (y : Word (w.length-j.val)) =>
      natPair w (List.ofFn x) (List.ofFn y)) (weight d j) scale
  near : ∀ d j : Fin (w.length+1), d.val < w.length-j.val → w.length ≤ d.val+2*j.val →
    IntegerSchur (fun (r : Word (targetGap w d.val j.val)) (q : Word d.val) =>
      nearNat w (w.length-j.val-d.val) (List.ofFn r) (List.ofFn q)) (weight d j) scale
private theorem cast_natPair (w x y : List Bit) : (natPair w x y : ℝ) = pairEntry w x y := by
  unfold natPair pairEntry; split <;> simp
theorem certificate_estimate (w : List Bit) (scale cap : ℕ) (hs : 0 < scale)
    (cert : BlockCertificate w scale cap) : BlockEstimate w cap := by
  let L (d j : Fin (w.length+1)) : ℝ := (cert.weight d j : ℝ)/scale
  have farTest (d j : Fin (w.length+1)) (h : w.length-j.val ≤ d.val)
      (v : Word (w.length-j.val) → ℝ) :
      ∑ x : Word j.val, (∑ y, pairEntry w (List.ofFn x) (List.ofFn y)*v y)^2 ≤
        (L d j)^2*∑ y, (v y)^2 := by
    simpa only [cast_natPair,L] using IntegerSchur.bound _ hs (cert.far d j h) v
  apply finite_gap_test w cap (Nat.cast_nonneg _) L
    (fun d j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro d
    dsimp [L]
    rw [← Finset.sum_div,div_le_iff₀ (show (0:ℝ)<scale by exact_mod_cast hs)]
    exact_mod_cast cert.row d
  · intro d j
    have hj := j.isLt
    by_cases h : w.length-j.val ≤ d.val
    · let i := w.length-j.val
      let k := d.val-i
      have hlen : i+j.val=w.length := by dsimp [i]; omega
      have hg : k+j.val=targetGap w d.val j.val := by dsimp [k,i,targetGap]; omega
      have hin : i+k=d.val := by dsimp [k,i]; omega
      simpa only [hin,hg] using far_matrix_bound w i j.val k hlen (L d j) (farTest d j h)
    · by_cases he : w.length ≤ d.val+2*j.val
      · intro v
        have eq (r : Word (targetGap w d.val j.val)) (q : Word d.val) :
            listEntry w j.val (List.ofFn r) (List.ofFn q) =
            (nearNat w (w.length-j.val-d.val) (List.ofFn r) (List.ofFn q) : ℝ) := by
          have hrl : (List.ofFn r).length = targetGap w d.val j.val := List.length_ofFn
          rw [near_listEntry w (List.ofFn q) (List.ofFn r) j.val (w.length-j.val-d.val)
            (by simp; omega) (by rw [hrl]; unfold targetGap; omega)]
          simp only [nearNat,Nat.cast_sum,cast_natPair]
        simp_rw [eq]
        exact IntegerSchur.bound _ hs (cert.near d j (by omega) he) v
      · intro v
        have eq (r : Word (targetGap w d.val j.val)) (q : Word d.val) :
            listEntry w j.val (List.ofFn r) (List.ofFn q) = 0 :=
          impossible_listEntry _ _ _ _ (by simp; omega)
        simp only [eq,zero_mul,Finset.sum_const_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          zero_pow]
        positivity
  · intro j
    exact farTest _ j (by simp)
end OMA.ShuffleUpper
namespace OMA.ShuffleComplete
open OMA.S_oeis_a384728 OMA.ShuffleUpper OMA.ShuffleFIFOLower
end OMA.ShuffleComplete
end
section
namespace OMA.ShuffleColumns
open OMA.ShuffleUpper
def ambient : List Bit → List Bit
  | [] => []
  | b::bs => b::b::ambient bs
def peel (b : Bit) : List Bit → List (List Bit)
  | [] => []
  | c::cs => if c=b then [cs] else []
@[simp]
theorem mem_peel {z y : List Bit} {b : Bit} : z∈peel b y ↔ y=b::z := by
  cases y with
  | nil => simp [peel]
  | cons c cs => by_cases h:c=b
                 · subst c; simp [peel,eq_comm]
                 · simp [peel,h]
theorem merge_pair {b : Bit} {x y w : List Bit} :
    Merge x y (b::b::w) ↔
      (∃ u, Merge u y w ∧ b::b::u=x) ∨
      (∃ v, y=b::v ∧ ((∃ u, Merge u v w ∧ b::u=x) ∨
                        ∃ z, v=b::z ∧ Merge x z w)) := by
  constructor
  · intro h
    cases h with
    | left _ h =>
      cases h with
      | left _ h => exact Or.inl ⟨_,h,rfl⟩
      | right _ h => exact Or.inr ⟨_,rfl,Or.inl ⟨_,h,rfl⟩⟩
    | right _ h =>
      cases h with
      | left _ h => exact Or.inr ⟨_,rfl,Or.inl ⟨_,h,rfl⟩⟩
      | right _ h => exact Or.inr ⟨_,rfl,Or.inr ⟨_,rfl,h⟩⟩
  · rintro (⟨u,h,rfl⟩|⟨v,rfl,(⟨u,h,rfl⟩|⟨z,rfl,h⟩)⟩)
    · exact .left b (.left b h)
    · exact .right b (.left b h)
    · exact .right b (.right b h)
def columnList : List Bit → List Bit → List (List Bit)
  | [],y => if y=[] then [[]] else []
  | b::bs,y =>
      (columnList bs y).map (fun x=>b::b::x) ++
      (peel b y).flatMap (fun v=>
        (columnList bs v).map (List.cons b) ++ (peel b v).flatMap (columnList bs))
theorem mem_columnList (bs y x : List Bit) : x∈columnList bs y ↔ Merge x y (ambient bs) := by
  induction bs generalizing x y with
  | nil =>
    constructor
    · by_cases h:y=[]
      · subst y; simp [columnList,ambient]; rintro rfl; exact .nil
      · simp [columnList,h]
    · intro h; cases h; simp [columnList]
  | cons b bs ih =>
    rw [ambient,merge_pair]
    simp only [columnList,List.mem_append,List.mem_map,List.mem_flatMap,mem_peel,ih]
def column (bs y : List Bit) : Finset (List Bit) := (columnList bs y).toFinset
@[simp]
theorem mem_column {bs y x : List Bit} : x∈column bs y ↔ Merge x y (ambient bs) := by
  simpa only [column,List.mem_toFinset] using mem_columnList bs y x
def packed (x : List Bit) (initial : ℕ := 1) : ℕ :=
  x.foldl (fun w b=>2*w+b.val) initial
def packedColumns (bs y : List Bit) (initial : ℕ := 1) : List ℕ :=
  match bs with
  | [] => if y=[] then [initial] else []
  | b::rs =>
    let k:=2*initial+b.val
    packedColumns rs y (2*k+b.val) ++
      (peel b y).flatMap (fun v=>
        packedColumns rs v k ++ (peel b v).flatMap (fun z=>packedColumns rs z initial))
theorem packedColumns_eq (bs y : List Bit) (initial : ℕ) :
    packedColumns bs y initial=(columnList bs y).map (fun x=>packed x initial) := by
  induction bs generalizing y initial with
  | nil => by_cases h:y=[] <;> simp [h,packedColumns,columnList,packed]
  | cons b bs ih =>
    simp only [packedColumns,columnList,List.map_append,List.map_map,List.map_flatMap,ih]
    rfl
@[simp]
theorem mem_packedColumns {bs y : List Bit} {initial k : ℕ} :
    k∈packedColumns bs y initial ↔ ∃ x, Merge x y (ambient bs) ∧ packed x initial=k := by
  rw [packedColumns_eq,List.mem_map]
  simp only [mem_columnList]
def reverseDecode (q:ℕ) : List Bit :=
  if h:q≤1 then [] else (⟨q%2,Nat.mod_lt _ (by decide)⟩ : Bit)::reverseDecode (q/2)
termination_by q
theorem reverseDecode_step (a:ℕ) (b:Bit) (ha:0<a):
    reverseDecode (2*a+b.val)=b::reverseDecode a := by
  rw [reverseDecode]
  have hb:=b.isLt
  have large:¬2*a+b.val≤1:=by omega
  rw [dif_neg large]
  congr 1
  · apply Fin.ext; dsimp; omega
  · congr 1; omega
theorem reverseDecode_packed (x:List Bit) (a:ℕ) (ha:0<a) :
    reverseDecode (packed x a)=x.reverse++reverseDecode a := by
  induction x generalizing a with
  | nil => simp [packed]
  | cons b x ih =>
    change reverseDecode (packed x (2*a+b.val))=_
    rw [ih _ (by omega),reverseDecode_step _ _ ha]
    simp
theorem packed_injective : Function.Injective (fun x:List Bit=>packed x 1) := by
  intro x y he
  have h:=congrArg reverseDecode he
  simp only [reverseDecode_packed _ 1 (by decide),List.append_cancel_right_eq] at h
  exact List.reverse_inj.mp h
def fastColumns (bs y:List Bit) (initial:ℕ := 1) : List ℕ :=
  if y.length>2*bs.length then [] else
    match bs with
    | [] => if y=[] then [initial] else []
    | b::rs =>
      let k:=2*initial+b.val
      fastColumns rs y (2*k+b.val) ++
        (peel b y).flatMap (fun v=>
          fastColumns rs v k ++ (peel b v).flatMap (fun z=>fastColumns rs z initial))
theorem merge_right_le {x y w : List Bit} (h:Merge x y w) : y.length≤w.length := by
  induction h with
  | nil => simp
  | left b _ ih => simp; omega
  | right b _ ih => simpa using ih
theorem ambient_length (bs:List Bit) : (ambient bs).length=2*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ambient,ih];omega
theorem fastColumns_eq (bs y : List Bit) (a:ℕ) : fastColumns bs y a=packedColumns bs y a := by
  induction bs generalizing y a with
  | nil => cases y <;> simp [fastColumns,packedColumns]
  | cons b bs ih =>
    rw [fastColumns]
    split_ifs with h
    · symm;apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      obtain ⟨x,hx,_⟩:=mem_packedColumns.mp hk
      exact (not_le_of_gt h) (by simpa only [ambient_length] using merge_right_le hx)
    · simp only [packedColumns,ih]
def codes (bs y:List Bit) : Finset ℕ := (fastColumns bs y 1).toFinset
@[simp]
theorem mem_codes {bs y x:List Bit} :
    packed x 1 ∈ codes bs y ↔ Merge x y (ambient bs) := by
  simp only [codes,List.mem_toFinset,fastColumns_eq,mem_packedColumns]
  constructor
  · rintro ⟨v,hv,eq⟩;exact packed_injective eq ▸ hv
  · exact fun h=>⟨x,h,rfl⟩
end OMA.ShuffleColumns
end
section
namespace OMA.ShuffleSparse
open OMA.ShuffleUpper
def middle (pre : List Bit) (d : ℕ) (x : List Bit) := (x.drop pre.length).take d
theorem natPair_swap (w x y : List Bit) : natPair w x y = natPair w y x := by
  have he : (x,y)∈biparts w ↔ (y,x)∈biparts w :=
    ⟨fun h => mem_biparts.mpr (mem_biparts.mp h).swap,
     fun h => mem_biparts.mpr (mem_biparts.mp h).swap⟩
  unfold natPair
  simp only [he]
end OMA.ShuffleSparse
namespace OMA.ShuffleSparse
open OMA.ShuffleUpper
theorem integerSchur_of_two_vectors {R C : Type*} [Fintype R] [Fintype C]
    (M : R → C → ℕ) (u : C → ℕ) (v : R → ℕ) (weight scale : ℕ)
    (pos : ∀ c, 0<u c)
    (row : ∀ r, ∑ c, M r c*u c ≤ v r)
    (column : ∀ c, scale^2*(∑ r, M r c*v r) ≤ weight^2*u c) :
    IntegerSchur M weight scale := by
  refine ⟨u,pos,fun c => ?_⟩
  apply Nat.le_trans _ (column c)
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (row r)
end OMA.ShuffleSparse
namespace OMA.ShuffleSparse
open OMA.ShuffleUpper OMA.ShuffleColumns
end OMA.ShuffleSparse
end
section
namespace OMA.ShuffleSymmetry
open OMA.ShuffleUpper
theorem integer_transpose {R C : Type*} [Fintype R] [Fintype C]
    (M : R → C → ℕ) {wt scale : ℕ} (h : IntegerSchur M wt scale) :
    IntegerSchur (fun c r => M r c) wt scale := by
  obtain ⟨u,hpos,ht⟩ := h
  let v (r : R) := ∑ c, M r c*u c
  let t (r : R) := max 1 (v r)
  have he (r : R) (c : C) : M r c*t r = M r c*v r := by
    by_cases hr : 1≤v r
    · simp [t,max_eq_right hr]
    · have hsmall : M r c*u c ≤ v r :=
        Finset.single_le_sum (f:=fun c => M r c*u c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      have hzero : M r c = 0 := by
        by_contra hn
        have hprod := Nat.mul_pos (Nat.pos_of_ne_zero hn) (hpos c)
        omega
      simp [hzero]
  refine ⟨t,fun r => lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _),?_⟩
  intro r
  simp_rw [he]
  calc
    scale^2*(∑ c, M r c*(∑ r', M r' c*v r')) =
        ∑ c, M r c*(scale^2*(∑ r', M r' c*v r')) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
    _ ≤ ∑ c, M r c*(wt^2*u c) := Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left _ (ht c)
    _ = wt^2*v r := by
      unfold v; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
    _ ≤ wt^2*t r := Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
theorem integer_reindex {R C R' C' : Type*} [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (M : R → C → ℕ) (re : R'≃R) (ce : C'≃C) {wt scale : ℕ} (h : IntegerSchur M wt scale) :
    IntegerSchur (fun r c => M (re r) (ce c)) wt scale := by
  obtain ⟨u,hu,ht⟩ := h
  refine ⟨u ∘ ce,fun c => hu _,?_⟩
  intro c
  have hc (r : R') : (∑ b, M (re r) (ce b)*(u ∘ ce) b)=∑ b, M (re r) b*u b :=
    ce.sum_comp (fun b => M (re r) b*u b)
  simp_rw [hc]
  rw [re.sum_comp (fun r => M r (ce c)*(∑ b, M r b*u b))]
  exact ht _
def flip (b : Bit) : Bit := 1-b
def revFlip (w : List Bit) := w.reverse.map flip
theorem flip_invol (b : Bit) : flip (flip b)=b := by fin_cases b <;> decide
theorem revFlip_append (x y : List Bit) : revFlip (x++y)=revFlip y++revFlip x := by
  simp [revFlip]
theorem revFlip_invol (w : List Bit) : revFlip (revFlip w)=w := by
  simp [revFlip,List.map_map,Function.comp_def,flip_invol]
private theorem snoc_left {x y w : List Bit} (h : Merge x y w) (b : Bit) :
    Merge (x++[b]) y (w++[b]) := by
  induction h with
  | nil => exact .left b .nil
  | left a _ ih => exact .left a ih
  | right a _ ih => exact .right a ih
private theorem rc_merge {x y w : List Bit} (h : Merge x y w) :
    Merge (revFlip x) (revFlip y) (revFlip w) := by
  induction h with
  | nil => exact .nil
  | left a _ ih => simpa [revFlip,List.map_append] using snoc_left ih (flip a)
  | right a _ ih => simpa [revFlip,List.map_append] using (snoc_left ih.swap (flip a)).swap
theorem pair_revFlip (w x y : List Bit) : natPair (revFlip w) (revFlip x) (revFlip y)=natPair w x y := by
  have eq : (revFlip x,revFlip y)∈biparts (revFlip w) ↔ (x,y)∈biparts w := by
    rw [mem_biparts,mem_biparts]
    exact ⟨fun h => by simpa only [revFlip_invol] using rc_merge h,rc_merge⟩
  simp only [natPair,eq]
def flipWord {d : ℕ} (x : Word d) : Word d :=
  fun i => (revFlip (List.ofFn x)).get (Fin.cast (by simp [revFlip]) i)
theorem ofFn_flipWord {d : ℕ} (x : Word d) : List.ofFn (flipWord x)=revFlip (List.ofFn x) := by
  apply List.ext_getElem <;> simp [flipWord,revFlip] <;> intros <;> rfl
def wordEquiv (d : ℕ) : Word d ≃ Word d where
  toFun := flipWord
  invFun := flipWord
  left_inv x := List.ofFn_injective (by rw [ofFn_flipWord,ofFn_flipWord,revFlip_invol])
  right_inv x := List.ofFn_injective (by rw [ofFn_flipWord,ofFn_flipWord,revFlip_invol])
theorem near_reflect (w r q : List Bit) (o : ℕ) (hw : revFlip w=w) :
    nearNat w o (revFlip q) (revFlip r)=nearNat w o r q := by
  unfold nearNat
  rw [← (wordEquiv o).sum_comp (fun z =>
    natPair w (List.ofFn z++revFlip q) (revFlip r++List.ofFn z))]
  apply Finset.sum_congr rfl
  intro z _
  change natPair w (List.ofFn (flipWord z)++revFlip q) (revFlip r++List.ofFn (flipWord z))=_
  rw [ofFn_flipWord,← revFlip_append,← revFlip_append,← hw,pair_revFlip,hw]
  exact OMA.ShuffleSparse.natPair_swap _ _ _
theorem far_other (w : List Bit) (i j wt scale : ℕ)
    (h : IntegerSchur (fun (x : Word j) (y : Word i) => natPair w (List.ofFn x) (List.ofFn y)) wt scale) :
    IntegerSchur (fun (y : Word i) (x : Word j) => natPair w (List.ofFn y) (List.ofFn x)) wt scale := by
  have hh := integer_transpose _ h
  simpa only [OMA.ShuffleSparse.natPair_swap w (List.ofFn (_ : Word j)) (List.ofFn (_ : Word i))] using hh
theorem near_other (w : List Bit) (hw : revFlip w=w) (d e o wt scale : ℕ)
    (h : IntegerSchur (fun (r : Word e) (q : Word d) => nearNat w o (List.ofFn r) (List.ofFn q)) wt scale) :
    IntegerSchur (fun (q : Word d) (r : Word e) => nearNat w o (List.ofFn q) (List.ofFn r)) wt scale := by
  have hh := integer_reindex _ (wordEquiv d) (wordEquiv e) (integer_transpose _ h)
  change IntegerSchur (fun (q : Word d) (r : Word e) =>
    nearNat w o (List.ofFn (flipWord r)) (List.ofFn (flipWord q))) wt scale at hh
  simpa only [ofFn_flipWord,near_reflect w _ _ o hw] using hh
end OMA.ShuffleSymmetry
end
section
namespace OMA.ShuffleActive
open OMA.ShuffleUpper OMA.ShuffleColumns
def afterBit (b:Bit) : List Bit → Option (List Bit)
  | [] => none
  | c::cs => if c=b then some cs else afterBit b cs
def grow (b:Bit) (f : List Bit→List (List Bit)) (w:List Bit) : List (List Bit) :=
  match afterBit b w with
  | none => []
  | some z => (f z).map (List.cons b)
def words : ℕ → List Bit → List (List Bit)
  | 0,_ => [[]]
  | n+1,w => if n+1>w.length then [] else grow 0 (words n) w ++ grow 1 (words n) w
@[simp]
theorem nil_not_mem_grow {b:Bit} {w:List Bit} {f:List Bit→List (List Bit)} :
    []∉grow b f w := by cases h:afterBit b w <;> simp [grow,h]
end OMA.ShuffleActive
end
section
namespace OMA.ShuffleSparse
end OMA.ShuffleSparse
namespace OMA.ShuffleSparse
open OMA.ShuffleUpper OMA.ShuffleColumns
private theorem packed_linear (x : List Bit) (a : ℕ) :
    packed x a = a*2^x.length + packed x 0 := by
  induction x generalizing a with
  | nil => simp [packed]
  | cons b x ih =>
    change packed x (2*a+b.val) = a*2^(x.length+1) + packed x (2*0+b.val)
    rw [ih (2*a+b.val),ih (2*0+b.val),pow_succ]
    ring
private theorem raw_lt (x : List Bit) : packed x 0 < 2^x.length := by
  induction x with
  | nil => simp [packed]
  | cons b x ih =>
    change packed x (2*0+b.val)<2^(x.length+1)
    rw [packed_linear,pow_succ]
    have hb := b.isLt
    have hc : b.val=0 ∨ b.val=1 := by omega
    rcases hc with h|h <;> simp [h] <;> omega
theorem packed_cut (x y : List Bit) :
    packed (x++y) 1 / 2^y.length = packed x 1 ∧
    packed (x++y) 1 % 2^y.length = packed y 0 := by
  have he : packed (x++y) 1=packed y (packed x 1) := by simp [packed]
  rw [he,packed_linear]
  have hpos : 0<2^y.length := by positivity
  rw [Nat.mul_comm (packed x 1), Nat.mul_add_div hpos, Nat.mul_add_mod]
  simp [Nat.div_eq_of_lt (raw_lt y),Nat.mod_eq_of_lt (raw_lt y)]
theorem packed_marked (x : List Bit) : 2^x.length+packed x 0=packed x 1 := by
  rw [packed_linear x 1,one_mul]
end OMA.ShuffleSparse
namespace OMA.ShuffleSparse
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleActive
end OMA.ShuffleSparse
end
section
namespace OMA.ShuffleJobs
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.S_oeis_a384728
def runs : List Bit := [0,1,0,1,0,1,0,1,0,1,0,1,0,1]
theorem ambient_eq : ambient runs = List.ofFn (pre 14) := by decide
end OMA.ShuffleJobs
end
section
namespace OMA.ShuffleCompactAssembly
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleSymmetry OMA.ShuffleJobs
open OMA.S_oeis_a384728
def weightAt (B : ℕ→ℕ→ℕ) (d j : ℕ) : ℕ :=
  if d+2*j<28 then 0 else
    let l:=28-j
    let g:=min d l
    if j≤14 then B j g else B l (j-(l-g))
def RowBudget (B : ℕ→ℕ→ℕ) (scale cap : ℕ) : Prop :=
  ∀ d : Fin 29, (∑ j : Fin 29, weightAt B d j) ≤ cap*scale
def AllMatrices (w : List Bit) (B : ℕ→ℕ→ℕ) (scale : ℕ) : Prop :=
  ∀ j g : ℕ, j≤14 → 28≤g+2*j → g≤28-j →
    IntegerSchur (fun (r : Word (2*j+g-28)) (q : Word g) =>
      nearNat w (28-j-g) (List.ofFn r) (List.ofFn q)) (B j g) scale
theorem near_empty (w r q : List Bit) : nearNat w 0 r q=natPair w r q := by
  simp [nearNat]
theorem small_far {w : List Bit} {B : ℕ→ℕ→ℕ} {scale : ℕ}
    (h : AllMatrices w B scale) (j : ℕ) (hj : j≤14) :
    IntegerSchur (fun (r : Word j) (q : Word (28-j)) =>
      natPair w (List.ofFn r) (List.ofFn q)) (B j (28-j)) scale := by
  have H := h j (28-j) hj (by omega) (by omega)
  rw [show 2*j+(28-j)-28=j by omega, Nat.sub_self] at H
  simpa only [near_empty] using H
def certificate (B : ℕ→ℕ→ℕ) (scale cap : ℕ)
    (bounds : AllMatrices (ambient runs) B scale) (budget : RowBudget B scale cap) :
    BlockCertificate (ambient runs) scale cap where
  weight d j := weightAt B d.val j.val
  row d := budget d
  far := by
    intro d j hd
    change Fin 29 at d j
    change 28-j.val≤d.val at hd
    have hj : j.val≤28 := by have := j.isLt; omega
    change IntegerSchur (fun (r : Word j.val) (q : Word (28-j.val)) =>
      natPair (ambient runs) (List.ofFn r) (List.ofFn q)) (weightAt B d j) scale
    simp only [weightAt,show ¬d.val+2*j.val<28 by omega,if_false,min_eq_right hd,
      Nat.sub_self,Nat.sub_zero]
    split
    next h => exact small_far bounds _ h
    next h =>
      have H:=small_far bounds (28-j.val) (by omega)
      rw [show 28-(28-j.val)=j.val by omega] at H
      exact far_other _ _ _ _ _ H
  near := by
    intro d j hd hv
    change Fin 29 at d j
    change d.val<28-j.val at hd
    change 28≤d.val+2*j.val at hv
    have hj : j.val≤28 := by have := j.isLt; omega
    change IntegerSchur (fun (r : Word (d.val+2*j.val-28)) (q : Word d.val) =>
      nearNat (ambient runs) (28-j.val-d.val) (List.ofFn r) (List.ofFn q)) (weightAt B d j) scale
    simp only [weightAt,show ¬d.val+2*j.val<28 by omega,if_false,min_eq_left (le_of_lt hd)]
    split
    next h =>
      rw [Nat.add_comm d.val (2*j.val)]
      exact bounds _ _ h hv (by omega)
    next h =>
      let l:=28-j.val
      let g:=d.val+2*j.val-28
      have hl : l≤14 := by dsimp [l];omega
      have h₁ : 28≤g+2*l := by dsimp [g,l];omega
      have h₂ : g≤28-l := by dsimp [g,l];omega
      have H := bounds l g hl h₁ h₂
      have eq : 2*l+g-28=d.val := by dsimp [l,g];omega
      have eo : 28-l-g = 28-j.val-d.val := by dsimp [l,g];omega
      rw [eq,eo] at H
      have dual : revFlip (ambient runs)=ambient runs := by decide
      have ez : j.val-(28-j.val-d.val) = g := by dsimp [g];omega
      rw [ez]
      exact near_other _ dual _ _ _ _ _ H
def preCertificate (B : ℕ→ℕ→ℕ) (scale cap : ℕ)
    (bounds : AllMatrices (ambient runs) B scale) (budget : RowBudget B scale cap) :
    BlockCertificate (List.ofFn (pre 14)) scale cap := ambient_eq ▸ certificate B scale cap bounds budget
end OMA.ShuffleCompactAssembly
end
section
namespace OMA.ShuffleUpper
theorem sumWeightClass {ι : Type*} [Fintype ι] (k : ℕ) (p f : ι→ℕ)
    (hz : ∀ i, p i≠k → f i=0) :
    ∑ i, f i = ∑ i : {i // p i=k}, f i.val := by
  classical
  let s := Finset.univ.filter (fun i=>p i=k)
  calc
    _ = ∑ i ∈ s, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      exact hz i (by simpa [s] using h)
    _ = _ := Finset.sum_subtype s (by intro i;simp [s]) f
theorem integerSchur_weight_classes {R C : Type*} [Fintype R] [Fintype C]
    (M : R→C→ℕ) (wr : R→ℕ) (wc : C→ℕ) (total wt scale : ℕ)
    (support : ∀ r c, wr r+wc c ≠ total → M r c = 0)
    (parts : ∀ k≤total, IntegerSchur
      (fun (r : {r // wr r=total-k}) (c : {c // wc c=k}) => M r c) wt scale) :
    IntegerSchur M wt scale := by
  classical
  let F (k : ℕ) (hk : k≤total) := (parts k hk).choose
  let u (c : C) := if h : wc c≤total then F (wc c) h ⟨c,rfl⟩ else 1
  have U (k : ℕ) (hk : k≤total) (c : {c // wc c=k}) : u c = F k hk c := by
    obtain ⟨c,rfl⟩:=c
    simp [u,hk]
  refine ⟨u,?_,?_⟩
  · intro c
    by_cases h : wc c≤total
    · exact (U _ h ⟨c,rfl⟩).symm ▸ (parts _ h).choose_spec.1 ⟨c,rfl⟩
    · simp [u,h]
  intro c
  by_cases hk : wc c≤total
  · let k:=wc c
    let row (r : R) := ∑ b, M r b*u b
    have H (r : {r // wr r=total-k}) :
        row r = ∑ b : {b // wc b=k}, M r b*F k hk b := by
      unfold row
      rw [sumWeightClass k wc (fun b=>M r b*u b)]
      · apply Finset.sum_congr rfl
        intro b _
        rw [U k hk b]
      · intro b hb
        have hr:=r.property
        rw [support r b (by dsimp [k] at *;omega),Nat.zero_mul]
    change scale^2 * (∑ r, M r c * row r) ≤ wt^2*u c
    rw [sumWeightClass (total-k) wr (fun r=>M r c*row r)]
    · simp_rw [H]
      rw [U k hk ⟨c,rfl⟩]
      exact (parts k hk).choose_spec.2 ⟨c,rfl⟩
    · intro r hr
      rw [support r c (by dsimp [k] at *;omega),Nat.zero_mul]
  · have Z (r : R) := support r c (by omega)
    simp [Z]
end OMA.ShuffleUpper
end
section
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
theorem Merge.countParts {x y w : List Bit} (h : Merge x y w) (b : Bit) :
    x.count b + y.count b = w.count b := by
  induction h with
  | nil => simp
  | left a _ ih => by_cases h : a=b <;> simp [List.count_cons,h] at * <;> omega
  | right a _ ih => by_cases h : a=b <;> simp [List.count_cons,h] at * <;> omega
theorem natPair_weight_support (w x y : List Bit) (b : Bit)
    (ne : x.count b + y.count b ≠ w.count b) : natPair w x y = 0 := by
  have h : (x,y)∉biparts w := fun hg=> ne ((mem_biparts.mp hg).countParts b)
  simp [natPair,h]
theorem sum_injected_le {R S : Type*} [Fintype R] [Fintype S] (e : R↪S) (f : S→ℕ) :
    (∑ r, f (e r)) ≤ ∑ s, f s := by
  classical
  calc
    _ = ∑ s ∈ Finset.univ.map e, f s := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
theorem integerSchur_submatrix {R C S T : Type*} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
    (M : R→C→ℕ) (A : S→T→ℕ) (re : R↪S) (ce : C↪T) (wt scale : ℕ)
    (hle : ∀ r c, M r c ≤ A (re r) (ce c)) (h : IntegerSchur A wt scale) :
    IntegerSchur M wt scale := by
  obtain ⟨u,hu,hA⟩:=h
  refine ⟨fun c=>u (ce c),fun c=>hu _,?_⟩
  have row (r : R) : (∑ b, M r b*u (ce b)) ≤ ∑ y, A (re r) y*u y := by
    calc
      _ ≤ ∑ b, A (re r) (ce b)*u (ce b) :=
        Finset.sum_le_sum fun b _=>Nat.mul_le_mul_right _ (hle _ _)
      _ ≤ _ := sum_injected_le ce (fun y=> A (re r) y*u y)
  intro c
  apply le_trans _ (hA (ce c))
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ r, A (re r) (ce c)*(∑ y, A (re r) y*u y) :=
      Finset.sum_le_sum fun r _=>Nat.mul_le_mul (hle _ _) (row _)
    _ ≤ _ := sum_injected_le re (fun s=> A s (ce c)*(∑ y, A s y*u y))
end OMA.ShuffleUpper
end
section
namespace OMA.ShuffleUpper
open OMA.ShuffleSymmetry
def ones {d : ℕ} (x : Word d) : ℕ := (List.ofFn x).count (1:Bit)
theorem revFlip_ones (xs : List Bit) :
    (revFlip xs).count (1:Bit) + xs.count (1:Bit) = xs.length := by
  induction xs with
  | nil => simp [revFlip]
  | cons a xs ih =>
    have eq : revFlip (a::xs) = revFlip xs ++ [flip a] := by simp [revFlip]
    rw [eq,List.count_append]
    have f₀ : ShuffleSymmetry.flip (0:Bit)=1 := by decide
    have f₁ : ShuffleSymmetry.flip (1:Bit)=0 := by decide
    fin_cases a <;> simp [f₀,f₁,List.count_cons] at * <;> omega
theorem ones_flip {d : ℕ} (x : Word d) : ones (flipWord x) + ones x = d := by
  simp only [ones,ofFn_flipWord,revFlip_ones,List.length_ofFn]
def weightClassEquiv (d a b : ℕ) (hab : a+b=d) :
    {x : Word d // ones x=a} ≃ {x : Word d // ones x=b} where
  toFun x := ⟨flipWord x.val,by have := ones_flip x.val;have := x.property;omega⟩
  invFun x := ⟨flipWord x.val,by have := ones_flip x.val;have := x.property;omega⟩
  left_inv x := Subtype.ext ((wordEquiv d).left_inv x.val)
  right_inv x := Subtype.ext ((wordEquiv d).right_inv x.val)
theorem integerSchur_complement {a b k k' l l' wt scale : ℕ}
    (M : Word a → Word b → ℕ) (hkl : k+k'=a) (hll : l+l'=b)
    (inv : ∀ r c, M (flipWord r) (flipWord c)=M r c)
    (H : IntegerSchur (fun (r : {x : Word a // ones x=k}) (c : {x : Word b // ones x=l}) =>
      M r.val c.val) wt scale) :
    IntegerSchur (fun (r : {x : Word a // ones x=k'}) (c : {x : Word b // ones x=l'}) =>
      M r.val c.val) wt scale := by
  have hh:=integer_reindex _ (weightClassEquiv a k k' hkl).symm
    (weightClassEquiv b l l' hll).symm H
  change IntegerSchur (fun (r : {x : Word a // ones x=k'}) (c : {x : Word b // ones x=l'}) =>
    M (flipWord r.val) (flipWord c.val)) wt scale at hh
  simpa only [inv] using hh
def FarWeightBlock (w : List Bit) (j k wt scale : ℕ) : Prop :=
  IntegerSchur (fun (r : {x : Word (28-j) // ones x=14-k})
    (c : {x : Word j // ones x=k}) => natPair w (List.ofFn c.val) (List.ofFn r.val)) wt scale
theorem far_weight_complement (w : List Bit) (dual : revFlip w=w) (j k wt scale : ℕ)
    (hj : j≤14) (hk : k≤j) (H : FarWeightBlock w j k wt scale) :
    FarWeightBlock w j (j-k) wt scale := by
  apply integerSchur_complement (fun (r : Word (28-j)) (c : Word j) =>
    natPair w (List.ofFn c) (List.ofFn r)) (by omega) (by omega) _ H
  intro r c
  simp only [ofFn_flipWord]
  simpa only [dual] using pair_revFlip w (List.ofFn c) (List.ofFn r)
theorem far_of_half_weights (w : List Bit) (dual : revFlip w=w) (hw : w.count (1:Bit)=14)
    (j wt scale : ℕ) (hj : j≤14) (H : ∀ k≤j/2, FarWeightBlock w j k wt scale) :
    IntegerSchur (fun (c : Word j) (r : Word (28-j)) => natPair w (List.ofFn c) (List.ofFn r)) wt scale := by
  apply integer_transpose (fun (r : Word (28-j)) (c : Word j) => natPair w (List.ofFn c) (List.ofFn r))
  apply integerSchur_weight_classes _ ones ones 14
  · intro r c he
    apply natPair_weight_support _ _ _ (1:Bit)
    dsimp [ones] at he
    omega
  · intro k hk
    by_cases small : k≤j/2
    · exact H _ small
    by_cases fit : k≤j
    · have h:= far_weight_complement w dual j (j-k) wt scale hj (by omega) (H _ (by omega))
      rwa [show j-(j-k)=k by omega] at h
    · refine ⟨fun _=>1,fun _=>Nat.zero_lt_one,?_⟩
      intro c
      have hh := List.count_le_length (a:=(1:Bit)) (l:=List.ofFn c.val)
      have := c.property
      simp only [ones,List.length_ofFn] at *
      omega
end OMA.ShuffleUpper
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleSymmetry
theorem merge_empty_left {x y w : List Bit} (h : Merge x y w) : x=[] → y=w := by
  induction h with
  | nil => simp
  | left b h ih => simp
  | right b h ih =>
    intro h0
    exact congrArg (List.cons b) (ih h0)
set_option maxRecDepth 8192 in
theorem far_zero (w : List Bit) (scale : ℕ) : FarWeightBlock w 0 0 scale scale := by
  let R:={x : Word 28 // ones x=14}
  let C:={x : Word 0 // ones x=0}
  let c₀ : C := ⟨fun i=>Fin.elim0 i,by simp [ones]⟩
  have uniq (c : C) : c=c₀ := Subtype.ext (funext (fun i=>Fin.elim0 i))
  have sumC (f : C→ℕ) : ∑ c,f c=f c₀ := by
    apply Finset.sum_eq_single c₀
    · intro a _ h;exact (h (uniq a)).elim
    · simp
  have atMost (r : R) : natPair w [] (List.ofFn r.val) ≤ if List.ofFn r.val=w then 1 else 0 := by
    by_cases h : ([],List.ofFn r.val)∈biparts w
    · have he := merge_empty_left (mem_biparts.mp h) rfl
      rw [natPair,if_pos h,if_pos he]
    · rw [natPair,if_neg h]
      exact Nat.zero_le _
  have support : ∑ r : R, (if List.ofFn r.val=w then 1 else 0 : ℕ) ≤ 1 := by
    by_cases ex : ∃ r : R,List.ofFn r.val=w
    · obtain ⟨r,hr⟩:=ex
      rw [Finset.sum_eq_single r]
      · rw [if_pos hr]
      · intro t _ hne
        have h : List.ofFn t.val ≠ w := fun ht => hne (Subtype.ext (List.ofFn_injective (ht.trans hr.symm)))
        rw [if_neg h]
      · intro h; exact False.elim (h (Finset.mem_univ r))
    · have h (r : R) : List.ofFn r.val ≠ w := fun hr=>ex ⟨r,hr⟩
      have hh := Finset.sum_eq_zero (s:=Finset.univ) (f:=fun r : R=>if List.ofFn r.val=w then 1 else (0:ℕ))
        (fun r _ => if_neg (h r))
      rw [hh]
      decide
  have sq (z : List Bit) : natPair w [] z * natPair w [] z = natPair w [] z := by
    unfold natPair
    split <;> decide
  change IntegerSchur (fun (r:R) (c:C) => natPair w (List.ofFn c.val) (List.ofFn r.val)) scale scale
  refine ⟨fun _=>1,fun _=>Nat.zero_lt_one,?_⟩
  intro c
  simp only [List.ofFn_zero,Nat.mul_one,sumC,sq]
  exact Nat.mul_le_mul_left _ ((Finset.sum_le_sum (fun r _=>atMost r)).trans support) |>.trans_eq (Nat.mul_one _)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
def cell (b : Bit) (stride k r : ℕ) (a c d : ℕ) : ℕ :=
  ((if 2≤k then a <<< (3*b.val*2^(k-2)*2^stride) else 0) |||
   (if 1≤k ∧ 1≤r then c <<< (b.val*2^(k-1)*2^stride+b.val*2^(r-1)) else 0)) |||
   (if 2≤r then d <<< (3*b.val*2^(r-2)) else 0)
def table : List Bit → ℕ → ℕ → Array ℕ
  | [],J,_ => Array.ofFn (fun (i : Fin (J+1)) => if i.val=0 then 1 else 0)
  | b::bs,J,L =>
    let prev:=table bs J L
    Array.ofFn (fun (i : Fin (J+1)) =>
      let k:=i.val
      let t:=2*bs.length+2
      let r:=t-k
      if t<k || L<r then 0 else
        cell b L k r (prev.getD (k-2) 0) (prev.getD (k-1) 0) (prev.getD k 0))
def bits (bs : List Bit) (j l : ℕ) : ℕ := (table bs j l).getD j 0
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def repeatWord (a w : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 =>
    let b:=repeatWord a w k
    b ||| (b <<< (w*2^k))
def popStep (logSize h v : ℕ) :=
  let width:=2^h
  let mask:=repeatWord (2^width-1) (2*width) (logSize-(h+1))
  (v &&& mask) + ((v >>> width) &&& mask)
def popRows (logSize : ℕ) (v : ℕ) : ℕ → ℕ
  | 0 => v
  | h+1 => popStep logSize h (popRows logSize v h)
def weightedBits (m : ℕ) (plane : ℕ) (j l : ℕ) :=
  m &&& repeatWord plane (2^l) j
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
def hit (p e i : ℕ) (b : Bit) : Bool := i<e || (p >>> (i-e))%2=b.val
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def weightedRows (v j l : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => popRows (j+l) (weightedBits v p j l) l + 2*weightedRows v j l ps
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def lowMask (width : ℕ) := (1 <<< width)-1
def packStep (dim old new h v : ℕ) : ℕ :=
  let n := 2^h
  let mask := repeatWord (lowMask (new*n)) (2*old*n) (dim-(h+1))
  (v &&& mask) ||| ((v >>> ((old-new)*n)) &&& (mask <<< (new*n)))
def packDown (dim old new v : ℕ) : ℕ → ℕ
  | 0 => v
  | h+1 => packStep dim old new h (packDown dim old new v h)
def spreadStep (dim old new h v : ℕ) : ℕ :=
  let n := 2^h
  let mask := repeatWord (lowMask (old*n)) (2*new*n) (dim-(h+1))
  (v &&& mask) ||| (((v >>> (old*n)) &&& mask) <<< (new*n))
def packUp (dim old new : ℕ) : ℕ → ℕ → ℕ
  | 0,v => v
  | h+1,v => packUp dim old new h (spreadStep dim old new h v)
def repack (dim old new v : ℕ) : ℕ :=
  if new=old then v else if new<old then
    if dim=0 then v &&& lowMask new else packDown dim old new v dim
  else packUp dim old new dim v
def compactProduct (m e l width : ℕ) (ps : List ℕ) : ℕ :=
  if width≤2^l then repack e (2^l) width (weightedRows m e l ps) else
    ps.foldr (fun p a => repack e (2^l) width (popRows (e+l) (weightedBits m p e l) l) + 2*a) 0
def weightPlanes (dim width num v : ℕ) : List ℕ :=
  (List.range num).map fun k => repack dim width 1 (v >>> k)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def projectBit (N k : ℕ) (b : Bool) (x : ℕ) : ℕ :=
  repack (N-(k+1)) (2*2^k) (2^k) (if b then x >>> (2^k) else x)
def addPairs : List (ℕ × ℕ) → ℕ → List ℕ
  | [],carry => if carry=0 then [] else [carry]
  | (p,q)::ps,carry =>
    let t := p ^^^ q
    (t ^^^ carry) :: addPairs ps ((p &&& q) ||| (t &&& carry))
def addLayers (p q : List ℕ) (carry : ℕ) := addPairs (p.zip q) carry
def traceOuter (e d : ℕ) : ℕ → List ℕ → List ℕ
  | 0,ps => ps
  | o+1,ps =>
    let N := e+d+2*(o+1)
    let side := fun b v => projectBit (N-1) o b (projectBit N (N-1) b v)
    traceOuter e d o (addLayers (ps.map (side false)) (ps.map (side true)) 0)
def transposePlace (dim k : ℕ) : ℕ :=
  repeatWord (lowMask (2^k) <<< (2^k)) (2^(k+1)) (dim-(k+1))
def swapIndexBits (N a b x : ℕ) : ℕ :=
  if a=b then x else
    let i := min a b
    let k := max a b
    let d := 2^k-2^i
    let mask := transposePlace N i &&& (lowMask (2^N) ^^^ transposePlace N k)
    let t := ((x >>> d) ^^^ x) &&& mask
    (x ^^^ t) ^^^ (t <<< d)
def reverseIndexBlock (N start len : ℕ) (x : ℕ) : ℕ :=
  (List.range (len/2)).foldl (fun u i => swapIndexBits N (start+i) (start+len-1-i) u) x
def transposeBits (e d x : ℕ) : ℕ :=
  let n := e+d
  reverseIndexBlock n 0 n (reverseIndexBlock n d e (reverseIndexBlock n 0 d x))
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem repeatWord_bit (a w k q i : ℕ) (ha : a<2^w) (hi : i<w) :
    (repeatWord a w k).testBit (q*w+i) = if q<2^k then a.testBit i else false := by
  induction k generalizing q with
  | zero =>
    simp only [repeatWord,pow_zero]
    by_cases h : q=0
    · simp [h]
    · have hq : 1≤q := by omega
      have m := Nat.mul_le_mul_right w hq
      simp only [one_mul] at m
      have hb := Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le ha (Nat.pow_le_pow_right (n:=2) (by decide) (show w≤q*w+i by omega)))
      simp only [show ¬ q<1 by omega,if_false,hb]
  | succ k ih =>
    simp only [repeatWord,Nat.testBit_or,Nat.testBit_shiftLeft,ih]
    by_cases h : q<2^k
    · have m := Nat.mul_le_mul_right w (show q+1≤2^k by omega)
      rw [Nat.add_mul,one_mul] at m
      have dist : ¬ q*w+i ≥ w*2^k := by rw [Nat.mul_comm w];omega
      have hl : q<2^(k+1) := by rw [pow_succ];omega
      simp [h,dist,hl]
    · have ge : 2^k≤q := by omega
      have md := Nat.mul_le_mul_right w ge
      have dist : q*w+i ≥ w*2^k := by rw [Nat.mul_comm w];omega
      have rem : q*w+i-w*2^k=(q-2^k)*w+i := by rw [Nat.sub_mul,Nat.mul_comm w];omega
      rw [rem,ih]
      have cond : q-2^k<2^k ↔ q<2^(k+1) := by rw [pow_succ];omega
      simp [h,dist,cond]
def wideDigit (w x q : ℕ) := (x >>> (q*w)) % 2^w
private theorem subone_bound (w : ℕ) (hw : 0<w) : 2^w-1<2^(2*w) := by
  have pos : 0<2^w := by positivity
  have mono := Nat.pow_le_pow_right (n:=2) (by decide) (show w≤2*w by omega)
  omega
theorem masked_digit (w k q x : ℕ) (hw : 0<w) (hq : q<2^k) :
    wideDigit (2*w) (x &&& repeatWord (2^w-1) (2*w) k) q =
      (x >>> (q*(2*w)))%2^w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [wideDigit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and]
  by_cases hi : i<2*w
  · rw [repeatWord_bit _ _ _ _ _ (subone_bound w hw) hi,if_pos hq,Nat.testBit_two_pow_sub_one]
    by_cases h : i<w <;> simp [hi,h]
  · have hh : ¬i<w := by omega
    simp [hi,hh]
private theorem prefix_small (x m : ℕ) (h : x.testBit m=false) :
    x%2^(m+1)<2^m := by
  have eq : x%2^(m+1)=x%2^m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases hl : i < m
    · simp [hl,show i < m+1 by omega]
    · by_cases he : i=m
      · simp [he,h]
      · simp [hl,show ¬i < m+1 by omega]
  rw [eq]
  exact Nat.mod_lt _ (by positivity)
private theorem clipped_prefix (w k q x : ℕ) (hw : 0<w) :
    (x &&& repeatWord (2^w-1) (2*w) k)%2^((q+1)*(2*w)) < 2^(q*(2*w)+(2*w-1)) := by
  have hm : 2*w-1<2*w := by omega
  have high := repeatWord_bit (2^w-1) (2*w) k q (2*w-1) (subone_bound w hw) hm
  have hbit : (x &&& repeatWord (2^w-1) (2*w) k).testBit (q*(2*w)+(2*w-1))=false := by
    rw [Nat.testBit_and,high,Nat.testBit_two_pow_sub_one]
    simp [show ¬2*w-1<w by omega]
  have len : (q+1)*(2*w)=(q*(2*w)+(2*w-1))+1 := by rw [Nat.add_mul,one_mul];omega
  rw [len]
  exact prefix_small _ _ hbit
private theorem no_block_carry (w k q x y : ℕ) (hw : 0<w) :
    let mask := repeatWord (2^w-1) (2*w) k
    (x &&& mask)%2^(q*(2*w))+(y &&& mask)%2^(q*(2*w)) < 2^(q*(2*w)) := by
  cases q with
  | zero => simp [Nat.mod_one]
  | succ q =>
    dsimp only
    have ax := clipped_prefix w k q x hw
    have ay := clipped_prefix w k q y hw
    have len : (q+1)*(2*w)=(q*(2*w)+(2*w-1))+1 := by rw [Nat.add_mul,one_mul];omega
    have eq : 2^((q+1)*(2*w))=2^(q*(2*w)+(2*w-1))*2 := by rw [len,pow_succ]
    omega
theorem popStep_digit (N h v q : ℕ) (hq : q<2^(N-(h+1))) :
    wideDigit (2^(h+1)) (popStep N h v) q =
      wideDigit (2^h) v (2*q)+wideDigit (2^h) v (2*q+1) := by
  let w := 2^h
  let k := N-(h+1)
  let mask := repeatWord (2^w-1) (2*w) k
  let u := v &&& mask
  let t := (v >>> w) &&& mask
  have hw : 0<w := by dsimp [w];positivity
  have width : 2^(h+1)=2*w := by rw [pow_succ];exact Nat.mul_comm _ _
  have hx : wideDigit (2*w) u q=(v >>> (q*(2*w)))%2^w := masked_digit _ _ _ _ hw hq
  have hy : wideDigit (2*w) t q=((v>>>w) >>> (q*(2*w)))%2^w := masked_digit _ _ _ _ hw hq
  have hd : (u+t) / 2^(q*(2*w)) = u / 2^(q*(2*w)) + t / 2^(q*(2*w)) := by
    rw [Nat.add_div (by positivity),if_neg (Nat.not_le.mpr (no_block_carry w k q v (v>>>w) hw)),Nat.add_zero]
  have sumSmall : (v >>> (q*(2*w)))%2^w + ((v>>>w) >>> (q*(2*w)))%2^w < 2^(2*w) := by
    have x := Nat.mod_lt (v >>> (q*(2*w))) (show 0<2^w by positivity)
    have y := Nat.mod_lt ((v>>>w) >>> (q*(2*w))) (show 0<2^w by positivity)
    have big := Nat.pow_le_pow_right (n:=2) (by decide) (show w+1≤2*w by omega)
    rw [pow_succ] at big
    omega
  rw [width]
  change ((u+t) >>> (q*(2*w)))%2^(2*w)=_
  rw [Nat.shiftRight_eq_div_pow,hd,Nat.add_mod]
  simp only [wideDigit,Nat.shiftRight_eq_div_pow] at hx hy
  rw [hx,hy]
  simp only [Nat.shiftRight_eq_div_pow] at sumSmall
  rw [Nat.mod_eq_of_lt sumSmall]
  change _ = (v >>> ((2*q)*w))%2^w+(v >>> ((2*q+1)*w))%2^w
  rw [show (2*q)*w=q*(2*w) by ring,show (2*q+1)*w=w+q*(2*w) by ring]
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_add]
theorem popRows_digit (N v h q : ℕ) (hh : h≤N) (hq : q<2^(N-h)) :
    wideDigit (2^h) (popRows N v h) q =
      ∑ i ∈ Finset.range (2^h), (v.testBit (q*2^h+i)).toNat := by
  induction h generalizing q with
  | zero =>
    simp only [pow_zero,popRows,wideDigit,Nat.mul_one,pow_one,Finset.sum_range_one,Nat.add_zero]
    have hb := Nat.testBit_shiftRight (i:=q) (j:=0) v
    rw [Nat.add_zero,Nat.testBit_zero] at hb
    have hr := Nat.mod_lt (v>>>q) (by decide : 0<2)
    by_cases h1 : (v>>>q)%2=1
    · simp [← hb,h1]
    · have h0 : (v>>>q)%2=0 := by omega
      simp [← hb,h0]
  | succ h ih =>
    let w := 2^h
    have width : 2^(h+1)=w+w := by rw [pow_succ];dsimp [w];omega
    have exp : N-h=N-(h+1)+1 := by omega
    have hq' := hq
    have a : 2*q<2^(N-h) := by rw [exp,pow_succ];omega
    have b : 2*q+1<2^(N-h) := by rw [exp,pow_succ];omega
    rw [popRows,popStep_digit _ _ _ _ hq,ih _ (by omega) a,ih _ (by omega) b]
    rw [width,Finset.sum_range_add]
    change (∑ i ∈ Finset.range w, (v.testBit (2*q*w+i)).toNat) +
      (∑ i ∈ Finset.range w, (v.testBit ((2*q+1)*w+i)).toNat) = _
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [show 2*q*w+i=q*(w+w)+i by ring]
    · apply Finset.sum_congr rfl
      intro i _
      rw [show (2*q+1)*w+i=q*(w+w)+(w+i) by ring]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem bandMask_bit (a w k q i : ℕ) (aw : a ≤ w) (iw : i < w) (hq : q < 2^k) :
    (repeatWord (lowMask a) w k).testBit (q*w+i) = decide (i < a) := by
  have ha : lowMask a < 2^w := by
    unfold lowMask
    rw [Nat.one_shiftLeft]
    have pos : 0 < 2^a := by positivity
    have le := Nat.pow_le_pow_right (n:=2) (by decide) aw
    omega
  rw [repeatWord_bit _ _ _ _ _ ha iw,if_pos hq]
  simp [lowMask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
theorem bandShift_bit (a sh w k q i : ℕ) (aw : sh+a ≤ w) (iw : i < w) (hq : q < 2^k) :
    ((repeatWord (lowMask a) w k) <<< sh).testBit (q*w+i) = decide (sh ≤ i ∧ i < sh+a) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hi : sh ≤ i
  · have hh : sh ≤ q*w+i := by omega
    have eq : q*w+i-sh=q*w+(i-sh) := by omega
    simp only [decide_eq_true hh,Bool.true_and,eq]
    rw [bandMask_bit _ _ _ _ _ (by omega) (by omega) hq]
    by_cases h : i < sh+a <;> simp [hi,h,show (i-sh < a) ↔ i < sh+a by omega]
  · have hx : ¬(sh ≤ i ∧ i < sh+a) := by omega
    cases q with
    | zero => simp [hi]
    | succ q =>
      have dist : sh ≤ (q+1)*w+i := by rw [Nat.add_mul,one_mul];omega
      have eq : (q+1)*w+i-sh=q*w+(w-sh+i) := by rw [Nat.add_mul,one_mul];omega
      have hq' : q < 2^k := by omega
      simp only [decide_eq_true dist,Bool.true_and,eq]
      rw [bandMask_bit _ _ _ _ _ (by omega) (by omega) hq']
      simp [hx,show ¬w-sh+i < a by omega]
theorem compact_left (a gap w k q i v : ℕ) (hw : 2*a ≤ w) (hi : i < a) (hq : q < 2^k) :
  let m:=repeatWord (lowMask a) w k
  ((v &&& m) ||| ((v >>> gap) &&& (m <<< a))).testBit (q*w+i) = v.testBit (q*w+i) := by
  dsimp only
  simp only [Nat.testBit_or,Nat.testBit_and,bandMask_bit a w k q i (by omega) (by omega) hq,
    bandShift_bit a a w k q i (by omega) (by omega) hq,decide_eq_true hi,Bool.and_true]
  simp [show ¬ a ≤ i by omega]
theorem compact_right (a gap w k q i v : ℕ) (hw : 2*a ≤ w) (hi : i < a) (hq : q < 2^k) :
  let m:=repeatWord (lowMask a) w k
  ((v &&& m) ||| ((v >>> gap) &&& (m <<< a))).testBit (q*w+(a+i)) =
    v.testBit (q*w+(a+gap+i)) := by
  dsimp only
  simp only [Nat.testBit_or,Nat.testBit_and,bandMask_bit a w k q (a+i) (by omega) (by omega) hq,
    bandShift_bit a a w k q (a+i) (by omega) (by omega) hq,Nat.testBit_shiftRight]
  have h : ¬a+i < a := by omega
  have t : a ≤ a+i ∧ a+i < a+a := by omega
  simp [h,t,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem spread_left (a s w k q i v : ℕ) (hs : a ≤ s) (hw : s+a ≤ w) (hi : i < a) (hq : q < 2^k) :
  let m:=repeatWord (lowMask a) w k
  ((v &&& m) ||| (((v >>> a) &&& m) <<< s)).testBit (q*w+i) = v.testBit (q*w+i) := by
  dsimp only
  rw [Nat.shiftLeft_and_distrib]
  simp only [Nat.testBit_or,Nat.testBit_and,bandMask_bit a w k q i (by omega) (by omega) hq,
    bandShift_bit a s w k q i (by omega) (by omega) hq]
  simp [hi,show ¬s ≤ i by omega]
theorem spread_right (a s w k q i v : ℕ) (hs : a ≤ s) (hw : s+a ≤ w) (hi : i < a) (hq : q < 2^k) :
  let m:=repeatWord (lowMask a) w k
  ((v &&& m) ||| (((v >>> a) &&& m) <<< s)).testBit (q*w+(s+i)) = v.testBit (q*w+(a+i)) := by
  dsimp only
  rw [Nat.shiftLeft_and_distrib]
  simp only [Nat.testBit_or,Nat.testBit_and,bandMask_bit a w k q (s+i) (by omega) (by omega) hq,
    bandShift_bit a s w k q (s+i) (by omega) (by omega) hq,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  have h : ¬s+i < a := by omega
  have t : s ≤ s+i ∧ s+i < s+a := by omega
  have eq : q*w+(s+i)-s+a=q*w+(a+i) := by omega
  have hh : s ≤ q*w+(s+i) := by omega
  simp [h,t,hh,eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega
theorem spread_blank (a s w k q i v : ℕ) (hw : s+a ≤ w) (hi : i < w) (h₁ : a ≤ i)
    (h₂ : ¬(s ≤ i ∧ i < s+a)) (hq : q < 2^k) :
  let m:=repeatWord (lowMask a) w k
  ((v &&& m) ||| (((v >>> a) &&& m) <<< s)).testBit (q*w+i) = false := by
  dsimp only
  rw [Nat.shiftLeft_and_distrib]
  simp only [Nat.testBit_or,Nat.testBit_and,bandMask_bit a w k q i (by omega) hi hq,
    bandShift_bit a s w k q i hw hi hq]
  simp [Nat.not_lt.mpr h₁,h₂]
theorem insideLane {s n w k : ℕ} (hs : s < n) (hk : k < w) : s*w+k < w*n := by
  have hh:=Nat.mul_le_mul_right w (show s+1 ≤ n by omega)
  rw [Nat.add_mul,one_mul] at hh
  rw [Nat.mul_comm w n]
  omega
theorem pair_bounds {dim h q : ℕ} (hd : h+1 ≤ dim) (hq : q < 2^(dim-(h+1))) :
    2*q < 2^(dim-h) ∧ 2*q+1 < 2^(dim-h) := by
  rw [show dim-h=(dim-(h+1))+1 by omega,pow_succ]
  omega
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem packDown_bit (dim old new v h : ℕ) (hn : new ≤ old) (hd : h ≤ dim)
    (q s k : ℕ) (hq : q < 2^(dim-h)) (hs : s < 2^h) (hk : k < new) :
    (packDown dim old new v h).testBit (q*(old*2^h)+s*new+k) =
      v.testBit ((q*2^h+s)*old+k) := by
  induction h generalizing q s with
  | zero =>
    have e : s=0 := by simpa using hs
    simp [e,packDown]
  | succ h ih =>
    let n:=2^h
    have pow : 2^(h+1)=2*n := by rw [pow_succ]; exact Nat.mul_comm _ _
    have hlh : h ≤ dim := by omega
    obtain ⟨qlo,qhi⟩:=pair_bounds hd hq
    have stepwidth : 2*(new*n) ≤ 2*old*n := by
      have hh:=Nat.mul_le_mul_right n hn
      nlinarith only [hh]
    have gap : new*n+(old-new)*n=old*n := by rw [←Nat.add_mul, Nat.add_sub_of_le hn]
    rw [packDown, pow]
    by_cases small : s < n
    · have off := insideLane small hk
      have chip := compact_left (new*n) ((old-new)*n) (2*old*n) (dim-(h+1)) q (s*new+k)
        (packDown dim old new v h) stepwidth off hq
      change _ = _ at chip
      have pos : q*(old*(2*n))+s*new+k=q*(2*old*n)+(s*new+k) := by ring
      rw [pos]
      change (packStep dim old new h (packDown dim old new v h)).testBit _ = _
      rw [show (packStep dim old new h (packDown dim old new v h)).testBit (q*(2*old*n)+(s*new+k)) =
          (packDown dim old new v h).testBit (q*(2*old*n)+(s*new+k)) from chip]
      have pos' : q*(2*old*n)+(s*new+k)=(2*q)*(old*n)+s*new+k := by ring
      rw [pos',ih hlh (2*q) s qlo small]
      congr 1
      ring
    · let t:=s-n
      have st : s=n+t := by dsimp [t];omega
      rw [pow] at hs
      have ht : t < n := by omega
      have off := insideLane ht hk
      have chip := compact_right (new*n) ((old-new)*n) (2*old*n) (dim-(h+1)) q (t*new+k)
        (packDown dim old new v h) stepwidth off hq
      have pos : q*(old*(2*n))+s*new+k=q*(2*old*n)+(new*n+(t*new+k)) := by rw [st];ring
      rw [pos]
      rw [show (packStep dim old new h (packDown dim old new v h)).testBit
          (q*(2*old*n)+(new*n+(t*new+k))) =
          (packDown dim old new v h).testBit (q*(2*old*n)+(new*n+(old-new)*n+(t*new+k))) from chip]
      rw [gap]
      have pos' : q*(2*old*n)+(old*n+(t*new+k))=(2*q+1)*(old*n)+t*new+k := by ring
      rw [pos',ih hlh (2*q+1) t qhi ht]
      congr 1
      rw [st]
      ring
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem packUp_bit (dim old new h v : ℕ) (hn : old ≤ new) (hd : h ≤ dim)
    (q s k : ℕ) (hq : q < 2^(dim-h)) (hs : s < 2^h) (hk : k < old) :
    (packUp dim old new h v).testBit ((q*2^h+s)*new+k) =
      v.testBit (q*(new*2^h)+s*old+k) := by
  induction h generalizing q s v with
  | zero =>
    have e : s=0 := by simpa using hs
    simp [e,packUp]
  | succ h ih =>
    let n:=2^h
    have pow : 2^(h+1)=2*n := by rw [pow_succ];exact Nat.mul_comm _ _
    have hlh : h ≤ dim := by omega
    obtain ⟨qlo,qhi⟩:=pair_bounds hd hq
    have stepwidth : old*n ≤ new*n := Nat.mul_le_mul_right n hn
    have span : new*n+old*n ≤ 2*new*n := by nlinarith only [stepwidth]
    let w:=spreadStep dim old new h v
    rw [pow]
    change (packUp dim old new h w).testBit _ = _
    by_cases small : s < n
    · have off:=insideLane small hk
      have pos : (q*(2*n)+s)*new+k = ((2*q)*n+s)*new+k := by ring
      rw [pos,ih w hlh (2*q) s qlo small]
      have pos' : (2*q)*(new*n)+s*old+k=q*(2*new*n)+(s*old+k) := by ring
      rw [pos']
      have chip := spread_left (old*n) (new*n) (2*new*n) (dim-(h+1)) q (s*old+k) v stepwidth span off hq
      rw [show w.testBit (q*(2*new*n)+(s*old+k)) = v.testBit (q*(2*new*n)+(s*old+k)) from chip]
      congr 1
      ring
    · let t:=s-n
      have st : s=n+t := by dsimp [t];omega
      rw [pow] at hs
      have ht : t < n := by omega
      have off:=insideLane ht hk
      have pos : (q*(2*n)+s)*new+k=((2*q+1)*n+t)*new+k := by rw [st];ring
      rw [pos,ih w hlh (2*q+1) t qhi ht]
      have pos' : (2*q+1)*(new*n)+t*old+k=q*(2*new*n)+(new*n+(t*old+k)) := by ring
      rw [pos']
      have chip:=spread_right (old*n) (new*n) (2*new*n) (dim-(h+1)) q (t*old+k) v stepwidth span off hq
      rw [show w.testBit (q*(2*new*n)+(new*n+(t*old+k))) = v.testBit (q*(2*new*n)+(old*n+(t*old+k))) from chip]
      congr 1
      rw [st]
      ring
theorem last_spread (dim old new h v : ℕ) : ∃ t, packUp dim old new (h+1) v = spreadStep dim old new 0 t := by
  induction h generalizing v with
  | zero => exact ⟨v,rfl⟩
  | succ h ih => exact ih (spreadStep dim old new (h+1) v)
theorem packUp_pad (dim old new v i k : ℕ) (hd : 0 < dim) (hn : old ≤ new)
    (hi : i < 2^dim) (hk : old ≤ k) (kn : k < new) :
    (packUp dim old new dim v).testBit (i*new+k)=false := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show dim≠0 by omega)
  obtain ⟨z,hz⟩:=last_spread (d+1) old new d v
  rw [hz]
  let q:=i/2
  have pow : 2^(d+1)=2^d*2 := pow_succ _ _
  have bound : q < 2^d := by dsimp [q];rw [pow] at hi;omega
  have mod := Nat.mod_add_div i 2
  have hm := Nat.mod_lt i (by decide : 0 < 2)
  have parity : i=2*q ∨ i=2*q+1 := by dsimp [q];omega
  rcases parity with e|e
  · have c:=spread_blank old new (2*new) d q k z (by omega) (by omega) hk (by omega) bound
    rw [e,show 2*q*new+k=q*(2*new)+k by ring]
    simpa only [spreadStep,pow_zero,mul_one,Nat.add_sub_cancel] using c
  · have c:=spread_blank old new (2*new) d q (new+k) z (by omega) (by omega) (by omega) (by omega) bound
    rw [e,show (2*q+1)*new+k=q*(2*new)+(new+k) by ring]
    simpa only [spreadStep,pow_zero,mul_one,Nat.add_sub_cancel] using c
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem repack_bit (dim old new v i k : ℕ) (hi : i < 2^dim) (hk : k < new)
    (hv : v < 2^(old*2^dim)) :
    (repack dim old new v).testBit (i*new+k) = if k < old then v.testBit (i*old+k) else false := by
  by_cases eq : new=old
  · subst new
    simp [repack,hk]
  by_cases less : new < old
  · have ko : k < old := by omega
    by_cases zero : dim=0
    · subst dim
      have ei : i=0 := by simpa using hi
      simp [repack,eq,less,ei,ko,lowMask,Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hk]
    · have hq : 0 < 2^(dim-dim) := by simp
      have h := packDown_bit dim old new v dim (by omega) (by omega) 0 i k hq hi hk
      simpa only [repack,if_neg eq,if_pos less,if_neg zero,if_pos ko,Nat.zero_mul,Nat.zero_add] using h
  · have hn : old ≤ new := by omega
    simp only [repack,if_neg eq,if_neg less]
    by_cases ko : k < old
    · rw [if_pos ko]
      have hq : 0 < 2^(dim-dim) := by simp
      simpa only [Nat.zero_mul,Nat.zero_add] using packUp_bit dim old new dim v hn (by omega) 0 i k hq hi ko
    · rw [if_neg ko]
      by_cases zero : dim=0
      · subst dim
        have ei : i=0 := by simpa using hi
        have hl : v < 2^old := by simpa using hv
        have bound : v < 2^k := lt_of_lt_of_le hl (Nat.pow_le_pow_right (n:=2) (by decide) (by omega))
        simpa [ei,packUp] using Nat.testBit_eq_false_of_lt bound
      · exact packUp_pad dim old new v i k (by omega) hn hi (by omega) hk
theorem repack_digit (dim old new v i : ℕ) (_ho : 0 < old) (_hn : 0 < new)
    (hi : i < 2^dim) (hv : v < 2^(old*2^dim)) :
    wideDigit new (repack dim old new v) i = wideDigit old v i % 2^new := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [wideDigit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hk : k < new
  · rw [repack_bit dim old new v i k hi hk hv]
    by_cases ko : k < old <;> simp [hk,ko]
  · simp [hk]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem lane_shift_bound (x w s : ℕ) (hx : x < 2^w) : x <<< s < 2^(w+s) := by
  rw [Nat.shiftLeft_eq,pow_add]
  exact Nat.mul_lt_mul_of_pos_right hx (by positivity)
theorem lowMask_shift_bound (a s : ℕ) : lowMask a <<< s < 2^(a+s) := by
  apply lane_shift_bound
  simp only [lowMask,Nat.one_shiftLeft]
  have pos : 0 < 2^a := by positivity
  omega
theorem repeated_shift_bound (a s w k : ℕ) (hw : a+s ≤ w) :
    repeatWord (lowMask a) w k <<< s < 2^(w*2^k) := by
  induction k with
  | zero =>
    simp only [repeatWord,pow_zero,mul_one]
    exact lt_of_lt_of_le (lowMask_shift_bound a s) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
  | succ k ih =>
    let t:=w*2^k
    have eq : w*2^(k+1)=t+t := by dsimp [t];rw [pow_succ];ring
    have shifts (v : ℕ) : (v <<< t) <<< s = (v <<< s) <<< t := by
      simp only [Nat.shiftLeft_eq];ring
    rw [eq,repeatWord,Nat.shiftLeft_or_distrib]
    change _ ||| ((_ <<< t) <<< s) < _
    rw [shifts]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (n:=2) (by decide) (by dsimp [t];omega))
    · exact lane_shift_bound _ t t ih
theorem packing_or_bound (m s n v z : ℕ) (h₁ : m < 2^n) (h₂ : m <<< s < 2^n) :
    (v &&& m) ||| (z &&& (m <<< s)) < 2^n := by
  apply Nat.or_lt_two_pow
  · exact lt_of_le_of_lt Nat.and_le_right h₁
  · exact lt_of_le_of_lt Nat.and_le_right h₂
theorem repack_bound (dim old new v : ℕ) (_ho : 0 < old) (_hn : 0 < new)
    (hv : v < 2^(old*2^dim)) : repack dim old new v < 2^(new*2^dim) := by
  by_cases eq : new=old
  · subst new
    simpa [repack] using hv
  by_cases less : new < old
  · simp only [repack,if_neg eq,if_pos less]
    cases dim with
    | zero =>
      simp only [if_pos rfl,pow_zero,mul_one]
      have h := lowMask_shift_bound new 0
      exact lt_of_le_of_lt Nat.and_le_right (by simpa using h)
    | succ d =>
      simp only [Nat.succ_ne_zero,if_false,packDown,packStep,Nat.sub_self,repeatWord]
      let a:=new*2^d
      have ex : new*2^(d+1)=a+a := by dsimp [a];rw [pow_succ];ring
      rw [ex]
      apply packing_or_bound
      · have h := lowMask_shift_bound a 0
        have h₀ : lowMask a < 2^a := by simpa using h
        exact lt_of_lt_of_le h₀ (Nat.pow_le_pow_right (n:=2) (by decide) (by omega))
      · exact lowMask_shift_bound a a
  · have hn : old ≤ new := by omega
    simp only [repack,if_neg eq,if_neg less]
    cases dim with
    | zero =>
      simp only [pow_zero,mul_one,packUp] at hv ⊢
      exact lt_of_lt_of_le hv (Nat.pow_le_pow_right (n:=2) (by decide) hn)
    | succ d =>
      obtain ⟨z,hz⟩:=last_spread (d+1) old new d v
      rw [hz]
      simp only [spreadStep,pow_zero,mul_one,Nat.add_sub_cancel,Nat.shiftLeft_and_distrib]
      have ex : new*2^(d+1)=(2*new)*2^d := by rw [pow_succ];ring
      rw [ex]
      apply packing_or_bound
      · have h:=repeated_shift_bound old 0 (2*new) d (by omega)
        simpa using h
      · exact repeated_shift_bound old new (2*new) d (by omega)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def planeValue : List ℕ→ℕ→ℕ
  | [],_ => 0
  | p::ps,y => (p.testBit y).toNat + 2*planeValue ps y
def dots (v e l : ℕ) (ps : List ℕ) : List ℕ :=
  ps.map fun p => popRows (e+l) (weightedBits v (p%2^(2^l)) e l) l
def fromDots (width : ℕ) : List ℕ→ℕ→ℕ
  | [],_ => 0
  | p::ps,r => wideDigit width p r + 2*fromDots width ps r
theorem dots_value (v e l r : ℕ) (hr : r<2^e) (ps : List ℕ) :
    fromDots (2^l) (dots v e l ps) r =
      ∑ i ∈ Finset.range (2^l), if v.testBit (r*2^l+i) then planeValue ps i else 0 := by
  induction ps with
  | nil => simp [dots,fromDots,planeValue]
  | cons p ps ih =>
    change wideDigit (2^l) (popRows (e+l) (weightedBits v (p%2^(2^l)) e l) l) r +
      2*fromDots (2^l) (dots v e l ps) r=_
    rw [popRows_digit _ _ _ _ (by omega) (by simpa only [Nat.add_sub_cancel] using hr),ih,
      Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hl := Finset.mem_range.mp hi
    simp only [weightedBits,Nat.testBit_and,repeatWord_bit _ _ _ _ _ (Nat.mod_lt _ (by positivity)) hl,
      if_pos hr,Nat.testBit_mod_two_pow,hl,decide_true,Bool.true_and]
    cases v.testBit (r*2^l+i) <;> simp [planeValue]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem addPairs_value (pairs : List (ℕ×ℕ)) (carry i : ℕ) :
    planeValue (addPairs pairs carry) i =
      planeValue (pairs.map Prod.fst) i + planeValue (pairs.map Prod.snd) i +
        (carry.testBit i).toNat := by
  induction pairs generalizing carry with
  | nil =>
    by_cases h : carry=0
    · simp [h,addPairs,planeValue]
    · simp [h,addPairs,planeValue]
  | cons pair pairs ih =>
    rcases pair with ⟨p,q⟩
    simp only [addPairs,planeValue,List.map_cons,ih,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and]
    cases p.testBit i <;> cases q.testBit i <;> cases carry.testBit i <;>
      simp <;> omega
theorem addLayers_value (ps qs : List ℕ) (carry i : ℕ) (hl : ps.length=qs.length) :
    planeValue (addLayers ps qs carry) i = planeValue ps i +
      planeValue qs i + (carry.testBit i).toNat := by
  have hh : (ps.zip qs).map Prod.fst=ps ∧ (ps.zip qs).map Prod.snd=qs := by
    induction ps generalizing qs with
    | nil => cases qs <;> simp_all
    | cons p ps ih =>
      cases qs with
      | nil => simp at hl
      | cons q qs =>
        obtain ⟨h,k⟩ := ih qs (by simpa using hl)
        simp [h,k]
  simpa [addLayers,hh.1,hh.2] using addPairs_value (ps.zip qs) carry i
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def laneList (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0 + 2^w * laneList w n (fun i => f (i+1))
theorem lane_digit_succ (w x i : ℕ) :
    wideDigit w x (i+1) = wideDigit w (x / 2^w) i := by
  simp only [wideDigit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [show (i+1)*w = w+i*w by ring, pow_add]
theorem laneList_digit (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i<n, f i < 2^w)
    (i : ℕ) (hi : i<n) : wideDigit w (laneList w n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h := hf 0 (by omega)
    cases i with
    | zero => simp [laneList,wideDigit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    | succ i =>
      rw [lane_digit_succ,laneList,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,zero_add]
      exact ih _ (fun j hj => hf (j+1) (by omega)) i (by omega)
theorem laneList_bound (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i<n, f i < 2^w) :
    laneList w n f < 2^(w*n) := by
  induction n generalizing f with
  | zero => simp [laneList]
  | succ n ih =>
    have h := hf 0 (by omega)
    have h' := ih (fun i => f (i+1)) (fun j hj => hf (j+1) (by omega))
    have h'' := Nat.mul_le_mul_left (2^w) (Nat.succ_le_of_lt h')
    rw [laneList,Nat.mul_succ,pow_add]
    nlinarith only [h,h'']
theorem laneList_eta (w n x : ℕ) (hx : x < 2^(w*n)) :
    laneList w n (wideDigit w x) = x := by
  induction n generalizing x with
  | zero => simp [laneList] at *; omega
  | succ n ih =>
    rw [laneList]
    simp only [lane_digit_succ]
    have hb : 0 < 2^w := by positivity
    have hh : x/2^w < 2^(w*n) := by
      apply (Nat.div_lt_iff_lt_mul hb).2
      simpa only [Nat.mul_succ,pow_add] using hx
    rw [ih _ hh]
    simpa [wideDigit] using Nat.mod_add_div x (2^w)
theorem laneList_linear (w n : ℕ) (f g : ℕ → ℕ) :
    laneList w n f + 2*laneList w n g = laneList w n (fun i => f i+2*g i) := by
  induction n generalizing f g with
  | zero => simp [laneList]
  | succ n ih =>
    simp only [laneList]
    rw [←ih (fun i=> f (i+1)) (fun i=> g (i+1))]
    ring
theorem laneList_congr (w n : ℕ) (f g : ℕ → ℕ) (h : ∀ i<n, f i=g i) :
    laneList w n f = laneList w n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [laneList]
    rw [h 0 (by omega),ih (fun i=>f (i+1)) (fun i=>g (i+1)) (fun i hi=>h _ (by omega))]
theorem laneList_zero (w n : ℕ) : laneList w n (fun _=>0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [laneList,ih]
theorem rowCount_bound (N v h : ℕ) (hh : h ≤ N) (hv : v<2^(2^N)) : popRows N v h < 2^(2^N) := by
  cases h with
  | zero => exact hv
  | succ h =>
    let w := 2^h
    let m := repeatWord (2^w-1) (2*w) (N-(h+1))
    have hw : 0<w := by dsimp [w];positivity
    have hm := repeated_shift_bound w 1 (2*w) (N-(h+1)) (by omega)
    have hn : (2*w)*2^(N-(h+1))=2^N := by
      change (2*2^h)*_=_
      rw [←Nat.pow_succ',←pow_add, Nat.add_sub_of_le hh]
    have H : m*2 < 2^(2^N) := by simpa only [m,lowMask,Nat.one_shiftLeft,Nat.shiftLeft_eq,pow_one,one_mul,hn] using hm
    let z := popRows N v h
    simp only [popRows,popStep]
    change (z &&& m) + ((z >>> w) &&& m) < _
    have h₁ : z &&& m ≤ m := Nat.and_le_right
    have h₂ : (z >>> w) &&& m ≤ m := Nat.and_le_right
    omega
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem planeValue_lt (ps : List ℕ) (i : ℕ) : planeValue ps i < 2^ps.length := by
  induction ps with
  | nil => simp [planeValue]
  | cons p ps ih =>
    cases h : p.testBit i <;> simp only [planeValue,h,Bool.toNat_true,Bool.toNat_false,
      List.length_cons,pow_succ] <;> omega
theorem dots_lt (m e l i : ℕ) (hi : i<2^e) (ps : List ℕ) :
    fromDots (2^l) (dots m e l ps) i < 2^(l+ps.length) := by
  rw [dots_value _ _ _ _ hi, pow_add]
  have pos : 0<2^ps.length := by positivity
  calc
    _ ≤ ∑ _ ∈ Finset.range (2^l), (2^ps.length-1) := by
      apply Finset.sum_le_sum
      intro c hc
      have h := planeValue_lt ps c
      split <;> omega
    _ = 2^l * (2^ps.length-1) := by simp
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
theorem oneRow_bound (m e l p : ℕ) (hm : m < 2^(2^(e+l))) :
    popRows (e+l) (weightedBits m p e l) l < 2^(2^l*2^e) := by
  rw [Nat.mul_comm (2^l),←pow_add]
  exact rowCount_bound _ _ _ (by omega) (lt_of_le_of_lt Nat.and_le_left hm)
theorem weightedRows_expand (m e l : ℕ) (ps : List ℕ) (hm : m < 2^(2^(e+l)))
    (hp : ∀ p∈ps, p < 2^(2^l)) :
    weightedRows m e l ps = laneList (2^l) (2^e) (fromDots (2^l) (dots m e l ps)) := by
  induction ps with
  | nil => simp [weightedRows,dots,fromDots,laneList_zero]
  | cons p ps ih =>
    let z := popRows (e+l) (weightedBits m p e l) l
    have H := laneList_eta (2^l) (2^e) z (oneRow_bound m e l p hm)
    have h := hp p (by simp)
    change z+2*weightedRows m e l ps = _
    rw [ih (fun q hq=>hp q (by simp [hq])),←H, laneList_linear]
    simp only [dots,List.map_cons,Nat.mod_eq_of_lt h,fromDots]
    rfl
theorem weightedRepack_expand (m e l w : ℕ) (ps : List ℕ) (hw : 2^l ≤ w)
    (hm : m < 2^(2^(e+l))) (hp : ∀ p∈ps, p < 2^(2^l)) :
    ps.foldr (fun p a => repack e (2^l) w (popRows (e+l) (weightedBits m p e l) l) + 2*a) 0 =
      laneList w (2^e) (fromDots (2^l) (dots m e l ps)) := by
  have pos : 0<2^l := by positivity
  have pw : 0<w := by omega
  induction ps with
  | nil => simp [dots,fromDots,laneList_zero]
  | cons p ps ih =>
    let z := popRows (e+l) (weightedBits m p e l) l
    have hz := oneRow_bound m e l p hm
    have R : repack e (2^l) w z = laneList w (2^e) (wideDigit (2^l) z) := by
      calc
        _ = laneList w (2^e) (wideDigit w (repack e (2^l) w z)) :=
          (laneList_eta _ _ _ (repack_bound _ _ _ _ pos pw hz)).symm
        _ = _ := by
          apply laneList_congr
          intro i hi
          rw [repack_digit _ _ _ _ _ pos pw hi hz, Nat.mod_eq_of_lt]
          exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
    have h := hp p (by simp)
    simp only [List.foldr_cons]
    rw [ih (fun q hq=>hp q (by simp [hq]))]
    change repack e (2^l) w z + _ = _
    rw [R,laneList_linear]
    simp only [dots,List.map_cons,Nat.mod_eq_of_lt h,fromDots]
    rfl
theorem compactProduct_digit (m e l width : ℕ) (ps : List ℕ) (i : ℕ)
    (hm : m < 2^(2^(e+l))) (hp : ∀ p∈ps, p < 2^(2^l)) (hi : i<2^e)
    (hw : l + ps.length ≤ width) :
    wideDigit width (compactProduct m e l width ps) i =
      ∑ c ∈ Finset.range (2^l), if m.testBit (i*2^l+c) then planeValue ps c else 0 := by
  rw [←dots_value _ _ _ _ hi]
  have H (q : ℕ) (hq : q<2^e) := dots_lt m e l q hq ps
  have Hn (q : ℕ) (hq : q<2^e) : fromDots (2^l) (dots m e l ps) q < 2^width :=
    lt_of_lt_of_le (H q hq) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
  by_cases zero : width=0
  · subst width
    have len : ps.length=0 := by omega
    have emp := List.length_eq_zero_iff.mp len
    subst ps
    simp [wideDigit,dots,fromDots] <;> omega
  have pos : 0<width := by omega
  unfold compactProduct
  split
  next h =>
    have Hs (q : ℕ) (hq : q<2^e) : fromDots (2^l) (dots m e l ps) q < 2^(2^l) :=
      lt_of_lt_of_le (Hn q hq) (Nat.pow_le_pow_right (n:=2) (by decide) h)
    rw [weightedRows_expand _ _ _ _ hm hp,repack_digit _ _ _ _ _ (by positivity) pos hi
      (laneList_bound _ _ _ Hs),laneList_digit _ _ _ Hs _ hi,Nat.mod_eq_of_lt (Hn i hi)]
  next h =>
    rw [weightedRepack_expand _ _ _ _ _ (by omega) hm hp,laneList_digit _ _ _ Hn _ hi]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem bit_as_digit (x k : ℕ) : (x.testBit k).toNat = x/2^k%2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x/2^k) (by decide : 0<2)
  by_cases eq : x/2^k%2=1 <;> simp [eq] <;> omega
theorem plane_snoc (ps : List ℕ) (p i : ℕ) :
    planeValue (ps++[p]) i = planeValue ps i + 2^ps.length*(p.testBit i).toNat := by
  induction ps with
  | nil => simp [planeValue]
  | cons a ps ih =>
    simp only [List.cons_append,planeValue,ih,List.length_cons,pow_succ]
    ring
theorem weightPlanes_size (dim width num v : ℕ) : (weightPlanes dim width num v).length=num := by
  simp [weightPlanes]
theorem weightPlanes_bound (dim width num v : ℕ) (hw : 0<width) (hv : v<2^(width*2^dim))
    (p : ℕ) (hp : p∈weightPlanes dim width num v) : p<2^(2^dim) := by
  obtain ⟨k,_,rfl⟩:=List.mem_map.mp hp
  have h:=repack_bound dim width 1 (v>>>k) hw (by decide)
    (lt_of_le_of_lt (Nat.shiftRight_le _ _) hv)
  simpa using h
theorem weightPlanes_read (dim width num v q : ℕ) (hw : 0<width)
    (hn : num≤width) (hq : q<2^dim) (hv : v<2^(width*2^dim)) :
    planeValue (weightPlanes dim width num v) q = wideDigit width v q % 2^num := by
  induction num with
  | zero => simp [weightPlanes,planeValue,Nat.mod_one]
  | succ n ih =>
    have hn' : n<width := by omega
    rw [weightPlanes,List.range_succ,List.map_append,List.map_singleton,plane_snoc]
    change planeValue (weightPlanes dim width n v) q + _ = _
    rw [ih (by omega),List.length_map,List.length_range,Nat.mod_pow_succ]
    have h := repack_bit dim width 1 (v>>>n) q 0 hq (by decide)
      (lt_of_le_of_lt (Nat.shiftRight_le _ _) hv)
    simp only [mul_one,Nat.add_zero,if_pos hw,Nat.testBit_shiftRight] at h
    have d : (wideDigit width v q).testBit n = v.testBit (n+q*width) := by
      simp [wideDigit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hn',Nat.add_comm]
    rw [h,←d,bit_as_digit]
theorem checkedPlaneLimit (dim width bits v q : ℕ) (hw : bits≤width) (hq : q<2^dim)
    (ok : v &&& repeatWord (lowMask bits) width dim=v) :
    wideDigit width v q < 2^bits := by
  have hm : lowMask bits < 2^width := by
    have hp : 0<2^bits := by positivity
    have hle := Nat.pow_le_pow_right (n:=2) (by decide) hw
    simp only [lowMask,Nat.one_shiftLeft]
    omega
  have eq : wideDigit width (v &&& repeatWord (lowMask bits) width dim) q =
      (wideDigit width v q)%2^bits := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [wideDigit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and]
    by_cases hk : k<width
    · rw [repeatWord_bit _ _ _ _ _ hm hk,if_pos hq]
      simp only [lowMask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hk,decide_true,Bool.true_and]
      exact Bool.and_comm _ _
    · simp [hk]
  rw [ok] at eq
  exact eq.trans_lt (Nat.mod_lt _ (by positivity))
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem compactProduct_bound (m e l width : ℕ) (ps : List ℕ)
    (hm : m < 2^(2^(e+l))) (hp : ∀ p∈ps, p < 2^(2^l))
    (hw : l + ps.length ≤ width) :
    compactProduct m e l width ps < 2^(width*2^e) := by
  by_cases zero : width=0
  · subst width
    have hl : ps.length=0 := by omega
    have emp := List.length_eq_zero_iff.mp hl
    subst ps
    have H : repack e (2^l) 0 0 = 0 := by
      cases e with
      | zero => simp [repack,lowMask]
      | succ e => simp [repack,packDown,packStep,lowMask,repeatWord]
    simp [compactProduct,weightedRows,H]
  have pos : 0<width := by omega
  have H (q : ℕ) (hq : q<2^e) : fromDots (2^l) (dots m e l ps) q < 2^width :=
    lt_of_lt_of_le (dots_lt m e l q hq ps) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
  unfold compactProduct
  split
  next h =>
    have Hs (q : ℕ) (hq : q<2^e) : fromDots (2^l) (dots m e l ps) q < 2^(2^l) :=
      lt_of_lt_of_le (H q hq) (Nat.pow_le_pow_right (n:=2) (by decide) h)
    rw [weightedRows_expand _ _ _ _ hm hp]
    exact repack_bound _ _ _ _ (by positivity) pos (laneList_bound _ _ _ Hs)
  next h =>
    rw [weightedRepack_expand _ _ _ _ _ (by omega) hm hp]
    exact laneList_bound _ _ _ H
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleAllocation
open OMA.ShuffleUpper OMA.ShuffleColumns
inductive Node where
  | leaf (key payload : ℕ)
  | branch (cut : ℕ) (low high : Node)
def Node.get (k : ℕ) : Node → ℕ
  | .leaf key payload => if k=key then payload else 1
  | .branch cut low high => if k<cut then low.get k else high.get k
def getEntry (bits n payload i : ℕ) := 2^n + ((payload >>> (i*bits)) % 2^bits)
def search (atIndex : ℕ→ℕ) (target : ℕ) : ℕ→ℕ→ℕ→Bool
  | 0,_,_ => false
  | fuel+1,lo,hi =>
    if lo<hi then
      let mid:=(lo+hi)/2
      let value:=atIndex mid
      if value=target then true else if value<target then search atIndex target fuel (mid+1) hi
      else search atIndex target fuel lo mid
    else false
def member (n payload target : ℕ) : Bool :=
  let bits:=max 1 n
  let sz:=payload.log2/bits
  search (getEntry bits n payload) target (sz.log2+2) 0 sz
structure State where
  used : ℕ
  first : ℕ
  second : ℕ
deriving DecidableEq
def start : State := ⟨0,1,1⟩
def push (x : ℕ) (b : Bit) := 2*x+b.val
def next (s : State) (b : Bit) (how : ℕ) : State :=
  if how=0 then ⟨s.used+2,push (push s.first b) b,s.second⟩ else
  if how=1 then ⟨s.used+1,push s.first b,push s.second b⟩ else
    ⟨s.used,s.first,push (push s.second b) b⟩
end OMA.ShuffleAllocation
end
section
namespace OMA.ShuffleRaw
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleSparse OMA.ShuffleAllocation
theorem packed_append_one (x:List Bit) (b:Bit) (a:ℕ) :
    packed (x++[b]) a=2*packed x a+b.val := by simp [packed,List.foldl_append]
theorem packed_range (x:List Bit) :
    2^x.length ≤ packed x 1 ∧ packed x 1 < 2^(x.length+1) := by
  induction x using List.reverseRecOn with
  | nil => decide
  | append_singleton x b ih =>
    rw [packed_append_one,List.length_append]
    have hb:=b.isLt
    change 2^(x.length+1) ≤ 2*packed x 1+b.val ∧ 2*packed x 1+b.val < 2^(x.length+1+1)
    rw [pow_succ (2:ℕ) (x.length+1),pow_succ (2:ℕ) x.length]
    omega
def testSegment (f : ℕ → Bool) (start size : ℕ) : Bool :=
  (List.range size).all (fun i => f (start+i))
def RangeCover (f : ℕ → Bool) (start size : ℕ) : Prop :=
  ∀ i, start ≤ i → i < start+size → f i = true
theorem ofSegment {f : ℕ → Bool} {start size : ℕ} (h : testSegment f start size = true) :
    RangeCover f start size := by
  intro i lo hi
  have hh := List.all_eq_true.mp h (i-start) (List.mem_range.mpr (by omega))
  simpa only [show start+(i-start)=i by omega] using hh
theorem joinCover {f : ℕ → Bool} {start left right : ℕ}
    (h : RangeCover f start left) (h' : RangeCover f (start+left) right) :
    RangeCover f start (left+right) := by
  intro i lo hi
  by_cases a : i < start+left
  · exact h i lo a
  · exact h' i (by omega) (by omega)
def sumSpan (start : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => sumSpan start n f + f (start+n)
theorem span_range (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, f i = sumSpan 0 n f := by
  induction n with
  | zero => simp [sumSpan]
  | succ n ih => rw [Finset.sum_range_succ,ih,sumSpan,Nat.zero_add]
theorem word_bound (o : ℕ) (f : ℕ → ℕ) :
    ∑ z : Word o, f (packed (List.ofFn z) 0) ≤ sumSpan 0 (2^o) f := by
  let code := fun z : Word o => packed (List.ofFn z) 0
  have inj : Function.Injective code := by
    intro x y he
    have a := packed_marked (List.ofFn x)
    have b := packed_marked (List.ofFn y)
    simp only [List.length_ofFn] at a b
    change packed (List.ofFn x) 0 = packed (List.ofFn y) 0 at he
    exact List.ofFn_injective (packed_injective (a.symm.trans ((congrArg (2^o+·) he).trans b)))
  have sub : (Finset.univ.image code) ⊆ Finset.range (2^o) := by
    intro k hk
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hk
    have a := packed_marked (List.ofFn z)
    have b := (packed_range (List.ofFn z)).2
    simp only [List.length_ofFn,pow_succ] at a b
    apply Finset.mem_range.mpr
    change packed (List.ofFn z) 0 < 2 ^ o
    omega
  rw [← span_range]
  have subSum := Finset.sum_le_sum_of_subset (f:=f) sub
  rw [Finset.sum_image (fun _ _ _ _ h => inj h)] at subSum
  exact subSum
theorem raw_append (x y : List Bit) :
    packed (x++y) 0 = packed x 0 * 2^y.length + packed y 0 := by
  have hm := packed_marked (x++y)
  have hx := packed_marked x
  have h := packed_cut x y
  have hr := Nat.div_add_mod (packed (x++y) 1) (2^y.length)
  rw [h.1,h.2,← hx,← hm,List.length_append,pow_add] at hr
  nlinarith only [hr]
theorem rawBound {n : ℕ} (x : Word n) : packed (List.ofFn x) 0 < 2^n := by
  have a := packed_marked (List.ofFn x)
  have b := (packed_range (List.ofFn x)).2
  simp only [List.length_ofFn,pow_succ] at a b
  omega
end OMA.ShuffleRaw
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleRaw
def clip (n v : ℕ) := v &&& lowMask n
theorem clip_lt (n v : ℕ) : clip n v < 2^n := by
  have hh : v &&& lowMask n ≤ lowMask n := Nat.and_le_right
  have hp : 0<2^n := by positivity
  apply lt_of_le_of_lt hh
  simp only [lowMask,Nat.one_shiftLeft]
  omega
theorem clip_bit (n v i : ℕ) (hi : i<n) : (clip n v).testBit i = v.testBit i := by
  simp [clip,lowMask,Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi]
def gramLimit (e d ub req wt scale uRaw rowRaw colRaw : ℕ) : Bool :=
  let u:=clip (ub*2^e) uRaw
  let row:=clip (2^(e+d)) rowRaw
  let col:=clip (2^(d+e)) colRaw
  let tw:=e+ub
  let tb:=min req tw
  let t:=compactProduct col d e tw (weightPlanes e ub ub u)
  let gw:=d+tb
  let g:=compactProduct row e d gw (weightPlanes d tw tb t)
  (t &&& repeatWord (lowMask tb) tw d == t) &&
    testSegment (fun i=> decide (0<wideDigit ub u i) &&
      decide (scale^2*wideDigit gw g i ≤ wt^2*wideDigit ub u i)) 0 (2^e)
theorem gramLimit_sound (e d ub req wt scale uRaw rowRaw colRaw : ℕ) (hub : 0<ub)
    (M : Fin (2^d)→Fin (2^e)→ℕ)
    (rowOK : ∀ i j,M i j ≤ ((rowRaw.testBit (j.val*2^d+i.val)).toNat))
    (colOK : ∀ i j,M i j ≤ ((colRaw.testBit (i.val*2^e+j.val)).toNat))
    (ok : gramLimit e d ub req wt scale uRaw rowRaw colRaw=true) : IntegerSchur M wt scale := by
  let u:=clip (ub*2^e) uRaw
  let row:=clip (2^(e+d)) rowRaw
  let col:=clip (2^(d+e)) colRaw
  let tw:=e+ub
  let tb:=min req tw
  let ups:=weightPlanes e ub ub u
  let t:=compactProduct col d e tw ups
  let gw:=d+tb
  let tps:=weightPlanes d tw tb t
  let g:=compactProduct row e d gw tps
  change ((t &&& repeatWord (lowMask tb) tw d == t) &&
    testSegment (fun i=> decide (0<wideDigit ub u i) &&
      decide (scale^2*wideDigit gw g i ≤ wt^2*wideDigit ub u i)) 0 (2^e))=true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨hmask,hf⟩:=ok
  have checks (i : Fin (2^e)) : 0<wideDigit ub u i ∧
      scale^2*wideDigit gw g i ≤ wt^2*wideDigit ub u i := by
    have hh:=ofSegment hf i.val (Nat.zero_le _) (by simpa using i.isLt)
    simpa using hh
  have hup : ∀ p∈ups,p<2^(2^e) := weightPlanes_bound _ _ _ _ hub (clip_lt _ _)
  have hut : e+ups.length≤tw := by simp [tw,ups,weightPlanes_size]
  have htv : t<2^(tw*2^d) := compactProduct_bound _ _ _ _ _ (clip_lt _ _) hup hut
  have htw : 0<tw := by dsimp [tw];omega
  have htp : ∀ p∈tps,p<2^(2^d) := weightPlanes_bound _ _ _ _ htw htv
  have htg : d+tps.length≤gw := by simp [gw,tps,weightPlanes_size]
  have hbt : tb≤tw := Nat.min_le_right _ _
  have ru (q : Fin (2^e)) : planeValue ups q=wideDigit ub u q := by
    rw [weightPlanes_read _ _ _ _ _ hub le_rfl q.isLt (clip_lt _ _),Nat.mod_eq_of_lt]
    exact Nat.mod_lt _ (by positivity)
  have rt (q : Fin (2^d)) : planeValue tps q=wideDigit tw t q := by
    rw [weightPlanes_read _ _ _ _ _ htw hbt q.isLt htv,Nat.mod_eq_of_lt]
    exact checkedPlaneLimit _ _ _ _ _ hbt q.isLt hmask
  apply OMA.ShuffleSparse.integerSchur_of_two_vectors M
    (fun j=>wideDigit ub u j) (fun i=>wideDigit tw t i) wt scale (fun j=>(checks j).1)
  · intro i
    change _ ≤ wideDigit tw (compactProduct col d e tw ups) i
    rw [compactProduct_digit _ _ _ _ _ _ (clip_lt _ _) hup i.isLt hut,
      ←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro j _
    rw [←ru j]
    have hi : i.val*2^e+j.val<2^(d+e) := by
      rw [pow_add]
      nlinarith [i.isLt,j.isLt,Nat.mul_le_mul_right (2^e) (show i.val+1≤2^d from i.isLt)]
    rw [show col.testBit (i.val*2^e+j.val)=colRaw.testBit (i.val*2^e+j.val) from clip_bit _ _ _ hi]
    have h:=colOK i j
    cases b:colRaw.testBit (i.val*2^e+j.val) <;> simp [b] at h ⊢
    · simp [h]
    · simpa using Nat.mul_le_mul_right (planeValue ups j) h
  · intro j
    apply Nat.le_trans _ (checks j).2
    apply Nat.mul_le_mul_left
    change _ ≤ wideDigit gw (compactProduct row e d gw tps) j
    rw [compactProduct_digit _ _ _ _ _ _ (clip_lt _ _) htp j.isLt htg,
      ←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro i _
    rw [←rt i]
    have hi : j.val*2^d+i.val<2^(e+d) := by
      rw [pow_add]
      nlinarith [i.isLt,j.isLt,Nat.mul_le_mul_right (2^d) (show j.val+1≤2^e from j.isLt)]
    rw [show row.testBit (j.val*2^d+i.val)=rowRaw.testBit (j.val*2^d+i.val) from clip_bit _ _ _ hi]
    have h:=rowOK i j
    cases b:rowRaw.testBit (j.val*2^d+i.val) <;> simp [b] at h ⊢
    · simp [h]
    · simpa using Nat.mul_le_mul_right (planeValue tps i) h
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
def twinCell (b : Bit) (p e q f k r : ℕ) (a c d : ℕ) : ℕ :=
  ((if 2≤k && hit p e (k-2) b && hit p e (k-1) b then
       a <<< ((3*b.val*2^(k-2)%2^e)*2^f) else 0) |||
   (if 1≤k && 1≤r && hit p e (k-1) b && hit q f (r-1) b then
       c <<< ((b.val*2^(k-1)%2^e)*2^f+(b.val*2^(r-1)%2^f)) else 0)) |||
   (if 2≤r && hit q f (r-2) b && hit q f (r-1) b then d <<< (3*b.val*2^(r-2)%2^f) else 0)
def twinTable : List Bit → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Array ℕ
  | [],J,_,_,_,_,_ => Array.ofFn (fun (i : Fin (J+1)) => if i.val=0 then 1 else 0)
  | b::bs,J,L,e,p,f,q =>
    let prev:=twinTable bs J L e p f q
    Array.ofFn (fun (i : Fin (J+1)) =>
      let k:=i.val
      let t:=2*bs.length+2
      let r:=t-k
      if t<k || L<r then 0 else
        twinCell b p e q f k r (prev.getD (k-2) 0) (prev.getD (k-1) 0) (prev.getD k 0))
def twin (bs : List Bit) (j l e p f q : ℕ) : ℕ := (twinTable bs j l e p f q).getD j 0
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def gammaHead (x : ℕ) : ℕ × ℕ :=
  let k := (x ^^^ (x-1)).log2
  (2^k + ((x >>> (k+1)) % 2^k), x >>> (2*k+1))
def weightIncrements (width : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | fuel+1,x =>
    if x ≤ 1 then 0 else
      let (gap,left) := gammaHead x
      let (v,tail) := gammaHead left
      (v + (weightIncrements width fuel tail <<< width)) <<< (width*(gap-1))
def weightPayload : ℕ → ℕ → ℕ × ℕ
  | 4,22 => (1,0x64)
  | 5,20 => (1,0x64)
  | 6,18 => (1,0x64)
  | 6,19 => (2,0x1924)
  | 6,20 => (3,0x1d3444)
  | 7,16 => (1,0x64)
  | 7,17 => (1,0x64)
  | 7,18 => (5,0x1eeee44)
  | 8,14 => (1,0x64)
  | 8,15 => (1,0x144)
  | 8,16 => (5,0x1eeee44)
  | 8,17 => (8,0x6aa444ad1124)
  | 8,18 => (9,0x1d34d34d3234d24)
  | 9,12 => (2,0x1a65)
  | 9,14 => (3,0x1d3444)
  | 9,16 => (10,0x1d153492b45234d24)
  | 10,10 => (2,0x1a65)
  | 10,12 => (4,0x7bb444)
  | 10,14 => (6,0x745232323224)
  | 11,8 => (2,0x1d1a9)
  | 11,10 => (4,0x7bb444)
  | 11,12 => (12,0x7454d4d16e54d216e5444)
  | 12,8 => (6,0x69b6a659465)
  | 12,10 => (12,0x1d3454d3bb45216e5444)
  | 13,8 => (19,0x1d966659c6e6539b626e31953a989a996104)
  | _,_ => (0,1)
def rowWeights (j g w : ℕ) : ℕ :=
  let e := 2*j+g-28
  let (n,v) := weightPayload j g
  repeatWord 1 w e + weightIncrements w n v
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def multiProduct (e d width : ℕ) (ps : List ℕ) : List ℕ → ℕ
  | [] => 0
  | m::rest =>
    (if m=0 then 0 else compactProduct m e d width ps) +
      2*multiProduct e d width ps rest
def runningBits : List OMA.ShuffleUpper.Bit := [0,1,0,1,0,1,0,1,0,1,0,1,0,1]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem pack_down_read (dim new old v q i : ℕ) (hn : new < old)
    (hq : q<2^dim) (hi : i<new) :
    (repack dim old new v).testBit (q*new+i) = v.testBit (q*old+i) := by
  by_cases hd : dim=0
  · subst dim
    have hq0 : q=0 := by simpa using hq
    simp [repack,ne_of_lt hn,hn,hq0,lowMask,Nat.one_shiftLeft,Nat.testBit_and,
      Nat.testBit_two_pow_sub_one,hi]
  · have h := packDown_bit dim old new v dim hn.le le_rfl 0 q i (by simp) hq hi
    simpa [repack,ne_of_lt hn,hn,hd] using h
theorem project_bit_any (N k v i q : ℕ) (b : Bool)
    (hi : i<2^k) (hq : q<2^(N-(k+1))) :
    (projectBit N k b v).testBit (q*2^k+i) =
      v.testBit (q*(2*2^k)+b.toNat*2^k+i) := by
  have hp : 2^k<2*2^k := by
    have hp : 0<2^k := by positivity
    omega
  cases b with
  | false =>
    simpa [projectBit] using pack_down_read _ _ _ v q i hp hq hi
  | true =>
    simpa [projectBit,Nat.testBit_shiftRight,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      using pack_down_read _ _ _ (v >>> 2^k) q i hp hq hi
theorem join_bound (a b A B : ℕ) (ha : a<A) (hb : b<B) : a*B+b<A*B := by
  calc a*B+b < a*B+B := by omega
       _ = (a+1)*B := by ring
       _ ≤ A*B := Nat.mul_le_mul_right _ ha
def traceAddress (n o q z : ℕ) := (z*2^n+q)*2^o+z
theorem double_project (n o q z v : ℕ) (b : Bool) (hq : q<2^n) (hz : z<2^o) :
    (projectBit (n+2*(o+1)-1) o b (projectBit (n+2*(o+1)) (n+2*(o+1)-1) b v)).testBit
      (traceAddress n o q z) = v.testBit (traceAddress n (o+1) q (z+b.toNat*2^o)) := by
  let N:=n+2*(o+1)
  let a:=z*2^n+q
  have ha : a<2^(o+n) := by rw [pow_add];exact join_bound _ _ _ _ hz hq
  have hh : a < 2^(N-1-(o+1)) := by
    rwa [show N-1-(o+1)=o+n by dsimp [N];omega]
  have hb : b.toNat*2^o+z<2*2^o := by
    cases b <;> simp_all <;> omega
  have idx : a*(2*2^o)+b.toNat*2^o+z < 2^(N-1) := by
    have h := join_bound a (b.toNat*2^o+z) (2^(o+n)) (2*2^o) ha hb
    have e : 2^(o+n)*(2*2^o) = 2^(N-1) := by
      rw [←Nat.pow_succ',←pow_add]
      congr 1;dsimp [N];omega
    simpa only [e,Nat.add_assoc] using h
  have t := project_bit_any (N-1) o (projectBit N (N-1) b v) z a b hz hh
  have h := project_bit_any N (N-1) v (a*(2*2^o)+b.toNat*2^o+z) 0 b idx (by positivity)
  simp only [Nat.zero_mul,Nat.zero_add] at h
  change _ = _ at t
  change (projectBit (N-1) o b (projectBit N (N-1) b v)).testBit (a*2^o+z) = _
  rw [t,h]
  congr 1
  have ex : N-1 = n+o+o+1 := by dsimp [N];omega
  simp only [traceAddress,ex,pow_add,pow_one,a]
  ring
theorem plane_map_read (ps : List ℕ) (f : ℕ→ℕ) (i j : ℕ)
    (h : ∀ p,(f p).testBit i = p.testBit j) :
    planeValue (ps.map f) i = planeValue ps j := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,planeValue,ih,h]
theorem trace_value (e d o q : ℕ) (ps : List ℕ) (hq : q<2^(e+d)) :
    planeValue (traceOuter e d o ps) q =
      ∑ z ∈ Finset.range (2^o), planeValue ps (traceAddress (e+d) o q z) := by
  induction o generalizing ps with
  | zero => simp [traceOuter,traceAddress]
  | succ o ih =>
    let N := e+d+2*(o+1)
    let side := fun b v => projectBit (N-1) o b (projectBit N (N-1) b v)
    change planeValue (traceOuter e d o (addLayers (ps.map (side false)) (ps.map (side true)) 0)) q = _
    rw [ih]
    have add (i : ℕ) := addLayers_value (ps.map (side false)) (ps.map (side true)) 0 i (by simp)
    simp_rw [add]
    simp only [Nat.zero_testBit,Bool.toNat_false,Nat.add_zero]
    conv_rhs => rw [show 2^(o+1)=2^o+2^o by rw [pow_succ];omega,Finset.sum_range_add]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have h := Finset.mem_range.mp hz
    have left := plane_map_read ps (side false) _ _ (fun v => double_project (e+d) o q z v false hq h)
    have right := plane_map_read ps (side true) _ _ (fun v => double_project (e+d) o q z v true hq h)
    rw [left,right]
    simp [Nat.add_comm]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleBitDP
open OMA.ShuffleColumns OMA.ShuffleUpper OMA.ShuffleSparse
def cell (b : Bit) (last cap : ℕ) (y : List Bit) (a c d : ℕ) : ℕ :=
  if last+2 < y.length || cap < last+2-y.length then 0 else
    ((a <<< (3*b.val*2^(last-y.length))) |||
      (if y.head? = some b then c <<< (b.val*2^(last-y.tail.length)) else 0)) |||
      (if y.take 2 = [b,b] then d else 0)
def table : List Bit → (y : List Bit) → ℕ → Array ℕ
  | [],y,_ => Array.ofFn (fun (i : Fin (y.length+1)) => if i.val=y.length then 1 else 0)
  | b::bs,y,cap =>
    let prev := table bs y cap
    Array.ofFn (fun (i : Fin (y.length+1)) =>
      cell b (2*bs.length) cap (y.drop i.val) (prev.getD i.val 0)
        (prev.getD (i.val+1) 0) (prev.getD (i.val+2) 0))
def bits (bs y : List Bit) : ℕ := (table bs y (2*bs.length-y.length)).getD 0 0
end OMA.ShuffleBitDP
end
section
namespace OMA.ShuffleBitDP
open OMA.ShuffleColumns OMA.ShuffleUpper
theorem mergeSize {x y w : List Bit} (h : Merge x y w) :
    x.length+y.length=w.length := by
  induction h with
  | nil => rfl
  | left _ _ ih => simp only [List.length_cons]; omega
  | right _ _ ih => simp only [List.length_cons]; omega
private theorem packed_linear (x : List Bit) (a : ℕ) :
    packed x a = a*2^x.length + packed x 0 := by
  induction x generalizing a with
  | nil => simp [packed]
  | cons b x ih =>
    change packed x (2*a+b.val) = a*2^(x.length+1) + packed x (2*0+b.val)
    rw [ih (2*a+b.val),ih (2*0+b.val),pow_succ]
    ring
theorem raw_cons (b : Bit) (x : List Bit) :
    packed (b::x) 0 = b.val*2^x.length+packed x 0 := by
  change packed x (2*0+b.val)=_
  rw [Nat.mul_zero,Nat.zero_add,packed_linear]
theorem rawBound (x : List Bit) : packed x 0 < 2^x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
    rw [raw_cons,List.length_cons,pow_succ]
    have hb := b.isLt
    have hc : b.val=0 ∨ b.val=1 := by omega
    rcases hc with h|h <;> simp [h] <;> omega
theorem raw_twice (b : Bit) (x : List Bit) :
    packed (b::b::x) 0 = 3*b.val*2^x.length+packed x 0 := by
  rw [raw_cons,raw_cons,List.length_cons,pow_succ]
  ring
end OMA.ShuffleBitDP
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleBitDP
def index (L : ℕ) (x y : List Bit) := packed x 0 * 2^L + packed y 0
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleBitDP
def Fits (p e : ℕ) : List Bit → Prop
  | [] => True
  | b::x => hit p e x.length b=true ∧ Fits p e x
theorem fits_of_word (x : List Bit) (e full : ℕ) (h : full%2^x.length=packed x 0) :
    Fits (full/2^e) e x := by
  induction x with
  | nil => trivial
  | cons b x ih =>
    rw [List.length_cons,raw_cons] at h
    have tail : full%2^x.length=packed x 0 := by
      have hh := congrArg (fun z => z%2^x.length) h
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega)), Nat.mul_add_mod',Nat.mod_eq_of_lt (rawBound x)] at hh
      exact hh
    refine ⟨?_,ih tail⟩
    by_cases small : x.length<e
    · simp [hit,small]
    have d : e+(x.length-e)=x.length := by omega
    have hh := congrArg (fun z => z/2^x.length) h
    rw [pow_succ, Nat.mod_mul_right_div_self, Nat.mul_comm b.val, Nat.mul_add_div (by positivity),Nat.div_eq_of_lt (rawBound x),Nat.add_zero] at hh
    simp [hit,small,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,d,hh]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleBitDP
private theorem tileMod (a k r e : ℕ) (hr : r<2^k) :
    (a*2^k+r)%2^e=(a*2^k)%2^e+r%2^e := by
  by_cases leq : e≤k
  · have dv : 2^e∣a*2^k := dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ leq) _
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.zero_add,Nat.mod_mod]
  · have hk : k≤e := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
    have p : 0<2^s := by positivity
    have lr : r<2^s*2^k := by calc
      r < 2 ^ k := hr
      _ ≤ 2 ^ s * 2 ^ k := Nat.le_mul_of_pos_left _ p
    have hm := Nat.mod_lt a p
    have ub : (a%2^s)*2^k+r<2^s*2^k := by
      have h := Nat.mul_le_mul_right (2^k) (show a%2^s+1≤2^s by omega)
      rw [Nat.add_mul,one_mul] at h
      omega
    rw [pow_add,Nat.mul_comm (2^k) (2^s),Nat.add_mod,Nat.mul_mod_mul_right,Nat.mod_eq_of_lt lr,Nat.mod_eq_of_lt ub]
private theorem tileGet {n i : ℕ} (f : Fin n → ℕ) (hi : i<n) :
    (Array.ofFn f).getD i 0 = f ⟨i,hi⟩ := by simp [Array.getD,Array.size_ofFn,hi]
private theorem tileShift {mask pos : ℕ} (d : ℕ) (h : mask.testBit pos=true) :
    (mask <<< d).testBit (d+pos)=true := by simp [Nat.testBit_shiftLeft,h]
def tileIndex (e f : ℕ) (x y : List Bit) := (packed x 0%2^e)*2^f+(packed y 0%2^f)
theorem twinTable_covers (bs : List Bit) (J L e p f q : ℕ) {x y : List Bit}
    (hm : Merge x y (ambient bs)) (hx : x.length≤J) (hy : y.length≤L) (hf : Fits p e x) (hg : Fits q f y) :
    ((twinTable bs J L e p f q).getD x.length 0).testBit (tileIndex e f x y)=true := by
  induction bs generalizing x y with
  | nil =>
    cases hm
    rw [twinTable,tileGet _ (by simp)]
    simp [tileIndex,packed]
  | cons b bs ih =>
    have len := mergeSize hm
    simp only [ambient_length,List.length_cons] at len
    have rr : 2*bs.length+2-x.length=y.length := by omega
    have hk : ¬2*bs.length+2<x.length := by omega
    have hl : ¬L<y.length := by omega
    rw [twinTable,tileGet _ (by omega)]
    simp only [rr,hk,hl,decide_false,Bool.false_or,Bool.false_eq_true,if_false,twinCell,Nat.testBit_or]
    rcases merge_pair.mp hm with ⟨u,hu,rfl⟩ | ⟨v,rfl,(⟨u,hu,rfl⟩ | ⟨z,rfl,hz⟩)⟩
    · have huc : u.length≤J := by simp only [List.length_cons] at hx;omega
      have hf0 := hf.2.1
      have hf1 := hf.1
      have hh := tileShift ((3*b.val*2^u.length%2^e)*2^f) (ih hu huc hy hf.2.2 hg)
      have eq : tileIndex e f (b::b::u) y= (3*b.val*2^u.length%2^e)*2^f+tileIndex e f u y := by
        simp only [tileIndex,raw_twice,tileMod _ _ _ _ (rawBound u)];ring
      simp only [List.length_cons,show 2≤u.length+1+1 by omega,if_true,
        show u.length+1+1-2=u.length by omega,show u.length+1+1-1=u.length+1 by omega,hf0,show hit p e (u.length+1) b=true from hf1,decide_true,Bool.true_and,Bool.and_true,if_true,eq,hh,Bool.true_or]
    · have huc : u.length≤J := by simp only [List.length_cons] at hx;omega
      have hvc : v.length≤L := by simp only [List.length_cons] at hy;omega
      have hf0 := hf.1
      have hg0 := hg.1
      have hh := tileShift ((b.val*2^u.length%2^e)*2^f+(b.val*2^v.length%2^f)) (ih hu huc hvc hf.2 hg.2)
      have eq : tileIndex e f (b::u) (b::v)= (b.val*2^u.length%2^e)*2^f+(b.val*2^v.length%2^f)+tileIndex e f u v := by
        simp only [tileIndex,raw_cons,tileMod _ _ _ _ (rawBound u),tileMod _ _ _ _ (rawBound v)];ring
      simp only [List.length_cons,show 1≤u.length+1 by omega,show 1≤v.length+1 by omega,
        true_and,if_true,Nat.add_sub_cancel,hf0,hg0,decide_true,Bool.true_and,Bool.and_true,if_true,eq,hh,Bool.or_true,Bool.true_or]
    · have hzc : z.length≤L := by simp only [List.length_cons] at hy;omega
      have hg0 := hg.2.1
      have hg1 := hg.1
      have hh := tileShift (3*b.val*2^z.length%2^f) (ih hz hx hzc hf hg.2.2)
      have eq : tileIndex e f x (b::b::z)=3*b.val*2^z.length%2^f+tileIndex e f x z := by
        simp only [tileIndex,raw_twice,tileMod _ _ _ _ (rawBound z)];ring
      simp only [List.length_cons,show 2≤z.length+1+1 by omega,if_true,
        show z.length+1+1-2=z.length by omega,show z.length+1+1-1=z.length+1 by omega,hg0,show hit q f (z.length+1) b=true from hg1,decide_true,Bool.and_true,if_true,eq,hh,Bool.or_true]
theorem twin_covers (bs : List Bit) (e f : ℕ) {x y : List Bit} (h : Merge x y (ambient bs)) :
    (twin bs x.length y.length e (packed x 0/2^e) f (packed y 0/2^f)).testBit (tileIndex e f x y)=true :=
  twinTable_covers bs x.length y.length e _ f _ h le_rfl le_rfl
    (fits_of_word x e _ (Nat.mod_eq_of_lt (rawBound x)))
    (fits_of_word y f _ (Nat.mod_eq_of_lt (rawBound y)))
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleRaw
def tracedTile (bs : List Bit) (e d o D p : ℕ) :=
  traceOuter e D o [twin bs (o+e) (d+o) (o+e) 0 (D+o) p]
theorem split_pack (q z D o : ℕ) (hz : z<2^o) :
    (q*2^o+z)/2^(D+o)=q/2^D ∧
    (q*2^o+z)%2^(D+o)=q%2^D*2^o+z := by
  let base:=2^(D+o)
  let rest:=q%2^D*2^o+z
  have hr : rest < base := by
    dsimp [rest,base]
    rw [pow_add]
    exact join_bound _ _ _ _ (Nat.mod_lt _ (by positivity)) hz
  have he : q*2^o+z = q/2^D*base+rest := by
    dsimp [base,rest]
    conv_lhs => lhs;lhs;rw [←Nat.mod_add_div q (2^D)]
    rw [pow_add]
    ring
  change _ / base = _ ∧ _ % base = rest
  rw [he,Nat.mul_comm (q/2^D) base,Nat.mul_add_div (by dsimp [base];positivity),Nat.div_eq_of_lt hr,
    Nat.add_zero,Nat.mul_comm base (q/2^D),Nat.mul_add_mod',Nat.mod_eq_of_lt hr]
  trivial
theorem near_tile_entry (bs : List Bit) (e d o D : ℕ) (r : Word e) (q : Word d) :
    nearNat (ambient bs) o (List.ofFn r) (List.ofFn q) ≤
      planeValue (tracedTile bs e d o D (packed (List.ofFn q) 0 / 2^D))
        (packed (List.ofFn r) 0*2^D+packed (List.ofFn q) 0%2^D) := by
  let R:=packed (List.ofFn r) 0
  let Q:=packed (List.ofFn q) 0
  let original:=twin bs (o+e) (d+o) (o+e) 0 (D+o) (Q/2^D)
  have hr : R<2^e := OMA.ShuffleRaw.rawBound r
  have hidx : R*2^D+Q%2^D < 2^(e+D) := by
    rw [pow_add]
    exact join_bound _ _ _ _ hr (Nat.mod_lt _ (by positivity))
  let weight := fun Z => planeValue [original] (traceAddress (e+D) o (R*2^D+Q%2^D) Z)
  have cmp (z : Word o) : natPair (ambient bs) (List.ofFn z++List.ofFn r)
      (List.ofFn q++List.ofFn z) ≤ weight (packed (List.ofFn z) 0) := by
    let Z:=packed (List.ofFn z) 0
    have hz : Z<2^o := OMA.ShuffleRaw.rawBound z
    have hx : Z*2^e+R <2^(o+e) := by rw [pow_add];exact join_bound _ _ _ _ hz hr
    by_cases hm : (List.ofFn z++List.ofFn r,List.ofFn q++List.ofFn z)∈biparts (ambient bs)
    · have h := twin_covers bs (o+e) (D+o) (mem_biparts.mp hm)
      simp only [List.length_append,List.length_ofFn,tileIndex,raw_append] at h
      change (twin bs (o+e) (d+o) (o+e) ((Z*2^e+R)/2^(o+e)) (D+o)
        ((Q*2^o+Z)/2^(D+o))).testBit
          (((Z*2^e+R)%2^(o+e))*2^(D+o)+(Q*2^o+Z)%2^(D+o))=true at h
      obtain ⟨hd,hmod⟩:=split_pack Q Z D o hz
      rw [Nat.div_eq_of_lt hx,hd,Nat.mod_eq_of_lt hx,hmod] at h
      have ex : traceAddress (e+D) o (R*2^D+Q%2^D) Z =
          (Z*2^e+R)*2^(D+o)+(Q%2^D*2^o+Z) := by simp only [traceAddress,pow_add];ring
      change original.testBit _=true at h
      change natPair _ _ _ ≤ weight Z
      simp only [natPair,hm,if_true,weight,planeValue,ex,h]
      decide
    · simp [natPair,hm]
  change _ ≤ planeValue (traceOuter e D o [original]) (R*2^D+Q%2^D)
  rw [trace_value _ _ _ _ _ hidx]
  apply le_trans (Finset.sum_le_sum (fun z _ => cmp z))
  simpa only [←span_range] using word_bound o weight
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleRaw
def traceInner (d e : ℕ) : ℕ → List ℕ → List ℕ
  | 0,ps => ps
  | o+1,ps =>
    let N := d+e+2*(o+1)
    let side := fun b v => projectBit (N-1) (e+o) b (projectBit N (e+2*o+1) b v)
    traceInner d e o (addLayers (ps.map (side false)) (ps.map (side true)) 0)
def innerAddress (e o q r z : ℕ) := ((q*2^o+z)*2^o+z)*2^e+r
theorem inner_double (d e o q r z v : ℕ) (b : Bool)
    (hq : q<2^d) (hr : r<2^e) (hz : z<2^o) :
    (projectBit (d+e+2*(o+1)-1) (e+o) b (projectBit (d+e+2*(o+1)) (e+2*o+1) b v)).testBit
      (innerAddress e o q r z) = v.testBit (innerAddress e (o+1) q r (z+b.toNat*2^o)) := by
  let N := d+e+2*(o+1)
  let rest:=z*2^e+r
  let upper:=q*2^o+z
  let middle:=z*(2*2^(e+o))+b.toNat*2^(e+o)+rest
  have restSmall : rest<2^(e+o) := by
    rw [add_comm e o,pow_add]
    exact join_bound _ _ _ _ hz hr
  have upperSmall : upper<2^(N-1-(e+o+1)) := by
    rw [show N-1-(e+o+1)=d+o by dsimp [N];omega,pow_add]
    exact join_bound _ _ _ _ hq hz
  have bSmall : b.toNat<2 := by cases b <;> decide
  have hmid := join_bound _ _ _ _ bSmall restSmall
  have hmain := join_bound _ _ _ _ hz hmid
  have midSmall : middle<2^(e+2*o+1) := by
    have eq : 2^o*(2*2^(e+o))=2^(e+2*o+1) := by
      rw [←Nat.pow_succ',←pow_add]
      congr 1;omega
    simpa only [middle,eq,add_assoc] using hmain
  have t := project_bit_any (N-1) (e+o) (projectBit N (e+2*o+1) b v) rest upper b restSmall upperSmall
  have h := project_bit_any N (e+2*o+1) v middle q b midSmall
    (by simpa only [show N-(e+2*o+1+1)=d by dsimp [N];omega] using hq)
  have ex₀ : innerAddress e o q r z=upper*2^(e+o)+rest := by
    simp only [innerAddress,upper,rest,pow_add];ring
  have ex₁ : upper*(2*2^(e+o))+b.toNat*2^(e+o)+rest=q*2^(e+2*o+1)+middle := by
    simp only [upper,middle,show 2*o=o+o by omega,pow_add,pow_one];ring
  rw [ex₀,t,ex₁,h]
  congr 1
  simp only [innerAddress,middle,rest,show 2*o=o+o by omega,pow_add,pow_one]
  ring
theorem trace_inner_value (d e o q r : ℕ) (ps : List ℕ) (hq : q<2^d) (hr : r<2^e) :
    planeValue (traceInner d e o ps) (q*2^e+r) =
      ∑ z ∈ Finset.range (2^o), planeValue ps (innerAddress e o q r z) := by
  induction o generalizing ps with
  | zero => simp [traceInner,innerAddress]
  | succ o ih =>
    let N:=d+e+2*(o+1)
    let side:=fun b v => projectBit (N-1) (e+o) b (projectBit N (e+2*o+1) b v)
    change planeValue (traceInner d e o (addLayers (ps.map (side false)) (ps.map (side true)) 0)) _=_
    rw [ih]
    have add (i : ℕ) := addLayers_value (ps.map (side false)) (ps.map (side true)) 0 i (by simp)
    simp_rw [add]
    simp only [Nat.zero_testBit,Bool.toNat_false,Nat.add_zero]
    conv_rhs => rw [show 2^(o+1)=2^o+2^o by rw [pow_succ];omega,Finset.sum_range_add]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have h := Finset.mem_range.mp hz
    have left := plane_map_read ps (side false) _ _ (fun v => inner_double d e o q r z v false hq hr h)
    have right := plane_map_read ps (side true) _ _ (fun v => inner_double d e o q r z v true hq hr h)
    rw [left,right]
    simp [Nat.add_comm]
def innerTile (bs : List Bit) (e d o D p : ℕ) :=
  traceInner D e o [twin bs (d+o) (o+e) (D+o) p (o+e) 0]
theorem near_tile_inner (bs : List Bit) (e d o D : ℕ) (r : Word e) (q : Word d) :
    nearNat (ambient bs) o (List.ofFn r) (List.ofFn q) ≤
      planeValue (innerTile bs e d o D (packed (List.ofFn q) 0 / 2^D))
        ((packed (List.ofFn q) 0%2^D)*2^e+packed (List.ofFn r) 0) := by
  let R:=packed (List.ofFn r) 0
  let Q:=packed (List.ofFn q) 0
  let original:=twin bs (d+o) (o+e) (D+o) (Q/2^D) (o+e) 0
  have hr : R<2^e := OMA.ShuffleRaw.rawBound r
  let weight := fun Z => planeValue [original] (innerAddress e o (Q%2^D) R Z)
  have cmp (z : Word o) : natPair (ambient bs) (List.ofFn z++List.ofFn r)
      (List.ofFn q++List.ofFn z) ≤ weight (packed (List.ofFn z) 0) := by
    let Z:=packed (List.ofFn z) 0
    have hz : Z<2^o := OMA.ShuffleRaw.rawBound z
    have hx : Z*2^e+R <2^(o+e) := by rw [pow_add];exact join_bound _ _ _ _ hz hr
    by_cases hm : (List.ofFn z++List.ofFn r,List.ofFn q++List.ofFn z)∈biparts (ambient bs)
    · have h := twin_covers bs (D+o) (o+e) (mem_biparts.mp hm).swap
      simp only [List.length_append,List.length_ofFn,tileIndex,raw_append] at h
      change (twin bs (d+o) (o+e) (D+o) ((Q*2^o+Z)/2^(D+o)) (o+e) ((Z*2^e+R)/2^(o+e))).testBit
        (((Q*2^o+Z)%2^(D+o))*2^(o+e)+(Z*2^e+R)%2^(o+e))=true at h
      obtain ⟨hd,hmod⟩:=split_pack Q Z D o hz
      rw [Nat.div_eq_of_lt hx,hd,Nat.mod_eq_of_lt hx,hmod] at h
      have ex : innerAddress e o (Q%2^D) R Z = (Q%2^D*2^o+Z)*2^(o+e)+(Z*2^e+R) := by
        simp only [innerAddress,pow_add];ring
      change original.testBit _=true at h
      change natPair _ _ _ ≤ weight Z
      simp only [natPair,hm,if_true,weight,planeValue,ex,h]
      decide
    · simp [natPair,hm]
  change _ ≤ planeValue (traceInner D e o [original]) _
  rw [trace_inner_value _ _ _ _ _ _ (Nat.mod_lt _ (by positivity)) hr]
  apply le_trans (Finset.sum_le_sum (fun z _ => cmp z))
  simpa only [←span_range] using word_bound o weight
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper
def nchoose (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial*(n-k).factorial) else 0
def logCap (n : ℕ) := if n ≤ 1 then 0 else (n-1).log2+1
def classStep (b : Bit) (n s h : ℕ) : ℕ :=
  if b.val=0 || h=0 then 0 else
    nchoose (n-1) s + (if h=2 then nchoose (n-2) (s-1) else 0)
def canDrop (b : Bit) (n s h : ℕ) : Bool :=
  if b.val=1 then decide (h ≤ s) else decide (h ≤ n-s)
def classRead (old : Array ℕ) (b : Bit) (K n s m t stride h : ℕ) (transpose : Bool) : ℕ :=
  if canDrop b n s h && canDrop b m t (2-h) then
    let atPos := (n-h)*(K+1)+(s-h*b.val)
    let x := classStep b n s h
    let y := classStep b m t (2-h)
    old.getD atPos 0 <<< (if transpose then y*stride+x else x*stride+y)
  else 0
def classTable : List Bit → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Array ℕ
  | [],J,K,_,_,_,_ => Array.ofFn (fun (i : Fin ((J+1)*(K+1))) => if i.val=0 then 1 else 0)
  | b::bs,J,K,L,H,stride,tr =>
    let prev:=classTable bs J K L H stride tr
    let letters:=2*(bs.length+1)
    let ones:=2*((b::bs).count 1)
    Array.ofFn (fun (idx : Fin ((J+1)*(K+1))) =>
      let n:=idx.val/(K+1)
      let s:=idx.val%(K+1)
      let m:=letters-n
      let t:=ones-s
      if letters<n || s>n || s>ones || t>m || n-s>J-K || t>H || m-t>L-H then 0 else
      classRead prev b K n s m t stride 0 tr ||| classRead prev b K n s m t stride 1 tr |||
        classRead prev b K n s m t stride 2 tr)
def orientedClass (bs : List Bit) (J K L H : ℕ) (tr : Bool) :=
  let stride := 2^logCap (if tr then nchoose J K else nchoose L H)
  (classTable bs J K L H stride tr).getD (J*(K+1)+K) 0
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper
theorem nchoose_eq (n k : ℕ) : nchoose n k=n.choose k := by
  by_cases h : k ≤ n
  · simp [nchoose,h,Nat.choose_eq_factorial_div_factorial h]
  · simp [nchoose,h,Nat.choose_eq_zero_of_lt (by omega : n<k)]
def rankWord : List Bit → ℕ
  | [] => 0
  | b::xs => rankWord xs+b.val*nchoose xs.length (xs.count 1+1)
theorem one_cons (b : Bit) (xs : List Bit) :
    (b::xs).count 1=xs.count 1+b.val := by
  fin_cases b <;> simp [List.count_cons]
theorem rankWord_lt (xs : List Bit) : rankWord xs<xs.length.choose (xs.count 1) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [rankWord,List.length_cons,one_cons,nchoose_eq]
    fin_cases b
    · simpa using ih.trans_le (Nat.choose_le_choose (xs.count 1) (Nat.le_succ xs.length))
    · simp only [Fin.isValue,Fin.val_one,one_mul,Nat.choose_succ_succ']
      omega
theorem rank_inj {x y : List Bit} (len : x.length=y.length) (ones : x.count 1=y.count 1)
    (eq : rankWord x=rankWord y) : x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a xs ih =>
    cases y with
    | nil => simp at len
    | cons b ys =>
      have hl : xs.length=ys.length := by simpa using len
      rw [one_cons,one_cons] at ones
      rw [rankWord,rankWord,nchoose_eq,nchoose_eq] at eq
      have hx:=rankWord_lt xs
      have hy:=rankWord_lt ys
      fin_cases a <;> fin_cases b
      · exact congrArg (List.cons 0) (ih hl (by simpa using ones) (by simpa using eq))
      · simp only [Fin.isValue,Fin.val_zero,Fin.val_one,zero_mul,one_mul,Nat.add_zero] at ones eq
        rw [hl,ones] at hx
        omega
      · simp only [Fin.isValue,Fin.val_zero,Fin.val_one,zero_mul,one_mul,Nat.add_zero] at ones eq
        rw [←hl,←ones] at hy
        omega
      · have ho : xs.count 1=ys.count 1 := by simpa using ones
        exact congrArg (List.cons 1) (ih hl ho (by simpa [hl,ho] using eq))
theorem classStep_one (b : Bit) (xs : List Bit) :
    rankWord (b::xs)=classStep b (xs.length+1) (xs.count 1+b.val) 1+rankWord xs := by
  fin_cases b <;> simp [rankWord,classStep,Nat.add_comm]
theorem classStep_two (b : Bit) (xs : List Bit) :
    rankWord (b::b::xs)=classStep b (xs.length+2) (xs.count 1+2*b.val) 2+rankWord xs := by
  fin_cases b <;> simp [rankWord,classStep,one_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> congr 1 <;> omega
theorem ambient_count (bs : List Bit) : (OMA.ShuffleColumns.ambient bs).count 1=2*bs.count 1 := by
  induction bs with
  | nil => rfl
  | cons t ts hi =>
    simp only [OMA.ShuffleColumns.ambient,one_cons,hi]
    omega
theorem merge_ones {x y w : List Bit} (h : Merge x y w) :
    x.count 1+y.count 1=w.count 1 := by
  induction h with
  | nil => rfl
  | left b m ih => simp only [one_cons]; omega
  | right b m ih => simp only [one_cons]; omega
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleBitDP
def Room (J K : ℕ) (xs : List Bit) : Prop :=
  xs.length≤J ∧ xs.count 1≤K ∧ xs.length-xs.count 1≤J-K
theorem room_tail {J K : ℕ} {b : Bit} {xs : List Bit} (h : Room J K (b::xs)) : Room J K xs := by
  have hc:=List.count_le_length (a:=(1:Bit)) (l:=xs)
  simp only [Room,List.length_cons,one_cons] at h ⊢
  fin_cases b <;> simp at h <;> omega
def orientedIndex (tr : Bool) (stride : ℕ) (x y : List Bit) :=
  if tr then rankWord y*stride+rankWord x else rankWord x*stride+rankWord y
theorem replicated_count (b : Bit) (h : ℕ) (xs : List Bit) :
    (List.replicate h b++xs).count 1=xs.count 1+h*b.val := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.replicate_succ,List.cons_append,one_cons,ih]
    ring
theorem replicated_rank (b : Bit) (h : ℕ) (xs : List Bit) (hh : h≤2) :
    rankWord (List.replicate h b++xs)=
      classStep b (xs.length+h) (xs.count 1+h*b.val) h+rankWord xs := by
  interval_cases h
  · simp [classStep]
  · simpa using classStep_one b xs
  · simpa [List.replicate_succ] using classStep_two b xs
theorem drop_ok (b : Bit) (n s h : ℕ) (hs : s≤n) :
    canDrop b (n+h) (s+h*b.val) h=true := by
  fin_cases b <;> simp [canDrop] <;> omega
theorem classRead_cover (old : Array ℕ) (tr : Bool) (b : Bit) (K stride h : ℕ)
    (xs ys : List Bit) (hh : h≤2)
    (ih : (old.getD (xs.length*(K+1)+xs.count 1) 0).testBit (orientedIndex tr stride xs ys)=true) :
    let x:=List.replicate h b++xs
    let y:=List.replicate (2-h) b++ys
    (classRead old b K x.length (x.count 1) y.length (y.count 1) stride h tr).testBit
      (orientedIndex tr stride x y)=true := by
  dsimp only
  simp only [List.length_append,List.length_replicate,replicated_count]
  rw [Nat.add_comm h xs.length,Nat.add_comm (2-h) ys.length]
  unfold classRead
  rw [drop_ok _ _ _ _ (List.count_le_length ..),drop_ok _ _ _ _ (List.count_le_length ..)]
  simp only [Bool.and_self,if_true,Nat.add_sub_cancel]
  rw [orientedIndex,replicated_rank b h xs hh,replicated_rank b (2-h) ys (by omega)]
  cases tr <;> simp only [Bool.false_eq_true,if_false,if_true,orientedIndex] at ih ⊢
  all_goals
    rw [Nat.testBit_shiftLeft]
    simp only [Nat.add_mul] at *
    have comm (a b c d : ℕ) : (a+b)+(c+d)=(a+c)+(b+d) := by omega
    rw [comm]
    simpa [Array.getD] using ih
theorem class_get {n i : ℕ} (f : Fin n→ℕ) (hi : i<n) :
    (Array.ofFn f).getD i 0 = f ⟨i,hi⟩ := by simp [Array.getD,Array.size_ofFn,hi]
theorem classTable_cover (bs : List Bit) (J K L H stride : ℕ) (tr : Bool)
    {x y : List Bit} (hm : Merge x y (ambient bs)) (hx : Room J K x) (hy : Room L H y) :
    ((classTable bs J K L H stride tr).getD (x.length*(K+1)+x.count 1) 0).testBit
      (orientedIndex tr stride x y)=true := by
  induction bs generalizing x y with
  | nil =>
    cases hm
    simp [classTable,class_get,orientedIndex,rankWord]
  | cons b bs ih =>
    have ln:=mergeSize hm
    simp only [ambient_length,List.length_cons] at ln
    have ones:=merge_ones hm
    rw [ambient_count] at ones
    have xcount:=List.count_le_length (a:=(1:Bit)) (l:=x)
    have ycount:=List.count_le_length (a:=(1:Bit)) (l:=y)
    obtain ⟨hx0,hx1,hx2⟩:=hx
    obtain ⟨hy0,hy1,hy2⟩:=hy
    have hs : x.count 1<K+1 := by omega
    have hi : x.length*(K+1)+x.count 1 < (J+1)*(K+1) := join_bound _ _ _ _ (by omega) hs
    have hd : (x.length*(K+1)+x.count 1)/(K+1)=x.length := by
      rw [Nat.mul_comm x.length,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hs,Nat.add_zero]
    have hmod : (x.length*(K+1)+x.count 1)%(K+1)=x.count 1 := by
      rw [Nat.mul_add_mod',Nat.mod_eq_of_lt hs]
    have ry : 2*(bs.length+1)-x.length=y.length := by omega
    have sy : 2*(List.count 1 (b::bs))-x.count 1=y.count 1 := by omega
    rw [classTable,class_get _ hi]
    simp only [hd,hmod,ry,sy,show ¬2*(bs.length+1)<x.length by omega,
      show ¬x.count 1>x.length by omega,show ¬x.count 1>2*(List.count 1 (b::bs)) by omega,
      show ¬y.count 1>y.length by omega,show ¬x.length-x.count 1>J-K by omega,
      show ¬y.count 1>H by omega,show ¬y.length-y.count 1>L-H by omega,
      decide_false,Bool.false_or,Bool.false_eq_true,if_false,Nat.testBit_or]
    rcases merge_pair.mp hm with ⟨u,hu,rfl⟩ | ⟨v,rfl,(⟨u,hu,rfl⟩ | ⟨z,rfl,hz⟩)⟩
    · have h := ih hu (room_tail (room_tail ⟨hx0,hx1,hx2⟩)) ⟨hy0,hy1,hy2⟩
      have hh := classRead_cover _ tr b K stride 2 u y (by decide) h
      simpa only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
        show 2-2=0 by decide,Bool.or_eq_true] using Or.inr hh
    · have h := ih hu (room_tail ⟨hx0,hx1,hx2⟩) (room_tail ⟨hy0,hy1,hy2⟩)
      have hh := classRead_cover _ tr b K stride 1 u v (by decide) h
      simpa only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
        show 2-1=1 by decide,Bool.or_eq_true] using Or.inl (Or.inr hh)
    · have h := ih hz ⟨hx0,hx1,hx2⟩ (room_tail (room_tail ⟨hy0,hy1,hy2⟩))
      have hh := classRead_cover _ tr b K stride 0 x z (by decide) h
      simpa only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
        Nat.sub_zero,Bool.or_eq_true] using Or.inl (Or.inl hh)
theorem class_cover (bs : List Bit) (tr : Bool) {x y : List Bit}
    (hm : Merge x y (ambient bs)) :
    (orientedClass bs x.length (x.count 1) y.length (y.count 1) tr).testBit
      (orientedIndex tr (2^logCap (if tr then nchoose x.length (x.count 1) else nchoose y.length (y.count 1))) x y)=true :=
  classTable_cover bs _ _ _ _ _ tr hm ⟨le_rfl,le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl,le_rfl⟩
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def classPayload : ℕ → ℕ → ℕ × ℕ
  | 3,1 => (2,0x1c8a1)
  | 4,2 => (4,0x489c5c2e41)
  | 5,2 => (6,0x6888ac2885608981)
  | 6,2 => (9,0x41022c09b05d02b8262021f011a029d01)
  | 6,3 => (6,0x1f296492d)
  | 7,2 => (11,0x6a44ab4a92d489)
  | 7,3 => (18,0x520a502820560a425c09c81140a080838081c033d02110098404d80b0402ea025901)
  | 8,2 => (7,0x6ab92bb)
  | 8,3 => (19,0x1a9898a4ca5a4a933d25a4ab)
  | 8,4 => (36,0x16823409d04d02982ac0a381ec091402982340c282ec0bd06702ee027c08b817408d028e02fe07d029b008a0c7c0a380914029b01ee029b00a38096c04b8096c020f01)
  | 9,3 => (33,0x6a972a93296aa4b7293292c99aac99498922312c89498925)
  | 9,4 => (61,0x4c80be808c80a6c029d00a2c07ec02cb00a6a0082d0067600a710023202f41c98321c020f008d20094e01248023f4008a80c39008560089a00a9a00b7a01dc8023e802f4802ba40136c009cf800b54024f8030c4020dc0084f006ee00819800a02008790044300294807c340081b80108c00a458009dc0330a00ad9002af400839801704008b6800825002bac01d580204e00238401)
  | 10,3 => (21,0x1a98ab2ba4a46262932964abca592e)
  | 10,4 => (100,0x10c0878088808281720226020c097402e300832016b00af808de00a1a018d00aba009d022202520705029c0c182f2026100b1404ac024602eb0096e016300ab600a08087c03008099c02f101de0245802d602d606c80824021e0212802308024180794027500aca0086b0054a009870020a027c1c18314402e602058021e806a402c4802840c76025d0096e00b1a008270068600b6c02a180271c01b2802122002cb0094600c2700b9a0084d0057a00b0b0025a802c180764025700b960086100462009d5002160316c0268802e480235c017f8025dc008b200b9e017100b9a0084e01)
  | 10,5 => (109,0x1984c912cc4b6b2488cdf2652a267218d2d0a4c5d2dacb7d4d3eab2652a22e5210b2e309d8a9c9c2e731932252618498b9ca898b9a2222dc46bd95a271c9c7a731af5b327222231c8c2e211a226222625)
  | 11,3 => (18,0x6abcaab2bb4942acae9263ac)
  | 11,4 => (126,0x524a924952acb5226c2aaaab4a92d4b142aba4e2aabc92ac8899224a8b922104a8412c894a88a9cb8a932922698abcb2498989922df88c589c2ac8c9722648b9bba4b222248926211227092cca22a7230b2d492a2a7211cac8899c842489a225)
  | 11,5 => (206,0x52282a82e87898922c0b1021605e0a42a408681982f408a0a70232070102cc0c6826c09c808fc06502a82da028d012602ad008f8085403068081c02a1013a02eb00b780b58162a2cba08f026c1140960a1020a0430226024b21c2282b82f85e099024c62b091024202ae06302b821a022701dc09b402f40ac80c8c0b08091404880ac402a202ea05a08a08a8099819c0af8098c0827409a80814045808fc021e02b205a08d80a102182c409681c9409f80c541f1022900b5407502e822300b8405480bcc02ce028700cde07690083601aa024b8028b00a0c071a09903261f811cd40b180c42076e022d0184088c02da02c603221d13022c08f80ac40231806780b302c30097e011300a62009bc023980308407d700bfc049c02b6802f9008ea0174085024300a3406880b840290c2c0a080b440249804dc022e8028f0088e01f40a5c0247008e808cc031a81d14020c805a8085600924027b00c0c1c36023e020d0080a0182020e8027900aec047020b00894022202aa028c1)
  | 12,4 => (123,0x6aabcaab2ba782a62aacaec42acae84362aaba912496a925adf092ab92ba530b8aaad2912cb52ac894884a84292d9322688abcadacabcaa54a92dac50aae938aa5aa4b6884f2b688aac496b18aa5ac4ee)
  | 12,5 => (240,0x1b8f3ca5ca5aafa932964a933eb6caad40f2bbba932baa933e964ab23a10e8eea88e8af2924ca59112dca5aafa48993266989226bd7ca94a8b2462b92b94c2e29259122688a932922698924c496918a4b688a96aed2d4ff6bf5f22a64ca94a9f266bf548a94b889f18eb958ed2b6bd55226b2dd6b913ac4b64c89a62488c5f2252e2cb3125ac62b2252624b64aa933d22688b754d3eadac92daa4e)
  | 12,6 => (398,0x698a8a962224be08b02341382708f0284148294088942b1c6210cc8e0ad020606e0bc2dc09481140a080920be0cb089021a05e09680ae0aa1a250988b024c09506d0224085809881ac0b2809889cb1208102740a9055024a02631c2d823c085809081dc089022a0215013202bb009d021a033a0a3808a404c80b64024602d604902f828e02e20498096c0290c1409580b28090c06080b2c024a021b015c084c025202498b9c2210cc9c22409d07c2108902ac1482dc08102840c782f82b4148216021c0b61caccbc18a43160a42b8442d82882f0cf32c920ab0202045024823202a6057020d009502060336089808c81c4091402fc0a18178248232025207102fa0210c782c40a08080404c808ec022202e204702be02420270a20c08214088817824202c40970309c90b425c098811c0ad8080809d8128206020602d0a20b468ac2e2340950254106027409080a3810202070084211cccf8284086808f8106020500a43220ab028409880a3815202ac085402bb01a60238802a408f80c0c0b8809940548083a009b8082404680ad02290099404c80bdc02b8308808f4024300adc0404021e802c6028b016202db0086402cb72cb09e0ba0830760b302583020be0f0b089472e0870246026e07f021700a20cc40b1809280b18122023300a5026a040808ac024202cc90b61cd09b02882940b28081c06080b702bb008e2010d00a060092808140333025b00bdc07e8099e0085c027f015a021602d90083a01450099e00b60c42026700b2c021e804ec02f5008cc0208806d8088a00b0402d82ac0cf8256023d01c4099c02c6029e031473608b021300b6c06f8088a008ac02a10106029100a14026c08f80bf06a0b60b580824061809fc02f0c5c0a78086c028b01e202088026a0243017602a10081c02ccd08b072208f80a502520219014202c100908081c04180a14024500a20a502fc1d0bf02fc0961)
  | 13,4 => (73,0x1ab8aae4aeca0aab2ba183bb0aaea92ab9125a5f092c92bacc310aae4a59442acae563ae2ab92ba490aea42965616462ba84128)
  | 13,5 => (357,0x14b2dc4b2264c89aca925caf2b2264c99a62a4caa2688aa183abc0aaf2b2d912dac4a463cac899322688a932922688aa62b92bb30d8ae44b6884f2b688aacae938aec4d8b8a941222271222664c89a22488a94d226abd262e52a62e52e2ca9aa5f2e52e2c931029712daafac88c4b6b2488c5d2268892c8ed8e88eabe5aa23232226742262e52a62e52a2de8b94f266a9722a231cab89c48a426211afde89c72b09889c492dcab22526142925a4e3262a72aa2512270b26312a251cac22226422672a18488a9c942c89b29297297298b9908a94a888a9afdf2e521088b48ed8ed296ab7adb2cb4a8a2226462e52e2c98c498b9c942222332272618a22a7230b226c912ca499a6222410ada22c89abc)
  | 13,6 => (769,0x6a4222222de82c82d09609208e1d821820c08905209302aabc142940ba0be0b60b21a408502c40bd051023202a2a72cb0ba08502241040a7022318b4262f0bc2d1140be08209d80a780aa811a024c0b78088c043808fc0250860921ce270cc850286029a06302b82a6020d01c408f4028822c0cd09f02a6041020100be0b610c0ad02040a280a680a881d2027e075d00b1c04e40246802f82a87430c4e0282073100954048c0724802d87be41fd80b50276028a06680bd025100ba40738093a00a1022603320b580b04053808ca009080a4813a020a02a100b8c04e40255802c87b1e074900834028101e6024e8025a022701d40a0c024a06c18b208e0820bc2d1d82582f82141782640b209e1c10c709e0ae0b61a8264094328821d81704312308c2513082084332e743c5087026825c095025411e029c090809f81fc080402e82987430c1e02d41f480be81aa02cd00ae1eef07b2021c0b502f410a024c0b48093c04e80b4402e826c0c18222020301a409d4029c084811202d40904026701a20201802a87b06071900a78089c05d80b9c020e02d606d025700858092dc4c50b20be08307a0ab02b87b70aa0f0934b9cb0b60bf020e06f028e02887bbc0ac80a1021a05d02d202d82ac15c0b5808b02b18861c22182e2a2682782684502f82f0804021d00894050809f0239009dc04e80a44021820c09107020a20c10bb026d00a7c05680a1028b00816019a022f802bc09580c1c0a580acc0408081e00888083812c0bd0224087c022d008c40634022101fb402468069407c08020c0b21d1431d80be81d94029f015901d72008107b06071f0083c028d00aec0664020101e9c026c8072c072e400b68094c030480bdc028a805f4022d4009dc0204807d80a781cba009b201cd01c250026c1ef581c32008a600a6a01ff008f90028f0094201d602708028100a8bc23871c228338b20a680ba813c0960a48084c0610233009c808040335021a021701640974024e02fc1cca8ccf090ae0ca40aa080811821202d40be0cdce2e2b4087c0247017202ac0aa40219806e8097600af80914030380a6402b7013700ac2008e402c5010202ac0a7c02bf013b0091600960cd4086c02df008e2018500a860093c0212804d808120093c028828c0cf8226025f019409fc021f009680c11c6829825e0287012202f3008a402b3011c0864021300a6097027849021a025408ac0233008cc0754025501c760099e01cf01fba0099073c1b3d1ef781cf40577402078069407be8077c1595b81e0c073b00b8c02078042a0093c078f80228c011c8079b400bc8099403078087600b1a018d009210028f0085e01cf01d240563200ada019b01ccd0072e056de4078180769802e08049e0095d002df00a72018d01c310020c802509c5367b4c08e81dd80a48166024f01c581e5541d881d21067b70b21c3202aa07cf00be405dc07798073205655b01d2601e34020e805b40294802ca029b014f01e2a009140231ef61c981d3209e809702740ae80b4819a02fc08f200a3a011300b46008980b580c8c09b402858041c02f08021300944065809b80962009e6010780200c008f0649a02db0091a00a820104802cb802b7009d201ee0284802fb00a2099032a09580ac407b02db009bc028e03047220b6085402208075809e600a7c023d807d02db00b1c02140bb025c1640a702a100b1405940248802b87b1a025700aec02378064c02d08020f00b8c05540289802630098c482cc1cf82ba02cc08c8085404c8081e008c8081404580bdc02bb008a08d027c1b08380bd0291)
  | 14,4 => (48,0x1aaaf2aacae9e0aaf2aacaec42acaed8e960ec502aacaec42acaed8ecc2d82bb63bd0a8)
  | 14,5 => (232,0x76318290f3b63bbe02b83a1300ad8942925ca49329644a989849312592af2964a2202a93296d250a4ca5912616530b60a59585968843e2ae2be3a925ca4932964bd2d4fd6bfe92cc4b6b2fdaffadb2ab5034e96bfea4caeaa5affa592c8aed8e98affbaa22f0aab2ba4a98f292cc4b6b2a5cadb2a43a682ac4b6b13cadb2f2bad8ec182932964a96abe96cba3b63a62abeea889c2ba4f296caaa363b1250eabc24c8)
  | 14,6 => (1178,0x1b0ac2909c48b2ab0b42d1a2cb42f122f14ad88432e82f82d8442624ba08502241d0a885023c1708b02ca884712232b8be083044222f82241308b02a250cc842d8488102a226a92c2d0ac271540830208214085021c12c09209f02a41982cc04cc288302f09a09a09a11408a08b024c1682740ab218bc228238460a60aca62b081020c0be15408302f09b80b68082c04e809b02170097c04e809dc0258214091073c268338af02e6021b010a021c0854026d012e02b1009b020e032e08d808ac063027100ab029c190820842c40b502ec13a026c09980ab81dc0bf809889cb0e09b02c40b706702520223042a827408b8091812a0244084c0281013602db008f02dc0c7825a026301bc0b0402dc080814821828202a204e8083c02633c28c0bf027606f02790093020e06c21a02d82c210a382582584892a38268288442c9a0a61e2882382f82241cd0960ce2e2f8224110b2f822c1308f021829830c2908b0689102b0a8c40489cb0920ce24b420852ab0821c820b42583042a2587268250b1e04ce2ae6b8b8a10c9a0a20a217084222840af02e4178290af020a05a081809208502441cf09a0ce28409880ac81cc0ba0ac808a4042809a402440b9032608680bd816408ec028c09f0788c2623c09302641cc0830206023a057027e0222d22c2e823409304702e40b328920950216022e041808702a60239010a028d008b02c40c6823a022d01940a1402bc0bb0460b424a026604280b48088cb09902f409c81b409ac025408381908180b609262e708a8c4b89502841308891028c190a702440b903260920b905c20e02f82d063904b8c882a2a848ae0a60a922a8423c0970742e21a024e04e099808702bc0c6821a02c6059023d00a702bc1e2a2a40b10590226024ca2882c409381840894023c0b904427c0aa0b210c62b0a904c2ac0a102d0cf1249422c110a3020409f072582582488b9292c2d0a42717408d0228224089022c15409e0a902cc1b82f40a92bc142cc0ba08b022408907702140808087814c092809889cb1c2e8214089041028c0b308a42d0870224085065024c08e081c023f0097406080af026500afc05e80b5c026822c09707020a20c10b902250093c049808f023f00a9c05480bc4028408880cd8252025901ac0a9402cc0af05d02cc0ba082c0225008f407b809381e0c02f90119008ce00ae08e1ca308809481c34022501ce02bd008e1ecd074e022202ce02f607380bf027f0085601d60266802ec09c80c240834020180578094a009d80ac811202940a0402b3011900876008a1ee107ea02e6025d01a6023d8023e0207014408d4020606c08aa0bc2f0bc2f1a82082c82f84e08b0298228728c108a09609a1482040b8c2251d83ca32a8a8b9a250a8ca2743c30be08a09502540970438095022e025e06702ae02a8238728c0e02e41f080b8816a0277008a1ec90232020c0af02dc1dc08502c6023b0102028d00b2093033c2f40ba81440914025c0a9075025c086402330166029300860c4c0a0808880a981020285009f024604302da025c0a972c62382582685208502287b62f170e89ce22824409504902ec0bc7b2408b80b609907208f808a08306a09080961c48472842cbc25c09b025c19c093023824900a0c02ab019e02d40a6c020580668084200be0ad0206072608d032c24602a700bbc06380a902b7008ae01ca02638021e02b2031b02e60204804b808f60098809181940bd020c096c027300a54061c02ee07e500942016701e5a00b20921ca30c80a681ca4024f010500be402487b441dd8092402b300bc40614029a078b0092e016301fa200af80904033f02b9009a6012700bf2009040291017e021202e70087a016701e0600aa1ec681d8402bd008d6016f0080b0022900b9404580bc402f202108609a1c90920ce2d82ca020d012c08a0ad80874057023500a68088c03008082808d4051026f009680af0732a33043c90aa0ccc0a208581f08780bf02a833728a8a702270094404f809502b10085a016e0242802d6025700c1602a500806011700ab2008d402870184089027100a24045c020a80290c2c0a880a7402158051c02998021d00b04061028700b88092095032a0bb0257014c09ac0223008380ca70a08e0bd024501940a8c0203009e405a0a880a7808a0ba0b478a42a2a40ab02b416a02bc0a380b0810a021300a899cb1a080808c8091811e02de02e32c2440b1028e02a606380b102a90088e01be025d802a408c80cd82c602db0122022e8023a027a05a808080aac02d701fa0232802987b0e073f00ba8098c06b808f20094808840730291008e80ab228a60ae0b61b825c0a21ee88e170e99c90ba088808c810202ba02987b02071f00b1025606b023500890206065023500950732d1cc8a0842b8202020e06902e828100b5c0428081a00930206032a0a080bbc040808a200878093818c08d028900a9c04ac0212802d0c440b180a0402fb0127008da00be80a7c065028700b880a426832c254083407a087402da027c0c271c2b0818091c06b02b500bf80a1c0660b780b480bc2a8208688c21a022604080a88088cb0a3022e02d204780aac02a409c8102029100b50712b1c22982b0ae0a906e0b680b20a30620b080a980a8ac2f1af0bc25)
  | 14,7 => (1060,0x1a9898ab2ba498ecb0296afaacaeaa4cf964ba3b63b63eea88bc2aacae92918f2b266422a6a892cca4a9ae2494892bb30d84964c99aa2a4ca499ae2493125a4e29698a96d2bca5aafa22a6422a6a8b2a6bc9522e5230a9d863aad58ed12da5c9dca9aa76726bf44ad644b30899a62488c5c8b94942222332d48862b265230b226c92adaa5f211a10a9c94d174a89aa22266492a52c0d27098ed8eed8ee8eea88a680f42840d3a932964ab33eb6c9298eab563b4adaa55489a222726e44af92ac4b6ca9329226a892ccae938ada22a5aaa96a974a9aa22725345eab622c89a92a5a3b63a62abeeab3913ab824ac3964a234f93aabcab20a49329644a463ca621192884521092232b211a30b25caad2a4b6b142aba4e2b2252aa251c9c2488ca22514ac2222332272618ac9949c2489b292953adaafaa211928845211d9d46be9d6271cac711e863aad58e544894976772e6b9e9526bfc4a55aaa2114ab89c7291d9d46bd95e2312208731571aaa2e488c72b2109c68820b89c52e2a2499afd56271ca47315e6ad535722271cac231e46a8b8b2625224aea42bad8ae422a6b8abc499aa2a5908994a9ca492d4a8ab6ca5c0ae9844e44e5504b64a21148c2488ca223149c22226a98a92211caca88c48842a231aa262a4cfcb9ae2a7248aa2231c942e231a62a24b24ca5a46292d4a8ab6a89342b6a892da62612ae2953fdafd6a88464a2114847a77149579258a472d1cc5694e952df238a5b335d9cb5692488c5231c4569a5f22af5d5eb88c52a30ac72d1f9ec697a754708689e1dc5746aa8b92231cac84291a2082e2914842a767714b56924c70848821511591a5d713e9da7a2b122f1d47b1ae210a9c42ca2b9585908e9755adb2dfa5d52aad29a0e93aa22b525f772e6847a549a5d713e9da74a9ae267e6cb267a2d3ca84124c62a6a89223122271cb422223088922a18a22e48a4222a622c9226bf722714a4731e8cf4df2629122b1cc751ae210b262ccae9384b6a8ab6a89341265210b266a8b8a92ccd2cf4a9aa267d4d17492e5210a9c46c8899f894c345b24b6a4ab2c10)
  | _,_ => (0,1)
def classU (j k nb : ℕ) : ℕ :=
  let (fuel,c) := classPayload j k
  repeatWord 1 nb (logCap (nchoose j k)) + weightIncrements nb fuel c
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
theorem logCap_bound (n : ℕ) : n≤2^logCap n := by
  unfold logCap
  split
  next h => simpa using h
  next h => have hh:=Nat.lt_log2_self (n:=n-1);omega
def classEmbedding (n k : ℕ) : {x : Word n // ones x=k} ↪ Fin (2^logCap (nchoose n k)) where
  toFun x := ⟨rankWord (List.ofFn x.val), by
    have hh:=rankWord_lt (List.ofFn x.val)
    have hx : (List.ofFn x.val).count 1=k := x.property
    rw [List.length_ofFn,hx,←nchoose_eq] at hh
    exact hh.trans_le (logCap_bound _)⟩
  inj' := by
    intro x y he
    apply Subtype.ext
    apply List.ofFn_injective
    apply rank_inj (by simp) (x.property.trans y.property.symm)
    exact congrArg Fin.val he
def classLimit (bs : List Bit) (j k ub tb wt scale : ℕ) : Bool :=
  gramLimit (logCap (nchoose j k)) (logCap (nchoose (28-j) (14-k))) ub tb wt scale
    (classU j k ub) (orientedClass bs j k (28-j) (14-k) false)
    (orientedClass bs j k (28-j) (14-k) true)
theorem classLimit_sound (bs : List Bit) (j k ub tb wt scale : ℕ) (hub : 0<ub)
    (ok : classLimit bs j k ub tb wt scale=true) : FarWeightBlock (ambient bs) j k wt scale := by
  let e:=logCap (nchoose j k)
  let d:=logCap (nchoose (28-j) (14-k))
  let row:=orientedClass bs j k (28-j) (14-k) false
  let col:=orientedClass bs j k (28-j) (14-k) true
  let M (i : Fin (2^d)) (a : Fin (2^e)) :=
    min ((row.testBit (a.val*2^d+i.val)).toNat) ((col.testBit (i.val*2^e+a.val)).toNat)
  have H := gramLimit_sound e d ub tb wt scale (classU j k ub) row col hub M
    (fun _ _=>Nat.min_le_left _ _) (fun _ _=>Nat.min_le_right _ _) ok
  apply integerSchur_submatrix _ M (classEmbedding (28-j) (14-k)) (classEmbedding j k) wt scale _ H
  intro r c
  by_cases mem : (List.ofFn c.val,List.ofFn r.val)∈biparts (ambient bs)
  · rw [natPair,if_pos mem]
    have hm:=mem_biparts.mp mem
    have a:=class_cover bs false hm
    have b:=class_cover bs true hm
    have hc : (List.ofFn c.val).count 1=k := c.property
    have hr : (List.ofFn r.val).count 1=14-k := r.property
    simp only [List.length_ofFn,hc,hr,orientedIndex,Bool.false_eq_true,if_false,if_true] at a b
    change 1 ≤ min ((row.testBit (rankWord (List.ofFn c.val)*2^d+rankWord (List.ofFn r.val))).toNat)
      ((col.testBit (rankWord (List.ofFn r.val)*2^e+rankWord (List.ofFn c.val))).toNat)
    rw [show row.testBit _=true from a,show col.testBit _=true from b]
    decide
  · rw [natPair,if_neg mem]
    exact Nat.zero_le _
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleStationaryConclusion
open OMA.S_oeis_a384728
private theorem powers_with_margin {A D : ℕ} (h : D<A) (hD : 0<D)
    {t : ℕ} (ht : D^2<t) : D^(t+1) < A^t := by
  have lower (r : ℕ) : (D+r)*D^r ≤ D*A^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        (D+(r+1))*D^(r+1) ≤ ((D+r)*D^r)*(D+1) := by
          rw [pow_succ]
          nlinarith [Nat.zero_le (r*D^r)]
        _ ≤ (D*A^r)*A := Nat.mul_le_mul ih (by omega)
        _ = D*A^(r+1) := by ring
  have hm : D*D^(t+1) < (D+t)*D^t := by
    calc
      _ = D^2*D^t := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hD _)
  exact Nat.lt_of_mul_lt_mul_left (hm.trans_le (lower t))
theorem strict_after_power_gap {B L k : ℕ} (hB : 0<B) (hL : 0<L) (hk : 0<k)
    (upper : ∀ n : ℕ, a n ≤ B^((n+L-1)/L))
    (witness : Fin (2*k) → Fin 2) (lower : B^k < (numRoots witness)^L)
    (n : ℕ) (hn : ((B^k)^2+1)*(L*k)≤n) :
    ∃ word : Fin (2*n) → Fin 2, a n < numRoots word := by
  let D := B^k
  let t := n/(L*k)
  have hLk : 0<L*k := Nat.mul_pos hL hk
  have ht : D^2<t := (Nat.le_div_iff_mul_le hLk).mpr hn
  have hlo : t*(L*k)≤n := Nat.div_mul_le_self _ _
  have hhi : n < (t+1)*(L*k) :=
    (Nat.div_lt_iff_lt_mul hLk).mp (Nat.lt_succ_self t)
  have hceil : (n+L-1)/L ≤ k*(t+1) := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hL).mpr
    have e : (k*(t+1)+1)*L=(t+1)*(L*k)+L := by ring
    rw [e]
    omega
  have hblock : L*t ≤ n/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    calc
      L*t*k = t*(L*k) := by ring
      _ ≤ n := hlo
  have hp : 0<numRoots witness := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz,hL.ne'] at lower
  obtain ⟨word,hw⟩ := ShuffleBlocks.block_bound hk witness n
  refine ⟨word,?_⟩
  calc
    a n ≤ B^((n+L-1)/L) := upper n
    _ ≤ B^(k*(t+1)) := Nat.pow_le_pow_right hB hceil
    _ = D^(t+1) := by rw [pow_mul]
    _ < ((numRoots witness)^L)^t := powers_with_margin lower (pow_pos hB _) ht
    _ = (numRoots witness)^(L*t) := (pow_mul _ _ _).symm
    _ ≤ (numRoots witness)^(n/k) := Nat.pow_le_pow_right hp hblock
    _ ≤ numRoots word := hw
theorem disproof_of_power_gap {B L k : ℕ} (hB : 0<B) (hL : 0<L) (hk : 0<k)
    (upper : ∀ n : ℕ, a n ≤ B^((n+L-1)/L))
    (witness : Fin (2*k) → Fin 2) (lower : B^k < (numRoots witness)^L) :
    ¬ (type_of% @OMA.S_oeis_a384728.main) := by
  intro hi
  let N := ((B^k)^2+1)*(L*k)
  have hsub :
      {n : ℕ | 1≤n ∧ ∀ w : Fin (2*n) → Fin 2, numRoots w ≤ a n} ⊆ Set.Iio N := by
    intro n hn
    by_contra h
    have hl : N≤n := Nat.le_of_not_gt h
    obtain ⟨word,hw⟩ := strict_after_power_gap hB hL hk upper witness lower n hl
    exact (not_lt_of_ge (hn.2 word)) hw
  exact hi ((Set.finite_Iio N).subset hsub)
theorem disproof_of_alternating_power_gap
    (upper : ∀ n : ℕ, a n ≤ 1023^((n+13)/14))
    (lower : ∃ k≥1, 1023^k < (numRoots (OMA.ShuffleFIFOLower.alternating (n:=k)))^14) :
    ¬ (type_of% @OMA.S_oeis_a384728.main) := by
  obtain ⟨k,hk,hlo⟩ := lower
  have hu (n : ℕ) : a n ≤ 1023^((n+14-1)/14) := by
    simpa [show n+14-1=n+13 by omega] using upper n
  exact disproof_of_power_gap (by decide) (by decide) (by omega : 0<k) hu _ hlo
end OMA.ShuffleStationaryConclusion
end
section
namespace OMA.ShuffleWhole
def multiScalar (d : ℕ) (ps ms : List ℕ) (i : ℕ) : ℕ :=
  ∑ c ∈ Finset.range (2^d), planeValue ms (i*2^d+c) * planeValue ps c
theorem multiScalar_lt (d : ℕ) (ps ms : List ℕ) (i : ℕ) :
    multiScalar d ps ms i < 2^(d+ps.length+ms.length) := by
  let B:=2^ps.length * 2^ms.length
  have Bpos : 0<B := by dsimp [B];positivity
  have h (c : ℕ) : planeValue ms (i*2^d+c)*planeValue ps c < B := by
    have a:=planeValue_lt ms (i*2^d+c)
    have b:=planeValue_lt ps c
    dsimp [B]
    rw [mul_comm (2^ps.length)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt a)) (Nat.mul_lt_mul_of_pos_left b (by positivity))
  calc
    _ ≤ ∑ _ ∈ Finset.range (2^d), (B-1) := by
      apply Finset.sum_le_sum
      intro c hc
      have := h c
      omega
    _ = 2^d*(B-1) := by simp
    _ < 2^d*B := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by simp only [B,pow_add];ring
theorem multiProduct_expand (e d w : ℕ) (ps ms : List ℕ) (hp : ∀ p∈ps, p<2^(2^d))
    (hm : ∀ m∈ms, m<2^(2^(e+d))) (hw : d+ps.length ≤ w) :
    multiProduct e d w ps ms = laneList w (2^e) (multiScalar d ps ms) := by
  induction ms with
  | nil =>
    have emp : multiScalar d ps [] = (fun _=>0) := by funext i; simp [multiScalar,planeValue]
    simp [multiProduct,emp,laneList_zero]
  | cons m ms ih =>
    have h := hm m (by simp)
    let wdot (i : ℕ) := ∑ c ∈ Finset.range (2^d), if m.testBit (i*2^d+c) then planeValue ps c else 0
    have R : (if m=0 then 0 else compactProduct m e d w ps) = laneList w (2^e) wdot := by
      by_cases zero : m=0
      · subst m
        simp [wdot,laneList_zero]
      · rw [if_neg zero,←laneList_eta w (2^e) (compactProduct m e d w ps) (compactProduct_bound _ _ _ _ _ h hp hw)]
        apply laneList_congr
        intro i hi
        exact compactProduct_digit _ _ _ _ _ _ h hp hi hw
    rw [multiProduct, R,ih (fun m' h' => hm m' (by simp [h'])),laneList_linear]
    apply laneList_congr
    intro i hi
    simp only [wdot,multiScalar,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    cases b : m.testBit (i*2^d+c) <;> simp [planeValue,b] <;> ring
theorem multiProduct_digit (e d w : ℕ) (ps ms : List ℕ) (hp : ∀ p∈ps,p<2^(2^d))
    (hm : ∀ m∈ms,m<2^(2^(e+d))) (hw : d+ps.length+ms.length ≤ w)
    (i : ℕ) (hi : i<2^e) :
    wideDigit w (multiProduct e d w ps ms) i =
      ∑ c ∈ Finset.range (2^d), planeValue ms (i*2^d+c) * planeValue ps c := by
  rw [multiProduct_expand _ _ _ _ _ hp hm (by omega)]
  apply laneList_digit _ _ _ _ _ hi
  intro q hq
  exact lt_of_lt_of_le (multiScalar_lt _ _ _ _) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
theorem multiProduct_bound (e d w : ℕ) (ps ms : List ℕ) (hp : ∀ p∈ps,p<2^(2^d))
    (hm : ∀ m∈ms,m<2^(2^(e+d))) (hw : d+ps.length+ms.length ≤ w) :
    multiProduct e d w ps ms < 2^(w*2^e) := by
  rw [multiProduct_expand _ _ _ _ _ hp hm (by omega)]
  apply laneList_bound
  intro q hq
  exact lt_of_lt_of_le (multiScalar_lt _ _ _ _) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem laneList_add (w n : ℕ) (f g : ℕ→ℕ) :
    laneList w n f + laneList w n g = laneList w n (fun i=> f i + g i) := by
  induction n generalizing f g with
  | zero => simp [laneList]
  | succ n ih =>
    simp only [laneList]
    rw [←ih (fun i=>f (i+1)) (fun i=>g (i+1))]
    ring
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def clipPlanes (dim : ℕ) (ps : List ℕ) := ps.map (clip (2^dim))
theorem clipPlanes_read (dim : ℕ) (ps : List ℕ) (i : ℕ) (h : i<2^dim) :
    planeValue (clipPlanes dim ps) i=planeValue ps i := by
  induction ps with
  | nil => rfl
  | cons a ps ih => simp only [clipPlanes,List.map_cons,planeValue];rw [clip_bit _ _ _ h,←ih];rfl
theorem clipPlanes_bound (dim : ℕ) (ps : List ℕ) (m : ℕ) (h : m∈clipPlanes dim ps) :
    m<2^(2^dim) := by
  obtain ⟨v,_,rfl⟩:=List.mem_map.mp h
  exact clip_lt _ _
def foldBlocks {α : Type*} (op : α→α→α) (leaf : ℕ→α) : ℕ→ℕ→α
  | 0,p => leaf p
  | h+1,p => op (foldBlocks op leaf h (2*p)) (foldBlocks op leaf h (2*p+1))
def gramJoin (a b : Bool×ℕ) : Bool×ℕ := (a.1 && b.1,a.2+b.2)
theorem foldBlocks_sum (f : ℕ→ℕ) (h p : ℕ) :
    foldBlocks (·+·) f h p=∑ i∈Finset.range (2^h),f (p*2^h+i) := by
  induction h generalizing p with
  | zero => simp [foldBlocks]
  | succ h ih =>
    rw [foldBlocks,ih,ih,pow_succ, Nat.mul_two,Finset.sum_range_add]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> congr 1 <;> ring
theorem foldBlocks_gram (leaf : ℕ→Bool×ℕ) (h p : ℕ) :
    (foldBlocks gramJoin leaf h p).2=foldBlocks (·+·) (fun n=>(leaf n).2) h p := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih => simp only [foldBlocks,gramJoin,ih]
theorem foldBlocks_ok (leaf : ℕ→Bool×ℕ) (h p n : ℕ) (hn:n<2^h)
    (ok : (foldBlocks gramJoin leaf h p).1=true) : (leaf (p*2^h+n)).1=true := by
  induction h generalizing p n with
  | zero =>
    have hn' : n=0 := by simpa using hn
    simpa [hn',foldBlocks] using ok
  | succ h ih =>
    simp only [foldBlocks,gramJoin,Bool.and_eq_true] at ok
    by_cases small : n<2^h
    · rw [show p*2^(h+1)+n=(2*p)*2^h+n by rw [pow_succ];ring]
      exact ih (2*p) n small ok.1
    · have h' : n-2^h<2^h := by rw [pow_succ] at hn; omega
      have hh := ih (2*p+1) (n-2^h) h' ok.2
      rw [show p*2^(h+1)+n=(2*p+1)*2^h+(n-2^h) by
        rw [pow_succ];nlinarith [Nat.sub_add_cancel (show 2^h≤n by omega)]]
      exact hh
theorem laneList_sum_range (w n K : ℕ) (f : ℕ→ℕ→ℕ) :
    (∑ p∈Finset.range K,laneList w n (f p)) =
      laneList w n (fun i=>∑ p∈Finset.range K,f p i) := by
  induction K with
  | zero => simp [laneList_zero]
  | succ k ih =>
    simp only [Finset.sum_range_succ,ih,laneList_add]
theorem sum_lt_power (h b : ℕ) (f : ℕ→ℕ) (hf : ∀ i<2^h,f i<2^b) :
    (∑ i∈Finset.range (2^h),f i)<2^(h+b) := by
  have hb : 0<2^b := by positivity
  calc
    _ ≤ ∑ _i∈Finset.range (2^h),(2^b-1) := by
      apply Finset.sum_le_sum
      intro i hi
      have := hf i (Finset.mem_range.mp hi)
      omega
    _ = 2^h*(2^b-1) := by simp
    _ < 2^h*2^b := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := (pow_add _ _ _).symm
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def pieceEntry (e d : ℕ) (rows cols : List ℕ) (i j : ℕ) : ℕ :=
  min (planeValue rows (i*2^d+j)) (planeValue cols (j*2^e+i))
def pieceT (e d w : ℕ) (u cols : List ℕ) :=
  multiProduct d e w u (clipPlanes (d+e) cols)
def pieceWeights (e d w tb : ℕ) (u cols : List ℕ) :=
  weightPlanes d w tb (pieceT e d w u cols)
def pieceScalar (e d w tb : ℕ) (u rows cols : List ℕ) (i : ℕ) :=
  if rows.all (· == 0) then 0 else multiScalar d (pieceWeights e d w tb u cols) (clipPlanes (e+d) rows) i
def pieceGram (e d w tb : ℕ) (u rows cols : List ℕ) : Bool×ℕ :=
  if rows.all (· == 0) then (true,0) else
  let t:=pieceT e d w u cols
  ((t &&& repeatWord (lowMask tb) w d)==t,
    multiProduct e d w (weightPlanes d w tb t) (clipPlanes (e+d) rows))
theorem planeZero (ps : List ℕ) (i : ℕ) (hh : ps.all (· == 0)=true) : planeValue ps i=0 := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hh
    simp [planeValue,hh.1,ih hh.2]
theorem pieceGram_expand (e d w tb : ℕ) (u rows cols : List ℕ) (hw : 0<w)
    (htb : tb≤w) (hu : ∀ p∈u,p<2^(2^e)) (hc : e+u.length+cols.length≤w)
    (hr : d+tb≤w) :
    (pieceGram e d w tb u rows cols).2=laneList w (2^e) (pieceScalar e d w tb u rows cols) := by
  by_cases z : rows.all (· == 0)=true
  · have h : pieceScalar e d w tb u rows cols = fun _=>0 := funext (fun i=>by simp [pieceScalar,z])
    simp [pieceGram,z,h,laneList_zero]
  · have tBound : pieceT e d w u cols <2^(w*2^d) :=
      multiProduct_bound _ _ _ _ _ hu (clipPlanes_bound _ _) (by simpa [clipPlanes] using hc)
    rw [pieceGram,if_neg z]
    change multiProduct e d w (pieceWeights e d w tb u cols) (clipPlanes (e+d) rows)=_
    rw [multiProduct_expand e d w (pieceWeights e d w tb u cols) (clipPlanes (e+d) rows) (weightPlanes_bound _ _ _ _ hw tBound)
      (clipPlanes_bound _ _) (by simpa [pieceWeights,weightPlanes_size] using hr)]
    congr 1
    funext i
    simp [pieceScalar,z]
theorem pieceScalar_lt (e d w tb B : ℕ) (u rows cols : List ℕ) (hr : rows.length≤B) (i : ℕ) :
    pieceScalar e d w tb u rows cols i < 2^(d+tb+B) := by
  unfold pieceScalar
  split
  · positivity
  · apply lt_of_lt_of_le (multiScalar_lt _ _ _ _)
    apply Nat.pow_le_pow_right (by decide)
    simpa [pieceWeights,weightPlanes_size,clipPlanes] using Nat.add_le_add_left hr (d+tb)
theorem pieceGram_dominates (e d w tb : ℕ) (u rows cols : List ℕ) (hw : 0<w)
    (htb : tb≤w) (hu : ∀ p∈u,p<2^(2^e)) (hc : e+u.length+cols.length≤w)
    (ok : (pieceGram e d w tb u rows cols).1=true) (i : ℕ) (hi : i<2^e) :
    (∑ j∈Finset.range (2^d),pieceEntry e d rows cols i j *
      ∑ a∈Finset.range (2^e),pieceEntry e d rows cols a j*planeValue u a) ≤
      pieceScalar e d w tb u rows cols i := by
  by_cases z : rows.all (· == 0)=true
  · simp [pieceEntry,pieceScalar,z,fun (x : ℕ)=>planeZero rows x z]
  simp only [pieceGram,if_neg z,beq_iff_eq] at ok
  have tBound : pieceT e d w u cols <2^(w*2^d) :=
    multiProduct_bound _ _ _ _ _ hu (clipPlanes_bound _ _) (by simpa [clipPlanes] using hc)
  simp only [pieceScalar,if_neg z,multiScalar]
  apply Finset.sum_le_sum
  intro j hj
  have hj':=Finset.mem_range.mp hj
  apply Nat.mul_le_mul
  · rw [clipPlanes_read _ _ _ (by rw [pow_add]; exact join_bound _ _ _ _ hi hj')]
    exact Nat.min_le_left _ _
  · change _ ≤ planeValue (weightPlanes d w tb (pieceT e d w u cols)) j
    rw [weightPlanes_read _ _ _ _ _ hw htb hj' tBound,Nat.mod_eq_of_lt (checkedPlaneLimit _ _ _ _ _ htb hj' ok)]
    rw [pieceT,multiProduct_digit _ _ _ _ _ hu (clipPlanes_bound _ _) (by simpa [clipPlanes] using hc) _ hj']
    apply Finset.sum_le_sum
    intro a ha
    rw [clipPlanes_read _ _ _ (by rw [pow_add];exact join_bound _ _ _ _ hj' (Finset.mem_range.mp ha))]
    exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleRaw
def pieceCheck (e d h w ub tb wt scale seed : ℕ) (rows cols : ℕ→List ℕ) : Bool :=
  let u:=clip (ub*2^e) seed
  let ups:=weightPlanes e ub ub u
  let v:=foldBlocks gramJoin (fun p=>pieceGram e d w tb ups (rows p) (cols p)) h 0
  v.1 && testSegment (fun i=>decide (0<wideDigit ub u i) &&
    decide (scale^2*wideDigit w v.2 i≤wt^2*wideDigit ub u i)) 0 (2^e)
theorem pieceCheck_sound (e d h w ub tb B wt scale seed : ℕ) (rows cols : ℕ→List ℕ)
    (hub : 0<ub) (hw : 0<w) (he : e+ub+B≤w) (hd : h+(d+tb+B)≤w)
    (roles : ∀ p<2^h,(rows p).length≤B ∧ (cols p).length≤B)
    (ok : pieceCheck e d h w ub tb wt scale seed rows cols=true) :
    IntegerSchur (fun (q : Fin (2^h) × Fin (2^d)) (a : Fin (2^e)) =>
      pieceEntry e d (rows q.1.val) (cols q.1.val) a.val q.2.val) wt scale := by
  let u:=clip (ub*2^e) seed
  let ups:=weightPlanes e ub ub u
  let leaf p:=pieceGram e d w tb ups (rows p) (cols p)
  let v:=foldBlocks gramJoin leaf h 0
  let F p:=pieceScalar e d w tb ups (rows p) (cols p)
  have ht : tb≤w := by omega
  have hup : ∀ x∈ups,x<2^(2^e) := weightPlanes_bound _ _ _ _ hub (clip_lt _ _)
  have hul : ups.length=ub := weightPlanes_size _ _ _ _
  have ru (q : ℕ) (hq:q<2^e) : planeValue ups q=wideDigit ub u q := by
    rw [weightPlanes_read _ _ _ _ _ hub le_rfl hq (clip_lt _ _),Nat.mod_eq_of_lt]
    exact Nat.mod_lt _ (by positivity)
  change (v.1 && testSegment (fun i=>decide (0<wideDigit ub u i) &&
    decide (scale^2*wideDigit w v.2 i≤wt^2*wideDigit ub u i)) 0 (2^e))=true at ok
  simp only [Bool.and_eq_true] at ok
  have checks (i : Fin (2^e)) : 0<wideDigit ub u i ∧ scale^2*wideDigit w v.2 i≤wt^2*wideDigit ub u i := by
    have hh:=ofSegment ok.2 i.val (Nat.zero_le _) (by simpa using i.isLt)
    simpa using hh
  have hleaf (p : ℕ) (hp : p<2^h) : (leaf p).1=true := by
    simpa using foldBlocks_ok leaf h 0 p hp ok.1
  have hcol (p : ℕ) (hp : p<2^h) : e+ups.length+(cols p).length≤w := by
    have hh:=(roles p hp).2
    omega
  have hsum : v.2=laneList w (2^e) (fun i=>∑ p∈Finset.range (2^h),F p i) := by
    change (foldBlocks gramJoin leaf h 0).2=_
    rw [foldBlocks_gram,foldBlocks_sum]
    simp only [Nat.zero_mul,Nat.zero_add]
    rw [←laneList_sum_range]
    apply Finset.sum_congr rfl
    intro p hp
    exact pieceGram_expand _ _ _ _ _ _ _ hw ht hup (hcol _ (Finset.mem_range.mp hp)) (by omega)
  have hbound (i : ℕ) : (∑ p∈Finset.range (2^h),F p i)<2^w := by
    apply lt_of_lt_of_le (sum_lt_power h (d+tb+B) _ ?_) (Nat.pow_le_pow_right (by decide) hd)
    intro p hp
    exact pieceScalar_lt _ _ _ _ _ _ _ _ (roles p hp).1 _
  refine ⟨fun a=>wideDigit ub u a,fun a=>(checks a).1,?_⟩
  intro i
  apply Nat.le_trans _ (checks i).2
  apply Nat.mul_le_mul_left
  rw [hsum,laneList_digit _ _ _ (fun j _=>hbound j) _ i.isLt]
  rw [Fintype.sum_prod_type,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro p _
  have hh:=pieceGram_dominates e d w tb ups (rows p.val) (cols p.val) hw ht hup
    (hcol _ p.isLt) (hleaf _ p.isLt) i.val i.isLt
  simp only [←Fin.sum_univ_eq_sum_range] at hh
  simpa only [ru _ (Fin.isLt _)] using hh
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleRaw OMA.ShuffleColumns OMA.ShuffleSymmetry OMA.ShuffleAllocation OMA.ShuffleSparse
theorem len_addPairs (ps : List (ℕ×ℕ)) (v : ℕ) : (addPairs ps v).length≤ps.length+1 := by
  induction ps generalizing v with
  | nil => simp [addPairs];split <;> simp
  | cons a ps ih =>
    obtain ⟨x,y⟩:=a
    simp only [addPairs,List.length_cons]
    exact Nat.succ_le_succ (ih _)
theorem len_addMaps (ps : List ℕ) (f g : ℕ→ℕ) :
    (addLayers (ps.map f) (ps.map g) 0).length≤ps.length+1 := by
  simpa [addLayers] using len_addPairs ((ps.map f).zip (ps.map g)) 0
theorem traceOuter_len (e d o : ℕ) (ps : List ℕ) : (traceOuter e d o ps).length≤ps.length+o := by
  induction o generalizing ps with
  | zero => simp [traceOuter]
  | succ o ih =>
    unfold traceOuter
    apply (ih _).trans
    have hh:=len_addMaps ps (fun v=>projectBit (e+d+2*(o+1)-1) o false (projectBit (e+d+2*(o+1)) (e+d+2*(o+1)-1) false v))
      (fun v=>projectBit (e+d+2*(o+1)-1) o true (projectBit (e+d+2*(o+1)) (e+d+2*(o+1)-1) true v))
    exact (Nat.add_le_add_right hh _).trans (by omega)
theorem traceInner_len (d e o : ℕ) (ps : List ℕ) : (traceInner d e o ps).length≤ps.length+o := by
  induction o generalizing ps with
  | zero => simp [traceInner]
  | succ o ih =>
    unfold traceInner
    apply (ih _).trans
    have hh:=len_addMaps ps (fun v=>projectBit (d+e+2*(o+1)-1) (e+o) false (projectBit (d+e+2*(o+1)) (e+2*o+1) false v))
      (fun v=>projectBit (d+e+2*(o+1)-1) (e+o) true (projectBit (d+e+2*(o+1)) (e+2*o+1) true v))
    exact (Nat.add_le_add_right hh _).trans (by omega)
def wordAddress (n : ℕ) : Word n ↪ Fin (2^n) where
  toFun x:=⟨packed (List.ofFn x) 0,rawBound x⟩
  inj' := by
    intro x y he
    have a:=packed_marked (List.ofFn x)
    have b:=packed_marked (List.ofFn y)
    simp only [List.length_ofFn] at a b
    exact List.ofFn_injective (packed_injective (a.symm.trans ((congrArg (2^n+·) (congrArg Fin.val he)).trans b)))
def splitWord (g D : ℕ) (hD : D≤g) : Word g ↪ Fin (2^(g-D))×Fin (2^D) where
  toFun x:=let q:=(wordAddress g x).val
           (⟨q/2^D,by
             apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
             rw [←pow_add,Nat.sub_add_cancel hD]
             exact (wordAddress g x).isLt⟩,⟨q%2^D,Nat.mod_lt _ (by positivity)⟩)
  inj' := by
    intro x y he
    apply (wordAddress g).injective
    apply Fin.ext
    have hd:=congrArg (fun (t : Fin (2^(g-D))×Fin (2^D))=>t.1.val) he
    have hm:=congrArg (fun (t : Fin (2^(g-D))×Fin (2^D))=>t.2.val) he
    have hx:=Nat.mod_add_div (wordAddress g x).val (2^D)
    have hy:=Nat.mod_add_div (wordAddress g y).val (2^D)
    dsimp at hd hm
    rw [hd,hm] at hx
    exact hx.symm.trans hy
theorem nearPiece_general (bs : List Bit) (e g o D w ub tb wt scale seed : ℕ)
    (cols : ℕ→List ℕ) (hD : D≤g) (hub:0<ub) (hw:0<w)
    (he : e+ub+(1+o)≤w) (hd : (g-D)+(D+tb+(1+o))≤w)
    (hlen : ∀ p<2^(g-D),(cols p).length≤1+o)
    (hcover : ∀ (r : Word e) (q : Word g),
      nearNat (ambient bs) o (List.ofFn r) (List.ofFn q) ≤
      planeValue (cols ((wordAddress g q).val/2^D))
        (((wordAddress g q).val%2^D)*2^e+(wordAddress e r).val))
    (ok : pieceCheck e D (g-D) w ub tb wt scale seed (tracedTile bs e g o D) cols=true) :
    IntegerSchur (fun (r : Word e) (q : Word g)=>nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)) wt scale := by
  have H := pieceCheck_sound e D (g-D) w ub tb (1+o) wt scale seed (tracedTile bs e g o D) cols
    hub hw he hd (fun p hp=>⟨traceOuter_len _ _ _ _,hlen p hp⟩) ok
  apply integer_transpose (fun (q : Word g) (r : Word e)=>nearNat (ambient bs) o (List.ofFn r) (List.ofFn q))
  apply integerSchur_submatrix _ _ (splitWord g D hD) (wordAddress e) wt scale _ H
  intro q r
  exact Nat.le_min.mpr ⟨near_tile_entry bs e g o D r q,hcover r q⟩
def innerPieceCheck (bs : List Bit) (e g o D w ub tb wt scale seed : ℕ) :=
  pieceCheck e D (g-D) w ub tb wt scale seed (tracedTile bs e g o D) (innerTile bs e g o D)
theorem innerPiece_sound (bs : List Bit) (e g o D w ub tb wt scale seed : ℕ)
    (hD : D≤g) (hub:0<ub) (hw:0<w)
    (he : e+ub+(1+o)≤w) (hd : (g-D)+(D+tb+(1+o))≤w)
    (ok : innerPieceCheck bs e g o D w ub tb wt scale seed=true) :
    IntegerSchur (fun (r : Word e) (q : Word g)=>nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)) wt scale :=
  nearPiece_general _ _ _ _ _ _ _ _ _ _ _ _ hD hub hw he hd
    (fun p _=>traceInner_len _ _ _ _) (near_tile_inner _ _ _ _ _) ok
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def IsBitReindex (F : ℕ → ℕ) := ∀ i, ∃ j, ∀ v, (F v).testBit i = v.testBit j
private theorem reindex_comp {F G : ℕ → ℕ} (f : IsBitReindex F) (g : IsBitReindex G) :
    IsBitReindex (fun x => F (G x)) := by
  intro i
  obtain ⟨j,hj⟩:=f i
  obtain ⟨k,hk⟩:=g j
  exact ⟨k,fun v=>(hj (G v)).trans (hk v)⟩
def swapLanesGood (N a b : ℕ) : Bool :=
  if a=b then true else
    let i:=min a b
    let k:=max a b
    let m:=transposePlace N i &&& (lowMask (2^N) ^^^ transposePlace N k)
    (m &&& (m <<< (2^k-2^i))) == 0
private theorem xorExchange (m d : ℕ) (h : m &&& (m <<< d)=0) :
    IsBitReindex (fun x:ℕ => let t:=((x >>> d) ^^^ x) &&& m; (x ^^^ t) ^^^ (t <<< d)) := by
  intro i
  have H:=congrArg (fun z:ℕ => z.testBit i) h
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit] at H
  by_cases a : m.testBit i=true
  · refine ⟨d+i,?_⟩; intro x
    simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
    by_cases b : d ≤ i
    · have c : m.testBit (i-d)=false := by simpa [a,b] using H
      simp [a,b,c] <;> cases x.testBit i <;> cases x.testBit (d+i) <;> rfl
    · simp [a,b] <;> cases x.testBit i <;> cases x.testBit (d+i) <;> rfl
  · have c : m.testBit i=false := by simpa using a
    by_cases b : d ≤ i ∧ m.testBit (i-d)=true
    · refine ⟨i-d,?_⟩; intro x
      simp [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,c,b.1,b.2,
        show d+(i-d)=i by omega]
    · refine ⟨i,?_⟩; intro x
      by_cases dist : d ≤ i
      · have z : m.testBit (i-d)=false := by cases e:m.testBit (i-d) <;> simp_all
        simp [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,c,dist,z]
      · simp [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,c,dist]
theorem swapIndex_reindex (N a b : ℕ) (ok : swapLanesGood N a b=true) :
    IsBitReindex (swapIndexBits N a b) := by
  by_cases h : a=b
  · exact fun i=>⟨i,by simp [swapIndexBits,h]⟩
  · simp only [swapLanesGood,if_neg h,beq_iff_eq] at ok
    change IsBitReindex (fun x => swapIndexBits N a b x)
    simp only [swapIndexBits,if_neg h]
    exact xorExchange _ _ ok
def reverseLanesGood (N start len : ℕ) :=
  (List.range (len/2)).all fun i=>swapLanesGood N (start+i) (start+len-1-i)
private theorem list_reindex (l : List ℕ) (F : ℕ→ℕ→ℕ) (h : ∀ i∈l, IsBitReindex (F i)) :
    IsBitReindex (fun x=>l.foldl (fun u i=>F i u) x) := by
  induction l with
  | nil => exact fun i=>⟨i,fun _=>rfl⟩
  | cons a t ih =>
    exact reindex_comp (ih (fun i hi=>h i (by simp [hi]))) (h a (by simp))
theorem reverseIndex_reindex (N start len : ℕ) (ok : reverseLanesGood N start len=true) :
    IsBitReindex (reverseIndexBlock N start len) := by
  exact list_reindex _ _ (fun i hi=>swapIndex_reindex _ _ _ (List.all_eq_true.mp ok i hi))
def transposeLanesGood (e d : ℕ) :=
  reverseLanesGood (e+d) 0 d && reverseLanesGood (e+d) d e && reverseLanesGood (e+d) 0 (e+d)
theorem transpose_reindex (e d : ℕ) (ok : transposeLanesGood e d=true) :
    IsBitReindex (transposeBits e d) := by
  simp only [transposeLanesGood,Bool.and_eq_true] at ok
  let f:=reverseIndexBlock (e+d) 0 d
  let g:=reverseIndexBlock (e+d) d e
  let h:=reverseIndexBlock (e+d) 0 (e+d)
  exact reindex_comp (F:=h) (G:=fun x=>g (f x)) (reverseIndex_reindex _ _ _ ok.2)
    (reindex_comp (F:=g) (G:=f) (reverseIndex_reindex _ _ _ ok.1.2) (reverseIndex_reindex _ _ _ ok.1.1))
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem transposePlace_bit (N k i : ℕ) (hk : k < N) (hi : i < 2^N) :
    (transposePlace N k).testBit i = i.testBit k := by
  let w:=2^(k+1)
  let t:=2^k
  let q:=i/w
  let r:=i%w
  have hw : w=t+t := by simp [w,t,pow_succ];omega
  have wp : 0<w := by dsimp [w];positivity
  have hr : r<w := Nat.mod_lt _ wp
  have eq : q*w+r=i := Nat.div_add_mod' i w
  have ep : 2^(N-(k+1))*w=2^N := by
    dsimp [w];rw [←pow_add];congr 1;omega
  have hq : q < 2^(N-(k+1)) := (Nat.div_lt_iff_lt_mul wp).mpr (by simpa only [ep] using hi)
  have lm : lowMask t < 2^t := by
    simp only [lowMask,Nat.one_shiftLeft]
    have p : 0<2^t := by positivity
    omega
  have bound : lowMask t <<< t < 2^w := by
    rw [Nat.shiftLeft_eq,hw,pow_add]
    exact Nat.mul_lt_mul_of_pos_right lm (by positivity)
  have H := repeatWord_bit (lowMask t <<< t) w (N-(k+1)) q r bound hr
  rw [eq,if_pos hq] at H
  have J : i.testBit k=r.testBit k := by
    rw [←eq,Nat.mul_comm q w]
    exact (Nat.testBit_two_pow_mul_add q hr k).trans (if_pos (by omega))
  change (repeatWord (lowMask t <<< t) w (N-(k+1))).testBit i=_
  rw [H,J,Nat.testBit_shiftLeft]
  by_cases small : r<t
  · have K:=Nat.testBit_lt_two_pow (i:=k) small
    simp [show ¬r ≥ t by omega,K]
  · have K:=Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i:=k) (by exact Nat.le_of_not_gt small) hr
    simp [lowMask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Nat.le_of_not_gt small,K,
      show r-t<t by omega]
theorem address_concat_bit (q r e j : ℕ) (hr : r < 2^e) :
    (q*2^e+r).testBit j = if j<e then r.testBit j else q.testBit (j-e) := by
  rw [Nat.mul_comm q]
  exact Nat.testBit_two_pow_mul_add q hr j
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def transposeCoordinate (e d j : ℕ) := if j<d then e+j else j-d
def transposeShapeOK (e d : ℕ) :=
  let n:=e+d
  let full:=lowMask (2^n)
  transposeLanesGood e d && (transposeBits e d full == full) &&
    (List.range n).all (fun j=>transposeBits e d (transposePlace n j) ==
      transposePlace n (transposeCoordinate e d j))
theorem transposeBits_correct (e d v q r : ℕ) (hq : q<2^d) (hr : r<2^e)
    (ok : transposeShapeOK e d=true) :
    (transposeBits e d v).testBit (q*2^e+r)=v.testBit (r*2^d+q) := by
  let N:=e+d
  let dest:=q*2^e+r
  let src:=r*2^d+q
  have hd : dest < 2^N := by
    have H:=Nat.mul_le_mul_right (2^e) (show q+1≤2^d by omega)
    dsimp [dest,N];rw [pow_add,Nat.mul_comm (2^e)];rw [Nat.add_mul,one_mul] at H;omega
  have hs : src < 2^N := by
    have H:=Nat.mul_le_mul_right (2^d) (show r+1≤2^e by omega)
    dsimp [src,N];rw [pow_add];rw [Nat.add_mul,one_mul] at H;omega
  simp only [transposeShapeOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨j,hj⟩:=transpose_reindex e d ok.1.1 dest
  have Hj:=hj (lowMask (2^N))
  rw [ok.1.2] at Hj
  simp only [lowMask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] at Hj
  have jl : j<2^N := by
    change decide (dest < 2^N) = decide (j < 2^N) at Hj
    simpa [hd] using Hj.symm
  have eq : j=src := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases small : k<N
    · have hpos : transposeCoordinate e d k<N := by
        dsimp [transposeCoordinate,N] at *;split <;> omega
      have hh:=hj (transposePlace N k)
      rw [ok.2 k small, transposePlace_bit _ _ _ hpos hd, transposePlace_bit _ _ _ small jl] at hh
      rw [←hh]
      dsimp [src,dest]
      rw [address_concat_bit _ _ _ _ hr,address_concat_bit _ _ _ _ hq]
      by_cases h : k<d
      · simp [transposeCoordinate,h]
      · have hk : k-d<e := by dsimp [N] at small;omega
        simp [transposeCoordinate,h,hk]
    · have h:=Nat.pow_le_pow_right (n:=2) (by decide) (show N≤k by omega)
      rw [Nat.testBit_lt_two_pow (jl.trans_le h),Nat.testBit_lt_two_pow (hs.trans_le h)]
  exact (hj v).trans (congrArg (fun t=>v.testBit t) eq)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleRaw OMA.ShuffleColumns
def transposedTiles (bs : List Bit) (e g o D p : ℕ) :=
  (tracedTile bs e g o D p).map (transposeBits e D)
def transposePieceCheck (bs : List Bit) (e g o D w ub tb wt scale seed : ℕ) :=
  pieceCheck e D (g-D) w ub tb wt scale seed (tracedTile bs e g o D) (transposedTiles bs e g o D)
theorem transposedPiece_sound (bs : List Bit) (e g o D w ub tb wt scale seed : ℕ)
    (hD : D≤g) (hub:0<ub) (hw:0<w) (he : e+ub+(1+o)≤w) (hd : (g-D)+(D+tb+(1+o))≤w)
    (shape : transposeShapeOK e D=true) (ok : transposePieceCheck bs e g o D w ub tb wt scale seed=true) :
    IntegerSchur (fun (r : Word e) (q : Word g)=>nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)) wt scale := by
  apply nearPiece_general bs e g o D w ub tb wt scale seed (transposedTiles bs e g o D) hD hub hw he hd _ _ ok
  · intro p _
    simpa [transposedTiles,tracedTile] using traceOuter_len e D o [twin bs (o+e) (g+o) (o+e) 0 (D+o) p]
  · intro r q
    let Q:=(wordAddress g q).val
    let R:=(wordAddress e r).val
    change _ ≤ planeValue ((tracedTile bs e g o D (Q/2^D)).map (transposeBits e D)) ((Q%2^D)*2^e+R)
    rw [plane_map_read _ _ _ _ (fun v=>transposeBits_correct e D v (Q%2^D) R (Nat.mod_lt _ (by positivity)) (wordAddress e r).isLt shape)]
    exact near_tile_entry _ _ _ _ _ _ _
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
abbrev NearBlock (j g wt : ℕ) :=
  IntegerSchur (fun (r : Word (2*j+g-28)) (q : Word g)=>
    nearNat (ambient runningBits) (28-j-g) (List.ofFn r) (List.ofFn q)) wt 10000
def safeShape (j g D u t : ℕ) :=
  let e:=2*j+g-28
  let o:=28-j-g
  decide (D≤g ∧ 0<u ∧ e+u+(1+o)≤96 ∧ (g-D)+(D+t+(1+o))≤96)
def testTransposed (j g D u t wt : ℕ) :=
  let e:=2*j+g-28
  let o:=28-j-g
  safeShape j g D u t && transposeShapeOK e D &&
    transposePieceCheck runningBits e g o D 96 u t wt 10000 (rowWeights j g u)
def testInner (j g D u t wt : ℕ) :=
  let e:=2*j+g-28
  let o:=28-j-g
  safeShape j g D u t && innerPieceCheck runningBits e g o D 96 u t wt 10000 (rowWeights j g u)
theorem certifyTransposed (j g D u t wt : ℕ) (ok : testTransposed j g D u t wt=true) : NearBlock j g wt := by
  simp only [testTransposed,safeShape,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hD,hu,he,hd⟩,hs⟩,h⟩:=ok
  exact transposedPiece_sound _ _ _ _ _ _ _ _ _ _ _ hD hu (by decide) he hd hs h
theorem certifyInner (j g D u t wt : ℕ) (ok : testInner j g D u t wt=true) : NearBlock j g wt := by
  simp only [testInner,safeShape,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hD,hu,he,hd⟩,h⟩:=ok
  exact innerPiece_sound _ _ _ _ _ _ _ _ _ _ _ hD hu (by decide) he hd h
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleSymmetry OMA.ShuffleBitDP
def revCode : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => 2*revCode n (x % 2^n) + (1 - (x/2^n)%2)
def revMask : ℕ → ℕ → ℕ
  | 0,v => v &&& 1
  | n+1,v =>
    if v=0 then 0 else if v=lowMask (2^(n+1)) then v else
      revMask n (projectBit (n+1) 0 true v) |||
        (revMask n (projectBit (n+1) 0 false v) <<< (2^n))
theorem revCode_lt (n x : ℕ) : revCode n x < 2^n := by
  induction n generalizing x with
  | zero => simp [revCode]
  | succ n ih =>
    simp only [revCode,pow_succ]
    have h := ih (x%2^n)
    omega
theorem revMask_bound (n v : ℕ) : revMask n v < 2^(2^n) := by
  induction n generalizing v with
  | zero =>
    simp only [revMask,pow_zero,pow_one]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  | succ n ih =>
    rw [revMask]
    split_ifs with h0 h1
    · positivity
    · rw [h1,lowMask,Nat.one_shiftLeft]
      have h : 0<2^(2^(n+1)) := by positivity
      omega
    · apply Nat.or_lt_two_pow
      · exact lt_of_lt_of_le (ih _) (Nat.pow_le_pow_right (n:=2) (by decide) (by rw [pow_succ];omega))
      · have h:=lane_shift_bound _ (2^n) (2^n) (ih (projectBit (n+1) 0 false v))
        simpa only [pow_succ,←two_mul,Nat.mul_comm] using h
theorem revMask_bit (n v q : ℕ) (hq : q<2^n) :
    (revMask n v).testBit q = v.testBit (revCode n q) := by
  induction n generalizing q v with
  | zero =>
    have hq0 : q=0 := by simpa using hq
    simp [revMask,revCode,hq0,Nat.testBit_and]
  | succ n ih =>
    let k:=2^n
    have pos : 0<k := by dsimp [k];positivity
    have h2 : q<2*k := by simpa only [k,pow_succ,Nat.mul_comm] using hq
    rw [revMask]
    split_ifs with h0 h1
    · simp [h0]
    · rw [h1]
      simp only [lowMask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hq,revCode_lt,decide_true]
    · by_cases less : q<k
      · have h := ih (projectBit (n+1) 0 true v) q less
        have p := project_bit_any (n+1) 0 v 0 (revCode n q) true (by decide) (by simpa using revCode_lt n q)
        simp only [pow_zero,mul_one,Nat.add_zero,Bool.toNat_true] at p
        simp only [Nat.testBit_or,Nat.testBit_shiftLeft,show ¬2^n≤q by exact Nat.not_le.mpr less,
          decide_false,Bool.false_and,Bool.or_false]
        rw [h,p]
        have hless : q<2^n := less
        simp [revCode,Nat.mod_eq_of_lt hless,Nat.div_eq_of_lt hless,Nat.mul_comm]
      · let r:=q-k
        have hr : r<k := by dsimp [r];omega
        have eq : q=r+k := by dsimp [r];omega
        have outside := Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (revMask_bound n (projectBit (n+1) 0 true v))
            (Nat.pow_le_pow_right (n:=2) (by decide) (show 2^n≤q by omega)))
        have h:=ih (projectBit (n+1) 0 false v) r hr
        have p := project_bit_any (n+1) 0 v 0 (revCode n r) false (by decide) (by simpa using revCode_lt n r)
        simp only [pow_zero,mul_one,Nat.add_zero,Bool.toNat_false,Nat.zero_mul] at p
        have qm : q%k=r := by rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt hr]
        have qd : q/k=1 := by rw [eq,Nat.add_div_right _ pos,Nat.div_eq_of_lt hr]
        simp only [Nat.testBit_or,outside,Bool.false_or,Nat.testBit_shiftLeft,show 2^n≤q by omega,
          decide_true,Bool.true_and]
        change (revMask n (projectBit (n+1) 0 false v)).testBit r = _
        rw [h,p]
        change _=v.testBit (2*revCode n (q%k)+(1-(q/k)%2))
        simp [qm,qd,Nat.mul_comm]
theorem revCode_list (xs : List Bit) :
    revCode xs.length (packed xs 0) = packed (revFlip xs) 0 := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    have hr := OMA.ShuffleBitDP.rawBound xs
    rw [List.length_cons,revCode,raw_cons,Nat.mul_add_mod',Nat.mod_eq_of_lt hr,
      Nat.mul_comm b.val (2^xs.length),Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hr,Nat.add_zero,ih]
    simp only [revFlip,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      OMA.ShuffleRaw.raw_append,List.length_cons,List.length_nil,Nat.zero_add,pow_one]
    fin_cases b <;> simp [OMA.ShuffleSymmetry.flip,packed] <;> ring
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper
theorem address_dot_le {C : Type*} [Fintype C] (n : ℕ) (address : C ↪ Fin n)
    (a f : C → ℕ) (A F : ℕ → ℕ)
    (ha : ∀ c, a c ≤ A (address c).val) (hf : ∀ c, f c ≤ F (address c).val) :
    (∑ c, a c*f c) ≤ ∑ t ∈ Finset.range n, A t*F t := by
  calc
    _ ≤ ∑ c, A (address c).val * F (address c).val :=
      Finset.sum_le_sum fun c _=>Nat.mul_le_mul (ha c) (hf c)
    _ ≤ ∑ t : Fin n, A t.val * F t.val :=
      sum_injected_le address (fun t=> A t.val * F t.val)
    _ = _ := Fin.sum_univ_eq_sum_range (fun t=> A t*F t) n
theorem address_planes_le {C : Type*} [Fintype C] (d i : ℕ) (address : C ↪ Fin (2^d))
    (ms ps : List ℕ) (a f : C→ℕ)
    (ha : ∀ c, a c ≤ planeValue ms (i*2^d+(address c).val))
    (hf : ∀ c, f c ≤ planeValue ps (address c).val) :
    (∑ c, a c*f c) ≤ ∑ t ∈ Finset.range (2^d), planeValue ms (i*2^d+t)*planeValue ps t :=
  address_dot_le _ address a f _ _ ha hf
theorem address_multiProduct_le {C : Type*} [Fintype C] (e d w i : ℕ)
    (address : C ↪ Fin (2^d)) (ms ps : List ℕ) (a f : C→ℕ)
    (hp : ∀ p∈ps, p<2^(2^d)) (hm : ∀ m∈ms, m<2^(2^(e+d))) (hi : i<2^e)
    (hw : d+ps.length+ms.length≤w)
    (ha : ∀ c, a c ≤ planeValue ms (i*2^d+(address c).val))
    (hf : ∀ c, f c ≤ planeValue ps (address c).val) :
    (∑ c, a c*f c) ≤ wideDigit w (multiProduct e d w ps ms) i := by
  rw [multiProduct_digit _ _ _ _ _ hp hm hw _ hi]
  exact address_planes_le _ _ address ms ps a f ha hf
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleSymmetry OMA.ShuffleRaw
def codedWeights (n b seed : ℕ) := weightPlanes n b b (clip (b*2^n) seed)
def facing (rev : Bool) (n i : ℕ) := if rev then revCode n i else i
def orientedWeights (rev : Bool) (n b seed : ℕ) :=
  if rev then (codedWeights n b seed).map (revMask n) else codedWeights n b seed
def weightValue (rev : Bool) (n b seed i : ℕ) :=
  wideDigit b (clip (b*2^n) seed) (facing rev n i)
theorem orientedBound (rev : Bool) (n b seed : ℕ) (hb : 0<b) (p : ℕ) (hp:p∈orientedWeights rev n b seed) :
    p<2^(2^n) := by
  cases rev
  · exact weightPlanes_bound _ _ _ _ hb (clip_lt _ _) p hp
  · obtain ⟨x,_,rfl⟩:=List.mem_map.mp hp
    exact revMask_bound _ _
theorem orientedLen (rev : Bool) (n b seed : ℕ) : (orientedWeights rev n b seed).length=b := by
  cases rev <;> simp [orientedWeights,codedWeights,weightPlanes_size]
theorem orientedRead (rev : Bool) (n b seed i : ℕ) (hb:0<b) (hi:i<2^n) :
    planeValue (orientedWeights rev n b seed) i=weightValue rev n b seed i := by
  have digit (j : ℕ) (hj:j<2^n) : planeValue (codedWeights n b seed) j=wideDigit b (clip (b*2^n) seed) j := by
    rw [codedWeights,weightPlanes_read _ _ _ _ _ hb le_rfl hj (clip_lt _ _),Nat.mod_eq_of_lt]
    exact Nat.mod_lt _ (by positivity)
  cases rev with
  | false => exact digit i hi
  | true =>
    change planeValue ((codedWeights n b seed).map (revMask n)) i=_
    rw [plane_map_read _ _ _ _ (fun x=>revMask_bit n x i hi)]
    exact digit _ (revCode_lt _ _)
def sidePage (bs : List Bit) (rev : Bool) (e d o D w ib ob input output lhs rhs p : ℕ) :=
  let ms:=innerTile bs e d o D p
  if ms.all (· == 0) then true else
    let ps:=orientedWeights rev e ib input
    let value:=multiProduct D e w ps (clipPlanes (D+e) ms)
    testSegment (fun l=>decide (lhs*wideDigit w value l ≤ rhs*weightValue rev d ob output (p*2^D+l))) 0 (2^D)
theorem sidePages_sound (bs : List Bit) (rev : Bool) (e d o D w ib ob input output lhs rhs : ℕ)
    (hD:D≤d) (hib : 0 < ib) (hw:e+ib+(1+o)≤w)
    (H:∀ p<2^(d-D),sidePage bs rev e d o D w ib ob input output lhs rhs p=true)
    (q : Word d) : lhs*(∑ r : Word e, nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)*
      weightValue rev e ib input ((wordAddress e r).val)) ≤ rhs*weightValue rev d ob output ((wordAddress d q).val) := by
  let Q:=(wordAddress d q).val
  let p:=Q/2^D
  let l:=Q%2^D
  let ms:=innerTile bs e d o D p
  let ps:=orientedWeights rev e ib input
  have hp : p<2^(d-D) := ((splitWord d D hD q).1).isLt
  have hl : l<2^D := Nat.mod_lt _ (by positivity)
  have ex : p*2^D+l=Q := by simp [p,l,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have entry (r : Word e) : nearNat (ambient bs) o (List.ofFn r) (List.ofFn q) ≤
      planeValue ms (l*2^e+(wordAddress e r).val) := near_tile_inner _ _ _ _ _ _ _
  have ok:=H p hp
  by_cases z : ms.all (· == 0)=true
  · have zero (r : Word e) : nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)=0 := by
      have hh:=entry r
      rw [planeZero _ _ z] at hh
      omega
    simp [zero]
  change (if ms.all (· == 0) then true else testSegment (fun a=>decide
    (lhs*wideDigit w (multiProduct D e w ps (clipPlanes (D+e) ms)) a ≤
    rhs*weightValue rev d ob output (p*2^D+a))) 0 (2^D))=true at ok
  rw [if_neg z] at ok
  have result:=ofSegment ok l (Nat.zero_le _) (by simpa using hl)
  simp only [decide_eq_true_eq,ex] at result
  apply Nat.le_trans _ result
  apply Nat.mul_le_mul_left
  apply address_multiProduct_le D e w l (wordAddress e) (clipPlanes (D+e) ms) ps
    _ _ (orientedBound _ _ _ _ hib) (clipPlanes_bound _ _) hl
  · have hm : ms.length≤1+o := traceInner_len _ _ _ _
    simp only [clipPlanes,List.length_map,ps,orientedLen]
    omega
  · intro r
    rw [clipPlanes_read _ _ _ (by rw [pow_add];exact join_bound _ _ _ _ hl (wordAddress e r).isLt)]
    exact entry r
  · intro r
    exact (orientedRead _ _ _ _ _ hib (wordAddress e r).isLt).ge
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleRaw OMA.ShuffleColumns OMA.ShuffleSymmetry
def seedValue (rev : Bool) (n b seed : ℕ) (x : Word n) :=
  weightValue rev n b seed (wordAddress n x).val
theorem seed_reflect (n b seed : ℕ) (x : Word n) :
    seedValue true n b seed (flipWord x)=seedValue false n b seed x := by
  have hh:=revCode_list (List.ofFn (flipWord x))
  rw [List.length_ofFn,ofFn_flipWord,revFlip_invol] at hh
  change wideDigit b (clip (b*2^n) seed) (revCode n (packed (List.ofFn (flipWord x)) 0))=_
  rw [ofFn_flipWord,hh]
  rfl
def checkPositive (n b seed : ℕ) :=
  testSegment (fun i=>decide (0<weightValue false n b seed i)) 0 (2^n)
theorem pairSides_sound (bs : List Bit) (dual : revFlip (ambient bs)=ambient bs)
    (e g o Dr Dc w ub vb b u v wt scale : ℕ)
    (hr:Dr≤e) (hc:Dc≤g) (hu:0<ub) (hv:0<vb)
    (wr:g+vb+(1+o)≤w) (wc:e+ub+(1+o)≤w)
    (pos:checkPositive g vb v=true)
    (row:RangeCover (sidePage bs true g e o Dr w vb ub v u 1 b) 0 (2^(e-Dr)))
    (col:RangeCover (sidePage bs false e g o Dc w ub vb u v (scale^2*b) (wt^2)) 0 (2^(g-Dc))) :
    IntegerSchur (fun (r : Word e) (q : Word g)=>nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)) wt scale := by
  have R:=sidePages_sound bs true g e o Dr w vb ub v u 1 b hr hv wr
    (fun p hp=>row p (Nat.zero_le _) (by simpa using hp))
  have C:=sidePages_sound bs false e g o Dc w ub vb u v (scale^2*b) (wt^2) hc hu wc
    (fun p hp=>col p (Nat.zero_le _) (by simpa using hp))
  apply OMA.ShuffleSparse.integerSchur_of_two_vectors _
    (seedValue false g vb v) (fun r=>b*seedValue false e ub u r) wt scale
  · intro q
    exact of_decide_eq_true (ofSegment pos _ (Nat.zero_le _) (by simpa using (wordAddress g q).isLt))
  · intro r
    have hh:=R (flipWord r)
    change 1*(∑ q : Word g,nearNat (ambient bs) o (List.ofFn q) (List.ofFn (flipWord r))*seedValue true g vb v q) ≤
      b*seedValue true e ub u (flipWord r) at hh
    rw [one_mul,seed_reflect, ←(wordEquiv g).sum_comp (fun q=>nearNat (ambient bs) o (List.ofFn q) (List.ofFn (flipWord r))*seedValue true g vb v q)] at hh
    change (∑ q : Word g,nearNat (ambient bs) o (List.ofFn (flipWord q)) (List.ofFn (flipWord r))*seedValue true g vb v (flipWord q)) ≤ _ at hh
    simp only [seed_reflect,ofFn_flipWord,near_reflect _ _ _ _ dual] at hh
    exact hh
  · intro q
    have hh:=C q
    change (scale^2*b)*(∑ r : Word e,nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)*seedValue false e ub u r) ≤ _ at hh
    rw [Nat.mul_assoc,Finset.mul_sum] at hh
    simpa only [Nat.mul_left_comm b,seedValue] using hh
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def weights12D15S0 : ℕ := repeatWord 1 2 11 + weightIncrements 2 54 0x1c42a20310c4244088843083108880a08084223108431088c1038822310c8922222231088c422210a20c422222493083040888422210c4310a208430831088a080c420409c80
def weights12D15S1 : ℕ := repeatWord 1 2 15 + weightIncrements 2 491 0x1c0200c20843020259b000ce0c20ef226c0c8fb08208323eaeba88c8fa70ed43340c42a82034d8b8aa8ffbbaa682bb2d8338350810323ec20820c8fabaeab0eb8fead2ff92cebbbab63ba6a02cebab0ec20820eeecfabfeb4aa8ffbbaa4fabaff98ebabffffffd7ffabfea234a93eaffa42323ea8ffa5ffd75efabfe913e96ca917933ba362e2b98ffbbaa8834d434a93eaffa88c8fa2223bab108080c1034ac42040c8fa228820834a93eaffa42323e422234ac4148e903020323e88a20a080c8f2ba2323e422234aa43e96ca9248434a93eafd6908c8f908affa5fffd7beaffa44fa5b2a45e4bba88323e88a20e42454aaa5eaffa42321790888d2b10522983a2323e8434aa43e96ca9248891034ac420822310523e4228820832263ab0ec4310a0200c080a8afbbaa834b60ce0a6a0080200cd02b10810323ec20820d2a4fabfea2323eb42b108080c080c8fa228826700c20ecd4033500
def weights13D14S0 : ℕ := repeatWord 1 2 12 + weightIncrements 2 294 0x1c4223082882221088a20c431091022322488c8922210c422310888422210842231088924889102231082088c89222224922210c4222108888932222108422310b103082083224c20c8c8ad21090808080c8922222492b488924a942488934a9210c8924824aa92aa2488ad24c884310ad24d34a20ad310ad3224820842083108884223224888888490910892488888892488c42108892492488c892108852248842249249210c4223108892492488c892222223224924422492228821084223108888a102040889249248888924888888a424422492222222222222108422310a20c42224922210c4223108892492488c8922249249322488889248884310c42440889222488c8922210c422208210888421088c42224c891022310a20c42224922210c422208210c20d20
def weights13D14S1 : ℕ := repeatWord 1 2 14 + weightIncrements 2 418 0x7008030824c8a04030824a43232284093230202a0400d6a00ec20b60d2bab0843babfe63ae88d8ec20c8fb0820834d3eaffa88c8fad0d43382b10ed8eeefea2b4affaeecfba082d83bbc8aa0eeaffefabfebabfebbeffa5faffefabaebc8eaffa5faffefabfe88d34fabaea90fb23eaebffa4affb4ac8fb08323ec20820c8fabfea43ec8fabaebed3fe88c8fa42032263a90fb0820834a93eaffa2323e8893eaffffb4ffabfebfaffefabfea2323eaebab0ec8fabaffefabfe88c8fb108422323eb3a88208323eaffa2323ec43108080c080c8fb08208323eaebaac3ad0d424080323ec20820c8fabaec4323eafabed3ae88c8fa4203234eea43ec208080d080ca80
def weights14D13S0 : ℕ := repeatWord 1 2 13 + weightIncrements 2 191 0x7420308310d10310a880c4210888431088c103440c4310e20a2088c428202220210a2088c42221091022310a20c42040a20843082e100c20c20c209aa00d210c42b4c20a20ad32248888932210c43109102b4c89223232210c4223040c422304081031088843082e20210c431082084222882221088c89310c4210c208208884223224c4310a20842221084223108892488910223108208884222224922210c42231088932222108422310804025100c4210c431088b1022310a20c425100c4223040810310c89222882082224c888c8922210c4223040c42a20310c8c88431088c102620388308310b44031088c1026900
def weights14D13S1 : ℕ := repeatWord 1 3 13 + weightIncrements 3 611 0x1a20800c20932302020203083bc888eeaa4c8a1024c8c20ef2223bad24ad3b6310eb3bc8820c20ef224080308310d102a100ae88b8feed8eefea223ffebbfefabae88c8fabfea2323ec8fafffffbeaffad2b23eed8eefb3abaebabf5aefbfe97ebfb8eac2baebbecd3cfff5ffffff5affff5ffe96caf5d56b7ff5d6bfabffd7beaffaafff5fad7fafabfea2323eaffa2323e8893eaffffb4ffabfebfeffbeaffa88c8c8c4323eaebafb4ffa2323ec8f92ff5d7beaffa4bffd7fbffd7a5ffd75efabffd7b4f92bffd7ff5d797abfea234a93eaffa42323e4224f92ff5d7beaffa4fa4224fb08323ec20820c8fabaeab0ec8fabafea3e488d34fa420250f30a90323eaffa2323e8893eaebfe63e4affaebbfefabfe88c8fbabb10c8fabaffed3fe88c893083224c20820c8d3b2909308350
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def testE12D15S0 := sidePage runningBits true 15 11 1 5 96 2 2 weights12D15S1 weights12D15S0 1 256
def testE12D15S1 := sidePage runningBits false 11 15 1 9 96 2 2 weights12D15S0 weights12D15S1 25600000000 887000425249
def testE13D14S0 := sidePage runningBits true 14 12 1 6 96 2 2 weights13D14S1 weights13D14S0 1 128
def testE13D14S1 := sidePage runningBits false 12 14 1 8 96 2 2 weights13D14S0 weights13D14S1 12800000000 857400069681
def testE14D13S0 := sidePage runningBits true 13 13 1 7 96 3 2 weights14D13S1 weights14D13S0 1 128
def testE14D13S1 := sidePage runningBits false 13 13 1 7 96 2 3 weights14D13S0 weights14D13S1 12800000000 895300117209
end OMA.ShuffleWhole
end
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
inductive NumericalJob where
  | lower (g : ℕ)
  | far (j k u t wt : ℕ)
  | inner (j g d u t wt : ℕ)
  | transposed (j g d u t wt : ℕ)
  | side0 (p : ℕ)
  | side1 (p : ℕ)
  | side2 (p : ℕ)
  | side3 (p : ℕ)
  | side4 (p : ℕ)
  | side5 (p : ℕ)
  deriving DecidableEq
def verifyJob : NumericalJob→Bool
  | .lower i => OMA.ShuffleFIFOLower.Table.Width15.fastGroupCheck i
  | .far j k u t wt => classLimit runningBits j k u t wt 10000
  | .inner j g d u t wt => testInner j g d u t wt
  | .transposed j g d u t wt => testTransposed j g d u t wt
  | .side0 p => OMA.ShuffleRaw.testSegment testE12D15S0 p 8
  | .side1 p => OMA.ShuffleRaw.testSegment testE12D15S1 p 8
  | .side2 p => OMA.ShuffleRaw.testSegment testE13D14S0 p 8
  | .side3 p => OMA.ShuffleRaw.testSegment testE13D14S1 p 8
  | .side4 p => OMA.ShuffleRaw.testSegment testE14D13S0 p 8
  | .side5 p => OMA.ShuffleRaw.testSegment testE14D13S1 p 8
def allJobs : Array NumericalJob := #[
  .lower 0,
  .lower 1,
  .lower 2,
  .lower 3,
  .lower 4,
  .lower 5,
  .lower 6,
  .lower 7,
  .lower 8,
  .lower 9,
  .lower 10,
  .lower 11,
  .lower 12,
  .lower 13,
  .lower 14,
  .lower 15,
  .lower 16,
  .lower 17,
  .lower 18,
  .lower 19,
  .lower 20,
  .lower 21,
  .lower 22,
  .lower 23,
  .lower 24,
  .lower 25,
  .lower 26,
  .lower 27,
  .lower 28,
  .lower 29,
  .far 1 0 1 1 26458,
  .far 2 0 1 1 52916,
  .far 2 1 1 1 52916,
  .far 3 0 5 5 92347,
  .far 3 1 5 5 92347,
  .far 4 0 6 7 145075,
  .far 4 1 6 7 145075,
  .far 4 2 6 7 145075,
  .far 5 0 7 8 197746,
  .far 5 1 7 8 197746,
  .far 5 2 7 8 197746,
  .far 6 0 8 10 258101,
  .far 6 1 8 10 258101,
  .far 6 2 8 10 258101,
  .far 6 3 8 10 258101,
  .far 7 0 8 11 327719,
  .far 7 1 8 11 327719,
  .far 7 2 8 11 327719,
  .far 7 3 8 11 327719,
  .far 8 0 8 11 420629,
  .far 8 1 8 11 420629,
  .far 8 2 8 11 420629,
  .far 8 3 8 11 420629,
  .far 8 4 8 11 420629,
  .far 9 0 11 15 498098,
  .far 9 1 11 15 498098,
  .far 9 2 11 15 498098,
  .far 9 3 11 15 498098,
  .far 9 4 11 15 498098,
  .far 10 0 11 15 581418,
  .far 10 1 11 15 581418,
  .far 10 2 11 15 581418,
  .far 10 3 11 15 581418,
  .far 10 4 11 15 581418,
  .far 10 5 11 15 581418,
  .far 11 0 9 14 651808,
  .far 11 1 9 14 651808,
  .far 11 2 9 14 651808,
  .far 11 3 9 14 651808,
  .far 11 4 9 14 651808,
  .far 11 5 9 14 651808,
  .far 12 0 9 14 724839,
  .far 12 1 9 14 724839,
  .far 12 2 9 14 724839,
  .far 12 3 9 14 724839,
  .far 12 4 9 14 724839,
  .far 12 5 9 14 724839,
  .far 12 6 9 14 724839,
  .far 13 0 10 16 746404,
  .far 13 1 10 16 746404,
  .far 13 2 10 16 746404,
  .far 13 3 10 16 746404,
  .far 13 4 10 16 746404,
  .far 13 5 10 16 746404,
  .far 13 6 10 16 746404,
  .far 14 0 10 16 762850,
  .far 14 1 10 16 762850,
  .far 14 2 10 16 762850,
  .far 14 3 10 16 762850,
  .far 14 4 10 16 762850,
  .far 14 5 10 16 762850,
  .far 14 6 10 16 762850,
  .far 14 7 10 16 762850,
  .inner 1 26 20 1 1 26458,
  .inner 2 24 18 1 1 52916,
  .inner 2 25 19 1 1 51962,
  .transposed 3 22 18 1 2 92196,
  .transposed 3 23 19 1 1 84262,
  .inner 3 24 18 1 2 115759,
  .transposed 4 20 16 1 2 141775,
  .transposed 4 21 17 1 1 126886,
  .transposed 4 22 18 2 3 135423,
  .inner 4 23 17 1 2 155564,
  .transposed 5 18 14 1 3 311127,
  .transposed 5 19 15 1 2 167929,
  .transposed 5 20 16 2 3 197241,
  .transposed 6 16 12 1 3 243516,
  .transposed 6 17 13 1 2 221811,
  .transposed 11 6 3 1 6 1079815,
  .transposed 12 4 3 1 7 1147999,
  .transposed 12 5 3 1 5 327262,
  .transposed 13 2 2 1 7 1179661,
  .transposed 13 3 3 1 5 268329,
  .transposed 14 1 1 1 1 0,
  .transposed 5 21 17 1 2 205427,
  .transposed 5 22 16 1 3 276948,
  .transposed 6 18 14 2 4 269850,
  .transposed 6 19 15 2 3 227104,
  .transposed 6 20 16 2 4 223751,
  .transposed 6 21 17 1 3 399750,
  .transposed 7 14 11 1 4 317491,
  .transposed 7 15 12 1 2 251794,
  .transposed 7 16 12 2 4 322272,
  .transposed 7 17 13 2 4 283522,
  .transposed 7 18 14 2 5 297197,
  .transposed 7 19 15 1 4 493964,
  .transposed 7 20 16 1 4 521249,
  .transposed 8 12 9 1 4 411947,
  .transposed 8 13 10 1 3 344094,
  .transposed 8 14 11 2 5 419464,
  .transposed 8 15 12 2 4 297409,
  .transposed 8 16 12 2 5 383940,
  .transposed 8 17 13 2 5 348158,
  .transposed 8 18 14 2 5 365622,
  .transposed 8 19 15 1 4 605641,
  .transposed 9 10 8 1 5 529623,
  .transposed 9 11 8 1 3 394209,
  .transposed 9 12 9 3 7 525478,
  .transposed 9 13 10 1 4 476341,
  .transposed 9 14 11 2 6 451145,
  .transposed 9 15 12 1 4 733553,
  .transposed 9 16 12 2 6 470715,
  .transposed 9 17 13 1 5 724776,
  .transposed 9 18 14 1 5 771363,
  .transposed 10 8 5 1 5 625540,
  .transposed 10 9 6 1 3 315278,
  .transposed 10 10 7 3 8 665854,
  .transposed 10 11 8 1 4 540833,
  .transposed 10 12 9 2 6 538271,
  .transposed 10 13 10 1 5 751399,
  .transposed 10 14 11 2 6 592351,
  .transposed 10 15 12 1 5 842259,
  .transposed 10 16 12 1 5 880228,
  .transposed 10 17 13 1 6 929732,
  .transposed 11 7 4 1 4 289828,
  .transposed 11 8 5 4 10 794580,
  .transposed 11 9 6 1 5 620806,
  .transposed 11 10 7 2 7 658198,
  .transposed 11 11 8 1 5 696563,
  .transposed 11 12 9 3 7 624132,
  .transposed 11 13 10 1 6 955825,
  .transposed 11 14 11 1 6 994385,
  .transposed 11 15 12 1 6 893757,
  .transposed 11 16 12 1 6 960261,
  .transposed 12 6 3 1 7 1332967,
  .transposed 12 7 4 1 5 539352,
  .transposed 12 8 5 4 9 779350,
  .transposed 12 9 6 1 6 699500,
  .transposed 12 10 7 2 8 729586,
  .transposed 12 11 8 1 6 861511,
  .transposed 12 12 9 1 6 1060425,
  .transposed 12 13 10 1 6 940585,
  .transposed 12 14 11 1 7 918967,
  .transposed 13 4 3 1 7 1380471,
  .transposed 13 5 3 1 5 402493,
  .transposed 13 6 3 1 7 1199709,
  .transposed 13 7 4 1 6 679412,
  .transposed 13 8 5 4 10 772345,
  .transposed 13 9 6 1 7 784921,
  .transposed 13 10 7 1 7 997698,
  .transposed 13 11 8 1 7 966954,
  .transposed 13 12 9 1 7 995038,
  .transposed 13 13 10 1 7 914714,
  .transposed 14 0 0 1 7 910000,
  .transposed 14 2 0 1 8 1401321,
  .transposed 14 3 0 1 6 313369,
  .transposed 14 4 3 1 8 1175415,
  .transposed 14 5 3 1 6 518074,
  .transposed 14 6 3 1 8 1180848,
  .transposed 14 7 4 1 7 715263,
  .transposed 14 8 5 1 7 972009,
  .transposed 14 9 6 1 7 859535,
  .transposed 14 10 7 1 8 1035906,
  .transposed 14 11 8 1 8 942020,
  .transposed 14 12 8 1 8 913401,
  .side0 0,
  .side0 8,
  .side0 16,
  .side0 24,
  .side0 32,
  .side0 40,
  .side0 48,
  .side0 56,
  .side1 0,
  .side1 8,
  .side1 16,
  .side1 24,
  .side1 32,
  .side1 40,
  .side1 48,
  .side1 56,
  .side2 0,
  .side2 8,
  .side2 16,
  .side2 24,
  .side2 32,
  .side2 40,
  .side2 48,
  .side2 56,
  .side3 0,
  .side3 8,
  .side3 16,
  .side3 24,
  .side3 32,
  .side3 40,
  .side3 48,
  .side3 56,
  .side4 0,
  .side4 8,
  .side4 16,
  .side4 24,
  .side4 32,
  .side4 40,
  .side4 48,
  .side4 56,
  .side5 0,
  .side5 8,
  .side5 16,
  .side5 24,
  .side5 32,
  .side5 40,
  .side5 48,
  .side5 56]
def jobAt (i : ℕ) := allJobs.getD i (.lower 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem numericalCase (i : Fin 243) : verifyJob (jobAt i.val)=true := by
  fin_cases i <;> decide +kernel
theorem getChecked (job : NumericalJob) (i : Fin 243) (h:jobAt i.val=job) : verifyJob job=true := h ▸ numericalCase i
theorem knownLower (g : ℕ) (i : Fin 243) (h:jobAt i.val=.lower g) :
    OMA.ShuffleFIFOLower.Table.Width15.fastGroupCheck g=true := getChecked _ i h
theorem indexedFar (j k u t wt : ℕ) (pos:0<u) (i : Fin 243) (h:jobAt i.val=.far j k u t wt) :
    FarWeightBlock (ambient runningBits) j k wt 10000 :=
  classLimit_sound _ _ _ _ _ _ _ pos (getChecked _ i h)
theorem indexedInner (j g d u t wt : ℕ) (i : Fin 243) (h:jobAt i.val=.inner j g d u t wt) : NearBlock j g wt := certifyInner _ _ _ _ _ _ (getChecked _ i h)
theorem indexedTransposed (j g d u t wt : ℕ) (i : Fin 243) (h:jobAt i.val=.transposed j g d u t wt) : NearBlock j g wt := certifyTransposed _ _ _ _ _ _ (getChecked _ i h)
theorem knownSide0 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side0 p) : OMA.ShuffleRaw.testSegment testE12D15S0 p 8=true := getChecked _ i h
theorem knownSide1 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side1 p) : OMA.ShuffleRaw.testSegment testE12D15S1 p 8=true := getChecked _ i h
theorem knownSide2 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side2 p) : OMA.ShuffleRaw.testSegment testE13D14S0 p 8=true := getChecked _ i h
theorem knownSide3 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side3 p) : OMA.ShuffleRaw.testSegment testE13D14S1 p 8=true := getChecked _ i h
theorem knownSide4 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side4 p) : OMA.ShuffleRaw.testSegment testE14D13S0 p 8=true := getChecked _ i h
theorem knownSide5 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side5 p) : OMA.ShuffleRaw.testSegment testE14D13S1 p 8=true := getChecked _ i h
end OMA.ShuffleWhole

namespace OMA.ShuffleFIFOLower.Table.Width15
open OMA.S_oeis_a384728 OMA.ShuffleFIFOLower OMA.ShuffleFIFOLower.Table
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem groups_ok (g : ℕ) (h:g<30) : fastGroupCheck g=true :=
  OMA.ShuffleWhole.knownLower g ⟨g,by omega⟩ (by change OMA.ShuffleWhole.jobAt g = .lower g; interval_cases g <;> decide)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pages_ok (p : ℕ) (h : p<119) : fastPageCheck p=true := by
  have hg : p/4 < 30 := by omega
  have hm : p%4 < 4 := Nat.mod_lt _ (by decide)
  have hp : (p/4)*4+p%4=p := by
    rw [mul_comm (p/4)]; exact Nat.div_add_mod _ _
  have hc := groups_ok (p/4) hg
  unfold fastGroupCheck at hc
  have hh := List.all_eq_true.mp hc (p%4) (List.mem_range.mpr hm)
  rwa [hp,if_pos h] at hh
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem all_rows (i : Fin 15208) : certified i := by
  have hp : i.val/128 < 119 := by omega
  have hi : i.val%128 < 128 := Nat.mod_lt _ (by decide)
  have hidx : (i.val/128)*128+i.val%128=i.val := by
    rw [mul_comm (i.val/128)]; exact Nat.div_add_mod _ _
  have hb : (i.val/128)*128+i.val%128 < 15208 := by rw [hidx]; exact i.isLt
  have ht := pages_ok (i.val/128) hp
  unfold fastPageCheck at ht
  have h := List.all_eq_true.mp ht (i.val%128) (List.mem_range.mpr hi)
  rw [dif_pos hb] at h
  rw [show (⟨(i.val/128)*128+i.val%128,hb⟩ : Fin 15208)=i from Fin.ext hidx] at h
  exact OMA.FastLower.fastRow_sound table h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem width15_window (n : ℕ) :
    (1640600:ℕ)^n * 622 ≤ (1000000:ℕ)*1000000^n *
      ∑ d ∈ Finset.range (30+1), numRoots (alternating (n:=n+d)) := by
  change _ * weight table 0 ≤ _
  exact checked_stationary_root_growth table 15 1640600 1000000 1000000 30 0 initial_ok all_rows n
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem alternating_blocks_exceed_1023 (N : ℕ) :
    ∃ n ≥ N, 1023^((n+14-1)/14) < numRoots (alternating (n:=n)) := by
  exact OMA.ShuffleStationaryCompare.exists_block_from_window_growth
    (fun n => numRoots (alternating (n:=n))) (p:=1640600) (q:=1000000) (U:=1000000)
    (M:=30) (w:=622) (L:=14) (B:=1023)
    (by decide) (by decide) (by decide) (by decide) (by decide) width15_window N
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem alternating_power_gap (N : ℕ) :
    ∃ n ≥ N, 1023^n < (numRoots (alternating (n:=n)))^14 := by
  obtain ⟨n,hn,hh⟩ := alternating_blocks_exceed_1023 N
  refine ⟨n,hn,?_⟩
  have hd := Nat.div_add_mod (n+14-1) 14
  have hm := Nat.mod_lt (n+14-1) (by decide : 0<(14:ℕ))
  have hl : n≤14*((n+14-1)/14) := by omega
  calc
    1023^n ≤ 1023^(14*((n+14-1)/14)) := Nat.pow_le_pow_right (by decide) hl
    _ = (1023^((n+14-1)/14))^14 := by rw [←pow_mul,mul_comm (14:ℕ)]
    _ < _ := Nat.pow_lt_pow_left hh (by decide)
end OMA.ShuffleFIFOLower.Table.Width15
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleRaw
set_option maxRecDepth 16384 in
theorem GramCertified01W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 1 0 26458 10000 :=
  indexedFar 1 0 1 1 26458 (by decide) ⟨30,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified02W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 2 0 52916 10000 :=
  indexedFar 2 0 1 1 52916 (by decide) ⟨31,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified02W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 2 1 52916 10000 :=
  indexedFar 2 1 1 1 52916 (by decide) ⟨32,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified03W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 3 0 92347 10000 :=
  indexedFar 3 0 5 5 92347 (by decide) ⟨33,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified03W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 3 1 92347 10000 :=
  indexedFar 3 1 5 5 92347 (by decide) ⟨34,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified04W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 4 0 145075 10000 :=
  indexedFar 4 0 6 7 145075 (by decide) ⟨35,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified04W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 4 1 145075 10000 :=
  indexedFar 4 1 6 7 145075 (by decide) ⟨36,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified04W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 4 2 145075 10000 :=
  indexedFar 4 2 6 7 145075 (by decide) ⟨37,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified05W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 5 0 197746 10000 :=
  indexedFar 5 0 7 8 197746 (by decide) ⟨38,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified05W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 5 1 197746 10000 :=
  indexedFar 5 1 7 8 197746 (by decide) ⟨39,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified05W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 5 2 197746 10000 :=
  indexedFar 5 2 7 8 197746 (by decide) ⟨40,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified06W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 6 0 258101 10000 :=
  indexedFar 6 0 8 10 258101 (by decide) ⟨41,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified06W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 6 1 258101 10000 :=
  indexedFar 6 1 8 10 258101 (by decide) ⟨42,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified06W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 6 2 258101 10000 :=
  indexedFar 6 2 8 10 258101 (by decide) ⟨43,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified06W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 6 3 258101 10000 :=
  indexedFar 6 3 8 10 258101 (by decide) ⟨44,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified07W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 7 0 327719 10000 :=
  indexedFar 7 0 8 11 327719 (by decide) ⟨45,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified07W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 7 1 327719 10000 :=
  indexedFar 7 1 8 11 327719 (by decide) ⟨46,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified07W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 7 2 327719 10000 :=
  indexedFar 7 2 8 11 327719 (by decide) ⟨47,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified07W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 7 3 327719 10000 :=
  indexedFar 7 3 8 11 327719 (by decide) ⟨48,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified08W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 8 0 420629 10000 :=
  indexedFar 8 0 8 11 420629 (by decide) ⟨49,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified08W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 8 1 420629 10000 :=
  indexedFar 8 1 8 11 420629 (by decide) ⟨50,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified08W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 8 2 420629 10000 :=
  indexedFar 8 2 8 11 420629 (by decide) ⟨51,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified08W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 8 3 420629 10000 :=
  indexedFar 8 3 8 11 420629 (by decide) ⟨52,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified08W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 8 4 420629 10000 :=
  indexedFar 8 4 8 11 420629 (by decide) ⟨53,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified09W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 9 0 498098 10000 :=
  indexedFar 9 0 11 15 498098 (by decide) ⟨54,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified09W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 9 1 498098 10000 :=
  indexedFar 9 1 11 15 498098 (by decide) ⟨55,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified09W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 9 2 498098 10000 :=
  indexedFar 9 2 11 15 498098 (by decide) ⟨56,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified09W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 9 3 498098 10000 :=
  indexedFar 9 3 11 15 498098 (by decide) ⟨57,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified09W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 9 4 498098 10000 :=
  indexedFar 9 4 11 15 498098 (by decide) ⟨58,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 0 581418 10000 :=
  indexedFar 10 0 11 15 581418 (by decide) ⟨59,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 1 581418 10000 :=
  indexedFar 10 1 11 15 581418 (by decide) ⟨60,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 2 581418 10000 :=
  indexedFar 10 2 11 15 581418 (by decide) ⟨61,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 3 581418 10000 :=
  indexedFar 10 3 11 15 581418 (by decide) ⟨62,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 4 581418 10000 :=
  indexedFar 10 4 11 15 581418 (by decide) ⟨63,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W05 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 5 581418 10000 :=
  indexedFar 10 5 11 15 581418 (by decide) ⟨64,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 0 651808 10000 :=
  indexedFar 11 0 9 14 651808 (by decide) ⟨65,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 1 651808 10000 :=
  indexedFar 11 1 9 14 651808 (by decide) ⟨66,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 2 651808 10000 :=
  indexedFar 11 2 9 14 651808 (by decide) ⟨67,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 3 651808 10000 :=
  indexedFar 11 3 9 14 651808 (by decide) ⟨68,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 4 651808 10000 :=
  indexedFar 11 4 9 14 651808 (by decide) ⟨69,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W05 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 5 651808 10000 :=
  indexedFar 11 5 9 14 651808 (by decide) ⟨70,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 0 724839 10000 :=
  indexedFar 12 0 9 14 724839 (by decide) ⟨71,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 1 724839 10000 :=
  indexedFar 12 1 9 14 724839 (by decide) ⟨72,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 2 724839 10000 :=
  indexedFar 12 2 9 14 724839 (by decide) ⟨73,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 3 724839 10000 :=
  indexedFar 12 3 9 14 724839 (by decide) ⟨74,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 4 724839 10000 :=
  indexedFar 12 4 9 14 724839 (by decide) ⟨75,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W05 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 5 724839 10000 :=
  indexedFar 12 5 9 14 724839 (by decide) ⟨76,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W06 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 6 724839 10000 :=
  indexedFar 12 6 9 14 724839 (by decide) ⟨77,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 0 746404 10000 :=
  indexedFar 13 0 10 16 746404 (by decide) ⟨78,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 1 746404 10000 :=
  indexedFar 13 1 10 16 746404 (by decide) ⟨79,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 2 746404 10000 :=
  indexedFar 13 2 10 16 746404 (by decide) ⟨80,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 3 746404 10000 :=
  indexedFar 13 3 10 16 746404 (by decide) ⟨81,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 4 746404 10000 :=
  indexedFar 13 4 10 16 746404 (by decide) ⟨82,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W05 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 5 746404 10000 :=
  indexedFar 13 5 10 16 746404 (by decide) ⟨83,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W06 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 6 746404 10000 :=
  indexedFar 13 6 10 16 746404 (by decide) ⟨84,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 0 762850 10000 :=
  indexedFar 14 0 10 16 762850 (by decide) ⟨85,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 1 762850 10000 :=
  indexedFar 14 1 10 16 762850 (by decide) ⟨86,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 2 762850 10000 :=
  indexedFar 14 2 10 16 762850 (by decide) ⟨87,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 3 762850 10000 :=
  indexedFar 14 3 10 16 762850 (by decide) ⟨88,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 4 762850 10000 :=
  indexedFar 14 4 10 16 762850 (by decide) ⟨89,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W05 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 5 762850 10000 :=
  indexedFar 14 5 10 16 762850 (by decide) ⟨90,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W06 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 6 762850 10000 :=
  indexedFar 14 6 10 16 762850 (by decide) ⟨91,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W07 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 7 762850 10000 :=
  indexedFar 14 7 10 16 762850 (by decide) ⟨92,by decide⟩ (by decide)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleSymmetry OMA.ShuffleCompactAssembly
def exactRows : List (List ℕ) := [[10000], [26458, 26458], [52916, 51962, 52916], [92196, 84262, 115759, 92347], [141775, 126886, 135423, 155564, 145075], [311127, 167929, 197241, 205427, 276948, 197746], [243516, 221811, 269850, 227104, 223751, 399750, 258101], [317491, 251794, 322272, 283522, 297197, 493964, 521249, 327719], [411947, 344094, 419464, 297409, 383940, 348158, 365622, 605641, 420629], [529623, 394209, 525478, 476341, 451145, 733553, 470715, 724776, 771363, 498098], [625540, 315278, 665854, 540833, 538271, 751399, 592351, 842259, 880228, 929732, 581418], [1079815, 289828, 794580, 620806, 658198, 696563, 624132, 955825, 994385, 893757, 960261, 651808], [1147999, 327262, 1332967, 539352, 779350, 699500, 729586, 861511, 1060425, 940585, 918967, 941807, 724839], [1179661, 268329, 1380471, 402493, 1199709, 679412, 772345, 784921, 997698, 966954, 995038, 914714, 925959, 746404], [910000, 0, 1401321, 313369, 1175415, 518074, 1180848, 715263, 972009, 859535, 1035906, 942020, 913401, 946203, 762850]]
def exactBound (j g : ℕ) : ℕ := ((exactRows.getD j []).getD (g-(28-2*j)) 0)
theorem exactBudget : RowBudget exactBound 10000 1023 := by
  intro d
  fin_cases d <;> decide +kernel
theorem farAll (j : Fin 15) : IntegerSchur (fun (c : Word j.val) (r : Word (28-j.val))=>natPair (ambient runningBits) (List.ofFn c) (List.ofFn r)) (exactBound j (28-j)) 10000 := by
  apply far_of_half_weights _ (by decide) (by decide) _ _ _ (by have :=j.isLt; omega)
  intro k hk
  fin_cases j
  · change k≤0 at hk
    interval_cases k
    · exact far_zero _ _
  · change k≤0 at hk
    interval_cases k
    · exact GramCertified01W00
  · change k≤1 at hk
    interval_cases k
    · exact GramCertified02W00
    · exact GramCertified02W01
  · change k≤1 at hk
    interval_cases k
    · exact GramCertified03W00
    · exact GramCertified03W01
  · change k≤2 at hk
    interval_cases k
    · exact GramCertified04W00
    · exact GramCertified04W01
    · exact GramCertified04W02
  · change k≤2 at hk
    interval_cases k
    · exact GramCertified05W00
    · exact GramCertified05W01
    · exact GramCertified05W02
  · change k≤3 at hk
    interval_cases k
    · exact GramCertified06W00
    · exact GramCertified06W01
    · exact GramCertified06W02
    · exact GramCertified06W03
  · change k≤3 at hk
    interval_cases k
    · exact GramCertified07W00
    · exact GramCertified07W01
    · exact GramCertified07W02
    · exact GramCertified07W03
  · change k≤4 at hk
    interval_cases k
    · exact GramCertified08W00
    · exact GramCertified08W01
    · exact GramCertified08W02
    · exact GramCertified08W03
    · exact GramCertified08W04
  · change k≤4 at hk
    interval_cases k
    · exact GramCertified09W00
    · exact GramCertified09W01
    · exact GramCertified09W02
    · exact GramCertified09W03
    · exact GramCertified09W04
  · change k≤5 at hk
    interval_cases k
    · exact GramCertified10W00
    · exact GramCertified10W01
    · exact GramCertified10W02
    · exact GramCertified10W03
    · exact GramCertified10W04
    · exact GramCertified10W05
  · change k≤5 at hk
    interval_cases k
    · exact GramCertified11W00
    · exact GramCertified11W01
    · exact GramCertified11W02
    · exact GramCertified11W03
    · exact GramCertified11W04
    · exact GramCertified11W05
  · change k≤6 at hk
    interval_cases k
    · exact GramCertified12W00
    · exact GramCertified12W01
    · exact GramCertified12W02
    · exact GramCertified12W03
    · exact GramCertified12W04
    · exact GramCertified12W05
    · exact GramCertified12W06
  · change k≤6 at hk
    interval_cases k
    · exact GramCertified13W00
    · exact GramCertified13W01
    · exact GramCertified13W02
    · exact GramCertified13W03
    · exact GramCertified13W04
    · exact GramCertified13W05
    · exact GramCertified13W06
  · change k≤7 at hk
    interval_cases k
    · exact GramCertified14W00
    · exact GramCertified14W01
    · exact GramCertified14W02
    · exact GramCertified14W03
    · exact GramCertified14W04
    · exact GramCertified14W05
    · exact GramCertified14W06
    · exact GramCertified14W07
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleComplete
open OMA.S_oeis_a384728 OMA.ShuffleUpper
theorem disproof_of_upper_certificate
    (upper : BlockCertificate (List.ofFn (pre 14)) 10000 1023) :
    ¬ (type_of% @OMA.S_oeis_a384728.main) := by
  exact OMA.ShuffleStationaryConclusion.disproof_of_alternating_power_gap
    (upper_all_14 (certificate_estimate _ 10000 1023 (by decide) upper))
    (OMA.ShuffleFIFOLower.Table.Width15.alternating_power_gap 1)
end OMA.ShuffleComplete
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleRaw
set_option maxRecDepth 16384 in
theorem NearInner01D26 : NearBlock 1 26 26458 := indexedInner 1 26 20 1 1 26458 ⟨93,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner02D24 : NearBlock 2 24 52916 := indexedInner 2 24 18 1 1 52916 ⟨94,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner02D25 : NearBlock 2 25 51962 := indexedInner 2 25 19 1 1 51962 ⟨95,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner03D22 : NearBlock 3 22 92196 := indexedTransposed 3 22 18 1 2 92196 ⟨96,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner03D23 : NearBlock 3 23 84262 := indexedTransposed 3 23 19 1 1 84262 ⟨97,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner03D24 : NearBlock 3 24 115759 := indexedInner 3 24 18 1 2 115759 ⟨98,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner04D20 : NearBlock 4 20 141775 := indexedTransposed 4 20 16 1 2 141775 ⟨99,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner04D21 : NearBlock 4 21 126886 := indexedTransposed 4 21 17 1 1 126886 ⟨100,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner04D22 : NearBlock 4 22 135423 := indexedTransposed 4 22 18 2 3 135423 ⟨101,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner04D23 : NearBlock 4 23 155564 := indexedInner 4 23 17 1 2 155564 ⟨102,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner05D18 : NearBlock 5 18 311127 := indexedTransposed 5 18 14 1 3 311127 ⟨103,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner05D19 : NearBlock 5 19 167929 := indexedTransposed 5 19 15 1 2 167929 ⟨104,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner05D20 : NearBlock 5 20 197241 := indexedTransposed 5 20 16 2 3 197241 ⟨105,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner06D16 : NearBlock 6 16 243516 := indexedTransposed 6 16 12 1 3 243516 ⟨106,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner06D17 : NearBlock 6 17 221811 := indexedTransposed 6 17 13 1 2 221811 ⟨107,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner11D06 : NearBlock 11 6 1079815 := indexedTransposed 11 6 3 1 6 1079815 ⟨108,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner12D04 : NearBlock 12 4 1147999 := indexedTransposed 12 4 3 1 7 1147999 ⟨109,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner12D05 : NearBlock 12 5 327262 := indexedTransposed 12 5 3 1 5 327262 ⟨110,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner13D02 : NearBlock 13 2 1179661 := indexedTransposed 13 2 2 1 7 1179661 ⟨111,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner13D03 : NearBlock 13 3 268329 := indexedTransposed 13 3 3 1 5 268329 ⟨112,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner14D01 : NearBlock 14 1 0 := indexedTransposed 14 1 1 1 1 0 ⟨113,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose05D21 : NearBlock 5 21 205427 := indexedTransposed 5 21 17 1 2 205427 ⟨114,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose05D22 : NearBlock 5 22 276948 := indexedTransposed 5 22 16 1 3 276948 ⟨115,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose06D18 : NearBlock 6 18 269850 := indexedTransposed 6 18 14 2 4 269850 ⟨116,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose06D19 : NearBlock 6 19 227104 := indexedTransposed 6 19 15 2 3 227104 ⟨117,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose06D20 : NearBlock 6 20 223751 := indexedTransposed 6 20 16 2 4 223751 ⟨118,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose06D21 : NearBlock 6 21 399750 := indexedTransposed 6 21 17 1 3 399750 ⟨119,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D14 : NearBlock 7 14 317491 := indexedTransposed 7 14 11 1 4 317491 ⟨120,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D15 : NearBlock 7 15 251794 := indexedTransposed 7 15 12 1 2 251794 ⟨121,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D16 : NearBlock 7 16 322272 := indexedTransposed 7 16 12 2 4 322272 ⟨122,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D17 : NearBlock 7 17 283522 := indexedTransposed 7 17 13 2 4 283522 ⟨123,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D18 : NearBlock 7 18 297197 := indexedTransposed 7 18 14 2 5 297197 ⟨124,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D19 : NearBlock 7 19 493964 := indexedTransposed 7 19 15 1 4 493964 ⟨125,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D20 : NearBlock 7 20 521249 := indexedTransposed 7 20 16 1 4 521249 ⟨126,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D12 : NearBlock 8 12 411947 := indexedTransposed 8 12 9 1 4 411947 ⟨127,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D13 : NearBlock 8 13 344094 := indexedTransposed 8 13 10 1 3 344094 ⟨128,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D14 : NearBlock 8 14 419464 := indexedTransposed 8 14 11 2 5 419464 ⟨129,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D15 : NearBlock 8 15 297409 := indexedTransposed 8 15 12 2 4 297409 ⟨130,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D16 : NearBlock 8 16 383940 := indexedTransposed 8 16 12 2 5 383940 ⟨131,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D17 : NearBlock 8 17 348158 := indexedTransposed 8 17 13 2 5 348158 ⟨132,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D18 : NearBlock 8 18 365622 := indexedTransposed 8 18 14 2 5 365622 ⟨133,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D19 : NearBlock 8 19 605641 := indexedTransposed 8 19 15 1 4 605641 ⟨134,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D10 : NearBlock 9 10 529623 := indexedTransposed 9 10 8 1 5 529623 ⟨135,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D11 : NearBlock 9 11 394209 := indexedTransposed 9 11 8 1 3 394209 ⟨136,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D12 : NearBlock 9 12 525478 := indexedTransposed 9 12 9 3 7 525478 ⟨137,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D13 : NearBlock 9 13 476341 := indexedTransposed 9 13 10 1 4 476341 ⟨138,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D14 : NearBlock 9 14 451145 := indexedTransposed 9 14 11 2 6 451145 ⟨139,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D15 : NearBlock 9 15 733553 := indexedTransposed 9 15 12 1 4 733553 ⟨140,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D16 : NearBlock 9 16 470715 := indexedTransposed 9 16 12 2 6 470715 ⟨141,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D17 : NearBlock 9 17 724776 := indexedTransposed 9 17 13 1 5 724776 ⟨142,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D18 : NearBlock 9 18 771363 := indexedTransposed 9 18 14 1 5 771363 ⟨143,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D08 : NearBlock 10 8 625540 := indexedTransposed 10 8 5 1 5 625540 ⟨144,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D09 : NearBlock 10 9 315278 := indexedTransposed 10 9 6 1 3 315278 ⟨145,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D10 : NearBlock 10 10 665854 := indexedTransposed 10 10 7 3 8 665854 ⟨146,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D11 : NearBlock 10 11 540833 := indexedTransposed 10 11 8 1 4 540833 ⟨147,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D12 : NearBlock 10 12 538271 := indexedTransposed 10 12 9 2 6 538271 ⟨148,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D13 : NearBlock 10 13 751399 := indexedTransposed 10 13 10 1 5 751399 ⟨149,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D14 : NearBlock 10 14 592351 := indexedTransposed 10 14 11 2 6 592351 ⟨150,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D15 : NearBlock 10 15 842259 := indexedTransposed 10 15 12 1 5 842259 ⟨151,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D16 : NearBlock 10 16 880228 := indexedTransposed 10 16 12 1 5 880228 ⟨152,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D17 : NearBlock 10 17 929732 := indexedTransposed 10 17 13 1 6 929732 ⟨153,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D07 : NearBlock 11 7 289828 := indexedTransposed 11 7 4 1 4 289828 ⟨154,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D08 : NearBlock 11 8 794580 := indexedTransposed 11 8 5 4 10 794580 ⟨155,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D09 : NearBlock 11 9 620806 := indexedTransposed 11 9 6 1 5 620806 ⟨156,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D10 : NearBlock 11 10 658198 := indexedTransposed 11 10 7 2 7 658198 ⟨157,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D11 : NearBlock 11 11 696563 := indexedTransposed 11 11 8 1 5 696563 ⟨158,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D12 : NearBlock 11 12 624132 := indexedTransposed 11 12 9 3 7 624132 ⟨159,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D13 : NearBlock 11 13 955825 := indexedTransposed 11 13 10 1 6 955825 ⟨160,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D14 : NearBlock 11 14 994385 := indexedTransposed 11 14 11 1 6 994385 ⟨161,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D15 : NearBlock 11 15 893757 := indexedTransposed 11 15 12 1 6 893757 ⟨162,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D16 : NearBlock 11 16 960261 := indexedTransposed 11 16 12 1 6 960261 ⟨163,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D06 : NearBlock 12 6 1332967 := indexedTransposed 12 6 3 1 7 1332967 ⟨164,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D07 : NearBlock 12 7 539352 := indexedTransposed 12 7 4 1 5 539352 ⟨165,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D08 : NearBlock 12 8 779350 := indexedTransposed 12 8 5 4 9 779350 ⟨166,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D09 : NearBlock 12 9 699500 := indexedTransposed 12 9 6 1 6 699500 ⟨167,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D10 : NearBlock 12 10 729586 := indexedTransposed 12 10 7 2 8 729586 ⟨168,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D11 : NearBlock 12 11 861511 := indexedTransposed 12 11 8 1 6 861511 ⟨169,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D12 : NearBlock 12 12 1060425 := indexedTransposed 12 12 9 1 6 1060425 ⟨170,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D13 : NearBlock 12 13 940585 := indexedTransposed 12 13 10 1 6 940585 ⟨171,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D14 : NearBlock 12 14 918967 := indexedTransposed 12 14 11 1 7 918967 ⟨172,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D04 : NearBlock 13 4 1380471 := indexedTransposed 13 4 3 1 7 1380471 ⟨173,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D05 : NearBlock 13 5 402493 := indexedTransposed 13 5 3 1 5 402493 ⟨174,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D06 : NearBlock 13 6 1199709 := indexedTransposed 13 6 3 1 7 1199709 ⟨175,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D07 : NearBlock 13 7 679412 := indexedTransposed 13 7 4 1 6 679412 ⟨176,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D08 : NearBlock 13 8 772345 := indexedTransposed 13 8 5 4 10 772345 ⟨177,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D09 : NearBlock 13 9 784921 := indexedTransposed 13 9 6 1 7 784921 ⟨178,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D10 : NearBlock 13 10 997698 := indexedTransposed 13 10 7 1 7 997698 ⟨179,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D11 : NearBlock 13 11 966954 := indexedTransposed 13 11 8 1 7 966954 ⟨180,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D12 : NearBlock 13 12 995038 := indexedTransposed 13 12 9 1 7 995038 ⟨181,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D13 : NearBlock 13 13 914714 := indexedTransposed 13 13 10 1 7 914714 ⟨182,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D00 : NearBlock 14 0 910000 := indexedTransposed 14 0 0 1 7 910000 ⟨183,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D02 : NearBlock 14 2 1401321 := indexedTransposed 14 2 0 1 8 1401321 ⟨184,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D03 : NearBlock 14 3 313369 := indexedTransposed 14 3 0 1 6 313369 ⟨185,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D04 : NearBlock 14 4 1175415 := indexedTransposed 14 4 3 1 8 1175415 ⟨186,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D05 : NearBlock 14 5 518074 := indexedTransposed 14 5 3 1 6 518074 ⟨187,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D06 : NearBlock 14 6 1180848 := indexedTransposed 14 6 3 1 8 1180848 ⟨188,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D07 : NearBlock 14 7 715263 := indexedTransposed 14 7 4 1 7 715263 ⟨189,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D08 : NearBlock 14 8 972009 := indexedTransposed 14 8 5 1 7 972009 ⟨190,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D09 : NearBlock 14 9 859535 := indexedTransposed 14 9 6 1 7 859535 ⟨191,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D10 : NearBlock 14 10 1035906 := indexedTransposed 14 10 7 1 8 1035906 ⟨192,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D11 : NearBlock 14 11 942020 := indexedTransposed 14 11 8 1 8 942020 ⟨193,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTuned14D12W08 : NearBlock 14 12 913401 := indexedTransposed 14 12 8 1 8 913401 ⟨194,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P00 : OMA.ShuffleRaw.testSegment testE12D15S0 0 8=true := knownSide0 0 ⟨195,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P08 : OMA.ShuffleRaw.testSegment testE12D15S0 8 8=true := knownSide0 8 ⟨196,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P16 : OMA.ShuffleRaw.testSegment testE12D15S0 16 8=true := knownSide0 16 ⟨197,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P24 : OMA.ShuffleRaw.testSegment testE12D15S0 24 8=true := knownSide0 24 ⟨198,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P32 : OMA.ShuffleRaw.testSegment testE12D15S0 32 8=true := knownSide0 32 ⟨199,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P40 : OMA.ShuffleRaw.testSegment testE12D15S0 40 8=true := knownSide0 40 ⟨200,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P48 : OMA.ShuffleRaw.testSegment testE12D15S0 48 8=true := knownSide0 48 ⟨201,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P56 : OMA.ShuffleRaw.testSegment testE12D15S0 56 8=true := knownSide0 56 ⟨202,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P00 : OMA.ShuffleRaw.testSegment testE12D15S1 0 8=true := knownSide1 0 ⟨203,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P08 : OMA.ShuffleRaw.testSegment testE12D15S1 8 8=true := knownSide1 8 ⟨204,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P16 : OMA.ShuffleRaw.testSegment testE12D15S1 16 8=true := knownSide1 16 ⟨205,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P24 : OMA.ShuffleRaw.testSegment testE12D15S1 24 8=true := knownSide1 24 ⟨206,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P32 : OMA.ShuffleRaw.testSegment testE12D15S1 32 8=true := knownSide1 32 ⟨207,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P40 : OMA.ShuffleRaw.testSegment testE12D15S1 40 8=true := knownSide1 40 ⟨208,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P48 : OMA.ShuffleRaw.testSegment testE12D15S1 48 8=true := knownSide1 48 ⟨209,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P56 : OMA.ShuffleRaw.testSegment testE12D15S1 56 8=true := knownSide1 56 ⟨210,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P00 : OMA.ShuffleRaw.testSegment testE13D14S0 0 8=true := knownSide2 0 ⟨211,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P08 : OMA.ShuffleRaw.testSegment testE13D14S0 8 8=true := knownSide2 8 ⟨212,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P16 : OMA.ShuffleRaw.testSegment testE13D14S0 16 8=true := knownSide2 16 ⟨213,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P24 : OMA.ShuffleRaw.testSegment testE13D14S0 24 8=true := knownSide2 24 ⟨214,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P32 : OMA.ShuffleRaw.testSegment testE13D14S0 32 8=true := knownSide2 32 ⟨215,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P40 : OMA.ShuffleRaw.testSegment testE13D14S0 40 8=true := knownSide2 40 ⟨216,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P48 : OMA.ShuffleRaw.testSegment testE13D14S0 48 8=true := knownSide2 48 ⟨217,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P56 : OMA.ShuffleRaw.testSegment testE13D14S0 56 8=true := knownSide2 56 ⟨218,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P00 : OMA.ShuffleRaw.testSegment testE13D14S1 0 8=true := knownSide3 0 ⟨219,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P08 : OMA.ShuffleRaw.testSegment testE13D14S1 8 8=true := knownSide3 8 ⟨220,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P16 : OMA.ShuffleRaw.testSegment testE13D14S1 16 8=true := knownSide3 16 ⟨221,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P24 : OMA.ShuffleRaw.testSegment testE13D14S1 24 8=true := knownSide3 24 ⟨222,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P32 : OMA.ShuffleRaw.testSegment testE13D14S1 32 8=true := knownSide3 32 ⟨223,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P40 : OMA.ShuffleRaw.testSegment testE13D14S1 40 8=true := knownSide3 40 ⟨224,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P48 : OMA.ShuffleRaw.testSegment testE13D14S1 48 8=true := knownSide3 48 ⟨225,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P56 : OMA.ShuffleRaw.testSegment testE13D14S1 56 8=true := knownSide3 56 ⟨226,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P00 : OMA.ShuffleRaw.testSegment testE14D13S0 0 8=true := knownSide4 0 ⟨227,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P08 : OMA.ShuffleRaw.testSegment testE14D13S0 8 8=true := knownSide4 8 ⟨228,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P16 : OMA.ShuffleRaw.testSegment testE14D13S0 16 8=true := knownSide4 16 ⟨229,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P24 : OMA.ShuffleRaw.testSegment testE14D13S0 24 8=true := knownSide4 24 ⟨230,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P32 : OMA.ShuffleRaw.testSegment testE14D13S0 32 8=true := knownSide4 32 ⟨231,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P40 : OMA.ShuffleRaw.testSegment testE14D13S0 40 8=true := knownSide4 40 ⟨232,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P48 : OMA.ShuffleRaw.testSegment testE14D13S0 48 8=true := knownSide4 48 ⟨233,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P56 : OMA.ShuffleRaw.testSegment testE14D13S0 56 8=true := knownSide4 56 ⟨234,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P00 : OMA.ShuffleRaw.testSegment testE14D13S1 0 8=true := knownSide5 0 ⟨235,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P08 : OMA.ShuffleRaw.testSegment testE14D13S1 8 8=true := knownSide5 8 ⟨236,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P16 : OMA.ShuffleRaw.testSegment testE14D13S1 16 8=true := knownSide5 16 ⟨237,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P24 : OMA.ShuffleRaw.testSegment testE14D13S1 24 8=true := knownSide5 24 ⟨238,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P32 : OMA.ShuffleRaw.testSegment testE14D13S1 32 8=true := knownSide5 32 ⟨239,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P40 : OMA.ShuffleRaw.testSegment testE14D13S1 40 8=true := knownSide5 40 ⟨240,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P48 : OMA.ShuffleRaw.testSegment testE14D13S1 48 8=true := knownSide5 48 ⟨241,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P56 : OMA.ShuffleRaw.testSegment testE14D13S1 56 8=true := knownSide5 56 ⟨242,by decide⟩ (by decide)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleRaw OMA.ShuffleUpper OMA.ShuffleColumns
theorem fullE12D15S0 : RangeCover testE12D15S0 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE12D15S0P00) (ofSegment ThreeCoverE12D15S0P08)) (joinCover (ofSegment ThreeCoverE12D15S0P16) (ofSegment ThreeCoverE12D15S0P24))) (joinCover (joinCover (ofSegment ThreeCoverE12D15S0P32) (ofSegment ThreeCoverE12D15S0P40)) (joinCover (ofSegment ThreeCoverE12D15S0P48) (ofSegment ThreeCoverE12D15S0P56))))
theorem fullE12D15S1 : RangeCover testE12D15S1 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE12D15S1P00) (ofSegment ThreeCoverE12D15S1P08)) (joinCover (ofSegment ThreeCoverE12D15S1P16) (ofSegment ThreeCoverE12D15S1P24))) (joinCover (joinCover (ofSegment ThreeCoverE12D15S1P32) (ofSegment ThreeCoverE12D15S1P40)) (joinCover (ofSegment ThreeCoverE12D15S1P48) (ofSegment ThreeCoverE12D15S1P56))))
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem specialNear12D15 : IntegerSchur (fun (r : Word 11) (q : Word 15)=>nearNat (ambient runningBits) 1 (List.ofFn r) (List.ofFn q)) 941807 10000 :=
  pairSides_sound _ (by decide) _ _ _ 5 9 96 2 2 256 weights12D15S0 weights12D15S1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) fullE12D15S0 fullE12D15S1
theorem fullE13D14S0 : RangeCover testE13D14S0 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE13D14S0P00) (ofSegment ThreeCoverE13D14S0P08)) (joinCover (ofSegment ThreeCoverE13D14S0P16) (ofSegment ThreeCoverE13D14S0P24))) (joinCover (joinCover (ofSegment ThreeCoverE13D14S0P32) (ofSegment ThreeCoverE13D14S0P40)) (joinCover (ofSegment ThreeCoverE13D14S0P48) (ofSegment ThreeCoverE13D14S0P56))))
theorem fullE13D14S1 : RangeCover testE13D14S1 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE13D14S1P00) (ofSegment ThreeCoverE13D14S1P08)) (joinCover (ofSegment ThreeCoverE13D14S1P16) (ofSegment ThreeCoverE13D14S1P24))) (joinCover (joinCover (ofSegment ThreeCoverE13D14S1P32) (ofSegment ThreeCoverE13D14S1P40)) (joinCover (ofSegment ThreeCoverE13D14S1P48) (ofSegment ThreeCoverE13D14S1P56))))
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem specialNear13D14 : IntegerSchur (fun (r : Word 12) (q : Word 14)=>nearNat (ambient runningBits) 1 (List.ofFn r) (List.ofFn q)) 925959 10000 :=
  pairSides_sound _ (by decide) _ _ _ 6 8 96 2 2 128 weights13D14S0 weights13D14S1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) fullE13D14S0 fullE13D14S1
theorem fullE14D13S0 : RangeCover testE14D13S0 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE14D13S0P00) (ofSegment ThreeCoverE14D13S0P08)) (joinCover (ofSegment ThreeCoverE14D13S0P16) (ofSegment ThreeCoverE14D13S0P24))) (joinCover (joinCover (ofSegment ThreeCoverE14D13S0P32) (ofSegment ThreeCoverE14D13S0P40)) (joinCover (ofSegment ThreeCoverE14D13S0P48) (ofSegment ThreeCoverE14D13S0P56))))
theorem fullE14D13S1 : RangeCover testE14D13S1 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE14D13S1P00) (ofSegment ThreeCoverE14D13S1P08)) (joinCover (ofSegment ThreeCoverE14D13S1P16) (ofSegment ThreeCoverE14D13S1P24))) (joinCover (joinCover (ofSegment ThreeCoverE14D13S1P32) (ofSegment ThreeCoverE14D13S1P40)) (joinCover (ofSegment ThreeCoverE14D13S1P48) (ofSegment ThreeCoverE14D13S1P56))))
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem specialNear14D13 : IntegerSchur (fun (r : Word 13) (q : Word 13)=>nearNat (ambient runningBits) 1 (List.ofFn r) (List.ofFn q)) 946203 10000 :=
  pairSides_sound _ (by decide) _ _ _ 7 7 96 2 3 128 weights14D13S0 weights14D13S1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) fullE14D13S0 fullE14D13S1
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleCompactAssembly OMA.S_oeis_a384728
def CheckedNear (j g : ℕ) : Prop :=
  IntegerSchur (fun (r : Word (2*j+g-28)) (q : Word g)=>nearNat (ambient runningBits) (28-j-g) (List.ofFn r) (List.ofFn q)) (exactBound j g) 10000
theorem farAsNear (j : Fin 15) : CheckedNear j.val (28-j.val) := by
  unfold CheckedNear
  have hj:=j.isLt
  rw [show 2*j.val+(28-j.val)-28=j.val by omega,Nat.sub_self]
  simpa only [near_empty] using farAll j
theorem compactRow00 (k : Fin 1) : CheckedNear 0 (28+k.val) := by
  fin_cases k
  · exact (farAsNear (⟨0,by decide⟩ : Fin 15))
theorem compactRow01 (k : Fin 2) : CheckedNear 1 (26+k.val) := by
  fin_cases k
  · exact NearInner01D26
  · exact (farAsNear (⟨1,by decide⟩ : Fin 15))
theorem compactRow02 (k : Fin 3) : CheckedNear 2 (24+k.val) := by
  fin_cases k
  · exact NearInner02D24
  · exact NearInner02D25
  · exact (farAsNear (⟨2,by decide⟩ : Fin 15))
theorem compactRow03 (k : Fin 4) : CheckedNear 3 (22+k.val) := by
  fin_cases k
  · exact NearInner03D22
  · exact NearInner03D23
  · exact NearInner03D24
  · exact (farAsNear (⟨3,by decide⟩ : Fin 15))
theorem compactRow04 (k : Fin 5) : CheckedNear 4 (20+k.val) := by
  fin_cases k
  · exact NearInner04D20
  · exact NearInner04D21
  · exact NearInner04D22
  · exact NearInner04D23
  · exact (farAsNear (⟨4,by decide⟩ : Fin 15))
theorem compactRow05 (k : Fin 6) : CheckedNear 5 (18+k.val) := by
  fin_cases k
  · exact NearInner05D18
  · exact NearInner05D19
  · exact NearInner05D20
  · exact NearTranspose05D21
  · exact NearTranspose05D22
  · exact (farAsNear (⟨5,by decide⟩ : Fin 15))
theorem compactRow06 (k : Fin 7) : CheckedNear 6 (16+k.val) := by
  fin_cases k
  · exact NearInner06D16
  · exact NearInner06D17
  · exact NearTranspose06D18
  · exact NearTranspose06D19
  · exact NearTranspose06D20
  · exact NearTranspose06D21
  · exact (farAsNear (⟨6,by decide⟩ : Fin 15))
theorem compactRow07 (k : Fin 8) : CheckedNear 7 (14+k.val) := by
  fin_cases k
  · exact NearTranspose07D14
  · exact NearTranspose07D15
  · exact NearTranspose07D16
  · exact NearTranspose07D17
  · exact NearTranspose07D18
  · exact NearTranspose07D19
  · exact NearTranspose07D20
  · exact (farAsNear (⟨7,by decide⟩ : Fin 15))
theorem compactRow08 (k : Fin 9) : CheckedNear 8 (12+k.val) := by
  fin_cases k
  · exact NearTranspose08D12
  · exact NearTranspose08D13
  · exact NearTranspose08D14
  · exact NearTranspose08D15
  · exact NearTranspose08D16
  · exact NearTranspose08D17
  · exact NearTranspose08D18
  · exact NearTranspose08D19
  · exact (farAsNear (⟨8,by decide⟩ : Fin 15))
theorem compactRow09 (k : Fin 10) : CheckedNear 9 (10+k.val) := by
  fin_cases k
  · exact NearTranspose09D10
  · exact NearTranspose09D11
  · exact NearTranspose09D12
  · exact NearTranspose09D13
  · exact NearTranspose09D14
  · exact NearTranspose09D15
  · exact NearTranspose09D16
  · exact NearTranspose09D17
  · exact NearTranspose09D18
  · exact (farAsNear (⟨9,by decide⟩ : Fin 15))
theorem compactRow10 (k : Fin 11) : CheckedNear 10 (8+k.val) := by
  fin_cases k
  · exact NearTranspose10D08
  · exact NearTranspose10D09
  · exact NearTranspose10D10
  · exact NearTranspose10D11
  · exact NearTranspose10D12
  · exact NearTranspose10D13
  · exact NearTranspose10D14
  · exact NearTranspose10D15
  · exact NearTranspose10D16
  · exact NearTranspose10D17
  · exact (farAsNear (⟨10,by decide⟩ : Fin 15))
theorem compactRow11 (k : Fin 12) : CheckedNear 11 (6+k.val) := by
  fin_cases k
  · exact NearInner11D06
  · exact NearTranspose11D07
  · exact NearTranspose11D08
  · exact NearTranspose11D09
  · exact NearTranspose11D10
  · exact NearTranspose11D11
  · exact NearTranspose11D12
  · exact NearTranspose11D13
  · exact NearTranspose11D14
  · exact NearTranspose11D15
  · exact NearTranspose11D16
  · exact (farAsNear (⟨11,by decide⟩ : Fin 15))
theorem compactRow12 (k : Fin 13) : CheckedNear 12 (4+k.val) := by
  fin_cases k
  · exact NearInner12D04
  · exact NearInner12D05
  · exact NearTranspose12D06
  · exact NearTranspose12D07
  · exact NearTranspose12D08
  · exact NearTranspose12D09
  · exact NearTranspose12D10
  · exact NearTranspose12D11
  · exact NearTranspose12D12
  · exact NearTranspose12D13
  · exact NearTranspose12D14
  · exact specialNear12D15
  · exact (farAsNear (⟨12,by decide⟩ : Fin 15))
theorem compactRow13 (k : Fin 14) : CheckedNear 13 (2+k.val) := by
  fin_cases k
  · exact NearInner13D02
  · exact NearInner13D03
  · exact NearTranspose13D04
  · exact NearTranspose13D05
  · exact NearTranspose13D06
  · exact NearTranspose13D07
  · exact NearTranspose13D08
  · exact NearTranspose13D09
  · exact NearTranspose13D10
  · exact NearTranspose13D11
  · exact NearTranspose13D12
  · exact NearTranspose13D13
  · exact specialNear13D14
  · exact (farAsNear (⟨13,by decide⟩ : Fin 15))
theorem compactRow14 (k : Fin 15) : CheckedNear 14 (0+k.val) := by
  fin_cases k
  · exact NearTranspose14D00
  · exact NearInner14D01
  · exact NearTranspose14D02
  · exact NearTranspose14D03
  · exact NearTranspose14D04
  · exact NearTranspose14D05
  · exact NearTranspose14D06
  · exact NearTranspose14D07
  · exact NearTranspose14D08
  · exact NearTranspose14D09
  · exact NearTranspose14D10
  · exact NearTranspose14D11
  · exact NearTuned14D12W08
  · exact specialNear14D13
  · exact (farAsNear (⟨14,by decide⟩ : Fin 15))
theorem rowLookup (j : Fin 15) : ∀ k : Fin (j.val+1), CheckedNear j.val (28-2*j.val+k.val) := by
  fin_cases j
  · exact compactRow00
  · exact compactRow01
  · exact compactRow02
  · exact compactRow03
  · exact compactRow04
  · exact compactRow05
  · exact compactRow06
  · exact compactRow07
  · exact compactRow08
  · exact compactRow09
  · exact compactRow10
  · exact compactRow11
  · exact compactRow12
  · exact compactRow13
  · exact compactRow14
theorem allNear : AllMatrices (ambient runningBits) exactBound 10000 := by
  intro j g hj hlo hhi
  have hk : g-(28-2*j)<j+1 := by omega
  have H:=rowLookup (⟨j,by omega⟩ : Fin 15) ⟨g-(28-2*j),hk⟩
  change CheckedNear j (28-2*j+(g-(28-2*j))) at H
  rwa [show 28-2*j+(g-(28-2*j))=g by omega] at H
noncomputable def compactUpper : BlockCertificate (List.ofFn (pre 14)) 10000 1023 :=
  preCertificate exactBound 10000 1023 allNear exactBudget
end OMA.ShuffleWhole
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384728.main) :=
  OMA.ShuffleComplete.disproof_of_upper_certificate OMA.ShuffleWhole.compactUpper
end
