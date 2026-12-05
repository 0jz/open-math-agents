import OMAStatements.S_oeis_a324275
open OMA.S_oeis_a324275
namespace Pawn

def start (n : ℕ) : Square :=
  (5*(n/4)+(if n%4=0 then 0 else if n%4=1 then 2 else if n%4=2 then 3 else 5), n/4+1)
def f (n : ℕ) : ℤ :=
  let q : ℤ := ((n/4 : ℕ) : ℤ)
  18*q*q + (if n%4=0 then 14*q+2 else if n%4=1 then 26*q+9 else if n%4=2 then 32*q+14 else 44*q+27)
lemma f_rec (n : ℕ) : f (n+7) = f (n+6)+f (n+5)-f (n+4)+f (n+3)-f (n+2)-f (n+1)+f n := by
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r, r < 4 ∧ n = 4*q+r := ⟨n/4,n%4,by omega,by omega⟩
  interval_cases r <;> simp only [f, Nat.add_assoc] <;> norm_num [Nat.mul_add_div, Nat.mul_add_mod, Nat.cast_add] <;> ring
lemma f_label (n : ℕ) : f n = label (start n) := by
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r, r < 4 ∧ n = 4*q+r := ⟨n/4,n%4,by omega,by omega⟩
  interval_cases r <;> norm_num [f,start,label,Nat.mul_add_div,Nat.mul_add_mod] <;> ring_nf <;> omega
lemma b_formula (m : ℕ) : barker (m+1) = f m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 7
    · interval_cases m <;> norm_num [barker,f]
    obtain ⟨n,rfl⟩ : ∃ n, m=n+7 := ⟨m-7,by omega⟩
    rw [show n+7+1 = n+8 by omega,barker,f_rec]
    repeat rw [ih _ (by omega)]
lemma lt_diag (p q : Square) (h : p.1+p.2 < q.1+q.2) : label p < label q := by
  dsimp [label]
  have h' := Nat.mul_le_mul (show p.1+p.2+1 ≤ q.1+q.2 by omega) (show p.1+p.2+2 ≤ q.1+q.2+1 by omega)
  have hm : (p.1+p.2+1)*(p.1+p.2+2) = (p.1+p.2)*(p.1+p.2+1)+2*(p.1+p.2)+2 := by ring
  omega
lemma label_lt (p q : Square) : label p < label q ↔ p.1+p.2 < q.1+q.2 ∨ p.1+p.2 = q.1+q.2 ∧ p.1 < q.1 := by
  rcases lt_trichotomy (p.1+p.2) (q.1+q.2) with h|h|h
  · have := lt_diag _ _ h; omega
  · dsimp [label]; rw [h]; omega
  · have := lt_diag _ _ h; omega
lemma inj : Function.Injective label := by
  intro p q he
  have h : p.1+p.2=q.1+q.2 := by
    rcases lt_trichotomy (p.1+p.2) (q.1+q.2) with ha|ha|ha
    · have := lt_diag _ _ ha; omega
    · exact ha
    · have := lt_diag _ _ ha; omega
  unfold label at he
  simp only [h] at he
  exact Prod.ext (by omega) (by omega)
lemma parity (r c : ℕ) : label (r,c)%2 = if (c+3*r)%4=1 ∨ (c+3*r)%4=2 then 0 else 1 := by
  dsimp [label]
  have h : (r+c)*(r+c+1)/2%2 = ((r+c)%4 * ((r+c+1)%4)%4)/2 := by
    rw [← Nat.mod_mul_right_div_self,show 2*2=4 from rfl,Nat.mul_mod]
  have hs : (r+c+1)%4=((r+c)%4+1)%4 := by omega
  rw [hs] at h
  have := Nat.mod_lt (r+c) (by decide : 0<4)
  interval_cases he : (r+c)%4 <;> norm_num [he] at h <;> split_ifs <;> omega

def opts (r c : ℕ) : List Square :=
  let k := (c+3*r)%4
  if k=1 then (if 1≤c then [(r,c-1)] else []) ++ [(r+1,c)]
  else if k=2 then (if 1≤r then [(r-1,c)] else []) ++ [(r,c+1)]
  else (if 2≤r then [(r-2,c)] else []) ++ (if 2≤c then [(r,c-2)] else []) ++ [(r,c+2),(r+2,c)]
def nxt (p : Square) (s : Finset Square) := (opts p.1 p.2).find? fun q => decide (q ∉ s)
set_option maxHeartbeats 2000000 in
lemma mem_opts (r c : ℕ) (q : Square) : q ∈ opts r c ↔ q ∈ destinations (r,c) ∧ label q%2 ≠ label (r,c)%2 := by
  obtain ⟨u,v⟩ := q
  have h := Nat.mod_lt (c+3*r) (by decide : 0<4)
  interval_cases e : (c+3*r)%4 <;> norm_num [opts,destinations,parity,e] <;> split_ifs <;> simp_all <;> omega
lemma sorted_opts (r c : ℕ) : (opts r c).Pairwise (fun p q => label p < label q) := by
  dsimp only [opts]; split_ifs <;> simp_all [label_lt,List.pairwise_cons] <;> omega
lemma find_le {l : List Square} {a b : Square} {v : Square → Bool} (hh : l.Pairwise (fun p q => label p < label q)) (ha : l.find? v = some a) (hb : b ∈ l) (hf : v b) : a=b ∨ label a < label b := by
  induction l with
  | nil => simp at hb
  | cons x xs ih =>
    obtain ⟨hh1,hh2⟩ := List.pairwise_cons.mp hh
    by_cases fx : v x
    · simp [List.find?,fx] at ha; subst a
      rcases List.mem_cons.mp hb with rfl|h
      · exact Or.inl rfl
      · exact Or.inr (hh1 b h)
    · simp [List.find?,fx] at ha
      rcases List.mem_cons.mp hb with rfl|h
      · contradiction
      · exact ih hh2 ha h
lemma bridge (p : Square) (s : Finset Square) : greedyStep p s = nxt p s := by
  obtain ⟨r,c⟩ := p
  let l := ((destinations (r,c)).filter fun q => q ∉ s ∧ label q%2 ≠ label (r,c)%2).toList
  change l.argmin label = (opts r c).find? _
  have mem (q : Square) : q ∈ l ↔ q ∈ opts r c ∧ q ∉ s := by simp [l,mem_opts,and_left_comm,and_comm,and_assoc]
  cases he : (opts r c).find? (fun q => decide (q ∉ s)) with
  | none =>
    apply List.argmin_eq_none.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b h; obtain ⟨hb,hs⟩ := (mem b).mp h
    have := List.find?_eq_none.mp he b hb
    simp [hs] at this
  | some a =>
    have ha := List.mem_of_find?_eq_some he
    have ht := List.find?_some he
    simp at ht
    have hl (b : Square) (h : b ∈ l) : a=b ∨ label a < label b := by
      obtain ⟨hb,hs⟩ := (mem b).mp h
      exact find_le (sorted_opts r c) he hb (by simpa using hs)
    apply List.argmin_eq_some_iff.mpr
    refine ⟨(mem a).mpr ⟨ha,ht⟩,?_,?_⟩
    · intro b h; rcases hl b h with rfl|e <;> omega
    · intro b h he; rcases hl b h with rfl|e <;> omega

def advance : Option (Square × Finset Square) → Option (Square × Finset Square)
  | none => none
  | some (p,s) => (nxt p s).map fun q => (q,insert q s)
def Alive (p : Square) (s : Finset Square) := ∀ n : ℕ, advance^[n] (some (p,s)) ≠ none
lemma walk_eq (p : Square) (n : ℕ) : advance^[n] (some (p,{p})) = walk p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,walk]
    cases walk p n with
    | none => rfl
    | some st => rcases st with ⟨q,s⟩; simp [advance,bridge]
lemma alive_next {p q : Square} {s : Finset Square} (h : nxt p s = some q) : Alive p s ↔ Alive q (insert q s) := by
  have h' : advance (some (p,s)) = some (q,insert q s) := by simp [advance,h]
  constructor
  · intro H n; simpa [Function.iterate_succ_apply,h'] using H (n+1)
  · intro H n; cases n with
    | zero => simp
    | succ n => simpa [Function.iterate_succ_apply,h'] using H n
lemma go {p q : Square} {s : Finset Square} (h : nxt p s = some q) : Alive p s → Alive q (insert q s) := (alive_next h).1

def A (n : ℕ) : ℕ := if n%4=2 then n+1 else if n%4=3 then n-1 else n
def B (n : ℕ) : ℕ := if n%4=1 then n+1 else if n%4=2 then n-1 else n
def C (n : ℕ) : ℕ := if n%4=0 then n+1 else if n%4=1 then n-1 else n
lemma ia (n : ℕ) : A (A n)=n := by unfold A; split_ifs <;> omega
lemma ib (n : ℕ) : B (B n)=n := by unfold B; split_ifs <;> omega
lemma ic (n : ℕ) : C (C n)=n := by unfold C; split_ifs <;> omega

set_option maxHeartbeats 3000000 in
lemma ray_step (s : Finset Square) (t : ℕ) (h : ∀ c, (0,c) ∈ s ↔ C c ≤ t) : nxt (0,C t) s = some (0,C (t+1)) := by
  have H := Nat.mod_lt t (by decide : 0<4)
  interval_cases e : t%4 <;> dsimp only [nxt,opts,C] <;> split_ifs <;> first | omega | skip
  all_goals simp [List.find?,h,C]
  all_goals clear h
  all_goals repeat' (first | omega | split at * | simp_all)
lemma ray_go (t : ℕ) (s : Finset Square) (h : ∀ c, (0,c) ∈ s ↔ C c ≤ t) : Alive (0,C t) s := by
  intro n
  induction n generalizing t s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [advance,ray_step s t h,Option.map_some]
    apply ih
    intro c
    have he : c=C (t+1) ↔ C c=t+1 := ⟨fun e => by rw [e,ic],fun e => by rw [← e,ic]⟩
    simp [h,he]; omega
lemma first_step (n : ℕ) (s : Finset Square) (h : start n ∉ s) : nxt (start (n+1)) s = some (start n) := by
  obtain ⟨q,i,hi,rfl⟩ : ∃ q i, i<4 ∧ n=4*q+i := ⟨n/4,n%4,by omega,by omega⟩
  interval_cases i <;> norm_num [start,Nat.add_assoc,Nat.mul_add_div,Nat.mul_add_mod] at h ⊢ <;> dsimp only [nxt,opts] <;> split_ifs <;> first | omega | simp_all [List.find?,Nat.mul_add]
lemma start_lt (n : ℕ) : (start n).1+(start n).2 < (start (n+1)).1+(start (n+1)).2 := by dsimp [start]; split_ifs <;> omega
lemma top_start {c n : ℕ} (h : (0,c)=start n) : n=0 ∧ c=1 := by
  simp only [start,Prod.mk.injEq] at h
  split_ifs at h <;> obtain ⟨hm,hc⟩ := h <;> first | contradiction | omega
lemma start_ever (n : ℕ) (s : Finset Square) (hc : start n ∈ s) (hu : ∀ x ∈ s, (start n).1+(start n).2 ≤ x.1+x.2) (ht : ∀ c, (0,c) ∈ s → n=0 ∧ c=1) : Alive (start n) s := by
  induction n generalizing s with
  | zero =>
    apply ray_go 0 s; intro c
    constructor
    · intro h; rw [(ht c h).2]; decide
    · intro h; have : c=1 := by unfold C at h; split_ifs at h <;> omega
      subst c; exact hc
  | succ n ih =>
    have HH := start_lt n
    have hn : start n ∉ s := fun h => (not_le.mpr HH) (hu _ h)
    apply (alive_next (first_step n s hn)).2
    apply ih
    · simp
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl|h
      · omega
      · exact (le_of_lt HH).trans (hu _ h)
    · intro c hx; rcases Finset.mem_insert.mp hx with h|h
      · exact top_start h
      · have := (ht c h).1; omega

def win (s : Finset Square) (r : ℕ) (D : ℕ → ℕ) (l u : ℕ) : Finset Square := s ∪ (Finset.Icc l u).image fun x => (r,D x)
lemma mem_win (s : Finset Square) (r : ℕ) (D : ℕ → ℕ) (inv : Function.Involutive D) (l u i j : ℕ) : (i,j) ∈ win s r D l u ↔ (i,j) ∈ s ∨ i=r ∧ l ≤ D j ∧ D j ≤ u := by
  have h (x : ℕ) : D x=j ↔ x=D j := ⟨fun e => by rw [← e,inv],fun e => by rw [e,inv]⟩
  simp [win,h,eq_comm (a:=r),and_comm,and_assoc]
lemma sweep_up (D : ℕ → ℕ) (inv : Function.Involutive D) (r l u : ℕ) (s : Finset Square) (le : l≤u) (H : Alive (r,D l) (insert (r,D l) s))
    (step : ∀ t, l≤t → t<u → nxt (r,D t) (win s r D l t) = some (r,D (t+1))) : Alive (r,D u) (win s r D l u) := by
  induction u,le using Nat.le_induction with
  | base => simpa [win] using H
  | succ u le ih =>
    have h := go (step u le (by omega)) (ih (fun t hl hu => step t hl (by omega)))
    convert h using 1
    ext ⟨i,j⟩
    have eq : j=D (u+1) ↔ D j=u+1 := ⟨fun e => by rw [e,inv],fun e => by rw [← e,inv]⟩
    simp only [Finset.mem_insert,Prod.mk.injEq,mem_win _ _ _ inv,eq]; grind
lemma sweep_down (D : ℕ → ℕ) (inv : Function.Involutive D) (r l u : ℕ) (s : Finset Square) (le : l≤u) (H : Alive (r,D u) (insert (r,D u) s))
    (step : ∀ t, l≤t → t<u → nxt (r,D (t+1)) (win s r D (t+1) u) = some (r,D t)) : Alive (r,D l) (win s r D l u) := by
  have aux : ∀ d t, l≤t → t+d=u → Alive (r,D t) (win s r D t u) := by
    intro d
    induction d with
    | zero => intro t hl he; simp only [Nat.add_zero] at he; subst t; simpa [win] using H
    | succ d ih =>
      intro t hl he
      have h := go (step t hl (by omega)) (ih (t+1) (by omega) (by omega))
      convert h using 1
      ext ⟨i,j⟩
      have eq : j=D t ↔ D j=t := ⟨fun e => by rw [e,inv],fun e => by rw [← e,inv]⟩
      simp only [Finset.mem_insert,Prod.mk.injEq,mem_win _ _ _ inv,eq]; grind
  exact aux (u-l) l le_rfl (by omega)
lemma top_des_step (t : ℕ) (s : Finset Square) (h : (0,A t) ∉ s) : nxt (0,A (t+1)) s = some (0,A t) := by
  obtain ⟨q,i,hi,rfl⟩ : ∃ q i, i<4 ∧ t=4*q+i := ⟨t/4,t%4,by omega,by omega⟩
  interval_cases i <;> norm_num [A,Nat.add_assoc] at h ⊢ <;> dsimp only [nxt,opts] <;> split_ifs <;> first | omega | simp_all [List.find?,Nat.add_assoc]
set_option maxHeartbeats 2000000 in
lemma middle_step (g t : ℕ) (s : Finset Square) (hg : g%4=3) (ht : t<g-1) (h : ∀ x, x<g → ((1,x) ∈ s ↔ B x ≤ t)) (h0 : ∀ x, x<g → x%4=3 → (0,x) ∈ s) : nxt (1,B t) s = some (1,B (t+1)) := by
  have H := Nat.mod_lt t (by decide : 0<4)
  interval_cases e : t%4 <;> dsimp only [nxt,opts,B] <;> split_ifs <;> first | omega | skip
  all_goals simp (disch := omega) [List.find?,h,h0,B]
  all_goals clear h h0
  all_goals repeat' (first | omega | split at * | simp_all)
set_option maxHeartbeats 2000000 in
lemma lower_step (g t : ℕ) (s : Finset Square) (hg : g%4=3) (ht : 2≤t) (hu : t<g-3) (h : ∀ x, x<g → ((2,x) ∈ s ↔ x=0 ∨ t+1 ≤ C x ∧ C x ≤ g-3)) (h0 : ∀ x, x≤g-2 → (0,x) ∈ s) (h1 : ∀ x, x<g → (1,x) ∈ s) : nxt (2,C (t+1)) s = some (2,C t) := by
  have H := Nat.mod_lt t (by decide : 0<4)
  interval_cases e : t%4 <;> dsimp only [nxt,opts,C] <;> split_ifs <;> first | omega | skip
  all_goals simp (disch := omega) [List.find?,h,h0,h1,C]
  all_goals clear h h0 h1
  all_goals repeat' (first | omega | split at * | simp_all)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma lower_finish (g : ℕ) (s : Finset Square) (hg : 7≤g) (hm : g%4=3) (h : ∀ r c, c<g → ((r,c)∈s ↔ r=0 ∧ A c ≤ g-1 ∨ r=1 ∨ r=3 ∧ c=g-2 ∨ r=2 ∧ (c=0 ∨ 2 ≤ C c ∧ C c ≤ g-3))) : ¬Alive (2,2) s := by
  intro H; apply H 20
  by_cases he : g=7
  · subst g; simp (disch := decide) [Function.iterate_succ_apply,advance,nxt,opts,List.find?,h,A,C]
  · have h' : ∀ r c, c≤4 → ((r,c)∈s ↔ r=0 ∨ r=1 ∨ r=2 ∧ c≠1) := by
      intro r c hc; rw [h r c (by omega)]; unfold A C; split_ifs <;> omega
    simp (disch := decide) [Function.iterate_succ_apply,advance,nxt,opts,List.find?,h']
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma top_finish (g b : ℕ) (s : Finset Square) (hg : 7≤g) (hm : g%4=3) (hb : g-5≤b) (hb' : b≤g-2) (h : ∀ c, (0,c)∈s ↔ A c ≤ b ∨ c=g) (h' : ∀ c, c≤g → (1,c)∈s) : ¬Alive (0,g) s := by
  obtain ⟨k,rfl⟩ : ∃ k, g=4*k+7 := ⟨(g-7)/4,by omega⟩
  obtain ⟨i,hi,rfl⟩ : ∃ i, i≤3 ∧ b=4*k+(2+i) := ⟨b-(4*k+2),by omega,by omega⟩
  intro H; apply H 5
  interval_cases i <;> simp (disch := omega) [Function.iterate_succ_apply,advance,nxt,opts,List.find?,h,h',A,Nat.add_assoc,Nat.add_sub_assoc]
lemma open_gate (g b : ℕ) (s : Finset Square) (hg : 7≤g) (hm : g%4=3) (bl : g-5≤b) (bu : b≤g-2) (ht : ∀ c, (0,c)∈s ↔ A c ≤ b) (hmiddle : ∀ c, (1,c)∈s ↔ c<g) : ¬ Alive (1,g-2) s := by
  have steps : nxt (1,g-2) s = some (1,g) ∧ nxt (1,g) (insert (1,g) s) = some (0,g) := by
    obtain ⟨k,rfl⟩ : ∃ k, g=4*k+7 := ⟨(g-7)/4,by omega⟩
    have nh : ¬ 4*k+6≤b := by omega
    constructor <;> simp (disch := omega) [nxt,opts,List.find?,ht,hmiddle,A,Nat.add_assoc,Nat.add_sub_assoc,nh]
  intro H; apply top_finish g b _ hg hm bl bu _ _ (go steps.2 (go steps.1 H))
  · intro c; simp [ht,or_comm]
  · intro c hc; simp [hmiddle]; omega
lemma blocked_gate (g : ℕ) (s : Finset Square) (hg : 7≤g) (hm : g%4=3) (hb : (1,g)∈s) (h : ∀ r c, c<g → ((r,c) ∈ s ↔ r=0 ∧ A c ≤ g-1 ∨ r=1 ∨ r=2 ∧ c=0)) : ¬ Alive (1,g-2) s := by
  have e : C (g-3)=g-2 := by unfold C; split_ifs <;> omega
  let S := insert (3,g-2) s
  have n1 : nxt (1,g-2) s = some (3,g-2) := by
    have he : g-2+2=g := by omega
    dsimp only [nxt,opts]; split_ifs <;> first | omega | (simp (disch := omega) [List.find?,he,h,hb] <;> omega)
  have n2 : nxt (3,g-2) S = some (2,g-2) := by
    dsimp only [S]; obtain ⟨k,rfl⟩ : ∃ k, g=4*k+7 := ⟨(g-7)/4,by omega⟩
    simp (disch := omega) [nxt,opts,List.find?,h,Nat.add_assoc,Nat.add_sub_assoc]
  intro H
  have hh : Alive (2,C (g-3)) (insert (2,C (g-3)) S) := by rw [e]; exact go n2 (go n1 H)
  apply lower_finish g _ hg hm _ (sweep_down C ic 2 2 (g-3) S (by omega) hh _)
  · intro r c hc; simp (disch := omega) [S,mem_win _ _ _ ic,h] <;> tauto
  · intro t hl hu; apply lower_step g t _ hm hl hu
    · intro x hx; simp [S,mem_win _ _ _ ic,h _ _ hx]
    · intro x hx; simp (disch := omega) [S,mem_win _ _ _ ic,h,A]; split_ifs <;> omega
    · intro x hx; simp [S,mem_win _ _ _ ic,h _ _ hx]
lemma mid_game (g b : ℕ) (s : Finset Square) (hg : 7≤g) (hm : g%4=3) (hb : 3≤b) (ht : ∀ c, (0,c)∈s ↔ A c ≤ b) (h2 : (2,0)∉s) (hmodes : (g-5≤b ∧ b≤g-2 ∧ ∀ x, (1,x)∉s) ∨ (b=g-1 ∧ (1,g)∈s ∧ ∀ r c, 0<r → c<g → (r,c)∉s)) : ¬Alive (0,0) s := by
  have hr : ∀ c, c<g → (1,c)∉s := by intro c hc; rcases hmodes with hh|hh; exact hh.2.2 c; exact hh.2.2 _ _ (by decide) hc
  have gt : g-5≤b := by rcases hmodes with hh|hh; exact hh.1; omega
  have n1 : nxt (0,0) s = some (2,0) := by simp [nxt,opts,List.find?,ht,A,hb,h2]
  have n2 : nxt (2,0) (insert (2,0) s) = some (1,0) := by simp [nxt,opts,List.find?,hr _ (by omega : 0<g)]
  intro H
  let S := insert (2,0) s
  have HS : Alive (1,B (g-1)) (win S 1 B 0 (g-1)) := by
    apply sweep_up B ib 1 0 (g-1) S (by omega) (go n2 (go n1 H))
    intro t hl hu; apply middle_step g t _ hm hu
    · intro x hx; simp [S,mem_win _ _ _ ib,hr x hx]
    · intro x hx hx'; have HA : A x ≤ b := by unfold A; split_ifs <;> omega
      simp [S,mem_win _ _ _ ib,ht,HA]
  have e : B (g-1)=g-2 := by unfold B; split_ifs <;> omega
  rw [e] at HS
  have mem (r c : ℕ) : (r,c)∈win S 1 B 0 (g-1) ↔ (r,c)∈s ∨ r=2 ∧ c=0 ∨ r=1 ∧ c<g := by
    have hf : B c≤g-1 ↔ c<g := by unfold B; split_ifs <;> omega
    simp [S,mem_win _ _ _ ib,hf,or_left_comm,or_assoc,or_comm]
  rcases hmodes with hh|⟨rfl,hg1,hn⟩
  · exact open_gate g b _ hg hm hh.1 hh.2.1 (by simp [mem,ht]) (by simp [mem,hh.2.2]) HS
  · apply blocked_gate g _ hg hm ((mem _ _).2 (Or.inl hg1)) _ HS
    intro r c hc; by_cases he : r=0
    · subst r; simp [mem,ht]
    · simp [mem,hn r c (by omega) hc,he,hc,or_comm]
lemma after_top (c : ℕ) (s : Finset Square) (hc : 2≤c) (ht : ∀ x, (0,x)∉s) (bound : c≠3 → ∀ q ∈ s, c≤q.2) (row : ∀ x, (1,x)∈s → c%4=3 ∧ (1,c)∈s) : ¬ Alive (0,c) (insert (0,c) s) := by
  let b := A c
  intro H
  have HS : Alive (0,0) (win s 0 A 0 b) := by
    apply sweep_down A ia 0 0 b s (by omega) (by simpa only [b,ia] using H)
    intro t _ ht'; apply top_des_step; simp [mem_win _ _ _ ia,ia,ht]
  have top : ∀ x, (0,x)∈win s 0 A 0 b ↔ A x ≤ b := by simp [mem_win _ _ _ ia,ht]
  by_cases hc3 : c=3
  · subst c; apply HS 2
    simp [Function.iterate_succ_apply,advance,nxt,opts,List.find?,mem_win _ _ _ ia,ht,b,A]
  have hb : 3≤b := by dsimp only [b,A]; split_ifs <;> omega
  have h2 : (2,0)∉win s 0 A 0 b := by simp [mem_win _ _ _ ia]; intro hh; have := bound hc3 _ hh; dsimp at this; omega
  by_cases has : ∃ x, (1,x)∈s
  · obtain ⟨x,hx⟩ := has; obtain ⟨hm,hg⟩ := row x hx
    apply mid_game c b _ (by omega) hm hb top h2 _ HS
    right; refine ⟨by simp [b,A,hm],by simpa [mem_win _ _ _ ia] using hg,?_⟩
    intro r x hr hx; simp [mem_win _ _ _ ia,show r≠0 by omega]; intro he; exact (not_le.mpr hx) (bound hc3 _ he)
  · push_neg at has
    let g := 4*((b+2)/4)+3
    apply mid_game g b _ (by dsimp [g]; omega) (by dsimp [g]; omega) hb top h2 _ HS
    left; refine ⟨by dsimp [g]; omega,by dsimp [g]; omega,?_⟩
    simp [mem_win _ _ _ ia,has]

def F (p : Square) := (opts p.1 p.2).head!
lemma ff (r c : ℕ) : F (r,c) = if (c+3*r)%4=1 then if c>0 then (r,c-1) else (r+1,c)
  else if (c+3*r)%4=2 then if r>0 then (r-1,c) else (r,c+1)
  else if 2≤r then (r-2,c) else if 2≤c then (r,c-2) else (r,c+2) := by
  dsimp only [F,opts]; split_ifs <;> simp_all
lemma fnxt (p : Square) (s : Finset Square) (hn : F p ∉ s) : nxt p s = some (F p) := by
  have ne : opts p.1 p.2 ≠ [] := by dsimp only [opts]; split_ifs <;> simp
  dsimp only [nxt,F] at *
  cases he : opts p.1 p.2 with
  | nil => contradiction
  | cons a l => simp [he] at hn; simp [hn]
lemma pre1 (r c n : ℕ) (hr : 0<r) (h : F (r,c)=start n) : (r,c)=start (n+1) := by
  obtain ⟨q,i,hi,rfl⟩ : ∃ q i, i<4 ∧ n=4*q+i := ⟨n/4,n%4,by omega,by omega⟩
  interval_cases i <;> norm_num [start,ff,Nat.add_assoc,Nat.mul_add_div,Nat.mul_add_mod] at h ⊢ <;> split_ifs at h <;> simp_all only [Prod.mk.injEq,and_true] <;> omega

def Top (p : Square) := ∃ n : ℕ, (F^[n] p).1=0
lemma earlier (p : Square) (h : Top (F p)) : Top p := by obtain ⟨n,hn⟩ := h; exact ⟨n+1,by simpa [Function.iterate_succ_apply] using hn⟩
lemma to_top (r c : ℕ) : Top (r,c) := by
  by_cases hr : r=0
  · exact ⟨0,hr⟩
  by_cases ha : c=0 ∧ r%4=3
  · obtain ⟨rfl,hm⟩ := ha
    apply earlier; rw [ff,if_pos (by omega)]
    simp only [lt_self_iff_false,if_false]
    apply earlier; rw [ff,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    apply to_top (r+1-2) 0
  by_cases hb : r=1 ∧ c<2
  · obtain ⟨rfl,hb⟩ := hb; interval_cases c <;> exact ⟨4,by decide⟩
  apply earlier; rw [ff]; split_ifs <;> first | omega | apply to_top
termination_by r+c
decreasing_by all_goals omega

def Entry (p : Square) (c m : ℕ) := F^[m] p=(0,c) ∧ ∀ i < m, (F^[i] p).1 ≠ 0
lemma shift {p c m} (h : Entry p c m) (i : ℕ) (hi : i ≤ m) : Entry (F^[i] p) c (m-i) := by
  constructor
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel hi]; exact h.1
  · intro j hj; rw [← Function.iterate_add_apply]; exact h.2 _ (by omega)
lemma entry_ex (p : Square) : ∃ c m, Entry p c m := by
  have he : ∃ n : ℕ, (F^[n] p).1=0 := to_top p.1 p.2
  classical
  exact ⟨(F^[Nat.find he] p).2,Nat.find he,Prod.ext (Nat.find_spec he) rfl,fun i hi => Nat.find_min he hi⟩
lemma entry_data {p c m} (h : Entry p c m) :
    (c=0 → m=0) ∧ (c=1 → ∃ n, p=start n) ∧ (p.1=1 → c%4=3 ∧ ∃ j < m, F^[j] p=(1,c)) ∧ (2≤c → c≠3 → c≤p.2) := by
  induction m generalizing p with
  | zero =>
    have e : p=(0,c) := h.1; subst p
    exact ⟨fun _ => rfl,fun he => ⟨0,by rw [he]; rfl⟩,by simp,fun _ _ => le_rfl⟩
  | succ m ih =>
    rcases p with ⟨r,x⟩
    have hr : 0<r := Nat.pos_of_ne_zero (h.2 0 (by omega))
    have h' : Entry (F (r,x)) c m := by simpa using shift h 1 (by omega)
    obtain ⟨iz,ione,ir,ic'⟩ := ih h'
    have row : r=1 → c%4=3 ∧ ∃ j < m+1, F^[j] (r,x)=(1,c) := by
      rintro rfl
      have cases' : (F (1,x)).1=1 ∨ F (1,x)=(0,x) ∧ x%4=3 := by rw [ff]; split_ifs <;> simp_all <;> omega
      rcases cases' with case'|⟨he,hm⟩
      · obtain ⟨hmod,j,hj,he⟩ := ir case'
        exact ⟨hmod,j+1,by omega,by simpa only [Function.iterate_succ_apply] using he⟩
      · rw [he] at h'; have hm0 : m=0 := by by_contra hn; exact h'.2 0 (by omega) rfl
        have ee : x=c := congrArg Prod.snd (by simpa [hm0] using h'.1 : (0,x)=(0,c))
        exact ⟨ee ▸ hm,0,by omega,by simp [ee]⟩
    refine ⟨?_,fun hh => ?_,row,?_⟩
    · intro hz; have hh := h'.1; rw [iz hz,Function.iterate_zero_apply,hz,ff] at hh
      split_ifs at hh <;> simp_all only [Prod.mk.injEq] <;> omega
    · obtain ⟨n,hn⟩ := ione hh; exact ⟨n+1,pre1 _ _ _ hr hn⟩
    · intro hc hn; have hy := ic' hc hn
      have hb : (F (r,x)).2 ≤ x ∨ r=1 ∧ (F (r,x)).2≤3 := by rw [ff]; split_ifs <;> simp_all <;> omega
      rcases hb with hh|⟨hr1,hh⟩; omega
      have := (row hr1).1; omega

def pre (p : Square) (n : ℕ) := (Finset.range n).image fun i => F^[i] p
lemma mem_pre {p q : Square} {n : ℕ} : q ∈ pre p n ↔ ∃ i < n, F^[i] p=q := by simp [pre]
lemma path_follow {p c m} (h : Entry p c m) (H : Alive p {p}) : Alive (0,c) (insert (0,c) (pre p m)) := by
  have aux (n : ℕ) (hn : n ≤ m) : Alive (F^[n] p) (insert (F^[n] p) (pre p n)) := by
    induction n with
    | zero => simpa [pre] using H
    | succ n ih =>
      have hu : F^[n+1] p ∉ pre p (n+1) := by
        intro hh; obtain ⟨i,hi,he⟩ := mem_pre.mp hh
        have eq := congrArg (F^[m-(n+1)]) he
        simp only [← Function.iterate_add_apply,Nat.sub_add_cancel hn] at eq
        exact h.2 (m-(n+1)+i) (by omega) (by rw [eq,h.1])
      have es : pre p (n+1)=insert (F^[n] p) (pre p n) := by simp [pre,Finset.range_add_one]
      rw [Function.iterate_succ_apply',es] at hu ⊢
      exact go (fnxt _ _ hu) (ih (by omega))
  simpa only [h.1] using aux m le_rfl
set_option maxRecDepth 4000 in
lemma classify (p : Square) (H : Alive p {p}) : ∃ n, p=start n := by
  obtain ⟨c,m,h⟩ := entry_ex p
  by_cases h1 : c=1
  · exact (entry_data h).2.1 h1
  by_cases h0 : c=0
  · have hm := (entry_data h).1 h0
    have he : p=(0,0) := by simpa [hm,h0] using h.1
    subst p; exact (H 20 (by decide)).elim
  have hc : 2≤c := by omega
  apply False.elim
  apply after_top c (pre p m) hc _ _ _ (path_follow h H)
  · intro x hx; obtain ⟨i,hi,he⟩ := mem_pre.mp hx
    exact h.2 i hi (by rw [he])
  · intro hn q hq; obtain ⟨i,hi,rfl⟩ := mem_pre.mp hq
    exact (entry_data (shift h i hi.le)).2.2.2 hc hn
  · intro x hx; obtain ⟨i,hi,he⟩ := mem_pre.mp hx
    obtain ⟨hm,j,hj,hj'⟩ := (entry_data (shift h i hi.le)).2.2.1 (by rw [he])
    exact ⟨hm,mem_pre.mpr ⟨j+i,by omega,by rw [Function.iterate_add_apply,hj']⟩⟩
end Pawn

open Pawn in
theorem OMA.solution : type_of% @OMA.S_oeis_a324275.main := by
  intro p
  have E : InfiniteWalk p ↔ Alive p {p} := by simp only [InfiniteWalk,Alive,walk_eq]
  rw [E]
  constructor
  · intro hi; obtain ⟨n,rfl⟩ := classify p hi
    exact ⟨n+1,by omega,(b_formula n).trans (f_label n)⟩
  · rintro ⟨n,hn,he⟩; cases n with
    | zero => omega
    | succ n =>
      rw [b_formula,f_label] at he
      have hh : p=start n := inj (by exact_mod_cast he.symm)
      subst p
      apply start_ever <;> simp
      exact fun _ => top_start
