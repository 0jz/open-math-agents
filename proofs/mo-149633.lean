import OMAStatements.S_mo_149633

namespace OMA.S_mo_149633

open Filter

structure Route {V : Type} (R : V → V → Prop) (a b : V) where
  len : ℕ
  run : ℕ → V
  first : run 0 = a
  last : run len = b
  legal : ∀ t < len, R (run t) (run (t + 1))

namespace Route

variable {V : Type} {R : V → V → Prop} {a b c : V}

def empty (a : V) : Route R a a :=
  ⟨0, fun _ => a, rfl, rfl, by omega⟩

def single (h : R a b) : Route R a b := by
  refine ⟨1, fun t => if t = 0 then a else b, by simp, by simp, ?_⟩
  intro t ht
  have : t = 0 := by omega
  simpa [this] using h

def append (p : Route R a b) (q : Route R b c) : Route R a c := by
  let f := fun t => if t < p.len then p.run t else q.run (t - p.len)
  have hp : ∀ t ≤ p.len, f t = p.run t := by
    intro t ht
    rcases lt_or_eq_of_le ht with h | rfl
    · simp [f, h]
    · simp [f, p.last, q.first]
  have hq : ∀ t, f (p.len + t) = q.run t := by
    intro t
    have hh : ¬ p.len + t < p.len := by omega
    simp [f, hh]
  refine ⟨p.len + q.len, f, (hp 0 (Nat.zero_le _)).trans p.first,
    (hq q.len).trans q.last, ?_⟩
  intro t ht
  by_cases h : t < p.len
  · rw [hp t (by omega), hp (t + 1) (by omega)]
    exact p.legal t h
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [hq u, Nat.add_assoc, hq (u + 1)]
    exact q.legal u (by omega)

@[simp] lemma append_len (p : Route R a b) (q : Route R b c) :
    (p.append q).len = p.len + q.len := rfl

lemma append_left (p : Route R a b) (q : Route R b c) {t : ℕ} (h : t ≤ p.len) :
    (p.append q).run t = p.run t := by
  rcases lt_or_eq_of_le h with h | rfl
  · simp [append, h]
  · simp [append, p.last, q.first]

lemma append_right (p : Route R a b) (q : Route R b c) (t : ℕ) :
    (p.append q).run (p.len + t) = q.run t := by
  have h : ¬ p.len + t < p.len := by omega
  simp [append, h]

lemma periodic_legal (p : Route R a a) (hp : 0 < p.len) (t : ℕ) :
    R (p.run (t % p.len)) (p.run ((t + 1) % p.len)) := by
  have ht := Nat.mod_lt t hp
  have he : (t + 1) % p.len = (t % p.len + 1) % p.len := (Nat.mod_add_mod ..).symm
  rw [he]
  rcases lt_or_eq_of_le (show t % p.len + 1 ≤ p.len by omega) with h | h
  · rw [Nat.mod_eq_of_lt h]
    exact p.legal _ ht
  · rw [h, Nat.mod_self, p.first.trans p.last.symm]
    simpa only [h] using p.legal _ ht

end Route

variable {n : ℕ}

abbrev Edge (A : Candidate n) (a b : Fin n) := A.val a b = 1

lemma routeOfPath (A : Candidate n) {a b : Fin n}
    (p : @Quiver.Path (Fin n) (Matrix.toQuiver A.val) a b) :
    ∃ r : Route (Edge A) a b, r.len = @Quiver.Path.length (Fin n) (Matrix.toQuiver A.val) a b p := by
  let := Matrix.toQuiver A.val
  induction p with
  | nil => exact ⟨Route.empty a, rfl⟩
  | @cons b c p e ih =>
    obtain ⟨r, hr⟩ := ih
    have he : Edge A b c := by
      have h : 0 < A.val b c := e.down
      rcases A.property.2 b c with h0 | h1
      · rw [h0] at h
        exact (lt_irrefl _ h).elim
      · exact h1
    exact ⟨r.append (Route.single he), by change r.len + 1 = p.length + 1; rw [hr]⟩

lemma existsRoute (A : Candidate n) (a b : Fin n) : ∃ p : Route (Edge A) a b, 0 < p.len := by
  obtain ⟨p, hp⟩ := A.property.1.connected a b
  obtain ⟨r, hr⟩ := routeOfPath A p
  exact ⟨r, hr ▸ hp⟩

def edges (A : Candidate n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => Edge A e.1 e.2

@[simp] lemma mem_edges (A : Candidate n) (e : Fin n × Fin n) :
    e ∈ edges A ↔ Edge A e.1 e.2 := by simp [edges]

lemma routeCovers (A : Candidate n) (a : Fin n) (S : Finset (Fin n × Fin n))
    (hS : S ⊆ edges A) :
    ∃ p : Route (Edge A) a a, 0 < p.len ∧
      ∀ e ∈ S, ∃ j < p.len, (p.run j, p.run (j + 1)) = e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨p, hp⟩ := existsRoute A a a
    exact ⟨p, hp, by simp⟩
  | @insert e S _ ih =>
    obtain ⟨p, hp, hcov⟩ := ih fun f hf => hS (Finset.mem_insert_of_mem hf)
    obtain ⟨q, _⟩ := existsRoute A a e.1
    obtain ⟨r, _⟩ := existsRoute A e.2 a
    let u := p.append q
    let v := u.append (Route.single ((mem_edges A e).1 (hS (Finset.mem_insert_self _ _))))
    have hu : u.len = p.len + q.len := rfl
    have hv : v.len = u.len + 1 := rfl
    refine ⟨v.append r, by simp only [Route.append_len]; omega, ?_⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · refine ⟨u.len, by simp only [Route.append_len]; omega, ?_⟩
      rw [Route.append_left v r (by omega), Route.append_left v r (by omega)]
      change ((u.append _).run u.len, (u.append _).run (u.len + 1)) = f
      rw [Route.append_left _ _ le_rfl, u.last, Route.append_right]
      rfl
    · obtain ⟨j, hj, h⟩ := hcov f hf
      refine ⟨j, by simp only [Route.append_len]; omega, ?_⟩
      rw [Route.append_left v r (by omega), Route.append_left v r (by omega)]
      change ((u.append _).run j, (u.append _).run (j + 1)) = f
      rw [Route.append_left u _ (by omega), Route.append_left u _ (by omega)]
      change ((p.append q).run j, (p.append q).run (j+1)) = f
      rwa [Route.append_left p q (by omega), Route.append_left p q (by omega)]

lemma existsCoverOrbit (A : Candidate n) (hn : 0 < n) :
    ∃ (L : ℕ) (x : FullShift n), x ∈ shiftSpace A ∧
      ∀ t e, e ∈ edges A → ∃ j < L, (x (j + t), x (j + 1 + t)) = e := by
  obtain ⟨p, hp, hcov⟩ := routeCovers A ⟨0, hn⟩ (edges A) (by rfl)
  refine ⟨2 * p.len, fun k => p.run (k % p.len), p.periodic_legal hp, ?_⟩
  intro t e he
  obtain ⟨i, hi, hi'⟩ := hcov e he
  have ht := Nat.mod_lt t hp
  let j := p.len + i - t % p.len
  have hj : j + t % p.len = p.len + i := by dsimp [j]; omega
  have hmod : (j + t) % p.len = i := by
    rw [Nat.add_comm j t, ← Nat.mod_add_mod, Nat.add_comm (t % p.len) j, hj,
      Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hmod' : (j + 1 + t) % p.len = (i + 1) % p.len := by
    rw [show j + 1 + t = (j + t) + 1 by omega, ← Nat.mod_add_mod (j + t) p.len 1, hmod]
  refine ⟨j, by omega, ?_⟩
  change (p.run ((j + t) % p.len), p.run ((j + 1 + t) % p.len)) = e
  rw [hmod, hmod']
  rcases lt_or_eq_of_le (show i + 1 ≤ p.len by omega) with h | h
  · rwa [Nat.mod_eq_of_lt h]
  · rw [h, Nat.mod_self, p.first.trans p.last.symm]
    simpa only [h] using hi'

lemma shift_apply_iter (t : ℕ) (x : FullShift n) (j : ℕ) :
    (shift^[t]) x j = x (j + t) := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change (shift^[t]) x (j + 1) = _
    rw [ih]
    congr 1
    omega

lemma shift_iter_mem (A : Candidate n) (t : ℕ) (y : FullShift n) (hy : y ∈ shiftSpace A) :
    (shift^[t]) y ∈ shiftSpace A := by
  intro j
  rw [shift_apply_iter, shift_apply_iter, show j + 1 + t = j + t + 1 by omega]
  exact hy (j + t)

lemma pressure_between (A : Candidate n) (f : FullShift n → ℝ) (c : ℝ) (hn : 0 < n)
    (hu : ∀ x ∈ shiftSpace A, f x ≤ c)
    (x : FullShift n) (hx : x ∈ shiftSpace A)
    (he : ∀ t, f ((shift^[t]) x) = c) :
    c ≤ pressure A f ∧ pressure A f ≤ c + Real.log n := by
  classical
  have hsum (m : ℕ) (y : FullShift n) (hy : y ∈ shiftSpace A) :
      birkhoffSum shift f m y ≤ (m : ℝ) * c := by
    unfold birkhoffSum
    calc
      _ ≤ (Finset.range m).sum (fun _ => c) :=
        Finset.sum_le_sum fun t _ => hu _ (shift_iter_mem A t y hy)
      _ = _ := by simp [nsmul_eq_mul]
  have hxe (m : ℕ) : birkhoffSum shift f m x = (m : ℝ) * c := by
    simp [birkhoffSum, he, nsmul_eq_mul]
  have hbounds (m : ℕ) : Real.exp ((m : ℝ) * c) ≤ partitionSum A f m ∧
      partitionSum A f m ≤ (n : ℝ)^m * Real.exp ((m : ℝ) * c) := by
    let S (w : Fin m → Fin n) : Set ℝ := insert 0 (Set.image
      (fun y : FullShift n => Real.exp (birkhoffSum shift f m y))
      {y | y ∈ shiftSpace A ∧ ∀ i : Fin m, y i.val = w i})
    have hz (w : Fin m → Fin n) : (0 : ℝ) ∈ S w := Set.mem_insert _ _
    have hupper (w : Fin m → Fin n) : ∀ z ∈ S w, z ≤ Real.exp ((m : ℝ) * c) := by
      intro z hz
      rcases hz with hz | ⟨y, hy, rfl⟩
      · rw [hz]
        exact (Real.exp_pos _).le
      · exact Real.exp_le_exp.mpr (hsum m y hy.1)
    have hb (w : Fin m → Fin n) : BddAbove (S w) := ⟨_, hupper w⟩
    let w : Fin m → Fin n := fun i => x i.val
    change _ ≤ Finset.univ.sum (fun w => sSup (S w)) ∧
      Finset.univ.sum (fun w => sSup (S w)) ≤ _
    constructor
    · have hw : Real.exp ((m : ℝ) * c) ∈ S w := by
        right
        exact ⟨x, ⟨hx, fun _ => rfl⟩, by simp [hxe]⟩
      exact (le_csSup (hb w) hw).trans
        (Finset.single_le_sum (fun v _ => le_csSup (hb v) (hz v)) (Finset.mem_univ w))
    · calc
        _ ≤ Finset.univ.sum (fun _ : Fin m → Fin n => Real.exp ((m : ℝ) * c)) :=
          Finset.sum_le_sum fun w _ => csSup_le ⟨0, hz w⟩ (hupper w)
        _ = _ := by simp [nsmul_eq_mul]
  have hseq (m : ℕ) : c ≤ Real.log (partitionSum A f (m + 1)) / ((m : ℝ) + 1) ∧
      Real.log (partitionSum A f (m + 1)) / ((m : ℝ) + 1) ≤ c + Real.log n := by
    obtain ⟨hl, hr⟩ := hbounds (m + 1)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hd : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpos := (Real.exp_pos _).trans_le hl
    have hl' := Real.log_le_log (Real.exp_pos _) hl
    have hr' := Real.log_le_log hpos hr
    rw [Real.log_exp, Nat.cast_add, Nat.cast_one] at hl'
    rw [Real.log_mul (pow_ne_zero _ hn'.ne') (Real.exp_ne_zero _), Real.log_pow,
      Real.log_exp, Nat.cast_add, Nat.cast_one] at hr'
    constructor
    · apply (le_div_iff₀ hd).2
      simpa [mul_comm] using hl'
    · apply (div_le_iff₀ hd).2
      linarith only [hr', show ((m : ℝ) + 1) * Real.log n + ((m : ℝ) + 1) * c =
        (c + Real.log n) * ((m : ℝ) + 1) by ring]
  let u := fun m : ℕ => Real.log (partitionSum A f (m + 1)) / ((m : ℝ) + 1)
  have hu' : IsBoundedUnder (· ≤ ·) atTop u := ⟨c + Real.log n, by
    exact (eventually_map).2 (Eventually.of_forall fun m => (hseq m).2)⟩
  have hl' : IsCoboundedUnder (· ≤ ·) atTop u := by
    refine ⟨c, ?_⟩
    intro b hb
    obtain ⟨m, hm⟩ := ((eventually_map).1 hb).exists
    exact (hseq m).1.trans hm
  change c ≤ limsup u atTop ∧ limsup u atTop ≤ _
  exact ⟨le_limsup_of_le hu' (fun _ hb => by
    obtain ⟨m, hm⟩ := hb.exists
    exact (hseq m).1.trans hm),
    limsup_le_of_le hl' (Eventually.of_forall fun m => (hseq m).2)⟩

lemma edges_inj : Function.Injective (edges (n := n)) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have he : Edge A i j ↔ Edge B i j := by
    rw [← mem_edges A (i,j), ← mem_edges B (i,j), h]
  rcases A.property.2 i j with ha | ha <;> rcases B.property.2 i j with hb | hb <;>
    simp_all [Edge]

lemma exists_score (V : Type) [Fintype V] [DecidableEq V] :
    ∃ s : Finset V → ℕ, Monotone s ∧ Function.Injective s := by
  classical
  let M := Fintype.card (Finset V)
  let e := Fintype.equivFin (Finset V)
  let s (v : Finset V) := v.card * M + (e v).val
  have hlt {u v : Finset V} (h : u.card < v.card) : s u < s v := by
    have h1 : (u.card + 1) * M ≤ v.card * M := Nat.mul_le_mul_right _ h
    have h2 : (e u).val < M := (e u).isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp [s]
    omega
  refine ⟨s, ?_, ?_⟩
  · intro u v h
    rcases eq_or_ne u v with rfl | hne
    · rfl
    · exact (hlt (Finset.card_lt_card (lt_of_le_of_ne h hne))).le
  · intro u v h
    have hc : u.card = v.card := le_antisymm
      (le_of_not_gt fun h' => (hlt h').ne h.symm) (le_of_not_gt fun h' => (hlt h').ne h)
    apply e.injective
    apply Fin.ext
    dsimp [s] at h
    rw [hc] at h
    omega

def seen {L : ℕ} (w : Fin (L + 1) → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image fun i : Fin L => (w i.castSucc, w i.succ)

lemma seen_iff (L : ℕ) (x : FullShift n) (e : Fin n × Fin n) :
    e ∈ seen (fun i : Fin (L + 1) => x i.val) ↔ ∃ i < L, (x i, x (i+1)) = e := by
  simp only [seen, Finset.mem_image, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩

lemma seen_subset (L : ℕ) (A : Candidate n) (x : FullShift n) (hx : x ∈ shiftSpace A) :
    seen (fun i : Fin (L + 1) => x i.val) ⊆ edges A := by
  intro e he
  obtain ⟨j, _, rfl⟩ := (seen_iff L x e).1 he
  exact (mem_edges A _).2 (hx j)

noncomputable def queryFor (L : ℕ) (s : Finset (Fin n × Fin n) → ℕ) (D : ℝ) :
    LocallyConstant (FullShift n) ℝ := by
  let g (w : Fin (L + 1) → Fin n) : ℝ := (s (seen w) : ℝ) * D
  exact ⟨fun x => g (fun i : Fin (L+1) => x i.val),
    (IsLocallyConstant.of_discrete g).comp_continuous (continuous_pi fun i => continuous_apply i.val)⟩

lemma singleQuery (hn : 0 < n) : ∃ f : LocallyConstant (FullShift n) ℝ,
    Function.Injective (fun A : Candidate n => pressure A f) := by
  classical
  let : Fintype (Candidate n) := Fintype.ofInjective edges edges_inj
  choose L x h using fun A : Candidate n => existsCoverOrbit A hn
  let K := Finset.univ.sup L
  have hK (A : Candidate n) : L A ≤ K := Finset.le_sup (f := L) (Finset.mem_univ A)
  obtain ⟨s, hs, hi⟩ := exists_score (Fin n × Fin n)
  let D := Real.log (n : ℝ) + 1
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hD : 0 < D := by dsimp [D]; linarith
  let f := queryFor K s D
  let c (A : Candidate n) := (s (edges A) : ℝ) * D
  have hb (A : Candidate n) : c A ≤ pressure A f ∧ pressure A f ≤ c A + Real.log n := by
    refine pressure_between A f (c A) hn ?_ (x A) (h A).1 ?_
    · intro y hy
      change (s (seen (fun i : Fin (K + 1) => y i.val)) : ℝ) * D ≤ (s (edges A) : ℝ) * D
      apply mul_le_mul_of_nonneg_right _ hD.le
      exact_mod_cast hs (seen_subset K A y hy)
    · intro t
      let y := (shift^[t]) (x A)
      have hh : seen (fun i : Fin (K + 1) => y i.val) = edges A := by
        apply Finset.Subset.antisymm (seen_subset K A y (shift_iter_mem A t (x A) (h A).1))
        intro e he
        obtain ⟨j, hj, hej⟩ := (h A).2 t e he
        apply (seen_iff K y e).2
        refine ⟨j, hj.trans_le (hK A), ?_⟩
        simpa only [y, shift_apply_iter] using hej
      change (s (seen (fun i : Fin (K + 1) => y i.val)) : ℝ) * D = (s (edges A) : ℝ) * D
      rw [hh]
  have hsep {A B : Candidate n} (hab : s (edges A) < s (edges B)) :
      pressure A f < pressure B f := by
    apply (hb A).2.trans_lt
    apply lt_of_lt_of_le _ (hb B).1
    have hab' : (s (edges A) : ℝ) + 1 ≤ (s (edges B) : ℝ) := by exact_mod_cast hab
    have hmul := mul_le_mul_of_nonneg_right hab' hD.le
    change (s (edges A) : ℝ) * D + Real.log n < (s (edges B) : ℝ) * D
    have hd : Real.log (n : ℝ) < D := by dsimp [D]; linarith
    rw [add_mul, one_mul] at hmul
    linarith only [hmul, hd]
  refine ⟨f, fun A B he => edges_inj (hi ?_)⟩
  exact le_antisymm (le_of_not_gt fun hh => (hsep hh).ne he.symm)
    (le_of_not_gt fun hh => (hsep hh).ne he)

end OMA.S_mo_149633

open OMA.S_mo_149633

theorem OMA.solution : type_of% @OMA.S_mo_149633.main := by
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨f, hf⟩ := singleQuery hn
  refine ⟨fun _ _ => f, fun A _ => pressure A f, fun _ _ => rfl, ?_⟩
  intro A B h
  exact hf (congrFun h (0 : Fin 1))
