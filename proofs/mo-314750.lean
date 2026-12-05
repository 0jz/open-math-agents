import OMAStatements.S_mo_314750

open Matrix OMA.S_mo_314750
open scoped BigOperators

namespace OMA.Mo314750

lemma mem {ι : Type} [Fintype ι] [DecidableEq ι] (a : SU ι) :
    entries a ∈ Matrix.unitaryGroup ι ℂ ∧ (entries a).det = 1 := by
  exact Matrix.mem_specialUnitaryGroup_iff.mp a.property

noncomputable def mkSU {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι ℂ) (hu : a ∈ Matrix.unitaryGroup ι ℂ) (hd : a.det = 1) : SU ι :=
  ⟨a, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hu, hd⟩⟩

lemma extSU {ι : Type} [Fintype ι] [DecidableEq ι] {a b : SU ι}
    (h : entries a = entries b) : a = b := Subtype.ext h

section
variable {β : Type} [DecidableEq β]

noncomputable def blk (a : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 ⊕ β) (Fin 2 ⊕ β) ℂ :=
  Matrix.fromBlocks a 0 0 1

lemma blk_one : blk (β := β) 1 = 1 := by
  ext (i | i) (j | j) <;> simp [blk, Matrix.one_apply]

lemma blk_star (a : Matrix (Fin 2) (Fin 2) ℂ) :
    star (blk (β := β) a) = blk (star a) := by
  ext (i | i) (j | j) <;> simp [blk, Matrix.star_apply, Matrix.one_apply, eq_comm]

variable {ι : Type} [Fintype β] [Fintype ι] [DecidableEq ι]

lemma blk_mul (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    blk (β := β) (a * b) = blk a * blk b := by
  simp [blk, Matrix.fromBlocks_multiply]

noncomputable def liftSU (e : Fin 2 ⊕ β ≃ ι) : SU (Fin 2) →* SU ι where
  toFun a := mkSU (Matrix.reindexRingEquiv ℂ e (blk (entries a))) (by
    have h : blk (β := β) (entries a) * star (blk (entries a)) = 1 := by
      rw [blk_star, ← blk_mul, Matrix.mem_unitaryGroup_iff.mp (mem a).1, blk_one]
    have hs : star (Matrix.reindexRingEquiv ℂ e (blk (entries a))) =
        Matrix.reindexRingEquiv ℂ e (star (blk (entries a))) := by
      ext i j
      rfl
    rw [Matrix.mem_unitaryGroup_iff, hs, ← map_mul, h, map_one]) (by
    change (Matrix.reindex e e (blk (entries a))).det = 1
    rw [Matrix.det_reindex_self]
    simp [blk, (mem a).2])
  map_one' := by
    apply extSU
    change Matrix.reindexRingEquiv ℂ e (blk 1) = 1
    rw [blk_one, map_one]
  map_mul' a b := by
    apply extSU
    change Matrix.reindexRingEquiv ℂ e (blk (entries a * entries b)) =
      Matrix.reindexRingEquiv ℂ e (blk (entries a)) * Matrix.reindexRingEquiv ℂ e (blk (entries b))
    rw [blk_mul, map_mul]

lemma lift_apply (e : Fin 2 ⊕ β ≃ ι) (a : SU (Fin 2)) (x y : Fin 2 ⊕ β) :
    entries (liftSU e a) (e x) (e y) = blk (entries a) x y := by
  change blk (entries a) (e.symm (e x)) (e.symm (e y)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma lift_inj (e : Fin 2 ⊕ β ≃ ι) : Function.Injective (liftSU e) := by
  intro a b hab
  apply extSU
  ext i j
  have h := congrArg (fun c : SU ι => entries c (e (.inl i)) (e (.inl j))) hab
  simpa [lift_apply, blk] using h

lemma lift_fixed (e : Fin 2 ⊕ β ≃ ι) (a : SU (Fin 2)) (x : ι)
    (hx : ∀ i, e (.inl i) ≠ x) (y : ι) :
    entries (liftSU e a) x y = (1 : Matrix ι ι ℂ) x y ∧
    entries (liftSU e a) y x = (1 : Matrix ι ι ℂ) y x := by
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  cases x with
  | inl i => exact (hx i rfl).elim
  | inr i =>
    cases y <;> simp [lift_apply, blk, Matrix.one_apply, e.injective.eq_iff]

end

lemma tensor_id {n : ℕ} (p : Fin n) (U : Fin n → SU (Fin 2))
    (hf : ∀ x : Fin n → Fin 2, x p = 1 → ∀ y,
      tensorMatrix n U x y = (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) x y ∧
      tensorMatrix n U y x = (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) y x) :
    tensorMatrix n U = 1 := by
  classical
  let w : Fin n → Fin 2 := fun _ => 1
  have hw : w p = 1 := rfl
  have hp : (∏ i : Fin n, entries (U i) 1 1) = 1 := by
    have h := (hf w hw w).1
    simpa [tensorMatrix, w, Matrix.one_apply] using h
  have hnz : ∀ i : Fin n, entries (U i) 1 1 ≠ 0 := by
    intro i
    have hh : (∏ j : Fin n, entries (U j) 1 1) ≠ 0 := by rw [hp]; exact one_ne_zero
    exact Finset.prod_ne_zero_iff.mp hh i (Finset.mem_univ i)
  have hz : ∀ i : Fin n, entries (U i) 0 1 = 0 ∧ entries (U i) 1 0 = 0 := by
    intro i
    let v := Function.update w i 0
    have hv : v ≠ w := by
      intro he
      have he' := congrFun he i
      simp [v, w] at he'
    have h := hf w hw v
    have hprod : ∀ f : Fin n → ℂ, (∏ j, f j) = 0 → (∀ j, j ≠ i → f j ≠ 0) → f i = 0 := by
      intro f hf' hg
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hf'
      by_cases he : j = i
      · simpa [he] using hj
      · exact (hg j he hj).elim
    constructor
    · have hh : (∏ j, entries (U j) (v j) 1) = 0 := by
        simpa [tensorMatrix, Matrix.one_apply, hv, w] using h.2
      have hh' := hprod _ hh (fun j hj => by simpa [v, Function.update_of_ne hj, w] using hnz j)
      simpa [v] using hh'
    · have hh : (∏ j, entries (U j) 1 (v j)) = 0 := by
        simpa [tensorMatrix, Matrix.one_apply, Ne.symm hv, w] using h.1
      have hh' := hprod _ hh (fun j hj => by simpa [v, Function.update_of_ne hj, w] using hnz j)
      simpa [v] using hh'
  have hdet : ∀ i, entries (U i) 0 0 * entries (U i) 1 1 = 1 := by
    intro i
    simpa [Matrix.det_fin_two, (hz i).1, (hz i).2] using (mem (U i)).2
  ext x y
  by_cases hxy : x = y
  · subst y
    by_cases hx : x p = 1
    · exact (hf x hx x).1
    · let b : Fin 2 → Fin 2 := fun t => if t = 0 then 1 else 0
      let c : Fin n → Fin 2 := fun i => b (x i)
      have hh : ∀ t : Fin 2, t ≠ 1 → t = 0 := by decide
      have hc : c p = 1 := by simp [c, b, hh _ hx]
      have hcd : (∏ i, entries (U i) (c i) (c i)) = 1 := by
        simpa [tensorMatrix, Matrix.one_apply] using (hf c hc c).1
      have hbc (i : Fin n) (t : Fin 2) :
          entries (U i) (b t) (b t) * entries (U i) t t = 1 := by
        fin_cases t
        · simpa [b, mul_comm] using hdet i
        · simpa [b] using hdet i
      have hmul := Finset.prod_mul_distrib (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => entries (U i) (c i) (c i)) (g := fun i => entries (U i) (x i) (x i))
      simp only [c, hbc, Finset.prod_const_one] at hmul
      rw [show (∏ i, entries (U i) (b (x i)) (b (x i))) = 1 from hcd, one_mul] at hmul
      simpa [tensorMatrix, Matrix.one_apply] using hmul.symm
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    have hoff (r s : Fin 2) (h : r ≠ s) : entries (U i) r s = 0 := by
      fin_cases r <;> fin_cases s <;> first | exact (h rfl).elim | exact (hz i).1 | exact (hz i).2
    simp only [Matrix.one_apply, hxy, if_false, tensorMatrix, Matrix.of_apply]
    exact Finset.prod_eq_zero_iff.mpr ⟨i, Finset.mem_univ i, hoff _ _ hi⟩

noncomputable def blockEquiv {ι : Type} (j : Fin 2 → ι) (hj : Function.Injective j) :
    Fin 2 ⊕ {x : ι // x ∉ Set.range j} ≃ ι := by
  classical
  exact ((Equiv.ofInjective j hj).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range j))

lemma blockEquiv_inl {ι : Type} (j : Fin 2 → ι) (hj : Function.Injective j) (i : Fin 2) :
    blockEquiv j hj (.inl i) = j i := rfl

end OMA.Mo314750

open OMA.Mo314750 in
theorem OMA.solution : type_of% @OMA.S_mo_314750.main := by
  classical
  intro n hn
  let p : Fin n := ⟨0, by omega⟩
  let q : Fin n := ⟨1, by omega⟩
  have hpq : p ≠ q := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega
  let j : Fin 2 → (Fin n → Fin 2) := fun a i => if i = q then a else 0
  have hj : Function.Injective j := by
    intro a b h
    simpa [j] using congrFun h q
  let e := blockEquiv j hj
  refine ⟨2, le_rfl, liftSU e, lift_inj e, ?_⟩
  intro A U hA
  have hU : tensorMatrix n U = 1 := by
    apply tensor_id p U
    intro x hx y
    rw [← hA]
    apply lift_fixed e A x _ y
    intro a h
    have hv := congrFun h p
    rw [show e (.inl a) = j a from blockEquiv_inl j hj a, hx] at hv
    simp [j, hpq] at hv
  refine ⟨1, ?_⟩
  rw [hA, hU]
  simp