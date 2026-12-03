import OMAStatements.S_mo_459435
import Mathlib

open OMA.S_mo_459435
namespace Fight
variable {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n)))
private lemma evalFlow (a : C n) (z : V n) : flow O a z = ∑ e ∈ O, (a e.1 - a e.2) * (unitChip e.2 z - unitChip e.1 z) := by simp [flow, Finset.sum_apply]
private lemma dotUnit (a : C n) (v : V n) : ∑ z, a z * unitChip v z = a v := by simp [unitChip, mul_ite]
private lemma energy (a : C n) : ∑ z, a z * flow O a z = ∑ e ∈ O, -((a e.1 - a e.2)^2) := by
  simp_rw [evalFlow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  simp_rw [← mul_assoc, mul_comm (a _) (a e.1 - a e.2), mul_assoc, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, dotUnit]
  ring
private def Good (c : C n) := ∃ a : C n, (∀ e ∈ L, ∀ z ∈ e, a z = 0) ∧ flow O a = c
private lemma subFlow (a b : C n) : flow O (a-b) = flow O a - flow O b := by
  ext z
  simp [evalFlow, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring
private lemma subGood {c d : C n} (hc : Good O L c) (hd : Good O L d) : Good O L (c-d) := by
  obtain ⟨a,ha,rfl⟩ := hc
  obtain ⟨b,hb,rfl⟩ := hd
  exact ⟨a-b, fun e he z hz => by simp [ha e he z hz,hb e he z hz], subFlow O a b⟩
private lemma noDiff {e : Finset (V n)} (he : e ∈ L) {x y : V n} (hx : x ∈ e) (hy : y ∈ e) (hn : x ≠ y) : ¬ Good O L (unitChip x - unitChip y) := by
  rintro ⟨a,ha,h⟩
  have H := energy O a
  rw [h] at H
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, dotUnit, ha e he x hx, ha e he y hy, sub_self] at H
  have eqs := (Finset.sum_eq_zero_iff_of_nonpos (s := O) (f := fun e => -((a e.1-a e.2)^2)) (by intros; exact neg_nonpos.mpr (sq_nonneg _))).mp H.symm
  have hz : flow O a x = 0 := by
    rw [evalFlow]; apply Finset.sum_eq_zero
    intro i hi
    have := eqs i hi
    have h0 : a i.1-a i.2 = 0 := by nlinarith
    simp [h0]
  simp [h, unitChip, hn] at hz
private lemma zeroGood : Good O L 0 := ⟨0, by simp, by simp [flow]⟩
private lemma mass (v : V n) (r : Finset (V n) → V n) : ∑ z, move O L v r z = 0 := by
  have one (u : V n) : ∑ z, unitChip u z = 1 := by simp [unitChip]
  simp only [move, Pi.add_apply, Finset.sum_add_distrib, evalFlow, Finset.sum_apply]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := L)]
  have A : (∑ e ∈ O, ∑ z, (unitChip v e.1 - unitChip v e.2) * (unitChip e.2 z - unitChip e.1 z)) = 0 := by simp [← Finset.mul_sum, Finset.sum_sub_distrib, one]
  rw [A, zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs <;> simp [Finset.sum_sub_distrib, one]
private lemma branch (hL : ∀ e ∈ L, 3 ≤ e.card) (c : C n) (v : V n) {e : Finset (V n)} (he : e ∈ L) (hv : v ∈ e) : ∃ r, Valid L v r ∧ ¬Good O L (c + move O L v r) := by
  classical
  have opts (i) (hi : i ∈ L) (hvi : v ∈ i) : (i.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvi]; have := hL i hi; omega)
  let r := fun i => if h : i ∈ L ∧ v ∈ i then (opts i h.1 h.2).choose else v
  have hr : Valid L v r := fun i hi hvi => by simpa [r, hi, hvi, and_comm] using (Finset.mem_erase.mp (opts i hi hvi).choose_spec)
  obtain ⟨x,hx⟩ := opts e he hv
  obtain ⟨hxv,hxe⟩ := Finset.mem_erase.mp hx
  have hy0 : ((e.erase v).erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hv]; have := hL e he; omega)
  obtain ⟨y,hy⟩ := hy0
  obtain ⟨hyx,hy'⟩ := Finset.mem_erase.mp hy
  obtain ⟨hyv,hye⟩ := Finset.mem_erase.mp hy'
  let R := fun u => Function.update r e u
  have val (u) (hu : u ∈ e) (hne : u ≠ v) : Valid L v (R u) := by
    intro i hi hvi
    by_cases h : i = e
    · subst i; simpa [R] using And.intro hu hne
    · simpa [R, Function.update_of_ne h] using hr i hi hvi
  by_contra! bad
  have hh := subGood O L (bad _ (val y hye hyv)) (bad _ (val x hxe hxv))
  apply noDiff O L he hye hxe hyx
  convert hh using 1
  simp only [move, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single e]
  · simp [hv, R]
  · intro i hi hne; simp [R, Function.update_of_ne hne]
  · simp [he]
private lemma forced (hL : ∀ e ∈ L, 3 ≤ e.card) {c : C n} (hc : Force O L c) : (∑ z, c z) = 0 → Good O L c := by
  induction hc with
  | stop c h =>
    intro hm
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => h z)).mp hm
    have h0 : c = 0 := funext (fun z => hh z (Finset.mem_univ z))
    rw [h0]; exact zeroGood O L
  | step c v _ ih =>
    intro hm
    have nextG (r) (hr : Valid L v r) := ih r hr (by simp [Finset.sum_add_distrib, hm, mass])
    by_cases H : ∃ e ∈ L, v ∈ e
    · obtain ⟨e,he,hv⟩ := H
      obtain ⟨r,hr,hb⟩ := branch O L hL c v he hv
      exact (hb (nextG r hr)).elim
    · push_neg at H
      let r := fun (_ : Finset (V n)) => v
      have hn := nextG r (fun i hi hvi => (H i hi hvi).elim)
      have hh : Good O L (flow O (unitChip v)) := ⟨_, fun i hi z hz => by have : z ≠ v := fun h => H i hi (h ▸ hz); simp [unitChip, this], rfl⟩
      simpa [move, Finset.sum_congr rfl (fun i hi => if_neg (H i hi))] using subGood O L hn hh
end Fight
open Fight

theorem OMA.solution : type_of% @OMA.S_mo_459435.main := by
  intro n O L hO hL
  constructor
  · rintro ⟨c, hs, hf⟩
    by_contra! h
    subst L
    apply hf
    induction hs with
    | stop c h => exact .stop c h
    | step c v r hr hs ih => exact .step c v (fun s _ => by simpa [move] using ih)
  · rintro ⟨e,he⟩
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by have := hL e he; omega)
    obtain ⟨r,hr,hb⟩ := branch O L hL 0 v he hv
    let m := move O L v r
    refine ⟨-m, .step _ v r hr (by simpa [m] using (Solo.stop (O := O) (L := L) (0 : C n) (by simp))), ?_⟩
    intro hf
    have hg := forced O L hL hf (by simp [m, mass])
    apply hb
    simpa using subGood O L (zeroGood O L) hg
