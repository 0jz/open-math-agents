import OMAStatements.S_mo_515072
import Mathlib

namespace OMA.W218

open OMA.S_mo_515072

theorem mem_usum (U V : Ultrafilter ℕ) (s : Set ℕ) :
    s ∈ usum U V ↔ ∀ᶠ n in (U : Filter ℕ), ∀ᶠ m in (V : Filter ℕ), n + m ∈ s :=
  @Ultrafilter.eventually_add ℕ _ U V (fun x => x ∈ s)

theorem eq_pure_zero_of_mem (U : Ultrafilter ℕ) (h : ({0} : Set ℕ) ∈ U) : U = pure 0 := by
  apply Ultrafilter.coe_injective
  rw [Ultrafilter.coe_pure]
  exact (Filter.NeBot.eq_pure_iff U.neBot).2 h

theorem left_zero (U V : Ultrafilter ℕ) (h : usum U V = pure 0) : U = pure 0 := by
  apply eq_pure_zero_of_mem
  have h0 : ({0} : Set ℕ) ∈ usum U V := by rw [h]; exact Ultrafilter.mem_pure.2 rfl
  rw [mem_usum] at h0
  filter_upwards [h0] with n hn
  obtain ⟨m, hm⟩ := hn.exists
  simp only [Set.mem_singleton_iff] at hm ⊢
  omega

theorem shift (U : Ultrafilter ℕ) (h : U ≠ pure 0) :
    U = usum (pure 1) (U.map (fun n => n - 1)) := by
  have hne : ({0} : Set ℕ)ᶜ ∈ U := by
    rw [Ultrafilter.compl_mem_iff_notMem]
    intro h0; exact h (eq_pure_zero_of_mem U h0)
  apply Ultrafilter.ext
  intro s
  rw [mem_usum]
  show s ∈ U ↔ {m | 1 + m ∈ s} ∈ U.map (fun n => n - 1)
  rw [Ultrafilter.mem_map]
  constructor
  · intro hs
    filter_upwards [hs, hne] with n h1 h2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at h2
    show 1 + (n - 1) ∈ s
    rwa [show 1 + (n - 1) = n by omega]
  · intro hs
    filter_upwards [hs, hne] with n h1 h2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at h2
    have : 1 + (n - 1) ∈ s := h1
    rwa [show 1 + (n - 1) = n by omega] at this

end OMA.W218

open OMA.S_mo_515072 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515072.main) := by
  rintro ⟨M₀, M₁, i0, i1, e, hn0, hn1, he⟩
  -- e maps pure 0 to 1
  have h1 : e (pure 0) = 1 := by
    have hl : ∀ x, e (pure 0) * x = x := by
      intro x
      obtain ⟨U, rfl⟩ := e.surjective x
      rw [← he]
      congr 1
      apply Ultrafilter.ext; intro s
      rw [OMA.W218.mem_usum]
      simp only [Ultrafilter.coe_pure, Filter.eventually_pure, zero_add]
      rfl
    simpa using hl 1
  have key : ∀ U V : Ultrafilter ℕ, e U * e V = 1 → U = pure 0 := by
    intro U V h
    apply OMA.W218.left_zero U V
    apply e.injective
    rw [he, h, h1]
  obtain ⟨a, ha⟩ := exists_ne (1 : M₀)
  obtain ⟨b, hb⟩ := exists_ne (1 : M₁)
  set x := e (pure 1) with hx
  -- component 1 of x is trivial
  have hx2 : x.2 = 1 := by
    set q := e.symm (a, 1)
    have hq : q ≠ pure 0 := by
      intro h; apply ha
      have : e q = (1 : M₀ × M₁) := by rw [h, h1]
      simpa [q] using congrArg Prod.fst this
    have hs := congrArg e (OMA.W218.shift q hq)
    rw [he] at hs
    set W := e (q.map (fun n => n - 1))
    have : (1 : M₁) = x.2 * W.2 := by
      have := congrArg Prod.snd hs
      simpa [q] using this
    have hk := key (e.symm (1, x.2)) (e.symm (1, W.2)) (by
      simp only [Equiv.apply_symm_apply]; ext <;> simp [← this])
    have := congrArg (fun z => (e z).2) hk
    simpa [h1] using this
  have hx1 : x.1 = 1 := by
    set q := e.symm (1, b)
    have hq : q ≠ pure 0 := by
      intro h; apply hb
      have : e q = (1 : M₀ × M₁) := by rw [h, h1]
      simpa [q] using congrArg Prod.snd this
    have hs := congrArg e (OMA.W218.shift q hq)
    rw [he] at hs
    set W := e (q.map (fun n => n - 1))
    have : (1 : M₀) = x.1 * W.1 := by
      have := congrArg Prod.fst hs
      simpa [q] using this
    have hk := key (e.symm (x.1, 1)) (e.symm (W.1, 1)) (by
      simp only [Equiv.apply_symm_apply]; ext <;> simp [← this])
    have := congrArg (fun z => (e z).1) hk
    simpa [h1] using this
  have : e (pure 1) = e (pure 0) := by
    rw [h1]; exact Prod.ext hx1 hx2
  have := Ultrafilter.pure_injective (e.injective this)
  omega
