import OMAStatements.S_mo_374940
import Mathlib

theorem OMA.openAdd374940 (m : ℕ) : IsOpenMap (fun x : ℕ∞ => x + (m : ℕ∞)) := by
  apply IsOpenMap.of_nhds_le
  intro a
  rcases eq_or_ne a ⊤ with rfl | ha
  · intro s hs
    rw [Filter.mem_map] at hs
    obtain ⟨b, hb, hbs⟩ := (nhds_top_basis.mem_iff).mp hs
    have hbm : b + (m : ℕ∞) < ⊤ := ENat.add_lt_top.mpr ⟨hb, ENat.coe_lt_top m⟩
    rw [top_add]
    apply Filter.mem_of_superset (Ioi_mem_nhds hbm)
    intro y hy
    have hy' : b + (m : ℕ∞) < y := hy
    have hmy : (m : ℕ∞) ≤ y := le_trans le_add_self hy'.le
    have hlt : b < y - (m : ℕ∞) := lt_tsub_iff_right.mpr hy'
    have hmem : y - (m : ℕ∞) ∈ (fun x : ℕ∞ => x + (m : ℕ∞)) ⁻¹' s := hbs hlt
    have hmem' : y - (m : ℕ∞) + (m : ℕ∞) ∈ s := hmem
    rwa [tsub_add_cancel_of_le hmy] at hmem'
  · have h1 : a + (m : ℕ∞) ≠ ⊤ := by
      intro h
      have h2 : a + (m : ℕ∞) < ⊤ := ENat.add_lt_top.mpr ⟨ha.lt_top, ENat.coe_lt_top m⟩
      exact absurd h h2.ne
    rw [ENat.nhds_eq_pure h1, ← Filter.map_pure]
    exact Filter.map_mono (pure_le_nhds a)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374940.main) := by
  intro h
  have h1 := @h ℕ _ _ _ (fun _ => ℕ∞) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (@fun i j _ x => x + ((j - i : ℕ) : ℕ∞))
    (by intro i; funext x; simp)
    (by
      intro i j k hij hjk
      funext x
      have e : k - i = (k - j) + (j - i) := by omega
      simp only [Function.comp_apply]
      rw [e, Nat.cast_add, add_assoc])
    (by intro i j hij; exact continuous_id.add continuous_const)
    (by intro i j hij; exact OMA.openAdd374940 _)
    (fun _ => (CategoryTheory.Functor.const _).obj (AddCommGrpCat.of PUnit))
    (by intro i j hij U; rfl)
    ⊤ 0
  have hmem := h1.mem_nhds (x := (⊤ : ℕ∞))
    ⟨⟨fun _ => ⊤, by intro i j hij; simp⟩, Set.mem_univ _, rfl⟩
  obtain ⟨n, hn⟩ := (ENat.tendsto_natCast_nhds_top.eventually hmem).exists
  obtain ⟨x, -, hx⟩ := hn
  have hx' : x.val 0 = (n : ℕ∞) := hx
  have h2 : x.val (n + 1) + ((n + 1 - 0 : ℕ) : ℕ∞) = x.val 0 := x.2 0 (n + 1) (Nat.zero_le _)
  have h3 : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
    calc ((n + 1 : ℕ) : ℕ∞) ≤ x.val (n + 1) + ((n + 1 - 0 : ℕ) : ℕ∞) := le_add_self
      _ = x.val 0 := h2
      _ = n := hx'
  have h4 : n + 1 ≤ n := by exact_mod_cast h3
  omega
