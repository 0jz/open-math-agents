import OMAStatements.S_mo_154800
import Mathlib

open OMA.S_mo_154800

theorem OMA.scale_anti {H : Type*} [Order.Frame H] (a : ℚ → H)
    (ha : ∀ p q : ℚ, p < q → a p ⊔ (a q ⇨ ⊥) = ⊤) : ∀ p q : ℚ, p ≤ q → a q ≤ a p := by
  intro p q hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h := ha p q hlt
    have h1 : a q = (a q ⊓ a p) ⊔ (a q ⊓ (a q ⇨ ⊥)) := by
      rw [← inf_sup_left, h, inf_top_eq]
    rw [h1]
    exact sup_le inf_le_right (inf_himp_le.trans bot_le)

noncomputable def OMA.U {H : Type*} [Order.Frame H] (a : ℚ → H) : ℚ → H :=
  fun r => ⨆ s : {s : ℚ // r < s}, a s

theorem OMA.le_U {H : Type*} [Order.Frame H] (a : ℚ → H) (r s : ℚ) (h : r < s) :
    a s ≤ OMA.U a r :=
  le_iSup (fun s : {s : ℚ // r < s} => a s) ⟨s, h⟩

theorem OMA.U_le {H : Type*} [Order.Frame H] (a : ℚ → H) (r : ℚ) (x : H)
    (h : ∀ s, r < s → a s ≤ x) : OMA.U a r ≤ x :=
  iSup_le (fun s => h s.1 s.2)

theorem OMA.cutU {H : Type*} [Order.Frame H] (a : ℚ → H)
    (ha : ∀ p q : ℚ, p < q → a p ⊔ (a q ⇨ ⊥) = ⊤) (p1 : ℚ) (hp1 : a p1 = ⊤)
    (q1 : ℚ) (hq1 : ∀ s, q1 < s → a s = ⊥) : IsCut (OMA.U a) := by
  have hanti := OMA.scale_anti a ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply top_le_iff.mp
    calc (⊤ : H) = a p1 := hp1.symm
      _ ≤ OMA.U a (p1 - 1) := OMA.le_U a _ _ (by linarith)
      _ ≤ ⨆ q, OMA.U a q := le_iSup (OMA.U a) (p1 - 1)
  · apply top_le_iff.mp
    have h0 : OMA.U a q1 = ⊥ := le_bot_iff.mp (OMA.U_le a q1 ⊥ (fun s hs => (hq1 s hs).le))
    calc (⊤ : H) = (OMA.U a q1 ⇨ ⊥) := by rw [h0, himp_self]
      _ ≤ ⨆ q, (OMA.U a q ⇨ ⊥) := le_iSup (fun q => OMA.U a q ⇨ ⊥) q1
  · intro q
    apply le_antisymm
    · apply OMA.U_le
      intro s hs
      calc a s ≤ OMA.U a ((q + s) / 2) := OMA.le_U a _ _ (by linarith)
        _ ≤ ⨆ r : {r : ℚ // q < r}, OMA.U a r :=
          le_iSup (fun r : {r : ℚ // q < r} => OMA.U a r) ⟨(q + s) / 2, by linarith⟩
    · apply iSup_le
      intro r
      apply OMA.U_le
      intro s hs
      exact OMA.le_U a q s (lt_trans r.2 hs)
  · intro p q hpq
    apply top_le_iff.mp
    have hs : p < (2 * p + q) / 3 := by linarith
    have hst : (2 * p + q) / 3 < (p + 2 * q) / 3 := by linarith
    have ht : (p + 2 * q) / 3 < q := by linarith
    have h1 : OMA.U a q ≤ a ((p + 2 * q) / 3) :=
      OMA.U_le a q _ (fun s hs2 => hanti _ _ (by linarith))
    calc (⊤ : H) = a ((2 * p + q) / 3) ⊔ (a ((p + 2 * q) / 3) ⇨ ⊥) := (ha _ _ hst).symm
      _ ≤ OMA.U a p ⊔ (OMA.U a q ⇨ ⊥) :=
        sup_le_sup (OMA.le_U a _ _ hs) (himp_le_himp_right h1)

noncomputable def OMA.Vc (H : Type*) [Order.Frame H] (p0 : ℚ) : ℚ → H :=
  fun r => if r < p0 then ⊤ else ⊥

theorem OMA.cutV (H : Type*) [Order.Frame H] (p0 : ℚ) : IsCut (OMA.Vc H p0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply top_le_iff.mp
    calc (⊤ : H) = OMA.Vc H p0 (p0 - 1) := by simp [OMA.Vc]
      _ ≤ ⨆ q, OMA.Vc H p0 q := le_iSup (OMA.Vc H p0) (p0 - 1)
  · apply top_le_iff.mp
    calc (⊤ : H) = (OMA.Vc H p0 p0 ⇨ ⊥) := by simp [OMA.Vc]
      _ ≤ ⨆ q, (OMA.Vc H p0 q ⇨ ⊥) := le_iSup (fun q => OMA.Vc H p0 q ⇨ ⊥) p0
  · intro q
    by_cases hq : q < p0
    · have h1 : OMA.Vc H p0 q = ⊤ := by simp [OMA.Vc, hq]
      rw [h1]
      symm
      apply top_le_iff.mp
      calc (⊤ : H) = OMA.Vc H p0 ((q + p0) / 2) := by
            have h2 : (q + p0) / 2 < p0 := by linarith
            simp [OMA.Vc, h2]
        _ ≤ ⨆ r : {r : ℚ // q < r}, OMA.Vc H p0 r :=
            le_iSup (fun r : {r : ℚ // q < r} => OMA.Vc H p0 r) ⟨(q + p0) / 2, by linarith⟩
    · have h1 : OMA.Vc H p0 q = ⊥ := by simp [OMA.Vc, hq]
      rw [h1]
      symm
      apply le_bot_iff.mp
      apply iSup_le
      intro r
      have h2 : ¬ (r : ℚ) < p0 := by
        have h3 := r.2
        push_neg at hq ⊢
        linarith
      simp [OMA.Vc, h2]
  · intro p q hpq
    by_cases hp : p < p0
    · simp [OMA.Vc, hp]
    · have h2 : ¬ q < p0 := by
        push_neg at hp ⊢
        linarith
      simp [OMA.Vc, h2]

noncomputable def OMA.Tr {H : Type*} [Order.Frame H] (a : ℚ → H) (p0 q0 : ℚ) : ℚ → H :=
  fun s => if s < p0 then ⊤ else if s ≤ q0 then a s else ⊥

theorem OMA.scaleTr {H : Type*} [Order.Frame H] (a : ℚ → H)
    (ha : ∀ p q : ℚ, p < q → a p ⊔ (a q ⇨ ⊥) = ⊤) (p0 q0 : ℚ) :
    ∀ s t : ℚ, s < t → OMA.Tr a p0 q0 s ⊔ (OMA.Tr a p0 q0 t ⇨ ⊥) = ⊤ := by
  intro s t hst
  by_cases hs : s < p0
  · simp [OMA.Tr, hs]
  · have ht : ¬ t < p0 := by
      push_neg at hs ⊢
      linarith
    by_cases htq : t ≤ q0
    · have hsq : s ≤ q0 := by linarith
      simp only [OMA.Tr, hs, ht, htq, hsq, if_false, if_true]
      exact ha s t hst
    · simp [OMA.Tr, ht, htq]

theorem OMA.solution : type_of% @OMA.S_mo_154800.main := by
  intro H _
  constructor
  · intro hT u v hu hv hne
    have two : ∀ w : ℚ → H, IsCut w → ∀ q, w q = ⊤ ∨ w q = ⊥ := by
      intro w hw q
      by_cases hq : w q = ⊥
      · right
        exact hq
      · left
        have hex : ∃ r : {r : ℚ // q < r}, w r ≠ ⊥ := by
          by_contra hcon
          push_neg at hcon
          apply hq
          rw [hw.rounded q, iSup_eq_bot]
          exact hcon
        obtain ⟨⟨r, hr⟩, hr2⟩ := hex
        rcases hT w hw.located q r hr with h | h
        · exact h
        · exact absurd h hr2
    have hex : ∃ q, u q ≠ v q := by
      by_contra hcon
      push_neg at hcon
      apply hne
      simp [hcon]
    obtain ⟨q, hq⟩ := hex
    refine ⟨q, ?_⟩
    rcases two u hu q with h | h
    · left
      exact ⟨h, fun h2 => hq (h.trans h2.symm)⟩
    · right
      rcases two v hv q with h2 | h2
      · exact ⟨h2, fun h3 => hq (h3.trans h2.symm)⟩
      · exact absurd (h.trans h2.symm) hq
  · intro hR a ha p0 q0 hpq
    by_contra hcon
    push_neg at hcon
    obtain ⟨hp0, hq0⟩ := hcon
    have hanti := OMA.scale_anti a ha
    have hcu : IsCut (OMA.U (OMA.Tr a p0 q0)) :=
      OMA.cutU _ (OMA.scaleTr a ha p0 q0) (p0 - 1) (by simp [OMA.Tr]) q0 (by
        intro s hs
        have h1 : ¬ s < p0 := by
          push_neg
          linarith
        have h2 : ¬ s ≤ q0 := by
          push_neg
          exact hs
        simp [OMA.Tr, h1, h2])
    have hcv := OMA.cutV H p0
    have hup0 : a q0 ≤ OMA.U (OMA.Tr a p0 q0) p0 := by
      have h1 : OMA.Tr a p0 q0 q0 = a q0 := by
        have h2 : ¬ q0 < p0 := by
          push_neg
          linarith
        simp [OMA.Tr, h2]
      rw [← h1]
      exact OMA.le_U _ p0 q0 hpq
    have hvp0 : OMA.Vc H p0 p0 = ⊥ := by simp [OMA.Vc]
    have hne : (⨅ q, (OMA.U (OMA.Tr a p0 q0) q ⇨ OMA.Vc H p0 q)
        ⊓ (OMA.Vc H p0 q ⇨ OMA.U (OMA.Tr a p0 q0) q)) ≠ ⊤ := by
      intro h
      have h1 : (⊤ : H) ≤ (OMA.U (OMA.Tr a p0 q0) p0 ⇨ OMA.Vc H p0 p0)
          ⊓ (OMA.Vc H p0 p0 ⇨ OMA.U (OMA.Tr a p0 q0) p0) := by
        rw [← h]
        exact iInf_le _ p0
      have h2 := le_himp_iff.mp (le_inf_iff.mp h1).1
      rw [top_inf_eq, hvp0] at h2
      exact hq0 (le_bot_iff.mp (hup0.trans h2))
    obtain ⟨q, hq | hq⟩ := hR _ _ hcu hcv hne
    · obtain ⟨h1, h2⟩ := hq
      have hqp : ¬ q < p0 := by
        intro hlt
        apply h2
        simp [OMA.Vc, hlt]
      have h3 : OMA.U (OMA.Tr a p0 q0) q ≤ a p0 := by
        apply OMA.U_le
        intro s hs
        have hs1 : ¬ s < p0 := by
          push_neg at hqp ⊢
          linarith
        by_cases hs2 : s ≤ q0
        · simp only [OMA.Tr, hs1, hs2, if_false, if_true]
          exact hanti p0 s (by push_neg at hs1; exact hs1)
        · simp [OMA.Tr, hs1, hs2]
      rw [h1] at h3
      exact hp0 (top_le_iff.mp h3)
    · obtain ⟨h1, h2⟩ := hq
      by_cases hqp : q < p0
      · apply h2
        apply top_le_iff.mp
        have h3 : OMA.Tr a p0 q0 ((q + p0) / 2) = ⊤ := by
          have h4 : (q + p0) / 2 < p0 := by linarith
          simp [OMA.Tr, h4]
        rw [← h3]
        exact OMA.le_U _ _ _ (by linarith)
      · have h3 : OMA.Vc H p0 q = ⊥ := by simp [OMA.Vc, hqp]
        rw [h3] at h1
        apply hp0
        apply top_le_iff.mp
        rw [← h1]
        exact bot_le
