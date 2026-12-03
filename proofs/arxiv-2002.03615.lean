import OMAStatements.S_arxiv_2002_03615

open OMA.S_arxiv_2002_03615 Dynamics in
lemma oma_unfold_polynomialEntropyBelow_iff {X : Type*} [MetricSpace X] (f : X → X) (a : ℝ) :
    OMA.S_arxiv_2002_03615.polynomialEntropyBelow f a ↔ (
    ∃ b : ℝ, 0 ≤ b ∧ b < a ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → ∃ S : Finset X,
        IsDynCoverOf f Set.univ {(x, y) | dist x y < ε} n (S : Set X) ∧
        (S.card : ℝ) ≤ C * (n : ℝ) ^ b) :=
  Iff.rfl

theorem OMA.S_arxiv_2002_03615.iterate_zero_apply {X : Type*} (f : X → X) (x : X) :
    (f^[0]) x = x := by
  simp

theorem OMA.S_arxiv_2002_03615.iterate_one_apply {X : Type*} (f : X → X) (x : X) :
    (f^[1]) x = f x := by
  simp

theorem card_le_of_injective_finset {α β : Type*} (A : Finset α) (B : Finset β)
    (g : α → β) (hg : ∀ x ∈ A, g x ∈ B)
    (hinj : Set.InjOn g (A : Set α)) : A.card ≤ B.card := by
  let F : A → B := fun x => ⟨g x, hg x x.property⟩
  have hF : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    apply hinj x.property y.property
    exact congrArg Subtype.val hxy
  simpa using Fintype.card_le_of_injective F hF

theorem card_le_of_isCover_of_unique {α : Type*} (A S : Finset α) (U : SetRel α α)
    (hcov : SetRel.IsCover U (A : Set α) (S : Set α))
    (huniq : ∀ a ∈ A, ∀ b ∈ A, ∀ s : α, (a, s) ∈ U → (b, s) ∈ U → a = b) :
    A.card ≤ S.card := by
  classical
  choose g hg using fun a : A => hcov a.property
  have hF : Function.Injective (fun a : A => (⟨g a, (hg a).1⟩ : S)) := by
    intro a b hab
    apply Subtype.ext
    apply huniq a.1 a.property b.1 b.property (g a)
    · exact (hg a).2
    · have hgab : g a = g b := congrArg Subtype.val hab
      rw [hgab]
      exact (hg b).2
  simpa using Fintype.card_le_of_injective (fun a : A => (⟨g a, (hg a).1⟩ : S)) hF

theorem growth_witness {C b : ℝ} (hC : 0 < C) (hb : b < 1) : ∃ n : ℕ, 0 < n ∧ C * (n : ℝ)^b < n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ (1 / (1-b)))
  have hd : 0 < 1-b := by linarith
  have hx := Real.rpow_pos_of_pos hC (1 / (1-b))
  have hn' := hx.trans hn
  refine ⟨n, by exact_mod_cast hn', ?_⟩
  have h := Real.rpow_lt_rpow hx.le hn hd
  rw [← Real.rpow_mul hC.le, one_div_mul_cancel (ne_of_gt hd), Real.rpow_one] at h
  have hh := mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hn' b)
  rwa [← Real.rpow_add hn', sub_add_cancel, Real.rpow_one] at hh

theorem exists_center_of_isDynCoverOf {X : Type*} (f : X → X) (F : Set X)
    (U : SetRel X X) (n : ℕ) (S : Set X)
    (h : Dynamics.IsDynCoverOf f F U n S) {x : X} (hx : x ∈ F) :
    ∃ y ∈ S, ∀ k < n, ((f^[k]) x, (f^[k]) y) ∈ U := by
  rcases h hx with ⟨y, hy, hxy⟩
  refine ⟨y, hy, ?_⟩
  exact (Dynamics.mem_dynEntourage.mp hxy)

theorem main_of_pred_lemma_7_3.{u} (h_pred_lemma_7_3 : ∀ {X : Type u} [MetricSpace X] (f : X ≃ₜ X) (e : ℝ) (n : ℕ) (S : Finset X) (x : X), Dynamics.IsDynCoverOf f Set.univ {(a,b) | dist a b < e/2} n (S : Set X) → (∀ j : ℕ, 0 < j → j ≤ n → e < dist x (f^[j] x)) → n ≤ S.card) : ∀ {X : Type u} [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X), OMA.S_arxiv_2002_03615.polynomialEntropyBelow f 1 → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ x : X, ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ dist x (f^[j] x) ≤ ε := by
  intro X _ _ f hp e he
  obtain ⟨b, _, hb, hcov⟩ := hp
  obtain ⟨C, hC, hS⟩ := hcov (e/2) (by linarith)
  obtain ⟨n, hn, hlt⟩ := growth_witness hC hb
  obtain ⟨S, hcov, hc⟩ := hS n hn
  refine ⟨n, hn, fun x => ?_⟩
  by_contra! bad
  have hle := h_pred_lemma_7_3 f e n S x hcov bad
  have hr : (n : ℝ) ≤ S.card := by exact_mod_cast hle
  linarith

theorem pred_lemma_7_3 {X : Type*} [MetricSpace X] (f : X ≃ₜ X) (e : ℝ) (n : ℕ) (S : Finset X) (x : X)
    (hc : Dynamics.IsDynCoverOf f Set.univ {(a,b) | dist a b < e/2} n (S : Set X))
    (hn : ∀ j : ℕ, 0 < j → j ≤ n → e < dist x (f^[j] x)) : n ≤ S.card := by
  classical
  obtain ⟨z,hz⟩ := f.surjective.iterate n x
  let a (i : Fin n) := f^[i.val+1] z
  have h (i : Fin n) : ∃ s ∈ S, ∀ k < n, dist (f^[k] (a i)) (f^[k] s) < e/2 :=
    exists_center_of_isDynCoverOf _ _ _ _ _ hc (Set.mem_univ (a i))
  choose g hg hd using h
  have sep (i j : Fin n) (hij : i < j) (heq : g i = g j) : False := by
    let k := n - (i.val+1)
    have hk : k < n := by dsimp [k]; omega
    have h1 := hd i k hk
    have h2 := hd j k hk
    rw [heq] at h1
    have h3 := dist_triangle (f^[k] (a i)) (f^[k] (g j)) (f^[k] (a j))
    rw [dist_comm (f^[k] (g j))] at h3
    have h4 : dist (f^[k] (a i)) (f^[k] (a j)) < e := by linarith
    have hi : k + (i.val+1) = n := by dsimp [k]; omega
    have hj : k + (j.val+1) = (j.val-i.val) + n := by dsimp [k]; omega
    dsimp [a] at h4
    have h4' : dist ((f^[k + (i.val+1)]) z) ((f^[k + (j.val+1)]) z) < e := by
      simpa [Function.iterate_add_apply, add_assoc] using h4
    rw [hi, hj] at h4'
    have heq : (f^[j.val-i.val+n]) z = (f^[j.val-i.val]) x := by
      rw [Function.iterate_add_apply, hz]
    rw [heq] at h4'
    rw [hz] at h4'
    exact (not_lt_of_ge (hn (j.val-i.val) (by omega) (by omega)).le) h4'
  have hinj : Function.Injective (fun i : Fin n => (⟨g i,hg i⟩ : S)) := by
    intro i j hh
    have hh' : g i = g j := congrArg Subtype.val hh
    rcases lt_trichotomy i j with h|h|h
    · exact (sep i j h hh').elim
    · exact h
    · exact (sep j i h hh'.symm).elim
  simpa using Fintype.card_le_of_injective _ hinj

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03615.main := by
  apply main_of_pred_lemma_7_3
  intro X inst f e n S x hc hn
  exact pred_lemma_7_3 f e n S x hc hn
