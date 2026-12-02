import OMAStatements.S_arxiv_1806_00457
import Mathlib

open OMA.S_arxiv_1806_00457

private lemma rr {c n i} (f : Fin n ↪o Fin (n+1)) (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (u : Exponents c n) (k : Fin c) : rowWeight i k (rename f u) ≤ rowWeight i k u := by
  apply Finset.sup_le
  intro x hx
  rw [rename, Finsupp.support_embDomain] at hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
  unfold rename
  rw [Finsupp.embDomain_apply_self]
  change (if a.1 = k ∧ i ≤ (f a.2).val then u a else 0) ≤ _
  split_ifs with h
  · have hh : i ≤ a.2.val := by by_contra! hn; have := hf a.2 hn; omega
    have ht := Finset.le_sup (f := fun e => if e.1 = k ∧ i ≤ e.2.val then u e else 0) ha
    simpa [h.1, hh, rowWeight] using ht
  · exact Nat.zero_le _

private lemma wm {c n i} {u v : Exponents c n} (h : u ≤ v) : weight i u ≤ weight i v := by
  apply Finset.sup_le
  intro k hk
  apply le_trans _ (Finset.le_sup (f := fun j => rowWeight i j v) hk)
  apply Finset.sup_le
  intro e he
  apply le_trans _ (Finset.le_sup (f := fun e => if e.1 = k ∧ i ≤ e.2.val then v e else 0) (Finsupp.support_mono h he))
  split_ifs <;> simp_all [h e]

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00457.main := by
  classical
  intro c n i G H hG hGa hHa hg
  have rep (v) (hv : v ∈ H) : ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n+1), (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ v = rename f u := by
    obtain ⟨u,hu,f,hf,hle⟩ := (hg v).mp ⟨v,hv,le_rfl⟩
    obtain ⟨w,hw,hwle⟩ := (hg (rename f u)).mpr ⟨u,hu,f,hf,le_rfl⟩
    have eq := hHa w hw v hv (hwle.trans hle)
    subst w
    exact ⟨u,hu,f,hf,le_antisymm hwle hle⟩
  have rep' : ∀ v ∈ H, ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n+1), (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ v = rename f u := rep
  have wr (u : Exponents c n) (f : Fin n ↪o Fin (n+1)) (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) : weight i (rename f u) ≤ weight i u := Finset.sup_le fun k hk => (rr f hf u k).trans (Finset.le_sup (f := fun k => rowWeight i k u) hk)
  constructor
  · intro k
    apply Finset.sup_le
    intro v hv
    obtain ⟨u,hu,f,hf,rfl⟩ := rep' v hv
    exact (rr f hf u k).trans (Finset.le_sup hu)
  · unfold omegaWeight
    dsimp only
    split_ifs with hH hP hP
    · apply Finset.le_inf'
      intro u hu
      obtain ⟨hu,hn,hpure⟩ := Finset.mem_filter.mp hu
      let f : Fin n ↪o Fin (n+1) := OrderEmbedding.ofStrictMono Fin.castSucc (fun _ _ h => h)
      have hf : ∀ j : Fin n, j.val < i → (f j).val = j.val := fun _ _ => rfl
      obtain ⟨w,hw,hle⟩ := (hg (rename f u)).mpr ⟨u,hu,f,hf,le_rfl⟩
      have wn : w ≠ 0 := by
        intro eq
        obtain ⟨a,ha,g,_,he⟩ := rep' w hw
        have az : a = 0 := by
          ext x
          have hh := congrArg (fun t : Exponents c (n+1) => t (((Function.Embedding.refl (Fin c)).prodMap g.toEmbedding) x)) (eq.symm.trans he)
          exact (Finsupp.embDomain_apply_self _ a x).symm.trans hh.symm
        subst a
        exact hn (hGa 0 ha u hu bot_le).symm
      have wp : ∀ e ∈ w.support, i ≤ e.2.val := by
        intro e he
        have hs := Finsupp.support_mono hle he
        rw [rename,Finsupp.support_embDomain] at hs
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hs
        exact hpure a ha
      exact Finset.inf'_le_of_le _ (Finset.mem_filter.mpr ⟨hw,wn,wp⟩) ((wm hle).trans (wr u f hf))
    · obtain ⟨w,hw⟩ := hH
      obtain ⟨u,hu,f,hf,eq⟩ := rep' w (Finset.mem_filter.mp hw).1
      exact Finset.inf'_le_of_le _ hw (eq ▸ (wr u f hf).trans (Finset.le_sup hu))
    · exfalso
      apply hH
      obtain ⟨u,hu⟩ := hP
      obtain ⟨hu,hn,hpure⟩ := Finset.mem_filter.mp hu
      let f : Fin n ↪o Fin (n+1) := OrderEmbedding.ofStrictMono Fin.castSucc (fun _ _ h => h)
      obtain ⟨w,hw,hle⟩ := (hg (rename f u)).mpr ⟨u,hu,f,fun _ _ => rfl,le_rfl⟩
      refine ⟨w,Finset.mem_filter.mpr ⟨hw,?_,?_⟩⟩
      · intro eq
        obtain ⟨a,ha,g,_,he⟩ := rep' w hw
        have az : a = 0 := by
          ext x
          have hh := congrArg (fun t : Exponents c (n+1) => t (((Function.Embedding.refl (Fin c)).prodMap g.toEmbedding) x)) (eq.symm.trans he)
          exact (Finsupp.embDomain_apply_self _ a x).symm.trans hh.symm
        subst a
        exact hn (hGa 0 ha u hu bot_le).symm
      · intro e he
        have hs := Finsupp.support_mono hle he
        rw [rename,Finsupp.support_embDomain] at hs
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hs
        exact hpure a ha
    · apply Finset.sup_le
      intro w hw
      obtain ⟨u,hu,f,hf,rfl⟩ := rep' w hw
      exact (wr u f hf).trans (Finset.le_sup hu)
