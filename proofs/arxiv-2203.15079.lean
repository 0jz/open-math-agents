import OMAStatements.S_arxiv_2203_15079
import Mathlib

open OMA.S_arxiv_2203_15079

private def sums {V : Type} [DecidableEq V] (G : SimpleGraph V) : AddSubmonoid (V → ℤ) where
  carrier := {d | ∃ l : List (V × V), (∀ e ∈ l, G.Adj e.1 e.2) ∧ (l.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum = d}
  zero_mem' := ⟨[], by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl, rfl⟩ ⟨k, hk, rfl⟩
    exact ⟨l ++ k, fun e he => (List.mem_append.mp he).elim (hl e) (hk e), by simp⟩

private theorem pathmem {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : vertexDivisor u - vertexDivisor v ∈ sums G := by
  induction p with
  | nil => simpa using (sums G).zero_mem
  | @cons a b c h p ih =>
    have he : vertexDivisor a - vertexDivisor b ∈ sums G := ⟨[(a,b)], by simpa using h, by simp⟩
    simpa using (sums G).add_mem he ih

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := by
  intro V _ _ G hc D hd
  obtain ⟨r⟩ := hc.nonempty
  have hm (v : V) (n : ℤ) : n • (vertexDivisor v - vertexDivisor r) ∈ sums G := by
    cases n with
    | ofNat k => simpa using (sums G).nsmul_mem (pathmem (hc v r).some) k
    | negSucc k =>
      have h := (sums G).nsmul_mem (pathmem (hc r v).some) (k + 1)
      convert h using 1 <;> simp [Int.negSucc_eq, neg_smul] <;> ring
  have hh := (sums G).sum_mem (t := Finset.univ) (fun v _ => hm v (D v))
  rcases hh with ⟨edges, hedges, heq⟩
  refine ⟨edges, hedges, ?_⟩
  suffices eqn : (∑ v, D v • (vertexDivisor v - vertexDivisor r)) = D by
    exact heq.trans eqn
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hd, zero_smul, sub_zero]
  ext x
  simp [Finset.sum_apply, vertexDivisor, Pi.single_apply, eq_comm]
