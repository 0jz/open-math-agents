import OMAStatements.S_arxiv_2611_18946

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n recurrence i
  have cumulative : (∑ k ∈ Finset.range n, flow i (start + k + 1)) =
      charge i start - charge i (start + n) := by
    calc
      (∑ k ∈ Finset.range n, flow i (start + k + 1)) =
          ∑ k ∈ Finset.range n, (charge i (start + k) - charge i (start + k + 1)) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [recurrence i k (Finset.mem_range.mp hk), sub_sub_cancel]
      _ = charge i start - charge i (start + n) := by
        simpa only [Nat.add_zero, ← Nat.add_assoc] using
          (Finset.sum_range_sub' (fun k => charge i (start + k)) n)
  refine ⟨cumulative, ?_⟩
  intro terminal
  rw [cumulative, terminal, sub_self]
