import OMAStatements.S_arxiv_1808_03373

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03373.main := by
  intro ι active source internal x xNext service arrivals turn hsrc hint harr hturn hupd
  have hquad :
      Finset.sum active (fun j => (xNext j) ^ 2) - Finset.sum active (fun j => (x j) ^ 2) =
        Finset.sum active (fun j => (xNext j - x j) ^ 2) +
          2 * Finset.sum active (fun j => x j * (xNext j - x j)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hquad]
  congr 1
  congr 1
  have hsub : Finset.sum active (fun j => x j * (xNext j - x j)) =
      Finset.sum active (fun j => x j * (-(service j))) +
      Finset.sum active (fun j => x j * Finset.sum active (fun i => turn i j * service i)) +
      Finset.sum active (fun j => x j * arrivals j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hupd j hj]
    ring
  rw [hsub]
  have hterm1 : Finset.sum active (fun j => x j * (-(service j))) =
      Finset.sum active (fun i => service i * (-(x i))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hterm2 :
      Finset.sum active (fun j => x j * Finset.sum active (fun i => turn i j * service i)) =
        Finset.sum active (fun i => service i * Finset.sum internal (fun j => x j * turn i j)) := by
    calc Finset.sum active (fun j => x j * Finset.sum active (fun i => turn i j * service i))
        = Finset.sum active (fun j => Finset.sum active (fun i => service i * (x j * turn i j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = Finset.sum active (fun i => Finset.sum active (fun j => service i * (x j * turn i j))) :=
          Finset.sum_comm
      _ = Finset.sum active (fun i => service i * Finset.sum active (fun j => x j * turn i j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
      _ = Finset.sum active (fun i => service i * Finset.sum internal (fun j => x j * turn i j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          symm
          refine Finset.sum_subset hint fun j hj hjnot => ?_
          rw [hturn i j hj hjnot, mul_zero]
  have hterm3 : Finset.sum active (fun j => x j * arrivals j) =
      Finset.sum source (fun j => x j * arrivals j) := by
    symm
    refine Finset.sum_subset hsrc fun j _ hjnot => ?_
    rw [harr j hjnot, mul_zero]
  rw [hterm1, hterm2, hterm3, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
