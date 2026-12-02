import OMAStatements.S_mo_319418

-- Proof against a statement another account has sent (pull request 131747); not merged yet.
-- An explicit set found by computer search, checked by decide.

open OMA.S_mo_319418

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_319418.main := by
  refine ⟨{(0, 0), (0, 1), (1, 1), (1, 3), (2, 0), (3, 5), (4, 2), (4, 3), (5, 2), (5, 4)},
    by decide, by decide, by decide, by decide⟩
