import OMAStatements.S_mo_137246

namespace OMA.Cover137246

open OMA.S_mo_137246 OMA.S_mo_137246.PlaneCircuit

-- The three-sheeted square-antiprism counterexample is due to priit2000.
def baseReversals : Array (Dart 8) :=
  #[(1, 0), (4, 0), (7, 0), (3, 0),
    (0, 0), (2, 0), (5, 0), (4, 1),
    (1, 1), (3, 3), (6, 0), (5, 1),
    (0, 3), (7, 3), (6, 1), (2, 1),
    (0, 1), (1, 3), (5, 3), (7, 1),
    (1, 2), (2, 3), (6, 3), (4, 2),
    (2, 2), (3, 2), (7, 2), (5, 2),
    (0, 2), (4, 3), (6, 2), (3, 1)]

def baseFaces : Array (List (Dart 8)) :=
  #[[(0, 0), (1, 1), (2, 1), (3, 0)],
    [(0, 1), (4, 1), (1, 0)],
    [(0, 2), (7, 1), (4, 0)],
    [(0, 3), (3, 1), (7, 0)],
    [(1, 2), (5, 1), (2, 0)],
    [(1, 3), (4, 2), (5, 0)],
    [(2, 2), (6, 1), (3, 3)],
    [(2, 3), (5, 2), (6, 0)],
    [(3, 2), (6, 2), (7, 3)],
    [(4, 3), (7, 2), (6, 3), (5, 3)]]

def base : PlaneCircuit 8 where
  reverse d := baseReversals[4 * d.1.val + d.2.val]!
  boundary F := baseFaces[F.val]!
  circuit :=
    [(0, 0), (1, 2), (5, 2), (6, 1), (3, 0), (0, 1), (4, 2), (5, 1),
     (2, 1), (3, 1), (7, 1), (4, 1), (1, 1), (2, 2), (6, 2), (7, 0)]

def coverReversals : Array (Dart 24) :=
  #[(4, 0), (13, 0), (21, 0), (9, 0),
    (3, 0), (12, 0), (22, 0), (10, 0),
    (5, 0), (14, 0), (23, 0), (11, 0),
    (1, 0), (6, 0), (15, 0), (12, 1),
    (0, 0), (7, 0), (17, 0), (14, 1),
    (2, 0), (8, 0), (16, 0), (13, 1),
    (3, 1), (9, 3), (18, 0), (15, 1),
    (4, 1), (10, 3), (19, 0), (16, 1),
    (5, 1), (11, 3), (20, 0), (17, 1),
    (0, 3), (21, 3), (18, 1), (6, 1),
    (1, 3), (22, 3), (19, 1), (7, 1),
    (2, 3), (23, 3), (20, 1), (8, 1),
    (1, 1), (3, 3), (15, 3), (21, 1),
    (0, 1), (5, 3), (16, 3), (22, 1),
    (2, 1), (4, 3), (17, 3), (23, 1),
    (3, 2), (6, 3), (18, 3), (12, 2),
    (5, 2), (7, 3), (19, 3), (13, 2),
    (4, 2), (8, 3), (20, 3), (14, 2),
    (6, 2), (9, 2), (21, 2), (15, 2),
    (7, 2), (10, 2), (22, 2), (16, 2),
    (8, 2), (11, 2), (23, 2), (17, 2),
    (0, 2), (12, 3), (18, 2), (9, 1),
    (1, 2), (13, 3), (19, 2), (10, 1),
    (2, 2), (14, 3), (20, 2), (11, 1)]

def coverFaces : Array (List (Dart 24)) :=
  #[[(0, 0), (4, 1), (7, 1), (10, 0), (1, 0), (3, 1), (6, 1), (9, 0)],
    [(0, 1), (13, 1), (5, 0), (2, 1), (14, 1), (4, 0)],
    [(0, 2), (21, 1), (12, 0), (1, 2), (22, 1), (13, 0)],
    [(0, 3), (9, 1), (21, 0)],
    [(1, 1), (12, 1), (3, 0)],
    [(1, 3), (10, 1), (22, 0)],
    [(2, 0), (5, 1), (8, 1), (11, 0)],
    [(2, 2), (23, 1), (14, 0)],
    [(2, 3), (11, 1), (23, 0)],
    [(3, 2), (15, 1), (6, 0)],
    [(3, 3), (12, 2), (15, 0)],
    [(4, 2), (17, 1), (8, 0), (5, 2), (16, 1), (7, 0)],
    [(4, 3), (14, 2), (17, 0)],
    [(5, 3), (13, 2), (16, 0)],
    [(6, 2), (18, 1), (9, 3)],
    [(6, 3), (15, 2), (18, 0)],
    [(7, 2), (19, 1), (10, 3)],
    [(7, 3), (16, 2), (19, 0)],
    [(8, 2), (20, 1), (11, 3)],
    [(8, 3), (17, 2), (20, 0)],
    [(9, 2), (18, 2), (21, 3)],
    [(10, 2), (19, 2), (22, 3)],
    [(11, 2), (20, 2), (23, 3)],
    [(12, 3), (21, 2), (18, 3), (15, 3)],
    [(13, 3), (22, 2), (19, 3), (16, 3)],
    [(14, 3), (23, 2), (20, 3), (17, 3)]]

def cover : PlaneCircuit 24 where
  reverse d := coverReversals[4 * d.1.val + d.2.val]!
  boundary F := coverFaces[F.val]!
  circuit :=
    [(0, 0), (4, 2), (17, 2), (20, 1), (11, 0), (2, 1), (14, 2), (17, 1),
     (8, 1), (11, 1), (23, 1), (14, 1), (4, 1), (7, 2), (19, 2), (22, 0),
     (1, 0), (3, 2), (15, 2), (18, 1), (9, 0), (0, 1), (13, 2), (16, 1),
     (7, 1), (10, 1), (22, 1), (13, 1), (5, 1), (8, 2), (20, 2), (23, 0),
     (2, 0), (5, 2), (16, 2), (19, 1), (10, 0), (1, 1), (12, 2), (15, 1),
     (6, 1), (9, 1), (21, 1), (12, 1), (3, 1), (6, 2), (18, 2), (21, 0)]

def projection : DartMap 24 8 where
  vertex v := ⟨v.val / 3, by omega⟩
  port d := d.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma basePlane : IsPlaneEuler base := by
  unfold IsPlaneEuler follows listsAllDarts edgeOnFace
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma coverPlane : IsPlaneEuler cover := by
  unfold IsPlaneEuler follows listsAllDarts edgeOnFace
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma fewCommonVertices : ¬ fourCommonVertices cover := by
  unfold fourCommonVertices
  decide +kernel

end OMA.Cover137246

open OMA.S_mo_137246 OMA.Cover137246

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137246.main) := by
  intro h
  apply fewCommonVertices
  apply h cover base coverPlane basePlane 3 rfl projection
    (by unfold DartMap.IsHom; decide +kernel)
    (by unfold Function.Surjective; decide +kernel)
    (by unfold DartMap.repeatsCircuit; decide +kernel) 2 4 0 0
  all_goals decide +kernel
