import OMAStatements.S_mo_137246
import Mathlib

open OMA.S_mo_137246

private def L_rev (d : Dart 3) : Dart 3 :=
  match d.1.val, d.2.val with
  | 0, 0 => (1, 0)
  | 0, 1 => (1, 3)
  | 0, 2 => (2, 0)
  | 0, 3 => (2, 3)
  | 1, 0 => (0, 0)
  | 1, 1 => (2, 2)
  | 1, 2 => (2, 1)
  | 1, 3 => (0, 1)
  | 2, 0 => (0, 2)
  | 2, 1 => (1, 2)
  | 2, 2 => (1, 1)
  | 2, 3 => (0, 3)
  | _, _ => (0, 0)

private def L_bound (F : Fin 5) : List (Dart 3) :=
  match F.val with
  | 0 => [(0, 0), (1, 1), (2, 3)]
  | 1 => [(0, 1), (1, 0)]
  | 2 => [(0, 2), (2, 1), (1, 3)]
  | 3 => [(0, 3), (2, 0)]
  | 4 => [(1, 2), (2, 2)]
  | _ => []

private def L_graph : PlaneCircuit 3 where
  reverse := L_rev
  boundary := L_bound
  circuit := [(0, 0), (1, 2), (2, 3), (0, 1), (1, 1), (2, 0)]

private def K_rev (d : Dart 9) : Dart 9 :=
  match d.1.val, d.2.val with
  | 0, 0 => (3, 0)
  | 0, 1 => (4, 3)
  | 0, 2 => (7, 0)
  | 0, 3 => (6, 3)
  | 1, 0 => (4, 0)
  | 1, 1 => (3, 3)
  | 1, 2 => (6, 0)
  | 1, 3 => (8, 3)
  | 2, 0 => (5, 0)
  | 2, 1 => (5, 3)
  | 2, 2 => (8, 0)
  | 2, 3 => (7, 3)
  | 3, 0 => (0, 0)
  | 3, 1 => (6, 2)
  | 3, 2 => (6, 1)
  | 3, 3 => (1, 1)
  | 4, 0 => (1, 0)
  | 4, 1 => (8, 2)
  | 4, 2 => (7, 1)
  | 4, 3 => (0, 1)
  | 5, 0 => (2, 0)
  | 5, 1 => (7, 2)
  | 5, 2 => (8, 1)
  | 5, 3 => (2, 1)
  | 6, 0 => (1, 2)
  | 6, 1 => (3, 2)
  | 6, 2 => (3, 1)
  | 6, 3 => (0, 3)
  | 7, 0 => (0, 2)
  | 7, 1 => (4, 2)
  | 7, 2 => (5, 1)
  | 7, 3 => (2, 3)
  | 8, 0 => (2, 2)
  | 8, 1 => (5, 2)
  | 8, 2 => (4, 1)
  | 8, 3 => (1, 3)
  | _, _ => (0, 0)

private def K_bound (F : Fin 11) : List (Dart 9) :=
  match F.val with
  | 0 => [(0, 0), (3, 1), (6, 3)]
  | 1 => [(0, 1), (4, 0), (1, 1), (3, 0)]
  | 2 => [(0, 2), (7, 1), (4, 3)]
  | 3 => [(0, 3), (6, 0), (1, 3), (8, 0), (2, 3), (7, 0)]
  | 4 => [(1, 0), (4, 1), (8, 3)]
  | 5 => [(1, 2), (6, 1), (3, 3)]
  | 6 => [(2, 0), (5, 1), (7, 3)]
  | 7 => [(2, 1), (5, 0)]
  | 8 => [(2, 2), (8, 1), (5, 3)]
  | 9 => [(3, 2), (6, 2)]
  | 10 => [(4, 2), (7, 2), (5, 2), (8, 2)]
  | _ => []

private def K_graph : PlaneCircuit 9 where
  reverse := K_rev
  boundary := K_bound
  circuit := [(0, 0), (3, 2), (6, 3), (0, 1), (4, 1), (8, 0), (2, 0), (5, 2), (8, 3), (1, 1), (3, 1), (6, 0), (1, 0), (4, 2), (7, 3), (2, 1), (5, 1), (7, 0)]

private def coverMap : DartMap 9 3 where
  vertex x := ⟨x.val / 3, by omega⟩
  port d := d.2

private def dartIdx {v : ℕ} (d : Dart v) : ℕ := 4 * d.1.val + d.2.val

private lemma dartIdx_inj {v : ℕ} : Function.Injective (@dartIdx v) := by
  intro a b h
  simp only [dartIdx] at h
  have ha := a.2.isLt
  have hb := b.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(decide (x ∈ xs)) && nodupNat xs

private lemma nodup_of_nodupNat : ∀ l : List ℕ, nodupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_nodupNat xs h.2⟩

private lemma listsAllDarts_of_nat {v : ℕ} (w : List (Dart v))
    (hn : nodupNat (w.map dartIdx) = true) (hl : w.length = 4 * v) :
    PlaneCircuit.listsAllDarts w := by
  have hnodup : w.Nodup := (nodup_of_nodupNat _ hn).of_map dartIdx
  refine ⟨hnodup, Finset.eq_univ_of_card _ ?_⟩
  rw [List.toFinset_card_of_nodup hnodup, hl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

private lemma L_euler : L_graph.IsPlaneEuler := by
  refine ⟨by decide, ?_,
    listsAllDarts_of_nat _ rfl rfl,
    listsAllDarts_of_nat _ rfl rfl,
    rfl, ?_⟩
  · intro F
    unfold PlaneCircuit.follows
    revert F; decide
  · unfold PlaneCircuit.edgeOnFace
    decide

private lemma K_euler : K_graph.IsPlaneEuler := by
  refine ⟨by decide, ?_,
    listsAllDarts_of_nat _ rfl rfl,
    listsAllDarts_of_nat _ rfl rfl,
    rfl, ?_⟩
  · intro F
    unfold PlaneCircuit.follows
    revert F; decide
  · unfold PlaneCircuit.edgeOnFace
    decide

private lemma cover_hom : coverMap.IsHom K_graph L_graph := by
  unfold DartMap.IsHom
  decide

private lemma cover_surj : Function.Surjective coverMap.vertex := by
  intro y
  refine ⟨⟨3 * y.val, by omega⟩, ?_⟩
  apply Fin.ext
  change (3 * y.val) / 3 = y.val
  omega

private lemma cover_repeats : coverMap.repeatsCircuit K_graph L_graph 3 := rfl

private lemma faceL_eq : L_graph.faceVertices 1 = ({0, 1} : Finset (Fin 3)) := by
  ext x
  fin_cases x <;> decide

private lemma faceK_eq : K_graph.faceVertices 1 = ({0, 1, 3, 4} : Finset (Fin 9)) := by
  ext x
  fin_cases x <;> decide

private lemma faceL_card : (L_graph.faceVertices 1).card = 2 := by
  rw [faceL_eq]; decide

private lemma faceK_card : (K_graph.faceVertices 1).card = 2 * 2 := by
  rw [faceK_eq]; decide

private lemma face_image : (K_graph.faceVertices 1).image coverMap.vertex = L_graph.faceVertices 1 := by
  rw [faceK_eq, faceL_eq]; decide

private def K_fvertsNat (F : Fin 11) : List ℕ :=
  ((K_bound F).map (fun d => d.1.val))

private def checkPairLt4 : Bool :=
  (List.finRange 11).all fun A =>
    (List.finRange 11).all fun B =>
      (A == B) || (((K_fvertsNat A).filter (fun v => decide (v ∈ K_fvertsNat B))).length < 4)

private lemma checkPairLt4_true : checkPairLt4 = true := rfl

private lemma no_four_common : ¬ fourCommonVertices K_graph := by
  rintro ⟨F, H, hne, hcard⟩
  have h1 := checkPairLt4_true
  simp only [checkPairLt4, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  have hlt : ((K_fvertsNat F).filter (fun v => decide (v ∈ K_fvertsNat H))).length < 4 := by
    rcases h1 F (List.mem_finRange F) H (List.mem_finRange H) with heq | hlt
    · exact absurd heq hne
    · exact hlt
  have hsub : (K_graph.faceVertices F ∩ K_graph.faceVertices H).image Fin.val ⊆
      ((K_fvertsNat F).filter (fun v => decide (v ∈ K_fvertsNat H))).toFinset := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_inter, PlaneCircuit.faceVertices, List.mem_toFinset,
      List.mem_map] at hx
    rcases hx with ⟨v, ⟨⟨d1, hd1, rfl⟩, ⟨d2, hd2, hv2⟩⟩, rfl⟩
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, K_fvertsNat, List.mem_map]
    exact ⟨⟨d1, hd1, rfl⟩, ⟨d2, hd2, congrArg Fin.val hv2⟩⟩
  have hcard_eq : ((K_graph.faceVertices F ∩ K_graph.faceVertices H).image Fin.val).card =
      (K_graph.faceVertices F ∩ K_graph.faceVertices H).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have hle : (K_graph.faceVertices F ∩ K_graph.faceVertices H).card ≤
      ((K_fvertsNat F).filter (fun v => decide (v ∈ K_fvertsNat H))).length :=
    le_trans (hcard_eq.symm.le.trans (Finset.card_le_card hsub)) (List.toFinset_card_le _)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137246.main) := by
  intro hmain
  exact no_four_common (hmain K_graph L_graph K_euler L_euler 3 rfl coverMap
    cover_hom cover_surj cover_repeats 2 2 1 1 faceL_card faceK_card face_image (by decide))
