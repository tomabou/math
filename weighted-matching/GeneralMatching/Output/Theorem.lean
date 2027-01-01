import GeneralMatching.Output.Emit

/-! 異なる二つの始点が見つかった場合、森と双対解を保ったまま欠損を二つ減らす。 -/
namespace GM.Output
open Finset WM Search Owner Alarm Visit Walk
noncomputable section

variable {E : Walk.Context} {X : Walk.State} {M : Walk.World} {G : Network}
  {d i j e : ℕ} {z : Search.Result}

theorem both_length (h : Good E G d X M) (hit : Hit (board M.F G M.y) M.s i j z) :
    (both z).length ≤ 2^E.1.1 := by
  have bound := (card_le_card (union_subset hit.left.zone_sub hit.right.zone_sub)).trans
    (h.ready.sm.sub M.F.roots).card
  rw [hit.size h.scene.legal.toForest] at bound
  simp only [both,List.length_append,mids,List.length_map]
  omega

theorem P.emit_time (u : Resources E G) (h : Good E G d X M)
    (hit : Hit (board M.F G M.y) M.s i j z) (e : ℕ) :
    P.emit.time (E,X,e,z) ≤ 5000*square E.1.1*2^E.1.1 := by
  let n := E.1.1
  let w := replay n X.1.2.2.2 X.2.2.1
  have order : Ordered M.F M.K w := h.history.order
  have prep := Walk.P.replay_time n X.1.2.2.2 X.2.2.1
  have make := P.assemble_time n E.2.1 X.1.2.1.1 X.1.2.2.1 X.1.1 w e z
    (order.count h.scene.toDesign)
  have raw : X.2.2.1.length ≤ 2^n :=
    (Nat.le_add_right _ _).trans (h.history.size.trans_le u.room)
  have rows : w.length ≤ 2^n := order.length.trans_le h.ready.sm.card
  have a := Nat.mul_le_mul (square_le n) raw
  have b := Nat.mul_le_mul_left (square n) rows
  have c := Nat.mul_le_mul (square_le n) (both_length h hit)
  have pos : 1 ≤ square n * 2^n := Nat.mul_pos (square_pos n) (Nat.pow_pos (by decide))
  unfold P.emit; scalar_time
  simp only [n,w,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at prep make a b c pos ⊢
  omega

theorem emit_spec (u : Walk.Resources E G) (h : Walk.Good E G d X M)
    (edge : Search.Arc (Search.board M.F G M.y) i e j)
    (hit : Search.Hit (Search.board M.F G M.y) M.s i j z) (ne : z.1.1 ≠ z.2.1) :
    2 ≤ d ∧ Finish.Valid E.1.1 G (emit (E,X,e,z)) (d-2) ∧
      P.emit.time (E,X,e,z) ≤ 10000000*square E.1.1*2^E.1.1 := by
  have o := h.history.order
  have sm := h.ready.sm
  have roots := rootIds_ok o (parents_ok o h.scene.toDesign sm) sm
  obtain ⟨le,m⟩ := h.scene.legal.augment edge hit ne
    (untouched_ok h.ready h.scene u.file roots) (rotated_ok h.ready.card sm hit roots)
  have space := h.history.space
  rw [u.size] at space
  refine ⟨le,⟨M.F,M.K,M.y,h.scene.toSound,m,space,o,?_⟩,?_⟩
  · intro k hk
    exact ((amounts_ok h.ready.card o).table sm).price hk
  · exact (P.emit_time u h hit e).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide)))

end
end GM.Output
