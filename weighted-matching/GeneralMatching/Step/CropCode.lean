import GeneralMatching.Step.Crop

/-! 一時的な表も含めた更新後半の走査回数。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

abbrev DataIn := (ℕ × ℕ) × Stage × Access × GM.Edges × GM.Edges × Answered

def crop : Code ℝ (fun x : DataIn × Movement =>
    GM.crop x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2) :=
  let n := arg.fst.fst.fst
  let u := arg.fst.snd.fst
  let s := arg.fst.snd.snd.fst
  let w := arg.fst.snd.snd.snd
  let a := w.snd.snd
  let q := arg.snd
  let y := q.snd.snd
  let new := (n.pair y)
  let l := (new.pair u.fst).seq pruneList
  let prices := (new.pair l).seq compact
  let p := (n.pair l).seq parents
  let r := n.pair (p.pair l)
  let roots := r.seq rootIds
  let outer := r.seq tops
  let h := (n.pair (s.fst.pair (u.fst.pair (y.pair a.fst.fst)))).seq gaps
  let flow := (n.pair (s.snd.fst.pair (a.fst.snd.pair (q.fst.pair
    (a.snd.pair w.snd.fst))))).seq incoming
  let own := (n.pair u.fst).seq owners
  let key := n.pair (s.snd.fst.pair (own.pair (h.pair a.fst.snd)))
  let edges := ((key.pair outer).pair w.fst).seq report
  let old := u.snd.snd.snd.snd.fst
  let param := n.pair ((arg.fst.fst.snd.seq toWeight).pair (s.pair (old.pair (q.fst.pair flow))))
  l.pair (prices.pair (roots.pair (edges.pair ((param.pair roots).seq proposals))))

def updateData : Code ℝ (fun x : DataIn =>
    GM.updateData x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :=
  let q := (arg.fst.fst.pair (arg.snd.snd.fst.fst.pair (arg.snd.fst.fst.pair
    arg.snd.snd.snd.snd.snd))).seq movement
  (arg.pair q).seq crop

theorem crop_time {n Q D : ℕ} {u : Stage} {w v : GM.Edges} {a : Answered}
    (s : Access) (q : Movement) (hn : a.2.1.1 = n)
    (lc : cells u.1 ≤ u.1.length) (lu : u.1.length ≤ Q) (lw : w.length ≤ Q)
    (lv : v.length ≤ Q) (ld : D ≤ Q) :
    crop.time (((n,D),u,s,w,v,a),q) ≤ 12000*(n+1)*Q+2200 := by
  let l := GM.pruneList n q.2.2 u.1
  let p := GM.parents n l
  let r := GM.rootIds n p l
  have t1 := pruneList_time n q.2.2 u.1
  have t2 := compact_time n q.2.2 l
  have t3 := parents_time n l
  have t4 := rootIds_time n p l
  have t5 := tops_time n p l
  have t6 := owners_time n u.1
  have t7 := gaps_time n s.1 u.1 q.2.2 a.1.1
  have t8 := incoming_time n s.2.1 a.1.2 q.1 a.2 hn v
  have t9 := report_time n s.2.1 (GM.owners n u.1)
    (GM.gaps n s.1 u.1 q.2.2 a.1.1) a.1.2 (GM.tops n p l) w
  have t10 := proposals_time n D s u.2.2.2.2.1 q.1 (GM.incoming n s.2.1 a.1.2 q.1 a.2 v) r
  have t11 := toWeight_time (W:=ℝ) D
  have ll : l.length ≤ Q := (List.length_filter_le ..).trans lu
  have cc : cells l ≤ Q :=
    ((List.Sublist.map (fun a : Named => a.2.length)
      (show l.Sublist u.1 from List.filter_sublist)).sum_le_sum (fun _ _ => Nat.zero_le _)).trans
      (lc.trans lu)
  have rr : r.length ≤ Q :=
    (List.length_filter_le ..).trans ((show (GM.numbered l).length = l.length by
      simp [GM.numbered]).trans_le ll)
  have := Nat.mul_le_mul_left n ll
  have := Nat.mul_le_mul_left n cc
  have := Nat.mul_le_mul_left n rr
  have := Nat.mul_le_mul_left n (lc.trans lu)
  have := Nat.mul_le_mul_left n lu
  have := Nat.mul_le_mul_left n lw
  have := Nat.mul_le_mul_left n lv
  unfold crop; scalar_time
  simp only [l,p,r,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem updateData_time {n Q D : ℕ} {u : Stage} {w v : GM.Edges} {a : Answered}
    (s : Access) (hn : a.2.1.1 = n)
    (lc : cells u.1 ≤ u.1.length) (lu : u.1.length ≤ Q) (lw : w.length ≤ Q)
    (lv : v.length ≤ Q) (ld : D ≤ Q) :
    updateData.time ((n,D),u,s,w,v,a) ≤ 28000*square n*Q+3400 := by
  have := crop_time s (GM.movement n s.1 u.1 a) hn lc lu lw lv ld
  have := (movement_time n s.1 u.1 a hn lc).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ lu) _)
  have := Nat.mul_le_mul_left 12000 (Nat.mul_le_mul_right Q (square_le n))
  unfold updateData; scalar_time
  simp only [Nat.mul_assoc] at *
  omega

end
end GM.P

