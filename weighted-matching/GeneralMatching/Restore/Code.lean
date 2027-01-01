import GeneralMatching.Restore.WalkCode

/-! 最後の完全マッチングの復元。順序の選別から結果の構築までを一度の走査で計上する。 -/
namespace GM.Restore.P
open WM WM.Machine WM.Machine.Code Search Owner
noncomputable section

def branches : Code ℝ (fun l : Listing => l.filter GM.fork) :=
  arg.filter (arg.snd.seq GM.P.fork)

def materialize : Code ℝ (fun x : (ℕ × Files) × Listing × List ℕ =>
    Restore.materialize x.1.1 x.1.2 x.2.1 x.2.2) :=
  let n := arg.fst.fst
  let b := arg.fst.snd
  let l := arg.snd.fst
  let m := arg.snd.snd
  let q := (n.pair l).seq Owner.P.tags
  let t := (n.pair (l.pair q)).seq Owner.P.install
  let h := ((n.pair (b.pair t)).pair ((atom .empty).pair m)).seq touch
  let box := t.pair (h.pair m)
  (((n.pair (b.pair q)).pair (box.pair (l.seq branches))).seq walk).snd.snd

theorem branches_time (l : Listing) : branches.time l ≤ 80*l.length+15 := by
  unfold branches
  apply le_trans (filter_le _ _ _ 15 ?_)
  · scalar_time; omega
  · intro i _; have := GM.P.fork_time i; scalar_time; omega

theorem materialize_time (n : ℕ) (b : Files) (l : Listing) (M : List ℕ) :
    materialize.time ((n,b),l,M) ≤ 8000*square n*(l.length+cells l+M.length+1) := by
  have := branches_time l
  have := Owner.P.tags_time n l
  have := Owner.P.install_time n l (tags n l)
  have := touch_time n b (install n l (tags n l)) .empty M
  have := walk_time n b (tags n l)
    (install n l (tags n l),Restore.touch n b (install n l (tags n l)) .empty M,M)
    (l.filter GM.fork)
  have a : cells (l.filter GM.fork) ≤ cells l :=
    (List.Sublist.map (fun a : Named => a.2.length) (List.filter_sublist ..)).sum_le_sum (fun _ _ => Nat.zero_le _)
  have := Nat.mul_le_mul_left (square n) a
  have := Nat.mul_le_mul_left (square n) (List.length_filter_le GM.fork l)
  have := Nat.mul_le_mul_right l.length (square_le n)
  have := Nat.mul_le_mul_right (cells l) (square_le n)
  have := square_le n
  unfold materialize; scalar_time
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem cost {F : Tree} {G : Network} {K : Cycles} {l : Listing} {y : ℕ → ℝ}
    {M : List ℕ} {n : ℕ} {b : Files} (h : Sound F G K y)
    (m : Search.Matching (board F G y) M 0) (sm : Peel.Short n F.I)
    (x : Ordered F K l) :
    materialize.time ((n,b),l,M) ≤ 32000*square n*2^n := by
  have len := x.list.bound sm
  have cells_le := x.count h.toDesign
  have ed := (ready h m).pairs.card
  have := Finset.card_le_card F.roots
  have := x.length
  have pos : 0 < 2^n := by positivity
  apply (materialize_time ..).trans
  rw [show 32000*square n*2^n = 8000*square n*(4*2^n) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

end
end GM.Restore.P

