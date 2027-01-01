import GeneralMatching.Blossom.Reveal

/-! 縮約・展開に使う閉路の列の構成と費用。 -/
namespace GM.Search.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def rise : Code ℝ Search.rise :=
  let x := arg.snd
  let a := x.fst.pair x.snd.snd.fst
  let b := x.snd.fst.pair x.snd.snd.snd.fst
  arg.flatMap (a.binary (b.binary (atom .nil) .cons) .cons)
def fall : Code ℝ Search.fall :=
  let x := arg.snd
  let a := x.snd.snd.snd.snd.pair x.snd.snd.snd.fst
  let b := x.snd.fst.pair x.snd.snd.fst
  arg.rev.flatMap (a.binary (b.binary (atom .nil) .cons) .cons)
def around : Code ℝ (fun x : Road × Road × ℕ × ℕ => Search.around x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (arg.fst.seq rise).append ((arg.snd.fst.seq fall).append (arg.snd.snd.binary (atom .nil) .cons))

def back : Code ℝ (fun x : ℕ × Ports => Search.back x.1 x.2) :=
  let a := arg.snd.snd
  let v := arg.snd.fst
  (backward arg.snd (arg.fst.pair (atom .nil))
    (a.fst.pair ((v.fst.pair a.snd).binary v.snd .cons))).snd.rev

def direct : Code ℝ Search.direct :=
  ((arg.len.binary (nat 2) .divI).binary (nat 2) .mulI).binary arg.len .eqI

def cut : Code ℝ (fun x : ℕ × ℕ × Ports => GM.splitAt x.2.1 (GM.turn x.1 x.2.2)) :=
  (arg.snd.fst.pair ((arg.fst.pair arg.snd.snd).seq GM.Ring.P.turn)).seq GM.Ring.P.split

def side : Code ℝ (fun x : ℕ × ℕ × Ports => Search.side x.1 x.2.1 x.2.2) :=
  let q := arg.snd.snd
  let p := arg.snd.fst
  cut.extend (branch (p.seq direct) (p.pair (q.unary .tail))
    (((arg.fst.fst.pair q).seq back).pair (p.unary .tail)))

theorem rise_time (p : Road) : rise.time p ≤ 240*p.length+20 := by
  unfold rise
  apply le_trans (flatMap_le _ _ _ 90 2 ?_)
  · scalar_time; omega
  · intro a _; exact ⟨by scalar_time; omega,le_rfl⟩

theorem fall_time (p : Road) : fall.time p ≤ 280*p.length+30 := by
  have := rev_le (W:=ℝ) arg p
  unfold fall
  apply le_trans (flatMap_le _ _ _ 110 2 ?_)
  · scalar_time; simp only [arg,time_atom,Op.steps,List.length_reverse] at *; omega
  · intro a _; exact ⟨by scalar_time; omega,le_rfl⟩

theorem around_time (p q : Road) (j e : ℕ) : around.time (p,q,j,e) ≤ 400*(p.length+q.length)+140 := by
  have := rise_time p
  have := fall_time q
  unfold around
  apply le_trans (append_le _ _ _)
  have k := append_le (W:=ℝ) (arg.snd.fst.seq fall) (arg.snd.snd.binary (atom .nil) .cons) (p,q,j,e)
  rw [(path_length p).1]
  simp only [binary,snd,fst,arg,time_pair,time_seq,time_atom,Op.steps,(path_length q).2] at k ⊢
  omega

theorem back_time (j : ℕ) (l : Ports) : back.time (j,l) ≤ 100*l.length+40 := by
  unfold back
  apply le_trans (rev_le _ _)
  rw [snd,time_seq,time_atom]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (backward_le _ _ _ _ 45 ?_) _) _) _) _)
  · have ht := back_length j l
    rw [Search.back,List.length_reverse] at ht
    scalar_time
    unfold flipPort at ht
    rw [ht]; omega
  · intros; scalar_time; omega

theorem direct_time (l : Ports) : direct.time l ≤ 30*l.length+60 := by
  have := len_le (W:=ℝ) arg l
  unfold direct
  scalar_time
  simp only [nat_time,arg,time_atom,Op.steps] at *
  omega

theorem cut_time (i j : ℕ) (l : Ports) : cut.time (i,j,l) ≤ 200*l.length+80 := by
  have := GM.Ring.P.turn_time i l
  have := GM.Ring.P.split_time j (GM.turn i l)
  have := turn_length i l
  unfold cut; scalar_time; omega

theorem side_time (i j : ℕ) (l : Ports) : side.time (i,j,l) ≤ 320*l.length+250 := by
  have ht := cut_time i j l
  have hd := direct_time (GM.splitAt j (GM.turn i l)).1
  have hb := back_time i (GM.splitAt j (GM.turn i l)).2
  have h := (splitAt_length j (GM.turn i l)).trans (turn_length i l)
  unfold side
  scalar_time
  split <;> omega

end
end GM.Search.P

