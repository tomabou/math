import GeneralMatching.Transport.LeafRun

/-! 葉消去用の操作。二つの次数表、供給表、答えの表を明示的に更新する。 -/
namespace GM.Leaves.P
open WM WM.Root WM.Near WM.Machine WM.Machine.Code
open WM.Flow (Changes)
noncomputable section

def swap : Code ℝ Leaves.swap :=
  arg.fst.pair (arg.snd.snd.fst.pair (arg.snd.fst.pair arg.snd.snd.snd))

def dummy : Code ℝ (fun p : Ends => Leaves.dummy p.1 p.2) :=
  (atom .zeroI).pair (arg.fst.pair (arg.snd.pair (atom .zero)))

def flips : Code ℝ (fun l : ListE => l.map Leaves.swap) := arg.map (arg.snd.seq swap)

def beginAt : Code ℝ (fun i : ℕ × Changes × ListE => Leaves.beginAt i.1 i.2.1 i.2.2) :=
  ((arg.fst.pair arg.snd.snd).seq Peel.P.load).pair
    ((arg.fst.pair (arg.snd.snd.seq flips)).seq Peel.P.load) |>.pair
  ((((arg.fst.seq Fast.P.n).pair ((atom .empty).pair arg.snd.fst)).seq Flow.P.applyAll).pair
    (atom .empty))

def move : Code ℝ (fun i : ℕ × Save.Gains × Ends × ℝ =>
    Leaves.move i.1 i.2.1 i.2.2.1.1 i.2.2.1.2 i.2.2.2) :=
  let a := arg.snd.snd.snd
  let u := arg.snd.snd.fst.fst.seq Direct.P.left
  let v := arg.snd.snd.fst.snd.seq Direct.P.right
  let g := (arg.fst.pair (arg.snd.fst.pair (u.pair ((atom .zero).binary a .minus)))).seq Save.P.addGain
  (arg.fst.pair (g.pair (v.pair a))).seq Save.P.addGain

def post : Code ℝ (fun i : (ℕ × ℕ) × Mem × Ends × ℝ =>
    Leaves.post i.1.1 i.1.2 i.2.1 i.2.2.1.1 i.2.2.1.2 i.2.2.2) :=
  let L := arg.fst.fst
  let s := arg.snd.fst
  let p := arg.snd.snd.fst
  let i := (p.fst.binary arg.fst.snd .mulI).binary p.snd .plusI
  let r := (L.pair (s.fst.fst.pair (p.seq dummy))).seq (Peel.P.edit false)
  let r' := (L.pair (s.fst.snd.pair ((p.snd.pair p.fst).seq dummy))).seq (Peel.P.edit false)
  let g := ((L.seq Fast.P.n).pair (s.snd.fst.pair arg.snd.snd)).seq move
  let bank := (((nat 2).binary L .mulI).pair
    (s.snd.snd.pair (i.pair arg.snd.snd.snd))).seq Trie.P.store
  (r.pair r').pair (g.pair bank)

abbrev StepIn := (ℕ × ℕ) × Mem

def left : Code ℝ (fun i : StepIn × Ends =>
    Leaves.post i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2
      (Gain.price (Chain.n i.1.1.1) i.1.2.2.1 (Direct.left i.2.1))) :=
  let x := ((arg.fst.fst.fst.seq Fast.P.n).pair
    (arg.fst.snd.snd.fst.pair (arg.snd.fst.seq Direct.P.left))).seq Gain.P.price
  (arg.fst.fst.pair (arg.fst.snd.pair (arg.snd.pair x))).seq post

def right : Code ℝ (fun i : StepIn × Ends =>
    Leaves.post i.1.1.1 i.1.1.2 i.1.2 i.2.2 i.2.1
      (0-Gain.price (Chain.n i.1.1.1) i.1.2.2.1 (Direct.right i.2.1))) :=
  let x := ((arg.fst.fst.fst.seq Fast.P.n).pair
    (arg.fst.snd.snd.fst.pair (arg.snd.fst.seq Direct.P.right))).seq Gain.P.price
  (arg.fst.fst.pair (arg.fst.snd.pair
    ((arg.snd.snd.pair arg.snd.fst).pair ((atom .zero).binary x .minus)))).seq post

def tick : Code ℝ (fun i : StepIn => Leaves.tick i.1.1 i.1.2 i.2) :=
  caseOpt (arg.snd.fst.fst.snd.seq Trie.P.summary)
    (caseOpt (arg.snd.fst.snd.snd.seq Trie.P.summary) arg.snd right) left

def solve : Code ℝ (fun i : Trans.Task => Leaves.solve i.1 i.2.1 i.2.2.1 i.2.2.2) :=
  (arg.snd.snd.snd.scan ((arg.fst.pair arg.snd.snd).seq beginAt)
    (((arg.fst.fst.pair arg.fst.snd.fst).pair arg.snd.fst).seq tick)).snd.snd

theorem flips_time (l : ListE) : flips.time l ≤ 100*l.length+10 := by
  unfold flips
  apply le_trans (map_le _ _ _ 50 ?_)
  · scalar_time; omega
  · intro i _
    unfold swap; scalar_time; omega

theorem init_time (L : ℕ) (d : Changes) (l : ListE) :
    beginAt.time (L,d,l) ≤ 100000*(L+1)*(d.length+l.length+1) := by
  have hn := Fast.P.n_time L
  have hg := Flow.P.applyAll_time (Chain.n L) .empty d
  have hl := Peel.P.load_time L l
  have hr := Peel.P.load_time L (l.map Leaves.swap)
  have hf := flips_time l
  rw [List.length_map] at hr
  unfold beginAt
  scalar_time
  unfold Chain.n at hg ⊢
  ring_nf at hg hl hr ⊢
  omega

theorem move_time (n : ℕ) (g : Save.Gains) (u v : ℕ) (a : ℝ) :
    move.time (n,g,(u,v),a) ≤ 1300*(n+1)+150 := by
  have hl := Save.P.addGain_time n g (Direct.left u) (0-a)
  have hr := Save.P.addGain_time n (Save.addGain n g (Direct.left u) (0-a)) (Direct.right v) a
  unfold move Direct.P.right Direct.P.left
  scalar_time
  simp only [nat_time]
  omega

theorem post_time (L q : ℕ) (s : Mem) (u v : ℕ) (a : ℝ) :
    post.time ((L,q),s,(u,v),a) ≤ 180000*(L+1) := by
  have hl := Peel.P.edit_time false L s.1.1 (Leaves.dummy u v)
  have hr := Peel.P.edit_time false L s.1.2 (Leaves.dummy v u)
  have hn := Fast.P.n_time L
  have hg := move_time (Chain.n L) s.2.1 u v a
  have ht := Trie.P.store_time (2*L) s.2.2 (u*q+v) a
  unfold post dummy
  scalar_time
  simp only [nat_time]
  unfold Chain.n at hg ⊢
  omega

theorem left_time (L q : ℕ) (s : Mem) (u v : ℕ) :
    left.time (((L,q),s),u,v) ≤ 220000*(L+1) := by
  have hn := Fast.P.n_time L
  have hg := Gain.P.price_time (Chain.n L) s.2.1 (Direct.left u)
  have ht := post_time L q s u v (Gain.price (Chain.n L) s.2.1 (Direct.left u))
  unfold left Direct.P.left
  scalar_time
  rw [nat_time]
  unfold Chain.n at hg ht ⊢
  omega

theorem right_time (L q : ℕ) (s : Mem) (u v : ℕ) :
    right.time (((L,q),s),u,v) ≤ 220000*(L+1) := by
  have hn := Fast.P.n_time L
  have hg := Gain.P.price_time (Chain.n L) s.2.1 (Direct.right u)
  have ht := post_time L q s v u (0-Gain.price (Chain.n L) s.2.1 (Direct.right u))
  unfold right Direct.P.right Direct.P.left
  scalar_time
  rw [nat_time]
  unfold Chain.n at hg ht ⊢
  omega

theorem tick_time (L q : ℕ) (s : Mem) : tick.time ((L,q),s) ≤ 221000*(L+1) := by
  have hl := Trie.P.summary_time (W:=ℝ) s.1.1.2
  have hr := Trie.P.summary_time (W:=ℝ) s.1.2.2
  unfold tick
  scalar_time
  cases ha : Trie.summary s.1.1.2 with
  | some p => obtain ⟨u,v⟩ := p; have := left_time L q s u v; simp only [Option.elim]; omega
  | none =>
    cases hb : Trie.summary s.1.2.2 with
    | some p => obtain ⟨u,v⟩ := p; have := right_time L q s u v; simp only [Option.elim]; omega
    | none => simp only [Option.elim]; omega

theorem solve_time (L q : ℕ) (d : Changes) (l : ListE) :
    solve.time (L,q,d,l) ≤ 330000*(L+1)*(d.length+l.length+1) := by
  have ht := init_time L d l
  unfold solve snd
  rw [time_seq,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right
      (scan_le _ _ _ _ (221000*(L+1)+40) ?_) _) _) _) _)
  · scalar_time
    ring_nf at ht ⊢
    omega
  · intro i _ s
    have := tick_time L q s
    scalar_time; omega

end
end GM.Leaves.P
