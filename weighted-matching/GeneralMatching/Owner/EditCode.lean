import GeneralMatching.Owner.Join

/-! 代表表の部分編集の実行費用。 -/
namespace GM.Owner.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def extend : Code ℝ (fun x : ℕ × Tags × ℕ × Ports =>
    Owner.extend x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair count))).seq Trie.P.store

def mark : Code ℝ (fun x : Mode × ℕ × ℕ => Owner.mark x.1 x.2.1 x.2.2) :=
  let z := arg.fst.snd
  let i := arg.snd.fst
  branch arg.fst.fst (branch (arg.snd.snd.binary z.snd .eqI)
    (z.fst.pair (atom .none)) (i.pair (z.snd.unary .some))) (i.pair (atom .none))

abbrev Write := (ℕ × Tags × Mode) × Atlas × Port

def alter : Code ℝ (fun x : Write =>
    Owner.alter x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let n := arg.fst.fst
  let i := arg.snd.snd.fst
  let a := (n.pair (arg.fst.snd.fst.pair i)).seq sizeAt
  let r := (arg.fst.snd.snd.pair (i.pair a.snd)).seq mark
  (n.pair (arg.snd.fst.pair (a.snd.pair r))).seq Trie.P.store

def edit : Code ℝ (fun x : (ℕ × Tags × Mode) × Atlas × Ports =>
    Owner.edit x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  scan arg.snd.snd arg.snd.fst ((arg.fst.fst.pair arg.snd).seq alter)

def switch (close : Bool) : Code ℝ (fun x : (ℕ × Tags × ℕ) × Atlas × Ports =>
    Owner.switch close x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let m := (atom (.flag close)).pair (arg.fst.snd.snd.pair (arg.fst.seq sizeAt).snd)
  ((arg.fst.fst.pair (arg.fst.snd.fst.pair m)).pair arg.snd).seq edit

theorem extend_time (n : ℕ) (q : Tags) (i : ℕ) (l : Ports) :
    extend.time (n,q,i,l) ≤ (151*n+250)*l.length+231*n+230 := by
  have := count_time n q (i,l)
  have := Trie.P.store_time n q i (Owner.count n q (i,l))
  unfold extend; scalar_time; dsimp only at *; omega

theorem mark_time (c : Mode) (i v : ℕ) : mark.time (c,i,v) ≤ 45 := by
  unfold mark; scalar_time; split_ifs <;> omega

theorem alter_time (n : ℕ) (q : Tags) (c : Mode) (t : Atlas) (x : Port) :
    alter.time ((n,q,c),t,x) ≤ 533*n+350 := by
  have := sizeAt_time n q x.1
  have := mark_time c x.1 (Owner.sizeAt n q x.1).2
  have := Trie.P.store_time n t (Owner.sizeAt n q x.1).2
    (Owner.mark c x.1 (Owner.sizeAt n q x.1).2)
  unfold alter; scalar_time; omega

theorem edit_time (n : ℕ) (q : Tags) (c : Mode) (t : Atlas) (l : Ports) :
    edit.time ((n,q,c),t,l) ≤ (533*n+375)*l.length+20 := by
  unfold edit
  apply le_trans (scan_le _ _ _ _ (533*n+365) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro x _ w; have := alter_time n q c w x; scalar_time; omega

theorem switch_time (b : Bool) (n : ℕ) (q : Tags) (i : ℕ) (t : Atlas) (l : Ports) :
    (switch b).time ((n,q,i),t,l) ≤ (533*n+375)*l.length+151*n+125 := by
  have := sizeAt_time n q i
  have := edit_time n q (Owner.mode b n q i) t l
  unfold switch; scalar_time; unfold Owner.mode at *; omega

end
end GM.Owner.P

