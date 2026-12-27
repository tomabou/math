import GeneralMatching.Priority.Groups

/-! 縮約と分割に伴う予約の変更。子の数だけ反復する。 -/
namespace GM.Priority.P
open WM WM.Machine WM.Machine.Code Search Owner
noncomputable section

abbrev Switch := (ℕ × Sheet × ℕ) × Queue ℕ × ℕ
abbrev ListIn := (ℕ × Sheet × ℕ) × List ℕ

def node (c : Bool) : Code ℝ (fun x : Switch =>
    Priority.node c x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let a := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd)).seq low
  let m := branch (atom (.flag c)) a (atom .none)
  let p := (arg.fst.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair m))).seq put
  branch (arg.snd.snd.binary arg.fst.snd.snd .eqI) arg.snd.fst p

def reset (c : Bool) : Code ℝ (fun x : (ℕ × Sheet × ℕ) × Queue ℕ × List ℕ =>
    Priority.reset c x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  scan arg.snd.snd arg.snd.fst ((arg.fst.fst.pair arg.snd).seq (node c))

def wire (c : Bool) : Code ℝ (fun x : ListIn =>
    Priority.wire c x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let a := (arg.fst.pair ((arg.fst.seq row).pair arg.snd)).seq (reset c)
  (arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.pair a))).seq save

def verts : Code ℝ GM.verts := arg.map arg.snd.fst

def keys : Code ℝ (fun x : ℕ × Tags × Ports => Priority.keys x.1 x.2.1 x.2.2) :=
  (arg.snd.snd.seq verts).map
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq Owner.P.sizeAt).snd

def adjust (c : Bool) : Code ℝ (fun x : (ℕ × Tags × ℕ) × Sheet × Ports =>
    Priority.adjust c x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let v := (arg.fst.seq Owner.P.sizeAt).snd
  let m := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd)).seq keys
  ((arg.fst.fst.pair (arg.snd.fst.pair v)).pair m).seq (wire c)

theorem node_time (c : Bool) (n : ℕ) (b : Sheet) (v : ℕ) (s : Queue ℕ) (u : ℕ) :
    (node c).time ((n,b,v),s,u) ≤ 419*n+190 := by
  have := low_time n b u
  have := put_time n u s (if c then Priority.low n b u else none)
  unfold node; scalar_time
  split
  · omega
  cases c <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem reset_time (c : Bool) (n : ℕ) (b : Sheet) (v : ℕ) (s : Queue ℕ) (l : List ℕ) :
    (reset c).time ((n,b,v),s,l) ≤ (419*n+225)*l.length+25 := by
  unfold reset
  apply le_trans (scan_le _ _ _ _ (419*n+210) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro i _ w; have := node_time c n b v w i; scalar_time; omega

theorem wire_time (c : Bool) (n : ℕ) (b : Sheet) (v : ℕ) (l : List ℕ) :
    (wire c).time ((n,b,v),l) ≤ (419*n+225)*l.length+382*n+235 := by
  have := row_time n b v
  have := reset_time c n b v (Priority.row n b v) l
  have := save_time n b v (Priority.reset c n b v (Priority.row n b v) l)
  unfold wire; scalar_time; omega

theorem verts_time (l : Ports) : verts.time l ≤ 50*l.length+10 := by
  unfold verts; apply le_trans (map_le _ _ _ 5 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

theorem keys_time (n : ℕ) (q : Tags) (l : Ports) :
    keys.time (n,q,l) ≤ (151*n+185)*l.length+25 := by
  unfold keys
  apply le_trans (map_le _ _ _ (151*n+85) ?_)
  · have := verts_time l; scalar_time; rw [verts_length]; simp only [Nat.add_mul]; omega
  · intro i _; have := Owner.P.sizeAt_time n q i; scalar_time; omega

theorem adjust_time (c : Bool) (n : ℕ) (q : Tags) (z : ℕ) (b : Sheet) (l : Ports) :
    (adjust c).time ((n,q,z),b,l) ≤ (570*n+410)*l.length+533*n+380 := by
  have := Owner.P.sizeAt_time n q z
  have := keys_time n q l
  have := wire_time c n b (sizeAt n q z).2 (Priority.keys n q l)
  have len : (Priority.keys n q l).length = l.length := by simp [Priority.keys]
  unfold adjust; scalar_time
  simp only [len,Nat.add_mul,Nat.mul_assoc] at *; omega

end
end GM.Priority.P

