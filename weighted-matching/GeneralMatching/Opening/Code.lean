import GeneralMatching.Opening.DraftCode

/-! 所属表の分割、経路の選択、更新する根の列と走査する根の列の出力。 -/
namespace GM.Opening.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit Walk
noncomputable section

abbrev Block := (ℕ × State × ℕ) × Ports × Atlas

def detach : Code ℝ (fun x : (ℕ × State × ℕ) × Ports =>
    Opening.detach x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let B := arg.fst.snd.fst.fst.snd
  let m := arg.fst.fst.pair (B.fst.snd.pair arg.fst.snd.snd)
  (m.pair (B.fst.fst.pair arg.snd)).seq (Owner.P.switch false)

def assemble : Code ℝ (fun x : Block × ℕ × Cards =>
    Opening.assemble x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let n := arg.fst.fst.fst
  let X := arg.fst.fst.snd.fst
  let z := arg.fst.fst.snd.snd
  let p := arg.fst.snd.fst
  let t := arg.fst.snd.snd
  let h := arg.snd.snd
  let c := X.fst.snd.snd.snd
  let q := X.fst.snd.fst.snd
  let c' := (n.pair (c.pair z)).seq Walk.P.eraseRing
  let B := (t.pair q).pair (h.pair c')
  let b := ((n.pair (q.pair z)).pair (X.snd.fst.snd.fst.pair p)).seq (Priority.P.adjust false)
  let l := p.seq Priority.P.verts
  let changed := z.binary (arg.snd.fst.binary l .cons) .cons
  let chosen := ((atom (.flag true)).pair (n.pair (h.pair l))).seq Walk.P.chooseRoots
  (B.pair (b.pair X.snd.snd)).pair (changed.pair (c.pair chosen))

def repaint : Code ℝ (fun x : Block × Draft =>
    Opening.repaint x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2 x.2) :=
  let X := arg.fst.fst.snd.fst
  let q := arg.fst.fst.fst.pair (X.fst.fst.pair (X.fst.snd.snd.fst.pair arg.fst.fst.snd.snd))
  (arg.fst.pair (arg.snd.fst.pair ((q.pair arg.snd).seq table))).seq assemble

def applyPlan : Code ℝ (fun x : PlanIn =>
    Opening.applyPlan x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let n := arg.fst.fst.fst.fst
  (((n.pair arg.fst.snd).pair arg.snd).pair draft).seq repaint

def reveal : Code ℝ Opening.reveal :=
  let n := arg.fst.fst.fst
  let X := arg.snd.fst
  let z := arg.snd.snd
  let p := (n.pair (X.fst.snd.snd.snd.pair z)).seq Visit.P.ringAt
  let t := ((n.pair arg.snd).pair p).seq detach
  (arg.pair (p.pair t)).seq applyPlan

theorem detach_time (n : ℕ) (X : State) (z : ℕ) (p : Ports) :
    detach.time ((n,X,z),p) ≤ (533*n+375)*p.length+151*n+200 := by
  have := Owner.P.switch_time false n X.1.2.1.2 z X.1.2.1.1 p
  unfold detach; scalar_time; omega

theorem assemble_time (n : ℕ) (X : State) (z : ℕ) (p : Ports) (t : Atlas) (i : ℕ) (h : Cards) :
    assemble.time (((n,X,z),p,t),i,h) ≤ (740*n+730)*p.length+764*n+920 := by
  have := Walk.P.eraseRing_time n X.1.2.2.2 z
  have := Priority.P.adjust_time false n X.1.2.1.2 z X.2.1.2.1 p
  have := Priority.P.verts_time p
  have := Walk.P.chooseRoots_time true n h (verts p)
  unfold assemble; scalar_time
  simp only [verts_length,Nat.add_mul,Nat.mul_assoc] at *; omega

theorem repaint_time (n : ℕ) (X : State) (z : ℕ) (p : Ports) (t : Atlas) (w : Draft) :
    repaint.time (((n,X,z),p,t),w) ≤
      (740*n+730)*p.length+(533*n+795)*w.2.2.length+1377*n+2000 := by
  have := table_time n X.1.1 X.1.2.2.1 z w
  have := assemble_time n X z p t w.1 (Opening.table n X.1.1 X.1.2.2.1 z w.1 w.2.1 w.2.2)
  unfold repaint; scalar_time; omega

theorem applyPlan_time (E : Context) (X : State) (z : ℕ) (p : Ports) (t : Atlas) :
    applyPlan.time ((E,X,z),p,t) ≤ 2200*square E.1.1*p.length+10000*square E.1.1 := by
  have := draft_time E X z p t
  have := Nat.mul_le_mul_left (533*E.1.1+795) (draft_length E X z p t)
  have := repaint_time E.1.1 X z p t (Opening.draft E X z p t)
  have := Nat.mul_le_mul_right p.length (square_le E.1.1)
  have := square_le E.1.1
  unfold applyPlan; scalar_time
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.one_mul] at *; omega

theorem reveal_time (E : Context) (X : State) (z : ℕ) :
    reveal.time (E,X,z) ≤ 12000*square E.1.1*((Visit.ringAt E.1.1 X.1.2.2.2 z).length+1) := by
  let p := Visit.ringAt E.1.1 X.1.2.2.2 z
  have := Trie.P.bucket_time E.1.1 X.1.2.2.2 z
  have := detach_time E.1.1 X z p
  have := applyPlan_time E X z p (Opening.detach E.1.1 X z p)
  have := Nat.mul_le_mul_right p.length (square_le E.1.1)
  have := square_le E.1.1
  unfold reveal; scalar_time
  simp only [p,Visit.P.ringAt,Visit.ringAt,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,
    Nat.mul_one,Nat.one_mul] at *
  omega

end
end GM.Opening.P

