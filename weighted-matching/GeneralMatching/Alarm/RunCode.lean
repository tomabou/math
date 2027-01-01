import GeneralMatching.Alarm.InspectCode

/-! 一回の再登録の実行費用。訪問した根と走査した辺の数で評価する。 -/
namespace GM.Alarm.P
open WM WM.Machine WM.Machine.Code Search Owner GM.Priority
noncomputable section

abbrev Run := Engine × Pool × ℕ

def register : Code ℝ (fun x : Engine × Pool × ℕ × Check =>
    Alarm.register x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let e := arg.snd.snd.fst
  let p := arg.snd.fst
  let x := arg.snd.snd.snd
  let v := x.snd.fst
  let u := x.snd.snd
  let w := x.fst.pair e
  let pair := (arg.fst.fst.fst.pair (p.pair (e.pair x.fst))).seq lock
  let one := (arg.fst.pair (p.pair (u.pair w))).seq bid
  let two := (arg.fst.pair (p.pair (v.pair w))).seq bid
  branch v.snd.snd (branch u.snd.snd pair one) (branch u.snd.snd two p)

def insertEdge : Code ℝ (fun x : Run => Alarm.insertEdge x.1 x.2.1 x.2.2) :=
  let x := (arg.fst.pair arg.snd.snd).seq inspect
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair x))).seq register

def process : Code ℝ (fun x : Engine × Pool × List ℕ => Alarm.process x.1 x.2.1 x.2.2) :=
  scan arg.snd.snd arg.snd.fst ((arg.fst.fst.pair arg.snd).seq insertEdge)

def loadRoots : Code ℝ (fun x : Engine × Pool × List ℕ => Alarm.loadRoots x.1 x.2.1 x.2.2) :=
  let p := arg.snd.fst
  let d := arg.fst.fst.fst.pair
    (arg.fst.snd.fst.snd.pair (arg.fst.snd.snd.fst.pair p.fst))
  let m := (d.pair (p.snd.snd.pair arg.snd.snd)).seq refresh
  p.fst.pair (p.snd.fst.pair m)

def refill : Code ℝ (fun x : Engine × Pool × List ℕ × List ℕ =>
    Alarm.refill x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let p := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq loadRoots
  (arg.fst.pair (p.pair arg.snd.snd.snd)).seq process

theorem register_time (env : Engine) (p : Pool) (e : ℕ) (x : Check) :
    register.time (env,p,e,x) ≤ 3050*square env.1.1 := by
  have := lock_time env.1.1 p e x.1
  have := bid_time env p x.2.1 (x.1,e)
  have := bid_time env p x.2.2 (x.1,e)
  have := square_le env.1.1
  unfold register; scalar_time; split <;> split <;> omega

theorem insertEdge_time (env : Engine) (p : Pool) (e : ℕ) :
    insertEdge.time (env,p,e) ≤ 4820*square env.1.1 := by
  have := inspect_time env e
  have := register_time env p e (Alarm.inspect env e)
  have := square_pos env.1.1
  unfold insertEdge; scalar_time; omega

theorem process_time (env : Engine) (p : Pool) (l : List ℕ) :
    process.time (env,p,l) ≤ 4850*square env.1.1*l.length+20 := by
  unfold process
  apply le_trans (scan_le _ _ _ _ (4820*square env.1.1+20) ?_)
  · have := Nat.mul_le_mul_right l.length (square_pos env.1.1)
    scalar_time; simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at *; omega
  · intro i _ w; have := insertEdge_time env w i; scalar_time; omega

theorem loadRoots_time (env : Engine) (p : Pool) (r : List ℕ) :
    loadRoots.time (env,p,r) ≤ (872*env.1.1+590)*r.length+100 := by
  have := refresh_time env.1.1 env.2.1.2 env.2.2.1 p.1 p.2.2 r
  unfold loadRoots; scalar_time; omega

theorem refill_time (env : Engine) (p : Pool) (r l : List ℕ) :
    refill.time (env,p,r,l) ≤ 4850*square env.1.1*(r.length+l.length)+175 := by
  have := loadRoots_time env p r
  have := process_time env (Alarm.loadRoots env p r) l
  have := Nat.mul_le_mul_right r.length (square_le env.1.1)
  unfold refill; scalar_time
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at *
  omega

end
end GM.Alarm.P

