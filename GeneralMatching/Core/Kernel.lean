import GeneralMatching.Core.InitialCode
import GeneralMatching.Composition

/-! 番号の変換と反復の接続。探索側には縮約されたマッチングを渡す。 -/
namespace GM
open WM WM.Machine WM.Machine.Code Schedule
noncomputable section

abbrev EndIn := ℕ × ℕ × ℕ × GM.Edges × Stage

structure Cleanup where
  solve : EndIn → List ℕ
  code : Code ℝ solve
  fee : ℕ → ℕ
  growth : ∀ p : Near.Plan, Growth.Bound p.D p.degree fee
  spec : ∀ {J : Graph} {G : Network} {w : GM.Edges} {n Q : ℕ} {u : Stage} {k d a : ℕ},
    Limits J G w n Q → Tracks n G u k d a →
    Minimum G (solve (n,J.n,d,w,u)) ∧ code.time (n,J.n,d,w,u) ≤ (d+1)*fee n

namespace Cleanup

def height (H : ℕ) (i : Input) := depthFor H i.1 i.2.length
def init (H : ℕ) (i : Input) := startState (height H i) i.1 (renumber i.2)
def trial (p : Near.Plan) (H : ℕ) (x : Update Stage) :=
  let k := x.2.1.1
  attempt p (height H x.1) (dimension x.1.1 x.1.2.length) k (Phase.width x.1.1 k)
    x.1.1 x.2.1.2.2 (renumber x.1.2) x.2.2
def finish (c : Cleanup) (H : ℕ) (x : Input × Control Stage) :=
  let n := height H x.1
  fetch n x.1.2 (c.solve (n,x.1.1,x.2.2.1,renumber x.1.2,x.2.2.2))

namespace Proto

def height (H : ℕ) : Code ℝ (fun x => Cleanup.height H x) := by
  let a : Code ℝ (fun x : Input => (x.1,x.2.length)) := arg.fst.pair arg.snd.len
  let b := a.seq (GM.P.depthFor H)
  exact b
def size : Code ℝ (fun i : Input => dimension i.1 i.2.length) :=
  (arg.fst.pair arg.snd.len).seq GM.P.dimension
def init (H : ℕ) : Code ℝ (fun x => Cleanup.init H x) := by
  let a := ((height H).pair (arg.fst.pair (arg.snd.seq GM.P.renumber))).seq GM.P.startState
  exact a
def trial (p : Near.Plan) (H : ℕ) : Code ℝ (fun x => Cleanup.trial p H x) :=
  let k := (arg (Γ:=Update Stage) (W:=ℝ)).snd.fst.fst
  let b := (arg.fst.seq (height H)).pair ((arg.fst.seq size).pair
    (k.pair ((arg.fst.fst.pair k).seq GM.P.width)))
  (b.pair (arg.fst.fst.pair (arg.snd.fst.snd.snd.pair
    ((arg.fst.snd.seq GM.P.renumber).pair arg.snd.snd)))).seq (GM.P.attempt p)
def finish (c : Cleanup) (H : ℕ) : Code ℝ (fun x => Cleanup.finish c H x) :=
  let n := (arg (Γ:=Input × Control Stage) (W:=ℝ)).fst.seq (height H)
  let m := (n.pair (arg.fst.fst.pair (arg.snd.snd.fst.pair
    ((arg.fst.snd.seq GM.P.renumber).pair arg.snd.snd.snd)))).seq c.code
  (n.pair (arg.fst.snd.pair m)).seq GM.P.fetch

theorem prepare (H : ℕ) (i : Input) :
    (height H).time i ≤ 4*H+24000*dimension i.1 i.2.length+15*i.2.length+2500 ∧
    size.time i ≤ 15*i.2.length+600 := by
  have := len_le (W:=ℝ) (arg (Γ:=Input)).snd i
  have := GM.P.dimension_time i.1 i.2.length
  have := GM.P.depthFor_time H i.1 i.2.length
  simp only [snd,arg,time_seq,time_atom,WM.Machine.Op.steps] at *
  unfold height size; scalar_time; constructor <;> omega

end Proto

def kernel (c : Cleanup) (p : Near.Plan) (H : ℕ) : Kernel Stage Unit where
  init x s := (init H x,s)
  attempt x s := (trial p H x,s)
  finish x s := (c.finish H x,s)
  startCode := Cmd.pure (Proto.init H)
  updateCode := Cmd.pure (Proto.trial p H)
  endCode := Cmd.pure (Proto.finish c H)

def extra (n : ℕ) := 300000*(n+1)*2^n + 50000
def budget (c : Cleanup) (p : Near.Plan) (n : ℕ) := stepCost p n + c.fee n + extra n

theorem growth_budget (c : Cleanup) (p : Near.Plan) : Growth.Bound p.D p.degree (c.budget p) := by
  have t := ((((Growth.Bound.log p.D).plus 1).times 300000).mul (Chain.pow_bound p.Dpos)).plus 50000
  exact (((stepCost_bound p).add (c.growth p)).add t).cast (by unfold Near.Plan.degree; omega)

end Cleanup
end
end GM

