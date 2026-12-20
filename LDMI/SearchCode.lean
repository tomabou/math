import LDMI.TickCode
import LDMI.WidthCode

/-! One complete search, including the initial peels, the readout
iteration and the dual update or return. Quadratic loop bodies and
linear loop ranges give cubic work. -/
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V) [Fintype V]

abbrev Initial (V K W : Type) := V × Frame V × Site V × State V K W
abbrev Go (V K W : Type) := V × Frame V × Site V × Desk V K W

def peel : Prog m 2 9000
    (fun x : Initial V K W => v.sweep.peel x.1 x.2.1 x.2.2.1 0 x.2.2.2) := by
  let Γ := Initial V K W
  let z := arg m Γ
  let J := z.snd.snd.seq (top v)
  let e := arg m ((Γ × Finset V) × V)
  let q := e.fst.fst.snd.snd.snd.dual.q.get v e.snd
  let test := (e.snd.mem v e.fst.snd).and (q.eqW (nil m _))
  let i := test.select v (ctx m Γ (Finset V)).fst
  let r := e.fst.fst.snd.snd.snd
  let new := (r.pair (e.fst.fst.snd.fst.pair e.snd)).seq (expand v)
  exact (J.put (i.put (test.ite new r))).fit _ _

def prepare : Prog m 3 10000
    (fun x : Initial V K W => v.sweep.prepare x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let Γ := Initial V K W
  let e := arg m (Γ × State V K W × ℕ)
  let z := e.fst
  let step := (z.fst.pair (z.snd.fst.pair (z.snd.snd.fst.pair e.snd.fst))).seq (peel v)
  exact ((arg m Γ).snd.snd.snd.down step (Fintype.card V) v.card v.state).fit _ _

def start : Prog m 2 1550
    (fun x : Go V K W => v.sweep.start x.2.1 x.2.2.2.1 x.2.2.1 x.2.2.2.2) := by
  let Γ := Go V K W
  let z := (arg m Γ).snd
  let root := (z.snd.fst.pair (z.snd.snd.fst.pair z.fst)).seq (roots v)
  let mask := Prog.empty v Γ
  let ids := (Prog.last m Γ V).tab v
  let lt := fixedOrder v Γ
  exact (mkWood z.snd.snd.snd root mask mask ids ids ids root lt).fit _ _

def scanStep : Prog m 2 300100
    (fun x : GrowTest V K W => v.sweep.scanStep x.1 x.2.1 x.2.2.1 0 x.2.2.2) := by
  let Γ := GrowTest V K W
  let left := Prog.last m Γ (Scene V K W)
  let right := (ctx m Γ (Option (Finset V))).snd.snd.snd
  exact ((tick v).casesSum left right).fit _ _

def readout : Prog m 2 300300
    (fun x : GrowTest V K W => v.sweep.readout x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let Γ := GrowTest V K W
  let s := (arg m Γ).snd.snd.snd
  let left := no m (Γ × Scene V K W) (Finset V)
  let right := Prog.last m Γ (Option (Finset V))
  let ans := (tick v).casesSum left right
  exact (s.fst.pair (s.snd.snd.pair ans)).fit _ _

def search : Prog m 3 610000
    (fun x : Go V K W => v.sweep.search x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let Γ := Go V K W
  let z := arg m Γ
  let r := z.snd.snd.snd.fst
  let init := r.pair ((r.dual.seq (distances v)).pair (start v))
  let y := arg m (Γ × Scene V K W × ℕ)
  let e := y.fst
  let step := (e.fst.pair (e.snd.fst.pair (e.snd.snd.fst.pair y.snd.fst))).seq (scanStep v)
  let endScene := init.down step (Fintype.card V) v.card v.scene
  exact ((z.fst.pair (z.snd.fst.pair (z.snd.snd.fst.pair endScene))).seq (readout v)).fit _ _

abbrev Resolve (V K W : Type) := Frame V × Site V × Report V K W

def resolve : Prog m 3 15000
    (fun x : Resolve V K W => v.sweep.resolve x.1 x.2.1 x.2.2) := by
  let Γ := Resolve V K W
  let z := arg m Γ
  let p := z.snd.snd
  let a := arg m (Γ × Finset V)
  let boost := (a.fst.snd.snd.fst.pair a.snd).yes.right (Desk V K W)
  let w := (z.fst.pair (z.snd.fst.pair (p.fst.pair p.snd.fst))).seq (width v)
  let fail := (no m Γ (State V K W × Finset V)).right (Desk V K W)
  let e := arg m (Γ × W)
  let s := e.fst.snd.snd
  let new := (s.fst.pair (e.fst.snd.fst.pair (s.snd.fst.pair e.snd))).seq (move v)
  let go := (new.pair s.snd.fst.guide).left (Decision V K W)
  refine ((p.snd.snd.splitOpt (w.splitOpt fail go) boost).fit _ _).congr fun x => ?_
  unfold Sweep.resolve
  cases x.2.2.2.2 with
  | some l => rfl
  | none => cases v.sweep.width x.1 x.2.1 x.2.2.1 x.2.2.2.1 <;> rfl

def play : Prog m 3 640000
    (fun x : Go V K W => v.sweep.play x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let z := arg m (Go V K W)
  let f := z.snd.fst
  let a := z.snd.snd.fst
  let desk := z.snd.snd.snd
  let R := (z.fst.pair (f.pair (a.pair desk.fst))).seq (prepare v)
  let run := (z.fst.pair (f.pair (a.pair (R.pair desk.snd)))).seq (search v)
  exact ((f.pair (a.pair run)).seq (resolve v)).fit _ _

end LDMI.Compile
