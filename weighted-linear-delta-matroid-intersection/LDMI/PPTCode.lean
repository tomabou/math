import LDMI.MatrixCode

/-! Elimination and recovery of the unique partner. The preliminary
pivot used for recovery is charged as well as the pivot after splitting. -/
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V)

def eliminate : Prog m 2 3800
    (fun x : V × Mat V K × Finset V => v.sweep.eliminate x.1 0 x.2) := by
  let Γ := V × Mat V K × Finset V
  let y := arg m (Γ × V)
  let base := ctx m Γ V
  let i := (y.snd.mem v y.fst.snd.snd).select v (arg m Γ).fst
  let e := arg m ((Γ × V) × V)
  let candidate := (e.snd.mem v e.fst.fst.snd.snd).and
    (e.fst.fst.snd.fst.cell v e.fst.snd e.snd).isZero.neg
  let j := candidate.select v base.fst
  let pivoted := (base.snd.fst.pair (y.snd.pair j)).seq (pivot2 v)
  let next := base.snd.snd.diff v ((j.single v).insert v y.snd)
  let step := (y.snd.mem v base.snd.snd).ite (pivoted.pair next) base.snd
  exact (i.put step).fit _ _

variable [Fintype V]

def ppt : Prog m 3 4500
    (fun x : V × Mat V K × Finset V => v.sweep.ppt x.1 x.2.1 x.2.2) := by
  let T := Mat V K × Finset V
  let e := arg m ((V × T) × T × ℕ)
  let step := (e.fst.fst.pair e.snd.fst).seq (eliminate v)
  let z := (arg m (V × T)).snd.down step (Fintype.card V) v.card (v.square.pair (.mask v))
  exact z.fst.fit _ _

def recover : Prog m 2 800
    (fun x : Mat V K × Mat V K × Finset V => v.sweep.recover x.1 x.2.1 x.2.2) := by
  let Γ := Mat V K × Mat V K × Finset V
  let e := arg m ((Γ × V) × V)
  let i := e.fst.snd
  let j := e.snd
  let test := (j.mem v e.fst.fst.snd.snd).and <|
    (e.fst.fst.fst.cell v i j).isZero.neg.and (e.fst.fst.snd.fst.cell v i j).isZero.neg
  exact ((test.select v (last m Γ V)).tab v).fit _ _

def partner : Prog m 3 6000
    (fun x : V × Mat V K × Finset V => v.sweep.partner x.1 x.2.1 x.2.2) := by
  let e := arg m (V × Mat V K × Finset V)
  exact ((e.snd.fst.pair ((ppt v).pair e.snd.snd)).seq (recover v)).fit _ _

end LDMI.Compile
