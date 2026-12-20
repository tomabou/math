import LDMI.AugmentCode
import LDMI.RoundsCode

/-! Complete executable syntax for the pair problem. A linear
number of outer steps, each at most quartic, yields degree five.
The retained value at the loop boundary is just an optional desk. -/
namespace LDMI
open Prog
variable {K W V Γ A B : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a b i j : ℕ}

def Prog.mapOpt {f : Γ → Option A} {g : Γ × A → B} (p : Prog m a i f) (q : Prog m b j g) :
    Prog m (max a b) (i+j+11) (fun x => (f x).map fun y => g (x,y)) :=
  ((p.splitOpt (no m Γ B) q.yes).fit _ _ (by omega) (by omega)).congr fun x => by
    cases f x <;> rfl

def Prog.bindOpt {f : Γ → Option A} {g : Γ × A → Option B} (p : Prog m a i f) (q : Prog m b j g) :
    Prog m (max a b) (i+j+6) (fun x => (f x).bind fun y => g (x,y)) :=
  ((p.splitOpt (no m Γ B) q).fit _ _ (by omega) (by omega)).congr fun x => by
    cases f x <;> rfl

namespace Compile
variable [DecidableEq V] (v : Range m V) [Fintype V]

def initial : Prog m 2 440 (fun I : Problem V K W => I.init) := by
  let Γ := Problem V K W
  let z := arg m Γ
  let e := arg m (Γ × V)
  let empty := Prog.empty v Γ
  let masked := (e.snd.mem v e.fst.frame.real).ite (e.fst.cost.get v e.snd) (nil m _)
  let d := mkDual empty ((empty.up V).tab v) ((nil m _).tab v) (masked.tab v)
  exact (mkState empty z.frame.req d z.origin).fit _ _

abbrev Restart (V K W : Type) := V × Frame V × (V → V) × Decision V K W
abbrev SolveArgs (V K W : Type) := V × Problem V K W × (V → V)
abbrev Carry (V K W : Type) := Option (Desk V K W)

variable (large : Periods m.dims V)

def restart : Prog m 4 730000
    (fun x : Restart V K W => v.sweep.restart x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let T := Restart V K W
  let e := arg m (T × State V K W × Finset V)
  let f := e.fst.snd.fst
  let base := e.fst.fst
  let R := (base.pair (f.pair (e.fst.snd.snd.fst.pair e.snd))).seq (augment v)
  let x := (base.pair (f.pair R)).seq (rebuild v large)
  exact ((arg m T).snd.snd.snd.mapOpt x).fit _ _

def outer : Prog m 4 1380000
    (fun x : SolveArgs V K W × Carry V K W × ℕ =>
      v.sweep.outerStep x.1.1 x.1.2.1.f x.1.2.2 x.2.2 x.2.1) := by
  let T := SolveArgs V K W × Carry V K W × ℕ
  let e := arg m (T × Desk V K W)
  let base := e.fst.fst.fst
  let f := e.fst.fst.snd.fst.frame
  let c := e.fst.fst.snd.snd
  let decide := (base.pair (f.pair e.snd)).seq (interval v large)
  let next := (base.pair (f.pair (c.pair decide))).seq (restart v large)
  let one := (e.snd.fst.S.nonempty v).ite next e.snd.yes
  exact ((arg m T).snd.fst.bindOpt one).fit _ _

def solve : Prog m 5 1400000
    (fun x : SolveArgs V K W => v.sweep.solve x.1 x.2.1 x.2.2) := by
  let T := SolveArgs V K W
  let start := ((arg m T).snd.fst.seq (initial v)).pair (points v T)
  let final := start.yes.down (outer v large) (Fintype.card V) v.card v.desk.opt
  exact (final.mapOpt (Prog.last m T (Desk V K W)).fst.F).fit _ _

end Compile
end LDMI
