import Rank2.OnlineLocal.Roster
import Rank2.OnlineLocal.Device

/-! Pass the common state and ownership side table through the
local decision process, materializing only the shared type descriptor. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Visit
open Online Local Local.Round Forest
variable {m d c b : ℕ} {I J α β : Type} {A B : Wire}
    {p : Watch A I} {view : α → I}

@[macro_inline] def first (e : FF' p view c b) (W : Wire) :
    FF' (firstSide p W) view c (b+12) := by
  let t := (FF'.after (EC.fst (B:=W)) e).retain
  refine (FF'.bind t (next:=view) (b':=6)
    (q:=fun i => Flow.send (V:=fun _ : I => Both A W) i (.pair .snd (.seq .fst .snd)))
    (fun u => ?_)).pad (b:=b+12) (by omega)
  exact FF'.send (V:=fun _ : I => Both A W) (view:=view) u (.pair .snd (.seq .fst .snd))

def logCost (m : ℕ) := Register.allowance m+(3*toll m+64)+1

def logAt (d : ℕ) (s : Register m) (f : Bundle m) :
    EF' (book (W:=Desk d m) s.spec f.spec) Register.spec (Register.fee m) (logCost m) := by
  unfold Desk
  rw [←Block.stateWire_val]
  let u := Block.stateWire d m
  exact EF'.charge u.cost (Block.stateWire_cost d m)
    (Register.record (Both u.val (Table (Fin m) Index)) s f)

@[macro_inline] def maybe {p : Flow A (fun _ : Option I => A)}
    {q : Option I → Flow A (fun _ : J => A)} {out : β → J} {a : ℕ}
    (e : FF' p (Option.map view) c a)
    (u : Unit → FF' (q none) out c b) (v : ∀ i, FF' (q (some (view i))) out c b) :
    FF' (p.bind q) out c (a+b+1) :=
  e.bind (q:=q) (fun i => FF'.option (p:=fun j => q (j.map view)) i u v)

end Rank2.OnlineLocal.Visit
