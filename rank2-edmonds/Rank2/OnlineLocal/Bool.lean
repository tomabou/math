import Rank2.OnlineLocal.Choice
import Rank2.OnlineLocal.Needs

/-! Lazy continuations for an already queried Boolean label. -/
set_option autoImplicit false
namespace Rank2.Online.FF'
open Forest
universe u
variable {A B : Wire} {I : Type u} {V : I → Wire}
  {α : Type} {view : α → I} {c b t d a : ℕ}

@[macro_inline] def bit {p : Bool → Flow A V} (i : Bool)
    (u : Unit → FF' (p true) view c b) (v : Unit → FF' (p false) view c b) :
    FF' (p i) view c b where
  run h x := if i then (u ()).run h x else (v ()).run h x
  ok := by cases i with
    | true => exact (u ()).ok
    | false => exact (v ()).ok
  same := by cases i with
    | true => exact (u ()).same
    | false => exact (v ()).same

@[macro_inline] def ifBit
    {p : Forest.Flow A (fun _ : Bool => B)} {q : Bool → Forest.Flow B V}
    (e : FF' p id c a)
    (u : Unit → FF' (q true) view c b) (v : Unit → FF' (q false) view c b) :
    FF' (p.bind q) view c (a+b+1) :=
  e.bind (q:=q) (fun i => bit (p:=q) i u v)

@[macro_inline] def offsetBit
    {p : Forest.Flow A (fun _ : Bool => B)} {q : Bool → Forest.Flow B V}
    (e : FF' p id d a)
    (u : Unit → FF' (q true) view c b) (v : Unit → FF' (q false) view c b)
    (hw : Needs p) (hc : d+a+b+1 ≤ c+t) (hd : d ≤ c) (ht : a+1 ≤ t) :
    FF' (p.bind q) view c t :=
  e.offset (q:=q) (fun i => bit (p:=q) i u v) hw hc hd ht

end Rank2.Online.FF'
