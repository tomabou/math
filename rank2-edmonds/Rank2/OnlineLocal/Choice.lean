import Rank2.OnlineLocal.Forest
import Rank2.OnlineLocal.Offset

/-! Branch on an ordinary finite control value. Pattern matching
is performed at execution time on plain data. All continuation
formulas, descriptors and layout functions are erased. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u
variable {A B : Wire} {I : Type u} {V : I → Wire}
  {α β J : Type} {view : α → I} {label : α → J} {c b : ℕ}

@[macro_inline] def FF'.option {p : Option β → Forest.Flow A V} (i : Option β)
    (u : Unit → FF' (p none) view c b) (v : ∀ j, FF' (p (some j)) view c b) :
    FF' (p i) view c b where
  run h x := match i with
    | none => (u ()).run h x
    | some j => (v j).run h x
  ok := by cases i with
    | none => exact (u ()).ok
    | some j => exact (v j).ok
  same := by cases i with
    | none => exact (u ()).same
    | some j => exact (v j).same

@[macro_inline] def EF'.option {p : Option β → Large.Flow A B J} (i : Option β)
    (u : Unit → EF' (p none) label c b) (v : ∀ j, EF' (p (some j)) label c b) :
    EF' (p i) label c b where
  run h x := match i with
    | none => (u ()).run h x
    | some j => (v j).run h x
  ok := by cases i with
    | none => exact (u ()).ok
    | some j => exact (v j).ok
  same := by cases i with
    | none => exact (u ()).same
    | some j => exact (v j).same

variable {a d t : ℕ} {W : Wire}

@[macro_inline] def FF'.split
    {p : Forest.Flow A (fun _ : Option β => B)} {q : Option β → Forest.Flow B V}
    (e : FF' p id c a)
    (u : Unit → FF' (q none) view c b) (v : ∀ j, FF' (q (some j)) view c b) :
    FF' (p.bind q) view c (a+b+1) :=
  e.bind (q:=q) (fun i => FF'.option (p:=q) i u v)

@[macro_inline] def EF'.split
    {p : Large.Flow A B (Option β)} {q : Option β → Large.Flow B W J}
    (e : EF' p id c a)
    (u : Unit → EF' (q none) label c b) (v : ∀ j, EF' (q (some j)) label c b) :
    EF' (p.bind q) label c (a+b+1) :=
  e.bind (f:=q) (fun i => EF'.option (p:=q) i u v)

@[macro_inline] def EF'.offsetOption
    {p : Large.Flow A B (Option β)} {q : Option β → Large.Flow B W J}
    (e : EF' p id d a)
    (u : Unit → EF' (q none) label c b) (v : ∀ j, EF' (q (some j)) label c b)
    (hw : EF'.Pays p 1) (hc : d+a+b+1 ≤ c+t) (hd : d ≤ c) :
    EF' (p.bind q) label c t :=
  e.offset (f:=q) (fun i => EF'.option (p:=q) i u v) hw hc hd

end Rank2.Online
