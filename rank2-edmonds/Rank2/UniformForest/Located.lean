import Rank2.UniformForest.Chart

/-! Memory supplied by the current berth, with the vertex directory. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


structure Located (Y : Memory m p) where
  data : State m p
  grouped : Slots.Book m m
  model : data.model = Y
  valid : data.saved.Grouped grouped
  paired : Rooted Y

namespace Located

@[macro_inline] def layout (v : Located Y) : Layout Y :=
  ⟨v.data.saved.data,v.grouped,Eq.mp (congrArg (Describes v.data.saved.data) v.model) v.data.saved.ok,
    v.valid.valid,v.valid.owner,v.paired⟩

@[macro_inline] def record0 (s : State m p) (d : Slots.Book m m)
    (hg : s.saved.Grouped d) (t : Reader q c b) (f : EC u c w)
    (hc : w+2 ≤ c) (ha : 528 ≤ c) :
    Marks (s.model.teach q u) (Record.view s.model) c (charge m) :=
  Guard.call (P:=fun x : Circuit.Reader A (Key m (Channel p) Unit) =>
    Reader x c b → Marks (s.model.teach x u) (Record.view s.model) c (charge m))
    (fun g z =>
      Guard.call (P:=fun y : Code A (Forecast.Rows m) =>
        EC y c w → Marks (s.model.teach g.spec y) (Record.view s.model) c (charge m))
      (fun e v => taught s d hg g e z v hc ha) u f) q t

@[macro_inline] def record (v : Located Y) (t : Reader q c b) (f : EC u c w)
    (hc : w+2 ≤ c) (ha : 528 ≤ c) :
    Marks (Y.teach q u) (Record.view Y) c (charge m) :=
  Eq.mp (congrArg (fun y : Memory m p =>
    Marks (y.teach q u) (Record.view y) c (charge m)) v.model)
    (record0 v.data v.grouped v.valid t f hc ha)

end Located
end Queue
end Rank2.UniformForest
