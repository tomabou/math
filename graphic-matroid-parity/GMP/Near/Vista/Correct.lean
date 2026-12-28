import GMP.Near.Vista.Pack

/-! # Stable comparison coordinates throughout a day -/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Queries
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d j : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r y z : FrozenChart.Row n m} {f : Bool} {A : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points}
  {B : h.Bag} {i : Inputs E F} {tr : Thick.Transparent F} {C H : ℕ}
  {e : E} {Q : Bins.Snapshot E} {g : ℕ → Bool} {q : Tour.Quick.State}
  {x : Engine.Batch 4} {w : W} {d₀ : F.D} {y₀ : F.Y} {rank rot : ℕ → ℕ}

attribute [local irreducible] FrozenChart.pack


def values (F : Thick.Device W Z) (n : ℕ) (R : Record) (z : ShelfDay W F.D F.Y)
    (q : Tour.Quick.State) (g : ℕ → Bool) : Pure.Values :=
  fun j l => axis (line F n R z q g j,l)

variable {R : Record} {v : ShelfDay W F.D F.Y}

theorem Present.low (p : Present i Q n m R v q g) (ok : Q.valid e) (small : j < numRows n m) :
    i.low (e,j) = line F n R v q g j := by
  simp only [Inputs.low,line,inspect,p.source _ ok,p.day _ ok,p.quick _ ok,p.guard _ ok _ small]

theorem Present.budget (p : Present i Q n m R ((h.stems L a.rows P w,d₀),y₀) q g)
    (tot : Thick.Total F (fun _ => H)) (base : Thick.Base h L P)
    (known : F.Known h d₀) (good : F.Good B rank y₀) (ok : Q.valid e) :
    Budget i e H := by
  intro u
  rw [p.day _ ok]
  exact (tot.query base known good w u).2

theorem Tariff.coordinates (price : Tariff i tr C)
    (p : Present i Q n m R ((h.stems L a.rows P w,d₀),y₀) q g)
    (size : x.s.2.2.size = numRows n m)
    (tot : Thick.Total F (fun _ => H)) (base : Thick.Base h L P)
    (known : F.Known h d₀) (good : F.Good B rank y₀) (extra : C+3*H ≤ x.extra) :
    Pure.Coordinates x.s x.r (i.pack tr) Q
      (values F n R ((h.stems L a.rows P w,d₀),y₀) q g) x.extra := by
  intro e ok j hj owner l _
  have small := hj.trans_eq size
  obtain ⟨eq,cost⟩ := price.axis (e,l,Pure.address x.r owner j) H (p.budget tot base known good ok)
  refine ⟨eq.trans ?_,cost.trans extra⟩
  simp only [Inputs.axisValue,Pure.address,values,p.low ok small]

variable {r₀ : Aggregate.Axes} {X : Aggregate.Choice} {cols : Short.Columns} {owner : ℕ}

theorem Tariff.truth (price : Tariff i tr C) (p : Present i Q n m R v q g)
    (ok : Q.valid e) (fee : Budget i e H) (small : j < numRows n m) :
    let u := (i.pack tr).test (e,Pure.address r₀ owner j,X,cols)
    u.1 = Vista.test (line F n R v q g j,i.upper e) ∧ u.2 ≤ C+3*H := by
  obtain ⟨eq,cost⟩ := price.test (e,Pure.address r₀ owner j,X,cols) H fee
  refine ⟨eq.trans ?_,cost⟩
  simp only [Inputs.testValue,Pure.address,p.low ok small]

theorem Tariff.same (price : Tariff i tr C) (p : Present i Q n m R v q g)
    (ok : Q.valid e) (fee : Budget i e H) {l : ℕ} (hj : j < numRows n m) (hl : l < numRows n m)
    (agree : ∀ a < (i.pack tr).k, let t := ((i.pack tr).cut (e,a,owner,X,cols)).1
      values F n R v q g j a < t ↔ values F n R v q g l a < t) :
    ((i.pack tr).test (e,Pure.address r₀ owner j,X,cols)).1 = true ↔
      ((i.pack tr).test (e,Pure.address r₀ owner l,X,cols)).1 = true := by
  rw [(price.truth p ok fee hj).1,(price.truth p ok fee hl).1]
  suffices Aligned (line F n R v q g j) (line F n R v q g l) (i.upper e) by rw [this.same]
  intro a ha
  have eq := agree a ha
  have cut := (price.cuts (e,a,owner,X,cols) H fee).1
  simp only [cut,Inputs.cutValue,values] at eq
  exact eq

end GMP.Near.Vista

/-! # Equality with the current physical contact -/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Queries
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d j : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r y z : FrozenChart.Row n m} {f : Bool} {A : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points}
  {B : h.Bag} {i : Inputs E F} {tr : Thick.Transparent F} {C H : ℕ}
  {e : E} {Q : Bins.Snapshot E} {g : ℕ → Bool} {q : Tour.Quick.State}
  {x : Engine.Batch 4} {w : W} {d₀ : F.D} {y₀ : F.Y} {rank rot : ℕ → ℕ}

attribute [local irreducible] FrozenChart.pack


open GMP.Queries.Tracks (Pairs)
open GMP.Queries.Anchor (tokens)
open GMP.Near.Tiny (val)

theorem ranks_eq (reader : Tour.ReadsRank (Tour.room n m) C (Tour.Quick.rank q) rank)
    {w : Tracks.Pairs} (v : Near.Contact.Fits n m w) :
    Short.four (ranks q w) = (tokens 2 w).map rank := by
  have token : tokens 2 w = [w.1.1,w.1.2,w.2.1,w.2.2] := rfl
  simp only [Short.four,ranks,position,token,List.map_cons,List.map_nil]
  rw [reader.value _ v.1.1,reader.value _ v.1.2,reader.value _ v.2.1,reader.value _ v.2.2]

theorem eight_eq (reader : Tour.ReadsRank (Tour.room n m) C (Tour.Quick.rank q) rank)
    {v : Thick.Four} {b : h.Terminal} (x : Thick.Result B b v) :
    Short.eight (vector n q v) =
      (tokens 3 (Cords.leaves (n,v.1),Cords.leaves (n,v.2))).map rank := by
  obtain ⟨_,_,_,y⟩ := x.fresh
  simp only [vector,Short.eight]
  rw [ranks_eq reader (InitialRank.roads x.old),
    ranks_eq reader (InitialRank.roads y),← List.map_append]
  rfl

theorem val_raw (r : Radix.Key) (v : Short.Columns) :
    val (Filter.raw (r,false,v)) = Short.raw false r v :=
  (by decide : ∀ b : GMP.Panels.Bit, val (decide (b = 1)) = b) _

theorem val_add (x y : Bool) : val (add x y) = val x + val y := by
  cases x <;> cases y <;> decide

theorem val_true (x : Bool) : x = true ↔ val x ≠ 0 := by
  cases x <;> decide

theorem contact (reader : Tour.ReadsRank (Tour.room n m) C (Tour.Quick.rank q) rank)
    {x : Rays.Couple} {v : Thick.Four} {b : h.Terminal}
    (l : Near.Contact.Fits n m (Cords.leaves (n,x))) (u : Thick.Result B b v) :
    val (Filter.raw (ranks q (Cords.leaves (n,x)),false,vector n q v)) =
      Cords.both rank (Cords.leaves (n,x)) (Cords.leaves (n,v.1),Cords.leaves (n,v.2)) := by
  rw [val_raw,Short.raw,ranks_eq reader l,eight_eq reader u]
  rfl

variable {e₀ f₀ : h.Badge} {a₁ a₂ : Thick.Four}

theorem product (lib : Trail.Valid h L)
    (real : Tour.Realizes G B.activeAt rot rank)
    (reader : Tour.ReadsRank (Tour.room n m) C (Tour.Quick.rank q) rank)
    (l : B.sense true e₀.row) (v : B.sense true f₀.row)
    (grade : h.rank e₀.row = h.rank f₀.row+1) (far : h.Apart e₀.row f₀.row)
    (high : Thick.Result B (h.upperPort e₀) a₁) (low : Thick.Result B (h.lowerPort f₀) a₂)
    (ux : Cords.Uniform a₁.1 (decide (h.rank e₀.row%2 = 0)) ∧
      Cords.Uniform a₁.2 (decide (h.rank e₀.row%2 = 0)))
    (uy : Cords.Uniform a₂.1 (decide (h.rank f₀.row%2 = 0)) ∧
      Cords.Uniform a₂.2 (decide (h.rank f₀.row%2 = 0))) :
    val (add (Filter.raw ((vector n q a₂).1,false,vector n q a₁))
      (Filter.raw ((vector n q a₂).2,false,vector n q a₁))) =
        B.table (h.upperPort e₀) (h.lowerPort f₀) := by
  have eq := B.thick_away lib real l v grade far high low ux uy
  rw [(B.view true).adjacent (i:=h.rank f₀.row) (e:=e₀) (f:=f₀)
    ⟨l,grade⟩ ⟨v,rfl⟩] at eq
  obtain ⟨_,_,_,y⟩ := low.fresh
  rw [val_add]
  exact (congrArg₂ (· + ·)
    (contact reader (InitialRank.roads low.old) high)
    (contact reader (InitialRank.roads y) high)).trans eq.symm

end GMP.Near.Vista

/-! # Numerical law of a borrowed day and a prepared tour -/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Queries
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d j : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r y z : FrozenChart.Row n m} {f : Bool} {A : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points}
  {B : h.Bag} {i : Inputs E F} {tr : Thick.Transparent F} {C H : ℕ}
  {e : E} {Q : Bins.Snapshot E} {g : ℕ → Bool} {q : Tour.Quick.State}
  {x : Engine.Batch 4} {w : W} {d₀ : F.D} {y₀ : F.Y} {rank rot : ℕ → ℕ}

attribute [local irreducible] FrozenChart.pack


open GMP.Near.Tiny (val)
variable {v : ShelfDay W F.D F.Y} {a₀ a₁ a₂ : Axis.Face}

def value (u v : Short.Columns) : GMP.Panels.Bit :=
  val (add (Filter.raw (u.1,false,v)) (Filter.raw (u.2,false,v)))

def Correct (F : Thick.Device W Z) (B : h.Bag) (v : ShelfDay W F.D F.Y)
    (q : Tour.Quick.State) :=
  ∀ {r z : FrozenChart.Row n m} {a₁ a₀ : Axis.Face},
    Shown false (h.token r) a₁ → Shown true (h.token z) a₀ →
    B.sense true r → B.sense true z → h.rank r = h.rank z + 1 → h.Apart r z →
    value (read F n v q (true,a₀)) (read F n v q (false,a₁)) =
      B.table (h.upperPort (h.token r)) (h.lowerPort (h.token z))

theorem physical {ask : Shelf.Get W} {b p d : ℕ} {reader : Z → Reduction.ArrayCode.Digit}
    (signed : Thick.Signed F) (base : Thick.Base h L P)
    (program : Thick.NearAccurate F ask b reader p d h L P w)
    (known : F.Known h d₀) (good : F.Good B rank y₀)
    (real : Tour.Realizes G B.activeAt rot rank)
    (qr : Tour.ReadsRank (Tour.room n m) C (Tour.Quick.rank q) rank) :
    Correct F B ((h.stems L a.rows P w,d₀),y₀) q := by
  intro r z a₁ a₀ high low l s grade far
  have first : Thick.Allowed B false (h.token r) a₁.2 :=
    ⟨l,fun _ => grade.symm ▸ Nat.succ_pos _,high.units⟩
  have second : Thick.Allowed B true (h.token z) a₀.2 :=
    ⟨s,by simp,low.units⟩
  have left := (program.coordinates known good first).2.1
  have right := (program.coordinates known good second).2.1
  have eq1 : (false,a₁) = Thick.request false (h.token r) a₁.2 :=
    Prod.ext rfl (Prod.ext high.index rfl)
  have eq2 : (true,a₀) = Thick.request true (h.token z) a₀.2 :=
    Prod.ext rfl (Prod.ext low.index rfl)
  rw [eq1,eq2]
  exact product (e₀ := h.token r) (f₀ := h.token z) base.lib real qr l s grade far left right
    (signed base known good first w) (signed base known good second w)

end GMP.Near.Vista
