import FastLDMI.Blocking.Pipe.Wide.Screen

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800
variable {V W D K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q ℓ C G L M a p f : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open BandInput Mosaic
variable {u : BandInput d V W D K} {live : SetOf d} {ω : BandInput.Swift.Reader}
variable {x : Tools} {out : u.Log live} {m₀ : Archive.State d K} {c₀ : Archive.Context d K}

def fresh (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K) :=
  Wall.fresh (standard bal) x.columns x.base d.bulk u.table u.lens u.ids u.cache

def data (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K) :=
  Wall.expose (standard bal) (fresh x bal u).value

def source (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K) :=
  screen x bal u (data x bal u).value

def chosen (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K) :=
  activate x bal u (data x bal u).value (writeSet u.ids).value

def enter (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K) :
    Result (Prepared d D K) :=
  let f := fresh x bal u
  let v := Wall.expose (standard bal) f.value
  let t := writeSet u.ids
  let r := activate x bal u v.value t.value
  let m := subtract r.value.live u.sources
  let o := paletteUpdate u.prior m.value u.palette
  let b := Ticket.offer f.value.base u.claims
  ⟨⟨f.value,v.value,r.value.page,r.value.live,m.value,o.value,b.value⟩,
    fields 10+fields 9+fields 6+callWith 8+f.cost+callWith 2+v.cost+callWith 1+t.cost+
    callWith 5+r.cost+fields 2+callWith 2+m.cost+callWith 3+o.cost+fetch1+callWith 2+b.cost+
    produce 7⟩

def initial (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K)
    (live : SetOf d) : Prepared d D K :=
  ⟨(fresh x bal u).value,(data x bal u).value,(chosen x bal u).value.page,
    live,live \ u.sources,u.color live,u.asks⟩

structure Feed (u : BandInput d V W D K) (bal : Curve.Balanced d) (live : SetOf d) (k : ℕ) :
    Prop extends u.Eligible bal live where
  rank : u.table.pending.length ≤ k
  diagonal : Wall.height u.cache 0

structure Admitted (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K)
    (live : SetOf d) (k : ℕ) : Prop extends Feed u bal live k where
  cursors : (source x bal u).ReadyFor u.avail u.sources live u.ids.toFinset u.pages
  colors : Palette u.raw u.sources live (u.color live)


end
end FastLDMI.Blocking.Tree.Tier.Wide
